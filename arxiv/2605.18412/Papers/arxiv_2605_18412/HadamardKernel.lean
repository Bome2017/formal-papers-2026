module

/- Source paper provenance (adapted work):
Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
"Hadamard product of convex functions and Jackson operator", arXiv:2605.18412 (2026-05-18),
https://arxiv.org/abs/2605.18412. Dedicated to the public domain under Creative Commons CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/; legalcode:
https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided without warranties
(CC0 1.0 Section 4(b)). Modifications: AI-generated Lean 4 formalization adapted from the source
preprint; no endorsement by the original authors is implied. See Papers/arxiv-2605.18412/README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Prestarlike.DiscMultiplier
import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Starlike Image Geometry, Ruscheweyh–Sheil-Small Closure, and the $\zeta$-Koebe Kernel

Formalizes Section 1 and the $\zeta$-Koebe kernel $h_\zeta$ from Section 2 of Piejko, Sokół, and
Trąbka-Więcław (`arXiv:2605.18412`): star-convexity of starlike disc images, Ruscheweyh–Sheil-Small
Hadamard convolution closure for `Complex.IsConvexAnalytic` and `Complex.IsStarlikeOfOrder`, the
extremal convex half-plane map `koebeConvex z = z / (1 - z)`, and the $\zeta$-Koebe kernel
`zetaKoebeKernel ζ z = z / ((1 - ζ * z) * (1 - z))` with its power series, Taylor coefficients,
logarithmic derivative, and starlikeness order `(1 - ‖ζ‖) / (2 * (1 + ‖ζ‖))`.

## Main declarations

- Starlike geometry & Ruscheweyh–Sheil-Small Hadamard closure: `starConvex_image_ball`,
  `isConvexAnalytic_iff_isPrestarlikeOfOrder_zero`, `hadamardProd_convexAnalytic`,
  `hadamardProd_isStarlikeOfOrder`.
- Extremal convex half-plane function: `koebeConvex`, `koebeConvex_def`, `koebeConvex_apply`,
  `koebeConvex_zero`, `deriv_koebeConvex`, `isNormalizedAnalytic_koebeConvex`,
  `isConvexAnalytic_koebeConvex`, `hasSum_koebeConvex`, `taylorCoeffZero_koebeConvex_zero`,
  `taylorCoeffZero_koebeConvex_succ`, `hadamardProd_koebeConvex_left`,
  `hadamardProd_koebeConvex_right`.
- $\zeta$-Koebe convolution kernel: `zetaKoebeKernel`, `zetaKoebeKernel_def`,
  `zetaKoebeKernel_apply`, `zetaKoebeKernel_zero`, `zetaKoebeKernel_one`,
  `zetaKoebeKernel_zero_param`, `hasSum_zetaKoebeKernel`,
  `hasSum_zetaKoebeKernel_of_norm_le_one`, `hasSum_zetaKoebeKernel_div`,
  `taylorCoeffZero_zetaKoebeKernel`, `taylorCoeffZero_zetaKoebeKernel_zero`,
  `taylorCoeffZero_zetaKoebeKernel_succ`, `isNormalizedAnalytic_zetaKoebeKernel`,
  `dslope_zetaKoebeKernel_ne_zero`, `logDerivNormalized_zetaKoebeKernel`,
  `re_logDerivNormalized_zetaKoebeKernel_gt`, `isStarlikeOfOrder_zetaKoebeKernel`,
  `isStarlikeOfOrder_zero_zetaKoebeKernel`.

## Source correspondence

In `KTW1325.tex`:
- Section 1, lines 103–108: `starConvex_image_ball`.
- Section 1, `\label{RusSS}` (lines 123–131):
  `isConvexAnalytic_iff_isPrestarlikeOfOrder_zero`, `hadamardProd_convexAnalytic`,
  `hadamardProd_isStarlikeOfOrder`, `koebeConvex` and its Taylor/Hadamard identity API.
- Section 2, `\label{hzeta}` (lines 142–162): `zetaKoebeKernel`, `hasSum_zetaKoebeKernel`,
  `hasSum_zetaKoebeKernel_of_norm_le_one`, `hasSum_zetaKoebeKernel_div`,
  `taylorCoeffZero_zetaKoebeKernel`, `isNormalizedAnalytic_zetaKoebeKernel`,
  `dslope_zetaKoebeKernel_ne_zero`, `logDerivNormalized_zetaKoebeKernel`,
  `re_logDerivNormalized_zetaKoebeKernel_gt`, `isStarlikeOfOrder_zetaKoebeKernel`,
  `isStarlikeOfOrder_zero_zetaKoebeKernel`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_18412

section Section1Bridges

private lemma hasDerivAt_normSq_comp_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u' t).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma normSq_invFunOn_radial_mono {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) {a b : ℝ} (ha : 0 < a) (hseg : ∀ τ ∈ Icc a b, (τ : ℝ) • w₀ ∈ f '' ball 0 1) :
    MonotoneOn (fun τ : ℝ ↦ normSq (Function.invFunOn f (ball 0 1) ((τ : ℝ) • w₀))) (Icc a b) := by
  have hS : IsSchlicht f := hf.isSchlicht le_rfl
  let g : ℂ → ℂ := Function.invFunOn f (ball 0 1); let γ : ℝ → ℂ := fun τ ↦ (τ : ℂ) * w₀
  have hγ_eq : ∀ τ : ℝ, (τ : ℝ) • w₀ = γ τ := fun τ ↦ by simp [γ, Complex.real_smul]
  have hγ_mem : ∀ τ ∈ Icc a b, γ τ ∈ f '' ball 0 1 := fun τ hτ ↦ hγ_eq τ ▸ hseg τ hτ
  let u : ℝ → ℂ := fun τ ↦ g (γ τ); let u' : ℝ → ℂ := fun τ ↦ w₀ * (deriv f (u τ))⁻¹
  have hderiv_ψ : ∀ τ ∈ Icc a b,
      HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u τ) * u' τ).re) τ ∧
        0 ≤ 2 * (starRingEnd ℂ (u τ) * u' τ).re := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := ha.trans_le hτ.1
    have hu_mem : u τ ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem (hγ_mem τ hτ)
    have hfu : f (u τ) = γ τ := Function.invFunOn_eq (hγ_mem τ hτ)
    have hγ_ne : γ τ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hτ_pos.ne') hw₀
    have hu_ne : u τ ≠ 0 := fun h0 ↦ hγ_ne (by rw [← hfu, h0, hS.map_zero])
    have hinv_d : HasDerivAt g (deriv f (u τ))⁻¹ (γ τ) :=
      hfu ▸ TauCeti.hasDerivAt_invFunOn hS.differentiableOn isOpen_ball hS.injOn hu_mem
    have hγ_d : HasDerivAt γ w₀ τ := by simpa [γ] using (hasDerivAt_id τ).ofReal_comp.mul_const w₀
    have hu_d : HasDerivAt u (u' τ) τ :=
      (hinv_d.scomp τ hγ_d).congr_deriv (by simp [u', smul_eq_mul])
    refine ⟨hasDerivAt_normSq_comp_real hu_d, ?_⟩
    have hdf_ne : deriv f (u τ) ≠ 0 := hf.deriv_ne_zero le_rfl hu_mem
    have hlog_eq : logDerivNormalized f (u τ) = u τ * deriv f (u τ) / f (u τ) :=
      hS.logDerivNormalized_eq_mul_deriv_div hu_mem hu_ne
    have hlog_re : 0 < (logDerivNormalized f (u τ)).re := hf.2.2 (u τ) hu_mem
    have hlog_ne : logDerivNormalized f (u τ) ≠ 0 := fun h0 ↦ by simp [h0] at hlog_re
    have hw₀_eq : w₀ = f (u τ) / (τ : ℂ) := by
      rw [hfu]; dsimp only [γ]; field_simp [ofReal_ne_zero.mpr hτ_pos.ne']
    have hprod : starRingEnd ℂ (u τ) * u' τ =
        ((normSq (u τ) / τ : ℝ) : ℂ) * (logDerivNormalized f (u τ))⁻¹ := by
      have hconj : starRingEnd ℂ (u τ) * u τ = (normSq (u τ) : ℂ) := by rw [mul_comm, mul_conj]
      dsimp only [u']; rw [hw₀_eq, hlog_eq, ofReal_div]
      have hfu_ne : f (u τ) ≠ 0 := hfu.symm ▸ hγ_ne
      field_simp [ofReal_ne_zero.mpr hτ_pos.ne', hdf_ne, hu_ne, hfu_ne]; exact hconj
    rw [hprod, re_ofReal_mul, inv_re]
    have := normSq_pos.mpr hu_ne; have := normSq_pos.mpr hlog_ne; positivity
  simpa only [u, hγ_eq] using monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun τ hτ ↦ (hderiv_ψ τ hτ).1.continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv_ψ τ (interior_subset hτ)).1.differentiableAt.differentiableWithinAt)
    fun τ hτ ↦ (hderiv_ψ τ (interior_subset hτ)).1.deriv.symm ▸ (hderiv_ψ τ (interior_subset hτ)).2

/-- Every starlike function `f` of order `0` maps `Metric.ball (0 : ℂ) 1` onto a domain that is
star-convex over `ℝ` with respect to `0`. -/
theorem starConvex_image_ball {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f) :
    StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := by
  have hS : IsSchlicht f := hf.isSchlicht le_rfl
  have h0B : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0_im : (0 : ℂ) ∈ f '' ball (0 : ℂ) 1 := ⟨0, h0B, hS.map_zero⟩
  have hU : IsOpen (f '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hS.differentiableOn hS.injOn
  rintro _ ⟨z, hz, rfl⟩ a t ha ht hat; rw [smul_zero, zero_add]
  by_cases hz0 : z = 0
  · subst hz0; rw [hS.map_zero, smul_zero]; exact h0_im
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [zero_smul]; exact h0_im
  rcases eq_or_lt_of_le (show t ≤ 1 by linarith) with rfl | ht1
  · rw [one_smul]; exact mem_image_of_mem f hz
  set r : ℝ := ‖z‖; have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  have hfz_ne : f z ≠ 0 := fun h0 ↦ hz0 (hS.injOn hz h0B (h0.trans hS.map_zero.symm))
  have hK_closed : IsClosed (f '' closedBall 0 r) :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (hS.differentiableOn.continuousOn.mono (closedBall_subset_ball hr_lt))).isClosed
  let S : Set (Icc t 1) := {s | ∀ τ ∈ Icc (s : ℝ) 1, (τ : ℝ) • f z ∈ f '' closedBall 0 r}
  have h1_mem : (⟨1, right_mem_Icc.mpr ht1.le⟩ : Icc t 1) ∈ S := fun τ hτ ↦ by
    obtain rfl : τ = 1 := le_antisymm hτ.2 hτ.1
    rw [one_smul]; exact mem_image_of_mem f (mem_closedBall_zero_iff.mpr le_rfl)
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun seq s₀ hseq hlim τ hτ ↦ by
    let τn : ℕ → ℝ := fun n ↦ max (seq n : ℝ) τ
    have hmax : Tendsto τn atTop (𝓝 (max (s₀ : ℝ) τ)) :=
      (continuous_subtype_val.tendsto s₀ |>.comp hlim).max tendsto_const_nhds
    rw [max_eq_right hτ.1] at hmax
    exact hK_closed.mem_of_tendsto (hmax.smul_const (f z))
      (Eventually.of_forall fun n ↦ hseq n (τn n) ⟨le_max_left _ _, max_le (seq n).2.2 hτ.2⟩)
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    have hsU : (s : ℝ) • f z ∈ f '' ball 0 1 :=
      image_mono (closedBall_subset_ball hr_lt) (hs (s : ℝ) ⟨le_rfl, s.2.2⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (hU.preimage (continuous_subtype_val.smul continuous_const)) s hsU
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun s' hs' ↦ ?_⟩
    have hseg : ∀ τ ∈ Icc (s' : ℝ) 1, (τ : ℝ) • f z ∈ f '' ball 0 1 := fun τ hτ ↦ by
      by_cases hle : (s : ℝ) ≤ τ
      · exact image_mono (closedBall_subset_ball hr_lt) (hs τ ⟨hle, hτ.2⟩)
      · push Not at hle
        have hτ_ball : (⟨τ, ⟨s'.2.1.trans hτ.1, hτ.2⟩⟩ : Icc t 1) ∈ Metric.ball s δ := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs' ⊢
          exact ⟨by linarith [hτ.1], by linarith⟩
        exact hball hτ_ball
    have hmono := normSq_invFunOn_radial_mono hf hfz_ne (ht0.trans_le s'.2.1) hseg
    intro τ hτ
    let u : ℂ := Function.invFunOn f (ball 0 1) ((τ : ℝ) • f z)
    have hns_le : normSq u ≤ normSq z := by
      have h := hmono hτ ⟨s'.2.2, le_rfl⟩ hτ.2; dsimp only at h
      rwa [one_smul, hS.injOn.leftInvOn_invFunOn hz] at h
    have hu_norm : ‖u‖ ≤ r := by
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hns_le; nlinarith [norm_nonneg u, norm_nonneg z]
    exact ⟨u, mem_closedBall_zero_iff.mpr hu_norm, Function.invFunOn_eq (hseg τ hτ)⟩
  have := Subtype.connectedSpace (isConnected_Icc ht1.le)
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h1_mem⟩
  exact image_mono (closedBall_subset_ball hr_lt)
    ((show (⟨t, left_mem_Icc.mpr ht1.le⟩ : Icc t 1) ∈ S from hS_univ ▸ mem_univ _) t
      ⟨le_rfl, ht1.le⟩)

/-- Equivalence between `Complex.IsConvexAnalytic` and `Complex.IsPrestarlikeOfOrder 0`. -/
theorem isConvexAnalytic_iff_isPrestarlikeOfOrder_zero {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsPrestarlikeOfOrder 0 f := by
  rw [isConvexAnalytic_iff_isStarlikeOfOrder_zero, isPrestarlikeOfOrder_iff,
    isNormalizedHolomorphicOn_ball_iff, show (2 : ℝ) * (1 - 0) = 2 by ring]
  exact ⟨fun ⟨hf, hs⟩ ↦ ⟨hf, hs.congr (ruscheweyhOp_two_eqOn hf.differentiableOn).symm⟩,
    fun ⟨hf, hs⟩ ↦ ⟨hf, hs.congr (ruscheweyhOp_two_eqOn hf.differentiableOn)⟩⟩

/-- **Ruscheweyh–Sheil-Small theorem (convex–convex)**: `Complex.IsConvexAnalytic` is closed under
`Complex.hadamardProd`. -/
theorem hadamardProd_convexAnalytic {f g : ℂ → ℂ} (hf : IsConvexAnalytic f)
    (hg : IsConvexAnalytic g) : IsConvexAnalytic (Complex.hadamardProd f g) :=
  isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mpr <|
    (isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mp hf).hadamardProd
      (isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mp hg)

/-- **Ruscheweyh–Sheil-Small theorem (convex–starlike)**: if `f` is convex univalent and `h` is
starlike of order `α ≥ 0`, then `Complex.hadamardProd f h` is starlike of order `α`. -/
theorem hadamardProd_isStarlikeOfOrder {α : ℝ} {f h : ℂ → ℂ}
    (hf : IsConvexAnalytic f) (hh : IsStarlikeOfOrder α h) (hα : 0 ≤ α) :
    IsStarlikeOfOrder α (Complex.hadamardProd f h) :=
  ((isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mp hf).mono hα
    hh.lt_one).hadamardProd_isStarlikeOfOrder hh

/-- The extremal convex half-plane function `h(z) = z / (1 - z)` on `ℂ`. -/
noncomputable def koebeConvex (z : ℂ) : ℂ := z / (1 - z)

/-- Definitional formula for `koebeConvex`. -/
theorem koebeConvex_def : koebeConvex = fun z : ℂ ↦ z / (1 - z) := by ext z; rw [koebeConvex]

/-- Pointwise evaluation of `koebeConvex`. -/
@[simp, grind =] theorem koebeConvex_apply (z : ℂ) : koebeConvex z = z / (1 - z) := by
  rw [koebeConvex]

/-- `koebeConvex` vanishes at `0`. -/
theorem koebeConvex_zero : koebeConvex 0 = 0 := by simp

private lemma hasDerivAt_koebeConvex {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt koebeConvex (1 / (1 - z) ^ 2) z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  rw [koebeConvex_def]
  exact ((hasDerivAt_id' z).fun_div hsub h1z).congr_deriv (by field_simp [h1z]; ring)

/-- Complex derivative `deriv koebeConvex z = 1 / (1 - z) ^ 2` away from `z = 1`. -/
theorem deriv_koebeConvex {z : ℂ} (hz : z ≠ 1) : deriv koebeConvex z = 1 / (1 - z) ^ 2 :=
  (hasDerivAt_koebeConvex hz).deriv

/-- `koebeConvex` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_koebeConvex : IsNormalizedAnalytic koebeConvex := by
  rw [isNormalizedAnalytic_iff]
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := fun z hz h1 ↦ by
    have := mem_ball_zero_iff.mp hz; simp [h1] at this
  exact ⟨fun z hz ↦ (hasDerivAt_koebeConvex (hne z hz)).differentiableAt.differentiableWithinAt,
    koebeConvex_zero, by simpa using deriv_koebeConvex (zero_ne_one : (0 : ℂ) ≠ 1)⟩

/-- `koebeConvex` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_koebeConvex : IsConvexAnalytic koebeConvex :=
  isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mpr <|
    (isPrestarlikeOfOrder_ruscheweyhKernel_one zero_lt_one).congr fun z _ ↦ by
      rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one, koebeConvex_apply, div_eq_mul_inv]

/-- Geometric power series `∑_{n ≥ 0} z ^ (n + 1) = koebeConvex z` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_koebeConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1)) (koebeConvex z) := by
  have h := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
  rw [← div_eq_mul_inv, ← koebeConvex_apply] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ']

/-- Vanishing zeroth Taylor coefficient of `koebeConvex`. -/
theorem taylorCoeffZero_koebeConvex_zero : taylorCoeffZero koebeConvex 0 = 0 := by
  rw [taylorCoeffZero_zero, koebeConvex_zero]

/-- Every positive-index Taylor coefficient of `koebeConvex` equals `1`. -/
@[simp] theorem taylorCoeffZero_koebeConvex_succ (n : ℕ) :
    taylorCoeffZero koebeConvex (n + 1) = 1 := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 0 else 1
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (koebeConvex z) :=
    fun z hz ↦ (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp
      (by simpa [a] using hasSum_koebeConvex hz)
  simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

/-- Left Hadamard identity property of `koebeConvex` on `Metric.ball (0 : ℂ) 1`. -/
theorem hadamardProd_koebeConvex_left {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) : Set.EqOn (hadamardProd koebeConvex f) f (Metric.ball 0 1) := fun z hz ↦
  (hasSum_hadamardProd isNormalizedAnalytic_koebeConvex.differentiableOn hf hz).unique <|
    (hasSum_taylorCoeffZero_mul_pow hf hz).congr_fun fun k ↦ by cases k <;> simp [hf0]

/-- Right Hadamard identity property of `koebeConvex` on `Metric.ball (0 : ℂ) 1`. -/
theorem hadamardProd_koebeConvex_right {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) : Set.EqOn (hadamardProd f koebeConvex) f (Metric.ball 0 1) := by
  rw [hadamardProd_comm]; exact hadamardProd_koebeConvex_left hf hf0

end Section1Bridges

section ZetaKoebeKernel

/-- The $\zeta$-Koebe convolution kernel $h_\zeta(z) = \frac{z}{(1 - \zeta z)(1 - z)}$. -/
noncomputable def zetaKoebeKernel (ζ z : ℂ) : ℂ := z / ((1 - ζ * z) * (1 - z))

/-- Definitional formula for `zetaKoebeKernel`. -/
theorem zetaKoebeKernel_def (ζ : ℂ) :
    zetaKoebeKernel ζ = fun z : ℂ ↦ z / ((1 - ζ * z) * (1 - z)) := by ext z; rw [zetaKoebeKernel]

/-- Pointwise evaluation of `zetaKoebeKernel`. -/
@[simp, grind =] theorem zetaKoebeKernel_apply (ζ z : ℂ) :
    zetaKoebeKernel ζ z = z / ((1 - ζ * z) * (1 - z)) := by rw [zetaKoebeKernel]

/-- `zetaKoebeKernel ζ` vanishes at `0`. -/
theorem zetaKoebeKernel_zero (ζ : ℂ) : zetaKoebeKernel ζ 0 = 0 := by simp

/-- At `ζ = 1`, `zetaKoebeKernel` equals the Koebe function `z / (1 - z) ^ 2`. -/
theorem zetaKoebeKernel_one (z : ℂ) : zetaKoebeKernel 1 z = z / (1 - z) ^ 2 := by
  rw [zetaKoebeKernel_apply, one_mul, ← sq]

/-- At `ζ = 0`, `zetaKoebeKernel` equals `koebeConvex`. -/
theorem zetaKoebeKernel_zero_param : zetaKoebeKernel 0 = koebeConvex := by ext z; simp

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero

private lemma mul_mem_ball_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ζ * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt (mem_ball_zero_iff.mp hz)

private lemma small_radius_pos_and_mem (ζ : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball (0 : ℂ) r, w ∈ ball (0 : ℂ) 1 ∧ ζ * w ∈ ball (0 : ℂ) 1 := by
  refine ⟨if ζ = 0 then 1 else min 1 ‖ζ‖⁻¹, by by_cases h : ζ = 0 <;> simp [h], fun w hw ↦ ?_⟩
  have hwr : ‖w‖ < if ζ = 0 then 1 else min 1 ‖ζ‖⁻¹ := mem_ball_zero_iff.mp hw
  by_cases hζ0 : ζ = 0
  · subst hζ0; simp only [↓reduceIte] at hwr; exact ⟨mem_ball_zero_iff.mpr hwr, by simp⟩
  · simp only [hζ0, ↓reduceIte, lt_min_iff] at hwr
    refine ⟨mem_ball_zero_iff.mpr hwr.1, ?_⟩
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_lt_mul_of_pos_left hwr.2 (norm_pos_iff.mpr hζ0)).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hζ0))

private lemma radius_ofScalars_pos_of_summable_at {a : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hsum : Summable fun k : ℕ ↦ a k * (s : ℂ) ^ k) :
    ENNReal.ofReal s ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm (hsum.norm.congr ?_)
  intro k; rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le]; rfl

/-- Power series `∑_{n ≥ 0} [n]_ζ z^n = zetaKoebeKernel ζ z` for `z, ζ * z ∈ ball 0 1`. -/
theorem hasSum_zetaKoebeKernel {ζ z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ n * z ^ n) (zetaKoebeKernel ζ z) := by
  have h1z := one_sub_ne_zero_of_mem_ball hz; have h1ζz := one_sub_ne_zero_of_mem_ball hζz
  by_cases hζ1 : ζ = 1
  · subst hζ1; have hrk := hasSum_ruscheweyhKernel 2 hz
    rw [ruscheweyhKernel_apply, show (-(2 : ℝ) : ℂ) = (-2 : ℤ) by norm_num, cpow_intCast, zpow_neg,
      zpow_ofNat, ← div_eq_mul_inv, ← zetaKoebeKernel_one] at hrk
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, QAnalogue.qInt_zero, zero_mul, sub_zero]
    refine hrk.congr_fun fun n ↦ ?_
    have hpoch : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
      induction n with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [QAnalogue.qInt_one_left, hpoch, Nat.factorial_succ, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    push_cast; rfl
  · have hsub : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have hcomb := ((hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).sub
      (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hζz))).mul_left (1 - ζ)⁻¹
    rw [show (1 - ζ)⁻¹ * ((1 - z)⁻¹ - (1 - ζ * z)⁻¹) = zetaKoebeKernel ζ z by
      rw [zetaKoebeKernel_apply]; field_simp [hsub, h1z, h1ζz]; ring] at hcomb
    exact hcomb.congr_fun fun n ↦ by
      rw [QCalculus.qInt_eq_one_sub_pow_div hζ1, mul_pow]; field_simp [hsub]

/-- Power series of `zetaKoebeKernel ζ` on `Metric.ball (0 : ℂ) 1` when `‖ζ‖ ≤ 1`. -/
theorem hasSum_zetaKoebeKernel_of_norm_le_one {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ n * z ^ n) (zetaKoebeKernel ζ z) :=
  hasSum_zetaKoebeKernel hz (mul_mem_ball_of_norm_le_one hζ hz)

/-- Difference-quotient power series of `zetaKoebeKernel ζ` when `ζ ≠ 1`. -/
theorem hasSum_zetaKoebeKernel_div {ζ z : ℂ} (hζ1 : ζ ≠ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (1 - ζ ^ n) / (1 - ζ) * z ^ n) (zetaKoebeKernel ζ z) :=
  (hasSum_zetaKoebeKernel hz hζz).congr_fun fun n ↦ by
    rw [QCalculus.qInt_eq_one_sub_pow_div hζ1]

/-- Exact `n`-th Taylor coefficient `taylorCoeffZero (zetaKoebeKernel ζ) n = QAnalogue.qInt ζ n`. -/
theorem taylorCoeffZero_zetaKoebeKernel (ζ : ℂ) (n : ℕ) :
    taylorCoeffZero (zetaKoebeKernel ζ) n = QAnalogue.qInt ζ n := by
  obtain ⟨r, hr_pos, hmem⟩ := small_radius_pos_and_mem ζ
  have hw₀ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]; linarith
  obtain ⟨hb1, hb2⟩ := hmem _ hw₀
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ (QAnalogue.qInt ζ)).radius :=
    (ENNReal.ofReal_pos.mpr (half_pos hr_pos)).trans_le
      (radius_ofScalars_pos_of_summable_at (half_pos hr_pos)
        (hasSum_zetaKoebeKernel hb1 hb2).summable)
  have hev : zetaKoebeKernel ζ =ᶠ[𝓝 (0 : ℂ)]
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (QAnalogue.qInt ζ) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hr_pos) fun w hw ↦ by
      obtain ⟨h1, h2⟩ := hmem w hw
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hasSum_zetaKoebeKernel h1 h2).tsum_eq.symm
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero (QAnalogue.qInt ζ) hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Vanishing zeroth Taylor coefficient of `zetaKoebeKernel ζ`. -/
theorem taylorCoeffZero_zetaKoebeKernel_zero (ζ : ℂ) :
    taylorCoeffZero (zetaKoebeKernel ζ) 0 = 0 := by
  rw [taylorCoeffZero_zetaKoebeKernel, QAnalogue.qInt_zero]

/-- Positive-index Taylor coefficients of `zetaKoebeKernel ζ`. -/
@[simp] theorem taylorCoeffZero_zetaKoebeKernel_succ (ζ : ℂ) (n : ℕ) :
    taylorCoeffZero (zetaKoebeKernel ζ) (n + 1) = QAnalogue.qInt ζ (n + 1) :=
  taylorCoeffZero_zetaKoebeKernel ζ (n + 1)

private lemma hasDerivAt_zetaKoebeKernel {ζ z : ℂ} (h1z : 1 - z ≠ 0) (h1ζz : 1 - ζ * z ≠ 0) :
    HasDerivAt (zetaKoebeKernel ζ) ((1 - ζ * z ^ 2) / ((1 - ζ * z) * (1 - z)) ^ 2) z := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - ζ * w) (-ζ) z := by
    simpa using ((hasDerivAt_id' z).const_mul ζ).const_sub (1 : ℂ)
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  rw [zetaKoebeKernel_def]
  exact ((hasDerivAt_id' z).fun_div (hd1.fun_mul hd2) (mul_ne_zero h1ζz h1z)).congr_deriv
    (by field_simp [h1ζz, h1z]; ring)

/-- For `‖ζ‖ ≤ 1`, `zetaKoebeKernel ζ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_zetaKoebeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsNormalizedAnalytic (zetaKoebeKernel ζ) := by
  rw [isNormalizedAnalytic_iff]
  have hd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (zetaKoebeKernel ζ) ((1 - ζ * z ^ 2) / ((1 - ζ * z) * (1 - z)) ^ 2) z :=
    fun z hz ↦ hasDerivAt_zetaKoebeKernel (one_sub_ne_zero_of_mem_ball hz)
      (one_sub_ne_zero_of_mem_ball (mul_mem_ball_of_norm_le_one hζ hz))
  exact ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, zetaKoebeKernel_zero ζ,
    by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩

private lemma dslope_zetaKoebeKernel_eq {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dslope (zetaKoebeKernel ζ) 0 z = ((1 - ζ * z) * (1 - z))⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0; rw [(isNormalizedAnalytic_zetaKoebeKernel hζ).dslope_zero]; simp
  · rw [(isNormalizedAnalytic_zetaKoebeKernel hζ).dslope_eq_div hz0, zetaKoebeKernel_apply]
    field_simp [hz0, one_sub_ne_zero_of_mem_ball hz,
      one_sub_ne_zero_of_mem_ball (mul_mem_ball_of_norm_le_one hζ hz)]

/-- Nonvanishing of `dslope (zetaKoebeKernel ζ) 0` on `Metric.ball (0 : ℂ) 1` when `‖ζ‖ ≤ 1`. -/
theorem dslope_zetaKoebeKernel_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope (zetaKoebeKernel ζ) 0 z ≠ 0 := by
  rw [dslope_zetaKoebeKernel_eq hζ hz]
  exact inv_ne_zero (mul_ne_zero (one_sub_ne_zero_of_mem_ball (mul_mem_ball_of_norm_le_one hζ hz))
    (one_sub_ne_zero_of_mem_ball hz))

/-- Closed form of `Complex.logDerivNormalized (zetaKoebeKernel ζ)` on `Metric.ball 0 1` for
`‖ζ‖ ≤ 1`. -/
theorem logDerivNormalized_zetaKoebeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (zetaKoebeKernel ζ) z = 1 + z / (1 - z) + ζ * z / (1 - ζ * z) := by
  have h1z := one_sub_ne_zero_of_mem_ball hz
  have h1ζz := one_sub_ne_zero_of_mem_ball (mul_mem_ball_of_norm_le_one hζ hz)
  rw [(isNormalizedAnalytic_zetaKoebeKernel hζ).logDerivNormalized_eq_deriv_div_dslope hz
      (dslope_zetaKoebeKernel_ne_zero hζ hz),
    (hasDerivAt_zetaKoebeKernel h1z h1ζz).deriv, dslope_zetaKoebeKernel_eq hζ hz]
  field_simp [h1z, h1ζz]; ring

/-- Sharp lower bound
`(1 - ‖ζ‖) / (2 * (1 + ‖ζ‖)) < (Complex.logDerivNormalized (zetaKoebeKernel ζ) z).re` on
`Metric.ball (0 : ℂ) 1` for `‖ζ‖ ≤ 1`. -/
theorem re_logDerivNormalized_zetaKoebeKernel_gt {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖ζ‖) / (2 * (1 + ‖ζ‖)) < (logDerivNormalized (zetaKoebeKernel ζ) z).re := by
  have h1z := one_sub_ne_zero_of_mem_ball hz; have hζz := mul_mem_ball_of_norm_le_one hζ hz
  have h1ζz := one_sub_ne_zero_of_mem_ball hζz
  have hpart : ∀ w : ℂ, 1 - w ≠ 0 → w / (1 - w) = (1 - w)⁻¹ - 1 := fun w hw ↦ by
    field_simp [hw]; ring
  rw [logDerivNormalized_zetaKoebeKernel hζ hz, hpart z h1z, hpart (ζ * z) h1ζz,
    show 1 + ((1 - z)⁻¹ - 1) + ((1 - ζ * z)⁻¹ - 1) = (1 - z)⁻¹ + (1 - ζ * z)⁻¹ - 1 by ring,
    sub_re, add_re, one_re]
  have hlt1 : (1 / 2 : ℝ) < ((1 - z)⁻¹).re := one_half_lt_re_inv_one_sub hz
  have hge2 : (1 + ‖ζ‖)⁻¹ ≤ ((1 - ζ * z)⁻¹).re := by
    have hnorm_le : ‖ζ * z‖ ≤ ‖ζ‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg ζ) (mem_ball_zero_iff.mp hz).le
    exact (inv_anti₀ (by positivity) (by linarith)).trans
      (re_inv_one_sub_ge_inv_one_add_norm (ball_subset_closedBall hζz)
        fun h ↦ h1ζz (sub_eq_zero.mpr h.symm))
  have halg : (1 - ‖ζ‖) / (2 * (1 + ‖ζ‖)) = 1 / 2 + (1 + ‖ζ‖)⁻¹ - 1 := by
    field_simp [show (1 + ‖ζ‖ : ℝ) ≠ 0 by positivity]; ring
  linarith

/-- For `‖ζ‖ ≤ 1`, `zetaKoebeKernel ζ` is starlike of order `(1 - ‖ζ‖) / (2 * (1 + ‖ζ‖))`. -/
theorem isStarlikeOfOrder_zetaKoebeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsStarlikeOfOrder ((1 - ‖ζ‖) / (2 * (1 + ‖ζ‖))) (zetaKoebeKernel ζ) :=
  ⟨isNormalizedHolomorphicOn_ball_iff.mpr (isNormalizedAnalytic_zetaKoebeKernel hζ),
    fun _ hz ↦ dslope_zetaKoebeKernel_ne_zero hζ hz,
    fun _ hz ↦ re_logDerivNormalized_zetaKoebeKernel_gt hζ hz⟩

/-- For `‖ζ‖ ≤ 1`, `zetaKoebeKernel ζ` is starlike of order `0`. -/
theorem isStarlikeOfOrder_zero_zetaKoebeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsStarlikeOfOrder 0 (zetaKoebeKernel ζ) :=
  (isStarlikeOfOrder_zetaKoebeKernel hζ).mono (div_nonneg (sub_nonneg.mpr hζ) (by positivity))

end ZetaKoebeKernel

end Papers.arxiv_2605_18412
