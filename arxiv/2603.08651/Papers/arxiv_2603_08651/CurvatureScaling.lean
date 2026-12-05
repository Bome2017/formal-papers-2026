module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2603_08651.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Curvature Conditioning and Step-Size Scaling of DMD and GEG Updates

This module formalizes Sections 6.1–6.3 of Andrzej Cichocki and Piergiulio Tempesta,
*Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
Learning* (`arXiv:2603.08651v2`), establishing the curvature conditioning contrast between Dual
Mirror Descent (DMD) and Generalized Exponentiated Gradient (GEG) together with their
forward-Euler step-size scaling laws.

## Main declarations

- DMD scalar potential derivatives, curvature, continuity, and multivariate gradient:
  `hasDerivAt_dmdScalarPotential`, `deriv_dmdScalarPotential_of_nonneg`,
  `hasDerivAt_tsallisExp_dmdCurvature`, `deriv_deriv_dmdScalarPotential`,
  `iteratedDeriv_two_dmdScalarPotential`, `dmdCurvature_pos`, `hasFDerivAt_dmdPotential`,
  `hasFDerivAt_dmdPotential_of_mem_stdSimplex`, `differentiableAt_dmdPotential`,
  `continuous_dmdPotential`.
- DMD well-conditioning on the closed simplex:
  `strictMonoOn_dmdCurvature`, `dmdStrongConvexity_eq_one`, `sInf_dmdCurvature_Ioc_eq_one`,
  `strongConvexOn_dmdPotential`, `bregmanDivergence_dmdPotential_ge_half_norm_sq`,
  `dmdSmoothness_eq`, `sSup_dmdCurvature_Ioc_eq`, `dmdSmoothness_pos`, `norm_dmdLink_sub_le`,
  `bregmanDivergence_dmdPotential_le_half_norm_sq`, `dmdConditionNumber_eq`,
  `one_lt_dmdConditionNumber`, `dmdConditionNumber_lt_exp_one`, `dmdConditionNumber_le_exp_one`.
- GEG boundary curvature singularity and unbounded smoothness:
  `continuous_gegScalarPotential`, `continuousOn_gegScalarPotential_Ici`,
  `hasDerivAt_gegScalarPotential`, `hasFDerivAt_gegPotential_of_pos`,
  `hasDerivAt_tsallisLog_gegCurvature`, `deriv_deriv_gegScalarPotential`,
  `strictAntiOn_gegCurvature`, `gegStrongConvexity_eq_one`, `strongConvexOn_gegPotential`,
  `tendsto_gegCurvature_nhdsGT_zero`, `not_bddAbove_gegCurvature_Ioc`,
  `iSup_ennreal_gegCurvature_Ioc_eq_top`, `not_lipschitz_gegLink_posSimplex`.
- DMD and GEG forward-Euler curvature step-size scaling laws:
  `dmdSmoothness_le_exp_one`, `two_div_exp_one_le_two_div_dmdSmoothness`,
  `two_div_dmdSmoothness_le_two`, `dmd_euler_stability_iff`, `sup_gegCurvature_eq_min_rpow_neg`,
  `geg_euler_stability_iff`, `tendsto_gegMaxStepsize_nhdsGT_zero`.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Section 6 (`\label{Sec6}`): `\label{eq:condition_number}`, `\label{lem:DMD_curve}`,
  `\label{thm:DMD_wellcond}`, `\label{eq:54}`, `\label{thm:GEG_illcond}`,
  `\label{prop:DMD_stepsize}`, and `\label{prop:GEG_stepsize}`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology NNReal ENNReal
open Filter Finset Optimization Set

namespace Papers.arxiv_2603_08651

/-! ### 1. DMD Scalar Potential, Local Curvature, and Multivariate Gradient -/

private lemma one_add_one_sub_mul_pos {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    0 < 1 + (1 - q) * w := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hmul : -(1 - q)⁻¹ * (1 - q) < w * (1 - q) := mul_lt_mul_of_pos_right hw h1q
  rw [neg_mul, inv_mul_cancel₀ h1q.ne'] at hmul
  linarith

private lemma neg_inv_one_sub_lt_of_nonneg {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : 0 ≤ w) :
    -(1 - q)⁻¹ < w :=
  (neg_lt_zero.mpr (inv_pos.mpr (sub_pos.mpr hq.2))).trans_le hw

private lemma dmdScalarPotential_eq_of_gt {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    dmdScalarPotential q w = ((1 + (1 - q) * w) ^ ((2 - q) / (1 - q)) - 1) / (2 - q) := by
  rw [dmdScalarPotential_def, max_eq_right (one_add_one_sub_mul_pos hq hw).le]

private lemma tsallisExp_eq_of_gt {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    tsallisExp q w = (1 + (1 - q) * w) ^ (1 - q)⁻¹ := by
  rw [tsallisExp_of_ne_one hq.2.ne, max_eq_right (one_add_one_sub_mul_pos hq hw).le]

/-- For $q \in (0, 1)$ and $w > -(1 - q)^{-1}$, the scalar DMD potential generator
$h_{\mathrm{DMD}, q}$ has derivative $\exp_q(w)$. -/
theorem hasDerivAt_dmdScalarPotential {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    HasDerivAt (dmdScalarPotential q) (tsallisExp q w) w := by
  have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq.2).ne'
  have h2q : (2 - q) ≠ 0 := by linarith [hq.2]
  have hpos : 0 < 1 + (1 - q) * w := one_add_one_sub_mul_pos hq hw
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 + (1 - q) * z) (1 - q) w := by
    simpa using ((hasDerivAt_id w).const_mul (1 - q)).const_add 1
  have hdiv :=
    ((hlin.rpow_const (p := (2 - q) / (1 - q)) (Or.inl hpos.ne')).sub_const 1).div_const (2 - q)
  have hval : (1 - q) * ((2 - q) / (1 - q)) * (1 + (1 - q) * w) ^ ((2 - q) / (1 - q) - 1) /
      (2 - q) = tsallisExp q w := by
    rw [show (2 - q) / (1 - q) - 1 = (1 - q)⁻¹ by field_simp; ring, tsallisExp_eq_of_gt hq hw]
    field_simp
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with z hz
  exact dmdScalarPotential_eq_of_gt hq hz

/-- On $[0, \infty)$, the first derivative of $h_{\mathrm{DMD}, q}$ equals
$(1 + (1 - q) w)^{1/(1 - q)}$ for $q \in (0, 1)$. -/
theorem deriv_dmdScalarPotential_of_nonneg {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : 0 ≤ w) :
    deriv (dmdScalarPotential q) w = (1 + (1 - q) * w) ^ (1 - q)⁻¹ := by
  have hgt := neg_inv_one_sub_lt_of_nonneg hq hw
  rw [(hasDerivAt_dmdScalarPotential hq hgt).deriv, tsallisExp_eq_of_gt hq hgt]

/-- For $q \in (0, 1)$ and $w > -(1 - q)^{-1}$, the Tsallis $q$-exponential $\exp_q$ has
derivative equal to the DMD local curvature $(1 + (1 - q) w)^{q / (1 - q)}$. -/
theorem hasDerivAt_tsallisExp_dmdCurvature {q w : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hw : -(1 - q)⁻¹ < w) :
    HasDerivAt (tsallisExp q) (dmdCurvature q w) w := by
  have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hpos : 0 < 1 + (1 - q) * w := one_add_one_sub_mul_pos hq hw
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 + (1 - q) * z) (1 - q) w := by
    simpa using ((hasDerivAt_id w).const_mul (1 - q)).const_add 1
  have hrpow := hlin.rpow_const (p := (1 - q)⁻¹) (Or.inl hpos.ne')
  have hval : (1 - q) * (1 - q)⁻¹ * (1 + (1 - q) * w) ^ ((1 - q)⁻¹ - 1) = dmdCurvature q w := by
    rw [show (1 - q)⁻¹ - 1 = q / (1 - q) by field_simp; ring, dmdCurvature_def]
    field_simp
  rw [hval] at hrpow
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with z hz
  exact tsallisExp_eq_of_gt hq hz

/-- For $q \in (0, 1)$ and $w > -(1 - q)^{-1}$, the second derivative of $h_{\mathrm{DMD}, q}$
equals `dmdCurvature q w`. -/
theorem deriv_deriv_dmdScalarPotential {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    deriv (deriv (dmdScalarPotential q)) w = dmdCurvature q w := by
  refine ((hasDerivAt_tsallisExp_dmdCurvature hq hw).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hw] with _ hz
  exact (hasDerivAt_dmdScalarPotential hq hz).deriv

/-- Second iterated derivative form of the DMD local curvature identity on
$(-(1 - q)^{-1}, \infty)$. -/
theorem iteratedDeriv_two_dmdScalarPotential {q w : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hw : -(1 - q)⁻¹ < w) :
    iteratedDeriv 2 (dmdScalarPotential q) w = dmdCurvature q w := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_dmdScalarPotential hq hw]

/-- For $q \in (0, 1)$ and $w > -(1 - q)^{-1}$ (in particular all $w \ge 0$), the DMD local
curvature is strictly positive. -/
theorem dmdCurvature_pos {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : -(1 - q)⁻¹ < w) :
    0 < dmdCurvature q w := by
  rw [dmdCurvature_def]
  exact Real.rpow_pos_of_pos (one_add_one_sub_mul_pos hq hw) _

private lemma hasFDerivAt_separablePotential {n : ℕ} {h h' : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hd : ∀ i : Fin n, HasDerivAt h (h' (w i)) (w i)) :
    HasFDerivAt (separablePotential h) (innerSL ℝ (vecLink h' w)) w := by
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, h (z i))
      (∑ i : Fin n, (h' (w i)) • proj i) w :=
    HasFDerivAt.fun_sum fun i _ ↦ (hd i).comp_hasFDerivAt w (proj i).hasFDerivAt
  rw [show separablePotential h = fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, h (z i)
    by ext z; exact separablePotential_def h z]
  convert hsum using 1
  ext v
  simp [proj, PiLp.inner_apply, mul_comm]

/-- Multivariate Fréchet derivative of the separable DMD potential $F_{\mathrm{DMD}, q}$ on
$\{w \in \mathbb{R}^n \mid \forall i,\, w_i > -(1 - q)^{-1}\}$. -/
theorem hasFDerivAt_dmdPotential {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i : Fin n, -(1 - q)⁻¹ < w i) :
    HasFDerivAt (dmdPotential q) (innerSL ℝ (dmdLink q w)) w := by
  rw [show dmdPotential q = separablePotential (dmdScalarPotential q)
    by ext z; exact dmdPotential_def q z, dmdLink_def]
  exact hasFDerivAt_separablePotential fun i ↦ hasDerivAt_dmdScalarPotential hq (hw i)

/-- Every point of the probability simplex lies inside the domain of differentiability of
$F_{\mathrm{DMD}, q}$, where its Fréchet gradient is `dmdLink q w`. -/
theorem hasFDerivAt_dmdPotential_of_mem_stdSimplex {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    HasFDerivAt (dmdPotential q) (innerSL ℝ (dmdLink q w)) w :=
  hasFDerivAt_dmdPotential hq fun i ↦
    neg_inv_one_sub_lt_of_nonneg hq ((Optimization.mem_stdSimplex_iff.mp hw).1 i)

/-- Fréchet differentiability of $F_{\mathrm{DMD}, q}$ on
$\{w \in \mathbb{R}^n \mid \forall i,\, w_i > -(1 - q)^{-1}\}$. -/
theorem differentiableAt_dmdPotential {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i : Fin n, -(1 - q)⁻¹ < w i) :
    DifferentiableAt ℝ (dmdPotential q) w :=
  (hasFDerivAt_dmdPotential hq hw).differentiableAt

/-- Continuity of the separable DMD potential $F_{\mathrm{DMD}, q}$ on $\mathbb{R}^n$ for
$q \in (0, 1)$. -/
theorem continuous_dmdPotential {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Continuous (dmdPotential q : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [show (dmdPotential q : EuclideanSpace ℝ (Fin n) → ℝ) =
    fun z ↦ ∑ i : Fin n, dmdScalarPotential q (z i)
    by ext z; rw [dmdPotential_def, separablePotential_def]]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hscalar : Continuous (dmdScalarPotential q) := by
    rw [show dmdScalarPotential q =
      fun t : ℝ ↦ ((max 0 (1 + (1 - q) * t)) ^ ((2 - q) / (1 - q)) - 1) / (2 - q)
      by ext t; exact dmdScalarPotential_def q t]
    exact (((continuous_const.max (continuous_const.add
      (continuous_const.mul continuous_id))).rpow_const
      fun _ ↦ Or.inr (div_nonneg (by linarith [hq.2]) (sub_pos.mpr hq.2).le)).sub
      continuous_const).div_const _
  exact hscalar.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-! ### 2. DMD Well-Conditioning on the Closed Simplex -/

private lemma mem_Icc_zero_one_of_mem_stdSimplex {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.stdSimplex (Fin n)) (i : Fin n) :
    w i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Optimization.mem_stdSimplex_iff.mp hw with ⟨h0, hsum⟩
  exact ⟨h0 i, (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans_eq hsum⟩

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using sq_le_sq.mp h

private lemma strongConvexOn_separablePotential_of_convexOn_sub_sq {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s) {I : Set ℝ} {h : ℝ → ℝ}
    (hcoord : ∀ w ∈ s, ∀ i : Fin n, w i ∈ I)
    (hconv : ConvexOn ℝ I (fun t : ℝ ↦ h t - (1 / 2 : ℝ) * t ^ 2)) :
    StrongConvexOn s 1 (separablePotential h) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [separablePotential_def, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    show h (a * x i + b * y i) ≤
      a * h (x i) + b * h (y i) - a * b * ((1 / 2 : ℝ) * (x i - y i) ^ 2) by
      have hi := hconv.2 (hcoord x hx i) (hcoord y hy i) ha hb hab
      simp only [smul_eq_mul] at hi
      have halg : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        calc
          a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
              = a * (a + b) * (x i) ^ 2 + b * (a + b) * (y i) ^ 2 -
                  (a * x i + b * y i) ^ 2 := by rw [hab, mul_one, mul_one]
          _ = a * b * (x i - y i) ^ 2 := by ring
      linarith
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

private lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {l u M : ℝ}
    (hd : ∀ z ∈ Set.Icc l u, HasDerivAt f (f' z) z) (hb : ∀ z ∈ Set.Icc l u, |f' z| ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    |f x - f y| ≤ M * |x - y| := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc l u → b ∈ Set.Icc l u → a < b →
      |f b - f a| ≤ M * (b - a) := fun ha hb' hab ↦ by
    have hsub : Set.Icc _ _ ⊆ Set.Icc l u := fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans hb'.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun z hz ↦ (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (hsub (Set.Ioo_subset_Icc_self hz)))
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm, abs_mul,
      abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hb c (hsub (Set.Ioo_subset_Icc_self hc)))
      (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy), abs_sub_comm (f x) (f y)]
    exact haux hx hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact haux hy hx hyx

private lemma norm_vecLink_sub_le_of_coord_lipschitz {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hlip : ∀ a ∈ I, ∀ b ∈ I, |f a - f b| ≤ M * |a - b|)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ∈ I) (hw : ∀ i, w i ∈ I) :
    ‖vecLink f u - vecLink f w‖ ≤ M * ‖u - w‖ := by
  refine le_of_sq_le_sq_of_nonneg (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mul_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hlip (u i) (hu i) (w i) (hw i)) 2

/-- For $q \in (0, 1)$, the DMD local curvature $h''_{\mathrm{DMD}, q}(w)$ is strictly increasing
on $[0, \infty)$. -/
theorem strictMonoOn_dmdCurvature {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrictMonoOn (dmdCurvature q) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [dmdCurvature_def, dmdCurvature_def]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  exact Real.rpow_lt_rpow (by nlinarith [Set.mem_Ici.mp hx]) (by nlinarith) (div_pos hq.1 h1q)

@[simp]
private lemma dmdCurvature_zero (q : ℝ) : dmdCurvature q 0 = 1 := by simp [dmdCurvature_def]

private lemma dmdCurvature_one (q : ℝ) : dmdCurvature q 1 = (2 - q) ^ (q / (1 - q)) := by
  rw [dmdCurvature_def]; ring_nf

/-- On $[0, 1]$, the DMD strong convexity modulus equals $\mu_F = 1$. -/
theorem dmdStrongConvexity_eq_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdStrongConvexity q = 1 := by
  rw [dmdStrongConvexity_def]
  refine IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, dmdCurvature_zero q⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← dmdCurvature_zero q]
  exact (strictMonoOn_dmdCurvature hq).monotoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hw.1) hw.1

/-- The infimum of the DMD local curvature over the half-open interval $(0, 1]$ also equals
$1$. -/
theorem sInf_dmdCurvature_Ioc_eq_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    sInf (dmdCurvature q '' Set.Ioc 0 1) = 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨dmdCurvature q 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [← dmdCurvature_zero q]
    exact ((strictMonoOn_dmdCurvature hq) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hw.1.le) hw.1).le
  · intro b hb
    have hcont : ContinuousAt (dmdCurvature q) 0 := by
      rw [show dmdCurvature q = fun w : ℝ ↦ (1 + (1 - q) * w) ^ (q / (1 - q))
        by ext w; exact dmdCurvature_def q w]
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.rpow_const
        (Or.inl (by norm_num))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (b - 1) (sub_pos.mpr hb)
    set w := min (δ / 2) 1
    have hw_pos : 0 < w := lt_min (half_pos hδ) zero_lt_one
    have hlt := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hw_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [dmdCurvature_zero q, Real.dist_eq] at hlt
    exact ⟨dmdCurvature q w, ⟨w, ⟨hw_pos, min_le_right _ _⟩, rfl⟩,
      by linarith [(abs_lt.mp hlt).2]⟩

/-- For $q \in (0, 1)$, the separable DMD potential $F_{\mathrm{DMD}, q}$ is $1$-strongly convex
on the closed probability simplex $\Delta_n$. -/
theorem strongConvexOn_dmdPotential {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrongConvexOn (Optimization.stdSimplex (Fin n)) 1 (dmdPotential q) := by
  rw [show dmdPotential q = separablePotential (dmdScalarPotential q)
    by ext z; exact dmdPotential_def q z]
  refine strongConvexOn_separablePotential_of_convexOn_sub_sq Optimization.convex_stdSimplex
    (fun w hw i ↦ mem_Icc_zero_one_of_mem_stdSimplex hw i) ?_
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (fun t ht ↦ ((hasDerivAt_dmdScalarPotential hq
      (neg_inv_one_sub_lt_of_nonneg hq ht.1)).continuousAt.sub
      ((continuous_const.mul (continuous_pow 2)).continuousAt)).continuousWithinAt)
    (f' := fun t ↦ tsallisExp q t - t) (f'' := fun t ↦ dmdCurvature q t - 1)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) t t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      exact ((hasDerivAt_dmdScalarPotential hq
        (neg_inv_one_sub_lt_of_nonneg hq ht.1.le)).sub hsq).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((hasDerivAt_tsallisExp_dmdCurvature hq
        (neg_inv_one_sub_lt_of_nonneg hq ht.1.le)).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hge := ((strictMonoOn_dmdCurvature hq) (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr ht.1.le) ht.1).le
      rw [dmdCurvature_zero] at hge
      linarith)

/-- Quadratic Bregman lower bound for the $1$-strongly convex DMD potential on $\Delta_n$. -/
theorem bregmanDivergence_dmdPotential_ge_half_norm_sq {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Optimization.stdSimplex (Fin n))
    (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    (1 / 2 : ℝ) * ‖u - w‖ ^ 2 ≤ bregmanDivergence (dmdPotential q) u w :=
  Optimization.bregmanDivergence_ge_half_mul_norm_sq (strongConvexOn_dmdPotential hq) hu hw
    (hasFDerivAt_dmdPotential_of_mem_stdSimplex hq hw).differentiableAt

/-- On $[0, 1]$, the DMD global smoothness constant equals $L_F = (2 - q)^{q / (1 - q)}$. -/
theorem dmdSmoothness_eq {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdSmoothness q = (2 - q) ^ (q / (1 - q)) := by
  rw [dmdSmoothness_def]
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, dmdCurvature_one q⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← dmdCurvature_one q]
  exact (strictMonoOn_dmdCurvature hq).monotoneOn (Set.mem_Ici.mpr hw.1)
    (Set.mem_Ici.mpr zero_le_one) hw.2

/-- The supremum of the DMD local curvature over $(0, 1]$ equals $(2 - q)^{q / (1 - q)}$. -/
theorem sSup_dmdCurvature_Ioc_eq {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    sSup (dmdCurvature q '' Set.Ioc 0 1) = (2 - q) ^ (q / (1 - q)) := by
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, dmdCurvature_one q⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← dmdCurvature_one q]
  exact (strictMonoOn_dmdCurvature hq).monotoneOn (Set.mem_Ici.mpr hw.1.le)
    (Set.mem_Ici.mpr zero_le_one) hw.2

/-- For $q \in (0, 1)$, the DMD global smoothness constant is strictly positive. -/
theorem dmdSmoothness_pos {q : ℝ} (hq : q ∈ Set.Ioo 0 1) : 0 < dmdSmoothness q := by
  rw [dmdSmoothness_eq hq]
  exact Real.rpow_pos_of_pos (by linarith [hq.2]) _

/-- Global Lipschitz continuity of the DMD gradient map `dmdLink q` over $\Delta_n$ with constant
`dmdSmoothness q`. -/
theorem norm_dmdLink_sub_le {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Optimization.stdSimplex (Fin n))
    (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    ‖dmdLink q u - dmdLink q w‖ ≤ dmdSmoothness q * ‖u - w‖ := by
  rw [dmdLink_def, dmdLink_def]
  refine norm_vecLink_sub_le_of_coord_lipschitz (I := Set.Icc 0 1) (dmdSmoothness_pos hq).le
    (fun a ha b hb ↦ abs_sub_le_of_hasDerivAt_le
      (fun z hz ↦ hasDerivAt_tsallisExp_dmdCurvature hq (neg_inv_one_sub_lt_of_nonneg hq hz.1))
      (fun z hz ↦ by
        rw [abs_of_pos (dmdCurvature_pos hq (neg_inv_one_sub_lt_of_nonneg hq hz.1)),
          dmdSmoothness_eq hq, ← dmdCurvature_one q]
        exact (strictMonoOn_dmdCurvature hq).monotoneOn (Set.mem_Ici.mpr hz.1)
          (Set.mem_Ici.mpr zero_le_one) hz.2) ha hb)
    (mem_Icc_zero_one_of_mem_stdSimplex hu) (mem_Icc_zero_one_of_mem_stdSimplex hw)

/-- Quadratic Bregman smoothness upper bound for the DMD potential on $\Delta_n$. -/
theorem bregmanDivergence_dmdPotential_le_half_norm_sq {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Optimization.stdSimplex (Fin n))
    (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    bregmanDivergence (dmdPotential q) u w ≤ (dmdSmoothness q / 2) * ‖u - w‖ ^ 2 := by
  have hdesc := le_add_fderiv_add_div_two Optimization.convex_stdSimplex
    (f := dmdPotential q) (f' := fun z ↦ innerSL ℝ (dmdLink q z))
    (fun z hz ↦ (hasFDerivAt_dmdPotential_of_mem_stdSimplex hq hz).hasFDerivWithinAt)
    (fun x hx y hy ↦ by
      rw [← map_sub, innerSL_apply_norm]
      exact norm_dmdLink_sub_le hq hx hy) hu hw
  rw [(hasFDerivAt_dmdPotential_of_mem_stdSimplex hq hw).bregmanDivergence_eq]
  linarith

/-- For $q \in (0, 1)$, the DMD condition number equals $\kappa_F = (2 - q)^{q / (1 - q)}$. -/
theorem dmdConditionNumber_eq {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdConditionNumber q = (2 - q) ^ (q / (1 - q)) := by
  rw [dmdConditionNumber_def, dmdSmoothness_eq hq, dmdStrongConvexity_eq_one hq, div_one]

/-- For $q \in (0, 1)$, the DMD condition number satisfies $1 < \kappa_F$. -/
theorem one_lt_dmdConditionNumber {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    1 < dmdConditionNumber q := by
  rw [dmdConditionNumber_eq hq]
  exact Real.one_lt_rpow (by linarith [hq.2]) (div_pos hq.1 (sub_pos.mpr hq.2))

/-- For all $q \in (0, 1)$, the DMD condition number is strictly bounded above by $e$. -/
theorem dmdConditionNumber_lt_exp_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdConditionNumber q < Real.exp 1 := by
  rw [dmdConditionNumber_eq hq]
  set t := 1 - q
  have ht0 : 0 < t := sub_pos.mpr hq.2
  rw [show 2 - q = 1 + t by ring, show q / (1 - q) = (1 - t) / t by change q / t = _; ring,
    Real.rpow_def_of_pos (by linarith : 0 < 1 + t)]
  refine Real.exp_lt_exp.mpr ?_
  rw [show Real.log (1 + t) * ((1 - t) / t) = Real.log (1 + t) * (1 - t) / t by ring,
    div_lt_iff₀ ht0, one_mul]
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
  nlinarith [mul_pos hlog_pos ht0]

/-- Uniform condition number bound $\kappa_F \le e$ for DMD over $q \in (0, 1)$. -/
theorem dmdConditionNumber_le_exp_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdConditionNumber q ≤ Real.exp 1 :=
  (dmdConditionNumber_lt_exp_one hq).le

/-! ### 3. GEG Boundary Singularity and Unbounded Smoothness -/

/-- For $q \in (0, 1)$, the scalar GEG potential generator $h_{\mathrm{GEG}, q}$ is continuous on
all of $\mathbb{R}$. -/
theorem continuous_gegScalarPotential {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Continuous (gegScalarPotential q) := by
  rw [show gegScalarPotential q =
    fun w : ℝ ↦ ((max 0 w) ^ (2 - q) - (2 - q) * w + (1 - q)) / ((1 - q) * (2 - q))
    by ext w; exact gegScalarPotential_def q w]
  have hrpow : Continuous fun w : ℝ ↦ (max 0 w) ^ (2 - q) :=
    (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith [hq.2])
  exact ((hrpow.sub (continuous_const.mul continuous_id)).add continuous_const).div_const _

/-- Continuity of $h_{\mathrm{GEG}, q}$ on $[0, \infty)$ for $q \in (0, 1)$. -/
theorem continuousOn_gegScalarPotential_Ici {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ContinuousOn (gegScalarPotential q) (Set.Ici 0) :=
  (continuous_gegScalarPotential hq).continuousOn

/-- For $q \in (0, 1)$ and $w > 0$, the scalar GEG potential generator has derivative
$\log_q(w)$. -/
theorem hasDerivAt_gegScalarPotential {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : 0 < w) :
    HasDerivAt (gegScalarPotential q) (tsallisLog q w) w := by
  have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq.2).ne'
  have h2q : (2 - q) ≠ 0 := by linarith [hq.2]
  have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (2 - q)) ((2 - q) * w ^ (2 - q - 1)) w := by
    simpa using (hasDerivAt_id w).rpow_const (p := 2 - q) (Or.inl hw.ne')
  have hlin : HasDerivAt (fun z : ℝ ↦ (2 - q) * z) (2 - q) w := by
    simpa using (hasDerivAt_id w).const_mul (2 - q)
  have hdiv := (((hrpow.fun_sub hlin).add_const (1 - q)).div_const ((1 - q) * (2 - q)))
  have hval : ((2 - q) * w ^ (2 - q - 1) - (2 - q)) / ((1 - q) * (2 - q)) = tsallisLog q w := by
    rw [show 2 - q - 1 = 1 - q by ring, tsallisLog_of_ne_one hq.2.ne]; field_simp
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with z hz
  rw [gegScalarPotential_def, max_eq_right hz.le]

/-- Multivariate Fréchet derivative of the separable GEG potential $F_{\mathrm{GEG}, q}$ at any
strictly positive vector $w \in (0, \infty)^n$. -/
theorem hasFDerivAt_gegPotential_of_pos {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    HasFDerivAt (gegPotential q) (innerSL ℝ (gegLink q w)) w := by
  rw [show gegPotential q = separablePotential (gegScalarPotential q)
    by ext z; exact gegPotential_def q z, gegLink_def]
  exact hasFDerivAt_separablePotential fun i ↦ hasDerivAt_gegScalarPotential hq (hw i)

/-- For $q \in (0, 1)$ and $w > 0$, the Tsallis $q$-logarithm has derivative equal to the GEG
local curvature $w^{-q}$. -/
theorem hasDerivAt_tsallisLog_gegCurvature {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : 0 < w) :
    HasDerivAt (tsallisLog q) (gegCurvature q w) w := by
  have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq.2).ne'
  rw [show tsallisLog q = fun z : ℝ ↦ (z ^ (1 - q) - 1) / (1 - q)
    by ext z; exact tsallisLog_of_ne_one hq.2.ne z]
  have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (1 - q)) ((1 - q) * w ^ (1 - q - 1)) w := by
    simpa using (hasDerivAt_id w).rpow_const (p := 1 - q) (Or.inl hw.ne')
  have hdiv := (hrpow.sub_const 1).div_const (1 - q)
  have hval : (1 - q) * w ^ (1 - q - 1) / (1 - q) = gegCurvature q w := by
    rw [show 1 - q - 1 = -q by ring, gegCurvature_def]; field_simp
  rwa [hval] at hdiv

/-- Second derivative identity $h''_{\mathrm{GEG}, q}(w) = w^{-q}$ for $q \in (0, 1)$ and
$w > 0$. -/
theorem deriv_deriv_gegScalarPotential {q w : ℝ} (hq : q ∈ Set.Ioo 0 1) (hw : 0 < w) :
    deriv (deriv (gegScalarPotential q)) w = gegCurvature q w := by
  refine ((hasDerivAt_tsallisLog_gegCurvature hq hw).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hw] with _ hz
  exact (hasDerivAt_gegScalarPotential hq hz).deriv

/-- For $q \in (0, 1)$, the GEG local curvature $w^{-q}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_gegCurvature {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrictAntiOn (gegCurvature q) (Set.Ioi 0) := by
  intro x hx _ _ hxy
  rw [gegCurvature_def, gegCurvature_def]
  exact Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.mp hx) hxy (neg_lt_zero.mpr hq.1)

@[simp]
private lemma gegCurvature_one (q : ℝ) : gegCurvature q 1 = 1 := by simp [gegCurvature_def]

/-- On $(0, 1]$, the GEG strong convexity modulus equals $\mu_F = 1$. -/
theorem gegStrongConvexity_eq_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    gegStrongConvexity q = 1 := by
  rw [gegStrongConvexity_def]
  refine IsLeast.csInf_eq ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, gegCurvature_one q⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← gegCurvature_one q]
  exact (strictAntiOn_gegCurvature hq).antitoneOn hw.1 zero_lt_one hw.2

/-- For $q \in (0, 1)$, the separable GEG potential $F_{\mathrm{GEG}, q}$ is $1$-strongly convex
on the closed probability simplex $\Delta_n$. -/
theorem strongConvexOn_gegPotential {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrongConvexOn (Optimization.stdSimplex (Fin n)) 1 (gegPotential q) := by
  rw [show gegPotential q = separablePotential (gegScalarPotential q)
    by ext z; exact gegPotential_def q z]
  refine strongConvexOn_separablePotential_of_convexOn_sub_sq Optimization.convex_stdSimplex
    (fun w hw i ↦ mem_Icc_zero_one_of_mem_stdSimplex hw i) ?_
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    ((continuous_gegScalarPotential hq).continuousOn.sub
      (continuousOn_const.mul (continuous_pow 2).continuousOn))
    (f' := fun t ↦ tsallisLog q t - t) (f'' := fun t ↦ gegCurvature q t - 1)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) t t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      exact ((hasDerivAt_gegScalarPotential hq ht.1).sub hsq).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((hasDerivAt_tsallisLog_gegCurvature hq ht.1).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hge := (strictAntiOn_gegCurvature hq).antitoneOn ht.1 zero_lt_one ht.2.le
      rw [gegCurvature_one] at hge
      linarith)

/-- Boundary curvature divergence: for $q \in (0, 1)$,
$h''_{\mathrm{GEG}, q}(w) = w^{-q} \to +\infty$ as $w \to 0^+$. -/
theorem tendsto_gegCurvature_nhdsGT_zero {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Filter.Tendsto (gegCurvature q) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [show gegCurvature q = fun w : ℝ ↦ w ^ (-q) by ext w; exact gegCurvature_def q w]
  exact tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq.1)

/-- The GEG local curvature image over $(0, 1]$ is unbounded above in $\mathbb{R}$. -/
theorem not_bddAbove_gegCurvature_Ioc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ¬ BddAbove (gegCurvature q '' Set.Ioc 0 1) := by
  rintro ⟨M, hM⟩
  obtain ⟨w, hw_gt, hw_mem⟩ :=
    (((tendsto_gegCurvature_nhdsGT_zero hq).eventually_gt_atTop M).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  linarith [hM ⟨w, ⟨hw_mem.1, hw_mem.2.le⟩, rfl⟩]

/-- In $[0, \infty]$, the supremum of the GEG local curvature over $(0, 1]$ equals $+\infty$. -/
theorem iSup_ennreal_gegCurvature_Ioc_eq_top {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    (⨆ w ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (gegCurvature q w)) = ⊤ := by
  set S := ⨆ w ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (gegCurvature q w)
  by_contra hne
  obtain ⟨w, hw_gt, hw_mem⟩ :=
    (((tendsto_gegCurvature_nhdsGT_zero hq).eventually_gt_atTop (S.toReal + 1)).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hw_Ioc : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw_mem.1, hw_mem.2.le⟩
  have hlt : S < ENNReal.ofReal (gegCurvature q w) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
  exact lt_irrefl S (hlt.trans_le (le_biSup (fun z ↦ ENNReal.ofReal (gegCurvature q z)) hw_Ioc))

/-- Multivariate non-Lipschitzness of the GEG link map $\mathbf{f}_{\mathrm{GEG}, q}$ on the
strictly positive simplex $\{w \in \Delta_{n+2} \mid \forall i,\, w_i > 0\}$. -/
theorem not_lipschitz_gegLink_posSimplex {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (L : ℝ) :
    ∃ u w : EuclideanSpace ℝ (Fin (n + 2)),
      u ∈ Optimization.stdSimplex (Fin (n + 2)) ∧ (∀ i, 0 < u i) ∧
      w ∈ Optimization.stdSimplex (Fin (n + 2)) ∧ (∀ i, 0 < w i) ∧
      L * ‖u - w‖ < ‖gegLink q u - gegLink q w‖ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  set C := (2 ^ (1 - q) - 1) / (1 - q)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two h1q)) h1q
  obtain ⟨ε, hε_gt, hε_mem⟩ :=
    (((tendsto_gegCurvature_nhdsGT_zero hq).eventually_gt_atTop
      ((max L 0 * Real.sqrt 2 + 1) / C)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  have hε0 : 0 < ε := hε_mem.1
  have hε8 : ε < 1 / 8 := hε_mem.2
  set r : ℝ := 1 / (2 * (n + 1 : ℝ))
  have hr_pos : 0 < r := by positivity
  set S : ℝ := (n : ℝ) * r
  have hS_lt : S < 1 / 2 := by
    have hn : (n : ℝ) < n + 1 := by linarith
    calc
      (n : ℝ) * (1 / (2 * (n + 1 : ℝ))) = (n : ℝ) / (2 * (n + 1 : ℝ)) := by ring
      _ < (n + 1 : ℝ) / (2 * (n + 1 : ℝ)) := div_lt_div_of_pos_right hn (by positivity)
      _ = 1 / 2 := by field_simp
  let mkPt (a : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
    WithLp.toLp 2 (Fin.cons a (Fin.cons (1 - S - a) (fun _ : Fin n ↦ r)))
  have hpos : ∀ {a : ℝ}, 0 < a → a < 1 / 4 → ∀ i, 0 < mkPt a i := fun ha0 ha4 i ↦ by
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) i
    · simpa [mkPt] using ha0
    · simp only [mkPt, Fin.cons_succ, Fin.cons_zero]; linarith
    · simpa [mkPt] using hr_pos
  have hmem : ∀ {a : ℝ}, 0 < a → a < 1 / 4 → mkPt a ∈ Optimization.stdSimplex (Fin (n + 2)) :=
    fun ha0 ha4 ↦ Optimization.mem_stdSimplex_iff.mpr ⟨fun i ↦ (hpos ha0 ha4 i).le, by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [mkPt, S]; ring⟩
  let u := mkPt (2 * ε)
  let w := mkPt ε
  have hnorm_uw : ‖u - w‖ = Real.sqrt 2 * ε := by
    have hsq : ‖u - w‖ ^ 2 = (Real.sqrt 2 * ε) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, mul_pow,
        Real.sq_sqrt zero_le_two]
      simp [u, w, mkPt]
      ring
    exact (le_antisymm (le_of_sq_le_sq_of_nonneg (norm_nonneg _) (by positivity) hsq.le)
      (le_of_sq_le_sq_of_nonneg (by positivity) (norm_nonneg _) hsq.ge))
  have hcoord0 : C * gegCurvature q ε * ε ≤ ‖gegLink q u - gegLink q w‖ := by
    have hle_norm : |(gegLink q u - gegLink q w) 0| ≤ ‖gegLink q u - gegLink q w‖ :=
      le_of_sq_le_sq_of_nonneg (abs_nonneg _) (norm_nonneg _) (by
        rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0))
    have hdiff0 : (gegLink q u - gegLink q w) 0 = C * gegCurvature q ε * ε := by
      simp only [PiLp.sub_apply, gegLink_apply, u, w, mkPt, Fin.cons_zero,
        tsallisLog_of_ne_one hq.2.ne, gegCurvature_def, C]
      rw [Real.mul_rpow zero_le_two hε0.le, show 1 - q = -q + 1 by ring,
        Real.rpow_add hε0, Real.rpow_one]
      ring
    have hg_pos : 0 < gegCurvature q ε := by
      rw [gegCurvature_def]; exact Real.rpow_pos_of_pos hε0 _
    rwa [hdiff0, abs_of_pos (by positivity)] at hle_norm
  refine ⟨u, w, hmem (by linarith) (by linarith), hpos (by linarith) (by linarith),
    hmem hε0 (by linarith), hpos hε0 (by linarith), ?_⟩
  rw [hnorm_uw]
  have hCM : max L 0 * Real.sqrt 2 + 1 < gegCurvature q ε * C := (div_lt_iff₀ hC_pos).mp hε_gt
  have hL_le : L * (Real.sqrt 2 * ε) ≤ max L 0 * (Real.sqrt 2 * ε) :=
    mul_le_mul_of_nonneg_right (le_max_left L 0) (mul_nonneg (Real.sqrt_nonneg 2) hε0.le)
  nlinarith

/-! ### 4. Step-Size Scaling Laws and Forward-Euler Curvature Stability -/

/-- The DMD global smoothness constant satisfies $L_F \le e$ for all $q \in (0, 1)$. -/
theorem dmdSmoothness_le_exp_one {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    dmdSmoothness q ≤ Real.exp 1 := by
  rw [dmdSmoothness_eq hq, ← dmdConditionNumber_eq hq]
  exact dmdConditionNumber_le_exp_one hq

/-- Lower bound $2 / e \le 2 / L_F$ on the maximal DMD curvature-stable step size. -/
theorem two_div_exp_one_le_two_div_dmdSmoothness {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    2 / Real.exp 1 ≤ 2 / dmdSmoothness q :=
  div_le_div_of_nonneg_left zero_le_two (dmdSmoothness_pos hq) (dmdSmoothness_le_exp_one hq)

/-- Upper bound $2 / L_F \le 2$ on the maximal DMD curvature-stable step size. -/
theorem two_div_dmdSmoothness_le_two {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    2 / dmdSmoothness q ≤ 2 := by
  have h1 : 1 < dmdSmoothness q := by
    rw [dmdSmoothness_eq hq, ← dmdConditionNumber_eq hq]; exact one_lt_dmdConditionNumber hq
  rw [div_le_iff₀ (dmdSmoothness_pos hq)]; linarith

/-- Forward-Euler scalar curvature stability equivalence for DMD across $[0, 1]$: for
$\eta \ge 0$, $|1 - \eta h''_{\mathrm{DMD}, q}(w)| \le 1$ holds for all $w \in [0, 1]$ if and only
if $\eta \le 2 / (2 - q)^{q / (1 - q)}$. -/
theorem dmd_euler_stability_iff {q η : ℝ} (hq : q ∈ Set.Ioo 0 1) (hη : 0 ≤ η) :
    (∀ w ∈ Set.Icc (0 : ℝ) 1, |1 - η * dmdCurvature q w| ≤ 1) ↔
      η ≤ 2 / (2 - q) ^ (q / (1 - q)) := by
  have hL_pos : 0 < (2 - q) ^ (q / (1 - q)) := Real.rpow_pos_of_pos (by linarith [hq.2]) _
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · have h1 := abs_le.mp (h 1 ⟨zero_le_one, le_rfl⟩)
    rw [dmdCurvature_one q] at h1
    rw [le_div_iff₀ hL_pos]; linarith
  · have hc_pos := dmdCurvature_pos hq (neg_inv_one_sub_lt_of_nonneg hq hw.1)
    have hc_le : dmdCurvature q w ≤ (2 - q) ^ (q / (1 - q)) := by
      rw [← dmdCurvature_one q]
      exact (strictMonoOn_dmdCurvature hq).monotoneOn (Set.mem_Ici.mpr hw.1)
        (Set.mem_Ici.mpr zero_le_one) hw.2
    have hmul : η * dmdCurvature q w ≤ 2 :=
      (mul_le_mul_of_nonneg_left hc_le hη).trans ((le_div_iff₀ hL_pos).mp h)
    exact abs_le.mpr ⟨by linarith, by nlinarith⟩

/-- At any strictly positive iterate $w \in (0, \infty)^{n+1}$, the maximal coordinatewise GEG
curvature equals $(\min_i w_i)^{-q}$. -/
theorem sup_gegCurvature_eq_min_rpow_neg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ∀ i, 0 < w i) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ gegCurvature q (w i)) =
      (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i)) ^ (-q) := by
  set wMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i)
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  obtain ⟨i0, hi0_mem, hi0_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ w i)
  have hi0_wMin : wMin = w i0 := hi0_eq
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · rw [← gegCurvature_def q wMin]
    exact (strictAntiOn_gegCurvature hq).antitoneOn hwMin_pos (hw i)
      (Finset.inf'_le (fun j ↦ w j) (Finset.mem_univ i))
  · rw [hi0_wMin, ← gegCurvature_def q (w i0)]
    exact Finset.le_sup' (fun i ↦ gegCurvature q (w i)) hi0_mem

/-- Coordinatewise forward-Euler curvature stability equivalence for GEG at a positive iterate
$w \in (0, \infty)^{n+1}$: for $\eta \ge 0$, $|1 - \eta h''_{\mathrm{GEG}, q}(w_i)| \le 1$ holds
for all coordinates $i$ if and only if $\eta \le 2 (\min_i w_i)^q$. -/
theorem geg_euler_stability_iff {n : ℕ} {q η : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ∀ i, 0 < w i) (hη : 0 ≤ η) :
    (∀ i : Fin (n + 1), |1 - η * gegCurvature q (w i)| ≤ 1) ↔
      η ≤ 2 * (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i)) ^ q := by
  set wMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i)
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hprod : wMin ^ (-q) * wMin ^ q = 1 := by
    rw [← Real.rpow_add hwMin_pos, neg_add_cancel, Real.rpow_zero]
  obtain ⟨i0, _, hi0_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ w i)
  have hi0_wMin : wMin = w i0 := hi0_eq
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := abs_le.mp (h i0)
    rw [gegCurvature_def, ← hi0_wMin] at h0
    have hmul := mul_le_mul_of_nonneg_right (by linarith : η * wMin ^ (-q) ≤ 2)
      (Real.rpow_pos_of_pos hwMin_pos q).le
    rwa [mul_assoc, hprod, mul_one] at hmul
  · have hc_pos : 0 < gegCurvature q (w i) := by
      rw [gegCurvature_def]; exact Real.rpow_pos_of_pos (hw i) _
    have hc_le : gegCurvature q (w i) ≤ wMin ^ (-q) := by
      rw [← gegCurvature_def q wMin]
      exact (strictAntiOn_gegCurvature hq).antitoneOn hwMin_pos (hw i)
        (Finset.inf'_le (fun j ↦ w j) (Finset.mem_univ i))
    have hmul : η * gegCurvature q (w i) ≤ 2 := by
      calc
        η * gegCurvature q (w i) ≤ η * wMin ^ (-q) := mul_le_mul_of_nonneg_left hc_le hη
        _ ≤ (2 * wMin ^ q) * wMin ^ (-q) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hwMin_pos (-q)).le
        _ = 2 * (wMin ^ (-q) * wMin ^ q) := by ring
        _ = 2 := by rw [hprod, mul_one]
    exact abs_le.mpr ⟨by linarith, by nlinarith⟩

/-- As the smallest active weight $w_{\min} \to 0^+$, the maximal curvature-stable GEG step size
$2 w_{\min}^q$ shrinks to $0$. -/
theorem tendsto_gegMaxStepsize_nhdsGT_zero {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun wMin : ℝ ↦ 2 * wMin ^ q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Continuous (fun wMin : ℝ ↦ 2 * wMin ^ q) :=
    continuous_const.mul (Real.continuous_rpow_const hq.1.le)
  have hlim := hcont.tendsto 0
  rw [Real.zero_rpow hq.1.ne', mul_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2603_08651
