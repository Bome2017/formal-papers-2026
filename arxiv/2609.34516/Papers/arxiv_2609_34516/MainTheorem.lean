module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34516.ExtremalFunctions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extremal Functions for `\lambda_3(3, 0, 2, \infty)` and Proof of Theorem 1.1

This module completes Section 3 (Step 3) and proves Theorem 1.1 of
Jleli--Samet (`arXiv:2609.34516v1`):

1. **Riesz kernel `\sigma_x` on `(0, 1)` (`\eqref{eq:max-norm-sigma}`)**:
   For `x \in [0, 1]`, `\sigma_x = (I - \widetilde{\Pi}_2)((x - \cdot)_+^2 / 2)` satisfies
   `\|\sigma_x\|_{L^2(0, 1)}^2 = x^5(1 - x)^5 / 20`, hence
   `\|\sigma_x\|_{L^2(0, 1)} \le \frac{1}{64\sqrt{5}}` with equality if and only if `x = 1/2`.
2. **Sharp constant and extremal characterization for `\lambda_3(3, 0, 2, \infty)`**:
   `\lambda_3(3, 0, 2, \infty) = \frac{1}{64\sqrt{5}}` (`\eqref{eq:constant-WatanabeEtAl}`), and the
   extremal functions for `\lambda_3(3, 0, 2, \infty)` are precisely the nonzero scalar multiples
   of `U_*`.
3. **Theorem 1.1**:
   `\lambda_3(3, 1, 2, 1) = \frac{1}{32\sqrt{5}}`, the families of extremal functions for
   `\lambda_3(3, 1, 2, 1)` and `\lambda_3(3, 0, 2, \infty)` coincide up to multiplication by a
   nonzero constant, and every such extremal function is symmetric about `x = 1/2`.

## Main declarations

* `Papers.arxiv_2609_34516.poly2Submodule01`, `Papers.arxiv_2609_34516.projPoly2_01`,
  `Papers.arxiv_2609_34516.orthProjPoly2_01`: `\widetilde{\mathcal{P}}_2` and
  `\widetilde{\Pi}_2` on `L^2(0, 1)`.
* `Papers.arxiv_2609_34516.sigmaKernel`,
  `Papers.arxiv_2609_34516.norm_sq_sigmaKernel_eq`,
  `Papers.arxiv_2609_34516.norm_sigmaKernel_le`,
  `Papers.arxiv_2609_34516.norm_sigmaKernel_eq_iff`: Riesz kernel `\sigma_x` and sharp norm
  bound (`\eqref{eq:max-norm-sigma}`).
* `Papers.arxiv_2609_34516.lambda3_3_0_2_top_eq`,
  `Papers.arxiv_2609_34516.isExtremalLambda3_3_0_2_top_iff`: sharp constant and extremal
  characterization for `\lambda_3(3, 0, 2, \infty)`.
* `Papers.arxiv_2609_34516.main_theorem`: Theorem 1.1.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * Section 3, Step 3 (`\eqref{eq:equality-norms-U-star}`--`\eqref{eq:max-norm-sigma}`):
    `poly2Submodule01`, `sigmaKernel`, `norm_sq_sigmaKernel_eq`, `norm_sigmaKernel_le`,
    `norm_sigmaKernel_eq_iff`, `lambda3_3_0_2_top_eq`, `isExtremalLambda3_3_0_2_top_iff`.
  * Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:sharp-cst}`): `main_theorem`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooMain :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooM11Main :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

/-! ### Quadratic polynomial subspace `\widetilde{\mathcal{P}}_2` on `L^2(0, 1)` -/

/-- Real quadratic polynomial `s \mapsto a + b s + c s^2` on `(0, 1)`. -/
def poly2Fn01 (a b c s : ℝ) : ℝ := a + b * s + c * s ^ 2

theorem memLp_poly2Fn01 (a b c : ℝ) :
    MemLp (poly2Fn01 a b c) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound
    (by unfold poly2Fn01; fun_prop : Continuous (poly2Fn01 a b c)).aestronglyMeasurable
    (|a| + |b| + |c|) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦ ?_))
  rw [Real.norm_eq_abs]
  have hs0 : 0 ≤ s := (mem_Ioo.1 hs).1.le
  have hs1 : s ≤ 1 := (mem_Ioo.1 hs).2.le
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  calc |poly2Fn01 a b c s|
      = |a + b * s + c * s ^ 2| := rfl
    _ ≤ |a + b * s| + |c * s ^ 2| := abs_add_le _ _
    _ ≤ |a| + |b * s| + |c * s ^ 2| := by gcongr; exact abs_add_le _ _
    _ = |a| + |b| * |s| + |c| * |s ^ 2| := by rw [abs_mul, abs_mul]
    _ = |a| + |b| * s + |c| * s ^ 2 := by
        rw [abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg s)]
    _ ≤ |a| + |b| * 1 + |c| * 1 := by gcongr
    _ = |a| + |b| + |c| := by ring

/-- Quadratic polynomial `a + b s + c s^2` viewed as an element of `L^2(0, 1)`. -/
def poly2Lp01 (a b c : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_poly2Fn01 a b c).toLp (poly2Fn01 a b c)

theorem poly2Lp01_coeFn_ae (a b c : ℝ) :
    (poly2Lp01 a b c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] poly2Fn01 a b c :=
  (memLp_poly2Fn01 a b c).coeFn_toLp

/-- The quadratic polynomial subspace `\widetilde{\mathcal{P}}_2 = \mathrm{span}\{1, s, s^2\}`
of `L^2(0, 1)`. -/
def poly2Submodule01 : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  Submodule.span ℝ {poly2Lp01 1 0 0, poly2Lp01 0 1 0, poly2Lp01 0 0 1}

theorem poly2Lp01_mem_poly2Submodule01 (a b c : ℝ) :
    poly2Lp01 a b c ∈ poly2Submodule01 := by
  have hlin : poly2Lp01 a b c =
      a • poly2Lp01 1 0 0 + b • poly2Lp01 0 1 0 + c • poly2Lp01 0 0 1 := by
    apply Lp.ext
    filter_upwards [poly2Lp01_coeFn_ae a b c,
      Lp.coeFn_add (a • poly2Lp01 1 0 0 + b • poly2Lp01 0 1 0) (c • poly2Lp01 0 0 1),
      Lp.coeFn_add (a • poly2Lp01 1 0 0) (b • poly2Lp01 0 1 0),
      Lp.coeFn_smul a (poly2Lp01 1 0 0), Lp.coeFn_smul b (poly2Lp01 0 1 0),
      Lp.coeFn_smul c (poly2Lp01 0 0 1),
      poly2Lp01_coeFn_ae 1 0 0, poly2Lp01_coeFn_ae 0 1 0, poly2Lp01_coeFn_ae 0 0 1] with
      s h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply,
      h6, Pi.smul_apply, h7, h8, h9]
    simp only [poly2Fn01, smul_eq_mul]
    ring
  rw [hlin]
  have h0 : poly2Lp01 1 0 0 ∈ poly2Submodule01 := Submodule.subset_span (by simp)
  have h1 : poly2Lp01 0 1 0 ∈ poly2Submodule01 := Submodule.subset_span (by simp)
  have h2 : poly2Lp01 0 0 1 ∈ poly2Submodule01 := Submodule.subset_span (by simp)
  exact add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)

local instance instFiniteDimensionalPoly2Submodule01 :
    FiniteDimensional ℝ poly2Submodule01 :=
  FiniteDimensional.span_of_finite ℝ (by simp)

/-- Orthogonal projection `\widetilde{\Pi}_2 : L^2(0, 1) \toL[\mathbb{R}] L^2(0, 1)` onto
`\widetilde{\mathcal{P}}_2`. -/
def projPoly2_01 :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  poly2Submodule01.starProjection

/-- Complementary projection `I - \widetilde{\Pi}_2 : L^2(0, 1) \toL[\mathbb{R}] L^2(0, 1)`. -/
def orthProjPoly2_01 :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ContinuousLinearMap.id ℝ _ - projPoly2_01

theorem projPoly2_01_mem (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    projPoly2_01 f ∈ poly2Submodule01 :=
  Submodule.starProjection_apply_mem poly2Submodule01 f

theorem orthProjPoly2_01_mem_orthogonal (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    orthProjPoly2_01 f ∈ poly2Submodule01ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal f

private lemma inner_poly2Lp01_right (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (a b c : ℝ) :
    ⟪f, poly2Lp01 a b c⟫_ℝ = ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s * poly2Fn01 a b c s := by
  rw [L2.inner_def]
  have hae : (fun s ↦ ⟪(f : ℝ → ℝ) s, (poly2Lp01 a b c : ℝ → ℝ) s⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ (f : ℝ → ℝ) s * poly2Fn01 a b c s := by
    filter_upwards [poly2Lp01_coeFn_ae a b c] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma inner_poly2Lp01_poly2Lp01 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪poly2Lp01 a₁ b₁ c₁, poly2Lp01 a₂ b₂ c₂⟫_ℝ =
      ∫ s in (0 : ℝ)..1, poly2Fn01 a₁ b₁ c₁ s * poly2Fn01 a₂ b₂ c₂ s := by
  rw [inner_poly2Lp01_right]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).1 (poly2Lp01_coeFn_ae a₁ b₁ c₁)
  have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hae, hne1] with s hs hs1 hsI
  rw [uIoc_of_le zero_le_one] at hsI
  have hs' := mem_Ioc.1 hsI
  rw [hs ⟨hs'.1, lt_of_le_of_ne hs'.2 hs1⟩]

private lemma inner_q0_q0 : ⟪poly2Lp01 1 0 0, poly2Lp01 1 0 0⟫_ℝ = 1 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hc : ∫ s in (0 : ℝ)..1, poly2Fn01 1 0 0 s * poly2Fn01 1 0 0 s =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [poly2Fn01]
  rw [hc, intervalIntegral.integral_const]
  norm_num

private lemma inner_q1_q1 : ⟪poly2Lp01 (-1 / 2) 1 0, poly2Lp01 (-1 / 2) 1 0⟫_ℝ = 1 / 12 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3 - r ^ 2 / 2 + r / 4)
        (poly2Fn01 (-1 / 2) 1 0 s * poly2Fn01 (-1 / 2) 1 0 s) s :=
    fun s _ ↦ ((((hasDerivAt_pow 3 s).div_const (3 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).add
      ((hasDerivAt_id s).div_const (4 : ℝ))).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_q2_q2 : ⟪poly2Lp01 (1 / 6) (-1) 1, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ = 1 / 180 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 5 / 5 - r ^ 4 / 2 + r ^ 3 * (4 / 9 : ℝ) - r ^ 2 / 6 + r / 36)
        (poly2Fn01 (1 / 6) (-1) 1 s * poly2Fn01 (1 / 6) (-1) 1 s) s :=
    fun s _ ↦ ((((((hasDerivAt_pow 5 s).div_const (5 : ℝ)).sub
      ((hasDerivAt_pow 4 s).div_const (2 : ℝ))).add
      ((hasDerivAt_pow 3 s).mul_const (4 / 9 : ℝ))).sub
      ((hasDerivAt_pow 2 s).div_const (6 : ℝ))).add
      ((hasDerivAt_id s).div_const (36 : ℝ))).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_q0_q1 : ⟪poly2Lp01 1 0 0, poly2Lp01 (-1 / 2) 1 0⟫_ℝ = 0 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - r / 2)
        (poly2Fn01 1 0 0 s * poly2Fn01 (-1 / 2) 1 0 s) s :=
    fun s _ ↦ (((hasDerivAt_pow 2 s).div_const (2 : ℝ)).sub
      ((hasDerivAt_id s).div_const (2 : ℝ))).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_q1_q0 : ⟪poly2Lp01 (-1 / 2) 1 0, poly2Lp01 1 0 0⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_q0_q1

private lemma inner_q0_q2 : ⟪poly2Lp01 1 0 0, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ = 0 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3 - r ^ 2 / 2 + r / 6)
        (poly2Fn01 1 0 0 s * poly2Fn01 (1 / 6) (-1) 1 s) s :=
    fun s _ ↦ ((((hasDerivAt_pow 3 s).div_const (3 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).add
      ((hasDerivAt_id s).div_const (6 : ℝ))).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_q2_q0 : ⟪poly2Lp01 (1 / 6) (-1) 1, poly2Lp01 1 0 0⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_q0_q2

private lemma inner_q1_q2 : ⟪poly2Lp01 (-1 / 2) 1 0, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ = 0 := by
  rw [inner_poly2Lp01_poly2Lp01]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r ^ 4 / 4 - r ^ 3 / 2 + r ^ 2 / 3 - r / 12)
        (poly2Fn01 (-1 / 2) 1 0 s * poly2Fn01 (1 / 6) (-1) 1 s) s :=
    fun s _ ↦ (((((hasDerivAt_pow 4 s).div_const (4 : ℝ)).sub
      ((hasDerivAt_pow 3 s).div_const (2 : ℝ))).add
      ((hasDerivAt_pow 2 s).div_const (3 : ℝ))).sub
      ((hasDerivAt_id s).div_const (12 : ℝ))).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_q2_q1 : ⟪poly2Lp01 (1 / 6) (-1) 1, poly2Lp01 (-1 / 2) 1 0⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_q1_q2

theorem projPoly2_01_eq_explicit (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    projPoly2_01 f =
      ⟪f, poly2Lp01 1 0 0⟫_ℝ • poly2Lp01 1 0 0 +
      (12 * ⟪f, poly2Lp01 (-1 / 2) 1 0⟫_ℝ) • poly2Lp01 (-1 / 2) 1 0 +
      (180 * ⟪f, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ) • poly2Lp01 (1 / 6) (-1) 1 := by
  set p :=
    ⟪f, poly2Lp01 1 0 0⟫_ℝ • poly2Lp01 1 0 0 +
    (12 * ⟪f, poly2Lp01 (-1 / 2) 1 0⟫_ℝ) • poly2Lp01 (-1 / 2) 1 0 +
    (180 * ⟪f, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ) • poly2Lp01 (1 / 6) (-1) 1
  have hp_mem : p ∈ poly2Submodule01 :=
    add_mem (add_mem (Submodule.smul_mem _ _ (poly2Lp01_mem_poly2Submodule01 _ _ _))
      (Submodule.smul_mem _ _ (poly2Lp01_mem_poly2Submodule01 _ _ _)))
      (Submodule.smul_mem _ _ (poly2Lp01_mem_poly2Submodule01 _ _ _))
  have horth_q0 : ⟪f - p, poly2Lp01 1 0 0⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_q0_q0, inner_q1_q0, inner_q2_q0]
    ring
  have horth_q1 : ⟪f - p, poly2Lp01 (-1 / 2) 1 0⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_q0_q1, inner_q1_q1, inner_q2_q1]
    ring
  have horth_q2 : ⟪f - p, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_q0_q2, inner_q1_q2, inner_q2_q2]
    ring
  have horth_s : ⟪f - p, poly2Lp01 0 1 0⟫_ℝ = 0 := by
    have hs : poly2Lp01 0 1 0 = poly2Lp01 (-1 / 2) 1 0 + (1 / 2 : ℝ) • poly2Lp01 1 0 0 := by
      apply Lp.ext
      filter_upwards [poly2Lp01_coeFn_ae 0 1 0,
        Lp.coeFn_add (poly2Lp01 (-1 / 2) 1 0) ((1 / 2 : ℝ) • poly2Lp01 1 0 0),
        Lp.coeFn_smul (1 / 2 : ℝ) (poly2Lp01 1 0 0),
        poly2Lp01_coeFn_ae (-1 / 2) 1 0, poly2Lp01_coeFn_ae 1 0 0] with s h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
      simp only [poly2Fn01, smul_eq_mul]
      ring
    rw [hs, inner_add_right, inner_smul_right, horth_q1, horth_q0, mul_zero, add_zero]
  have horth_s2 : ⟪f - p, poly2Lp01 0 0 1⟫_ℝ = 0 := by
    have hs2 : poly2Lp01 0 0 1 =
        poly2Lp01 (1 / 6) (-1) 1 + poly2Lp01 (-1 / 2) 1 0 + (1 / 3 : ℝ) • poly2Lp01 1 0 0 := by
      apply Lp.ext
      filter_upwards [poly2Lp01_coeFn_ae 0 0 1,
        Lp.coeFn_add (poly2Lp01 (1 / 6) (-1) 1 + poly2Lp01 (-1 / 2) 1 0)
          ((1 / 3 : ℝ) • poly2Lp01 1 0 0),
        Lp.coeFn_add (poly2Lp01 (1 / 6) (-1) 1) (poly2Lp01 (-1 / 2) 1 0),
        Lp.coeFn_smul (1 / 3 : ℝ) (poly2Lp01 1 0 0),
        poly2Lp01_coeFn_ae (1 / 6) (-1) 1, poly2Lp01_coeFn_ae (-1 / 2) 1 0,
        poly2Lp01_coeFn_ae 1 0 0] with s h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, h7]
      simp only [poly2Fn01, smul_eq_mul]
      ring
    rw [hs2, inner_add_right, inner_add_right, inner_smul_right, horth_q2, horth_q1, horth_q0,
      mul_zero, add_zero, add_zero]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun u hu ↦ by
    refine Submodule.span_induction (fun v hv ↦ ?_) (inner_zero_right _)
      (fun v w _ _ hv hw ↦ by rw [inner_add_right, hv, hw, add_zero])
      (fun c v _ hv ↦ by rw [inner_smul_right, hv, mul_zero]) hu
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact horth_q0
    · exact horth_s
    · exact horth_s2

private lemma norm_sq_orthProjPoly2_01 (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖orthProjPoly2_01 f‖ ^ 2 =
      ‖f‖ ^ 2 - (⟪f, poly2Lp01 1 0 0⟫_ℝ ^ 2 +
        12 * ⟪f, poly2Lp01 (-1 / 2) 1 0⟫_ℝ ^ 2 +
        180 * ⟪f, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ ^ 2) := by
  have horth : ⟪orthProjPoly2_01 f, projPoly2_01 f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 (orthProjPoly2_01_mem_orthogonal f) _ (projPoly2_01_mem f)
  have hf_decomp : f = orthProjPoly2_01 f + projPoly2_01 f := by
    rw [orthProjPoly2_01, sub_apply, ContinuousLinearMap.id_apply]
    abel
  have hpyth : ‖f‖ ^ 2 = ‖orthProjPoly2_01 f‖ ^ 2 + ‖projPoly2_01 f‖ ^ 2 := by
    conv_lhs => rw [hf_decomp]
    rw [norm_add_sq_real, horth]
    ring
  have hp_norm : ‖projPoly2_01 f‖ ^ 2 =
      ⟪f, poly2Lp01 1 0 0⟫_ℝ ^ 2 +
      12 * ⟪f, poly2Lp01 (-1 / 2) 1 0⟫_ℝ ^ 2 +
      180 * ⟪f, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ ^ 2 := by
    rw [projPoly2_01_eq_explicit f, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      inner_q0_q0, inner_q0_q1, inner_q1_q0, inner_q0_q2, inner_q2_q0,
      inner_q1_q1, inner_q1_q2, inner_q2_q1, inner_q2_q2]
    ring
  linarith

/-! ### Riesz kernel `\sigma_x` and sharp norm bound (`\eqref{eq:max-norm-sigma}`) -/

/-- The quadratic ramp function `s \mapsto (x - s)_+^2 / 2` on `(0, 1)`. -/
def ramp2Phi01Fn (x s : ℝ) : ℝ := max (x - s) 0 ^ 2 / 2

theorem memLp_ramp2Phi01Fn (x : ℝ) :
    MemLp (ramp2Phi01Fn x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound
    (by unfold ramp2Phi01Fn; fun_prop : Continuous (ramp2Phi01Fn x)).aestronglyMeasurable
    ((|x| + 1) ^ 2 / 2) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦ ?_))
  rw [Real.norm_eq_abs, ramp2Phi01Fn, abs_of_nonneg (by positivity)]
  have hm0 : 0 ≤ max (x - s) 0 := le_max_right _ _
  have hm1 : max (x - s) 0 ≤ |x| + 1 :=
    max_le (by linarith [le_abs_self x, (mem_Ioo.1 hs).1]) (by positivity)
  have hsq : max (x - s) 0 ^ 2 ≤ (|x| + 1) ^ 2 := by nlinarith
  linarith

/-- `s \mapsto (x - s)_+^2 / 2` viewed in `L^2(0, 1)`. -/
def ramp2Phi01 (x : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_ramp2Phi01Fn x).toLp (ramp2Phi01Fn x)

theorem ramp2Phi01_coeFn_ae (x : ℝ) :
    (ramp2Phi01 x : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ramp2Phi01Fn x :=
  (memLp_ramp2Phi01Fn x).coeFn_toLp

/-- The Riesz kernel `\sigma_x = (I - \widetilde{\Pi}_2)\left(\frac{(x - \cdot)_+^2}{2}\right)`
in `\widetilde{\mathcal{P}}_2^\perp \subset L^2(0, 1)` (`\eqref{eq:max-norm-sigma}`). -/
def sigmaKernel (x : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  orthProjPoly2_01 (ramp2Phi01 x)

theorem sigmaKernel_mem_orthogonal (x : ℝ) :
    sigmaKernel x ∈ poly2Submodule01ᗮ :=
  orthProjPoly2_01_mem_orthogonal (ramp2Phi01 x)

private lemma integral_ramp2Phi01Fn_mul_poly {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (p : ℝ → ℝ)
    (hp : Continuous p) :
    ∫ s in (0 : ℝ)..1, ramp2Phi01Fn x s * p s =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * p s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
    (by unfold ramp2Phi01Fn; apply Continuous.intervalIntegrable; fun_prop)
    (by unfold ramp2Phi01Fn; apply Continuous.intervalIntegrable; fun_prop)]
  have hleft : ∫ s in (0 : ℝ)..x, ramp2Phi01Fn x s * p s =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * p s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (mem_Icc.1 hx).1] at hs
    simp [ramp2Phi01Fn, max_eq_left (sub_nonneg.2 hs.2)]
  have hright : ∫ s in x..1, ramp2Phi01Fn x s * p s = 0 := by
    have hc : ∫ s in x..1, ramp2Phi01Fn x s * p s = ∫ _ in x..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).2] at hs
      simp [ramp2Phi01Fn, max_eq_right (sub_nonpos.2 hs.1)]
    rw [hc, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

/-- Exact norm identity `\|\sigma_x\|_{L^2(0, 1)}^2 = \frac{x^5(1 - x)^5}{20}` for
`0 \le x \le 1` (`\eqref{eq:max-norm-sigma}`). -/
theorem norm_sq_sigmaKernel_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖sigmaKernel x‖ ^ 2 = x ^ 5 * (1 - x) ^ 5 / 20 := by
  have hnorm_psi : ‖ramp2Phi01 x‖ ^ 2 = x ^ 5 / 20 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun s ↦ ⟪(ramp2Phi01 x : ℝ → ℝ) s, (ramp2Phi01 x : ℝ → ℝ) s⟫_ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ ramp2Phi01Fn x s * ramp2Phi01Fn x s := by
      filter_upwards [ramp2Phi01_coeFn_ae x] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_ramp2Phi01Fn_mul_poly hx _ (by unfold ramp2Phi01Fn; fun_prop)]
    have hc : ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * ramp2Phi01Fn x s =
        ∫ s in (0 : ℝ)..x, ((x - s) ^ 4 / 4) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).1] at hs
      simp only [ramp2Phi01Fn, max_eq_left (sub_nonneg.2 hs.2)]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ ↦ -(x - r) ^ 5 / 20) ((x - s) ^ 4 / 4) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ x - r) (-1 : ℝ) s :=
        HasDerivAt.const_sub x (hasDerivAt_id s)
      exact (((h1.pow 5).neg).div_const (20 : ℝ)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hip_q0 : ⟪ramp2Phi01 x, poly2Lp01 1 0 0⟫_ℝ = x ^ 3 / 6 := by
    rw [inner_poly2Lp01_right]
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (ramp2Phi01_coeFn_ae x)
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have hcongr : ∫ s in (0 : ℝ)..1, (ramp2Phi01 x : ℝ → ℝ) s * poly2Fn01 1 0 0 s =
        ∫ s in (0 : ℝ)..1, ramp2Phi01Fn x s * poly2Fn01 1 0 0 s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le zero_le_one] at hsI
      have hs' := mem_Ioc.1 hsI
      rw [hs ⟨hs'.1, lt_of_le_of_ne hs'.2 hs1⟩]
    rw [hcongr, integral_ramp2Phi01Fn_mul_poly hx _ (by unfold poly2Fn01; fun_prop)]
    have hd : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ ↦ -(x - r) ^ 3 / 6) (((x - s) ^ 2 / 2) * poly2Fn01 1 0 0 s) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ x - r) (-1 : ℝ) s :=
        HasDerivAt.const_sub x (hasDerivAt_id s)
      exact (((h1.pow 3).neg).div_const (6 : ℝ)).congr_deriv (by
        simp only [poly2Fn01]
        norm_num
        ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hip_q1 : ⟪ramp2Phi01 x, poly2Lp01 (-1 / 2) 1 0⟫_ℝ = x ^ 3 * (x - 2) / 24 := by
    rw [inner_poly2Lp01_right]
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (ramp2Phi01_coeFn_ae x)
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have hcongr : ∫ s in (0 : ℝ)..1, (ramp2Phi01 x : ℝ → ℝ) s * poly2Fn01 (-1 / 2) 1 0 s =
        ∫ s in (0 : ℝ)..1, ramp2Phi01Fn x s * poly2Fn01 (-1 / 2) 1 0 s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le zero_le_one] at hsI
      have hs' := mem_Ioc.1 hsI
      rw [hs ⟨hs'.1, lt_of_le_of_ne hs'.2 hs1⟩]
    rw [hcongr, integral_ramp2Phi01Fn_mul_poly hx _ (by unfold poly2Fn01; fun_prop)]
    have hd : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ ↦ (x - r) ^ 4 / 8 - (x - 1 / 2) * (x - r) ^ 3 / 6)
          (((x - s) ^ 2 / 2) * poly2Fn01 (-1 / 2) 1 0 s) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ x - r) (-1 : ℝ) s :=
        HasDerivAt.const_sub x (hasDerivAt_id s)
      exact ((((h1.pow 4).div_const (8 : ℝ)).sub
        (((h1.pow 3).const_mul (x - 1 / 2)).div_const (6 : ℝ)))).congr_deriv (by
          simp only [poly2Fn01]
          norm_num
          ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hip_q2 : ⟪ramp2Phi01 x, poly2Lp01 (1 / 6) (-1) 1⟫_ℝ =
      x ^ 3 * (6 * x ^ 2 - 15 * x + 10) / 360 := by
    rw [inner_poly2Lp01_right]
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (ramp2Phi01_coeFn_ae x)
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have hcongr : ∫ s in (0 : ℝ)..1, (ramp2Phi01 x : ℝ → ℝ) s * poly2Fn01 (1 / 6) (-1) 1 s =
        ∫ s in (0 : ℝ)..1, ramp2Phi01Fn x s * poly2Fn01 (1 / 6) (-1) 1 s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le zero_le_one] at hsI
      have hs' := mem_Ioc.1 hsI
      rw [hs ⟨hs'.1, lt_of_le_of_ne hs'.2 hs1⟩]
    rw [hcongr, integral_ramp2Phi01Fn_mul_poly hx _ (by unfold poly2Fn01; fun_prop)]
    have hd : ∀ s ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun r : ℝ ↦
            -(x - r) ^ 5 / 10 + (2 * x - 1) * (x - r) ^ 4 / 8 -
            (x ^ 2 - x + 1 / 6) * (x - r) ^ 3 / 6)
          (((x - s) ^ 2 / 2) * poly2Fn01 (1 / 6) (-1) 1 s) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ x - r) (-1 : ℝ) s :=
        HasDerivAt.const_sub x (hasDerivAt_id s)
      exact (((((h1.pow 5).neg.div_const (10 : ℝ)).add
        (((h1.pow 4).const_mul (2 * x - 1)).div_const (8 : ℝ))).sub
        (((h1.pow 3).const_mul (x ^ 2 - x + 1 / 6)).div_const (6 : ℝ)))).congr_deriv (by
          simp only [poly2Fn01]
          norm_num
          ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by unfold poly2Fn01; apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [sigmaKernel, norm_sq_orthProjPoly2_01, hnorm_psi, hip_q0, hip_q1, hip_q2]
  ring

/-- Sharp upper bound `\|\sigma_x\|_{L^2(0, 1)} \le \frac{1}{64\sqrt{5}}`
(`\eqref{eq:max-norm-sigma}`). -/
theorem norm_sigmaKernel_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖sigmaKernel x‖ ≤ 1 / (64 * Real.sqrt 5) := by
  have hpos : (0 : ℝ) < 1 / (64 * Real.sqrt 5) := by positivity
  have hsq_val : (1 / (64 * Real.sqrt 5)) ^ 2 = 1 / 20480 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hprod_nonneg : 0 ≤ x * (1 - x) := mul_nonneg (mem_Icc.1 hx).1 (sub_nonneg.2 (mem_Icc.1 hx).2)
  have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hsq_le : ‖sigmaKernel x‖ ^ 2 ≤ (1 / (64 * Real.sqrt 5)) ^ 2 := by
    rw [norm_sq_sigmaKernel_eq hx, hsq_val]
    have hpow : (x * (1 - x)) ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hprod_nonneg hprod_le 5
    have hmul : x ^ 5 * (1 - x) ^ 5 = (x * (1 - x)) ^ 5 := by ring
    linarith
  nlinarith [norm_nonneg (sigmaKernel x), hpos]

/-- Equality case in `\eqref{eq:max-norm-sigma}`: `\|\sigma_x\|_{L^2(0, 1)} = \frac{1}{64\sqrt{5}}`
if and only if `x = \frac{1}{2}`. -/
theorem norm_sigmaKernel_eq_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖sigmaKernel x‖ = 1 / (64 * Real.sqrt 5) ↔ x = 1 / 2 := by
  have hsq_val : (1 / (64 * Real.sqrt 5)) ^ 2 = 1 / 20480 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro heq
    have hsq : ‖sigmaKernel x‖ ^ 2 = 1 / 20480 := by rw [heq, hsq_val]
    rw [norm_sq_sigmaKernel_eq hx] at hsq
    have hpow : (x * (1 - x)) ^ 5 = (1 / 4 : ℝ) ^ 5 := by
      have : x ^ 5 * (1 - x) ^ 5 = (x * (1 - x)) ^ 5 := by ring
      linarith
    have hprod_nonneg : 0 ≤ x * (1 - x) :=
      mul_nonneg (mem_Icc.1 hx).1 (sub_nonneg.2 (mem_Icc.1 hx).2)
    have hprod : x * (1 - x) = 1 / 4 := by
      have hinj := (pow_left_inj₀ hprod_nonneg (by norm_num) (by decide : 5 ≠ 0)).1 hpow
      exact hinj
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rintro rfl
    have hpos : (0 : ℝ) < 1 / (64 * Real.sqrt 5) := by positivity
    have hsq := norm_sq_sigmaKernel_eq (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    nlinarith [norm_nonneg (sigmaKernel (1 / 2)), hpos, hsq_val]

/-! ### Riesz representation `u(x) = \langle \sigma_x, u''' \rangle_{L^2(0, 1)}`
on `\mathring W_2^3(0, 1)` -/

private lemma integral_integral_left_01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1) volume) :
    ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..x, (x - s) * f s := by
  let μ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μ := ⟨by simp⟩
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ f p.2)
  have hf_sub : IntegrableOn f (Ioc 0 x) volume := hf.mono_set (Ioc_subset_Ioc_right hx1)
  have hg_int : Integrable g (μ.prod μ) := by
    refine Integrable.indicator ?_ hS
    have h1 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * f p.2) (μ.prod μ) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) hf_sub
    simpa only [one_mul] using h1
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry g) hg_int
  have hlhs : ∫ t, ∫ s, g (t, s) ∂μ ∂μ = ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, f s := by
    rw [intervalIntegral.integral_of_le hx0]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 t
    · have hs1 : (t, s) ∈ S := hs.2
      have hs2 : s ∈ Ioc 0 x := ⟨hs.1, hs.2.trans ht.2⟩
      simp [g, S, hs, hs1, hs2]
    · have hnot : ¬ (s ∈ Ioc 0 x ∧ (t, s) ∈ S) := fun ⟨h1, h2⟩ ↦ hs ⟨h1.1, h2⟩
      by_cases hsx : s ∈ Ioc 0 x
      · have hs1 : (t, s) ∉ S := fun h2 ↦ hnot ⟨hsx, h2⟩
        simp [g, S, hs, hsx, hs1]
      · simp [g, hs, hsx]
  have hrhs : ∫ s, ∫ t, g (t, s) ∂μ ∂μ = ∫ s in (0 : ℝ)..x, (x - s) * f s := by
    rw [intervalIntegral.integral_of_le hx0]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    dsimp only
    have hind : (fun t ↦ g (t, s)) = (Ici s).indicator (fun _ ↦ f s) := by
      ext t
      by_cases hst : s ≤ t
      · have hs1 : (t, s) ∈ S := hst
        simp [g, S, hs1, hst]
      · have hs1 : (t, s) ∉ S := hst
        simp [g, S, hs1, hst]
    have hinter : Ioc 0 x ∩ Ici s = Icc s x := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, htx⟩, hst⟩; exact ⟨hst, htx⟩
      · rintro ⟨hst, htx⟩; exact ⟨⟨hs.1.trans_le hst, htx⟩, hst⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter,
      MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hs.2, smul_eq_mul]
  rw [← hlhs, ← hrhs]
  exact hswap

private lemma integral_ramp_integral_left_01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1) volume) :
    ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (t - s) * f s =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * f s := by
  let μ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μ := ⟨by simp⟩
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ (p.1 - p.2) * f p.2)
  have hf_sub : IntegrableOn f (Ioc 0 x) volume := hf.mono_set (Ioc_subset_Ioc_right hx1)
  have hg_int : Integrable g (μ.prod μ) := by
    refine Integrable.indicator ?_ hS
    have hid_int : Integrable (fun t : ℝ ↦ t) μ := continuous_id.integrableOn_Ioc
    have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 * f p.2) (μ.prod μ) :=
      Integrable.mul_prod hid_int hf_sub
    have hsf : Integrable (fun s ↦ s * f s) μ := by
      refine hf_sub.bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (p.2 * f p.2)) (μ.prod μ) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) hsf
    have hsub : (fun p : ℝ × ℝ ↦ (p.1 - p.2) * f p.2) =
        fun p ↦ p.1 * f p.2 - (1 : ℝ) * (p.2 * f p.2) := by
      ext p; ring
    rw [hsub]
    exact h1.sub h2
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry g) hg_int
  have hlhs : ∫ t, ∫ s, g (t, s) ∂μ ∂μ = ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (t - s) * f s := by
    rw [intervalIntegral.integral_of_le hx0]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 t
    · have hs1 : (t, s) ∈ S := hs.2
      have hs2 : s ∈ Ioc 0 x := ⟨hs.1, hs.2.trans ht.2⟩
      simp [g, S, hs, hs1, hs2]
    · have hnot : ¬ (s ∈ Ioc 0 x ∧ (t, s) ∈ S) := fun ⟨h1, h2⟩ ↦ hs ⟨h1.1, h2⟩
      by_cases hsx : s ∈ Ioc 0 x
      · have hs1 : (t, s) ∉ S := fun h2 ↦ hnot ⟨hsx, h2⟩
        simp [g, S, hs, hsx, hs1]
      · simp [g, hs, hsx]
  have hrhs : ∫ s, ∫ t, g (t, s) ∂μ ∂μ = ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * f s := by
    rw [intervalIntegral.integral_of_le hx0]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    dsimp only
    have hind : (fun t ↦ g (t, s)) = (Ici s).indicator (fun t ↦ (t - s) * f s) := by
      ext t
      by_cases hst : s ≤ t
      · have hs1 : (t, s) ∈ S := hst
        simp [g, S, hs1, hst]
      · have hs1 : (t, s) ∉ S := hst
        simp [g, S, hs1, hst]
    have hinter : Ioc 0 x ∩ Ici s = Icc s x := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, htx⟩, hst⟩; exact ⟨hst, htx⟩
      · rintro ⟨hst, htx⟩; exact ⟨⟨hs.1.trans_le hst, htx⟩, hst⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
    have hd : ∀ t ∈ uIcc s x, HasDerivAt (fun r : ℝ ↦ (r - s) ^ 2 / 2) (t - s) t :=
      fun t _ ↦ ((((hasDerivAt_id t).sub_const s).pow 2).div_const (2 : ℝ)).congr_deriv
        (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring_nf
  rw [← hlhs, ← hrhs]
  exact hswap

private lemma zeroBoundarySobolev01_riesz_data (u : zeroBoundarySobolev01 3 2) :
    sobolevDerivL 0 1 2 3 3 le_rfl u.1 ∈ poly2Submodule01ᗮ ∧
    ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) x =
        ⟪sigmaKernel x.1, sobolevDerivL 0 1 2 3 3 le_rfl u.1⟫_ℝ := by
  set h := sobolevDerivL 0 1 2 3 3 le_rfl u.1
  have hh_ioc : IntegrableOn (h : ℝ → ℝ) (Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (Lp.memLp h).integrable one_le_two
  let w0 : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
      (projIcc 0 1 zero_le_one x)
  let w1 : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
      (projIcc 0 1 zero_le_one x)
  let w2 : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1)
      (projIcc 0 1 zero_le_one x)
  have hw0_L : w0 0 = 0 := by
    have htr := u.2 0 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w0, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.fst htr
  have hw0_R : w0 1 = 0 := by
    have htr := u.2 0 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w0, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.snd htr
  have hw1_L : w1 0 = 0 := by
    have htr := u.2 1 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w1, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.fst htr
  have hw1_R : w1 1 = 0 := by
    have htr := u.2 1 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w1, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.snd htr
  have hw2_L : w2 0 = 0 := by
    have htr := u.2 2 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w2, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.fst htr
  have hw2_R : w2 1 = 0 := by
    have htr := u.2 2 (by decide)
    rw [W1p.intervalTraceL_apply] at htr
    simp only [w2, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    exact congrArg Prod.snd htr
  have hw2_eq : ∀ x ∈ Icc (0 : ℝ) 1, w2 x = ∫ s in (0 : ℝ)..x, (h : ℝ → ℝ) s := by
    intro x hx
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have hgrad : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] (h : ℝ → ℝ) := by
      rw [sobolevDerivW1pL_apply,
        gradient_iteratedDerivW1pL_succ 0 1 2 1 (truncateWkpL 0 1 2 (by decide : 3 ≤ 3) u.1),
        truncateWkpL_refl, ContinuousLinearMap.id_apply]
    have hcongr : ∫ s in (0 : ℝ)..x, (h : ℝ → ℝ) s =
        ∫ s in (0 : ℝ)..x,
          (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) : ℝ → ℝ) s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le (mem_Icc.1 hx).1] at hsI
      have hs' := mem_Ioc.1 hsI
      exact (hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 hx).2) hs1⟩).symm
    rw [hcongr, hftc]
    have h0 : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = w2 0 := by
      simp [w2]
    have hx' : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) ⟨x, hx⟩ = w2 x := by
      simp [w2, projIcc_of_mem zero_le_one hx]
    rw [h0, hx', hw2_L, sub_zero]
  have hw1_eq : ∀ x ∈ Icc (0 : ℝ) 1, w1 x = ∫ s in (0 : ℝ)..x, (x - s) * (h : ℝ → ℝ) s := by
    intro x hx
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have hgrad : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] w2 := by
      have hgeq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) =
          W1p.value (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) := by
        rw [sobolevDerivW1pL_apply,
          gradient_iteratedDerivW1pL_succ 0 1 2 0 (truncateWkpL 0 1 2 (by decide : 2 ≤ 3) u.1),
          value_sobolevDerivW1pL 0 1 2 (by decide : 2 < 3) u.1]
        rfl
      rw [hgeq]
      exact W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1)
    have hcongr : ∫ t in (0 : ℝ)..x, w2 t =
        ∫ t in (0 : ℝ)..x,
          (W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (mem_Icc.1 hx).1] at htI
      have ht' := mem_Ioc.1 htI
      exact (ht ⟨ht'.1, lt_of_le_of_ne (ht'.2.trans (mem_Icc.1 hx).2) ht1⟩).symm
    have h0 : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = w1 0 := by
      simp [w1]
    have hx' : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨x, hx⟩ = w1 x := by
      simp [w1, projIcc_of_mem zero_le_one hx]
    have hw1_int : w1 x = ∫ t in (0 : ℝ)..x, w2 t := by
      calc w1 x = w1 x - w1 0 := by rw [hw1_L, sub_zero]
        _ = W1p.intervalRepresentativeL zero_lt_one
              (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨x, hx⟩ -
            W1p.intervalRepresentativeL zero_lt_one
              (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
              ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
            rw [h0, hx']
        _ = ∫ t in (0 : ℝ)..x,
              (W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) : ℝ → ℝ) t :=
            hftc.symm
        _ = ∫ t in (0 : ℝ)..x, w2 t := hcongr.symm
    have hstep : ∫ t in (0 : ℝ)..x, w2 t =
        ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (h : ℝ → ℝ) s := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).1] at ht
      exact hw2_eq t (mem_Icc.2 ⟨ht.1, ht.2.trans (mem_Icc.1 hx).2⟩)
    rw [hw1_int, hstep, integral_integral_left_01 (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 hh_ioc]
  have hw0_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      w0 x = ∫ s in (0 : ℝ)..x, ((x - s) ^ 2 / 2) * (h : ℝ → ℝ) s := by
    intro x hx
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have hgrad : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] w1 := by
      have hfo : ∀ v : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1, Wkp.firstOrder 0 v = v :=
        fun v ↦ W1p.ext_value ((Wkp.value_firstOrder 0 v).trans (Wkp.value_one v))
      have hgeq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) =
          W1p.value (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) := by
        rw [sobolevDerivW1pL_apply, iteratedDerivW1pL_zero, Wkp.firstOrderL_apply,
          value_sobolevDerivW1pL, sobolevDerivL_one_three,
          truncateWkpL_succ_apply 0 1 2 (by decide : 1 ≤ 2),
          truncateWkpL_succ_apply 0 1 2 (le_refl 1), truncateWkpL_refl,
          ContinuousLinearMap.id_apply, hfo]
      rw [hgeq]
      exact W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
    have hcongr : ∫ t in (0 : ℝ)..x, w1 t =
        ∫ t in (0 : ℝ)..x,
          (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (mem_Icc.1 hx).1] at htI
      have ht' := mem_Ioc.1 htI
      exact (ht ⟨ht'.1, lt_of_le_of_ne (ht'.2.trans (mem_Icc.1 hx).2) ht1⟩).symm
    have h0 : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = w0 0 := by
      simp [w0]
    have hx' : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) ⟨x, hx⟩ = w0 x := by
      simp [w0, projIcc_of_mem zero_le_one hx]
    have hw0_int : w0 x = ∫ t in (0 : ℝ)..x, w1 t := by
      calc w0 x = w0 x - w0 0 := by rw [hw0_L, sub_zero]
        _ = W1p.intervalRepresentativeL zero_lt_one
              (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) ⟨x, hx⟩ -
            W1p.intervalRepresentativeL zero_lt_one
              (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
              ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
            rw [h0, hx']
        _ = ∫ t in (0 : ℝ)..x,
              (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) t :=
            hftc.symm
        _ = ∫ t in (0 : ℝ)..x, w1 t := hcongr.symm
    have hstep : ∫ t in (0 : ℝ)..x, w1 t =
        ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (t - s) * (h : ℝ → ℝ) s := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).1] at ht
      exact hw1_eq t (mem_Icc.2 ⟨ht.1, ht.2.trans (mem_Icc.1 hx).2⟩)
    rw [hw0_int, hstep, integral_ramp_integral_left_01 (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 hh_ioc]
  have hh_int : IntervalIntegrable (h : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hh_ioc
  have hh0 : ∫ s in (0 : ℝ)..1, (h : ℝ → ℝ) s = 0 := by
    rw [← hw2_eq 1 (right_mem_Icc.2 zero_le_one), hw2_R]
  have hh1 : ∫ s in (0 : ℝ)..1, s * (h : ℝ → ℝ) s = 0 := by
    have h1 := hw1_eq 1 (right_mem_Icc.2 zero_le_one)
    rw [hw1_R] at h1
    have hint1 : IntervalIntegrable (fun s ↦ s * (h : ℝ → ℝ) s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hh_ioc.bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], hs.2⟩
    have hfn : ∀ s : ℝ, (1 - s) * (h : ℝ → ℝ) s = (h : ℝ → ℝ) s - s * (h : ℝ → ℝ) s :=
      fun s ↦ by ring
    simp_rw [hfn] at h1
    rw [intervalIntegral.integral_sub hh_int hint1, hh0, zero_sub, zero_eq_neg] at h1
    exact h1
  have hh2 : ∫ s in (0 : ℝ)..1, s ^ 2 * (h : ℝ → ℝ) s = 0 := by
    have h2 := hw0_eq 1 (right_mem_Icc.2 zero_le_one)
    rw [hw0_R] at h2
    have hint1 : IntervalIntegrable (fun s ↦ s * (h : ℝ → ℝ) s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hh_ioc.bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], hs.2⟩
    have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * (h : ℝ → ℝ) s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hh_ioc.bdd_mul (c := 1)
        (by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      nlinarith [hs.1, hs.2]
    have hfn : ∀ s : ℝ, ((1 - s) ^ 2 / 2) * (h : ℝ → ℝ) s =
        (1 / 2 : ℝ) * (h : ℝ → ℝ) s - s * (h : ℝ → ℝ) s +
        (1 / 2 : ℝ) * (s ^ 2 * (h : ℝ → ℝ) s) := fun s ↦ by ring
    simp_rw [hfn] at h2
    rw [intervalIntegral.integral_add
      ((hh_int.const_mul (1 / 2)).sub hint1)
      (hint2.const_mul (1 / 2)),
      intervalIntegral.integral_sub (hh_int.const_mul (1 / 2)) hint1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hh0, hh1] at h2
    linarith
  have horth : h ∈ poly2Submodule01ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    refine Submodule.span_induction (fun p hp ↦ ?_) (inner_zero_right _)
      (fun p q _ _ hp hq ↦ by rw [inner_add_right, hp, hq, add_zero])
      (fun c p _ hp ↦ by rw [inner_smul_right, hp, mul_zero]) hv
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [inner_poly2Lp01_right]; simpa [poly2Fn01] using hh0
    · rw [inner_poly2Lp01_right]; simpa [poly2Fn01, mul_comm] using hh1
    · rw [inner_poly2Lp01_right]; simpa [poly2Fn01, mul_comm] using hh2
  refine ⟨horth, fun x ↦ ?_⟩
  have hrep : W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) x = w0 x.1 := by
    simp [w0, projIcc_of_mem zero_le_one x.2]
  rw [hrep, hw0_eq x.1 x.2]
  have hinner : ⟪sigmaKernel x.1, h⟫_ℝ = ⟪ramp2Phi01 x.1, h⟫_ℝ := by
    rw [sigmaKernel, orthProjPoly2_01, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left]
    have hp : ⟪projPoly2_01 (ramp2Phi01 x.1), h⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).1 horth _ (projPoly2_01_mem _)
    rw [hp, sub_zero]
  rw [hinner, L2.inner_def]
  have hae : (fun s ↦ ⟪(ramp2Phi01 x.1 : ℝ → ℝ) s, (h : ℝ → ℝ) s⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s := by
    filter_upwards [ramp2Phi01_coeFn_ae x.1] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]
  have hi1 : IntervalIntegrable (fun s ↦ ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s) volume 0 x.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Icc.1 x.2).1]
    refine (hh_ioc.mono_set (Ioc_subset_Ioc_right (mem_Icc.1 x.2).2)).bdd_mul (c := 1)
      (by unfold ramp2Phi01Fn; fun_prop : Continuous (ramp2Phi01Fn x.1)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, ramp2Phi01Fn, abs_of_nonneg (by positivity)]
    have h1 : max (x.1 - s) 0 ≤ 1 := max_le (by linarith [hs.1, (mem_Icc.1 x.2).2]) zero_le_one
    have h2 : max (x.1 - s) 0 ^ 2 ≤ 1 := by nlinarith [le_max_right (x.1 - s) 0]
    linarith
  have hi2 : IntervalIntegrable (fun s ↦ ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s) volume x.1 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Icc.1 x.2).2]
    refine (hh_ioc.mono_set (Ioc_subset_Ioc_left (mem_Icc.1 x.2).1)).bdd_mul (c := 1)
      (by unfold ramp2Phi01Fn; fun_prop : Continuous (ramp2Phi01Fn x.1)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, ramp2Phi01Fn, max_eq_right (sub_nonpos.2 hs.1.le), zero_pow (by decide),
      zero_div, abs_zero]
    norm_num
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hright0 : ∫ s in x.1..1, ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s = 0 := by
    have hc : ∫ s in x.1..1, ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s = ∫ _ in x.1..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 x.2).2] at hs
      simp [ramp2Phi01Fn, max_eq_right (sub_nonpos.2 hs.1)]
    rw [hc, intervalIntegral.integral_zero]
  have hleft_eq : ∫ s in (0 : ℝ)..x.1, ramp2Phi01Fn x.1 s * (h : ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..x.1, ((x.1 - s) ^ 2 / 2) * (h : ℝ → ℝ) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (mem_Icc.1 x.2).1] at hs
    simp [ramp2Phi01Fn, max_eq_left (sub_nonneg.2 hs.2)]
  rw [hright0, add_zero, hleft_eq]

private lemma zeroBoundarySobolev01_eq_zero_of_deriv3_eq_zero
    {u : zeroBoundarySobolev01 3 2}
    (h0 : sobolevDerivL 0 1 2 3 3 le_rfl u.1 = 0) : u = 0 := by
  have hrep := (zeroBoundarySobolev01_riesz_data u).2
  have hrep0 : W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) = 0 := by
    ext x
    rw [ContinuousMap.zero_apply, hrep x, h0, inner_zero_right]
  have hw0 : sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1 = 0 :=
    W1p.intervalRepresentativeL_injective zero_lt_one (hrep0.trans (map_zero _).symm)
  have hval : Wkp.value 3 u.1 = Wkp.value 3 (0 : zeroBoundarySobolev01 3 2).1 := by
    have hv := value_sobolevDerivW1pL 0 1 2 (by decide : 0 < 3) u.1
    rw [sobolevDerivL_zero] at hv
    rw [← hv, hw0, ← W1p.valueL_apply, map_zero, Submodule.coe_zero, ← Wkp.valueL_apply, map_zero]
  exact Subtype.ext (Wkp.ext 3 hval)

/-! ### Step 3: Sharp constant and extremals for `\lambda_3(3, 0, 2, \infty)` -/

private lemma ae_norm_coeFn_le_norm_top_main {μ : Measure ℝ} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ ‖g‖ := by
  have hle : eLpNormEssSup (g : ℝ → ℝ) μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := μ)] with x hx
  have hx' : ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := hx.trans hle
  rw [← ofReal_norm] at hx'
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).1 hx'

private lemma norm_sobolevDeriv01Lp_3_0_le (u : zeroBoundarySobolev01 3 2) :
    ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ u‖ ≤
      (1 / (64 * Real.sqrt 5)) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ := by
  rw [sobolevDeriv01Lp_def]
  refine (Lp.norm_le_of_ae_bound (E := ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (C := (1 / (64 * Real.sqrt 5)) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖)
    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.sqrt_nonneg 5)))
      (norm_nonneg _)) ?_).trans_eq (by simp)
  filter_upwards [MemLp.coeFn_toLp (E := ℝ) _] with x hx
  rw [hx, Real.norm_eq_abs,
    (zeroBoundarySobolev01_riesz_data u).2 (projIcc 0 1 zero_le_one x)]
  calc |⟪sigmaKernel (projIcc 0 1 zero_le_one x).1, sobolevDerivL 0 1 2 3 3 le_rfl u.1⟫_ℝ|
      ≤ ‖sigmaKernel (projIcc 0 1 zero_le_one x).1‖ *
          ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (1 / (64 * Real.sqrt 5)) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ :=
        mul_le_mul_of_nonneg_right (norm_sigmaKernel_le (projIcc 0 1 zero_le_one x).2)
          (norm_nonneg _)

private lemma norm_sobolevDeriv01Lp_3_0_extremalFunctionUStar :
    ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar‖ = 3 / 16 := by
  have hval_half : extremalFunctionUStarFn (1 / 2) = 3 / 16 := by
    rw [extremalFunctionUStarFn_apply]
    norm_num
  have hpoly_bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |t ^ 3 * (16 * t ^ 2 - 25 * t + 10)| ≤ 3 / 16 := by
    intro t ht0 ht12
    have hq : 0 ≤ 16 * t ^ 2 - 25 * t + 10 := by nlinarith [sq_nonneg (4 * t - 25 / 8)]
    rw [abs_of_nonneg (by positivity)]
    have hid : 3 / 16 - t ^ 3 * (16 * t ^ 2 - 25 * t + 10) =
        (1 / 16 : ℝ) * (1 - 2 * t) ^ 2 * (4 * t ^ 2 * (9 - 16 * t) + 12 * t + 3) := by ring
    have hnonneg : 0 ≤ (1 / 16 : ℝ) * (1 - 2 * t) ^ 2 *
        (4 * t ^ 2 * (9 - 16 * t) + 12 * t + 3) := by
      have h1 : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 4 * t ^ 2 * (9 - 16 * t) + 12 * t + 3 := by
        have : 0 ≤ 4 * t ^ 2 * (9 - 16 * t) := mul_nonneg (by positivity) (by linarith)
        linarith
      positivity
    linarith
  have hle : ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar‖ ≤ 3 / 16 := by
    rw [sobolevDeriv01Lp_def]
    refine (Lp.norm_le_of_ae_bound (E := ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (C := 3 / 16) (by norm_num) ?_).trans_eq (by simp)
    filter_upwards [MemLp.coeFn_toLp (E := ℝ) _] with x hx
    rw [hx, Real.norm_eq_abs, intervalRepresentativeL_extremalFunctionUStar]
    set y := (projIcc 0 1 zero_le_one x : ℝ)
    have hy : y ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one x).2
    rcases le_or_gt y (1 / 2) with hy12 | hy12
    · rw [extremalFunctionUStarFn_apply, ite_eq_left hy12]
      exact hpoly_bound y (mem_Icc.1 hy).1 hy12
    · rw [extremalFunctionUStarFn_apply, ite_eq_right (not_le.2 hy12)]
      exact hpoly_bound (1 - y) (sub_nonneg.2 (mem_Icc.1 hy).2) (by linarith)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hcont : Continuous extremalFunctionUStarFn := by
    have heq : extremalFunctionUStarFn = fun x ↦
        if x ≤ 1 / 2 then x ^ 3 * (16 * x ^ 2 - 25 * x + 10)
        else (1 - x) ^ 3 * (16 * (1 - x) ^ 2 - 25 * (1 - x) + 10) := rfl
    rw [heq]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    norm_num
  have hnhds : ∀ᶠ x in 𝓝 (1 / 2 : ℝ),
      ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar‖ <
        |extremalFunctionUStarFn x| := by
    have hlim : Tendsto (fun x ↦ |extremalFunctionUStarFn x|) (𝓝 (1 / 2)) (𝓝 (3 / 16)) := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16), ← hval_half]
      exact (continuous_abs.comp hcont).continuousAt
    exact hlim.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  set a := max (1 / 4 : ℝ) (1 / 2 - δ / 2)
  set b := min (3 / 4 : ℝ) (1 / 2 + δ / 2)
  have hab : a < b := by
    have ha_le : a ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have hb_ge : 1 / 2 < b := lt_min (by norm_num) (by linarith)
    linarith
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    mem_Ioo.2 ⟨lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (mem_Ioo.1 hx).1.le),
      lt_of_le_of_lt ((mem_Ioo.1 hx).2.le.trans (min_le_left _ _)) (by norm_num)⟩
  have hne : NeBot (ae (volume.restrict (Ioo a b))) := ae_neBot.2 (by simp [hab])
  have hae1 : ∀ᵐ x ∂volume.restrict (Ioo a b),
      |(sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar : ℝ → ℝ) x| ≤
        ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_norm_coeFn_le_norm_top_main (sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar))]
      with x hx
    simpa [Real.norm_eq_abs] using hx
  have hae2 : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar : ℝ → ℝ) x =
        extremalFunctionUStarFn x := by
    rw [sobolevDeriv01Lp_def]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (MemLp.coeFn_toLp (E := ℝ) _),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2
    rw [hx1, intervalRepresentativeL_extremalFunctionUStar,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hsub hx2))]
  obtain ⟨x, hx1, hx2, hx3⟩ := (hae1.and (hae2.and (ae_restrict_mem measurableSet_Ioo))).exists
  have hdist : dist x (1 / 2) < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 := (le_max_right (1 / 4 : ℝ) (1 / 2 - δ / 2)).trans_lt (mem_Ioo.1 hx3).1
    have h2 := (mem_Ioo.1 hx3).2.trans_le (min_le_right (3 / 4 : ℝ) (1 / 2 + δ / 2))
    constructor <;> linarith
  have hgt := hball hdist
  rw [hx2] at hx1
  linarith

private lemma norm_deriv3_extremalFunctionUStar :
    ‖sobolevDerivL 0 1 2 3 3 le_rfl extremalFunctionUStar.1‖ = 12 * Real.sqrt 5 := by
  have hF0_norm : ‖extremalFunctionF0‖ = 1 / (4 * Real.sqrt 10) := by
    rw [← operatorAStar_sgnLInfty_eq]
    have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt 10) := by positivity
    have hsq_val : (1 / (4 * Real.sqrt 10)) ^ 2 = 1 / 160 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq := norm_sq_operatorAStar_sgnLInfty
    nlinarith [norm_nonneg (operatorAStar sgnLInfty), hpos]
  have hT := rescaleOpT_extremalFunctionUStar
  have hD2 : operatorD2 (rescaleOpT extremalFunctionUStar) = (-120 : ℝ) • extremalFunctionF0 := by
    rw [hT, map_smul, operatorD2_extremalFunctionV0]
  have hD2_norm : ‖operatorD2 (rescaleOpT extremalFunctionUStar)‖ = 3 * Real.sqrt 10 := by
    rw [hD2, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hF0_norm]
    have hs10 : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp [hs10]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have hratio := rescaleOpT_norm_ratio extremalFunctionUStar
  have hL1 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT extremalFunctionUStar).1 t| =
      120 * ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 extremalFunctionV0.1 t| := by
    have hae : (fun t ↦ |Wkp.value 2 (rescaleOpT extremalFunctionUStar).1 t|) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ 120 * |Wkp.value 2 extremalFunctionV0.1 t| := by
      rw [hT]
      change (fun t ↦ |Wkp.value 2 ((-120 : ℝ) • extremalFunctionV0.1) t|) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] _
      rw [Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul (-120 : ℝ) (Wkp.value 2 extremalFunctionV0.1)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_neg (by norm_num)]
      ring
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul]
  have hV0_ext : IsExtremalCStar extremalFunctionV0 :=
    (isExtremalCStar_iff extremalFunctionV0).2 ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
  have hV0_L1 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 extremalFunctionV0.1 t| = 1 / 160 := by
    rw [hV0_ext.2, constantCStar_eq, operatorD2_extremalFunctionV0, hF0_norm]
    have hs10 : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp [hs10]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have hU_L1 : ‖sobolevDeriv01Lp 3 1 (by decide) 2 1 extremalFunctionUStar‖ = 3 / 8 := by
    have hae : (fun t ↦ |Wkp.value 2 (rescaleOpT extremalFunctionUStar).1 t|) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ |W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1)
          (projIcc 0 1 zero_le_one ((t + 1) / 2))| := by
      rw [← Wkp.value_firstOrder 1 (rescaleOpT extremalFunctionUStar).1, ← Wkp.firstOrderL_apply]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleOpT extremalFunctionUStar).1),
        ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
        intervalRepresentativeL_rescaleOpT extremalFunctionUStar ⟨t, Ioo_subset_Icc_self hmem⟩,
        projIcc_of_mem zero_le_one
          ⟨by linarith [(mem_Ioo.1 hmem).1], by linarith [(mem_Ioo.1 hmem).2]⟩]
    have hL1_2 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT extremalFunctionUStar).1 t| =
        2 * ‖sobolevDeriv01Lp 3 1 (by decide) 2 1 extremalFunctionUStar‖ := by
      rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hlin : ∀ t : ℝ, |W1p.intervalRepresentativeL zero_lt_one
            (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1)
            (projIcc 0 1 zero_le_one ((t + 1) / 2))| =
          |W1p.intervalRepresentativeL zero_lt_one
            (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1)
            (projIcc 0 1 zero_le_one ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)))| := fun t ↦ by ring_nf
      simp_rw [hlin]
      rw [intervalIntegral.integral_comp_mul_add
        (fun x ↦ |W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1)
          (projIcc 0 1 zero_le_one x)|) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)]
      have h0 : (1 / 2 : ℝ) * -1 + 1 / 2 = 0 := by norm_num
      have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
      rw [h0, h1, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, L1.norm_eq_integral_norm]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1,
          |W1p.intervalRepresentativeL zero_lt_one
            (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1)
            (projIcc 0 1 zero_le_one x)| =
          ∫ x in Ioo (0 : ℝ) 1,
            ‖(sobolevDeriv01Lp 3 1 (by decide) 2 1 extremalFunctionUStar : ℝ → ℝ) x‖ := by
        rw [sobolevDeriv01Lp_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (E := ℝ) _] with x hx
        rw [hx, Real.norm_eq_abs]
      rw [hcongr]
      ring
    linarith [hL1, hV0_L1, hL1_2]
  rw [hU_L1, hL1, hV0_L1, hD2_norm] at hratio
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hne3 : ‖sobolevDerivL 0 1 2 3 3 le_rfl extremalFunctionUStar.1‖ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hratio
    rw [h10] at hratio
    field_simp [hs2, hs5] at hratio
    norm_num at hratio
  rw [h10] at hratio
  field_simp [hs2, hs5, hne3] at hratio
  rw [Real.sq_sqrt (by norm_num)] at hratio
  linarith

/-- Step 3 (`\eqref{eq:constant-WatanabeEtAl}`):
`\lambda_3(3, 0, 2, \infty) = \frac{1}{64\sqrt{5}}`. -/
theorem lambda3_3_0_2_top_eq :
    lambda3 3 0 2 ∞ = 1 / (64 * Real.sqrt 5) := by
  have hk : (0 : ℕ) < 3 := by decide
  rw [lambda3_def, dite_eq_left hk]
  have hpos : (0 : ℝ) < 1 / (64 * Real.sqrt 5) := by positivity
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, ⟨extremalFunctionUStar, extremalFunctionUStar_ne_zero, rfl⟩⟩
    · rintro r ⟨u, hu, rfl⟩
      have hne : ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ≠ 0 := fun h0 ↦
        hu (zeroBoundarySobolev01_eq_zero_of_deriv3_eq_zero (norm_eq_zero.1 h0))
      rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))]
      exact norm_sobolevDeriv01Lp_3_0_le u
  · have hmem : (1 / (64 * Real.sqrt 5) : ℝ) ∈ {r : ℝ | ∃ (u : zeroBoundarySobolev01 3 2), u ≠ 0 ∧
        r = ‖sobolevDeriv01Lp 3 0 hk 2 ∞ u‖ / ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖} := by
      refine ⟨extremalFunctionUStar, extremalFunctionUStar_ne_zero, ?_⟩
      rw [norm_sobolevDeriv01Lp_3_0_extremalFunctionUStar, norm_deriv3_extremalFunctionUStar]
      have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
      field_simp [hs5]
      ring
    refine le_csSup ?_ hmem
    refine ⟨1 / (64 * Real.sqrt 5), ?_⟩
    rintro r ⟨u, hu, rfl⟩
    have hne : ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ≠ 0 := fun h0 ↦
      hu (zeroBoundarySobolev01_eq_zero_of_deriv3_eq_zero (norm_eq_zero.1 h0))
    rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))]
    exact norm_sobolevDeriv01Lp_3_0_le u

/-- Step 3: `U_*` is an extremal function for `\lambda_3(3, 0, 2, \infty)`. -/
theorem isExtremalLambda3_3_0_2_top_extremalFunctionUStar :
    IsExtremalLambda3 3 0 2 ∞ extremalFunctionUStar := by
  refine ⟨by decide, extremalFunctionUStar_ne_zero, ?_⟩
  rw [norm_sobolevDeriv01Lp_3_0_extremalFunctionUStar, lambda3_3_0_2_top_eq,
    norm_deriv3_extremalFunctionUStar]
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hs5]
  ring

private lemma deriv3_eq_smul_sigmaKernel_half_of_extremal {u : zeroBoundarySobolev01 3 2}
    (hext : IsExtremalLambda3 3 0 2 ∞ u) :
    ∃ c : ℝ, c ≠ 0 ∧ sobolevDerivL 0 1 2 3 3 le_rfl u.1 = c • sigmaKernel (1 / 2) := by
  rcases hext with ⟨_, hu, heq⟩
  rw [lambda3_3_0_2_top_eq] at heq
  set h := sobolevDerivL 0 1 2 3 3 le_rfl u.1
  have hh_ne : h ≠ 0 := fun h0 ↦ hu (zeroBoundarySobolev01_eq_zero_of_deriv3_eq_zero h0)
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh_ne
  let w : Icc (0 : ℝ) 1 → ℝ := fun x ↦
    |W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) x|
  have hw_cont : Continuous w :=
    continuous_abs.comp (W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)).continuous
  obtain ⟨x₀, _, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
  have hnorm_le_wx0 : ‖sobolevDeriv01Lp 3 0 (by decide) 2 ∞ u‖ ≤ w x₀ := by
    rw [sobolevDeriv01Lp_def]
    refine (Lp.norm_le_of_ae_bound (E := ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (C := w x₀) (abs_nonneg _) ?_).trans_eq (by simp)
    filter_upwards [MemLp.coeFn_toLp (E := ℝ) _] with x hx
    rw [hx, Real.norm_eq_abs]
    exact hx₀_max (mem_univ _)
  have hwx0_le : w x₀ ≤ ‖sigmaKernel x₀.1‖ * ‖h‖ := by
    dsimp only [w]
    rw [(zeroBoundarySobolev01_riesz_data u).2 x₀]
    exact abs_real_inner_le_norm _ _
  have hsig_le : ‖sigmaKernel x₀.1‖ * ‖h‖ ≤ (1 / (64 * Real.sqrt 5)) * ‖h‖ :=
    mul_le_mul_of_nonneg_right (norm_sigmaKernel_le x₀.2) hh_pos.le
  have hsig_eq : ‖sigmaKernel x₀.1‖ = 1 / (64 * Real.sqrt 5) :=
    mul_right_cancel₀ hh_pos.ne' (by linarith)
  have hx₀_half : x₀.1 = 1 / 2 := (norm_sigmaKernel_eq_iff x₀.2).1 hsig_eq
  have hcs_eq : |⟪sigmaKernel (1 / 2), h⟫_ℝ| = ‖sigmaKernel (1 / 2)‖ * ‖h‖ := by
    have h1 : w x₀ = ‖sigmaKernel x₀.1‖ * ‖h‖ := by linarith
    dsimp only [w] at h1
    rw [(zeroBoundarySobolev01_riesz_data u).2 x₀, hx₀_half] at h1
    exact h1
  have hsig_half_pos : 0 < ‖sigmaKernel (1 / 2)‖ := by
    rw [← hx₀_half, hsig_eq]
    positivity
  rcases abs_cases ⟪sigmaKernel (1 / 2), h⟫_ℝ with ⟨hpos_in, _⟩ | ⟨hneg_in, _⟩
  · have hin : ⟪sigmaKernel (1 / 2), h⟫_ℝ = ‖sigmaKernel (1 / 2)‖ * ‖h‖ :=
      hpos_in.symm.trans hcs_eq
    have hdiff_zero : ‖‖h‖ • sigmaKernel (1 / 2) - ‖sigmaKernel (1 / 2)‖ • h‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh_pos.le, abs_of_nonneg hsig_half_pos.le,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hin]
      ring
    have hdiff : ‖h‖ • sigmaKernel (1 / 2) = ‖sigmaKernel (1 / 2)‖ • h :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_zero))
    refine ⟨‖h‖ / ‖sigmaKernel (1 / 2)‖, div_ne_zero hh_pos.ne' hsig_half_pos.ne', ?_⟩
    rw [div_eq_inv_mul, mul_smul, hdiff, inv_smul_smul₀ hsig_half_pos.ne']
  · have hin : ⟪sigmaKernel (1 / 2), h⟫_ℝ = -(‖sigmaKernel (1 / 2)‖ * ‖h‖) := by
      linarith [hneg_in, hcs_eq]
    have hdiff_zero : ‖‖h‖ • sigmaKernel (1 / 2) + ‖sigmaKernel (1 / 2)‖ • h‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh_pos.le, abs_of_nonneg hsig_half_pos.le,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hin]
      ring
    have hdiff : ‖h‖ • sigmaKernel (1 / 2) = -(‖sigmaKernel (1 / 2)‖ • h) :=
      add_eq_zero_iff_eq_neg.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_zero))
    refine ⟨-(‖h‖ / ‖sigmaKernel (1 / 2)‖),
      neg_ne_zero.2 (div_ne_zero hh_pos.ne' hsig_half_pos.ne'), ?_⟩
    rw [neg_smul, div_eq_inv_mul, mul_smul, hdiff, smul_neg, inv_smul_smul₀ hsig_half_pos.ne']
    exact (neg_neg h).symm

/-- Step 3: the extremal functions for `\lambda_3(3, 0, 2, \infty)` are precisely the nonzero
scalar multiples of `U_*`. -/
theorem isExtremalLambda3_3_0_2_top_iff (u : zeroBoundarySobolev01 3 2) :
    IsExtremalLambda3 3 0 2 ∞ u ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • extremalFunctionUStar := by
  constructor
  · intro hext
    obtain ⟨c, hc, hcu⟩ := deriv3_eq_smul_sigmaKernel_half_of_extremal hext
    obtain ⟨cStar, hcStar, hcU⟩ :=
      deriv3_eq_smul_sigmaKernel_half_of_extremal isExtremalLambda3_3_0_2_top_extremalFunctionUStar
    refine ⟨c / cStar, div_ne_zero hc hcStar, ?_⟩
    rw [← sub_eq_zero]
    apply zeroBoundarySobolev01_eq_zero_of_deriv3_eq_zero
    rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, hcu, hcU, smul_smul,
      div_mul_cancel₀ _ hcStar, sub_self]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨by decide, smul_ne_zero hc extremalFunctionUStar_ne_zero, ?_⟩
    let repcU := W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) (c • extremalFunctionUStar).1)
    let hm1 : MemLp (fun x ↦ repcU (projIcc (0 : ℝ) 1 zero_le_one x)) ∞
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      MemLp.of_bound (repcU.continuous.comp continuous_projIcc).aestronglyMeasurable ‖repcU‖
        (ae_of_all _ fun _ ↦ repcU.norm_coe_le_norm _)
    let repU := W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1)
    let hm2 : MemLp (fun x ↦ repU (projIcc (0 : ℝ) 1 zero_le_one x)) ∞
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      MemLp.of_bound (repU.continuous.comp continuous_projIcc).aestronglyMeasurable ‖repU‖
        (ae_of_all _ fun _ ↦ repU.norm_coe_le_norm _)
    have h0 : sobolevDeriv01Lp 3 0 (by decide) 2 ∞ (c • extremalFunctionUStar) =
        c • sobolevDeriv01Lp 3 0 (by decide) 2 ∞ extremalFunctionUStar := by
      apply Lp.ext
      rw [sobolevDeriv01Lp_def, sobolevDeriv01Lp_def]
      filter_upwards [hm1.coeFn_toLp, Lp.coeFn_smul c (hm2.toLp _), hm2.coeFn_toLp] with
        x h1 h2 h3
      dsimp only [repcU, repU] at h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, Submodule.coe_smul, map_smul, map_smul,
        ContinuousMap.smul_apply, smul_eq_mul]
    rw [h0, norm_smul, Real.norm_eq_abs, Submodule.coe_smul, map_smul, norm_smul, Real.norm_eq_abs,
      isExtremalLambda3_3_0_2_top_extremalFunctionUStar.2.2]
    ring

/-! ### Theorem 1.1:
Proof of the Nazarov--Shcheglova conjecture for `(n, p) = (3, 2)` -/

/-- **Theorem 1.1** of Jleli--Samet (`arXiv:2609.34516v1`):

1. `\lambda_3(3, 1, 2, 1) = \frac{1}{32\sqrt{5}}`.
2. The families of extremal functions in `\mathring W_2^3(0, 1)` for `\lambda_3(3, 1, 2, 1)` and
   `\lambda_3(3, 0, 2, \infty)` coincide (both equal `\{c U_* : c \ne 0\}`).
3. Every extremal function is symmetric about `x = \frac{1}{2}`. -/
theorem main_theorem :
    lambda3 3 1 2 1 = 1 / (32 * Real.sqrt 5) ∧
    (∀ u : zeroBoundarySobolev01 3 2,
      IsExtremalLambda3 3 1 2 1 u ↔ IsExtremalLambda3 3 0 2 ∞ u) ∧
    (∀ u : zeroBoundarySobolev01 3 2,
      (IsExtremalLambda3 3 1 2 1 u ∨ IsExtremalLambda3 3 0 2 ∞ u) →
        IsSymmetricMidpoint01 (by decide : 1 ≤ 3) u.1) := by
  refine ⟨lambda3_3_1_2_1_eq, ?_, ?_⟩
  · intro u
    rw [isExtremalLambda3_3_1_2_1_iff, isExtremalLambda3_3_0_2_top_iff]
  · intro u hu
    have hmul : ∃ c : ℝ, c ≠ 0 ∧ u = c • extremalFunctionUStar := by
      rcases hu with h1 | h2
      · exact (isExtremalLambda3_3_1_2_1_iff u).1 h1
      · exact (isExtremalLambda3_3_0_2_top_iff u).1 h2
    rcases hmul with ⟨c, _, rfl⟩
    intro x
    rw [Submodule.coe_smul, map_smul, map_smul, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, smul_eq_mul, isSymmetricMidpoint01_extremalFunctionUStar x]

end Papers.arxiv_2609_34516

end
