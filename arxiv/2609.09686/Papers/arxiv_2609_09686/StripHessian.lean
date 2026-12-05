module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2609_09686.StripTemplate
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strip Hessian Bound and Well-Defined Smooth Interpolant on $\mathcal U$

Formalization of Lemma `\label{lem:hessU}` (Section 4.2, lines 763–839), Corollary `\label{cor:F}`
(Section 4.3, lines 846–869), and the piecewise amplitude, gradient, and Hessian bounds on the
tubular interpolant `tubeInterpolant` (Section 4.3, lines 1026–1083) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Universal Hessian constant & strip bounds**: `stripHessConst`,
  `stripHessConst_pos`, `fderiv_stripExt_eq`, `fderiv_fderiv_stripExt_eq`,
  `norm_fderiv_stripExt_le_on_strip`, `norm_fderiv_fderiv_stripExt_le`,
  `norm_fderiv_fderiv_stripExt_le_on_segStrip`, `norm_hessianOperator_stripExt_le_on_segStrip`,
  `abs_hessianMatrix_stripExt_le_on_segStrip`.
- **Vertex quadratic gradient and Hessian bounds**: `fderiv_vertexQuad_eq`,
  `gradient_vertexQuad_eq`, `fderiv_fderiv_vertexQuad_eq`, `norm_fderiv_vertexQuad_le`,
  `norm_fderiv_fderiv_vertexQuad_le`.
- **Smooth tubular interpolant**: `tubeInterpolant`, `tubeInterpolant_def`,
  `tubeInterpolant_eq_vertexQuad`, `tubeInterpolant_eq_stripExt`, `contDiffOn_tubeInterpolant`,
  `tubeInterpolant_ge_limitVal_sub`, `tubeInterpolant_le_two_mul_delta`,
  `norm_fderiv_tubeInterpolant_le`, `norm_fderiv_fderiv_tubeInterpolant_le`,
  `norm_hessianOperator_tubeInterpolant_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 4):
- `\label{lem:hessU}`, `\label{eq:hessU}` (`lines 763–839`): `stripHessConst`,
  `norm_fderiv_fderiv_stripExt_le`, `norm_fderiv_fderiv_stripExt_le_on_segStrip`,
  `norm_hessianOperator_stripExt_le_on_segStrip`.
- `\label{cor:F}`, `\label{eq:Fdef}` (`lines 846–869`): `tubeInterpolant`,
  `tubeInterpolant_eq_vertexQuad`, `tubeInterpolant_eq_stripExt`, `contDiffOn_tubeInterpolant`.
- Interpolant amplitude, gradient, and Hessian estimates (`lines 1029–1083`):
  `tubeInterpolant_ge_limitVal_sub`, `tubeInterpolant_le_two_mul_delta`,
  `norm_fderiv_tubeInterpolant_le`, `norm_fderiv_fderiv_tubeInterpolant_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Constants and 1D Coefficient Bounds for `stripTemplate` -/

/-- Universal strip-Hessian constant `K_U = 2 + 5 C₁ + 2 C₂`. -/
def stripHessConst : ℝ :=
  2 + 5 * smoothSwitchDerivBound 1 + 2 * smoothSwitchDerivBound 2

/-- Definitional unfolding of `stripHessConst`. -/
theorem stripHessConst_def :
    stripHessConst = 2 + 5 * smoothSwitchDerivBound 1 + 2 * smoothSwitchDerivBound 2 := by
  rw [stripHessConst]

/-- Strict positivity `2 ≤ stripHessConst` and `0 < stripHessConst`. -/
theorem stripHessConst_pos : 0 < stripHessConst := by
  rw [stripHessConst_def]
  have h1 := smoothSwitchDerivBound_nonneg 1
  have h2 := smoothSwitchDerivBound_nonneg 2
  linarith

private lemma two_le_stripHessConst : 2 ≤ stripHessConst := by
  rw [stripHessConst_def]
  have h1 := smoothSwitchDerivBound_nonneg 1
  have h2 := smoothSwitchDerivBound_nonneg 2
  linarith

private lemma abs_inner_orbitGrad_normalDir_le (k j : ℕ) :
    |inner ℝ (orbitGrad k) (normalDir j)| ≤ 1 := by
  have h := abs_real_inner_le_norm (orbitGrad k) (normalDir j)
  simpa [norm_orbitGrad, norm_normalDir] using h

private lemma abs_transTilt_le (k : ℕ) (δ τ : ℝ) : |transTilt k δ τ| ≤ 1 := by
  rw [transTilt_def]
  have hs := smoothStep_mem_Icc δ (1 - δ) τ
  have h0 := abs_le.mp (abs_inner_orbitGrad_normalDir_le k k)
  have h1 := abs_le.mp (abs_inner_orbitGrad_normalDir_le (k + 1) k)
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2, h0.1, h0.2, h1.1, h1.2]

private lemma abs_deriv_transTilt_le {δ : ℝ} (hδ20 : δ ≤ 1 / 20) (k : ℕ) (τ : ℝ) :
    |deriv (transTilt k δ) τ| ≤ (20 / 9 : ℝ) * smoothSwitchDerivBound 1 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hlt : δ < 1 - δ := by linarith
  let c : ℝ := inner ℝ (orbitGrad (k + 1)) (normalDir k) - inner ℝ (orbitGrad k) (normalDir k)
  have hc : |c| ≤ 2 := by
    have h0 := abs_inner_orbitGrad_normalDir_le k k
    have h1 := abs_inner_orbitGrad_normalDir_le (k + 1) k
    exact (abs_sub _ _).trans (by linarith)
  have hd : deriv (transTilt k δ) τ = c * deriv (smoothStep δ (1 - δ)) τ := by
    have heq : transTilt k δ = fun u ↦ inner ℝ (orbitGrad k) (normalDir k) +
        c * smoothStep δ (1 - δ) u := funext fun u ↦ transTilt_def k δ u
    have hs := (contDiff_smoothStep δ (1 - δ) (n := 1)).differentiable one_ne_zero τ |>.hasDerivAt
    have hda : HasDerivAt (transTilt k δ) (c * deriv (smoothStep δ (1 - δ)) τ) τ := by
      rw [heq]; exact (hs.const_mul c).const_add _
    exact hda.deriv
  have hsbd := abs_deriv_smoothStep_le hlt τ
  have hden : (9 / 10 : ℝ) ≤ (1 - δ) - δ := by linarith
  have hsbd' : |deriv (smoothStep δ (1 - δ)) τ| ≤ (10 / 9 : ℝ) * smoothSwitchDerivBound 1 := by
    refine hsbd.trans ?_
    calc
      smoothSwitchDerivBound 1 / ((1 - δ) - δ) ≤ smoothSwitchDerivBound 1 / (9 / 10 : ℝ) :=
        div_le_div_of_nonneg_left hC1 (by norm_num) hden
      _ = (10 / 9 : ℝ) * smoothSwitchDerivBound 1 := by ring
  rw [hd, abs_mul]
  have hmul := mul_le_mul hc hsbd' (abs_nonneg _) zero_le_two
  linarith

private lemma abs_deriv_deriv_transTilt_le {δ : ℝ} (hδ20 : δ ≤ 1 / 20) (k : ℕ) (τ : ℝ) :
    |deriv (deriv (transTilt k δ)) τ| ≤ (200 / 81 : ℝ) * smoothSwitchDerivBound 2 := by
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hlt : δ < 1 - δ := by linarith
  let c : ℝ := inner ℝ (orbitGrad (k + 1)) (normalDir k) - inner ℝ (orbitGrad k) (normalDir k)
  have hc : |c| ≤ 2 := by
    have h0 := abs_inner_orbitGrad_normalDir_le k k
    have h1 := abs_inner_orbitGrad_normalDir_le (k + 1) k
    exact (abs_sub _ _).trans (by linarith)
  have heq : deriv (transTilt k δ) = fun u ↦ c * deriv (smoothStep δ (1 - δ)) u := by
    funext u
    have heq0 : transTilt k δ = fun v ↦ inner ℝ (orbitGrad k) (normalDir k) +
        c * smoothStep δ (1 - δ) v := funext fun v ↦ transTilt_def k δ v
    have hs := (contDiff_smoothStep δ (1 - δ) (n := 1)).differentiable one_ne_zero u |>.hasDerivAt
    have hda : HasDerivAt (transTilt k δ) (c * deriv (smoothStep δ (1 - δ)) u) u := by
      rw [heq0]; exact (hs.const_mul c).const_add _
    exact hda.deriv
  have hcd1 : ContDiff ℝ 1 (deriv (smoothStep δ (1 - δ))) := by
    have hf : deriv (smoothStep δ (1 - δ)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (smoothStep δ (1 - δ)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_smoothStep δ (1 - δ) (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hd2 : deriv (deriv (transTilt k δ)) τ = c * deriv (deriv (smoothStep δ (1 - δ))) τ := by
    have hs := (hcd1.differentiable one_ne_zero τ).hasDerivAt
    rw [heq]
    exact (hs.const_mul c).deriv
  have hsbd := abs_deriv_deriv_smoothStep_le hlt τ
  have hden : (81 / 100 : ℝ) ≤ ((1 - δ) - δ) ^ 2 := by
    have h1 : (9 / 10 : ℝ) ≤ (1 - δ) - δ := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num) h1 2
    norm_num at hsq; exact hsq
  have hsbd' : |deriv (deriv (smoothStep δ (1 - δ))) τ| ≤
      (100 / 81 : ℝ) * smoothSwitchDerivBound 2 := by
    refine hsbd.trans ?_
    calc
      smoothSwitchDerivBound 2 / ((1 - δ) - δ) ^ 2 ≤
          smoothSwitchDerivBound 2 / (81 / 100 : ℝ) :=
        div_le_div_of_nonneg_left hC2 (by norm_num) hden
      _ = (100 / 81 : ℝ) * smoothSwitchDerivBound 2 := by ring
  rw [hd2, abs_mul]
  have hmul := mul_le_mul hc hsbd' (abs_nonneg _) zero_le_two
  linarith

private lemma surplus_add_vertexCurv_le {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) :
    max (vertexCurv k) (vertexCurv (k + 1)) + surplusHeight δ k ≤ 1 / δ := by
  have ha0 : 0 ≤ vertexCurv k := vertexCurv_nonneg k
  have ha1 : 0 < vertexCurv (k + 1) := vertexCurv_pos k
  have hratio : vertexCurv k < 2 * vertexCurv (k + 1) := vertexCurv_lt_two_mul_succ k
  have hmax : max (vertexCurv k) (vertexCurv (k + 1)) ≤ vertexCurv k + vertexCurv (k + 1) :=
    max_le (le_add_of_nonneg_right ha1.le) (le_add_of_nonneg_left ha0)
  rw [surplusHeight_def]
  have hlt : vertexCurv (k + 1) / δ - (3 / 2 : ℝ) * (vertexCurv k + vertexCurv (k + 1)) +
      (vertexCurv k + vertexCurv (k + 1)) < vertexCurv (k + 1) / δ := by linarith
  have hle : vertexCurv (k + 1) / δ ≤ 1 / δ :=
    div_le_div_of_nonneg_right (vertexCurv_le_one (k + 1)) hδ0.le
  linarith

private lemma abs_deriv_unilateralLeft_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (unilateralLeft δ k lam) τ| ≤ smoothSwitchDerivBound 1 / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hlt1 : δ < 2 * δ := by linarith
  have hlt2 : 2 * δ < 3 * δ := by linarith
  have hs1 := (contDiff_smoothStep δ (2 * δ) (n := 1)).differentiable one_ne_zero τ |>.hasDerivAt
  have hw := (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 1)).differentiable
    one_ne_zero τ |>.hasDerivAt
  have hd : HasDerivAt (unilateralLeft δ k lam)
      (vertexCurv k * (-deriv (smoothStep δ (2 * δ)) τ) +
        lam * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ) τ := by
    have heq : unilateralLeft δ k lam = fun u ↦
        vertexCurv k * (1 - smoothStep δ (2 * δ) u) +
          lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) u :=
      funext fun u ↦ unilateralLeft_def δ k lam u
    rw [heq]
    convert (((hasDerivAt_const τ (1 : ℝ)).fun_sub hs1).const_mul (vertexCurv k)).fun_add
      (hw.const_mul (lam * surplusHeight δ k)) using 1
    ring
  rw [hd.deriv]
  have h1 : |deriv (smoothStep δ (2 * δ)) τ| ≤ smoothSwitchDerivBound 1 / δ := by
    simpa [show 2 * δ - δ = δ by ring] using abs_deriv_smoothStep_le hlt1 τ
  have h2 : |deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| ≤
      smoothSwitchDerivBound 1 / δ := by
    simpa [show 2 * δ - δ = δ by ring, show 3 * δ - 2 * δ = δ by ring] using
      abs_deriv_smoothWindow_le hlt1 le_rfl hlt2 τ
  have htri : |vertexCurv k * -deriv (smoothStep δ (2 * δ)) τ +
      lam * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| ≤
      vertexCurv k * |deriv (smoothStep δ (2 * δ)) τ| +
        (lam * surplusHeight δ k) * |deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (vertexCurv_nonneg k),
      abs_of_nonneg (mul_nonneg hlam.1 hM)]
  have hcoef : vertexCurv k + lam * surplusHeight δ k ≤ 1 / δ := by
    have hle1 : vertexCurv k ≤ max (vertexCurv k) (vertexCurv (k + 1)) := le_max_left _ _
    have hle2 : lam * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.2]
    linarith [surplus_add_vertexCurv_le hδ0 k]
  calc
    |vertexCurv k * -deriv (smoothStep δ (2 * δ)) τ +
        lam * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ|
      ≤ vertexCurv k * (smoothSwitchDerivBound 1 / δ) +
          (lam * surplusHeight δ k) * (smoothSwitchDerivBound 1 / δ) :=
        htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left h1 (vertexCurv_nonneg k))
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam.1 hM)))
    _ = (vertexCurv k + lam * surplusHeight δ k) * (smoothSwitchDerivBound 1 / δ) := by ring
    _ ≤ (1 / δ) * (smoothSwitchDerivBound 1 / δ) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = smoothSwitchDerivBound 1 / δ ^ 2 := by ring

private lemma abs_deriv_unilateralRight_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (unilateralRight δ k lam) τ| ≤ smoothSwitchDerivBound 1 / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hlt1 : δ < 2 * δ := by linarith
  have hlt2 : 2 * δ < 3 * δ := by linarith
  have hs1 := (contDiff_smoothStep δ (2 * δ) (n := 1)).differentiable one_ne_zero τ |>.hasDerivAt
  have hw := (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 1)).differentiable
    one_ne_zero τ |>.hasDerivAt
  have hd : HasDerivAt (unilateralRight δ k lam)
      (vertexCurv (k + 1) * (-deriv (smoothStep δ (2 * δ)) τ) +
        (1 - lam) * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ) τ := by
    have heq : unilateralRight δ k lam = fun u ↦
        vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) u) +
          (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) u :=
      funext fun u ↦ unilateralRight_def δ k lam u
    rw [heq]
    convert (((hasDerivAt_const τ (1 : ℝ)).fun_sub hs1).const_mul (vertexCurv (k + 1))).fun_add
      (hw.const_mul ((1 - lam) * surplusHeight δ k)) using 1
    ring
  rw [hd.deriv]
  have h1 : |deriv (smoothStep δ (2 * δ)) τ| ≤ smoothSwitchDerivBound 1 / δ := by
    simpa [show 2 * δ - δ = δ by ring] using abs_deriv_smoothStep_le hlt1 τ
  have h2 : |deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| ≤
      smoothSwitchDerivBound 1 / δ := by
    simpa [show 2 * δ - δ = δ by ring, show 3 * δ - 2 * δ = δ by ring] using
      abs_deriv_smoothWindow_le hlt1 le_rfl hlt2 τ
  have htri : |vertexCurv (k + 1) * -deriv (smoothStep δ (2 * δ)) τ +
      (1 - lam) * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| ≤
      vertexCurv (k + 1) * |deriv (smoothStep δ (2 * δ)) τ| +
        ((1 - lam) * surplusHeight δ k) *
          |deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (vertexCurv_pos k).le,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) hM)]
  have hcoef : vertexCurv (k + 1) + (1 - lam) * surplusHeight δ k ≤ 1 / δ := by
    have hle1 : vertexCurv (k + 1) ≤ max (vertexCurv k) (vertexCurv (k + 1)) := le_max_right _ _
    have hle2 : (1 - lam) * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.1]
    linarith [surplus_add_vertexCurv_le hδ0 k]
  calc
    |vertexCurv (k + 1) * -deriv (smoothStep δ (2 * δ)) τ +
        (1 - lam) * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) τ|
      ≤ vertexCurv (k + 1) * (smoothSwitchDerivBound 1 / δ) +
          ((1 - lam) * surplusHeight δ k) * (smoothSwitchDerivBound 1 / δ) :=
        htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left h1 (vertexCurv_pos k).le)
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr hlam.2) hM)))
    _ = (vertexCurv (k + 1) + (1 - lam) * surplusHeight δ k) *
          (smoothSwitchDerivBound 1 / δ) := by ring
    _ ≤ (1 / δ) * (smoothSwitchDerivBound 1 / δ) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = smoothSwitchDerivBound 1 / δ ^ 2 := by ring

private lemma abs_deriv_deriv_unilateralLeft_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (deriv (unilateralLeft δ k lam)) τ| ≤ smoothSwitchDerivBound 2 / δ ^ 3 := by
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hlt1 : δ < 2 * δ := by linarith
  have hlt2 : 2 * δ < 3 * δ := by linarith
  have hderiv_eq : deriv (unilateralLeft δ k lam) = fun u ↦
      vertexCurv k * (-deriv (smoothStep δ (2 * δ)) u) +
        lam * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) u := by
    funext u
    have hs1 := (contDiff_smoothStep δ (2 * δ) (n := 1)).differentiable one_ne_zero u |>.hasDerivAt
    have hw := (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 1)).differentiable
      one_ne_zero u |>.hasDerivAt
    have heq : unilateralLeft δ k lam = fun v ↦
        vertexCurv k * (1 - smoothStep δ (2 * δ) v) +
          lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) v :=
      funext fun v ↦ unilateralLeft_def δ k lam v
    have hd : HasDerivAt (unilateralLeft δ k lam)
        (vertexCurv k * (-deriv (smoothStep δ (2 * δ)) u) +
          lam * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) u) u := by
      rw [heq]
      convert (((hasDerivAt_const u (1 : ℝ)).fun_sub hs1).const_mul (vertexCurv k)).fun_add
        (hw.const_mul (lam * surplusHeight δ k)) using 1
      ring
    exact hd.deriv
  have hcd_s : ContDiff ℝ 1 (deriv (smoothStep δ (2 * δ))) := by
    have hf : deriv (smoothStep δ (2 * δ)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (smoothStep δ (2 * δ)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_smoothStep δ (2 * δ) (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hcd_w : ContDiff ℝ 1 (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) := by
    have hf : deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          (fderiv ℝ (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 2)).fderiv_right
        (m := 1) (by norm_num))
  have hd2 : HasDerivAt (deriv (unilateralLeft δ k lam))
      (vertexCurv k * (-deriv (deriv (smoothStep δ (2 * δ))) τ) +
        lam * surplusHeight δ k *
          deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ) τ := by
    rw [hderiv_eq]
    have hs := (hcd_s.differentiable one_ne_zero τ).hasDerivAt.neg.const_mul (vertexCurv k)
    have hw := (hcd_w.differentiable one_ne_zero τ).hasDerivAt.const_mul (lam * surplusHeight δ k)
    exact hs.fun_add hw
  rw [hd2.deriv]
  have h1 : |deriv (deriv (smoothStep δ (2 * δ))) τ| ≤ smoothSwitchDerivBound 2 / δ ^ 2 := by
    simpa [show 2 * δ - δ = δ by ring] using abs_deriv_deriv_smoothStep_le hlt1 τ
  have h2 : |deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| ≤
      smoothSwitchDerivBound 2 / δ ^ 2 := by
    simpa [show 2 * δ - δ = δ by ring, show 3 * δ - 2 * δ = δ by ring] using
      abs_deriv_deriv_smoothWindow_le hlt1 le_rfl hlt2 τ
  have htri : |vertexCurv k * -deriv (deriv (smoothStep δ (2 * δ))) τ +
      lam * surplusHeight δ k * deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| ≤
      vertexCurv k * |deriv (deriv (smoothStep δ (2 * δ))) τ| +
        (lam * surplusHeight δ k) *
          |deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (vertexCurv_nonneg k),
      abs_of_nonneg (mul_nonneg hlam.1 hM)]
  have hcoef : vertexCurv k + lam * surplusHeight δ k ≤ 1 / δ := by
    have hle1 : vertexCurv k ≤ max (vertexCurv k) (vertexCurv (k + 1)) := le_max_left _ _
    have hle2 : lam * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.2]
    linarith [surplus_add_vertexCurv_le hδ0 k]
  calc
    |vertexCurv k * -deriv (deriv (smoothStep δ (2 * δ))) τ +
        lam * surplusHeight δ k * deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ|
      ≤ vertexCurv k * (smoothSwitchDerivBound 2 / δ ^ 2) +
          (lam * surplusHeight δ k) * (smoothSwitchDerivBound 2 / δ ^ 2) :=
        htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left h1 (vertexCurv_nonneg k))
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam.1 hM)))
    _ = (vertexCurv k + lam * surplusHeight δ k) * (smoothSwitchDerivBound 2 / δ ^ 2) := by ring
    _ ≤ (1 / δ) * (smoothSwitchDerivBound 2 / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = smoothSwitchDerivBound 2 / δ ^ 3 := by ring

private lemma abs_deriv_deriv_unilateralRight_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (deriv (unilateralRight δ k lam)) τ| ≤ smoothSwitchDerivBound 2 / δ ^ 3 := by
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hlt1 : δ < 2 * δ := by linarith
  have hlt2 : 2 * δ < 3 * δ := by linarith
  have hderiv_eq : deriv (unilateralRight δ k lam) = fun u ↦
      vertexCurv (k + 1) * (-deriv (smoothStep δ (2 * δ)) u) +
        (1 - lam) * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) u := by
    funext u
    have hs1 := (contDiff_smoothStep δ (2 * δ) (n := 1)).differentiable one_ne_zero u |>.hasDerivAt
    have hw := (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 1)).differentiable
      one_ne_zero u |>.hasDerivAt
    have heq : unilateralRight δ k lam = fun v ↦
        vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) v) +
          (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) v :=
      funext fun v ↦ unilateralRight_def δ k lam v
    have hd : HasDerivAt (unilateralRight δ k lam)
        (vertexCurv (k + 1) * (-deriv (smoothStep δ (2 * δ)) u) +
          (1 - lam) * surplusHeight δ k * deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) u) u := by
      rw [heq]
      convert (((hasDerivAt_const u (1 : ℝ)).fun_sub hs1).const_mul (vertexCurv (k + 1))).fun_add
        (hw.const_mul ((1 - lam) * surplusHeight δ k)) using 1
      ring
    exact hd.deriv
  have hcd_s : ContDiff ℝ 1 (deriv (smoothStep δ (2 * δ))) := by
    have hf : deriv (smoothStep δ (2 * δ)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (smoothStep δ (2 * δ)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_smoothStep δ (2 * δ) (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hcd_w : ContDiff ℝ 1 (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) := by
    have hf : deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          (fderiv ℝ (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 2)).fderiv_right
        (m := 1) (by norm_num))
  have hd2 : HasDerivAt (deriv (unilateralRight δ k lam))
      (vertexCurv (k + 1) * (-deriv (deriv (smoothStep δ (2 * δ))) τ) +
        (1 - lam) * surplusHeight δ k *
          deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ) τ := by
    rw [hderiv_eq]
    have hs := (hcd_s.differentiable one_ne_zero τ).hasDerivAt.neg.const_mul (vertexCurv (k + 1))
    have hw := (hcd_w.differentiable one_ne_zero τ).hasDerivAt.const_mul
      ((1 - lam) * surplusHeight δ k)
    exact hs.fun_add hw
  rw [hd2.deriv]
  have h1 : |deriv (deriv (smoothStep δ (2 * δ))) τ| ≤ smoothSwitchDerivBound 2 / δ ^ 2 := by
    simpa [show 2 * δ - δ = δ by ring] using abs_deriv_deriv_smoothStep_le hlt1 τ
  have h2 : |deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| ≤
      smoothSwitchDerivBound 2 / δ ^ 2 := by
    simpa [show 2 * δ - δ = δ by ring, show 3 * δ - 2 * δ = δ by ring] using
      abs_deriv_deriv_smoothWindow_le hlt1 le_rfl hlt2 τ
  have htri : |vertexCurv (k + 1) * -deriv (deriv (smoothStep δ (2 * δ))) τ +
      (1 - lam) * surplusHeight δ k * deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| ≤
      vertexCurv (k + 1) * |deriv (deriv (smoothStep δ (2 * δ))) τ| +
        ((1 - lam) * surplusHeight δ k) *
          |deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (vertexCurv_pos k).le,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) hM)]
  have hcoef : vertexCurv (k + 1) + (1 - lam) * surplusHeight δ k ≤ 1 / δ := by
    have hle1 : vertexCurv (k + 1) ≤ max (vertexCurv k) (vertexCurv (k + 1)) := le_max_right _ _
    have hle2 : (1 - lam) * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.1]
    linarith [surplus_add_vertexCurv_le hδ0 k]
  calc
    |vertexCurv (k + 1) * -deriv (deriv (smoothStep δ (2 * δ))) τ +
        (1 - lam) * surplusHeight δ k * deriv (deriv (smoothWindow δ (2 * δ) (2 * δ) (3 * δ))) τ|
      ≤ vertexCurv (k + 1) * (smoothSwitchDerivBound 2 / δ ^ 2) +
          ((1 - lam) * surplusHeight δ k) * (smoothSwitchDerivBound 2 / δ ^ 2) :=
        htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left h1 (vertexCurv_pos k).le)
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr hlam.2) hM)))
    _ = (vertexCurv (k + 1) + (1 - lam) * surplusHeight δ k) *
          (smoothSwitchDerivBound 2 / δ ^ 2) := by ring
    _ ≤ (1 / δ) * (smoothSwitchDerivBound 2 / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = smoothSwitchDerivBound 2 / δ ^ 3 := by ring

private lemma abs_deriv_axialCurv_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (axialCurv δ k lam) τ| ≤ 2 * smoothSwitchDerivBound 1 / δ ^ 2 := by
  have heq : axialCurv δ k lam = fun u ↦
      unilateralLeft δ k lam u + unilateralRight δ k lam (1 - u) :=
    funext fun u ↦ axialCurv_def δ k lam u
  have hl := (contDiff_unilateralLeft δ k lam (n := 1)).differentiable one_ne_zero τ |>.hasDerivAt
  have hr : HasDerivAt (fun u ↦ unilateralRight δ k lam (1 - u))
      (-deriv (unilateralRight δ k lam) (1 - τ)) τ := by
    have h0 := ((contDiff_unilateralRight δ k lam (n := 1)).differentiable one_ne_zero
      (1 - τ) |>.hasDerivAt).comp τ ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ))
    simpa [Function.comp_def, mul_neg_one] using h0
  have hd : deriv (axialCurv δ k lam) τ =
      deriv (unilateralLeft δ k lam) τ - deriv (unilateralRight δ k lam) (1 - τ) := by
    rw [heq, (hl.fun_add hr).deriv, ← sub_eq_add_neg]
  rw [hd]
  have h1 := abs_deriv_unilateralLeft_le hδ0 hδ20 k hlam τ
  have h2 := abs_deriv_unilateralRight_le hδ0 hδ20 k hlam (1 - τ)
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma abs_deriv_deriv_axialCurv_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    |deriv (deriv (axialCurv δ k lam)) τ| ≤ 2 * smoothSwitchDerivBound 2 / δ ^ 3 := by
  have hderiv_eq : deriv (axialCurv δ k lam) = fun u ↦
      deriv (unilateralLeft δ k lam) u - deriv (unilateralRight δ k lam) (1 - u) := by
    funext u
    have heq : axialCurv δ k lam = fun v ↦
        unilateralLeft δ k lam v + unilateralRight δ k lam (1 - v) :=
      funext fun v ↦ axialCurv_def δ k lam v
    have hl := (contDiff_unilateralLeft δ k lam (n := 1)).differentiable one_ne_zero u
      |>.hasDerivAt
    have hr' : HasDerivAt (fun v ↦ unilateralRight δ k lam (1 - v))
        (-deriv (unilateralRight δ k lam) (1 - u)) u := by
      have h0 := ((contDiff_unilateralRight δ k lam (n := 1)).differentiable one_ne_zero
        (1 - u) |>.hasDerivAt).comp u ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))
      simpa [Function.comp_def, mul_neg_one] using h0
    rw [heq, (hl.fun_add hr').deriv, ← sub_eq_add_neg]
  have hcd_l : ContDiff ℝ 1 (deriv (unilateralLeft δ k lam)) := by
    have hf : deriv (unilateralLeft δ k lam) = fun t ↦
        ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (unilateralLeft δ k lam) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_unilateralLeft δ k lam (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hcd_r : ContDiff ℝ 1 (deriv (unilateralRight δ k lam)) := by
    have hf : deriv (unilateralRight δ k lam) = fun t ↦
        ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (unilateralRight δ k lam) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_unilateralRight δ k lam (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hl2 := (hcd_l.differentiable one_ne_zero τ).hasDerivAt
  have hr2 : HasDerivAt (fun u ↦ deriv (unilateralRight δ k lam) (1 - u))
      (-deriv (deriv (unilateralRight δ k lam)) (1 - τ)) τ := by
    have h0 := ((hcd_r.differentiable one_ne_zero (1 - τ)).hasDerivAt).comp τ
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ))
    simpa [Function.comp_def, mul_neg_one] using h0
  have hd2 : deriv (deriv (axialCurv δ k lam)) τ =
      deriv (deriv (unilateralLeft δ k lam)) τ +
        deriv (deriv (unilateralRight δ k lam)) (1 - τ) := by
    rw [hderiv_eq]
    convert (hl2.fun_sub hr2).deriv using 1
    ring
  rw [hd2]
  have h1 := abs_deriv_deriv_unilateralLeft_le hδ0 hδ20 k hlam τ
  have h2 := abs_deriv_deriv_unilateralRight_le hδ0 hδ20 k hlam (1 - τ)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma abs_axialVel_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |axialVel δ k lam τ| ≤ 1 := by
  have hi : ∀ a b, IntervalIntegrable (axialCurv δ k lam) volume a b := fun a b ↦
    (contDiff_axialCurv δ k lam (n := 0)).continuous.intervalIntegrable a b
  have hge : axialVel δ k lam 0 ≤ axialVel δ k lam τ := by
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..τ, axialCurv δ k lam u :=
      intervalIntegral.integral_nonneg hτ.1 fun u _ ↦ axialCurv_nonneg hδ0 hδ20 k hlam u
    rw [axialVel_zero, axialVel_def]; linarith
  have hle : axialVel δ k lam τ ≤ axialVel δ k lam 1 := by
    have hnn : 0 ≤ ∫ u in τ..1, axialCurv δ k lam u :=
      intervalIntegral.integral_nonneg hτ.2 fun u _ ↦ axialCurv_nonneg hδ0 hδ20 k hlam u
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ 1)
    rw [axialVel_def, axialVel_def]; linarith
  rw [axialVel_zero, dirDeriv_eq_neg_zoutendijkCos, ← vertexCurv_succ] at hge
  rw [axialVel_one hδ0 hδ20 k lam] at hle
  rw [abs_le]
  exact ⟨by linarith [vertexCurv_le_one (k + 1)], by linarith⟩

/-! ### 2. Exact Derivatives and Hessian Bounds for `stripExt` and `vertexQuad` -/

private lemma hasFDerivAt_fermiTau (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fermiTau k) (innerSL ℝ (stepDir k)) x := by
  convert (hasGradientAt_fermiTau k x).hasFDerivAt using 1
  ext v; simp

private lemma hasFDerivAt_fermiN (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fermiN k) (innerSL ℝ (normalDir k)) x := by
  convert (hasGradientAt_fermiN k x).hasFDerivAt using 1
  ext v; simp

private lemma norm_innerSL_stepDir (k : ℕ) : ‖innerSL ℝ (stepDir k)‖ = 1 := by
  simp [norm_stepDir]

private lemma norm_innerSL_normalDir (k : ℕ) : ‖innerSL ℝ (normalDir k)‖ = 1 := by
  simp [norm_normalDir]

/-- First Fréchet derivative of `stripExt δ lam k` expressed in the Fermi basis `{s_k, ν_k}`. -/
theorem fderiv_stripExt_eq (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (stripExt δ lam k) x =
      (axialVel δ k (lam k) (fermiTau k x) +
          deriv (transTilt k δ) (fermiTau k x) * fermiN k x +
          (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x ^ 2) •
          innerSL ℝ (stepDir k) +
        (transTilt k δ (fermiTau k x) +
          axialCurv δ k (lam k) (fermiTau k x) * fermiN k x) • innerSL ℝ (normalDir k) := by
  have heq : stripExt δ lam k = fun y ↦
      axialProfile δ lam k (fermiTau k y) + transTilt k δ (fermiTau k y) * fermiN k y +
        (1 / 2 : ℝ) * (axialCurv δ k (lam k) (fermiTau k y) * fermiN k y ^ 2) := by
    funext y; rw [stripExt_def, stripTemplate_def]; ring
  have h1 : HasFDerivAt (fun y ↦ axialProfile δ lam k (fermiTau k y))
      (axialVel δ k (lam k) (fermiTau k x) • innerSL ℝ (stepDir k)) x :=
    (hasDerivAt_axialProfile δ lam k (fermiTau k x)).comp_hasFDerivAt x (hasFDerivAt_fermiTau k x)
  have hb_comp : HasFDerivAt (fun y ↦ transTilt k δ (fermiTau k y))
      (deriv (transTilt k δ) (fermiTau k x) • innerSL ℝ (stepDir k)) x :=
    ((contDiff_transTilt k δ (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_fermiTau k x)
  have h2 : HasFDerivAt (fun y ↦ transTilt k δ (fermiTau k y) * fermiN k y)
      ((deriv (transTilt k δ) (fermiTau k x) * fermiN k x) • innerSL ℝ (stepDir k) +
        transTilt k δ (fermiTau k x) • innerSL ℝ (normalDir k)) x := by
    convert hb_comp.fun_mul (hasFDerivAt_fermiN k x) using 1
    ext v; simp; ring
  have ha2_comp : HasFDerivAt (fun y ↦ axialCurv δ k (lam k) (fermiTau k y))
      (deriv (axialCurv δ k (lam k)) (fermiTau k x) • innerSL ℝ (stepDir k)) x :=
    ((contDiff_axialCurv δ k (lam k) (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_hasFDerivAt x (hasFDerivAt_fermiTau k x)
  have hN2 : HasFDerivAt (fun y ↦ fermiN k y ^ 2)
      ((2 * fermiN k x) • innerSL ℝ (normalDir k)) x := by
    simpa [pow_one] using ((hasFDerivAt_fermiN k x).pow 2)
  have h3 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (axialCurv δ k (lam k) (fermiTau k y) *
        fermiN k y ^ 2))
      (((1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x ^ 2) •
          innerSL ℝ (stepDir k) +
        (axialCurv δ k (lam k) (fermiTau k x) * fermiN k x) • innerSL ℝ (normalDir k)) x := by
    convert (ha2_comp.fun_mul hN2).const_mul (1 / 2 : ℝ) using 1
    ext v; simp; ring
  rw [heq, ((h1.fun_add h2).fun_add h3).fderiv]
  ext v; simp; ring

/-- Second Fréchet derivative of `stripExt δ lam k` expressed in the Fermi basis `{s_k, ν_k}`. -/
theorem fderiv_fderiv_stripExt_eq (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (stripExt δ lam k)) x =
      ((axialCurv δ k (lam k) (fermiTau k x) +
            deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x +
            (1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) *
              fermiN k x ^ 2) • innerSL ℝ (stepDir k) +
          (deriv (transTilt k δ) (fermiTau k x) +
            deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) •
            innerSL ℝ (normalDir k)).smulRight (innerSL ℝ (stepDir k)) +
        ((deriv (transTilt k δ) (fermiTau k x) +
            deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) •
            innerSL ℝ (stepDir k) +
          axialCurv δ k (lam k) (fermiTau k x) • innerSL ℝ (normalDir k)).smulRight
          (innerSL ℝ (normalDir k)) := by
  let S := innerSL ℝ (stepDir k)
  let N := innerSL ℝ (normalDir k)
  let p₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    axialVel δ k (lam k) (fermiTau k y) +
      deriv (transTilt k δ) (fermiTau k y) * fermiN k y +
      (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k y) * fermiN k y ^ 2
  let p₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    transTilt k δ (fermiTau k y) + axialCurv δ k (lam k) (fermiTau k y) * fermiN k y
  have heq : fderiv ℝ (stripExt δ lam k) = fun y ↦ p₁ y • S + p₂ y • N :=
    funext fun y ↦ fderiv_stripExt_eq δ lam k y
  have hcd_b : ContDiff ℝ 1 (deriv (transTilt k δ)) := by
    have hf : deriv (transTilt k δ) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (transTilt k δ) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_transTilt k δ (n := 2)).fderiv_right (m := 1) (by norm_num))
  have hcd_a : ContDiff ℝ 1 (deriv (axialCurv δ k (lam k))) := by
    have hf : deriv (axialCurv δ k (lam k)) =
        fun t ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          (fderiv ℝ (axialCurv δ k (lam k)) t) := rfl
    rw [hf]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_axialCurv δ k (lam k) (n := 2)).fderiv_right (m := 1) (by norm_num))
  have ha1 : HasFDerivAt (fun y ↦ axialVel δ k (lam k) (fermiTau k y))
      (axialCurv δ k (lam k) (fermiTau k x) • S) x :=
    (hasDerivAt_axialVel δ k (lam k) (fermiTau k x)).comp_hasFDerivAt x (hasFDerivAt_fermiTau k x)
  have hd1 : HasFDerivAt (fun y ↦ deriv (transTilt k δ) (fermiTau k y))
      (deriv (deriv (transTilt k δ)) (fermiTau k x) • S) x := by
    simpa [Function.comp_def] using
      (hcd_b.differentiable one_ne_zero (fermiTau k x)).hasDerivAt.comp_hasFDerivAt
        x (hasFDerivAt_fermiTau k x)
  have hb1 : HasFDerivAt (fun y ↦ deriv (transTilt k δ) (fermiTau k y) * fermiN k y)
      ((deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x) • S +
        deriv (transTilt k δ) (fermiTau k x) • N) x := by
    convert hd1.fun_mul (hasFDerivAt_fermiN k x) using 1
    ext v; simp [S, N]; ring
  have ha3_comp : HasFDerivAt (fun y ↦ deriv (axialCurv δ k (lam k)) (fermiTau k y))
      (deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) • S) x := by
    simpa [Function.comp_def] using
      (hcd_a.differentiable one_ne_zero (fermiTau k x)).hasDerivAt.comp_hasFDerivAt
        x (hasFDerivAt_fermiTau k x)
  have hN2 : HasFDerivAt (fun y ↦ fermiN k y ^ 2) ((2 * fermiN k x) • N) x := by
    simpa [pow_one, N] using ((hasFDerivAt_fermiN k x).pow 2)
  have ha3N2 : HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k y) * fermiN k y ^ 2)
      (((1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) * fermiN k x ^ 2) • S +
        (deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) • N) x := by
    have hm : (fun y ↦ (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k y) *
          fermiN k y ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * (deriv (axialCurv δ k (lam k)) (fermiTau k y) *
          fermiN k y ^ 2) := funext fun y ↦ by ring
    rw [hm]
    convert (ha3_comp.fun_mul hN2).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [S, N]; ring
  have hp1 : HasFDerivAt p₁
      ((axialCurv δ k (lam k) (fermiTau k x) +
            deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x +
            (1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) *
              fermiN k x ^ 2) • S +
          (deriv (transTilt k δ) (fermiTau k x) +
            deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) • N) x := by
    convert ((ha1.fun_add hb1).fun_add ha3N2) using 1
    ext v; simp [S, N]; ring
  have hb0 : HasFDerivAt (fun y ↦ transTilt k δ (fermiTau k y))
      (deriv (transTilt k δ) (fermiTau k x) • S) x :=
    ((contDiff_transTilt k δ (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_fermiTau k x)
  have ha2_comp : HasFDerivAt (fun y ↦ axialCurv δ k (lam k) (fermiTau k y))
      (deriv (axialCurv δ k (lam k)) (fermiTau k x) • S) x := by
    simpa [Function.comp_def] using
      ((contDiff_axialCurv δ k (lam k) (n := 1)).differentiable one_ne_zero _).hasDerivAt
        |>.comp_hasFDerivAt x (hasFDerivAt_fermiTau k x)
  have ha2N : HasFDerivAt (fun y ↦ axialCurv δ k (lam k) (fermiTau k y) * fermiN k y)
      ((deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) • S +
        axialCurv δ k (lam k) (fermiTau k x) • N) x := by
    convert ha2_comp.fun_mul (hasFDerivAt_fermiN k x) using 1
    ext v; simp [S, N]; ring
  have hp2 : HasFDerivAt p₂
      ((deriv (transTilt k δ) (fermiTau k x) +
            deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x) • S +
          axialCurv δ k (lam k) (fermiTau k x) • N) x := by
    convert hb0.fun_add ha2N using 1
    ext v; simp [S, N]; ring
  rw [heq, ((hp1.smul_const S).fun_add (hp2.smul_const N)).fderiv]

private lemma norm_smulRight_pair_le (k : ℕ) (h11 h12 h22 : ℝ) :
    ‖(h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)).smulRight
          (innerSL ℝ (stepDir k)) +
        (h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)).smulRight
          (innerSL ℝ (normalDir k))‖ ≤
      |h11| + 2 * |h12| + |h22| := by
  have hS := norm_innerSL_stepDir k
  have hN := norm_innerSL_normalDir k
  have hS1 : ‖h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)‖ ≤ |h11| + |h12| := by
    calc ‖h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)‖
        ≤ ‖h11 • innerSL ℝ (stepDir k)‖ + ‖h12 • innerSL ℝ (normalDir k)‖ := norm_add_le _ _
      _ = |h11| + |h12| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hS, hN, mul_one, mul_one]
  have hN1 : ‖h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)‖ ≤ |h12| + |h22| := by
    calc ‖h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)‖
        ≤ ‖h12 • innerSL ℝ (stepDir k)‖ + ‖h22 • innerSL ℝ (normalDir k)‖ := norm_add_le _ _
      _ = |h12| + |h22| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hS, hN, mul_one, mul_one]
  calc ‖(h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)).smulRight
            (innerSL ℝ (stepDir k)) +
          (h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)).smulRight
            (innerSL ℝ (normalDir k))‖
      ≤ ‖(h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)).smulRight
            (innerSL ℝ (stepDir k))‖ +
          ‖(h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)).smulRight
            (innerSL ℝ (normalDir k))‖ := norm_add_le _ _
    _ = ‖h11 • innerSL ℝ (stepDir k) + h12 • innerSL ℝ (normalDir k)‖ * 1 +
          ‖h12 • innerSL ℝ (stepDir k) + h22 • innerSL ℝ (normalDir k)‖ * 1 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
          hS, hN]
    _ ≤ |h11| + 2 * |h12| + |h22| := by linarith

/-- Uniform first-derivative bound on `stripExt δ lam k` across `{τ_k ∈ [0, 1], |n_k| < δ}`:
`‖fderiv ℝ (stripExt δ lam k) x‖ ≤ 3 + 2 C₁`. -/
theorem norm_fderiv_stripExt_le_on_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) (hlam : lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hτ : fermiTau k x ∈ Set.Icc (0 : ℝ) 1)
    (hN : |fermiN k x| < δ) :
    ‖fderiv ℝ (stripExt δ lam k) x‖ ≤ 3 + 2 * smoothSwitchDerivBound 1 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hvel := abs_axialVel_le_one hδ0 hδ20 k hlam hτ
  have hbt := abs_transTilt_le k δ (fermiTau k x)
  have hbp := abs_deriv_transTilt_le hδ20 k (fermiTau k x)
  have ha2 := abs_of_nonneg (axialCurv_nonneg hδ0 hδ20 k hlam (fermiTau k x)) |>.trans_le
    (axialCurv_le_inv_delta hδ0 hδ20 k hlam (fermiTau k x))
  have ha3 := abs_deriv_axialCurv_le hδ0 hδ20 k hlam (fermiTau k x)
  have hp1 : |axialVel δ k (lam k) (fermiTau k x) +
      deriv (transTilt k δ) (fermiTau k x) * fermiN k x +
      (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x ^ 2| ≤
      1 + 2 * smoothSwitchDerivBound 1 := by
    have htri : |axialVel δ k (lam k) (fermiTau k x) +
        deriv (transTilt k δ) (fermiTau k x) * fermiN k x +
        (1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x ^ 2| ≤
        |axialVel δ k (lam k) (fermiTau k x)| +
          |deriv (transTilt k δ) (fermiTau k x)| * |fermiN k x| +
          (1 / 2 : ℝ) * |deriv (axialCurv δ k (lam k)) (fermiTau k x)| * |fermiN k x| ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      have h12 := abs_add_le (axialVel δ k (lam k) (fermiTau k x))
        (deriv (transTilt k δ) (fermiTau k x) * fermiN k x)
      rw [abs_mul] at h12
      have h3 : |(1 / 2 : ℝ) * deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x ^ 2| =
          (1 / 2 : ℝ) * |deriv (axialCurv δ k (lam k)) (fermiTau k x)| * |fermiN k x| ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num)]
      linarith
    have hbN : |deriv (transTilt k δ) (fermiTau k x)| * |fermiN k x| ≤
        (1 / 9 : ℝ) * smoothSwitchDerivBound 1 := by
      have hm := mul_le_mul hbp hN.le (abs_nonneg _) (by positivity)
      exact hm.trans (mul_le_mul_of_nonneg_left hδ20 (by positivity) |>.trans_eq (by ring))
    have ha3N : (1 / 2 : ℝ) * |deriv (axialCurv δ k (lam k)) (fermiTau k x)| *
        |fermiN k x| ^ 2 ≤ smoothSwitchDerivBound 1 := by
      have hsq : |fermiN k x| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hN.le 2
      have hm := mul_le_mul
        (mul_le_mul_of_nonneg_left ha3 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        hsq (sq_nonneg _) (by positivity)
      refine hm.trans_eq ?_
      field_simp [hδ0.ne']
    linarith
  have hp2 : |transTilt k δ (fermiTau k x) + axialCurv δ k (lam k) (fermiTau k x) * fermiN k x| ≤
      2 := by
    have htri : |transTilt k δ (fermiTau k x) + axialCurv δ k (lam k) (fermiTau k x) * fermiN k x| ≤
        |transTilt k δ (fermiTau k x)| + |axialCurv δ k (lam k) (fermiTau k x)| * |fermiN k x| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])
    have hm : |axialCurv δ k (lam k) (fermiTau k x)| * |fermiN k x| ≤ 1 := by
      have hm' := mul_le_mul ha2 hN.le (abs_nonneg _) (by positivity)
      exact hm'.trans_eq (by field_simp [hδ0.ne'])
    linarith
  rw [fderiv_stripExt_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_innerSL_stepDir,
    norm_innerSL_normalDir, mul_one, mul_one]
  linarith

/-- Uniform Hessian bound on `stripExt δ lam k` over `{|n_k(x)| < δ}`:
`‖fderiv ℝ (fderiv ℝ (stripExt δ lam k)) x‖ ≤ stripHessConst / δ`. -/
theorem norm_fderiv_fderiv_stripExt_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) (hlam : lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hN : |fermiN k x| < δ) :
    ‖fderiv ℝ (fderiv ℝ (stripExt δ lam k)) x‖ ≤ stripHessConst / δ := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have ha2 : |axialCurv δ k (lam k) (fermiTau k x)| ≤ 1 / δ :=
    (abs_of_nonneg (axialCurv_nonneg hδ0 hδ20 k hlam (fermiTau k x))).trans_le
      (axialCurv_le_inv_delta hδ0 hδ20 k hlam (fermiTau k x))
  have ha3 := abs_deriv_axialCurv_le hδ0 hδ20 k hlam (fermiTau k x)
  have ha4 := abs_deriv_deriv_axialCurv_le hδ0 hδ20 k hlam (fermiTau k x)
  have hbp := abs_deriv_transTilt_le hδ20 k (fermiTau k x)
  have hbpp := abs_deriv_deriv_transTilt_le hδ20 k (fermiTau k x)
  have hh11 : |axialCurv δ k (lam k) (fermiTau k x) +
      deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x +
      (1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) * fermiN k x ^ 2| ≤
      (1 + 2 * smoothSwitchDerivBound 2) / δ := by
    have htri : |axialCurv δ k (lam k) (fermiTau k x) +
        deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x +
        (1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) * fermiN k x ^ 2| ≤
        |axialCurv δ k (lam k) (fermiTau k x)| +
          |deriv (deriv (transTilt k δ)) (fermiTau k x)| * |fermiN k x| +
          (1 / 2 : ℝ) * |deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x)| *
            |fermiN k x| ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      have h12 := abs_add_le (axialCurv δ k (lam k) (fermiTau k x))
        (deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x)
      rw [abs_mul] at h12
      have h3 : |(1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) *
          fermiN k x ^ 2| = (1 / 2 : ℝ) * |deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x)| *
          |fermiN k x| ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num)]
      linarith
    have hbN : |deriv (deriv (transTilt k δ)) (fermiTau k x)| * |fermiN k x| ≤
        smoothSwitchDerivBound 2 / δ := by
      have hbd1 : |deriv (deriv (transTilt k δ)) (fermiTau k x)| * |fermiN k x| ≤
          (200 / 81 : ℝ) * smoothSwitchDerivBound 2 * (1 / 20 : ℝ) :=
        mul_le_mul hbpp (hN.le.trans hδ20) (abs_nonneg _) (by positivity)
      have hbd2 : (200 / 81 : ℝ) * smoothSwitchDerivBound 2 * (1 / 20 : ℝ) ≤
          smoothSwitchDerivBound 2 := by linarith
      have hbd3 : smoothSwitchDerivBound 2 ≤ smoothSwitchDerivBound 2 / δ :=
        (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right hC2 (by linarith))
      exact hbd1.trans (hbd2.trans hbd3)
    have ha4N : (1 / 2 : ℝ) * |deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x)| *
        |fermiN k x| ^ 2 ≤ smoothSwitchDerivBound 2 / δ := by
      have hsq : |fermiN k x| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hN.le 2
      have hm := mul_le_mul
        (mul_le_mul_of_nonneg_left ha4 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        hsq (sq_nonneg _) (by positivity)
      refine hm.trans_eq ?_
      field_simp [hδ0.ne']
    have halg : 1 / δ + smoothSwitchDerivBound 2 / δ + smoothSwitchDerivBound 2 / δ =
        (1 + 2 * smoothSwitchDerivBound 2) / δ := by ring
    exact (htri.trans (add_le_add (add_le_add ha2 hbN) ha4N)).trans_eq halg
  have hh12 : |deriv (transTilt k δ) (fermiTau k x) +
      deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x| ≤
      (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
    have htri : |deriv (transTilt k δ) (fermiTau k x) +
        deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x| ≤
        |deriv (transTilt k δ) (fermiTau k x)| +
          |deriv (axialCurv δ k (lam k)) (fermiTau k x)| * |fermiN k x| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])
    have hb1 : |deriv (transTilt k δ) (fermiTau k x)| ≤
        (1 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by
      have hle1 : (20 / 9 : ℝ) * smoothSwitchDerivBound 1 ≤
          (1 / 2 : ℝ) * smoothSwitchDerivBound 1 / (1 / 20 : ℝ) := by linarith
      exact hbp.trans (hle1.trans (div_le_div_of_nonneg_left (by positivity) hδ0 hδ20))
    have ha3N : |deriv (axialCurv δ k (lam k)) (fermiTau k x)| * |fermiN k x| ≤
        2 * smoothSwitchDerivBound 1 / δ := by
      have hm := mul_le_mul ha3 hN.le (abs_nonneg _) (by positivity)
      refine hm.trans_eq ?_
      field_simp [hδ0.ne']
    have halg : (1 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ +
        2 * smoothSwitchDerivBound 1 / δ = (5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ := by ring
    exact (htri.trans (add_le_add hb1 ha3N)).trans_eq halg
  rw [fderiv_fderiv_stripExt_eq]
  have hnorm := norm_smulRight_pair_le k
    (axialCurv δ k (lam k) (fermiTau k x) +
      deriv (deriv (transTilt k δ)) (fermiTau k x) * fermiN k x +
      (1 / 2 : ℝ) * deriv (deriv (axialCurv δ k (lam k))) (fermiTau k x) * fermiN k x ^ 2)
    (deriv (transTilt k δ) (fermiTau k x) +
      deriv (axialCurv δ k (lam k)) (fermiTau k x) * fermiN k x)
    (axialCurv δ k (lam k) (fermiTau k x))
  have halg : (1 + 2 * smoothSwitchDerivBound 2) / δ +
      2 * ((5 / 2 : ℝ) * smoothSwitchDerivBound 1 / δ) + 1 / δ = stripHessConst / δ := by
    rw [stripHessConst_def]; ring
  exact (hnorm.trans (add_le_add (add_le_add hh11 (mul_le_mul_of_nonneg_left hh12 zero_le_two))
    ha2)).trans_eq halg

/-- Uniform Hessian bound across every entire segment strip `x ∈ segStrip δ k`
(covering the linear backward tail `τ₀ ≤ 0` of `S₀` as well). -/
theorem norm_fderiv_fderiv_stripExt_le_on_segStrip {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) (hlam : lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segStrip δ k) :
    ‖fderiv ℝ (fderiv ℝ (stripExt δ lam k)) x‖ ≤ stripHessConst / δ := by
  cases k with
  | zero =>
    rw [mem_segStrip_zero_iff] at hx
    rcases le_or_gt (fermiTau 0 x) 0 with hle | hgt
    · have hev : stripExt δ lam 0 =ᶠ[𝓝 x] fun y ↦ -fermiTau 0 y := by
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | fermiTau 0 y < δ} :=
          isOpen_lt (continuous_fermiTau 0) continuous_const
        filter_upwards [hopen.mem_nhds (hle.trans_lt hδ0)] with y hy
        exact stripExt_zero_eq_neg_fermiTau hδ0 hδ20 lam hy.le
      have hev1 : fderiv ℝ (stripExt δ lam 0) =ᶠ[𝓝 x] fun _ ↦ -innerSL ℝ (stepDir 0) := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq, fderiv_fun_neg, (hasFDerivAt_fermiTau 0 y).fderiv]
      rw [hev1.fderiv_eq, fderiv_const_apply (-innerSL ℝ (stepDir 0)),
        norm_zero (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)]
      exact div_nonneg stripHessConst_pos.le hδ0.le
    · exact norm_fderiv_fderiv_stripExt_le hδ0 hδ20 lam 0 hlam hx.2
  | succ m =>
    rw [mem_segStrip_succ_iff] at hx
    exact norm_fderiv_fderiv_stripExt_le hδ0 hδ20 lam (m + 1) hlam hx.2

/-- General norm bound on `TauCeti.hessianOperator` from second Fréchet derivative norm bound. -/
private lemma norm_hessianOperator_le_of_norm_fderiv_fderiv_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    ‖TauCeti.hessianOperator f x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : TauCeti.hessianOperator f x v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hC (norm_nonneg v)
  · have hpos : 0 < ‖TauCeti.hessianOperator f x v‖ := norm_pos_iff.mpr hv
    have hsq : ‖TauCeti.hessianOperator f x v‖ * ‖TauCeti.hessianOperator f x v‖ ≤
        (C * ‖v‖) * ‖TauCeti.hessianOperator f x v‖ := by
      rw [← sq, ← real_inner_self_eq_norm_sq, TauCeti.inner_hessianOperator_left]
      have hop := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ f) x) v
        (TauCeti.hessianOperator f x v)
      rw [Real.norm_eq_abs] at hop
      exact (le_abs_self _).trans (hop.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd (norm_nonneg v))
          (norm_nonneg _)))
    exact le_of_mul_le_mul_right hsq hpos

/-- TauCeti Hessian operator norm bound across `segStrip δ k`. -/
theorem norm_hessianOperator_stripExt_le_on_segStrip {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) (hlam : lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segStrip δ k) :
    ‖TauCeti.hessianOperator (stripExt δ lam k) x‖ ≤ stripHessConst / δ :=
  norm_hessianOperator_le_of_norm_fderiv_fderiv_le
    (div_nonneg stripHessConst_pos.le hδ0.le)
    (norm_fderiv_fderiv_stripExt_le_on_segStrip hδ0 hδ20 lam k hlam hx)

/-- Entrywise `Optimization.hessianMatrix` bound on `segStrip δ k`. -/
theorem abs_hessianMatrix_stripExt_le_on_segStrip {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) (hlam : lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segStrip δ k) (i j : Fin 2) :
    |Optimization.hessianMatrix (stripExt δ lam k) x i j| ≤ stripHessConst / δ := by
  rw [Optimization.hessianMatrix_apply]
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hop := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (stripExt δ lam k)) x)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [Real.norm_eq_abs, h1, h2, mul_one, mul_one] at hop
  exact hop.trans (norm_fderiv_fderiv_stripExt_le_on_segStrip hδ0 hδ20 lam k hlam hx)

/-- First Fréchet derivative of `vertexQuad δ lam k`. -/
theorem fderiv_vertexQuad_eq (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (vertexQuad δ lam k) x =
      innerSL ℝ (orbitGrad k) + vertexCurv k • innerSL ℝ (x - orbitPt k) := by
  have heq : vertexQuad δ lam k = fun y ↦
      vertexVal δ lam k + inner ℝ (orbitGrad k) (y - orbitPt k) +
        (vertexCurv k / 2) * ‖y - orbitPt k‖ ^ 2 :=
    funext fun y ↦ vertexQuad_def δ lam k y
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - orbitPt k)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).sub_const (orbitPt k)
  have hlin : HasFDerivAt (fun y ↦ inner ℝ (orbitGrad k) (y - orbitPt k))
      (innerSL ℝ (orbitGrad k)) x := by
    convert (innerSL ℝ (orbitGrad k)).hasFDerivAt.comp x hsub using 1
    · ext y; simp
    · simp [ContinuousLinearMap.comp_id]
  have hsq : HasFDerivAt (fun y ↦ (vertexCurv k / 2) * ‖y - orbitPt k‖ ^ 2)
      (vertexCurv k • innerSL ℝ (x - orbitPt k)) x := by
    convert (hsub.norm_sq).const_mul (vertexCurv k / 2) using 1
    ext v; simp; ring
  rw [heq, ((hlin.const_add (vertexVal δ lam k)).fun_add hsq).fderiv]

/-- Gradient formula `∇ Q_k(x) = g_k + α_k (x - x_k)`. -/
theorem gradient_vertexQuad_eq (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (vertexQuad δ lam k) x = orbitGrad k + vertexCurv k • (x - orbitPt k) := by
  rw [gradient]
  have hdual : fderiv ℝ (vertexQuad δ lam k) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (orbitGrad k + vertexCurv k • (x - orbitPt k)) := by
    rw [fderiv_vertexQuad_eq, map_add, map_smul]; rfl
  rw [hdual, LinearIsometryEquiv.symm_apply_apply]

/-- Second Fréchet derivative of `vertexQuad δ lam k`. -/
theorem fderiv_fderiv_vertexQuad_eq (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (vertexQuad δ lam k)) x =
      vertexCurv k •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry
          |>.toContinuousLinearMap) := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap
  have heq : fderiv ℝ (vertexQuad δ lam k) =
      fun y ↦ innerSL ℝ (orbitGrad k) + vertexCurv k • D (y - orbitPt k) :=
    funext fun y ↦ by
      rw [fderiv_vertexQuad_eq]
      rfl
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - orbitPt k)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).sub_const (orbitPt k)
  have hd : HasFDerivAt (fun y ↦ innerSL ℝ (orbitGrad k) + vertexCurv k • D (y - orbitPt k))
      (vertexCurv k • D) x := by
    simpa [ContinuousLinearMap.comp_id] using
      (((D.hasFDerivAt.comp x hsub).const_smul (vertexCurv k)).const_add (innerSL ℝ (orbitGrad k)))
  rw [heq, hd.fderiv]

/-- Gradient norm bound `‖fderiv ℝ (vertexQuad δ lam k) x‖ ≤ 1 + δ` on `B(x_k, δ)`. -/
theorem norm_fderiv_vertexQuad_le {δ : ℝ} (lam : ℕ → ℝ) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vertexDisk δ k) :
    ‖fderiv ℝ (vertexQuad δ lam k) x‖ ≤ 1 + δ := by
  rw [mem_vertexDisk_iff] at hx
  rw [fderiv_vertexQuad_eq]
  have h1 : ‖innerSL ℝ (orbitGrad k)‖ = 1 := by
    simp [norm_orbitGrad]
  have h2 : ‖innerSL ℝ (x - orbitPt k)‖ = ‖x - orbitPt k‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (x - orbitPt k)
  refine (norm_add_le _ _).trans ?_
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (vertexCurv_nonneg k), h2]
  have hm := mul_le_mul (vertexCurv_le_one k) hx.le (norm_nonneg _) zero_le_one
  linarith

/-- Second-derivative bound `‖fderiv ℝ (fderiv ℝ (vertexQuad δ lam k)) x‖ ≤ α_k ≤ 1`. -/
theorem norm_fderiv_fderiv_vertexQuad_le (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (vertexQuad δ lam k)) x‖ ≤ vertexCurv k := by
  have hD : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry
      |>.toContinuousLinearMap‖ ≤ 1 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry
      |>.norm_toContinuousLinearMap.le
  rw [fderiv_fderiv_vertexQuad_eq δ lam k x]
  refine (ContinuousLinearMap.opNorm_smul_le (vertexCurv k) _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (vertexCurv_nonneg k)]
  exact mul_le_of_le_one_right (vertexCurv_nonneg k) hD

/-! ### 3. Well-Defined Smooth Interpolant on `U` -/

/-- Well-defined smooth interpolant `F : ℝ² → ℝ` on the tubular neighborhood `U = tubeDomain δ`,
defaulting to `limitVal δ lam` outside `U`. -/
def tubeInterpolant (δ : ℝ) (lam : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Classical.propDecidable
  if hB : ∃ k ≥ 1, x ∈ vertexDisk δ k then
    vertexQuad δ lam (Nat.find hB) x
  else if hS : ∃ k : ℕ, x ∈ segStrip δ k then
    stripExt δ lam (Nat.find hS) x
  else
    limitVal δ lam

/-- Definitional unfolding of `tubeInterpolant`. -/
theorem tubeInterpolant_def (δ : ℝ) (lam : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tubeInterpolant δ lam x =
      let _ := Classical.propDecidable
      if hB : ∃ k ≥ 1, x ∈ vertexDisk δ k then
        vertexQuad δ lam (Nat.find hB) x
      else if hS : ∃ k : ℕ, x ∈ segStrip δ k then
        stripExt δ lam (Nat.find hS) x
      else
        limitVal δ lam := by
  rw [tubeInterpolant]

private lemma tubeInterpolant_of_exists_vertexDisk {δ : ℝ} {lam : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hB : ∃ k ≥ 1, x ∈ vertexDisk δ k) :
    ∃ j ≥ 1, x ∈ vertexDisk δ j ∧ tubeInterpolant δ lam x = vertexQuad δ lam j x := by
  let _ := Classical.propDecidable
  rw [tubeInterpolant_def]
  split_ifs
  exact ⟨Nat.find hB, (Nat.find_spec hB).1, (Nat.find_spec hB).2, rfl⟩

private lemma tubeInterpolant_of_not_exists_vertexDisk_of_exists_segStrip {δ : ℝ} {lam : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hB : ¬ ∃ k ≥ 1, x ∈ vertexDisk δ k)
    (hS : ∃ k : ℕ, x ∈ segStrip δ k) :
    ∃ j : ℕ, x ∈ segStrip δ j ∧ tubeInterpolant δ lam x = stripExt δ lam j x := by
  let _ := Classical.propDecidable
  rw [tubeInterpolant_def]
  split_ifs
  exact ⟨Nat.find hS, Nat.find_spec hS, rfl⟩

/-- Agreement `F = Q_k` on every vertex disk `B_k` (`k ≥ 1`) when `0 < δ ≤ 1 / 20`. -/
theorem tubeInterpolant_eq_vertexQuad {δ : ℝ} (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vertexDisk δ k) :
    tubeInterpolant δ lam x = vertexQuad δ lam k x := by
  obtain ⟨j, _, hxj, hval⟩ := tubeInterpolant_of_exists_vertexDisk ⟨k, hk, hx⟩
  have hEq : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_closure_vertexDisk hδ20 hne)
      (subset_closure hxj) (subset_closure hx)
  rwa [hEq] at hval

/-- Agreement `F = F̃_k` on every segment strip `S_k` (`k ≥ 0`) when `0 < δ ≤ 1 / 20`. -/
theorem tubeInterpolant_eq_stripExt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segStrip δ k) :
    tubeInterpolant δ lam x = stripExt δ lam k x := by
  by_cases hB : ∃ m ≥ 1, x ∈ vertexDisk δ m
  · obtain ⟨j, hj1, hxj, hval⟩ := tubeInterpolant_of_exists_vertexDisk hB
    have hnot : ¬ (k ≠ j - 1 ∧ k ≠ j) := fun ⟨h1, h2⟩ ↦
      Set.disjoint_left.mp (disjoint_closure_vertexDisk_segStrip hδ20 hj1 h1 h2)
        (subset_closure hxj) (subset_closure hx)
    have hwedge := vertexDisk_subset_corner_wedge hj1 hxj
    rw [hval]
    rcases eq_or_ne k j with rfl | hkj
    · exact (stripExt_eq_vertexQuad_left hδ0 hδ20 lam k hwedge.2.le).symm
    · have hkpred : k = j - 1 := by tauto
      subst hkpred
      have hsucc : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      have hsr := (stripExt_eq_vertexQuad_right hδ0 hδ20 lam (j - 1) hwedge.1.le).symm
      rwa [hsucc] at hsr
  · obtain ⟨j, hxj, hval⟩ :=
      tubeInterpolant_of_not_exists_vertexDisk_of_exists_segStrip hB ⟨k, hx⟩
    rw [hval]
    have hgap : Int.natAbs ((j : ℤ) - k) ≤ 1 := by
      by_contra h2
      exact Set.disjoint_left.mp (disjoint_closure_segStrip hδ20 (by omega))
        (subset_closure hxj) (subset_closure hx)
    have hcases : j = k ∨ j + 1 = k ∨ k + 1 = j := by omega
    rcases hcases with rfl | h1 | h2
    · rfl
    · subst h1
      have hwedge := segStrip_inter_succ_subset_corner_wedge (Nat.succ_pos j) ⟨hxj, hx⟩
      rw [stripExt_eq_vertexQuad_right hδ0 hδ20 lam j hwedge.1.le,
        stripExt_eq_vertexQuad_left hδ0 hδ20 lam (j + 1) hwedge.2.le]
    · subst h2
      have hwedge := segStrip_inter_succ_subset_corner_wedge (Nat.succ_pos k) ⟨hx, hxj⟩
      rw [stripExt_eq_vertexQuad_left hδ0 hδ20 lam (k + 1) hwedge.2.le,
        stripExt_eq_vertexQuad_right hδ0 hδ20 lam k hwedge.1.le]

/-- Outside `tubeDomain δ`, `tubeInterpolant δ lam x = limitVal δ lam`. -/
theorem tubeInterpolant_eq_limitVal_of_not_mem (δ : ℝ) (lam : ℕ → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ tubeDomain δ) :
    tubeInterpolant δ lam x = limitVal δ lam := by
  have hB : ¬ ∃ k ≥ 1, x ∈ vertexDisk δ k := fun ⟨k, hk, hxk⟩ ↦
    hx (vertexDisk_subset_tubeDomain hk hxk)
  have hS : ¬ ∃ k : ℕ, x ∈ segStrip δ k := fun ⟨k, hxk⟩ ↦
    hx (segStrip_subset_tubeDomain δ k hxk)
  rw [tubeInterpolant_def]
  split_ifs
  rfl

/-- Smoothness `F ∈ C^∞(U)` for `0 < δ ≤ 1 / 20`. -/
theorem contDiffOn_tubeInterpolant {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    {n : ℕ∞} : ContDiffOn ℝ n (tubeInterpolant δ lam) (tubeDomain δ) := by
  have hopenB : ∀ k, IsOpen (vertexDisk δ k) := fun k ↦ by
    rw [vertexDisk_def]; exact Metric.isOpen_ball
  rw [tubeDomain_eq_open_cover hδ0]
  refine ContDiffOn.union_of_isOpen ?_ ?_
    (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hopenB k)
    (isOpen_iUnion fun k ↦ isOpen_openSegStrip δ k)
  · apply ContDiffOn.iUnion_of_isOpen
    · intro k
      by_cases hk : k ≥ 1
      · simp only [hk, Set.iUnion_true]
        exact (contDiff_vertexQuad δ lam k).contDiffOn.congr fun x hx ↦
          tubeInterpolant_eq_vertexQuad hδ20 lam hk hx
      · have hemp : (⋃ (_ : k ≥ 1), vertexDisk δ k) = ∅ := by simp [hk]
        rw [hemp]
        exact contDiffOn_empty
    · exact fun k ↦ isOpen_iUnion fun _ ↦ hopenB k
  · apply ContDiffOn.iUnion_of_isOpen
    · intro k
      exact (contDiff_stripExt δ lam k).contDiffOn.congr fun x hx ↦
        tubeInterpolant_eq_stripExt hδ0 hδ20 lam k (openSegStrip_subset_segStrip δ k hx)
    · exact fun k ↦ isOpen_openSegStrip δ k

/-- Lower bound `f_∞ - 2 δ ≤ F(x)` for all `x ∈ U` (`\label{lem:global}(ii)`). -/
theorem tubeInterpolant_ge_limitVal_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) : limitVal δ lam - 2 * δ ≤ tubeInterpolant δ lam x := by
  rw [tubeDomain_def] at hx
  rcases hx with hxB | hxS
  · rcases Set.mem_iUnion₂.mp hxB with ⟨k, hk, hxk⟩
    rw [tubeInterpolant_eq_vertexQuad hδ20 lam hk hxk, vertexQuad_def]
    rw [mem_vertexDisk_iff] at hxk
    have hfk := limitVal_le_vertexVal hδ0 hδ20 lam hlam k
    have hlin : -δ ≤ inner ℝ (orbitGrad k) (x - orbitPt k) := by
      have hcs := abs_real_inner_le_norm (orbitGrad k) (x - orbitPt k)
      rw [norm_orbitGrad, one_mul] at hcs
      linarith [(abs_le.mp hcs).1]
    have hquad : 0 ≤ (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2 :=
      mul_nonneg (div_nonneg (vertexCurv_nonneg k) zero_le_two) (sq_nonneg _)
    linarith
  · rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
    rw [tubeInterpolant_eq_stripExt hδ0 hδ20 lam k hxk]
    cases k with
    | zero =>
      rw [mem_segStrip_zero_iff] at hxk
      by_cases hτ0 : fermiTau 0 x ≤ 0
      · rw [stripExt_zero_eq_neg_fermiTau hδ0 hδ20 lam (hτ0.trans hδ0.le)]
        have hfk := limitVal_le_vertexVal hδ0 hδ20 lam hlam 0
        rw [vertexVal_zero] at hfk
        linarith [hxk.1.1]
      · have hτ : fermiTau 0 x ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.mem_Icc]; exact ⟨(not_le.mp hτ0).le, hxk.1.2⟩
        rw [stripExt_def, stripTemplate_def]
        have ha : limitVal δ lam ≤ axialProfile δ lam 0 (fermiTau 0 x) := by
          have hanti := (strictAntiOn_axialProfile hδ0 hδ20 lam (hlam 0)).antitoneOn
          have ha1 := hanti (Set.mem_Iic.mpr hτ.2) (Set.mem_Iic.mpr le_rfl) hτ.2
          rw [axialProfile_one] at ha1
          exact (limitVal_le_vertexVal hδ0 hδ20 lam hlam 1).trans ha1
        have hb : -δ ≤ transTilt 0 δ (fermiTau 0 x) * fermiN 0 x := by
          have h1 := (abs_le.mp (abs_transTilt_le 0 δ (fermiTau 0 x)))
          have h2 := abs_lt.mp hxk.2
          nlinarith [h1.1, h1.2, h2.1, h2.2]
        have hq : 0 ≤ (1 / 2 : ℝ) * axialCurv δ 0 (lam 0) (fermiTau 0 x) * fermiN 0 x ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (axialCurv_nonneg hδ0 hδ20 0 (hlam 0) _))
            (sq_nonneg _)
        linarith
    | succ m =>
      rw [mem_segStrip_succ_iff] at hxk
      rw [stripExt_def, stripTemplate_def]
      have ha : limitVal δ lam ≤ axialProfile δ lam (m + 1) (fermiTau (m + 1) x) := by
        have hanti := (strictAntiOn_axialProfile hδ0 hδ20 lam (hlam (m + 1))).antitoneOn
        have ha1 := hanti (Set.mem_Iic.mpr hxk.1.2) (Set.mem_Iic.mpr le_rfl) hxk.1.2
        rw [axialProfile_one] at ha1
        exact (limitVal_le_vertexVal hδ0 hδ20 lam hlam (m + 2)).trans ha1
      have hb : -δ ≤ transTilt (m + 1) δ (fermiTau (m + 1) x) * fermiN (m + 1) x := by
        have h1 := abs_le.mp (abs_transTilt_le (m + 1) δ (fermiTau (m + 1) x))
        have h2 := abs_lt.mp hxk.2
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      have hq : 0 ≤ (1 / 2 : ℝ) * axialCurv δ (m + 1) (lam (m + 1)) (fermiTau (m + 1) x) *
          fermiN (m + 1) x ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (axialCurv_nonneg hδ0 hδ20 (m + 1) (hlam (m + 1)) _))
          (sq_nonneg _)
      linarith

/-- Upper bound `F(x) ≤ 2 δ` on `U` when `0 < δ ≤ 1 / 20` and `lam k ∈ [0, 1]`. -/
theorem tubeInterpolant_le_two_mul_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) : tubeInterpolant δ lam x ≤ 2 * δ := by
  rw [tubeDomain_def] at hx
  rcases hx with hxB | hxS
  · rcases Set.mem_iUnion₂.mp hxB with ⟨k, hk, hxk⟩
    rw [tubeInterpolant_eq_vertexQuad hδ20 lam hk hxk, vertexQuad_def]
    rw [mem_vertexDisk_iff] at hxk
    have hfk := vertexVal_nonpos hδ0 hδ20 lam hlam k
    have hlin : inner ℝ (orbitGrad k) (x - orbitPt k) ≤ δ := by
      have hcs := abs_real_inner_le_norm (orbitGrad k) (x - orbitPt k)
      rw [norm_orbitGrad, one_mul] at hcs
      linarith [(abs_le.mp hcs).2]
    have hquad : (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2 ≤ δ := by
      have hsq : ‖x - orbitPt k‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxk.le 2
      have hk1 : vertexCurv k / 2 ≤ 1 := by linarith [vertexCurv_le_one k]
      have hq1 : (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2 ≤ 1 * δ ^ 2 :=
        mul_le_mul hk1 hsq (sq_nonneg _) zero_le_one
      nlinarith
    linarith
  · rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
    rw [tubeInterpolant_eq_stripExt hδ0 hδ20 lam k hxk]
    cases k with
    | zero =>
      rw [mem_segStrip_zero_iff] at hxk
      by_cases hτ0 : fermiTau 0 x ≤ 0
      · rw [stripExt_zero_eq_neg_fermiTau hδ0 hδ20 lam (hτ0.trans hδ0.le)]
        linarith [hxk.1.1]
      · have hτ : fermiTau 0 x ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.mem_Icc]; exact ⟨(not_le.mp hτ0).le, hxk.1.2⟩
        rw [stripExt_def, stripTemplate_def]
        have ha : axialProfile δ lam 0 (fermiTau 0 x) ≤ 0 := by
          have hanti := (strictAntiOn_axialProfile hδ0 hδ20 lam (hlam 0)).antitoneOn
          have ha0 := hanti (Set.mem_Iic.mpr zero_le_one) (Set.mem_Iic.mpr hτ.2) hτ.1
          rw [axialProfile_zero, vertexVal_zero] at ha0; exact ha0
        have hb : transTilt 0 δ (fermiTau 0 x) * fermiN 0 x ≤ δ := by
          have h1 := abs_le.mp (abs_transTilt_le 0 δ (fermiTau 0 x))
          have h2 := abs_lt.mp hxk.2
          nlinarith [h1.1, h1.2, h2.1, h2.2]
        have hq : (1 / 2 : ℝ) * axialCurv δ 0 (lam 0) (fermiTau 0 x) * fermiN 0 x ^ 2 ≤ δ := by
          have hc := axialCurv_le_inv_delta hδ0 hδ20 0 (hlam 0) (fermiTau 0 x)
          have hsq : fermiN 0 x ^ 2 ≤ δ ^ 2 := by nlinarith [abs_lt.mp hxk.2]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1 / 2 by norm_num))
            hsq (sq_nonneg _) (by positivity)
          refine hm.trans (by field_simp [hδ0.ne']; linarith)
        linarith
    | succ m =>
      rw [mem_segStrip_succ_iff] at hxk
      rw [stripExt_def, stripTemplate_def]
      have ha : axialProfile δ lam (m + 1) (fermiTau (m + 1) x) ≤ 0 := by
        have hanti := (strictAntiOn_axialProfile hδ0 hδ20 lam (hlam (m + 1))).antitoneOn
        have ha0 := hanti (Set.mem_Iic.mpr zero_le_one) (Set.mem_Iic.mpr hxk.1.2) hxk.1.1
        rw [axialProfile_zero] at ha0
        exact ha0.trans (vertexVal_nonpos hδ0 hδ20 lam hlam (m + 1))
      have hb : transTilt (m + 1) δ (fermiTau (m + 1) x) * fermiN (m + 1) x ≤ δ := by
        have h1 := abs_le.mp (abs_transTilt_le (m + 1) δ (fermiTau (m + 1) x))
        have h2 := abs_lt.mp hxk.2
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      have hq : (1 / 2 : ℝ) * axialCurv δ (m + 1) (lam (m + 1)) (fermiTau (m + 1) x) *
          fermiN (m + 1) x ^ 2 ≤ δ := by
        have hc := axialCurv_le_inv_delta hδ0 hδ20 (m + 1) (hlam (m + 1)) (fermiTau (m + 1) x)
        have hsq : fermiN (m + 1) x ^ 2 ≤ δ ^ 2 := by nlinarith [abs_lt.mp hxk.2]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1 / 2 by norm_num))
          hsq (sq_nonneg _) (by positivity)
        refine hm.trans (by field_simp [hδ0.ne']; linarith)
      linarith

/-- Uniform gradient bound `‖fderiv ℝ (tubeInterpolant δ lam) x‖ ≤ 3 + 2 C₁` on `U`. -/
theorem norm_fderiv_tubeInterpolant_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) :
    ‖fderiv ℝ (tubeInterpolant δ lam) x‖ ≤ 3 + 2 * smoothSwitchDerivBound 1 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hopenB : ∀ k, IsOpen (vertexDisk δ k) := fun k ↦ by
    rw [vertexDisk_def]; exact Metric.isOpen_ball
  rw [tubeDomain_eq_open_cover hδ0] at hx
  rcases hx with hxB | hxS
  · rcases Set.mem_iUnion₂.mp hxB with ⟨k, hk, hxk⟩
    have hev : tubeInterpolant δ lam =ᶠ[𝓝 x] vertexQuad δ lam k :=
      Filter.eventually_of_mem ((hopenB k).mem_nhds hxk) fun y hy ↦
        tubeInterpolant_eq_vertexQuad hδ20 lam hk hy
    rw [hev.fderiv_eq]
    exact (norm_fderiv_vertexQuad_le lam k hxk).trans (by linarith)
  · rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
    have hev : tubeInterpolant δ lam =ᶠ[𝓝 x] stripExt δ lam k :=
      Filter.eventually_of_mem ((isOpen_openSegStrip δ k).mem_nhds hxk) fun y hy ↦
        tubeInterpolant_eq_stripExt hδ0 hδ20 lam k (openSegStrip_subset_segStrip δ k hy)
    rw [hev.fderiv_eq]
    cases k with
    | zero =>
      rw [mem_openSegStrip_zero_iff] at hxk
      by_cases hτ0 : fermiTau 0 x ≤ 0
      · have hev0 : stripExt δ lam 0 =ᶠ[𝓝 x] fun y ↦ -fermiTau 0 y := by
          have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | fermiTau 0 y < δ} :=
            isOpen_lt (continuous_fermiTau 0) continuous_const
          filter_upwards [hopen.mem_nhds (hτ0.trans_lt hδ0)] with y hy
          exact stripExt_zero_eq_neg_fermiTau hδ0 hδ20 lam hy.le
        rw [hev0.fderiv_eq, fderiv_fun_neg, (hasFDerivAt_fermiTau 0 x).fderiv,
          norm_neg, norm_innerSL_stepDir]
        linarith
      · exact norm_fderiv_stripExt_le_on_strip hδ0 hδ20 lam 0 (hlam 0)
          ⟨(not_le.mp hτ0).le, hxk.1.2.le⟩ hxk.2
    | succ m =>
      rw [mem_openSegStrip_succ_iff] at hxk
      exact norm_fderiv_stripExt_le_on_strip hδ0 hδ20 lam (m + 1) (hlam (m + 1))
        ⟨hxk.1.1.le, hxk.1.2.le⟩ hxk.2

/-- Uniform Hessian bound `‖fderiv ℝ (fderiv ℝ (tubeInterpolant δ lam)) x‖ ≤ stripHessConst / δ`
across `U = tubeDomain δ`. -/
theorem norm_fderiv_fderiv_tubeInterpolant_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) :
    ‖fderiv ℝ (fderiv ℝ (tubeInterpolant δ lam)) x‖ ≤ stripHessConst / δ := by
  have hopenB : ∀ k, IsOpen (vertexDisk δ k) := fun k ↦ by
    rw [vertexDisk_def]; exact Metric.isOpen_ball
  rw [tubeDomain_eq_open_cover hδ0] at hx
  rcases hx with hxB | hxS
  · rcases Set.mem_iUnion₂.mp hxB with ⟨k, hk, hxk⟩
    have hev : fderiv ℝ (tubeInterpolant δ lam) =ᶠ[𝓝 x] fderiv ℝ (vertexQuad δ lam k) := by
      filter_upwards [(hopenB k).mem_nhds hxk] with y hy
      have hev_y : tubeInterpolant δ lam =ᶠ[𝓝 y] vertexQuad δ lam k :=
        Filter.eventually_of_mem ((hopenB k).mem_nhds hy) fun z hz ↦
          tubeInterpolant_eq_vertexQuad hδ20 lam hk hz
      exact hev_y.fderiv_eq
    rw [hev.fderiv_eq]
    have h1 := (norm_fderiv_fderiv_vertexQuad_le δ lam k x).trans (vertexCurv_le_one k)
    have h2 : (1 : ℝ) ≤ stripHessConst / δ :=
      one_le_div hδ0 |>.mpr (by linarith [two_le_stripHessConst])
    exact h1.trans h2
  · rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
    have hev : fderiv ℝ (tubeInterpolant δ lam) =ᶠ[𝓝 x] fderiv ℝ (stripExt δ lam k) := by
      filter_upwards [(isOpen_openSegStrip δ k).mem_nhds hxk] with y hy
      have hev_y : tubeInterpolant δ lam =ᶠ[𝓝 y] stripExt δ lam k :=
        Filter.eventually_of_mem ((isOpen_openSegStrip δ k).mem_nhds hy) fun z hz ↦
          tubeInterpolant_eq_stripExt hδ0 hδ20 lam k (openSegStrip_subset_segStrip δ k hz)
      exact hev_y.fderiv_eq
    rw [hev.fderiv_eq]
    exact norm_fderiv_fderiv_stripExt_le_on_segStrip hδ0 hδ20 lam k (hlam k)
      (openSegStrip_subset_segStrip δ k hxk)

/-- TauCeti Hessian operator bound on `tubeInterpolant` across `U = tubeDomain δ`. -/
theorem norm_hessianOperator_tubeInterpolant_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) :
    ‖TauCeti.hessianOperator (tubeInterpolant δ lam) x‖ ≤ stripHessConst / δ :=
  norm_hessianOperator_le_of_norm_fderiv_fderiv_le
    (div_nonneg stripHessConst_pos.le hδ0.le)
    (norm_fderiv_fderiv_tubeInterpolant_le hδ0 hδ20 lam hlam hx)

end

end Papers.arxiv_2609_09686
