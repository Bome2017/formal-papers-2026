module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.HeatFlowPDE

import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Heat-Kernel Derivative Ratio Bounds and Time-Comparison Estimates

Polynomial upper bounds and time-comparison estimates for the Euclidean heat kernel $p_t$ and
its derivative ratio $Q_t(z) := \sum_{m=1}^3 \|\mathrm{D}^m p_t(z)\| / p_t(z)$, used in
Section 3 of Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy Power
along Heat Flow* (`arXiv:2601.12944v3`), proved under standard Lean axioms:
- Cubic polynomial upper bound $Q_t(z) \le C_t (1 + \|z\|)^3$;
- Continuity of $Q_t$ and $L^1$ integrability of $Q_t(z)^s p_\tau(z)$;
- Heat-kernel doubling comparison $Q_t(z)^q p_t(z) \le C_{t,q} p_{2t}(z)$ and uniform boundedness
  of $Q_t(z)^s p_t(z)$;
- Polynomial-weighted heat-kernel comparison $(1 + \|z\|)^N p_{t_1}(z) \le M p_{t_2}(z)$ for
  $0 < t_1 < t_2$.

## Main declarations

- `exists_heatKernelDerivRatioBound_le_poly`
- `continuous_heatKernelDerivRatioBound`
- `integrable_heatKernelDerivRatioBound_rpow_mul_heatKernel`
- `exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le_two_mul`
- `exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le`
- `exists_heatKernel_one_add_norm_pow_le_heatKernel`

## Source correspondence

- `mm.tex`, Section 3:
  preliminary bounds on $Q_t(z)$ and polynomial-weighted heat-kernel comparisons.
-/

public section

open Filter InnerProductSpace MeasureTheory Module Real TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_12944

section HeatKernelRatioPolyBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def stdGaussExp (w : E) : ℝ :=
  Real.exp (-‖w‖ ^ 2 / 4)

private lemma hasFDerivAt_stdGaussExp (w : E) :
    HasFDerivAt (stdGaussExp : E → ℝ)
      ((-(1 / 2 : ℝ) * stdGaussExp w) • innerSL ℝ w) w := by
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ w) w := by
    have h := HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id w) (hasFDerivAt_id w)
    convert h using 1
    · ext v
      rfl
    · ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
      rw [real_inner_comm v w]
      ring
  have hquad : HasFDerivAt (fun y : E ↦ -‖y‖ ^ 2 / 4) ((-(1 / 2 : ℝ)) • innerSL ℝ w) w := by
    have heq : (fun y : E ↦ -‖y‖ ^ 2 / 4) = fun y : E ↦ (-(1 / 4 : ℝ)) * ⟪y, y⟫_ℝ := by
      ext y
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    convert hinner.const_mul (-(1 / 4 : ℝ)) using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hexp := (Real.hasDerivAt_exp (-‖w‖ ^ 2 / 4)).comp_hasFDerivAt w hquad
  convert hexp using 1
  · ext y
    rfl
  · dsimp only [stdGaussExp]
    rw [mul_comm (-(1 / 2 : ℝ)), mul_smul]

private lemma fderiv_stdGaussExp (w : E) :
    fderiv ℝ (stdGaussExp : E → ℝ) w = (-(1 / 2 : ℝ) * stdGaussExp w) • innerSL ℝ w :=
  (hasFDerivAt_stdGaussExp w).fderiv

private lemma norm_iteratedFDeriv_one_stdGaussExp_le (w : E) :
    ‖iteratedFDeriv ℝ 1 (stdGaussExp : E → ℝ) w‖ ≤ stdGaussExp w * ((1 / 2 : ℝ) * ‖w‖) := by
  rw [norm_iteratedFDeriv_one, fderiv_stdGaussExp, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hexp_pos : 0 < stdGaussExp w := Real.exp_pos _
  rw [abs_of_pos hexp_pos]
  have hinner : ‖innerSL ℝ w‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm w v
  calc (1 / 2 : ℝ) * stdGaussExp w * ‖innerSL ℝ w‖
      ≤ (1 / 2 : ℝ) * stdGaussExp w * ‖w‖ :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = stdGaussExp w * ((1 / 2 : ℝ) * ‖w‖) := by ring

private lemma iteratedFDeriv_two_stdGaussExp_apply (w v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) w ![v₁, v₂] =
      stdGaussExp w * ((1 / 4 : ℝ) * ⟪w, v₁⟫_ℝ * ⟪w, v₂⟫_ℝ - (1 / 2 : ℝ) * ⟪v₁, v₂⟫_ℝ) := by
  have h1 : fderiv ℝ (stdGaussExp : E → ℝ) =
      fun y : E ↦ (-(1 / 2 : ℝ) * stdGaussExp y) • innerSL ℝ y :=
    funext fderiv_stdGaussExp
  have hcoef : HasFDerivAt (fun y : E ↦ -(1 / 2 : ℝ) * stdGaussExp y)
      ((-(1 / 2 : ℝ)) • ((-(1 / 2 : ℝ) * stdGaussExp w) • innerSL ℝ w)) w :=
    (hasFDerivAt_stdGaussExp w).const_mul (-(1 / 2 : ℝ))
  have hinner_diff : DifferentiableAt ℝ (innerSL ℝ : E → E →L[ℝ] ℝ) w :=
    (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).differentiableAt
  rw [iteratedFDeriv_two_apply, h1, fderiv_fun_smul hcoef.differentiableAt hinner_diff,
    hcoef.fderiv, (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply]
  rw [innerSL_apply_apply]
  ring

private lemma norm_iteratedFDeriv_two_stdGaussExp_le (w : E) :
    ‖iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) w‖ ≤
      stdGaussExp w * ((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) := by
  have hg : 0 ≤ stdGaussExp w := (Real.exp_pos _).le
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two, hv, iteratedFDeriv_two_stdGaussExp_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hg]
  have h1 : |⟪w, v 0⟫_ℝ| ≤ ‖w‖ * ‖v 0‖ := abs_real_inner_le_norm w (v 0)
  have h2 : |⟪w, v 1⟫_ℝ| ≤ ‖w‖ * ‖v 1‖ := abs_real_inner_le_norm w (v 1)
  have h3 : |⟪v 0, v 1⟫_ℝ| ≤ ‖v 0‖ * ‖v 1‖ := abs_real_inner_le_norm (v 0) (v 1)
  have habs : |(1 / 4 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ - (1 / 2 : ℝ) * ⟪v 0, v 1⟫_ℝ| ≤
      ((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) * (‖v 0‖ * ‖v 1‖) := by
    calc |(1 / 4 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ - (1 / 2 : ℝ) * ⟪v 0, v 1⟫_ℝ|
        ≤ |(1 / 4 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ| + |(1 / 2 : ℝ) * ⟪v 0, v 1⟫_ℝ| := abs_sub _ _
      _ = (1 / 4 : ℝ) * |⟪w, v 0⟫_ℝ| * |⟪w, v 1⟫_ℝ| + (1 / 2 : ℝ) * |⟪v 0, v 1⟫_ℝ| := by
          simp [abs_mul]
      _ ≤ (1 / 4 : ℝ) * (‖w‖ * ‖v 0‖) * (‖w‖ * ‖v 1‖) + (1 / 2 : ℝ) * (‖v 0‖ * ‖v 1‖) := by
          gcongr
      _ = ((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) * (‖v 0‖ * ‖v 1‖) := by ring
  calc stdGaussExp w * |(1 / 4 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ - (1 / 2 : ℝ) * ⟪v 0, v 1⟫_ℝ|
      ≤ stdGaussExp w * (((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) * (‖v 0‖ * ‖v 1‖)) :=
        mul_le_mul_of_nonneg_left habs hg
    _ = stdGaussExp w * ((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) * (‖v 0‖ * ‖v 1‖) := by ring

private lemma iteratedFDeriv_three_stdGaussExp_apply (w v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 (stdGaussExp : E → ℝ) w ![v₁, v₂, v₃] =
      stdGaussExp w *
        (-(1 / 8 : ℝ) * ⟪w, v₁⟫_ℝ * ⟪w, v₂⟫_ℝ * ⟪w, v₃⟫_ℝ +
          (1 / 4 : ℝ) * (⟪v₁, v₂⟫_ℝ * ⟪w, v₃⟫_ℝ + ⟪w, v₂⟫_ℝ * ⟪v₁, v₃⟫_ℝ +
            ⟪v₂, v₃⟫_ℝ * ⟪w, v₁⟫_ℝ)) := by
  have hcd : ContDiff ℝ 3 (stdGaussExp : E → ℝ) := by
    have hq : ContDiff ℝ 3 (fun y : E ↦ -‖y‖ ^ 2 / 4) := by
      have heq : (fun y : E ↦ -‖y‖ ^ 2 / 4) = fun y : E ↦ (-(1 / 4 : ℝ)) * ⟪y, y⟫_ℝ := by
        ext y
        rw [real_inner_self_eq_norm_sq]
        ring
      rw [heq]
      exact contDiff_const.mul (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
    exact Real.contDiff_exp.comp hq
  have hd3 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ)) w :=
    ((hcd.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable one_ne_zero) w
  have hstep : iteratedFDeriv ℝ 3 (stdGaussExp : E → ℝ) w ![v₁, v₂, v₃] =
      fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) y ![v₂, v₃]) w v₁ := by
    rw [iteratedFDeriv_succ_apply_left]
    have htail : Fin.tail (![v₁, v₂, v₃] : Fin 3 → E) = ![v₂, v₃] := by
      ext i
      fin_cases i <;> rfl
    have hhead : (![v₁, v₂, v₃] : Fin 3 → E) 0 = v₁ := rfl
    have happ : (fun y : E ↦ iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) y ![v₂, v₃]) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]) ∘
          iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) := rfl
    rw [htail, hhead, happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![v₂, v₃]).hasFDerivAt.comp w hd3.hasFDerivAt).fderiv]
    rfl
  have hfun2 : (fun y : E ↦ iteratedFDeriv ℝ 2 (stdGaussExp : E → ℝ) y ![v₂, v₃]) =
      fun y : E ↦ stdGaussExp y *
        ((1 / 4 : ℝ) * ⟪y, v₂⟫_ℝ * ⟪y, v₃⟫_ℝ - (1 / 2 : ℝ) * ⟪v₂, v₃⟫_ℝ) :=
    funext fun y ↦ iteratedFDeriv_two_stdGaussExp_apply y v₂ v₃
  have hpoly : HasFDerivAt
      (fun y : E ↦ (1 / 4 : ℝ) * ⟪y, v₂⟫_ℝ * ⟪y, v₃⟫_ℝ - (1 / 2 : ℝ) * ⟪v₂, v₃⟫_ℝ)
      (((1 / 4 : ℝ) * ⟪w, v₃⟫_ℝ) • ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₂) +
        ((1 / 4 : ℝ) * ⟪w, v₂⟫_ℝ) • ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₃)) w := by
    have hv2 : HasFDerivAt (fun y : E ↦ ⟪y, v₂⟫_ℝ)
        ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₂) w := by
      have h := ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₂).hasFDerivAt (x := w)
      convert h using 1
      ext y
      simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_comm]
    have hv3 : HasFDerivAt (fun y : E ↦ ⟪y, v₃⟫_ℝ)
        ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₃) w := by
      have h := ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).flip v₃).hasFDerivAt (x := w)
      convert h using 1
      ext y
      simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_comm]
    have hmul := (hv2.const_mul (1 / 4 : ℝ)).mul hv3
    convert hmul.sub_const ((1 / 2 : ℝ) * ⟪v₂, v₃⟫_ℝ) using 1
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply]
    ring
  rw [hstep, hfun2, fderiv_fun_mul (hasFDerivAt_stdGaussExp w).differentiableAt
    hpoly.differentiableAt, (hasFDerivAt_stdGaussExp w).fderiv, hpoly.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.flip_apply]
  rw [real_inner_comm v₂ v₁, real_inner_comm v₃ v₁]
  ring

private lemma norm_iteratedFDeriv_three_stdGaussExp_le (w : E) :
    ‖iteratedFDeriv ℝ 3 (stdGaussExp : E → ℝ) w‖ ≤
      stdGaussExp w * ((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) := by
  have hg : 0 ≤ stdGaussExp w := (Real.exp_pos _).le
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.prod_univ_three, hv, iteratedFDeriv_three_stdGaussExp_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hg]
  have h1 : |⟪w, v 0⟫_ℝ| ≤ ‖w‖ * ‖v 0‖ := abs_real_inner_le_norm w (v 0)
  have h2 : |⟪w, v 1⟫_ℝ| ≤ ‖w‖ * ‖v 1‖ := abs_real_inner_le_norm w (v 1)
  have h3 : |⟪w, v 2⟫_ℝ| ≤ ‖w‖ * ‖v 2‖ := abs_real_inner_le_norm w (v 2)
  have h12 : |⟪v 0, v 1⟫_ℝ| ≤ ‖v 0‖ * ‖v 1‖ := abs_real_inner_le_norm (v 0) (v 1)
  have h13 : |⟪v 0, v 2⟫_ℝ| ≤ ‖v 0‖ * ‖v 2‖ := abs_real_inner_le_norm (v 0) (v 2)
  have h23 : |⟪v 1, v 2⟫_ℝ| ≤ ‖v 1‖ * ‖v 2‖ := abs_real_inner_le_norm (v 1) (v 2)
  have habs : |-(1 / 8 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ +
      (1 / 4 : ℝ) * (⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
        ⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ)| ≤
      ((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) * (‖v 0‖ * (‖v 1‖ * ‖v 2‖)) := by
    calc |-(1 / 8 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ +
          (1 / 4 : ℝ) * (⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
            ⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ)|
        ≤ |-(1 / 8 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ| +
            |(1 / 4 : ℝ) * (⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
              ⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ)| := abs_add_le _ _
      _ ≤ (1 / 8 : ℝ) * |⟪w, v 0⟫_ℝ| * |⟪w, v 1⟫_ℝ| * |⟪w, v 2⟫_ℝ| +
            (1 / 4 : ℝ) * (|⟪v 0, v 1⟫_ℝ| * |⟪w, v 2⟫_ℝ| + |⟪w, v 1⟫_ℝ| * |⟪v 0, v 2⟫_ℝ| +
              |⟪v 1, v 2⟫_ℝ| * |⟪w, v 0⟫_ℝ|) := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          gcongr
          calc |⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
                ⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ|
              ≤ |⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ| +
                  |⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ| := abs_add_le _ _
            _ ≤ |⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ| + |⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ| +
                  |⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ| := by gcongr; exact abs_add_le _ _
            _ = |⟪v 0, v 1⟫_ℝ| * |⟪w, v 2⟫_ℝ| + |⟪w, v 1⟫_ℝ| * |⟪v 0, v 2⟫_ℝ| +
                  |⟪v 1, v 2⟫_ℝ| * |⟪w, v 0⟫_ℝ| := by simp [abs_mul]
      _ ≤ (1 / 8 : ℝ) * (‖w‖ * ‖v 0‖) * (‖w‖ * ‖v 1‖) * (‖w‖ * ‖v 2‖) +
            (1 / 4 : ℝ) * ((‖v 0‖ * ‖v 1‖) * (‖w‖ * ‖v 2‖) + (‖w‖ * ‖v 1‖) * (‖v 0‖ * ‖v 2‖) +
              (‖v 1‖ * ‖v 2‖) * (‖w‖ * ‖v 0‖)) := by
          gcongr
      _ = ((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) * (‖v 0‖ * (‖v 1‖ * ‖v 2‖)) := by ring
  calc stdGaussExp w * |-(1 / 8 : ℝ) * ⟪w, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ +
          (1 / 4 : ℝ) * (⟪v 0, v 1⟫_ℝ * ⟪w, v 2⟫_ℝ + ⟪w, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
            ⟪v 1, v 2⟫_ℝ * ⟪w, v 0⟫_ℝ)|
      ≤ stdGaussExp w * (((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) *
          (‖v 0‖ * (‖v 1‖ * ‖v 2‖))) :=
        mul_le_mul_of_nonneg_left habs hg
    _ = stdGaussExp w * ((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) *
          (‖![v 0, v 1, v 2] 0‖ * ‖![v 0, v 1, v 2] 1‖ * ‖![v 0, v 1, v 2] 2‖) := by
        simp [mul_assoc]

/-- Cubic polynomial upper bound on `heatKernelDerivRatioBound E t z` for fixed $t > 0$:
$Q_t(z) \le C_t (1 + \|z\|)^3$. -/
theorem exists_heatKernelDerivRatioBound_le_poly {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ z : E, heatKernelDerivRatioBound E t z ≤ C * (1 + ‖z‖) ^ 3 := by
  set d := (finrank ℝ E : ℝ)
  set c0 := (4 * π * 1) ^ (-d / 2)
  have hc0 : 0 < c0 := by positivity
  have hK1 : (heatKernel 1 : E → ℝ) = fun w : E ↦ c0 * stdGaussExp w := by
    ext w
    simp [heatKernel_apply, stdGaussExp, c0, d]
  have hcd_std : ContDiff ℝ (⊤ : ℕ∞) (stdGaussExp : E → ℝ) := by
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ -‖y‖ ^ 2 / 4) := by
      have heq : (fun y : E ↦ -‖y‖ ^ 2 / 4) = fun y : E ↦ (-(1 / 4 : ℝ)) * ⟪y, y⟫_ℝ := by
        ext y
        rw [real_inner_self_eq_norm_sq]
        ring
      rw [heq]
      exact contDiff_const.mul (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
    exact Real.contDiff_exp.comp hq
  have hK1_it : ∀ (m : ℕ) (w : E),
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) w = c0 • iteratedFDeriv ℝ m stdGaussExp w := by
    intro m w
    rw [hK1]
    exact iteratedFDeriv_const_smul_apply (f := stdGaussExp)
      (hcd_std.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (a := c0)
  have hratio : ∀ (m : ℕ) (z : E),
      ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖ / heatKernel t z =
        t ^ (-(m : ℝ) / 2) *
          (‖iteratedFDeriv ℝ m stdGaussExp ((√t)⁻¹ • z)‖ / stdGaussExp ((√t)⁻¹ • z)) := by
    intro m z
    have hsqrt_eq : t ^ (-1 / 2 : ℝ) = (√t)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
      ring_nf
    rw [iteratedFDeriv_heatKernel_eq_rpow_smul ht.le m z,
      heatKernel_eq_mul_heatKernel_one_smul ht.le z,
      hsqrt_eq, hK1_it m ((√t)⁻¹ • z), hK1]
    dsimp only
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (rpow_pos_of_pos ht _), abs_of_pos hc0]
    have hpow_d : (√t)⁻¹ ^ finrank ℝ E = t ^ (-d / 2) := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        ← Real.rpow_neg ht.le]
      congr 1
      dsimp only [d]
      ring
    have hpow_m : t ^ (-(d + m : ℝ) / 2) = t ^ (-d / 2) * t ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    rw [hpow_d, hpow_m]
    have htd : t ^ (-d / 2) ≠ 0 := (rpow_pos_of_pos ht _).ne'
    have hg_ne : stdGaussExp ((√t)⁻¹ • z) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [htd, hc0.ne', hg_ne]
  set A := max 1 (√t)⁻¹
  have hA1 : 1 ≤ A := le_max_left 1 _
  have _hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  set C := t ^ (-(1 : ℝ) / 2) * A + t ^ (-(2 : ℝ) / 2) * A ^ 2 + t ^ (-(3 : ℝ) / 2) * A ^ 3
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  simp only [heatKernelDerivRatioBound_def, ht, ↓reduceIte, add_div]
  have hrat1 := hratio 1 z
  have hrat2 := hratio 2 z
  have hrat3 := hratio 3 z
  simp only [Nat.cast_one, Nat.cast_ofNat] at hrat1 hrat2 hrat3
  rw [hrat1, hrat2, hrat3]
  set w := (√t)⁻¹ • z
  have hg_pos : 0 < stdGaussExp w := Real.exp_pos _
  have hw_bound : ‖w‖ ≤ A * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg z)
  have hw_le : ‖w‖ ≤ A * (1 + ‖z‖) := by nlinarith
  have h1 : ‖iteratedFDeriv ℝ 1 stdGaussExp w‖ / stdGaussExp w ≤ A * (1 + ‖z‖) ^ 3 := by
    rw [div_le_iff₀ hg_pos]
    have hcube : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 3 := by nlinarith [norm_nonneg z, sq_nonneg (1 + ‖z‖)]
    have hpoly : (1 / 2 : ℝ) * ‖w‖ ≤ A * (1 + ‖z‖) ^ 3 := by nlinarith [norm_nonneg w]
    calc ‖iteratedFDeriv ℝ 1 stdGaussExp w‖
        ≤ stdGaussExp w * ((1 / 2 : ℝ) * ‖w‖) := norm_iteratedFDeriv_one_stdGaussExp_le w
      _ ≤ stdGaussExp w * (A * (1 + ‖z‖) ^ 3) := mul_le_mul_of_nonneg_left hpoly hg_pos.le
      _ = A * (1 + ‖z‖) ^ 3 * stdGaussExp w := by ring
  have h2 : ‖iteratedFDeriv ℝ 2 stdGaussExp w‖ / stdGaussExp w ≤ A ^ 2 * (1 + ‖z‖) ^ 3 := by
    rw [div_le_iff₀ hg_pos]
    have h1A : 1 ≤ A ^ 2 := by nlinarith
    have hsq : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 3 := by nlinarith [norm_nonneg z]
    have h1c : 1 ≤ (1 + ‖z‖) ^ 3 := by nlinarith [norm_nonneg z]
    have hw_sq : ‖w‖ ^ 2 ≤ (A * (1 + ‖z‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) hw_le 2
    have hpoly : (1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2 ≤ A ^ 2 * (1 + ‖z‖) ^ 3 := by
      nlinarith [sq_nonneg ‖w‖]
    calc ‖iteratedFDeriv ℝ 2 stdGaussExp w‖
        ≤ stdGaussExp w * ((1 / 4 : ℝ) * ‖w‖ ^ 2 + 1 / 2) :=
          norm_iteratedFDeriv_two_stdGaussExp_le w
      _ ≤ stdGaussExp w * (A ^ 2 * (1 + ‖z‖) ^ 3) := mul_le_mul_of_nonneg_left hpoly hg_pos.le
      _ = A ^ 2 * (1 + ‖z‖) ^ 3 * stdGaussExp w := by ring
  have h3 : ‖iteratedFDeriv ℝ 3 stdGaussExp w‖ / stdGaussExp w ≤ A ^ 3 * (1 + ‖z‖) ^ 3 := by
    rw [div_le_iff₀ hg_pos]
    have hcube_w : (1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖ ≤ (1 + ‖w‖) ^ 3 := by
      nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
    have h1w : 1 + ‖w‖ ≤ A * (1 + ‖z‖) := by nlinarith
    have hpoly : (1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖ ≤ (A * (1 + ‖z‖)) ^ 3 :=
      hcube_w.trans (pow_le_pow_left₀ (by positivity) h1w 3)
    calc ‖iteratedFDeriv ℝ 3 stdGaussExp w‖
        ≤ stdGaussExp w * ((1 / 8 : ℝ) * ‖w‖ ^ 3 + (3 / 4 : ℝ) * ‖w‖) :=
          norm_iteratedFDeriv_three_stdGaussExp_le w
      _ ≤ stdGaussExp w * ((A * (1 + ‖z‖)) ^ 3) := mul_le_mul_of_nonneg_left hpoly hg_pos.le
      _ = A ^ 3 * (1 + ‖z‖) ^ 3 * stdGaussExp w := by ring
  calc t ^ (-(1 : ℝ) / 2) * (‖iteratedFDeriv ℝ 1 stdGaussExp w‖ / stdGaussExp w) +
        t ^ (-(2 : ℝ) / 2) * (‖iteratedFDeriv ℝ 2 stdGaussExp w‖ / stdGaussExp w) +
        t ^ (-(3 : ℝ) / 2) * (‖iteratedFDeriv ℝ 3 stdGaussExp w‖ / stdGaussExp w)
      ≤ t ^ (-(1 : ℝ) / 2) * (A * (1 + ‖z‖) ^ 3) +
        t ^ (-(2 : ℝ) / 2) * (A ^ 2 * (1 + ‖z‖) ^ 3) +
        t ^ (-(3 : ℝ) / 2) * (A ^ 3 * (1 + ‖z‖) ^ 3) := by gcongr
    _ = C * (1 + ‖z‖) ^ 3 := by dsimp only [C]; ring

/-- Continuity of `heatKernelDerivRatioBound E t` for fixed $t > 0$. -/
theorem continuous_heatKernelDerivRatioBound {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernelDerivRatioBound E t) := by
  have heq : heatKernelDerivRatioBound E t = fun z : E ↦
      (‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖ +
        ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z‖ +
        ‖iteratedFDeriv ℝ 3 (heatKernel t : E → ℝ) z‖) / heatKernel t z := by
    ext z
    simp [heatKernelDerivRatioBound_def, ht]
  rw [heq]
  have hcd := contDiff_heatKernel (E := E) t (k := (⊤ : ℕ∞))
  refine Continuous.div ?_ (hcd.continuous) (fun z ↦ (heatKernel_pos ht z).ne')
  exact (((hcd.continuous_iteratedFDeriv (m := 1) (WithTop.coe_le_coe.mpr le_top)).norm).add
    ((hcd.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr le_top)).norm)).add
    ((hcd.continuous_iteratedFDeriv (m := 3) (WithTop.coe_le_coe.mpr le_top)).norm)

/-- Integrability of $Q_t(z)^s p_\tau(z)$ on $E$ for any $t > 0$, $\tau > 0$, and $s \ge 0$. -/
theorem integrable_heatKernelDerivRatioBound_rpow_mul_heatKernel
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun z : E ↦ (heatKernelDerivRatioBound E t z) ^ s * heatKernel τ z) volume := by
  obtain ⟨C, hC, hpoly⟩ := exists_heatKernelDerivRatioBound_le_poly (E := E) ht
  have hmeas : AEStronglyMeasurable
      (fun z : E ↦ (heatKernelDerivRatioBound E t z) ^ s * heatKernel τ z) volume :=
    ((Real.continuous_rpow_const hs).comp (continuous_heatKernelDerivRatioBound ht)).mul
      (contDiff_heatKernel τ (k := 0)).continuous |>.aestronglyMeasurable
  have hdom_int : Integrable
      (fun z : E ↦ (C ^ s * 2 ^ (3 * s)) *
        (heatKernel τ z + ‖z‖ ^ (3 * s) * heatKernel τ z)) volume :=
    ((integrable_heatKernel hτ).add
      (integrable_norm_rpow_mul_heatKernel hτ (by positivity))).const_mul _
  refine Integrable.mono' hdom_int hmeas (Eventually.of_forall fun z ↦ ?_)
  have hQ_nn : 0 ≤ heatKernelDerivRatioBound E t z := heatKernelDerivRatioBound_nonneg t z
  have hK_nn : 0 ≤ heatKernel τ z := (heatKernel_pos hτ z).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hQ_nn s) hK_nn)]
  have hQs : (heatKernelDerivRatioBound E t z) ^ s ≤ (C * (1 + ‖z‖) ^ 3) ^ s :=
    rpow_le_rpow hQ_nn (hpoly z) hs
  have h1z : (1 + ‖z‖) ^ (3 : ℝ) ≤ (2 * max 1 ‖z‖) ^ (3 : ℝ) := by
    refine rpow_le_rpow (by positivity) ?_ (by norm_num)
    have h1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 _
    have h2 : ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 _
    linarith
  have hmax : (max 1 ‖z‖) ^ (3 * s) ≤ 1 + ‖z‖ ^ (3 * s) := by
    rcases le_total ‖z‖ 1 with hz | hz
    · rw [max_eq_left hz, one_rpow]
      linarith [rpow_nonneg (norm_nonneg z) (3 * s)]
    · rw [max_eq_right hz]
      linarith
  have hCs : (C * (1 + ‖z‖) ^ 3) ^ s ≤ (C ^ s * 2 ^ (3 * s)) * (1 + ‖z‖ ^ (3 * s)) := by
    calc (C * (1 + ‖z‖) ^ 3) ^ s
        = C ^ s * ((1 + ‖z‖) ^ (3 : ℝ)) ^ s := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast (1 + ‖z‖)]
          norm_cast
      _ ≤ C ^ s * ((2 * max 1 ‖z‖) ^ (3 : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h1z hs) (rpow_nonneg hC.le s)
      _ = C ^ s * (2 ^ (3 * s) * (max 1 ‖z‖) ^ (3 * s)) := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * max 1 ‖z‖),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ C ^ s * (2 ^ (3 * s) * (1 + ‖z‖ ^ (3 * s))) := by gcongr
      _ = (C ^ s * 2 ^ (3 * s)) * (1 + ‖z‖ ^ (3 * s)) := by ring
  calc (heatKernelDerivRatioBound E t z) ^ s * heatKernel τ z
      ≤ (C * (1 + ‖z‖) ^ 3) ^ s * heatKernel τ z := mul_le_mul_of_nonneg_right hQs hK_nn
    _ ≤ ((C ^ s * 2 ^ (3 * s)) * (1 + ‖z‖ ^ (3 * s))) * heatKernel τ z :=
        mul_le_mul_of_nonneg_right hCs hK_nn
    _ = (C ^ s * 2 ^ (3 * s)) * (heatKernel τ z + ‖z‖ ^ (3 * s) * heatKernel τ z) := by ring

/-- For $t > 0$ and $q \ge 0$, $Q_t(z)^q p_t(z)$ is dominated by a constant multiple of the
doubled-time heat kernel $p_{2t}(z)$. -/
theorem exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le_two_mul
    {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > 0, ∀ z : E,
      (heatKernelDerivRatioBound E t z) ^ q * heatKernel t z ≤ C * heatKernel (2 * t) z := by
  obtain ⟨C₀, hC₀, hpoly⟩ := exists_heatKernelDerivRatioBound_le_poly (E := E) ht
  let N : ℕ := Nat.ceil (3 * q)
  obtain ⟨M, hM, hKM⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) ht N
  refine ⟨C₀ ^ q * M, by positivity, fun z ↦ ?_⟩
  have hQ_nn : 0 ≤ heatKernelDerivRatioBound E t z := heatKernelDerivRatioBound_nonneg t z
  have hK_nn : 0 ≤ heatKernel t z := (heatKernel_pos ht z).le
  have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hQq : (heatKernelDerivRatioBound E t z) ^ q ≤ C₀ ^ q * (1 + ‖z‖) ^ N := by
    calc (heatKernelDerivRatioBound E t z) ^ q
        ≤ (C₀ * (1 + ‖z‖) ^ 3) ^ q := rpow_le_rpow hQ_nn (hpoly z) hq
      _ = C₀ ^ q * ((1 + ‖z‖) ^ (3 : ℝ)) ^ q := by
          rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_natCast (1 + ‖z‖)]
          norm_cast
      _ = C₀ ^ q * (1 + ‖z‖) ^ (3 * q) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖z‖)]
      _ ≤ C₀ ^ q * (1 + ‖z‖) ^ (N : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le h1z (Nat.le_ceil (3 * q)))
            (rpow_nonneg hC₀.le q)
      _ = C₀ ^ q * (1 + ‖z‖) ^ N := by rw [Real.rpow_natCast]
  calc (heatKernelDerivRatioBound E t z) ^ q * heatKernel t z
      ≤ (C₀ ^ q * (1 + ‖z‖) ^ N) * heatKernel t z :=
        mul_le_mul_of_nonneg_right hQq hK_nn
    _ = C₀ ^ q * ((1 + ‖z‖) ^ N * heatKernel t z) := by ring
    _ ≤ C₀ ^ q * (M * heatKernel (2 * t) z) :=
        mul_le_mul_of_nonneg_left (hKM z) (rpow_nonneg hC₀.le q)
    _ = (C₀ ^ q * M) * heatKernel (2 * t) z := by ring

/-- Uniform pointwise bound on $Q_t(z)^s p_t(z)$ for $t > 0$ and $s \ge 0$. -/
theorem exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le
    {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) :
    ∃ M > 0, ∀ z : E, (heatKernelDerivRatioBound E t z) ^ s * heatKernel t z ≤ M := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le_two_mul (E := E) ht hs
  refine ⟨C * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2), by positivity, fun z ↦ ?_⟩
  exact (hbd z).trans (mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) z) hC.le)

/-- For any $0 < t_1 < t_2$ and $N \in \mathbb{N}$, the polynomial-weighted heat kernel
$(1 + \|z\|)^N p_{t_1}(z)$ is bounded above by a positive constant multiple of $p_{t_2}(z)$. -/
theorem exists_heatKernel_one_add_norm_pow_le_heatKernel {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : t₁ < t₂) (N : ℕ) :
    ∃ M > 0, ∀ z : E, (1 + ‖z‖) ^ N * heatKernel t₁ z ≤ M * heatKernel t₂ z := by
  have ht₂_pos : 0 < t₂ := lt_trans ht₁ ht₂
  set c := 1 / (4 * t₁) - 1 / (4 * t₂)
  have hc : 0 < c := by
    dsimp only [c]
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  set d := (finrank ℝ E : ℝ)
  set A := (t₂ / t₁) ^ (d / 2)
  have hA : 0 < A := by positivity
  refine ⟨A * (N.factorial : ℝ) * Real.exp (1 + 1 / (4 * c)),
    mul_pos (mul_pos hA (Nat.cast_pos.mpr (Nat.factorial_pos N))) (Real.exp_pos _), fun z ↦ ?_⟩
  set r := ‖z‖
  have hpow : (1 + r) ^ N ≤ (N.factorial : ℝ) * Real.exp (1 + r) := by
    have h := Real.pow_div_factorial_le_exp (1 + r) (by positivity) N
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  have hquad : 1 + r - c * r ^ 2 ≤ 1 + 1 / (4 * c) := by
    have hdiff : 1 + 1 / (4 * c) - (1 + r - c * r ^ 2) = c * (r - 1 / (2 * c)) ^ 2 := by
      field_simp [hc.ne']
      ring
    exact sub_nonneg.mp (hdiff ▸ mul_nonneg hc.le (sq_nonneg _))
  have hpref : (4 * π * t₁) ^ (-d / 2) = A * (4 * π * t₂) ^ (-d / 2) := by
    dsimp only [A]
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [ht₁.ne', ht₂_pos.ne', pi_ne_zero]
  have hexp_split : Real.exp (-r ^ 2 / (4 * t₁)) =
      Real.exp (-c * r ^ 2) * Real.exp (-r ^ 2 / (4 * t₂)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    field_simp [ht₁.ne', ht₂_pos.ne']
    ring
  have hK_eq : heatKernel t₁ z = A * Real.exp (-c * r ^ 2) * heatKernel t₂ z := by
    rw [heatKernel_apply, heatKernel_apply, hpref, hexp_split]
    dsimp only [r]
    ring
  have hK₂_nn : 0 ≤ heatKernel t₂ z := (heatKernel_pos ht₂_pos z).le
  calc (1 + ‖z‖) ^ N * heatKernel t₁ z
      = (1 + r) ^ N * (A * Real.exp (-c * r ^ 2) * heatKernel t₂ z) := by
          rw [hK_eq]
    _ = A * ((1 + r) ^ N * Real.exp (-c * r ^ 2)) * heatKernel t₂ z := by ring
    _ ≤ A * ((N.factorial : ℝ) * Real.exp (1 + 1 / (4 * c))) * heatKernel t₂ z := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA.le) hK₂_nn
        calc (1 + r) ^ N * Real.exp (-c * r ^ 2)
            ≤ (N.factorial : ℝ) * Real.exp (1 + r) * Real.exp (-c * r ^ 2) := by gcongr
          _ = (N.factorial : ℝ) * Real.exp (1 + r - c * r ^ 2) := by
              rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_mul]
          _ ≤ (N.factorial : ℝ) * Real.exp (1 + 1 / (4 * c)) := by gcongr
    _ = A * (N.factorial : ℝ) * Real.exp (1 + 1 / (4 * c)) * heatKernel t₂ z := by ring

end HeatKernelRatioPolyBound

end Papers.arxiv_2601_12944
