module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.NUSLogAndLineSearch

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adam Convergence under `(L₀, L₁)` Non-Uniform Smoothness

Formalizes the structural lemmas and stationary-point convergence theorem for coordinate-wise
Adam under `(L₀, L₁)` gradient-based non-uniform smoothness (`IsGNUS`) in `Sections/RMS-Adam.tex`
and `Appendix/General-NUS.tex` of `arXiv:2605.30648v1`:

1. **Multiplicative gradient Lipschitzness** (`gnus_hessian_rhs_le_exp`, `gnus_grad_multi_lip`).
2. **RMS preconditioner bounds** (`gnus_rms_denom_le`, `gnus_rms_ratio_bound`).
3. **Local gradient Lipschitzness and descent** (`gnus_grad_lip`, `gnus_grad_lip_div`,
   `gnus_descent_ineq`, `gnus_descent_ineq_div`).
4. **Adam direction, descent, and momentum bounds** (`lpNorm_adamDir_le`,
   `lpNorm_adamDirZero_le`, `adam_dir_bound_nonzero_init_counterexample`, `adam_descent_gnus`,
   `adam_descent_gnus_zero`, `adam_mom_bound_gnus`).
5. **Stationary-point convergence** (`adam_convergence_gnus_case1`, `adam_convergence_gnus_case2`,
   `adam_convergence_gnus`, `adam_convergence_gnus_general_norm`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology
open Set Finset

/-! ### 1. Calculus Helpers & GNUS Properties -/

section GNUSProperties

variable {ι : Type*} [Fintype ι]

private lemma continuous_lpNorm_gnus {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (lpNorm p : EuclideanSpace ℝ ι → ℝ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h1 : Continuous (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp p x.ofLp) :=
    (PiLp.continuous_toLp p (fun _ : ι ↦ ℝ)).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  rw [show (lpNorm p : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ‖WithLp.toLp p x.ofLp‖ from
    funext (lpNorm_def p)]
  exact h1.norm

private lemma continuous_hessianCLM_gnus {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianCLM f) := by
  rw [show hessianCLM f = fderiv ℝ (gradient f) from funext (hessianCLM_def f)]
  exact (hf.gradient_right (by decide)).continuous_fderiv one_ne_zero

private lemma hasDerivAt_inner_grad_gnus {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (x v u : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪u, gradient f (x + s • v)⟫)
      ⟪u, hessianCLM f (x + t • v) v⟫ t := by
  have hgrad : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by decide)
  have hd : HasFDerivAt (gradient f) (hessianCLM f (x + t • v)) (x + t • v) := by
    rw [hessianCLM_def]; exact (hgrad.differentiable one_ne_zero (x + t • v)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
    (by simpa [Function.comp_def] using hd.comp_hasDerivAt t hline)

private lemma inner_hessianCLM_le_gnus {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : EuclideanSpace ℝ ι → ℝ) (θ u v : EuclideanSpace ℝ ι) :
    ⟪u, hessianCLM f θ v⟫ ≤ hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  calc ⟪u, hessianCLM f θ v⟫
      ≤ lpNorm p u * lpNorm q (hessianCLM f θ v) := inner_le_lpNorm_mul_lpNorm hpq _ _
    _ ≤ lpNorm p u * (clmLpOpNorm p q (hessianCLM f θ) * lpNorm p v) :=
        mul_le_mul_of_nonneg_left (lpNorm_apply_le_clmLpOpNorm hp1 hq1 _ _) (lpNorm_nonneg hp1 _)
    _ = hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by rw [hessianOpNorm_def]; ring

private lemma hasDerivAt_comp_line_gnus {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪gradient f (x + t • v), v⟫ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  simpa [Function.comp_def] using
    ((hf.differentiable (by decide) (x + t • v)).hasGradientAt).hasFDerivAt.comp_hasDerivAt
      t hline

private lemma second_deriv_comp_line_gnus {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ ι) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (x + s • v))) t = ⟪hessianCLM f (x + t • v) v, v⟫ := by
  have hfun : deriv (fun s : ℝ ↦ f (x + s • v)) = fun s : ℝ ↦ ⟪v, gradient f (x + s • v)⟫ := by
    ext s; rw [(hasDerivAt_comp_line_gnus hf x v s).deriv, real_inner_comm]
  rw [hfun, (hasDerivAt_inner_grad_gnus hf x v v t).deriv, real_inner_comm]

/-- Multiplicative growth of `L₀ + L₁ ‖∇ f(y)‖_q` valid for all `L₀ ≥ 0, L₁ ≥ 0` and all `x, y`:
`L₀ + L₁ ‖∇ f(y)‖_q ≤ (L₀ + L₁ ‖∇ f(x)‖_q) exp(L₁ ‖y - x‖_p)`. -/
theorem gnus_hessian_rhs_le_exp {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) (x y : EuclideanSpace ℝ ι) :
    L₀ + L₁ * lpNorm q (gradient f y) ≤
      (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp (L₁ * lpNorm p (y - x)) := by
  obtain ⟨hpq, _, hL₁, hhess⟩ := isGNUS_iff.mp hgnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦ L₀ + L₁ * lpNorm q (gradient f (γ t))
  let K : ℝ := L₁ * lpNorm p (y - x)
  have hK_nn : 0 ≤ K := mul_nonneg hL₁ (lpNorm_nonneg hp1 (y - x))
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.contDiff.gradient_right (by decide)
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul
    ((continuous_lpNorm_gnus hq1).comp (hgrad_c1.continuous.comp hγ_cont)))
  have hgronwall : ∀ t : ℝ, 0 ≤ t → φ t - φ 0 ≤ K * ∫ r in (0 : ℝ)..t, φ r := fun t ht ↦ by
    have hdiff : lpNorm q (gradient f (γ t) - gradient f (γ 0)) ≤
        lpNorm p (y - x) * ∫ r in (0 : ℝ)..t, φ r := by
      refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
      let ψ' : ℝ → ℝ := fun r ↦ ⟪u, hessianCLM f (γ r) (y - x)⟫
      have hψ'_cont : Continuous ψ' := (innerSL ℝ u).continuous.comp
        (((continuous_hessianCLM_gnus hf.contDiff).comp hγ_cont).clm_apply continuous_const)
      have hftc : ∫ r in (0 : ℝ)..t, ψ' r = ⟪u, gradient f (γ t) - gradient f (γ 0)⟫ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ hasDerivAt_inner_grad_gnus hf.contDiff x (y - x) u r)
          (hψ'_cont.intervalIntegrable 0 t), inner_sub_right]
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht (hψ'_cont.intervalIntegrable 0 t)
        ((continuous_const.mul hφ_cont).intervalIntegrable 0 t) fun r _ ↦ ?_
      calc ⟪u, hessianCLM f (γ r) (y - x)⟫
          ≤ hessianOpNorm p q f (γ r) * lpNorm p u * lpNorm p (y - x) :=
            inner_hessianCLM_le_gnus hpq f (γ r) u (y - x)
        _ ≤ hessianOpNorm p q f (γ r) * lpNorm p (y - x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (hessianOpNorm_nonneg hp1 hq1 f (γ r)) hu)
              (lpNorm_nonneg hp1 _)
        _ ≤ φ r * lpNorm p (y - x) :=
            mul_le_mul_of_nonneg_right (hhess (γ r)) (lpNorm_nonneg hp1 _)
        _ = lpNorm p (y - x) * φ r := mul_comm _ _
    have hrev : lpNorm q (gradient f (γ t)) - lpNorm q (gradient f (γ 0)) ≤
        lpNorm q (gradient f (γ t) - gradient f (γ 0)) :=
      (le_abs_self _).trans (abs_lpNorm_sub_lpNorm_le hq1 _ _)
    calc φ t - φ 0 = L₁ * (lpNorm q (gradient f (γ t)) - lpNorm q (gradient f (γ 0))) := by
          dsimp [φ]; ring
      _ ≤ L₁ * (lpNorm p (y - x) * ∫ r in (0 : ℝ)..t, φ r) :=
          mul_le_mul_of_nonneg_left (hrev.trans hdiff) hL₁
      _ = K * ∫ r in (0 : ℝ)..t, φ r := by dsimp [K]; ring
  let g : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, φ r
  let H : ℝ → ℝ := fun t ↦ Real.exp (-(K * t)) * (φ 0 + K * g t)
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt H (Real.exp (-(K * t)) * K * (φ t - (φ 0 + K * g t))) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(K * s))) (Real.exp (-(K * t)) * (-K)) t := by
      have hlin := ((hasDerivAt_id' t).const_mul K).fun_neg
      rw [mul_one] at hlin; exact hlin.exp
    have hg : HasDerivAt g (φ t) t := intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable 0 t) (hφ_cont.stronglyMeasurableAtFilter _ _)
      hφ_cont.continuousAt
    have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + K * g s) (K * φ t) t := by
      convert (hg.const_mul K).const_add (φ 0) using 1
    convert hexp.mul hlin using 1; ring
  have hH_diff : Differentiable ℝ H := fun t ↦ (hH_deriv t).differentiableAt
  have hH_anti : AntitoneOn H (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    hH_diff.continuous.continuousOn hH_diff.differentiableOn fun t ht ↦ by
      rw [(hH_deriv t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_nonneg _) hK_nn)
        (sub_nonpos.mpr (by linarith [hgronwall t (interior_subset ht)]))
  have hH1 : Real.exp (-K) * (φ 0 + K * g 1) ≤ φ 0 := by
    simpa [H, g] using hH_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) zero_le_one zero_le_one
  have hbound : φ 0 + K * g 1 ≤ φ 0 * Real.exp K := by
    have hmul := mul_le_mul_of_nonneg_left hH1 (Real.exp_pos K).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    linarith [mul_comm (Real.exp K) (φ 0)]
  have hfinal : φ 1 ≤ φ 0 * Real.exp K :=
    (by linarith [hgronwall 1 zero_le_one] : φ 1 ≤ φ 0 + K * g 1).trans hbound
  simpa [φ, K, γ] using hfinal

/-- Multiplicative gradient Lipschitzness under `(L₀, L₁)` non-uniform smoothness
(`\label{lemma:grad-multi-lip-gnus}`): for `L₁ > 0` and all `x, y`,
`‖∇ f(y)‖_q + L₀ / L₁ ≤ (‖∇ f(x)‖_q + L₀ / L₁) exp(L₁ ‖y - x‖_p)`. -/
theorem gnus_grad_multi_lip {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) (hL₁ : 0 < L₁)
    (x y : EuclideanSpace ℝ ι) :
    lpNorm q (gradient f y) + L₀ / L₁ ≤
      (lpNorm q (gradient f x) + L₀ / L₁) * Real.exp (L₁ * lpNorm p (y - x)) := by
  have hmul : L₁ * (lpNorm q (gradient f y) + L₀ / L₁) ≤
      L₁ * ((lpNorm q (gradient f x) + L₀ / L₁) * Real.exp (L₁ * lpNorm p (y - x))) :=
    calc L₁ * (lpNorm q (gradient f y) + L₀ / L₁) = L₀ + L₁ * lpNorm q (gradient f y) := by
          field_simp [hL₁.ne']; ring
      _ ≤ (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp (L₁ * lpNorm p (y - x)) :=
          gnus_hessian_rhs_le_exp hf hgnus x y
      _ = L₁ * ((lpNorm q (gradient f x) + L₀ / L₁) * Real.exp (L₁ * lpNorm p (y - x))) := by
          field_simp [hL₁.ne']; ring
  exact le_of_mul_le_mul_left hmul hL₁

private lemma gnus_segment_rhs_le_exp {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : L₁ * lpNorm p (y - x) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L₀ + L₁ * lpNorm q (gradient f (x + t • (y - x))) ≤
      (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp t := by
  obtain ⟨hpq, hL₀, hL₁, _⟩ := isGNUS_iff.mp hgnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hdist : L₁ * lpNorm p ((x + t • (y - x)) - x) ≤ t := by
    rw [add_sub_cancel_left, lpNorm_smul hp1, abs_of_nonneg ht.1]; nlinarith [ht.1, hxy]
  exact (gnus_hessian_rhs_le_exp hf hgnus x (x + t • (y - x))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdist)
      (add_nonneg hL₀ (mul_nonneg hL₁ (lpNorm_nonneg hq1 _))))

/-- Local gradient Lipschitzness under `(L₀, L₁)` non-uniform smoothness
(`\label{lemma:grad-lip-gnus}`): whenever `L₁ ‖y - x‖_p ≤ 1`,
`‖∇ f(y) - ∇ f(x)‖_q ≤ (L₀ + L₁ ‖∇ f(x)‖_q) e ‖y - x‖_p`. -/
theorem gnus_grad_lip {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : L₁ * lpNorm p (y - x) ≤ 1) :
    lpNorm q (gradient f y - gradient f x) ≤
      (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp 1 * lpNorm p (y - x) := by
  obtain ⟨hpq, hL₀, hL₁, hhess⟩ := isGNUS_iff.mp hgnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪u, hessianCLM f (γ t) (y - x)⟫
  have hψ'_cont : Continuous ψ' := (innerSL ℝ u).continuous.comp
    (((continuous_hessianCLM_gnus hf.contDiff).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ⟪u, gradient f y - gradient f x⟫ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_inner_grad_gnus hf.contDiff x (y - x) u t)
      (hψ'_cont.intervalIntegrable 0 1)]
    simp [inner_sub_right]
  let C : ℝ := (L₀ + L₁ * lpNorm q (gradient f x)) * lpNorm p (y - x)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (add_nonneg hL₀ (mul_nonneg hL₁ (lpNorm_nonneg hq1 _))) (lpNorm_nonneg hp1 _)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ C * Real.exp t := fun t ht ↦ by
    calc ⟪u, hessianCLM f (γ t) (y - x)⟫
        ≤ hessianOpNorm p q f (γ t) * lpNorm p u * lpNorm p (y - x) :=
          inner_hessianCLM_le_gnus hpq f (γ t) u (y - x)
      _ ≤ hessianOpNorm p q f (γ t) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hessianOpNorm_nonneg hp1 hq1 f (γ t)) hu) (lpNorm_nonneg hp1 _)
      _ ≤ (L₀ + L₁ * lpNorm q (gradient f (γ t))) * lpNorm p (y - x) :=
          mul_le_mul_of_nonneg_right (hhess (γ t)) (lpNorm_nonneg hp1 _)
      _ ≤ ((L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp t) * lpNorm p (y - x) :=
          mul_le_mul_of_nonneg_right
            (gnus_segment_rhs_le_exp hf hgnus hxy ht) (lpNorm_nonneg hp1 _)
      _ = C * Real.exp t := by dsimp [C]; ring
  have hint_exp : ∫ t in (0 : ℝ)..1, C * Real.exp t = C * Real.exp 1 - C := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_exp t).const_mul C)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1)]; simp
  rw [← hftc]
  calc ∫ t in (0 : ℝ)..1, ψ' t ≤ ∫ t in (0 : ℝ)..1, C * Real.exp t :=
        intervalIntegral.integral_mono_on zero_le_one (hψ'_cont.intervalIntegrable 0 1)
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1) hpt
    _ ≤ C * Real.exp 1 := by rw [hint_exp]; exact sub_le_self _ hC_nn
    _ = (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp 1 * lpNorm p (y - x) := by dsimp [C]; ring

/-- Division-form specialization of `gnus_grad_lip` for `L₁ > 0` and `‖y - x‖_p ≤ 1 / L₁`. -/
theorem gnus_grad_lip_div {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) (hL₁ : 0 < L₁)
    {x y : EuclideanSpace ℝ ι} (hxy : lpNorm p (y - x) ≤ 1 / L₁) :
    lpNorm q (gradient f y - gradient f x) ≤
      (L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp 1 * lpNorm p (y - x) :=
  gnus_grad_lip hf hgnus <|
    (mul_le_mul_of_nonneg_left hxy hL₁.le).trans_eq (mul_one_div_cancel hL₁.ne')

/-- Quadratic descent inequality under `(L₀, L₁)` non-uniform smoothness
(`\label{lemma:descent-ineq-gnus}`): whenever `L₁ ‖y - x‖_p ≤ 1`,
`f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (L₀ + L₁ ‖∇ f(x)‖_q) ‖y - x‖_p²`. -/
theorem gnus_descent_ineq {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : L₁ * lpNorm p (y - x) ≤ 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ +
      (L₀ + L₁ * lpNorm q (gradient f x)) * (lpNorm p (y - x)) ^ 2 := by
  obtain ⟨hpq, hL₀, hL₁, hhess⟩ := isGNUS_iff.mp hgnus
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hg_c2 : ContDiff ℝ 2 g :=
    hf.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by decide)
  have hg'_diff : Differentiable ℝ (deriv g) := hg_c2.differentiable_deriv_two
  have hg''_cont : Continuous (deriv (deriv g)) :=
    (hg_c2.deriv' (n := 1)).continuous_deriv le_rfl
  let Φ : ℝ → ℝ := fun t ↦ g t + (1 - t) * deriv g t
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ ((1 - t) * deriv (deriv g) t) t :=
    fun t _ ↦ by
      have h1mt := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert (hg_diff t).hasDerivAt.add (h1mt.mul (hg'_diff t).hasDerivAt) using 1; ring
  have htaylor : ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t =
      f y - (f x + ⟪gradient f x, y - x⟫) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)]
    have hg'0 : deriv g 0 = ⟪gradient f x, y - x⟫ := by
      simpa using (hasDerivAt_comp_line_gnus hf.contDiff x (y - x) 0).deriv
    simp [Φ, g, hg'0]
  let M : ℝ := (L₀ + L₁ * lpNorm q (gradient f x)) * (lpNorm p (y - x)) ^ 2
  have hM_nn : 0 ≤ M :=
    mul_nonneg (add_nonneg hL₀ (mul_nonneg hL₁ (lpNorm_nonneg hq1 _))) (sq_nonneg _)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * deriv (deriv g) t ≤ M * ((1 - t) * Real.exp t) := fun t ht ↦ by
    have hdd : deriv (deriv g) t ≤ M * Real.exp t := by
      rw [second_deriv_comp_line_gnus hf.contDiff x (y - x) t, real_inner_comm]
      calc ⟪y - x, hessianCLM f (x + t • (y - x)) (y - x)⟫
          ≤ hessianOpNorm p q f (x + t • (y - x)) * (lpNorm p (y - x)) ^ 2 := by
            linarith [inner_hessianCLM_le_gnus hpq f (x + t • (y - x)) (y - x) (y - x)]
        _ ≤ (L₀ + L₁ * lpNorm q (gradient f (x + t • (y - x)))) * (lpNorm p (y - x)) ^ 2 :=
            mul_le_mul_of_nonneg_right (hhess _) (sq_nonneg _)
        _ ≤ ((L₀ + L₁ * lpNorm q (gradient f x)) * Real.exp t) * (lpNorm p (y - x)) ^ 2 :=
            mul_le_mul_of_nonneg_right (gnus_segment_rhs_le_exp hf hgnus hxy ht) (sq_nonneg _)
        _ = M * Real.exp t := by dsimp [M]; ring
    calc (1 - t) * deriv (deriv g) t ≤ (1 - t) * (M * Real.exp t) :=
          mul_le_mul_of_nonneg_left hdd (sub_nonneg.mpr ht.2)
      _ = M * ((1 - t) * Real.exp t) := by ring
  have hint_w : ∫ t in (0 : ℝ)..1, M * ((1 - t) * Real.exp t) = M * (Real.exp 1 - 2) := by
    let E : ℝ → ℝ := fun s ↦ M * ((2 - s) * Real.exp s)
    have hE : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt E (M * ((1 - t) * Real.exp t)) t := fun t _ ↦ by
      have h2mt := (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert (h2mt.mul (Real.hasDerivAt_exp t)).const_mul M using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hE
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        Real.continuous_exp)).intervalIntegrable 0 1)]
    dsimp [E]; norm_num; ring
  have hrem_le : f y - (f x + ⟪gradient f x, y - x⟫) ≤ M := by
    rw [← htaylor]
    calc ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t
        ≤ ∫ t in (0 : ℝ)..1, M * ((1 - t) * Real.exp t) := intervalIntegral.integral_mono_on
          zero_le_one
          (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)
          ((continuous_const.mul ((continuous_const.sub continuous_id).mul
            Real.continuous_exp)).intervalIntegrable 0 1) hpt
      _ ≤ M := by rw [hint_w]; nlinarith [Real.exp_one_lt_three]
  linarith

/-- Division-form specialization of `gnus_descent_ineq` for `L₁ > 0` and `‖y - x‖_p ≤ 1 / L₁`. -/
theorem gnus_descent_ineq_div {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) (hL₁ : 0 < L₁)
    {x y : EuclideanSpace ℝ ι} (hxy : lpNorm p (y - x) ≤ 1 / L₁) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ +
      (L₀ + L₁ * lpNorm q (gradient f x)) * (lpNorm p (y - x)) ^ 2 :=
  gnus_descent_ineq hf hgnus <|
    (mul_le_mul_of_nonneg_left hxy hL₁.le).trans_eq (mul_one_div_cancel hL₁.ne')

end GNUSProperties

/-! ### 2. Finset Helpers & RMS Preconditioner Ratio Bound (`lemma:rms-ratio-2pl-gnus`) -/

section FinsetAndRMSRatio

private lemma sum_Icc_rev (φ : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, φ (t - s) = ∑ j ∈ Finset.range t, φ j := by
  refine Finset.sum_bij (fun s _ ↦ t - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hs; omega
  · intro s₁ h₁ s₂ h₂ h
    have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
  · intro j hj; refine ⟨t - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
    · rw [Finset.mem_range] at hj; omega
  · intro _ _; rfl

private lemma geom_sum_range_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq, one_div, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1mr.le

private lemma sum_weighted_sq_le {α : Type*} (S : Finset α) (w a : α → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * a x) ^ 2 ≤ (∑ x ∈ S, w x) * ∑ x ∈ S, w x * (a x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ Real.sqrt (w x))
    (fun x ↦ Real.sqrt (w x) * a x)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw x hx)]
  · congr 1
    · exact Finset.sum_congr rfl fun x hx ↦ Real.sq_sqrt (hw x hx)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [mul_pow, Real.sq_sqrt (hw x hx)]

private lemma sq_sum_le_sum_sq_div_mul_sum {α : Type*} (S : Finset α) (a b : α → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ b x) (hz : ∀ x ∈ S, b x = 0 → a x = 0) :
    (∑ x ∈ S, a x) ^ 2 ≤ (∑ x ∈ S, (a x) ^ 2 / b x) * ∑ x ∈ S, b x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ a x / Real.sqrt (b x))
    (fun x ↦ Real.sqrt (b x))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases eq_or_lt_of_le (hb x hx) with h0 | hpos
    · simp [h0, hz x hx h0.symm]
    · exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne').symm
  · congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [div_pow, Real.sq_sqrt (hb x hx)]
    · exact Finset.sum_congr rfl fun x hx ↦ Real.sq_sqrt (hb x hx)

private lemma sum_Icc_telescope (u : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (u t - u (t + 1)) = u 1 - u (T + 1) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), ih]; ring

variable {ι : Type*} [Fintype ι]

/-- Upper bound on the RMS preconditioner denominator under `(L₀, L₁)` non-uniform smoothness
(`Appendix/General-NUS.tex:148-151`). -/
theorem gnus_rms_denom_le {L₀ L₁ β a : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f) (hL₁ : 0 < L₁)
    (hβa : Real.sqrt β * Real.exp a < 1)
    (hstep : ∀ s : ℕ, 1 ≤ s → s < t → lpNorm ∞ (θ s - θ (s + 1)) ≤ a / L₁) :
    Real.sqrt (1 - β) *
        ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j))) ≤
      Real.sqrt (1 - β) * (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) /
        (1 - Real.sqrt β * Real.exp a) := by
  have hL₀ : 0 ≤ L₀ := (isGNUS_iff.mp hgnus).2.1
  have hgrad_rec : ∀ j : ℕ, j < t →
      lpNorm 1 (gradient f (θ (t - j))) + L₀ / L₁ ≤
        (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) * Real.exp (a * (j : ℝ)) := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjt
      have hs := hstep (t - (j + 1)) (by omega) (by omega)
      have hdist : L₁ * lpNorm ∞ (θ (t - (j + 1)) - θ (t - j)) ≤ a := by
        rw [← show t - (j + 1) + 1 = t - j by omega]
        exact (mul_le_mul_of_nonneg_left hs hL₁.le).trans_eq (mul_div_cancel₀ a hL₁.ne')
      have hnn : 0 ≤ lpNorm 1 (gradient f (θ (t - j))) + L₀ / L₁ :=
        add_nonneg (lpNorm_nonneg le_rfl _) (div_nonneg hL₀ hL₁.le)
      calc lpNorm 1 (gradient f (θ (t - (j + 1)))) + L₀ / L₁
          ≤ (lpNorm 1 (gradient f (θ (t - j))) + L₀ / L₁) *
              Real.exp (L₁ * lpNorm ∞ (θ (t - (j + 1)) - θ (t - j))) :=
            gnus_grad_multi_lip hf hgnus hL₁ _ _
        _ ≤ (lpNorm 1 (gradient f (θ (t - j))) + L₀ / L₁) * Real.exp a :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdist) hnn
        _ ≤ ((lpNorm 1 (gradient f (θ t)) + L₀ / L₁) * Real.exp (a * (j : ℝ))) * Real.exp a :=
            mul_le_mul_of_nonneg_right (ih (Nat.lt_of_succ_lt hjt)) (Real.exp_nonneg a)
        _ = (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) * Real.exp (a * ((j + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hsum : ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j))) ≤
      (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) / (1 - Real.sqrt β * Real.exp a) := by
    have hnn_top : 0 ≤ lpNorm 1 (gradient f (θ t)) + L₀ / L₁ :=
      add_nonneg (lpNorm_nonneg le_rfl _) (div_nonneg hL₀ hL₁.le)
    calc ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j)))
        ≤ ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j *
            ((lpNorm 1 (gradient f (θ t)) + L₀ / L₁) * Real.exp (a * (j : ℝ))) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (by linarith [hgrad_rec j (Finset.mem_range.mp hj), div_nonneg hL₀ hL₁.le])
            (pow_nonneg (Real.sqrt_nonneg β) j)
      _ = (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) *
            ∑ j ∈ Finset.range t, (Real.sqrt β * Real.exp a) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) / (1 - Real.sqrt β * Real.exp a) := by
          have hg := geom_sum_range_le_inv
            (mul_nonneg (Real.sqrt_nonneg β) (Real.exp_nonneg a)) hβa t
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (hg.trans_eq (one_div _)) hnn_top
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

/-- Ratio lower bound for the RMS preconditioner under `(L₀, L₁)` non-uniform smoothness
(`\label{lemma:rms-ratio-2pl-gnus}`). -/
theorem gnus_rms_ratio_bound {L₀ L₁ β a : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f) (hL₁ : 0 < L₁)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hβa : Real.sqrt β * Real.exp a < 1)
    (ht : 1 ≤ t) (hstep : ∀ s : ℕ, 1 ≤ s → s < t → lpNorm ∞ (θ s - θ (s + 1)) ≤ a / L₁) :
    (lpNorm 1 (gradient f (θ t)) / (lpNorm 1 (gradient f (θ t)) + L₀ / L₁)) *
        ((1 - Real.sqrt β * Real.exp a) / Real.sqrt (1 - β)) ≤
      lpNorm 1 (gradient f (θ t)) /
        (Real.sqrt (1 - β) *
          ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j)))) := by
  have hL₀ : 0 ≤ L₀ := (isGNUS_iff.mp hgnus).2.1
  rcases eq_or_lt_of_le (lpNorm_nonneg (le_rfl : (1 : ℝ≥0∞) ≤ 1) (gradient f (θ t))) with
    hg0 | hg_pos
  · simp [← hg0]
  · have hsq_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ.2)
    have h1mr : 0 < 1 - Real.sqrt β * Real.exp a := sub_pos.mpr hβa
    have hdenom_ge : Real.sqrt (1 - β) * lpNorm 1 (gradient f (θ t)) ≤
        Real.sqrt (1 - β) *
          ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j))) :=
      mul_le_mul_of_nonneg_left (by
        simpa using Finset.single_le_sum
          (f := fun j ↦ (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j))))
          (fun _ _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β) _) (lpNorm_nonneg le_rfl _))
          (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht))) hsq_pos.le
    have hshift_pos : 0 < lpNorm 1 (gradient f (θ t)) + L₀ / L₁ :=
      add_pos_of_pos_of_nonneg hg_pos (div_nonneg hL₀ hL₁.le)
    refine le_trans (le_of_eq (by field_simp [hshift_pos.ne', hsq_pos.ne', h1mr.ne']))
      (div_le_div_of_nonneg_left hg_pos.le
        (lt_of_lt_of_le (mul_pos hsq_pos hg_pos) hdenom_ge)
        (gnus_rms_denom_le hf hgnus hL₁ hβa hstep))

end FinsetAndRMSRatio

/-! ### 3. Adam Direction, Descent, and Momentum Bounds -/

section AdamGNUSBounds

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma adamFirstMoment_eq_convex_sum {β₁ : ℝ} (g : ℕ → EuclideanSpace ℝ ι)
    {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    adamFirstMoment β₁ g t i =
      β₁ ^ (t - 1) * (g 1).ofLp i +
        (1 - β₁) * ∑ s ∈ Finset.Icc 2 t, β₁ ^ (t - s) * (g s).ofLp i := by
  induction t, ht using Nat.le_induction with
  | base => rw [adamFirstMoment_one]; simp
  | succ k hk ih =>
    rw [adamFirstMoment_succ, ih, Finset.sum_Icc_succ_top (show 2 ≤ k + 1 by omega),
      Nat.sub_self, pow_zero, one_mul, mul_add, mul_add, ← mul_assoc, ← pow_succ',
      show k - 1 + 1 = k by omega, Nat.add_sub_cancel]
    have hshift : β₁ * ((1 - β₁) * ∑ s ∈ Finset.Icc 2 k, β₁ ^ (k - s) * (g s).ofLp i) =
        (1 - β₁) * ∑ s ∈ Finset.Icc 2 k, β₁ ^ (k + 1 - s) * (g s).ofLp i := by
      rw [← mul_assoc, mul_comm β₁ (1 - β₁), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [show k + 1 - s = (k - s) + 1 by have := (Finset.mem_Icc.mp hs).2; omega, pow_succ']
      ring
    linarith [hshift]

omit [Fintype ι] in
private lemma adamSecondMoment_nonneg {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) : 0 ≤ adamSecondMoment β₂ g t i := by
  rw [show adamSecondMoment β₂ g t i = _ from rmsSecondMoment_eq_sum β₂ g t i]
  exact mul_nonneg (sub_nonneg.mpr hβ₂1.le)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₂0 _) (sq_nonneg _))

omit [Fintype ι] in
private lemma adamSecondMoment_ge_last {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    (1 - β₂) * ((g t).ofLp i) ^ 2 ≤ adamSecondMoment β₂ g t i := by
  rw [show adamSecondMoment β₂ g t i = _ from rmsSecondMoment_eq_sum β₂ g t i]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hβ₂1.le)
  simpa using Finset.single_le_sum (f := fun s ↦ β₂ ^ (t - s) * ((g s).ofLp i) ^ 2)
    (fun _ _ ↦ mul_nonneg (pow_nonneg hβ₂0 _) (sq_nonneg _)) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)

/-- Sharp `ℓ_∞` bound on the coordinate-wise Adam direction under `m₀ = g₁`:
`‖d_t‖_∞ ≤ 1 / √(1 - β₂)` for all `0 ≤ β₁ ≤ β₂ < 1` and `t ≥ 1`. -/
theorem lpNorm_adamDir_le {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) :
    lpNorm ∞ (adamDir β₁ β₂ 0 g t) ≤ 1 / Real.sqrt (1 - β₂) := by
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hsq_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1mβ₂
  have hβ₁1 : β₁ < 1 := lt_of_le_of_lt hβ₁₂ hβ₂
  rw [lpNorm_top_le_iff (div_nonneg zero_le_one hsq_pos.le)]
  intro i; rw [adamDir_ofLp, add_zero]
  let w : ℕ → ℝ := fun s ↦ if s = 1 then β₁ ^ (t - 1) else (1 - β₁) * β₁ ^ (t - s)
  have hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s := fun s _ ↦ by
    dsimp [w]; split_ifs
    · exact pow_nonneg hβ₁ _
    · exact mul_nonneg (sub_nonneg.mpr hβ₁1.le) (pow_nonneg hβ₁ _)
  have hw_le : ∀ s ∈ Finset.Icc 1 t, w s ≤ β₂ ^ (t - s) := fun s _ ↦ by
    dsimp [w]; split_ifs with hs1
    · subst hs1; exact pow_le_pow_left₀ hβ₁ hβ₁₂ _
    · exact (mul_le_of_le_one_left (pow_nonneg hβ₁ _) (by linarith)).trans
        (pow_le_pow_left₀ hβ₁ hβ₁₂ _)
  have hsplit : ∀ φ : ℕ → ℝ, ∑ s ∈ Finset.Icc 1 t, φ s = φ 1 + ∑ s ∈ Finset.Icc 2 t, φ s := by
    intro φ; rw [show Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) by ext s; simp; omega,
      Finset.sum_insert (by simp)]
  have hm_eq : adamFirstMoment β₁ g t i = ∑ s ∈ Finset.Icc 1 t, w s * (g s).ofLp i := by
    rw [adamFirstMoment_eq_convex_sum g ht i, hsplit]
    have hrest : (1 - β₁) * ∑ s ∈ Finset.Icc 2 t, β₁ ^ (t - s) * (g s).ofLp i =
        ∑ s ∈ Finset.Icc 2 t, w s * (g s).ofLp i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsne : s ≠ 1 := by have := (Finset.mem_Icc.mp hs).1; omega
      simp [w, hsne, mul_assoc]
    rw [hrest]; simp [w]
  have hw_sum : ∑ s ∈ Finset.Icc 1 t, w s = 1 := by
    rw [hsplit]
    have hrest : ∑ s ∈ Finset.Icc 2 t, w s = 1 - β₁ ^ (t - 1) := by
      have heq : ∑ s ∈ Finset.Icc 2 t, w s =
          (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j := by
        rw [← sum_Icc_rev (fun j ↦ β₁ ^ j) (t - 1), Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc]; have := Finset.mem_Icc.mp hs; omega
        · intro s₁ h₁ s₂ h₂ h
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩
          rw [Finset.mem_Icc] at hj ⊢; omega
        · intro s hs
          have hs1 := (Finset.mem_Icc.mp hs).1; have hst := (Finset.mem_Icc.mp hs).2
          have hsne : s ≠ 1 := by omega
          simp [w, hsne, show t - 1 - (s - 1) = t - s by omega]
      rw [heq, geom_sum_eq hβ₁1.ne]; field_simp [sub_ne_zero.mpr hβ₁1.ne]; ring
    rw [hrest]; simp [w]
  have hm_sq_le : (adamFirstMoment β₁ g t i) ^ 2 ≤ adamSecondMoment β₂ g t i / (1 - β₂) := by
    have hcs := sum_weighted_sq_le (Finset.Icc 1 t) w (fun s ↦ (g s).ofLp i) hw_nn
    rw [← hm_eq, hw_sum, one_mul] at hcs
    have hv_eq := rmsSecondMoment_eq_sum β₂ g t i
    calc (adamFirstMoment β₁ g t i) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 t, w s * ((g s).ofLp i) ^ 2 := hcs
      _ ≤ ∑ s ∈ Finset.Icc 1 t, β₂ ^ (t - s) * ((g s).ofLp i) ^ 2 :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right (hw_le s hs) (sq_nonneg _)
      _ = adamSecondMoment β₂ g t i / (1 - β₂) := by
          change _ = rmsSecondMoment β₂ g t i / (1 - β₂)
          rw [hv_eq, mul_div_cancel_left₀ _ h1mβ₂.ne']
  have hv_nn := adamSecondMoment_nonneg (hβ₁.trans hβ₁₂) hβ₂ g t i
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.sqrt_zero, div_zero, abs_zero]; exact div_nonneg zero_le_one hsq_pos.le
  · have hsqv_pos : 0 < Real.sqrt (adamSecondMoment β₂ g t i) := Real.sqrt_pos.mpr hv_pos
    have hsq_le : |adamFirstMoment β₁ g t i| ≤
        Real.sqrt (adamSecondMoment β₂ g t i) / Real.sqrt (1 - β₂) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_div hv_nn]; exact Real.sqrt_le_sqrt hm_sq_le
    rw [abs_div, abs_of_pos hsqv_pos, div_le_div_iff₀ hsqv_pos hsq_pos, one_mul]
    rwa [le_div_iff₀ hsq_pos] at hsq_le

/-- Exact `ℓ_∞` bound on the zero-initialized Adam direction (`m₀ = 0`):
`‖d^{(0)}_t‖_∞ ≤ √((1 - β₁) / (1 - β₂))` (`Appendix/General-NUS.tex:239-244`). -/
theorem lpNorm_adamDirZero_le {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    lpNorm ∞ (adamDirZero β₁ β₂ 0 g t) ≤ Real.sqrt ((1 - β₁) / (1 - β₂)) := by
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hβ₁1 : β₁ < 1 := lt_of_le_of_lt hβ₁₂ hβ₂
  have h1mβ₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  rw [lpNorm_top_le_iff (Real.sqrt_nonneg _)]; intro i; rw [adamDirZero_ofLp, add_zero]
  have hv_nn := adamSecondMoment_nonneg (hβ₁.trans hβ₁₂) hβ₂ g t i
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.sqrt_zero, div_zero, abs_zero]; exact Real.sqrt_nonneg _
  · have hcs := sum_weighted_sq_le (Finset.Icc 1 t) (fun s ↦ β₁ ^ (t - s))
      (fun s ↦ (g s).ofLp i) (fun _ _ ↦ pow_nonneg hβ₁ _)
    have hgeom : ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) ≤ 1 / (1 - β₁) := by
      rw [sum_Icc_rev]; exact geom_sum_range_le_inv hβ₁ hβ₁1 t
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * ((g s).ofLp i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₁ _) (sq_nonneg _)
    have hm_sq : (adamFirstMomentZero β₁ g t i) ^ 2 ≤
        ((1 - β₁) / (1 - β₂)) * adamSecondMoment β₂ g t i := by
      rw [adamFirstMomentZero_eq_sum, mul_pow]
      calc (1 - β₁) ^ 2 * (∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * (g s).ofLp i) ^ 2
          ≤ (1 - β₁) ^ 2 * ((1 / (1 - β₁)) *
              ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * ((g s).ofLp i) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_right hgeom hsum_nn)) (sq_nonneg _)
        _ = (1 - β₁) * ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * ((g s).ofLp i) ^ 2 := by
            field_simp [h1mβ₁.ne']
        _ ≤ (1 - β₁) * ∑ s ∈ Finset.Icc 1 t, β₂ ^ (t - s) * ((g s).ofLp i) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hβ₁ hβ₁₂ _) (sq_nonneg _)) h1mβ₁.le
        _ = ((1 - β₁) / (1 - β₂)) * adamSecondMoment β₂ g t i := by
            change _ = ((1 - β₁) / (1 - β₂)) * rmsSecondMoment β₂ g t i
            rw [rmsSecondMoment_eq_sum]; field_simp [h1mβ₂.ne']
    have hsqv_pos : 0 < Real.sqrt (adamSecondMoment β₂ g t i) := Real.sqrt_pos.mpr hv_pos
    rw [abs_div, abs_of_pos hsqv_pos, div_le_iff₀ hsqv_pos, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (div_nonneg h1mβ₁.le h1mβ₂.le)]
    exact Real.sqrt_le_sqrt hm_sq

/-- Counterexample showing that under `m₀ = g₁` (`adamDir`), the `√((1 - β₁) / (1 - β₂))` bound
from `lemma:adam-descent-gnus` fails at `t = 1` when `0 < β₁ ≤ β₂ < 1`: for `β₁ = β₂ = 1 / 2`
and `g₁ = 1` on `Fin 1`, `‖d₁‖_∞ = √2 > 1 = √((1 - β₁) / (1 - β₂))`. -/
theorem adam_dir_bound_nonzero_init_counterexample :
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    lpNorm ∞ (adamDir (1 / 2) (1 / 2) 0 g 1) = Real.sqrt 2 ∧
      Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2)) = 1 ∧
      Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2)) <
        lpNorm ∞ (adamDir (1 / 2) (1 / 2) 0 g 1) := by
  intro g
  have hval : lpNorm ∞ (adamDir (1 / 2) (1 / 2) 0 g 1) = Real.sqrt 2 := by
    have hv : adamSecondMoment (1 / 2) g 1 default = (2 : ℝ)⁻¹ := by
      change rmsSecondMoment (1 / 2) g (0 + 1) default = (2 : ℝ)⁻¹
      rw [rmsSecondMoment_succ, rmsSecondMoment_zero]; norm_num [g]
    rw [lpNorm_top, ciSup_unique, adamDir_ofLp, adamFirstMoment_one, add_zero, hv,
      Real.sqrt_inv, one_div, inv_inv]
    simp
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨hval, by norm_num, by rw [hval]; norm_num; exact hgt⟩

private lemma adam_descent_gnus_of_dir_bound {L₀ L₁ η B : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ θ' d : EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f)
    (hη : 0 ≤ η) (hB : lpNorm ∞ d ≤ B) (hsmall : L₁ * (η * B) ≤ 1) (hupd : θ' = θ - η • d) :
    f θ' ≤ f θ - η * ⟪gradient f θ, d⟫ + (L₀ + L₁ * lpNorm 1 (gradient f θ)) * η ^ 2 * B ^ 2 := by
  have hL₀ := (isGNUS_iff.mp hgnus).2.1; have hL₁ := (isGNUS_iff.mp hgnus).2.2.1
  have hdiff : θ' - θ = -(η • d) := by rw [hupd]; abel
  have hnorm : lpNorm ∞ (θ' - θ) ≤ η * B := by
    rw [hdiff, lpNorm_neg ∞ le_top, lpNorm_smul le_top, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hB hη
  have hdesc := gnus_descent_ineq hf hgnus ((mul_le_mul_of_nonneg_left hnorm hL₁).trans hsmall)
  have hinner : ⟪gradient f θ, θ' - θ⟫ = -η * ⟪gradient f θ, d⟫ := by
    rw [hdiff, inner_neg_right, inner_smul_right]; ring
  have hsq : (lpNorm ∞ (θ' - θ)) ^ 2 ≤ η ^ 2 * B ^ 2 :=
    (pow_le_pow_left₀ (lpNorm_nonneg le_top _) hnorm 2).trans_eq (by ring)
  have hquad := mul_le_mul_of_nonneg_left hsq
    (add_nonneg hL₀ (mul_nonneg hL₁ (lpNorm_nonneg le_rfl (gradient f θ))))
  linarith [hdesc, hinner, hquad]

/-- One-step Adam descent lemma under `(L₀, L₁)` non-uniform smoothness (`m₀ = g₁`, sharp
direction bound `B = 1 / √(1 - β₂)`, `\label{lemma:adam-descent-gnus}`). -/
theorem adam_descent_gnus {L₀ L₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (ht : 1 ≤ t) (hη : 0 ≤ η)
    (hstep_small : L₁ * (η * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hupd : θ (t + 1) = θ t - η • adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) :
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    lpNorm ∞ (adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) ≤ B ∧
      f (θ (t + 1)) ≤ f (θ t) - η * ⟪gradient f (θ t),
        adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t⟫ +
        (L₀ + L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * B ^ 2 :=
  have hd := lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ (fun s ↦ gradient f (θ s)) ht
  ⟨hd, adam_descent_gnus_of_dir_bound hf hgnus hη hd hstep_small hupd⟩

/-- One-step Adam descent lemma for zero-initialized momentum (`m₀ = 0`, `adamDirZero`) with
`B = √((1 - β₁) / (1 - β₂))` (`\label{lemma:adam-descent-gnus}`). -/
theorem adam_descent_gnus_zero {L₀ L₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 ≤ η)
    (hstep_small : L₁ * (η * Real.sqrt ((1 - β₁) / (1 - β₂))) ≤ 1)
    (hupd : θ (t + 1) = θ t - η • adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) :
    let B : ℝ := Real.sqrt ((1 - β₁) / (1 - β₂))
    lpNorm ∞ (adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) ≤ B ∧
      f (θ (t + 1)) ≤ f (θ t) - η * ⟪gradient f (θ t),
        adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t⟫ +
        (L₀ + L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * B ^ 2 :=
  have hd := lpNorm_adamDirZero_le hβ₁ hβ₁₂ hβ₂ (fun s ↦ gradient f (θ s)) t
  ⟨hd, adam_descent_gnus_of_dir_bound hf hgnus hη hd hstep_small hupd⟩

/-- Momentum discrepancy bound under `(L₀, L₁)` non-uniform smoothness
(`\label{lemma:adam-mom-bound-gnus}`), holding uniformly for all `0 ≤ β₁ ≤ β₂ < 1` (including
`β₁ = 0`) and `L₀ ≥ 0, L₁ ≥ 0`. -/
theorem adam_mom_bound_gnus {L₀ L₁ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {η : ℕ → ℝ} {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (ht : 1 ≤ t)
    (hupd : ∀ s : ℕ, 1 ≤ s → s < t →
      θ (s + 1) = θ s - η s • adamDir β₁ β₂ 0 (fun k ↦ gradient f (θ k)) s)
    (hη_nn : ∀ s : ℕ, 1 ≤ s → s < t → 0 ≤ η s)
    (hη_small : ∀ s : ℕ, 1 ≤ s → s < t → L₁ * (η s * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hη_exp : ∀ s : ℕ, 1 ≤ s → s < t →
      Real.exp (L₁ * (η s * (1 / Real.sqrt (1 - β₂)))) * Real.sqrt β₁ ≤ 1) :
    let g : ℕ → EuclideanSpace ℝ ι := fun k ↦ gradient f (θ k)
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
        Real.sqrt (adamSecondMoment β₂ g t i) ≤
      ((β₁ * Real.exp 1 * B *
        ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s) /
        Real.sqrt (1 - β₂)) * (L₀ + L₁ * lpNorm 1 (g t)) := by
  intro g B
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hsq_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1mβ₂
  have hL₀ := (isGNUS_iff.mp hgnus).2.1; have hL₁ := (isGNUS_iff.mp hgnus).2.2.1
  have hB_nn : 0 ≤ B := div_nonneg zero_le_one hsq_pos.le
  have hstep1 : ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
      Real.sqrt (adamSecondMoment β₂ g t i) ≤
      (∑ i : ι, |adamFirstMoment β₁ g t i - (g t).ofLp i|) / Real.sqrt (1 - β₂) := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv_ge := adamSecondMoment_ge_last (hβ₁.trans hβ₁₂) hβ₂ g ht i
    have hv_nn := adamSecondMoment_nonneg (hβ₁.trans hβ₁₂) hβ₂ g t i
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · rw [← hv0, Real.sqrt_zero, div_zero]; exact div_nonneg (abs_nonneg _) hsq_pos.le
    · have hsqv_pos := Real.sqrt_pos.mpr hv_pos
      have hsq_ge : Real.sqrt (1 - β₂) * |(g t).ofLp i| ≤
          Real.sqrt (adamSecondMoment β₂ g t i) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul h1mβ₂.le]; exact Real.sqrt_le_sqrt hv_ge
      rw [div_le_div_iff₀ hsqv_pos hsq_pos]
      nlinarith [abs_nonneg (adamFirstMoment β₁ g t i - (g t).ofLp i)]
  let Lbar : ℕ → ℝ := fun k ↦ L₀ + L₁ * lpNorm 1 (g k)
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      ∑ i : ι, |adamFirstMoment β₁ g k i - (g k).ofLp i| ≤
        Lbar k * (β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) := fun k hk hkt ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp_rw [adamFirstMoment_one]; simp
    | succ k hk1 ih =>
      have hk_lt : k < t := Nat.lt_of_succ_le hkt
      have hdist : lpNorm ∞ (θ k - θ (k + 1)) ≤ η k * B := by
        have hdiff : θ k - θ (k + 1) = η k • adamDir β₁ β₂ 0 g k := by
          rw [hupd k hk1 hk_lt]; abel
        rw [hdiff, lpNorm_smul le_top, abs_of_nonneg (hη_nn k hk1 hk_lt)]
        exact mul_le_mul_of_nonneg_left (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ g hk1)
          (hη_nn k hk1 hk_lt)
      have hLbar_nn : 0 ≤ Lbar (k + 1) := add_nonneg hL₀ (mul_nonneg hL₁ (lpNorm_nonneg le_rfl _))
      have hlip_k : lpNorm 1 (g k - g (k + 1)) ≤ Lbar (k + 1) * Real.exp 1 * (η k * B) :=
        (gnus_grad_lip hf hgnus ((mul_le_mul_of_nonneg_left hdist hL₁).trans
          (hη_small k hk1 hk_lt))).trans (mul_le_mul_of_nonneg_left hdist
          (mul_nonneg hLbar_nn (Real.exp_nonneg 1)))
      have hLbar_k : Lbar k ≤ Lbar (k + 1) * Real.exp (L₁ * (η k * B)) :=
        (gnus_hessian_rhs_le_exp hf hgnus (θ (k + 1)) (θ k)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hL₁)) hLbar_nn)
      have hβ₁_Lbar : β₁ * Lbar k ≤ Real.sqrt β₁ * Lbar (k + 1) := by
        have hsq : Real.sqrt β₁ * Real.sqrt β₁ = β₁ := Real.mul_self_sqrt hβ₁
        calc β₁ * Lbar k ≤ β₁ * (Lbar (k + 1) * Real.exp (L₁ * (η k * B))) :=
              mul_le_mul_of_nonneg_left hLbar_k hβ₁
          _ = Real.sqrt β₁ * (Real.exp (L₁ * (η k * B)) * Real.sqrt β₁) * Lbar (k + 1) := by
              conv_lhs => rw [← hsq]
              ring
          _ ≤ Real.sqrt β₁ * 1 * Lbar (k + 1) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hη_exp k hk1 hk_lt) (Real.sqrt_nonneg β₁)) hLbar_nn
          _ = Real.sqrt β₁ * Lbar (k + 1) := by ring
      have htri : ∑ i : ι, |adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i| ≤
          β₁ * (∑ i : ι, |adamFirstMoment β₁ g k i - (g k).ofLp i|) +
            β₁ * lpNorm 1 (g k - g (k + 1)) := by
        rw [lpNorm_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrew : adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i =
            β₁ * ((adamFirstMoment β₁ g k i - (g k).ofLp i) +
              ((g k).ofLp i - (g (k + 1)).ofLp i)) := by rw [adamFirstMoment_succ]; ring
        rw [hrew, abs_mul, abs_of_nonneg hβ₁,
          show (g k - g (k + 1)).ofLp i = (g k).ofLp i - (g (k + 1)).ofLp i from rfl, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hβ₁
      have hsum_nn : 0 ≤ β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s :=
        mul_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_nn)
          (Finset.sum_nonneg fun s hs ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₁) _)
            (hη_nn s (Finset.mem_Icc.mp hs).1 (by have := (Finset.mem_Icc.mp hs).2; omega)))
      have hsum_step :
          Real.sqrt β₁ * (∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) + η k =
            ∑ s ∈ Finset.Icc 1 k, (Real.sqrt β₁) ^ (k - s) * η s := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, Finset.sum_Icc_succ_top (show 1 ≤ (k - 1) + 1 by omega)]
        rw [← hk_eq, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [show k - s = (k - 1 - s) + 1 by have := (Finset.mem_Icc.mp hs).2; omega, pow_succ']
        ring
      calc ∑ i : ι, |adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i|
          ≤ β₁ * (Lbar k * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s)) +
            β₁ * (Lbar (k + 1) * Real.exp 1 * (η k * B)) :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left (ih hk_lt.le) hβ₁)
              (mul_le_mul_of_nonneg_left hlip_k hβ₁))
        _ = (β₁ * Lbar k) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) +
            Lbar (k + 1) * (β₁ * Real.exp 1 * B * η k) := by ring
        _ ≤ (Real.sqrt β₁ * Lbar (k + 1)) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) +
            Lbar (k + 1) * (β₁ * Real.exp 1 * B * η k) :=
            add_le_add (mul_le_mul_of_nonneg_right hβ₁_Lbar hsum_nn) le_rfl
        _ = Lbar (k + 1) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k + 1 - 1), (Real.sqrt β₁) ^ (k + 1 - 1 - s) * η s) := by
            rw [Nat.add_sub_cancel, ← hsum_step]; ring
  calc ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
        Real.sqrt (adamSecondMoment β₂ g t i)
      ≤ (∑ i : ι, |adamFirstMoment β₁ g t i - (g t).ofLp i|) / Real.sqrt (1 - β₂) := hstep1
    _ ≤ (Lbar t * (β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s)) /
          Real.sqrt (1 - β₂) := div_le_div_of_nonneg_right (hrec t ht le_rfl) hsq_pos.le
    _ = ((β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s) /
          Real.sqrt (1 - β₂)) * (L₀ + L₁ * lpNorm 1 (g t)) := by dsimp [Lbar]; ring

end AdamGNUSBounds

/-! ### 4. Adam Convergence Theorem under `(L₀, L₁)` NUS (`thm:adam-coordinate-gnus`) -/

section AdamConvergenceGNUS

variable {ι : Type*} [Fintype ι]

private lemma sqrt_sum_le_sum_sqrt {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    Real.sqrt (∑ x ∈ s, a x) ≤ ∑ x ∈ s, Real.sqrt (a x) := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_sq,
      Real.sq_sqrt (ha x (Finset.mem_cons_self x s))]
    have h2 : ∑ y ∈ s, a y ≤ (∑ y ∈ s, Real.sqrt (a y)) ^ 2 :=
      ih (fun y hy ↦ ha y (Finset.mem_cons_of_mem hy))
    have h3 : 0 ≤ 2 * Real.sqrt (a x) * ∑ y ∈ s, Real.sqrt (a y) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    linarith

private lemma rms_precond_bound_gnus {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) :
    (lpNorm 1 (g t)) ^ 2 /
        (Real.sqrt (1 - β₂) *
          ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (g (t - j))) ≤
      ∑ i : ι, ((g t).ofLp i) ^ 2 / Real.sqrt (adamSecondMoment β₂ g t i) := by
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hsq_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1mβ₂
  let u : ℝ := Real.sqrt (1 - β₂) *
    ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (g (t - j))
  have hsum_v : ∑ i : ι, Real.sqrt (adamSecondMoment β₂ g t i) ≤ u := by
    have hcoord : ∀ i : ι, Real.sqrt (adamSecondMoment β₂ g t i) ≤
        Real.sqrt (1 - β₂) * ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * |(g (t - j)).ofLp i| := by
      intro i
      have hv_eq := rmsSecondMoment_eq_sum β₂ g t i
      have hrew : ∑ s ∈ Finset.Icc 1 t, β₂ ^ (t - s) * ((g s).ofLp i) ^ 2 =
          ∑ s ∈ Finset.Icc 1 t, β₂ ^ (t - s) * ((g (t - (t - s))).ofLp i) ^ 2 :=
        Finset.sum_congr rfl fun s hs ↦ by rw [Nat.sub_sub_self (Finset.mem_Icc.mp hs).2]
      change Real.sqrt (rmsSecondMoment β₂ g t i) ≤ _
      rw [hv_eq, Real.sqrt_mul h1mβ₂.le, hrew,
        sum_Icc_rev (fun j ↦ β₂ ^ j * ((g (t - j)).ofLp i) ^ 2) t]
      refine mul_le_mul_of_nonneg_left ((sqrt_sum_le_sum_sqrt _ _ (fun j _ ↦ mul_nonneg
        (pow_nonneg hβ₂0 _) (sq_nonneg _))).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)))
        hsq_pos.le
      have hsqpow : ∀ k : ℕ, Real.sqrt (β₂ ^ k) = (Real.sqrt β₂) ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hβ₂0 _), ih, pow_succ]
      rw [Real.sqrt_mul (pow_nonneg hβ₂0 _), Real.sqrt_sq_eq_abs, hsqpow j]
    calc ∑ i : ι, Real.sqrt (adamSecondMoment β₂ g t i)
        ≤ ∑ i : ι, Real.sqrt (1 - β₂) *
            ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * |(g (t - j)).ofLp i| :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = u := by
          rw [← Finset.mul_sum, Finset.sum_comm]; dsimp [u]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, lpNorm_one]
  have hcs := sq_sum_le_sum_sq_div_mul_sum (Finset.univ : Finset ι) (fun i ↦ |(g t).ofLp i|)
    (fun i ↦ Real.sqrt (adamSecondMoment β₂ g t i)) (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun i _ h0 ↦ by
      have hge := adamSecondMoment_ge_last hβ₂0 hβ₂1 g ht i
      have hv0 := (Real.sqrt_eq_zero (adamSecondMoment_nonneg hβ₂0 hβ₂1 g t i)).mp h0
      rw [hv0] at hge
      rw [sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hge h1mβ₂) (sq_nonneg _)),
        abs_zero])
  simp_rw [sq_abs, ← lpNorm_one] at hcs
  have hu_nn : 0 ≤ u := mul_nonneg hsq_pos.le (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _) (lpNorm_nonneg le_rfl _))
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have hle : Real.sqrt (1 - β₂) * lpNorm 1 (g t) ≤ u := mul_le_mul_of_nonneg_left (by
      simpa using Finset.single_le_sum
        (f := fun j ↦ (Real.sqrt β₂) ^ j * lpNorm 1 (g (t - j)))
        (fun _ _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _) (lpNorm_nonneg le_rfl _))
        (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht))) hsq_pos.le
    rw [← hu0] at hle
    have hg0 := le_antisymm (nonpos_of_mul_nonpos_right hle hsq_pos) (lpNorm_nonneg le_rfl _)
    rw [hg0, zero_pow two_ne_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  · exact (div_le_iff₀ hu_pos).mpr (hcs.trans (mul_le_mul_of_nonneg_left hsum_v
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))))

private lemma adam_step_combined_gnus {L₀ L₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 ≤ η)
    (hη_small : L₁ * (η * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hη_exp : Real.exp (L₁ * (η * (1 / Real.sqrt (1 - β₂)))) * Real.sqrt β₁ ≤ 1)
    (htraj : IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ) {t : ℕ} (ht : 1 ≤ t) :
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
    let u : ℝ := Real.sqrt (1 - β₂) *
      ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))
    f (θ (t + 1)) ≤ f (θ t) - η * ((lpNorm 1 (gradient f (θ t))) ^ 2 / u) +
      (L₀ + L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * (B ^ 2 + C₁) := by
  intro B C₁ u
  let g : ℕ → EuclideanSpace ℝ ι := fun k ↦ gradient f (θ k)
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hstep := isAdamTrajectory_iff.mp htraj
  have hdesc := (adam_descent_gnus hf hgnus hβ₁ hβ₁₂ hβ₂ ht hη hη_small (hstep t ht)).2
  have hinner_split :
      -⟪g t, adamDir β₁ β₂ 0 g t⟫ ≤
        (∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
          Real.sqrt (adamSecondMoment β₂ g t i)) -
        ∑ i : ι, ((g t).ofLp i) ^ 2 / Real.sqrt (adamSecondMoment β₂ g t i) := by
    have hinner : ⟪g t, adamDir β₁ β₂ 0 g t⟫ =
        ∑ i : ι, ((g t).ofLp i * (adamFirstMoment β₁ g t i - (g t).ofLp i) /
          Real.sqrt (adamSecondMoment β₂ g t i) +
          ((g t).ofLp i) ^ 2 / Real.sqrt (adamSecondMoment β₂ g t i)) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, adamDir_ofLp, add_zero]; ring
    rw [hinner, Finset.sum_add_distrib, neg_add, sub_eq_add_neg, add_le_add_iff_right,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans_eq (abs_mul _ _)) (Real.sqrt_nonneg _)
  have hmom := adam_mom_bound_gnus hf hgnus hβ₁ hβ₁₂ hβ₂ ht
    (fun s hs _ ↦ hstep s hs) (fun _ _ _ ↦ hη) (fun _ _ _ ↦ hη_small) (fun _ _ _ ↦ hη_exp)
  have hgeom_mom : ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η ≤
      η / (1 - Real.sqrt β₁) := by
    rw [← Finset.sum_mul, sum_Icc_rev (fun j ↦ (Real.sqrt β₁) ^ j) (t - 1), div_eq_mul_inv,
      ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (geom_sum_range_le_inv (Real.sqrt_nonneg β₁) hsq1_lt (t - 1)) hη
  have hLbar_nn : 0 ≤ L₀ + L₁ * lpNorm 1 (g t) := add_nonneg (isGNUS_iff.mp hgnus).2.1
    (mul_nonneg (isGNUS_iff.mp hgnus).2.2.1 (lpNorm_nonneg le_rfl _))
  have hterm1 : ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
      Real.sqrt (adamSecondMoment β₂ g t i) ≤ η * C₁ * (L₀ + L₁ * lpNorm 1 (g t)) := by
    refine hmom.trans (mul_le_mul_of_nonneg_right ?_ hLbar_nn)
    have hcoeff_nn : 0 ≤ β₁ * Real.exp 1 * B :=
      mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) (div_nonneg zero_le_one hsq2_pos.le)
    calc (β₁ * Real.exp 1 * B *
            ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η) /
            Real.sqrt (1 - β₂)
        ≤ (β₁ * Real.exp 1 * B * (η / (1 - Real.sqrt β₁))) / Real.sqrt (1 - β₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_mom hcoeff_nn) hsq2_pos.le
      _ = η * C₁ := by dsimp [C₁]; field_simp [hsq2_pos.ne', sub_ne_zero.mpr hsq1_lt.ne']
  have hcomb := mul_le_mul_of_nonneg_left
    (hinner_split.trans (sub_le_sub hterm1 (rms_precond_bound_gnus (hβ₁.trans hβ₁₂) hβ₂ g ht))) hη
  linarith [hdesc, hcomb]

private lemma exists_uniform_exp_slack {β₁ β₂ : ℝ} (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    ∃ a > 0, Real.sqrt β₂ * Real.exp a < 1 ∧ Real.sqrt β₁ * Real.exp a ≤ 1 := by
  let b : ℝ := max (Real.sqrt β₂) (1 / 2)
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb_lt1 : b < 1 :=
    max_lt (by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hβ₂) (by norm_num)
  let a : ℝ := Real.log (1 / Real.sqrt b)
  have hsqb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsqb_lt1 : Real.sqrt b < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hb_lt1
  have h2_lt : Real.sqrt β₂ * Real.exp a < 1 := by
    rw [Real.exp_log (div_pos zero_lt_one hsqb_pos)]
    calc Real.sqrt β₂ * (1 / Real.sqrt b) ≤ b * (1 / Real.sqrt b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hsqb_pos.le)
      _ = Real.sqrt b := by
          rw [mul_one_div, div_eq_iff hsqb_pos.ne', Real.mul_self_sqrt hb_pos.le]
      _ < 1 := hsqb_lt1
  exact ⟨a, Real.log_pos ((one_lt_div hsqb_pos).mpr hsqb_lt1), h2_lt,
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hβ₁₂) (Real.exp_nonneg a)).trans h2_lt.le⟩

/-- Case 1 of Theorem `\label{thm:adam-coordinate-gnus}` (`L₀ / L₁ ≤ ε`): a constant `O(1)`
step-size `η > 0` independent of `ε` guarantees `‖∇ f(θ_T)‖_1 ≤ ε` within `T = O(f(θ₁) / ε)`
iterations. -/
theorem adam_convergence_gnus_case1 {L₀ L₁ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f) (hL₁ : 0 < L₁)
    (hopt : optVal f = 0) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    ∃ η > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → L₀ / L₁ ≤ ε →
      ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
        ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * f (θ 1) / ε + 1 ∧ lpNorm 1 (gradient f (θ T)) ≤ ε := by
  have hL₀ := (isGNUS_iff.mp hgnus).2.1
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  let B : ℝ := 1 / Real.sqrt (1 - β₂); have hB_pos : 0 < B := div_pos zero_lt_one hsq2_pos
  let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  have hBC₁_pos : 0 < B ^ 2 + C₁ := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2)
    (div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
      (mul_nonneg hsq2_pos.le (sub_nonneg.mpr hsq1_lt.le)))
  obtain ⟨a, _, hβ₂a, hβ₁a⟩ := exists_uniform_exp_slack hβ₁₂ hβ₂
  let C₂ : ℝ := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
  have hC₂_pos : 0 < C₂ := div_pos (sub_pos.mpr hβ₂a) hsq2_pos
  let η : ℝ := min (min (1 / (B * L₁)) (a / (B * L₁))) (C₂ / (8 * L₁ * (B ^ 2 + C₁)))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη_small : L₁ * (η * B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) hB_pos.le) hL₁.le).trans_eq
      (by field_simp [hB_pos.ne', hL₁.ne'])
  have hη_a : L₁ * (η * B) ≤ a :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) hB_pos.le) hL₁.le).trans_eq
      (by field_simp [hB_pos.ne', hL₁.ne'])
  have hη_exp : Real.exp (L₁ * (η * B)) * Real.sqrt β₁ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hη_a) (Real.sqrt_nonneg β₁)).trans
      (by linarith [mul_comm (Real.exp a) (Real.sqrt β₁)])
  have hη_quad : 2 * L₁ * η ^ 2 * (B ^ 2 + C₁) ≤ η * C₂ / 4 := by
    have h1 : η * (8 * L₁ * (B ^ 2 + C₁)) ≤ C₂ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc 2 * L₁ * η ^ 2 * (B ^ 2 + C₁) = (η / 4) * (η * (8 * L₁ * (B ^ 2 + C₁))) := by ring
      _ ≤ (η / 4) * C₂ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * C₂ / 4 := by ring
  refine ⟨η, hη_pos, 4 / (η * C₂), by positivity, fun {ε} hε hε_ge {θ} htraj ↦ ?_⟩
  let N : ℕ := Nat.floor (4 * f (θ 1) / (η * C₂ * ε)) + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : 4 * f (θ 1) / (η * C₂ * ε) < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ (4 / (η * C₂)) * f (θ 1) / ε + 1 := by
    have hfl : (Nat.floor (4 * f (θ 1) / (η * C₂ * ε)) : ℝ) ≤ 4 * f (θ 1) / (η * C₂ * ε) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (hf.nonneg (θ 1))) (by positivity))
    have hrew : 4 * f (θ 1) / (η * C₂ * ε) = (4 / (η * C₂)) * f (θ 1) / ε := by
      field_simp [hη_pos.ne', hC₂_pos.ne', hε.ne']
    dsimp [N]; push_cast; exact add_le_add (hfl.trans_eq hrew) le_rfl
  have hex : ∃ T ∈ Finset.Icc 1 N, lpNorm 1 (gradient f (θ T)) ≤ ε := by
    by_contra! hall
    have hstep_dec : ∀ t ∈ Finset.Icc 1 N, η * C₂ / 4 * ε < f (θ t) - f (θ (t + 1)) := by
      intro t ht_mem
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht_mem).1
      have hgt : ε < lpNorm 1 (gradient f (θ t)) := hall t ht_mem
      have hcomb := adam_step_combined_gnus hf hgnus hβ₁ hβ₁₂ hβ₂ hη_pos.le hη_small hη_exp
        htraj ht1
      have hstep_dist : ∀ s : ℕ, 1 ≤ s → s < t → lpNorm ∞ (θ s - θ (s + 1)) ≤ a / L₁ := by
        intro s hs1 _
        have hdiff : θ s - θ (s + 1) = η • adamDir β₁ β₂ 0 (fun k ↦ gradient f (θ k)) s := by
          rw [isAdamTrajectory_iff.mp htraj s hs1]; abel
        rw [hdiff, lpNorm_smul le_top, abs_of_nonneg hη_pos.le]
        exact (mul_le_mul_of_nonneg_left
          (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ (fun k ↦ gradient f (θ k)) hs1) hη_pos.le).trans
          ((le_div_iff₀ hL₁).mpr (by linarith))
      have hratio := gnus_rms_ratio_bound hf hgnus hL₁ ⟨hβ₁.trans hβ₁₂, hβ₂⟩ hβ₂a ht1 hstep_dist
      have hgn_pos : 0 < lpNorm 1 (gradient f (θ t)) := hε.trans hgt
      have hshift_pos : 0 < lpNorm 1 (gradient f (θ t)) + L₀ / L₁ := by
        linarith [div_nonneg hL₀ hL₁.le]
      have hhalf : (1 / 2 : ℝ) ≤
          lpNorm 1 (gradient f (θ t)) / (lpNorm 1 (gradient f (θ t)) + L₀ / L₁) := by
        rw [div_le_div_iff₀ zero_lt_two hshift_pos]; linarith [hε_ge.trans hgt.le]
      have hterm2_ge : C₂ / 2 * lpNorm 1 (gradient f (θ t)) ≤
          (lpNorm 1 (gradient f (θ t))) ^ 2 / (Real.sqrt (1 - β₂) *
            ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))) := by
        calc C₂ / 2 * lpNorm 1 (gradient f (θ t))
            = lpNorm 1 (gradient f (θ t)) * ((1 / 2 : ℝ) * C₂) := by ring
          _ ≤ lpNorm 1 (gradient f (θ t)) *
                ((lpNorm 1 (gradient f (θ t)) / (lpNorm 1 (gradient f (θ t)) + L₀ / L₁)) * C₂) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hC₂_pos.le) hgn_pos.le
          _ ≤ lpNorm 1 (gradient f (θ t)) * (lpNorm 1 (gradient f (θ t)) / (Real.sqrt (1 - β₂) *
                ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j))))) :=
              mul_le_mul_of_nonneg_left hratio hgn_pos.le
          _ = _ := by ring
      have hL₀_le : L₀ ≤ lpNorm 1 (gradient f (θ t)) * L₁ :=
        (div_le_iff₀ hL₁).mp (hε_ge.trans hgt.le)
      have hquad_le : (L₀ + L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * (B ^ 2 + C₁) ≤
          (η * C₂ / 4) * lpNorm 1 (gradient f (θ t)) :=
        calc (L₀ + L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * (B ^ 2 + C₁)
            ≤ (2 * L₁ * lpNorm 1 (gradient f (θ t))) * η ^ 2 * (B ^ 2 + C₁) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg η)) hBC₁_pos.le
          _ = (2 * L₁ * η ^ 2 * (B ^ 2 + C₁)) * lpNorm 1 (gradient f (θ t)) := by ring
          _ ≤ (η * C₂ / 4) * lpNorm 1 (gradient f (θ t)) :=
              mul_le_mul_of_nonneg_right hη_quad hgn_pos.le
      have h1 := mul_le_mul_of_nonneg_left hterm2_ge hη_pos.le
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hgt (by positivity))
        (by linarith only [hcomb, h1, hquad_le])
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hN_ge1) hstep_dec
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
      sum_Icc_telescope (fun t ↦ f (θ t)) hN_ge1] at hlt
    have hfN_nn : 0 ≤ f (θ (N + 1)) := hopt ▸ hf.optVal_le (θ (N + 1))
    have hN_lt_bound : (N : ℝ) < 4 * f (θ 1) / (η * C₂ * ε) := by
      rw [lt_div_iff₀ (by positivity)]; linarith only [hlt, hfN_nn]
    linarith only [hN_gt, hN_lt_bound]
  obtain ⟨T, hT_mem, hT_grad⟩ := hex
  exact ⟨T, (Finset.mem_Icc.mp hT_mem).1,
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hT_mem).2).trans hN_le, hT_grad⟩

private lemma sum_rms_denom_le {β₂ : ℝ} (hβ₂1 : β₂ < 1)
    (a : ℕ → ℝ) (ha : ∀ s : ℕ, 0 ≤ a s) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        (Real.sqrt (1 - β₂) * ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * a (t - j)) ≤
      (Real.sqrt (1 - β₂) / (1 - Real.sqrt β₂)) * ∑ s ∈ Finset.Icc 1 T, a s := by
  have hsqβ_lt : Real.sqrt β₂ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hβ₂1
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hrew : ∀ t ∈ Finset.Icc 1 T,
      ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * a (t - j) =
        ∑ s ∈ Finset.Icc 1 T, if s ≤ t then (Real.sqrt β₂) ^ (t - s) * a s else 0 := fun t ht ↦ by
    have htT := (Finset.mem_Icc.mp ht).2
    rw [← Finset.sum_filter, show (Finset.Icc 1 T).filter (fun s ↦ s ≤ t) = Finset.Icc 1 t from by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      ← sum_Icc_rev (fun j ↦ (Real.sqrt β₂) ^ j * a (t - j)) t]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [Nat.sub_sub_self (Finset.mem_Icc.mp hs).2]
  calc ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * a (t - j)
      = ∑ s ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc 1 T,
          if s ≤ t then (Real.sqrt β₂) ^ (t - s) * a s else 0 := by
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    _ ≤ ∑ s ∈ Finset.Icc 1 T, (1 - Real.sqrt β₂)⁻¹ * a s := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs1 := (Finset.mem_Icc.mp hs).1; have hsT := (Finset.mem_Icc.mp hs).2
        rw [← Finset.sum_filter, show (Finset.Icc 1 T).filter (fun t ↦ s ≤ t) = Finset.Icc s T
          from by ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, ← Finset.sum_mul]
        have hbij : ∑ t ∈ Finset.Icc s T, (Real.sqrt β₂) ^ (t - s) =
            ∑ j ∈ Finset.range (T - s + 1), (Real.sqrt β₂) ^ j := by
          refine Finset.sum_bij (fun t _ ↦ t - s) ?_ ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_range]; have := Finset.mem_Icc.mp ht; omega
          · intro t₁ h₁ t₂ h₂ h
            have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
          · intro j hj; refine ⟨s + j, ?_, by omega⟩
            rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
          · intro _ _; rfl
        rw [hbij]; exact mul_le_mul_of_nonneg_right
          ((geom_sum_range_le_inv (Real.sqrt_nonneg β₂) hsqβ_lt _).trans_eq (one_div _)) (ha s)
    _ = (1 - Real.sqrt β₂)⁻¹ * ∑ s ∈ Finset.Icc 1 T, a s := (Finset.mul_sum ..).symm

private lemma adam_gnus_case2_algebra {f1 fT G Q U η C₄ L₀ L₁ BC₁ ε Tr : ℝ}
    (hη : 0 < η) (hC₄ : 0 < C₄) (hTr : 0 < Tr) (hfT : 0 ≤ fT) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hU : U ≤ (1 / C₄) * G) (hCS : G ^ 2 ≤ Q * U)
    (htele : fT - f1 ≤ -η * Q + L₀ * η ^ 2 * BC₁ * Tr + L₁ * η ^ 2 * BC₁ * G)
    (hL₁ : L₁ * η ^ 2 * BC₁ ≤ η * (C₄ / 2)) (hL₀ : L₀ * η ^ 2 * BC₁ ≤ η * (C₄ / 4) * ε)
    (hT_gt : 4 * f1 < Tr * (C₄ * η * ε)) : G ≤ Tr * ε := by
  have hQ_ge : C₄ * G ≤ Q := by
    rcases eq_or_lt_of_le hG with rfl | hG_pos
    · simpa using hQ
    · have h1 : G ^ 2 ≤ (Q / C₄) * G := hCS.trans (by
        calc Q * U ≤ Q * ((1 / C₄) * G) := mul_le_mul_of_nonneg_left hU hQ
          _ = (Q / C₄) * G := by ring)
      have hGC : G * C₄ ≤ Q :=
        (le_div_iff₀ hC₄).mp (le_of_mul_le_mul_right (by rw [← sq]; exact h1) hG_pos)
      linarith only [hGC]
  have hQmul : η * C₄ * G ≤ η * Q := by nlinarith
  have hGmul := mul_le_mul_of_nonneg_right hL₁ hG
  have hL₀T := mul_le_mul_of_nonneg_right hL₀ hTr.le
  exact le_of_mul_le_mul_left (by linarith : η * (C₄ / 2) * G ≤ η * (C₄ / 2) * (Tr * ε))
    (by positivity)

/-- Case 2 of Theorem `\label{thm:adam-coordinate-gnus}` (`0 < ε < L₀ / L₁`): using step-size
`η = Θ(ε)` (`Appendix/General-NUS.tex:84`) guarantees `min_{1 ≤ t ≤ T} ‖∇ f(θ_t)‖_1 ≤ ε` within
`T = O(f(θ₁) / ε²)` iterations. -/
theorem adam_convergence_gnus_case2 {L₀ L₁ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f) (hL₁ : 0 < L₁)
    (hopt : optVal f = 0) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    ∃ cη_lo > 0, ∃ cη_hi > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < L₀ / L₁ →
      ∃ η : ℝ, cη_lo * ε ≤ η ∧ η ≤ cη_hi * ε ∧
        ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∃ T : ℕ, ∃ hT : 1 ≤ T, (T : ℝ) ≤ C * f (θ 1) / ε ^ 2 + 1 ∧
            (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
              (fun t ↦ lpNorm 1 (gradient f (θ t))) ≤ ε ∧
            ∃ t ∈ Finset.Icc 1 T, lpNorm 1 (gradient f (θ t)) ≤ ε := by
  rcases eq_or_lt_of_le (isGNUS_iff.mp hgnus).2.1 with hL₀0 | hL₀_pos
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun hε hlt ↦ by rw [← hL₀0, zero_div] at hlt; linarith⟩
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hsqβ₂_lt : Real.sqrt β₂ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hβ₂
  let B : ℝ := 1 / Real.sqrt (1 - β₂); have hB_pos : 0 < B := div_pos zero_lt_one hsq2_pos
  let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  have hBC₁_pos : 0 < B ^ 2 + C₁ := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2)
    (div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
      (mul_nonneg hsq2_pos.le (sub_nonneg.mpr hsq1_lt.le)))
  let C₄ : ℝ := (1 - Real.sqrt β₂) / Real.sqrt (1 - β₂)
  have hC₄_pos : 0 < C₄ := div_pos (sub_pos.mpr hsqβ₂_lt) hsq2_pos
  obtain ⟨a, _, _, hβ₁a⟩ := exists_uniform_exp_slack hβ₁₂ hβ₂
  let η₀ : ℝ := min (1 / (B * L₁)) (a / (B * L₁)); let η₁ : ℝ := C₄ / (2 * L₁ * (B ^ 2 + C₁))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₁_pos : 0 < η₁ := by positivity
  let cη_hi : ℝ := C₄ / (4 * L₀ * (B ^ 2 + C₁)); have hcη_hi_pos : 0 < cη_hi := by positivity
  let cη_lo : ℝ := min (min (η₀ * L₁ / L₀) (η₁ * L₁ / L₀)) cη_hi
  have hcη_lo_pos : 0 < cη_lo := lt_min (lt_min (by positivity) (by positivity)) hcη_hi_pos
  let C : ℝ := 4 / (C₄ * cη_lo)
  refine ⟨cη_lo, hcη_lo_pos, cη_hi, hcη_hi_pos, C, by positivity, fun {ε} hε hε_lt ↦ ?_⟩
  let η : ℝ := min (min η₀ η₁) (cη_hi * ε)
  have hη_pos : 0 < η := lt_min (lt_min hη₀_pos hη₁_pos) (mul_pos hcη_hi_pos hε)
  have hη_lo : cη_lo * ε ≤ η := by
    have hεL : L₁ / L₀ * ε ≤ 1 := by
      have h1 : ε * L₁ < L₀ := (lt_div_iff₀ hL₁).mp hε_lt
      rw [div_mul_eq_mul_div, div_le_one hL₀_pos]; linarith
    refine le_min (le_min ?_ ?_) (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le)
    · calc cη_lo * ε ≤ (η₀ * L₁ / L₀) * ε :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hε.le
        _ = η₀ * (L₁ / L₀ * ε) := by ring
        _ ≤ η₀ := mul_le_of_le_one_right hη₀_pos.le hεL
    · calc cη_lo * ε ≤ (η₁ * L₁ / L₀) * ε :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hε.le
        _ = η₁ * (L₁ / L₀ * ε) := by ring
        _ ≤ η₁ := mul_le_of_le_one_right hη₁_pos.le hεL
  refine ⟨η, hη_lo, min_le_right _ _, fun {θ} htraj ↦ ?_⟩
  have hη_le0 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_small : L₁ * (η * B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη_le0.trans (min_le_left _ _))
      hB_pos.le) hL₁.le).trans_eq (by field_simp [hB_pos.ne', hL₁.ne'])
  have hη_exp : Real.exp (L₁ * (η * B)) * Real.sqrt β₁ ≤ 1 := by
    have ha' : L₁ * (η * B) ≤ a :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη_le0.trans (min_le_right _ _))
        hB_pos.le) hL₁.le).trans_eq (by field_simp [hB_pos.ne', hL₁.ne'])
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha') (Real.sqrt_nonneg β₁)).trans
      (by linarith [mul_comm (Real.exp a) (Real.sqrt β₁)])
  let T : ℕ := Nat.floor (4 * f (θ 1) / (C₄ * η * ε)) + 1
  have hT_ge1 : 1 ≤ T := Nat.le_add_left 1 _
  have hT_gt : 4 * f (θ 1) < (T : ℝ) * (C₄ * η * ε) := by
    refine (div_lt_iff₀ (by positivity)).mp ?_
    dsimp [T]; push_cast; exact Nat.lt_floor_add_one _
  have hT_le : (T : ℝ) ≤ C * f (θ 1) / ε ^ 2 + 1 := by
    have hfl : (Nat.floor (4 * f (θ 1) / (C₄ * η * ε)) : ℝ) ≤ 4 * f (θ 1) / (C₄ * η * ε) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (hf.nonneg (θ 1))) (by positivity))
    have hden : C₄ * (cη_lo * ε) * ε ≤ C₄ * η * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_lo hC₄_pos.le) hε.le
    have hdiv_le : 4 * f (θ 1) / (C₄ * η * ε) ≤ C * f (θ 1) / ε ^ 2 :=
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hf.nonneg (θ 1)))
        (by positivity) hden).trans_eq
        (by dsimp [C]; field_simp [hC₄_pos.ne', hcη_lo_pos.ne', hε.ne'])
    dsimp [T]; push_cast; exact add_le_add (hfl.trans hdiv_le) le_rfl
  let u : ℕ → ℝ := fun t ↦ Real.sqrt (1 - β₂) *
    ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))
  let G : ℝ := ∑ t ∈ Finset.Icc 1 T, lpNorm 1 (gradient f (θ t))
  let Q : ℝ := ∑ t ∈ Finset.Icc 1 T, (lpNorm 1 (gradient f (θ t))) ^ 2 / u t
  let U : ℝ := ∑ t ∈ Finset.Icc 1 T, u t
  have hU_le : U ≤ (1 / C₄) * G := by
    have h1 := sum_rms_denom_le hβ₂ (fun s ↦ lpNorm 1 (gradient f (θ s)))
      (fun _ ↦ lpNorm_nonneg le_rfl _) T
    rwa [show Real.sqrt (1 - β₂) / (1 - Real.sqrt β₂) = 1 / C₄ from
      by dsimp [C₄]; rw [one_div_div]] at h1
  have hCS : G ^ 2 ≤ Q * U := by
    have h := sq_sum_le_sum_sq_div_mul_sum (Finset.Icc 1 T)
      (fun t ↦ lpNorm 1 (gradient f (θ t))) u
      (fun _ _ ↦ mul_nonneg hsq2_pos.le (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _) (lpNorm_nonneg le_rfl _)))
      (fun t ht hu0 ↦ by
        have ht1 := (Finset.mem_Icc.mp ht).1
        have hle := mul_le_mul_of_nonneg_left (by
          simpa using Finset.single_le_sum
            (f := fun j ↦ (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j))))
            (fun _ _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _) (lpNorm_nonneg le_rfl _))
            (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1))) hsq2_pos.le
        change Real.sqrt (1 - β₂) * lpNorm 1 (gradient f (θ t)) ≤ u t at hle
        rw [hu0] at hle
        exact le_antisymm (nonpos_of_mul_nonpos_right hle hsq2_pos) (lpNorm_nonneg le_rfl _))
    exact h
  have htele_sum : f (θ (T + 1)) - f (θ 1) ≤
      -η * Q + L₀ * η ^ 2 * (B ^ 2 + C₁) * (T : ℝ) + L₁ * η ^ 2 * (B ^ 2 + C₁) * G := by
    have hrew : f (θ (T + 1)) - f (θ 1) =
        ∑ t ∈ Finset.Icc 1 T, (f (θ (t + 1)) - f (θ t)) := by
      rw [show f (θ (T + 1)) - f (θ 1) = -(f (θ 1) - f (θ (T + 1))) by ring,
        ← sum_Icc_telescope (fun t ↦ f (θ t)) hT_ge1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_step : ∑ t ∈ Finset.Icc 1 T, (f (θ (t + 1)) - f (θ t)) ≤
        ∑ t ∈ Finset.Icc 1 T, (-η * ((lpNorm 1 (gradient f (θ t))) ^ 2 / u t) +
          L₀ * η ^ 2 * (B ^ 2 + C₁) +
          L₁ * η ^ 2 * (B ^ 2 + C₁) * lpNorm 1 (gradient f (θ t))) :=
      Finset.sum_le_sum fun t ht ↦ by
        have := adam_step_combined_gnus hf hgnus hβ₁ hβ₁₂ hβ₂ hη_pos.le hη_small hη_exp
          htraj (Finset.mem_Icc.mp ht).1
        linarith only [this]
    have hrhs : ∑ t ∈ Finset.Icc 1 T, (-η * ((lpNorm 1 (gradient f (θ t))) ^ 2 / u t) +
          L₀ * η ^ 2 * (B ^ 2 + C₁) +
          L₁ * η ^ 2 * (B ^ 2 + C₁) * lpNorm 1 (gradient f (θ t))) =
        -η * Q + L₀ * η ^ 2 * (B ^ 2 + C₁) * (T : ℝ) + L₁ * η ^ 2 * (B ^ 2 + C₁) * G := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        show T + 1 - 1 = T by omega, nsmul_eq_mul]
      dsimp [Q, G]; ring
    exact hrew.trans_le (hsum_step.trans_eq hrhs)
  have hL₁_abs : L₁ * η ^ 2 * (B ^ 2 + C₁) ≤ η * (C₄ / 2) := by
    have h1 : η * (2 * L₁ * (B ^ 2 + C₁)) ≤ C₄ := (le_div_iff₀ (by positivity)).mp hη_le1
    calc L₁ * η ^ 2 * (B ^ 2 + C₁) = (η / 2) * (η * (2 * L₁ * (B ^ 2 + C₁))) := by ring
      _ ≤ (η / 2) * C₄ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * (C₄ / 2) := by ring
  have hL₀_abs : L₀ * η ^ 2 * (B ^ 2 + C₁) ≤ η * (C₄ / 4) * ε := by
    have h2 : η * (4 * L₀ * (B ^ 2 + C₁)) ≤ cη_hi * ε * (4 * L₀ * (B ^ 2 + C₁)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : cη_hi * ε * (4 * L₀ * (B ^ 2 + C₁)) = C₄ * ε := by
      dsimp [cη_hi]; field_simp [hL₀_pos.ne', hBC₁_pos.ne']
    calc L₀ * η ^ 2 * (B ^ 2 + C₁) = (η / 4) * (η * (4 * L₀ * (B ^ 2 + C₁))) := by ring
      _ ≤ (η / 4) * (C₄ * ε) := mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
      _ = η * (C₄ / 4) * ε := by ring
  have hG_bound := adam_gnus_case2_algebra hη_pos hC₄_pos (Nat.cast_pos.mpr hT_ge1)
    (hopt ▸ hf.optVal_le (θ (T + 1))) (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg le_rfl _)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg hsq2_pos.le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _)
        (lpNorm_nonneg le_rfl _))))
    hU_le hCS htele_sum hL₁_abs hL₀_abs hT_gt
  have hex : ∃ t ∈ Finset.Icc 1 T, lpNorm 1 (gradient f (θ t)) ≤ ε := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hT_ge1) hall
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hlt
    exact absurd hG_bound (not_le_of_gt hlt)
  obtain ⟨t, ht_mem, ht_le⟩ := hex
  exact ⟨T, hT_ge1, hT_le,
    (Finset.inf'_le (fun s ↦ lpNorm 1 (gradient f (θ s))) ht_mem).trans ht_le, t, ht_mem, ht_le⟩

/-- Convergence of coordinate-wise Adam under `(L₀, L₁)` non-uniform smoothness
(`\label{thm:adam-coordinate-gnus}`, `Sections/RMS-Adam.tex:155-163`,
`Appendix/General-NUS.tex:11-89`). -/
theorem adam_convergence_gnus {L₀ L₁ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hgnus : IsGNUS ∞ 1 L₀ L₁ f) (hL₁ : 0 < L₁)
    (hopt : optVal f = 0) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    (∃ η > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → L₀ / L₁ ≤ ε →
      ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
        ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * f (θ 1) / ε + 1 ∧ lpNorm 1 (gradient f (θ T)) ≤ ε) ∧
    (∃ cη_lo > 0, ∃ cη_hi > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < L₀ / L₁ →
      ∃ η : ℝ, cη_lo * ε ≤ η ∧ η ≤ cη_hi * ε ∧
        ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∃ T : ℕ, ∃ hT : 1 ≤ T, (T : ℝ) ≤ C * f (θ 1) / ε ^ 2 + 1 ∧
            (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
              (fun t ↦ lpNorm 1 (gradient f (θ t))) ≤ ε ∧
            ∃ t ∈ Finset.Icc 1 T, lpNorm 1 (gradient f (θ t)) ≤ ε) :=
  ⟨adam_convergence_gnus_case1 hf hgnus hL₁ hopt hβ₁ hβ₁₂ hβ₂,
   adam_convergence_gnus_case2 hf hgnus hL₁ hopt hβ₁ hβ₁₂ hβ₂⟩

/-- Norm-equivalence reduction from general `(p, q)` `(L₀, L₁)`-GNUS to `(∞, 1)`-GNUS. -/
theorem isGNUS_top_one_of_isGNUS {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hgnus : IsGNUS p q L₀ L₁ f) :
    let D : ℝ := ((max (Fintype.card ι) 1 : ℕ) : ℝ) ^ 2
    IsGNUS ∞ 1 (D * L₀) (D * L₁) f := by
  intro D
  obtain ⟨hpq, hL₀, hL₁, hhess⟩ := isGNUS_iff.mp hgnus
  have hp1 := ENNReal.HolderConjugate.one_le p q; have hq1 := ENNReal.HolderConjugate.one_le q p
  have hD_nn : 0 ≤ D := sq_nonneg _
  have hd_le : (Fintype.card ι : ℝ) ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  have hconj : (∞ : ℝ≥0∞).HolderConjugate 1 := inferInstance
  refine isGNUS_iff.mpr ⟨hconj, mul_nonneg hD_nn hL₀, mul_nonneg hD_nn hL₁, fun θ ↦ ?_⟩
  rw [hessianOpNorm_def, clmLpOpNorm_le_iff le_top le_rfl]; intro u hu
  have hu_p : lpNorm p u ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) :=
    (lpNorm_le_lpNorm_one hp1 u).trans <| by
      rw [lpNorm_one]
      calc ∑ i : ι, |u.ofLp i| ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (abs_coord_le_lpNorm le_top u i).trans hu
        _ = (Fintype.card ι : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) := hd_le
  have h1_le_q : ∀ v : EuclideanSpace ℝ ι,
      lpNorm 1 v ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) * lpNorm q v := fun v ↦ by
    rw [lpNorm_one]
    calc ∑ i : ι, |v.ofLp i| ≤ ∑ _i : ι, lpNorm q v :=
          Finset.sum_le_sum fun i _ ↦ abs_coord_le_lpNorm hq1 v i
      _ = (Fintype.card ι : ℝ) * lpNorm q v := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) * lpNorm q v :=
          mul_le_mul_of_nonneg_right hd_le (lpNorm_nonneg hq1 v)
  have hmax_nn : (0 : ℝ) ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc lpNorm 1 (hessianCLM f θ u)
      ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) * lpNorm q (hessianCLM f θ u) := h1_le_q _
    _ ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) * (hessianOpNorm p q f θ * lpNorm p u) :=
        mul_le_mul_of_nonneg_left
          (by rw [hessianOpNorm_def]; exact lpNorm_apply_le_clmLpOpNorm hp1 hq1 _ u) hmax_nn
    _ ≤ D * hessianOpNorm p q f θ := by
        calc _ ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) *
              (hessianOpNorm p q f θ * ((max (Fintype.card ι) 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hu_p (hessianOpNorm_nonneg hp1 hq1 f θ)) hmax_nn
          _ = D * hessianOpNorm p q f θ := by dsimp [D]; ring
    _ ≤ D * (L₀ + L₁ * lpNorm q (gradient f θ)) := mul_le_mul_of_nonneg_left (hhess θ) hD_nn
    _ ≤ D * L₀ + D * L₁ * lpNorm 1 (gradient f θ) :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (lpNorm_le_lpNorm_one hq1 _) hL₁)) hD_nn).trans_eq
          (by ring)

/-- General-`(p, q)` corollary of `adam_convergence_gnus`. -/
theorem adam_convergence_gnus_general_norm {p q : ℝ≥0∞} {L₀ L₁ β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hgnus : IsGNUS p q L₀ L₁ f) (hL₁ : 0 < L₁)
    (hopt : optVal f = 0) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    (∃ η > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → L₀ / L₁ ≤ ε →
      ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
        ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * f (θ 1) / ε + 1 ∧
          lpNorm q (gradient f (θ T)) ≤ ε ∧ lpNorm 1 (gradient f (θ T)) ≤ ε) ∧
    (∃ cη_lo > 0, ∃ cη_hi > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε < L₀ / L₁ →
      ∃ η : ℝ, cη_lo * ε ≤ η ∧ η ≤ cη_hi * ε ∧
        ∀ {θ : ℕ → EuclideanSpace ℝ ι}, IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∃ T : ℕ, ∃ hT : 1 ≤ T, (T : ℝ) ≤ C * f (θ 1) / ε ^ 2 + 1 ∧
            (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
              (fun t ↦ lpNorm q (gradient f (θ t))) ≤ ε ∧
            ∃ t ∈ Finset.Icc 1 T,
              lpNorm q (gradient f (θ t)) ≤ ε ∧ lpNorm 1 (gradient f (θ t)) ≤ ε) := by
  have hpq := (isGNUS_iff.mp hgnus).1; have hq1 := ENNReal.HolderConjugate.one_le q p
  let D : ℝ := ((max (Fintype.card ι) 1 : ℕ) : ℝ) ^ 2
  have hD_pos : 0 < D := by
    have h1 : (1 : ℝ) ≤ ((max (Fintype.card ι) 1 : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (le_max_right _ _)
    positivity
  have hratio : (D * L₀) / (D * L₁) = L₀ / L₁ := mul_div_mul_left L₀ L₁ hD_pos.ne'
  obtain ⟨h1, h2⟩ := adam_convergence_gnus hf (isGNUS_top_one_of_isGNUS hgnus)
    (mul_pos hD_pos hL₁) hopt hβ₁ hβ₁₂ hβ₂
  refine ⟨?_, ?_⟩
  · obtain ⟨η, hη, C, hC, hconv⟩ := h1
    refine ⟨η, hη, C, hC, fun {ε} hε hge {θ} htraj ↦ ?_⟩
    obtain ⟨T, hT1, hTle, hgrad1⟩ := hconv hε (hratio.symm ▸ hge) htraj
    exact ⟨T, hT1, hTle, (lpNorm_le_lpNorm_one hq1 _).trans hgrad1, hgrad1⟩
  · obtain ⟨cη_lo, hlo, cη_hi, hhi, C, hC, hconv⟩ := h2
    refine ⟨cη_lo, hlo, cη_hi, hhi, C, hC, fun {ε} hε hlt ↦ ?_⟩
    obtain ⟨η, hη_lo, hη_hi, htraj_conv⟩ := hconv hε (hratio.symm ▸ hlt)
    refine ⟨η, hη_lo, hη_hi, fun {θ} htraj ↦ ?_⟩
    obtain ⟨T, hT1, hTle, _, ⟨t, ht_mem, ht_grad1⟩⟩ := htraj_conv htraj
    have ht_gradq : lpNorm q (gradient f (θ t)) ≤ ε := (lpNorm_le_lpNorm_one hq1 _).trans ht_grad1
    exact ⟨T, hT1, hTle,
      (Finset.inf'_le (fun s ↦ lpNorm q (gradient f (θ s))) ht_mem).trans ht_gradq,
      ⟨t, ht_mem, ht_gradq, ht_grad1⟩⟩

end AdamConvergenceGNUS

end Papers.arxiv_2605_30648
