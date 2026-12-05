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

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2601_12944.CutoffDecay
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth Mollification and Radial-Cutoff Bochner Identity

Shrinking normalized bump mollification (`ContDiffBump.shrinking`), uniform $C^2$ convergence on
compact closed balls, and the $C^3$ radial-cutoff integration-by-parts identity cancelling all
third-order spatial derivatives in preparation for the $C^2$ cutoff bound in `C2CutoffError`.

## Main declarations

- `norm_iteratedFDeriv_two_le_fderiv_grad`.
- `smooth_cutoff_bochner_error_eq`.
- `tendstoUniformlyOn_shrinking_mollify_closedBall`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary $C^2$ approximation and cutoff identities supporting `C2CutoffError` and
    `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section SmoothMollificationAndCutoffIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Operator norm of `fderiv ℝ (∇ w) x` is bounded by `‖iteratedFDeriv ℝ 2 w x‖`. -/
theorem norm_iteratedFDeriv_two_le_fderiv_grad {w : E → ℝ} (hw2 : ContDiff ℝ 2 w) (x : E) :
    ‖fderiv ℝ (fun z : E ↦ ∇ w z) x‖ ≤ ‖iteratedFDeriv ℝ 2 w x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hdu : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (fun z : E ↦ ∇ w z) x =
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ w) x) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hdu.hasFDerivAt).fderiv
  have hnorm : ‖fderiv ℝ (fun z : E ↦ ∇ w z) x v‖ = ‖fderiv ℝ (fderiv ℝ w) x v‖ := by
    rw [hcomp]
    exact ((InnerProductSpace.toDual ℝ E).symm).norm_map _
  rw [hnorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun wv ↦ ?_
  have hev : fderiv ℝ (fderiv ℝ w) x v wv = iteratedFDeriv ℝ 2 w x ![v, wv] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hev]
  calc ‖iteratedFDeriv ℝ 2 w x ![v, wv]‖
      ≤ ‖iteratedFDeriv ℝ 2 w x‖ * ∏ i : Fin 2, ‖![v, wv] i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 w x‖ * ‖v‖ * ‖wv‖ := by simp [Fin.prod_univ_two, mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_radialCutoff_eq_zero_of_not_mem_annulus' {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∉ closedBall (0 : E) (2 * R) \ ball (0 : E) R) :
    fderiv ℝ (radialCutoff R) x = 0 := by
  obtain ⟨_, _, hsupp⟩ := exists_const_norm_grad_radialCutoff_le (E := E)
  have hgrad : ∇ (radialCutoff R) x = 0 := (hsupp hR).1 x hx
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialCutoff R) x) = 0 at hgrad
  exact (InnerProductSpace.toDual ℝ E).symm.injective (hgrad.trans (map_zero _).symm)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_radialCutoff_mul_grad_eq_inner_grad {R : ℝ} {φ : E → ℝ} (x : E) :
    ∑ i : Fin (finrank ℝ E),
        fderiv ℝ (radialCutoff R) x (stdOrthonormalBasis ℝ E i) *
          fderiv ℝ φ x (stdOrthonormalBasis ℝ E i) =
      fderiv ℝ φ x (∇ (radialCutoff R) x) := by
  set b := stdOrthonormalBasis ℝ E
  set χ := radialCutoff (E := E) R
  have hrepr : ∇ χ x = ∑ i : Fin (finrank ℝ E), fderiv ℝ χ x (b i) • b i := by
    calc ∇ χ x = ∑ i : Fin (finrank ℝ E), ⟪b i, ∇ χ x⟫_ℝ • b i := (b.sum_repr' (∇ χ x)).symm
      _ = ∑ i : Fin (finrank ℝ E), fderiv ℝ χ x (b i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x)⟫_ℝ • b i = _
          rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_norm_grad_sq_div_eq {w : E → ℝ} (hw2 : ContDiff ℝ 2 w)
    (hw_pos : ∀ x : E, 0 < w x) (x h : E) :
    let g : E → ℝ := fun y ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2
    w x * fderiv ℝ g x h - g x * fderiv ℝ w x h =
      (1 / 2 : ℝ) * ⟪fderiv ℝ (fun z : E ↦ ∇ w z) x h, ∇ w x⟫_ℝ -
        (1 / 2 : ℝ) * (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, h⟫_ℝ := by
  intro g
  have hw1 : ContDiff ℝ 1 w := hw2.of_le (by norm_num)
  have hg_eq : g = fun y : E ↦ (1 / 4 : ℝ) * (‖∇ w y‖ ^ 2 * (w y)⁻¹) := by
    ext y
    dsimp only [g]
    rw [norm_grad_sqrt_sq_eq hw1 hw_pos y, div_eq_mul_inv (‖∇ w y‖ ^ 2) (w y)]
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ w z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hw2.fderiv_right (by norm_num))
  have hgrad_fd : HasFDerivAt (fun z : E ↦ ∇ w z) (fderiv ℝ (fun z : E ↦ ∇ w z) x) x :=
    (hgrad_cd.differentiable one_ne_zero x).hasFDerivAt
  have hnorm_fd : HasFDerivAt (fun z : E ↦ ‖∇ w z‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (∇ w x)).comp (fderiv ℝ (fun z : E ↦ ∇ w z) x)) x := by
    have h := hgrad_fd.norm_sq
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hw_fd : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw1.differentiable one_ne_zero x).hasFDerivAt
  have hinv_fd : HasFDerivAt (fun z : E ↦ (w z)⁻¹)
      ((-(w x ^ 2)⁻¹) • fderiv ℝ w x) x :=
    ((hasDerivAt_inv (hw_pos x).ne').comp_hasFDerivAt x hw_fd).congr_fderiv
      (by ext v; simp [smul_eq_mul])
  have hg_fd : HasFDerivAt g
      ((1 / 4 : ℝ) • ((fun z ↦ ‖∇ w z‖ ^ 2) x • ((-(w x ^ 2)⁻¹) • fderiv ℝ w x) +
        (w x)⁻¹ • ((2 : ℝ) • (innerSL ℝ (∇ w x)).comp (fderiv ℝ (fun z : E ↦ ∇ w z) x))))
      x := by
    rw [hg_eq]
    exact (hnorm_fd.fun_mul hinv_fd).const_mul (1 / 4 : ℝ)
  have hfg : fderiv ℝ g x h =
      (1 / 4 : ℝ) * (‖∇ w x‖ ^ 2 * (-(w x ^ 2)⁻¹ * fderiv ℝ w x h) +
        (w x)⁻¹ * (2 * ⟪∇ w x, fderiv ℝ (fun z : E ↦ ∇ w z) x h⟫_ℝ)) := by
    rw [hg_fd.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  have hfw : fderiv ℝ w x h = ⟪∇ w x, h⟫_ℝ := by
    change _ = ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x), h⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply]
  have hgx : g x = (1 / 4 : ℝ) * (‖∇ w x‖ ^ 2 / w x) :=
    norm_grad_sqrt_sq_eq hw1 hw_pos x
  rw [hfg, hgx, hfw, real_inner_comm (∇ w x) (fderiv ℝ (fun z : E ↦ ∇ w z) x h)]
  have hne : w x ≠ 0 := (hw_pos x).ne'
  field_simp
  ring

private lemma smooth_cutoff_green_diff {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (hw_pos : ∀ x : E, 0 < w x) {R : ℝ} (hR : 0 < R) :
    let g : E → ℝ := fun y ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2
    let χ : E → ℝ := radialCutoff R
    ∫ x : E, χ x * (Δ w x * g x - w x * Δ g x) =
      ∫ x : E, w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x) := by
  intro g χ
  set b := stdOrthonormalBasis ℝ E
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hχ_cd : ContDiff ℝ 1 χ := contDiff_radialCutoff (E := E) R (n := 1)
  have hv_cd : ContDiff ℝ 3 (fun y : E ↦ √(w y)) := by
    have heq : (fun y : E ↦ √(w y)) = fun y : E ↦ (w y) ^ ((1 : ℝ) / 2) :=
      funext fun y ↦ Real.sqrt_eq_rpow (w y)
    rw [heq]
    exact hw.rpow_const_of_ne fun x ↦ (hw_pos x).ne'
  have hg_cd : ContDiff ℝ 2 g := by
    have heq : g = fun y : E ↦ ∑ i : Fin (finrank ℝ E),
        (fderiv ℝ (fun z : E ↦ √(w z)) y (b i)) ^ 2 :=
      funext fun y ↦ norm_gradient_sq_eq_sum_fderiv_sq _ y
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      ((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 2 _).clm_apply contDiff_const).pow 2
  have hg1 : ContDiff ℝ 1 g := hg_cd.of_le (by norm_num)
  have hgrad_χ_cont : Continuous (∇ χ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv one_ne_zero)
  have hχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), χ x = 0 := fun x hx ↦ by
    have hx_gt : 2 * R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact radialCutoff_eq_zero_of_two_mul_le_norm hR hx_gt.le
  have hdχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), fderiv ℝ χ x = 0 := fun x hx ↦
    fderiv_radialCutoff_eq_zero_of_not_mem_annulus' hR fun h ↦ hx h.1
  have hgrad_χ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), ∇ χ x = 0 := fun x hx ↦ by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0
    rw [hdχ_zero x hx, map_zero]
  have hint_comp : ∀ {φ : E → ℝ}, Continuous φ →
      (∀ x ∉ closedBall (0 : E) (2 * R), φ x = 0) → Integrable φ volume := by
    intro φ hφ_cont hφ_zero
    refine hφ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
        fun x hx ↦ ?_)
    by_contra hnot
    exact hx (hφ_zero x hnot)
  set H : Fin (finrank ℝ E) → E → ℝ := fun i x ↦
    χ x * (g x * fderiv ℝ w x (b i) - w x * fderiv ℝ g x (b i))
  have hH_cd : ∀ i : Fin (finrank ℝ E), ContDiff ℝ 1 (H i) := fun i ↦
    hχ_cd.mul
      ((hg1.mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
        (hw2.fderiv_right (by norm_num) : ContDiff ℝ 1 _))).sub
        (hw1.mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
          (hg_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _))))
  have hH_deriv : ∀ i x, fderiv ℝ (H i) x (b i) =
      fderiv ℝ χ x (b i) * (g x * fderiv ℝ w x (b i) - w x * fderiv ℝ g x (b i)) +
        χ x * (g x * iteratedFDeriv ℝ 2 w x ![b i, b i] -
          w x * iteratedFDeriv ℝ 2 g x ![b i, b i]) := by
    intro i x
    have hdχ := (hχ_cd.differentiable one_ne_zero x).hasFDerivAt
    have hdg := (hg1.differentiable one_ne_zero x).hasFDerivAt
    have hdw := (hw1.differentiable one_ne_zero x).hasFDerivAt
    have hdw_i : HasFDerivAt (fun z : E ↦ fderiv ℝ w z (b i))
        (fderiv ℝ (fun z : E ↦ fderiv ℝ w z (b i)) x) x :=
      (((hw2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
        contDiff_const).differentiable one_ne_zero x).hasFDerivAt
    have hdg_i : HasFDerivAt (fun z : E ↦ fderiv ℝ g z (b i))
        (fderiv ℝ (fun z : E ↦ fderiv ℝ g z (b i)) x) x :=
      (((hg_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
        contDiff_const).differentiable one_ne_zero x).hasFDerivAt
    have hd2_w : fderiv ℝ (fun z : E ↦ fderiv ℝ w z (b i)) x (b i) =
        iteratedFDeriv ℝ 2 w x ![b i, b i] := by
      have hdw' : DifferentiableAt ℝ (fderiv ℝ w) x :=
        (hw2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
      rw [fderiv_clm_apply hdw' (differentiableAt_const (b i)), iteratedFDeriv_two_apply]
      simp
    have hd2_g : fderiv ℝ (fun z : E ↦ fderiv ℝ g z (b i)) x (b i) =
        iteratedFDeriv ℝ 2 g x ![b i, b i] := by
      have hdg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
        (hg_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
      rw [fderiv_clm_apply hdg' (differentiableAt_const (b i)), iteratedFDeriv_two_apply]
      simp
    have hdiff_in : HasFDerivAt
        (fun z : E ↦ g z * fderiv ℝ w z (b i) - w z * fderiv ℝ g z (b i))
        (((g x • fderiv ℝ (fun z : E ↦ fderiv ℝ w z (b i)) x +
            fderiv ℝ w x (b i) • fderiv ℝ g x) -
          (w x • fderiv ℝ (fun z : E ↦ fderiv ℝ g z (b i)) x +
            fderiv ℝ g x (b i) • fderiv ℝ w x))) x :=
      (hdg.fun_mul hdw_i).sub (hdw.fun_mul hdg_i)
    have htot := hdχ.fun_mul hdiff_in
    dsimp only [H]
    rw [htot.fderiv]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hd2_w, hd2_g]
    ring
  have hH_int : ∀ i : Fin (finrank ℝ E), Integrable (H i) volume := fun i ↦
    hint_comp (hH_cd i).continuous fun x hx ↦ by simp [H, hχ_zero x hx]
  have hdH_int : ∀ i : Fin (finrank ℝ E), Integrable (fun x : E ↦ fderiv ℝ (H i) x (b i)) volume :=
    fun i ↦ hint_comp (((hH_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by
        rw [hH_deriv i x, hχ_zero x hx, hdχ_zero x hx]
        simp
  have hibp_zero : ∀ i : Fin (finrank ℝ E), ∫ x : E, fderiv ℝ (H i) x (b i) = 0 := fun i ↦ by
    have h1 : Integrable (fun x : E ↦ (1 : ℝ) * fderiv ℝ (H i) x (b i)) volume := by
      simpa using hdH_int i
    have h2 : Integrable (fun x : E ↦ fderiv ℝ (fun _ : E ↦ (1 : ℝ)) x (b i) * H i x) volume := by
      simp
    have h3 : Integrable (fun x : E ↦ (1 : ℝ) * H i x) volume := by
      simpa using hH_int i
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
      h2 h1 h3 (fun x _ ↦ differentiableAt_const _)
      (fun x _ ↦ (hH_cd i).differentiable one_ne_zero x)
    have hzero : ∫ x : E, fderiv ℝ (fun _ : E ↦ (1 : ℝ)) x (b i) * H i x = 0 := by simp
    simpa only [one_mul, hzero, neg_zero] using hibp
  have hsum_zero : ∫ x : E, ∑ i : Fin (finrank ℝ E), fderiv ℝ (H i) x (b i) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hdH_int i]
    exact Finset.sum_eq_zero fun i _ ↦ hibp_zero i
  have hsum_split : (fun x : E ↦ ∑ i : Fin (finrank ℝ E), fderiv ℝ (H i) x (b i)) =
      fun x : E ↦ (χ x * (Δ w x * g x - w x * Δ g x)) -
        (w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x)) := by
    ext x
    have hlap_w : Δ w x = ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 w x ![b i, b i] := by
      rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
    have hlap_g : Δ g x = ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 g x ![b i, b i] := by
      rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
    have hf1 := fderiv_radialCutoff_mul_grad_eq_inner_grad (R := R) (φ := w) x
    have hf2 := fderiv_radialCutoff_mul_grad_eq_inner_grad (R := R) (φ := g) x
    have s1 : ∑ i : Fin (finrank ℝ E),
          fderiv ℝ χ x (b i) * (g x * fderiv ℝ w x (b i) - w x * fderiv ℝ g x (b i)) =
        g x * fderiv ℝ w x (∇ χ x) - w x * fderiv ℝ g x (∇ χ x) := by
      have ha : ∑ i : Fin (finrank ℝ E), fderiv ℝ χ x (b i) * (g x * fderiv ℝ w x (b i)) =
          g x * fderiv ℝ w x (∇ χ x) := by
        rw [← hf1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hb : ∑ i : Fin (finrank ℝ E), fderiv ℝ χ x (b i) * (w x * fderiv ℝ g x (b i)) =
          w x * fderiv ℝ g x (∇ χ x) := by
        rw [← hf2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, ha, hb]
    have s2 : ∑ i : Fin (finrank ℝ E),
          χ x * (g x * iteratedFDeriv ℝ 2 w x ![b i, b i] -
            w x * iteratedFDeriv ℝ 2 g x ![b i, b i]) =
        χ x * (Δ w x * g x - w x * Δ g x) := by
      have ha : ∑ i : Fin (finrank ℝ E), χ x * (g x * iteratedFDeriv ℝ 2 w x ![b i, b i]) =
          χ x * (g x * Δ w x) := by
        rw [hlap_w, Finset.mul_sum, Finset.mul_sum]
      have hb : ∑ i : Fin (finrank ℝ E), χ x * (w x * iteratedFDeriv ℝ 2 g x ![b i, b i]) =
          χ x * (w x * Δ g x) := by
        rw [hlap_g, Finset.mul_sum, Finset.mul_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ha, hb]
      ring
    simp_rw [hH_deriv, Finset.sum_add_distrib, s1, s2]
    ring
  have h1_int : Integrable (fun x : E ↦ χ x * (Δ w x * g x - w x * Δ g x)) volume :=
    hint_comp (hχ_cd.continuous.mul ((hw2.continuous_laplacian.mul hg_cd.continuous).sub
      (hw.continuous.mul hg_cd.continuous_laplacian))) fun x hx ↦ by simp [hχ_zero x hx]
  have h2_int : Integrable (fun x : E ↦ w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x))
      volume :=
    hint_comp (((hw.continuous.mul ((hg_cd.continuous_fderiv (by norm_num)).clm_apply
      hgrad_χ_cont)).sub (hg_cd.continuous.mul
        ((hw.continuous_fderiv (by norm_num)).clm_apply hgrad_χ_cont))))
      fun x hx ↦ by simp [hgrad_χ_zero x hx]
  rw [hsum_split, integral_sub h1_int h2_int] at hsum_zero
  linarith

/-- **Smooth cutoff Bochner identity**: for any $C^3$ positive function $w : E \to (0, \infty)$
and $R > 0$, combining $4 \times$ Green's identity with $8 \times$ `cutoff_ibp_error_eq` cancels
all third-order spatial derivatives (`Δ \|\nabla \sqrt{w}\|^2` and `\nabla \Delta \sqrt{w}`),
expressing the cutoff Bochner combination purely in terms of first and second derivatives of $w$
on the annulus $R \le \|x\| \le 2R$. -/
theorem smooth_cutoff_bochner_error_eq {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (hw_pos : ∀ x : E, 0 < w x) {R : ℝ} (hR : 0 < R) :
    let v : E → ℝ := fun y ↦ √(w y)
    let χ : E → ℝ := radialCutoff R
    ∫ x : E, χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
        8 * (w x * hessianFrobNormSq v x) + 8 * (w x * (Δ v x) ^ 2)) =
      ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
        (2 * ⟪fderiv ℝ (fun z : E ↦ ∇ w z) x (∇ χ x), ∇ w x⟫_ℝ -
          2 * Δ w x * ⟪∇ w x, ∇ χ x⟫_ℝ -
          (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, ∇ χ x⟫_ℝ) := by
  intro v χ
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hχ_cd : ContDiff ℝ 1 χ := contDiff_radialCutoff (E := E) R (n := 1)
  have hv_cd : ContDiff ℝ 3 v := by
    have heq : v = fun y : E ↦ (w y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (w y)
    rw [heq]
    exact hw.rpow_const_of_ne fun x ↦ (hw_pos x).ne'
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by norm_num)
  have hlapv_cd : ContDiff ℝ 1 (Δ v) := hv_cd.laplacian (by norm_num)
  have hgrad_w_cont : Continuous (∇ w) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hw.continuous_fderiv (by norm_num))
  have hgrad_v_cont : Continuous (∇ v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv_cd.continuous_fderiv (by norm_num))
  have hgrad_lapv_cont : Continuous (∇ (Δ v)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hlapv_cd.continuous_fderiv one_ne_zero)
  have hgrad_χ_cont : Continuous (∇ χ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv one_ne_zero)
  have hχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), χ x = 0 := fun x hx ↦ by
    have hx_gt : 2 * R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact radialCutoff_eq_zero_of_two_mul_le_norm hR hx_gt.le
  have hdχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), fderiv ℝ χ x = 0 := fun x hx ↦
    fderiv_radialCutoff_eq_zero_of_not_mem_annulus' hR fun h ↦ hx h.1
  have hgrad_χ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), ∇ χ x = 0 := fun x hx ↦ by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0
    rw [hdχ_zero x hx, map_zero]
  have hint_comp : ∀ {φ : E → ℝ}, Continuous φ →
      (∀ x ∉ closedBall (0 : E) (2 * R), φ x = 0) → Integrable φ volume := by
    intro φ hφ_cont hφ_zero
    refine hφ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
        fun x hx ↦ ?_)
    by_contra hnot
    exact hx (hφ_zero x hnot)
  set g : E → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  have hg_cd : ContDiff ℝ 2 g := by
    set b := stdOrthonormalBasis ℝ E
    have heq : g = fun y : E ↦ ∑ i : Fin (finrank ℝ E), (fderiv ℝ v y (b i)) ^ 2 :=
      funext fun y ↦ norm_gradient_sq_eq_sum_fderiv_sq v y
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      ((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 2 _).clm_apply contDiff_const).pow 2
  have hgreen := smooth_cutoff_green_diff hw hw_pos hR
  have hibp := cutoff_ibp_error_eq hw hw_pos hR
  have h1_int : Integrable (fun x : E ↦ χ x * (Δ w x * g x - w x * Δ g x)) volume :=
    hint_comp (hχ_cd.continuous.mul ((hw2.continuous_laplacian.mul hg_cd.continuous).sub
      (hw.continuous.mul hg_cd.continuous_laplacian))) fun x hx ↦ by simp [hχ_zero x hx]
  have h2_int : Integrable (fun x : E ↦ χ x * (w x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) volume :=
    hint_comp (hχ_cd.continuous.mul (hw.continuous.mul (hgrad_lapv_cont.inner hgrad_v_cont)))
      fun x hx ↦ by simp [hχ_zero x hx]
  have h3_int : Integrable (fun x : E ↦ χ x * (w x * (Δ v x) ^ 2)) volume :=
    hint_comp (hχ_cd.continuous.mul (hw.continuous.mul (hv2.continuous_laplacian.pow 2)))
      fun x hx ↦ by simp [hχ_zero x hx]
  have h4_int : Integrable (fun x : E ↦ χ x * (Δ v x * ⟪∇ v x, ∇ w x⟫_ℝ)) volume :=
    hint_comp (hχ_cd.continuous.mul
      (hv2.continuous_laplacian.mul (hgrad_v_cont.inner hgrad_w_cont)))
      fun x hx ↦ by simp [hχ_zero x hx]
  have herr1_int : Integrable
      (fun x : E ↦ w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x)) volume :=
    hint_comp ((hw.continuous.mul ((hg_cd.continuous_fderiv (by norm_num)).clm_apply
      hgrad_χ_cont)).sub (hg_cd.continuous.mul
        ((hw.continuous_fderiv (by norm_num)).clm_apply hgrad_χ_cont)))
      fun x hx ↦ by simp [hgrad_χ_zero x hx]
  have herr2_int : Integrable (fun x : E ↦ w x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) volume :=
    hint_comp ((hw.continuous.mul hv2.continuous_laplacian).mul
      (hgrad_v_cont.inner hgrad_χ_cont))
      fun x hx ↦ by simp [hgrad_χ_zero x hx]
  have hlhs_comb : (fun x : E ↦ 4 * (χ x * (Δ w x * g x - w x * Δ g x)) +
      8 * (χ x * (w x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) + χ x * (w x * (Δ v x) ^ 2) +
        χ x * (Δ v x * ⟪∇ v x, ∇ w x⟫_ℝ))) =
      fun x : E ↦ χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
        8 * (w x * hessianFrobNormSq v x) + 8 * (w x * (Δ v x) ^ 2)) := by
    ext x
    have hb := half_laplacian_norm_gradient_sq_eq hv_cd x
    have hg_id := norm_grad_sqrt_sq_eq hw1 hw_pos x
    have hcross := eight_mul_laplacian_sqrt_mul_inner_eq hw2 hw_pos x
    dsimp only [v, g] at hb hg_id hcross ⊢
    have h2 : Δ (fun y : E ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2) x =
        2 * hessianFrobNormSq (fun y ↦ √(w y)) x +
          2 * ⟪∇ (Δ (fun y ↦ √(w y))) x, ∇ (fun y ↦ √(w y)) x⟫_ℝ := by
      linarith
    have hinner : 4 * (Δ w x * ‖∇ (fun z ↦ √(w z)) x‖ ^ 2 -
          w x * Δ (fun y ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2) x) +
        8 * (w x * ⟪∇ (Δ fun y ↦ √(w y)) x, ∇ (fun y ↦ √(w y)) x⟫_ℝ +
          w x * Δ (fun y ↦ √(w y)) x ^ 2 +
          Δ (fun y ↦ √(w y)) x * ⟪∇ (fun y ↦ √(w y)) x, ∇ w x⟫_ℝ) =
        3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
          8 * (w x * hessianFrobNormSq (fun y ↦ √(w y)) x) +
          8 * (w x * Δ (fun y ↦ √(w y)) x ^ 2) := by
      rw [h2, hg_id]
      linarith [hcross]
    calc 4 * (χ x * (Δ w x * ‖∇ (fun z ↦ √(w z)) x‖ ^ 2 -
            w x * Δ (fun y ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2) x)) +
          8 * (χ x * (w x * ⟪∇ (Δ fun y ↦ √(w y)) x, ∇ (fun y ↦ √(w y)) x⟫_ℝ) +
            χ x * (w x * Δ (fun y ↦ √(w y)) x ^ 2) +
            χ x * (Δ (fun y ↦ √(w y)) x * ⟪∇ (fun y ↦ √(w y)) x, ∇ w x⟫_ℝ))
        = χ x * (4 * (Δ w x * ‖∇ (fun z ↦ √(w z)) x‖ ^ 2 -
              w x * Δ (fun y ↦ ‖∇ (fun z ↦ √(w z)) y‖ ^ 2) x) +
            8 * (w x * ⟪∇ (Δ fun y ↦ √(w y)) x, ∇ (fun y ↦ √(w y)) x⟫_ℝ +
              w x * Δ (fun y ↦ √(w y)) x ^ 2 +
              Δ (fun y ↦ √(w y)) x * ⟪∇ (fun y ↦ √(w y)) x, ∇ w x⟫_ℝ)) := by ring
      _ = χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
            8 * (w x * hessianFrobNormSq (fun y ↦ √(w y)) x) +
            8 * (w x * Δ (fun y ↦ √(w y)) x ^ 2)) := by rw [hinner]
  have hrhs_comb : (fun x : E ↦ 4 * (w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x)) -
      8 * (w x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ)) =
      fun x : E ↦ 2 * ⟪fderiv ℝ (fun z : E ↦ ∇ w z) x (∇ χ x), ∇ w x⟫_ℝ -
        2 * Δ w x * ⟪∇ w x, ∇ χ x⟫_ℝ -
        (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, ∇ χ x⟫_ℝ := by
    ext x
    have hfdiff := fderiv_norm_grad_sq_div_eq hw2 hw_pos x (∇ χ x)
    dsimp only at hfdiff
    have hgv : ∇ v x = ((1 / 2 : ℝ) * (w x) ^ (-(1 : ℝ) / 2)) • ∇ w x :=
      grad_sqrt_eq hw1 hw_pos x
    have hlapv : Δ v x = (1 / 2 : ℝ) *
        (Δ w x / √(w x) - (1 / 2 : ℝ) * (‖∇ w x‖ ^ 2 / (w x * √(w x)))) :=
      laplacian_sqrt_eq hw2 hw_pos x
    have hsqrt_inv : (w x) ^ (-(1 : ℝ) / 2) = (√(w x))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hw_pos x).le]
      congr 1; norm_num
    have hcross_chi : 8 * (w x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) =
        2 * Δ w x * ⟪∇ w x, ∇ χ x⟫_ℝ - (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, ∇ χ x⟫_ℝ := by
      rw [hgv, real_inner_smul_left, hsqrt_inv, hlapv]
      have hpos := hw_pos x
      have hsq : √(w x) ^ 2 = w x := Real.sq_sqrt hpos.le
      have hne : w x ≠ 0 := hpos.ne'
      have hsne : √(w x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
      rw [hsq]
      ring
    linarith [hfdiff, hcross_chi]
  have hlhs_int : (∫ x : E, χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
        8 * (w x * hessianFrobNormSq v x) + 8 * (w x * (Δ v x) ^ 2))) =
      (4 * ∫ x : E, χ x * (Δ w x * g x - w x * Δ g x)) +
        8 * ((∫ x : E, χ x * (w x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) +
          (∫ x : E, χ x * (w x * (Δ v x) ^ 2)) +
          (∫ x : E, χ x * (Δ v x * ⟪∇ v x, ∇ w x⟫_ℝ))) := by
    have hcomb_eq := congr_arg (fun φ : E → ℝ ↦ ∫ x : E, φ x) hlhs_comb.symm
    have hadd1 := integral_add (h1_int.const_mul 4) (((h2_int.add h3_int).add h4_int).const_mul 8)
    have hadd2 := integral_add (h2_int.add h3_int) h4_int
    have hadd3 := integral_add h2_int h3_int
    simp only [Pi.add_apply] at hadd1 hadd2 hadd3
    rw [hcomb_eq, hadd1, integral_const_mul, integral_const_mul, hadd2, hadd3]
  have hrhs_int : (∫ x : E, 2 * ⟪fderiv ℝ (fun z : E ↦ ∇ w z) x (∇ χ x), ∇ w x⟫_ℝ -
        2 * Δ w x * ⟪∇ w x, ∇ χ x⟫_ℝ - (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, ∇ χ x⟫_ℝ) =
      (4 * ∫ x : E, w x * fderiv ℝ g x (∇ χ x) - g x * fderiv ℝ w x (∇ χ x)) -
        8 * ∫ x : E, w x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ := by
    have hcomb_eq := congr_arg (fun φ : E → ℝ ↦ ∫ x : E, φ x) hrhs_comb.symm
    have hsub := integral_sub (herr1_int.const_mul 4) (herr2_int.const_mul 8)
    rw [hcomb_eq, hsub, integral_const_mul, integral_const_mul]
  have hstep : (∫ x : E, χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
      8 * (w x * hessianFrobNormSq v x) + 8 * (w x * (Δ v x) ^ 2))) =
      ∫ x : E, 2 * ⟪fderiv ℝ (fun z : E ↦ ∇ w z) x (∇ χ x), ∇ w x⟫_ℝ -
        2 * Δ w x * ⟪∇ w x, ∇ χ x⟫_ℝ -
        (‖∇ w x‖ ^ 2 / w x) * ⟪∇ w x, ∇ χ x⟫_ℝ := by
    dsimp only [g, v, χ] at hgreen hibp hlhs_int hrhs_int ⊢
    linarith
  rw [hstep]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  obtain ⟨_, _, hsupp⟩ := exists_const_norm_grad_radialCutoff_le (E := E)
  have hgx : ∇ χ x = 0 := (hsupp hR).1 x hx
  simp [hgx]

/-- Shrinking bump mollification $u_n = \rho_n * u$ of a $C^2$ function $u$ is $C^\infty$,
preserves positivity, and converges uniformly in $C^2$ on any closed ball $\overline{B(0, R)}$. -/
theorem tendstoUniformlyOn_shrinking_mollify_closedBall {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {R : ℝ} (hR : 0 < R) :
    let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n
    let u_n : ℕ → E → ℝ := fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    (∀ n : ℕ, ContDiff ℝ ∞ (u_n n)) ∧
    ((∀ x : E, 0 < u x) → ∀ n : ℕ, ∀ x : E, 0 < u_n n x) ∧
    (∀ k : ℕ, k ≤ 2 →
      TendstoUniformlyOn (fun n : ℕ ↦ iteratedFDeriv ℝ k (u_n n)) (iteratedFDeriv ℝ k u) atTop
        (closedBall (0 : E) R)) := by
  intro ρ u_n
  have hu_loc : LocallyIntegrable u volume := hu.continuous.locallyIntegrable
  refine ⟨fun n ↦ ?_, fun hu_pos n x ↦ ?_, fun k hk ↦ ?_⟩
  · rw [contDiff_infty]
    intro m
    exact ((ρ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ n).contDiff_normed (μ := volume) (n := (m : ℕ∞))) hu_loc
  · simp only [u_n, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hcont : Continuous (fun y : E ↦ (ρ n).normed volume y * u (x - y)) :=
      (ρ n).continuous_normed.mul (hu.continuous.comp (continuous_const.sub continuous_id))
    have hcomp : HasCompactSupport (fun y : E ↦ (ρ n).normed volume y * u (x - y)) :=
      (ρ n).hasCompactSupport_normed.mul_right
    have hint : Integrable (fun y : E ↦ (ρ n).normed volume y * u (x - y)) volume :=
      hcont.integrable_of_hasCompactSupport hcomp
    have hnn : 0 ≤ fun y : E ↦ (ρ n).normed volume y * u (x - y) := fun y ↦
      mul_nonneg ((ρ n).nonneg_normed y) (hu_pos (x - y)).le
    have h0_mem : (0 : E) ∈ Function.support ((ρ n).normed volume) := by
      rw [(ρ n).support_normed_eq]
      exact Metric.mem_ball_self (ρ n).rOut_pos
    have hne : (ρ n).normed volume 0 * u (x - 0) ≠ 0 :=
      mul_ne_zero (Function.mem_support.mp h0_mem) (hu_pos (x - 0)).ne'
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hne
  · set η : E → ℝ := radialCutoff (R + 2)
    set u_cut : E → ℝ := fun y ↦ η y * u y
    have hR2 : 0 < R + 2 := by positivity
    have hη_cd : ContDiff ℝ (2 : ℕ∞) η := contDiff_radialCutoff (E := E) (R + 2) (n := (2 : ℕ∞))
    have hu_cd2 : ContDiff ℝ (2 : ℕ∞) u := hu
    have hcut_cd : ContDiff ℝ (2 : ℕ∞) u_cut := hη_cd.mul hu_cd2
    have hcut_supp : HasCompactSupport u_cut := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (2 * (R + 2))) fun x hx ↦ ?_
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right] at hnot
      have hx_gt : 2 * (R + 2) ≤ ‖x‖ := (lt_of_not_ge hnot).le
      exact hx (by simp [u_cut, η, radialCutoff_eq_zero_of_two_mul_le_norm hR2 hx_gt])
    have hu_eqOn : EqOn u_cut u (ball (0 : E) (R + 2)) := fun y hy ↦ by
      have hy_le : ‖y‖ ≤ R + 2 := (mem_ball_zero_iff.mp hy).le
      simp [u_cut, η, radialCutoff_eq_one_of_norm_le hR2 hy_le]
    have hconv_eqOn : ∀ n : ℕ, EqOn (u_n n)
        (((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut)
        (ball (0 : E) (R + 1)) := by
      intro n x hx
      simp only [u_n, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball (0 : E) (ρ n).rOut
      · have hy_norm : ‖y‖ < 1 := by
          have hrOut : (ρ n).rOut ≤ 1 := by
            rw [ContDiffBump.rOut_shrinking]
            exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact (mem_ball_zero_iff.mp hy).trans_le hrOut
        have hxy : x - y ∈ ball (0 : E) (R + 2) := by
          rw [mem_ball_zero_iff]
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ < (R + 1) + 1 := add_lt_add (mem_ball_zero_iff.mp hx) hy_norm
            _ = R + 2 := by ring
        dsimp only
        rw [hu_eqOn hxy]
      · have hy0 : (ρ n).normed volume y = 0 := by
          by_contra hne
          exact hy ((ρ n).support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
        simp [hy0]
    have htend := hcut_supp.tendstoUniformly_iteratedFDeriv_normed_convolution (μ := volume)
      hcut_cd (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) (Nat.cast_le.mpr hk)
    refine ((htend.tendstoUniformlyOn (s := closedBall (0 : E) R)).congr ?_).congr_right
      fun x hx ↦ ?_
    · filter_upwards with n x hx
      have hx_ball1 : x ∈ ball (0 : E) (R + 1) := by
        rw [mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.mp hx]
      exact ((Filter.EventuallyEq.iteratedFDeriv ℝ
        ((hconv_eqOn n).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx_ball1)) k).eq_of_nhds).symm
    · have hx_ball2 : x ∈ ball (0 : E) (R + 2) := by
        rw [mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.mp hx]
      exact ((Filter.EventuallyEq.iteratedFDeriv ℝ
        ((hu_eqOn.symm).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx_ball2)) k).eq_of_nhds).symm

end SmoothMollificationAndCutoffIdentity

end Papers.arxiv_2601_12944
