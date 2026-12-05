module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.DiffeomorphismCovariance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cartesian `C¹` Rank-2 Regularity and Hessian Eigenvalues at the Dimple Center

Formalization of the first half of Section 3.1.1 (`\label{sec:regularity}`, lines 363–390) of
Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched
Weak Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **2D graph asymptotic and `C¹` rank-2 regularity**: `isBigO_nooCartesianHeight_asymptotic`,
  `nooZPrimeDivR`, `nooZDoublePrime`, `hasFDerivAt_nooCartesianHeight`,
  `fderiv_nooCartesianHeight_apply`, `contDiffOn_one_nooCartesianHeight`,
  `contDiffOn_one_nooGraphImmersion`, `fderiv_nooGraphImmersion_apply`,
  `fderiv_nooGraphImmersion_injective`, `finrank_range_fderiv_nooGraphImmersion_eq_two`.
- **Hessian eigenvalues (`\eqref{eq:hess1}`--`\eqref{eq:hess2}`) and sharp log bound**:
  `hasFDerivAt_fderiv_nooCartesianHeight`, `hessian_nooCartesianHeight_tangential`,
  `hessian_nooCartesianHeight_radial`, `hessian_nooCartesianHeight_offDiag`,
  `exists_cosPsi_pos_lowerBound`, `exists_bound_hessian_nooCartesianHeight`.

## Source correspondence

- Section 3.1.1 (`lines 363–390`): `\eqref{eq:graphasymptotic}`--`\eqref{eq:hess2}` and the
  logarithmic Hessian bound.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Cartesian graph asymptotic and `C¹` rank-2 regularity -/

/-- Two-dimensional graph asymptotic near the origin (`\eqref{eq:graphasymptotic}`, line 378):
`u(x) - z₀ - ((c₀ / 2) ‖x‖² L(‖x‖) - (c₀ / 4) ‖x‖²) = O(‖x‖⁴ |L(‖x‖)|³)` as `x → 0`. -/
theorem isBigO_nooCartesianHeight_asymptotic (c₀ z₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun x : Plane2 ↦ (nooCartesianHeight c₀ ρB z₀ x - z₀) -
        ((c₀ / 2) * ‖x‖ ^ 2 * nooLog ρB ‖x‖ - (c₀ / 4) * ‖x‖ ^ 2)) =O[𝓝[≠] 0]
      fun x : Plane2 ↦ ‖x‖ ^ 4 * |nooLog ρB ‖x‖| ^ 3 := by
  have h1d := isBigO_nooHeight_asymptotic c₀ z₀ hρB
  have hnorm : Tendsto (fun x : Plane2 ↦ ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_norm.continuousAt (x := (0 : Plane2))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_pos_iff.mpr hx
  simpa only [Function.comp_def, nooCartesianHeight_def] using h1d.comp_tendsto hnorm

/-- Tangential Hessian eigenvalue `u_r / r = c₀ * L(r) / cos ψ(r)` (`\eqref{eq:hess1}`). -/
noncomputable def nooZPrimeDivR (c₀ ρB r : ℝ) : ℝ :=
  c₀ * nooLog ρB r / nooCosPsi c₀ ρB r

/-- Defining equation for `nooZPrimeDivR`. -/
theorem nooZPrimeDivR_def (c₀ ρB r : ℝ) :
    nooZPrimeDivR c₀ ρB r = c₀ * nooLog ρB r / nooCosPsi c₀ ρB r := by rfl

/-- Radial Hessian eigenvalue `u_{rr} = c₀ * (L(r) + 1) / (cos ψ(r))³` (`\eqref{eq:hess2}`). -/
noncomputable def nooZDoublePrime (c₀ ρB r : ℝ) : ℝ :=
  c₀ * (nooLog ρB r + 1) / nooCosPsi c₀ ρB r ^ 3

/-- Defining equation for `nooZDoublePrime`. -/
theorem nooZDoublePrime_def (c₀ ρB r : ℝ) :
    nooZDoublePrime c₀ ρB r = c₀ * (nooLog ρB r + 1) / nooCosPsi c₀ ρB r ^ 3 := by rfl

private lemma nooZPrime_eq_mul_nooZPrimeDivR (c₀ ρB r : ℝ) :
    nooZPrime c₀ ρB r = r * nooZPrimeDivR c₀ ρB r := by
  rw [nooZPrime_def, nooZPrimeDivR_def, nooCosPsi_def, nooQ_def]
  ring

private lemma hasFDerivAt_norm_plane2 {x : Plane2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Plane2 ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hid : HasFDerivAt (fun y : Plane2 ↦ y) (ContinuousLinearMap.id ℝ Plane2) x :=
    hasFDerivAt_id x
  have hinner : HasFDerivAt (fun y : Plane2 ↦ inner ℝ y y) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hid.inner ℝ hid).congr_fderiv ?_
    ext w
    simp [real_inner_comm, two_mul]
  have hne : inner ℝ x x ≠ 0 := inner_self_ne_zero.mpr hx
  have hsqrt := hinner.sqrt hne
  have hfn : (fun y : Plane2 ↦ Real.sqrt (inner ℝ y y)) = fun y : Plane2 ↦ ‖y‖ := by
    ext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  rw [hfn] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext w
  have hsq : Real.sqrt (inner ℝ x x) = ‖x‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hsq]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Exact Fréchet derivative of `nooCartesianHeight` at `0 < ‖x‖ < R`:
`Df(x) = (u_r / r) • innerSL ℝ x`. -/
theorem hasFDerivAt_nooCartesianHeight {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx0 : x ≠ 0) (hxR : ‖x‖ < R) :
    HasFDerivAt (nooCartesianHeight c₀ ρB z₀)
      (nooZPrimeDivR c₀ ρB ‖x‖ • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hd_r : HasDerivAt (nooHeight c₀ ρB z₀) (nooZPrime c₀ ρB ‖x‖) ‖x‖ :=
    hasDerivAt_nooHeight hρB hq ⟨hnx, hxR⟩
  have hcomp := hd_r.comp_hasFDerivAt x (hasFDerivAt_norm_plane2 hx0)
  have hfun : nooHeight c₀ ρB z₀ ∘ (fun y : Plane2 ↦ ‖y‖) = nooCartesianHeight c₀ ρB z₀ :=
    funext fun y ↦ (nooCartesianHeight_def c₀ ρB z₀ y).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w
  rw [nooZPrime_eq_mul_nooZPrimeDivR c₀ ρB ‖x‖]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnx.ne']

/-- Pointwise differential formula `fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x v =
nooZPrimeDivR c₀ ρB ‖x‖ * inner ℝ x v` valid on the full ball `‖x‖ < R`. -/
theorem fderiv_nooCartesianHeight_apply {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hxR : ‖x‖ < R) (v : Plane2) :
    fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x v = nooZPrimeDivR c₀ ρB ‖x‖ * inner ℝ x v := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [(hasFDerivAt_nooCartesianHeight_zero c₀ hρB z₀).fderiv]
    simp
  · rw [(hasFDerivAt_nooCartesianHeight hρB hq hx0 hxR).fderiv]
    simp

/-- `nooCartesianHeight c₀ ρB z₀` is globally `C¹` on the full open disk `Metric.ball 0 R`. -/
theorem contDiffOn_one_nooCartesianHeight {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ContDiffOn ℝ 1 (nooCartesianHeight c₀ ρB z₀) (Metric.ball (0 : Plane2) R) := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨?_, fun h ↦ by simp at h, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0
      exact (hasFDerivAt_nooCartesianHeight_zero c₀ hρB z₀).differentiableAt.differentiableWithinAt
    · exact (hasFDerivAt_nooCartesianHeight hρB hq hx0 hx).differentiableAt.differentiableWithinAt
  · rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    intro x hx
    have hx_mem : x ∈ Metric.ball (0 : Plane2) R := hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [continuousWithinAt_iff_continuousAt (Metric.isOpen_ball.mem_nhds hx_mem)]
      rw [ContinuousAt, (hasFDerivAt_nooCartesianHeight_zero c₀ hρB z₀).fderiv]
      have hq_tend : Tendsto (fun y : Plane2 ↦ |nooQ c₀ ρB ‖y‖|) (𝓝 (0 : Plane2)) (𝓝 0) := by
        have hc :=
          ((continuous_nooQ c₀ hρB).abs.comp continuous_norm).continuousAt (x := (0 : Plane2))
        simpa [Function.comp_def, nooQ_zero] using hc.tendsto
      have hcos_tend :
          Tendsto (fun y : Plane2 ↦ nooCosPsi c₀ ρB ‖y‖) (𝓝 (0 : Plane2)) (𝓝 1) := by
        have hc :=
          ((continuous_nooCosPsi c₀ hρB).comp continuous_norm).continuousAt (x := (0 : Plane2))
        simpa [Function.comp_def, nooCosPsi_zero] using hc.tendsto
      have hdiv_tend :
          Tendsto (fun y : Plane2 ↦ |nooQ c₀ ρB ‖y‖| / nooCosPsi c₀ ρB ‖y‖)
            (𝓝 (0 : Plane2)) (𝓝 (0 / 1)) := hq_tend.div hcos_tend one_ne_zero
      rw [zero_div] at hdiv_tend
      refine squeeze_zero_norm' ?_ hdiv_tend
      have hball : Metric.ball (0 : Plane2) R ∈ 𝓝 (0 : Plane2) :=
        Metric.ball_mem_nhds 0 (lt_of_le_of_lt (norm_nonneg _) hx)
      filter_upwards [hball] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (abs_nonneg _)
        (by rw [nooCosPsi_def]; exact Real.sqrt_nonneg _)) fun v ↦ ?_
      rw [fderiv_nooCartesianHeight_apply hρB hq hy v, Real.norm_eq_abs]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hnorm_y : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hcos_nn : 0 ≤ nooCosPsi c₀ ρB ‖y‖ := by
          rw [nooCosPsi_def]; exact Real.sqrt_nonneg _
        have hcs := abs_real_inner_le_norm y v
        have hmul : |nooZPrimeDivR c₀ ρB ‖y‖ * inner ℝ y v| ≤
            |nooZPrimeDivR c₀ ρB ‖y‖| * (‖y‖ * ‖v‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        refine hmul.trans_eq ?_
        rw [nooZPrimeDivR_def, abs_div, abs_of_nonneg hcos_nn, nooQ_def]
        simp_rw [abs_mul, abs_of_pos hnorm_y]
        ring
    · have hopen_punc : IsOpen {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hx_p : x ∈ {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} := ⟨norm_pos_iff.mpr hx0, hx⟩
      have hcd_p : ContDiffOn ℝ 1 (nooCartesianHeight c₀ ρB z₀)
          {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} :=
        contDiffOn_nooCartesianHeight hρB hq 1
      have h_at := hcd_p.contDiffAt (hopen_punc.mem_nhds hx_p)
      have hfcont := h_at.fderiv_right (m := 0) (by norm_num)
      exact hfcont.continuousAt.continuousWithinAt

private noncomputable def planeProjGH (c : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma planeProjGH_apply (c : Fin 2) (x : Plane2) : planeProjGH c x = x c := by rfl

/-- `nooGraphImmersion c₀ ρB z₀` is `C¹` on the full open disk `Metric.ball 0 R`. -/
theorem contDiffOn_one_nooGraphImmersion {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ContDiffOn ℝ 1 (nooGraphImmersion c₀ ρB z₀) (Metric.ball (0 : Plane2) R) := by
  have hfun : nooGraphImmersion c₀ ρB z₀ = fun x ↦
      x 0 • space3Vec 1 0 0 + x 1 • space3Vec 0 1 0 +
        nooCartesianHeight c₀ ρB z₀ x • space3Vec 0 0 1 := by
    ext x i
    fin_cases i <;> simp [nooGraphImmersion_def]
  rw [hfun]
  exact (((planeProjGH 0).contDiff.contDiffOn.smul contDiffOn_const).add
    ((planeProjGH 1).contDiff.contDiffOn.smul contDiffOn_const)).add
    ((contDiffOn_one_nooCartesianHeight hρB hq).smul contDiffOn_const)

/-- Exact differential action of `nooGraphImmersion` on `Metric.ball 0 R`: its first two ambient
coordinates preserve `v 0` and `v 1`. -/
theorem fderiv_nooGraphImmersion_apply {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hxR : ‖x‖ < R) (v : Plane2) :
    fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x v =
      space3Vec (v 0) (v 1) (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x v) := by
  have hu_diff : DifferentiableAt ℝ (nooCartesianHeight c₀ ρB z₀) x :=
    ((contDiffOn_one_nooCartesianHeight hρB hq).contDiffAt
      (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.mpr (by rwa [dist_zero_right])))).differentiableAt one_ne_zero
  have hfun : nooGraphImmersion c₀ ρB z₀ = fun y ↦
      planeProjGH 0 y • space3Vec 1 0 0 + planeProjGH 1 y • space3Vec 0 1 0 +
        nooCartesianHeight c₀ ρB z₀ y • space3Vec 0 0 1 := by
    ext y i
    fin_cases i <;> simp [nooGraphImmersion_def, planeProjGH_apply]
  have hfd : HasFDerivAt (nooGraphImmersion c₀ ρB z₀)
      ((planeProjGH 0).smulRight (space3Vec 1 0 0) +
        (planeProjGH 1).smulRight (space3Vec 0 1 0) +
        (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x).smulRight (space3Vec 0 0 1)) x := by
    rw [hfun]
    have h0 := ((planeProjGH 0).hasFDerivAt (x := x)).smul_const (space3Vec 1 0 0)
    have h1 := ((planeProjGH 1).hasFDerivAt (x := x)).smul_const (space3Vec 0 1 0)
    have h2 := hu_diff.hasFDerivAt.smul_const (space3Vec 0 0 1)
    convert (h0.add h1).add h2 using 1
  rw [hfd.fderiv]
  ext i
  fin_cases i <;> simp [planeProjGH_apply]

/-- Injectivity (full rank) of `d(nooGraphImmersion)` everywhere on `Metric.ball 0 R`
(`\eqref{eq:rank}`). -/
theorem fderiv_nooGraphImmersion_injective {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hxR : ‖x‖ < R) :
    Function.Injective (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x) := by
  intro v w hvw
  have h0 := congrArg (fun a : Space3 ↦ a 0) hvw
  have h1 := congrArg (fun a : Space3 ↦ a 1) hvw
  rw [fderiv_nooGraphImmersion_apply hρB hq hxR v,
    fderiv_nooGraphImmersion_apply hρB hq hxR w] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The differential of `nooGraphImmersion` has exact rank `2` everywhere on `Metric.ball 0 R`. -/
theorem finrank_range_fderiv_nooGraphImmersion_eq_two {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hxR : ‖x‖ < R) :
    Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x).toLinearMap) = 2 := by
  rw [LinearMap.finrank_range_of_inj (fderiv_nooGraphImmersion_injective hρB hq hxR)]
  exact finrank_euclideanSpace_fin

/-! ### Exact Hessian eigenvalues (`\eqref{eq:hess1}`--`\eqref{eq:hess2}`) and sharp bound -/

private lemma hasDerivAt_nooZPrimeDivR (c₀ : ℝ) {ρB r : ℝ} (hρB : 0 < ρB) (hr : 0 < r)
    (hqr : |nooQ c₀ ρB r| < 1) :
    HasDerivAt (nooZPrimeDivR c₀ ρB)
      ((nooZDoublePrime c₀ ρB r - nooZPrimeDivR c₀ ρB r) / r) r := by
  have hL := hasDerivAt_nooLog hρB hr
  have hq := hasDerivAt_nooQ c₀ hρB hr
  have hcos_pos : 0 < nooCosPsi c₀ ρB r := nooCosPsi_pos_of_abs_lt_one hqr
  have h1sub : 1 - nooQ c₀ ρB r ^ 2 ≠ 0 := by
    nlinarith [abs_lt.mp hqr]
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - nooQ c₀ ρB t ^ 2)
      (-(2 * nooQ c₀ ρB r * (c₀ * (nooLog ρB r + 1)))) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ nooQ c₀ ρB t ^ 2)
        ((2 : ℕ) * nooQ c₀ ρB r ^ (2 - 1) * (c₀ * (nooLog ρB r + 1))) r := hq.pow 2
    refine ((hasDerivAt_const r (1 : ℝ)).sub hpow).congr_deriv ?_
    simp
  have hcos_d : HasDerivAt (nooCosPsi c₀ ρB)
      (-(nooQ c₀ ρB r * (c₀ * (nooLog ρB r + 1))) / nooCosPsi c₀ ρB r) r := by
    have hfun : nooCosPsi c₀ ρB = fun t ↦ Real.sqrt (1 - nooQ c₀ ρB t ^ 2) :=
      funext (nooCosPsi_def c₀ ρB)
    rw [hfun]
    have hd := (Real.hasDerivAt_sqrt h1sub).comp r hsq
    refine hd.congr_deriv ?_
    dsimp only
    field_simp [hcos_pos.ne']
  have hnum : HasDerivAt (fun t : ℝ ↦ c₀ * nooLog ρB t) (c₀ * (1 / r)) r := hL.const_mul c₀
  have hdiv : HasDerivAt (nooZPrimeDivR c₀ ρB)
      (((c₀ * (1 / r)) * nooCosPsi c₀ ρB r -
        (c₀ * nooLog ρB r) *
          (-(nooQ c₀ ρB r * (c₀ * (nooLog ρB r + 1))) / nooCosPsi c₀ ρB r)) /
        nooCosPsi c₀ ρB r ^ 2) r := by
    have hfun : nooZPrimeDivR c₀ ρB = fun t ↦ (c₀ * nooLog ρB t) / nooCosPsi c₀ ρB t :=
      funext (nooZPrimeDivR_def c₀ ρB)
    rw [hfun]
    exact hnum.div hcos_d hcos_pos.ne'
  refine hdiv.congr_deriv ?_
  have hcos_sq : nooCosPsi c₀ ρB r ^ 2 = 1 - nooQ c₀ ρB r ^ 2 := by
    rw [nooCosPsi_def, Real.sq_sqrt (by nlinarith [abs_lt.mp hqr])]
  rw [nooZDoublePrime_def, nooZPrimeDivR_def]
  have hq_eq : nooQ c₀ ρB r = c₀ * r * nooLog ρB r := nooQ_def c₀ ρB r
  have hid :
      c₀ * nooCosPsi c₀ ρB r ^ 2 +
          r * c₀ ^ 2 * nooLog ρB r * nooQ c₀ ρB r * (nooLog ρB r + 1) =
        c₀ * (nooLog ρB r + 1) - c₀ * nooLog ρB r * nooCosPsi c₀ ρB r ^ 2 := by
    calc c₀ * nooCosPsi c₀ ρB r ^ 2 +
          r * c₀ ^ 2 * nooLog ρB r * nooQ c₀ ρB r * (nooLog ρB r + 1)
        = c₀ * (1 - nooQ c₀ ρB r ^ 2) + nooQ c₀ ρB r ^ 2 * c₀ * (nooLog ρB r + 1) := by
            rw [hcos_sq, hq_eq]; ring
      _ = c₀ * (nooLog ρB r + 1) - c₀ * nooLog ρB r * (1 - nooQ c₀ ρB r ^ 2) := by ring
      _ = c₀ * (nooLog ρB r + 1) - c₀ * nooLog ρB r * nooCosPsi c₀ ρB r ^ 2 := by rw [hcos_sq]
  field_simp [hr.ne', hcos_pos.ne']
  linarith [hid]

/-- Exact second Fréchet derivative (Hessian bilinear form) of `nooCartesianHeight` on the
punctured disk `0 < ‖x‖ < R`:
`D²u(x)(w, v) = (u_{rr} - u_r / r) * (⟨x, v⟩ ⟨x, w⟩ / ‖x‖²) + (u_r / r) * ⟨v, w⟩`. -/
theorem hasFDerivAt_fderiv_nooCartesianHeight {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx0 : x ≠ 0) (hxR : ‖x‖ < R)
    (v : Plane2) :
    HasFDerivAt (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y v)
      (((nooZDoublePrime c₀ ρB ‖x‖ - nooZPrimeDivR c₀ ρB ‖x‖) *
          (inner ℝ x v / ‖x‖ ^ 2)) • innerSL ℝ x +
        nooZPrimeDivR c₀ ρB ‖x‖ • innerSL ℝ v) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hqr := hq ‖x‖ ⟨hnx, hxR⟩
  have hr_deriv := (hasDerivAt_nooZPrimeDivR c₀ hρB hnx hqr).comp_hasFDerivAt x
    (hasFDerivAt_norm_plane2 hx0)
  have hinner_v : HasFDerivAt (fun y : Plane2 ↦ inner ℝ y v) (innerSL ℝ v) x := by
    have heq : (fun y : Plane2 ↦ inner ℝ y v) = innerSL ℝ v := by
      ext y; simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).hasFDerivAt
  have hprod := hr_deriv.mul hinner_v
  have hev : (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y v) =ᶠ[𝓝 x]
      fun y : Plane2 ↦ nooZPrimeDivR c₀ ρB ‖y‖ * inner ℝ y v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.mpr (by rwa [dist_zero_right]))] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact fderiv_nooCartesianHeight_apply hρB hq hy v
  refine (hprod.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hnx.ne']
  ring

/-- Tangential Hessian eigenvalue (`\eqref{eq:hess1}`, line 386): for any unit vector `e_θ`
orthogonal to `x`, `D²u(x)(e_θ, e_θ) = c₀ * L(‖x‖) / √(1 - q(‖x‖)²)`. -/
theorem hessian_nooCartesianHeight_tangential {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x eθ : Plane2} (hx0 : x ≠ 0) (hxR : ‖x‖ < R)
    (heθ_norm : ‖eθ‖ = 1) (heθ_orth : inner ℝ x eθ = 0) :
    fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y eθ) x eθ =
      c₀ * nooLog ρB ‖x‖ / Real.sqrt (1 - nooQ c₀ ρB ‖x‖ ^ 2) := by
  rw [(hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR eθ).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, heθ_orth,
    real_inner_self_eq_norm_sq, heθ_norm, one_pow, zero_div, mul_zero, zero_add,
    mul_one, nooZPrimeDivR_def, nooCosPsi_def]

/-- Radial Hessian eigenvalue (`\eqref{eq:hess2}`, line 387): for the unit radial vector
`e_r = ‖x‖⁻¹ • x`, `D²u(x)(e_r, e_r) = c₀ * (L(‖x‖) + 1) / (1 - q(‖x‖)²)^{3/2}`. -/
theorem hessian_nooCartesianHeight_radial {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx0 : x ≠ 0) (hxR : ‖x‖ < R) :
    let er : Plane2 := (‖x‖⁻¹) • x
    fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y er) x er =
      c₀ * (nooLog ρB ‖x‖ + 1) / (Real.sqrt (1 - nooQ c₀ ρB ‖x‖ ^ 2)) ^ 3 := by
  intro er
  rw [(hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR er).fderiv]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hir : inner ℝ x er = ‖x‖ := by
    dsimp [er]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnx]
  have hrr : inner ℝ er er = 1 := by
    dsimp [er]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    field_simp [hnx]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hir, hrr, mul_one,
    nooZDoublePrime_def, nooCosPsi_def]
  field_simp [hnx]
  ring

/-- Off-diagonal Hessian vanishing: `D²u(x)(e_r, e_θ) = 0`. -/
theorem hessian_nooCartesianHeight_offDiag {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x eθ : Plane2} (hx0 : x ≠ 0) (hxR : ‖x‖ < R)
    (heθ_orth : inner ℝ x eθ = 0) :
    let er : Plane2 := (‖x‖⁻¹) • x
    fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y eθ) x er = 0 := by
  intro er
  rw [(hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR eθ).fderiv]
  have hre : inner ℝ eθ er = 0 := by
    dsimp [er]
    rw [inner_smul_right, real_inner_comm, heθ_orth, mul_zero]
  simp [heθ_orth, hre]

/-- Positive lower bound `m₀ ≤ cos ψ(t)` on `[0, r₀]` for `0 < r₀ < R`. -/
theorem exists_cosPsi_pos_lowerBound {c₀ ρB R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ t ∈ Icc 0 r₀, m₀ ≤ nooCosPsi c₀ ρB t := by
  have hcont : ContinuousOn (nooCosPsi c₀ ρB) (Icc 0 r₀) :=
    (continuous_nooCosPsi c₀ hρB).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hr₀.le⟩ hcont
  have hm₀ : 0 < nooCosPsi c₀ ρB t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
    · simp
    · exact nooCosPsi_pos_of_abs_lt_one (hq t₀ ⟨ht0_pos, ht₀.2.trans_lt hr₀R⟩)
  exact ⟨nooCosPsi c₀ ρB t₀, hm₀, fun t ht ↦ hmin ht⟩

/-- Sharp Hessian logarithmic bound (line 389): on any subball `Metric.ball 0 r₀` (`0 < r₀ < R`),
`|D²u(x)(v, w)| ≤ C * (1 + |log ‖x‖|) * ‖v‖ * ‖w‖` for all `x ∈ Metric.ball 0 r₀ \ {0}`. -/
theorem exists_bound_hessian_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Plane2}, x ≠ 0 → ‖x‖ < r₀ → ∀ v w : Plane2,
      |fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y v) x w| ≤
        C * (1 + |Real.log ‖x‖|) * ‖v‖ * ‖w‖ := by
  obtain ⟨m₀, hm₀, hm₀_bd⟩ := exists_cosPsi_pos_lowerBound hρB hr₀ hr₀R hq
  let C₀ : ℝ := 3 * |c₀| * (1 + |Real.log ρB|) / m₀ ^ 3
  refine ⟨C₀, by positivity, fun {x} hx0 hxr₀ v w ↦ ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxR : ‖x‖ < R := hxr₀.trans hr₀R
  have hcos_ge : m₀ ≤ nooCosPsi c₀ ρB ‖x‖ := hm₀_bd ‖x‖ ⟨hnx.le, hxr₀.le⟩
  have hcos_le : nooCosPsi c₀ ρB ‖x‖ ≤ 1 := by
    rw [nooCosPsi_def]
    exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB ‖x‖)])
  have hlog_add : |nooLog ρB ‖x‖| ≤ |Real.log ‖x‖| + |Real.log ρB| := by
    rw [nooLog_eq_sub hρB.ne' hnx.ne']
    exact abs_sub _ _
  have hlog_le : |nooLog ρB ‖x‖| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|) := by
    have ha : 0 ≤ |Real.log ‖x‖| := abs_nonneg _
    have hb : 0 ≤ |Real.log ρB| := abs_nonneg _
    nlinarith
  have hlog1_le : |nooLog ρB ‖x‖ + 1| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|) := by
    have h1 : |nooLog ρB ‖x‖ + 1| ≤ |nooLog ρB ‖x‖| + 1 := by
      simpa using abs_add_le (nooLog ρB ‖x‖) 1
    have ha : 0 ≤ |Real.log ‖x‖| := abs_nonneg _
    have hb : 0 ≤ |Real.log ρB| := abs_nonneg _
    nlinarith
  have hm3 : m₀ ^ 3 ≤ nooCosPsi c₀ ρB ‖x‖ ^ 3 :=
    pow_le_pow_left₀ hm₀.le hcos_ge 3
  have hcos_ge_m3 : m₀ ^ 3 ≤ nooCosPsi c₀ ρB ‖x‖ := by
    have hm_sq : m₀ ^ 2 ≤ 1 := by nlinarith [hm₀.le, hcos_ge, hcos_le]
    nlinarith [hm₀.le, hcos_ge, hm_sq]
  have hu1 : |nooZPrimeDivR c₀ ρB ‖x‖| ≤
      |c₀| * (1 + |Real.log ρB|) / m₀ ^ 3 * (1 + |Real.log ‖x‖|) := by
    rw [nooZPrimeDivR_def, abs_div, abs_mul, abs_of_pos (hm₀.trans_le hcos_ge)]
    calc |c₀| * |nooLog ρB ‖x‖| / nooCosPsi c₀ ρB ‖x‖
        ≤ |c₀| * ((1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|)) / m₀ ^ 3 :=
          div_le_div₀ (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by positivity)))
            (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)) (pow_pos hm₀ 3) hcos_ge_m3
      _ = |c₀| * (1 + |Real.log ρB|) / m₀ ^ 3 * (1 + |Real.log ‖x‖|) := by ring
  have hu2 : |nooZDoublePrime c₀ ρB ‖x‖| ≤
      |c₀| * (1 + |Real.log ρB|) / m₀ ^ 3 * (1 + |Real.log ‖x‖|) := by
    rw [nooZDoublePrime_def, abs_div, abs_mul, abs_pow,
      abs_of_pos (hm₀.trans_le hcos_ge)]
    calc |c₀| * |nooLog ρB ‖x‖ + 1| / nooCosPsi c₀ ρB ‖x‖ ^ 3
        ≤ |c₀| * ((1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|)) / m₀ ^ 3 :=
          div_le_div₀ (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by positivity)))
            (mul_le_mul_of_nonneg_left hlog1_le (abs_nonneg _)) (pow_pos hm₀ 3) hm3
      _ = |c₀| * (1 + |Real.log ρB|) / m₀ ^ 3 * (1 + |Real.log ‖x‖|) := by ring
  rw [(hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR v).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hcs_v : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hcs_w : |inner ℝ x w| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
  have hcs_vw : |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have hterm1 : |inner ℝ x v / ‖x‖ ^ 2 * inner ℝ x w| ≤ ‖v‖ * ‖w‖ := by
    have hmul : |inner ℝ x v * inner ℝ x w| ≤ (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      rw [abs_mul]
      exact mul_le_mul hcs_v hcs_w (abs_nonneg _) (mul_nonneg hnx.le (norm_nonneg v))
    rw [div_mul_eq_mul_div, abs_div, abs_pow, abs_of_pos hnx]
    rw [div_le_iff₀ (sq_pos_of_pos hnx)]
    calc |inner ℝ x v * inner ℝ x w|
        ≤ ‖x‖ * ‖v‖ * (‖x‖ * ‖w‖) := hmul
      _ = ‖v‖ * ‖w‖ * ‖x‖ ^ 2 := by ring
  calc |(nooZDoublePrime c₀ ρB ‖x‖ - nooZPrimeDivR c₀ ρB ‖x‖) * (inner ℝ x v / ‖x‖ ^ 2) *
          inner ℝ x w + nooZPrimeDivR c₀ ρB ‖x‖ * inner ℝ v w|
      ≤ |(nooZDoublePrime c₀ ρB ‖x‖ - nooZPrimeDivR c₀ ρB ‖x‖) *
            (inner ℝ x v / ‖x‖ ^ 2 * inner ℝ x w)| +
          |nooZPrimeDivR c₀ ρB ‖x‖ * inner ℝ v w| := by
          rw [mul_assoc (nooZDoublePrime c₀ ρB ‖x‖ - nooZPrimeDivR c₀ ρB ‖x‖)]
          exact abs_add_le _ _
    _ = |nooZDoublePrime c₀ ρB ‖x‖ - nooZPrimeDivR c₀ ρB ‖x‖| *
            |inner ℝ x v / ‖x‖ ^ 2 * inner ℝ x w| +
          |nooZPrimeDivR c₀ ρB ‖x‖| * |inner ℝ v w| := by
          rw [abs_mul _ (inner ℝ x v / ‖x‖ ^ 2 * inner ℝ x w), abs_mul _ (inner ℝ v w)]
    _ ≤ (|nooZDoublePrime c₀ ρB ‖x‖| + |nooZPrimeDivR c₀ ρB ‖x‖|) * (‖v‖ * ‖w‖) +
          |nooZPrimeDivR c₀ ρB ‖x‖| * (‖v‖ * ‖w‖) :=
          add_le_add
            (mul_le_mul (abs_sub _ _) hterm1 (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hcs_vw (abs_nonneg _))
    _ = (|nooZDoublePrime c₀ ρB ‖x‖| + 2 * |nooZPrimeDivR c₀ ρB ‖x‖|) * (‖v‖ * ‖w‖) := by ring
    _ ≤ (3 * (|c₀| * (1 + |Real.log ρB|) / m₀ ^ 3 * (1 + |Real.log ‖x‖|))) * (‖v‖ * ‖w‖) := by
          refine mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C₀ * (1 + |Real.log ‖x‖|) * ‖v‖ * ‖w‖ := by dsimp [C₀]; ring

end Papers.arxiv_2609_28278
