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

public import Papers.arxiv_2609_28278.NooAreaMeasure
public import Mathlib.Analysis.Distribution.Distribution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Distributional Euler--Lagrange Residue and Lebesgue Decomposition

Formalization of Section 2.4 (`\label{sec:residue}`, Proposition 2.1) and Section 2.5.3
(`\eqref{eq:cannotcancel}`) of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile
as a Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Distributional operators (`\label{prop:distribution}`)**:
  `distLaplaceBeltramiTwoMeanCurvature`, `distLaplaceBeltramiTwoMeanCurvature_apply`,
  `distEulerLagrangeCH`, `distEulerLagrangeCH_apply`.
- **Proposition 2.1 (`\label{prop:distribution}`, `\eqref{eq:distlap}`--`\eqref{eq:distE}`)**:
  `integral_twoMeanCurvature_laplaceBeltrami_eq`, `distLaplaceBeltramiTwoMeanCurvature_eq`,
  `distEulerLagrangeCH_eq`.
- **Lebesgue-decomposition non-cancellation (`\eqref{eq:cannotcancel}`)**:
  `dirac_mutuallySingular_nooAreaMeasure`, `singular_coeff_eq_zero_of_delta_add_ofFun_eq_zero`,
  `area_volume_multipliers_cannot_cancel_residue`.

## Source correspondence

- Section 2.4 (`\label{sec:residue}`, lines 265–283): Proposition 2.1 (`\label{prop:distribution}`),
  `\eqref{eq:distlap}`, `\eqref{eq:distE}`.
- Section 2.5.3 (`lines 311–316, 357`): `\eqref{eq:cannotcancel}` and Lebesgue decomposition
  uniqueness.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### Weighted inverse metric coefficients and distributional operators -/

private noncomputable def nooWeightedInvMat (c₀ ρB : ℝ) (i j : Fin 2) (x : Plane2) : ℝ :=
  (if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0) -
    (c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 / nooCosPsi c₀ ρB ‖x‖) * (x i * x j)

private noncomputable def nooWeightedInvDiv (c₀ ρB : ℝ) (j : Fin 2) (x : Plane2) : ℝ :=
  -(c₀ ^ 2 * nooLog ρB ‖x‖ * (2 * nooLog ρB ‖x‖ + 1) / nooCosPsi c₀ ρB ‖x‖) * x j

private noncomputable def nooDistB0 (c₀ ρB : ℝ) (j : Fin 2) (x : Plane2) : ℝ :=
  c₀ * (2 * nooLog ρB ‖x‖ + 1) * nooWeightedInvDiv c₀ ρB j x

private noncomputable def nooDistB1 (c₀ ρB : ℝ) (i j : Fin 2) (x : Plane2) : ℝ :=
  c₀ * (2 * nooLog ρB ‖x‖ + 1) * nooWeightedInvMat c₀ ρB i j x

private noncomputable def coordCLM (i : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (x : Plane2) : coordCLM i x = x i := rfl

private lemma coordCLM_basis (i k : Fin 2) :
    coordCLM i (planeBasisVec k) = if k = i then 1 else 0 := by
  rw [coordCLM_apply, planeBasisVec_apply]; simp [eq_comm]

private lemma sum_fderiv_nooWeightedInvMat {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R)
    (j : Fin 2) :
    (∀ i : Fin 2, DifferentiableAt ℝ (nooWeightedInvMat c₀ ρB i j) x) ∧
      ∑ i : Fin 2, fderiv ℝ (nooWeightedInvMat c₀ ρB i j) x (planeBasisVec i) =
        nooWeightedInvDiv c₀ ρB j x := by
  let r := ‖x‖
  let L := nooLog ρB r
  let c := nooCosPsi c₀ ρB r
  have hr_pos : 0 < r := hx.1
  have hcos_pos : 0 < c := nooCosPsi_pos_of_abs_lt_one (hq r hx)
  have hcos_sq : c ^ 2 = 1 - nooQ c₀ ρB r ^ 2 := by
    dsimp only [c]; rw [nooCosPsi_def, Real.sq_sqrt]; nlinarith [abs_lt.mp (hq r hx)]
  have hq_sq : nooQ c₀ ρB r ^ 2 = c₀ ^ 2 * r ^ 2 * L ^ 2 := by rw [nooQ_def]; ring
  have hnorm_d : HasFDerivAt (fun y : Plane2 ↦ ‖y‖) ((r⁻¹) • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp hr_pos)
  have hq_d : HasDerivAt (nooQ c₀ ρB) (c₀ * (L + 1)) r := hasDerivAt_nooQ c₀ hρB hr_pos
  have hL_d : HasDerivAt (nooLog ρB) r⁻¹ r := by
    simpa [one_div] using hasDerivAt_nooLog hρB hr_pos
  have h1mq : HasDerivAt (fun t ↦ 1 - nooQ c₀ ρB t ^ 2)
      (-2 * nooQ c₀ ρB r * (c₀ * (L + 1))) r := by
    have hs := (hq_d.pow 2).const_sub 1
    refine hs.congr_deriv ?_; ring
  have hcos_d : HasDerivAt (nooCosPsi c₀ ρB)
      (-(nooQ c₀ ρB r * (c₀ * (L + 1))) / c) r := by
    have hsub_pos : 0 < 1 - nooQ c₀ ρB r ^ 2 := by nlinarith [abs_lt.mp (hq r hx)]
    have hs := h1mq.sqrt hsub_pos.ne'
    have hfn : (fun t ↦ Real.sqrt (1 - nooQ c₀ ρB t ^ 2)) = nooCosPsi c₀ ρB :=
      funext fun t ↦ (nooCosPsi_def c₀ ρB t).symm
    rw [hfn] at hs
    refine hs.congr_deriv ?_
    dsimp only [c]
    rw [nooCosPsi_def]
    field_simp [hcos_pos.ne']
  have hinvCos_d : HasDerivAt (fun t ↦ 1 / nooCosPsi c₀ ρB t)
      (c₀ ^ 2 * r * L * (L + 1) / c ^ 3) r := by
    have hi := hcos_d.inv hcos_pos.ne'
    have hfn : (nooCosPsi c₀ ρB)⁻¹ = fun t ↦ 1 / nooCosPsi c₀ ρB t := by
      ext t; simp [one_div]
    rw [hfn] at hi
    refine hi.congr_deriv ?_
    dsimp only [c, L]
    rw [nooQ_def]
    field_simp [hcos_pos.ne']
  have hoff_d : HasDerivAt (fun t ↦ c₀ ^ 2 * nooLog ρB t ^ 2 / nooCosPsi c₀ ρB t)
      (2 * c₀ ^ 2 * L / (r * c) + c₀ ^ 4 * r * L ^ 3 * (L + 1) / c ^ 3) r := by
    have hnum := (hL_d.pow 2).const_mul (c₀ ^ 2)
    have hmul := hnum.mul hinvCos_d
    have hfn : ((fun y ↦ c₀ ^ 2 * (nooLog ρB ^ 2) y) * fun t ↦ 1 / nooCosPsi c₀ ρB t) =
        fun t ↦ c₀ ^ 2 * nooLog ρB t ^ 2 / nooCosPsi c₀ ρB t := by
      ext t; simp [Pi.mul_apply, div_eq_mul_inv]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    dsimp only [L, c]
    simp only [Pi.pow_apply]
    field_simp [hr_pos.ne', hcos_pos.ne']
    ring
  have h1c_fderiv : HasFDerivAt (fun y : Plane2 ↦ 1 / nooCosPsi c₀ ρB ‖y‖)
      ((c₀ ^ 2 * L * (L + 1) / c ^ 3) • innerSL ℝ x) x := by
    have hc := hinvCos_d.comp_hasFDerivAt x hnorm_d
    refine hc.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hr_pos.ne', hcos_pos.ne']
  have hoff_fderiv : HasFDerivAt (fun y : Plane2 ↦ c₀ ^ 2 * nooLog ρB ‖y‖ ^ 2 / nooCosPsi c₀ ρB ‖y‖)
      ((2 * c₀ ^ 2 * L / (r ^ 2 * c) + c₀ ^ 4 * L ^ 3 * (L + 1) / c ^ 3) • innerSL ℝ x) x := by
    have hc := hoff_d.comp_hasFDerivAt x hnorm_d
    refine hc.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hr_pos.ne', hcos_pos.ne']
  have hcomp_deriv : ∀ i : Fin 2, HasFDerivAt (nooWeightedInvMat c₀ ρB i j)
      ((if i = j then (c₀ ^ 2 * L * (L + 1) / c ^ 3) • innerSL ℝ x else 0) -
        ((x i * x j) •
          ((2 * c₀ ^ 2 * L / (r ^ 2 * c) + c₀ ^ 4 * L ^ 3 * (L + 1) / c ^ 3) • innerSL ℝ x) +
          (c₀ ^ 2 * L ^ 2 / c) • (x i • coordCLM j + x j • coordCLM i))) x := by
    intro i
    have hdiag : HasFDerivAt (fun y : Plane2 ↦ if i = j then 1 / nooCosPsi c₀ ρB ‖y‖ else 0)
        (if i = j then (c₀ ^ 2 * L * (L + 1) / c ^ 3) • innerSL ℝ x else 0) x := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact h1c_fderiv
      · simp only [hij, ↓reduceIte]; exact hasFDerivAt_const 0 x
    have hprod_x : HasFDerivAt (fun y : Plane2 ↦ y i * y j)
        (x i • coordCLM j + x j • coordCLM i) x := by
      have hi : HasFDerivAt (coordCLM i) (coordCLM i) x := (coordCLM i).hasFDerivAt
      have hj : HasFDerivAt (coordCLM j) (coordCLM j) x := (coordCLM j).hasFDerivAt
      simpa [coordCLM_apply, smul_comm] using hi.fun_mul hj
    have hoff_m := hoff_fderiv.mul hprod_x
    have heq : nooWeightedInvMat c₀ ρB i j =
        (fun y ↦ if i = j then 1 / nooCosPsi c₀ ρB ‖y‖ else 0) -
        (fun y ↦ (c₀ ^ 2 * nooLog ρB ‖y‖ ^ 2 / nooCosPsi c₀ ρB ‖y‖) * (y i * y j)) :=
      funext fun y ↦ rfl
    rw [heq]
    refine (hdiag.sub hoff_m).congr_fderiv ?_
    ext w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  refine ⟨fun i ↦ (hcomp_deriv i).differentiableAt, ?_⟩
  have hir : ∀ i : Fin 2, inner ℝ x (planeBasisVec i) = x i := fun i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      simp [planeBasisVec_apply]
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  rw [Fin.sum_univ_two, (hcomp_deriv 0).fderiv, (hcomp_deriv 1).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hir,
    coordCLM_basis]
  have hc_sq : c ^ 2 = 1 - c₀ ^ 2 * r ^ 2 * L ^ 2 := by rw [hcos_sq, hq_sq]
  have hx_01 : x 0 ^ 2 = r ^ 2 - x 1 ^ 2 := by linarith
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, mul_one, zero_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, hir, zero_add, nooWeightedInvDiv]
  · change _ = -(c₀ ^ 2 * L * (2 * L + 1) / c) * x 0
    field_simp [hr_pos.ne', hcos_pos.ne']
    rw [hx_01, hc_sq]
    ring
  · change _ = -(c₀ ^ 2 * L * (2 * L + 1) / c) * x 1
    field_simp [hr_pos.ne', hcos_pos.ne']
    rw [hx_01, hc_sq]
    ring

private lemma nooGraphImmersion_laplaceBeltrami_mul_areaDensity {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R)
    (φ : Plane2 → ℝ) (hφ : ContDiff ℝ 2 φ) :
    let X := nooGraphImmersion c₀ ρB z₀
    immersionLaplaceBeltrami X φ x * areaDensity X x =
      ∑ j : Fin 2, nooWeightedInvDiv c₀ ρB j x * fderiv ℝ φ x (planeBasisVec j) +
      ∑ i : Fin 2, ∑ j : Fin 2, nooWeightedInvMat c₀ ρB i j x *
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) := by
  intro X
  let U : Set Plane2 := {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hρ_ne : areaDensity X x ≠ 0 := nooGraphImmersion_areaDensity_ne_zero hρB hq hx.2
  have hmat_diff : ∀ j i : Fin 2, DifferentiableAt ℝ (nooWeightedInvMat c₀ ρB i j) x := fun j ↦
    (sum_fderiv_nooWeightedInvMat hρB hq hx j).1
  have hprod_deriv : ∀ i j : Fin 2,
      fderiv ℝ (fun y ↦ nooWeightedInvMat c₀ ρB i j y * fderiv ℝ φ y (planeBasisVec j)) x
          (planeBasisVec i) =
        fderiv ℝ (nooWeightedInvMat c₀ ρB i j) x (planeBasisVec i) *
          fderiv ℝ φ x (planeBasisVec j) +
        nooWeightedInvMat c₀ ρB i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) := fun i j ↦ by
    have hdφ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x :=
      ((hφ.contDiffAt.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have hm := (hmat_diff j i).hasFDerivAt.mul hdφ.hasFDerivAt
    rw [show (fun y ↦ nooWeightedInvMat c₀ ρB i j y * fderiv ℝ φ y (planeBasisVec j)) =
        nooWeightedInvMat c₀ ρB i j * fun y ↦ fderiv ℝ φ y (planeBasisVec j) from rfl, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hflux_eq : ∀ i : Fin 2,
      (fun y ↦ areaDensity X y *
          ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ φ y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ ∑ j : Fin 2, nooWeightedInvMat c₀ ρB i j y * fderiv ℝ φ y (planeBasisVec j) := by
    intro i
    filter_upwards [hU_open.mem_nhds hx] with y hy
    have hm := nooGraphImmersion_areaDensity_smul_inv_metric (z₀ := z₀) hρB hq hy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hm
    change areaDensity X y * (immersionMetric X y)⁻¹ i j = nooWeightedInvMat c₀ ρB i j y at hij
    rw [← hij]; ring
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ areaDensity X y *
          ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ φ y (planeBasisVec j)) x
          (planeBasisVec i) =
        ∑ j : Fin 2,
          (fderiv ℝ (nooWeightedInvMat c₀ ρB i j) x (planeBasisVec i) *
              fderiv ℝ φ x (planeBasisVec j) +
            nooWeightedInvMat c₀ ρB i j x *
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i)) := fun i ↦ by
    have hd_term : ∀ j : Fin 2,
        DifferentiableAt ℝ (fun y ↦ nooWeightedInvMat c₀ ρB i j y * fderiv ℝ φ y (planeBasisVec j))
          x := fun j ↦ by
      have hdφ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x :=
        ((hφ.contDiffAt.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt
          one_ne_zero
      exact (hmat_diff j i).mul hdφ
    rw [(hflux_eq i).fderiv_eq]
    simp_rw [Fin.sum_univ_two]
    rw [((hd_term 0).hasFDerivAt.fun_add (hd_term 1).hasFDerivAt).fderiv, add_apply,
      hprod_deriv i 0, hprod_deriv i 1]
  rw [immersionLaplaceBeltrami_def]
  have hcancel : (areaDensity X x)⁻¹ * (∑ i : Fin 2, fderiv ℝ (fun y ↦ areaDensity X y *
      ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ φ y (planeBasisVec j)) x
      (planeBasisVec i)) * areaDensity X x =
      ∑ i : Fin 2, fderiv ℝ (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ φ y (planeBasisVec j)) x
        (planeBasisVec i) := by
    field_simp [hρ_ne]
  rw [hcancel]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, (sum_fderiv_nooWeightedInvMat hρB hq hx j).2]

private lemma locallyIntegrableOn_nooDistB0 {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (j : Fin 2) :
    LocallyIntegrableOn (nooDistB0 c₀ ρB j) Ω volume := by
  have hm : Measurable (nooDistB0 c₀ ρB j) := by
    have hf : nooDistB0 c₀ ρB j = fun x ↦ c₀ * (2 * nooLog ρB ‖x‖ + 1) *
        (-(c₀ ^ 2 * nooLog ρB ‖x‖ * (2 * nooLog ρB ‖x‖ + 1) / nooCosPsi c₀ ρB ‖x‖) * x j) :=
      rfl
    rw [hf]
    simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
    measurability
  refine locallyIntegrableOn_of_abs_le_log_pow (q := 3) (by norm_num) hΩ hm fun r₀ hr₀ ↦ ?_
  have hr₀_pos : 0 < r₀ := hr₀.1
  obtain ⟨m, hm_pos, hm_bd⟩ := cosPsi_bounds_on_ball hρB hr₀.1 hr₀.2 hq
  let M := 1 + |Real.log ρB|
  let C := |c₀| ^ 3 * (2 * M + 1) ^ 2 * M * r₀ / m
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hx_norm : ‖x‖ ≤ r₀ := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  have hcos : m ≤ nooCosPsi c₀ ρB ‖x‖ := (hm_bd x hx).1
  have hx_j : |x j| ≤ r₀ := (PiLp.norm_apply_le x j).trans hx_norm
  have hL := abs_nooLog_le ρB x
  have h1 : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
  have h2L : |2 * nooLog ρB ‖x‖ + 1| ≤ (2 * M + 1) * (1 + |Real.log ‖x‖|) := by
    calc |2 * nooLog ρB ‖x‖ + 1| ≤ 2 * |nooLog ρB ‖x‖| + 1 := by
          simpa [abs_mul] using abs_add_le (2 * nooLog ρB ‖x‖) 1
      _ ≤ 2 * (M * (1 + |Real.log ‖x‖|)) + 1 * (1 + |Real.log ‖x‖|) := by
          gcongr; simp [h1]
      _ = (2 * M + 1) * (1 + |Real.log ‖x‖|) := by ring
  dsimp only [nooDistB0, nooWeightedInvDiv]
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (hm_pos.trans_le hcos),
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c₀)]
  have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := hm_pos.trans_le hcos
  have hdiv : c₀ ^ 2 * |nooLog ρB ‖x‖| * |2 * nooLog ρB ‖x‖ + 1| / nooCosPsi c₀ ρB ‖x‖ ≤
      c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) / m :=
    div_le_div₀ (by positivity) (by gcongr) hm_pos hcos
  have hmul_r : c₀ ^ 2 * |nooLog ρB ‖x‖| * |2 * nooLog ρB ‖x‖ + 1| / nooCosPsi c₀ ρB ‖x‖ * |x j| ≤
      (c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) / m) * r₀ :=
    mul_le_mul hdiv hx_j (abs_nonneg _) (by positivity)
  have hfull : |c₀| * |2 * nooLog ρB ‖x‖ + 1| *
        (c₀ ^ 2 * |nooLog ρB ‖x‖| * |2 * nooLog ρB ‖x‖ + 1| / nooCosPsi c₀ ρB ‖x‖ * |x j|) ≤
      |c₀| * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) *
        ((c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) / m) * r₀) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2L (abs_nonneg _)) hmul_r (by positivity) (by positivity)
  have hc3 : |c₀| * c₀ ^ 2 = |c₀| ^ 3 := by rw [← sq_abs c₀]; ring
  refine hfull.trans_eq ?_
  dsimp only [C]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |c₀| * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) *
        (c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) / m * r₀)
      = (|c₀| * c₀ ^ 2) * (2 * M + 1) ^ 2 * M * r₀ / m * (1 + |Real.log ‖x‖|) ^ 3 := by ring
    _ = |c₀| ^ 3 * (2 * M + 1) ^ 2 * M * r₀ / m * (1 + |Real.log ‖x‖|) ^ 3 := by rw [hc3]

private lemma locallyIntegrableOn_nooDistB1 {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (i j : Fin 2) :
    LocallyIntegrableOn (nooDistB1 c₀ ρB i j) Ω volume := by
  have hm : Measurable (nooDistB1 c₀ ρB i j) := by
    have hf : nooDistB1 c₀ ρB i j = fun x ↦ c₀ * (2 * nooLog ρB ‖x‖ + 1) *
        ((if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0) -
          (c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 / nooCosPsi c₀ ρB ‖x‖) * (x i * x j)) := rfl
    rw [hf]
    simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
    measurability
  refine locallyIntegrableOn_of_abs_le_log_pow (q := 3) (by norm_num) hΩ hm fun r₀ hr₀ ↦ ?_
  have hr₀_pos : 0 < r₀ := hr₀.1
  obtain ⟨m, hm_pos, hm_bd⟩ := cosPsi_bounds_on_ball hρB hr₀.1 hr₀.2 hq
  let M := 1 + |Real.log ρB|
  let C := |c₀| * (2 * M + 1) * ((1 + c₀ ^ 2 * M ^ 2 * r₀ ^ 2) / m)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hx_norm : ‖x‖ ≤ r₀ := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  have hcos : m ≤ nooCosPsi c₀ ρB ‖x‖ := (hm_bd x hx).1
  have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := hm_pos.trans_le hcos
  have hx_i : |x i| ≤ r₀ := (PiLp.norm_apply_le x i).trans hx_norm
  have hx_j : |x j| ≤ r₀ := (PiLp.norm_apply_le x j).trans hx_norm
  have hL := abs_nooLog_le ρB x
  have h1 : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
  have h2L : |2 * nooLog ρB ‖x‖ + 1| ≤ (2 * M + 1) * (1 + |Real.log ‖x‖|) := by
    calc |2 * nooLog ρB ‖x‖ + 1| ≤ 2 * |nooLog ρB ‖x‖| + 1 := by
          simpa [abs_mul] using abs_add_le (2 * nooLog ρB ‖x‖) 1
      _ ≤ 2 * (M * (1 + |Real.log ‖x‖|)) + 1 * (1 + |Real.log ‖x‖|) := by
          gcongr; simp [h1]
      _ = (2 * M + 1) * (1 + |Real.log ‖x‖|) := by ring
  have hmat : |nooWeightedInvMat c₀ ρB i j x| ≤
      ((1 + c₀ ^ 2 * M ^ 2 * r₀ ^ 2) / m) * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by
    dsimp only [nooWeightedInvMat]
    have hdiag : |(if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0)| ≤ 1 / m := by
      split_ifs
      · rw [abs_of_pos (div_pos zero_lt_one hcos_pos)]
        exact div_le_div_of_nonneg_left zero_le_one hm_pos hcos
      · rw [abs_zero]; exact div_nonneg zero_le_one hm_pos.le
    have hoff : |(c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 / nooCosPsi c₀ ρB ‖x‖) * (x i * x j)| ≤
        (c₀ ^ 2 * M ^ 2 * r₀ ^ 2 / m) * (1 + |Real.log ‖x‖|) ^ 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hcos_pos, abs_of_nonneg (sq_nonneg c₀),
        abs_pow, abs_mul]
      have hdiv : c₀ ^ 2 * |nooLog ρB ‖x‖| ^ 2 / nooCosPsi c₀ ρB ‖x‖ ≤
          c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) ^ 2 / m :=
        div_le_div₀ (by positivity) (by gcongr) hm_pos hcos
      calc c₀ ^ 2 * |nooLog ρB ‖x‖| ^ 2 / nooCosPsi c₀ ρB ‖x‖ * (|x i| * |x j|)
          ≤ (c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) ^ 2 / m) * (r₀ * r₀) := by gcongr
        _ = (c₀ ^ 2 * M ^ 2 * r₀ ^ 2 / m) * (1 + |Real.log ‖x‖|) ^ 2 := by ring
    have hdiag2 : |(if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0)| ≤
        1 / m * (1 + |Real.log ‖x‖|) ^ 2 :=
      hdiag.trans (le_mul_of_one_le_right (div_nonneg zero_le_one hm_pos.le) (one_le_pow₀ h1))
    calc |nooWeightedInvMat c₀ ρB i j x|
        ≤ |(if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0)| +
            |(c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 / nooCosPsi c₀ ρB ‖x‖) * (x i * x j)| := abs_sub _ _
      _ ≤ 1 / m * (1 + |Real.log ‖x‖|) ^ 2 +
            (c₀ ^ 2 * M ^ 2 * r₀ ^ 2 / m) * (1 + |Real.log ‖x‖|) ^ 2 := add_le_add hdiag2 hoff
      _ = ((1 + c₀ ^ 2 * M ^ 2 * r₀ ^ 2) / m) * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; ring
  dsimp only [nooDistB1]
  rw [abs_mul, abs_mul]
  calc |c₀| * |2 * nooLog ρB ‖x‖ + 1| * |nooWeightedInvMat c₀ ρB i j x|
      ≤ |c₀| * ((2 * M + 1) * (1 + |Real.log ‖x‖|)) *
          (((1 + c₀ ^ 2 * M ^ 2 * r₀ ^ 2) / m) * (1 + |Real.log ‖x‖|) ^ (2 : ℝ)) := by gcongr
    _ = C * (1 + |Real.log ‖x‖|) ^ (3 : ℝ) := by
        dsimp only [C]
        rw [Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring

/-- Distributional Laplace--Beltrami operator `Δ_g(2H) ∈ 𝓓'(Ω, ℝ)` acting via weak adjoint
pairing against test functions `φ ∈ 𝓓(Ω, ℝ)`: `⟨Δ_g(2H), φ⟩ = ∫_Ω 2H Δ_g φ dA`. -/
noncomputable def distLaplaceBeltramiTwoMeanCurvature (c₀ ρB : ℝ) (Ω : Opens Plane2) :
    𝓓'(Ω, ℝ) :=
  ∑ j : Fin 2,
    -Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (planeBasisVec j)
      (Distribution.ofFun Ω (nooDistB0 c₀ ρB j) volume ⊤) +
  ∑ i : Fin 2, ∑ j : Fin 2,
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (planeBasisVec j)
      (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (planeBasisVec i)
        (Distribution.ofFun Ω (nooDistB1 c₀ ρB i j) volume ⊤))

/-- Distributional Canham--Helfrich operator
`E_CH = Δ_g(2H) + (2H - c₀)(2H² - 2K + c₀ H) ∈ 𝓓'(Ω, ℝ)` with respect to `nooAreaMeasure`. -/
noncomputable def distEulerLagrangeCH (c₀ ρB z₀ : ℝ) (Ω : Opens Plane2) : 𝓓'(Ω, ℝ) :=
  let X := nooGraphImmersion c₀ ρB z₀
  distLaplaceBeltramiTwoMeanCurvature c₀ ρB Ω +
    Distribution.ofFun Ω
      (fun x ↦ (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x))
      (nooAreaMeasure c₀ ρB Ω) ⊤

private lemma testFun_lineDeriv_eq (Ω : Opens Plane2) (φ : 𝓓(Ω, ℝ)) (v : Plane2) :
    (TestFunction.lineDerivCLM ℝ (k := ⊤) v φ : Plane2 → ℝ) = fun x ↦ fderiv ℝ φ x v := by
  ext x
  rw [TestFunction.lineDerivCLM_apply_of_le (k := ⊤) (hk := le_top),
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]

private lemma integrable_testFun_mul {Ω : Opens Plane2} {b : Plane2 → ℝ}
    (hb : LocallyIntegrableOn b Ω volume) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (ψ : Plane2 → ℝ) x * b x) volume := by
  have hK := hb.integrableOn_compact_subset ψ.tsupport_subset ψ.hasCompactSupport.isCompact
  have hcont : Continuous (fun x ↦ (ψ : Plane2 → ℝ) x) := ψ.contDiff.continuous
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support ψ.hasCompactSupport
  have hbd_K : IntegrableOn (fun x ↦ ψ x * b x) (tsupport (ψ : Plane2 → ℝ)) := by
    refine (hK.norm.const_mul C).mono' (hcont.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x) (abs_nonneg _)
  have hfn : (fun x ↦ ψ x * b x) = (tsupport (ψ : Plane2 → ℝ)).indicator (fun x ↦ ψ x * b x) := by
    ext x
    by_cases hx : x ∈ tsupport (ψ : Plane2 → ℝ)
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [hfn, integrable_indicator_iff ψ.hasCompactSupport.isClosed.measurableSet]
  exact hbd_K

private lemma integrable_sum_fin2 {f : Fin 2 → Plane2 → ℝ} (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x ↦ ∑ i : Fin 2, f i x) := by
  simp_rw [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private lemma integral_sum_fin2 {f : Fin 2 → Plane2 → ℝ} (hf : ∀ i, Integrable (f i)) :
    ∑ i : Fin 2, ∫ x, f i x = ∫ x, ∑ i : Fin 2, f i x := by
  simp_rw [Fin.sum_univ_two]
  exact (integral_add (hf 0) (hf 1)).symm

private lemma integrableOn_twoMeanCurvature_laplaceBeltrami {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (φ : 𝓓(Ω, ℝ)) :
    let X := nooGraphImmersion c₀ ρB z₀
    IntegrableOn
      (fun x ↦ twoMeanCurvature X x * immersionLaplaceBeltrami X φ x * areaDensity X x)
      (Ω : Set Plane2) := by
  intro X
  have hb0 := locallyIntegrableOn_nooDistB0 (c₀ := c₀) (ρB := ρB) hρB hq hΩ
  have hb1 := locallyIntegrableOn_nooDistB1 (c₀ := c₀) (ρB := ρB) hρB hq hΩ
  have h0 : ∀ j : Fin 2, Integrable (fun x ↦
      fderiv ℝ φ x (planeBasisVec j) * nooDistB0 c₀ ρB j x) := fun j ↦ by
    simpa only [testFun_lineDeriv_eq] using
      integrable_testFun_mul (hb0 j) (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ)
  have h1 : ∀ i j : Fin 2, Integrable (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
        nooDistB1 c₀ ρB i j x) := fun i j ↦ by
    have heq : (fun x ↦ (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec i)
          (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ) : Plane2 → ℝ) x *
          nooDistB1 c₀ ρB i j x) =
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
          nooDistB1 c₀ ρB i j x := by
      ext x
      rw [testFun_lineDeriv_eq Ω _ (planeBasisVec i), testFun_lineDeriv_eq Ω φ (planeBasisVec j)]
    rw [← heq]
    exact integrable_testFun_mul (hb1 i j)
      (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec i)
        (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ))
  have hint_sum : Integrable (fun x ↦
      ∑ j : Fin 2, fderiv ℝ φ x (planeBasisVec j) * nooDistB0 c₀ ρB j x +
      ∑ i : Fin 2, ∑ j : Fin 2,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
          nooDistB1 c₀ ρB i j x) :=
    (integrable_sum_fin2 h0).add (integrable_sum_fin2 fun i ↦ integrable_sum_fin2 (h1 i))
  have hsub_meas : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  rw [IntegrableOn, ← Measure.restrict_congr_set hsub_meas]
  refine hint_sum.integrableOn.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
    ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1⟩
  rw [mul_assoc, nooGraphImmersion_laplaceBeltrami_mul_areaDensity (z₀ := z₀) hρB hq hx_p φ
    (φ.contDiff.of_le (by simp)),
    nooGraphImmersion_twoMeanCurvature_eq hρB hq hx_p, mul_add]
  simp only [nooDistB0, nooDistB1, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pairing formula for `distLaplaceBeltramiTwoMeanCurvature c₀ ρB Ω` on test functions
`φ : 𝓓(Ω, ℝ)`. -/
theorem distLaplaceBeltramiTwoMeanCurvature_apply {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (φ : 𝓓(Ω, ℝ)) :
    let X := nooGraphImmersion c₀ ρB z₀
    distLaplaceBeltramiTwoMeanCurvature c₀ ρB Ω φ =
      ∫ x in (Ω : Set Plane2),
        twoMeanCurvature X x * immersionLaplaceBeltrami X φ x * areaDensity X x := by
  intro X
  have hb0 := locallyIntegrableOn_nooDistB0 (c₀ := c₀) (ρB := ρB) hρB hq hΩ
  have hb1 := locallyIntegrableOn_nooDistB1 (c₀ := c₀) (ρB := ρB) hρB hq hΩ
  have hint0 : ∀ j : Fin 2, Integrable (fun x ↦
      fderiv ℝ φ x (planeBasisVec j) * nooDistB0 c₀ ρB j x) := fun j ↦ by
    simpa only [testFun_lineDeriv_eq] using
      integrable_testFun_mul (hb0 j) (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ)
  have hint1 : ∀ i j : Fin 2, Integrable (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
        nooDistB1 c₀ ρB i j x) := fun i j ↦ by
    have heq : (fun x ↦ (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec i)
          (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ) : Plane2 → ℝ) x *
          nooDistB1 c₀ ρB i j x) =
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
          nooDistB1 c₀ ρB i j x := by
      ext x
      rw [testFun_lineDeriv_eq Ω _ (planeBasisVec i), testFun_lineDeriv_eq Ω φ (planeBasisVec j)]
    rw [← heq]
    exact integrable_testFun_mul (hb1 i j)
      (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec i)
        (TestFunction.lineDerivCLM ℝ (k := ⊤) (planeBasisVec j) φ))
  have heval : distLaplaceBeltramiTwoMeanCurvature c₀ ρB Ω φ =
      ∫ x, (∑ j : Fin 2, fderiv ℝ φ x (planeBasisVec j) * nooDistB0 c₀ ρB j x +
        ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
            nooDistB1 c₀ ρB i j x) := by
    dsimp only [distLaplaceBeltramiTwoMeanCurvature]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, neg_apply,
      Distribution.lineDerivCLM_apply, neg_neg, Distribution.ofFun_apply (hb0 _),
      Distribution.ofFun_apply (hb1 _ _), smul_eq_mul]
    simp_rw [testFun_lineDeriv_eq]
    rw [integral_sum_fin2 hint0]
    have hsum1 : ∑ i : Fin 2, ∑ j : Fin 2, ∫ x,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
            nooDistB1 c₀ ρB i j x =
        ∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
            nooDistB1 c₀ ρB i j x := by
      simp_rw [integral_sum_fin2 (hint1 _)]
      exact integral_sum_fin2 fun i ↦ integrable_sum_fin2 (hint1 i)
    rw [hsum1, ← integral_add (integrable_sum_fin2 hint0)
      (integrable_sum_fin2 fun i ↦ integrable_sum_fin2 (hint1 i))]
  rw [heval]
  have hcomp_zero : ∀ x ∉ (Ω : Set Plane2),
      (∑ j : Fin 2, fderiv ℝ φ x (planeBasisVec j) * nooDistB0 c₀ ρB j x +
        ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) *
            nooDistB1 c₀ ρB i j x) = 0 := fun x hxΩ ↦ by
    have hnot : x ∉ tsupport (φ : Plane2 → ℝ) := fun hm ↦ hxΩ (φ.tsupport_subset hm)
    have hφ0 : (φ : Plane2 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd1 : ∀ j, fderiv ℝ φ x (planeBasisVec j) = 0 := fun j ↦ by rw [hφ0.fderiv_eq]; simp
    have hfd2 : ∀ i j, fderiv ℝ (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) x (planeBasisVec i) = 0 :=
      fun i j ↦ by
      have hev : (fun y ↦ fderiv ℝ φ y (planeBasisVec j)) =ᶠ[𝓝 x] 0 :=
        hφ0.eventuallyEq_nhds.mono fun y hy ↦ by simp [hy.fderiv_eq]
      rw [hev.fderiv_eq]; simp
    simp [hfd1, hfd2]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero]
  have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  rw [← Measure.restrict_congr_set hset]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
    ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1⟩
  rw [mul_assoc, nooGraphImmersion_laplaceBeltrami_mul_areaDensity (z₀ := z₀) hρB hq hx_p φ
    (φ.contDiff.of_le (by simp)),
    nooGraphImmersion_twoMeanCurvature_eq hρB hq hx_p, mul_add]
  simp only [nooDistB0, nooDistB1, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pairing formula for `distEulerLagrangeCH c₀ ρB z₀ Ω` on test functions `φ : 𝓓(Ω, ℝ)`. -/
theorem distEulerLagrangeCH_apply {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (φ : 𝓓(Ω, ℝ)) :
    let X := nooGraphImmersion c₀ ρB z₀
    distEulerLagrangeCH c₀ ρB z₀ Ω φ =
      (∫ x in (Ω : Set Plane2),
        twoMeanCurvature X x * immersionLaplaceBeltrami X φ x * areaDensity X x) +
      ∫ x in (Ω : Set Plane2),
        ((twoMeanCurvature X x - c₀) *
          (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x)) *
          φ x * areaDensity X x := by
  intro X
  have hnl := locallyIntegrableOn_nonlinTerm_nooAreaMeasure (z₀ := z₀) hρB hq hΩ
  dsimp only [distEulerLagrangeCH]
  rw [add_apply, distLaplaceBeltramiTwoMeanCurvature_apply (z₀ := z₀) hρB hq hΩ,
    Distribution.ofFun_apply hnl, integral_nooAreaMeasure (z₀ := z₀) hρB hq hΩ]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [smul_eq_mul]; ring

private lemma integrableOn_gaussCurvature_testFun {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (φ : 𝓓(Ω, ℝ)) :
    let X := nooGraphImmersion c₀ ρB z₀
    IntegrableOn (fun x ↦ (-2 * c₀ * gaussCurvature X x) * φ x * areaDensity X x)
      (Ω : Set Plane2) := by
  intro X
  let g : Plane2 → ℝ := fun x ↦
    (-2 * c₀ * (c₀ ^ 2 * nooLog ρB ‖x‖ * (nooLog ρB ‖x‖ + 1))) * φ x / nooCosPsi c₀ ρB ‖x‖
  have hg_meas : Measurable g := by
    have hc : Measurable (φ : Plane2 → ℝ) := φ.contDiff.continuous.measurable
    dsimp only [g]
    simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
    measurability
  obtain ⟨Cφ, hCφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hCφ_nn : 0 ≤ Cφ := (norm_nonneg (φ 0)).trans (hCφ 0)
  have hg_loc : LocallyIntegrableOn g Ω volume := by
    refine locallyIntegrableOn_of_abs_le_log_pow (q := 2) (by norm_num) hΩ hg_meas fun r₀ hr₀ ↦ ?_
    obtain ⟨m, hm_pos, hm_bd⟩ := cosPsi_bounds_on_ball hρB hr₀.1 hr₀.2 hq
    let M := 1 + |Real.log ρB|
    let C := 2 * |c₀| ^ 3 * M * (M + 1) * Cφ / m
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hcos : m ≤ nooCosPsi c₀ ρB ‖x‖ := (hm_bd x hx).1
    have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := hm_pos.trans_le hcos
    have hL := abs_nooLog_le ρB x
    have h1 : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
    have hL1 : |nooLog ρB ‖x‖ + 1| ≤ (M + 1) * (1 + |Real.log ‖x‖|) := by
      calc |nooLog ρB ‖x‖ + 1| ≤ |nooLog ρB ‖x‖| + 1 := by
            simpa using abs_add_le (nooLog ρB ‖x‖) 1
        _ ≤ M * (1 + |Real.log ‖x‖|) + 1 * (1 + |Real.log ‖x‖|) := by
            gcongr; simp [h1]
        _ = (M + 1) * (1 + |Real.log ‖x‖|) := by ring
    dsimp only [g]
    rw [abs_div, abs_of_pos hcos_pos]
    simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, sq_abs]
    have hφx : |φ x| ≤ Cφ := by simpa [Real.norm_eq_abs] using hCφ x
    have hnum : 2 * |c₀| * (c₀ ^ 2 * |nooLog ρB ‖x‖| * |nooLog ρB ‖x‖ + 1|) * |φ x| ≤
        2 * |c₀| ^ 3 * M * (M + 1) * Cφ * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by
      have hc3 : |c₀| * c₀ ^ 2 = |c₀| ^ 3 := by rw [← sq_abs c₀]; ring
      calc 2 * |c₀| * (c₀ ^ 2 * |nooLog ρB ‖x‖| * |nooLog ρB ‖x‖ + 1|) * |φ x|
          ≤ 2 * |c₀| * (c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) *
              ((M + 1) * (1 + |Real.log ‖x‖|))) * Cφ := by gcongr
        _ = 2 * |c₀| ^ 3 * M * (M + 1) * Cφ * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by
            rw [Real.rpow_two, ← hc3]; ring
    calc 2 * |c₀| * (c₀ ^ 2 * |nooLog ρB ‖x‖| * |nooLog ρB ‖x‖ + 1|) * |φ x| /
          nooCosPsi c₀ ρB ‖x‖
        ≤ (2 * |c₀| ^ 3 * M * (M + 1) * Cφ * (1 + |Real.log ‖x‖|) ^ (2 : ℝ)) / m :=
          div_le_div₀ (by positivity) hnum hm_pos hcos
      _ = C * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by dsimp only [C]; ring
  have hg_K : IntegrableOn g (tsupport (φ : Plane2 → ℝ)) :=
    hg_loc.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
  have hg_diff : IntegrableOn g ((Ω : Set Plane2) \ tsupport (φ : Plane2 → ℝ)) :=
    integrableOn_zero.congr_fun (fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport hx.2])
      (Ω.isOpen.sdiff φ.hasCompactSupport.isClosed).measurableSet
  have hg_Ω : IntegrableOn g (Ω : Set Plane2) := by
    simpa [union_sdiff_cancel φ.tsupport_subset] using hg_K.union hg_diff
  have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  refine hg_Ω.congr_fun_ae ?_
  rw [← Measure.restrict_congr_set hset]
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
    ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1⟩
  rw [nooGraphImmersion_gaussCurvature_eq hρB hq hx_p,
    nooGraphImmersion_areaDensity_eq hρB hq hx_p]
  dsimp only [g]; ring

private lemma tendsto_nooLog_mul_nhdsGT (ρB : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * (2 * |nooLog ρB ε| + 1)) (𝓝[>] 0) (𝓝 0) := by
  have habs : Tendsto (fun ε : ℝ ↦ ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((continuous_mul_abs_log_rpow (p := (1 : ℝ)) zero_le_one).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hc
  have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnoo_bd : Tendsto (fun ε : ℝ ↦ (1 + |Real.log ρB|) * (ε * |Real.log ε|) +
      (1 + |Real.log ρB|) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (habs.const_mul (1 + |Real.log ρB|)).add (hid0.const_mul (1 + |Real.log ρB|))
  have hnoo : Tendsto (fun ε : ℝ ↦ ε * |nooLog ρB ε|) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnoo_bd ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_nonneg (le_of_lt hε) (abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 ≤ ε := le_of_lt hε
      have hnorm : ‖ε • planeBasisVec 0‖ = ε := by
        rw [norm_smul, Real.norm_of_nonneg hε', show ‖planeBasisVec 0‖ = 1 by
          simp [planeBasisVec_def], mul_one]
      have hL : |nooLog ρB ε| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ε|) := by
        simpa only [hnorm] using abs_nooLog_le ρB (ε • planeBasisVec 0)
      nlinarith
  have h1 : Tendsto (fun ε : ℝ ↦ 2 * (ε * |nooLog ρB ε|) + ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hnoo.const_mul 2).add hid0
  refine h1.congr fun ε ↦ by ring

private lemma tendsto_nooCosPsi_nhdsGT (c₀ ρB : ℝ) :
    Tendsto (nooCosPsi c₀ ρB) (𝓝[>] 0) (𝓝 1) := by
  have hq : Tendsto (nooQ c₀ ρB) (𝓝[>] 0) (𝓝 0) := by
    have hnoo := tendsto_nooLog_mul_nhdsGT ρB
    have hlog : Tendsto (fun ε : ℝ ↦ |c₀| * (ε * |nooLog ρB ε|)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε * |nooLog ρB ε|) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnoo ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mul_nonneg (le_of_lt hε) (abs_nonneg _)
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : 0 ≤ ε := le_of_lt hε
          have ha : 0 ≤ |nooLog ρB ε| := abs_nonneg _
          nlinarith
      simpa using h0.const_mul |c₀|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards with ε; exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.norm_eq_abs, nooQ_def, abs_mul, abs_mul, abs_of_pos hε]
      linarith
  have hsq : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - nooQ c₀ ρB ε ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (1 - (0 : ℝ) ^ 2))) :=
    (tendsto_const_nhds.sub (hq.pow 2)).sqrt
  have hfn : (fun ε : ℝ ↦ Real.sqrt (1 - nooQ c₀ ρB ε ^ 2)) = nooCosPsi c₀ ρB :=
    funext fun ε ↦ (nooCosPsi_def c₀ ρB ε).symm
  rw [hfn, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at hsq
  exact hsq

/-- Integrated weak identity (Proposition 2.1 `\label{prop:distribution}`):
for `0 ∈ Ω ⊆ Metric.ball 0 R` and `φ ∈ 𝓓(Ω, ℝ)`,
`∫_Ω 2H Δ_g φ dA = ∫_Ω (-2 c₀ K) φ dA + 4π c₀ φ(0)`. -/
theorem integral_twoMeanCurvature_laplaceBeltrami_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2} (h0 : (0 : Plane2) ∈ Ω)
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (φ : 𝓓(Ω, ℝ)) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∫ x in (Ω : Set Plane2),
        twoMeanCurvature X x * immersionLaplaceBeltrami X φ x * areaDensity X x =
      (∫ x in (Ω : Set Plane2),
        (-2 * c₀ * gaussCurvature X x) * φ x * areaDensity X x) +
      4 * Real.pi * c₀ * φ 0 := by
  classical
  intro X
  have hR_pos : 0 < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩ h0
  obtain ⟨r₁, ⟨hr₁_pos, hr₁R⟩, hφ_vanish⟩ :
      ∃ r₁ ∈ Ioo 0 R, ∀ x : Plane2, r₁ ≤ ‖x‖ → (φ : Plane2 → ℝ) x = 0 := by
    rcases (tsupport (φ : Plane2 → ℝ)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨R / 2, ⟨by linarith, by linarith⟩, fun x _ ↦ ?_⟩
      have hx : x ∉ tsupport (φ : Plane2 → ℝ) := by simp [hemp]
      exact image_eq_zero_of_notMem_tsupport hx
    · obtain ⟨r₁, hr₁, hsub⟩ := exists_ball_radius_of_compact_subset
        φ.hasCompactSupport.isCompact (φ.tsupport_subset.trans hΩ) hne
      refine ⟨r₁, hr₁, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
      have := hsub hm
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith
  have h1_int := integrableOn_twoMeanCurvature_laplaceBeltrami (z₀ := z₀) hρB hq hΩ φ
  have h2_int := integrableOn_gaussCurvature_testFun (z₀ := z₀) hρB hq hΩ φ
  let F : Plane2 → ℝ := fun x ↦
    (twoMeanCurvature X x * immersionLaplaceBeltrami X φ x -
      φ x * (-2 * c₀ * gaussCurvature X x)) * areaDensity X x
  have hF_int_Ω : IntegrableOn F (Ω : Set Plane2) :=
    (h1_int.sub h2_int).congr_fun (fun x _ ↦ by dsimp only [F, Pi.sub_apply, X]; ring)
      Ω.isOpen.measurableSet
  have hF_zero_compl : ∀ x ∉ (Ω : Set Plane2), F x = 0 := fun x hxΩ ↦ by
    have hnot : x ∉ tsupport (φ : Plane2 → ℝ) := fun hm ↦ hxΩ (φ.tsupport_subset hm)
    have hφ0 : (φ : Plane2 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hx0 : (φ : Plane2 → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hlap0 : immersionLaplaceBeltrami X φ x = 0 := by
      have hfdφ : ∀ j : Fin 2,
          (fun z ↦ areaDensity X z * ∑ k : Fin 2, (immersionMetric X z)⁻¹ j k *
            fderiv ℝ φ z (planeBasisVec k)) =ᶠ[𝓝 x] 0 := fun j ↦ by
        filter_upwards [hφ0.eventuallyEq_nhds] with z hz
        simp [hz.fderiv_eq]
      rw [immersionLaplaceBeltrami_def, Fin.sum_univ_two, (hfdφ 0).fderiv_eq, (hfdφ 1).fderiv_eq]
      simp
    simp [F, hx0, hlap0]
  have hF_int_R : IntegrableOn F (Metric.ball (0 : Plane2) R) := by
    have hdiff : IntegrableOn F (Metric.ball (0 : Plane2) R \ (Ω : Set Plane2)) :=
      integrableOn_zero.congr_fun (fun x hx ↦ (hF_zero_compl x hx.2).symm)
        (measurableSet_ball.diff Ω.isOpen.measurableSet)
    simpa [union_sdiff_cancel hΩ] using hF_int_Ω.union hdiff
  have hF_eq_R : ∫ x in (Ω : Set Plane2), F x = ∫ x in Metric.ball (0 : Plane2) R, F x := by
    rw [← union_sdiff_cancel hΩ, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff Ω.isOpen.measurableSet) hF_int_Ω
      (integrableOn_zero.congr_fun (fun x hx ↦ (hF_zero_compl x hx.2).symm)
        (measurableSet_ball.diff Ω.isOpen.measurableSet)),
      setIntegral_congr_fun (measurableSet_ball.diff Ω.isOpen.measurableSet)
        fun x hx ↦ hF_zero_compl x hx.2]
    simp
  have hLHS_lim : Tendsto (fun ε : ℝ ↦
      ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}, F x) (𝓝[>] 0)
      (𝓝 (∫ x in Metric.ball (0 : Plane2) R, F x)) := by
    let G : ℝ → Plane2 → ℝ := fun ε x ↦ ({y : Plane2 | ε < ‖y‖}).indicator F x
    have hG_eq : ∀ ε : ℝ, (∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}, F x) =
        ∫ x in Metric.ball (0 : Plane2) R, G ε x := fun ε ↦ by
      rw [setIntegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
      have hset_eq : {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R} =
          Metric.ball (0 : Plane2) R ∩ {y : Plane2 | ε < ‖y‖} := by
        ext x; simp [Metric.mem_ball, dist_zero_right, and_comm]
      rw [hset_eq]
    simp_rw [hG_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
      (Eventually.of_forall fun ε ↦
        hF_int_R.aestronglyMeasurable.indicator
          (isOpen_lt continuous_const continuous_norm).measurableSet)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self F x)
      hF_int_R.norm ?_
    have hball_nz : (Metric.ball (0 : Plane2) R \ {0} : Set Plane2) =ᵐ[volume]
        Metric.ball (0 : Plane2) R := by
      rw [ae_eq_set]
      exact ⟨by simp, measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
    rw [← Measure.restrict_congr_set hball_nz]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx_pos] with ε hε
    simp [G, hε.2]
  have hRHS_lim : Tendsto (fun ε : ℝ ↦
      (-∫ θ in (-Real.pi)..Real.pi,
          twoMeanCurvature X (polarPlaneVec ε θ) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε) +
        ∫ θ in (-Real.pi)..Real.pi,
          φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε)
      (𝓝[>] 0) (𝓝 (4 * Real.pi * c₀ * φ 0)) := by
    have hgrad_bd : ∃ M ≥ 0, ∀ x : Plane2, ‖fderiv ℝ φ x‖ ≤ M := by
      have hc : Continuous (fun x ↦ ‖fderiv ℝ φ x‖) :=
        (φ.contDiff.continuous_fderiv (by simp)).norm
      have hs : HasCompactSupport (fun x ↦ ‖fderiv ℝ φ x‖) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
          fun x hx ↦ by
            by_contra hn
            have h0 : (φ : Plane2 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
            exact hx (by simp [h0.fderiv_eq])
      obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
      exact ⟨max M 0, le_max_right _ _, fun x ↦
        (by simpa [norm_norm] using hM x : ‖fderiv ℝ φ x‖ ≤ M).trans (le_max_left _ _)⟩
    obtain ⟨M, hM_nn, hM⟩ := hgrad_bd
    have hI1 : Tendsto (fun ε : ℝ ↦
        -∫ θ in (-Real.pi)..Real.pi,
          twoMeanCurvature X (polarPlaneVec ε θ) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε)
        (𝓝[>] 0) (𝓝 0) := by
      have hbound_lim : Tendsto (fun ε : ℝ ↦
          (2 * Real.pi) * (|c₀| * (2 * M) * (ε * (2 * |nooLog ρB ε| + 1))))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_nooLog_mul_nhdsGT ρB).const_mul (|c₀| * (2 * M))).const_mul
          (2 * Real.pi)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with ε hε
      have hε0 : 0 ≤ ε := hε.1.le
      have hεR : ε < R := hε.2.trans hr₁R
      rw [norm_neg, Real.norm_eq_abs]
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hbd_int : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
          ‖twoMeanCurvature X (polarPlaneVec ε θ) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε‖ ≤
            |c₀| * (2 * M) * (ε * (2 * |nooLog ρB ε| + 1)) := fun θ _ ↦ by
        have hpx : 0 < ‖polarPlaneVec ε θ‖ ∧ ‖polarPlaneVec ε θ‖ < R := by
          rw [norm_polarPlaneVec hε0 θ]; exact ⟨hε.1, hεR⟩
        rw [Real.norm_eq_abs, nooGraphImmersion_twoMeanCurvature_eq hρB hq hpx,
          norm_polarPlaneVec hε0 θ, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hε.1]
        have hcos_le : |nooCosPsi c₀ ρB ε| ≤ 1 := by
          rw [nooCosPsi_def, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
          nlinarith [sq_nonneg (nooQ c₀ ρB ε)]
        have hder_le : |deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε| ≤ 2 * M := by
          rw [(hasDerivAt_polar_radial (φ.contDiff.differentiable (by simp) _)).deriv,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have h0 : |Real.cos θ * fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 0)| ≤ M := by
            rw [abs_mul]
            calc |Real.cos θ| * |fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 0)|
                ≤ 1 * (‖fderiv ℝ φ (polarPlaneVec ε θ)‖ * ‖planeBasisVec 0‖) := by
                  gcongr
                  · exact Real.abs_cos_le_one θ
                  · rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (M * 1) := by
                  gcongr
                  · exact hM _
                  · simp [planeBasisVec_def]
              _ = M := by ring
          have h1 : |Real.sin θ * fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 1)| ≤ M := by
            rw [abs_mul]
            calc |Real.sin θ| * |fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 1)|
                ≤ 1 * (‖fderiv ℝ φ (polarPlaneVec ε θ)‖ * ‖planeBasisVec 1‖) := by
                  gcongr
                  · exact Real.abs_sin_le_one θ
                  · rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (M * 1) := by
                  gcongr
                  · exact hM _
                  · simp [planeBasisVec_def]
              _ = M := by ring
          exact (abs_add_le _ _).trans (by linarith)
        have h2H_le : |2 * nooLog ρB ε + 1| ≤ 2 * |nooLog ρB ε| + 1 :=
          (abs_add_le _ _).trans (by simp [abs_mul])
        calc |c₀| * |2 * nooLog ρB ε + 1| * (|nooCosPsi c₀ ρB ε| *
              |deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε|) * ε
            ≤ |c₀| * (2 * |nooLog ρB ε| + 1) * (1 * (2 * M)) * ε := by gcongr
          _ = |c₀| * (2 * M) * (ε * (2 * |nooLog ρB ε| + 1)) := by ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      rw [Real.norm_eq_abs, show |Real.pi - (-Real.pi)| = 2 * Real.pi by
        rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring] at hle
      exact hle.trans_eq (by ring)
    have hI2 : Tendsto (fun ε : ℝ ↦
        ∫ θ in (-Real.pi)..Real.pi,
          φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε)
        (𝓝[>] 0) (𝓝 (4 * Real.pi * c₀ * φ 0)) := by
      have hcos_lim : Tendsto (fun ε : ℝ ↦ 4 * Real.pi * c₀ * nooCosPsi c₀ ρB ε * φ 0)
          (𝓝[>] 0) (𝓝 (4 * Real.pi * c₀ * φ 0)) := by
        simpa using ((tendsto_nooCosPsi_nhdsGT c₀ ρB).const_mul (4 * Real.pi * c₀)).mul_const
          (φ 0)
      suffices hrem : Tendsto (fun ε : ℝ ↦
          (∫ θ in (-Real.pi)..Real.pi,
            φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε) -
            4 * Real.pi * c₀ * nooCosPsi c₀ ρB ε * φ 0) (𝓝[>] 0) (𝓝 0) by
        simpa using hrem.add hcos_lim
      rw [Metric.tendsto_nhds]
      intro η hη
      have hφ_cont0 : ContinuousAt (φ : Plane2 → ℝ) 0 := φ.contDiff.continuous.continuousAt
      let η₀ : ℝ := η / (4 * Real.pi * (|c₀| + 1))
      have hη₀ : 0 < η₀ := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont0 η₀ hη₀
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hconst_int : ∫ _θ in (-Real.pi)..Real.pi,
          φ 0 * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε =
          4 * Real.pi * c₀ * nooCosPsi c₀ ρB ε * φ 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hε.1.ne']
        ring
      have hc_int : IntervalIntegrable (fun θ ↦
          φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε) volume
          (-Real.pi) Real.pi :=
        ((φ.contDiff.continuous.comp (continuous_polarPlaneVec_uncurry.comp
          (continuous_const.prodMk continuous_id))).mul continuous_const |>.mul
          continuous_const).intervalIntegrable _ _
      rw [Real.dist_eq, sub_zero, ← hconst_int,
        ← intervalIntegral.integral_sub hc_int intervalIntegrable_const]
      have hbd_int : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
          ‖φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε -
            φ 0 * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε‖ ≤
            (2 * |c₀|) * η₀ := fun θ _ ↦ by
        have hdist : dist (polarPlaneVec ε θ) 0 < δ := by
          rw [dist_zero_right, norm_polarPlaneVec hε.1.le θ]; exact hε.2
        have hφ_dif : |φ (polarPlaneVec ε θ) - φ 0| < η₀ := by
          simpa [Real.dist_eq] using hδ hdist
        have hcos_le : |nooCosPsi c₀ ρB ε| ≤ 1 := by
          rw [nooCosPsi_def, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
          nlinarith [sq_nonneg (nooQ c₀ ρB ε)]
        have heq_fac : φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε -
            φ 0 * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε =
            (φ (polarPlaneVec ε θ) - φ 0) * (2 * c₀ * nooCosPsi c₀ ρB ε) := by
          field_simp [hε.1.ne']
        rw [Real.norm_eq_abs, heq_fac, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc |φ (polarPlaneVec ε θ) - φ 0| * (2 * |c₀| * |nooCosPsi c₀ ρB ε|)
            ≤ η₀ * (2 * |c₀| * 1) := by gcongr
          _ = (2 * |c₀|) * η₀ := by ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      rw [Real.norm_eq_abs, show |Real.pi - (-Real.pi)| = 2 * Real.pi by
        rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring] at hle
      have hη_lt : ((2 * |c₀|) * η₀) * (2 * Real.pi) < η := by
        dsimp only [η₀]
        have hdiv : 2 * |c₀| * (η / (4 * Real.pi * (|c₀| + 1))) * (2 * Real.pi) =
            η * (|c₀| / (|c₀| + 1)) := by
          field_simp [Real.pi_pos.ne']
          ring
        rw [hdiv]
        have hfrac : |c₀| / (|c₀| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      exact hle.trans_lt hη_lt
    simpa using hI1.add hI2
  have hLHS_eq_RHS : (fun ε : ℝ ↦ ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}, F x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
        (-∫ θ in (-Real.pi)..Real.pi,
            twoMeanCurvature X (polarPlaneVec ε θ) *
              (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε) +
          ∫ θ in (-Real.pi)..Real.pi,
            φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε := by
    filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with ε hε
    have hann := integral_annulus_twoMeanCurvature_laplaceBeltrami_sub (z₀ := z₀)
      hρB hε.1 hε.2 hr₁R hq (φ.contDiff.of_le (by simp)) hφ_vanish
    have hmeas : MeasurableSet {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hcongr : ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}, F x =
        ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
          (twoMeanCurvature X x * immersionLaplaceBeltrami X φ x -
            φ x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x := by
      refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
      have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R := ⟨hε.1.trans hx.1, hx.2⟩
      dsimp only [F]
      rw [nooGraphImmersion_laplaceBeltrami_twoMeanCurvature (z₀ := z₀) hρB hq hx_p]
    rw [hcongr, hann]
  have heq_lim := tendsto_nhds_unique (hLHS_lim.congr' hLHS_eq_RHS) hRHS_lim
  rw [← hF_eq_R] at heq_lim
  have hsplit : ∫ x in (Ω : Set Plane2), F x =
      (∫ x in (Ω : Set Plane2),
          twoMeanCurvature X x * immersionLaplaceBeltrami X φ x * areaDensity X x) -
        ∫ x in (Ω : Set Plane2), (-2 * c₀ * gaussCurvature X x) * φ x * areaDensity X x := by
    rw [← integral_sub h1_int h2_int]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [F]; ring
  linarith

/-- Proposition 2.1, `\eqref{eq:distlap}` (`\label{prop:distribution}`):
on any open neighborhood `Ω` of `0` inside `Metric.ball 0 R`,
`Δ_g(2H) = -2 c₀ K + 4π c₀ δ_0` in `𝓓'(Ω, ℝ)` with respect to `nooAreaMeasure c₀ ρB Ω`. -/
theorem distLaplaceBeltramiTwoMeanCurvature_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2} (h0 : (0 : Plane2) ∈ Ω)
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    let X := nooGraphImmersion c₀ ρB z₀
    distLaplaceBeltramiTwoMeanCurvature c₀ ρB Ω =
      Distribution.ofFun Ω (fun x ↦ -2 * c₀ * gaussCurvature X x) (nooAreaMeasure c₀ ρB Ω) ⊤ +
        (4 * Real.pi * c₀) • Distribution.delta 0 := by
  intro X
  have hK : LocallyIntegrableOn (fun x ↦ -2 * c₀ * gaussCurvature X x) Ω
      (nooAreaMeasure c₀ ρB Ω) :=
    ((locallyIntegrableOn_gaussCurvature_nooAreaMeasure (z₀ := z₀) hρB hq hΩ).smul
      (-2 * c₀)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [X])
  ext φ
  rw [add_apply, smul_apply, smul_eq_mul, Distribution.delta_apply, Distribution.ofFun_apply hK,
    integral_nooAreaMeasure (z₀ := z₀) hρB hq hΩ,
    distLaplaceBeltramiTwoMeanCurvature_apply (z₀ := z₀) hρB hq hΩ,
    integral_twoMeanCurvature_laplaceBeltrami_eq hρB hq h0 hΩ]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Proposition 2.1, `\eqref{eq:distE}` (`\label{prop:distribution}`):
on any open neighborhood `Ω` of `0` inside `Metric.ball 0 R`,
`E_CH = 4π c₀ δ_0` in `𝓓'(Ω, ℝ)` with respect to `nooAreaMeasure c₀ ρB Ω`. -/
theorem distEulerLagrangeCH_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2} (h0 : (0 : Plane2) ∈ Ω)
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    distEulerLagrangeCH c₀ ρB z₀ Ω = (4 * Real.pi * c₀) • Distribution.delta 0 := by
  let X := nooGraphImmersion c₀ ρB z₀
  have hnl := locallyIntegrableOn_nonlinTerm_nooAreaMeasure (z₀ := z₀) hρB hq hΩ
  have hK : LocallyIntegrableOn (fun x ↦ -2 * c₀ * gaussCurvature X x) Ω
      (nooAreaMeasure c₀ ρB Ω) :=
    ((locallyIntegrableOn_gaussCurvature_nooAreaMeasure (z₀ := z₀) hρB hq hΩ).smul
      (-2 * c₀)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [X])
  have hsum_zero : Distribution.ofFun Ω (fun x ↦ -2 * c₀ * gaussCurvature X x)
        (nooAreaMeasure c₀ ρB Ω) ⊤ +
      Distribution.ofFun Ω (fun x ↦ (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x))
        (nooAreaMeasure c₀ ρB Ω) ⊤ = 0 := by
    ext φ
    rw [add_apply, zero_apply, Distribution.ofFun_apply hK, Distribution.ofFun_apply hnl,
      integral_nooAreaMeasure hρB hq hΩ, integral_nooAreaMeasure hρB hq hΩ, ← integral_add]
    · have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
        rw [ae_eq_set]
        exact ⟨by simp, measure_mono_null (fun x hx ↦ by
          simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1)
          (measure_singleton 0)⟩
      rw [← Measure.restrict_congr_set hset]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
        ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1⟩
      have hech := nooGraphImmersion_eulerLagrangeCH_eq_zero (z₀ := z₀) hρB hq hx_p
      have hlap := nooGraphImmersion_laplaceBeltrami_twoMeanCurvature (z₀ := z₀) hρB hq hx_p
      rw [eulerLagrangeCH_def, hlap] at hech
      simp only [smul_eq_mul]
      linear_combination (φ x * areaDensity X x) * hech
    · exact ((integrableOn_gaussCurvature_testFun (z₀ := z₀) hρB hq hΩ φ)).congr_fun
        (fun x _ ↦ by simp only [smul_eq_mul]; ring) Ω.isOpen.measurableSet
    · have hcongr : IntegrableOn (fun x ↦
          φ x • ((twoMeanCurvature X x - c₀) *
            (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x)) *
            areaDensity X x) (Ω : Set Plane2) := by
        have hK2 := (integrableOn_gaussCurvature_testFun (z₀ := z₀) hρB hq hΩ φ).neg
        have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
          rw [ae_eq_set]
          exact ⟨by simp, measure_mono_null (fun x hx ↦ by
            simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1)
            (measure_singleton 0)⟩
        refine hK2.congr_fun_ae ?_
        rw [← Measure.restrict_congr_set hset]
        filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet]
          with x hx
        have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
          ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1⟩
        have hech := nooGraphImmersion_eulerLagrangeCH_eq_zero (z₀ := z₀) hρB hq hx_p
        have hlap := nooGraphImmersion_laplaceBeltrami_twoMeanCurvature (z₀ := z₀) hρB hq hx_p
        rw [eulerLagrangeCH_def, hlap] at hech
        simp only [Pi.neg_apply, smul_eq_mul]
        linear_combination -(φ x * areaDensity X x) * hech
      exact hcongr
  dsimp only [distEulerLagrangeCH]
  rw [distLaplaceBeltramiTwoMeanCurvature_eq hρB hq h0 hΩ, add_assoc, add_comm ((4 * Real.pi * c₀) •
    Distribution.delta 0), ← add_assoc, hsum_zero, zero_add]

/-! ### Lebesgue decomposition and non-cancellation (`\eqref{eq:cannotcancel}`) -/

/-- Mutual singularity of the Dirac measure `Measure.dirac 0` and the induced area measure
`nooAreaMeasure c₀ ρB Ω`. -/
theorem dirac_mutuallySingular_nooAreaMeasure (c₀ ρB : ℝ) (Ω : Opens Plane2) :
    Measure.dirac (0 : Plane2) ⟂ₘ nooAreaMeasure c₀ ρB Ω := by
  refine Measure.MutuallySingular.mk (s := {0}ᶜ) (t := {0}) ?_ ?_ (by simp)
  · simp [Measure.dirac_apply']
  · rw [nooAreaMeasure_def, withDensity_apply _ (measurableSet_singleton (0 : Plane2)),
      setLIntegral_measure_zero _ _ (by simp)]

/-- Uniqueness of the singular Dirac coefficient in `𝓓'(Ω, ℝ)`: if `0 ∈ Ω` and
`α • δ_0 + T_g = 0` for any `g ∈ L¹_loc(Ω, nooAreaMeasure)`, then `α = 0`. -/
theorem singular_coeff_eq_zero_of_delta_add_ofFun_eq_zero {c₀ ρB α : ℝ} {Ω : Opens Plane2}
    (h0 : (0 : Plane2) ∈ Ω) {g : Plane2 → ℝ}
    (hg : LocallyIntegrableOn g Ω (nooAreaMeasure c₀ ρB Ω))
    (heq : α • Distribution.delta (0 : Plane2) +
      Distribution.ofFun Ω g (nooAreaMeasure c₀ ρB Ω) ⊤ = (0 : 𝓓'(Ω, ℝ))) :
    α = 0 := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen 0 h0
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hcb_sub : Metric.closedBall (0 : Plane2) r₁ ⊆ Ω := fun x hx ↦
    hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr₀_pos)))
  have hg_cb : IntegrableOn g (Metric.closedBall (0 : Plane2) r₁) (nooAreaMeasure c₀ ρB Ω) :=
    hg.integrableOn_compact_subset hcb_sub (isCompact_closedBall 0 r₁)
  let seq : ℕ → ℝ := fun n ↦ r₁ / (n + 1 : ℝ)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_le : ∀ n : ℕ, seq n ≤ r₁ := fun n ↦ by
    dsimp only [seq]
    exact div_le_self hr₁_pos.le (by exact_mod_cast Nat.succ_pos n)
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcut : ∀ n : ℕ, ∃ φ : 𝓓(Ω, ℝ), φ 0 = 1 ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (φ : Plane2 → ℝ) ⊆ Metric.ball (0 : Plane2) (seq n) := fun n ↦ by
    obtain ⟨χ, hχ_inf, hχ_range, hχ_one, hχ_supp, hχ_tsupp⟩ :=
      isCompact_singleton.exists_contDiff_cutoff
        (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Plane2) (seq n)))
        (singleton_subset_iff.mpr (Metric.mem_ball_self (hseq_pos n)))
    have hχ_Ω : tsupport χ ⊆ Ω := hχ_tsupp.trans fun x hx ↦
      hcb_sub (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (hseq_le n)))
    refine ⟨⟨χ, hχ_inf, hχ_supp, hχ_Ω⟩, ?_,
      fun x ↦ hχ_range ⟨x, rfl⟩, hχ_tsupp⟩
    exact interior_subset (hχ_one (mem_singleton 0))
  choose φ hφ0 hφ_range hφ_tsupp using hcut
  have halpha_eq : ∀ n : ℕ, α = -∫ x, φ n x * g x ∂nooAreaMeasure c₀ ρB Ω := fun n ↦ by
    have h0_eval := congrArg (fun T : 𝓓'(Ω, ℝ) ↦ T (φ n)) heq
    rw [add_apply, smul_apply, smul_eq_mul, Distribution.delta_apply, hφ0 n, mul_one,
      Distribution.ofFun_apply hg, zero_apply] at h0_eval
    simp only [smul_eq_mul] at h0_eval
    linarith
  have hrem_lim : Tendsto (fun n : ℕ ↦ ∫ x, φ n x * g x ∂nooAreaMeasure c₀ ρB Ω) atTop (𝓝 0) := by
    let bound : Plane2 → ℝ := (Metric.closedBall (0 : Plane2) r₁).indicator fun x ↦ |g x|
    have hbound_int : Integrable bound (nooAreaMeasure c₀ ρB Ω) := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact hg_cb.abs
    have haesm : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ φ n x * g x) (nooAreaMeasure c₀ ρB Ω) := by
      intro n
      have hind : (fun x ↦ φ n x * g x) =
          fun x ↦ φ n x * (Metric.closedBall (0 : Plane2) r₁).indicator g x := by
        ext x
        by_cases hx : x ∈ Metric.closedBall (0 : Plane2) r₁
        · simp [hx]
        · have hnot : x ∉ tsupport (φ n : Plane2 → ℝ) := fun hm ↦ hx <|
            Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hφ_tsupp n hm)).le.trans (hseq_le n))
          simp [hx, image_eq_zero_of_notMem_tsupport hnot]
      rw [hind]
      exact (φ n).contDiff.continuous.aestronglyMeasurable.mul
        (hg_cb.integrable_indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable
    have hle : ∀ n : ℕ, ∀ᵐ x ∂nooAreaMeasure c₀ ρB Ω, ‖φ n x * g x‖ ≤ bound x := fun n ↦
      ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : Plane2) r₁
        · have h01 := hφ_range n x
          have habs : |φ n x| ≤ 1 := abs_le.mpr ⟨by linarith [h01.1], h01.2⟩
          dsimp only [bound]
          rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) habs
        · have hnot : x ∉ tsupport (φ n : Plane2 → ℝ) := fun hm ↦ hx <|
            Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hφ_tsupp n hm)).le.trans (hseq_le n))
          dsimp only [bound]
          rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul,
            norm_zero]
    have hzero : (nooAreaMeasure c₀ ρB Ω) {0} = 0 := by
      rw [nooAreaMeasure_def, withDensity_apply _ (measurableSet_singleton (0 : Plane2)),
        setLIntegral_measure_zero _ _ (by simp)]
    have hae_nz : ∀ᵐ x ∂nooAreaMeasure c₀ ρB Ω, x ≠ 0 := by
      rw [ae_iff]; simpa using hzero
    have hlim_ae : ∀ᵐ x ∂nooAreaMeasure c₀ ρB Ω,
        Tendsto (fun n : ℕ ↦ φ n x * g x) atTop (𝓝 0) := by
      filter_upwards [hae_nz] with x hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hev : ∀ᶠ n : ℕ in atTop, φ n x * g x = 0 := by
        filter_upwards [hseq_lim.eventually (gt_mem_nhds hx_pos)] with n hn
        have hnot : x ∉ tsupport (φ n : Plane2 → ℝ) := fun hm ↦ by
          have hb := Metric.mem_ball.mp (hφ_tsupp n hm)
          rw [dist_zero_right] at hb
          linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    simpa using tendsto_integral_of_dominated_convergence bound haesm hbound_int hle hlim_ae
  have hα_lim : Tendsto (fun n : ℕ ↦ -∫ x, φ n x * g x ∂nooAreaMeasure c₀ ρB Ω) atTop (𝓝 0) := by
    simpa using hrem_lim.neg
  exact (tendsto_nhds_unique (hα_lim.congr fun n ↦ (halpha_eq n).symm) tendsto_const_nhds).symm

/-- Impossibility of cancelling the Canham--Helfrich Dirac residue with area and volume Lagrange
multipliers (`\eqref{eq:cannotcancel}`, line 314): if `0 ∈ Ω ⊆ Metric.ball 0 R` and
`κ • distEulerLagrangeCH c₀ ρB z₀ Ω + (-2 * lam) • T_H + p • T_1 = 0`, then `κ * c₀ = 0`. -/
theorem area_volume_multipliers_cannot_cancel_residue {κ c₀ ρB z₀ R lam p : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2} (h0 : (0 : Plane2) ∈ Ω)
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R)
    (heq :
      κ • distEulerLagrangeCH c₀ ρB z₀ Ω +
        (-2 * lam) • Distribution.ofFun Ω (meanCurvature (nooGraphImmersion c₀ ρB z₀))
          (nooAreaMeasure c₀ ρB Ω) ⊤ +
        p • Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) (nooAreaMeasure c₀ ρB Ω) ⊤ =
      (0 : 𝓓'(Ω, ℝ))) :
    κ * c₀ = 0 := by
  let X := nooGraphImmersion c₀ ρB z₀
  have hH := locallyIntegrableOn_meanCurvature_nooAreaMeasure (z₀ := z₀) hρB hq hΩ
  have h1 : LocallyIntegrableOn (fun _ : Plane2 ↦ (1 : ℝ)) Ω (nooAreaMeasure c₀ ρB Ω) := by
    rw [locallyIntegrableOn_nooAreaMeasure_iff hρB hq hΩ]
    exact continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet
  have hreg_fun : LocallyIntegrableOn (fun x : Plane2 ↦ (-2 * lam) * meanCurvature X x + p) Ω
      (nooAreaMeasure c₀ ρB Ω) :=
    ((hH.smul (-2 * lam)).add (h1.smul p)).congr
      (ae_of_all _ fun x ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [X]; ring)
  have heq' : (4 * Real.pi * (κ * c₀)) • Distribution.delta (0 : Plane2) +
      Distribution.ofFun Ω (fun x ↦ (-2 * lam) * meanCurvature X x + p)
        (nooAreaMeasure c₀ ρB Ω) ⊤ = (0 : 𝓓'(Ω, ℝ)) := by
    ext ψ
    have hev := congrArg (fun T : 𝓓'(Ω, ℝ) ↦ T ψ) heq
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      distEulerLagrangeCH_eq hρB hq h0 hΩ, smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Distribution.delta_apply, Distribution.ofFun_apply hH,
      Distribution.ofFun_apply h1, zero_apply] at hev
    rw [add_apply, smul_apply, smul_eq_mul, Distribution.delta_apply,
      Distribution.ofFun_apply hreg_fun, zero_apply]
    simp only [smul_eq_mul] at hev ⊢
    have hint1 : Integrable (fun x ↦ ψ x * meanCurvature X x) (nooAreaMeasure c₀ ρB Ω) := by
      have hK := hH.integrableOn_compact_subset ψ.tsupport_subset ψ.hasCompactSupport.isCompact
      obtain ⟨C, hC⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
      have hC_nn : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0)
      have hfn : (fun x ↦ ψ x * meanCurvature X x) =
          (tsupport (ψ : Plane2 → ℝ)).indicator (fun x ↦ ψ x * meanCurvature X x) := by
        ext x; by_cases hx : x ∈ tsupport (ψ : Plane2 → ℝ) <;>
          simp [hx, image_eq_zero_of_notMem_tsupport]
      rw [hfn, integrable_indicator_iff ψ.hasCompactSupport.isClosed.measurableSet]
      refine (hK.norm.const_mul C).mono' (ψ.contDiff.continuous.aestronglyMeasurable.mul
        hK.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x) (abs_nonneg _)
    have hint2 : Integrable (fun x ↦ ψ x * (1 : ℝ)) (nooAreaMeasure c₀ ρB Ω) := by
      have hK := h1.integrableOn_compact_subset ψ.tsupport_subset ψ.hasCompactSupport.isCompact
      obtain ⟨C, hC⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
      have hC_nn : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0)
      have hfn : (fun x ↦ ψ x * (1 : ℝ)) =
          (tsupport (ψ : Plane2 → ℝ)).indicator (fun x ↦ ψ x * 1) := by
        ext x; by_cases hx : x ∈ tsupport (ψ : Plane2 → ℝ) <;>
          simp [hx, image_eq_zero_of_notMem_tsupport]
      rw [hfn, integrable_indicator_iff ψ.hasCompactSupport.isClosed.measurableSet]
      refine (hK.norm.const_mul C).mono' (ψ.contDiff.continuous.aestronglyMeasurable.mul
        hK.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x) (abs_nonneg _)
    have hsplit : ∫ x, ψ x * ((-2 * lam) * meanCurvature X x + p) ∂nooAreaMeasure c₀ ρB Ω =
        (-2 * lam) * (∫ x, ψ x * meanCurvature X x ∂nooAreaMeasure c₀ ρB Ω) +
          p * (∫ x, ψ x * 1 ∂nooAreaMeasure c₀ ρB Ω) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul _)
        (hint2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsplit]
    linarith [hev]
  have hcoeff := singular_coeff_eq_zero_of_delta_add_ofFun_eq_zero h0 hreg_fun heq'
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  exact (mul_eq_zero.mp (by linear_combination hcoeff : (4 * Real.pi) * (κ * c₀) = 0)).resolve_left
    hpi

end Papers.arxiv_2609_28278
