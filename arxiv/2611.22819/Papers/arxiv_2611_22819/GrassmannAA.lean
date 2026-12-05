module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Papers.arxiv_2611_22819.Grassmann
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Grassmannian Parallel Transport Isometry, Smoothness, and Riemannian AA

This module builds on `Papers.«arxiv-2611.22819».Grassmann` to formalize:
* local inverse identities for `Matrix.grassExp` and `Matrix.grassLog`,
* horizontality and Frobenius isometry of Grassmannian parallel transport (`eq:paratransport`),
* `C^∞` smoothness of `Matrix.grassExp`, `Matrix.grassLog`, and `Matrix.grassTransOfLog`, and
* Riemannian Anderson acceleration $\mathrm{AA}(m)$ updates (`eq:raa0mixedstep`, `eq:diff`,
  `eq:grassaa:incstep`) and Lemma `lem:grass_residual_expansion` (`eq:exprtx`) over `[RCLike 𝕜]`.

## Main declarations

* `Matrix.grassExp_conjTranspose_mul_posDef`, `Matrix.grassLog_grassExp`:
  local positive-definiteness and exact inverse identity `Log_X(Exp_X(Δ)) = Δ` for
  `‖Δ‖ < π / 2`.
* `Matrix.grassTransOfLog_tangent`, `Matrix.grassTrans_tangent`,
  `Matrix.grassTransOfLog_conjTranspose_mul`, `Matrix.grassTransOfLog_inner`,
  `Matrix.grassTransOfLog_re_inner`, `Matrix.grassTransOfLog_norm`:
  horizontality and Frobenius isometry of Grassmannian parallel transport.
* `Matrix.grassExp_contDiff`, `Matrix.grassExp_contDiff_prod`, `Matrix.grassTransOfLog_contDiff`,
  `Matrix.grassLog_contDiffAt`, `Matrix.grassLog_contDiffAt_self`,
  `Matrix.grassTrans_grassExp_differentiableAt`: `C^∞` smoothness of the Grassmannian maps and
  differentiability of the locally transported residual.
* `Matrix.grassAAMixedStep`, `Matrix.grassAAMixedResidual`, `Matrix.grassAADiffX`,
  `Matrix.grassAADiffR`, `Matrix.grassAADiffStep`, `Matrix.grass_residual_expansion`:
  Riemannian $\mathrm{AA}(m)$ updates and Lemma `lem:grass_residual_expansion` (`eq:exprtx`).

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 2.3 (`\label{eq:raa0}`, `\label{lem:grass_residual_expansion}`,
  `\label{eq:raa0mixedstep}`, `\label{eq:exprtx}`, `\label{eq:diff}`,
  `\label{eq:grassaa:incstep}`, `\label{eq:expmapping}`, `\label{eq:logmapping}`,
  `\label{eq:paratransport}`): `Matrix.grassLog_grassExp`, `Matrix.grassTransOfLog_norm`,
  `Matrix.grassAAMixedStep`, `Matrix.grassAAMixedResidual`, `Matrix.grassAADiffStep`,
  `Matrix.grass_residual_expansion`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Private `L2OpMat` Power-Series and Inversion Smoothness Bridge -/

section L2OpSeriesBridge

open scoped Matrix.Norms.L2Operator

private def L2OpMat (m 𝕜 : Type*) := Matrix m m 𝕜

private instance instL2OpMatNormedRing (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : NormedRing (L2OpMat m 𝕜) :=
  inferInstanceAs (NormedRing (Matrix m m 𝕜))

private instance instL2OpMatNormedAlgebraReal (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : NormedAlgebra ℝ (L2OpMat m 𝕜) :=
  Matrix.l2OpNormedAlgebraReal

private instance instL2OpMatCompleteSpace (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : CompleteSpace (L2OpMat m 𝕜) :=
  inferInstanceAs (CompleteSpace (Matrix m m 𝕜))

private def l2OpMatEquiv (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    Matrix m m 𝕜 ≃ₗ[ℝ] L2OpMat m 𝕜 where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma cos_sqrt_coeff_radius_top {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜)
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ))).radius = ⊤ := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (L2OpMat m 𝕜) c ?_ ?_
  · filter_upwards with j
    exact div_ne_zero (pow_ne_zero j (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · have hratio : (fun j : ℕ ↦ ‖c (j + 1)‖ / ‖c j‖) =
        fun j : ℕ ↦ 1 / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2)) := by
      ext j
      simp only [c, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      have hfac : ((2 * (j + 1)).factorial : ℝ) =
          (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      have hf0 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hf0, h1, h2]
    rw [hratio]
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.atTop_mul_atTop₀ ?_ ?_
    · exact Filter.Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two) tendsto_const_nhds
    · exact Filter.Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two) tendsto_const_nhds

private lemma sinc_sqrt_coeff_radius_top {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] :
    (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜)
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ))).radius = ⊤ := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (L2OpMat m 𝕜) c ?_ ?_
  · filter_upwards with j
    exact div_ne_zero (pow_ne_zero j (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · have hratio : (fun j : ℕ ↦ ‖c (j + 1)‖ / ‖c j‖) =
        fun j : ℕ ↦ 1 / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 3)) := by
      ext j
      simp only [c, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      have hfac : ((2 * (j + 1) + 1).factorial : ℝ) =
          (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2) * ((2 * j + 1).factorial : ℝ) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      have hf0 : ((2 * j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
      have h2 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hf0, h1, h2]
    rw [hratio]
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.atTop_mul_atTop₀ ?_ ?_
    · exact Filter.Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two) tendsto_const_nhds
    · exact Filter.Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two) tendsto_const_nhds

private lemma arctan_sqrt_coeff_radius_ge_one {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜)
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))).radius := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ)
  have h := FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto (L2OpMat m 𝕜) c
    (r := 1) ?_
  · rw [inv_one, ENNReal.coe_one] at h
    exact h
  · have hratio : (fun j : ℕ ↦ ‖c (j + 1)‖ / ‖c j‖) =
        fun j : ℕ ↦ 1 - 2 / (2 * (j : ℝ) + 3) := by
      ext j
      simp only [c, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      push_cast
      have h1 : (0 : ℝ) < 2 * j + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * j + 3 := by positivity
      field_simp [h1.ne', h2.ne']
      ring
    rw [hratio, show ((1 : NNReal) : ℝ) = 1 - 0 by norm_num]
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact Filter.Tendsto.atTop_add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two) tendsto_const_nhds

private lemma l2OpMat_contDiff_ofScalars_top {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m]
    (c : ℕ → ℝ) (hr : (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).radius = ⊤) :
    ContDiff ℝ ⊤ (fun x : L2OpMat m 𝕜 ↦ ∑' j : ℕ, c j • x ^ j) := by
  let p := FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c
  have hrad : (0 : ℝ≥0∞) < p.radius := by simp [p, hr]
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hrad
  have hcd_L2 : ContDiffOn ℝ ⊤ p.sum (Metric.eball (0 : L2OpMat m 𝕜) p.radius) :=
    (hp.analyticOnNhd.contDiffOn Metric.isOpen_eball.uniqueDiffOn).of_le le_top
  rw [hr, Metric.eball_top, contDiffOn_univ] at hcd_L2
  refine contDiffOn_univ.mp (hcd_L2.contDiffOn.congr fun x _ ↦ ?_)
  rw [FormalMultilinearSeries.sum]
  exact tsum_congr fun j ↦ (FormalMultilinearSeries.ofScalars_apply_eq c x j).symm

private lemma l2OpMat_contDiffOn_ofScalars_unitBall {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] (c : ℕ → ℝ)
    (hr : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).radius) :
    ContDiffOn ℝ ⊤ (fun x : L2OpMat m 𝕜 ↦ ∑' j : ℕ, c j • x ^ j)
      (Metric.eball (0 : L2OpMat m 𝕜) 1) := by
  let p := FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c
  have hrad : (0 : ℝ≥0∞) < p.radius := lt_of_lt_of_le zero_lt_one hr
  have hp : HasFPowerSeriesOnBall p.sum p 0 1 := (p.hasFPowerSeriesOnBall hrad).mono zero_lt_one hr
  have hcd_L2 : ContDiffOn ℝ ⊤ p.sum (Metric.eball (0 : L2OpMat m 𝕜) 1) :=
    (hp.analyticOnNhd.contDiffOn Metric.isOpen_eball.uniqueDiffOn).of_le le_top
  refine hcd_L2.congr fun x _ ↦ ?_
  rw [FormalMultilinearSeries.sum]
  exact tsum_congr fun j ↦ (FormalMultilinearSeries.ofScalars_apply_eq c x j).symm

private lemma l2OpMat_ringInverse_contDiffAt {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x₀ : L2OpMat (Fin k) 𝕜} (hU : IsUnit x₀) :
    ContDiffAt ℝ ⊤ (Ring.inverse : L2OpMat (Fin k) 𝕜 → L2OpMat (Fin k) 𝕜) x₀ :=
  contDiffAt_ringInverse ℝ hU.unit

private lemma l2OpMat_norm_eq_toEuclideanCLM {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] (A : Matrix m m 𝕜) :
    ‖(A : L2OpMat m 𝕜)‖ = ‖toEuclideanCLM (𝕜 := 𝕜) A‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM (𝕜 := 𝕜) A).symm

private lemma l2Op_eigenvalue_le_toEuclideanCLM {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin k) (Fin k) 𝕜} (hB : B.IsHermitian) (i : Fin k) :
    ‖hB.eigenvalues i‖ ≤ ‖toEuclideanCLM (n := Fin k) (𝕜 := 𝕜) B‖ := by
  have h1 : ‖hB.eigenvalues i‖ ≤ ‖hB.eigenvalues‖ := norm_le_pi_norm hB.eigenvalues i
  rwa [← Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB,
    ← Matrix.l2_opNorm_toEuclideanCLM] at h1

end L2OpSeriesBridge

section FrobeniusL2OpTransport

variable {𝕜 : Type*} [RCLike 𝕜]

private def l2OpMatContEquiv (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix m m 𝕜 ≃L[ℝ] L2OpMat m 𝕜 :=
  let _ : FiniteDimensional ℝ (L2OpMat m 𝕜) := Module.Finite.equiv (l2OpMatEquiv m 𝕜)
  { toLinearEquiv := l2OpMatEquiv m 𝕜
    continuous_toFun := LinearMap.continuous_of_finiteDimensional (l2OpMatEquiv m 𝕜).toLinearMap
    continuous_invFun :=
      LinearMap.continuous_of_finiteDimensional (l2OpMatEquiv m 𝕜).symm.toLinearMap }

private lemma contDiff_ofScalars_top_frobenius {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℕ → ℝ) (hr : (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).radius = ⊤) :
    ContDiff ℝ ⊤ (fun A : Matrix m m 𝕜 ↦ ∑' j : ℕ, (c j : 𝕜) • A ^ j) := by
  let eqv := l2OpMatContEquiv (𝕜 := 𝕜) m
  have hcomp : ContDiff ℝ ⊤
      (fun A : Matrix m m 𝕜 ↦ eqv.symm (∑' j : ℕ, c j • (eqv A) ^ j)) :=
    eqv.symm.contDiff.comp ((l2OpMat_contDiff_ofScalars_top c hr).comp eqv.contDiff)
  refine contDiffOn_univ.mp (hcomp.contDiffOn.congr fun A _ ↦ ?_)
  have hsum := ((FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).hasSum
    (x := eqv A) (by rw [hr, Metric.eball_top]; exact Set.mem_univ _)).summable
  have hsum' : Summable (fun j : ℕ ↦ c j • (eqv A) ^ j) :=
    hsum.congr fun j ↦ FormalMultilinearSeries.ofScalars_apply_eq c (eqv A) j
  have hsmul : ∀ j : ℕ, eqv.symm (c j • (eqv A) ^ j) = (c j : 𝕜) • A ^ j := fun j ↦ by
    change c j • A ^ j = (c j : 𝕜) • A ^ j
    exact RCLike.real_smul_eq_coe_smul (c j) (A ^ j)
  rw [← tsum_congr hsmul]
  exact (eqv.symm.toContinuousLinearMap.map_tsum hsum').symm

private lemma contDiffOn_ofScalars_unitBall_frobenius {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℕ → ℝ)
    (hr : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).radius) :
    ContDiffOn ℝ ⊤ (fun A : Matrix m m 𝕜 ↦ ∑' j : ℕ, (c j : 𝕜) • A ^ j)
      {A : Matrix m m 𝕜 | ‖toEuclideanCLM (𝕜 := 𝕜) A‖ < 1} := by
  let eqv := l2OpMatContEquiv (𝕜 := 𝕜) m
  have hmaps : Set.MapsTo eqv {A : Matrix m m 𝕜 | ‖toEuclideanCLM (𝕜 := 𝕜) A‖ < 1}
      (Metric.eball (0 : L2OpMat m 𝕜) 1) := by
    intro A hA
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    have hnorm_eq : ‖eqv A‖ = ‖toEuclideanCLM (𝕜 := 𝕜) A‖ :=
      l2OpMat_norm_eq_toEuclideanCLM A
    rw [hnorm_eq]
    exact hA
  have hcomp : ContDiffOn ℝ ⊤
      (fun A : Matrix m m 𝕜 ↦ eqv.symm (∑' j : ℕ, c j • (eqv A) ^ j))
      {A : Matrix m m 𝕜 | ‖toEuclideanCLM (𝕜 := 𝕜) A‖ < 1} :=
    eqv.symm.contDiff.comp_contDiffOn
      ((l2OpMat_contDiffOn_ofScalars_unitBall c hr).comp eqv.contDiff.contDiffOn hmaps)
  refine hcomp.congr fun A hA ↦ ?_
  have hmem : eqv A ∈ Metric.eball (0 : L2OpMat m 𝕜)
      (FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).radius :=
    Metric.eball_subset_eball hr (hmaps hA)
  have hsum := ((FormalMultilinearSeries.ofScalars (L2OpMat m 𝕜) c).hasSum hmem).summable
  have hsum' : Summable (fun j : ℕ ↦ c j • (eqv A) ^ j) :=
    hsum.congr fun j ↦ FormalMultilinearSeries.ofScalars_apply_eq c (eqv A) j
  have hsmul : ∀ j : ℕ, eqv.symm (c j • (eqv A) ^ j) = (c j : 𝕜) • A ^ j := fun j ↦ by
    change c j • A ^ j = (c j : 𝕜) • A ^ j
    exact RCLike.real_smul_eq_coe_smul (c j) (A ^ j)
  rw [← tsum_congr hsmul]
  exact (eqv.symm.toContinuousLinearMap.map_tsum hsum').symm

private lemma matrix_inv_contDiffAt {k : ℕ} {A₀ : Matrix (Fin k) (Fin k) 𝕜}
    (hU : IsUnit A₀) :
    ContDiffAt ℝ ⊤ (fun A : Matrix (Fin k) (Fin k) 𝕜 ↦ A⁻¹) A₀ := by
  let eqv := l2OpMatContEquiv (𝕜 := 𝕜) (Fin k)
  have hU_L2 : IsUnit (eqv A₀) := hU
  have hinv_L2 := l2OpMat_ringInverse_contDiffAt hU_L2
  have hcomp : ContDiffAt ℝ ⊤
      (fun A : Matrix (Fin k) (Fin k) 𝕜 ↦ eqv.symm (Ring.inverse (eqv A))) A₀ :=
    eqv.symm.contDiff.contDiffAt.comp A₀ (hinv_L2.comp A₀ eqv.contDiff.contDiffAt)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun A ↦
    Matrix.nonsing_inv_eq_ringInverse A)

end FrobeniusL2OpTransport

/-! ### Grassmannian Local Inverse, Parallel Transport Isometry, and Smoothness -/

section GrassmannGeometry

variable {𝕜 : Type*} [RCLike 𝕜]

private def conjTransposeMatCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by rw [RingHom.id_apply, conjTranspose_smul, star_trivial] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def rectMulCLM (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ]
      Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
  let L : Matrix (Fin l) (Fin m) 𝕜 →ₗ[ℝ]
      Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
    { toFun := fun A ↦
        let LA : Matrix (Fin m) (Fin r) 𝕜 →ₗ[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
          { toFun := fun B ↦ A * B
            map_add' := fun B C ↦ Matrix.mul_add A B C
            map_smul' := fun c B ↦ by simp [Matrix.mul_smul] }
        { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private lemma isHermitian_conjTranspose_mul_self' {m r : Type*} [Fintype m]
    (A : Matrix m r 𝕜) : (Aᴴ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

private lemma isHermitian_mul_conjTranspose_self' {m r : Type*} [Fintype r]
    (A : Matrix m r 𝕜) : (A * Aᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

private lemma posSemidef_mul_conjTranspose_self' {m r : Type*} [Finite m] [Fintype r]
    (A : Matrix m r 𝕜) : (A * Aᴴ).PosSemidef := by
  have := Fintype.ofFinite m
  simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Aᴴ

private lemma cfc_conjTranspose_eq' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (_hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A)ᴴ = cfc f A :=
  (isHermitian_iff_isSelfAdjoint.2 (IsSelfAdjoint.cfc (a := A) (f := f))).eq

private lemma cfc_zero_eq_smul_one {m : Type*} [Fintype m] [DecidableEq m] (f : ℝ → ℝ) :
    cfc f (0 : Matrix m m 𝕜) = (f 0 : 𝕜) • (1 : Matrix m m 𝕜) := by
  have hZ : (0 : Matrix m m 𝕜).IsHermitian := isHermitian_zero
  rw [cfc_congr (a := (0 : Matrix m m 𝕜)) (f := f) (g := fun _ ↦ f 0) fun t ht ↦ by
    have h0 : t = 0 := by
      have hsp : spectrum ℝ (0 : Matrix m m 𝕜) ⊆ {0} := by
        intro x hx
        by_contra hne
        have hx0 : (x : 𝕜) ≠ 0 := by exact_mod_cast hne
        have hu : IsUnit (algebraMap ℝ (Matrix m m 𝕜) x - 0) := by
          rw [sub_zero, Algebra.algebraMap_eq_smul_one,
            show (x : ℝ) • (1 : Matrix m m 𝕜) = (x : 𝕜) • 1 from
              RCLike.real_smul_eq_coe_smul x 1]
          exact IsUnit.of_mul_eq_one ((x⁻¹ : 𝕜) • 1) (by
            rw [smul_mul_smul_comm, mul_inv_cancel₀ hx0, one_smul, Matrix.mul_one])
        exact hx hu
      exact hsp ht
    rw [h0]]
  rw [cfc_const (f 0) (0 : Matrix m m 𝕜) hZ.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  exact RCLike.real_smul_eq_coe_smul (f 0) 1

private lemma spectrum_nonneg_of_posSemidef' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : t ∈ spectrum ℝ A) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg hA.nonneg ht



private lemma spectrum_conjTranspose_mul_lt_of_norm_lt {n k : ℕ}
    {Δ : Matrix (Fin n) (Fin k) 𝕜} {r : ℝ} (hr : 0 < r) (hΔ : ‖Δ‖ < r)
    {t : ℝ} (ht : t ∈ spectrum ℝ (Δᴴ * Δ)) : 0 ≤ t ∧ t < r ^ 2 := by
  have hPSD : (Δᴴ * Δ).PosSemidef := posSemidef_conjTranspose_mul_self Δ
  have hA : (Δᴴ * Δ).IsHermitian := hPSD.isHermitian
  refine ⟨spectrum_nonneg_of_posSemidef' hPSD ht, ?_⟩
  have heig : ∃ i : Fin k, hA.eigenvalues i = t := by
    by_contra hne
    push Not at hne
    set U : Matrix (Fin k) (Fin k) 𝕜 := ↑hA.eigenvectorUnitary
    have hU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hU' : star U * U = 1 := Unitary.coe_star_mul_self _
    have hspec : Δᴴ * Δ = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
      simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hdiag : IsUnit (diagonal fun i ↦ ((t - hA.eigenvalues i : ℝ) : 𝕜)) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
      refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      have hsub : t - hA.eigenvalues i ≠ 0 := sub_ne_zero.mpr (hne i).symm
      exact_mod_cast hsub
    have hmul_eq : (t : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜) - Δᴴ * Δ =
        U * diagonal (fun i ↦ ((t - hA.eigenvalues i : ℝ) : 𝕜)) * star U := by
      have h1 : (t : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜) =
          U * diagonal (fun _ ↦ (t : 𝕜)) * star U := by
        have hdiag_t : diagonal (fun _ : Fin k ↦ (t : 𝕜)) = (t : 𝕜) • 1 := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      conv_lhs => rw [h1, hspec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
    have hU1 : IsUnit U := IsUnit.of_mul_eq_one (star U) hU
    have hU2 : IsUnit (star U) := IsUnit.of_mul_eq_one U hU'
    have hunit : IsUnit (algebraMap ℝ (Matrix (Fin k) (Fin k) 𝕜) t - Δᴴ * Δ) := by
      rw [Algebra.algebraMap_eq_smul_one,
        show (t : ℝ) • (1 : Matrix (Fin k) (Fin k) 𝕜) = (t : 𝕜) • 1 from
          RCLike.real_smul_eq_coe_smul t 1, hmul_eq]
      exact (hU1.mul hdiag).mul hU2
    exact ht hunit
  obtain ⟨i, rfl⟩ := heig
  have htr : RCLike.re (Δᴴ * Δ).trace = ∑ j : Fin k, hA.eigenvalues j := by
    have htr_eq := hA.trace_cfc (fun x : ℝ ↦ x)
    rw [cfc_id' ℝ (Δᴴ * Δ) hA.isSelfAdjoint] at htr_eq
    simp only [htr_eq, map_sum, RCLike.ofReal_re]
  have hnorm_sq : ‖Δ‖ ^ 2 = RCLike.re (Δᴴ * Δ).trace := by
    have h1 : ((‖Δ‖ ^ 2 : ℝ) : 𝕜) = ⟪Δ, Δ⟫_𝕜 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [frobenius_inner_eq_trace_conjTranspose_mul] at h1
    have h2 := congrArg RCLike.re h1
    simpa using h2
  have hle_sum : hA.eigenvalues i ≤ ∑ j : Fin k, hA.eigenvalues j :=
    Finset.single_le_sum (fun j _ ↦ hPSD.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hsq : ‖Δ‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg Δ]
  linarith



/-- When `X ∈ stiefelSet 𝕜 n k`, `Xᴴ * Δ = 0`, and `‖Δ‖ < π / 2`, the overlap
`Xᴴ * grassExp X Δ` is positive definite. -/
theorem grassExp_conjTranspose_mul_posDef {n k : ℕ} {X Δ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0) (hnorm : ‖Δ‖ < Real.pi / 2) :
    (Xᴴ * grassExp X Δ).PosDef := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Δᴴ * Δ
  have hPSD : A.PosSemidef := posSemidef_conjTranspose_mul_self Δ
  have hA : A.IsHermitian := hPSD.isHermitian
  have hCeq : Xᴴ * grassExp X Δ = cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A := by
    rw [grassExp_def, Matrix.mul_add, ← Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul, ← Matrix.mul_assoc, hΔ,
      Matrix.zero_mul, add_zero]
  rw [hCeq]
  have hCherm : (cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc
  rw [hCherm.posDef_iff_eigenvalues_pos]
  intro i
  have heig_cfc :
      hCherm.eigenvalues i ∈ spectrum ℝ (cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A) :=
    hCherm.eigenvalues_mem_spectrum_real i
  rw [cfc_map_spectrum (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A hA.isSelfAdjoint] at heig_cfc
  obtain ⟨t, ht, hteq⟩ := heig_cfc
  obtain ⟨_, ht_lt⟩ := spectrum_conjTranspose_mul_lt_of_norm_lt (by positivity) hnorm ht
  have hsqrt_nonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt_lt : Real.sqrt t < Real.pi / 2 := (Real.sqrt_lt' (by positivity)).mpr ht_lt
  rw [← hteq]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hsqrt_nonneg], hsqrt_lt⟩

/-- `grassLog X (grassExp X Δ) = Δ` whenever `X ∈ stiefelSet 𝕜 n k`, `Xᴴ * Δ = 0`, and
`‖Δ‖ < π / 2`. -/
theorem grassLog_grassExp {n k : ℕ} {X Δ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0) (hnorm : ‖Δ‖ < Real.pi / 2) :
    grassLog X (grassExp X Δ) = Δ := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Δᴴ * Δ
  have hPSD : A.PosSemidef := posSemidef_conjTranspose_mul_self Δ
  have hA : A.IsHermitian := hPSD.isHermitian
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  set C : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A
  have hXY : Xᴴ * grassExp X Δ = C := by
    rw [grassExp_def, Matrix.mul_add, ← Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul, ← Matrix.mul_assoc, hΔ,
      Matrix.zero_mul, add_zero]
  have h1XX : (1 - X * Xᴴ) * grassExp X Δ =
      Δ * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A := by
    have h1X : (1 - X * Xᴴ) * X = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one, sub_self]
    have h1Δ : (1 - X * Xᴴ) * Δ = Δ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hΔ, Matrix.mul_zero, sub_zero]
    rw [grassExp_def, Matrix.mul_add, ← Matrix.mul_assoc, h1X, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, h1Δ]
  have hCinv : C⁻¹ = cfc (fun t : ℝ ↦ (Real.cos (Real.sqrt t))⁻¹) A := by
    have hne : ∀ t ∈ spectrum ℝ A, Real.cos (Real.sqrt t) ≠ 0 := by
      intro t ht
      obtain ⟨_, ht_lt⟩ := spectrum_conjTranspose_mul_lt_of_norm_lt (by positivity) hnorm ht
      have hsqrt_lt : Real.sqrt t < Real.pi / 2 := (Real.sqrt_lt' (by positivity)).mpr ht_lt
      have hsqrt_nonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hsqrt_nonneg], hsqrt_lt⟩).ne'
    rw [Matrix.nonsing_inv_eq_ringInverse,
      ← cfc_inv _ A hne (A.finite_real_spectrum.continuousOn _) hAsa]
  set η : ℝ → ℝ := fun t ↦ Real.sinc (Real.sqrt t) * (Real.cos (Real.sqrt t))⁻¹
  have hZ : (1 - X * Xᴴ) * grassExp X Δ * (Xᴴ * grassExp X Δ)⁻¹ = Δ * cfc η A := by
    rw [h1XX, hXY, hCinv, Matrix.mul_assoc,
      ← cfc_mul (fun t : ℝ ↦ Real.sinc (Real.sqrt t))
        (fun t : ℝ ↦ (Real.cos (Real.sqrt t))⁻¹) A
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hZZ : (Δ * cfc η A)ᴴ * (Δ * cfc η A) =
      cfc (fun t : ℝ ↦ (Real.tan (Real.sqrt t)) ^ 2) A := by
    calc (Δ * cfc η A)ᴴ * (Δ * cfc η A)
        = (cfc η A)ᴴ * (Δᴴ * Δ) * cfc η A := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = cfc η A * A * cfc η A := by rw [cfc_conjTranspose_eq' hA η]
      _ = cfc (fun t ↦ t * (η t) ^ 2) A := by
            nth_rw 2 [← cfc_id' ℝ A hAsa]
            rw [← cfc_mul η (fun x : ℝ ↦ x) A (A.finite_real_spectrum.continuousOn _)
              (A.finite_real_spectrum.continuousOn _),
              ← cfc_mul (fun t ↦ η t * t) η A (A.finite_real_spectrum.continuousOn _)
              (A.finite_real_spectrum.continuousOn _)]
            exact cfc_congr fun t _ ↦ by simp [sq]; ring
      _ = cfc (fun t : ℝ ↦ (Real.tan (Real.sqrt t)) ^ 2) A := by
            refine cfc_congr fun t ht ↦ ?_
            obtain ⟨ht0, ht_lt⟩ :=
              spectrum_conjTranspose_mul_lt_of_norm_lt (by positivity) hnorm ht
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp [η]
            · have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
              have hsqrt_lt : Real.sqrt t < Real.pi / 2 := (Real.sqrt_lt' (by positivity)).mpr ht_lt
              have hcos_ne : Real.cos (Real.sqrt t) ≠ 0 :=
                (Real.cos_pos_of_mem_Ioo
                  ⟨by linarith [Real.pi_pos, Real.sqrt_nonneg t], hsqrt_lt⟩).ne'
              dsimp only [η]
              rw [Real.sinc_of_ne_zero hsq_ne, Real.tan_eq_sin_div_cos, mul_pow, div_pow, inv_pow]
              have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
              field_simp [hsq_ne, hcos_ne]
              rw [hsq]
              ring
  set φ : ℝ → ℝ := fun t ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t
  have hcomp : cfc η A * cfc φ (cfc (fun t : ℝ ↦ (Real.tan (Real.sqrt t)) ^ 2) A) = 1 := by
    rw [← cfc_comp' φ (fun t : ℝ ↦ (Real.tan (Real.sqrt t)) ^ 2) A
      ((A.finite_real_spectrum.image _).continuousOn _) (A.finite_real_spectrum.continuousOn _)
      hAsa, ← cfc_mul η (fun x ↦ φ ((Real.tan (Real.sqrt x)) ^ 2)) A
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    calc cfc (fun x ↦ η x * φ ((Real.tan (Real.sqrt x)) ^ 2)) A
        = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
            refine cfc_congr fun t ht ↦ ?_
            obtain ⟨ht0, ht_lt⟩ :=
              spectrum_conjTranspose_mul_lt_of_norm_lt (by positivity) hnorm ht
            have hsqrt_lt : Real.sqrt t < Real.pi / 2 := (Real.sqrt_lt' (by positivity)).mpr ht_lt
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp [η, φ]
            · have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
              have htan_pos : 0 < Real.tan (Real.sqrt t) :=
                Real.tan_pos_of_pos_of_lt_pi_div_two hsq_pos hsqrt_lt
              have htan_sq_ne : (Real.tan (Real.sqrt t)) ^ 2 ≠ 0 := (pow_pos htan_pos 2).ne'
              dsimp only [η, φ]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htan_sq_ne), Real.sqrt_sq htan_pos.le,
                Real.arctan_tan (by linarith [Real.pi_pos]) hsqrt_lt,
                Real.sinc_of_ne_zero hsq_pos.ne', Real.tan_eq_sin_div_cos]
              have hcos_ne : Real.cos (Real.sqrt t) ≠ 0 :=
                (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsqrt_lt⟩).ne'
              have hsin_ne : Real.sin (Real.sqrt t) ≠ 0 :=
                (Real.sin_pos_of_pos_of_lt_pi hsq_pos (by linarith [Real.pi_pos])).ne'
              field_simp [hsq_pos.ne', hcos_ne, hsin_ne]
      _ = 1 := by
            rw [cfc_const 1 A hAsa, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [grassLog_def]
  dsimp only
  rw [hZ, hZZ, Matrix.mul_assoc, hcomp, Matrix.mul_one]

/-- `grassTransOfLog X Δ Δ'` is horizontal at `grassExp X Δ`:
`(grassExp X Δ)ᴴ * grassTransOfLog X Δ Δ' = 0`. -/
theorem grassTransOfLog_tangent {n k : ℕ} {X Δ Δ' : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0) (hΔ' : Xᴴ * Δ' = 0) :
    (grassExp X Δ)ᴴ * grassTransOfLog X Δ Δ' = 0 := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Δᴴ * Δ
  set B : Matrix (Fin n) (Fin n) 𝕜 := Δ * Δᴴ
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_self' Δ
  have hB : B.IsHermitian := isHermitian_mul_conjTranspose_self' Δ
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  set C : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A
  set S : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A
  set C_left : Matrix (Fin n) (Fin n) 𝕜 := cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) B
  have hCh : Cᴴ = C := cfc_conjTranspose_eq' hA _
  have hSh : Sᴴ = S := cfc_conjTranspose_eq' hA _
  have hCLh : C_leftᴴ = C_left := cfc_conjTranspose_eq' hB _
  have hBX : B * X = X * (0 : Matrix (Fin k) (Fin k) 𝕜) := by
    have hΔX : Δᴴ * X = 0 := by
      calc Δᴴ * X = (Xᴴ * Δ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = 0 := by rw [hΔ, conjTranspose_zero]
    rw [Matrix.mul_assoc Δ Δᴴ X, hΔX, Matrix.mul_zero, Matrix.mul_zero]
  have hCL_X : C_left * X = 0 := by
    rw [hB.cfc_mul_eq_mul_cfc isHermitian_zero hBX, cfc_zero_eq_smul_one, Real.sqrt_zero,
      Real.cos_zero, sub_self, RCLike.ofReal_zero, zero_smul, Matrix.mul_zero]
  have hX_CL : Xᴴ * C_left = 0 := by
    calc Xᴴ * C_left = (C_left * X)ᴴ := by rw [conjTranspose_mul, hCLh]
      _ = 0 := by rw [hCL_X, conjTranspose_zero]
  have hΔh_CL : Δᴴ * C_left = (C - 1) * Δᴴ := by
    have hinter : A * Δᴴ = Δᴴ * B := by simp only [A, B, Matrix.mul_assoc]
    have h1 : cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) A * Δᴴ = Δᴴ * C_left :=
      hA.cfc_mul_eq_mul_cfc hB hinter _
    have hsub : cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) A = C - 1 := by
      rw [cfc_sub (a := A) (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (fun _ : ℝ ↦ (1 : ℝ)),
        cfc_const 1 A hAsa, Algebra.algebraMap_eq_smul_one, one_smul]
    rw [← h1, hsub]
  set T : Matrix (Fin n) (Fin k) 𝕜 := grassTransOfLog X Δ Δ'
  have hXT : Xᴴ * T = -(S * (Δᴴ * Δ')) := by
    calc Xᴴ * T
        = Xᴴ * Δ' + (Xᴴ * C_left) * Δ' - (Xᴴ * X) * S * Δᴴ * Δ' := by
            simp only [T, grassTransOfLog_def, C_left, S, A, B, Matrix.mul_add, Matrix.mul_sub,
              Matrix.mul_assoc]
      _ = -(S * (Δᴴ * Δ')) := by
            rw [hΔ', hX_CL, Matrix.zero_mul, add_zero, zero_sub,
              conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul, Matrix.mul_assoc]
  have hΔT : Δᴴ * T = C * (Δᴴ * Δ') := by
    have hΔX : Δᴴ * X = 0 := by
      calc Δᴴ * X = (Xᴴ * Δ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = 0 := by rw [hΔ, conjTranspose_zero]
    calc Δᴴ * T
        = Δᴴ * Δ' + (Δᴴ * C_left) * Δ' - (Δᴴ * X) * S * Δᴴ * Δ' := by
            simp only [T, grassTransOfLog_def, C_left, S, A, B, Matrix.mul_add, Matrix.mul_sub,
              Matrix.mul_assoc]
      _ = Δᴴ * Δ' + (C - 1) * (Δᴴ * Δ') := by
            rw [hΔh_CL, hΔX, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
              Matrix.mul_assoc]
      _ = C * (Δᴴ * Δ') := by
            rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have hCS : C * S = S * C := by
    rw [← cfc_mul (fun t : ℝ ↦ Real.cos (Real.sqrt t))
        (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A,
      ← cfc_mul (fun t : ℝ ↦ Real.sinc (Real.sqrt t))
        (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  calc (grassExp X Δ)ᴴ * T
      = (C * Xᴴ + S * Δᴴ) * T := by
          simp only [grassExp_def, conjTranspose_add, conjTranspose_mul, C, S, A]
          rw [hCh, hSh]
    _ = C * (Xᴴ * T) + S * (Δᴴ * T) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = -(C * S * (Δᴴ * Δ')) + (S * C * (Δᴴ * Δ')) := by
          rw [hXT, hΔT, Matrix.mul_neg, Matrix.mul_assoc C S, Matrix.mul_assoc S C]
    _ = 0 := by rw [hCS, neg_add_cancel]

/-- `grassTrans X Y Δ'` is horizontal at `Y` whenever `X, Y ∈ stiefelSet 𝕜 n k`,
`(Xᴴ * Y).PosDef`, and `Xᴴ * Δ' = 0`. -/
theorem grassTrans_tangent {n k : ℕ} {X Y Δ' : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hPos : (Xᴴ * Y).PosDef)
    (hΔ' : Xᴴ * Δ' = 0) :
    Yᴴ * grassTrans X Y Δ' = 0 := by
  have h := grassTransOfLog_tangent hX (grassLog_tangent hX Y) hΔ'
  rwa [grassExp_grassLog_of_posDef hX hY hPos] at h

/-- `grassTransOfLog X Δ` preserves the `k × k` Gram matrix `Δ₁ᴴ * Δ₂` on horizontal
tangent vectors (`Xᴴ * Δ = Xᴴ * Δ₁ = Xᴴ * Δ₂ = 0`). -/
theorem grassTransOfLog_conjTranspose_mul {n k : ℕ}
    {X Δ Δ₁ Δ₂ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0)
    (hΔ₁ : Xᴴ * Δ₁ = 0) (hΔ₂ : Xᴴ * Δ₂ = 0) :
    (grassTransOfLog X Δ Δ₁)ᴴ * grassTransOfLog X Δ Δ₂ = Δ₁ᴴ * Δ₂ := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Δᴴ * Δ
  set B : Matrix (Fin n) (Fin n) 𝕜 := Δ * Δᴴ
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_self' Δ
  have hB_PSD : B.PosSemidef := posSemidef_mul_conjTranspose_self' Δ
  have hB : B.IsHermitian := hB_PSD.isHermitian
  have hBsa : IsSelfAdjoint B := hB.isSelfAdjoint
  set S : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A
  set C_left : Matrix (Fin n) (Fin n) 𝕜 := cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) B
  set S_left : Matrix (Fin n) (Fin n) 𝕜 := cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) B
  have hSh : Sᴴ = S := cfc_conjTranspose_eq' hA _
  have hCLh : C_leftᴴ = C_left := cfc_conjTranspose_eq' hB _
  have hBX : B * X = X * (0 : Matrix (Fin k) (Fin k) 𝕜) := by
    have hΔX : Δᴴ * X = 0 := by
      calc Δᴴ * X = (Xᴴ * Δ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = 0 := by rw [hΔ, conjTranspose_zero]
    rw [Matrix.mul_assoc Δ Δᴴ X, hΔX, Matrix.mul_zero, Matrix.mul_zero]
  have hCL_X : C_left * X = 0 := by
    rw [hB.cfc_mul_eq_mul_cfc isHermitian_zero hBX, cfc_zero_eq_smul_one, Real.sqrt_zero,
      Real.cos_zero, sub_self, RCLike.ofReal_zero, zero_smul, Matrix.mul_zero]
  have hX_CL : Xᴴ * C_left = 0 := by
    calc Xᴴ * C_left = (C_left * X)ᴴ := by rw [conjTranspose_mul, hCLh]
      _ = 0 := by rw [hCL_X, conjTranspose_zero]
  have hΔS : Δ * S = S_left * Δ := by
    have hinter : B * Δ = Δ * A := by simp only [A, B, Matrix.mul_assoc]
    exact (hB.cfc_mul_eq_mul_cfc hA hinter _).symm
  have hSΔh : S * Δᴴ = Δᴴ * S_left := by
    have hinter : A * Δᴴ = Δᴴ * B := by simp only [A, B, Matrix.mul_assoc]
    exact hA.cfc_mul_eq_mul_cfc hB hinter _
  have hsum_id : (1 + C_left) * (1 + C_left) + Δ * (S * S) * Δᴴ = 1 := by
    have h1CL : 1 + C_left = cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) B := by
      rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) 𝕜), ← Algebra.algebraMap_eq_smul_one,
        ← cfc_const (1 : ℝ) B hBsa, ← cfc_add (a := B) (fun _ : ℝ ↦ (1 : ℝ))
          (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1)]
      exact cfc_congr fun t _ ↦ by ring
    have hsq1 : (1 + C_left) * (1 + C_left) =
        cfc (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2) B := by
      rw [h1CL, ← cfc_mul (fun t : ℝ ↦ Real.cos (Real.sqrt t)) _ B]
      exact cfc_congr fun t _ ↦ by ring
    have hsq2 : Δ * (S * S) * Δᴴ =
        cfc (fun t : ℝ ↦ t * (Real.sinc (Real.sqrt t)) ^ 2) B := by
      calc Δ * (S * S) * Δᴴ = (Δ * S) * (S * Δᴴ) := by simp only [Matrix.mul_assoc]
        _ = (S_left * Δ) * (Δᴴ * S_left) := by rw [hΔS, hSΔh]
        _ = S_left * B * S_left := by simp only [B, Matrix.mul_assoc]
        _ = cfc (fun t : ℝ ↦ t * (Real.sinc (Real.sqrt t)) ^ 2) B := by
            nth_rw 1 [← cfc_id' ℝ B hBsa]
            rw [← cfc_mul (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (fun x : ℝ ↦ x) B,
              ← cfc_mul (fun t ↦ Real.sinc (Real.sqrt t) * t)
                (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) B]
            exact cfc_congr fun t _ ↦ by simp [sq]; ring
    rw [hsq1, hsq2, ← cfc_add (a := B) (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2)
      (fun t : ℝ ↦ t * (Real.sinc (Real.sqrt t)) ^ 2)]
    calc cfc (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2 + t * (Real.sinc (Real.sqrt t)) ^ 2) B
        = cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
            refine cfc_congr fun t ht ↦ ?_
            have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hB_PSD ht
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp
            · have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
              rw [Real.sinc_of_ne_zero hsq_ne, div_pow, ← mul_div_assoc, Real.sq_sqrt ht_pos.le,
                mul_div_cancel_left₀ _ ht_pos.ne', Real.cos_sq_add_sin_sq]
      _ = 1 := by
            rw [cfc_const 1 B hBsa, Algebra.algebraMap_eq_smul_one, one_smul]
  have hT_eq : ∀ Δ' : Matrix (Fin n) (Fin k) 𝕜,
      grassTransOfLog X Δ Δ' = (1 + C_left) * Δ' - X * S * Δᴴ * Δ' := fun Δ' ↦ by
    rw [grassTransOfLog_def, Matrix.add_mul, Matrix.one_mul]
  have hX_left : ∀ Δ' : Matrix (Fin n) (Fin k) 𝕜, Xᴴ * Δ' = 0 →
      ((1 + C_left) * Δ')ᴴ * X = 0 := fun Δ' hΔ' ↦ by
    calc ((1 + C_left) * Δ')ᴴ * X
        = Δ'ᴴ * ((1 + C_left)ᴴ * X) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Δ'ᴴ * ((1 + C_left) * X) := by rw [conjTranspose_add, conjTranspose_one, hCLh]
      _ = Δ'ᴴ * X := by rw [Matrix.add_mul, Matrix.one_mul, hCL_X, add_zero]
      _ = (Xᴴ * Δ')ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = 0 := by rw [hΔ', conjTranspose_zero]
  have hcross1 : ((1 + C_left) * Δ₁)ᴴ * (X * S * Δᴴ * Δ₂) = 0 := by
    calc ((1 + C_left) * Δ₁)ᴴ * (X * S * Δᴴ * Δ₂)
        = (((1 + C_left) * Δ₁)ᴴ * X) * S * Δᴴ * Δ₂ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hX_left Δ₁ hΔ₁, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hcross2 : (X * S * Δᴴ * Δ₁)ᴴ * ((1 + C_left) * Δ₂) = 0 := by
    calc (X * S * Δᴴ * Δ₁)ᴴ * ((1 + C_left) * Δ₂)
        = (((1 + C_left) * Δ₂)ᴴ * (X * S * Δᴴ * Δ₁))ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((((1 + C_left) * Δ₂)ᴴ * X) * S * Δᴴ * Δ₁)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hX_left Δ₂ hΔ₂, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
            conjTranspose_zero]
  rw [hT_eq Δ₁, hT_eq Δ₂]
  calc ((1 + C_left) * Δ₁ - X * S * Δᴴ * Δ₁)ᴴ *
          ((1 + C_left) * Δ₂ - X * S * Δᴴ * Δ₂)
      = ((1 + C_left) * Δ₁)ᴴ * ((1 + C_left) * Δ₂) -
          ((1 + C_left) * Δ₁)ᴴ * (X * S * Δᴴ * Δ₂) -
          (X * S * Δᴴ * Δ₁)ᴴ * ((1 + C_left) * Δ₂) +
          (X * S * Δᴴ * Δ₁)ᴴ * (X * S * Δᴴ * Δ₂) := by
          simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    _ = Δ₁ᴴ * ((1 + C_left) * (1 + C_left)) * Δ₂ +
          Δ₁ᴴ * (Δ * S * (Xᴴ * X) * S * Δᴴ) * Δ₂ := by
          rw [hcross1, hcross2, sub_zero, sub_zero]
          simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, hCLh, hSh,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Δ₁ᴴ * ((1 + C_left) * (1 + C_left) + Δ * (S * S) * Δᴴ) * Δ₂ := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Δ₁ᴴ * Δ₂ := by rw [hsum_id, Matrix.mul_one]

/-- `grassTransOfLog X Δ` preserves the Frobenius inner product on horizontal tangent vectors. -/
theorem grassTransOfLog_inner {n k : ℕ} {X Δ Δ₁ Δ₂ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0)
    (hΔ₁ : Xᴴ * Δ₁ = 0) (hΔ₂ : Xᴴ * Δ₂ = 0) :
    ⟪grassTransOfLog X Δ Δ₁, grassTransOfLog X Δ Δ₂⟫_𝕜 =
      ⟪Δ₁, Δ₂⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    grassTransOfLog_conjTranspose_mul hX hΔ hΔ₁ hΔ₂]

/-- `grassTransOfLog X Δ` preserves the real Frobenius inner product `RCLike.re ⟪·, ·⟫_𝕜`
on horizontal tangent vectors. -/
theorem grassTransOfLog_re_inner {n k : ℕ} {X Δ Δ₁ Δ₂ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0)
    (hΔ₁ : Xᴴ * Δ₁ = 0) (hΔ₂ : Xᴴ * Δ₂ = 0) :
    RCLike.re ⟪grassTransOfLog X Δ Δ₁, grassTransOfLog X Δ Δ₂⟫_𝕜 =
      RCLike.re ⟪Δ₁, Δ₂⟫_𝕜 := by
  rw [grassTransOfLog_inner hX hΔ hΔ₁ hΔ₂]

/-- `grassTransOfLog X Δ` preserves the Frobenius norm on horizontal tangent vectors. -/
theorem grassTransOfLog_norm {n k : ℕ} {X Δ Δ' : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0) (hΔ' : Xᴴ * Δ' = 0) :
    ‖grassTransOfLog X Δ Δ'‖ = ‖Δ'‖ := by
  have hsq : ‖grassTransOfLog X Δ Δ'‖ ^ 2 = ‖Δ'‖ ^ 2 := by
    have h1 := grassTransOfLog_re_inner hX hΔ hΔ' hΔ'
    simpa [inner_self_eq_norm_sq_to_K] using h1
  nlinarith [norm_nonneg (grassTransOfLog X Δ Δ'), norm_nonneg Δ']

private lemma cfc_eq_tsum_of_hasSum {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℕ → ℝ) (f : ℝ → ℝ) {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hf : ∀ i : m, HasSum (fun j : ℕ ↦ c j * (hA.eigenvalues i) ^ j) (f (hA.eigenvalues i))) :
    cfc f A = ∑' j : ℕ, (c j : 𝕜) • A ^ j := by
  set U : Matrix m m 𝕜 := ↑hA.eigenvectorUnitary
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hpow : ∀ j : ℕ,
      A ^ j = U * diagonal (fun i ↦ ((hA.eigenvalues i ^ j : ℝ) : 𝕜)) * star U := by
    intro j
    induction j with
    | zero =>
        simp only [pow_zero, RCLike.ofReal_one, diagonal_one, Matrix.mul_one, hU1]
    | succ j ih =>
        rw [pow_succ, ih]
        conv_lhs => rhs; rw [hspec]
        calc (U * diagonal (fun i ↦ ((hA.eigenvalues i ^ j : ℝ) : 𝕜)) * star U) *
              (U * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * star U)
            = U * diagonal (fun i ↦ ((hA.eigenvalues i ^ j : ℝ) : 𝕜)) * (star U * U) *
                diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * star U := by
                simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun i ↦ ((hA.eigenvalues i ^ j : ℝ) : 𝕜)) *
                diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) * star U := by
                rw [hU2, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i ↦ ((hA.eigenvalues i ^ (j + 1) : ℝ) : 𝕜)) * star U := by
                congr 1; congr 1
                rw [diagonal_mul_diagonal]
                congr 1; ext i
                simp [pow_succ, RCLike.ofReal_mul]
  let φ_lin : (m → ℝ) →ₗ[ℝ] Matrix m m 𝕜 :=
    { toFun := fun v ↦ U * diagonal (fun i ↦ (v i : 𝕜)) * star U
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, RCLike.ofReal_add]
        rw [show (diagonal fun i ↦ (v i : 𝕜) + (w i : 𝕜)) =
          diagonal (fun i ↦ (v i : 𝕜)) + diagonal (fun i ↦ (w i : 𝕜)) from by
            ext i j; by_cases hij : i = j <;> simp [hij]]
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul]
        rw [show (diagonal fun i ↦ (r : 𝕜) * (v i : 𝕜)) =
            (r : 𝕜) • diagonal (fun i ↦ (v i : 𝕜))
          from by ext i j; by_cases hij : i = j <;> simp [hij]]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← RCLike.real_smul_eq_coe_smul] }
  let φ : (m → ℝ) →L[ℝ] Matrix m m 𝕜 :=
    { φ_lin with cont := LinearMap.continuous_of_finiteDimensional φ_lin }
  have hpi : HasSum (fun j : ℕ ↦ fun i : m ↦ c j * (hA.eigenvalues i) ^ j)
      (fun i : m ↦ f (hA.eigenvalues i)) :=
    Pi.hasSum.mpr hf
  have hsum := hpi.map φ φ.continuous
  have hterm :
      ∀ j : ℕ, φ (fun i : m ↦ c j * (hA.eigenvalues i) ^ j) = (c j : 𝕜) • A ^ j := by
    intro j
    change U * diagonal (fun i ↦ ((c j * hA.eigenvalues i ^ j : ℝ) : 𝕜)) * star U = _
    rw [hpow j]
    have hdiag : (diagonal fun i ↦ ((c j * hA.eigenvalues i ^ j : ℝ) : 𝕜)) =
        (c j : 𝕜) • diagonal (fun i ↦ ((hA.eigenvalues i ^ j : ℝ) : 𝕜)) := by
      ext i l
      by_cases hil : i = l <;> simp [hil, RCLike.ofReal_mul]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  have hlim : φ (fun i : m ↦ f (hA.eigenvalues i)) = cfc f A := by
    change U * diagonal (fun i ↦ (f (hA.eigenvalues i) : 𝕜)) * star U = cfc f A
    rw [hA.cfc_eq]
    simp [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def, U]
  rw [hlim] at hsum
  have hsum' : HasSum (fun j : ℕ ↦ (c j : 𝕜) • A ^ j) (cfc f A) :=
    hsum.congr_fun fun j ↦ (hterm j).symm
  exact hsum'.tsum_eq.symm

private lemma hasSum_cos_sqrt {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) * t ^ j)
      (Real.cos (Real.sqrt t)) := by
  have h := Real.hasSum_cos (Real.sqrt t)
  refine h.congr_fun fun j ↦ ?_
  have hsq : Real.sqrt t ^ (2 * j) = t ^ j := by rw [pow_mul, Real.sq_sqrt ht]
  rw [hsq]
  ring

private lemma hasSum_sinc_sqrt {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * t ^ j)
      (Real.sinc (Real.sqrt t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Real.sqrt_zero, Real.sinc_zero]
    have h0 : (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (0 : ℝ) ^ j) =
        Pi.single 0 1 := by
      ext j
      cases j <;> simp
    rw [h0]
    exact hasSum_single 0 fun j hj ↦ by simp [hj]
  · have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h := (Real.hasSum_sin (Real.sqrt t)).div_const (Real.sqrt t)
    rw [← Real.sinc_of_ne_zero hsq_pos.ne'] at h
    refine h.congr_fun fun j ↦ ?_
    rw [pow_add, pow_one, pow_mul, Real.sq_sqrt ht_pos.le]
    field_simp [hsq_pos.ne']

private lemma hasSum_arctan_div_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ)) * t ^ j)
      (if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [↓reduceIte]
    have h0 : (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ)) * (0 : ℝ) ^ j) =
        Pi.single 0 1 := by
      ext j
      cases j <;> simp
    rw [h0]
    exact hasSum_single 0 fun j hj ↦ by simp [hj]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.ne')]
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq_lt : ‖Real.sqrt t‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hsq_pos.le, Real.sqrt_lt' one_pos]
      simpa using ht1
    have h := (Real.hasSum_arctan hsq_lt).div_const (Real.sqrt t)
    refine h.congr_fun fun j ↦ ?_
    rw [pow_add, pow_one, pow_mul, Real.sq_sqrt ht_pos.le]
    field_simp [hsq_pos.ne']

private lemma cfc_cos_sqrt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m]
    (g : E → Matrix m m 𝕜) (hg_herm : ∀ x, (g x).IsHermitian)
    (hg_psd : ∀ x, (g x).PosSemidef) (hg_diff : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x ↦ cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (g x)) := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)
  have htsum : ∀ x, cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (g x) =
      ∑' j : ℕ, (c j : 𝕜) • (g x) ^ j := fun x ↦
    cfc_eq_tsum_of_hasSum c _ (hg_herm x) fun i ↦
      hasSum_cos_sqrt ((hg_psd x).eigenvalues_nonneg i)
  simp_rw [htsum]
  exact (contDiff_ofScalars_top_frobenius c cos_sqrt_coeff_radius_top).comp hg_diff

private lemma cfc_sinc_sqrt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m]
    (g : E → Matrix m m 𝕜) (hg_herm : ∀ x, (g x).IsHermitian)
    (hg_psd : ∀ x, (g x).PosSemidef) (hg_diff : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x ↦ cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (g x)) := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)
  have htsum : ∀ x, cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (g x) =
      ∑' j : ℕ, (c j : 𝕜) • (g x) ^ j := fun x ↦
    cfc_eq_tsum_of_hasSum c _ (hg_herm x) fun i ↦
      hasSum_sinc_sqrt ((hg_psd x).eigenvalues_nonneg i)
  simp_rw [htsum]
  exact (contDiff_ofScalars_top_frobenius c sinc_sqrt_coeff_radius_top).comp hg_diff

/-- `grassExp` is jointly `C^∞` (`ContDiff ℝ ⊤`) in `(X, Δ)`. -/
theorem grassExp_contDiff_prod {n k : ℕ} :
    ContDiff ℝ ⊤ (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦
      grassExp p.1 p.2) := by
  have hΔhΔ : ContDiff ℝ ⊤
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ p.2ᴴ * p.2) :=
    (rectMulCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.comp
      (((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp contDiff_snd).prodMk contDiff_snd)
  have hC := cfc_cos_sqrt_contDiff
    (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ p.2ᴴ * p.2)
    (fun p ↦ isHermitian_conjTranspose_mul_self' p.2)
    (fun p ↦ posSemidef_conjTranspose_mul_self p.2) hΔhΔ
  have hS := cfc_sinc_sqrt_contDiff
    (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ p.2ᴴ * p.2)
    (fun p ↦ isHermitian_conjTranspose_mul_self' p.2)
    (fun p ↦ posSemidef_conjTranspose_mul_self p.2) hΔhΔ
  exact ((rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp
    (contDiff_fst.prodMk hC)).add
    ((rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk hS))

/-- `grassExp X` is `C^∞` (`ContDiff ℝ ⊤`) everywhere on `Matrix (Fin n) (Fin k) 𝕜`. -/
theorem grassExp_contDiff {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) :
    ContDiff ℝ ⊤ (fun Δ : Matrix (Fin n) (Fin k) 𝕜 ↦ grassExp X Δ) :=
  grassExp_contDiff_prod.comp (contDiff_const.prodMk contDiff_id)

/-- `grassTransOfLog` is jointly `C^∞` (`ContDiff ℝ ⊤`) in `(X, Δ, Δ')`. -/
theorem grassTransOfLog_contDiff {n k : ℕ} :
    ContDiff ℝ ⊤ (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ×
        Matrix (Fin n) (Fin k) 𝕜 ↦ grassTransOfLog p.1 p.2.1 p.2.2) := by
  let pX := fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ×
      Matrix (Fin n) (Fin k) 𝕜 ↦ p.1
  let pΔ := fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ×
      Matrix (Fin n) (Fin k) 𝕜 ↦ p.2.1
  let pΔ' := fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ×
      Matrix (Fin n) (Fin k) 𝕜 ↦ p.2.2
  have hpX : ContDiff ℝ ⊤ pX := contDiff_fst
  have hpΔ : ContDiff ℝ ⊤ pΔ := contDiff_fst.comp contDiff_snd
  have hpΔ' : ContDiff ℝ ⊤ pΔ' := contDiff_snd.comp contDiff_snd
  have hΔΔh : ContDiff ℝ ⊤ (fun p ↦ pΔ p * (pΔ p)ᴴ) :=
    (rectMulCLM (𝕜 := 𝕜) n k n).isBoundedBilinearMap.contDiff.comp
      (hpΔ.prodMk ((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp hpΔ))
  have hΔhΔ : ContDiff ℝ ⊤ (fun p ↦ (pΔ p)ᴴ * pΔ p) :=
    (rectMulCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.comp
      (((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp hpΔ).prodMk hpΔ)
  have hCleft : ContDiff ℝ ⊤ (fun p ↦
      cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) (pΔ p * (pΔ p)ᴴ)) := by
    have hcos_eq : ∀ p, cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) (pΔ p * (pΔ p)ᴴ) =
        cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (pΔ p * (pΔ p)ᴴ) - 1 := fun p ↦ by
      have hB := isHermitian_mul_conjTranspose_self' (pΔ p)
      rw [cfc_sub (a := pΔ p * (pΔ p)ᴴ) (fun t : ℝ ↦ Real.cos (Real.sqrt t))
          (fun _ : ℝ ↦ (1 : ℝ)),
        cfc_const 1 _ hB.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
    simp_rw [hcos_eq]
    exact (cfc_cos_sqrt_contDiff (fun p ↦ pΔ p * (pΔ p)ᴴ)
      (fun p ↦ isHermitian_mul_conjTranspose_self' (pΔ p))
      (fun p ↦ posSemidef_mul_conjTranspose_self' (pΔ p)) hΔΔh).sub contDiff_const
  have hS := cfc_sinc_sqrt_contDiff (fun p ↦ (pΔ p)ᴴ * pΔ p)
    (fun p ↦ isHermitian_conjTranspose_mul_self' (pΔ p))
    (fun p ↦ posSemidef_conjTranspose_mul_self (pΔ p)) hΔhΔ
  have hterm1 : ContDiff ℝ ⊤ (fun p ↦
      cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) (pΔ p * (pΔ p)ᴴ) * pΔ' p) :=
    (rectMulCLM (𝕜 := 𝕜) n n k).isBoundedBilinearMap.contDiff.comp (hCleft.prodMk hpΔ')
  have hterm2a : ContDiff ℝ ⊤ (fun p ↦
      pX p * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) ((pΔ p)ᴴ * pΔ p)) :=
    (rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp (hpX.prodMk hS)
  have hterm2b : ContDiff ℝ ⊤ (fun p ↦
      pX p * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) ((pΔ p)ᴴ * pΔ p) * (pΔ p)ᴴ) :=
    (rectMulCLM (𝕜 := 𝕜) n k n).isBoundedBilinearMap.contDiff.comp
      (hterm2a.prodMk ((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp hpΔ))
  have hterm2 : ContDiff ℝ ⊤ (fun p ↦
      pX p * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t))
        ((pΔ p)ᴴ * pΔ p) * (pΔ p)ᴴ * pΔ' p) :=
    (rectMulCLM (𝕜 := 𝕜) n n k).isBoundedBilinearMap.contDiff.comp (hterm2b.prodMk hpΔ')
  exact (hpΔ'.add hterm1).sub hterm2

/-- `grassLog` is `C^∞` (`ContDiffAt ℝ ⊤`) at any pair `(X, Y)` where `Xᴴ * Y` is invertible
and the Euclidean operator norm of
`((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹)ᴴ * ((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹)` is `< 1`. -/
theorem grassLog_contDiffAt {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hU : IsUnit (Xᴴ * Y))
    (hnorm : ‖toEuclideanCLM (n := Fin k) (𝕜 := 𝕜)
      (((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹)ᴴ * ((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹))‖ < 1) :
    ContDiffAt ℝ ⊤ (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦
      grassLog p.1 p.2) (X, Y) := by
  let Z : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 →
      Matrix (Fin n) (Fin k) 𝕜 :=
    fun p ↦ (1 - p.1 * p.1ᴴ) * p.2 * (p.1ᴴ * p.2)⁻¹
  have hprod_diff : ContDiff ℝ ⊤
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ p.1ᴴ * p.2) :=
    (rectMulCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.comp
      (((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hinv_diff : ContDiffAt ℝ ⊤
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ (p.1ᴴ * p.2)⁻¹)
      (X, Y) :=
    (matrix_inv_contDiffAt hU).comp (X, Y) hprod_diff.contDiffAt
  have hleft_diff : ContDiff ℝ ⊤
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦
        (1 - p.1 * p.1ᴴ) * p.2) := by
    have hP : ContDiff ℝ ⊤
        (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ 1 - p.1 * p.1ᴴ) :=
      contDiff_const.sub ((rectMulCLM (𝕜 := 𝕜) n k n).isBoundedBilinearMap.contDiff.comp
        (contDiff_fst.prodMk ((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.comp contDiff_fst)))
    exact (rectMulCLM (𝕜 := 𝕜) n n k).isBoundedBilinearMap.contDiff.comp
      (hP.prodMk contDiff_snd)
  have hZ_diff : ContDiffAt ℝ ⊤ Z (X, Y) :=
    (rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.contDiffAt.comp (X, Y)
      (hleft_diff.contDiffAt.prodMk hinv_diff)
  have hZZ_diff : ContDiffAt ℝ ⊤ (fun p ↦ (Z p)ᴴ * Z p) (X, Y) :=
    (rectMulCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.contDiffAt.comp (X, Y)
      (((conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff.contDiffAt.comp (X, Y) hZ_diff).prodMk
        hZ_diff)
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ)
  let U_ball : Set (Matrix (Fin k) (Fin k) 𝕜) := {A | ‖toEuclideanCLM (𝕜 := 𝕜) A‖ < 1}
  have hU_open : IsOpen U_ball :=
    isOpen_lt (Matrix.continuous_toEuclideanCLM (ι := Fin k) (𝕜 := 𝕜)).norm continuous_const
  have hcd_ball : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin k) (Fin k) 𝕜 ↦
      ∑' j : ℕ, (c j : 𝕜) • A ^ j) U_ball :=
    contDiffOn_ofScalars_unitBall_frobenius c arctan_sqrt_coeff_radius_ge_one
  have hseries_at : ContDiffAt ℝ ⊤ (fun A : Matrix (Fin k) (Fin k) 𝕜 ↦
      ∑' j : ℕ, (c j : 𝕜) • A ^ j) ((Z (X, Y))ᴴ * Z (X, Y)) :=
    hcd_ball.contDiffAt (hU_open.mem_nhds hnorm)
  have hcomp_series : ContDiffAt ℝ ⊤
      (fun p ↦ ∑' j : ℕ, (c j : 𝕜) • ((Z p)ᴴ * Z p) ^ j) (X, Y) :=
    ContDiffAt.comp (X, Y) (f := fun p ↦ (Z p)ᴴ * Z p) hseries_at hZZ_diff
  have hZZ_cont : ContinuousAt (fun p ↦ (Z p)ᴴ * Z p) (X, Y) := hZZ_diff.continuousAt
  have hev : (fun p ↦
      cfc (fun t : ℝ ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t)
        ((Z p)ᴴ * Z p)) =ᶠ[𝓝 (X, Y)]
      fun p ↦ ∑' j : ℕ, (c j : 𝕜) • ((Z p)ᴴ * Z p) ^ j := by
    filter_upwards [hZZ_cont.preimage_mem_nhds (hU_open.mem_nhds hnorm)] with p hp
    have hG_PSD : ((Z p)ᴴ * Z p).PosSemidef := posSemidef_conjTranspose_mul_self (Z p)
    have hG : ((Z p)ᴴ * Z p).IsHermitian := hG_PSD.isHermitian
    refine cfc_eq_tsum_of_hasSum c _ hG fun i ↦ ?_
    have heig0 : 0 ≤ hG.eigenvalues i := hG_PSD.eigenvalues_nonneg i
    have heig1 : hG.eigenvalues i < 1 := by
      have hle := l2Op_eigenvalue_le_toEuclideanCLM hG i
      have hle' :
          hG.eigenvalues i ≤ ‖toEuclideanCLM (n := Fin k) (𝕜 := 𝕜) ((Z p)ᴴ * Z p)‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hle)
      exact hle'.trans_lt hp
    exact hasSum_arctan_div_sqrt heig0 heig1
  have hcfc_diff : ContDiffAt ℝ ⊤ (fun p ↦
      cfc (fun t : ℝ ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t)
        ((Z p)ᴴ * Z p)) (X, Y) :=
    hcomp_series.congr_of_eventuallyEq hev
  exact (rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.contDiffAt.comp (X, Y)
    (hZ_diff.prodMk hcfc_diff)

/-- `grassLog` is `C^∞` (`ContDiffAt ℝ ⊤`) at `(X, X)` for any `X ∈ stiefelSet 𝕜 n k`. -/
theorem grassLog_contDiffAt_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) :
    ContDiffAt ℝ ⊤ (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦
      grassLog p.1 p.2) (X, X) := by
  have hU : IsUnit (Xᴴ * X) := by
    rw [conjTranspose_mul_self_of_mem_stiefelSet hX]
    exact isUnit_one
  have hZ0 : (1 - X * Xᴴ) * X * (Xᴴ * X)⁻¹ = 0 := by
    rw [conjTranspose_mul_self_of_mem_stiefelSet hX, inv_one, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one, sub_self]
  refine grassLog_contDiffAt hU ?_
  rw [hZ0, conjTranspose_zero, Matrix.zero_mul, map_zero, norm_zero]
  exact one_pos

/-- The transported local residual representation
`ξ ↦ grassTrans (grassExp X_i ξ) X_i (r (grassExp X_i ξ))` is `ℝ`-differentiable at `ξ = 0`
whenever `X_i ∈ stiefelSet 𝕜 n k` and `r` is `ℝ`-differentiable at `X_i`. -/
theorem grassTrans_grassExp_differentiableAt {n k : ℕ}
    {r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜}
    {X_i : Matrix (Fin n) (Fin k) 𝕜} (hXi : X_i ∈ stiefelSet 𝕜 n k)
    (hr : DifferentiableAt ℝ r X_i) :
    DifferentiableAt ℝ
      (fun ξ : Matrix (Fin n) (Fin k) 𝕜 ↦
        grassTrans (grassExp X_i ξ) X_i (r (grassExp X_i ξ)))
      0 := by
  have hexp_diff : DifferentiableAt ℝ (grassExp X_i) 0 :=
    (grassExp_contDiff X_i).differentiable (by simp) 0
  have hexp0 : grassExp X_i 0 = X_i := grassExp_zero X_i
  have hr_comp : DifferentiableAt ℝ (fun ξ ↦ r (grassExp X_i ξ)) 0 :=
    (by simpa [hexp0] using hr : DifferentiableAt ℝ r (grassExp X_i 0)).comp 0 hexp_diff
  have hlog_at : DifferentiableAt ℝ
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ grassLog p.1 p.2)
      (X_i, X_i) :=
    (grassLog_contDiffAt_self hXi).differentiableAt (by simp)
  have hlog_comp : DifferentiableAt ℝ (fun ξ ↦ grassLog (grassExp X_i ξ) X_i) 0 := by
    have hpair : DifferentiableAt ℝ (fun ξ ↦ (grassExp X_i ξ, X_i)) 0 :=
      hexp_diff.prodMk (differentiableAt_const X_i)
    have hlog_at' : DifferentiableAt ℝ
        (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ↦ grassLog p.1 p.2)
        (grassExp X_i 0, X_i) := by
      simpa [hexp0] using hlog_at
    exact hlog_at'.comp 0 hpair
  have htrans_diff : DifferentiableAt ℝ
      (fun p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin n) (Fin k) 𝕜 ×
          Matrix (Fin n) (Fin k) 𝕜 ↦ grassTransOfLog p.1 p.2.1 p.2.2)
      (grassExp X_i 0, grassLog (grassExp X_i 0) X_i, r (grassExp X_i 0)) :=
    (grassTransOfLog_contDiff).differentiable (by simp) _
  exact htrans_diff.comp 0 (hexp_diff.prodMk (hlog_comp.prodMk hr_comp))

end GrassmannGeometry

/-! ### Riemannian Anderson Acceleration and Lemma `lem:grass_residual_expansion` -/

section RiemannianAA

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The mixed iterate (`eq:raa0mixedstep`) on the Grassmannian:
`Exp_{X_i}(∑ ℓ, α_ℓ • Log_{X_i}(X_{i-ℓ}))`. -/
def grassAAMixedStep {n k m : ℕ} (X_i : Matrix (Fin n) (Fin k) 𝕜)
    (X_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜) (α : Fin (m + 1) → ℝ) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  grassExp X_i (∑ ℓ : Fin (m + 1), α ℓ • grassLog X_i (X_hist ℓ))

/-- Definitional unfolding of `Matrix.grassAAMixedStep`. -/
theorem grassAAMixedStep_def {n k m : ℕ} (X_i : Matrix (Fin n) (Fin k) 𝕜)
    (X_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜) (α : Fin (m + 1) → ℝ) :
    grassAAMixedStep X_i X_hist α =
      grassExp X_i (∑ ℓ : Fin (m + 1), α ℓ • grassLog X_i (X_hist ℓ)) :=
  rfl

/-- The affine combination of transported residuals (`eq:raa0coeff`, right-hand side of
`eq:exprtx`): `∑ ℓ, α_ℓ • T_{X_{i-ℓ}}^{X_i}(r(X_{i-ℓ}))`. -/
def grassAAMixedResidual {n k m : ℕ} (X_i : Matrix (Fin n) (Fin k) 𝕜)
    (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜) (α : Fin (m + 1) → ℝ) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  ∑ ℓ : Fin (m + 1), α ℓ • grassTrans (X_hist ℓ) X_i (r (X_hist ℓ))

/-- Definitional unfolding of `Matrix.grassAAMixedResidual`. -/
theorem grassAAMixedResidual_def {n k m : ℕ} (X_i : Matrix (Fin n) (Fin k) 𝕜)
    (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜) (α : Fin (m + 1) → ℝ) :
    grassAAMixedResidual X_i r X_hist α =
      ∑ ℓ : Fin (m + 1), α ℓ • grassTrans (X_hist ℓ) X_i (r (X_hist ℓ)) :=
  rfl

/-- Riemannian iterate difference (`eq:diff`):
`ΔX_ℓ^{(i)} = T_{X_{ℓ+1}}^{X_i}(Log_{X_{ℓ+1}}(X_ℓ))`. -/
def grassAADiffX {n k : ℕ} (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i ℓ : ℤ) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  grassTrans (X (ℓ + 1)) (X i) (grassLog (X (ℓ + 1)) (X ℓ))

/-- Definitional unfolding of `Matrix.grassAADiffX`. -/
theorem grassAADiffX_def {n k : ℕ} (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i ℓ : ℤ) :
    grassAADiffX X i ℓ = grassTrans (X (ℓ + 1)) (X i) (grassLog (X (ℓ + 1)) (X ℓ)) :=
  rfl

/-- Riemannian residual difference (`eq:diff`):
`Δr_ℓ^{(i)} = T_{X_{ℓ+1}}^{X_i}(T_{X_ℓ}^{X_{ℓ+1}}(r(X_ℓ)) - r(X_{ℓ+1}))`. -/
def grassAADiffR {n k : ℕ} (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i ℓ : ℤ) : Matrix (Fin n) (Fin k) 𝕜 :=
  grassTrans (X (ℓ + 1)) (X i) (grassTrans (X ℓ) (X (ℓ + 1)) (r (X ℓ)) - r (X (ℓ + 1)))

/-- Definitional unfolding of `Matrix.grassAADiffR`. -/
theorem grassAADiffR_def {n k : ℕ}
    (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i ℓ : ℤ) :
    grassAADiffR r X i ℓ =
      grassTrans (X (ℓ + 1)) (X i)
        (grassTrans (X ℓ) (X (ℓ + 1)) (r (X ℓ)) - r (X (ℓ + 1))) :=
  rfl

/-- Difference-form Riemannian $\mathrm{AA}(m)$ update (`eq:grassaa:incstep`):
`Exp_{X_i}(r(X_i) + ∑_{ℓ=i-m}^{i-1} β_ℓ • (ΔX_ℓ^{(i)} + Δr_ℓ^{(i)}))`. -/
def grassAADiffStep {n k : ℕ} (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i : ℤ) (m : ℕ) (β : Fin m → ℝ) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  grassExp (X i) (r (X i) + ∑ ℓ : Fin m,
    β ℓ • (grassAADiffX X i (i - m + ℓ.1) + grassAADiffR r X i (i - m + ℓ.1)))

/-- Definitional unfolding of `Matrix.grassAADiffStep`. -/
theorem grassAADiffStep_def {n k : ℕ}
    (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X : ℤ → Matrix (Fin n) (Fin k) 𝕜) (i : ℤ) (m : ℕ) (β : Fin m → ℝ) :
    grassAADiffStep r X i m β =
      grassExp (X i) (r (X i) + ∑ ℓ : Fin m,
        β ℓ • (grassAADiffX X i (i - m + ℓ.1) + grassAADiffR r X i (i - m + ℓ.1))) :=
  rfl

/-- **Lemma `lem:grass_residual_expansion`** (`eq:exprtx`): if `r` is locally differentiable at
`X_i ∈ stiefelSet 𝕜 n k` and `X_hist` consists of aligned nearby iterates
(`(X_iᴴ * X_hist ℓ).PosDef`, with `X_hist ⟨m, _⟩ = X_i`) with uniformly bounded affine
weights `∑ ℓ, α ℓ = 1`, `|α ℓ| ≤ M`, then the transported residual at the mixed iterate
`grassAAMixedStep X_i X_hist α` matches the affine combination
`grassAAMixedResidual X_i r X_hist α` up to `o(max_ℓ grassDist X_i (X_hist ℓ))`. -/
theorem grass_residual_expansion {n k : ℕ}
    (r : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
    (X_i : Matrix (Fin n) (Fin k) 𝕜) (hXi : X_i ∈ stiefelSet 𝕜 n k)
    (m : ℕ) (hr : DifferentiableAt ℝ r X_i) (M : ℝ) (hM : 0 ≤ M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (X_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜)
      (α : Fin (m + 1) → ℝ),
      X_hist ⟨m, Nat.lt_succ_self m⟩ = X_i →
      (∀ ℓ, X_hist ℓ ∈ stiefelSet 𝕜 n k) →
      (∀ ℓ, (X_iᴴ * X_hist ℓ).PosDef) →
      (∑ ℓ, α ℓ = 1) →
      (∀ ℓ, |α ℓ| ≤ M) →
      (∀ ℓ, grassDist X_i (X_hist ℓ) < δ) →
      ‖grassTrans (grassAAMixedStep X_i X_hist α) X_i
          (r (grassAAMixedStep X_i X_hist α)) -
        grassAAMixedResidual X_i r X_hist α‖ ≤
        ε * ((Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
          fun ℓ ↦ grassDist X_i (X_hist ℓ)) := by
  intro ε hε
  let r_hat : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun ξ ↦ grassTrans (grassExp X_i ξ) X_i (r (grassExp X_i ξ))
  let g_loc : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun ξ ↦ r_hat ξ + ξ
  have hr_hat_diff : DifferentiableAt ℝ (fun ξ ↦ g_loc ξ - ξ) 0 := by
    have hfun : (fun ξ ↦ g_loc ξ - ξ) = r_hat := by
      ext1 ξ
      simp [g_loc]
    rw [hfun]
    exact grassTrans_grassExp_differentiableAt hXi hr
  obtain ⟨δ, hδ, hAA⟩ := aa_residual_expansion g_loc 0 m hr_hat_diff M hM ε hε
  refine ⟨δ, hδ, fun X_hist α hlast hst hpos hsum hbd hdist ↦ ?_⟩
  let ξ_hist : Fin (m + 1) → Matrix (Fin n) (Fin k) 𝕜 := fun ℓ ↦ grassLog X_i (X_hist ℓ)
  have hξ_last : ξ_hist ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    simp only [ξ_hist, hlast, grassLog_self hXi]
  have hξ_dist : ∀ ℓ, ‖ξ_hist ℓ - 0‖ < δ := fun ℓ ↦ by
    simpa [ξ_hist, sub_zero, grassDist_def] using hdist ℓ
  have hbound := hAA ξ_hist α hξ_last hsum hbd hξ_dist
  have hLHS : (fun ξ ↦ g_loc ξ - ξ) (∑ ℓ, α ℓ • ξ_hist ℓ) =
      grassTrans (grassAAMixedStep X_i X_hist α) X_i (r (grassAAMixedStep X_i X_hist α)) := by
    simp [g_loc, r_hat, grassAAMixedStep_def, ξ_hist]
  have hRHS : (∑ ℓ, α ℓ • (fun ξ ↦ g_loc ξ - ξ) (ξ_hist ℓ)) =
      grassAAMixedResidual X_i r X_hist α := by
    rw [grassAAMixedResidual_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hexp_eq : grassExp X_i (ξ_hist ℓ) = X_hist ℓ :=
      grassExp_grassLog_of_posDef hXi (hst ℓ) (hpos ℓ)
    simp [g_loc, r_hat, hexp_eq]
  have hsup : ((Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
      fun ℓ ↦ ‖ξ_hist ℓ - 0‖) =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
        fun ℓ ↦ grassDist X_i (X_hist ℓ) := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun ℓ _ ↦ ?_
    simp [ξ_hist, grassDist_def]
  rw [hLHS, hRHS, hsup] at hbound
  exact hbound

end RiemannianAA

end Papers.arxiv_2611_22819

end
