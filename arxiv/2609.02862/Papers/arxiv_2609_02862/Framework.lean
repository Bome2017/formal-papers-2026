module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Rebholz, J. Reyes, J. Whitehead,
   "Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity:
   robust and efficient solvers and fast parameter recovery", arXiv:2609.02862,
   https://arxiv.org/abs/2609.02862. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.SchauderFixedPoint
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Functional Framework for Steady Navier–Stokes and Continuous Data Assimilation

This module formalizes Section 2 (`sec: Prelim`) and the conforming subspace inheritance of
Section 7 (`sec: Numres`) of L. Rebholz, J. Reyes, and J. Whitehead,
*Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity:
robust and efficient solvers and fast parameter recovery* (`arXiv:2609.02862`).

## Main declarations

- `HasPoincareEmbedding`: Poincaré inequality `‖ι φ‖ ≤ C_P * ‖φ‖` for the canonical embedding
  `ι : V →L[ℝ] H` of the divergence-free velocity space `V` into `H` (`L^2(Ω)^d`).
- `IsNavierStokesConvection`: skew-symmetric convective trilinear form `b` on `V` satisfying the
  three trilinear continuity bounds of Lemma `TRIL` (`eq: bbound1`–`eq: bbound3`).
- `IsCdaInterpolant`: linear data assimilation interpolant `I_H : H →L[ℝ] H` satisfying
  `‖I_H (ι φ)‖ ≤ C_I * ‖ι φ‖` and `‖ι φ - I_H (ι φ)‖ ≤ C_I * H * ‖φ‖` (`interp1`–`interp2`).
- `cdaCoercivityConst` and `cda_coercivity_lower_bound`: sharp coercivity bound (`lowerboundlam`)
  for the nudged bilinear energy, together with `cda_coercivity_unhalved_false` disproving the
  unhalved constant stated in `main2.tex:204`.
- `cdaStarNormSq` and `cdaStarNorm`: weighted `H^1` norm `‖φ‖_*` (`eq: starnorm`).
- `IsWeakNavierStokesSolution`, `nse_apriori_bound`, `nse_unique_of_small_data`, and
  `nse_exists_weak_solution`: weak steady Navier–Stokes formulation (`eq: weak_NSE3`) and
  Lemma `nsestab` (a priori stability, small-data uniqueness, and Leray–Schauder existence).
- `Submodule.hasPoincareEmbedding`, `Submodule.isNavierStokesConvection`, and
  `Submodule.isCdaInterpolant`: inheritance on conforming divergence-free subspaces `V_h ≤ V`.

## Source correspondence

- `main2.tex` Section 2 (`sec: Prelim`, lines 131–210), Lemma `TRIL` (lines 162–169),
  Lemma `nsestab` (lines 182–188), equations `lowerboundlam` (line 202) and `eq: starnorm`
  (line 208), and Section 7 (`sec: Numres`, lines 726–738).

## Formalization Notes

- In `main2.tex:200-204` (`lowerboundlam`), the coercivity constant is written
  `λ = min { μ, ν / (2 C_I^2 H^2) }`, missing a factor of `1/2`; `cda_coercivity_unhalved_false`
  constructs an explicit counterexample and `cda_coercivity_lower_bound` proves the sharp bound
  with `λ = min (μ / 2) (ν / (4 C_I^2 H^2))`.
-/

public section

namespace Papers.arxiv_2609_02862

section FunctionalSpaces

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Poincaré inequality `‖ι φ‖ ≤ C_P * ‖φ‖` for the embedding `ι : V →L[ℝ] H` of the
divergence-free velocity space `V` (equipped with the `H_0^1` gradient norm) into `H`. -/
class HasPoincareEmbedding (ι : V →L[ℝ] H) (C_P : ℝ) : Prop where
  /-- Positivity of the Poincaré constant `C_P`. -/
  C_P_pos : 0 < C_P
  /-- Poincaré bound `‖ι φ‖ ≤ C_P * ‖φ‖` for all `φ ∈ V`. -/
  norm_le : ∀ φ : V, ‖ι φ‖ ≤ C_P * ‖φ‖

/-- Skew-symmetric convective trilinear form `b : V × V × V → ℝ` satisfying the three continuity
estimates of Lemma `TRIL` (`eq: bbound1`–`eq: bbound3`). -/
class IsNavierStokesConvection (ι : V →L[ℝ] H) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (M : ℝ) : Prop where
  /-- Positivity of the domain-dependent trilinear constant `M`. -/
  M_pos : 0 < M
  /-- Energy conservation / skew-symmetry `b(u, v, v) = 0` on divergence-free fields. -/
  skew_self : ∀ u v : V, b u v v = 0
  /-- First trilinear estimate (`eq: bbound1`). -/
  bound_left_half : ∀ u v w : V,
    b u v w ≤ M * ‖ι u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) * ‖v‖ * ‖w‖
  /-- Second trilinear estimate (`eq: bbound2`). -/
  bound_grad : ∀ u v w : V,
    b u v w ≤ M * ‖u‖ * ‖v‖ * ‖w‖
  /-- Third trilinear estimate (`eq: bbound3`). -/
  bound_right_half : ∀ u v w : V,
    b u v w ≤ M * ‖u‖ * ‖v‖ * ‖ι w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ)

/-- Linear data assimilation interpolant `I_H : H →L[ℝ] H` satisfying `L^2` stability (`interp1`)
and `H^1`-to-`L^2` approximation (`interp2`) at mesh spacing `H_mesh > 0`. -/
class IsCdaInterpolant (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (C_I H_mesh : ℝ) : Prop where
  /-- Positivity of the interpolation constant `C_I`. -/
  C_I_pos : 0 < C_I
  /-- Positivity of the characteristic observation spacing `H_mesh`. -/
  H_pos : 0 < H_mesh
  /-- `L^2` stability bound `‖I_H (ι φ)‖ ≤ C_I * ‖ι φ‖` (`interp1`). -/
  norm_interp_le : ∀ φ : V, ‖I_H (ι φ)‖ ≤ C_I * ‖ι φ‖
  /-- Approximation error bound `‖ι φ - I_H (ι φ)‖ ≤ C_I * H_mesh * ‖φ‖` (`interp2`). -/
  norm_sub_interp_le : ∀ φ : V, ‖ι φ - I_H (ι φ)‖ ≤ C_I * H_mesh * ‖φ‖

section TrilinearAPI

variable {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}

/-- Skew-symmetry in the last two slots: `b(u, v, w) = -b(u, w, v)`. -/
theorem IsNavierStokesConvection.skew_swap [h : IsNavierStokesConvection ι b M] (u v w : V) :
    b u v w = -b u w v := by
  have h0 := h.skew_self u (v + w)
  simp only [map_add, LinearMap.add_apply, h.skew_self] at h0
  linarith

/-- Absolute-value bound corresponding to `eq: bbound1`. -/
theorem IsNavierStokesConvection.abs_bound_left_half [h : IsNavierStokesConvection ι b M]
    (u v w : V) :
    |b u v w| ≤ M * ‖ι u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) * ‖v‖ * ‖w‖ := by
  rw [abs_le]
  refine ⟨?_, h.bound_left_half u v w⟩
  have hneg : b u v (-w) ≤ M * ‖ι u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) * ‖v‖ * ‖-w‖ :=
    h.bound_left_half u v (-w)
  rw [map_neg, norm_neg] at hneg
  linarith

/-- Absolute-value bound corresponding to `eq: bbound2`. -/
theorem IsNavierStokesConvection.abs_bound_grad [h : IsNavierStokesConvection ι b M]
    (u v w : V) :
    |b u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [abs_le]
  refine ⟨?_, h.bound_grad u v w⟩
  have hneg : b u v (-w) ≤ M * ‖u‖ * ‖v‖ * ‖-w‖ := h.bound_grad u v (-w)
  rw [map_neg, norm_neg] at hneg
  linarith

/-- Absolute-value bound corresponding to `eq: bbound3`. -/
theorem IsNavierStokesConvection.abs_bound_right_half [h : IsNavierStokesConvection ι b M]
    (u v w : V) :
    |b u v w| ≤ M * ‖u‖ * ‖v‖ * ‖ι w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) := by
  rw [abs_le]
  refine ⟨?_, h.bound_right_half u v w⟩
  have hneg : b u v (-w) ≤ M * ‖u‖ * ‖v‖ * ‖ι (-w)‖ ^ (1 / 2 : ℝ) * ‖-w‖ ^ (1 / 2 : ℝ) :=
    h.bound_right_half u v (-w)
  rw [map_neg, map_neg, norm_neg, norm_neg] at hneg
  linarith

end TrilinearAPI

end FunctionalSpaces

section CoercivityAndNorms

/-- Sharp CDA coercivity constant `λ = min (μ / 2) (ν / (4 * C_I ^ 2 * H_mesh ^ 2))` repairing
the missing factor of `1/2` in `main2.tex:204`. -/
@[expose] noncomputable def cdaCoercivityConst (ν μ C_I H_mesh : ℝ) : ℝ :=
  min (μ / 2) (ν / (4 * C_I ^ 2 * H_mesh ^ 2))

theorem cdaCoercivityConst_def (ν μ C_I H_mesh : ℝ) :
    cdaCoercivityConst ν μ C_I H_mesh = min (μ / 2) (ν / (4 * C_I ^ 2 * H_mesh ^ 2)) :=
  rfl

theorem cdaCoercivityConst_pos {ν μ C_I H_mesh : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hCI : 0 < C_I) (hH : 0 < H_mesh) :
    0 < cdaCoercivityConst ν μ C_I H_mesh := by
  unfold cdaCoercivityConst
  exact lt_min (by positivity) (by positivity)

theorem cdaCoercivityConst_nonneg {ν μ C_I H_mesh : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) :
    0 ≤ cdaCoercivityConst ν μ C_I H_mesh := by
  unfold cdaCoercivityConst
  exact le_min (by positivity) (by positivity)

theorem cdaCoercivityConst_le_half_mu (ν μ C_I H_mesh : ℝ) :
    cdaCoercivityConst ν μ C_I H_mesh ≤ μ / 2 :=
  min_le_left _ _

theorem cdaCoercivityConst_le_nu_div (ν μ C_I H_mesh : ℝ) :
    cdaCoercivityConst ν μ C_I H_mesh ≤ ν / (4 * C_I ^ 2 * H_mesh ^ 2) :=
  min_le_right _ _

/-- Sharp CDA coercivity inequality (`lowerboundlam`, `main2.tex:200-204`):
`(ν / 2) * ‖φ‖^2 + λ * ‖ι φ‖^2 ≤ ν * ‖φ‖^2 + μ * ‖I_H (ι φ)‖^2` with
`λ = cdaCoercivityConst ν μ C_I H_mesh`. -/
theorem cda_coercivity_lower_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (φ : V) :
    (ν / 2) * ‖φ‖ ^ 2 + cdaCoercivityConst ν μ C_I H_mesh * ‖ι φ‖ ^ 2 ≤
      ν * ‖φ‖ ^ 2 + μ * ‖I_H (ι φ)‖ ^ 2 := by
  set lam := cdaCoercivityConst ν μ C_I H_mesh
  have hlam_nonneg : 0 ≤ lam := cdaCoercivityConst_nonneg hν.le hμ.le
  have htri : ‖ι φ‖ ≤ ‖ι φ - I_H (ι φ)‖ + ‖I_H (ι φ)‖ := by
    simpa using norm_add_le (ι φ - I_H (ι φ)) (I_H (ι φ))
  have hsq : ‖ι φ‖ ^ 2 ≤ 2 * ‖ι φ - I_H (ι φ)‖ ^ 2 + 2 * ‖I_H (ι φ)‖ ^ 2 := by
    nlinarith [norm_nonneg (ι φ), sq_nonneg (‖ι φ - I_H (ι φ)‖ - ‖I_H (ι φ)‖)]
  have happrox : ‖ι φ - I_H (ι φ)‖ ^ 2 ≤ (C_I * H_mesh * ‖φ‖) ^ 2 := by
    gcongr
    exact hI.norm_sub_interp_le φ
  have hCI : 0 < C_I := hI.C_I_pos
  have hH : 0 < H_mesh := hI.H_pos
  have hden : 0 < 4 * C_I ^ 2 * H_mesh ^ 2 := by positivity
  have hlam1 : 2 * lam * (C_I ^ 2 * H_mesh ^ 2) ≤ ν / 2 := by
    have hle : lam ≤ ν / (4 * C_I ^ 2 * H_mesh ^ 2) := cdaCoercivityConst_le_nu_div _ _ _ _
    have hmul : lam * (4 * C_I ^ 2 * H_mesh ^ 2) ≤ ν := (le_div_iff₀ hden).mp hle
    linarith
  have hlam2 : 2 * lam ≤ μ := by
    linarith [cdaCoercivityConst_le_half_mu ν μ C_I H_mesh]
  have hterm1 : 2 * lam * (C_I ^ 2 * H_mesh ^ 2) * ‖φ‖ ^ 2 ≤ (ν / 2) * ‖φ‖ ^ 2 := by
    gcongr
  have hterm2 : 2 * lam * ‖I_H (ι φ)‖ ^ 2 ≤ μ * ‖I_H (ι φ)‖ ^ 2 := by
    gcongr
  have hprod :
      lam * ‖ι φ‖ ^ 2 ≤ 2 * lam * (C_I ^ 2 * H_mesh ^ 2) * ‖φ‖ ^ 2 + 2 * lam * ‖I_H (ι φ)‖ ^ 2 := by
    calc
      lam * ‖ι φ‖ ^ 2 ≤ lam * (2 * ‖ι φ - I_H (ι φ)‖ ^ 2 + 2 * ‖I_H (ι φ)‖ ^ 2) := by
        gcongr
      _ ≤ lam * (2 * (C_I * H_mesh * ‖φ‖) ^ 2 + 2 * ‖I_H (ι φ)‖ ^ 2) := by
        gcongr
      _ = 2 * lam * (C_I ^ 2 * H_mesh ^ 2) * ‖φ‖ ^ 2 + 2 * lam * ‖I_H (ι φ)‖ ^ 2 := by
        ring
  linarith

/-- Explicit counterexample showing that the unhalved constant `min μ (ν / (2 * C_I^2 * H_mesh^2))`
stated in `main2.tex:204` violates `(ν / 2) * ‖φ‖^2 + λ * ‖ι φ‖^2 ≤ ν * ‖φ‖^2 + μ * ‖I_H (ι φ)‖^2`.
Take `V = H = ℝ`, `ι φ = 2 * φ`, `I_H x = (1 / 2) * x`, `C_I = 1`, `H_mesh = 1`, `ν = 2`, `μ = 1`,
and `φ = 1/2`: then `λ_paper = min 1 1 = 1`, LHS `= 5/4`, and RHS `= 3/4`. -/
theorem cda_coercivity_unhalved_false :
    ∃ (ι : ℝ →L[ℝ] ℝ) (I_H : ℝ →L[ℝ] ℝ) (C_I H_mesh ν μ φ : ℝ),
      IsCdaInterpolant ι I_H C_I H_mesh ∧
      0 < ν ∧ 0 < μ ∧
      ν * ‖φ‖ ^ 2 + μ * ‖I_H (ι φ)‖ ^ 2 <
        (ν / 2) * ‖φ‖ ^ 2 + min μ (ν / (2 * C_I ^ 2 * H_mesh ^ 2)) * ‖ι φ‖ ^ 2 := by
  refine ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ((1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ,
    1, 1, 2, 1, 1 / 2, ?_, by norm_num, by norm_num, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro φ
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
        id_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      linarith [abs_nonneg φ]
    · intro φ
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
        id_eq, smul_eq_mul, Real.norm_eq_abs]
      have hdiff : 2 * φ - 1 / 2 * (2 * φ) = φ := by ring
      rw [hdiff]
      norm_num
  · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
      id_eq, smul_eq_mul, Real.norm_eq_abs]
    norm_num

section StarNorm

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared weighted `H^1` norm `‖φ‖_*^2 = (ν_hat / 4) * ‖φ‖^2 + lam * ‖ι φ‖^2` (`eq: starnorm`). -/
@[expose] noncomputable def cdaStarNormSq (ι : V →L[ℝ] H) (ν_hat lam : ℝ) (φ : V) : ℝ :=
  (ν_hat / 4) * ‖φ‖ ^ 2 + lam * ‖ι φ‖ ^ 2

/-- Weighted `H^1` norm `‖φ‖_* = ((ν_hat / 4) * ‖φ‖^2 + lam * ‖ι φ‖^2)^{1/2}` (`eq: starnorm`). -/
@[expose] noncomputable def cdaStarNorm (ι : V →L[ℝ] H) (ν_hat lam : ℝ) (φ : V) : ℝ :=
  Real.sqrt (cdaStarNormSq ι ν_hat lam φ)

theorem cdaStarNormSq_def (ι : V →L[ℝ] H) (ν_hat lam : ℝ) (φ : V) :
    cdaStarNormSq ι ν_hat lam φ = (ν_hat / 4) * ‖φ‖ ^ 2 + lam * ‖ι φ‖ ^ 2 :=
  rfl

theorem cdaStarNorm_def (ι : V →L[ℝ] H) (ν_hat lam : ℝ) (φ : V) :
    cdaStarNorm ι ν_hat lam φ = Real.sqrt (cdaStarNormSq ι ν_hat lam φ) :=
  rfl

theorem cdaStarNormSq_nonneg (ι : V →L[ℝ] H) {ν_hat lam : ℝ}
    (hν : 0 ≤ ν_hat) (hlam : 0 ≤ lam) (φ : V) :
    0 ≤ cdaStarNormSq ι ν_hat lam φ := by
  unfold cdaStarNormSq
  positivity

@[simp]
theorem cdaStarNorm_sq (ι : V →L[ℝ] H) {ν_hat lam : ℝ}
    (hν : 0 ≤ ν_hat) (hlam : 0 ≤ lam) (φ : V) :
    cdaStarNorm ι ν_hat lam φ ^ 2 = cdaStarNormSq ι ν_hat lam φ :=
  Real.sq_sqrt (cdaStarNormSq_nonneg ι hν hlam φ)

theorem cdaStarNorm_nonneg (ι : V →L[ℝ] H) (ν_hat lam : ℝ) (φ : V) :
    0 ≤ cdaStarNorm ι ν_hat lam φ :=
  Real.sqrt_nonneg _

theorem grad_norm_sq_le_cdaStarNormSq (ι : V →L[ℝ] H) {ν_hat lam : ℝ}
    (hlam : 0 ≤ lam) (φ : V) :
    (ν_hat / 4) * ‖φ‖ ^ 2 ≤ cdaStarNormSq ι ν_hat lam φ := by
  unfold cdaStarNormSq
  linarith [mul_nonneg hlam (sq_nonneg ‖ι φ‖)]

theorem l2_norm_sq_le_cdaStarNormSq (ι : V →L[ℝ] H) {ν_hat lam : ℝ}
    (hν : 0 ≤ ν_hat) (φ : V) :
    lam * ‖ι φ‖ ^ 2 ≤ cdaStarNormSq ι ν_hat lam φ := by
  unfold cdaStarNormSq
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  linarith [mul_nonneg (div_nonneg hν h4) (sq_nonneg ‖φ‖)]

theorem cdaStarNormSq_eq_zero_iff (ι : V →L[ℝ] H) {ν_hat lam : ℝ}
    (hν : 0 < ν_hat) (hlam : 0 ≤ lam) (φ : V) :
    cdaStarNormSq ι ν_hat lam φ = 0 ↔ φ = 0 := by
  unfold cdaStarNormSq
  constructor
  · intro h0
    have h1 : 0 ≤ (ν_hat / 4) * ‖φ‖ ^ 2 := by positivity
    have h2 : 0 ≤ lam * ‖ι φ‖ ^ 2 := by positivity
    have hφ2 : ‖φ‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hφ2)
  · rintro rfl
    simp

end StarNorm

end CoercivityAndNorms

section WeakNavierStokes

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak divergence-free formulation of the steady Navier–Stokes equations (`eq: weak_NSE3`):
`ν ⟪u, χ⟫ + b(u, u, χ) = f(χ)` for all `χ ∈ V`. -/
@[expose] def IsWeakNavierStokesSolution (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : StrongDual ℝ V) (u : V) : Prop :=
  ∀ χ : V, ν * inner ℝ u χ + b u u χ = f χ

@[simp]
theorem isWeakNavierStokesSolution_iff (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : StrongDual ℝ V) (u : V) :
    IsWeakNavierStokesSolution b ν f u ↔ ∀ χ : V, ν * inner ℝ u χ + b u u χ = f χ :=
  Iff.rfl

/-- Dimensionless small-data parameter `α_0 = M * ν⁻¹ ^ 2 * ‖f‖` (`main2.tex:183`). -/
@[expose] noncomputable def nseReynoldsNumber (M ν : ℝ) (f : StrongDual ℝ V) : ℝ :=
  M * ν⁻¹ ^ 2 * ‖f‖

theorem nseReynoldsNumber_def (M ν : ℝ) (f : StrongDual ℝ V) :
    nseReynoldsNumber M ν f = M * ν⁻¹ ^ 2 * ‖f‖ :=
  rfl

/-- A priori energy bound (`nsestab`, `main2.tex:185`): any weak NSE solution `u` satisfies
`‖u‖ ≤ ν⁻¹ * ‖f‖`. -/
theorem nse_apriori_bound {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ V} {u : V}
    (hu : IsWeakNavierStokesSolution b ν f u) :
    ‖u‖ ≤ ν⁻¹ * ‖f‖ := by
  have heq := hu u
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq] at heq
  have hle : ν * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
    rw [heq]
    exact le_trans (Real.le_norm_self (f u)) (f.le_opNorm u)
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have h1 : ν * ‖u‖ ≤ ‖f‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' hν]
    exact h1

/-- Small-data uniqueness for steady NSE (`main2.tex:187`): if `α_0 = M * ν⁻¹ ^ 2 * ‖f‖ < 1`,
then weak NSE solutions are unique. -/
theorem nse_unique_of_small_data {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ V}
    (halpha : nseReynoldsNumber M ν f < 1)
    {u₁ u₂ : V} (hu₁ : IsWeakNavierStokesSolution b ν f u₁)
    (hu₂ : IsWeakNavierStokesSolution b ν f u₂) :
    u₁ = u₂ := by
  set e := u₁ - u₂
  have he_eq : ∀ χ : V, ν * inner ℝ e χ + b u₁ e χ + b e u₂ χ = 0 := by
    intro χ
    have h1 := hu₁ χ
    have h2 := hu₂ χ
    have hlin : inner ℝ u₁ χ - inner ℝ u₂ χ = inner ℝ e χ := by
      rw [inner_sub_left]
    have hsplit : u₁ = e + u₂ := by simp [e]
    have hb1 : b u₁ u₁ χ = b e e χ + b e u₂ χ + b u₂ e χ + b u₂ u₂ χ := by
      calc
        b u₁ u₁ χ = b (e + u₂) (e + u₂) χ := by rw [← hsplit]
        _ = b e e χ + b e u₂ χ + b u₂ e χ + b u₂ u₂ χ := by
          simp only [map_add, LinearMap.add_apply]
          ring
    have hb2 : b u₁ e χ = b e e χ + b u₂ e χ := by
      calc
        b u₁ e χ = b (e + u₂) e χ := by rw [← hsplit]
        _ = b e e χ + b u₂ e χ := by simp
    calc
      ν * inner ℝ e χ + b u₁ e χ + b e u₂ χ
        = ν * (inner ℝ u₁ χ - inner ℝ u₂ χ) + (b e e χ + b u₂ e χ) + b e u₂ χ := by
          rw [hlin, hb2]
      _ = (ν * inner ℝ u₁ χ + b u₁ u₁ χ) - (ν * inner ℝ u₂ χ + b u₂ u₂ χ) := by
          rw [hb1]; ring
      _ = f χ - f χ := by rw [h1, h2]
      _ = 0 := sub_self _
  have he := he_eq e
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq] at he
  have hbound : ν * ‖e‖ ^ 2 ≤ M * ‖e‖ * ‖u₂‖ * ‖e‖ := by
    have hb_le := hb.abs_bound_grad e u₂ e
    have hneg : -b e u₂ e ≤ |b e u₂ e| := neg_le_abs _
    linarith
  have hu₂_bound : ‖u₂‖ ≤ ν⁻¹ * ‖f‖ := nse_apriori_bound (ι := ι) (M := M) hν hu₂
  have hM : 0 ≤ M := hb.M_pos.le
  have hquad : ν * ‖e‖ ^ 2 ≤ M * (ν⁻¹ * ‖f‖) * ‖e‖ ^ 2 := by
    calc
      ν * ‖e‖ ^ 2 ≤ M * ‖e‖ * ‖u₂‖ * ‖e‖ := hbound
      _ = M * ‖u₂‖ * ‖e‖ ^ 2 := by ring
      _ ≤ M * (ν⁻¹ * ‖f‖) * ‖e‖ ^ 2 := by gcongr
  have hcoeff : 0 < ν * (1 - nseReynoldsNumber M ν f) := by
    have : 0 < 1 - nseReynoldsNumber M ν f := sub_pos.mpr halpha
    positivity
  have hprod : ν * (1 - nseReynoldsNumber M ν f) * ‖e‖ ^ 2 ≤ 0 := by
    have hrew : ν * (1 - nseReynoldsNumber M ν f) * ‖e‖ ^ 2 =
        ν * ‖e‖ ^ 2 - M * (ν⁻¹ * ‖f‖) * ‖e‖ ^ 2 := by
      unfold nseReynoldsNumber
      field_simp [hν.ne']
    linarith
  have he0 : ‖e‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖e‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he0))

/-- Nonlinear Riesz–Leray–Schauder fixed-point operator `T : V → V` associated with steady
Navier–Stokes (`main2.tex:183`). -/
private noncomputable def nseFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {M : ℝ}
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) [hb : IsNavierStokesConvection ι b M]
    (ν : ℝ) (f : StrongDual ℝ V) (w : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (ν⁻¹ • (f - (b w w).mkContinuous (M * ‖w‖ * ‖w‖) fun χ ↦ hb.abs_bound_grad w w χ))

private lemma inner_nseFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {M : ℝ}
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) [hb : IsNavierStokesConvection ι b M]
    (ν : ℝ) (f : StrongDual ℝ V) (w χ : V) :
    inner ℝ (nseFixedPointOp (ι := ι) (M := M) b ν f w) χ = ν⁻¹ * (f χ - b w w χ) := by
  unfold nseFixedPointOp
  rw [InnerProductSpace.toDual_symm_apply]
  simp [smul_eq_mul]

private lemma norm_nseFixedPointOp_sub_le [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ V) (w₁ w₂ : V) :
    ‖nseFixedPointOp (ι := ι) (M := M) b ν f w₁ - nseFixedPointOp (ι := ι) (M := M) b ν f w₂‖ ≤
      ν⁻¹ * M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) := by
  have hM_pos : 0 < M := hb.M_pos
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ V)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun χ ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_sub_left,
    inner_nseFixedPointOp, inner_nseFixedPointOp]
  have hdiff : ν⁻¹ * (f χ - b w₁ w₁ χ) - ν⁻¹ * (f χ - b w₂ w₂ χ) =
      ν⁻¹ * (b w₂ w₂ χ - b w₁ w₁ χ) := by ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hν)]
  have hsplit : b w₂ w₂ χ - b w₁ w₁ χ =
      -b (w₁ - w₂) w₁ χ + b w₂ χ (w₁ - w₂) := by
    have hw1 : w₁ = (w₁ - w₂) + w₂ := by simp
    conv_rhs => rw [hb.skew_swap w₂ χ (w₁ - w₂)]
    have hlin : b w₁ w₁ χ = b (w₁ - w₂) w₁ χ + b w₂ (w₁ - w₂) χ + b w₂ w₂ χ := by
      have hfirst : b w₁ w₁ χ = b (w₁ - w₂) w₁ χ + b w₂ w₁ χ := by
        conv_lhs => arg 1; arg 1; rw [hw1]
        simp
      have hsecond : b w₂ w₁ χ = b w₂ (w₁ - w₂) χ + b w₂ w₂ χ := by
        conv_lhs => rw [hw1]
        simp
      linarith
    linarith
  have h1 := hb.abs_bound_left_half (w₁ - w₂) w₁ χ
  have h2 := hb.abs_bound_right_half w₂ χ (w₁ - w₂)
  have htri : |b w₂ w₂ χ - b w₁ w₁ χ| ≤
      M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖ := by
    rw [hsplit]
    calc
      |-b (w₁ - w₂) w₁ χ + b w₂ χ (w₁ - w₂)|
        ≤ |-b (w₁ - w₂) w₁ χ| + |b w₂ χ (w₁ - w₂)| := abs_add_le _ _
      _ = |b (w₁ - w₂) w₁ χ| + |b w₂ χ (w₁ - w₂)| := by rw [abs_neg]
      _ ≤ M * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖w₁‖ * ‖χ‖ +
            M * ‖w₂‖ * ‖χ‖ * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) := by
        gcongr
      _ = M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖ := by
        ring
  calc
    ν⁻¹ * |b w₂ w₂ χ - b w₁ w₁ χ|
      ≤ ν⁻¹ * (M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) *
          ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖) := by
        gcongr
    _ = ν⁻¹ * M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖ := by
        ring

private lemma continuous_nseFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M C_P : ℝ}
    [hb : IsNavierStokesConvection ι b M] [hP : HasPoincareEmbedding ι C_P]
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ V) :
    Continuous (nseFixedPointOp (ι := ι) (M := M) b ν f) := by
  have hM_pos : 0 < M := hb.M_pos
  have hCP_pos : 0 < C_P := hP.C_P_pos
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  have hCP_nonneg : 0 ≤ C_P := hCP_pos.le
  set K := ν⁻¹ * M * (2 * ‖w₀‖ + 1) * C_P ^ (1 / 2 : ℝ) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hw1 : ‖w - w₀‖ ≤ 1 := (le_min_iff.mp hw.le).1
  have hw_bound : ‖w‖ + ‖w₀‖ ≤ 2 * ‖w₀‖ + 1 := by
    have : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
    linarith
  have hι : ‖ι (w - w₀)‖ ≤ C_P * ‖w - w₀‖ := hP.norm_le (w - w₀)
  have hpow : ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) ≤
      C_P ^ (1 / 2 : ℝ) * ‖w - w₀‖ := by
    calc
      ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)
        ≤ (C_P * ‖w - w₀‖) ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) := by gcongr
      _ = C_P ^ (1 / 2 : ℝ) * (‖w - w₀‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hCP_nonneg (norm_nonneg _), mul_assoc]
      _ = C_P ^ (1 / 2 : ℝ) * ‖w - w₀‖ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
        norm_num
  have hM : 0 ≤ M := hM_pos.le
  calc
    ‖nseFixedPointOp (ι := ι) (M := M) b ν f w - nseFixedPointOp (ι := ι) (M := M) b ν f w₀‖
      ≤ ν⁻¹ * M * (‖w‖ + ‖w₀‖) * ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) :=
        norm_nseFixedPointOp_sub_le hν f w w₀
    _ = ν⁻¹ * M * (‖w‖ + ‖w₀‖) * (‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ ν⁻¹ * M * (2 * ‖w₀‖ + 1) * (C_P ^ (1 / 2 : ℝ) * ‖w - w₀‖) := by gcongr
    _ < K * (ε / K) := by
      have hlt : ‖w - w₀‖ < ε / K := (lt_min_iff.mp hw).2
      nlinarith [norm_nonneg (w - w₀), Real.rpow_nonneg hCP_nonneg (1 / 2 : ℝ)]
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma isCompact_closure_nseFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (hι_compact : ∀ s : Set V, Bornology.IsBounded s → IsCompact (closure (ι '' s)))
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ V)
    (s : Set V) (hs : Bornology.IsBounded s) :
    IsCompact (closure (nseFixedPointOp (ι := ι) (M := M) b ν f '' s)) := by
  have hM_pos : 0 < M := hb.M_pos
  have htb_out : TotallyBounded (nseFixedPointOp (ι := ι) (M := M) b ν f '' s) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    set B := max R 0 + 1
    have hB : 0 < B := by positivity
    set C := ν⁻¹ * M * (2 * B) * (2 * B) ^ (1 / 2 : ℝ) + 1
    have hC : 0 < C := by positivity
    set δ := (ε / C) ^ (2 : ℝ) / 2
    have hδ : 0 < δ := by
      have : 0 < (ε / C) ^ (2 : ℝ) := Real.rpow_pos_of_pos (div_pos hε hC) 2
      positivity
    have htb : TotallyBounded (ι '' s) := (hι_compact s hs).totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp htb) δ hδ
    let t' : Set H := {y ∈ t | (Metric.ball y δ ∩ (ι '' s)).Nonempty}
    have ht'_fin : t'.Finite := ht_fin.subset fun _ hy ↦ hy.1
    have : Finite t' := ht'_fin.to_subtype
    have hchoice : ∀ y : t', ∃ w ∈ s, ι w ∈ Metric.ball (y : H) δ := by
      rintro ⟨y, -, ⟨z, hz_ball, w, hw_s, rfl⟩⟩
      exact ⟨w, hw_s, hz_ball⟩
    choose g hg_mem hg_ball using hchoice
    refine ⟨nseFixedPointOp (ι := ι) (M := M) b ν f '' Set.range g,
      (Set.finite_range g).image _, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hιw : ι w ∈ ι '' s := ⟨w, hw, rfl⟩
    obtain ⟨y₀, hy₀_t, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov hιw)
    have hy₀_mem : y₀ ∈ t' := ⟨hy₀_t, ⟨ι w, hdist, hιw⟩⟩
    let y₀' : t' := ⟨y₀, hy₀_mem⟩
    refine Set.mem_iUnion₂.mpr ⟨nseFixedPointOp (ι := ι) (M := M) b ν f (g y₀'),
      ⟨g y₀', ⟨y₀', rfl⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist ⊢
    have hdist_g : ‖ι (g y₀') - y₀‖ < δ := by
      simpa [dist_eq_norm] using hg_ball y₀'
    have hι_diff : ‖ι (w - g y₀')‖ < 2 * δ := by
      rw [map_sub]
      have htri : ‖ι w - ι (g y₀')‖ ≤ ‖ι w - y₀‖ + ‖y₀ - ι (g y₀')‖ := by
        simpa using norm_add_le (ι w - y₀) (y₀ - ι (g y₀'))
      rw [norm_sub_rev y₀ (ι (g y₀'))] at htri
      linarith
    have hwB : ‖w‖ ≤ B := by
      have := mem_closedBall_zero_iff.mp (hR hw)
      linarith [le_max_left R 0]
    have hgB : ‖g y₀'‖ ≤ B := by
      have := mem_closedBall_zero_iff.mp (hR (hg_mem y₀'))
      linarith [le_max_left R 0]
    have hsumB : ‖w‖ + ‖g y₀'‖ ≤ 2 * B := by linarith
    have hdiffB : ‖w - g y₀'‖ ≤ 2 * B := by
      calc
        ‖w - g y₀'‖ ≤ ‖w‖ + ‖g y₀'‖ := norm_sub_le _ _
        _ ≤ 2 * B := hsumB
    have hM : 0 ≤ M := hM_pos.le
    have h2δ : 2 * δ = (ε / C) ^ (2 : ℝ) := by dsimp [δ]; ring
    have hhalf : ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) ≤ ε / C := by
      calc
        ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) ≤ (2 * δ) ^ (1 / 2 : ℝ) := by
          gcongr
        _ = ((ε / C) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [h2δ]
        _ = ε / C := by
          rw [← Real.rpow_mul (div_nonneg hε.le hC.le)]
          norm_num
    calc
      ‖nseFixedPointOp (ι := ι) (M := M) b ν f w -
          nseFixedPointOp (ι := ι) (M := M) b ν f (g y₀')‖
        ≤ ν⁻¹ * M * (‖w‖ + ‖g y₀'‖) * ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) *
            ‖w - g y₀'‖ ^ (1 / 2 : ℝ) :=
          norm_nseFixedPointOp_sub_le hν f w (g y₀')
      _ ≤ ν⁻¹ * M * (2 * B) * (ε / C) * (2 * B) ^ (1 / 2 : ℝ) := by
        gcongr
      _ = (ν⁻¹ * M * (2 * B) * (2 * B) ^ (1 / 2 : ℝ)) * (ε / C) := by ring
      _ < C * (ε / C) := by
        have hpos : 0 < ε / C := div_pos hε hC
        linarith
      _ = ε := mul_div_cancel₀ ε hC.ne'
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_out.closure, isClosed_closure.isComplete⟩

/-- Existence of weak steady Navier–Stokes solutions (`nsestab`, `main2.tex:183`) proved via
Schaefer's / Leray–Schauder's fixed-point theorem (`TauCeti.schaeferFixedPoint`) whenever
`ι : V →L[ℝ] H` is a compact Poincaré embedding. -/
theorem nse_exists_weak_solution [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M C_P : ℝ}
    [hb : IsNavierStokesConvection ι b M] [HasPoincareEmbedding ι C_P]
    (hι_compact : ∀ s : Set V, Bornology.IsBounded s → IsCompact (closure (ι '' s)))
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ V) :
    ∃ u : V, IsWeakNavierStokesSolution b ν f u := by
  obtain ⟨u, hu⟩ := TauCeti.schaeferFixedPoint
    (continuous_nseFixedPointOp (ι := ι) (M := M) (C_P := C_P) hν f)
    (isCompact_closure_nseFixedPointOp (ι := ι) (M := M) hι_compact hν f)
    (by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨ν⁻¹ * ‖f‖, ?_⟩
      rintro w ⟨θ, hθ, hθw⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hinner : inner ℝ w w = θ * (ν⁻¹ * (f w - b w w w)) := by
        have h0 : inner ℝ w w = inner ℝ (θ • nseFixedPointOp (ι := ι) (M := M) b ν f w) w := by
          nth_rw 1 [hθw]
        rw [h0, real_inner_smul_left, inner_nseFixedPointOp (ι := ι) (M := M) b]
      rw [real_inner_self_eq_norm_sq, hb.skew_self, sub_zero] at hinner
      have hle : ‖w‖ ^ 2 ≤ ν⁻¹ * ‖f‖ * ‖w‖ := by
        have h1 : θ * (ν⁻¹ * f w) ≤ 1 * (ν⁻¹ * (‖f‖ * ‖w‖)) := by
          have : f w ≤ ‖f‖ * ‖w‖ := le_trans (Real.le_norm_self (f w)) (f.le_opNorm w)
          have : 0 ≤ ν⁻¹ * f w := by
            have h0 : 0 ≤ θ * (ν⁻¹ * f w) := hinner ▸ sq_nonneg ‖w‖
            exact nonneg_of_mul_nonneg_right h0 hθ.1
          nlinarith [hθ.1, hθ.2, inv_pos.mpr hν]
        linarith
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; positivity
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        nlinarith)
  refine ⟨u, fun χ ↦ ?_⟩
  have h1 : inner ℝ u χ = ν⁻¹ * (f χ - b u u χ) := by
    conv_lhs => rw [← hu.eq]
    exact inner_nseFixedPointOp (ι := ι) (M := M) b ν f u χ
  calc
    ν * inner ℝ u χ + b u u χ = ν * (ν⁻¹ * (f χ - b u u χ)) + b u u χ := by rw [h1]
    _ = f χ := by field_simp [hν.ne']; ring

end WeakNavierStokes

section ConformingSubspaces

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any conforming subspace `V_h ≤ V` inherits the Poincaré inequality with the same constant
`C_P` (`main2.tex:726-734`). -/
theorem Submodule.hasPoincareEmbedding {ι : V →L[ℝ] H} {C_P : ℝ}
    [hP : HasPoincareEmbedding ι C_P] (V_h : Submodule ℝ V) :
    HasPoincareEmbedding (ι.comp V_h.subtypeL) C_P where
  C_P_pos := hP.C_P_pos
  norm_le φ := hP.norm_le (φ : V)

/-- Restriction of a trilinear form `b` to a conforming subspace `V_h ≤ V` (`main2.tex:726-734`). -/
@[expose] def Submodule.restrictTrilinear (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (V_h : Submodule ℝ V) : V_h →ₗ[ℝ] V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ (b (u : V) (v : V)).comp V_h.subtype
      map_add' := fun v₁ v₂ ↦ by ext w; simp
      map_smul' := fun c v ↦ by ext w; simp }
  map_add' u₁ u₂ := by ext v w; simp
  map_smul' c u := by ext v w; simp

@[simp]
theorem Submodule.restrictTrilinear_apply (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (V_h : Submodule ℝ V) (u v w : V_h) :
    Submodule.restrictTrilinear b V_h u v w = b (u : V) (v : V) (w : V) :=
  rfl

/-- Restricting the convective trilinear form `b` to a conforming divergence-free subspace
`V_h ≤ V` preserves skew-symmetry and all three Lemma `TRIL` bounds with the same constant `M`
(`main2.tex:726-734`). -/
theorem Submodule.isNavierStokesConvection {ι : V →L[ℝ] H}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M] (V_h : Submodule ℝ V) :
    IsNavierStokesConvection (ι.comp V_h.subtypeL) (Submodule.restrictTrilinear b V_h) M where
  M_pos := hb.M_pos
  skew_self u v := hb.skew_self (u : V) (v : V)
  bound_left_half u v w := hb.bound_left_half (u : V) (v : V) (w : V)
  bound_grad u v w := hb.bound_grad (u : V) (v : V) (w : V)
  bound_right_half u v w := hb.bound_right_half (u : V) (v : V) (w : V)

/-- Any conforming subspace `V_h ≤ V` inherits the CDA interpolation estimates (`interp1`–`interp2`)
with the same constants `C_I` and `H_mesh` (`main2.tex:726-734`). -/
theorem Submodule.isCdaInterpolant {ι : V →L[ℝ] H} {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh] (V_h : Submodule ℝ V) :
    IsCdaInterpolant (ι.comp V_h.subtypeL) I_H C_I H_mesh where
  C_I_pos := hI.C_I_pos
  H_pos := hI.H_pos
  norm_interp_le φ := hI.norm_interp_le (φ : V)
  norm_sub_interp_le φ := hI.norm_sub_interp_le (φ : V)

end ConformingSubspaces

end Papers.arxiv_2609_02862
