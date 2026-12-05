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

public import Papers.arxiv_2609_02862.Framework

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-Posedness, Stability, and Consistency Error of CDA-NSE with Inconsistent Viscosity

This module formalizes Section 3 (`sec: main`, lines 215–338) of L. Rebholz, J. Reyes, and
J. Whitehead, *Continuous data assimilation in steady Navier-Stokes equations with unknown
viscosity: robust and efficient solvers and fast parameter recovery* (`arXiv:2609.02862`).

## Main declarations

- `IsCdaNavierStokesSolution`: weak divergence-free formulation (`\eqref{cdanse}`) of the
  continuous data assimilation Navier–Stokes (CDA-NSE) system nudged towards `I_H (ι u)` at
  estimated viscosity `ν_hat > 0` and nudging parameter `μ > 0`.
- `cdaStabilityBound` (`C_v`), `cda_nse_energy_bound`, and `cda_nse_stability`: a priori energy
  and `H^1`-gradient stability bounds (`\label{cdansestab}`, `main2.tex:226-253`).
- `cda_nse_existence`: existence of weak CDA-NSE solutions via Schaefer's / Leray–Schauder's
  fixed-point theorem (`TauCeti.schaeferFixedPoint`, `main2.tex:256-260`).
- `cda_nse_uniqueness`, `cda_nse_perturbation_bound`, `cda_nse_continuous_dependence`, and
  `cda_nse_lipschitz_viscosity`: uniqueness and continuous / Lipschitz dependence on `(f, u, ν_hat)`
  under sufficient nudging and observation resolution (`\label{cdansewp}`, `main2.tex:256-289`).
- `cda_nse_consistency_error`, `cda_nse_consistency_rel_error`, and
  `cda_nse_consistency_error_of_three_halves`: `H^1` and `L^2` consistency error estimates between
  the true NSE solution `u` at viscosity `ν` and the CDA-NSE solution `v` at `ν_hat`
  (`\label{cdanseconsistency}`, `main2.tex:293-338`).

## Source correspondence

- `main2.tex` Section 3 (`sec: main`, lines 215–338): equation `\eqref{cdanse}` (line 220),
  Lemma `cdansestab` (lines 226–253), Theorem `cdansewp` (lines 256–289), and Theorem
  `cdanseconsistency` (lines 293–338).

## Formalization Notes

- Because `cdaCoercivityConst` carries the sharp factor `1 / 4` rather than `1 / 2` in
  `lowerboundlam` (`main2.tex:204`), the uniqueness resolution condition in `main2.tex:257`
  drops the spurious factor `√2` to `Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2 * H_mesh ≤ ν_hat ^ 2`,
  and the `L^2` consistency constant in `main2.tex:299` is `2 * Real.sqrt 2` rather than
  `Real.sqrt 2`.
- In `main2.tex:294`, the theorem statement writes `ν^(3/2) * ν_hat^(-3/2)` where the proof
  (`main2.tex:325`) uses `ν^2 * ν_hat^(-2)` (with `12 * Real.sqrt 3 < 46`);
  `cda_nse_consistency_error` states the proof's `ν^2 * ν_hat⁻¹^2` bound and
  `cda_nse_consistency_error_of_three_halves` recovers the `3/2` form whenever `ν ≤ ν_hat`.
-/

public section

namespace Papers.arxiv_2609_02862

section AlgebraicHelpers

private lemma young_two {A B γ : ℝ} (hγ : 0 < γ) :
    A * B ≤ (1 / 4) * γ⁻¹ * A ^ 2 + γ * B ^ 2 := by
  have hsq : 0 ≤ γ⁻¹ * ((1 / 2) * A - γ * B) ^ 2 := by positivity
  have hid : γ⁻¹ * ((1 / 2) * A - γ * B) ^ 2 =
      (1 / 4) * γ⁻¹ * A ^ 2 + γ * B ^ 2 - A * B := by
    field_simp [hγ.ne']
    ring
  linarith

private lemma young_three_halves {A B C γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hγ : 0 < γ) :
    C * A ^ (1 / 2 : ℝ) * B ^ (3 / 2 : ℝ) ≤
      (27 / 256) * C ^ 4 * γ⁻¹ ^ 3 * A ^ 2 + γ * B ^ 2 := by
  set x := A ^ (1 / 2 : ℝ)
  set y := B ^ (1 / 2 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hA _
  have hy : 0 ≤ y := Real.rpow_nonneg hB _
  have hx2 : x ^ 2 = A := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  have hy2 : y ^ 2 = B := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  have hy3 : B ^ (3 / 2 : ℝ) = y ^ 3 := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  have hpoly : 256 * γ ^ 3 * (C * x * y ^ 3) ≤
      256 * γ ^ 3 * ((27 / 256) * C ^ 4 * γ⁻¹ ^ 3 * x ^ 4 + γ * y ^ 4) := by
    have hrew : 256 * γ ^ 3 * ((27 / 256) * C ^ 4 * γ⁻¹ ^ 3 * x ^ 4 + γ * y ^ 4) -
        256 * γ ^ 3 * (C * x * y ^ 3) =
        (3 * C * x - 4 * γ * y) ^ 2 *
          (3 * (C * x) ^ 2 + 8 * (C * x) * (γ * y) + 16 * (γ * y) ^ 2) := by
      field_simp [hγ.ne']; ring
    have hfac1 : 0 ≤ (3 * C * x - 4 * γ * y) ^ 2 := sq_nonneg _
    have hfac2 : 0 ≤ 3 * (C * x) ^ 2 + 8 * (C * x) * (γ * y) + 16 * (γ * y) ^ 2 := by
      have : 0 ≤ C * x := mul_nonneg hC hx
      have : 0 ≤ γ * y := mul_nonneg hγ.le hy
      positivity
    linarith [mul_nonneg hfac1 hfac2]
  have hdiv : C * x * y ^ 3 ≤ (27 / 256) * C ^ 4 * γ⁻¹ ^ 3 * x ^ 4 + γ * y ^ 4 :=
    le_of_mul_le_mul_left hpoly (by positivity)
  have hx4 : x ^ 4 = A ^ 2 := by calc x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ = A ^ 2 := by rw [hx2]
  have hy4 : y ^ 4 = B ^ 2 := by calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = B ^ 2 := by rw [hy2]
  rw [hy3, ← hx4, ← hy4]
  exact hdiv

private lemma trilinear_diff_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v₁ v₂ χ : V) :
    b v₁ v₁ χ - b v₂ v₂ χ = b v₁ (v₁ - v₂) χ + b (v₁ - v₂) v₂ χ := by
  have hsplit : v₁ = (v₁ - v₂) + v₂ := (sub_add_cancel v₁ v₂).symm
  have hb1 : b v₁ v₁ χ =
      b (v₁ - v₂) (v₁ - v₂) χ + b (v₁ - v₂) v₂ χ + b v₂ (v₁ - v₂) χ + b v₂ v₂ χ := by
    calc b v₁ v₁ χ = b ((v₁ - v₂) + v₂) ((v₁ - v₂) + v₂) χ := by rw [← hsplit]
      _ = b (v₁ - v₂) (v₁ - v₂) χ + b (v₁ - v₂) v₂ χ + b v₂ (v₁ - v₂) χ + b v₂ v₂ χ := by
        simp only [map_add, LinearMap.add_apply]; ring
  have hb2 : b v₁ (v₁ - v₂) χ = b (v₁ - v₂) (v₁ - v₂) χ + b v₂ (v₁ - v₂) χ := by
    calc b v₁ (v₁ - v₂) χ = b ((v₁ - v₂) + v₂) (v₁ - v₂) χ := by rw [← hsplit]
      _ = b (v₁ - v₂) (v₁ - v₂) χ + b v₂ (v₁ - v₂) χ := by simp
  linarith

end AlgebraicHelpers

section CdaNavierStokes

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak divergence-free formulation of the continuous data assimilation Navier–Stokes
(CDA-NSE) system (`\eqref{cdanse}`, `main2.tex:220`):
`ν_hat ⟪v, χ⟫ + b(v, v, χ) + μ ⟪I_H(ι(v - u)), I_H(ι χ)⟫ = f(χ)` for all `χ ∈ V`. -/
@[expose] def IsCdaNavierStokesSolution (ι : V →L[ℝ] H) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (f : StrongDual ℝ V) (u v : V) : Prop :=
  ∀ χ : V,
    ν_hat * inner ℝ v χ + b v v χ + μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) = f χ

@[simp]
theorem isCdaNavierStokesSolution_iff (ι : V →L[ℝ] H) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (f : StrongDual ℝ V) (u v : V) :
    IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v ↔
      ∀ χ : V,
        ν_hat * inner ℝ v χ + b v v χ + μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) = f χ :=
  Iff.rfl

/-- At consistent viscosity `ν_hat = ν`, any weak NSE solution `u` solves the CDA-NSE system
nudged towards itself. -/
theorem IsWeakNavierStokesSolution.isCdaNavierStokesSolution_self
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {I_H : H →L[ℝ] H}
    {ν μ : ℝ} {f : StrongDual ℝ V} {u : V}
    (hu : IsWeakNavierStokesSolution b ν f u) :
    IsCdaNavierStokesSolution ι b I_H ν μ f u u := by
  intro χ; simp [hu χ]

/-- A priori stability constant `C_v = (ν_hat⁻² + μ C_P² C_I² ν⁻² ν_hat⁻¹)^{1/2} ‖f‖`
for CDA-NSE solutions (`main2.tex:229`). -/
@[expose] noncomputable def cdaStabilityBound (C_P C_I ν ν_hat μ : ℝ)
    (f : StrongDual ℝ V) : ℝ :=
  Real.sqrt (ν_hat⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat⁻¹) * ‖f‖

theorem cdaStabilityBound_def (C_P C_I ν ν_hat μ : ℝ) (f : StrongDual ℝ V) :
    cdaStabilityBound C_P C_I ν ν_hat μ f =
      Real.sqrt (ν_hat⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat⁻¹) * ‖f‖ :=
  rfl

theorem cdaStabilityBound_nonneg (C_P C_I ν ν_hat μ : ℝ) (f : StrongDual ℝ V) :
    0 ≤ cdaStabilityBound C_P C_I ν ν_hat μ f := by
  unfold cdaStabilityBound; positivity

@[simp]
theorem cdaStabilityBound_sq {C_P C_I ν ν_hat μ : ℝ}
    (hν_hat : 0 ≤ ν_hat) (hμ : 0 ≤ μ) (f : StrongDual ℝ V) :
    cdaStabilityBound C_P C_I ν ν_hat μ f ^ 2 =
      (ν_hat⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat⁻¹) * ‖f‖ ^ 2 := by
  unfold cdaStabilityBound; rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem cdaStabilityBound_anti_nu_hat {C_P C_I ν ν_hat₁ ν_hat₂ μ : ℝ}
    (hν₁ : 0 < ν_hat₁) (hle : ν_hat₁ ≤ ν_hat₂) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ V) :
    cdaStabilityBound C_P C_I ν ν_hat₂ μ f ≤ cdaStabilityBound C_P C_I ν ν_hat₁ μ f := by
  unfold cdaStabilityBound
  have hinv : ν_hat₂⁻¹ ≤ ν_hat₁⁻¹ := inv_anti₀ hν₁ hle
  have hinv_nonneg : 0 ≤ ν_hat₂⁻¹ := inv_nonneg.mpr (hν₁.le.trans hle)
  have hsq : ν_hat₂⁻¹ ^ 2 ≤ ν_hat₁⁻¹ ^ 2 := by nlinarith
  have hcoef : 0 ≤ μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 := by positivity
  have hrad : ν_hat₂⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat₂⁻¹ ≤
      ν_hat₁⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat₁⁻¹ := by nlinarith
  gcongr

/-- Intermediate energy bound for CDA-NSE (`main2.tex:246`):
`ν_hat * ‖v‖^2 + μ * ‖I_H (ι v)‖^2 ≤ ν_hat⁻¹ * ‖f‖^2 + μ * ‖I_H (ι u)‖^2`. -/
theorem cda_nse_energy_bound {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 ≤ μ)
    {f : StrongDual ℝ V} {u v : V}
    (hv : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v) :
    ν_hat * ‖v‖ ^ 2 + μ * ‖I_H (ι v)‖ ^ 2 ≤ ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2 := by
  have heq := hv v
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, map_sub, map_sub,
    inner_sub_left, real_inner_self_eq_norm_sq] at heq
  have hf_le : f v ≤ ‖f‖ * ‖v‖ := le_trans (Real.le_norm_self (f v)) (f.le_opNorm v)
  have hI_le : inner ℝ (I_H (ι u)) (I_H (ι v)) ≤ ‖I_H (ι u)‖ * ‖I_H (ι v)‖ :=
    real_inner_le_norm _ _
  have hy1 : ‖f‖ * ‖v‖ ≤ (1 / 2) * ν_hat⁻¹ * ‖f‖ ^ 2 + (ν_hat / 2) * ‖v‖ ^ 2 := by
    have h := young_two (A := ‖f‖) (B := ‖v‖) (by positivity : 0 < ν_hat / 2)
    have hinv : (1 / 4) * (ν_hat / 2)⁻¹ = (1 / 2) * ν_hat⁻¹ := by field_simp [hν_hat.ne']; ring
    rw [hinv] at h; exact h
  have hy2 : ‖I_H (ι u)‖ * ‖I_H (ι v)‖ ≤
      (1 / 2) * ‖I_H (ι u)‖ ^ 2 + (1 / 2) * ‖I_H (ι v)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖I_H (ι u)‖ - ‖I_H (ι v)‖)]
  nlinarith

/-- A priori gradient stability bound for CDA-NSE solutions (`\label{cdansestab}`,
`main2.tex:226-253`): `‖v‖ ≤ cdaStabilityBound C_P C_I ν ν_hat μ f`. -/
theorem cda_nse_stability {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_P C_I H_mesh M : ℝ}
    [hP : HasPoincareEmbedding ι C_P]
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_hat μ : ℝ} (hν : 0 < ν) (hν_hat : 0 < ν_hat) (hμ : 0 ≤ μ)
    {f : StrongDual ℝ V} {u v : V}
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v) :
    ‖v‖ ≤ cdaStabilityBound C_P C_I ν ν_hat μ f := by
  have henergy := cda_nse_energy_bound (M := M) hν_hat hμ hv
  have hCI : 0 ≤ C_I := hI.C_I_pos.le
  have hCP : 0 ≤ C_P := hP.C_P_pos.le
  have hIu : ‖I_H (ι u)‖ ≤ C_I * C_P * (ν⁻¹ * ‖f‖) := by
    calc ‖I_H (ι u)‖ ≤ C_I * ‖ι u‖ := hI.norm_interp_le u
      _ ≤ C_I * (C_P * ‖u‖) := by gcongr; exact hP.norm_le u
      _ ≤ C_I * (C_P * (ν⁻¹ * ‖f‖)) := by
        gcongr; exact nse_apriori_bound (ι := ι) (M := M) hν hu
      _ = C_I * C_P * (ν⁻¹ * ‖f‖) := by ring
  have hIu_sq : ‖I_H (ι u)‖ ^ 2 ≤ (C_I * C_P * (ν⁻¹ * ‖f‖)) ^ 2 := by gcongr
  have hmu_nonneg : 0 ≤ μ * ‖I_H (ι v)‖ ^ 2 := by positivity
  have hv_sq1 : ν_hat * ‖v‖ ^ 2 ≤
      (ν_hat⁻¹ + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2) * ‖f‖ ^ 2 := by
    calc ν_hat * ‖v‖ ^ 2 ≤ ν_hat * ‖v‖ ^ 2 + μ * ‖I_H (ι v)‖ ^ 2 := by linarith
      _ ≤ ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2 := henergy
      _ ≤ ν_hat⁻¹ * ‖f‖ ^ 2 + μ * (C_I * C_P * (ν⁻¹ * ‖f‖)) ^ 2 := by gcongr
      _ = (ν_hat⁻¹ + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2) * ‖f‖ ^ 2 := by ring
  have hv_sq2 : ‖v‖ ^ 2 ≤ cdaStabilityBound C_P C_I ν ν_hat μ f ^ 2 := by
    rw [cdaStabilityBound_sq hν_hat.le hμ f]
    have h1 : ν_hat⁻¹ * (ν_hat * ‖v‖ ^ 2) ≤
        ν_hat⁻¹ * ((ν_hat⁻¹ + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2) * ‖f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hv_sq1 (inv_nonneg.mpr hν_hat.le)
    have h2 : ν_hat⁻¹ * (ν_hat * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp [hν_hat.ne']
    linarith [show ν_hat⁻¹ * ((ν_hat⁻¹ + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2) * ‖f‖ ^ 2) =
      (ν_hat⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat⁻¹) * ‖f‖ ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg v) (cdaStabilityBound_nonneg C_P C_I ν ν_hat μ f)).mp hv_sq2

end CdaNavierStokes

section CdaExistence

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def cdaFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {M : ℝ}
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (f : StrongDual ℝ V) (u w : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (ν_hat⁻¹ • (f - (b w w).mkContinuous (M * ‖w‖ * ‖w‖) (fun χ ↦ hb.abs_bound_grad w w χ) -
      μ • ((innerSL ℝ (I_H (ι (w - u)))).comp (I_H.comp ι))))

private lemma inner_cdaFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {M : ℝ}
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (f : StrongDual ℝ V) (u w χ : V) :
    inner ℝ (cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w) χ =
      ν_hat⁻¹ * (f χ - b w w χ - μ * inner ℝ (I_H (ι (w - u))) (I_H (ι χ))) := by
  unfold cdaFixedPointOp
  rw [InnerProductSpace.toDual_symm_apply]
  simp [smul_eq_mul, inner_sub_left]

private lemma norm_cdaFixedPointOp_sub_le [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ V) (u w₁ w₂ : V) :
    ‖cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w₁ -
        cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w₂‖ ≤
      ν_hat⁻¹ * (M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) +
        μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w₁ - w₂)‖) := by
  have hM_pos : 0 < M := hb.M_pos
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ V)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun χ ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_sub_left,
    inner_cdaFixedPointOp, inner_cdaFixedPointOp]
  have hlin_I : I_H (ι (w₁ - u)) - I_H (ι (w₂ - u)) = I_H (ι (w₁ - w₂)) := by
    rw [← map_sub, ← map_sub]; congr 2; abel
  have hdiff : ν_hat⁻¹ * (f χ - b w₁ w₁ χ - μ * inner ℝ (I_H (ι (w₁ - u))) (I_H (ι χ))) -
      ν_hat⁻¹ * (f χ - b w₂ w₂ χ - μ * inner ℝ (I_H (ι (w₂ - u))) (I_H (ι χ))) =
      ν_hat⁻¹ * ((b w₂ w₂ χ - b w₁ w₁ χ) - μ * inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))) := by
    have hsub : inner ℝ (I_H (ι (w₁ - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (w₂ - u))) (I_H (ι χ)) =
        inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ)) := by
      rw [← inner_sub_left, hlin_I]
    linear_combination -ν_hat⁻¹ * μ * hsub
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hν_hat)]
  have hsplit : b w₂ w₂ χ - b w₁ w₁ χ = -b (w₁ - w₂) w₁ χ + b w₂ χ (w₁ - w₂) := by
    have htr := trilinear_diff_split b w₂ w₁ χ
    have hneg : w₂ - w₁ = -(w₁ - w₂) := (neg_sub w₁ w₂).symm
    simp only [hneg, map_neg, LinearMap.neg_apply] at htr
    rw [hb.skew_swap w₂ χ (w₁ - w₂)]
    linarith
  have h1 := hb.abs_bound_left_half (w₁ - w₂) w₁ χ
  have h2 := hb.abs_bound_right_half w₂ χ (w₁ - w₂)
  have hb_tri : |b w₂ w₂ χ - b w₁ w₁ χ| ≤
      M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖ := by
    rw [hsplit]
    calc |-b (w₁ - w₂) w₁ χ + b w₂ χ (w₁ - w₂)|
        ≤ |-b (w₁ - w₂) w₁ χ| + |b w₂ χ (w₁ - w₂)| := abs_add_le _ _
      _ = |b (w₁ - w₂) w₁ χ| + |b w₂ χ (w₁ - w₂)| := by rw [abs_neg]
      _ ≤ M * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖w₁‖ * ‖χ‖ +
            M * ‖w₂‖ * ‖χ‖ * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) := by gcongr
      _ = M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) * ‖χ‖ := by
        ring
  have hI_tri : |μ * inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))| ≤
      μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w₁ - w₂)‖ * ‖χ‖ := by
    rw [abs_mul, abs_of_nonneg hμ]
    have hcs : |inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))| ≤
        ‖I_H (ι (w₁ - w₂))‖ * ‖I_H (ι χ)‖ := abs_real_inner_le_norm _ _
    have hn1 : ‖I_H (ι (w₁ - w₂))‖ ≤ ‖I_H‖ * ‖ι (w₁ - w₂)‖ := I_H.le_opNorm _
    have hn2 : ‖I_H (ι χ)‖ ≤ ‖I_H‖ * (‖ι‖ * ‖χ‖) :=
      le_trans (I_H.le_opNorm _) (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))
    calc μ * |inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))|
        ≤ μ * (‖I_H (ι (w₁ - w₂))‖ * ‖I_H (ι χ)‖) := by gcongr
      _ ≤ μ * ((‖I_H‖ * ‖ι (w₁ - w₂)‖) * (‖I_H‖ * (‖ι‖ * ‖χ‖))) := by gcongr
      _ = μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w₁ - w₂)‖ * ‖χ‖ := by ring
  calc ν_hat⁻¹ * |(b w₂ w₂ χ - b w₁ w₁ χ) - μ * inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))|
      ≤ ν_hat⁻¹ * (|b w₂ w₂ χ - b w₁ w₁ χ| + |μ * inner ℝ (I_H (ι (w₁ - w₂))) (I_H (ι χ))|) := by
        gcongr; exact abs_sub _ _
    _ ≤ ν_hat⁻¹ * (M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) *
          ‖χ‖ + μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w₁ - w₂)‖ * ‖χ‖) := by gcongr
    _ = ν_hat⁻¹ * (M * (‖w₁‖ + ‖w₂‖) * ‖ι (w₁ - w₂)‖ ^ (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ (1 / 2 : ℝ) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w₁ - w₂)‖) * ‖χ‖ := by ring

private lemma continuous_cdaFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ V) (u : V) :
    Continuous (cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u) := by
  have hM_pos : 0 < M := hb.M_pos
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  set K := ν_hat⁻¹ * (M * (2 * ‖w₀‖ + 1) * ‖ι‖ ^ (1 / 2 : ℝ) + μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hw1 : ‖w - w₀‖ ≤ 1 := (le_min_iff.mp hw.le).1
  have hw_bound : ‖w‖ + ‖w₀‖ ≤ 2 * ‖w₀‖ + 1 := by
    have : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
    linarith
  have hι : ‖ι (w - w₀)‖ ≤ ‖ι‖ * ‖w - w₀‖ := ι.le_opNorm _
  have hpow : ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) ≤
      ‖ι‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ := by
    calc ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)
        ≤ (‖ι‖ * ‖w - w₀‖) ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) := by gcongr
      _ = ‖ι‖ ^ (1 / 2 : ℝ) * (‖w - w₀‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]
      _ = ‖ι‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]; norm_num
  have hM : 0 ≤ M := hM_pos.le
  calc ‖cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w -
          cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w₀‖
      ≤ ν_hat⁻¹ * (M * (‖w‖ + ‖w₀‖) * ‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - w₀)‖) :=
        norm_cdaFixedPointOp_sub_le I_H hν_hat hμ f u w w₀
    _ = ν_hat⁻¹ * (M * (‖w‖ + ‖w₀‖) * (‖ι (w - w₀)‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖ ^ (1 / 2 : ℝ)) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - w₀)‖) := by ring
    _ ≤ ν_hat⁻¹ * (M * (2 * ‖w₀‖ + 1) * (‖ι‖ ^ (1 / 2 : ℝ) * ‖w - w₀‖) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ * (‖ι‖ * ‖w - w₀‖)) := by gcongr
    _ = (ν_hat⁻¹ * (M * (2 * ‖w₀‖ + 1) * ‖ι‖ ^ (1 / 2 : ℝ) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2)) * ‖w - w₀‖ := by ring
    _ < K * (ε / K) := by
      have hlt : ‖w - w₀‖ < ε / K := (lt_min_iff.mp hw).2
      have hnonneg : 0 ≤ ν_hat⁻¹ * (M * (2 * ‖w₀‖ + 1) * ‖ι‖ ^ (1 / 2 : ℝ) +
          μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2) := by positivity
      nlinarith [norm_nonneg (w - w₀)]
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma isCompact_closure_cdaFixedPointOp [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (hι_compact : ∀ s : Set V, Bornology.IsBounded s → IsCompact (closure (ι '' s)))
    (I_H : H →L[ℝ] H) {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ V) (u : V)
    (s : Set V) (hs : Bornology.IsBounded s) :
    IsCompact (closure (cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u '' s)) := by
  have hM_pos : 0 < M := hb.M_pos
  have htb_out : TotallyBounded (cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u '' s) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    set B := max R 0 + 1
    have hB : 0 < B := by positivity
    set C₁ := ν_hat⁻¹ * M * (2 * B) * (2 * B) ^ (1 / 2 : ℝ) + 1
    set C₂ := ν_hat⁻¹ * μ * ‖I_H‖ ^ 2 * ‖ι‖ + 1
    have hC₁ : 0 < C₁ := by positivity
    have hC₂ : 0 < C₂ := by positivity
    set δ := min (((ε / 2) / C₁) ^ (2 : ℝ) / 2) (((ε / 2) / C₂) / 2)
    have hδ : 0 < δ := by
      have h1 : 0 < ((ε / 2) / C₁) ^ (2 : ℝ) := Real.rpow_pos_of_pos (div_pos (half_pos hε) hC₁) 2
      positivity
    have htb : TotallyBounded (ι '' s) := (hι_compact s hs).totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp htb) δ hδ
    let t' : Set H := {y ∈ t | (Metric.ball y δ ∩ (ι '' s)).Nonempty}
    have ht'_fin : t'.Finite := ht_fin.subset fun _ hy ↦ hy.1
    have : Finite t' := ht'_fin.to_subtype
    have hchoice : ∀ y : t', ∃ w ∈ s, ι w ∈ Metric.ball (y : H) δ := by
      rintro ⟨y, -, ⟨z, hz_ball, w, hw_s, rfl⟩⟩; exact ⟨w, hw_s, hz_ball⟩
    choose g hg_mem hg_ball using hchoice
    refine ⟨cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u '' Set.range g,
      (Set.finite_range g).image _, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hιw : ι w ∈ ι '' s := ⟨w, hw, rfl⟩
    obtain ⟨y₀, hy₀_t, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov hιw)
    let y₀' : t' := ⟨y₀, hy₀_t, ⟨ι w, hdist, hιw⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u (g y₀'),
      ⟨g y₀', ⟨y₀', rfl⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist ⊢
    have hdist_g : ‖ι (g y₀') - y₀‖ < δ := by simpa [dist_eq_norm] using hg_ball y₀'
    have hι_diff : ‖ι (w - g y₀')‖ < 2 * δ := by
      rw [map_sub]
      have htri : ‖ι w - ι (g y₀')‖ ≤ ‖ι w - y₀‖ + ‖y₀ - ι (g y₀')‖ := by
        simpa using norm_add_le (ι w - y₀) (y₀ - ι (g y₀'))
      rw [norm_sub_rev y₀ (ι (g y₀'))] at htri; linarith
    have hwB : ‖w‖ ≤ B := by
      have := mem_closedBall_zero_iff.mp (hR hw); linarith [le_max_left R 0]
    have hgB : ‖g y₀'‖ ≤ B := by
      have := mem_closedBall_zero_iff.mp (hR (hg_mem y₀')); linarith [le_max_left R 0]
    have hsumB : ‖w‖ + ‖g y₀'‖ ≤ 2 * B := by linarith
    have hdiffB : ‖w - g y₀'‖ ≤ 2 * B := (norm_sub_le _ _).trans hsumB
    have hM : 0 ≤ M := hM_pos.le
    have hδ1 : 2 * δ ≤ ((ε / 2) / C₁) ^ (2 : ℝ) := by
      linarith [min_le_left (((ε / 2) / C₁) ^ (2 : ℝ) / 2) (((ε / 2) / C₂) / 2)]
    have hδ2 : 2 * δ ≤ (ε / 2) / C₂ := by
      linarith [min_le_right (((ε / 2) / C₁) ^ (2 : ℝ) / 2) (((ε / 2) / C₂) / 2)]
    have hhalf : ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) ≤ (ε / 2) / C₁ := by
      calc ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) ≤ (2 * δ) ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (((ε / 2) / C₁) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
        _ = (ε / 2) / C₁ := by rw [← Real.rpow_mul (div_nonneg (half_pos hε).le hC₁.le)]; norm_num
    have hterm1 : ν_hat⁻¹ * M * (2 * B) * ((ε / 2) / C₁) * (2 * B) ^ (1 / 2 : ℝ) < ε / 2 := by
      calc ν_hat⁻¹ * M * (2 * B) * ((ε / 2) / C₁) * (2 * B) ^ (1 / 2 : ℝ)
          = (ν_hat⁻¹ * M * (2 * B) * (2 * B) ^ (1 / 2 : ℝ)) * ((ε / 2) / C₁) := by ring
        _ < C₁ * ((ε / 2) / C₁) := by
          have hpos : 0 < (ε / 2) / C₁ := div_pos (half_pos hε) hC₁; linarith
        _ = ε / 2 := mul_div_cancel₀ _ hC₁.ne'
    have hterm2 : ν_hat⁻¹ * μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - g y₀')‖ < ε / 2 := by
      calc ν_hat⁻¹ * μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - g y₀')‖
          ≤ (ν_hat⁻¹ * μ * ‖I_H‖ ^ 2 * ‖ι‖) * ((ε / 2) / C₂) := by
            gcongr; exact le_trans hι_diff.le hδ2
        _ < C₂ * ((ε / 2) / C₂) := by
          have hpos : 0 < (ε / 2) / C₂ := div_pos (half_pos hε) hC₂; linarith
        _ = ε / 2 := mul_div_cancel₀ _ hC₂.ne'
    calc ‖cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w -
            cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u (g y₀')‖
        ≤ ν_hat⁻¹ * (M * (‖w‖ + ‖g y₀'‖) * ‖ι (w - g y₀')‖ ^ (1 / 2 : ℝ) *
            ‖w - g y₀'‖ ^ (1 / 2 : ℝ) + μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - g y₀')‖) :=
          norm_cdaFixedPointOp_sub_le I_H hν_hat hμ f u w (g y₀')
      _ ≤ ν_hat⁻¹ * (M * (2 * B) * ((ε / 2) / C₁) * (2 * B) ^ (1 / 2 : ℝ) +
            μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - g y₀')‖) := by gcongr
      _ = ν_hat⁻¹ * M * (2 * B) * ((ε / 2) / C₁) * (2 * B) ^ (1 / 2 : ℝ) +
            ν_hat⁻¹ * μ * ‖I_H‖ ^ 2 * ‖ι‖ * ‖ι (w - g y₀')‖ := by ring
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_out.closure, isClosed_closure.isComplete⟩

/-- Existence of weak solutions to the CDA-NSE system (`\label{cdansewp}`, `main2.tex:256-260`)
proved via Schaefer's / Leray–Schauder's fixed-point theorem (`TauCeti.schaeferFixedPoint`). -/
theorem cda_nse_existence [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (hι_compact : ∀ s : Set V, Bornology.IsBounded s → IsCompact (closure (ι '' s)))
    (I_H : H →L[ℝ] H) {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 < μ)
    (f : StrongDual ℝ V) (u : V) :
    ∃ v : V, IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v := by
  obtain ⟨v, hv⟩ := TauCeti.schaeferFixedPoint
    (continuous_cdaFixedPointOp (ι := ι) (M := M) I_H hν_hat hμ.le f u)
    (isCompact_closure_cdaFixedPointOp (ι := ι) (M := M) hι_compact I_H hν_hat hμ.le f u)
    (by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt (ν_hat⁻¹ * (ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2)), ?_⟩
      rintro w ⟨θ, hθ, hθw⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hinner : inner ℝ w w =
          θ * (ν_hat⁻¹ * (f w - b w w w - μ * inner ℝ (I_H (ι (w - u))) (I_H (ι w)))) := by
        have h0 : inner ℝ w w =
            inner ℝ (θ • cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u w) w := by
          nth_rw 1 [hθw]
        rw [h0, real_inner_smul_left, inner_cdaFixedPointOp (ι := ι) (M := M) b]
      rw [real_inner_self_eq_norm_sq, hb.skew_self, sub_zero, map_sub, map_sub,
        inner_sub_left, real_inner_self_eq_norm_sq] at hinner
      have hmul : ν_hat * ‖w‖ ^ 2 + θ * μ * ‖I_H (ι w)‖ ^ 2 =
          θ * f w + θ * μ * inner ℝ (I_H (ι u)) (I_H (ι w)) := by
        have h1 : ν_hat * ‖w‖ ^ 2 =
            θ * (f w - μ * (‖I_H (ι w)‖ ^ 2 - inner ℝ (I_H (ι u)) (I_H (ι w)))) := by
          rw [hinner]; field_simp [hν_hat.ne']
        linarith
      have hf_le : f w ≤ ‖f‖ * ‖w‖ := le_trans (Real.le_norm_self (f w)) (f.le_opNorm w)
      have hf_nonneg : 0 ≤ ‖f‖ * ‖w‖ := by positivity
      have hy1 : θ * f w ≤ (1 / 2) * ν_hat⁻¹ * ‖f‖ ^ 2 + (ν_hat / 2) * ‖w‖ ^ 2 := by
        have h1 : θ * f w ≤ 1 * (‖f‖ * ‖w‖) := by nlinarith [hθ.1, hθ.2]
        have h2 := young_two (A := ‖f‖) (B := ‖w‖) (by positivity : 0 < ν_hat / 2)
        have hinv : (1 / 4) * (ν_hat / 2)⁻¹ = (1 / 2) * ν_hat⁻¹ := by field_simp [hν_hat.ne']; ring
        rw [hinv] at h2; linarith
      have hI_le : inner ℝ (I_H (ι u)) (I_H (ι w)) ≤ ‖I_H (ι u)‖ * ‖I_H (ι w)‖ :=
        real_inner_le_norm _ _
      have hy2 : θ * μ * inner ℝ (I_H (ι u)) (I_H (ι w)) ≤
          (μ / 2) * ‖I_H (ι u)‖ ^ 2 + θ * μ * ‖I_H (ι w)‖ ^ 2 := by
        have h1 : ‖I_H (ι u)‖ * ‖I_H (ι w)‖ ≤
            (1 / 2) * ‖I_H (ι u)‖ ^ 2 + (1 / 2) * ‖I_H (ι w)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖I_H (ι u)‖ - ‖I_H (ι w)‖)]
        have h2 : 0 ≤ θ * μ := mul_nonneg hθ.1.le hμ.le
        have h3 : θ * μ * (‖I_H (ι u)‖ * ‖I_H (ι w)‖) ≤
            θ * μ * ((1 / 2) * ‖I_H (ι u)‖ ^ 2 + (1 / 2) * ‖I_H (ι w)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 h2
        have h4 : θ * μ * ‖I_H (ι u)‖ ^ 2 ≤ 1 * μ * ‖I_H (ι u)‖ ^ 2 := by
          gcongr; exact hθ.2.le
        have h5 : 0 ≤ θ * μ * ‖I_H (ι w)‖ ^ 2 := by positivity
        nlinarith
      have hw_sq : ‖w‖ ^ 2 ≤ ν_hat⁻¹ * (ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2) := by
        have h1 : ν_hat * ‖w‖ ^ 2 ≤ ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2 := by linarith
        have h2 : ν_hat⁻¹ * (ν_hat * ‖w‖ ^ 2) ≤
            ν_hat⁻¹ * (ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν_hat.le)
        have h3 : ν_hat⁻¹ * (ν_hat * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by field_simp [hν_hat.ne']
        linarith
      exact (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _)).mp
        (hw_sq.trans_eq (Real.sq_sqrt (by positivity)).symm))
  refine ⟨v, fun χ ↦ ?_⟩
  have h1 : inner ℝ v χ =
      ν_hat⁻¹ * (f χ - b v v χ - μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ))) := by
    conv_lhs => rw [← hv.eq]
    exact inner_cdaFixedPointOp (ι := ι) (M := M) b I_H ν_hat μ f u v χ
  calc ν_hat * inner ℝ v χ + b v v χ + μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ))
      = ν_hat * (ν_hat⁻¹ * (f χ - b v v χ - μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)))) +
          b v v χ + μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) := by rw [h1]
    _ = f χ := by field_simp [hν_hat.ne']; ring

end CdaExistence

section CdaUniquenessAndStability

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `μ ≥ ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2)` and
`Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2 * H_mesh ≤ ν_hat ^ 2`, the coercivity constant
`cdaCoercivityConst ν_hat μ C_I H_mesh` dominates `(27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3`. -/
theorem cdaCoercivityConst_ge_of_mesh_bound {ν_hat μ C_I H_mesh M C_v : ℝ}
    (hν_hat : 0 < ν_hat) (hCI : 0 < C_I) (hH_pos : 0 < H_mesh)
    (hμ : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (hH : Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2 * H_mesh ≤ ν_hat ^ 2) :
    (27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 ≤ cdaCoercivityConst ν_hat μ C_I H_mesh := by
  have hmin : cdaCoercivityConst ν_hat μ C_I H_mesh = ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) := by
    rw [cdaCoercivityConst_def, min_eq_right]
    have hmul : ν_hat ≤ μ * (2 * C_I ^ 2 * H_mesh ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < 2 * C_I ^ 2 * H_mesh ^ 2)).mp hμ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hmin]
  have hsq : (Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2 * H_mesh) ^ 2 ≤ (ν_hat ^ 2) ^ 2 := by gcongr
  have h27 : (Real.sqrt 27) ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  have hpoly : 27 * C_I ^ 2 * M ^ 4 * C_v ^ 4 * H_mesh ^ 2 ≤ ν_hat ^ 4 := by
    have hrew : (Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2 * H_mesh) ^ 2 =
        (Real.sqrt 27) ^ 2 * C_I ^ 2 * M ^ 4 * C_v ^ 4 * H_mesh ^ 2 := by ring
    rw [hrew, h27] at hsq
    linarith [show (ν_hat ^ 2) ^ 2 = ν_hat ^ 4 by ring]
  rw [le_div_iff₀ (by positivity : 0 < 4 * C_I ^ 2 * H_mesh ^ 2)]
  have hmul : (27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 * (4 * C_I ^ 2 * H_mesh ^ 2) ≤
      ν_hat⁻¹ ^ 3 * ν_hat ^ 4 := by
    have heq : (27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 * (4 * C_I ^ 2 * H_mesh ^ 2) =
        ν_hat⁻¹ ^ 3 * (27 * C_I ^ 2 * M ^ 4 * C_v ^ 4 * H_mesh ^ 2) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  have hinv4 : ν_hat⁻¹ ^ 3 * ν_hat ^ 4 = ν_hat := by field_simp [hν_hat.ne']
  linarith

private lemma trilinear_young_absorb
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (e w : V) (hw : M * ‖w‖ ≤ C) :
    -b e w e ≤ (27 / 256) * C ^ 4 * γ⁻¹ ^ 3 * ‖ι e‖ ^ 2 + γ * ‖e‖ ^ 2 := by
  have hb_le : -b e w e ≤ M * ‖w‖ * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (3 / 2 : ℝ) := by
    have h1 := hb.abs_bound_left_half e w e
    have h2 : -b e w e ≤ |b e w e| := neg_le_abs _
    have hpow : ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ = ‖e‖ ^ (3 / 2 : ℝ) := by
      calc ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ = ‖e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖e‖ ^ (1 / 2 + 1 : ℝ) :=
          (Real.rpow_add_of_nonneg (norm_nonneg e) (by norm_num) (by norm_num)).symm
        _ = ‖e‖ ^ (3 / 2 : ℝ) := by norm_num
    calc -b e w e ≤ |b e w e| := h2
      _ ≤ M * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖w‖ * ‖e‖ := h1
      _ = M * ‖w‖ * ‖ι e‖ ^ (1 / 2 : ℝ) * (‖e‖ ^ (1 / 2 : ℝ) * ‖e‖) := by ring
      _ = M * ‖w‖ * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (3 / 2 : ℝ) := by rw [hpow]
  have hy := young_three_halves (A := ‖ι e‖) (B := ‖e‖) (C := C)
    (norm_nonneg _) (norm_nonneg _) hC hγ
  have hstep : M * ‖w‖ * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (3 / 2 : ℝ) ≤
      C * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (3 / 2 : ℝ) := by gcongr
  linarith

/-- Uniqueness of weak solutions to the CDA-NSE system (`\label{cdansewp}`, `main2.tex:256-289`). -/
theorem cda_nse_uniqueness {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_P C_I H_mesh M : ℝ}
    [hP : HasPoincareEmbedding ι C_P]
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_hat μ : ℝ} (hν : 0 < ν) (hν_hat : 0 < ν_hat)
    {f : StrongDual ℝ V} {u v₁ v₂ : V}
    (hμ : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (hH : Real.sqrt 27 * C_I * M ^ 2 *
      cdaStabilityBound C_P C_I ν ν_hat μ f ^ 2 * H_mesh ≤ ν_hat ^ 2)
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv₁ : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v₁)
    (hv₂ : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v₂) :
    v₁ = v₂ := by
  have hCI : 0 < C_I := hI.C_I_pos
  have hH_pos : 0 < H_mesh := hI.H_pos
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  set e := v₁ - v₂
  have he_eq : ∀ χ : V,
      ν_hat * inner ℝ e χ + b v₁ e χ + b e v₂ χ + μ * inner ℝ (I_H (ι e)) (I_H (ι χ)) = 0 := by
    intro χ
    have h1 := hv₁ χ
    have h2 := hv₂ χ
    have hIlin : I_H (ι (v₁ - u)) - I_H (ι (v₂ - u)) = I_H (ι e) := by
      rw [← map_sub, ← map_sub]; congr 2; dsimp [e]; abel
    have hinnerI : inner ℝ (I_H (ι (v₁ - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v₂ - u))) (I_H (ι χ)) = inner ℝ (I_H (ι e)) (I_H (ι χ)) := by
      rw [← inner_sub_left, hIlin]
    have hbdiff := trilinear_diff_split b v₁ v₂ χ
    have hinnerV : inner ℝ v₁ χ - inner ℝ v₂ χ = inner ℝ e χ := (inner_sub_left _ _ _).symm
    linear_combination h1 - h2 - ν_hat * hinnerV - hbdiff - μ * hinnerI
  have he := he_eq e
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  have hcoerc : (ν_hat / 2) * ‖e‖ ^ 2 + lam * ‖ι e‖ ^ 2 ≤
      ν_hat * ‖e‖ ^ 2 + μ * ‖I_H (ι e)‖ ^ 2 :=
    cda_coercivity_lower_bound hν_hat hμ_pos e
  set Cv := cdaStabilityBound C_P C_I ν ν_hat μ f
  have hM : 0 ≤ M := hb.M_pos.le
  have hv₂_bound : M * ‖v₂‖ ≤ M * Cv :=
    mul_le_mul_of_nonneg_left
      (cda_nse_stability (H_mesh := H_mesh) (M := M) hν hν_hat hμ_pos.le hu hv₂) hM
  have hy := trilinear_young_absorb (ι := ι) (b := b)
    (mul_nonneg hM (cdaStabilityBound_nonneg C_P C_I ν ν_hat μ f))
    (by positivity : 0 < ν_hat / 4) e v₂ hv₂_bound
  have hconst : (27 / 256) * (M * Cv) ^ 4 * (ν_hat / 4)⁻¹ ^ 3 =
      (27 / 4) * M ^ 4 * Cv ^ 4 * ν_hat⁻¹ ^ 3 := by field_simp [hν_hat.ne']; ring
  rw [hconst] at hy
  have hlam_ge : (27 / 4) * M ^ 4 * Cv ^ 4 * ν_hat⁻¹ ^ 3 ≤ lam :=
    cdaCoercivityConst_ge_of_mesh_bound hν_hat hCI hH_pos hμ hH
  have hsecond : 0 ≤ (lam - (27 / 4) * M ^ 4 * Cv ^ 4 * ν_hat⁻¹ ^ 3) * ‖ι e‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hlam_ge) (sq_nonneg _)
  have he0 : ‖e‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖e‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he0))

/-- General perturbation estimate comparing two CDA-NSE solutions `v₁` (at `ν_hat₁, f₁, u₁`)
and `v₂` (at `ν_hat₂, f₂, u₂`) whenever the coercivity margin
`δ = cdaCoercivityConst ν_hat₁ μ C_I H_mesh - (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3` is
strictly positive. -/
theorem cda_nse_perturbation_bound {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_I H_mesh M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat₁ ν_hat₂ μ : ℝ} (hν₁ : 0 < ν_hat₁) (hμ : 0 < μ)
    {f₁ f₂ : StrongDual ℝ V} {u₁ u₂ v₁ v₂ : V}
    (hv₁ : IsCdaNavierStokesSolution ι b I_H ν_hat₁ μ f₁ u₁ v₁)
    (hv₂ : IsCdaNavierStokesSolution ι b I_H ν_hat₂ μ f₂ u₂ v₂)
    (hδ : 0 < cdaCoercivityConst ν_hat₁ μ C_I H_mesh -
      (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3) :
    (ν_hat₁ / 8) * ‖v₁ - v₂‖ ^ 2 +
      ((cdaCoercivityConst ν_hat₁ μ C_I H_mesh -
        (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3) / 2) * ‖ι (v₁ - v₂)‖ ^ 2 ≤
      4 * ν_hat₁⁻¹ * ‖f₁ - f₂‖ ^ 2 +
      4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 +
      (μ ^ 2 * C_I ^ 2 / (2 * (cdaCoercivityConst ν_hat₁ μ C_I H_mesh -
        (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3))) * ‖I_H (ι (u₁ - u₂))‖ ^ 2 := by
  set e := v₁ - v₂
  set lam₁ := cdaCoercivityConst ν_hat₁ μ C_I H_mesh
  set δ := lam₁ - (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3
  have he_eq : ∀ χ : V,
      ν_hat₁ * inner ℝ e χ + b v₁ e χ + b e v₂ χ + μ * inner ℝ (I_H (ι e)) (I_H (ι χ)) =
        (f₁ - f₂) χ + (ν_hat₂ - ν_hat₁) * inner ℝ v₂ χ +
          μ * inner ℝ (I_H (ι (u₁ - u₂))) (I_H (ι χ)) := by
    intro χ
    have h1 := hv₁ χ
    have h2 := hv₂ χ
    have hIlin : I_H (ι (v₁ - u₁)) - I_H (ι (v₂ - u₂)) =
        I_H (ι e) - I_H (ι (u₁ - u₂)) := by
      rw [← map_sub, ← map_sub, ← map_sub, ← map_sub]; congr 2; dsimp [e]; abel
    have hinnerI : inner ℝ (I_H (ι (v₁ - u₁))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v₂ - u₂))) (I_H (ι χ)) =
        inner ℝ (I_H (ι e)) (I_H (ι χ)) - inner ℝ (I_H (ι (u₁ - u₂))) (I_H (ι χ)) := by
      rw [← inner_sub_left, hIlin, inner_sub_left]
    have hbdiff := trilinear_diff_split b v₁ v₂ χ
    have hinnerV : inner ℝ v₁ χ - inner ℝ v₂ χ = inner ℝ e χ := (inner_sub_left _ _ _).symm
    simp only [sub_apply]
    linear_combination h1 - h2 - ν_hat₁ * hinnerV - hbdiff - μ * hinnerI
  have he := he_eq e
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  have hcoerc : (ν_hat₁ / 2) * ‖e‖ ^ 2 + lam₁ * ‖ι e‖ ^ 2 ≤
      ν_hat₁ * ‖e‖ ^ 2 + μ * ‖I_H (ι e)‖ ^ 2 :=
    cda_coercivity_lower_bound hν₁ hμ e
  have ht1 : (f₁ - f₂) e ≤ 4 * ν_hat₁⁻¹ * ‖f₁ - f₂‖ ^ 2 + (ν_hat₁ / 16) * ‖e‖ ^ 2 := by
    have h1 : (f₁ - f₂) e ≤ ‖f₁ - f₂‖ * ‖e‖ :=
      le_trans (Real.le_norm_self _) ((f₁ - f₂).le_opNorm e)
    have h2 := young_two (A := ‖f₁ - f₂‖) (B := ‖e‖) (by positivity : 0 < ν_hat₁ / 16)
    have hinv : (1 / 4) * (ν_hat₁ / 16)⁻¹ = 4 * ν_hat₁⁻¹ := by field_simp [hν₁.ne']; ring
    rw [hinv] at h2; linarith
  have ht2 : (ν_hat₂ - ν_hat₁) * inner ℝ v₂ e ≤
      4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 + (ν_hat₁ / 16) * ‖e‖ ^ 2 := by
    have h1 : (ν_hat₂ - ν_hat₁) * inner ℝ v₂ e ≤ |ν_hat₁ - ν_hat₂| * ‖v₂‖ * ‖e‖ := by
      rw [abs_sub_comm]
      calc (ν_hat₂ - ν_hat₁) * inner ℝ v₂ e ≤ |(ν_hat₂ - ν_hat₁) * inner ℝ v₂ e| := le_abs_self _
        _ = |ν_hat₂ - ν_hat₁| * |inner ℝ v₂ e| := abs_mul _ _
        _ ≤ |ν_hat₂ - ν_hat₁| * (‖v₂‖ * ‖e‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
        _ = |ν_hat₂ - ν_hat₁| * ‖v₂‖ * ‖e‖ := by ring
    have h2 := young_two (A := |ν_hat₁ - ν_hat₂| * ‖v₂‖) (B := ‖e‖)
      (by positivity : 0 < ν_hat₁ / 16)
    have hinv : (1 / 4) * (ν_hat₁ / 16)⁻¹ * (|ν_hat₁ - ν_hat₂| * ‖v₂‖) ^ 2 =
        4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by field_simp [hν₁.ne']; ring
    rw [hinv] at h2; linarith
  have ht3 : μ * inner ℝ (I_H (ι (u₁ - u₂))) (I_H (ι e)) ≤
      (μ ^ 2 * C_I ^ 2 / (2 * δ)) * ‖I_H (ι (u₁ - u₂))‖ ^ 2 + (δ / 2) * ‖ι e‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖I_H (ι (u₁ - u₂))‖ := norm_nonneg _
    have hmu_le : 0 ≤ μ := hμ.le
    have h1 : μ * inner ℝ (I_H (ι (u₁ - u₂))) (I_H (ι e)) ≤
        μ * C_I * ‖I_H (ι (u₁ - u₂))‖ * ‖ι e‖ := by
      calc μ * inner ℝ (I_H (ι (u₁ - u₂))) (I_H (ι e))
          ≤ μ * (‖I_H (ι (u₁ - u₂))‖ * ‖I_H (ι e)‖) := by
            gcongr; exact real_inner_le_norm _ _
        _ ≤ μ * (‖I_H (ι (u₁ - u₂))‖ * (C_I * ‖ι e‖)) := by
            gcongr; exact hI.norm_interp_le e
        _ = μ * C_I * ‖I_H (ι (u₁ - u₂))‖ * ‖ι e‖ := by ring
    have h2 := young_two (A := μ * C_I * ‖I_H (ι (u₁ - u₂))‖) (B := ‖ι e‖)
      (by positivity : 0 < δ / 2)
    have hinv : (1 / 4) * (δ / 2)⁻¹ * (μ * C_I * ‖I_H (ι (u₁ - u₂))‖) ^ 2 =
        (μ ^ 2 * C_I ^ 2 / (2 * δ)) * ‖I_H (ι (u₁ - u₂))‖ ^ 2 := by field_simp [hδ.ne']; ring
    rw [hinv] at h2; linarith
  have ht4 : -b e v₂ e ≤
      (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3 * ‖ι e‖ ^ 2 + (ν_hat₁ / 4) * ‖e‖ ^ 2 := by
    have h2 := trilinear_young_absorb (ι := ι) (b := b)
      (mul_nonneg hb.M_pos.le (norm_nonneg _)) (by positivity : 0 < ν_hat₁ / 4) e v₂ le_rfl
    have hconst : (27 / 256) * (M * ‖v₂‖) ^ 4 * (ν_hat₁ / 4)⁻¹ ^ 3 =
        (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3 := by field_simp [hν₁.ne']; ring
    rw [hconst] at h2; exact h2
  have hlam_split : lam₁ * ‖ι e‖ ^ 2 =
      ((27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3 + δ / 2 + δ / 2) * ‖ι e‖ ^ 2 := by
    dsimp [δ]; ring
  linarith

/-- Continuous dependence of CDA-NSE solutions on forcing `f` and reference data `u` at fixed
estimated viscosity `ν_hat` (`\label{cdansewp}`, `main2.tex:288`). -/
theorem cda_nse_continuous_dependence {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_I H_mesh M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 < μ)
    {f₁ f₂ : StrongDual ℝ V} {u₁ u₂ v₁ v₂ : V}
    (hv₁ : IsCdaNavierStokesSolution ι b I_H ν_hat μ f₁ u₁ v₁)
    (hv₂ : IsCdaNavierStokesSolution ι b I_H ν_hat μ f₂ u₂ v₂)
    (hδ : 0 < cdaCoercivityConst ν_hat μ C_I H_mesh -
      (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat⁻¹ ^ 3) :
    (ν_hat / 8) * ‖v₁ - v₂‖ ^ 2 +
      ((cdaCoercivityConst ν_hat μ C_I H_mesh -
        (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat⁻¹ ^ 3) / 2) * ‖ι (v₁ - v₂)‖ ^ 2 ≤
      4 * ν_hat⁻¹ * ‖f₁ - f₂‖ ^ 2 +
      (μ ^ 2 * C_I ^ 2 / (2 * (cdaCoercivityConst ν_hat μ C_I H_mesh -
        (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat⁻¹ ^ 3))) * ‖I_H (ι (u₁ - u₂))‖ ^ 2 := by
  have hpert := cda_nse_perturbation_bound hν_hat hμ hv₁ hv₂ hδ
  simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hpert
  exact hpert

/-- Local Lipschitz dependence of the CDA-NSE solution `v(ν_hat)` on the estimated viscosity
`ν_hat` on any interval `[ν_min, ∞)` where the coercivity margin holds (`main2.tex:636`). -/
theorem cda_nse_lipschitz_viscosity {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_P C_I H_mesh M : ℝ}
    [hP : HasPoincareEmbedding ι C_P]
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_min ν_hat₁ ν_hat₂ μ : ℝ}
    (hν : 0 < ν) (hν_min : 0 < ν_min)
    (hν₁ : ν_min ≤ ν_hat₁) (hν₂ : ν_min ≤ ν_hat₂) (hμ : 0 < μ)
    {f : StrongDual ℝ V} {u v₁ v₂ : V}
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv₁ : IsCdaNavierStokesSolution ι b I_H ν_hat₁ μ f u v₁)
    (hv₂ : IsCdaNavierStokesSolution ι b I_H ν_hat₂ μ f u v₂)
    (hmargin : (27 / 4) * M ^ 4 * cdaStabilityBound C_P C_I ν ν_min μ f ^ 4 * ν_hat₁⁻¹ ^ 3 <
      cdaCoercivityConst ν_hat₁ μ C_I H_mesh) :
    ‖v₁ - v₂‖ ≤ 4 * Real.sqrt 2 * ν_min⁻¹ *
      cdaStabilityBound C_P C_I ν ν_min μ f * |ν_hat₁ - ν_hat₂| := by
  have hν₁_pos : 0 < ν_hat₁ := lt_of_lt_of_le hν_min hν₁
  have hν₂_pos : 0 < ν_hat₂ := lt_of_lt_of_le hν_min hν₂
  set Cv_min := cdaStabilityBound C_P C_I ν ν_min μ f
  have hv₂_bound : ‖v₂‖ ≤ Cv_min := by
    calc ‖v₂‖ ≤ cdaStabilityBound C_P C_I ν ν_hat₂ μ f :=
          cda_nse_stability (H_mesh := H_mesh) (M := M) hν hν₂_pos hμ.le hu hv₂
      _ ≤ Cv_min := cdaStabilityBound_anti_nu_hat hν_min hν₂ hμ.le f
  have hM : 0 ≤ M := hb.M_pos.le
  have hv₂_pow : (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3 ≤
      (27 / 4) * M ^ 4 * Cv_min ^ 4 * ν_hat₁⁻¹ ^ 3 := by gcongr
  have hδ : 0 < cdaCoercivityConst ν_hat₁ μ C_I H_mesh -
      (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3 := by linarith
  have hpert := cda_nse_perturbation_bound hν₁_pos hμ hv₁ hv₂ hδ
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, map_zero, add_zero] at hpert
  have hsecond : 0 ≤ ((cdaCoercivityConst ν_hat₁ μ C_I H_mesh -
      (27 / 4) * M ^ 4 * ‖v₂‖ ^ 4 * ν_hat₁⁻¹ ^ 3) / 2) * ‖ι (v₁ - v₂)‖ ^ 2 := by positivity
  have hsq1 : (ν_hat₁ / 8) * ‖v₁ - v₂‖ ^ 2 ≤
      4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by linarith
  have hinv1 : ν_hat₁⁻¹ ≤ ν_min⁻¹ := inv_anti₀ hν_min hν₁
  have hinv1_nonneg : 0 ≤ ν_hat₁⁻¹ := inv_nonneg.mpr hν₁_pos.le
  have hinv_sq : ν_hat₁⁻¹ ^ 2 ≤ ν_min⁻¹ ^ 2 := by nlinarith
  have hCv_nonneg : 0 ≤ Cv_min := cdaStabilityBound_nonneg C_P C_I ν ν_min μ f
  have hsq2 : ‖v₁ - v₂‖ ^ 2 ≤
      (4 * Real.sqrt 2 * ν_min⁻¹ * Cv_min * |ν_hat₁ - ν_hat₂|) ^ 2 := by
    have hmul : ‖v₁ - v₂‖ ^ 2 ≤ 32 * ν_hat₁⁻¹ ^ 2 * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by
      have h1 : (8 * ν_hat₁⁻¹) * ((ν_hat₁ / 8) * ‖v₁ - v₂‖ ^ 2) ≤
          (8 * ν_hat₁⁻¹) * (4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2) :=
        mul_le_mul_of_nonneg_left hsq1 (by positivity)
      have h2 : (8 * ν_hat₁⁻¹) * ((ν_hat₁ / 8) * ‖v₁ - v₂‖ ^ 2) = ‖v₁ - v₂‖ ^ 2 := by
        field_simp [hν₁_pos.ne']
      linarith [show (8 * ν_hat₁⁻¹) * (4 * ν_hat₁⁻¹ * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2) =
        32 * ν_hat₁⁻¹ ^ 2 * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 by ring]
    have hrhs : (4 * Real.sqrt 2 * ν_min⁻¹ * Cv_min * |ν_hat₁ - ν_hat₂|) ^ 2 =
        32 * ν_min⁻¹ ^ 2 * Cv_min ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (4 * Real.sqrt 2 * ν_min⁻¹ * Cv_min * |ν_hat₁ - ν_hat₂|) ^ 2
          = 16 * (Real.sqrt 2) ^ 2 * ν_min⁻¹ ^ 2 * Cv_min ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by ring
        _ = 32 * ν_min⁻¹ ^ 2 * Cv_min ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by rw [h2]; ring
    calc ‖v₁ - v₂‖ ^ 2 ≤ 32 * ν_hat₁⁻¹ ^ 2 * ‖v₂‖ ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := hmul
      _ ≤ 32 * ν_min⁻¹ ^ 2 * Cv_min ^ 2 * |ν_hat₁ - ν_hat₂| ^ 2 := by gcongr
      _ = (4 * Real.sqrt 2 * ν_min⁻¹ * Cv_min * |ν_hat₁ - ν_hat₂|) ^ 2 := hrhs.symm
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2

end CdaUniquenessAndStability

section CdaConsistencyError

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Consistency error bounds (`\label{cdanseconsistency}`, `main2.tex:293-338`) between the
exact steady NSE solution `u` at viscosity `ν` and the CDA-NSE solution `v` at estimated
viscosity `ν_hat`, under `μ ≥ ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2)` and
`46 * C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * α_0 ^ 2 * H_mesh ≤ 1`. -/
theorem cda_nse_consistency_error {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_I H_mesh M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_hat μ : ℝ} (hν : 0 < ν) (hν_hat : 0 < ν_hat)
    {f : StrongDual ℝ V} {u v : V}
    (hμ : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (hH : 46 * C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * nseReynoldsNumber M ν f ^ 2 * H_mesh ≤ 1)
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v) :
    ‖u - v‖ ≤ 2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) * ‖u‖ ∧
      ‖ι (u - v)‖ ≤ 2 * Real.sqrt 2 * C_I * H_mesh * (|ν_hat - ν| / (ν_hat * ν)) * ‖f‖ := by
  have hCI : 0 < C_I := hI.C_I_pos
  have hH_pos : 0 < H_mesh := hI.H_pos
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  set e := u - v
  have he_eq : ∀ χ : V,
      ν_hat * inner ℝ e χ + (ν - ν_hat) * inner ℝ u χ +
        b v e χ + b e u χ + μ * inner ℝ (I_H (ι e)) (I_H (ι χ)) = 0 := by
    intro χ
    have h1 := hu χ
    have h2 := hv χ
    have hbdiff := trilinear_diff_split b u v χ
    have hb_comm : b u (u - v) χ + b (u - v) v χ = b v e χ + b e u χ := by
      have hu_eq : u = e + v := (sub_add_cancel u v).symm
      change b u e χ + b e v χ = b v e χ + b e u χ
      calc b u e χ + b e v χ = b (e + v) e χ + b e v χ := by rw [← hu_eq]
        _ = b e e χ + b v e χ + b e v χ := by simp
        _ = b v e χ + (b e e χ + b e v χ) := by ring
        _ = b v e χ + b e (e + v) χ := by simp
        _ = b v e χ + b e u χ := by rw [← hu_eq]
    rw [hb_comm] at hbdiff
    have hIlin : I_H (ι (v - u)) = -I_H (ι e) := by
      have hsub : v - u = -e := by dsimp [e]; abel
      rw [hsub, map_neg, map_neg]
    have hinnerI : inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) =
        -inner ℝ (I_H (ι e)) (I_H (ι χ)) := by
      rw [hIlin, inner_neg_left]
    have hinnerV : inner ℝ u χ - inner ℝ v χ = inner ℝ e χ := (inner_sub_left _ _ _).symm
    linear_combination h1 - h2 - ν_hat * hinnerV - hbdiff + μ * hinnerI
  have he := he_eq e
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  have hcoerc : (ν_hat / 2) * ‖e‖ ^ 2 + lam * ‖ι e‖ ^ 2 ≤
      ν_hat * ‖e‖ ^ 2 + μ * ‖I_H (ι e)‖ ^ 2 :=
    cda_coercivity_lower_bound hν_hat hμ_pos e
  have ht1 : (ν_hat - ν) * inner ℝ u e ≤
      (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 + (ν_hat / 4) * ‖e‖ ^ 2 := by
    have h1 : (ν_hat - ν) * inner ℝ u e ≤ |ν_hat - ν| * ‖u‖ * ‖e‖ := by
      calc (ν_hat - ν) * inner ℝ u e ≤ |(ν_hat - ν) * inner ℝ u e| := le_abs_self _
        _ = |ν_hat - ν| * |inner ℝ u e| := abs_mul _ _
        _ ≤ |ν_hat - ν| * (‖u‖ * ‖e‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ = |ν_hat - ν| * ‖u‖ * ‖e‖ := by ring
    have h2 := young_two (A := |ν_hat - ν| * ‖u‖) (B := ‖e‖) (by positivity : 0 < ν_hat / 4)
    have hinv : (1 / 4) * (ν_hat / 4)⁻¹ * (|ν_hat - ν| * ‖u‖) ^ 2 =
        (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 := by field_simp [hν_hat.ne']
    rw [hinv] at h2; linarith
  set α_0 := nseReynoldsNumber M ν f
  have hM : 0 ≤ M := hb.M_pos.le
  have hα_nonneg : 0 ≤ α_0 := by dsimp [α_0]; rw [nseReynoldsNumber_def]; positivity
  have hMu : M * ‖u‖ ≤ ν * α_0 := by
    calc M * ‖u‖ ≤ M * (ν⁻¹ * ‖f‖) := by
          gcongr; exact nse_apriori_bound (ι := ι) (M := M) hν hu
      _ = ν * (M * ν⁻¹ ^ 2 * ‖f‖) := by field_simp [hν.ne']
      _ = ν * α_0 := by dsimp [α_0]; rw [nseReynoldsNumber_def]
  have ht2 : -b e u e ≤
      54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 * ‖ι e‖ ^ 2 + (ν_hat / 8) * ‖e‖ ^ 2 := by
    have h2 := trilinear_young_absorb (ι := ι) (b := b)
      (by positivity) (by positivity : 0 < ν_hat / 8) e u hMu
    have hconst : (27 / 256) * (ν * α_0) ^ 4 * (ν_hat / 8)⁻¹ ^ 3 =
        54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 := by field_simp [hν_hat.ne']; ring
    rw [hconst] at h2; exact h2
  have hZ1 : (ν_hat / 8) * ‖e‖ ^ 2 + lam * ‖ι e‖ ^ 2 ≤
      (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 + 54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 * ‖ι e‖ ^ 2 := by
    have hneg : (ν - ν_hat) * inner ℝ u e = -((ν_hat - ν) * inner ℝ u e) := by ring
    linarith
  have hlam_eq : lam = ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) := by
    dsimp [lam]; rw [cdaCoercivityConst_def, min_eq_right]
    have hmul : ν_hat ≤ μ * (2 * C_I ^ 2 * H_mesh ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < 2 * C_I ^ 2 * H_mesh ^ 2)).mp hμ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have habsorb : 54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 ≤ lam / 2 := by
    have hsq : (46 * C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * α_0 ^ 2 * H_mesh) ^ 2 ≤ 1 ^ 2 := by gcongr
    have hpoly : 432 * C_I ^ 2 * ν ^ 4 * ν_hat⁻¹ ^ 4 * α_0 ^ 4 * H_mesh ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * α_0 ^ 2 * H_mesh)]
    rw [hlam_eq, div_div, le_div_iff₀ (by positivity : 0 < 4 * C_I ^ 2 * H_mesh ^ 2 * 2)]
    have hmul : 54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 * (4 * C_I ^ 2 * H_mesh ^ 2 * 2) =
        ν_hat * (432 * C_I ^ 2 * ν ^ 4 * ν_hat⁻¹ ^ 4 * α_0 ^ 4 * H_mesh ^ 2) := by
      field_simp [hν_hat.ne']; ring
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hpoly hν_hat.le).trans_eq (mul_one ν_hat)
  have hZ2 : (ν_hat / 8) * ‖e‖ ^ 2 + (lam / 2) * ‖ι e‖ ^ 2 ≤
      (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 := by
    have h1 : 54 * ν_hat⁻¹ ^ 3 * ν ^ 4 * α_0 ^ 4 * ‖ι e‖ ^ 2 ≤ (lam / 2) * ‖ι e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right habsorb (sq_nonneg _)
    linarith
  have hlam_nonneg : 0 ≤ lam := cdaCoercivityConst_nonneg hν_hat.le hμ_pos.le
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · have hgrad_sq : ‖e‖ ^ 2 ≤ (2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) * ‖u‖) ^ 2 := by
      have hnonneg2 : 0 ≤ (lam / 2) * ‖ι e‖ ^ 2 := by positivity
      have h1 : (ν_hat / 8) * ‖e‖ ^ 2 ≤ (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 := by linarith
      have h2 : (8 * ν_hat⁻¹) * ((ν_hat / 8) * ‖e‖ ^ 2) ≤
          (8 * ν_hat⁻¹) * ((|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (8 * ν_hat⁻¹) * ((ν_hat / 8) * ‖e‖ ^ 2) = ‖e‖ ^ 2 := by field_simp [hν_hat.ne']
      have h4 : (8 * ν_hat⁻¹) * ((|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2) =
          (2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) * ‖u‖) ^ 2 := by
        calc (8 * ν_hat⁻¹) * ((|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2)
            = 4 * 2 * (|ν_hat - ν| / ν_hat) ^ 2 * ‖u‖ ^ 2 := by field_simp [hν_hat.ne']; ring
          _ = 4 * (Real.sqrt 2) ^ 2 * (|ν_hat - ν| / ν_hat) ^ 2 * ‖u‖ ^ 2 := by rw [hsqrt2]
          _ = (2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) * ‖u‖) ^ 2 := by ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg e) (by positivity)).mp hgrad_sq
  · have hl2_sq : ‖ι e‖ ^ 2 ≤
        (2 * Real.sqrt 2 * C_I * H_mesh * (|ν_hat - ν| / (ν_hat * ν)) * ‖f‖) ^ 2 := by
      have hu_bound : ‖u‖ ≤ ν⁻¹ * ‖f‖ := nse_apriori_bound (ι := ι) (M := M) hν hu
      have hu_sq : ‖u‖ ^ 2 ≤ (ν⁻¹ * ‖f‖) ^ 2 := by gcongr
      have hnonneg1 : 0 ≤ (ν_hat / 8) * ‖e‖ ^ 2 := by positivity
      have hbase : (lam / 2) * ‖ι e‖ ^ 2 ≤ (|ν_hat - ν| ^ 2 / ν_hat) * ‖u‖ ^ 2 := by linarith
      have h1 : (lam / 2) * ‖ι e‖ ^ 2 ≤ (|ν_hat - ν| ^ 2 / ν_hat) * (ν⁻¹ * ‖f‖) ^ 2 :=
        hbase.trans (mul_le_mul_of_nonneg_left hu_sq (by positivity))
      rw [hlam_eq] at h1
      have hmul : (8 * C_I ^ 2 * H_mesh ^ 2 * ν_hat⁻¹) *
          ((ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) / 2) * ‖ι e‖ ^ 2) ≤
          (8 * C_I ^ 2 * H_mesh ^ 2 * ν_hat⁻¹) *
            ((|ν_hat - ν| ^ 2 / ν_hat) * (ν⁻¹ * ‖f‖) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hlhs : (8 * C_I ^ 2 * H_mesh ^ 2 * ν_hat⁻¹) *
          ((ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) / 2) * ‖ι e‖ ^ 2) = ‖ι e‖ ^ 2 := by
        field_simp [hν_hat.ne', hCI.ne', hH_pos.ne']; ring
      have hrhs : (8 * C_I ^ 2 * H_mesh ^ 2 * ν_hat⁻¹) *
          ((|ν_hat - ν| ^ 2 / ν_hat) * (ν⁻¹ * ‖f‖) ^ 2) =
          (2 * Real.sqrt 2 * C_I * H_mesh * (|ν_hat - ν| / (ν_hat * ν)) * ‖f‖) ^ 2 := by
        calc (8 * C_I ^ 2 * H_mesh ^ 2 * ν_hat⁻¹) *
              ((|ν_hat - ν| ^ 2 / ν_hat) * (ν⁻¹ * ‖f‖) ^ 2)
            = 4 * 2 * C_I ^ 2 * H_mesh ^ 2 * (|ν_hat - ν| / (ν_hat * ν)) ^ 2 * ‖f‖ ^ 2 := by
              field_simp [hν_hat.ne', hν.ne']; ring
          _ = 4 * (Real.sqrt 2) ^ 2 * C_I ^ 2 * H_mesh ^ 2 *
                (|ν_hat - ν| / (ν_hat * ν)) ^ 2 * ‖f‖ ^ 2 := by rw [hsqrt2]
          _ = (2 * Real.sqrt 2 * C_I * H_mesh * (|ν_hat - ν| / (ν_hat * ν)) * ‖f‖) ^ 2 := by ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg (ι e)) (by positivity)).mp hl2_sq

/-- Relative `H^1` consistency error bound (`\label{cdanseconsistency}`, `main2.tex:296`)
for nonzero exact velocity `‖u‖ ≠ 0`. -/
theorem cda_nse_consistency_rel_error {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_I H_mesh M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_hat μ : ℝ} (hν : 0 < ν) (hν_hat : 0 < ν_hat)
    {f : StrongDual ℝ V} {u v : V}
    (hμ : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (hH : 46 * C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * nseReynoldsNumber M ν f ^ 2 * H_mesh ≤ 1)
    (hu_ne : ‖u‖ ≠ 0)
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v) :
    ‖u - v‖ / ‖u‖ ≤ 2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) := by
  rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu_ne))]
  exact (cda_nse_consistency_error hν hν_hat hμ hH hu hv).1

/-- Consistency error under the `ν ^ (3 / 2) * ν_hat ^ (-3 / 2)` resolution condition written in
`main2.tex:294` whenever `ν ≤ ν_hat`. -/
theorem cda_nse_consistency_error_of_three_halves {ι : V →L[ℝ] H}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {I_H : H →L[ℝ] H} {C_I H_mesh M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν ν_hat μ : ℝ} (hν : 0 < ν) (hle : ν ≤ ν_hat)
    {f : StrongDual ℝ V} {u v : V}
    (hμ : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (hH : 46 * C_I * ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ) *
      nseReynoldsNumber M ν f ^ 2 * H_mesh ≤ 1)
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv : IsCdaNavierStokesSolution ι b I_H ν_hat μ f u v) :
    ‖u - v‖ ≤ 2 * Real.sqrt 2 * (|ν_hat - ν| / ν_hat) * ‖u‖ ∧
      ‖ι (u - v)‖ ≤ 2 * Real.sqrt 2 * C_I * H_mesh * (|ν_hat - ν| / (ν_hat * ν)) * ‖f‖ := by
  have hν_hat : 0 < ν_hat := lt_of_lt_of_le hν hle
  have hCI : 0 < C_I := hI.C_I_pos
  have hH_pos : 0 < H_mesh := hI.H_pos
  have hα_nonneg : 0 ≤ nseReynoldsNumber M ν f := by
    rw [nseReynoldsNumber_def]; have : 0 ≤ M := hb.M_pos.le; positivity
  have hrpow : (ν / ν_hat) ^ (2 : ℝ) ≤ (ν / ν_hat) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hν hν_hat) ((div_le_one hν_hat).mpr hle) (by norm_num)
  have hexp2 : ν ^ 2 * ν_hat⁻¹ ^ 2 ≤ ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ) := by
    have hlhs : ν ^ 2 * ν_hat⁻¹ ^ 2 = (ν / ν_hat) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_pow, inv_pow, div_eq_mul_inv]
    have hrhs : ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ) = (ν / ν_hat) ^ (3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hν_hat.le,
        ← Real.inv_rpow hν_hat.le, ← Real.mul_rpow hν.le (inv_nonneg.mpr hν_hat.le),
        ← div_eq_mul_inv]
    rw [hlhs, hrhs]; exact hrpow
  have hH2 : 46 * C_I * ν ^ 2 * ν_hat⁻¹ ^ 2 * nseReynoldsNumber M ν f ^ 2 * H_mesh ≤ 1 := by
    have hstep : 46 * C_I * (ν ^ 2 * ν_hat⁻¹ ^ 2) * nseReynoldsNumber M ν f ^ 2 * H_mesh ≤
        46 * C_I * (ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ)) *
          nseReynoldsNumber M ν f ^ 2 * H_mesh := by gcongr
    linarith
  exact cda_nse_consistency_error hν hν_hat hμ hH2 hu hv

/-- Counterexample showing that the spurious `√2` factor in the uniqueness mesh condition
`H ≤ √2 ν_hat^2 / (√27 C_I M^2 C_v^2)` (`main2.tex:257`) allows regimes where
`cdaCoercivityConst ν_hat μ C_I H < (27 / 4) M^4 C_v^4 ν_hat⁻³`. -/
theorem cda_nse_uniqueness_threshold_unhalved_false :
    ∃ (ν_hat μ C_I H_mesh M C_v : ℝ),
      0 < ν_hat ∧ 0 < μ ∧ 0 < C_I ∧ 0 < H_mesh ∧ 0 < M ∧ 0 < C_v ∧
      ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ ∧
      H_mesh ≤ Real.sqrt 2 * ν_hat ^ 2 / (Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2) ∧
      cdaCoercivityConst ν_hat μ C_I H_mesh < (27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 := by
  refine ⟨1, 8, 1, 1 / 4, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · have hden : 0 < Real.sqrt 27 * 1 * 1 ^ 2 * 1 ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hsq : ((1 / 4 : ℝ) * (Real.sqrt 27 * 1 * 1 ^ 2 * 1 ^ 2)) ^ 2 ≤
        (Real.sqrt 2 * 1 ^ 2) ^ 2 := by
      have h27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ((1 / 4 : ℝ) * (Real.sqrt 27 * 1 * 1 ^ 2 * 1 ^ 2)) ^ 2
          = (1 / 16 : ℝ) * Real.sqrt 27 ^ 2 := by ring
        _ = 27 / 16 := by rw [h27]; norm_num
        _ ≤ 2 := by norm_num
        _ = Real.sqrt 2 ^ 2 := h2.symm
        _ = (Real.sqrt 2 * 1 ^ 2) ^ 2 := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  · rw [cdaCoercivityConst_def]
    norm_num

/-- Counterexample showing that for `ν > ν_hat`, the `ν^(3/2) * ν_hat^(-3/2)` condition written in
`main2.tex:294` can hold while the proof's quadratic absorption bound `main2.tex:325` fails. -/
theorem cda_nse_consistency_exponent_counterexample :
    ∃ (ν ν_hat C_I H_mesh α_0 : ℝ),
      0 < ν ∧ 0 < ν_hat ∧ 0 < C_I ∧ 0 < H_mesh ∧ 0 < α_0 ∧
      46 * C_I * ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ) * α_0 ^ 2 * H_mesh < 1 ∧
      1 < 432 * C_I ^ 2 * ν ^ 4 * ν_hat⁻¹ ^ 4 * α_0 ^ 4 * H_mesh ^ 2 := by
  refine ⟨16, 1, 1, 1 / 3000, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have h16 : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
    have h4 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h16]
  norm_num

end CdaConsistencyError

end Papers.arxiv_2609_02862
