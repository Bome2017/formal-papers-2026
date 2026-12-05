module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15775.HEVIJacobian

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Fréchet Linearization of the HEVI Vertical Column Residual

Proves `hasFDerivAt_verticalResidual`, establishing that the Fréchet derivative of
`verticalResidual` at any state `U` with positive potential-temperature density `U (e, 1, k) > 0`
equals `mulVecCLM (verticalJacobian Nz N c₀ Jvol n θ α g)` with linearized thermodynamic slope
`α e k = γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)` (,
equations –).

## Main declarations

- `Papers.arxiv_2610_15775.hasFDerivAt_verticalResidual`: exact column-wise Fréchet derivative of
  `verticalResidual` matching `verticalJacobian`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (, lines 758–833): `hasFDerivAt_verticalResidual`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

open NumericalAnalysis NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

private lemma gllStrongDiff_eq_half_skew_sub_sbpBdy (N : ℕ) :
    gllStrongDiff N = (1 / 2 : ℝ) • gllSkewMatrix N - (1 / 2 : ℝ) • sbpBoundaryOp (N + 1) := by
  have h := sbpStrongDiff_add_half_boundary (gllRefWeights N) (gllDiffMatrix N)
  rw [← gllStrongDiff_def, ← gllSkewMatrix_def] at h
  exact eq_sub_of_add_eq h

private lemma fin_zero_ne_last_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma gllStrongDiff_apply_eq (N : ℕ) (k m : Fin (N + 1)) :
    gllStrongDiff N k m =
      (1 / 2 : ℝ) * gllSkewMatrix N k m - (1 / 2 : ℝ) * sbpBoundaryOp (N + 1) k m := by
  have h := gllStrongDiff_eq_half_skew_sub_sbpBdy N
  have := congrFun (congrFun h k) m
  simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using this

private lemma sbpBoundaryOp_apply_last_split {N : ℕ} (hN : 1 ≤ N) (k m : Fin (N + 1)) :
    sbpBoundaryOp (N + 1) k m =
      (if k = Fin.last N ∧ m = Fin.last N then (1 : ℝ) else 0) -
        (if k = 0 ∧ m = 0 then (1 : ℝ) else 0) := by
  have h0N := fin_zero_ne_last_of_one_le hN
  by_cases hkm : k = m
  · subst hkm
    rw [sbpBoundaryOp_apply_of_two_le (by omega) k k]
    by_cases hk0 : k = 0
    · subst hk0
      simp [h0N]
    · by_cases hkN : k = Fin.last N
      · subst hkN
        simp [h0N.symm, show N ≠ 0 by omega]
      · have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hkN' : k.1 ≠ N := fun h ↦ hkN (Fin.ext (by simpa using h))
        simp [hk0, hkN, hk0', hkN']
  · rw [sbpBoundaryOp_apply_of_ne (by omega) hkm]
    split_ifs <;> simp_all

private lemma jac_coord_proj_fderiv {Nz N : ℕ}
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v : Fin 3) (k : Fin (N + 1)) :
    HasFDerivAt (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦ x (e, v, k))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
        (e, v, k)) U :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ) (e, v, k)).hasFDerivAt

private lemma jac_pressure_fderiv {p₀ R γ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R)
    {Nz N : ℕ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    (e : Fin Nz) (k : Fin (N + 1)) (hρθ : 0 < U (e, 1, k)) :
    HasFDerivAt (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦ eosPressure p₀ R γ (x (e, 1, k)))
      ((γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
          (e, 1, k)) U :=
  (hasDerivAt_eosPressure (γ := γ) hp₀ hR hρθ).comp_hasFDerivAt U
    (jac_coord_proj_fderiv U e 1 k)

private lemma matrix_diag_mul_diag {N : ℕ} (d₁ d₂ : Fin (N + 1) → ℝ) (k m : Fin (N + 1)) :
    (Matrix.diagonal d₁ * Matrix.diagonal d₂) k m =
      if k = m then d₁ k * d₂ k else 0 := by
  simp only [Matrix.diagonal_mul, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma matrix_diag_invM_mul_diag {N : ℕ} (d₁ d₂ : Fin (N + 1) → ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (k m : Fin (N + 1)) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) k m = d₁ k * M k m * d₂ m := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma matrix_diag_invM_mul_diag2 {N : ℕ} (d₁ d₂ d₃ : Fin (N + 1) → ℝ) (k m : Fin (N + 1)) :
    (Matrix.diagonal d₁ * Matrix.diagonal d₂ * Matrix.diagonal d₃) k m =
      if k = m then d₁ k * d₂ k * d₃ k else 0 := by
  rw [matrix_diag_invM_mul_diag, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private noncomputable def ifaceLinearDeriv (Nz N : ℕ) (c₀ nI θL θR αL αR : ℝ)
    (eL eR : Fin Nz) (v : Fin 3) : ((Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) →L[ℝ] ℝ :=
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
  match v with
  | 0 =>
      (nI / 2) • proj (eL, 2, Fin.last N) + (nI / 2) • proj (eR, 2, 0) +
        (nI * αL / (2 * c₀)) • proj (eL, 1, Fin.last N) -
        (nI * αR / (2 * c₀)) • proj (eR, 1, 0)
  | 1 =>
      (nI * θL / 2) • proj (eL, 2, Fin.last N) + (nI * θR / 2) • proj (eR, 2, 0) +
        (nI * twoPointAvg θL θR * αL / (2 * c₀)) • proj (eL, 1, Fin.last N) -
        (nI * twoPointAvg θL θR * αR / (2 * c₀)) • proj (eR, 1, 0)
  | 2 =>
      (nI * αL / 2) • proj (eL, 1, Fin.last N) + (nI * αR / 2) • proj (eR, 1, 0) +
        (nI * c₀ / 2) • proj (eL, 2, Fin.last N) - (nI * c₀ / 2) • proj (eR, 2, 0)

private noncomputable def colLowDeriv {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v : Fin 3) : ((Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) →L[ℝ] ℝ :=
  let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
    γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
  if _h : e.1 = 0 then
    match v with
    | 0 => 0
    | 1 => 0
    | 2 => (n e 0 * α e 0) • proj (e, 1, 0) - (n e 0 * c₀) • proj (e, 2, 0)
  else
    let e' : Fin Nz := ⟨e.1 - 1, by omega⟩
    ifaceLinearDeriv Nz N c₀ (n e' (Fin.last N)) (θ e' (Fin.last N)) (θ e 0)
      (α e' (Fin.last N)) (α e 0) e' e v

private noncomputable def colUpDeriv {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v : Fin 3) : ((Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) →L[ℝ] ℝ :=
  let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
    γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
  if h : e.1 + 1 < Nz then
    let e' : Fin Nz := ⟨e.1 + 1, h⟩
    ifaceLinearDeriv Nz N c₀ (n e (Fin.last N)) (θ e (Fin.last N)) (θ e' 0)
      (α e (Fin.last N)) (α e' 0) e e' v
  else
    match v with
    | 0 => 0
    | 1 => 0
    | 2 =>
        (n e (Fin.last N) * α e (Fin.last N)) • proj (e, 1, Fin.last N) +
          (n e (Fin.last N) * c₀) • proj (e, 2, Fin.last N)

private lemma hasFDerivAt_columnLowerNumFlux {p₀ R γ c₀ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R)
    {Nz N : ℕ} (n θ : Fin Nz → Fin (N + 1) → ℝ)
    {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ} (hρθ : ∀ e k, 0 < U (e, 1, k))
    (e : Fin Nz) (v : Fin 3) :
    HasFDerivAt
      (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        columnLowerNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ x (e', v', m')) e v)
      (colLowDeriv p₀ R γ c₀ n θ U e v) U := by
  by_cases he : e.1 = 0
  · simp_rw [columnLowerNumFlux_zero p₀ R γ c₀ n θ _ he]
    have hfun : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalWallFluxBottom p₀ R γ c₀ (n e 0) (fun v' ↦ x (e, v', 0)) v) =
        match v with
        | 0 => fun _ ↦ 0
        | 1 => fun _ ↦ 0
        | 2 => fun x ↦ n e 0 * (eosPressure p₀ R γ (x (e, 1, 0)) - c₀ * x (e, 2, 0)) := by
      funext x
      fin_cases v <;> simp [verticalWallFluxBottom_def]
    rw [hfun]
    dsimp only [colLowDeriv]
    simp only [eq_true he, ↓reduceDIte]
    fin_cases v
    · exact hasFDerivAt_const (0 : ℝ) U
    · exact hasFDerivAt_const (0 : ℝ) U
    · have hp_d := jac_pressure_fderiv (γ := γ) hp₀ hR e 0 (hρθ e 0)
      have hw_d := (jac_coord_proj_fderiv U e 2 0).const_mul c₀
      have hsub := (hp_d.sub hw_d).const_mul (n e 0)
      refine hsub.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
  · simp_rw [columnLowerNumFlux_pos p₀ R γ c₀ n θ _ he]
    let e' : Fin Nz := ⟨e.1 - 1, by omega⟩
    have hfun : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalNumFlux p₀ R γ c₀ (n e' (Fin.last N)) (θ e' (Fin.last N)) (θ e 0)
          (fun v' ↦ x (e', v', Fin.last N)) (fun v' ↦ x (e, v', 0)) v) =
        match v with
        | 0 => fun x ↦
            n e' (Fin.last N) * ((x (e', 2, Fin.last N) + x (e, 2, 0)) * (2⁻¹ : ℝ) -
              (1 / (2 * c₀)) *
                (eosPressure p₀ R γ (x (e, 1, 0)) -
                  eosPressure p₀ R γ (x (e', 1, Fin.last N))))
        | 1 => fun x ↦
            n e' (Fin.last N) *
              ((θ e' (Fin.last N) * x (e', 2, Fin.last N) + θ e 0 * x (e, 2, 0)) * (2⁻¹ : ℝ) -
                (twoPointAvg (θ e' (Fin.last N)) (θ e 0) / (2 * c₀)) *
                  (eosPressure p₀ R γ (x (e, 1, 0)) -
                    eosPressure p₀ R γ (x (e', 1, Fin.last N))))
        | 2 => fun x ↦
            n e' (Fin.last N) *
              ((eosPressure p₀ R γ (x (e', 1, Fin.last N)) +
                  eosPressure p₀ R γ (x (e, 1, 0))) * (2⁻¹ : ℝ) -
                (c₀ / 2) * (x (e, 2, 0) - x (e', 2, Fin.last N))) := by
      funext x
      fin_cases v <;> simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def, div_eq_mul_inv]
    rw [hfun]
    have hpL := jac_pressure_fderiv (γ := γ) hp₀ hR e' (Fin.last N) (hρθ e' (Fin.last N))
    have hpR := jac_pressure_fderiv (γ := γ) hp₀ hR e 0 (hρθ e 0)
    have hwL := jac_coord_proj_fderiv U e' 2 (Fin.last N)
    have hwR := jac_coord_proj_fderiv U e 2 0
    dsimp only [colLowDeriv, ifaceLinearDeriv]
    simp only [eq_false he, ↓reduceDIte]
    fin_cases v
    · have havg := (hwL.add hwR).mul_const (2⁻¹ : ℝ)
      have hjump := (hpR.sub hpL).const_mul (1 / (2 * c₀))
      have hd := (havg.sub hjump).const_mul (n e' (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
    · have havg := ((hwL.const_mul (θ e' (Fin.last N))).add
        (hwR.const_mul (θ e 0))).mul_const (2⁻¹ : ℝ)
      have hjump := (hpR.sub hpL).const_mul (twoPointAvg (θ e' (Fin.last N)) (θ e 0) / (2 * c₀))
      have hd := (havg.sub hjump).const_mul (n e' (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [twoPointAvg_def, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
    · have havg := (hpL.add hpR).mul_const (2⁻¹ : ℝ)
      have hjump := (hwR.sub hwL).const_mul (c₀ / 2)
      have hd := (havg.sub hjump).const_mul (n e' (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring

private lemma hasFDerivAt_columnUpperNumFlux {p₀ R γ c₀ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R)
    {Nz N : ℕ} (n θ : Fin Nz → Fin (N + 1) → ℝ)
    {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ} (hρθ : ∀ e k, 0 < U (e, 1, k))
    (e : Fin Nz) (v : Fin 3) :
    HasFDerivAt
      (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        columnUpperNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ x (e', v', m')) e v)
      (colUpDeriv p₀ R γ c₀ n θ U e v) U := by
  by_cases he : e.1 + 1 < Nz
  · simp_rw [columnUpperNumFlux_lt p₀ R γ c₀ n θ _ he]
    let e' : Fin Nz := ⟨e.1 + 1, he⟩
    have hfun : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalNumFlux p₀ R γ c₀ (n e (Fin.last N)) (θ e (Fin.last N)) (θ e' 0)
          (fun v' ↦ x (e, v', Fin.last N)) (fun v' ↦ x (e', v', 0)) v) =
        match v with
        | 0 => fun x ↦
            n e (Fin.last N) * ((x (e, 2, Fin.last N) + x (e', 2, 0)) * (2⁻¹ : ℝ) -
              (1 / (2 * c₀)) *
                (eosPressure p₀ R γ (x (e', 1, 0)) -
                  eosPressure p₀ R γ (x (e, 1, Fin.last N))))
        | 1 => fun x ↦
            n e (Fin.last N) *
              ((θ e (Fin.last N) * x (e, 2, Fin.last N) + θ e' 0 * x (e', 2, 0)) * (2⁻¹ : ℝ) -
                (twoPointAvg (θ e (Fin.last N)) (θ e' 0) / (2 * c₀)) *
                  (eosPressure p₀ R γ (x (e', 1, 0)) -
                    eosPressure p₀ R γ (x (e, 1, Fin.last N))))
        | 2 => fun x ↦
            n e (Fin.last N) *
              ((eosPressure p₀ R γ (x (e, 1, Fin.last N)) +
                  eosPressure p₀ R γ (x (e', 1, 0))) * (2⁻¹ : ℝ) -
                (c₀ / 2) * (x (e', 2, 0) - x (e, 2, Fin.last N))) := by
      funext x
      fin_cases v <;> simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def, div_eq_mul_inv]
    rw [hfun]
    have hpL := jac_pressure_fderiv (γ := γ) hp₀ hR e (Fin.last N) (hρθ e (Fin.last N))
    have hpR := jac_pressure_fderiv (γ := γ) hp₀ hR e' 0 (hρθ e' 0)
    have hwL := jac_coord_proj_fderiv U e 2 (Fin.last N)
    have hwR := jac_coord_proj_fderiv U e' 2 0
    dsimp only [colUpDeriv, ifaceLinearDeriv]
    simp only [eq_true he, ↓reduceDIte]
    fin_cases v
    · have havg := (hwL.add hwR).mul_const (2⁻¹ : ℝ)
      have hjump := (hpR.sub hpL).const_mul (1 / (2 * c₀))
      have hd := (havg.sub hjump).const_mul (n e (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
    · have havg := ((hwL.const_mul (θ e (Fin.last N))).add
        (hwR.const_mul (θ e' 0))).mul_const (2⁻¹ : ℝ)
      have hjump := (hpR.sub hpL).const_mul (twoPointAvg (θ e (Fin.last N)) (θ e' 0) / (2 * c₀))
      have hd := (havg.sub hjump).const_mul (n e (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [twoPointAvg_def, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
    · have havg := (hpL.add hpR).mul_const (2⁻¹ : ℝ)
      have hjump := (hwR.sub hwL).const_mul (c₀ / 2)
      have hd := (havg.sub hjump).const_mul (n e (Fin.last N))
      refine hd.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring
  · simp_rw [columnUpperNumFlux_top p₀ R γ c₀ n θ _ he]
    have hfun : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalWallFluxTop p₀ R γ c₀ (n e (Fin.last N)) (fun v' ↦ x (e, v', Fin.last N)) v) =
        match v with
        | 0 => fun _ ↦ 0
        | 1 => fun _ ↦ 0
        | 2 => fun x ↦
            n e (Fin.last N) *
              (eosPressure p₀ R γ (x (e, 1, Fin.last N)) + c₀ * x (e, 2, Fin.last N)) := by
      funext x
      fin_cases v <;> simp [verticalWallFluxTop_def]
    rw [hfun]
    dsimp only [colUpDeriv]
    simp only [eq_false he, ↓reduceDIte]
    fin_cases v
    · exact hasFDerivAt_const (0 : ℝ) U
    · exact hasFDerivAt_const (0 : ℝ) U
    · have hp_d := jac_pressure_fderiv (γ := γ) hp₀ hR e (Fin.last N) (hρθ e (Fin.last N))
      have hw_d := (jac_coord_proj_fderiv U e 2 (Fin.last N)).const_mul c₀
      have hadd := (hp_d.add hw_d).const_mul (n e (Fin.last N))
      refine hadd.congr_fderiv ?_
      ext y
      simp only [FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      ring

private lemma ifaceLinearDeriv_single_left {Nz N : ℕ} (c₀ nI θL θR αL αR : ℝ)
    {eL eR : Fin Nz} (hne : eL ≠ eR) (v v' : Fin 3) (m : Fin (N + 1)) :
    ifaceLinearDeriv Nz N c₀ nI θL θR αL αR eL eR v (Pi.single (eL, v', m) 1) =
      if m = Fin.last N then
        match v, v' with
        | 0, 1 => nI * αL / (2 * c₀)
        | 0, 2 => nI / 2
        | 1, 1 => nI * twoPointAvg θL θR * αL / (2 * c₀)
        | 1, 2 => nI * θL / 2
        | 2, 1 => nI * αL / 2
        | 2, 2 => nI * c₀ / 2
        | _, _ => 0
      else 0 := by
  dsimp only [ifaceLinearDeriv]
  by_cases hm : m = Fin.last N
  · subst hm
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne]
  · simp only [eq_false hm, ↓reduceIte]
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne, eq_false (Ne.symm hm)]

private lemma ifaceLinearDeriv_single_right {Nz N : ℕ} (c₀ nI θL θR αL αR : ℝ)
    {eL eR : Fin Nz} (hne : eL ≠ eR) (v v' : Fin 3) (m : Fin (N + 1)) :
    ifaceLinearDeriv Nz N c₀ nI θL θR αL αR eL eR v (Pi.single (eR, v', m) 1) =
      if m = 0 then
        match v, v' with
        | 0, 1 => -(nI * αR / (2 * c₀))
        | 0, 2 => nI / 2
        | 1, 1 => -(nI * twoPointAvg θL θR * αR / (2 * c₀))
        | 1, 2 => nI * θR / 2
        | 2, 1 => nI * αR / 2
        | 2, 2 => -(nI * c₀ / 2)
        | _, _ => 0
      else 0 := by
  dsimp only [ifaceLinearDeriv]
  by_cases hm : m = 0
  · subst hm
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne]
  · simp only [eq_false hm, ↓reduceIte]
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne, eq_false (Ne.symm hm)]

private lemma colLowDeriv_single_self_varZero {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    (e : Fin Nz) (v : Fin 3) (m : Fin (N + 1)) :
    colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, 0, m) 1) = 0 := by
  dsimp only [colLowDeriv, ifaceLinearDeriv]
  split_ifs with he0
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [Prod.ext_iff]
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff]

private lemma colUpDeriv_single_self_varZero {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    (e : Fin Nz) (v : Fin 3) (m : Fin (N + 1)) :
    colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, 0, m) 1) = 0 := by
  dsimp only [colUpDeriv, ifaceLinearDeriv]
  split_ifs with heN
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff]
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [Prod.ext_iff]

private lemma colLowDeriv_single_self_zero {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e : Fin Nz} (he0 : e.1 = 0) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
      γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
    colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, v', m) 1) =
      if m = 0 then
        match v, v' with
        | 2, 1 => n e 0 * α e 0
        | 2, 2 => -(n e 0 * c₀)
        | _, _ => 0
      else 0 := by
  dsimp only [colLowDeriv]
  simp only [eq_true he0, ↓reduceDIte]
  by_cases hm : m = 0
  · subst hm
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff]
  · simp only [eq_false hm, ↓reduceIte]
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false (Ne.symm hm)]

private lemma colLowDeriv_single_self_pos {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e : Fin Nz} (he0 : e.1 ≠ 0) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
      γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
    let e' : Fin Nz := ⟨e.1 - 1, by omega⟩
    let nI := n e' (Fin.last N)
    let θAvg := twoPointAvg (θ e' (Fin.last N)) (θ e 0)
    colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, v', m) 1) =
      if m = 0 then
        match v, v' with
        | 0, 1 => -(nI * α e 0 / (2 * c₀))
        | 0, 2 => nI / 2
        | 1, 1 => -(nI * θAvg * α e 0 / (2 * c₀))
        | 1, 2 => nI * θ e 0 / 2
        | 2, 1 => nI * α e 0 / 2
        | 2, 2 => -(nI * c₀ / 2)
        | _, _ => 0
      else 0 := by
  have hne : (⟨e.1 - 1, by omega⟩ : Fin Nz) ≠ e := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  dsimp only [colLowDeriv]
  simp only [eq_false he0, ↓reduceDIte]
  exact ifaceLinearDeriv_single_right _ _ _ _ _ _ hne v v' m

private lemma colLowDeriv_single_sub {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e e' : Fin Nz} (he : e.1 = e'.1 + 1) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e'' k' ↦
      γ * eosPressure p₀ R γ (U (e'', 1, k')) / U (e'', 1, k')
    let nI := n e' (Fin.last N)
    let θAvg := twoPointAvg (θ e' (Fin.last N)) (θ e 0)
    colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) =
      if m = Fin.last N then
        match v, v' with
        | 0, 1 => nI * α e' (Fin.last N) / (2 * c₀)
        | 0, 2 => nI / 2
        | 1, 1 => nI * θAvg * α e' (Fin.last N) / (2 * c₀)
        | 1, 2 => nI * θ e' (Fin.last N) / 2
        | 2, 1 => nI * α e' (Fin.last N) / 2
        | 2, 2 => nI * c₀ / 2
        | _, _ => 0
      else 0 := by
  have he0 : e.1 ≠ 0 := by omega
  have hne : e' ≠ e := fun h ↦ by subst h; omega
  have he'eq : (⟨e.1 - 1, by omega⟩ : Fin Nz) = e' := Fin.ext (by simp; omega)
  dsimp only [colLowDeriv]
  simp only [eq_false he0, ↓reduceDIte, he'eq]
  exact ifaceLinearDeriv_single_left _ _ _ _ _ _ hne v v' m

private lemma colLowDeriv_single_other {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e e' : Fin Nz} (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1) (v v' : Fin 3) (m : Fin (N + 1)) :
    colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) = 0 := by
  dsimp only [colLowDeriv, ifaceLinearDeriv]
  split_ifs with he0
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [Prod.ext_iff, eq_false hne]
  · have he'ne : (⟨e.1 - 1, by omega⟩ : Fin Nz) ≠ e' := fun h ↦
      hsub (by have := congrArg Fin.val h; simp at this; omega)
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne, eq_false he'ne]

private lemma colUpDeriv_single_self_lt {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e : Fin Nz} (heN : e.1 + 1 < Nz) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
      γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
    let e' : Fin Nz := ⟨e.1 + 1, heN⟩
    let nI := n e (Fin.last N)
    let θAvg := twoPointAvg (θ e (Fin.last N)) (θ e' 0)
    colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, v', m) 1) =
      if m = Fin.last N then
        match v, v' with
        | 0, 1 => nI * α e (Fin.last N) / (2 * c₀)
        | 0, 2 => nI / 2
        | 1, 1 => nI * θAvg * α e (Fin.last N) / (2 * c₀)
        | 1, 2 => nI * θ e (Fin.last N) / 2
        | 2, 1 => nI * α e (Fin.last N) / 2
        | 2, 2 => nI * c₀ / 2
        | _, _ => 0
      else 0 := by
  have hne : e ≠ (⟨e.1 + 1, heN⟩ : Fin Nz) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  dsimp only [colUpDeriv]
  simp only [eq_true heN, ↓reduceDIte]
  exact ifaceLinearDeriv_single_left _ _ _ _ _ _ hne v v' m

private lemma colUpDeriv_single_self_top {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e : Fin Nz} (heN : ¬ e.1 + 1 < Nz) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e' k' ↦
      γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')
    colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e, v', m) 1) =
      if m = Fin.last N then
        match v, v' with
        | 2, 1 => n e (Fin.last N) * α e (Fin.last N)
        | 2, 2 => n e (Fin.last N) * c₀
        | _, _ => 0
      else 0 := by
  dsimp only [colUpDeriv]
  simp only [eq_false heN, ↓reduceDIte]
  by_cases hm : m = Fin.last N
  · subst hm
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff]
  · simp only [eq_false hm, ↓reduceIte]
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false (Ne.symm hm)]

private lemma colUpDeriv_single_sup {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e e' : Fin Nz} (he : e.1 + 1 = e'.1) (v v' : Fin 3) (m : Fin (N + 1)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e'' k' ↦
      γ * eosPressure p₀ R γ (U (e'', 1, k')) / U (e'', 1, k')
    let nI := n e (Fin.last N)
    let θAvg := twoPointAvg (θ e (Fin.last N)) (θ e' 0)
    colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) =
      if m = 0 then
        match v, v' with
        | 0, 1 => -(nI * α e' 0 / (2 * c₀))
        | 0, 2 => nI / 2
        | 1, 1 => -(nI * θAvg * α e' 0 / (2 * c₀))
        | 1, 2 => nI * θ e' 0 / 2
        | 2, 1 => nI * α e' 0 / 2
        | 2, 2 => -(nI * c₀ / 2)
        | _, _ => 0
      else 0 := by
  have heN : e.1 + 1 < Nz := by omega
  have hne : e ≠ e' := fun h ↦ by subst h; omega
  have he'eq : (⟨e.1 + 1, heN⟩ : Fin Nz) = e' := Fin.ext he
  dsimp only [colUpDeriv]
  simp only [eq_true heN, ↓reduceDIte, he'eq]
  exact ifaceLinearDeriv_single_right _ _ _ _ _ _ hne v v' m

private lemma colUpDeriv_single_other {p₀ R γ c₀ : ℝ}
    {Nz N : ℕ} {n θ : Fin Nz → Fin (N + 1) → ℝ} {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ}
    {e e' : Fin Nz} (hne : e ≠ e') (hsup : e.1 + 1 ≠ e'.1) (v v' : Fin 3) (m : Fin (N + 1)) :
    colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) = 0 := by
  dsimp only [colUpDeriv, ifaceLinearDeriv]
  split_ifs with heN
  · have he'ne : (⟨e.1 + 1, heN⟩ : Fin Nz) ≠ e' := fun h ↦
      hsup (by have := congrArg Fin.val h; simp at this; omega)
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [Prod.ext_iff, eq_false hne, eq_false he'ne]
  · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [Prod.ext_iff, eq_false hne]

private lemma subVarMat_apply (c₀ θL θAvg αL : ℝ) (v v' : Fin 3) :
    !![0, αL / c₀, 1; 0, θAvg * αL / c₀, θL; 0, αL, c₀] v v' =
      match v, v' with
      | 0, 1 => αL / c₀
      | 0, 2 => 1
      | 1, 1 => θAvg * αL / c₀
      | 1, 2 => θL
      | 2, 1 => αL
      | 2, 2 => c₀
      | _, _ => 0 := by
  rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;> rfl

private lemma supVarMat_apply (c₀ θR θAvg αR : ℝ) (v v' : Fin 3) :
    !![0, -(αR / c₀), 1; 0, -(θAvg * αR / c₀), θR; 0, αR, -c₀] v v' =
      match v, v' with
      | 0, 1 => -(αR / c₀)
      | 0, 2 => 1
      | 1, 1 => -(θAvg * αR / c₀)
      | 1, 2 => θR
      | 2, 1 => αR
      | 2, 2 => -c₀
      | _, _ => 0 := by
  rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;> rfl

private lemma verticalJacRow_offDiag {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    {e e' : Fin Nz} (hee' : e ≠ e') (v v' : Fin 3) (k m : Fin (N + 1)) :
    -(Jvol e k * gllRefWeights N k)⁻¹ *
        ((if k = Fin.last N then
            colUpDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) else 0) -
          (if k = 0 then
            colLowDeriv p₀ R γ c₀ n θ U e v (Pi.single (e', v', m) 1) else 0)) =
      verticalJacobian Nz N c₀ Jvol n θ
        (fun e'' k' ↦ γ * eosPressure p₀ R γ (U (e'', 1, k')) / U (e'', 1, k')) g
        (e, v, k) (e', v', m) := by
  by_cases he_sub : e.1 = e'.1 + 1
  · have hsup : e.1 + 1 ≠ e'.1 := by omega
    rw [verticalJacobian_subBlock _ _ _ _ _ _ _ _ he_sub, jacBlockSub_apply]
    simp only [colUpDeriv_single_other hee' hsup, colLowDeriv_single_sub he_sub,
      subVarMat_apply]
    by_cases hk : k = 0 ∧ m = Fin.last N
    · rcases hk with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self, ite_self, zero_sub, mul_neg, neg_mul, neg_neg]
      rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
        · first | (norm_num; done) | (norm_num; ring)
    · simp only [eq_false hk, ↓reduceIte]
      by_cases hk0 : k = 0
      · have hm : m ≠ Fin.last N := fun hm' ↦ hk ⟨hk0, hm'⟩
        simp only [eq_true hk0, eq_false hm, ↓reduceIte, ite_self, sub_self, mul_zero]
      · simp only [eq_false hk0, ↓reduceIte, ite_self, sub_self, mul_zero]
  · by_cases he_sup : e.1 + 1 = e'.1
    · rw [verticalJacobian_supBlock _ _ _ _ _ _ _ _ he_sup, jacBlockSup_apply]
      simp only [colLowDeriv_single_other hee' he_sub, colUpDeriv_single_sup he_sup,
        supVarMat_apply]
      by_cases hk : k = Fin.last N ∧ m = 0
      · rcases hk with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, ite_self, sub_zero]
        rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
          · first | (norm_num; done) | (norm_num; ring)
      · simp only [eq_false hk, ↓reduceIte]
        by_cases hkN : k = Fin.last N
        · have hm : m ≠ 0 := fun hm' ↦ hk ⟨hkN, hm'⟩
          simp only [eq_true hkN, eq_false hm, ↓reduceIte, ite_self, sub_self, mul_zero]
        · simp only [eq_false hkN, ↓reduceIte, ite_self, sub_self, mul_zero]
    · rw [verticalJacobian_offDiag_eq_zero _ _ _ _ _ _ _ _ hee' he_sub he_sup]
      simp only [colLowDeriv_single_other hee' he_sub, colUpDeriv_single_other hee' he_sup,
        ite_self, sub_self, mul_zero]

private lemma fluxRow_skewSubWall {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (a : Fin (N + 1) → ℝ)
    (bUp bLow : ℝ) (k m : Fin (N + 1))
    (hbUp : bUp = if k = Fin.last N ∧ m = Fin.last N ∧ e.1 + 1 < Nz then a (Fin.last N) / 2 else 0)
    (hbLow : bLow = if k = 0 ∧ m = 0 ∧ e.1 ≠ 0 then a 0 / 2 else 0) :
    -(Jvol e k * gllRefWeights N k)⁻¹ * (gllStrongDiff N k m * a m + (bUp - bLow)) =
      -(1 / 2 : ℝ) *
        ((Matrix.diagonal (fun k' ↦ (Jvol e k' * gllRefWeights N k')⁻¹) *
            (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal a) k m) := by
  subst hbUp hbLow
  have h0N := fin_zero_ne_last_of_one_le hN
  rw [matrix_diag_invM_mul_diag, Matrix.sub_apply, wallBoundaryOp_apply,
    gllStrongDiff_apply_eq N k m, sbpBoundaryOp_apply_last_split hN]
  by_cases hk0 : k = 0 <;> by_cases hkN : k = Fin.last N
  · exact absurd (hk0.symm.trans hkN) h0N
  · subst hk0
    by_cases hm0 : m = 0
    · subst hm0
      by_cases he0 : e.1 = 0
      · simp only [↓reduceIte, eq_false h0N, false_and, he0, ne_self_iff_false, and_false,
          and_true, add_zero]
        ring
      · simp only [↓reduceIte, eq_false h0N, false_and, eq_false he0, ne_eq, not_false_eq_true,
          and_self, add_zero, and_false, sub_zero]
        ring
    · simp only [↓reduceIte, eq_false hm0, eq_false (Ne.symm hm0), eq_false h0N, false_and,
        and_false, sub_zero]
      ring
  · subst hkN
    by_cases hmN : m = Fin.last N
    · subst hmN
      by_cases heN : e.1 + 1 < Nz
      · simp only [↓reduceIte, eq_false h0N.symm, false_and, heN, and_self, not_true_eq_false,
          and_false, add_zero, sub_zero]
        ring
      · simp only [↓reduceIte, eq_false h0N.symm, false_and, eq_false heN, and_false,
          not_false_eq_true, and_self, zero_add, sub_zero]
        ring
    · simp only [↓reduceIte, eq_false hmN, eq_false (Ne.symm hmN), eq_false h0N.symm, false_and,
        and_false, sub_zero]
      ring
  · by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte, eq_false hk0, eq_false hkN, false_and, sub_self, add_zero, sub_zero]
      ring
    · simp only [↓reduceIte, eq_false hkm, eq_false hk0, eq_false hkN, false_and, sub_self,
        add_zero, sub_zero]
      ring

private lemma verticalJacRow_diag_zero {Nz N : ℕ} (hN : 1 ≤ N) (p₀ R γ c₀ : ℝ) (hc₀ : c₀ ≠ 0)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hn_low : ∀ e : Fin Nz, (he : e.1 ≠ 0) → n ⟨e.1 - 1, by omega⟩ (Fin.last N) = n e 0)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v' : Fin 3) (k m : Fin (N + 1)) :
    -(Jvol e k * gllRefWeights N k)⁻¹ *
        ((if 2 = v' then gllStrongDiff N k m * n e m else 0) +
          ((if k = Fin.last N then
              colUpDeriv p₀ R γ c₀ n θ U e 0 (Pi.single (e, v', m) 1) else 0) -
            (if k = 0 then
              colLowDeriv p₀ R γ c₀ n θ U e 0 (Pi.single (e, v', m) 1) else 0))) =
      jacBlockDiagSub Nz N c₀ Jvol n θ
        (fun e' k' ↦ γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')) g e 0 v' k m := by
  have h0N := fin_zero_ne_last_of_one_le hN
  rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
  · rw [jacBlockDiagSub_00, colLowDeriv_single_self_varZero, colUpDeriv_single_self_varZero]
    simp only [Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, ite_self, zero_add, sub_self, mul_zero]
  · rw [jacBlockDiagSub_01, Matrix.smul_apply, smul_eq_mul, matrix_diag_invM_mul_diag2,
      bdyNDiag_def]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add]
    by_cases hk0 : k = 0 <;> by_cases hkN : k = Fin.last N
    · exact absurd (hk0.symm.trans hkN) h0N
    · subst hk0
      simp only [↓reduceIte, eq_false h0N, false_and]
      by_cases he0 : e.1 = 0
      · simp only [colLowDeriv_single_self_zero he0, eq_false (Classical.not_not.mpr he0),
          ↓reduceIte, and_false, add_zero, sub_zero, mul_zero, zero_mul, ite_self]
      · simp only [colLowDeriv_single_self_pos he0, he0, ne_eq, not_false_eq_true, and_true,
          ↓reduceIte, add_zero]
        by_cases hmk : m = 0
        · subst hmk; simp only [↓reduceIte, hn_low e he0]
          first | (field_simp [hc₀]; done) | (field_simp [hc₀]; ring)
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
    · subst hkN
      simp only [↓reduceIte, eq_false h0N.symm, false_and]
      by_cases heN : e.1 + 1 < Nz
      · simp only [colUpDeriv_single_self_lt heN, heN, and_true, ↓reduceIte, zero_add, sub_zero]
        by_cases hmk : m = Fin.last N
        · subst hmk; simp only [↓reduceIte]; field_simp [hc₀]
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
      · simp only [colUpDeriv_single_self_top heN, eq_false heN, and_false, ↓reduceIte,
          sub_zero, add_zero, mul_zero, zero_mul, ite_self]
    · simp only [eq_false hk0, eq_false hkN, false_and, ↓reduceIte, sub_self, mul_zero,
        zero_mul, add_zero, ite_self]
  · rw [jacBlockDiagSub_02, Matrix.smul_apply, smul_eq_mul]
    simp only [↓reduceIte]
    refine fluxRow_skewSubWall hN Jvol e (n e) _ _ k m ?_ ?_
    · by_cases hkN : k = Fin.last N
      · by_cases heN : e.1 + 1 < Nz
        · simp [hkN, colUpDeriv_single_self_lt heN, heN]
        · simp [hkN, colUpDeriv_single_self_top heN, heN]
      · simp [hkN]
    · by_cases hk0 : k = 0
      · by_cases he0 : e.1 = 0
        · simp [hk0, colLowDeriv_single_self_zero he0, he0]
        · simp [hk0, colLowDeriv_single_self_pos he0, he0, hn_low e he0]
      · simp [hk0]

private lemma verticalJacRow_diag_one {Nz N : ℕ} (hN : 1 ≤ N) (p₀ R γ c₀ : ℝ) (hc₀ : c₀ ≠ 0)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hn_low : ∀ e : Fin Nz, (he : e.1 ≠ 0) → n ⟨e.1 - 1, by omega⟩ (Fin.last N) = n e 0)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v' : Fin 3) (k m : Fin (N + 1)) :
    -(Jvol e k * gllRefWeights N k)⁻¹ *
        ((if 2 = v' then gllStrongDiff N k m * (n e m * θ e m) else 0) +
          ((if k = Fin.last N then
              colUpDeriv p₀ R γ c₀ n θ U e 1 (Pi.single (e, v', m) 1) else 0) -
            (if k = 0 then
              colLowDeriv p₀ R γ c₀ n θ U e 1 (Pi.single (e, v', m) 1) else 0))) =
      jacBlockDiagSub Nz N c₀ Jvol n θ
        (fun e' k' ↦ γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')) g e 1 v' k m := by
  have h0N := fin_zero_ne_last_of_one_le hN
  rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
  · rw [jacBlockDiagSub_10, colLowDeriv_single_self_varZero, colUpDeriv_single_self_varZero]
    simp only [Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, ite_self, zero_add, sub_self, mul_zero]
  · rw [jacBlockDiagSub_11, Matrix.smul_apply, smul_eq_mul, matrix_diag_invM_mul_diag2,
      bdyNThetaDiag_def]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add]
    by_cases hk0 : k = 0 <;> by_cases hkN : k = Fin.last N
    · exact absurd (hk0.symm.trans hkN) h0N
    · subst hk0
      simp only [↓reduceIte, eq_false h0N, false_and]
      by_cases he0 : e.1 = 0
      · simp only [colLowDeriv_single_self_zero he0, eq_false (Classical.not_not.mpr he0),
          ↓reduceDIte, and_false, add_zero, sub_zero, mul_zero, zero_mul, ite_self]
      · simp only [colLowDeriv_single_self_pos he0, he0, ne_eq, not_false_eq_true, and_true]
        by_cases hmk : m = 0
        · subst hmk; simp only [↓reduceIte, ↓reduceDIte, hn_low e he0]
          first | (field_simp [hc₀]; done) | (field_simp [hc₀]; ring)
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
    · subst hkN
      simp only [↓reduceIte, eq_false h0N.symm, false_and]
      by_cases heN : e.1 + 1 < Nz
      · simp only [colUpDeriv_single_self_lt heN, heN, and_true, sub_zero]
        by_cases hmk : m = Fin.last N
        · subst hmk; simp only [↓reduceIte, ↓reduceDIte]
          first | (field_simp [hc₀]; done) | (field_simp [hc₀]; ring)
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
      · simp only [colUpDeriv_single_self_top heN, eq_false heN, and_false, ↓reduceDIte,
          sub_zero, add_zero, mul_zero, zero_mul, ite_self]
    · simp only [eq_false hk0, eq_false hkN, false_and, ↓reduceIte, ↓reduceDIte, sub_self,
        add_zero, mul_zero, zero_mul, ite_self]
  · rw [jacBlockDiagSub_12, Matrix.smul_apply, smul_eq_mul]
    simp only [↓reduceIte]
    refine fluxRow_skewSubWall hN Jvol e (fun m' ↦ n e m' * θ e m') _ _ k m ?_ ?_
    · by_cases hkN : k = Fin.last N
      · by_cases heN : e.1 + 1 < Nz
        · simp [hkN, colUpDeriv_single_self_lt heN, heN]
        · simp [hkN, colUpDeriv_single_self_top heN, heN]
      · simp [hkN]
    · by_cases hk0 : k = 0
      · by_cases he0 : e.1 = 0
        · simp [hk0, colLowDeriv_single_self_zero he0, he0]
        · simp [hk0, colLowDeriv_single_self_pos he0, he0, hn_low e he0]
      · simp [hk0]

private lemma verticalJacRow_diag_two {Nz N : ℕ} (hN : 1 ≤ N) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hn_low : ∀ e : Fin Nz, (he : e.1 ≠ 0) → n ⟨e.1 - 1, by omega⟩ (Fin.last N) = n e 0)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v' : Fin 3) (k m : Fin (N + 1)) :
    -(Jvol e k * gllRefWeights N k)⁻¹ *
        ((if 1 = v' then
            gllStrongDiff N k m *
              (n e m * (γ * eosPressure p₀ R γ (U (e, 1, m)) / U (e, 1, m))) else 0) +
          ((if k = Fin.last N then
              colUpDeriv p₀ R γ c₀ n θ U e 2 (Pi.single (e, v', m) 1) else 0) -
            (if k = 0 then
              colLowDeriv p₀ R γ c₀ n θ U e 2 (Pi.single (e, v', m) 1) else 0))) -
        (if 0 = v' ∧ k = m then g e k else 0) =
      jacBlockDiagSub Nz N c₀ Jvol n θ
        (fun e' k' ↦ γ * eosPressure p₀ R γ (U (e', 1, k')) / U (e', 1, k')) g e 2 v' k m := by
  have h0N := fin_zero_ne_last_of_one_le hN
  rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
  · rw [jacBlockDiagSub_20, colLowDeriv_single_self_varZero, colUpDeriv_single_self_varZero,
      Matrix.neg_apply, Matrix.diagonal_apply]
    simp only [Fin.reduceEq, ↓reduceIte, true_and, ite_self, zero_add, sub_self, mul_zero,
      zero_sub]
  · rw [jacBlockDiagSub_21, Matrix.smul_apply, smul_eq_mul, matrix_diag_invM_mul_diag,
      Matrix.add_apply, wallBoundaryOp_apply, gllStrongDiff_apply_eq N k m,
      sbpBoundaryOp_apply_last_split hN]
    simp only [↓reduceIte, Fin.reduceEq, false_and, sub_zero]
    by_cases hk0 : k = 0 <;> by_cases hkN : k = Fin.last N
    · exact absurd (hk0.symm.trans hkN) h0N
    · subst hk0
      by_cases he0 : e.1 = 0
      · simp only [colLowDeriv_single_self_zero he0, eq_false h0N, ↓reduceIte, false_and,
          he0, true_and, and_true, add_zero]
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte]; ring
        · simp only [eq_false hm0, ↓reduceIte, eq_false (Ne.symm hm0)]; ring
      · simp only [colLowDeriv_single_self_pos he0, eq_false h0N, ↓reduceIte, false_and,
          true_and, add_zero]
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte, eq_false he0, hn_low e he0]; ring
        · simp only [eq_false hm0, ↓reduceIte, eq_false (Ne.symm hm0)]; ring
    · subst hkN
      by_cases heN : e.1 + 1 < Nz
      · simp only [colUpDeriv_single_self_lt heN, eq_false h0N.symm, ↓reduceIte, false_and,
          true_and, sub_zero]
        by_cases hmN : m = Fin.last N
        · subst hmN; simp only [↓reduceIte, eq_true heN, not_true_eq_false, add_zero]; ring
        · simp only [eq_false hmN, ↓reduceIte, eq_false (Ne.symm hmN)]; ring
      · simp only [colUpDeriv_single_self_top heN, eq_false h0N.symm, ↓reduceIte, false_and,
          true_and, heN, not_false_eq_true, and_true, zero_add, sub_zero]
        by_cases hmN : m = Fin.last N
        · subst hmN; simp only [↓reduceIte]; ring
        · simp only [eq_false hmN, ↓reduceIte, eq_false (Ne.symm hmN)]; ring
    · simp only [eq_false hk0, eq_false hkN, ↓reduceIte, false_and, sub_self, add_zero]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]; ring
      · simp only [eq_false hkm, ↓reduceIte]; ring
  · rw [jacBlockDiagSub_22, Matrix.smul_apply, smul_eq_mul, matrix_diag_mul_diag, bdyNMomDiag_def]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, false_and, sub_zero]
    by_cases hk0 : k = 0 <;> by_cases hkN : k = Fin.last N
    · exact absurd (hk0.symm.trans hkN) h0N
    · subst hk0
      simp only [↓reduceIte, eq_false h0N, add_zero]
      by_cases he0 : e.1 = 0
      · simp only [colLowDeriv_single_self_zero he0, he0, ↓reduceIte]
        by_cases hmk : m = 0
        · subst hmk; simp only [↓reduceIte]; ring
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
      · simp only [colLowDeriv_single_self_pos he0, eq_false he0, ↓reduceIte]
        by_cases hmk : m = 0
        · subst hmk; simp only [↓reduceIte, hn_low e he0]; ring
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
    · subst hkN
      simp only [↓reduceIte, eq_false h0N.symm, zero_add]
      by_cases heN : e.1 + 1 < Nz
      · simp only [colUpDeriv_single_self_lt heN, eq_true heN, ↓reduceIte]
        by_cases hmk : m = Fin.last N
        · subst hmk; simp only [↓reduceIte]; ring
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
      · simp only [colUpDeriv_single_self_top heN, eq_false heN, ↓reduceIte]
        by_cases hmk : m = Fin.last N
        · subst hmk; simp only [↓reduceIte]; ring
        · simp only [eq_false hmk, ↓reduceIte, eq_false (Ne.symm hmk)]; ring
    · simp only [eq_false hk0, eq_false hkN, ↓reduceIte, sub_self, mul_zero]
      split_ifs <;> ring

/-- **Exact linearization of `verticalResidual`**: when `1 ≤ N`, `0 < p₀`, `0 < R`, `c₀ ≠ 0`,
interface metric values `n` are single-valued, and `0 < U (e, 1, k)` (`ρθ > 0`), the Fréchet
derivative of `verticalResidual` at `U` equals
`mulVecCLM (verticalJacobian Nz N c₀ Jvol n θ α g)` with
`α e k = γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)`. -/
theorem hasFDerivAt_verticalResidual {Nz N : ℕ} (hN : 1 ≤ N) {p₀ R γ c₀ : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hc₀ : c₀ ≠ 0)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ} (hρθ : ∀ e k, 0 < U (e, 1, k)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e k ↦
      γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)
    HasFDerivAt (verticalResidual Nz N p₀ R γ c₀ Jvol n θ g)
      (mulVecCLM (verticalJacobian Nz N c₀ Jvol n θ α g)) U := by
  intro α
  have hn_low : ∀ e : Fin Nz, (he : e.1 ≠ 0) →
      n ⟨e.1 - 1, by omega⟩ (Fin.last N) = n e 0 := fun e he ↦ by
    have hlt : (⟨e.1 - 1, by omega⟩ : Fin Nz).1 + 1 < Nz := by simp; omega
    have h := hn_iface ⟨e.1 - 1, by omega⟩ hlt
    have heq : (⟨(⟨e.1 - 1, by omega⟩ : Fin Nz).1 + 1, hlt⟩ : Fin Nz) = e :=
      Fin.ext (by simp; omega)
    rw [heq] at h
    exact h
  refine hasFDerivAt_pi'' fun idx ↦ ?_
  rcases idx with ⟨e, v, k⟩
  have hfLow := hasFDerivAt_columnLowerNumFlux (γ := γ) (c₀ := c₀) hp₀ hR n θ hρθ e v
  have hfUp := hasFDerivAt_columnUpperNumFlux (γ := γ) (c₀ := c₀) hp₀ hR n θ hρθ e v
  have hbdy :
      HasFDerivAt
        (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
          (if k = Fin.last N then
              columnUpperNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ x (e', v', m')) e v else 0) -
            (if k = 0 then
              columnLowerNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ x (e', v', m')) e v else 0))
        ((if k = Fin.last N then colUpDeriv p₀ R γ c₀ n θ U e v else 0) -
          (if k = 0 then colLowDeriv p₀ R γ c₀ n θ U e v else 0)) U := by
    refine HasFDerivAt.sub ?_ ?_
    · split_ifs
      · exact hfUp
      · exact hasFDerivAt_const (0 : ℝ) U
    · split_ifs
      · exact hfLow
      · exact hasFDerivAt_const (0 : ℝ) U
  set invM : ℝ := (Jvol e k * gllRefWeights N k)⁻¹
  have hmatch_row : ∀ (f' : ((Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) →L[ℝ] ℝ),
      (∀ (e' : Fin Nz) (v' : Fin 3) (m : Fin (N + 1)),
        f' (Pi.single (e', v', m) 1) =
          verticalJacobian Nz N c₀ Jvol n θ α g (e, v, k) (e', v', m)) →
      f' = (ContinuousLinearMap.proj (R := ℝ) (e, v, k)).comp
        (mulVecCLM (verticalJacobian Nz N c₀ Jvol n θ α g)) := fun f' hbasis ↦ by
    ext y
    have hy : y = ∑ idx' : Fin Nz × Fin 3 × Fin (N + 1), y idx' • Pi.single idx' 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc f' y
        = f' (∑ idx' : Fin Nz × Fin 3 × Fin (N + 1), y idx' • Pi.single idx' 1) := by
            conv_lhs => rw [hy]
      _ = ∑ idx' : Fin Nz × Fin 3 × Fin (N + 1), y idx' * f' (Pi.single idx' 1) := by
            simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ idx' : Fin Nz × Fin 3 × Fin (N + 1),
            verticalJacobian Nz N c₀ Jvol n θ α g (e, v, k) idx' * y idx' := by
            refine Finset.sum_congr rfl fun ⟨e', v', m⟩ _ ↦ ?_
            rw [hbasis e' v' m, mul_comm]
      _ = ((ContinuousLinearMap.proj (R := ℝ) (e, v, k)).comp
            (mulVecCLM (verticalJacobian Nz N c₀ Jvol n θ α g))) y := by
            simp [mulVecCLM_apply, Matrix.mulVec, dotProduct]
  clear hfLow hfUp
  have hite : ∀ (P : Prop) [Decidable P]
      (f : ((Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) →L[ℝ] ℝ) x,
      (if P then f else 0) x = if P then f x else 0 := fun _ _ _ _ ↦ by
    split_ifs <;> rfl
  rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  · have hfn : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalResidual Nz N p₀ R γ c₀ Jvol n θ g x (e, 0, k)) =
        fun x ↦ -invM *
          (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * x (e, 2, m)) +
            ((if k = Fin.last N then
                columnUpperNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 0 else 0) -
              (if k = 0 then
                columnLowerNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 0 else 0))) :=
      funext fun x ↦ verticalResidual_zero Nz N p₀ R γ c₀ Jvol n θ g x e k
    rw [hfn]
    have hvol : HasFDerivAt
        (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
          ∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * x (e, 2, m)))
        (∑ m : Fin (N + 1), (gllStrongDiff N k m * n e m) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
            (e, 2, m)) U := by
      refine HasFDerivAt.fun_sum fun m _ ↦ ?_
      have hd := ((jac_coord_proj_fderiv U e 2 m).const_mul (n e m)).const_mul (gllStrongDiff N k m)
      refine hd.congr_fderiv ?_
      ext y; simp [mul_assoc]
    have hres := ((hvol.add hbdy).const_mul (-invM))
    refine hres.congr_fderiv (hmatch_row _ fun e' v' m ↦ ?_)
    clear hbdy hvol hres hfn
    simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_sum,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero,
      hite]
    rw [Finset.sum_eq_single m
      (fun x _ hxm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hxm)
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [and_true]
    by_cases hee' : e = e'
    · subst hee'
      rw [verticalJacobian_diag, jacBlockDiag_apply]
      simp only [true_and]
      dsimp only [invM, α]
      exact verticalJacRow_diag_zero hN p₀ R γ c₀ hc₀ Jvol n θ g hn_low U e v' k m
    · simp only [eq_false hee', false_and, ↓reduceIte, zero_add]
      dsimp only [invM, α]
      exact verticalJacRow_offDiag p₀ R γ c₀ Jvol n θ g U hee' 0 v' k m
  · have hfn : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalResidual Nz N p₀ R γ c₀ Jvol n θ g x (e, 1, k)) =
        fun x ↦ -invM *
          (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * θ e m * x (e, 2, m)) +
            ((if k = Fin.last N then
                columnUpperNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 1 else 0) -
              (if k = 0 then
                columnLowerNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 1 else 0))) :=
      funext fun x ↦ verticalResidual_one Nz N p₀ R γ c₀ Jvol n θ g x e k
    rw [hfn]
    have hvol : HasFDerivAt
        (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
          ∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * θ e m * x (e, 2, m)))
        (∑ m : Fin (N + 1), (gllStrongDiff N k m * (n e m * θ e m)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
            (e, 2, m)) U := by
      refine HasFDerivAt.fun_sum fun m _ ↦ ?_
      have hd := ((jac_coord_proj_fderiv U e 2 m).const_mul (n e m * θ e m)).const_mul
        (gllStrongDiff N k m)
      refine hd.congr_fderiv ?_
      ext y; simp [mul_assoc]
    have hres := ((hvol.add hbdy).const_mul (-invM))
    refine hres.congr_fderiv (hmatch_row _ fun e' v' m ↦ ?_)
    clear hbdy hvol hres hfn
    simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_sum,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero,
      hite]
    rw [Finset.sum_eq_single m
      (fun x _ hxm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hxm)
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [and_true]
    by_cases hee' : e = e'
    · subst hee'
      rw [verticalJacobian_diag, jacBlockDiag_apply]
      simp only [true_and]
      dsimp only [invM, α]
      exact verticalJacRow_diag_one hN p₀ R γ c₀ hc₀ Jvol n θ g hn_low U e v' k m
    · simp only [eq_false hee', false_and, ↓reduceIte, zero_add]
      dsimp only [invM, α]
      exact verticalJacRow_offDiag p₀ R γ c₀ Jvol n θ g U hee' 1 v' k m
  · have hfn : (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
        verticalResidual Nz N p₀ R γ c₀ Jvol n θ g x (e, 2, k)) =
        fun x ↦ -invM *
          (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * eosPressure p₀ R γ (x (e, 1, m))) +
            ((if k = Fin.last N then
                columnUpperNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 2 else 0) -
              (if k = 0 then
                columnLowerNumFlux p₀ R γ c₀ n θ
                  (fun e' v' m' ↦ x (e', v', m')) e 2 else 0))) - g e k * x (e, 0, k) :=
      funext fun x ↦ verticalResidual_two Nz N p₀ R γ c₀ Jvol n θ g x e k
    rw [hfn]
    have hvol : HasFDerivAt
        (fun x : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ ↦
          ∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * eosPressure p₀ R γ (x (e, 1, m))))
        (∑ m : Fin (N + 1), (gllStrongDiff N k m * (n e m * α e m)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nz × Fin 3 × Fin (N + 1) ↦ ℝ)
            (e, 1, m)) U := by
      refine HasFDerivAt.fun_sum fun m _ ↦ ?_
      have hd := ((jac_pressure_fderiv (γ := γ) hp₀ hR e m (hρθ e m)).const_mul
        (n e m)).const_mul (gllStrongDiff N k m)
      refine hd.congr_fderiv ?_
      ext y; simp [α, mul_assoc]
    have hgrav := (jac_coord_proj_fderiv U e 0 k).const_mul (g e k)
    have hres := ((hvol.add hbdy).const_mul (-invM)).sub hgrav
    refine hres.congr_fderiv (hmatch_row _ fun e' v' m ↦ ?_)
    clear hbdy hvol hgrav hres hfn
    simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_sum,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero,
      hite]
    rw [Finset.sum_eq_single m
      (fun x _ hxm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hxm)
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [and_true]
    by_cases hee' : e = e'
    · subst hee'
      rw [verticalJacobian_diag, jacBlockDiag_apply]
      simp only [true_and]
      dsimp only [invM, α]
      exact verticalJacRow_diag_two hN p₀ R γ c₀ Jvol n θ g hn_low U e v' k m
    · simp only [eq_false hee', false_and, ↓reduceIte, zero_add, sub_zero]
      dsimp only [invM, α]
      exact verticalJacRow_offDiag p₀ R γ c₀ Jvol n θ g U hee' 2 v' k m

end Papers.arxiv_2610_15775
