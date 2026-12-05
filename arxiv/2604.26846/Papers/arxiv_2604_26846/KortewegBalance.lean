module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_26846.KortewegSetup
public import Papers.arxiv_2604_26846.LiuLemma

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korteweg Fluids: Extended Entropy Decomposition and Liu Equations

Formalizes Section 4.3 (`\eqref{prosirena entropijska nejednakost Kortevegovi fluidi}`–
`\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`) of
*Constitutive Modelling of Korteweg Fluids Using Liu's Method* (`arXiv:2604.26846v1`), proving
the full expansion of the extended entropy balance into process directions, extracting the Liu
equations via `liu_unconstrained_iff`, and reducing to the basic residual inequality.

## Main declarations

- `Papers.arxiv_2604_26846.kortewegExtendedEntropyLHS_eq_processForm`: identity
  `\eqref{rezidualna nejednakost Kortevegovi fluidi}` expanding the extended entropy balance.
- `Papers.arxiv_2604_26846.korteweg_liu_conditions_iff`: extraction of
  `\eqref{Trho Kortevegovi fluidi}`–`\eqref{X_jD_kl Kortevegovi fluidi}` from unconstrained
  process directions.
- `Papers.arxiv_2604_26846.korteweg_basic_residual_eq`: reduction to
  `\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`.

## Source correspondence

Corresponds to Section 4.3 of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`):
- `\eqref{prosirena entropijska nejednakost Kortevegovi fluidi}`–
  `\eqref{rezidualna nejednakost Kortevegovi fluidi}`:
  `kortewegExtendedEntropyLHS_eq_processForm`.
- `\eqref{ProcessDirectionVector-Korteweg}`–
  `\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}`:
  `korteweg_liu_conditions_iff`, `korteweg_basic_residual_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2604_26846

private theorem dt_vec3_norm_sq_k {v : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hv : ∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ v τ x i) t) :
    dt (fun τ y ↦ ‖v τ y‖ ^ 2) t x = 2 * ∑ i : Fin 3, v t x i * dt (fun τ y ↦ v τ y i) t x := by
  have heq : (fun τ ↦ ‖v τ x‖ ^ 2) = fun τ ↦ ∑ i : Fin 3, v τ x i ^ 2 := by
    ext τ; exact vec3_norm_sq_eq_sum (v τ x)
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun τ ↦ v τ x i ^ 2) t :=
    fun i _ ↦ (hv i).pow 2
  rw [dt_def, heq, deriv_fun_sum hd]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow := ((hv i).hasDerivAt.fun_pow 2).deriv
  simp only [Nat.cast_ofNat, dt_def] at hpow ⊢
  rw [hpow]
  ring

private theorem dx_vec3_norm_sq_k (j : Fin 3) {v : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hv : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v t y i) x) :
    dx j (fun τ y ↦ ‖v τ y‖ ^ 2) t x =
      2 * ∑ i : Fin 3, v t x i * dx j (fun τ y ↦ v τ y i) t x := by
  have heq : (fun y ↦ ‖v t y‖ ^ 2) = fun y ↦ ∑ i : Fin 3, v t y i ^ 2 := by
    ext y; exact vec3_norm_sq_eq_sum (v t y)
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun y ↦ v t y i ^ 2) x :=
    fun i _ ↦ (hv i).pow 2
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin 3, v t y i ^ 2)
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ v t y i ^ 2) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hd i hi).hasFDerivAt
  rw [dx_def, heq, hsum.fderiv, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : HasFDerivAt (fun y ↦ v t y i * v t y i)
      (v t x i • fderiv ℝ (fun y ↦ v t y i) x + v t x i • fderiv ℝ (fun y ↦ v t y i) x) x :=
    (hv i).hasFDerivAt.fun_mul (hv i).hasFDerivAt
  have hsq : (fun y ↦ v t y i ^ 2) = fun y ↦ v t y i * v t y i := by ext y; ring
  rw [hsq, hmul.fderiv, add_apply, smul_apply, smul_eq_mul, dx_def]
  ring

/-- Helper expanding the density-gradient balance contraction with `L.lamGradRho`. -/
private theorem gradMassBalance_contract_eq (F : ThermoFluidFields) (L : KortewegMultipliers)
    {t : ℝ} {x : Vec3} (hsmooth : KortewegFieldsSmoothAt F t x) :
    ∑ i : Fin 3, L.lamGradRho i * gradMassBalanceLHS F.rho F.v t x i =
      (∑ k : Fin 3, L.lamGradRho k * dt (dx k F.rho) t x) +
        (∑ j : Fin 3, ∑ k : Fin 3,
          L.lamGradRho k * F.v t x j * dx j (dx k F.rho) t x) +
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          L.lamGradRho j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          strainRate F.v t x i j *
            ((∑ k : Fin 3, L.lamGradRho k * dx k F.rho t x) * kronecker i j +
              L.lamGradRho j * dx i F.rho t x)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          vorticity F.v t x i j * (L.lamGradRho j * dx i F.rho t x)) := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, hv2, _⟩
  have hv_x : ContDiffAt ℝ 2 (F.v t) x := contDiffAt_spatial_of_joint hv2
  have hv_coord : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.v p.1 p.2 j) (t, x) := by
    intro j
    simpa only [Function.comp_def, vecCoordCLM_apply] using
      (vecCoordCLM j).contDiff.comp_contDiffAt (t, x) hv2
  have hgr_x : ∀ i : Fin 3, DifferentiableAt ℝ (dx i F.rho t) x :=
    fun i ↦ differentiableAt_space_of_contDiffAt ((contDiffAt_dx i hrho3).of_le (by norm_num))
  have hrho_x : DifferentiableAt ℝ (F.rho t) x :=
    differentiableAt_space_of_contDiffAt (hrho3.of_le (by norm_num))
  have hv_comp : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ F.v t y j) x :=
    fun j ↦ differentiableAt_space_of_contDiffAt (f := fun τ y ↦ F.v τ y j)
      ((hv_coord j).of_le (m := 1) (by norm_num))
  have hS_x : ∀ j i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ strainRate F.v t y j i) x :=
    fun j i ↦ differentiableAt_space_of_contDiffAt (f := fun τ y ↦ strainRate F.v τ y j i)
      (strainRate_contDiffAt hv2 j i)
  have hW_x : ∀ j i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ vorticity F.v t y j i) x := by
    intro j i
    have hd_ij := differentiableAt_space_of_contDiffAt
      (contDiffAt_dx (f := fun τ y ↦ F.v τ y j) (m := 1) i (hv_coord j))
    have hd_ji := differentiableAt_space_of_contDiffAt
      (contDiffAt_dx (f := fun τ y ↦ F.v τ y i) (m := 1) j (hv_coord i))
    have heq : (fun y ↦ vorticity F.v t y j i) =
        fun y ↦ (1 / 2 : ℝ) * (dx i (fun τ z ↦ F.v τ z j) t y -
          dx j (fun τ z ↦ F.v τ z i) t y) := by
      ext y; exact vorticity_apply F.v t y j i
    rw [heq]
    exact (differentiableAt_const _).mul (hd_ij.sub hd_ji)
  have hexp : ∀ i : Fin 3, gradMassBalanceLHS F.rho F.v t x i =
      dt (dx i F.rho) t x +
        ∑ j : Fin 3, (dx j (dx i F.rho) t x * F.v t x j +
          dx i F.rho t x * dx j (fun τ y ↦ F.v τ y j) t x) +
        ∑ j : Fin 3, dx j F.rho t x * (strainRate F.v t x j i + vorticity F.v t x j i) +
        F.rho t x * ∑ k : Fin 3, ∑ l : Fin 3,
          dx i (fun τ y ↦ strainRate F.v τ y k l) t x * kronecker k l := by
    intro i
    rw [gradMassBalanceLHS_def]
    have hdx_term : ∀ j : Fin 3,
        dx j (fun τ y ↦ dx i F.rho τ y * F.v τ y j +
            F.rho τ y * (strainRate F.v τ y j i + vorticity F.v τ y j i)) t x =
          (dx j (dx i F.rho) t x * F.v t x j +
            dx i F.rho t x * dx j (fun τ y ↦ F.v τ y j) t x) +
          dx j F.rho t x * (strainRate F.v t x j i + vorticity F.v t x j i) +
          F.rho t x * (dx j (fun τ y ↦ strainRate F.v τ y j i) t x +
            dx j (fun τ y ↦ vorticity F.v τ y j i) t x) := by
      intro j
      have h1 := dx_add j
        (f := fun τ y ↦ dx i F.rho τ y * F.v τ y j)
        (g := fun τ y ↦ F.rho τ y * (strainRate F.v τ y j i + vorticity F.v τ y j i))
        ((hgr_x i).mul (hv_comp j)) (hrho_x.mul ((hS_x j i).add (hW_x j i)))
      have h2 := dx_mul j (f := dx i F.rho) (g := fun τ y ↦ F.v τ y j) (hgr_x i) (hv_comp j)
      have h3 := dx_mul j (f := F.rho)
        (g := fun τ y ↦ strainRate F.v τ y j i + vorticity F.v τ y j i)
        hrho_x ((hS_x j i).add (hW_x j i))
      have h4 := dx_add j
        (f := fun τ y ↦ strainRate F.v τ y j i)
        (g := fun τ y ↦ vorticity F.v τ y j i)
        (hS_x j i) (hW_x j i)
      rw [h1, h2, h3, h4]
      ring
    simp_rw [hdx_term, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    have hdiv := (div_strainRate_add_vorticity F.v hv_x i).1.trans
      (div_strainRate_add_vorticity F.v hv_x i).2
    rw [hdiv]
    ring
  simp_rw [hexp, Finset.mul_sum, Finset.sum_add_distrib]
  have hdv_S : ∀ j : Fin 3, dx j (fun τ y ↦ F.v τ y j) t x = strainRate F.v t x j j := by
    intro j
    have := congrFun (congrFun (velGrad_eq_strainRate_add_vorticity F.v t x) j) j
    have hW0 : vorticity F.v t x j j = 0 := by simp [vorticity_apply]
    simpa only [velGrad_apply, Pi.add_apply, hW0, add_zero] using this
  have hS_sym : ∀ i j : Fin 3, strainRate F.v t x j i = strainRate F.v t x i j :=
    fun i j ↦ strainRate_isSymmetric F.v t x j i
  simp only [hdv_S]
  simp only [Fin.sum_univ_three, kronecker_def, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]
  norm_num
  ring

private theorem k_time_part_eq (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (dtRho dtTheta : ℝ) (dtGradRho dtGradTheta dtV : Fin 3 → ℝ)
    (dtHessRho dtStrain : Mat3) :
    dtRho * C.sTotalFn st +
      st.rho * (C.totalRho st * dtRho + (∑ k, C.totalGradRho k st * dtGradRho k) +
        (∑ k, ∑ l, C.totalHessRho k l st * dtHessRho k l) + C.totalTheta st * dtTheta +
        (∑ k, C.totalGradTheta k st * dtGradTheta k) +
        (∑ k, ∑ l, C.totalStrain k l st * dtStrain k l)) -
      L.lamRho * dtRho -
      (∑ i, L.lamV i * (dtRho * v i + st.rho * dtV i)) -
      L.lamE * ((1 / 2 : ℝ) * dtRho * ‖v‖ ^ 2 +
        (1 / 2 : ℝ) * st.rho * (2 * ∑ i, v i * dtV i) +
        (dtRho * C.eFn st + st.rho * (ksDRho C.eFn st * dtRho +
          (∑ k, ksDGradRho k C.eFn st * dtGradRho k) +
          (∑ k, ∑ l, ksDHessRho k l C.eFn st * dtHessRho k l) +
          ksDTheta C.eFn st * dtTheta +
          (∑ k, ksDGradTheta k C.eFn st * dtGradTheta k) +
          (∑ k, ∑ l, ksDStrain k l C.eFn st * dtStrain k l)))) -
      (∑ k, L.lamGradRho k * dtGradRho k) =
      dtRho * kCoeffDtRho st v C L +
        (∑ k, dtGradRho k * kCoeffDtGradRho st C L k) +
        (∑ k, ∑ l, dtHessRho k l * kCoeffDtHessRho st C L k l) +
        (∑ i, dtV i * kCoeffDtV st v L i) +
        dtTheta * kCoeffDtTheta st C L +
        (∑ k, dtGradTheta k * kCoeffDtGradTheta st C L k) +
        (∑ k, ∑ l, dtStrain k l * kCoeffDtStrain st C L k l) := by
  simp only [kCoeffDtRho_def, kCoeffDtGradRho_def, kCoeffDtHessRho_def, kCoeffDtV_def,
    kCoeffDtTheta_def, kCoeffDtGradTheta_def, kCoeffDtStrain_def, Fin.sum_univ_three]
  ring

private theorem k_sum1_pull_left (c : ℝ) (a x : Fin 3 → ℝ) :
    c * ∑ k : Fin 3, a k * x k = ∑ k : Fin 3, x k * (c * a k) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem k_sum1_pull_lr (c1 c2 : ℝ) (a x : Fin 3 → ℝ) :
    c1 * (∑ k : Fin 3, a k * x k) * c2 = ∑ k : Fin 3, x k * (c1 * a k * c2) := by
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem k_sum1_pull_llr (c1 c2 c3 : ℝ) (a x : Fin 3 → ℝ) :
    c1 * (c2 * (∑ k : Fin 3, a k * x k) * c3) = ∑ k : Fin 3, x k * (c1 * c2 * a k * c3) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem k_sum2_pull_left (c : ℝ) (a x : Mat3) :
    c * ∑ k : Fin 3, ∑ l : Fin 3, a k l * x k l =
      ∑ k : Fin 3, ∑ l : Fin 3, x k l * (c * a k l) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem k_sum2_pull_lr (c1 c2 : ℝ) (a x : Mat3) :
    c1 * (∑ k : Fin 3, ∑ l : Fin 3, a k l * x k l) * c2 =
      ∑ k : Fin 3, ∑ l : Fin 3, x k l * (c1 * a k l * c2) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem k_sum2_pull_llr (c1 c2 c3 : ℝ) (a x : Mat3) :
    c1 * (c2 * (∑ k : Fin 3, ∑ l : Fin 3, a k l * x k l) * c3) =
      ∑ k : Fin 3, ∑ l : Fin 3, x k l * (c1 * c2 * a k l * c3) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem k_lamV_t_split (w x1 x4 : Fin 3 → ℝ) (x2 x5 : Mat3) (d0 d3 : ℝ)
    (a0 a3 : Fin 3 → ℝ) (a1 a4 : Fin 3 → Fin 3 → ℝ) (a2 a5 : Fin 3 → Mat3) :
    (∑ i : Fin 3, w i * (a0 i * d0 + (∑ k, a1 i k * x1 k) +
        (∑ k, ∑ l, a2 i k l * x2 k l) + a3 i * d3 + (∑ k, a4 i k * x4 k) +
        (∑ k, ∑ l, a5 i k l * x5 k l))) =
      d0 * (∑ i, w i * a0 i) + (∑ k, x1 k * ∑ i, w i * a1 i k) +
        (∑ k, ∑ l, x2 k l * ∑ i, w i * a2 i k l) + d3 * (∑ i, w i * a3 i) +
        (∑ k, x4 k * ∑ i, w i * a4 i k) +
        (∑ k, ∑ l, x5 k l * ∑ i, w i * a5 i k l) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h0 : ∑ i : Fin 3, w i * (a0 i * d0) = d0 * ∑ i, w i * a0 i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∀ (a : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ),
      ∑ i : Fin 3, w i * ∑ k : Fin 3, a i k * x k = ∑ k, x k * ∑ i, w i * a i k := by
    intro a x
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∀ (a : Fin 3 → Mat3) (x : Mat3),
      ∑ i : Fin 3, w i * ∑ k : Fin 3, ∑ l : Fin 3, a i k l * x k l =
        ∑ k, ∑ l, x k l * ∑ i, w i * a i k l := by
    intro a x
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i : Fin 3, w i * (a3 i * d3) = d3 * ∑ i, w i * a3 i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h0, h1 a1 x1, h2 a2 x2, h3, h1 a4 x4, h2 a5 x5]

private theorem k_vel_t_split (c : ℝ) (v x1 x4 : Fin 3 → ℝ) (x2 x5 : Mat3) (d0 d3 : ℝ)
    (a0 a3 : Fin 3 → ℝ) (a1 a4 : Fin 3 → Fin 3 → ℝ) (a2 a5 : Fin 3 → Mat3) :
    c * (∑ i : Fin 3, (a0 i * d0 + (∑ k, a1 i k * x1 k) +
        (∑ k, ∑ l, a2 i k l * x2 k l) + a3 i * d3 + (∑ k, a4 i k * x4 k) +
        (∑ k, ∑ l, a5 i k l * x5 k l)) * v i) =
      d0 * (∑ i, c * a0 i * v i) + (∑ k, x1 k * ∑ i, c * a1 i k * v i) +
        (∑ k, ∑ l, x2 k l * ∑ i, c * a2 i k l * v i) + d3 * (∑ i, c * a3 i * v i) +
        (∑ k, x4 k * ∑ i, c * a4 i k * v i) +
        (∑ k, ∑ l, x5 k l * ∑ i, c * a5 i k l * v i) := by
  have hrew :
      c * (∑ i : Fin 3, (a0 i * d0 + (∑ k, a1 i k * x1 k) +
          (∑ k, ∑ l, a2 i k l * x2 k l) + a3 i * d3 + (∑ k, a4 i k * x4 k) +
          (∑ k, ∑ l, a5 i k l * x5 k l)) * v i) =
        ∑ i : Fin 3, (c * v i) * (a0 i * d0 + (∑ k, a1 i k * x1 k) +
          (∑ k, ∑ l, a2 i k l * x2 k l) + a3 i * d3 + (∑ k, a4 i k * x4 k) +
          (∑ k, ∑ l, a5 i k l * x5 k l)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, k_lamV_t_split (fun i ↦ c * v i)]
  simp only [Fin.sum_univ_three]
  ring

private theorem k_spatial_j_eq (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (j : Fin 3) (dxRho dxTheta : ℝ)
    (hessRhoCol dxGradThetaRow : Fin 3 → ℝ) (dxHessRhoSlice dxStrainSlice : Mat3) :
    (dxRho * C.sTotalFn st + st.rho *
        (C.totalRho st * dxRho + (∑ k, C.totalGradRho k st * hessRhoCol k) +
          (∑ k, ∑ l, C.totalHessRho k l st * dxHessRhoSlice k l) +
          C.totalTheta st * dxTheta + (∑ k, C.totalGradTheta k st * dxGradThetaRow k) +
          (∑ k, ∑ l, C.totalStrain k l st * dxStrainSlice k l))) * v j +
      (ksDRho (fun s ↦ C.phiFn s j) st * dxRho +
        (∑ k, ksDGradRho k (fun s ↦ C.phiFn s j) st * hessRhoCol k) +
        (∑ k, ∑ l, ksDHessRho k l (fun s ↦ C.phiFn s j) st * dxHessRhoSlice k l) +
        ksDTheta (fun s ↦ C.phiFn s j) st * dxTheta +
        (∑ k, ksDGradTheta k (fun s ↦ C.phiFn s j) st * dxGradThetaRow k) +
        (∑ k, ∑ l, ksDStrain k l (fun s ↦ C.phiFn s j) st * dxStrainSlice k l)) -
      L.lamRho * (dxRho * v j) -
      (∑ i, L.lamV i * (dxRho * v i * v j -
        (ksDRho (fun s ↦ C.tFn s i j) st * dxRho +
          (∑ k, ksDGradRho k (fun s ↦ C.tFn s i j) st * hessRhoCol k) +
          (∑ k, ∑ l, ksDHessRho k l (fun s ↦ C.tFn s i j) st * dxHessRhoSlice k l) +
          ksDTheta (fun s ↦ C.tFn s i j) st * dxTheta +
          (∑ k, ksDGradTheta k (fun s ↦ C.tFn s i j) st * dxGradThetaRow k) +
          (∑ k, ∑ l, ksDStrain k l (fun s ↦ C.tFn s i j) st * dxStrainSlice k l)))) -
      L.lamE * (((1 / 2 : ℝ) * dxRho * ‖v‖ ^ 2 +
          (dxRho * C.eFn st + st.rho *
            (ksDRho C.eFn st * dxRho + (∑ k, ksDGradRho k C.eFn st * hessRhoCol k) +
              (∑ k, ∑ l, ksDHessRho k l C.eFn st * dxHessRhoSlice k l) +
              ksDTheta C.eFn st * dxTheta + (∑ k, ksDGradTheta k C.eFn st * dxGradThetaRow k) +
              (∑ k, ∑ l, ksDStrain k l C.eFn st * dxStrainSlice k l)))) * v j -
        (∑ i, (ksDRho (fun s ↦ C.tFn s i j) st * dxRho +
          (∑ k, ksDGradRho k (fun s ↦ C.tFn s i j) st * hessRhoCol k) +
          (∑ k, ∑ l, ksDHessRho k l (fun s ↦ C.tFn s i j) st * dxHessRhoSlice k l) +
          ksDTheta (fun s ↦ C.tFn s i j) st * dxTheta +
          (∑ k, ksDGradTheta k (fun s ↦ C.tFn s i j) st * dxGradThetaRow k) +
          (∑ k, ∑ l, ksDStrain k l (fun s ↦ C.tFn s i j) st * dxStrainSlice k l)) * v i) +
        (ksDRho (fun s ↦ C.qFn s j) st * dxRho +
          (∑ k, ksDGradRho k (fun s ↦ C.qFn s j) st * hessRhoCol k) +
          (∑ k, ∑ l, ksDHessRho k l (fun s ↦ C.qFn s j) st * dxHessRhoSlice k l) +
          ksDTheta (fun s ↦ C.qFn s j) st * dxTheta +
          (∑ k, ksDGradTheta k (fun s ↦ C.qFn s j) st * dxGradThetaRow k) +
          (∑ k, ∑ l, ksDStrain k l (fun s ↦ C.qFn s j) st * dxStrainSlice k l))) -
      (∑ k, L.lamGradRho k * v j * hessRhoCol k) -
      (∑ k, ∑ l, L.lamGradRho j * st.rho * kronecker k l * dxStrainSlice k l) =
      dxRho * kCoeffDxRho st v C L j +
        (∑ k, hessRhoCol k * kCoeffDxGradRho st v C L j k) +
        (∑ k, ∑ l, dxHessRhoSlice k l * kCoeffDxHessRho st v C L j k l) +
        dxTheta * kCoeffDxTheta st v C L j +
        (∑ k, dxGradThetaRow k * kCoeffDxGradTheta st v C L j k) +
        (∑ k, ∑ l, dxStrainSlice k l * kCoeffDxStrain st v C L j k l) := by
  simp only [kCoeffDxRho_def, kCoeffDxGradRho_def, kCoeffDxHessRho_def, kCoeffDxTheta_def,
    kCoeffDxGradTheta_def, kCoeffDxStrain_def, Fin.sum_univ_three]
  ring

private theorem k_strain_vorticity_part_eq (st : KortewegState) (v : Vec3)
    (C : KortewegConstitutive) (L : KortewegMultipliers) (D W : Mat3)
    (hD : IsSymmetricMat D) (hW : IsSkewMat W) :
    (∑ j, st.rho * C.sTotalFn st * (D j j + W j j)) -
      L.lamRho * (∑ j, st.rho * (D j j + W j j)) -
      (∑ i, L.lamV i * ∑ j, (st.rho * (D i j + W i j) * v j + st.rho * v i * (D j j + W j j))) -
      L.lamE * (∑ j, ((1 / 2 : ℝ) * st.rho * (2 * ∑ i, v i * (D i j + W i j)) * v j +
        ((1 / 2 : ℝ) * st.rho * ‖v‖ ^ 2 + st.rho * C.eFn st) * (D j j + W j j) -
        ∑ i, C.tFn st i j * (D i j + W i j))) -
      (∑ i, ∑ j, D i j * ((∑ k, L.lamGradRho k * st.gradRho k) * kronecker i j +
        L.lamGradRho j * st.gradRho i)) -
      (∑ i, ∑ j, W i j * (L.lamGradRho j * st.gradRho i)) =
      (∑ i, ∑ j, D i j * kCoeffStrain st v C L i j) +
        (∑ i, ∑ j, W i j * kCoeffVorticity st v C L i j) := by
  simp only [kCoeffStrain_def, kCoeffVorticity_def, Fin.sum_univ_three, kronecker_def,
    hD 1 0, hD 2 0, hD 2 1,
    show W 0 0 = 0 from by linarith [hW 0 0],
    show W 1 1 = 0 from by linarith [hW 1 1],
    show W 2 2 = 0 from by linarith [hW 2 2],
    hW 1 0, hW 2 0, hW 2 1]
  norm_num
  ring

/-- Identity `\eqref{rezidualna nejednakost Kortevegovi fluidi}`: at any smooth spacetime point
where `C` is state-space differentiable, `kortewegExtendedEntropyLHS` equals
`kExtendedProcessForm` evaluated on the field derivatives. -/
theorem kortewegExtendedEntropyLHS_eq_processForm (F : ThermoFluidFields)
    (C : KortewegConstitutive) (L : KortewegMultipliers) {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hcdiff : KortewegConstitDiffAt C (kState F t x)) :
    kortewegExtendedEntropyLHS F C L t x =
      kExtendedProcessForm (kState F t x) (F.v t x) C L
        (dt F.rho t x) (fun k ↦ dt (dx k F.rho) t x)
        (fun k l ↦ dt (fun τ y ↦ spatialHess F.rho τ y k l) t x)
        (fun i ↦ dt (fun τ y ↦ F.v τ y i) t x)
        (dt F.theta t x) (fun k ↦ dt (dx k F.theta) t x)
        (fun k l ↦ dt (fun τ y ↦ strainRate F.v τ y k l) t x)
        (fun j k l ↦ dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x)
        (fun j k ↦ dx j (dx k F.theta) t x)
        (fun j k l ↦ dx j (fun τ y ↦ strainRate F.v τ y k l) t x)
        (vorticity F.v t x) := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, hv2, hth2⟩
  rcases (kortewegConstitDiffAt_iff C (kState F t x)).mp hcdiff with
    ⟨he_diff, hs_diff, ht_diff, hq_diff, hphi_diff⟩
  have ht_rho : DifferentiableAt ℝ (fun τ ↦ F.rho τ x) t :=
    differentiableAt_time_of_contDiffAt (hrho3.of_le (by norm_num))
  have hx_rho : DifferentiableAt ℝ (F.rho t) x :=
    differentiableAt_space_of_contDiffAt (hrho3.of_le (by norm_num))
  have hv_coord : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ F.v p.1 p.2 i) (t, x) := by
    intro i
    simpa only [Function.comp_def, vecCoordCLM_apply] using
      (vecCoordCLM i).contDiff.comp_contDiffAt (t, x) hv2
  have ht_v : ∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ F.v τ x i) t :=
    fun i ↦ differentiableAt_time_of_contDiffAt (f := fun τ y ↦ F.v τ y i)
      ((hv_coord i).of_le (m := 1) (by norm_num))
  have hx_v : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F.v t y i) x :=
    fun i ↦ differentiableAt_space_of_contDiffAt (f := fun τ y ↦ F.v τ y i)
      ((hv_coord i).of_le (m := 1) (by norm_num))
  have hk_t := hasDerivAt_kState_time hsmooth
  have hk_t_diff : DifferentiableAt ℝ (fun τ ↦ kState F τ x) t := hk_t.differentiableAt
  have hk_x_diff : DifferentiableAt ℝ (kState F t) x := (hasFDerivAt_kState_space 0 hsmooth).1
  have he_t : DifferentiableAt ℝ (fun τ ↦ kEField F C τ x) t := by
    simpa only [Function.comp_def, kEField_def] using he_diff.comp t hk_t_diff
  have he_x : DifferentiableAt ℝ (kEField F C t) x := by
    change DifferentiableAt ℝ (fun y ↦ kEField F C t y) x
    simpa only [Function.comp_def, kEField_def] using he_diff.comp x hk_x_diff
  have hs_t : DifferentiableAt ℝ (fun τ ↦ kSField F C τ x) t := by
    simpa only [Function.comp_def, kSField_def] using
      (k_sTotalFn_diffAt he_diff hs_diff).comp t hk_t_diff
  have hs_x : DifferentiableAt ℝ (kSField F C t) x := by
    change DifferentiableAt ℝ (fun y ↦ kSField F C t y) x
    simpa only [Function.comp_def, kSField_def] using
      (k_sTotalFn_diffAt he_diff hs_diff).comp x hk_x_diff
  have hT_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ kTField F C t y i j) x := by
    intro i j
    have heq : (fun y ↦ kTField F C t y i j) = fun y ↦ C.tFn (kState F t y) i j := by
      ext y; exact congrFun (congrFun (kTField_def F C t y) i) j
    rw [heq]
    simpa only [Function.comp_def] using (ht_diff i j).comp x hk_x_diff
  have hQ_x : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ kQField F C t y j) x := by
    intro j
    have heq : (fun y ↦ kQField F C t y j) = fun y ↦ C.qFn (kState F t y) j := by
      ext y; exact congrArg (fun v : Vec3 ↦ v j) (kQField_def F C t y)
    rw [heq]
    simpa only [Function.comp_def] using (hq_diff j).comp x hk_x_diff
  have hPhi_x : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ kPhiField F C t y j) x := by
    intro j
    have heq : (fun y ↦ kPhiField F C t y j) = fun y ↦ C.phiFn (kState F t y) j := by
      ext y; exact congrArg (fun v : Vec3 ↦ v j) (kPhiField_def F C t y)
    rw [heq]
    simpa only [Function.comp_def] using (hphi_diff j).comp x hk_x_diff
  have hnorm_t : DifferentiableAt ℝ (fun τ ↦ ‖F.v τ x‖ ^ 2) t := by
    have : (fun τ ↦ ‖F.v τ x‖ ^ 2) = fun τ ↦ ∑ i : Fin 3, F.v τ x i ^ 2 := by
      ext τ; exact vec3_norm_sq_eq_sum (F.v τ x)
    rw [this]; exact DifferentiableAt.fun_sum fun i _ ↦ (ht_v i).pow 2
  have hnorm_x : DifferentiableAt ℝ (fun y ↦ ‖F.v t y‖ ^ 2) x := by
    have : (fun y ↦ ‖F.v t y‖ ^ 2) = fun y ↦ ∑ i : Fin 3, F.v t y i ^ 2 := by
      ext y; exact vec3_norm_sq_eq_sum (F.v t y)
    rw [this]; exact DifferentiableAt.fun_sum fun i _ ↦ (hx_v i).pow 2
  have hent_exp :
      entropyBalanceLHS F.rho F.v (kSField F C) (kPhiField F C) t x =
        dt F.rho t x * kSField F C t x + F.rho t x * dt (kSField F C) t x +
          ∑ j : Fin 3, ((dx j F.rho t x * kSField F C t x +
            F.rho t x * dx j (kSField F C) t x) * F.v t x j +
            F.rho t x * kSField F C t x * dx j (fun τ y ↦ F.v τ y j) t x +
            dx j (fun τ y ↦ kPhiField F C τ y j) t x) := by
    rw [entropyBalanceLHS_def, dt_mul ht_rho hs_t]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dx_add j ((hx_rho.mul hs_x).mul (hx_v j)) (hPhi_x j),
      dx_mul j (hx_rho.mul hs_x) (hx_v j), dx_mul j hx_rho hs_x]
  have hmass_exp :
      massBalanceLHS F.rho F.v t x =
        dt F.rho t x + ∑ j : Fin 3,
          (dx j F.rho t x * F.v t x j + F.rho t x * dx j (fun τ y ↦ F.v τ y j) t x) := by
    rw [massBalanceLHS_def, spatialDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact dx_mul j hx_rho (hx_v j)
  have hmom_exp : ∀ i : Fin 3,
      momentumBalanceLHS F.rho F.v (kTField F C) t x i =
        dt F.rho t x * F.v t x i + F.rho t x * dt (fun τ y ↦ F.v τ y i) t x +
          ∑ j : Fin 3, ((dx j F.rho t x * F.v t x i +
            F.rho t x * dx j (fun τ y ↦ F.v τ y i) t x) * F.v t x j +
            F.rho t x * F.v t x i * dx j (fun τ y ↦ F.v τ y j) t x -
            dx j (fun τ y ↦ kTField F C τ y i j) t x) := by
    intro i
    rw [momentumBalanceLHS_def, dt_mul ht_rho (ht_v i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dx_sub j ((hx_rho.mul (hx_v i)).mul (hx_v j)) (hT_x i j),
      dx_mul j (hx_rho.mul (hx_v i)) (hx_v j), dx_mul j hx_rho (hx_v i)]
  have hene_exp :
      energyBalanceLHS F.rho F.v (kEField F C) (kTField F C) (kQField F C) t x =
        (((1 / 2 : ℝ) * dt F.rho t x * ‖F.v t x‖ ^ 2 +
          (1 / 2 : ℝ) * F.rho t x * dt (fun τ y ↦ ‖F.v τ y‖ ^ 2) t x) +
          (dt F.rho t x * kEField F C t x + F.rho t x * dt (kEField F C) t x)) +
          ∑ j : Fin 3,
            ((((1 / 2 : ℝ) * dx j F.rho t x * ‖F.v t x‖ ^ 2 +
              (1 / 2 : ℝ) * F.rho t x * dx j (fun τ y ↦ ‖F.v τ y‖ ^ 2) t x) +
              (dx j F.rho t x * kEField F C t x + F.rho t x * dx j (kEField F C) t x)) *
              F.v t x j +
            ((1 / 2 : ℝ) * F.rho t x * ‖F.v t x‖ ^ 2 + F.rho t x * kEField F C t x) *
              dx j (fun τ y ↦ F.v τ y j) t x -
            ∑ i : Fin 3, (dx j (fun τ y ↦ kTField F C τ y i j) t x * F.v t x i +
              kTField F C t x i j * dx j (fun τ y ↦ F.v τ y i) t x) +
            dx j (fun τ y ↦ kQField F C τ y j) t x) := by
    rw [energyBalanceLHS_def,
      dt_add (((differentiableAt_const _).mul ht_rho).mul hnorm_t) (ht_rho.mul he_t),
      dt_mul ((differentiableAt_const _).mul ht_rho) hnorm_t,
      dt_const_mul (1 / 2 : ℝ) ht_rho, dt_mul ht_rho he_t]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hK_x : DifferentiableAt ℝ
        (fun y ↦ (1 / 2 : ℝ) * F.rho t y * ‖F.v t y‖ ^ 2 + F.rho t y * kEField F C t y) x :=
      (((differentiableAt_const _).mul hx_rho).mul hnorm_x).add (hx_rho.mul he_x)
    have hP_x : DifferentiableAt ℝ
        (fun y ↦ ∑ i : Fin 3, kTField F C t y i j * F.v t y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦ (hT_x i j).mul (hx_v i)
    rw [dx_add j ((hK_x.mul (hx_v j)).sub hP_x) (hQ_x j),
      dx_sub j (hK_x.mul (hx_v j)) hP_x, dx_mul j hK_x (hx_v j),
      dx_add j (((differentiableAt_const _).mul hx_rho).mul hnorm_x) (hx_rho.mul he_x),
      dx_mul j ((differentiableAt_const _).mul hx_rho) hnorm_x,
      dx_const_mul j (1 / 2 : ℝ) hx_rho, dx_mul j hx_rho he_x,
      dx_sum Finset.univ j fun i _ ↦ (hT_x i j).mul (hx_v i)]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact dx_mul j (hT_x i j) (hx_v i)
  have hdt_s := dt_kSField hsmooth he_diff hs_diff
  have hdx_s (j : Fin 3) := dx_kSField j hsmooth he_diff hs_diff
  have heField_eq : (fun τ y ↦ C.eFn (kState F τ y)) = kEField F C :=
    funext fun τ ↦ funext fun y ↦ (kEField_def F C τ y).symm
  have hdt_e := dt_kState_comp hsmooth he_diff
  rw [heField_eq] at hdt_e
  have hdx_e := fun j : Fin 3 ↦ dx_kState_comp j hsmooth he_diff
  simp_rw [heField_eq] at hdx_e
  have hdx_phi (j : Fin 3) := dx_kPhiField j hsmooth (hphi_diff j)
  have hdx_q (j : Fin 3) := dx_kQField j hsmooth (hq_diff j)
  have hdx_T (i j : Fin 3) := dx_kTField i j hsmooth (ht_diff i j)
  have hdt_v2 := dt_vec3_norm_sq_k ht_v
  have hdx_v2 (j : Fin 3) := dx_vec3_norm_sq_k j hx_v
  have hgrad_mass := gradMassBalance_contract_eq F L hsmooth
  have hdv_split : ∀ i j : Fin 3,
      dx j (fun τ y ↦ F.v τ y i) t x = strainRate F.v t x i j + vorticity F.v t x i j := by
    intro i j
    have := congrFun (congrFun (velGrad_eq_strainRate_add_vorticity F.v t x) i) j
    simpa only [velGrad_apply, Pi.add_apply] using this
  have h_time := k_time_part_eq (kState F t x) (F.v t x) C L
    (dt F.rho t x) (dt F.theta t x) (fun k ↦ dt (dx k F.rho) t x)
    (fun k ↦ dt (dx k F.theta) t x) (fun i ↦ dt (fun τ y ↦ F.v τ y i) t x)
    (fun k l ↦ dt (fun τ y ↦ spatialHess F.rho τ y k l) t x)
    (fun k l ↦ dt (fun τ y ↦ strainRate F.v τ y k l) t x)
  have h_space := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
    fun j _ ↦ k_spatial_j_eq (kState F t x) (F.v t x) C L j (dx j F.rho t x) (dx j F.theta t x)
      (fun k ↦ dx j (dx k F.rho) t x) (fun k ↦ dx j (dx k F.theta) t x)
      (fun k l ↦ dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x)
      (fun k l ↦ dx j (fun τ y ↦ strainRate F.v τ y k l) t x)
  have h_sv := k_strain_vorticity_part_eq (kState F t x) (F.v t x) C L
    (strainRate F.v t x) (vorticity F.v t x)
    (strainRate_isSymmetric F.v t x) (vorticity_isSkew F.v t x)
  have hmom_sum :
      (∑ i : Fin 3, L.lamV i * momentumBalanceLHS F.rho F.v (kTField F C) t x i) =
        (∑ i : Fin 3, L.lamV i * (dt F.rho t x * F.v t x i +
          F.rho t x * dt (fun τ y ↦ F.v τ y i) t x)) +
        (∑ j : Fin 3, ∑ i : Fin 3, L.lamV i *
          (dx j F.rho t x * F.v t x i * F.v t x j -
            dx j (fun τ y ↦ kTField F C τ y i j) t x)) +
        (∑ i : Fin 3, L.lamV i * ∑ j : Fin 3,
          (F.rho t x * (strainRate F.v t x i j + vorticity F.v t x i j) * F.v t x j +
            F.rho t x * F.v t x i * (strainRate F.v t x j j + vorticity F.v t x j j))) := by
    simp_rw [hmom_exp, hdv_split]
    have hcomm :
        (∑ i : Fin 3, ∑ j : Fin 3, L.lamV i *
          (dx j F.rho t x * F.v t x i * F.v t x j -
            dx j (fun τ y ↦ kTField F C τ y i j) t x)) =
        (∑ j : Fin 3, ∑ i : Fin 3, L.lamV i *
          (dx j F.rho t x * F.v t x i * F.v t x j -
            dx j (fun τ y ↦ kTField F C τ y i j) t x)) := Finset.sum_comm
    rw [← hcomm]
    simp only [← Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [mul_add]
    conv_rhs => rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [kortewegExtendedEntropyLHS_def, hent_exp, hmass_exp, hmom_sum, hene_exp, hgrad_mass]
  rw [hdt_s, hdt_e, hdt_v2]
  simp_rw [hdx_s, hdx_e, hdx_phi, hdx_q, hdx_T, hdx_v2, hdv_split]
  simp only [kSField_def, kEField_def, kTField_def]
  simp only [kExtendedProcessForm_def, kProcessDirectionForm_def, kBasicResidualForm_def]
  simp only [kState_rho, kState_gradRho, kState_hessRho, kState_gradTheta, kState_strain,
    spatialGrad_apply, spatialHess_apply] at h_time h_space h_sv ⊢
  have hsum_all := congrArg₂ (· + ·) (congrArg₂ (· + ·) h_time h_space) h_sv
  refine Eq.trans ?_ (hsum_all.trans ?_)
  · simp only [mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    ring
  · simp only [Finset.sum_add_distrib]
    ring

/-! ### Extraction of Liu equations
(`\eqref{Trho Kortevegovi fluidi}`–`\eqref{X_jD_kl Kortevegovi fluidi}`) -/

/-- Auxiliary: varying a single coordinate via `liu_unconstrained_iff` forces its coefficient
to vanish when `0 ≤ kProcessDirectionForm ... + β` holds for all process directions. -/
private theorem eq_zero_of_unconstrained_coord (β : ℝ)
    (f : ℝ → ℝ) (c : ℝ) (hf : ∀ t : ℝ, f t = c * t + β) (hnonneg : ∀ t : ℝ, 0 ≤ f t) :
    c = 0 := by
  have hall : ∀ X : Fin 1 → ℝ, 0 ≤ (fun _ ↦ c) ⬝ᵥ X + β := by
    intro X
    have hdot : (fun _ : Fin 1 ↦ c) ⬝ᵥ X + β = c * X 0 + β := by
      simp [dotProduct]
    rw [hdot, ← hf (X 0)]
    exact hnonneg (X 0)
  exact congrFun ((liu_unconstrained_iff (fun _ : Fin 1 ↦ c) β).mp hall).1 0

/-- Equivalence between nonnegativity of `kProcessDirectionForm + β` for all process directions
`\eqref{ProcessDirectionVector-Korteweg}` and vanishing of all process-direction coefficients
`\eqref{Trho Kortevegovi fluidi}`–`\eqref{X_jD_kl Kortevegovi fluidi}` together with
`0 ≤ β`. -/
theorem korteweg_liu_conditions_iff (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (β : ℝ) :
    (∀ (dtRho : ℝ) (dtGradRho : Fin 3 → ℝ) (dtHessRho : Mat3) (dtV : Fin 3 → ℝ)
        (dtTheta : ℝ) (dtGradTheta : Fin 3 → ℝ) (dtStrain : Mat3)
        (dxHessRho : Fin 3 → Mat3) (dxGradTheta : Mat3) (dxStrain : Fin 3 → Mat3),
      0 ≤ kProcessDirectionForm st v C L dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta
        dtStrain dxHessRho dxGradTheta dxStrain + β) ↔
      kCoeffDtRho st v C L = 0 ∧
        (∀ k : Fin 3, kCoeffDtGradRho st C L k = 0) ∧
        (∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0) ∧
        (∀ i : Fin 3, kCoeffDtV st v L i = 0) ∧
        kCoeffDtTheta st C L = 0 ∧
        (∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0) ∧
        (∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0) ∧
        (∀ j k l : Fin 3, kCoeffDxHessRho st v C L j k l = 0) ∧
        (∀ j k : Fin 3, kCoeffDxGradTheta st v C L j k = 0) ∧
        (∀ j k l : Fin 3, kCoeffDxStrain st v C L j k l = 0) ∧
        0 ≤ β := by
  constructor
  · intro h
    have hβ : 0 ≤ β := by
      simpa [kProcessDirectionForm_def] using h 0 0 0 0 0 0 0 0 0 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hβ⟩
    · refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L t 0 0 0 0 0 0 0 0 0 + β) _
        (fun t ↦ by simp [kProcessDirectionForm_def]; ring)
        (fun t ↦ h t 0 0 0 0 0 0 0 0 0)
    · intro k
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 (Pi.single k t) 0 0 0 0 0 0 0 0 + β) _
        (fun t ↦ by
          simp [kProcessDirectionForm_def, Pi.single_apply]
          ring)
        (fun t ↦ h 0 (Pi.single k t) 0 0 0 0 0 0 0 0)
    · intro k l
      let m : Mat3 := fun a b ↦ if a = k ∧ b = l then 1 else 0
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 (fun a b ↦ t * m a b)
          0 0 0 0 0 0 0 + β) _
        (fun t ↦ by
          simp only [kProcessDirectionForm_def, m]
          fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 (fun a b ↦ t * m a b) 0 0 0 0 0 0 0)
    · intro i
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 (Pi.single i t) 0 0 0 0 0 0 + β) _
        (fun t ↦ by simp [kProcessDirectionForm_def, Pi.single_apply]; ring)
        (fun t ↦ h 0 0 0 (Pi.single i t) 0 0 0 0 0 0)
    · refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 t 0 0 0 0 0 + β) _
        (fun t ↦ by simp [kProcessDirectionForm_def]; ring)
        (fun t ↦ h 0 0 0 0 t 0 0 0 0 0)
    · intro k
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 0 (Pi.single k t) 0 0 0 0 + β) _
        (fun t ↦ by simp [kProcessDirectionForm_def, Pi.single_apply]; ring)
        (fun t ↦ h 0 0 0 0 0 (Pi.single k t) 0 0 0 0)
    · intro k l
      let m : Mat3 := fun a b ↦ if a = k ∧ b = l then 1 else 0
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 0 0
          (fun a b ↦ t * m a b) 0 0 0 + β) _
        (fun t ↦ by
          simp only [kProcessDirectionForm_def, m]
          fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 0 (fun a b ↦ t * m a b) 0 0 0)
    · intro j k l
      let m : Fin 3 → Mat3 := fun x a b ↦ if x = j ∧ a = k ∧ b = l then 1 else 0
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 0 0 0
          (fun x a b ↦ t * m x a b) 0 0 + β) _
        (fun t ↦ by
          simp only [kProcessDirectionForm_def, m]
          fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 0 0 (fun x a b ↦ t * m x a b) 0 0)
    · intro j k
      let m : Mat3 := fun x a ↦ if x = j ∧ a = k then 1 else 0
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 0 0 0 0
          (fun x a ↦ t * m x a) 0 + β) _
        (fun t ↦ by
          simp only [kProcessDirectionForm_def, m]
          fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 0 0 0 (fun x a ↦ t * m x a) 0)
    · intro j k l
      let m : Fin 3 → Mat3 := fun x a b ↦ if x = j ∧ a = k ∧ b = l then 1 else 0
      refine eq_zero_of_unconstrained_coord β
        (fun t ↦ kProcessDirectionForm st v C L 0 0 0 0 0 0 0 0 0
          (fun x a b ↦ t * m x a b) + β) _
        (fun t ↦ by
          simp only [kProcessDirectionForm_def, m]
          fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 0 0 0 0 (fun x a b ↦ t * m x a b))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hβ⟩
      dtRho dtGradRho dtHessRho dtV dtTheta dtGradTheta dtStrain dxHessRho dxGradTheta dxStrain
    rw [kProcessDirectionForm_def, h1, h5]
    simp only [h2, h3, h4, h6, h7, h8, h9, h10, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    exact hβ

/-- Reduction of the extended entropy balance to the basic residual inequality
`\eqref{osnovna rezidualna nejednakost Kortevegovi fluidi}` under the Liu process-direction
equations `\eqref{Trho Kortevegovi fluidi}`–`\eqref{X_jD_kl Kortevegovi fluidi}` and the
vorticity condition `\eqref{Wij Kortevegovi fluidi}`. -/
theorem korteweg_basic_residual_eq (F : ThermoFluidFields) (C : KortewegConstitutive)
    (L : KortewegMultipliers) {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hcdiff : KortewegConstitDiffAt C (kState F t x))
    (hLiu :
      kCoeffDtRho (kState F t x) (F.v t x) C L = 0 ∧
        (∀ k : Fin 3, kCoeffDtGradRho (kState F t x) C L k = 0) ∧
        (∀ k l : Fin 3, kCoeffDtHessRho (kState F t x) C L k l = 0) ∧
        (∀ i : Fin 3, kCoeffDtV (kState F t x) (F.v t x) L i = 0) ∧
        kCoeffDtTheta (kState F t x) C L = 0 ∧
        (∀ k : Fin 3, kCoeffDtGradTheta (kState F t x) C L k = 0) ∧
        (∀ k l : Fin 3, kCoeffDtStrain (kState F t x) C L k l = 0) ∧
        (∀ j k l : Fin 3, kCoeffDxHessRho (kState F t x) (F.v t x) C L j k l = 0) ∧
        (∀ j k : Fin 3, kCoeffDxGradTheta (kState F t x) (F.v t x) C L j k = 0) ∧
        (∀ j k l : Fin 3, kCoeffDxStrain (kState F t x) (F.v t x) C L j k l = 0))
    (hW : ∑ i : Fin 3, ∑ j : Fin 3,
      vorticity F.v t x i j * kCoeffVorticity (kState F t x) (F.v t x) C L i j = 0) :
    kortewegExtendedEntropyLHS F C L t x =
      kBasicResidualForm (kState F t x) (F.v t x) C L := by
  rcases hLiu with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rw [kortewegExtendedEntropyLHS_eq_processForm F C L hsmooth hcdiff,
    kExtendedProcessForm_def, kProcessDirectionForm_def, h1, h5, hW]
  simp only [h2, h3, h4, h6, h7, h8, h9, h10, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

end Papers.arxiv_2604_26846
