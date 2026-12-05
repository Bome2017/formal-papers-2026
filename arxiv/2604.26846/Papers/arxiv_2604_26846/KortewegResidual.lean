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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korteweg Fluids: Analysis and Reduction of the Residual Inequality

Formalizes Section 4.5 ("Analysis of the residual inequality") of *Constitutive Modelling of
Korteweg Fluids Using Liu's Method* (`arXiv:2604.26846v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_26846.korteweg_phi_hessRho_eq`,
  `Papers.arxiv_2604_26846.korteweg_phi_gradTheta_eq`,
  `Papers.arxiv_2604_26846.korteweg_phi_strain_eq`,
  `Papers.arxiv_2604_26846.korteweg_phi_equalities`: flux derivative identities
  (`Lemma \ref{Lema:phi_j jednakosti}`,
  `\eqref{X_jrho_,kl prim Kortevegovi fluidi}`–`\eqref{X_jD_kl prim Kortevegovi fluidi}`).
- `Papers.arxiv_2604_26846.kResidualForm2`,
  `Papers.arxiv_2604_26846.korteweg_coeffDxRho_reduced`,
  `Papers.arxiv_2604_26846.korteweg_coeffDxGradRho_reduced`,
  `Papers.arxiv_2604_26846.korteweg_coeffDxTheta_reduced`,
  `Papers.arxiv_2604_26846.korteweg_coeffStrain_reduced`,
  `Papers.arxiv_2604_26846.korteweg_basicResidualForm_eq_residualForm2`: coefficient reductions
  and simplified residual form (`Lemma \ref{Lema:Rezidualna nejednakost 2}`,
  `\eqref{koeficijent uz rho po x_j Kortevegovi fluidi}`–
  `\eqref{rezidualna nejednakost 2 Kortevegovi fluidi}`).
- `Papers.arxiv_2604_26846.kResidualForm3`,
  `Papers.arxiv_2604_26846.kFinalResidualForm`,
  `Papers.arxiv_2604_26846.korteweg_residualForm2_eq_residualForm3`,
  `Papers.arxiv_2604_26846.korteweg_residualForm3_eq_finalResidualForm`,
  `Papers.arxiv_2604_26846.korteweg_residualForm2_eq_finalResidualForm`: intermediate and final
  divergence-separated forms of the residual inequality
  (`\eqref{rezidualna nejednakost 3 Kortevegovi fluidi}` and
  `\eqref{rezidualna nejednakost final Kortevegovi fluidi}`).

## Source correspondence

Corresponds to Section 4.5 (lines 1023–1282) of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_26846

/-! ### Private algebraic and calculus helpers -/

/-- From `kCoeffDtV st v L i = 0` and `st.rho ≠ 0`, deduce `L.lamV i + L.lamE * v i = 0`. -/
private theorem lamV_add_lamE_mul_eq_zero {st : KortewegState} {v : Vec3}
    {L : KortewegMultipliers} {i : Fin 3} (hrho : st.rho ≠ 0)
    (hdtV : kCoeffDtV st v L i = 0) :
    L.lamV i + L.lamE * v i = 0 := by
  rw [kCoeffDtV_def] at hdtV
  have hmul : (-(L.lamV i + L.lamE * v i)) * st.rho = 0 := by linarith
  have hneg : -(L.lamV i + L.lamE * v i) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hrho
  linarith

/-- Spatial differentiability and chain rule for `lamEFn (F.theta τ y)`. -/
private theorem dx_lamEFn_theta (j : Fin 3) {F : ThermoFluidFields} {lamEFn : ℝ → ℝ}
    {t : ℝ} {x : Vec3} (hth : DifferentiableAt ℝ (F.theta t) x)
    (hlamE : DifferentiableAt ℝ lamEFn (F.theta t x)) :
    DifferentiableAt ℝ (fun y ↦ lamEFn (F.theta t y)) x ∧
      dx j (fun τ y ↦ lamEFn (F.theta τ y)) t x =
        deriv lamEFn (F.theta t x) * dx j F.theta t x := by
  have hcomp : HasFDerivAt (fun y ↦ lamEFn (F.theta t y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv lamEFn (F.theta t x))).comp
        (fderiv ℝ (F.theta t) x)) x :=
    hlamE.hasDerivAt.hasFDerivAt.comp x hth.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [dx_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, dx_def]

/-! ### Flux derivative identities (`Lemma \ref{Lema:phi_j jednakosti}`) -/

/-- Equation `\eqref{X_jrho_,kl prim Kortevegovi fluidi}`:
$\frac{\partial\varphi_j}{\partial\rho_{,kl}} -
\Lambda^e\frac{\partial q_j}{\partial\rho_{,kl}} = 0$. -/
theorem korteweg_phi_hessRho_eq {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j k l : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtH : kCoeffDtHessRho st C L k l = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hdxH : kCoeffDxHessRho st v C L j k l = 0) :
    ksDHessRho k l (fun s ↦ C.phiFn s j) st -
      L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) st = 0 := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDHessRho k l (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDHessRho k l (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDHessRho k l (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDHessRho k l (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDHessRho k l (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hdtH' :
      st.rho * C.totalHessRho k l st * v j -
        L.lamE * st.rho * ksDHessRho k l C.eFn st * v j = 0 := by
    rw [kCoeffDtHessRho_def] at hdtH
    calc
      st.rho * C.totalHessRho k l st * v j -
          L.lamE * st.rho * ksDHessRho k l C.eFn st * v j
        = (st.rho * C.totalHessRho k l st -
            L.lamE * st.rho * ksDHessRho k l C.eFn st) * v j := by ring
      _ = 0 := by rw [hdtH, zero_mul]
  rw [kCoeffDxHessRho_def] at hdxH
  linarith

/-- Equation `\eqref{X_jtheta_,k prim Kortevegovi fluidi}`:
$\frac{\partial\varphi_j}{\partial\theta_{,k}} -
\Lambda^e\frac{\partial q_j}{\partial\theta_{,k}} = 0$. -/
theorem korteweg_phi_gradTheta_eq {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j k : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtGT : kCoeffDtGradTheta st C L k = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hdxGT : kCoeffDxGradTheta st v C L j k = 0) :
    ksDGradTheta k (fun s ↦ C.phiFn s j) st -
      L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) st = 0 := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDGradTheta k (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDGradTheta k (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDGradTheta k (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDGradTheta k (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDGradTheta k (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hdtGT' :
      st.rho * C.totalGradTheta k st * v j -
        L.lamE * st.rho * ksDGradTheta k C.eFn st * v j = 0 := by
    rw [kCoeffDtGradTheta_def] at hdtGT
    calc
      st.rho * C.totalGradTheta k st * v j -
          L.lamE * st.rho * ksDGradTheta k C.eFn st * v j
        = (st.rho * C.totalGradTheta k st -
            L.lamE * st.rho * ksDGradTheta k C.eFn st) * v j := by ring
      _ = 0 := by rw [hdtGT, zero_mul]
  rw [kCoeffDxGradTheta_def] at hdxGT
  linarith

/-- Equation `\eqref{X_jD_kl prim Kortevegovi fluidi}`:
$\frac{\partial\varphi_j}{\partial D_{kl}} - \Lambda^e\frac{\partial q_j}{\partial D_{kl}} -
\Lambda^{\nabla\rho}_j \rho \delta_{kl} = 0$. -/
theorem korteweg_phi_strain_eq {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j k l : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtD : kCoeffDtStrain st C L k l = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hdxD : kCoeffDxStrain st v C L j k l = 0) :
    ksDStrain k l (fun s ↦ C.phiFn s j) st -
      L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) st -
      L.lamGradRho j * st.rho * kronecker k l = 0 := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDStrain k l (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDStrain k l (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDStrain k l (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDStrain k l (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDStrain k l (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hdtD' :
      st.rho * C.totalStrain k l st * v j -
        L.lamE * st.rho * ksDStrain k l C.eFn st * v j = 0 := by
    rw [kCoeffDtStrain_def] at hdtD
    calc
      st.rho * C.totalStrain k l st * v j -
          L.lamE * st.rho * ksDStrain k l C.eFn st * v j
        = (st.rho * C.totalStrain k l st -
            L.lamE * st.rho * ksDStrain k l C.eFn st) * v j := by ring
      _ = 0 := by rw [hdtD, zero_mul]
  rw [kCoeffDxStrain_def] at hdxD
  linarith

/-- Combined `Lemma \ref{Lema:phi_j jednakosti}` establishing
`\eqref{X_jrho_,kl prim Kortevegovi fluidi}`–`\eqref{X_jD_kl prim Kortevegovi fluidi}`. -/
theorem korteweg_phi_equalities {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers}
    (hrho : st.rho ≠ 0)
    (hdtH : ∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0)
    (hdtGT : ∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0)
    (hdtD : ∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hdxH : ∀ j k l : Fin 3, kCoeffDxHessRho st v C L j k l = 0)
    (hdxGT : ∀ j k : Fin 3, kCoeffDxGradTheta st v C L j k = 0)
    (hdxD : ∀ j k l : Fin 3, kCoeffDxStrain st v C L j k l = 0) :
    (∀ j k l : Fin 3,
      ksDHessRho k l (fun s ↦ C.phiFn s j) st -
        L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) st = 0) ∧
    (∀ j k : Fin 3,
      ksDGradTheta k (fun s ↦ C.phiFn s j) st -
        L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) st = 0) ∧
    (∀ j k l : Fin 3,
      ksDStrain k l (fun s ↦ C.phiFn s j) st -
        L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) st -
        L.lamGradRho j * st.rho * kronecker k l = 0) :=
  ⟨fun j k l ↦ korteweg_phi_hessRho_eq hrho (hdtH k l) hdtV (hdxH j k l),
   fun j k ↦ korteweg_phi_gradTheta_eq hrho (hdtGT k) hdtV (hdxGT j k),
   fun j k l ↦ korteweg_phi_strain_eq hrho (hdtD k l) hdtV (hdxD j k l)⟩

/-! ### Reduced residual inequality (`Lemma \ref{Lema:Rezidualna nejednakost 2}`) -/

/-- Reduced residual inequality left-hand side
`\eqref{rezidualna nejednakost 2 Kortevegovi fluidi}`. -/
def kResidualForm2 (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) : ℝ :=
  (∑ j : Fin 3, st.gradRho j *
      (ksDRho (fun s ↦ C.phiFn s j) st - L.lamE * ksDRho (fun s ↦ C.qFn s j) st)) +
    (∑ j : Fin 3, ∑ k : Fin 3, st.hessRho k j *
      (ksDGradRho k (fun s ↦ C.phiFn s j) st - L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st)) +
    (∑ j : Fin 3, st.gradTheta j *
      (ksDTheta (fun s ↦ C.phiFn s j) st - L.lamE * ksDTheta (fun s ↦ C.qFn s j) st)) +
    (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j *
      (-(st.rho ^ 2) * kronecker i j * (C.totalRho st - L.lamE * ksDRho C.eFn st) +
        L.lamE * C.tFn st i j -
        (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
        L.lamGradRho j * st.gradRho i))

/-- Definitional unfolding of `kResidualForm2`. -/
theorem kResidualForm2_def (st : KortewegState) (C : KortewegConstitutive)
    (L : KortewegMultipliers) :
    kResidualForm2 st C L =
      (∑ j : Fin 3, st.gradRho j *
          (ksDRho (fun s ↦ C.phiFn s j) st - L.lamE * ksDRho (fun s ↦ C.qFn s j) st)) +
        (∑ j : Fin 3, ∑ k : Fin 3, st.hessRho k j *
          (ksDGradRho k (fun s ↦ C.phiFn s j) st -
            L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st)) +
        (∑ j : Fin 3, st.gradTheta j *
          (ksDTheta (fun s ↦ C.phiFn s j) st - L.lamE * ksDTheta (fun s ↦ C.qFn s j) st)) +
        (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j *
          (-(st.rho ^ 2) * kronecker i j * (C.totalRho st - L.lamE * ksDRho C.eFn st) +
            L.lamE * C.tFn st i j -
            (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
            L.lamGradRho j * st.gradRho i)) := rfl

/-- Coefficient reduction `\eqref{koeficijent uz rho po x_j Kortevegovi fluidi}` for
$\partial\rho / \partial x_j$. -/
theorem korteweg_coeffDxRho_reduced {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtRho : kCoeffDtRho st v C L = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    kCoeffDxRho st v C L j =
      ksDRho (fun s ↦ C.phiFn s j) st - L.lamE * ksDRho (fun s ↦ C.qFn s j) st := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDRho (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDRho (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDRho (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDRho (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDRho (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hid :
      kCoeffDxRho st v C L j -
        (ksDRho (fun s ↦ C.phiFn s j) st - L.lamE * ksDRho (fun s ↦ C.qFn s j) st) =
      kCoeffDtRho st v C L * v j +
        ((∑ i : Fin 3, L.lamV i * ksDRho (fun s ↦ C.tFn s i j) st) +
          (∑ i : Fin 3, L.lamE * ksDRho (fun s ↦ C.tFn s i j) st * v i)) := by
    rw [kCoeffDxRho_def, kCoeffDtRho_def]
    ring
  rw [hdtRho, zero_mul, hsum, add_zero] at hid
  linarith

/-- Coefficient reduction `\eqref{koeficijent uz rho_,k po x_j Kortevegovi fluidi}` for
$\partial\rho_{,k} / \partial x_j$. -/
theorem korteweg_coeffDxGradRho_reduced {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j k : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtGR : kCoeffDtGradRho st C L k = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    kCoeffDxGradRho st v C L j k =
      ksDGradRho k (fun s ↦ C.phiFn s j) st - L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDGradRho k (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDGradRho k (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDGradRho k (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDGradRho k (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDGradRho k (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hid :
      kCoeffDxGradRho st v C L j k -
        (ksDGradRho k (fun s ↦ C.phiFn s j) st -
          L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) st) =
      kCoeffDtGradRho st C L k * v j +
        ((∑ i : Fin 3, L.lamV i * ksDGradRho k (fun s ↦ C.tFn s i j) st) +
          (∑ i : Fin 3, L.lamE * ksDGradRho k (fun s ↦ C.tFn s i j) st * v i)) := by
    rw [kCoeffDxGradRho_def, kCoeffDtGradRho_def]
    ring
  rw [hdtGR, zero_mul, hsum, add_zero] at hid
  linarith

/-- Coefficient reduction `\eqref{koeficijent uz theta po x_j Kortevegovi fluidi}` for
$\partial\theta / \partial x_j$. -/
theorem korteweg_coeffDxTheta_reduced {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {j : Fin 3}
    (hrho : st.rho ≠ 0)
    (hdtTh : kCoeffDtTheta st C L = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    kCoeffDxTheta st v C L j =
      ksDTheta (fun s ↦ C.phiFn s j) st - L.lamE * ksDTheta (fun s ↦ C.qFn s j) st := by
  have hsum :
      (∑ i : Fin 3, L.lamV i * ksDTheta (fun s ↦ C.tFn s i j) st) +
        (∑ i : Fin 3, L.lamE * ksDTheta (fun s ↦ C.tFn s i j) st * v i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := lamV_add_lamE_mul_eq_zero hrho (hdtV i)
    calc
      L.lamV i * ksDTheta (fun s ↦ C.tFn s i j) st +
          L.lamE * ksDTheta (fun s ↦ C.tFn s i j) st * v i
        = (L.lamV i + L.lamE * v i) * ksDTheta (fun s ↦ C.tFn s i j) st := by ring
      _ = 0 := by rw [hv, zero_mul]
  have hid :
      kCoeffDxTheta st v C L j -
        (ksDTheta (fun s ↦ C.phiFn s j) st - L.lamE * ksDTheta (fun s ↦ C.qFn s j) st) =
      kCoeffDtTheta st C L * v j +
        ((∑ i : Fin 3, L.lamV i * ksDTheta (fun s ↦ C.tFn s i j) st) +
          (∑ i : Fin 3, L.lamE * ksDTheta (fun s ↦ C.tFn s i j) st * v i)) := by
    rw [kCoeffDxTheta_def, kCoeffDtTheta_def]
    ring
  rw [hdtTh, zero_mul, hsum, add_zero] at hid
  linarith

/-- Coefficient reduction `\eqref{koeficijent uz D_ij Kortevegovi fluidi}` for $D_{ij}$. -/
theorem korteweg_coeffStrain_reduced {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {i j : Fin 3}
    (hdtRho : kCoeffDtRho st v C L = 0)
    (hdtV : kCoeffDtV st v L i = 0) :
    kCoeffStrain st v C L i j =
      -(st.rho ^ 2) * kronecker i j * (C.totalRho st - L.lamE * ksDRho C.eFn st) +
        L.lamE * C.tFn st i j -
        (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
        L.lamGradRho j * st.gradRho i := by
  have hsum :
      st.rho * (∑ k : Fin 3, L.lamV k * v k) = ∑ k : Fin 3, L.lamV k * st.rho * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hid :
      kCoeffStrain st v C L i j -
        (-(st.rho ^ 2) * kronecker i j * (C.totalRho st - L.lamE * ksDRho C.eFn st) +
          L.lamE * C.tFn st i j -
          (∑ k : Fin 3, L.lamGradRho k * st.gradRho k) * kronecker i j -
          L.lamGradRho j * st.gradRho i) =
      st.rho * kCoeffDtRho st v C L * kronecker i j + kCoeffDtV st v L i * v j +
        (st.rho * (∑ k : Fin 3, L.lamV k * v k) -
          (∑ k : Fin 3, L.lamV k * st.rho * v k)) * kronecker i j := by
    rw [kCoeffStrain_def, kCoeffDtRho_def, kCoeffDtV_def]
    ring
  rw [hdtRho, hdtV, hsum] at hid
  linarith

/-- `Lemma \ref{Lema:Rezidualna nejednakost 2}`: under the Liu conditions
`kCoeffDtRho = 0`, `kCoeffDtGradRho = 0`, `kCoeffDtV = 0`, `kCoeffDtTheta = 0`, and `st.rho ≠ 0`,
`kBasicResidualForm st v C L` reduces to `kResidualForm2 st C L`. -/
theorem korteweg_basicResidualForm_eq_residualForm2 {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers}
    (hrho : st.rho ≠ 0)
    (hdtRho : kCoeffDtRho st v C L = 0)
    (hdtGR : ∀ k : Fin 3, kCoeffDtGradRho st C L k = 0)
    (hdtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hdtTh : kCoeffDtTheta st C L = 0) :
    kBasicResidualForm st v C L = kResidualForm2 st C L := by
  rw [kBasicResidualForm_def, kResidualForm2_def]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [korteweg_coeffDxRho_reduced hrho hdtRho hdtV]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [korteweg_coeffDxGradRho_reduced hrho (hdtGR k) hdtV]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [korteweg_coeffDxTheta_reduced hrho hdtTh hdtV]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [korteweg_coeffStrain_reduced hdtRho (hdtV i)]

/-! ### Intermediate and final divergence forms of the residual inequality -/

/-- Intermediate residual inequality left-hand side
`\eqref{rezidualna nejednakost 3 Kortevegovi fluidi}` obtained after substituting the chain rules
for $\partial\varphi_j/\partial x_j$ and $\partial q_j/\partial x_j$ and
`Lemma \ref{Lema:phi_j jednakosti}`. -/
def kResidualForm3 (F : ThermoFluidFields) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (t : ℝ) (x : Vec3) : ℝ :=
  (∑ j : Fin 3, dx j (fun τ y ↦ kPhiField F C τ y j) t x) -
    L.lamE * (∑ j : Fin 3, dx j (fun τ y ↦ kQField F C τ y j) t x) -
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      L.lamGradRho j * F.rho t x * kronecker k l *
        dx j (fun τ y ↦ strainRate F.v τ y k l) t x) +
    (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
      (-(F.rho t x ^ 2) * kronecker i j *
          (C.totalRho (kState F t x) - L.lamE * ksDRho C.eFn (kState F t x)) +
        L.lamE * C.tFn (kState F t x) i j -
        (∑ k : Fin 3, L.lamGradRho k * dx k F.rho t x) * kronecker i j -
        L.lamGradRho j * dx i F.rho t x))

/-- Definitional unfolding of `kResidualForm3`. -/
theorem kResidualForm3_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (t : ℝ) (x : Vec3) :
    kResidualForm3 F C L t x =
      (∑ j : Fin 3, dx j (fun τ y ↦ kPhiField F C τ y j) t x) -
        L.lamE * (∑ j : Fin 3, dx j (fun τ y ↦ kQField F C τ y j) t x) -
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          L.lamGradRho j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) +
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          (-(F.rho t x ^ 2) * kronecker i j *
              (C.totalRho (kState F t x) - L.lamE * ksDRho C.eFn (kState F t x)) +
            L.lamE * C.tFn (kState F t x) i j -
            (∑ k : Fin 3, L.lamGradRho k * dx k F.rho t x) * kronecker i j -
            L.lamGradRho j * dx i F.rho t x)) := rfl

/-- Final divergence-separated residual inequality left-hand side
`\eqref{rezidualna nejednakost final Kortevegovi fluidi}` when
$\Lambda^e = \Lambda^e(\theta)$ and $\Lambda^{\nabla\rho} = \Lambda^{\nabla\rho}(t, x)$. -/
def kFinalResidualForm (F : ThermoFluidFields) (C : KortewegConstitutive)
    (lamEFn : ℝ → ℝ) (lamGradRhoField : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  (∑ j : Fin 3, dx j (fun τ y ↦
      kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j -
        lamGradRhoField τ y j * F.rho τ y *
          (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l)) t x) +
    (∑ j : Fin 3, deriv lamEFn (F.theta t x) * dx j F.theta t x * kQField F C t x j) +
    (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
      ((-(F.rho t x ^ 2) * (C.totalRho (kState F t x) -
          lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
        (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x) * kronecker i j +
        lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
        lamGradRhoField t x j * dx i F.rho t x))

/-- Definitional unfolding of `kFinalResidualForm`. -/
theorem kFinalResidualForm_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (lamEFn : ℝ → ℝ) (lamGradRhoField : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    kFinalResidualForm F C lamEFn lamGradRhoField t x =
      (∑ j : Fin 3, dx j (fun τ y ↦
          kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j -
            lamGradRhoField τ y j * F.rho τ y *
              (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l)) t x) +
        (∑ j : Fin 3, deriv lamEFn (F.theta t x) * dx j F.theta t x * kQField F C t x j) +
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          ((-(F.rho t x ^ 2) * (C.totalRho (kState F t x) -
              lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
            (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x) *
              kronecker i j +
            lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
            lamGradRhoField t x j * dx i F.rho t x)) := rfl

/-- Transformation from `kResidualForm2 (kState F t x) C L` to
`kResidualForm3 F C L t x` (`\eqref{rezidualna nejednakost 3 Kortevegovi fluidi}`) via the
chain rule and `Lemma \ref{Lema:phi_j jednakosti}`. -/
theorem korteweg_residualForm2_eq_residualForm3 {F : ThermoFluidFields}
    {C : KortewegConstitutive} {L : KortewegMultipliers} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hdiff : KortewegConstitDiffAt C (kState F t x))
    (hphiH : ∀ j k l : Fin 3,
      ksDHessRho k l (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) (kState F t x) = 0)
    (hphiGT : ∀ j k : Fin 3,
      ksDGradTheta k (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) (kState F t x) = 0)
    (hphiD : ∀ j k l : Fin 3,
      ksDStrain k l (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) (kState F t x) -
        L.lamGradRho j * (kState F t x).rho * kronecker k l = 0) :
    kResidualForm2 (kState F t x) C L = kResidualForm3 F C L t x := by
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ kPhiField F C τ y j) t x -
        L.lamE * dx j (fun τ y ↦ kQField F C τ y j) t x -
        (∑ k : Fin 3, ∑ l : Fin 3,
          L.lamGradRho j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) =
      (kState F t x).gradRho j *
          (ksDRho (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDRho (fun s ↦ C.qFn s j) (kState F t x)) +
        (∑ k : Fin 3, (kState F t x).hessRho k j *
          (ksDGradRho k (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) (kState F t x))) +
        (kState F t x).gradTheta j *
          (ksDTheta (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDTheta (fun s ↦ C.qFn s j) (kState F t x)) := by
    intro j
    rw [dx_kPhiField j hsmooth (hdiff.2.2.2.2 j), dx_kQField j hsmooth (hdiff.2.2.2.1 j)]
    have hH0 :
        ∑ k : Fin 3, ∑ l : Fin 3,
          (ksDHessRho k l (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) (kState F t x)) *
          dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hphiH j k l, zero_mul]
    have hGT0 :
        ∑ k : Fin 3,
          (ksDGradTheta k (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) (kState F t x)) *
          dx j (dx k F.theta) t x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hphiGT j k, zero_mul]
    have hD0 :
        ∑ k : Fin 3, ∑ l : Fin 3,
          (ksDStrain k l (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) (kState F t x) -
            L.lamGradRho j * F.rho t x * kronecker k l) *
          dx j (fun τ y ↦ strainRate F.v τ y k l) t x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hd := hphiD j k l
      rw [kState_rho] at hd
      rw [hd, zero_mul]
    have hGR_diff :
        (∑ k : Fin 3,
          ksDGradRho k (fun s ↦ C.phiFn s j) (kState F t x) * dx j (dx k F.rho) t x) -
        L.lamE * (∑ k : Fin 3,
          ksDGradRho k (fun s ↦ C.qFn s j) (kState F t x) * dx j (dx k F.rho) t x) =
        ∑ k : Fin 3, (kState F t x).hessRho k j *
          (ksDGradRho k (fun s ↦ C.phiFn s j) (kState F t x) -
            L.lamE * ksDGradRho k (fun s ↦ C.qFn s j) (kState F t x)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [kState_hessRho, spatialHess_apply]
      ring
    have hH_diff :
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l (fun s ↦ C.phiFn s j) (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) -
        L.lamE * (∑ k : Fin 3, ∑ l : Fin 3,
          ksDHessRho k l (fun s ↦ C.qFn s j) (kState F t x) *
            dx j (fun τ y ↦ spatialHess F.rho τ y k l) t x) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      convert hH0 using 2 with k
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hGT_diff :
        (∑ k : Fin 3,
          ksDGradTheta k (fun s ↦ C.phiFn s j) (kState F t x) * dx j (dx k F.theta) t x) -
        L.lamE * (∑ k : Fin 3,
          ksDGradTheta k (fun s ↦ C.qFn s j) (kState F t x) * dx j (dx k F.theta) t x) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      convert hGT0 using 2 with k
      ring
    have hD_diff :
        (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l (fun s ↦ C.phiFn s j) (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) -
        L.lamE * (∑ k : Fin 3, ∑ l : Fin 3,
          ksDStrain k l (fun s ↦ C.qFn s j) (kState F t x) *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) -
        (∑ k : Fin 3, ∑ l : Fin 3,
          L.lamGradRho j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      convert hD0 using 2 with k
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [kState_gradRho, kState_gradTheta, spatialGrad_apply]
    linarith
  rw [kResidualForm2_def, kResidualForm3_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (hterm j).symm

/-- Transformation from `kResidualForm3 F C L t x` to
`kFinalResidualForm F C lamEFn lamGradRhoField t x`
(`\eqref{rezidualna nejednakost final Kortevegovi fluidi}`) by grouping the total divergence
$\partial_{x_j}(\varphi_j - \Lambda^e q_j - \Lambda^{\nabla\rho}_j \rho D_{kl}\delta_{kl})$. -/
theorem korteweg_residualForm3_eq_finalResidualForm {F : ThermoFluidFields}
    {C : KortewegConstitutive} {L : KortewegMultipliers}
    {lamEFn : ℝ → ℝ} {lamGradRhoField : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hdiff : KortewegConstitDiffAt C (kState F t x))
    (hlamE_diff : DifferentiableAt ℝ lamEFn (F.theta t x))
    (hlamGR_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ lamGradRhoField t y k) x)
    (hlamE_eq : L.lamE = lamEFn (F.theta t x))
    (hlamGR_eq : L.lamGradRho = lamGradRhoField t x) :
    kResidualForm3 F C L t x = kFinalResidualForm F C lamEFn lamGradRhoField t x := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, hv2, hth2⟩
  have hrho_diff : DifferentiableAt ℝ (F.rho t) x :=
    differentiableAt_space_of_contDiffAt (hrho3.of_le (by norm_num))
  have hth_diff : DifferentiableAt ℝ (F.theta t) x :=
    differentiableAt_space_of_contDiffAt (hth2.of_le (by norm_num))
  have hk_diff : DifferentiableAt ℝ (kState F t) x :=
    (hasFDerivAt_kState_space ⟨0, by omega⟩ hsmooth).1
  obtain ⟨hlamE_comp_diff, hlamE_dx⟩ := dx_lamEFn_theta ⟨0, by omega⟩ hth_diff hlamE_diff
  have hD_diff : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y ↦ strainRate F.v t y k l) x :=
    fun k l ↦ differentiableAt_space_of_contDiffAt
      (f := fun τ y ↦ strainRate F.v τ y k l) (strainRate_contDiffAt hv2 k l)
  have hdiv_term : ∀ j : Fin 3,
      dx j (fun τ y ↦
        kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j -
          lamGradRhoField τ y j * F.rho τ y *
            (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l)) t x +
      deriv lamEFn (F.theta t x) * dx j F.theta t x * kQField F C t x j =
      dx j (fun τ y ↦ kPhiField F C τ y j) t x -
        lamEFn (F.theta t x) * dx j (fun τ y ↦ kQField F C τ y j) t x -
        (dx j (fun τ y ↦ lamGradRhoField τ y j) t x * F.rho t x +
          lamGradRhoField t x j * dx j F.rho t x) *
            (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v t x k l * kronecker k l) -
        (∑ k : Fin 3, ∑ l : Fin 3,
          lamGradRhoField t x j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x) := by
    intro j
    have hphi_diff : DifferentiableAt ℝ (fun y ↦ kPhiField F C t y j) x := by
      have heq : (fun y ↦ kPhiField F C t y j) = (fun s ↦ C.phiFn s j) ∘ kState F t := rfl
      rw [heq]
      exact (hdiff.2.2.2.2 j).comp x hk_diff
    have hq_diff : DifferentiableAt ℝ (fun y ↦ kQField F C t y j) x := by
      have heq : (fun y ↦ kQField F C t y j) = (fun s ↦ C.qFn s j) ∘ kState F t := rfl
      rw [heq]
      exact (hdiff.2.2.2.1 j).comp x hk_diff
    have hlamE_j : dx j (fun τ y ↦ lamEFn (F.theta τ y)) t x =
        deriv lamEFn (F.theta t x) * dx j F.theta t x :=
      (dx_lamEFn_theta j hth_diff hlamE_diff).2
    have htr_diff : DifferentiableAt ℝ
        (fun y ↦ ∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v t y k l * kronecker k l) x := by
      refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_
      exact (hD_diff k l).mul (differentiableAt_const _)
    have htr_dx :
        dx j (fun τ y ↦ ∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l) t x =
        ∑ k : Fin 3, ∑ l : Fin 3, dx j (fun τ y ↦ strainRate F.v τ y k l) t x * kronecker k l := by
      rw [dx_sum Finset.univ j fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        (hD_diff k l).mul (differentiableAt_const _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dx_sum Finset.univ j fun l _ ↦ (hD_diff k l).mul (differentiableAt_const _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hmul := dx_mul j (f := fun τ y ↦ strainRate F.v τ y k l)
        (g := fun _ _ ↦ kronecker k l) (hD_diff k l) (differentiableAt_const _)
      have hc0 : dx j (fun _ _ ↦ kronecker k l) t x = 0 := by
        simp [dx_def]
      rw [hmul, hc0, mul_zero, add_zero]
    have h1 := dx_sub j
      (f := fun τ y ↦ kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j)
      (g := fun τ y ↦ lamGradRhoField τ y j * F.rho τ y *
        (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l))
      (hphi_diff.sub (hlamE_comp_diff.mul hq_diff))
      (((hlamGR_diff j).mul hrho_diff).mul htr_diff)
    have h2 := dx_sub j
      (f := fun τ y ↦ kPhiField F C τ y j)
      (g := fun τ y ↦ lamEFn (F.theta τ y) * kQField F C τ y j)
      hphi_diff (hlamE_comp_diff.mul hq_diff)
    have h3 := dx_mul j
      (f := fun τ y ↦ lamEFn (F.theta τ y))
      (g := fun τ y ↦ kQField F C τ y j)
      hlamE_comp_diff hq_diff
    have h4 := dx_mul j
      (f := fun τ y ↦ lamGradRhoField τ y j * F.rho τ y)
      (g := fun τ y ↦ ∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l)
      ((hlamGR_diff j).mul hrho_diff) htr_diff
    have h5 := dx_mul j
      (f := fun τ y ↦ lamGradRhoField τ y j)
      (g := fun τ y ↦ F.rho τ y)
      (hlamGR_diff j) hrho_diff
    rw [h1, h2, h3, hlamE_j, h4, h5, htr_dx, Finset.mul_sum]
    have hsum_kr :
        lamGradRhoField t x j * F.rho t x *
          (∑ k : Fin 3, ∑ l : Fin 3,
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x * kronecker k l) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          lamGradRhoField t x j * F.rho t x * kronecker k l *
            dx j (fun τ y ↦ strainRate F.v τ y k l) t x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_kr]
    ring
  have htrace_cancel :
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x * kronecker i j)) -
      (∑ j : Fin 3, (dx j (fun τ y ↦ lamGradRhoField τ y j) t x * F.rho t x +
        lamGradRhoField t x j * dx j F.rho t x) *
          (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v t x k l * kronecker k l)) =
      -(∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((∑ k : Fin 3, lamGradRhoField t x k * dx k F.rho t x) * kronecker i j)) := by
    have htr_eq :
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) =
          ∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v t x k l * kronecker k l := rfl
    have hfactor1 :
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          ((∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x *
            kronecker i j)) =
        (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x *
          (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hfactor2 :
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          ((∑ k : Fin 3, lamGradRhoField t x k * dx k F.rho t x) * kronecker i j)) =
        (∑ k : Fin 3, lamGradRhoField t x k * dx k F.rho t x) *
          (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor1, hfactor2, htr_eq, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [kResidualForm3_def, kFinalResidualForm_def, hlamE_eq, hlamGR_eq,
    ← Finset.sum_add_distrib]
  simp_rw [hdiv_term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hstrain_diff :
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((-(F.rho t x ^ 2) * (C.totalRho (kState F t x) -
            lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
          (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x) * kronecker i j +
          lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
          lamGradRhoField t x j * dx i F.rho t x)) -
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        (-(F.rho t x ^ 2) * kronecker i j *
            (C.totalRho (kState F t x) - lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
          lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
          (∑ k : Fin 3, lamGradRhoField t x k * dx k F.rho t x) * kronecker i j -
          lamGradRhoField t x j * dx i F.rho t x)) =
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x * kronecker i j)) +
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((∑ k : Fin 3, lamGradRhoField t x k * dx k F.rho t x) * kronecker i j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Theorem (`\eqref{rezidualna nejednakost final Kortevegovi fluidi}`):
combines `korteweg_residualForm2_eq_residualForm3` and
`korteweg_residualForm3_eq_finalResidualForm` to pass directly from
`kResidualForm2 (kState F t x) C L` to `kFinalResidualForm F C lamEFn lamGradRhoField t x`. -/
theorem korteweg_residualForm2_eq_finalResidualForm {F : ThermoFluidFields}
    {C : KortewegConstitutive} {L : KortewegMultipliers}
    {lamEFn : ℝ → ℝ} {lamGradRhoField : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (hdiff : KortewegConstitDiffAt C (kState F t x))
    (hlamE_diff : DifferentiableAt ℝ lamEFn (F.theta t x))
    (hlamGR_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ lamGradRhoField t y k) x)
    (hlamE_eq : L.lamE = lamEFn (F.theta t x))
    (hlamGR_eq : L.lamGradRho = lamGradRhoField t x)
    (hphiH : ∀ j k l : Fin 3,
      ksDHessRho k l (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDHessRho k l (fun s ↦ C.qFn s j) (kState F t x) = 0)
    (hphiGT : ∀ j k : Fin 3,
      ksDGradTheta k (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDGradTheta k (fun s ↦ C.qFn s j) (kState F t x) = 0)
    (hphiD : ∀ j k l : Fin 3,
      ksDStrain k l (fun s ↦ C.phiFn s j) (kState F t x) -
        L.lamE * ksDStrain k l (fun s ↦ C.qFn s j) (kState F t x) -
        L.lamGradRho j * (kState F t x).rho * kronecker k l = 0) :
    kResidualForm2 (kState F t x) C L =
      kFinalResidualForm F C lamEFn lamGradRhoField t x :=
  (korteweg_residualForm2_eq_residualForm3 hsmooth hdiff hphiH hphiGT hphiD).trans
    (korteweg_residualForm3_eq_finalResidualForm hsmooth hdiff hlamE_diff hlamGR_diff
      hlamE_eq hlamGR_eq)

end Papers.arxiv_2604_26846
