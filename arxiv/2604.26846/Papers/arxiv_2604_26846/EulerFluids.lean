module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2604_26846.Defs
public import Papers.arxiv_2604_26846.LiuLemma

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Liu's Method Applied to Euler Fluids

Formalizes Section 3 and Appendix A.2 of
*Constitutive Modelling of Korteweg Fluids Using Liu's Method* (`arXiv:2604.26846v1`), deriving the
extended entropy decomposition `\eqref{ExtEnropyInequality-Euler}`, process-direction conditions
`\eqref{Trho Ojlerovi fluidi}`–`\eqref{Wij Ojlerovi fluidi}`, Lagrange multipliers, vanishing
entropy flux derivatives and entropy production, the classical Euler Gibbs relation
`\eqref{Gibsova relacija Ojlerovi fluidi}`, and an ideal-gas non-vacuity realization.

## Main declarations

- `Papers.arxiv_2604_26846.dt_eulerSField`, `Papers.arxiv_2604_26846.div_eulerPhiField`,
  `Papers.arxiv_2604_26846.div_eulerTField`,
  `Papers.arxiv_2604_26846.eulerT_contract_velGrad`: Appendix A.2 chain-rule and stress
  identities.
- `Papers.arxiv_2604_26846.eulerExtendedProcessForm`,
  `Papers.arxiv_2604_26846.eulerExtendedEntropyLHS_eq_processForm`: decomposition
  `\eqref{ExtEnropyInequality-Euler}` into unconstrained process directions.
- `Papers.arxiv_2604_26846.euler_liu_conditions_iff`: application of `liu_unconstrained_iff`
  extracting `\eqref{Trho Ojlerovi fluidi}`–`\eqref{Wij Ojlerovi fluidi}`.
- `Papers.arxiv_2604_26846.euler_multipliers_prelim`,
  `Papers.arxiv_2604_26846.euler_lamE_eq_inv_theta`,
  `Papers.arxiv_2604_26846.euler_multipliers_explicit`,
  `Papers.arxiv_2604_26846.euler_strain_vorticity_identities`: Lemma 3.1, Theorem 3.1,
  Corollary 3.1, and Corollary 3.2.
- `Papers.arxiv_2604_26846.euler_phi_derivs_eq_zero`,
  `Papers.arxiv_2604_26846.euler_phi_const_on_pos`,
  `Papers.arxiv_2604_26846.euler_entropyProduction_eq_zero`: Lemma 3.2 and Lemma 3.3.
- `Papers.arxiv_2604_26846.euler_gibbs_differential`,
  `Papers.arxiv_2604_26846.euler_gibbs_along_curve`: Euler Gibbs relation
  `\eqref{Gibsova relacija Ojlerovi fluidi}`.
- `Papers.arxiv_2604_26846.idealGasEulerConstitutive_nonvacuous`: concrete ideal-gas realization
  verifying all Euler fluid hypotheses jointly.

## Source correspondence

Corresponds to Section 3 and Appendix A.2 of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`):
- `\eqref{App:specificna entropija Ojler}`–`\eqref{App:tenzor napona Ojler}`:
  `dt_eulerSField`, `div_eulerPhiField`, `div_eulerTField`, `eulerT_contract_velGrad`.
- `\eqref{ExtEnropyInequality-Euler}`–`\eqref{Wij Ojlerovi fluidi}`:
  `eulerExtendedEntropyLHS_eq_processForm`, `euler_liu_conditions_iff`.
- : `euler_multipliers_prelim`.
- : `euler_lamE_eq_inv_theta`.
- : `euler_multipliers_explicit`.
- : `euler_strain_vorticity_identities`.
- : `euler_phi_derivs_eq_zero`, `euler_phi_const_on_pos`.
- : `euler_entropyProduction_eq_zero`.
- `\eqref{Gibsova relacija Ojlerovi fluidi}`: `euler_gibbs_differential`,
  `euler_gibbs_along_curve`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_26846

/-! ### Spacetime chain rules for `(rho, theta)` constitutive functions (Appendix A.2) -/

/-- Time derivative chain rule for a scalar constitutive function
`g (F.rho t x) (F.theta t x)`. -/
theorem dt_pair_comp {F : ThermoFluidFields} {g : ℝ → ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.rho t x, F.theta t x))
    (hrho : DifferentiableAt ℝ (fun τ ↦ F.rho τ x) t)
    (htheta : DifferentiableAt ℝ (fun τ ↦ F.theta τ x) t) :
    dt (fun τ y ↦ g (F.rho τ y) (F.theta τ y)) t x =
      pDeriv1 g (F.rho t x) (F.theta t x) * dt F.rho t x +
        pDeriv2 g (F.rho t x) (F.theta t x) * dt F.theta t x := by
  have hcurve : HasDerivAt (fun τ ↦ (F.rho τ x, F.theta τ x))
      (deriv (fun τ ↦ F.rho τ x) t, deriv (fun τ ↦ F.theta τ x) t) t :=
    HasDerivAt.prodMk hrho.hasDerivAt htheta.hasDerivAt
  have hcomp : HasDerivAt (fun τ ↦ g (F.rho τ x) (F.theta τ x))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.rho t x, F.theta t x)
        (deriv (fun τ ↦ F.rho τ x) t, deriv (fun τ ↦ F.theta τ x) t)) t := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t hcurve
  rw [dt_def, hcomp.deriv, clm_prod_real_apply]
  simp only [pDeriv1_def, pDeriv2_def, dt_def, smul_eq_mul, mul_comm]

/-- Spatial derivative chain rule for a scalar constitutive function
`g (F.rho t x) (F.theta t x)`. -/
theorem dx_pair_comp (j : Fin 3) {F : ThermoFluidFields} {g : ℝ → ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.rho t x, F.theta t x))
    (hrho : DifferentiableAt ℝ (F.rho t) x)
    (htheta : DifferentiableAt ℝ (F.theta t) x) :
    dx j (fun τ y ↦ g (F.rho τ y) (F.theta τ y)) t x =
      pDeriv1 g (F.rho t x) (F.theta t x) * dx j F.rho t x +
        pDeriv2 g (F.rho t x) (F.theta t x) * dx j F.theta t x := by
  have hp0 : HasFDerivAt (fun y ↦ (F.rho t y, F.theta t y))
      ((fderiv ℝ (F.rho t) x).prod (fderiv ℝ (F.theta t) x)) x :=
    hrho.hasFDerivAt.prodMk htheta.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ g (F.rho t y) (F.theta t y))
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.rho t x, F.theta t x)).comp
        ((fderiv ℝ (F.rho t) x).prod (fderiv ℝ (F.theta t) x))) x := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp x hp0
  rw [dx_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    clm_prod_real_apply]
  simp only [pDeriv1_def, pDeriv2_def, dx_def, smul_eq_mul, mul_comm]

/-- Regularity assumptions at `(t, x)` for expanding the Euler fluid extended entropy balance. -/
def EulerFieldsDiffAt (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ F.rho τ x) t ∧
    DifferentiableAt ℝ (fun τ ↦ F.theta τ x) t ∧
    (∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ F.v τ x i) t) ∧
    DifferentiableAt ℝ (F.rho t) x ∧
    DifferentiableAt ℝ (F.theta t) x ∧
    (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F.v t y i) x) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (F.rho t x, F.theta t x) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn (F.rho t x) (F.theta t x), F.rho t x) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.pFn p.1 p.2) (F.rho t x, F.theta t x) ∧
    (∀ j : Fin 3,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.phiFn p.1 p.2 j) (F.rho t x, F.theta t x))

/-- Iff unfolding of `EulerFieldsDiffAt`. -/
@[simp, grind =]
theorem eulerFieldsDiffAt_iff (F : ThermoFluidFields) (C : EulerConstitutive)
    (t : ℝ) (x : Vec3) :
    EulerFieldsDiffAt F C t x ↔
      DifferentiableAt ℝ (fun τ ↦ F.rho τ x) t ∧
        DifferentiableAt ℝ (fun τ ↦ F.theta τ x) t ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun τ ↦ F.v τ x i) t) ∧
        DifferentiableAt ℝ (F.rho t) x ∧
        DifferentiableAt ℝ (F.theta t) x ∧
        (∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F.v t y i) x) ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (F.rho t x, F.theta t x) ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
          (C.eFn (F.rho t x) (F.theta t x), F.rho t x) ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.pFn p.1 p.2) (F.rho t x, F.theta t x) ∧
        (∀ j : Fin 3,
          DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.phiFn p.1 p.2 j) (F.rho t x, F.theta t x)) :=
  Iff.rfl

private theorem euler_sTotalFn_diffAt (C : EulerConstitutive) {rho theta : ℝ}
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn rho theta, rho)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2) (rho, theta) := by
  have hs' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      ((fun q : ℝ × ℝ ↦ (C.eFn q.1 q.2, q.1)) (rho, theta)) := hs
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2)
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn rho theta, rho)).comp
        ((fderiv ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta)).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) (rho, theta) := by
    simpa only [Function.comp_def, eulerSTotalFn_def] using
      hs'.hasFDerivAt.comp (rho, theta) (he.hasFDerivAt.prodMk hasFDerivAt_fst)
  exact hcomp.differentiableAt

/-- Appendix A.2 (`\eqref{App:specificna entropija Ojler}`): time derivative of Euler specific
entropy `eulerSField F C`. -/
theorem dt_eulerSField {F : ThermoFluidFields} {C : EulerConstitutive} {t : ℝ} {x : Vec3}
    (hrho : DifferentiableAt ℝ (fun τ ↦ F.rho τ x) t)
    (htheta : DifferentiableAt ℝ (fun τ ↦ F.theta τ x) t)
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (F.rho t x, F.theta t x))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn (F.rho t x) (F.theta t x), F.rho t x)) :
    dt (eulerSField F C) t x =
      C.totalRho (F.rho t x) (F.theta t x) * dt F.rho t x +
        C.totalTheta (F.rho t x) (F.theta t x) * dt F.theta t x := by
  have hcomp := dt_pair_comp (euler_sTotalFn_diffAt C he hs) hrho htheta
  rw [pDeriv1_eulerSTotalFn C he hs, pDeriv2_eulerSTotalFn C he hs] at hcomp
  have heq : eulerSField F C = fun τ y ↦ C.sTotalFn (F.rho τ y) (F.theta τ y) :=
    funext fun τ ↦ funext fun y ↦ eulerSField_def F C τ y
  rw [heq]
  exact hcomp

/-- Appendix A.2 spatial derivative of Euler specific entropy `eulerSField F C`. -/
theorem dx_eulerSField (j : Fin 3) {F : ThermoFluidFields} {C : EulerConstitutive}
    {t : ℝ} {x : Vec3}
    (hrho : DifferentiableAt ℝ (F.rho t) x)
    (htheta : DifferentiableAt ℝ (F.theta t) x)
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (F.rho t x, F.theta t x))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn (F.rho t x) (F.theta t x), F.rho t x)) :
    dx j (eulerSField F C) t x =
      C.totalRho (F.rho t x) (F.theta t x) * dx j F.rho t x +
        C.totalTheta (F.rho t x) (F.theta t x) * dx j F.theta t x := by
  have hcomp := dx_pair_comp j (euler_sTotalFn_diffAt C he hs) hrho htheta
  rw [pDeriv1_eulerSTotalFn C he hs, pDeriv2_eulerSTotalFn C he hs] at hcomp
  have heq : eulerSField F C = fun τ y ↦ C.sTotalFn (F.rho τ y) (F.theta τ y) :=
    funext fun τ ↦ funext fun y ↦ eulerSField_def F C τ y
  rw [heq]
  exact hcomp

/-- Appendix A.2 (`\eqref{App:protok entropije Ojlerovi fluidi}`): spatial divergence of the
Euler entropy flux. -/
theorem div_eulerPhiField {F : ThermoFluidFields} {C : EulerConstitutive} {t : ℝ} {x : Vec3}
    (hrho : DifferentiableAt ℝ (F.rho t) x) (htheta : DifferentiableAt ℝ (F.theta t) x)
    (hphi : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.phiFn p.1 p.2 j) (F.rho t x, F.theta t x)) :
    ∑ j : Fin 3, dx j (fun τ y ↦ eulerPhiField F C τ y j) t x =
      ∑ j : Fin 3,
        (pDeriv1 (fun r th ↦ C.phiFn r th j) (F.rho t x) (F.theta t x) * dx j F.rho t x +
          pDeriv2 (fun r th ↦ C.phiFn r th j) (F.rho t x) (F.theta t x) * dx j F.theta t x) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun τ y ↦ eulerPhiField F C τ y j) =
      fun τ y ↦ C.phiFn (F.rho τ y) (F.theta τ y) j := by
    ext τ y; exact congrArg (fun v : Vec3 ↦ v j) (eulerPhiField_def F C τ y)
  rw [heq]
  exact dx_pair_comp j (g := fun r th ↦ C.phiFn r th j) (hphi j) hrho htheta

/-- Appendix A.2 (`\eqref{App:tenzor napona Ojler}`$_1$): divergence of the Euler stress
tensor. -/
theorem div_eulerTField {F : ThermoFluidFields} {C : EulerConstitutive} {t : ℝ} {x : Vec3}
    (i : Fin 3) (hrho : DifferentiableAt ℝ (F.rho t) x)
    (htheta : DifferentiableAt ℝ (F.theta t) x)
    (hp : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.pFn p.1 p.2) (F.rho t x, F.theta t x)) :
    ∑ j : Fin 3, dx j (fun τ y ↦ eulerTField F C τ y i j) t x =
      -(pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx i F.rho t x +
          pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx i F.theta t x) := by
  have hp0 : HasFDerivAt (fun y ↦ (F.rho t y, F.theta t y))
      ((fderiv ℝ (F.rho t) x).prod (fderiv ℝ (F.theta t) x)) x :=
    hrho.hasFDerivAt.prodMk htheta.hasFDerivAt
  have hp_diff : DifferentiableAt ℝ (fun y ↦ C.pFn (F.rho t y) (F.theta t y)) x := by
    simpa only [Function.comp_def] using (hp.hasFDerivAt.comp x hp0).differentiableAt
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ eulerTField F C τ y i j) t x =
        -(kronecker i j) * dx j (fun τ y ↦ C.pFn (F.rho τ y) (F.theta τ y)) t x := by
    intro j
    have heq : (fun τ y ↦ eulerTField F C τ y i j) =
        fun τ y ↦ (-kronecker i j) * C.pFn (F.rho τ y) (F.theta τ y) := by
      ext τ y
      rw [eulerTField_def, eulerStressFn_apply]
      ring
    rw [heq, dx_const_mul j (-kronecker i j) hp_diff]
  have hdxp : ∀ k : Fin 3,
      dx k (fun τ y ↦ C.pFn (F.rho τ y) (F.theta τ y)) t x =
        pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx k F.rho t x +
          pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx k F.theta t x :=
    fun k ↦ dx_pair_comp k hp hrho htheta
  simp only [hterm, hdxp, Fin.sum_univ_three, kronecker_def]
  fin_cases i <;> norm_num

/-- Appendix A.2 (`\eqref{App:tenzor napona Ojler}`$_2$): contraction of the Euler stress
tensor with the velocity gradient. -/
theorem eulerT_contract_velGrad (F : ThermoFluidFields) (C : EulerConstitutive)
    (t : ℝ) (x : Vec3) :
    ∑ j : Fin 3, ∑ i : Fin 3, eulerTField F C t x i j * velGrad F.v t x i j =
      -(C.pFn (F.rho t x) (F.theta t x)) * matTrace (strainRate F.v t x) := by
  have hterm : ∀ j i : Fin 3,
      eulerTField F C t x i j * velGrad F.v t x i j =
        -(C.pFn (F.rho t x) (F.theta t x)) *
          (kronecker i j * (strainRate F.v t x i j + vorticity F.v t x i j)) := by
    intro j i
    rw [eulerTField_def, eulerStressFn_apply, velGrad_eq_strainRate_add_vorticity]
    simp only [Pi.add_apply]
    ring
  simp only [hterm, ← Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_three, kronecker_def, strainRate_apply, vorticity_apply,
    matTrace_def]
  norm_num

/-! ### Extended entropy inequality in process-direction form
(`\eqref{ExtEnropyInequality-Euler}`) -/

/-- Coefficient of $\partial_t \rho$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Trho Ojlerovi fluidi}`. -/
def eulerCoeffDtRho (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) : ℝ :=
  C.sTotalFn rho theta + rho * C.totalRho rho theta - L.lamRho -
    (∑ i : Fin 3, L.lamV i * v i) -
    L.lamE * ((1 / 2 : ℝ) * ‖v‖ ^ 2 + C.eFn rho theta + rho * pDeriv1 C.eFn rho theta)

/-- Coefficient of $\partial_t v_i$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Tvi Ojlerovi fluidi}`. -/
def eulerCoeffDtV (rho : ℝ) (v : Vec3) (L : EulerMultipliers) (i : Fin 3) : ℝ :=
  -(L.lamV i) * rho - L.lamE * rho * v i

/-- Coefficient of $\partial_t \theta$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Ttheta Ojlerovi fluidi}`. -/
def eulerCoeffDtTheta (rho theta : ℝ) (C : EulerConstitutive) (L : EulerMultipliers) : ℝ :=
  rho * C.totalTheta rho theta - L.lamE * rho * pDeriv2 C.eFn rho theta

/-- Coefficient of $\partial_{x_j} \rho$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Xrho Ojlerovi fluidi}`. -/
def eulerCoeffDxRho (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (j : Fin 3) : ℝ :=
  C.sTotalFn rho theta * v j + rho * C.totalRho rho theta * v j +
    pDeriv1 (fun r th ↦ C.phiFn r th j) rho theta -
    L.lamRho * v j - (∑ i : Fin 3, L.lamV i * v i) * v j -
    L.lamV j * pDeriv1 C.pFn rho theta -
    L.lamE * (((1 / 2 : ℝ) * ‖v‖ ^ 2 + C.eFn rho theta + rho * pDeriv1 C.eFn rho theta) * v j +
      pDeriv1 C.pFn rho theta * v j)

/-- Coefficient of $\partial_{x_j} \theta$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Xtheta Ojlerovi fluidi}`. -/
def eulerCoeffDxTheta (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (j : Fin 3) : ℝ :=
  rho * C.totalTheta rho theta * v j + pDeriv2 (fun r th ↦ C.phiFn r th j) rho theta -
    L.lamV j * pDeriv2 C.pFn rho theta -
    L.lamE * (rho * pDeriv2 C.eFn rho theta * v j + pDeriv2 C.pFn rho theta * v j)

/-- Coefficient of $D_{ij}$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Dij Ojlerovi fluidi}`. -/
def eulerCoeffStrain (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (i j : Fin 3) : ℝ :=
  rho * C.sTotalFn rho theta * kronecker i j - L.lamRho * rho * kronecker i j -
    L.lamV i * rho * v j - (∑ k : Fin 3, L.lamV k * rho * v k) * kronecker i j -
    L.lamE * rho * v i * v j -
    L.lamE * ((1 / 2 : ℝ) * rho * ‖v‖ ^ 2 + rho * C.eFn rho theta) * kronecker i j -
    L.lamE * C.pFn rho theta * kronecker i j

/-- Coefficient of $W_{ij}$ in `\eqref{ExtEnropyInequality-Euler}` /
`\eqref{Wij Ojlerovi fluidi}`. -/
def eulerCoeffVorticity (rho : ℝ) (v : Vec3) (L : EulerMultipliers) (i j : Fin 3) : ℝ :=
  -(L.lamV i) * rho * v j - L.lamE * rho * v i * v j

/-- Definitional unfolding of `eulerCoeffDtRho`. -/
theorem eulerCoeffDtRho_def (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) :
    eulerCoeffDtRho rho theta v C L =
      C.sTotalFn rho theta + rho * C.totalRho rho theta - L.lamRho -
        (∑ i : Fin 3, L.lamV i * v i) -
        L.lamE * ((1 / 2 : ℝ) * ‖v‖ ^ 2 + C.eFn rho theta + rho * pDeriv1 C.eFn rho theta) :=
  rfl

/-- Definitional unfolding of `eulerCoeffDtV`. -/
theorem eulerCoeffDtV_def (rho : ℝ) (v : Vec3) (L : EulerMultipliers) (i : Fin 3) :
    eulerCoeffDtV rho v L i = -(L.lamV i) * rho - L.lamE * rho * v i := rfl

/-- Definitional unfolding of `eulerCoeffDtTheta`. -/
theorem eulerCoeffDtTheta_def (rho theta : ℝ) (C : EulerConstitutive) (L : EulerMultipliers) :
    eulerCoeffDtTheta rho theta C L =
      rho * C.totalTheta rho theta - L.lamE * rho * pDeriv2 C.eFn rho theta := rfl

/-- Definitional unfolding of `eulerCoeffDxRho`. -/
theorem eulerCoeffDxRho_def (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (j : Fin 3) :
    eulerCoeffDxRho rho theta v C L j =
      C.sTotalFn rho theta * v j + rho * C.totalRho rho theta * v j +
        pDeriv1 (fun r th ↦ C.phiFn r th j) rho theta -
        L.lamRho * v j - (∑ i : Fin 3, L.lamV i * v i) * v j -
        L.lamV j * pDeriv1 C.pFn rho theta -
        L.lamE * (((1 / 2 : ℝ) * ‖v‖ ^ 2 + C.eFn rho theta +
          rho * pDeriv1 C.eFn rho theta) * v j + pDeriv1 C.pFn rho theta * v j) :=
  rfl

/-- Definitional unfolding of `eulerCoeffDxTheta`. -/
theorem eulerCoeffDxTheta_def (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (j : Fin 3) :
    eulerCoeffDxTheta rho theta v C L j =
      rho * C.totalTheta rho theta * v j + pDeriv2 (fun r th ↦ C.phiFn r th j) rho theta -
        L.lamV j * pDeriv2 C.pFn rho theta -
        L.lamE * (rho * pDeriv2 C.eFn rho theta * v j + pDeriv2 C.pFn rho theta * v j) :=
  rfl

/-- Definitional unfolding of `eulerCoeffStrain`. -/
theorem eulerCoeffStrain_def (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (i j : Fin 3) :
    eulerCoeffStrain rho theta v C L i j =
      rho * C.sTotalFn rho theta * kronecker i j - L.lamRho * rho * kronecker i j -
        L.lamV i * rho * v j - (∑ k : Fin 3, L.lamV k * rho * v k) * kronecker i j -
        L.lamE * rho * v i * v j -
        L.lamE * ((1 / 2 : ℝ) * rho * ‖v‖ ^ 2 + rho * C.eFn rho theta) * kronecker i j -
        L.lamE * C.pFn rho theta * kronecker i j :=
  rfl

/-- Definitional unfolding of `eulerCoeffVorticity`. -/
theorem eulerCoeffVorticity_def (rho : ℝ) (v : Vec3) (L : EulerMultipliers) (i j : Fin 3) :
    eulerCoeffVorticity rho v L i j = -(L.lamV i) * rho * v j - L.lamE * rho * v i * v j := rfl

/-- Right-hand side of `\eqref{ExtEnropyInequality-Euler}` evaluated on process-direction
components `(dtRho, dtV, dtTheta, dxRho, dxTheta, D, W)`. -/
def eulerExtendedProcessForm (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (dtRho : ℝ) (dtV : Fin 3 → ℝ) (dtTheta : ℝ)
    (dxRho dxTheta : Fin 3 → ℝ) (D W : Mat3) : ℝ :=
  dtRho * eulerCoeffDtRho rho theta v C L +
    (∑ i : Fin 3, dtV i * eulerCoeffDtV rho v L i) +
    dtTheta * eulerCoeffDtTheta rho theta C L +
    (∑ j : Fin 3, dxRho j * eulerCoeffDxRho rho theta v C L j) +
    (∑ j : Fin 3, dxTheta j * eulerCoeffDxTheta rho theta v C L j) +
    (∑ i : Fin 3, ∑ j : Fin 3, D i j * eulerCoeffStrain rho theta v C L i j) +
    (∑ i : Fin 3, ∑ j : Fin 3, W i j * eulerCoeffVorticity rho v L i j)

/-- Definitional unfolding of `eulerExtendedProcessForm`. -/
theorem eulerExtendedProcessForm_def (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) (dtRho : ℝ) (dtV : Fin 3 → ℝ) (dtTheta : ℝ)
    (dxRho dxTheta : Fin 3 → ℝ) (D W : Mat3) :
    eulerExtendedProcessForm rho theta v C L dtRho dtV dtTheta dxRho dxTheta D W =
      dtRho * eulerCoeffDtRho rho theta v C L +
        (∑ i : Fin 3, dtV i * eulerCoeffDtV rho v L i) +
        dtTheta * eulerCoeffDtTheta rho theta C L +
        (∑ j : Fin 3, dxRho j * eulerCoeffDxRho rho theta v C L j) +
        (∑ j : Fin 3, dxTheta j * eulerCoeffDxTheta rho theta v C L j) +
        (∑ i : Fin 3, ∑ j : Fin 3, D i j * eulerCoeffStrain rho theta v C L i j) +
        (∑ i : Fin 3, ∑ j : Fin 3, W i j * eulerCoeffVorticity rho v L i j) :=
  rfl

private theorem dt_vec3_norm_sq {v : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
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

private theorem dx_vec3_norm_sq (j : Fin 3) {v : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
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

/-- Identity `\eqref{ExtEnropyInequality-Euler}`: at a smooth spacetime point, the Euler extended
entropy balance equals `eulerExtendedProcessForm` evaluated on the field derivatives. -/
theorem eulerExtendedEntropyLHS_eq_processForm (F : ThermoFluidFields) (C : EulerConstitutive)
    (L : EulerMultipliers) {t : ℝ} {x : Vec3} (hdiff : EulerFieldsDiffAt F C t x) :
    eulerExtendedEntropyLHS F C L t x =
      eulerExtendedProcessForm (F.rho t x) (F.theta t x) (F.v t x) C L
        (dt F.rho t x) (fun i ↦ dt (fun τ y ↦ F.v τ y i) t x) (dt F.theta t x)
        (fun j ↦ dx j F.rho t x) (fun j ↦ dx j F.theta t x)
        (strainRate F.v t x) (vorticity F.v t x) := by
  rcases (eulerFieldsDiffAt_iff F C t x).mp hdiff with
    ⟨ht_rho, ht_th, ht_v, hx_rho, hx_th, hx_v, he_diff, hs_diff, hp_diff, hphi_diff⟩
  have hcurve_t : HasDerivAt (fun τ ↦ (F.rho τ x, F.theta τ x))
      (deriv (fun τ ↦ F.rho τ x) t, deriv (fun τ ↦ F.theta τ x) t) t :=
    HasDerivAt.prodMk ht_rho.hasDerivAt ht_th.hasDerivAt
  have hp_x_map : HasFDerivAt (fun y ↦ (F.rho t y, F.theta t y))
      ((fderiv ℝ (F.rho t) x).prod (fderiv ℝ (F.theta t) x)) x :=
    hx_rho.hasFDerivAt.prodMk hx_th.hasFDerivAt
  have he_t : DifferentiableAt ℝ (fun τ ↦ eulerEField F C τ x) t := by
    simpa only [Function.comp_def, eulerEField_def] using
      (he_diff.hasFDerivAt.comp_hasDerivAt t hcurve_t).differentiableAt
  have hs_t : DifferentiableAt ℝ (fun τ ↦ eulerSField F C τ x) t := by
    simpa only [Function.comp_def, eulerSField_def] using
      ((euler_sTotalFn_diffAt C he_diff hs_diff).hasFDerivAt.comp_hasDerivAt t
        hcurve_t).differentiableAt
  have he_x : DifferentiableAt ℝ (eulerEField F C t) x := by
    change DifferentiableAt ℝ (fun y ↦ eulerEField F C t y) x
    simpa only [Function.comp_def, eulerEField_def] using
      (he_diff.hasFDerivAt.comp x hp_x_map).differentiableAt
  have hs_x : DifferentiableAt ℝ (eulerSField F C t) x := by
    change DifferentiableAt ℝ (fun y ↦ eulerSField F C t y) x
    simpa only [Function.comp_def, eulerSField_def] using
      ((euler_sTotalFn_diffAt C he_diff hs_diff).hasFDerivAt.comp x hp_x_map).differentiableAt
  have hp_x : DifferentiableAt ℝ (fun y ↦ C.pFn (F.rho t y) (F.theta t y)) x := by
    simpa only [Function.comp_def] using (hp_diff.hasFDerivAt.comp x hp_x_map).differentiableAt
  have hnorm_t : DifferentiableAt ℝ (fun τ ↦ ‖F.v τ x‖ ^ 2) t := by
    have : (fun τ ↦ ‖F.v τ x‖ ^ 2) = fun τ ↦ ∑ i : Fin 3, F.v τ x i ^ 2 := by
      ext τ; exact vec3_norm_sq_eq_sum (F.v τ x)
    rw [this]
    exact DifferentiableAt.fun_sum fun i _ ↦ (ht_v i).pow 2
  have hnorm_x : DifferentiableAt ℝ (fun y ↦ ‖F.v t y‖ ^ 2) x := by
    have : (fun y ↦ ‖F.v t y‖ ^ 2) = fun y ↦ ∑ i : Fin 3, F.v t y i ^ 2 := by
      ext y; exact vec3_norm_sq_eq_sum (F.v t y)
    rw [this]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hx_v i).pow 2
  have hphi_x : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ eulerPhiField F C t y j) x := by
    intro j
    simpa only [Function.comp_def, eulerPhiField_def] using
      ((hphi_diff j).hasFDerivAt.comp x hp_x_map).differentiableAt
  have hT_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ eulerTField F C t y i j) x := by
    intro i j
    have : (fun y ↦ eulerTField F C t y i j) =
        fun y ↦ (-kronecker i j) * C.pFn (F.rho t y) (F.theta t y) := by
      ext y; rw [eulerTField_def, eulerStressFn_apply]; ring
    rw [this]
    exact (differentiableAt_const _).mul hp_x
  have hdt_rs : dt (fun τ y ↦ F.rho τ y * eulerSField F C τ y) t x =
      dt F.rho t x * eulerSField F C t x + F.rho t x * dt (eulerSField F C) t x :=
    dt_mul ht_rho hs_t
  have hdx_rsv : ∀ j : Fin 3,
      dx j (fun τ y ↦ F.rho τ y * eulerSField F C τ y * F.v τ y j +
          eulerPhiField F C τ y j) t x =
        (dx j F.rho t x * eulerSField F C t x + F.rho t x * dx j (eulerSField F C) t x) *
          F.v t x j + F.rho t x * eulerSField F C t x * dx j (fun τ y ↦ F.v τ y j) t x +
          dx j (fun τ y ↦ eulerPhiField F C τ y j) t x := by
    intro j
    have h1 := dx_add j (f := fun τ y ↦ F.rho τ y * eulerSField F C τ y * F.v τ y j)
      (g := fun τ y ↦ eulerPhiField F C τ y j) ((hx_rho.mul hs_x).mul (hx_v j)) (hphi_x j)
    have h2 := dx_mul j (f := fun τ y ↦ F.rho τ y * eulerSField F C τ y)
      (g := fun τ y ↦ F.v τ y j) (hx_rho.mul hs_x) (hx_v j)
    have h3 := dx_mul j (f := F.rho) (g := eulerSField F C) hx_rho hs_x
    rw [h1, h2, h3]
  have hmass : massBalanceLHS F.rho F.v t x =
      dt F.rho t x + ∑ j : Fin 3,
        (dx j F.rho t x * F.v t x j + F.rho t x * dx j (fun τ y ↦ F.v τ y j) t x) := by
    rw [massBalanceLHS_def, spatialDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun τ y ↦ (F.rho τ y • F.v τ y) j) = fun τ y ↦ F.rho τ y * F.v τ y j := rfl
    rw [heq, dx_mul j hx_rho (hx_v j)]
  have hmom : ∀ i : Fin 3, momentumBalanceLHS F.rho F.v (eulerTField F C) t x i =
      dt F.rho t x * F.v t x i + F.rho t x * dt (fun τ y ↦ F.v τ y i) t x +
        ∑ j : Fin 3,
          ((dx j F.rho t x * F.v t x i + F.rho t x * dx j (fun τ y ↦ F.v τ y i) t x) *
            F.v t x j + F.rho t x * F.v t x i * dx j (fun τ y ↦ F.v τ y j) t x -
            dx j (fun τ y ↦ eulerTField F C τ y i j) t x) := by
    intro i
    rw [momentumBalanceLHS_def, dt_mul ht_rho (ht_v i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := dx_sub j (f := fun τ y ↦ F.rho τ y * F.v τ y i * F.v τ y j)
      (g := fun τ y ↦ eulerTField F C τ y i j) ((hx_rho.mul (hx_v i)).mul (hx_v j)) (hT_x i j)
    have h2 := dx_mul j (f := fun τ y ↦ F.rho τ y * F.v τ y i)
      (g := fun τ y ↦ F.v τ y j) (hx_rho.mul (hx_v i)) (hx_v j)
    have h3 := dx_mul j (f := F.rho) (g := fun τ y ↦ F.v τ y i) hx_rho (hx_v i)
    rw [h1, h2, h3]
  have hene_t :
      dt (fun τ y ↦ (1 / 2 : ℝ) * F.rho τ y * ‖F.v τ y‖ ^ 2 +
          F.rho τ y * eulerEField F C τ y) t x =
        ((1 / 2 : ℝ) * dt F.rho t x * ‖F.v t x‖ ^ 2 +
          (1 / 2 : ℝ) * F.rho t x * dt (fun τ y ↦ ‖F.v τ y‖ ^ 2) t x) +
          (dt F.rho t x * eulerEField F C t x + F.rho t x * dt (eulerEField F C) t x) := by
    have hA : DifferentiableAt ℝ (fun τ ↦ (1 / 2 : ℝ) * F.rho τ x * ‖F.v τ x‖ ^ 2) t :=
      ((differentiableAt_const _).mul ht_rho).mul hnorm_t
    have hB : DifferentiableAt ℝ (fun τ ↦ F.rho τ x * eulerEField F C τ x) t :=
      ht_rho.mul he_t
    rw [dt_add hA hB, dt_mul ((differentiableAt_const _).mul ht_rho) hnorm_t,
      dt_const_mul (1 / 2 : ℝ) ht_rho, dt_mul ht_rho he_t]
  have hene_x :
      ∑ j : Fin 3, dx j (fun τ y ↦
          ((1 / 2 : ℝ) * F.rho τ y * ‖F.v τ y‖ ^ 2 + F.rho τ y * eulerEField F C τ y) *
            F.v τ y j - (∑ i : Fin 3, eulerTField F C τ y i j * F.v τ y i) +
            eulerQField F C τ y j) t x =
        ∑ j : Fin 3,
          ((((1 / 2 : ℝ) * dx j F.rho t x * ‖F.v t x‖ ^ 2 +
              (1 / 2 : ℝ) * F.rho t x * dx j (fun τ y ↦ ‖F.v τ y‖ ^ 2) t x) +
              (dx j F.rho t x * eulerEField F C t x + F.rho t x * dx j (eulerEField F C) t x)) *
              F.v t x j +
            ((1 / 2 : ℝ) * F.rho t x * ‖F.v t x‖ ^ 2 + F.rho t x * eulerEField F C t x) *
              dx j (fun τ y ↦ F.v τ y j) t x -
            ∑ i : Fin 3, (dx j (fun τ y ↦ eulerTField F C τ y i j) t x * F.v t x i +
              eulerTField F C t x i j * dx j (fun τ y ↦ F.v τ y i) t x)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq0 : ∀ τ y, eulerQField F C τ y j = 0 := by
      intro τ y; simp only [eulerQField_def, eulerHeatFluxFn_eq, PiLp.zero_apply]
    have hrew : (fun τ y ↦
        ((1 / 2 : ℝ) * F.rho τ y * ‖F.v τ y‖ ^ 2 + F.rho τ y * eulerEField F C τ y) *
          F.v τ y j - (∑ i : Fin 3, eulerTField F C τ y i j * F.v τ y i) +
          eulerQField F C τ y j) =
        fun τ y ↦
          ((1 / 2 : ℝ) * F.rho τ y * ‖F.v τ y‖ ^ 2 + F.rho τ y * eulerEField F C τ y) *
            F.v τ y j - (∑ i : Fin 3, eulerTField F C τ y i j * F.v τ y i) := by
      ext τ y; rw [hq0 τ y, add_zero]
    rw [hrew]
    have hK_x : DifferentiableAt ℝ
        (fun y ↦ (1 / 2 : ℝ) * F.rho t y * ‖F.v t y‖ ^ 2 + F.rho t y * eulerEField F C t y) x :=
      (((differentiableAt_const _).mul hx_rho).mul hnorm_x).add (hx_rho.mul he_x)
    have hP_x : DifferentiableAt ℝ
        (fun y ↦ ∑ i : Fin 3, eulerTField F C t y i j * F.v t y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦ (hT_x i j).mul (hx_v i)
    rw [dx_sub j (hK_x.mul (hx_v j)) hP_x, dx_mul j hK_x (hx_v j),
      dx_add j (((differentiableAt_const _).mul hx_rho).mul hnorm_x) (hx_rho.mul he_x),
      dx_mul j ((differentiableAt_const _).mul hx_rho) hnorm_x,
      dx_const_mul j (1 / 2 : ℝ) hx_rho, dx_mul j hx_rho he_x,
      dx_sum Finset.univ j fun i _ ↦ (hT_x i j).mul (hx_v i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact dx_mul j (hT_x i j) (hx_v i)
  rw [eulerExtendedEntropyLHS_def, entropyBalanceLHS_def, hdt_rs]
  simp_rw [hdx_rsv]
  rw [hmass]
  simp_rw [hmom]
  rw [energyBalanceLHS_def, hene_t, hene_x]
  have hdt_s := dt_eulerSField ht_rho ht_th he_diff hs_diff
  have hdx_s : ∀ j : Fin 3, dx j (eulerSField F C) t x =
      C.totalRho (F.rho t x) (F.theta t x) * dx j F.rho t x +
        C.totalTheta (F.rho t x) (F.theta t x) * dx j F.theta t x :=
    fun j ↦ dx_eulerSField j hx_rho hx_th he_diff hs_diff
  have hdt_e : dt (eulerEField F C) t x =
      pDeriv1 C.eFn (F.rho t x) (F.theta t x) * dt F.rho t x +
        pDeriv2 C.eFn (F.rho t x) (F.theta t x) * dt F.theta t x := by
    have heq : eulerEField F C = fun τ y ↦ C.eFn (F.rho τ y) (F.theta τ y) :=
      funext fun τ ↦ funext fun y ↦ eulerEField_def F C τ y
    rw [heq]
    exact dt_pair_comp he_diff ht_rho ht_th
  have hdx_e : ∀ j : Fin 3, dx j (eulerEField F C) t x =
      pDeriv1 C.eFn (F.rho t x) (F.theta t x) * dx j F.rho t x +
        pDeriv2 C.eFn (F.rho t x) (F.theta t x) * dx j F.theta t x := by
    intro j
    have heq : eulerEField F C = fun τ y ↦ C.eFn (F.rho τ y) (F.theta τ y) :=
      funext fun τ ↦ funext fun y ↦ eulerEField_def F C τ y
    rw [heq]
    exact dx_pair_comp j he_diff hx_rho hx_th
  have hdt_v2 := dt_vec3_norm_sq ht_v
  have hdx_v2 : ∀ j : Fin 3, dx j (fun τ y ↦ ‖F.v τ y‖ ^ 2) t x =
      2 * ∑ i : Fin 3, F.v t x i * dx j (fun τ y ↦ F.v τ y i) t x :=
    fun j ↦ dx_vec3_norm_sq j hx_v
  have hdiv_phi := div_eulerPhiField hx_rho hx_th hphi_diff
  have hdiv_T : ∀ i : Fin 3, ∑ j : Fin 3, dx j (fun τ y ↦ eulerTField F C τ y i j) t x =
      -(pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx i F.rho t x +
          pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx i F.theta t x) :=
    fun i ↦ div_eulerTField i hx_rho hx_th hp_diff
  have hT_v_sum :
      ∑ j : Fin 3, ∑ i : Fin 3, eulerTField F C t x i j * dx j (fun τ y ↦ F.v τ y i) t x =
        -(C.pFn (F.rho t x) (F.theta t x)) * matTrace (strainRate F.v t x) := by
    have := eulerT_contract_velGrad F C t x
    simpa only [velGrad_apply] using this
  have hdivT_v_sum :
      ∑ j : Fin 3, ∑ i : Fin 3,
          dx j (fun τ y ↦ eulerTField F C τ y i j) t x * F.v t x i =
        ∑ i : Fin 3,
          (-(pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx i F.rho t x +
            pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx i F.theta t x)) * F.v t x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hdiv_T i]
  have hdv_split : ∀ i j : Fin 3,
      dx j (fun τ y ↦ F.v τ y i) t x = strainRate F.v t x i j + vorticity F.v t x i j := by
    intro i j
    have := congrFun (congrFun (velGrad_eq_strainRate_add_vorticity F.v t x) i) j
    simpa only [velGrad_apply, Pi.add_apply] using this
  simp only [eulerExtendedProcessForm_def, eulerCoeffDtRho_def, eulerCoeffDtV_def,
    eulerCoeffDtTheta_def, eulerCoeffDxRho_def, eulerCoeffDxTheta_def,
    eulerCoeffStrain_def, eulerCoeffVorticity_def,
    eulerSField_def, eulerEField_def, matTrace_def] at hdt_s hdx_s hdt_e hdx_e hT_v_sum ⊢
  rw [hdt_s, hdt_e, hdt_v2]
  simp_rw [hdx_s, hdx_e, hdx_v2]
  have hphi_split :
      ∑ j : Fin 3, ((dx j F.rho t x * C.sTotalFn (F.rho t x) (F.theta t x) +
          F.rho t x * (C.totalRho (F.rho t x) (F.theta t x) * dx j F.rho t x +
            C.totalTheta (F.rho t x) (F.theta t x) * dx j F.theta t x)) * F.v t x j +
          F.rho t x * C.sTotalFn (F.rho t x) (F.theta t x) * dx j (fun τ y ↦ F.v τ y j) t x +
          dx j (fun τ y ↦ eulerPhiField F C τ y j) t x) =
        ∑ j : Fin 3, ((dx j F.rho t x * C.sTotalFn (F.rho t x) (F.theta t x) +
          F.rho t x * (C.totalRho (F.rho t x) (F.theta t x) * dx j F.rho t x +
            C.totalTheta (F.rho t x) (F.theta t x) * dx j F.theta t x)) * F.v t x j +
          F.rho t x * C.sTotalFn (F.rho t x) (F.theta t x) * dx j (fun τ y ↦ F.v τ y j) t x) +
          ∑ j : Fin 3, dx j (fun τ y ↦ eulerPhiField F C τ y j) t x := by
    simp only [Finset.sum_add_distrib]
  rw [hphi_split, hdiv_phi]
  have hmom_sum :
      ∑ i : Fin 3, L.lamV i * (dt F.rho t x * F.v t x i +
          F.rho t x * dt (fun τ y ↦ F.v τ y i) t x +
          ∑ j : Fin 3, ((dx j F.rho t x * F.v t x i +
            F.rho t x * dx j (fun τ y ↦ F.v τ y i) t x) * F.v t x j +
            F.rho t x * F.v t x i * dx j (fun τ y ↦ F.v τ y j) t x -
            dx j (fun τ y ↦ eulerTField F C τ y i j) t x)) =
        ∑ i : Fin 3, L.lamV i * (dt F.rho t x * F.v t x i +
          F.rho t x * dt (fun τ y ↦ F.v τ y i) t x +
          ∑ j : Fin 3, ((dx j F.rho t x * F.v t x i +
            F.rho t x * dx j (fun τ y ↦ F.v τ y i) t x) * F.v t x j +
            F.rho t x * F.v t x i * dx j (fun τ y ↦ F.v τ y j) t x)) +
          ∑ i : Fin 3, L.lamV i *
            (pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx i F.rho t x +
              pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx i F.theta t x) := by
    have h0 := hdiv_T 0
    have h1 := hdiv_T 1
    have h2 := hdiv_T 2
    simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination -(L.lamV 0) * h0 - L.lamV 1 * h1 - L.lamV 2 * h2
  rw [hmom_sum]
  have hene_sum :
      ∑ j : Fin 3, ((((1 / 2 : ℝ) * dx j F.rho t x * ‖F.v t x‖ ^ 2 +
            (1 / 2 : ℝ) * F.rho t x *
              (2 * ∑ i : Fin 3, F.v t x i * dx j (fun τ y ↦ F.v τ y i) t x)) +
            (dx j F.rho t x * C.eFn (F.rho t x) (F.theta t x) +
              F.rho t x * (pDeriv1 C.eFn (F.rho t x) (F.theta t x) * dx j F.rho t x +
                pDeriv2 C.eFn (F.rho t x) (F.theta t x) * dx j F.theta t x))) * F.v t x j +
            ((1 / 2 : ℝ) * F.rho t x * ‖F.v t x‖ ^ 2 +
              F.rho t x * C.eFn (F.rho t x) (F.theta t x)) * dx j (fun τ y ↦ F.v τ y j) t x -
            ∑ i : Fin 3, (dx j (fun τ y ↦ eulerTField F C τ y i j) t x * F.v t x i +
              eulerTField F C t x i j * dx j (fun τ y ↦ F.v τ y i) t x)) =
        ∑ j : Fin 3, ((((1 / 2 : ℝ) * dx j F.rho t x * ‖F.v t x‖ ^ 2 +
            (1 / 2 : ℝ) * F.rho t x *
              (2 * ∑ i : Fin 3, F.v t x i * dx j (fun τ y ↦ F.v τ y i) t x)) +
            (dx j F.rho t x * C.eFn (F.rho t x) (F.theta t x) +
              F.rho t x * (pDeriv1 C.eFn (F.rho t x) (F.theta t x) * dx j F.rho t x +
                pDeriv2 C.eFn (F.rho t x) (F.theta t x) * dx j F.theta t x))) * F.v t x j +
            ((1 / 2 : ℝ) * F.rho t x * ‖F.v t x‖ ^ 2 +
              F.rho t x * C.eFn (F.rho t x) (F.theta t x)) * dx j (fun τ y ↦ F.v τ y j) t x) +
          ∑ i : Fin 3, (pDeriv1 C.pFn (F.rho t x) (F.theta t x) * dx i F.rho t x +
            pDeriv2 C.pFn (F.rho t x) (F.theta t x) * dx i F.theta t x) * F.v t x i +
          C.pFn (F.rho t x) (F.theta t x) * ∑ k : Fin 3, strainRate F.v t x k k := by
    have h1 := hdivT_v_sum
    have h2 := hT_v_sum
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination -h1 - h2
  rw [hene_sum]
  simp only [hdv_split]
  simp only [Fin.sum_univ_three, kronecker_def, strainRate_apply, vorticity_apply]
  norm_num
  ring

/-! ### Extraction of Liu equations via `liu_unconstrained_iff` -/

private theorem euler_eq_zero_of_unconstrained_coord
    (f : ℝ → ℝ) (c : ℝ) (hf : ∀ t : ℝ, f t = c * t) (hnonneg : ∀ t : ℝ, 0 ≤ f t) :
    c = 0 := by
  have hall : ∀ X : Fin 1 → ℝ, 0 ≤ (fun _ ↦ c) ⬝ᵥ X + 0 := by
    intro X
    have hdot : (fun _ : Fin 1 ↦ c) ⬝ᵥ X + 0 = c * X 0 := by
      simp [dotProduct]
    rw [hdot, ← hf (X 0)]
    exact hnonneg (X 0)
  exact congrFun ((liu_unconstrained_iff (fun _ : Fin 1 ↦ c) 0).mp hall).1 0

/-- Equivalence between unconstrained nonnegativity of `eulerExtendedProcessForm` and vanishing
of the process-direction coefficients (`\eqref{Trho Ojlerovi fluidi}`–`\eqref{Wij Ojlerovi
fluidi}`). Here `D + W` spans all of $\mathbb{R}^{3\times 3}$, forcing both symmetric and skew
parts. -/
theorem euler_liu_conditions_iff (rho theta : ℝ) (v : Vec3) (C : EulerConstitutive)
    (L : EulerMultipliers) :
    (∀ dtRho dtTheta : ℝ, ∀ dtV dxRho dxTheta : Fin 3 → ℝ, ∀ D W : Mat3,
      IsSymmetricMat D → IsSkewMat W →
      0 ≤ eulerExtendedProcessForm rho theta v C L dtRho dtV dtTheta dxRho dxTheta D W) ↔
      eulerCoeffDtRho rho theta v C L = 0 ∧
        (∀ i : Fin 3, eulerCoeffDtV rho v L i = 0) ∧
        eulerCoeffDtTheta rho theta C L = 0 ∧
        (∀ j : Fin 3, eulerCoeffDxRho rho theta v C L j = 0) ∧
        (∀ j : Fin 3, eulerCoeffDxTheta rho theta v C L j = 0) ∧
        (∀ i j : Fin 3,
          eulerCoeffStrain rho theta v C L i j +
            eulerCoeffStrain rho theta v C L j i = 0) ∧
        (∀ i j : Fin 3,
          eulerCoeffVorticity rho v L i j - eulerCoeffVorticity rho v L j i = 0) := by
  constructor
  · intro h
    have h0_sym : IsSymmetricMat (0 : Mat3) := fun _ _ ↦ rfl
    have h0_skew : IsSkewMat (0 : Mat3) := fun _ _ ↦ by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L t 0 0 0 0 0 0) _
        (fun t ↦ by simp [eulerExtendedProcessForm_def]; ring)
        (fun t ↦ h t 0 0 0 0 0 0 h0_sym h0_skew)
    · intro i
      refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 (Pi.single i t) 0 0 0 0 0) _
        (fun t ↦ by simp [eulerExtendedProcessForm_def, Pi.single_apply]; ring)
        (fun t ↦ h 0 0 (Pi.single i t) 0 0 0 0 h0_sym h0_skew)
    · refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 0 t 0 0 0 0) _
        (fun t ↦ by simp [eulerExtendedProcessForm_def]; ring)
        (fun t ↦ h 0 t 0 0 0 0 0 h0_sym h0_skew)
    · intro j
      refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 0 0 (Pi.single j t) 0 0 0) _
        (fun t ↦ by simp [eulerExtendedProcessForm_def, Pi.single_apply]; ring)
        (fun t ↦ h 0 0 0 (Pi.single j t) 0 0 0 h0_sym h0_skew)
    · intro j
      refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 0 0 0 (Pi.single j t) 0 0) _
        (fun t ↦ by simp [eulerExtendedProcessForm_def, Pi.single_apply]; ring)
        (fun t ↦ h 0 0 0 0 (Pi.single j t) 0 0 h0_sym h0_skew)
    · intro i j
      let D : ℝ → Mat3 := fun t a b ↦ t * (matBasis i j a b + matBasis j i a b)
      have hD_sym : ∀ t, IsSymmetricMat (D t) := fun t a b ↦ by
        simp only [D, matBasis_apply]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
      refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 0 0 0 0 (D t) 0) _
        (fun t ↦ by
          simp only [eulerExtendedProcessForm_def, D, matBasis_apply]
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 (D t) 0 (hD_sym t) h0_skew)
    · intro i j
      let W : ℝ → Mat3 := fun t a b ↦ t * (matBasis i j a b - matBasis j i a b)
      have hW_skew : ∀ t, IsSkewMat (W t) := fun t a b ↦ by
        simp only [W, matBasis_apply]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
      refine euler_eq_zero_of_unconstrained_coord
        (fun t ↦ eulerExtendedProcessForm rho theta v C L 0 0 0 0 0 0 (W t)) _
        (fun t ↦ by
          simp only [eulerExtendedProcessForm_def, W, matBasis_apply]
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring)
        (fun t ↦ h 0 0 0 0 0 0 (W t) h0_sym (hW_skew t))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ dtRho dtTheta dtV dxRho dxTheta D W hD hW
    have hD_zero : ∑ i : Fin 3, ∑ j : Fin 3, D i j * eulerCoeffStrain rho theta v C L i j = 0 := by
      simp only [Fin.sum_univ_three]
      have hd01 := hD 0 1
      have hd02 := hD 0 2
      have hd12 := hD 1 2
      have hs00 : eulerCoeffStrain rho theta v C L 0 0 = 0 := by linarith [h6 0 0]
      have hs11 : eulerCoeffStrain rho theta v C L 1 1 = 0 := by linarith [h6 1 1]
      have hs22 : eulerCoeffStrain rho theta v C L 2 2 = 0 := by linarith [h6 2 2]
      have hs01 := h6 0 1
      have hs02 := h6 0 2
      have hs12 := h6 1 2
      rw [hd01, hd02, hd12, hs00, hs11, hs22]
      linear_combination (D 1 0) * hs01 + (D 2 0) * hs02 + (D 2 1) * hs12
    have hW_zero : ∑ i : Fin 3, ∑ j : Fin 3, W i j * eulerCoeffVorticity rho v L i j = 0 := by
      simp only [Fin.sum_univ_three]
      have hw00 : W 0 0 = 0 := by linarith [hW 0 0]
      have hw11 : W 1 1 = 0 := by linarith [hW 1 1]
      have hw22 : W 2 2 = 0 := by linarith [hW 2 2]
      have hw01 := hW 0 1
      have hw02 := hW 0 2
      have hw12 := hW 1 2
      have ha01 := h7 0 1
      have ha02 := h7 0 2
      have ha12 := h7 1 2
      rw [hw00, hw11, hw22, hw01, hw02, hw12]
      linear_combination -(W 1 0) * ha01 - (W 2 0) * ha02 - (W 2 1) * ha12
    rw [eulerExtendedProcessForm_def, h1, h3, hD_zero, hW_zero]
    simp only [h2, h4, h5, mul_zero, Finset.sum_const_zero, add_zero, le_refl]

/-! ### Multipliers, entropy flux, and entropy production (Sections 3.4–3.5) -/

/-- Lemma 3.1: preliminary expressions
`\eqref{modifikovana Trho Ojlerovi fluidi}` and `\eqref{Tv_i' Ojlerovi fluidi}` for
$\Lambda^\rho$ and $\Lambda^{v_i}$ in terms of $\Lambda^e$. -/
theorem euler_multipliers_prelim {rho theta : ℝ} {v : Vec3} {C : EulerConstitutive}
    {L : EulerMultipliers} (hrho : rho ≠ 0)
    (hTrho : eulerCoeffDtRho rho theta v C L = 0)
    (hTv : ∀ i : Fin 3, eulerCoeffDtV rho v L i = 0) :
    L.lamRho = C.sTotalFn rho theta + rho * C.totalRho rho theta +
        (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 - L.lamE * C.eFn rho theta -
        L.lamE * rho * pDeriv1 C.eFn rho theta ∧
      ∀ i : Fin 3, L.lamV i = -(L.lamE) * v i := by
  have hvi : ∀ i : Fin 3, L.lamV i = -(L.lamE) * v i := by
    intro i
    have hi := hTv i
    rw [eulerCoeffDtV_def] at hi
    have hmul : (L.lamV i + L.lamE * v i) * rho = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hzero | hrho0
    · linarith
    · exact absurd hrho0 hrho
  refine ⟨?_, hvi⟩
  rw [eulerCoeffDtRho_def] at hTrho
  have hdot : ∑ i : Fin 3, L.lamV i * v i = -(L.lamE) * ‖v‖ ^ 2 := by
    rw [vec3_norm_sq_eq_sum]
    simp only [hvi, Fin.sum_univ_three]
    ring
  rw [hdot] at hTrho
  linarith

/-- Theorem 3.1: determination of the energy multiplier
$\Lambda^e = 1 / \theta$ (`\eqref{mnozitelj Lambda-e Ojlerovi fluidi}`). -/
theorem euler_lamE_eq_inv_theta {rho theta : ℝ} {C : EulerConstitutive} {L : EulerMultipliers}
    (hrho : rho ≠ 0) (he_theta : pDeriv2 C.eFn rho theta ≠ 0)
    (hthermo : EulerThermoRelations C rho theta)
    (hTtheta : eulerCoeffDtTheta rho theta C L = 0) :
    L.lamE = 1 / theta := by
  rw [eulerCoeffDtTheta_def, eulerTotalTheta_def] at hTtheta
  rw [eulerThermoRelations_iff] at hthermo
  have hmul : rho * ((pDeriv1 C.sBaseFn (C.eFn rho theta) rho - L.lamE) *
      pDeriv2 C.eFn rho theta) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hrho0 | hprod0
  · exact absurd hrho0 hrho
  · rcases mul_eq_zero.mp hprod0 with hdiff | he0
    · have hs_eq : pDeriv1 C.sBaseFn (C.eFn rho theta) rho = L.lamE := sub_eq_zero.mp hdiff
      rw [← hs_eq, hthermo.1]
    · exact absurd he0 he_theta

/-- Corollary 3.1: explicit formulas
`\eqref{mnozitelj Lambda-rho Ojlerovi fluidi}` and `\eqref{mnozitelj Lambda-vi Ojlerovi fluidi}`
for $\Lambda^\rho$ and $\Lambda^{v_i}$. -/
theorem euler_multipliers_explicit {rho theta : ℝ} {v : Vec3} {C : EulerConstitutive}
    {L : EulerMultipliers} (hrho : rho ≠ 0) (htheta : theta ≠ 0)
    (he_theta : pDeriv2 C.eFn rho theta ≠ 0)
    (hthermo : EulerThermoRelations C rho theta)
    (hTrho : eulerCoeffDtRho rho theta v C L = 0)
    (hTv : ∀ i : Fin 3, eulerCoeffDtV rho v L i = 0)
    (hTtheta : eulerCoeffDtTheta rho theta C L = 0) :
    L.lamRho = -(1 / theta) * (C.eFn rho theta - theta * C.sTotalFn rho theta +
        C.pFn rho theta / rho - (1 / 2 : ℝ) * ‖v‖ ^ 2) ∧
      ∀ i : Fin 3, L.lamV i = -(v i) / theta := by
  obtain ⟨hlamRho, hlamV⟩ := euler_multipliers_prelim hrho hTrho hTv
  have hlamE := euler_lamE_eq_inv_theta hrho he_theta hthermo hTtheta
  rw [eulerThermoRelations_iff] at hthermo
  refine ⟨?_, ?_⟩
  · rw [hlamRho, hlamE, eulerTotalRho_def, hthermo.1, hthermo.2]
    field_simp [hrho, htheta]
    ring
  · intro i
    rw [hlamV i, hlamE]
    ring

/-- Corollary 3.2: substituting the explicit Euler
multipliers identically annihilates the coefficients of $D_{ij}$ (`\eqref{Dij_Ojlerovi fluidi}`)
and $W_{ij}$ (`\eqref{Wij_Ojlerovi fluidi}`). -/
theorem euler_strain_vorticity_identities {rho theta : ℝ} {v : Vec3} {C : EulerConstitutive}
    {L : EulerMultipliers} (hrho : rho ≠ 0) (htheta : theta ≠ 0)
    (hlamE : L.lamE = 1 / theta)
    (hlamRho : L.lamRho = -(1 / theta) * (C.eFn rho theta - theta * C.sTotalFn rho theta +
      C.pFn rho theta / rho - (1 / 2 : ℝ) * ‖v‖ ^ 2))
    (hlamV : ∀ i : Fin 3, L.lamV i = -(v i) / theta) :
    (∀ i j : Fin 3, eulerCoeffStrain rho theta v C L i j = 0) ∧
      (∀ i j : Fin 3, eulerCoeffVorticity rho v L i j = 0) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [eulerCoeffStrain_def, hlamE, hlamRho]
    have hdot : ∑ k : Fin 3, L.lamV k * rho * v k = -(rho / theta) * ‖v‖ ^ 2 := by
      rw [vec3_norm_sq_eq_sum]
      simp only [hlamV, Fin.sum_univ_three]
      field_simp [htheta]
      ring
    rw [hdot, hlamV i]
    field_simp [hrho, htheta]
    ring
  · rw [eulerCoeffVorticity_def, hlamV i, hlamE]
    field_simp [htheta]
    ring

/-- Lemma 3.2 (, part 1): vanishing partial derivatives
`\eqref{phi izvodi Ojler}` of the Euler entropy flux. -/
theorem euler_phi_derivs_eq_zero {rho theta : ℝ} {v : Vec3} {C : EulerConstitutive}
    {L : EulerMultipliers} (hrho : rho ≠ 0)
    (hTrho : eulerCoeffDtRho rho theta v C L = 0)
    (hTv : ∀ i : Fin 3, eulerCoeffDtV rho v L i = 0)
    (hTtheta : eulerCoeffDtTheta rho theta C L = 0)
    (hXrho : ∀ j : Fin 3, eulerCoeffDxRho rho theta v C L j = 0)
    (hXtheta : ∀ j : Fin 3, eulerCoeffDxTheta rho theta v C L j = 0) :
    ∀ j : Fin 3,
      pDeriv1 (fun r th ↦ C.phiFn r th j) rho theta = 0 ∧
        pDeriv2 (fun r th ↦ C.phiFn r th j) rho theta = 0 := by
  have hvi := (euler_multipliers_prelim hrho hTrho hTv).2
  rw [eulerCoeffDtRho_def] at hTrho
  rw [eulerCoeffDtTheta_def] at hTtheta
  intro j
  have hrj := hXrho j
  have htj := hXtheta j
  rw [eulerCoeffDxRho_def] at hrj
  rw [eulerCoeffDxTheta_def] at htj
  have hvi_j : L.lamV j + L.lamE * v j = 0 := by linarith [hvi j]
  refine ⟨?_, ?_⟩
  · linear_combination hrj - v j * hTrho + pDeriv1 C.pFn rho theta * hvi_j
  · linear_combination htj - v j * hTtheta + pDeriv2 C.pFn rho theta * hvi_j

/-- Lemma 3.2 (, part 2): since $\partial\varphi_j/\partial\rho
= \partial\varphi_j/\partial\theta = 0$ on the positive quadrant $\{(ρ, θ) \mid ρ > 0, θ > 0\}$,
`C.phiFn` is constant there (`\eqref{phi Ojler}` up to an immaterial additive constant whose
divergence vanishes). -/
theorem euler_phi_const_on_pos (C : EulerConstitutive)
    (hdiff : ∀ rho > 0, ∀ theta > 0, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.phiFn p.1 p.2 j) (rho, theta))
    (hderiv : ∀ rho > 0, ∀ theta > 0, ∀ j : Fin 3,
      pDeriv1 (fun r th ↦ C.phiFn r th j) rho theta = 0 ∧
        pDeriv2 (fun r th ↦ C.phiFn r th j) rho theta = 0) :
    ∃ c : Vec3, ∀ rho > 0, ∀ theta > 0, C.phiFn rho theta = c := by
  refine ⟨C.phiFn 1 1, fun rho hrho theta htheta ↦ ?_⟩
  ext j
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    isOpen_Ioi.prod isOpen_Ioi
  have hfd_zero : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      fderiv ℝ (fun q : ℝ × ℝ ↦ C.phiFn q.1 q.2 j) p = 0 := by
    rintro ⟨r, th⟩ ⟨hr, hth⟩
    apply ContinuousLinearMap.ext
    intro d
    rw [clm_prod_real_apply]
    obtain ⟨h1, h2⟩ := hderiv r hr th hth j
    rw [pDeriv1_def] at h1
    rw [pDeriv2_def] at h2
    simp only [h1, h2, smul_zero, add_zero, zero_apply]
  have hconv : Convex ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))
  have hd_on : DifferentiableOn ℝ (fun q : ℝ × ℝ ↦ C.phiFn q.1 q.2 j)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    fun p hp ↦ (hdiff p.1 hp.1 p.2 hp.2 j).differentiableWithinAt
  exact hconv.is_const_of_fderivWithin_eq_zero (x := (rho, theta)) (y := ((1 : ℝ), (1 : ℝ)))
    hd_on (fun p hp ↦ by
      rw [fderivWithin_of_isOpen hopen hp]
      exact hfd_zero p hp)
    ⟨Set.mem_Ioi.mpr hrho, Set.mem_Ioi.mpr htheta⟩
    ⟨Set.mem_Ioi.mpr one_pos, Set.mem_Ioi.mpr one_pos⟩

/-- Lemma 3.3: vanishing of the extended entropy
left-hand side and entropy production $\Sigma = 0$ (`\eqref{Sigma Ojlerovi fluidi}`) for Euler
fluids satisfying the conservation laws. -/
theorem euler_entropyProduction_eq_zero (F : ThermoFluidFields) (C : EulerConstitutive)
    (L : EulerMultipliers) {t : ℝ} {x : Vec3}
    (hdiff : EulerFieldsDiffAt F C t x)
    (hrho : F.rho t x ≠ 0) (htheta : F.theta t x ≠ 0)
    (he_theta : pDeriv2 C.eFn (F.rho t x) (F.theta t x) ≠ 0)
    (hthermo : EulerThermoRelations C (F.rho t x) (F.theta t x))
    (hLiu :
      ∀ dtRho dtTheta : ℝ, ∀ dtV dxRho dxTheta : Fin 3 → ℝ, ∀ D W : Mat3,
        IsSymmetricMat D → IsSkewMat W →
        0 ≤ eulerExtendedProcessForm (F.rho t x) (F.theta t x) (F.v t x) C L
          dtRho dtV dtTheta dxRho dxTheta D W)
    (hmass : massBalanceLHS F.rho F.v t x = 0)
    (hmom : ∀ i : Fin 3, momentumBalanceLHS F.rho F.v (eulerTField F C) t x i = 0)
    (hene : energyBalanceLHS F.rho F.v (eulerEField F C) (eulerTField F C)
      (eulerQField F C) t x = 0) :
    entropyBalanceLHS F.rho F.v (eulerSField F C) (eulerPhiField F C) t x = 0 := by
  obtain ⟨hTrho, hTv, hTtheta, hXrho, hXtheta, _, _⟩ :=
    (euler_liu_conditions_iff (F.rho t x) (F.theta t x) (F.v t x) C L).mp hLiu
  have hlamE := euler_lamE_eq_inv_theta hrho he_theta hthermo hTtheta
  obtain ⟨hlamRho, hlamV⟩ := euler_multipliers_explicit hrho htheta he_theta hthermo
    hTrho hTv hTtheta
  obtain ⟨hD0, hW0⟩ := euler_strain_vorticity_identities hrho htheta hlamE hlamRho hlamV
  have hLHS0 : eulerExtendedEntropyLHS F C L t x = 0 := by
    rw [eulerExtendedEntropyLHS_eq_processForm F C L hdiff, eulerExtendedProcessForm_def]
    simp only [hTrho, hTv, hTtheta, hXrho, hXtheta, hD0, hW0, mul_zero, Finset.sum_const_zero,
      add_zero]
  rw [eulerExtendedEntropyLHS_def, hmass, hene] at hLHS0
  simp only [hmom, mul_zero, Finset.sum_const_zero, sub_zero] at hLHS0
  exact hLHS0

/-! ### Gibbs relation for Euler fluids (Section 3.6) -/

/-- Euler Gibbs relation (`\eqref{Gibsova relacija Ojlerovi fluidi}`) in total-differential form:
for any tangent increment `(dRho, dTheta)`,
$\mathrm{d}s = \frac{1}{\theta} \mathrm{d}e - \frac{p}{\theta \rho^2} \mathrm{d}\rho$. -/
theorem euler_gibbs_differential (C : EulerConstitutive) {rho theta : ℝ}
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn rho theta, rho))
    (hthermo : EulerThermoRelations C rho theta) (dRho dTheta : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2) (rho, theta) (dRho, dTheta) =
      (1 / theta) * fderiv ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta) (dRho, dTheta) -
        (1 / theta) * (C.pFn rho theta / rho ^ 2) * dRho := by
  rw [clm_prod_real_apply (fderiv ℝ (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2) (rho, theta)),
    clm_prod_real_apply (fderiv ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))]
  simp only [← pDeriv1_def, ← pDeriv2_def, smul_eq_mul]
  rw [pDeriv1_eulerSTotalFn C he hs, pDeriv2_eulerSTotalFn C he hs,
    eulerTotalRho_def, eulerTotalTheta_def]
  rw [eulerThermoRelations_iff] at hthermo
  rw [hthermo.1, hthermo.2]
  ring

/-- Euler Gibbs relation (`\eqref{Gibsova relacija Ojlerovi fluidi}`) along any differentiable
path $\tau \mapsto (\rho(\tau), \theta(\tau))$. -/
theorem euler_gibbs_along_curve (C : EulerConstitutive) {r th : ℝ → ℝ} {τ : ℝ}
    (hr : DifferentiableAt ℝ r τ) (hth : DifferentiableAt ℝ th τ)
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (r τ, th τ))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn (r τ) (th τ), r τ))
    (hthermo : EulerThermoRelations C (r τ) (th τ)) :
    deriv (fun t ↦ C.sTotalFn (r t) (th t)) τ =
      (1 / th τ) * deriv (fun t ↦ C.eFn (r t) (th t)) τ -
        (1 / th τ) * (C.pFn (r τ) (th τ) / (r τ) ^ 2) * deriv r τ := by
  have hst := euler_sTotalFn_diffAt C he hs
  have hcurve : HasDerivAt (fun t ↦ (r t, th t)) (deriv r τ, deriv th τ) τ :=
    HasDerivAt.prodMk hr.hasDerivAt hth.hasDerivAt
  have hcomp_s : deriv (fun t ↦ C.sTotalFn (r t) (th t)) τ =
      fderiv ℝ (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2) (r τ, th τ) (deriv r τ, deriv th τ) := by
    simpa only [Function.comp_def] using (hst.hasFDerivAt.comp_hasDerivAt τ hcurve).deriv
  have hcomp_e : deriv (fun t ↦ C.eFn (r t) (th t)) τ =
      fderiv ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (r τ, th τ) (deriv r τ, deriv th τ) := by
    simpa only [Function.comp_def] using (he.hasFDerivAt.comp_hasDerivAt τ hcurve).deriv
  rw [hcomp_s, hcomp_e]
  exact euler_gibbs_differential C he hs hthermo (deriv r τ) (deriv th τ)

/-! ### Intended-domain non-vacuity: Ideal gas Euler fluid -/

/-- Monatomic / ideal-gas `EulerConstitutive` realization with specific heat $c_v > 0$ and
gas constant $R > 0$: $e(\rho,\theta) = c_v \theta$, $p(\rho,\theta) = R\rho\theta$,
$s(e,\rho) = c_v \ln(e/c_v) - R \ln \rho$, $\varphi = 0$. -/
def idealGasEulerConstitutive (cV R : ℝ) : EulerConstitutive where
  eFn _ theta := cV * theta
  pFn rho theta := R * rho * theta
  sBaseFn e rho := cV * Real.log (e / cV) - R * Real.log rho
  phiFn _ _ := 0

/-- Joint intended-domain non-vacuity check for Section 3: on the ideal gas realization with
positive density, temperature, specific heat, and gas constant, the thermodynamic relations,
non-degeneracy $\partial e / \partial \theta \ne 0$, explicit multipliers, and strain/vorticity
identities all hold simultaneously at a non-static point `(rho = 2, theta = 3, v ≠ 0)`. -/
theorem idealGasEulerConstitutive_nonvacuous :
    let C := idealGasEulerConstitutive 1 1
    let rho : ℝ := 2
    let theta : ℝ := 3
    let v : Vec3 := vecBasis 0
    let L : EulerMultipliers :=
      { lamRho := -(1 / theta) * (C.eFn rho theta - theta * C.sTotalFn rho theta +
          C.pFn rho theta / rho - (1 / 2 : ℝ) * ‖v‖ ^ 2)
        lamV := -(1 / theta) • v
        lamE := 1 / theta }
    rho ≠ 0 ∧ theta ≠ 0 ∧ pDeriv2 C.eFn rho theta ≠ 0 ∧
      EulerThermoRelations C rho theta ∧
      (∀ i j : Fin 3, eulerCoeffStrain rho theta v C L i j = 0) ∧
      (∀ i j : Fin 3, eulerCoeffVorticity rho v L i j = 0) := by
  intro C rho theta v L
  have hr : rho ≠ 0 := by norm_num [rho]
  have hth : theta ≠ 0 := by norm_num [theta]
  have he_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (rho, theta) := by
    have heq : (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) = Prod.snd := by
      ext p; simp [C, idealGasEulerConstitutive]
    rw [heq]
    exact hasFDerivAt_snd
  have he2 : pDeriv2 C.eFn rho theta = 1 := by
    rw [pDeriv2_def, he_fd.fderiv]; rfl
  have he2_ne : pDeriv2 C.eFn rho theta ≠ 0 := by rw [he2]; exact one_ne_zero
  have he_val : C.eFn rho theta = theta := by simp [C, idealGasEulerConstitutive]
  have hlog1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.log p.1)
      ((C.eFn rho theta)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (C.eFn rho theta, rho) :=
    (Real.hasDerivAt_log (by rw [he_val]; norm_num [theta])).comp_hasFDerivAt
      (C.eFn rho theta, rho) hasFDerivAt_fst
  have hlog2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.log p.2)
      (rho⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (C.eFn rho theta, rho) :=
    (Real.hasDerivAt_log (by norm_num [rho])).comp_hasFDerivAt
      (C.eFn rho theta, rho) hasFDerivAt_snd
  have hs_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (theta⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        rho⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (C.eFn rho theta, rho) := by
    have heq : (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) =
        fun p : ℝ × ℝ ↦ Real.log p.1 - Real.log p.2 := by
      ext p; simp [C, idealGasEulerConstitutive]
    rw [heq]
    simpa only [he_val] using hlog1.fun_sub hlog2
  have hthermo : EulerThermoRelations C rho theta := by
    rw [eulerThermoRelations_iff, pDeriv1_def, pDeriv2_def, hs_fd.fderiv]
    refine ⟨?_, ?_⟩
    · simp only [sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_one, mul_zero, sub_zero, one_div]
    · have hp_val : C.pFn rho theta = rho * theta := by
        simp [C, idealGasEulerConstitutive]
      rw [hp_val]
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_zero, mul_one, zero_sub]
      field_simp [hr, hth]
  have hlamE : L.lamE = 1 / theta := rfl
  have hlamRho : L.lamRho = -(1 / theta) * (C.eFn rho theta - theta * C.sTotalFn rho theta +
      C.pFn rho theta / rho - (1 / 2 : ℝ) * ‖v‖ ^ 2) := rfl
  have hlamV : ∀ i : Fin 3, L.lamV i = -(v i) / theta := by
    intro i
    change (-(1 / theta) • v) i = -(v i) / theta
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have hSV := euler_strain_vorticity_identities (C := C) (L := L) hr hth hlamE hlamRho hlamV
  exact ⟨hr, hth, he2_ne, hthermo, hSV.1, hSV.2⟩

end Papers.arxiv_2604_26846
