module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_26846.KortewegMultipliers
public import Papers.arxiv_2604_26846.KortewegResidual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korteweg Fluids: Equilibrium and Non-Equilibrium Constitutive Relations

Formalizes Section 4.6 ("Constitutive relations", lines 1283–1516) of *Constitutive Modelling of
Korteweg Fluids Using Liu's Method* (`arXiv:2604.26846v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_26846.kortewegEntropyFlux`,
  `Papers.arxiv_2604_26846.korteweg_entropyFlux_of_zero_divVector`,
  `Papers.arxiv_2604_26846.korteweg_entropyFlux_eq_of_zero_divVector`: entropy flux
  `\eqref{protok entropije Kortevegovi fluidi}`
  (`Proposition \ref{Prop:Protok entropije Kortevegovi fluidi}`).
- `Papers.arxiv_2604_26846.kEntropyProdReduced`,
  `Papers.arxiv_2604_26846.korteweg_finalResidualForm_eq_entropyProdReduced`: reduced entropy
  production `\eqref{produkcija entropije Sigma Kortevegovi fluidi}` after eliminating the
  divergence vector field.
- `Papers.arxiv_2604_26846.korteweg_div_lamGradRho_eq`,
  `Papers.arxiv_2604_26846.korteweg_rho_sq_totalRho_sub_eq_p_div_theta`,
  `Papers.arxiv_2604_26846.kEntropyProdFinal`,
  `Papers.arxiv_2604_26846.korteweg_entropyProd_final`: explicit entropy production
  `\eqref{produkcija entropije Sigma Kortevegovi fluidi_konacna}`
  (`Lemma \ref{Lema:Produkcija entropije-konacna}`).
- `Papers.arxiv_2604_26846.kStateEntropyProd`,
  `Papers.arxiv_2604_26846.korteweg_equilibrium_sufficient`: state-space entropy production and
  sufficient equilibrium conditions `\eqref{ravnoteza Kortevegovi fluidi}`
  (`Lemma \ref{Lema:Ravnoteza Kortevegovih fluida}`).
- `Papers.arxiv_2604_26846.kortewegEquilibriumStress`,
  `Papers.arxiv_2604_26846.kortewegEquilibriumHeatFlux`,
  `Papers.arxiv_2604_26846.korteweg_equilibrium_fluxes_of_stationarity`: equilibrium stress
  tensor `\eqref{tenzor napona equilibrium Kortevegovi fluidi}` and vanishing equilibrium heat
  flux `\eqref{toplotni protok equilibrium Kortevegovi fluidi}` from stationarity
  `\eqref{stacionarnost Kortevegovi fluidi}` (`Theorem \ref{Te:Ravnotezni protoci}`).
- `Papers.arxiv_2604_26846.kNonEquilibriumEntropyProd`,
  `Papers.arxiv_2604_26846.korteweg_nonEquilibrium_entropyProd_decomp`,
  `Papers.arxiv_2604_26846.kortewegNonEquilibriumStressCase1`,
  `Papers.arxiv_2604_26846.kortewegNonEquilibriumHeatFluxCase1`,
  `Papers.arxiv_2604_26846.kortewegNonEquilibriumStressCase2`,
  `Papers.arxiv_2604_26846.kortewegNonEquilibriumHeatFluxCase2`,
  `Papers.arxiv_2604_26846.kQuadraticEntropyProd`,
  `Papers.arxiv_2604_26846.korteweg_case1_entropyProd_eq`,
  `Papers.arxiv_2604_26846.korteweg_case1_entropyProd_nonneg`,
  `Papers.arxiv_2604_26846.korteweg_case2_entropyProd_eq`,
  `Papers.arxiv_2604_26846.korteweg_case2_entropyProd_nonneg`,
  `Papers.arxiv_2604_26846.korteweg_case1_case2_collapse`,
  `Papers.arxiv_2604_26846.korteweg_case1_case2_collapse_of_const_alpha`: non-equilibrium
  constitutive relations Cases 1 and 2 (`\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`–
  `\eqref{Konstitutivne relacije Kortevegovi fluidi-2}`), quadratic entropy production
  `\eqref{Entropijska nejednakost-konacna}`, and non-negativity
  (`Theorem \ref{Te:Neravnotezni Protoci}`).

## Source correspondence

Corresponds to Section 4.6 (lines 1283–1516) of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_26846

/-! ### Entropy flux and elimination of the divergence term
(`Proposition \ref{Prop:Protok entropije Kortevegovi fluidi}`) -/

/-- Korteweg entropy flux `\eqref{protok entropije Kortevegovi fluidi}`:
$\varphi_j = \frac{1}{\theta}(q_j + \rho \alpha(\rho,\theta)\,\rho_{,j}\,D_{kk})$. -/
def kortewegEntropyFlux (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (q : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun j ↦
    (1 / st.theta) *
      (q j + st.rho * alpha st.rho st.theta * st.gradRho j * matTrace st.strain))

/-- Definitional unfolding of `kortewegEntropyFlux`. -/
theorem kortewegEntropyFlux_def (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (q : Vec3) :
    kortewegEntropyFlux alpha st q =
      WithLp.toLp 2 (fun j ↦
        (1 / st.theta) *
          (q j + st.rho * alpha st.rho st.theta * st.gradRho j * matTrace st.strain)) := rfl

/-- Component evaluation of `kortewegEntropyFlux`. -/
@[simp, grind =]
theorem kortewegEntropyFlux_apply (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (q : Vec3)
    (j : Fin 3) :
    kortewegEntropyFlux alpha st q j =
      (1 / st.theta) *
        (q j + st.rho * alpha st.rho st.theta * st.gradRho j * matTrace st.strain) := rfl

/-- `Proposition \ref{Prop:Protok entropije Kortevegovi fluidi}`
(`\eqref{protok entropije Kortevegovi fluidi}`): when the vector field inside the divergence of
`\eqref{rezidualna nejednakost final Kortevegovi fluidi}` vanishes, substituting
$\Lambda^e = 1/\theta$, $\Lambda^{\nabla\rho}_j = \frac{1}{\theta}\alpha(\rho,\theta)\rho_{,j}$,
and $D_{kl}\delta_{kl} = \partial v_k/\partial x_k$ determines $\varphi_j$. -/
theorem korteweg_entropyFlux_of_zero_divVector {alpha : ℝ → ℝ → ℝ}
    {rho theta lamE : ℝ} {gradRho dv q phi lamGradRho : Vec3} {D : Mat3}
    (hdiv : ∀ j : Fin 3,
      phi j - lamE * q j -
        lamGradRho j * rho * (∑ k : Fin 3, ∑ l : Fin 3, D k l * kronecker k l) = 0)
    (hlamE : lamE = 1 / theta)
    (hlamGradRho : ∀ j : Fin 3, lamGradRho j = (1 / theta) * alpha rho theta * gradRho j)
    (htrace : (∑ k : Fin 3, ∑ l : Fin 3, D k l * kronecker k l) = ∑ k : Fin 3, dv k) :
    ∀ j : Fin 3,
      phi j = (1 / theta) * (q j + rho * alpha rho theta * gradRho j * ∑ k : Fin 3, dv k) := by
  intro j
  have hj := hdiv j
  rw [hlamE, hlamGradRho j, htrace] at hj
  linarith

/-- State-level form of `Proposition \ref{Prop:Protok entropije Kortevegovi fluidi}`: when the
divergence vector field vanishes at `st`, `phi = kortewegEntropyFlux alpha st q`. -/
theorem korteweg_entropyFlux_eq_of_zero_divVector {alpha : ℝ → ℝ → ℝ}
    {st : KortewegState} {L : KortewegMultipliers} {q phi : Vec3}
    (hdiv : ∀ j : Fin 3,
      phi j - L.lamE * q j - L.lamGradRho j * st.rho * matContract st.strain kronecker = 0)
    (hlamE : L.lamE = 1 / st.theta)
    (hlamGradRho : L.lamGradRho =
      WithLp.toLp 2 (fun j ↦ (1 / st.theta) * alpha st.rho st.theta * st.gradRho j)) :
    phi = kortewegEntropyFlux alpha st q := by
  ext j
  have hj := hdiv j
  rw [hlamE, hlamGradRho, matContract_kronecker_right] at hj
  simp only [kortewegEntropyFlux_apply]
  linarith

/-- Reduced entropy production `\eqref{produkcija entropije Sigma Kortevegovi fluidi}` after
eliminating the divergence term from `\eqref{rezidualna nejednakost final Kortevegovi fluidi}`. -/
def kEntropyProdReduced (F : ThermoFluidFields) (C : KortewegConstitutive)
    (lamEFn : ℝ → ℝ) (lamGradRhoField : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  (∑ j : Fin 3, deriv lamEFn (F.theta t x) * dx j F.theta t x * kQField F C t x j) +
    (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
      ((-(F.rho t x ^ 2) * (C.totalRho (kState F t x) -
          lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
        (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x) * kronecker i j +
        lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
        lamGradRhoField t x j * dx i F.rho t x))

/-- Definitional unfolding of `kEntropyProdReduced`. -/
theorem kEntropyProdReduced_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (lamEFn : ℝ → ℝ) (lamGradRhoField : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    kEntropyProdReduced F C lamEFn lamGradRhoField t x =
      (∑ j : Fin 3, deriv lamEFn (F.theta t x) * dx j F.theta t x * kQField F C t x j) +
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          ((-(F.rho t x ^ 2) * (C.totalRho (kState F t x) -
              lamEFn (F.theta t x) * ksDRho C.eFn (kState F t x)) +
            (∑ k : Fin 3, dx k (fun τ y ↦ lamGradRhoField τ y k) t x) * F.rho t x) *
              kronecker i j +
            lamEFn (F.theta t x) * C.tFn (kState F t x) i j -
            lamGradRhoField t x j * dx i F.rho t x)) := rfl

/-- Reduction of `kFinalResidualForm` to `kEntropyProdReduced`
(`\eqref{produkcija entropije Sigma Kortevegovi fluidi}`) when the divergence vector field
vanishes identically. -/
theorem korteweg_finalResidualForm_eq_entropyProdReduced {F : ThermoFluidFields}
    {C : KortewegConstitutive} {lamEFn : ℝ → ℝ} {lamGradRhoField : ℝ → Vec3 → Vec3}
    {t : ℝ} {x : Vec3}
    (hdiv_zero : ∀ τ : ℝ, ∀ y : Vec3, ∀ j : Fin 3,
      kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j -
        lamGradRhoField τ y j * F.rho τ y *
          (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l) = 0) :
    kFinalResidualForm F C lamEFn lamGradRhoField t x =
      kEntropyProdReduced F C lamEFn lamGradRhoField t x := by
  rw [kFinalResidualForm_def, kEntropyProdReduced_def]
  have hdiv :
      (∑ j : Fin 3, dx j (fun τ y ↦
        kPhiField F C τ y j - lamEFn (F.theta τ y) * kQField F C τ y j -
          lamGradRhoField τ y j * F.rho τ y *
            (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v τ y k l * kronecker k l)) t x) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfun :
        (fun y : Vec3 ↦
          kPhiField F C t y j - lamEFn (F.theta t y) * kQField F C t y j -
            lamGradRhoField t y j * F.rho t y *
              (∑ k : Fin 3, ∑ l : Fin 3, strainRate F.v t y k l * kronecker k l)) =
          fun _ ↦ 0 := funext fun y ↦ hdiv_zero t y j
    rw [dx_def, hfun]
    simp
  rw [hdiv, zero_add]

/-! ### Explicit form of entropy production (`Lemma \ref{Lema:Produkcija entropije-konacna}`) -/

/-- Expansion `\eqref{Lambda-grad-rho po xj Kortevegovi fluidi}` of
$\partial \Lambda^{\nabla\rho}_k / \partial x_k =
\partial_{x_k}(\frac{1}{\theta}\alpha(\rho,\theta)\partial_{x_k}\rho)$. -/
theorem korteweg_div_lamGradRho_eq {F : ThermoFluidFields} {alpha : ℝ → ℝ → ℝ}
    {t : ℝ} {x : Vec3}
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (halpha : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (F.rho t x, F.theta t x))
    (htheta : F.theta t x ≠ 0) :
    (∑ k : Fin 3, dx k (fun τ y ↦
      (1 / F.theta τ y) * alpha (F.rho τ y) (F.theta τ y) * dx k F.rho τ y) t x) =
    (-(1 / F.theta t x ^ 2) * alpha (F.rho t x) (F.theta t x) +
        (1 / F.theta t x) * pDeriv2 alpha (F.rho t x) (F.theta t x)) *
      (∑ k : Fin 3, dx k F.theta t x * dx k F.rho t x) +
    (1 / F.theta t x) * pDeriv1 alpha (F.rho t x) (F.theta t x) *
      (∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x) +
    (1 / F.theta t x) * alpha (F.rho t x) (F.theta t x) * spatialLaplacian F.rho t x := by
  rcases (kortewegFieldsSmoothAt_iff F t x).mp hsmooth with ⟨hrho3, _, hth2⟩
  have hrho_diff : DifferentiableAt ℝ (F.rho t) x :=
    differentiableAt_space_of_contDiffAt (hrho3.of_le (by norm_num))
  have hth_diff : DifferentiableAt ℝ (F.theta t) x :=
    differentiableAt_space_of_contDiffAt (hth2.of_le (by norm_num))
  have hrho_cd2 : ContDiffAt ℝ 2 (F.rho t) x :=
    contDiffAt_spatial_of_joint (hrho3.of_le (by norm_num))
  have hdx_rho_diff : ∀ k : Fin 3, DifferentiableAt ℝ (dx k F.rho t) x :=
    fun k ↦ differentiableAt_dx k hrho_cd2
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ 1 / F.theta t y) x := by
    simpa only [one_div, Function.comp_def] using
      ((hasFDerivAt_inv htheta).comp x hth_diff.hasFDerivAt).differentiableAt
  have hinv_dx : ∀ k : Fin 3,
      dx k (fun τ y ↦ 1 / F.theta τ y) t x = -(dx k F.theta t x) / F.theta t x ^ 2 := by
    intro k
    simpa only [one_div] using dx_inv k hth_diff htheta
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ alpha (F.rho t y) (F.theta t y))
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (F.rho t x, F.theta t x)).comp
        ((fderiv ℝ (F.rho t) x).prod (fderiv ℝ (F.theta t) x))) x := by
    simpa only [Function.comp_def] using
      halpha.hasFDerivAt.comp x (hrho_diff.hasFDerivAt.prodMk hth_diff.hasFDerivAt)
  have halpha_diff : DifferentiableAt ℝ (fun y ↦ alpha (F.rho t y) (F.theta t y)) x :=
    hcomp.differentiableAt
  have halpha_dx : ∀ k : Fin 3,
      dx k (fun τ y ↦ alpha (F.rho τ y) (F.theta τ y)) t x =
        pDeriv1 alpha (F.rho t x) (F.theta t x) * dx k F.rho t x +
          pDeriv2 alpha (F.rho t x) (F.theta t x) * dx k F.theta t x := by
    intro k
    rw [dx_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      clm_prod_real_apply, ← pDeriv1_def, ← pDeriv2_def, ← dx_def, ← dx_def,
      smul_eq_mul, smul_eq_mul]
    ring
  have hterm : ∀ k : Fin 3,
      dx k (fun τ y ↦
        (1 / F.theta τ y) * alpha (F.rho τ y) (F.theta τ y) * dx k F.rho τ y) t x =
      (-(1 / F.theta t x ^ 2) * alpha (F.rho t x) (F.theta t x) +
          (1 / F.theta t x) * pDeriv2 alpha (F.rho t x) (F.theta t x)) *
        (dx k F.theta t x * dx k F.rho t x) +
      (1 / F.theta t x) * pDeriv1 alpha (F.rho t x) (F.theta t x) *
        (dx k F.rho t x * dx k F.rho t x) +
      (1 / F.theta t x) * alpha (F.rho t x) (F.theta t x) * spatialHess F.rho t x k k := by
    intro k
    have h1 := dx_mul k
      (f := fun τ y ↦ (1 / F.theta τ y) * alpha (F.rho τ y) (F.theta τ y))
      (g := dx k F.rho) (hinv_diff.fun_mul halpha_diff) (hdx_rho_diff k)
    have h2 := dx_mul k
      (f := fun τ y ↦ 1 / F.theta τ y)
      (g := fun τ y ↦ alpha (F.rho τ y) (F.theta τ y)) hinv_diff halpha_diff
    rw [h1, h2, hinv_dx k, halpha_dx k, ← spatialHess_apply]
    field_simp [htheta]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, spatialLaplacian_def]

/-- Thermodynamic identity `\eqref{deo izraza za RI Kortevegovi fluidi}`:
$-\rho^2(\overline{\partial s / \partial \rho} - \Lambda^e \partial e / \partial \rho) =
p / \theta$ when $\Lambda^e = 1/\theta$. -/
theorem korteweg_rho_sq_totalRho_sub_eq_p_div_theta {C : KortewegConstitutive}
    {st : KortewegState} {lamE : ℝ}
    (hrho : st.rho ≠ 0) (htheta : st.theta ≠ 0)
    (hthermo : KortewegThermoRelations C st)
    (hlamE : lamE = 1 / st.theta) :
    -(st.rho ^ 2) * (C.totalRho st - lamE * ksDRho C.eFn st) = C.pFn st / st.theta := by
  rw [kortewegThermoRelations_iff] at hthermo
  rw [kortewegTotalRho_def, hlamE, hthermo.1, hthermo.2]
  field_simp [hrho, htheta]
  ring

/-- Final explicit entropy production
`\eqref{produkcija entropije Sigma Kortevegovi fluidi_konacna}` on spacetime fields
(`Lemma \ref{Lema:Produkcija entropije-konacna}`). -/
def kEntropyProdFinal (F : ThermoFluidFields) (C : KortewegConstitutive)
    (alpha : ℝ → ℝ → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  -(1 / F.theta t x ^ 2) * (∑ j : Fin 3, dx j F.theta t x * C.qFn (kState F t x) j) -
    (F.rho t x / F.theta t x ^ 2) *
      (alpha (F.rho t x) (F.theta t x) -
        F.theta t x * pDeriv2 alpha (F.rho t x) (F.theta t x)) *
      (∑ k : Fin 3, dx k F.rho t x * dx k F.theta t x) *
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) +
    (1 / F.theta t x) * (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
      ((C.pFn (kState F t x) +
          F.rho t x * pDeriv1 alpha (F.rho t x) (F.theta t x) *
            (∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x) +
          F.rho t x * alpha (F.rho t x) (F.theta t x) * spatialLaplacian F.rho t x) *
        kronecker i j +
        C.tFn (kState F t x) i j -
        alpha (F.rho t x) (F.theta t x) * dx i F.rho t x * dx j F.rho t x))

/-- Definitional unfolding of `kEntropyProdFinal`. -/
theorem kEntropyProdFinal_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (alpha : ℝ → ℝ → ℝ) (t : ℝ) (x : Vec3) :
    kEntropyProdFinal F C alpha t x =
      -(1 / F.theta t x ^ 2) * (∑ j : Fin 3, dx j F.theta t x * C.qFn (kState F t x) j) -
        (F.rho t x / F.theta t x ^ 2) *
          (alpha (F.rho t x) (F.theta t x) -
            F.theta t x * pDeriv2 alpha (F.rho t x) (F.theta t x)) *
          (∑ k : Fin 3, dx k F.rho t x * dx k F.theta t x) *
          (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) +
        (1 / F.theta t x) * (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
          ((C.pFn (kState F t x) +
              F.rho t x * pDeriv1 alpha (F.rho t x) (F.theta t x) *
                (∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x) +
              F.rho t x * alpha (F.rho t x) (F.theta t x) * spatialLaplacian F.rho t x) *
            kronecker i j +
            C.tFn (kState F t x) i j -
            alpha (F.rho t x) (F.theta t x) * dx i F.rho t x * dx j F.rho t x)) := rfl

/-- `Lemma \ref{Lema:Produkcija entropije-konacna}`
(`\eqref{produkcija entropije Sigma Kortevegovi fluidi_konacna}`): substituting
$\Lambda^e = 1/\theta$, `\eqref{Lambda-grad-rho po xj Kortevegovi fluidi}`, and
`\eqref{deo izraza za RI Kortevegovi fluidi}` transforms `kEntropyProdReduced` into
`kEntropyProdFinal`. -/
theorem korteweg_entropyProd_final {F : ThermoFluidFields} {C : KortewegConstitutive}
    {alpha : ℝ → ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hrho : F.rho t x ≠ 0) (htheta : F.theta t x ≠ 0)
    (hthermo : KortewegThermoRelations C (kState F t x))
    (hsmooth : KortewegFieldsSmoothAt F t x)
    (halpha : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (F.rho t x, F.theta t x)) :
    kEntropyProdReduced F C (fun θ ↦ 1 / θ)
      (fun τ y ↦ WithLp.toLp 2 (fun k ↦
        (1 / F.theta τ y) * alpha (F.rho τ y) (F.theta τ y) * dx k F.rho τ y)) t x =
      kEntropyProdFinal F C alpha t x := by
  have hderiv_lamE : deriv (fun θ : ℝ ↦ 1 / θ) (F.theta t x) = -(1 / F.theta t x ^ 2) := by
    have h1 : (fun θ : ℝ ↦ 1 / θ) = Inv.inv := funext fun θ ↦ one_div θ
    rw [h1, (hasDerivAt_inv htheta).deriv]
    ring
  have hdiv_lamGR := korteweg_div_lamGradRho_eq hsmooth halpha htheta
  have hp := korteweg_rho_sq_totalRho_sub_eq_p_div_theta (C := C) (st := kState F t x)
    (lamE := 1 / F.theta t x) hrho htheta hthermo rfl
  rw [kEntropyProdReduced_def, kEntropyProdFinal_def, hderiv_lamE]
  simp only [kQField_def, kState_rho, kState_theta] at hp ⊢
  rw [hp]
  change (∑ j : Fin 3, -(1 / F.theta t x ^ 2) * dx j F.theta t x * C.qFn (kState F t x) j) +
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((C.pFn (kState F t x) / F.theta t x +
          (∑ k : Fin 3, dx k (fun τ y ↦
            (1 / F.theta τ y) * alpha (F.rho τ y) (F.theta τ y) * dx k F.rho τ y) t x) *
            F.rho t x) * kronecker i j +
          (1 / F.theta t x) * C.tFn (kState F t x) i j -
          (1 / F.theta t x) * alpha (F.rho t x) (F.theta t x) * dx j F.rho t x *
            dx i F.rho t x)) = _
  rw [hdiv_lamGR]
  let S_tr : ℝ := ∑ k : Fin 3, dx k F.theta t x * dx k F.rho t x
  let S_rr : ℝ := ∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x
  have hS_tr_sym : (∑ k : Fin 3, dx k F.rho t x * dx k F.theta t x) = S_tr := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  change (∑ j : Fin 3, -(1 / F.theta t x ^ 2) * dx j F.theta t x * C.qFn (kState F t x) j) +
      (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((C.pFn (kState F t x) / F.theta t x +
          ((-(1 / F.theta t x ^ 2) * alpha (F.rho t x) (F.theta t x) +
              (1 / F.theta t x) * pDeriv2 alpha (F.rho t x) (F.theta t x)) * S_tr +
            (1 / F.theta t x) * pDeriv1 alpha (F.rho t x) (F.theta t x) * S_rr +
            (1 / F.theta t x) * alpha (F.rho t x) (F.theta t x) * spatialLaplacian F.rho t x) *
            F.rho t x) * kronecker i j +
          (1 / F.theta t x) * C.tFn (kState F t x) i j -
          (1 / F.theta t x) * alpha (F.rho t x) (F.theta t x) * dx j F.rho t x *
            dx i F.rho t x)) =
    -(1 / F.theta t x ^ 2) * (∑ j : Fin 3, dx j F.theta t x * C.qFn (kState F t x) j) -
      (F.rho t x / F.theta t x ^ 2) *
        (alpha (F.rho t x) (F.theta t x) -
          F.theta t x * pDeriv2 alpha (F.rho t x) (F.theta t x)) *
        (∑ k : Fin 3, dx k F.rho t x * dx k F.theta t x) *
        (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j * kronecker i j) +
      (1 / F.theta t x) * (∑ i : Fin 3, ∑ j : Fin 3, strainRate F.v t x i j *
        ((C.pFn (kState F t x) +
            F.rho t x * pDeriv1 alpha (F.rho t x) (F.theta t x) * S_rr +
            F.rho t x * alpha (F.rho t x) (F.theta t x) * spatialLaplacian F.rho t x) *
          kronecker i j +
          C.tFn (kState F t x) i j -
          alpha (F.rho t x) (F.theta t x) * dx i F.rho t x * dx j F.rho t x))
  rw [hS_tr_sym]
  simp only [Fin.sum_univ_three]
  field_simp [htheta]
  ring

/-! ### State-space entropy production and equilibrium
(`Lemma \ref{Lema:Ravnoteza Kortevegovih fluida}`) -/

/-- State-space entropy production `\eqref{produkcija entropije Sigma Kortevegovi fluidi_konacna}`
evaluated at `st : KortewegState` for pressure `p`, stress tensor `t`, and heat flux `q`. -/
def kStateEntropyProd (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ)
    (t : Mat3) (q : Vec3) : ℝ :=
  -(1 / st.theta ^ 2) * (∑ j : Fin 3, st.gradTheta j * q j) -
    (st.rho / st.theta ^ 2) *
      (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
      (∑ k : Fin 3, st.gradRho k * st.gradTheta k) *
      (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kronecker i j) +
    (1 / st.theta) * (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j *
      ((p + st.rho * pDeriv1 alpha st.rho st.theta *
            (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
          st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
        t i j - alpha st.rho st.theta * st.gradRho i * st.gradRho j))

/-- Definitional unfolding of `kStateEntropyProd`. -/
theorem kStateEntropyProd_def (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ)
    (t : Mat3) (q : Vec3) :
    kStateEntropyProd alpha st p t q =
      -(1 / st.theta ^ 2) * (∑ j : Fin 3, st.gradTheta j * q j) -
        (st.rho / st.theta ^ 2) *
          (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
          (∑ k : Fin 3, st.gradRho k * st.gradTheta k) *
          (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kronecker i j) +
        (1 / st.theta) * (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j *
          ((p + st.rho * pDeriv1 alpha st.rho st.theta *
                (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
              st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
            t i j - alpha st.rho st.theta * st.gradRho i * st.gradRho j)) := rfl

/-- Identification between spacetime `kEntropyProdFinal` and state-space `kStateEntropyProd`. -/
theorem kEntropyProdFinal_eq_kStateEntropyProd (F : ThermoFluidFields) (C : KortewegConstitutive)
    (alpha : ℝ → ℝ → ℝ) (t : ℝ) (x : Vec3) :
    kEntropyProdFinal F C alpha t x =
      kStateEntropyProd alpha (kState F t x) (C.pFn (kState F t x))
        (C.tFn (kState F t x)) (C.qFn (kState F t x)) := rfl

/-- `Lemma \ref{Lema:Ravnoteza Kortevegovih fluida}` (`\eqref{ravnoteza Kortevegovi fluidi}`):
if $D_{ij} = 0$ and $\partial\theta / \partial x_j = 0$, then the entropy production vanishes
identically for arbitrary density gradient $\nabla\rho$ and Hessian $\nabla^2\rho$. -/
theorem korteweg_equilibrium_sufficient (alpha : ℝ → ℝ → ℝ) {st : KortewegState}
    (hD : st.strain = 0) (hgradTh : st.gradTheta = 0) (p : ℝ) (t : Mat3) (q : Vec3) :
    kStateEntropyProd alpha st p t q = 0 := by
  simp [kStateEntropyProd_def, hD, hgradTh]

/-! ### Equilibrium fluxes (`Theorem \ref{Te:Ravnotezni protoci}`) -/

/-- Equilibrium stress tensor `\eqref{tenzor napona equilibrium Kortevegovi fluidi}`:
$t_{ij}^{eq} = -[p + \rho\frac{\partial\alpha}{\partial\rho}|\nabla\rho|^2 +
\rho\alpha\Delta\rho]\delta_{ij} + \alpha\rho_{,i}\rho_{,j}$. -/
def kortewegEquilibriumStress (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ) : Mat3 :=
  fun i j ↦
    -(p + st.rho * pDeriv1 alpha st.rho st.theta *
        (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
      st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
    alpha st.rho st.theta * st.gradRho i * st.gradRho j

/-- Definitional unfolding of `kortewegEquilibriumStress`. -/
theorem kortewegEquilibriumStress_def (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ) :
    kortewegEquilibriumStress alpha st p =
      fun i j ↦
        -(p + st.rho * pDeriv1 alpha st.rho st.theta *
            (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
          st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
        alpha st.rho st.theta * st.gradRho i * st.gradRho j := rfl

/-- Component evaluation of `kortewegEquilibriumStress`. -/
@[simp, grind =]
theorem kortewegEquilibriumStress_apply (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ)
    (i j : Fin 3) :
    kortewegEquilibriumStress alpha st p i j =
      -(p + st.rho * pDeriv1 alpha st.rho st.theta *
          (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
        st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
      alpha st.rho st.theta * st.gradRho i * st.gradRho j := rfl

/-- Symmetry of the Korteweg equilibrium stress tensor. -/
theorem kortewegEquilibriumStress_isSymmetric (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ) :
    IsSymmetricMat (kortewegEquilibriumStress alpha st p) := by
  intro i j
  simp only [kortewegEquilibriumStress_apply, kronecker_symm i j]
  ring

/-- Equilibrium heat flux `\eqref{toplotni protok equilibrium Kortevegovi fluidi}`:
$q_j^{eq} = 0$. -/
def kortewegEquilibriumHeatFlux : Vec3 := 0

/-- Definitional unfolding of `kortewegEquilibriumHeatFlux`. -/
theorem kortewegEquilibriumHeatFlux_def : kortewegEquilibriumHeatFlux = 0 := rfl

/-- Component evaluation of `kortewegEquilibriumHeatFlux`. -/
@[simp, grind =]
theorem kortewegEquilibriumHeatFlux_apply (j : Fin 3) :
    kortewegEquilibriumHeatFlux j = 0 := rfl

/-- Helper: `ContDiffAt ℝ 2` on `alpha` implies differentiability of `alpha`, `pDeriv1 alpha`,
and `pDeriv2 alpha` at `(a, b)`. -/
private theorem alpha_derivs_differentiableAt {alpha : ℝ → ℝ → ℝ} {a b : ℝ}
    (halpha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (a, b)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (a, b) ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ pDeriv1 alpha p.1 p.2) (a, b) ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ pDeriv2 alpha p.1 p.2) (a, b) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ alpha p.1 p.2)) (a, b) :=
    (halpha.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨halpha.differentiableAt (by norm_num), ?_, ?_⟩
  · simpa only [Function.comp_def, pDeriv1_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).differentiableAt.comp (a, b) hfd
  · simpa only [Function.comp_def, pDeriv2_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).differentiableAt.comp (a, b) hfd

/-- Helper: `kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)` is `DifferentiableAt ℝ _ st`
when `alpha` is $C^2$ at `(st.rho, st.theta)` and `pFn, tFn, qFn` are differentiable at `st`. -/
private theorem differentiableAt_kStateEntropyProd {alpha : ℝ → ℝ → ℝ}
    {pFn : KortewegState → ℝ} {tFn : KortewegState → Mat3} {qFn : KortewegState → Vec3}
    {st : KortewegState} (htheta : st.theta ≠ 0)
    (halpha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (st.rho, st.theta))
    (hp : DifferentiableAt ℝ pFn st)
    (ht : ∀ a b : Fin 3, DifferentiableAt ℝ (fun s ↦ tFn s a b) st)
    (hq : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ qFn s k) st) :
    DifferentiableAt ℝ (fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)) st := by
  obtain ⟨ha0, ha1, ha2⟩ := alpha_derivs_differentiableAt halpha
  have hrho : DifferentiableAt ℝ (fun s : KortewegState ↦ s.rho) st := ksProjRhoCLM.differentiableAt
  have hth : DifferentiableAt ℝ (fun s : KortewegState ↦ s.theta) st :=
    ksProjThetaCLM.differentiableAt
  have hrt : DifferentiableAt ℝ (fun s : KortewegState ↦ (s.rho, s.theta)) st := hrho.prodMk hth
  have hgr : ∀ k : Fin 3, DifferentiableAt ℝ (fun s : KortewegState ↦ s.gradRho k) st :=
    fun k ↦ ((vecCoordCLM k).comp ksProjGradRhoCLM).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)
  have hgt : ∀ k : Fin 3, DifferentiableAt ℝ (fun s : KortewegState ↦ s.gradTheta k) st :=
    fun k ↦ ((vecCoordCLM k).comp ksProjGradThetaCLM).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)
  have hhr : ∀ k l : Fin 3, DifferentiableAt ℝ (fun s : KortewegState ↦ s.hessRho k l) st :=
    fun k l ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) k).comp
        ksProjHessRhoCLM)).differentiableAt
  have hstr : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s : KortewegState ↦ s.strain i j) st :=
    fun i j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
        ksProjStrainCLM)).differentiableAt
  have hinv_th : DifferentiableAt ℝ (fun s : KortewegState ↦ (s.theta)⁻¹) st :=
    DifferentiableAt.inv hth htheta
  have hinv_th2 : DifferentiableAt ℝ (fun s : KortewegState ↦ (s.theta ^ 2)⁻¹) st := by
    have hsq : DifferentiableAt ℝ (fun s : KortewegState ↦ s.theta ^ 2) st := by
      simpa only [sq] using hth.fun_mul hth
    exact hsq.inv (pow_ne_zero 2 htheta)
  have hrho_div_th2 : DifferentiableAt ℝ (fun s : KortewegState ↦ s.rho / s.theta ^ 2) st := by
    simpa only [div_eq_mul_inv] using hrho.fun_mul hinv_th2
  have ha0_s : DifferentiableAt ℝ (fun s : KortewegState ↦ alpha s.rho s.theta) st := by
    simpa only [Function.comp_def] using ha0.comp st hrt
  have ha1_s : DifferentiableAt ℝ (fun s : KortewegState ↦ pDeriv1 alpha s.rho s.theta) st := by
    simpa only [Function.comp_def] using ha1.comp st hrt
  have ha2_s : DifferentiableAt ℝ (fun s : KortewegState ↦ pDeriv2 alpha s.rho s.theta) st := by
    simpa only [Function.comp_def] using ha2.comp st hrt
  have htr_hr : DifferentiableAt ℝ (fun s : KortewegState ↦ matTrace s.hessRho) st :=
    DifferentiableAt.fun_sum fun k _ ↦ hhr k k
  simp only [kStateEntropyProd_def, one_div]
  refine (((hinv_th2.fun_neg.fun_mul
      (DifferentiableAt.fun_sum fun j _ ↦ (hgt j).fun_mul (hq j))).fun_sub
    (((hrho_div_th2.fun_mul (ha0_s.fun_sub (hth.fun_mul ha2_s))).fun_mul
      (DifferentiableAt.fun_sum fun k _ ↦ (hgr k).fun_mul (hgt k))).fun_mul
      (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (hstr i j).fun_mul (differentiableAt_const (kronecker i j))))).fun_add
    (hinv_th.fun_mul (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hstr i j).fun_mul
        (((((hp.fun_add ((hrho.fun_mul ha1_s).fun_mul
            (DifferentiableAt.fun_sum fun k _ ↦ (hgr k).fun_mul (hgr k)))).fun_add
          ((hrho.fun_mul ha0_s).fun_mul htr_hr)).fun_mul
            (differentiableAt_const (kronecker i j))).fun_add (ht i j)).fun_sub
          ((ha0_s.fun_mul (hgr i)).fun_mul (hgr j))))))

/-- Partial derivative $\partial \Sigma / \partial D_{ij}|_{eq}$ of `kStateEntropyProd` at an
equilibrium state `st` ($D = 0$, $\nabla\theta = 0$). -/
theorem ksDStrain_kStateEntropyProd_eq {alpha : ℝ → ℝ → ℝ}
    {pFn : KortewegState → ℝ} {tFn : KortewegState → Mat3} {qFn : KortewegState → Vec3}
    {st : KortewegState} (htheta : st.theta ≠ 0)
    (hD : st.strain = 0) (hgradTh : st.gradTheta = 0)
    (halpha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (st.rho, st.theta))
    (hp : DifferentiableAt ℝ pFn st)
    (ht : ∀ a b : Fin 3, DifferentiableAt ℝ (fun s ↦ tFn s a b) st)
    (hq : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ qFn s k) st)
    (i j : Fin 3) :
    ksDStrain i j (fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)) st =
      (1 / st.theta) *
        ((pFn st + st.rho * pDeriv1 alpha st.rho st.theta *
              (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
            st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
          tFn st i j - alpha st.rho st.theta * st.gradRho i * st.gradRho j) := by
  let f : KortewegState → ℝ := fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)
  let G : ℝ → ℝ := fun r ↦
    let s := st + r • ksBasisStrain i j
    (1 / st.theta) *
      ((pFn s + st.rho * pDeriv1 alpha st.rho st.theta *
            (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
          st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
        tFn s i j - alpha st.rho st.theta * st.gradRho i * st.gradRho j)
  have hst0 : st + (0 : ℝ) • ksBasisStrain i j = st := by simp
  have hf_diff := differentiableAt_kStateEntropyProd htheta halpha hp ht hq
  have hcurve : HasDerivAt (fun r : ℝ ↦ st + r • ksBasisStrain i j) (ksBasisStrain i j) 0 := by
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) st).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ksBasisStrain i j))
  have hf_at : HasFDerivAt f (fderiv ℝ f st) (st + (0 : ℝ) • ksBasisStrain i j) := by
    rw [hst0]; exact hf_diff.hasFDerivAt
  have hderiv_f : deriv (fun r : ℝ ↦ f (st + r • ksBasisStrain i j)) 0 =
      fderiv ℝ f st (ksBasisStrain i j) := by
    simpa only [Function.comp_def] using (hf_at.comp_hasDerivAt 0 hcurve).deriv
  have hG_diff : DifferentiableAt ℝ G 0 := by
    have hc_diff : DifferentiableAt ℝ (fun r : ℝ ↦ st + r • ksBasisStrain i j) 0 :=
      hcurve.differentiableAt
    have hp0 : DifferentiableAt ℝ pFn (st + (0 : ℝ) • ksBasisStrain i j) := by
      rw [hst0]; exact hp
    have ht0 : DifferentiableAt ℝ (fun s ↦ tFn s i j) (st + (0 : ℝ) • ksBasisStrain i j) := by
      rw [hst0]; exact ht i j
    have hp_c : DifferentiableAt ℝ (fun r : ℝ ↦ pFn (st + r • ksBasisStrain i j)) 0 := by
      simpa only [Function.comp_def] using hp0.comp 0 hc_diff
    have ht_c : DifferentiableAt ℝ (fun r : ℝ ↦ tFn (st + r • ksBasisStrain i j) i j) 0 := by
      simpa only [Function.comp_def] using ht0.comp 0 hc_diff
    dsimp only [G]
    exact (differentiableAt_const (1 / st.theta)).fun_mul
      (((((hp_c.fun_add
            (differentiableAt_const
              (st.rho * pDeriv1 alpha st.rho st.theta *
                (∑ k : Fin 3, st.gradRho k * st.gradRho k)))).fun_add
          (differentiableAt_const
            (st.rho * alpha st.rho st.theta * matTrace st.hessRho))).fun_mul
          (differentiableAt_const (kronecker i j))).fun_add ht_c).fun_sub
        (differentiableAt_const (alpha st.rho st.theta * st.gradRho i * st.gradRho j)))
  have hf_eq_mul : (fun r : ℝ ↦ f (st + r • ksBasisStrain i j)) = fun r : ℝ ↦ r * G r := by
    have hb : (ksBasisStrain i j).rho = 0 ∧ (ksBasisStrain i j).gradRho = 0 ∧
        (ksBasisStrain i j).hessRho = 0 ∧ (ksBasisStrain i j).theta = 0 ∧
        (ksBasisStrain i j).gradTheta = 0 ∧ (ksBasisStrain i j).strain = matBasis i j :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ext r
    simp only [f, G, kStateEntropyProd_def, KortewegState.add_rho, KortewegState.smul_rho,
      KortewegState.add_gradRho, KortewegState.smul_gradRho, KortewegState.add_hessRho,
      KortewegState.smul_hessRho, KortewegState.add_theta, KortewegState.smul_theta,
      KortewegState.add_gradTheta, KortewegState.smul_gradTheta, KortewegState.add_strain,
      KortewegState.smul_strain, hb, hD, hgradTh, Pi.zero_apply, Pi.add_apply,
      Pi.smul_apply, smul_zero, add_zero, zero_add, mul_zero, matBasis_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have hmul_deriv : deriv (fun r : ℝ ↦ r * G r) 0 = G 0 := by
    simpa only [id_eq, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).fun_mul hG_diff.hasDerivAt).deriv
  rw [ksDStrain_def, ksDirDeriv_def, ← hderiv_f, hf_eq_mul, hmul_deriv]
  simp [G]

/-- Partial derivative $\partial \Sigma / \partial \theta_{,j}|_{eq}$ of `kStateEntropyProd` at an
equilibrium state `st` ($D = 0$, $\nabla\theta = 0$). -/
theorem ksDGradTheta_kStateEntropyProd_eq {alpha : ℝ → ℝ → ℝ}
    {pFn : KortewegState → ℝ} {tFn : KortewegState → Mat3} {qFn : KortewegState → Vec3}
    {st : KortewegState} (htheta : st.theta ≠ 0)
    (hD : st.strain = 0) (hgradTh : st.gradTheta = 0)
    (halpha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (st.rho, st.theta))
    (hp : DifferentiableAt ℝ pFn st)
    (ht : ∀ a b : Fin 3, DifferentiableAt ℝ (fun s ↦ tFn s a b) st)
    (hq : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ qFn s k) st)
    (j : Fin 3) :
    ksDGradTheta j (fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)) st =
      -(1 / st.theta ^ 2) * qFn st j := by
  let f : KortewegState → ℝ := fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)
  let H : ℝ → ℝ := fun r ↦
    -(1 / st.theta ^ 2) * qFn (st + r • ksBasisGradTheta j) j
  have hst0 : st + (0 : ℝ) • ksBasisGradTheta j = st := by simp
  have hf_diff := differentiableAt_kStateEntropyProd htheta halpha hp ht hq
  have hcurve : HasDerivAt (fun r : ℝ ↦ st + r • ksBasisGradTheta j) (ksBasisGradTheta j) 0 := by
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) st).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ksBasisGradTheta j))
  have hf_at : HasFDerivAt f (fderiv ℝ f st) (st + (0 : ℝ) • ksBasisGradTheta j) := by
    rw [hst0]; exact hf_diff.hasFDerivAt
  have hderiv_f : deriv (fun r : ℝ ↦ f (st + r • ksBasisGradTheta j)) 0 =
      fderiv ℝ f st (ksBasisGradTheta j) := by
    simpa only [Function.comp_def] using (hf_at.comp_hasDerivAt 0 hcurve).deriv
  have hq0 : DifferentiableAt ℝ (fun s ↦ qFn s j) (st + (0 : ℝ) • ksBasisGradTheta j) := by
    rw [hst0]; exact hq j
  have hq_c : DifferentiableAt ℝ (fun r : ℝ ↦ qFn (st + r • ksBasisGradTheta j) j) 0 := by
    simpa only [Function.comp_def] using hq0.comp 0 hcurve.differentiableAt
  have hH_diff : DifferentiableAt ℝ H 0 :=
    (differentiableAt_const _).fun_mul hq_c
  have hf_eq_mul : (fun r : ℝ ↦ f (st + r • ksBasisGradTheta j)) = fun r : ℝ ↦ r * H r := by
    have hb : (ksBasisGradTheta j).rho = 0 ∧ (ksBasisGradTheta j).gradRho = 0 ∧
        (ksBasisGradTheta j).hessRho = 0 ∧ (ksBasisGradTheta j).theta = 0 ∧
        (ksBasisGradTheta j).gradTheta = vecBasis j ∧ (ksBasisGradTheta j).strain = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ext r
    simp only [f, H, kStateEntropyProd_def, KortewegState.add_rho, KortewegState.smul_rho,
      KortewegState.add_gradRho, KortewegState.smul_gradRho, KortewegState.add_hessRho,
      KortewegState.smul_hessRho, KortewegState.add_theta, KortewegState.smul_theta,
      KortewegState.add_gradTheta, KortewegState.smul_gradTheta, KortewegState.add_strain,
      KortewegState.smul_strain, hb, hD, hgradTh, Pi.zero_apply, Pi.add_apply,
      smul_zero, add_zero, zero_add, mul_zero]
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have hmul_deriv : deriv (fun r : ℝ ↦ r * H r) 0 = H 0 := by
    simpa only [id_eq, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).fun_mul hH_diff.hasDerivAt).deriv
  rw [ksDGradTheta_def, ksDirDeriv_def, ← hderiv_f, hf_eq_mul, hmul_deriv]
  simp [H]

/-- `Theorem \ref{Te:Ravnotezni protoci}` (`\eqref{stacionarnost Kortevegovi fluidi}`,
`\eqref{tenzor napona equilibrium Kortevegovi fluidi}`,
`\eqref{toplotni protok equilibrium Kortevegovi fluidi}`): stationarity of the entropy
production with respect to $D_{ij}$ and $\theta_{,j}$ at an equilibrium state ($D = 0$,
$\nabla\theta = 0$) with $\theta \neq 0$ uniquely determines the equilibrium stress tensor
$t_{ij}^{eq}$ and forces the equilibrium heat flux $q_j^{eq} = 0$. -/
theorem korteweg_equilibrium_fluxes_of_stationarity {alpha : ℝ → ℝ → ℝ}
    {pFn : KortewegState → ℝ} {tFn : KortewegState → Mat3} {qFn : KortewegState → Vec3}
    {st : KortewegState} (htheta : st.theta ≠ 0)
    (hD : st.strain = 0) (hgradTh : st.gradTheta = 0)
    (halpha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ alpha p.1 p.2) (st.rho, st.theta))
    (hp : DifferentiableAt ℝ pFn st)
    (ht : ∀ a b : Fin 3, DifferentiableAt ℝ (fun s ↦ tFn s a b) st)
    (hq : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ qFn s k) st)
    (hstatD : ∀ i j : Fin 3,
      ksDStrain i j (fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)) st = 0)
    (hstatTh : ∀ j : Fin 3,
      ksDGradTheta j (fun s ↦ kStateEntropyProd alpha s (pFn s) (tFn s) (qFn s)) st = 0) :
    tFn st = kortewegEquilibriumStress alpha st (pFn st) ∧
      qFn st = kortewegEquilibriumHeatFlux := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hi := hstatD i j
    rw [ksDStrain_kStateEntropyProd_eq htheta hD hgradTh halpha hp ht hq i j] at hi
    rw [kortewegEquilibriumStress_apply]
    have hinv : (1 / st.theta) ≠ 0 := one_div_ne_zero htheta
    have hzero := (mul_eq_zero.mp hi).resolve_left hinv
    linarith
  · ext j
    have hj := hstatTh j
    rw [ksDGradTheta_kStateEntropyProd_eq htheta hD hgradTh halpha hp ht hq j] at hj
    have hinv2 : -(1 / st.theta ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 htheta))
    exact (mul_eq_zero.mp hj).resolve_left hinv2

/-- Constant-flux specialization of `Theorem \ref{Te:Ravnotezni protoci}` for fixed equilibrium
flux values `(tEq, qEq)` at `st` ($D = 0$, $\nabla\theta = 0$, $\theta \neq 0$). -/
theorem korteweg_equilibrium_const_fluxes_of_stationarity {alpha : ℝ → ℝ → ℝ}
    {st : KortewegState} {p : ℝ} {tEq : Mat3} {qEq : Vec3} (htheta : st.theta ≠ 0)
    (hD : st.strain = 0) (hgradTh : st.gradTheta = 0)
    (halpha : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ alpha q.1 q.2) (st.rho, st.theta))
    (hstatD : ∀ i j : Fin 3,
      ksDStrain i j (fun s ↦ kStateEntropyProd alpha s p tEq qEq) st = 0)
    (hstatTh : ∀ j : Fin 3,
      ksDGradTheta j (fun s ↦ kStateEntropyProd alpha s p tEq qEq) st = 0) :
    tEq = kortewegEquilibriumStress alpha st p ∧ qEq = 0 :=
  korteweg_equilibrium_fluxes_of_stationarity
    (pFn := fun _ ↦ p) (tFn := fun _ ↦ tEq) (qFn := fun _ ↦ qEq)
    htheta hD hgradTh halpha
    (differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (fun _ ↦ differentiableAt_const _) hstatD hstatTh

/-! ### Non-equilibrium constitutive relations (`Theorem \ref{Te:Neravnotezni Protoci}`) -/

/-- Non-equilibrium entropy production
`\eqref{Produkcija entropije neravnotezna Kortevegovi fluidi}` in terms of the non-equilibrium
fluxes $t_{ij}^\ast = t_{ij} - t_{ij}^{eq}$ and $q_j^\ast = q_j - q_j^{eq}$. -/
def kNonEquilibriumEntropyProd (alpha : ℝ → ℝ → ℝ) (st : KortewegState)
    (tStar : Mat3) (qStar : Vec3) : ℝ :=
  -(1 / st.theta ^ 2) * (∑ k : Fin 3, qStar k * st.gradTheta k) -
    (st.rho / st.theta ^ 2) *
      (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
      (∑ k : Fin 3, st.gradRho k * st.gradTheta k) *
      (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kronecker i j) +
    (1 / st.theta) * (∑ i : Fin 3, ∑ j : Fin 3, tStar i j * st.strain i j)

/-- Definitional unfolding of `kNonEquilibriumEntropyProd`. -/
theorem kNonEquilibriumEntropyProd_def (alpha : ℝ → ℝ → ℝ) (st : KortewegState)
    (tStar : Mat3) (qStar : Vec3) :
    kNonEquilibriumEntropyProd alpha st tStar qStar =
      -(1 / st.theta ^ 2) * (∑ k : Fin 3, qStar k * st.gradTheta k) -
        (st.rho / st.theta ^ 2) *
          (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
          (∑ k : Fin 3, st.gradRho k * st.gradTheta k) *
          (∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kronecker i j) +
        (1 / st.theta) * (∑ i : Fin 3, ∑ j : Fin 3, tStar i j * st.strain i j) := rfl

/-- Decomposition `\eqref{Produkcija entropije neravnotezna Kortevegovi fluidi}`: substituting
$t_{ij} = t_{ij}^{eq} + t_{ij}^\ast$ and $q_j = q_j^{eq} + q_j^\ast$ into `kStateEntropyProd`
eliminates all equilibrium capillary terms and yields `kNonEquilibriumEntropyProd`. -/
theorem korteweg_nonEquilibrium_entropyProd_decomp (alpha : ℝ → ℝ → ℝ) (st : KortewegState)
    (p : ℝ) (tStar : Mat3) (qStar : Vec3) :
    kStateEntropyProd alpha st p
        (kortewegEquilibriumStress alpha st p + tStar)
        (kortewegEquilibriumHeatFlux + qStar) =
      kNonEquilibriumEntropyProd alpha st tStar qStar := by
  simp only [kStateEntropyProd_def, kNonEquilibriumEntropyProd_def,
    kortewegEquilibriumStress_def, kortewegEquilibriumHeatFlux_def,
    zero_add, Pi.add_apply, Fin.sum_univ_three]
  ring

/-- Non-equilibrium stress tensor in Case 1 (entropic representation,
`\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`):
$t_{ij}^\ast = \nu D_{kk}\delta_{ij} + 2\mu D_{ij}^D$. -/
def kortewegNonEquilibriumStressCase1 (nu mu : ℝ) (st : KortewegState) : Mat3 :=
  fun i j ↦ nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j

/-- Definitional unfolding of `kortewegNonEquilibriumStressCase1`. -/
theorem kortewegNonEquilibriumStressCase1_def (nu mu : ℝ) (st : KortewegState) :
    kortewegNonEquilibriumStressCase1 nu mu st =
      fun i j ↦ nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j := rfl

/-- Component evaluation of `kortewegNonEquilibriumStressCase1`. -/
@[simp, grind =]
theorem kortewegNonEquilibriumStressCase1_apply (nu mu : ℝ) (st : KortewegState) (i j : Fin 3) :
    kortewegNonEquilibriumStressCase1 nu mu st i j =
      nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j := rfl

/-- Non-equilibrium heat flux in Case 1 (entropic representation,
`\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`):
$q_k^\ast = -\kappa \theta_{,k} - \rho[\alpha - \theta\partial_\theta\alpha] D_{jj} \rho_{,k}$. -/
def kortewegNonEquilibriumHeatFluxCase1 (alpha : ℝ → ℝ → ℝ) (kappa : ℝ)
    (st : KortewegState) : Vec3 :=
  WithLp.toLp 2 (fun k ↦
    -kappa * st.gradTheta k -
      st.rho * (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
        matTrace st.strain * st.gradRho k)

/-- Definitional unfolding of `kortewegNonEquilibriumHeatFluxCase1`. -/
theorem kortewegNonEquilibriumHeatFluxCase1_def (alpha : ℝ → ℝ → ℝ) (kappa : ℝ)
    (st : KortewegState) :
    kortewegNonEquilibriumHeatFluxCase1 alpha kappa st =
      WithLp.toLp 2 (fun k ↦
        -kappa * st.gradTheta k -
          st.rho * (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
            matTrace st.strain * st.gradRho k) := rfl

/-- Component evaluation of `kortewegNonEquilibriumHeatFluxCase1`. -/
@[simp, grind =]
theorem kortewegNonEquilibriumHeatFluxCase1_apply (alpha : ℝ → ℝ → ℝ) (kappa : ℝ)
    (st : KortewegState) (k : Fin 3) :
    kortewegNonEquilibriumHeatFluxCase1 alpha kappa st k =
      -kappa * st.gradTheta k -
        st.rho * (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
          matTrace st.strain * st.gradRho k := rfl

/-- Non-equilibrium stress tensor in Case 2 (energetic representation,
`\eqref{Konstitutivne relacije Kortevegovi fluidi-2}`):
$t_{ij}^\ast = \nu D_{kk}\delta_{ij} + 2\mu D_{ij}^D +
\frac{\rho}{\theta}[\alpha - \theta\partial_\theta\alpha](\rho_{,k}\theta_{,k})\delta_{ij}$. -/
def kortewegNonEquilibriumStressCase2 (alpha : ℝ → ℝ → ℝ) (nu mu : ℝ)
    (st : KortewegState) : Mat3 :=
  fun i j ↦
    nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j +
      (st.rho / st.theta) *
        (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
        (∑ k : Fin 3, st.gradRho k * st.gradTheta k) * kronecker i j

/-- Definitional unfolding of `kortewegNonEquilibriumStressCase2`. -/
theorem kortewegNonEquilibriumStressCase2_def (alpha : ℝ → ℝ → ℝ) (nu mu : ℝ)
    (st : KortewegState) :
    kortewegNonEquilibriumStressCase2 alpha nu mu st =
      fun i j ↦
        nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j +
          (st.rho / st.theta) *
            (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
            (∑ k : Fin 3, st.gradRho k * st.gradTheta k) * kronecker i j := rfl

/-- Component evaluation of `kortewegNonEquilibriumStressCase2`. -/
@[simp, grind =]
theorem kortewegNonEquilibriumStressCase2_apply (alpha : ℝ → ℝ → ℝ) (nu mu : ℝ)
    (st : KortewegState) (i j : Fin 3) :
    kortewegNonEquilibriumStressCase2 alpha nu mu st i j =
      nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j +
        (st.rho / st.theta) *
          (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
          (∑ k : Fin 3, st.gradRho k * st.gradTheta k) * kronecker i j := rfl

/-- Non-equilibrium heat flux in Case 2 (energetic representation,
`\eqref{Konstitutivne relacije Kortevegovi fluidi-2}`): $q_k^\ast = -\kappa\theta_{,k}$. -/
def kortewegNonEquilibriumHeatFluxCase2 (kappa : ℝ) (st : KortewegState) : Vec3 :=
  WithLp.toLp 2 (fun k ↦ -kappa * st.gradTheta k)

/-- Definitional unfolding of `kortewegNonEquilibriumHeatFluxCase2`. -/
theorem kortewegNonEquilibriumHeatFluxCase2_def (kappa : ℝ) (st : KortewegState) :
    kortewegNonEquilibriumHeatFluxCase2 kappa st =
      WithLp.toLp 2 (fun k ↦ -kappa * st.gradTheta k) := rfl

/-- Component evaluation of `kortewegNonEquilibriumHeatFluxCase2`. -/
@[simp, grind =]
theorem kortewegNonEquilibriumHeatFluxCase2_apply (kappa : ℝ) (st : KortewegState) (k : Fin 3) :
    kortewegNonEquilibriumHeatFluxCase2 kappa st k = -kappa * st.gradTheta k := rfl

/-- Quadratic form of the non-equilibrium entropy production
`\eqref{Entropijska nejednakost-konacna}`:
$\Sigma = \frac{\kappa}{\theta^2}|\nabla\theta|^2 + \frac{\nu}{\theta}(D_{kk})^2 +
\frac{2\mu}{\theta} D_{ij}^D D_{ij}^D$. -/
def kQuadraticEntropyProd (nu mu kappa : ℝ) (st : KortewegState) : ℝ :=
  (kappa / st.theta ^ 2) * (∑ k : Fin 3, st.gradTheta k * st.gradTheta k) +
    (nu / st.theta) * (matTrace st.strain) ^ 2 +
    (2 * mu / st.theta) * matContract (deviatoric st.strain) (deviatoric st.strain)

/-- Definitional unfolding of `kQuadraticEntropyProd`. -/
theorem kQuadraticEntropyProd_def (nu mu kappa : ℝ) (st : KortewegState) :
    kQuadraticEntropyProd nu mu kappa st =
      (kappa / st.theta ^ 2) * (∑ k : Fin 3, st.gradTheta k * st.gradTheta k) +
        (nu / st.theta) * (matTrace st.strain) ^ 2 +
        (2 * mu / st.theta) * matContract (deviatoric st.strain) (deviatoric st.strain) := rfl

/-- `Theorem \ref{Te:Neravnotezni Protoci}` (Case 1, `\eqref{Entropijska nejednakost-konacna}`):
evaluating the non-equilibrium entropy production on Case 1 fluxes yields the positive-definite
quadratic form `kQuadraticEntropyProd`. -/
theorem korteweg_case1_entropyProd_eq (alpha : ℝ → ℝ → ℝ) (nu mu kappa : ℝ)
    (st : KortewegState) :
    kNonEquilibriumEntropyProd alpha st
        (kortewegNonEquilibriumStressCase1 nu mu st)
        (kortewegNonEquilibriumHeatFluxCase1 alpha kappa st) =
      kQuadraticEntropyProd nu mu kappa st := by
  simp only [kNonEquilibriumEntropyProd_def, kQuadraticEntropyProd_def,
    kortewegNonEquilibriumStressCase1_apply, kortewegNonEquilibriumHeatFluxCase1_apply,
    deviatoric_def, matTrace_def, matContract_def, kronecker_def, Fin.sum_univ_three]
  norm_num
  ring

/-- `Theorem \ref{Te:Neravnotezni Protoci}` (Case 1,
`\eqref{Entropijska nejednakost Kortevegovi fluidi}`): for $\theta > 0$ and
$\nu, \mu, \kappa \ge 0$, Case 1 satisfies $\Sigma \ge 0$. -/
theorem korteweg_case1_entropyProd_nonneg (alpha : ℝ → ℝ → ℝ) {nu mu kappa : ℝ}
    {st : KortewegState} (htheta : 0 < st.theta)
    (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hkappa : 0 ≤ kappa) :
    0 ≤ kNonEquilibriumEntropyProd alpha st
      (kortewegNonEquilibriumStressCase1 nu mu st)
      (kortewegNonEquilibriumHeatFluxCase1 alpha kappa st) := by
  rw [korteweg_case1_entropyProd_eq, kQuadraticEntropyProd_def]
  have h1 : 0 ≤ (kappa / st.theta ^ 2) * (∑ k : Fin 3, st.gradTheta k * st.gradTheta k) := by
    have hs : 0 ≤ ∑ k : Fin 3, st.gradTheta k * st.gradTheta k :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (st.gradTheta k)
    exact mul_nonneg (div_nonneg hkappa (sq_nonneg st.theta)) hs
  have h2 : 0 ≤ (nu / st.theta) * (matTrace st.strain) ^ 2 :=
    mul_nonneg (div_nonneg hnu htheta.le) (sq_nonneg _)
  have h3 :
      0 ≤ (2 * mu / st.theta) *
        matContract (deviatoric st.strain) (deviatoric st.strain) := by
    have hc : 0 ≤ matContract (deviatoric st.strain) (deviatoric st.strain) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_self_nonneg (deviatoric st.strain i j)
    exact mul_nonneg (div_nonneg (by linarith) htheta.le) hc
  linarith

/-- `Theorem \ref{Te:Neravnotezni Protoci}` (Case 2, `\eqref{Entropijska nejednakost-konacna}`):
evaluating the non-equilibrium entropy production on Case 2 fluxes yields the same quadratic form
`kQuadraticEntropyProd`. -/
theorem korteweg_case2_entropyProd_eq (alpha : ℝ → ℝ → ℝ) (nu mu kappa : ℝ)
    (st : KortewegState) :
    kNonEquilibriumEntropyProd alpha st
        (kortewegNonEquilibriumStressCase2 alpha nu mu st)
        (kortewegNonEquilibriumHeatFluxCase2 kappa st) =
      kQuadraticEntropyProd nu mu kappa st := by
  simp only [kNonEquilibriumEntropyProd_def, kQuadraticEntropyProd_def,
    kortewegNonEquilibriumStressCase2_apply, kortewegNonEquilibriumHeatFluxCase2_apply,
    deviatoric_def, matTrace_def, matContract_def, kronecker_def, Fin.sum_univ_three]
  norm_num
  ring

/-- `Theorem \ref{Te:Neravnotezni Protoci}` (Case 2,
`\eqref{Entropijska nejednakost Kortevegovi fluidi}`): for $\theta > 0$ and
$\nu, \mu, \kappa \ge 0$, Case 2 satisfies $\Sigma \ge 0$. -/
theorem korteweg_case2_entropyProd_nonneg (alpha : ℝ → ℝ → ℝ) {nu mu kappa : ℝ}
    {st : KortewegState} (htheta : 0 < st.theta)
    (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hkappa : 0 ≤ kappa) :
    0 ≤ kNonEquilibriumEntropyProd alpha st
      (kortewegNonEquilibriumStressCase2 alpha nu mu st)
      (kortewegNonEquilibriumHeatFluxCase2 kappa st) := by
  rw [korteweg_case2_entropyProd_eq, kQuadraticEntropyProd_def]
  have h1 : 0 ≤ (kappa / st.theta ^ 2) * (∑ k : Fin 3, st.gradTheta k * st.gradTheta k) := by
    have hs : 0 ≤ ∑ k : Fin 3, st.gradTheta k * st.gradTheta k :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (st.gradTheta k)
    exact mul_nonneg (div_nonneg hkappa (sq_nonneg st.theta)) hs
  have h2 : 0 ≤ (nu / st.theta) * (matTrace st.strain) ^ 2 :=
    mul_nonneg (div_nonneg hnu htheta.le) (sq_nonneg _)
  have h3 :
      0 ≤ (2 * mu / st.theta) *
        matContract (deviatoric st.strain) (deviatoric st.strain) := by
    have hc : 0 ≤ matContract (deviatoric st.strain) (deviatoric st.strain) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_self_nonneg (deviatoric st.strain i j)
    exact mul_nonneg (div_nonneg (by linarith) htheta.le) hc
  linarith

/-- Equivalence of Case 1 and Case 2 when the cross-coupling coefficient
$\alpha(\rho,\theta) - \theta\,\partial_\theta\alpha(\rho,\theta)$ vanishes (e.g., when
$\alpha(\rho,\theta) = c(\rho)\,\theta$ or $\alpha = 0$). -/
theorem korteweg_case1_case2_collapse {alpha : ℝ → ℝ → ℝ} (nu mu kappa : ℝ)
    {st : KortewegState}
    (hcross : alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta = 0) :
    kortewegNonEquilibriumStressCase1 nu mu st =
        kortewegNonEquilibriumStressCase2 alpha nu mu st ∧
      kortewegNonEquilibriumHeatFluxCase1 alpha kappa st =
        kortewegNonEquilibriumHeatFluxCase2 kappa st := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [kortewegNonEquilibriumStressCase1_apply, kortewegNonEquilibriumStressCase2_apply, hcross]
  · ext k
    simp [kortewegNonEquilibriumHeatFluxCase1_apply, kortewegNonEquilibriumHeatFluxCase2_apply,
      hcross]

/-- Simplification of Case 1 and Case 2 when $\partial\alpha / \partial\theta = 0$
(temperature-independent capillary coefficient $\alpha(\rho)$): the cross-coupling factor
$\alpha - \theta\,\partial_\theta\alpha$ reduces to $\alpha(\rho,\theta)$, and both cases
coincide when $\alpha(\rho,\theta) = 0$. -/
theorem korteweg_case1_case2_collapse_of_const_alpha {alpha : ℝ → ℝ → ℝ} (nu mu kappa : ℝ)
    {st : KortewegState} (halpha_th : pDeriv2 alpha st.rho st.theta = 0) :
    (∀ i j : Fin 3,
      kortewegNonEquilibriumStressCase2 alpha nu mu st i j =
        kortewegNonEquilibriumStressCase1 nu mu st i j +
          (st.rho / st.theta) * alpha st.rho st.theta *
            (∑ k : Fin 3, st.gradRho k * st.gradTheta k) * kronecker i j) ∧
    (∀ k : Fin 3,
      kortewegNonEquilibriumHeatFluxCase1 alpha kappa st k =
        kortewegNonEquilibriumHeatFluxCase2 kappa st k -
          st.rho * alpha st.rho st.theta * matTrace st.strain * st.gradRho k) ∧
    (alpha st.rho st.theta = 0 →
      kortewegNonEquilibriumStressCase1 nu mu st =
          kortewegNonEquilibriumStressCase2 alpha nu mu st ∧
        kortewegNonEquilibriumHeatFluxCase1 alpha kappa st =
          kortewegNonEquilibriumHeatFluxCase2 kappa st) := by
  refine ⟨fun i j ↦ ?_, fun k ↦ ?_, fun h0 ↦ ?_⟩
  · simp [kortewegNonEquilibriumStressCase1_apply, kortewegNonEquilibriumStressCase2_apply,
      halpha_th]
  · simp [kortewegNonEquilibriumHeatFluxCase1_apply, kortewegNonEquilibriumHeatFluxCase2_apply,
      halpha_th]
  · exact korteweg_case1_case2_collapse nu mu kappa (by simp [halpha_th, h0])

/-! ### Intended-domain non-vacuity check -/

/-- Joint intended-domain non-vacuity witness for Section 4.6: on a non-degenerate Korteweg state
with positive density and temperature ($\rho = 2$, $\theta = 3$), non-zero density gradient
and Laplacian, non-zero temperature gradient and strain rate, and positive viscosities and
thermal conductivity ($\nu = 1$, $\mu = 1$, $\kappa = 1$), the equilibrium stress tensor is
symmetric and non-trivial, the equilibrium state ($D = 0, \nabla\theta = 0$) has zero entropy
production despite $\nabla\rho \neq 0$, and both Case 1 and Case 2 non-equilibrium constitutive
relations produce strictly positive entropy production. -/
theorem korteweg_constitutive_nonvacuous :
    let alpha : ℝ → ℝ → ℝ := fun _ theta ↦ theta
    let stEq : KortewegState :=
      ⟨2, vecBasis 0, matBasis 0 0, 3, 0, 0⟩
    let stNonEq : KortewegState :=
      ⟨2, vecBasis 0, matBasis 0 0, 3, vecBasis 1, matBasis 0 0⟩
    IsSymmetricMat (kortewegEquilibriumStress alpha stEq 5) ∧
      kortewegEquilibriumStress alpha stEq 5 0 0 ≠
        kortewegEquilibriumStress alpha stEq 5 1 1 ∧
      kStateEntropyProd alpha stEq 5 (kortewegEquilibriumStress alpha stEq 5)
        kortewegEquilibriumHeatFlux = 0 ∧
      0 < kStateEntropyProd alpha stNonEq 5
        (kortewegEquilibriumStress alpha stNonEq 5 +
          kortewegNonEquilibriumStressCase1 1 1 stNonEq)
        (kortewegEquilibriumHeatFlux +
          kortewegNonEquilibriumHeatFluxCase1 alpha 1 stNonEq) ∧
      0 < kStateEntropyProd alpha stNonEq 5
        (kortewegEquilibriumStress alpha stNonEq 5 +
          kortewegNonEquilibriumStressCase2 alpha 1 1 stNonEq)
        (kortewegEquilibriumHeatFlux +
          kortewegNonEquilibriumHeatFluxCase2 1 stNonEq) := by
  intro alpha stEq stNonEq
  have hsym : IsSymmetricMat (kortewegEquilibriumStress alpha stEq 5) :=
    kortewegEquilibriumStress_isSymmetric alpha stEq 5
  have hneq : kortewegEquilibriumStress alpha stEq 5 0 0 ≠
      kortewegEquilibriumStress alpha stEq 5 1 1 := by
    simp [kortewegEquilibriumStress_apply, alpha, stEq, vecBasis_apply]
  have heq0 : kStateEntropyProd alpha stEq 5 (kortewegEquilibriumStress alpha stEq 5)
      kortewegEquilibriumHeatFlux = 0 :=
    korteweg_equilibrium_sufficient alpha rfl rfl _ _ _
  have hpos1 : 0 < kStateEntropyProd alpha stNonEq 5
      (kortewegEquilibriumStress alpha stNonEq 5 +
        kortewegNonEquilibriumStressCase1 1 1 stNonEq)
      (kortewegEquilibriumHeatFlux +
        kortewegNonEquilibriumHeatFluxCase1 alpha 1 stNonEq) := by
    rw [korteweg_nonEquilibrium_entropyProd_decomp, korteweg_case1_entropyProd_eq,
      kQuadraticEntropyProd_def]
    simp only [stNonEq, matTrace_def, deviatoric_def, matContract_def, kronecker_def,
      vecBasis_apply, matBasis_apply, Fin.sum_univ_three]
    norm_num
  have hpos2 : 0 < kStateEntropyProd alpha stNonEq 5
      (kortewegEquilibriumStress alpha stNonEq 5 +
        kortewegNonEquilibriumStressCase2 alpha 1 1 stNonEq)
      (kortewegEquilibriumHeatFlux +
        kortewegNonEquilibriumHeatFluxCase2 1 stNonEq) := by
    rw [korteweg_nonEquilibrium_entropyProd_decomp, korteweg_case2_entropyProd_eq,
      kQuadraticEntropyProd_def]
    simp only [stNonEq, matTrace_def, deviatoric_def, matContract_def, kronecker_def,
      vecBasis_apply, matBasis_apply, Fin.sum_univ_three]
    norm_num
  exact ⟨hsym, hneq, heq0, hpos1, hpos2⟩

end Papers.arxiv_2604_26846
