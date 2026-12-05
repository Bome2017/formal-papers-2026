module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2604_26846.FluidFields

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Constitutive State Spaces, Multipliers, and Entropy Derivative Operators

Defines the canonical state-space carriers, constitutive closures, Lagrange multipliers, partial
and total entropy derivative operators, extended entropy balance expressions, and state-space
chain rules for Euler fluids (Section 3) and Korteweg fluids (Section 4) of `arXiv:2604.26846v1`.

## Main declarations

- `Papers.arxiv_2604_26846.ThermoFluidFields`: hydrodynamic fields $(\rho, \mathbf{v}, \theta)$
  on $\mathbb{R} \times \mathbb{R}^3$.
- `Papers.arxiv_2604_26846.EulerConstitutive`, `Papers.arxiv_2604_26846.EulerMultipliers`,
  `Papers.arxiv_2604_26846.EulerThermoRelations`,
  `Papers.arxiv_2604_26846.eulerExtendedEntropyLHS`: constitutive closure, thermodynamic
  relations, and extended entropy balance for Euler fluids.
- `Papers.arxiv_2604_26846.KortewegSubState`, `Papers.arxiv_2604_26846.KortewegState`:
  canonical normed vector spaces for
  $\mathcal{C}_s = \{\rho, \rho_{,k}, \rho_{,kl}, \theta_{,k}, D_{kl}\}$ and
  $\mathcal{C} = \{\rho, \rho_{,k}, \rho_{,kl}, \theta, \theta_{,k}, D_{kl}\}$.
- `Papers.arxiv_2604_26846.ksDirDeriv`, `Papers.arxiv_2604_26846.ksDRho`,
  `Papers.arxiv_2604_26846.ksDGradRho`, `Papers.arxiv_2604_26846.ksDHessRho`,
  `Papers.arxiv_2604_26846.ksDTheta`, `Papers.arxiv_2604_26846.ksDGradTheta`,
  `Papers.arxiv_2604_26846.ksDStrain`, `Papers.arxiv_2604_26846.ksDE`,
  `Papers.arxiv_2604_26846.subDRho`: partial derivative operators on $\mathcal{C}$ and
  $\mathbb{R} \times \mathcal{C}_s$.
- `Papers.arxiv_2604_26846.KortewegConstitutive`,
  `Papers.arxiv_2604_26846.KortewegMultipliers`,
  `Papers.arxiv_2604_26846.KortewegThermoRelations`,
  `Papers.arxiv_2604_26846.HeidaMalekEnergy`: constitutive closures, total derivatives
  `\eqref{totalni izvod}`, and Heida–Málek energy decomposition.

## Source correspondence

Corresponds to Sections 3.2–3.3, 4.2–4.3, 4.8, and Appendix A.2 of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2604_26846

/-! ### Hydrodynamic spacetime fields -/

/-- Spacetime hydrodynamic fields: mass density $\rho(t, x)$, velocity $\mathbf{v}(t, x)$,
and absolute temperature $\theta(t, x)$. -/
@[ext]
structure ThermoFluidFields where
  /-- Mass density field $\rho(t, x)$. -/
  rho : ℝ → Vec3 → ℝ
  /-- Velocity field $\mathbf{v}(t, x)$. -/
  v : ℝ → Vec3 → Vec3
  /-- Temperature field $\theta(t, x)$. -/
  theta : ℝ → Vec3 → ℝ

/-! ### Euler fluid constitutive functions, partial derivatives, and multipliers -/

/-- Partial derivative with respect to the first scalar argument (`∂f/∂a`) on `ℝ → ℝ → F`. -/
def pDeriv1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (a b : ℝ) : F :=
  fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, b) (1, 0)

/-- Definitional unfolding of `pDeriv1`. -/
theorem pDeriv1_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (a b : ℝ) :
    pDeriv1 f a b = fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, b) (1, 0) := rfl

/-- Partial derivative with respect to the second scalar argument (`∂f/∂b`) on `ℝ → ℝ → F`. -/
def pDeriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (a b : ℝ) : F :=
  fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, b) (0, 1)

/-- Definitional unfolding of `pDeriv2`. -/
theorem pDeriv2_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (a b : ℝ) :
    pDeriv2 f a b = fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, b) (0, 1) := rfl

/-- Coordinate basis evaluation of a continuous linear map on `ℝ × ℝ`. -/
theorem clm_prod_real_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ℝ × ℝ) →L[ℝ] F) (p : ℝ × ℝ) :
    L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
  have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hp, map_add, map_smul, map_smul]

/-- Constitutive functions for an Euler fluid on state space $\{\rho, \theta\}$,
comprising specific internal energy $e(\rho,\theta)$, thermodynamic pressure $p(\rho,\theta)$,
entropy function $s(e,\rho)$ (`\eqref{konstitutivne relacije s hipoteza 1 Ojlerovi fluidi}`),
and entropy flux $\varphi(\rho,\theta)$. -/
@[ext]
structure EulerConstitutive where
  /-- Specific internal energy $e(\rho, \theta)$. -/
  eFn : ℝ → ℝ → ℝ
  /-- Thermodynamic pressure $p(\rho, \theta)$. -/
  pFn : ℝ → ℝ → ℝ
  /-- Entropy constitutive function $s(e, \rho)$. -/
  sBaseFn : ℝ → ℝ → ℝ
  /-- Entropy flux $\varphi(\rho, \theta)$. -/
  phiFn : ℝ → ℝ → Vec3

/-- Euler stress tensor $t_{ij}(\rho,\theta) = -p(\rho,\theta)\delta_{ij}$
(`\eqref{KonstitutivneRelacije-Ojler2}`). -/
def EulerConstitutive.stressFn (C : EulerConstitutive) (rho theta : ℝ) : Mat3 :=
  fun i j ↦ -(C.pFn rho theta) * kronecker i j

/-- Evaluation of `EulerConstitutive.stressFn`. -/
@[simp, grind =]
theorem eulerStressFn_apply (C : EulerConstitutive) (rho theta : ℝ) (i j : Fin 3) :
    C.stressFn rho theta i j = -(C.pFn rho theta) * kronecker i j := rfl

/-- Euler heat flux $q(\rho,\theta) = 0$ (`\eqref{KonstitutivneRelacije-Ojler2}`). -/
def EulerConstitutive.heatFluxFn (_ : EulerConstitutive) (_ _ : ℝ) : Vec3 := 0

/-- Definitional evaluation of `EulerConstitutive.heatFluxFn`. -/
@[simp, grind =]
theorem eulerHeatFluxFn_eq (C : EulerConstitutive) (rho theta : ℝ) :
    C.heatFluxFn rho theta = 0 := rfl

/-- Composite specific entropy $s(\rho,\theta) = s_{\mathrm{base}}(e(\rho,\theta), \rho)$
(`\eqref{konstitutivne relacije s hipoteza 1 Ojlerovi fluidi}`). -/
def EulerConstitutive.sTotalFn (C : EulerConstitutive) (rho theta : ℝ) : ℝ :=
  C.sBaseFn (C.eFn rho theta) rho

/-- Definitional unfolding of `EulerConstitutive.sTotalFn`. -/
theorem eulerSTotalFn_def (C : EulerConstitutive) (rho theta : ℝ) :
    C.sTotalFn rho theta = C.sBaseFn (C.eFn rho theta) rho := rfl

/-- Total density derivative `\eqref{totalni izvod Ojlerovi fluidi}`:
$\overline{\partial s / \partial \rho} = (\partial s/\partial e)(\partial e/\partial \rho) +
\partial s/\partial \rho$. -/
def EulerConstitutive.totalRho (C : EulerConstitutive) (rho theta : ℝ) : ℝ :=
  pDeriv1 C.sBaseFn (C.eFn rho theta) rho * pDeriv1 C.eFn rho theta +
    pDeriv2 C.sBaseFn (C.eFn rho theta) rho

/-- Definitional unfolding of `EulerConstitutive.totalRho`. -/
theorem eulerTotalRho_def (C : EulerConstitutive) (rho theta : ℝ) :
    C.totalRho rho theta =
      pDeriv1 C.sBaseFn (C.eFn rho theta) rho * pDeriv1 C.eFn rho theta +
        pDeriv2 C.sBaseFn (C.eFn rho theta) rho := rfl

/-- Total temperature derivative `\eqref{totalni izvod Ojlerovi fluidi}`:
$\overline{\partial s / \partial \theta} = (\partial s/\partial e)(\partial e/\partial \theta)$. -/
def EulerConstitutive.totalTheta (C : EulerConstitutive) (rho theta : ℝ) : ℝ :=
  pDeriv1 C.sBaseFn (C.eFn rho theta) rho * pDeriv2 C.eFn rho theta

/-- Definitional unfolding of `EulerConstitutive.totalTheta`. -/
theorem eulerTotalTheta_def (C : EulerConstitutive) (rho theta : ℝ) :
    C.totalTheta rho theta =
      pDeriv1 C.sBaseFn (C.eFn rho theta) rho * pDeriv2 C.eFn rho theta := rfl

/-- Chain rule for the total derivative of Euler specific entropy as a `HasFDerivAt` statement. -/
private theorem hasFDerivAt_eulerSTotalFn (C : EulerConstitutive) {rho theta : ℝ}
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn rho theta, rho)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ C.sTotalFn p.1 p.2)
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn rho theta, rho)).comp
        ((fderiv ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta)).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) (rho, theta) := by
  have hs' : HasFDerivAt (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2) (C.eFn rho theta, rho))
      ((fun q : ℝ × ℝ ↦ (C.eFn q.1 q.2, q.1)) (rho, theta)) :=
    hs.hasFDerivAt
  simpa only [Function.comp_def, eulerSTotalFn_def] using
    hs'.comp (rho, theta) (he.hasFDerivAt.prodMk hasFDerivAt_fst)

/-- Chain rule for `pDeriv1 C.sTotalFn`. -/
theorem pDeriv1_eulerSTotalFn (C : EulerConstitutive) {rho theta : ℝ}
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn rho theta, rho)) :
    pDeriv1 C.sTotalFn rho theta = C.totalRho rho theta := by
  simp only [pDeriv1_def, eulerTotalRho_def]
  rw [(hasFDerivAt_eulerSTotalFn C he hs).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
  rw [clm_prod_real_apply (fderiv ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
    (C.eFn rho theta, rho))]
  simp only [smul_eq_mul, one_mul, mul_comm]
  rfl

/-- Chain rule for `pDeriv2 C.sTotalFn`. -/
theorem pDeriv2_eulerSTotalFn (C : EulerConstitutive) {rho theta : ℝ}
    (he : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.eFn p.1 p.2) (rho, theta))
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
      (C.eFn rho theta, rho)) :
    pDeriv2 C.sTotalFn rho theta = C.totalTheta rho theta := by
  simp only [pDeriv2_def, eulerTotalTheta_def]
  rw [(hasFDerivAt_eulerSTotalFn C he hs).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
  rw [clm_prod_real_apply (fderiv ℝ (fun p : ℝ × ℝ ↦ C.sBaseFn p.1 p.2)
    (C.eFn rho theta, rho))]
  simp only [smul_eq_mul, zero_mul, add_zero]
  rw [mul_comm]
  rfl

/-- Equilibrium thermodynamic relations `\eqref{konstitutivne relacije s hipoteza 2 Ojlerovi
fluidi}` for an Euler constitutive closure at $(\rho, \theta)$. -/
def EulerThermoRelations (C : EulerConstitutive) (rho theta : ℝ) : Prop :=
  pDeriv1 C.sBaseFn (C.eFn rho theta) rho = 1 / theta ∧
    pDeriv2 C.sBaseFn (C.eFn rho theta) rho = -(C.pFn rho theta) / (theta * rho ^ 2)

/-- Iff unfolding of `EulerThermoRelations`. -/
@[simp, grind =]
theorem eulerThermoRelations_iff (C : EulerConstitutive) (rho theta : ℝ) :
    EulerThermoRelations C rho theta ↔
      pDeriv1 C.sBaseFn (C.eFn rho theta) rho = 1 / theta ∧
        pDeriv2 C.sBaseFn (C.eFn rho theta) rho = -(C.pFn rho theta) / (theta * rho ^ 2) :=
  Iff.rfl

/-- Lagrange multipliers $(\Lambda^\rho, \Lambda^{\mathbf{v}}, \Lambda^e)$ for Euler fluids. -/
@[ext]
structure EulerMultipliers where
  /-- Mass conservation multiplier $\Lambda^\rho$. -/
  lamRho : ℝ
  /-- Momentum conservation multipliers $\Lambda^{v_i}$. -/
  lamV : Vec3
  /-- Energy conservation multiplier $\Lambda^e$. -/
  lamE : ℝ

/-- Euler fluid specific internal energy evaluated on spacetime fields `F`. -/
def eulerEField (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : ℝ :=
  C.eFn (F.rho t x) (F.theta t x)

/-- Definitional unfolding of `eulerEField`. -/
@[simp, grind =]
theorem eulerEField_def (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) :
    eulerEField F C t x = C.eFn (F.rho t x) (F.theta t x) := rfl

/-- Euler fluid specific entropy evaluated on spacetime fields `F`. -/
def eulerSField (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : ℝ :=
  C.sTotalFn (F.rho t x) (F.theta t x)

/-- Definitional unfolding of `eulerSField`. -/
@[simp, grind =]
theorem eulerSField_def (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) :
    eulerSField F C t x = C.sTotalFn (F.rho t x) (F.theta t x) := rfl

/-- Euler fluid stress tensor evaluated on spacetime fields `F`. -/
def eulerTField (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : Mat3 :=
  C.stressFn (F.rho t x) (F.theta t x)

/-- Definitional unfolding of `eulerTField`. -/
@[simp, grind =]
theorem eulerTField_def (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) :
    eulerTField F C t x = C.stressFn (F.rho t x) (F.theta t x) := rfl

/-- Euler fluid heat flux evaluated on spacetime fields `F`. -/
def eulerQField (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : Vec3 :=
  C.heatFluxFn (F.rho t x) (F.theta t x)

/-- Definitional unfolding of `eulerQField`. -/
@[simp, grind =]
theorem eulerQField_def (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) :
    eulerQField F C t x = C.heatFluxFn (F.rho t x) (F.theta t x) := rfl

/-- Euler fluid entropy flux evaluated on spacetime fields `F`. -/
def eulerPhiField (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) : Vec3 :=
  C.phiFn (F.rho t x) (F.theta t x)

/-- Definitional unfolding of `eulerPhiField`. -/
@[simp, grind =]
theorem eulerPhiField_def (F : ThermoFluidFields) (C : EulerConstitutive) (t : ℝ) (x : Vec3) :
    eulerPhiField F C t x = C.phiFn (F.rho t x) (F.theta t x) := rfl

/-- Extended entropy inequality left-hand side `\eqref{prosirena entropijska nejednakost Ojlerovi
fluidi}` for Euler fluids at `(t, x)`. -/
def eulerExtendedEntropyLHS (F : ThermoFluidFields) (C : EulerConstitutive)
    (L : EulerMultipliers) (t : ℝ) (x : Vec3) : ℝ :=
  entropyBalanceLHS F.rho F.v (eulerSField F C) (eulerPhiField F C) t x -
    L.lamRho * massBalanceLHS F.rho F.v t x -
    (∑ i : Fin 3, L.lamV i * momentumBalanceLHS F.rho F.v (eulerTField F C) t x i) -
    L.lamE * energyBalanceLHS F.rho F.v (eulerEField F C) (eulerTField F C)
      (eulerQField F C) t x

/-- Definitional unfolding of `eulerExtendedEntropyLHS`. -/
theorem eulerExtendedEntropyLHS_def (F : ThermoFluidFields) (C : EulerConstitutive)
    (L : EulerMultipliers) (t : ℝ) (x : Vec3) :
    eulerExtendedEntropyLHS F C L t x =
      entropyBalanceLHS F.rho F.v (eulerSField F C) (eulerPhiField F C) t x -
        L.lamRho * massBalanceLHS F.rho F.v t x -
        (∑ i : Fin 3, L.lamV i * momentumBalanceLHS F.rho F.v (eulerTField F C) t x i) -
        L.lamE * energyBalanceLHS F.rho F.v (eulerEField F C) (eulerTField F C)
          (eulerQField F C) t x := rfl

/-! ### Korteweg constitutive state spaces $\mathcal{C}_s$ and $\mathcal{C}$ -/

/-- Temperature-free constitutive state space $\mathcal{C}_s =
\{\rho, \rho_{,k}, \rho_{,kl}, \theta_{,k}, D_{kl}\}$ (`\eqref{CSS-subset_Korteweg}`). -/
@[ext]
structure KortewegSubState where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Density gradient $\rho_{,k}$. -/
  gradRho : Vec3
  /-- Density Hessian $\rho_{,kl}$. -/
  hessRho : Mat3
  /-- Temperature gradient $\theta_{,k}$. -/
  gradTheta : Vec3
  /-- Symmetric velocity gradient $D_{kl}$. -/
  strain : Mat3

/-- Product representation of `KortewegSubState` for transferring normed linear structure. -/
abbrev KortewegSubStateProd := ℝ × Vec3 × Mat3 × Vec3 × Mat3

/-- Canonical bijection from `KortewegSubState` to `KortewegSubStateProd`. -/
def KortewegSubState.toProd (s : KortewegSubState) : KortewegSubStateProd :=
  (s.rho, s.gradRho, s.hessRho, s.gradTheta, s.strain)

/-- Inverse bijection from `KortewegSubStateProd` to `KortewegSubState`. -/
def KortewegSubState.ofProd (p : KortewegSubStateProd) : KortewegSubState :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Injectivity of `KortewegSubState.toProd`. -/
theorem KortewegSubState.toProd_injective : Function.Injective KortewegSubState.toProd := by
  intro a b h
  refine KortewegSubState.ext ?_ ?_ ?_ ?_ ?_
  · exact congrArg Prod.fst h
  · exact congrArg (fun p ↦ p.2.1) h
  · exact congrArg (fun p ↦ p.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.2) h

instance instNormedAddCommGroupKortewegSubState : NormedAddCommGroup KortewegSubState :=
  let _ : Zero KortewegSubState := ⟨⟨0, 0, 0, 0, 0⟩⟩
  let _ : Add KortewegSubState :=
    ⟨fun a b ↦ ⟨a.rho + b.rho, a.gradRho + b.gradRho, a.hessRho + b.hessRho,
      a.gradTheta + b.gradTheta, a.strain + b.strain⟩⟩
  let _ : Neg KortewegSubState :=
    ⟨fun a ↦ ⟨-a.rho, -a.gradRho, -a.hessRho, -a.gradTheta, -a.strain⟩⟩
  let _ : Sub KortewegSubState :=
    ⟨fun a b ↦ ⟨a.rho - b.rho, a.gradRho - b.gradRho, a.hessRho - b.hessRho,
      a.gradTheta - b.gradTheta, a.strain - b.strain⟩⟩
  let _ : SMul ℕ KortewegSubState :=
    ⟨fun n a ↦ ⟨n • a.rho, n • a.gradRho, n • a.hessRho, n • a.gradTheta, n • a.strain⟩⟩
  let _ : SMul ℤ KortewegSubState :=
    ⟨fun n a ↦ ⟨n • a.rho, n • a.gradRho, n • a.hessRho, n • a.gradTheta, n • a.strain⟩⟩
  let _ : AddCommGroup KortewegSubState :=
    KortewegSubState.toProd_injective.addCommGroup KortewegSubState.toProd
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let f : KortewegSubState →+ KortewegSubStateProd :=
    { toFun := KortewegSubState.toProd, map_zero' := rfl, map_add' _ _ := rfl }
  NormedAddCommGroup.induced KortewegSubState KortewegSubStateProd
    f KortewegSubState.toProd_injective

/-- Additive monoid embedding of `KortewegSubState` into `KortewegSubStateProd`. -/
def KortewegSubState.toProdHom : KortewegSubState →+ KortewegSubStateProd where
  toFun := KortewegSubState.toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance instNormedSpaceKortewegSubState : NormedSpace ℝ KortewegSubState :=
  let _ : SMul ℝ KortewegSubState :=
    ⟨fun c a ↦ ⟨c • a.rho, c • a.gradRho, c • a.hessRho, c • a.gradTheta, c • a.strain⟩⟩
  let _ : Module ℝ KortewegSubState :=
    KortewegSubState.toProd_injective.module ℝ KortewegSubState.toProdHom (fun _ _ ↦ rfl)
  { norm_smul_le := fun a b ↦ by
      change ‖KortewegSubState.toProd (a • b)‖ ≤ ‖a‖ * ‖KortewegSubState.toProd b‖
      exact norm_smul_le a (KortewegSubState.toProd b) }

@[simp, grind =] theorem KortewegSubState.zero_rho : (0 : KortewegSubState).rho = 0 := rfl
@[simp, grind =] theorem KortewegSubState.zero_gradRho :
    (0 : KortewegSubState).gradRho = 0 := rfl
@[simp, grind =] theorem KortewegSubState.zero_hessRho :
    (0 : KortewegSubState).hessRho = 0 := rfl
@[simp, grind =] theorem KortewegSubState.zero_gradTheta :
    (0 : KortewegSubState).gradTheta = 0 := rfl
@[simp, grind =] theorem KortewegSubState.zero_strain :
    (0 : KortewegSubState).strain = 0 := rfl
@[simp, grind =] theorem KortewegSubState.add_rho (a b : KortewegSubState) :
    (a + b).rho = a.rho + b.rho := rfl
@[simp, grind =] theorem KortewegSubState.add_gradRho (a b : KortewegSubState) :
    (a + b).gradRho = a.gradRho + b.gradRho := rfl
@[simp, grind =] theorem KortewegSubState.add_hessRho (a b : KortewegSubState) :
    (a + b).hessRho = a.hessRho + b.hessRho := rfl
@[simp, grind =] theorem KortewegSubState.add_gradTheta (a b : KortewegSubState) :
    (a + b).gradTheta = a.gradTheta + b.gradTheta := rfl
@[simp, grind =] theorem KortewegSubState.add_strain (a b : KortewegSubState) :
    (a + b).strain = a.strain + b.strain := rfl
@[simp, grind =] theorem KortewegSubState.smul_rho (c : ℝ) (a : KortewegSubState) :
    (c • a).rho = c * a.rho := rfl
@[simp, grind =] theorem KortewegSubState.smul_gradRho (c : ℝ) (a : KortewegSubState) :
    (c • a).gradRho = c • a.gradRho := rfl
@[simp, grind =] theorem KortewegSubState.smul_hessRho (c : ℝ) (a : KortewegSubState) :
    (c • a).hessRho = c • a.hessRho := rfl
@[simp, grind =] theorem KortewegSubState.smul_gradTheta (c : ℝ) (a : KortewegSubState) :
    (c • a).gradTheta = c • a.gradTheta := rfl
@[simp, grind =] theorem KortewegSubState.smul_strain (c : ℝ) (a : KortewegSubState) :
    (c • a).strain = c • a.strain := rfl

/-- Linear isometry equivalence between `KortewegSubState` and `KortewegSubStateProd`. -/
def kortewegSubStateLIE : KortewegSubState ≃ₗᵢ[ℝ] KortewegSubStateProd where
  toFun := KortewegSubState.toProd
  invFun := KortewegSubState.ofProd
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨a, b, c, d, e⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Continuous linear equivalence between `KortewegSubState` and `KortewegSubStateProd`. -/
def kortewegSubStateEquiv : KortewegSubState ≃L[ℝ] KortewegSubStateProd :=
  kortewegSubStateLIE.toContinuousLinearEquiv

/-- Basis vector of `KortewegSubState` along $\rho$. -/
def subBasisRho : KortewegSubState := ⟨1, 0, 0, 0, 0⟩
/-- Basis vector of `KortewegSubState` along $\rho_{,k}$. -/
def subBasisGradRho (k : Fin 3) : KortewegSubState := ⟨0, vecBasis k, 0, 0, 0⟩
/-- Basis vector of `KortewegSubState` along $\rho_{,kl}$. -/
def subBasisHessRho (k l : Fin 3) : KortewegSubState := ⟨0, 0, matBasis k l, 0, 0⟩
/-- Basis vector of `KortewegSubState` along $\theta_{,k}$. -/
def subBasisGradTheta (k : Fin 3) : KortewegSubState := ⟨0, 0, 0, vecBasis k, 0⟩
/-- Basis vector of `KortewegSubState` along $D_{kl}$. -/
def subBasisStrain (k l : Fin 3) : KortewegSubState := ⟨0, 0, 0, 0, matBasis k l⟩

/-- Projection `KortewegSubState →+ ℝ` for `.rho`. -/
private def subRhoHom : KortewegSubState →+ ℝ :=
  { toFun := KortewegSubState.rho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def subGradRhoHom : KortewegSubState →+ Vec3 :=
  { toFun := KortewegSubState.gradRho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def subHessRhoHom : KortewegSubState →+ Mat3 :=
  { toFun := KortewegSubState.hessRho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def subGradThetaHom : KortewegSubState →+ Vec3 :=
  { toFun := KortewegSubState.gradTheta, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def subStrainHom : KortewegSubState →+ Mat3 :=
  { toFun := KortewegSubState.strain, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

@[simp] private theorem sub_sum_rho {ι : Type*} (s : Finset ι) (f : ι → KortewegSubState) :
    (∑ i ∈ s, f i).rho = ∑ i ∈ s, (f i).rho := map_sum subRhoHom f s
@[simp] private theorem sub_sum_gradRho {ι : Type*} (s : Finset ι) (f : ι → KortewegSubState) :
    (∑ i ∈ s, f i).gradRho = ∑ i ∈ s, (f i).gradRho := map_sum subGradRhoHom f s
@[simp] private theorem sub_sum_hessRho {ι : Type*} (s : Finset ι) (f : ι → KortewegSubState) :
    (∑ i ∈ s, f i).hessRho = ∑ i ∈ s, (f i).hessRho := map_sum subHessRhoHom f s
@[simp] private theorem sub_sum_gradTheta {ι : Type*} (s : Finset ι)
    (f : ι → KortewegSubState) :
    (∑ i ∈ s, f i).gradTheta = ∑ i ∈ s, (f i).gradTheta := map_sum subGradThetaHom f s
@[simp] private theorem sub_sum_strain {ι : Type*} (s : Finset ι) (f : ι → KortewegSubState) :
    (∑ i ∈ s, f i).strain = ∑ i ∈ s, (f i).strain := map_sum subStrainHom f s

/-- Basis expansion of an arbitrary `sub : KortewegSubState`. -/
theorem subState_eq_sum_basis (sub : KortewegSubState) :
    sub = sub.rho • subBasisRho +
      (∑ k : Fin 3, sub.gradRho k • subBasisGradRho k) +
      (∑ k : Fin 3, ∑ l : Fin 3, sub.hessRho k l • subBasisHessRho k l) +
      (∑ k : Fin 3, sub.gradTheta k • subBasisGradTheta k) +
      (∑ k : Fin 3, ∑ l : Fin 3, sub.strain k l • subBasisStrain k l) := by
  refine KortewegSubState.ext ?_ ?_ ?_ ?_ ?_
  · simp [subBasisRho, subBasisGradRho, subBasisHessRho, subBasisGradTheta, subBasisStrain]
  · simpa [subBasisRho, subBasisGradRho, subBasisHessRho, subBasisGradTheta, subBasisStrain] using
      vec3_eq_sum_single sub.gradRho
  · simpa [subBasisRho, subBasisGradRho, subBasisHessRho, subBasisGradTheta, subBasisStrain] using
      mat_eq_sum_matBasis sub.hessRho
  · simpa [subBasisRho, subBasisGradRho, subBasisHessRho, subBasisGradTheta, subBasisStrain] using
      vec3_eq_sum_single sub.gradTheta
  · simpa [subBasisRho, subBasisGradRho, subBasisHessRho, subBasisGradTheta, subBasisStrain] using
      mat_eq_sum_matBasis sub.strain

/-- Evaluation of a continuous linear map on `KortewegSubState` via basis vectors. -/
theorem clm_subState_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : KortewegSubState →L[ℝ] F) (sub : KortewegSubState) :
    L sub = sub.rho • L subBasisRho +
      (∑ k : Fin 3, sub.gradRho k • L (subBasisGradRho k)) +
      (∑ k : Fin 3, ∑ l : Fin 3, sub.hessRho k l • L (subBasisHessRho k l)) +
      (∑ k : Fin 3, sub.gradTheta k • L (subBasisGradTheta k)) +
      (∑ k : Fin 3, ∑ l : Fin 3, sub.strain k l • L (subBasisStrain k l)) := by
  conv_lhs => rw [subState_eq_sum_basis sub]
  simp only [map_add, map_sum, map_smul]

/-- Full Korteweg constitutive state space $\mathcal{C} =
\{\rho, \rho_{,k}, \rho_{,kl}, \theta, \theta_{,k}, D_{kl}\}$ (`\eqref{CSS_Korteweg}`). -/
@[ext]
structure KortewegState where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Density gradient $\rho_{,k}$. -/
  gradRho : Vec3
  /-- Density Hessian $\rho_{,kl}$. -/
  hessRho : Mat3
  /-- Absolute temperature $\theta$. -/
  theta : ℝ
  /-- Temperature gradient $\theta_{,k}$. -/
  gradTheta : Vec3
  /-- Symmetric velocity gradient $D_{kl}$. -/
  strain : Mat3

/-- Product representation of `KortewegState` for transferring normed linear structure. -/
abbrev KortewegStateProd := ℝ × Vec3 × Mat3 × ℝ × Vec3 × Mat3

/-- Canonical bijection from `KortewegState` to `KortewegStateProd`. -/
def KortewegState.toProd (s : KortewegState) : KortewegStateProd :=
  (s.rho, s.gradRho, s.hessRho, s.theta, s.gradTheta, s.strain)

/-- Inverse bijection from `KortewegStateProd` to `KortewegState`. -/
def KortewegState.ofProd (p : KortewegStateProd) : KortewegState :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

/-- Injectivity of `KortewegState.toProd`. -/
theorem KortewegState.toProd_injective : Function.Injective KortewegState.toProd := by
  intro a b h
  refine KortewegState.ext ?_ ?_ ?_ ?_ ?_ ?_
  · exact congrArg Prod.fst h
  · exact congrArg (fun p ↦ p.2.1) h
  · exact congrArg (fun p ↦ p.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.2.2) h

instance instNormedAddCommGroupKortewegState : NormedAddCommGroup KortewegState :=
  let _ : Zero KortewegState := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  let _ : Add KortewegState :=
    ⟨fun a b ↦ ⟨a.rho + b.rho, a.gradRho + b.gradRho, a.hessRho + b.hessRho,
      a.theta + b.theta, a.gradTheta + b.gradTheta, a.strain + b.strain⟩⟩
  let _ : Neg KortewegState :=
    ⟨fun a ↦ ⟨-a.rho, -a.gradRho, -a.hessRho, -a.theta, -a.gradTheta, -a.strain⟩⟩
  let _ : Sub KortewegState :=
    ⟨fun a b ↦ ⟨a.rho - b.rho, a.gradRho - b.gradRho, a.hessRho - b.hessRho,
      a.theta - b.theta, a.gradTheta - b.gradTheta, a.strain - b.strain⟩⟩
  let _ : SMul ℕ KortewegState :=
    ⟨fun n a ↦ ⟨n • a.rho, n • a.gradRho, n • a.hessRho,
      n • a.theta, n • a.gradTheta, n • a.strain⟩⟩
  let _ : SMul ℤ KortewegState :=
    ⟨fun n a ↦ ⟨n • a.rho, n • a.gradRho, n • a.hessRho,
      n • a.theta, n • a.gradTheta, n • a.strain⟩⟩
  let _ : AddCommGroup KortewegState :=
    KortewegState.toProd_injective.addCommGroup KortewegState.toProd
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let f : KortewegState →+ KortewegStateProd :=
    { toFun := KortewegState.toProd, map_zero' := rfl, map_add' _ _ := rfl }
  NormedAddCommGroup.induced KortewegState KortewegStateProd
    f KortewegState.toProd_injective

/-- Additive monoid embedding of `KortewegState` into `KortewegStateProd`. -/
def KortewegState.toProdHom : KortewegState →+ KortewegStateProd where
  toFun := KortewegState.toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance instNormedSpaceKortewegState : NormedSpace ℝ KortewegState :=
  let _ : SMul ℝ KortewegState :=
    ⟨fun c a ↦ ⟨c • a.rho, c • a.gradRho, c • a.hessRho,
      c • a.theta, c • a.gradTheta, c • a.strain⟩⟩
  let _ : Module ℝ KortewegState :=
    KortewegState.toProd_injective.module ℝ KortewegState.toProdHom (fun _ _ ↦ rfl)
  { norm_smul_le := fun a b ↦ by
      change ‖KortewegState.toProd (a • b)‖ ≤ ‖a‖ * ‖KortewegState.toProd b‖
      exact norm_smul_le a (KortewegState.toProd b) }

@[simp, grind =] theorem KortewegState.zero_rho : (0 : KortewegState).rho = 0 := rfl
@[simp, grind =] theorem KortewegState.zero_gradRho : (0 : KortewegState).gradRho = 0 := rfl
@[simp, grind =] theorem KortewegState.zero_hessRho : (0 : KortewegState).hessRho = 0 := rfl
@[simp, grind =] theorem KortewegState.zero_theta : (0 : KortewegState).theta = 0 := rfl
@[simp, grind =] theorem KortewegState.zero_gradTheta :
    (0 : KortewegState).gradTheta = 0 := rfl
@[simp, grind =] theorem KortewegState.zero_strain : (0 : KortewegState).strain = 0 := rfl
@[simp, grind =] theorem KortewegState.add_rho (a b : KortewegState) :
    (a + b).rho = a.rho + b.rho := rfl
@[simp, grind =] theorem KortewegState.add_gradRho (a b : KortewegState) :
    (a + b).gradRho = a.gradRho + b.gradRho := rfl
@[simp, grind =] theorem KortewegState.add_hessRho (a b : KortewegState) :
    (a + b).hessRho = a.hessRho + b.hessRho := rfl
@[simp, grind =] theorem KortewegState.add_theta (a b : KortewegState) :
    (a + b).theta = a.theta + b.theta := rfl
@[simp, grind =] theorem KortewegState.add_gradTheta (a b : KortewegState) :
    (a + b).gradTheta = a.gradTheta + b.gradTheta := rfl
@[simp, grind =] theorem KortewegState.add_strain (a b : KortewegState) :
    (a + b).strain = a.strain + b.strain := rfl
@[simp, grind =] theorem KortewegState.smul_rho (c : ℝ) (a : KortewegState) :
    (c • a).rho = c * a.rho := rfl
@[simp, grind =] theorem KortewegState.smul_gradRho (c : ℝ) (a : KortewegState) :
    (c • a).gradRho = c • a.gradRho := rfl
@[simp, grind =] theorem KortewegState.smul_hessRho (c : ℝ) (a : KortewegState) :
    (c • a).hessRho = c • a.hessRho := rfl
@[simp, grind =] theorem KortewegState.smul_theta (c : ℝ) (a : KortewegState) :
    (c • a).theta = c * a.theta := rfl
@[simp, grind =] theorem KortewegState.smul_gradTheta (c : ℝ) (a : KortewegState) :
    (c • a).gradTheta = c • a.gradTheta := rfl
@[simp, grind =] theorem KortewegState.smul_strain (c : ℝ) (a : KortewegState) :
    (c • a).strain = c • a.strain := rfl

/-- Linear isometry equivalence between `KortewegState` and `KortewegStateProd`. -/
def kortewegStateLIE : KortewegState ≃ₗᵢ[ℝ] KortewegStateProd where
  toFun := KortewegState.toProd
  invFun := KortewegState.ofProd
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨a, b, c, d, e, f⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Continuous linear equivalence between `KortewegState` and `KortewegStateProd`. -/
def kortewegStateEquiv : KortewegState ≃L[ℝ] KortewegStateProd :=
  kortewegStateLIE.toContinuousLinearEquiv

/-- Projection $\mathcal{C} \to \mathcal{C}_s$ forgetting $\theta$. -/
def kortewegSubStateOf (st : KortewegState) : KortewegSubState :=
  ⟨st.rho, st.gradRho, st.hessRho, st.gradTheta, st.strain⟩

/-- Definitional unfolding of `kortewegSubStateOf`. -/
theorem kortewegSubStateOf_apply (st : KortewegState) :
    kortewegSubStateOf st = ⟨st.rho, st.gradRho, st.hessRho, st.gradTheta, st.strain⟩ := rfl

/-- `kortewegSubStateOf` as a continuous linear map `KortewegState →L[ℝ] KortewegSubState`. -/
def kortewegSubStateOfCLM : KortewegState →L[ℝ] KortewegSubState :=
  let toSubProd : KortewegStateProd →L[ℝ] KortewegSubStateProd :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec3 × Mat3 × ℝ × Vec3 × Mat3)).prod
      (((ContinuousLinearMap.fst ℝ Vec3 (Mat3 × ℝ × Vec3 × Mat3)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)).prod
        (((ContinuousLinearMap.fst ℝ Mat3 (ℝ × Vec3 × Mat3)).comp
            ((ContinuousLinearMap.snd ℝ Vec3 _).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
          ((ContinuousLinearMap.snd ℝ ℝ (Vec3 × Mat3)).comp
            ((ContinuousLinearMap.snd ℝ Mat3 _).comp
              ((ContinuousLinearMap.snd ℝ Vec3 _).comp (ContinuousLinearMap.snd ℝ ℝ _))))))
  (kortewegSubStateEquiv.symm.toContinuousLinearMap.comp toSubProd).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Evaluation of `kortewegSubStateOfCLM`. -/
@[simp, grind =]
theorem kortewegSubStateOfCLM_apply (st : KortewegState) :
    kortewegSubStateOfCLM st = kortewegSubStateOf st := rfl

/-- Basis vector of `KortewegState` along $\rho$. -/
def ksBasisRho : KortewegState := ⟨1, 0, 0, 0, 0, 0⟩
/-- Basis vector of `KortewegState` along $\rho_{,k}$. -/
def ksBasisGradRho (k : Fin 3) : KortewegState := ⟨0, vecBasis k, 0, 0, 0, 0⟩
/-- Basis vector of `KortewegState` along $\rho_{,kl}$. -/
def ksBasisHessRho (k l : Fin 3) : KortewegState := ⟨0, 0, matBasis k l, 0, 0, 0⟩
/-- Basis vector of `KortewegState` along $\theta$. -/
def ksBasisTheta : KortewegState := ⟨0, 0, 0, 1, 0, 0⟩
/-- Basis vector of `KortewegState` along $\theta_{,k}$. -/
def ksBasisGradTheta (k : Fin 3) : KortewegState := ⟨0, 0, 0, 0, vecBasis k, 0⟩
/-- Basis vector of `KortewegState` along $D_{kl}$. -/
def ksBasisStrain (k l : Fin 3) : KortewegState := ⟨0, 0, 0, 0, 0, matBasis k l⟩

private def ksRhoHom : KortewegState →+ ℝ :=
  { toFun := KortewegState.rho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def ksGradRhoHom : KortewegState →+ Vec3 :=
  { toFun := KortewegState.gradRho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def ksHessRhoHom : KortewegState →+ Mat3 :=
  { toFun := KortewegState.hessRho, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def ksThetaHom : KortewegState →+ ℝ :=
  { toFun := KortewegState.theta, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def ksGradThetaHom : KortewegState →+ Vec3 :=
  { toFun := KortewegState.gradTheta, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def ksStrainHom : KortewegState →+ Mat3 :=
  { toFun := KortewegState.strain, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

@[simp] private theorem ks_sum_rho {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).rho = ∑ i ∈ s, (f i).rho := map_sum ksRhoHom f s
@[simp] private theorem ks_sum_gradRho {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).gradRho = ∑ i ∈ s, (f i).gradRho := map_sum ksGradRhoHom f s
@[simp] private theorem ks_sum_hessRho {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).hessRho = ∑ i ∈ s, (f i).hessRho := map_sum ksHessRhoHom f s
@[simp] private theorem ks_sum_theta {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).theta = ∑ i ∈ s, (f i).theta := map_sum ksThetaHom f s
@[simp] private theorem ks_sum_gradTheta {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).gradTheta = ∑ i ∈ s, (f i).gradTheta := map_sum ksGradThetaHom f s
@[simp] private theorem ks_sum_strain {ι : Type*} (s : Finset ι) (f : ι → KortewegState) :
    (∑ i ∈ s, f i).strain = ∑ i ∈ s, (f i).strain := map_sum ksStrainHom f s

/-- Basis expansion of an arbitrary `st : KortewegState`. -/
theorem kState_eq_sum_basis (st : KortewegState) :
    st = st.rho • ksBasisRho +
      (∑ k : Fin 3, st.gradRho k • ksBasisGradRho k) +
      (∑ k : Fin 3, ∑ l : Fin 3, st.hessRho k l • ksBasisHessRho k l) +
      st.theta • ksBasisTheta +
      (∑ k : Fin 3, st.gradTheta k • ksBasisGradTheta k) +
      (∑ k : Fin 3, ∑ l : Fin 3, st.strain k l • ksBasisStrain k l) := by
  refine KortewegState.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta, ksBasisStrain]
  · simpa [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta,
      ksBasisStrain] using vec3_eq_sum_single st.gradRho
  · simpa [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta,
      ksBasisStrain] using mat_eq_sum_matBasis st.hessRho
  · simp [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta, ksBasisStrain]
  · simpa [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta,
      ksBasisStrain] using vec3_eq_sum_single st.gradTheta
  · simpa [ksBasisRho, ksBasisGradRho, ksBasisHessRho, ksBasisTheta, ksBasisGradTheta,
      ksBasisStrain] using mat_eq_sum_matBasis st.strain

/-- Evaluation of a continuous linear map on `KortewegState` via basis vectors. -/
theorem clm_kState_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : KortewegState →L[ℝ] F) (st : KortewegState) :
    L st = st.rho • L ksBasisRho +
      (∑ k : Fin 3, st.gradRho k • L (ksBasisGradRho k)) +
      (∑ k : Fin 3, ∑ l : Fin 3, st.hessRho k l • L (ksBasisHessRho k l)) +
      st.theta • L ksBasisTheta +
      (∑ k : Fin 3, st.gradTheta k • L (ksBasisGradTheta k)) +
      (∑ k : Fin 3, ∑ l : Fin 3, st.strain k l • L (ksBasisStrain k l)) := by
  conv_lhs => rw [kState_eq_sum_basis st]
  simp only [map_add, map_sum, map_smul]

@[simp] theorem subStateOf_ksBasisRho : kortewegSubStateOf ksBasisRho = subBasisRho := rfl
@[simp] theorem subStateOf_ksBasisGradRho (k : Fin 3) :
    kortewegSubStateOf (ksBasisGradRho k) = subBasisGradRho k := rfl
@[simp] theorem subStateOf_ksBasisHessRho (k l : Fin 3) :
    kortewegSubStateOf (ksBasisHessRho k l) = subBasisHessRho k l := rfl
@[simp] theorem subStateOf_ksBasisTheta : kortewegSubStateOf ksBasisTheta = 0 := rfl
@[simp] theorem subStateOf_ksBasisGradTheta (k : Fin 3) :
    kortewegSubStateOf (ksBasisGradTheta k) = subBasisGradTheta k := rfl
@[simp] theorem subStateOf_ksBasisStrain (k l : Fin 3) :
    kortewegSubStateOf (ksBasisStrain k l) = subBasisStrain k l := rfl

/-! ### Continuous coordinate projections and partial derivatives on $\mathcal{C}$ -/

/-- Continuous linear map projecting `st : KortewegState` to `st.rho`. -/
def ksProjRhoCLM : KortewegState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec3 × Mat3 × ℝ × Vec3 × Mat3)).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Continuous linear map projecting `st : KortewegState` to `st.theta`. -/
def ksProjThetaCLM : KortewegState →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (Vec3 × Mat3)).comp
    ((ContinuousLinearMap.snd ℝ Mat3 (ℝ × Vec3 × Mat3)).comp
      ((ContinuousLinearMap.snd ℝ Vec3 _).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Continuous linear map projecting `st : KortewegState` to `st.gradRho`. -/
def ksProjGradRhoCLM : KortewegState →L[ℝ] Vec3 :=
  ((ContinuousLinearMap.fst ℝ Vec3 (Mat3 × ℝ × Vec3 × Mat3)).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Continuous linear map projecting `st : KortewegState` to `st.hessRho`. -/
def ksProjHessRhoCLM : KortewegState →L[ℝ] Mat3 :=
  ((ContinuousLinearMap.fst ℝ Mat3 (ℝ × Vec3 × Mat3)).comp
    ((ContinuousLinearMap.snd ℝ Vec3 _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Continuous linear map projecting `st : KortewegState` to `st.gradTheta`. -/
def ksProjGradThetaCLM : KortewegState →L[ℝ] Vec3 :=
  ((ContinuousLinearMap.fst ℝ Vec3 Mat3).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Vec3 × Mat3)).comp
      ((ContinuousLinearMap.snd ℝ Mat3 _).comp
        ((ContinuousLinearMap.snd ℝ Vec3 _).comp
          (ContinuousLinearMap.snd ℝ ℝ _))))).comp
    kortewegStateEquiv.toContinuousLinearMap

/-- Continuous linear map projecting `st : KortewegState` to `st.strain`. -/
def ksProjStrainCLM : KortewegState →L[ℝ] Mat3 :=
  ((ContinuousLinearMap.snd ℝ Vec3 Mat3).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Vec3 × Mat3)).comp
      ((ContinuousLinearMap.snd ℝ Mat3 _).comp
        ((ContinuousLinearMap.snd ℝ Vec3 _).comp
          (ContinuousLinearMap.snd ℝ ℝ _))))).comp
    kortewegStateEquiv.toContinuousLinearMap

@[simp, grind =] theorem ksProjRhoCLM_apply (st : KortewegState) :
    ksProjRhoCLM st = st.rho := rfl
@[simp, grind =] theorem ksProjThetaCLM_apply (st : KortewegState) :
    ksProjThetaCLM st = st.theta := rfl
@[simp, grind =] theorem ksProjGradRhoCLM_apply (st : KortewegState) :
    ksProjGradRhoCLM st = st.gradRho := rfl
@[simp, grind =] theorem ksProjHessRhoCLM_apply (st : KortewegState) :
    ksProjHessRhoCLM st = st.hessRho := rfl
@[simp, grind =] theorem ksProjGradThetaCLM_apply (st : KortewegState) :
    ksProjGradThetaCLM st = st.gradTheta := rfl
@[simp, grind =] theorem ksProjStrainCLM_apply (st : KortewegState) :
    ksProjStrainCLM st = st.strain := rfl

/-- Directional Fréchet derivative on `KortewegState`: `fderiv ℝ g st dir`. -/
def ksDirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st dir : KortewegState) : F :=
  fderiv ℝ g st dir

/-- Definitional unfolding of `ksDirDeriv`. -/
theorem ksDirDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st dir : KortewegState) :
    ksDirDeriv g st dir = fderiv ℝ g st dir := rfl

/-- Partial derivative $\partial g/\partial \rho$ on $\mathcal{C}$. -/
def ksDRho {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st ksBasisRho

/-- Partial derivative $\partial g/\partial \rho_{,k}$ on $\mathcal{C}$. -/
def ksDGradRho {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 3) (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st (ksBasisGradRho k)

/-- Partial derivative $\partial g/\partial \rho_{,kl}$ on $\mathcal{C}$. -/
def ksDHessRho {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k l : Fin 3) (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st (ksBasisHessRho k l)

/-- Partial derivative $\partial g/\partial \theta$ on $\mathcal{C}$. -/
def ksDTheta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st ksBasisTheta

/-- Partial derivative $\partial g/\partial \theta_{,k}$ on $\mathcal{C}$. -/
def ksDGradTheta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 3) (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st (ksBasisGradTheta k)

/-- Partial derivative $\partial g/\partial D_{kl}$ on $\mathcal{C}$. -/
def ksDStrain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k l : Fin 3) (g : KortewegState → F) (st : KortewegState) : F :=
  ksDirDeriv g st (ksBasisStrain k l)

@[simp] theorem ksDRho_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st : KortewegState) :
    ksDRho g st = ksDirDeriv g st ksBasisRho := rfl
@[simp] theorem ksDGradRho_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 3) (g : KortewegState → F) (st : KortewegState) :
    ksDGradRho k g st = ksDirDeriv g st (ksBasisGradRho k) := rfl
@[simp] theorem ksDHessRho_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k l : Fin 3) (g : KortewegState → F) (st : KortewegState) :
    ksDHessRho k l g st = ksDirDeriv g st (ksBasisHessRho k l) := rfl
@[simp] theorem ksDTheta_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : KortewegState → F) (st : KortewegState) :
    ksDTheta g st = ksDirDeriv g st ksBasisTheta := rfl
@[simp] theorem ksDGradTheta_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 3) (g : KortewegState → F) (st : KortewegState) :
    ksDGradTheta k g st = ksDirDeriv g st (ksBasisGradTheta k) := rfl
@[simp] theorem ksDStrain_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k l : Fin 3) (g : KortewegState → F) (st : KortewegState) :
    ksDStrain k l g st = ksDirDeriv g st (ksBasisStrain k l) := rfl

/-- `ksDirDeriv` of a constant function is zero. -/
theorem ksDirDeriv_const (c : ℝ) (st dir : KortewegState) :
    ksDirDeriv (fun _ : KortewegState ↦ c) st dir = 0 := by
  simp [ksDirDeriv_def]

/-- `ksDirDeriv` addition rule. -/
theorem ksDirDeriv_add {g h : KortewegState → ℝ} {st : KortewegState} (dir : KortewegState)
    (hg : DifferentiableAt ℝ g st) (hh : DifferentiableAt ℝ h st) :
    ksDirDeriv (fun s ↦ g s + h s) st dir = ksDirDeriv g st dir + ksDirDeriv h st dir := by
  simp only [ksDirDeriv_def]
  rw [(hg.hasFDerivAt.fun_add hh.hasFDerivAt).fderiv, add_apply]

/-- `ksDirDeriv` subtraction rule. -/
theorem ksDirDeriv_sub {g h : KortewegState → ℝ} {st : KortewegState} (dir : KortewegState)
    (hg : DifferentiableAt ℝ g st) (hh : DifferentiableAt ℝ h st) :
    ksDirDeriv (fun s ↦ g s - h s) st dir = ksDirDeriv g st dir - ksDirDeriv h st dir := by
  simp only [ksDirDeriv_def]
  rw [(hg.hasFDerivAt.fun_sub hh.hasFDerivAt).fderiv, sub_apply]

/-- `ksDirDeriv` product rule. -/
theorem ksDirDeriv_mul {g h : KortewegState → ℝ} {st : KortewegState} (dir : KortewegState)
    (hg : DifferentiableAt ℝ g st) (hh : DifferentiableAt ℝ h st) :
    ksDirDeriv (fun s ↦ g s * h s) st dir =
      ksDirDeriv g st dir * h st + g st * ksDirDeriv h st dir := by
  simp only [ksDirDeriv_def]
  rw [(hg.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `ksDirDeriv` constant scalar multiplication rule. -/
theorem ksDirDeriv_const_mul (c : ℝ) {g : KortewegState → ℝ} {st : KortewegState}
    (dir : KortewegState) (hg : DifferentiableAt ℝ g st) :
    ksDirDeriv (fun s ↦ c * g s) st dir = c * ksDirDeriv g st dir := by
  simp only [ksDirDeriv_def]
  have h := ((hasFDerivAt_const c st).fun_mul hg.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, zero_apply, smul_zero, add_zero, smul_eq_mul]

/-- `ksDirDeriv` finite sum rule. -/
theorem ksDirDeriv_sum {ι : Type*} (S : Finset ι) {f : ι → KortewegState → ℝ}
    {st : KortewegState} (dir : KortewegState) (hf : ∀ a ∈ S, DifferentiableAt ℝ (f a) st) :
    ksDirDeriv (fun s ↦ ∑ a ∈ S, f a s) st dir = ∑ a ∈ S, ksDirDeriv (f a) st dir := by
  simp only [ksDirDeriv_def]
  have hsum : HasFDerivAt (fun s ↦ ∑ a ∈ S, f a s) (∑ a ∈ S, fderiv ℝ (f a) st) st :=
    HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt
  rw [hsum.fderiv, sum_apply]

/-- `ksDirDeriv` of a continuous linear projection `L : KortewegState →L[ℝ] ℝ`. -/
theorem ksDirDeriv_clm (L : KortewegState →L[ℝ] ℝ) (st dir : KortewegState) :
    ksDirDeriv L st dir = L dir := by
  simp only [ksDirDeriv_def, L.hasFDerivAt.fderiv]

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial e$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def ksDE (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ) (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (1, 0)

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial \rho$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def subDRho (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ) (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisRho)

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial \rho_{,k}$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def subDGradRho (k : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisGradRho k)

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial \rho_{,kl}$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def subDHessRho (k l : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisHessRho k l)

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial \theta_{,k}$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def subDGradTheta (k : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisGradTheta k)

/-- Partial derivative $\partial s_{\mathrm{base}}/\partial D_{kl}$ on
$\mathbb{R} \times \mathcal{C}_s$. -/
def subDStrain (k l : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) : ℝ :=
  fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisStrain k l)

/-- Definitional unfolding of `ksDE`. -/
theorem ksDE_def (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ) (sub : KortewegSubState) :
    ksDE sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (1, 0) := rfl

/-- Definitional unfolding of `subDRho`. -/
theorem subDRho_def (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ) (sub : KortewegSubState) :
    subDRho sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub) (0, subBasisRho) :=
  rfl

/-- Definitional unfolding of `subDGradRho`. -/
theorem subDGradRho_def (k : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) :
    subDGradRho k sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub)
        (0, subBasisGradRho k) := rfl

/-- Definitional unfolding of `subDHessRho`. -/
theorem subDHessRho_def (k l : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) :
    subDHessRho k l sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub)
        (0, subBasisHessRho k l) := rfl

/-- Definitional unfolding of `subDGradTheta`. -/
theorem subDGradTheta_def (k : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) :
    subDGradTheta k sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub)
        (0, subBasisGradTheta k) := rfl

/-- Definitional unfolding of `subDStrain`. -/
theorem subDStrain_def (k l : Fin 3) (sBase : ℝ → KortewegSubState → ℝ) (eVal : ℝ)
    (sub : KortewegSubState) :
    subDStrain k l sBase eVal sub =
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ sBase p.1 p.2) (eVal, sub)
        (0, subBasisStrain k l) := rfl

/-! ### Korteweg constitutive closure, total derivatives, and multipliers -/

/-- Constitutive functions for a Korteweg fluid on $\mathcal{C}$
(`\eqref{konstitutivne relacije 1 opste}`, `\eqref{konstitutivne relacije s-phi opste}`,
`\eqref{konstitutivne relacije s hipoteza 1}`): specific internal energy $e$, stress tensor $t$,
heat flux $q$, entropy function $s(e, \mathcal{C}_s)$, entropy flux $\varphi$, and thermodynamic
pressure $p$. -/
@[ext]
structure KortewegConstitutive where
  /-- Specific internal energy $e(\mathcal{C})$. -/
  eFn : KortewegState → ℝ
  /-- Stress tensor $t_{ij}(\mathcal{C})$. -/
  tFn : KortewegState → Mat3
  /-- Heat flux $q_j(\mathcal{C})$. -/
  qFn : KortewegState → Vec3
  /-- Entropy constitutive function $s(e, \mathcal{C}_s)$. -/
  sBaseFn : ℝ → KortewegSubState → ℝ
  /-- Entropy flux $\varphi_j(\mathcal{C})$. -/
  phiFn : KortewegState → Vec3
  /-- Thermodynamic pressure $p(\mathcal{C})$. -/
  pFn : KortewegState → ℝ

/-- Composite specific entropy $s(\mathcal{C}) = s_{\mathrm{base}}(e(\mathcal{C}), \mathcal{C}_s)$
(`\eqref{konstitutivne relacije s hipoteza 1}`). -/
def KortewegConstitutive.sTotalFn (C : KortewegConstitutive) (st : KortewegState) : ℝ :=
  C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Definitional unfolding of `KortewegConstitutive.sTotalFn`. -/
theorem kortewegSTotalFn_def (C : KortewegConstitutive) (st : KortewegState) :
    C.sTotalFn st = C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Total derivative `\eqref{totalni izvod}` with respect to $\rho$:
$\overline{\partial s / \partial \rho}$. -/
def KortewegConstitutive.totalRho (C : KortewegConstitutive) (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDRho C.eFn st +
    subDRho C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Total derivative `\eqref{totalni izvod}` with respect to $\rho_{,k}$:
$\overline{\partial s / \partial \rho_{,k}}$. -/
def KortewegConstitutive.totalGradRho (C : KortewegConstitutive) (k : Fin 3)
    (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDGradRho k C.eFn st +
    subDGradRho k C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Total derivative `\eqref{totalni izvod}` with respect to $\rho_{,kl}$:
$\overline{\partial s / \partial \rho_{,kl}}$. -/
def KortewegConstitutive.totalHessRho (C : KortewegConstitutive) (k l : Fin 3)
    (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDHessRho k l C.eFn st +
    subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Total derivative `\eqref{totalni izvod}` with respect to $\theta$:
$\overline{\partial s / \partial \theta} = (\partial s/\partial e)(\partial e/\partial\theta)$. -/
def KortewegConstitutive.totalTheta (C : KortewegConstitutive) (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDTheta C.eFn st

/-- Total derivative `\eqref{totalni izvod}` with respect to $\theta_{,k}$:
$\overline{\partial s / \partial \theta_{,k}}$. -/
def KortewegConstitutive.totalGradTheta (C : KortewegConstitutive) (k : Fin 3)
    (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDGradTheta k C.eFn st +
    subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Total derivative `\eqref{totalni izvod}` with respect to $D_{kl}$:
$\overline{\partial s / \partial D_{kl}}$. -/
def KortewegConstitutive.totalStrain (C : KortewegConstitutive) (k l : Fin 3)
    (st : KortewegState) : ℝ :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDStrain k l C.eFn st +
    subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st)

/-- Definitional unfolding of `KortewegConstitutive.totalRho`. -/
theorem kortewegTotalRho_def (C : KortewegConstitutive) (st : KortewegState) :
    C.totalRho st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDRho C.eFn st +
        subDRho C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Definitional unfolding of `KortewegConstitutive.totalGradRho`. -/
theorem kortewegTotalGradRho_def (C : KortewegConstitutive) (k : Fin 3)
    (st : KortewegState) :
    C.totalGradRho k st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDGradRho k C.eFn st +
        subDGradRho k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Definitional unfolding of `KortewegConstitutive.totalHessRho`. -/
theorem kortewegTotalHessRho_def (C : KortewegConstitutive) (k l : Fin 3)
    (st : KortewegState) :
    C.totalHessRho k l st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDHessRho k l C.eFn st +
        subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Definitional unfolding of `KortewegConstitutive.totalTheta`. -/
theorem kortewegTotalTheta_def (C : KortewegConstitutive) (st : KortewegState) :
    C.totalTheta st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDTheta C.eFn st := rfl

/-- Definitional unfolding of `KortewegConstitutive.totalGradTheta`. -/
theorem kortewegTotalGradTheta_def (C : KortewegConstitutive) (k : Fin 3)
    (st : KortewegState) :
    C.totalGradTheta k st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDGradTheta k C.eFn st +
        subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Definitional unfolding of `KortewegConstitutive.totalStrain`. -/
theorem kortewegTotalStrain_def (C : KortewegConstitutive) (k l : Fin 3)
    (st : KortewegState) :
    C.totalStrain k l st =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDStrain k l C.eFn st +
        subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) := rfl

/-- Helper computing directional derivative of `C.sTotalFn` along `dir : KortewegState`. -/
private theorem ksDirDeriv_sTotalFn (C : KortewegConstitutive) {st : KortewegState}
    (dir : KortewegState)
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDirDeriv C.sTotalFn st dir =
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) * ksDirDeriv C.eFn st dir +
        fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
          (C.eFn st, kortewegSubStateOf st) (0, kortewegSubStateOf dir) := by
  have hcomp : HasFDerivAt C.sTotalFn
      ((fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
        (C.eFn st, kortewegSubStateOf st)).comp
          ((fderiv ℝ C.eFn st).prod kortewegSubStateOfCLM)) st := by
    have hs' : HasFDerivAt (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
        (fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
          (C.eFn st, kortewegSubStateOf st))
        ((fun s : KortewegState ↦ (C.eFn s, kortewegSubStateOf s)) st) := hs.hasFDerivAt
    exact hs'.comp st (he.hasFDerivAt.prodMk kortewegSubStateOfCLM.hasFDerivAt)
  let L := fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
    (C.eFn st, kortewegSubStateOf st)
  have hsplit : ((ksDirDeriv C.eFn st dir, kortewegSubStateOf dir) : ℝ × KortewegSubState) =
      (ksDirDeriv C.eFn st dir) • ((1, 0) : ℝ × KortewegSubState) +
        ((0, kortewegSubStateOf dir) : ℝ × KortewegSubState) := by
    ext <;> simp
  simp only [ksDirDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, kortewegSubStateOfCLM_apply]
  change L (ksDirDeriv C.eFn st dir, kortewegSubStateOf dir) =
    L (1, 0) * ksDirDeriv C.eFn st dir + L (0, kortewegSubStateOf dir)
  conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along $\rho$. -/
theorem ksDRho_sTotalFn (C : KortewegConstitutive) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDRho C.sTotalFn st = C.totalRho st := by
  rw [ksDRho_def, ksDirDeriv_sTotalFn C ksBasisRho he hs, subStateOf_ksBasisRho]
  rfl

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along $\rho_{,k}$. -/
theorem ksDGradRho_sTotalFn (C : KortewegConstitutive) (k : Fin 3) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDGradRho k C.sTotalFn st = C.totalGradRho k st := by
  rw [ksDGradRho_def, ksDirDeriv_sTotalFn C (ksBasisGradRho k) he hs,
    subStateOf_ksBasisGradRho]
  rfl

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along $\rho_{,kl}$. -/
theorem ksDHessRho_sTotalFn (C : KortewegConstitutive) (k l : Fin 3) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDHessRho k l C.sTotalFn st = C.totalHessRho k l st := by
  rw [ksDHessRho_def, ksDirDeriv_sTotalFn C (ksBasisHessRho k l) he hs,
    subStateOf_ksBasisHessRho]
  rfl

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along $\theta$. -/
theorem ksDTheta_sTotalFn (C : KortewegConstitutive) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDTheta C.sTotalFn st = C.totalTheta st := by
  rw [ksDTheta_def, ksDirDeriv_sTotalFn C ksBasisTheta he hs, subStateOf_ksBasisTheta,
    show ((0 : ℝ), (0 : KortewegSubState)) = 0 from rfl, map_zero, add_zero]
  rfl

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along
$\theta_{,k}$. -/
theorem ksDGradTheta_sTotalFn (C : KortewegConstitutive) (k : Fin 3) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDGradTheta k C.sTotalFn st = C.totalGradTheta k st := by
  rw [ksDGradTheta_def, ksDirDeriv_sTotalFn C (ksBasisGradTheta k) he hs,
    subStateOf_ksBasisGradTheta]
  rfl

/-- State-space chain rule proving `\eqref{totalni izvod}` for `C.sTotalFn` along $D_{kl}$. -/
theorem ksDStrain_sTotalFn (C : KortewegConstitutive) (k l : Fin 3) {st : KortewegState}
    (he : DifferentiableAt ℝ C.eFn st)
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn st, kortewegSubStateOf st)) :
    ksDStrain k l C.sTotalFn st = C.totalStrain k l st := by
  rw [ksDStrain_def, ksDirDeriv_sTotalFn C (ksBasisStrain k l) he hs,
    subStateOf_ksBasisStrain]
  rfl

/-- Thermodynamic equilibrium relations `\eqref{konstitutivne relacije s hipoteza 2}` for
a Korteweg constitutive closure at `st : KortewegState`:
$\partial s/\partial e = 1/\theta$ and $\partial s/\partial \rho = -p/(\rho^2 \theta)$. -/
def KortewegThermoRelations (C : KortewegConstitutive) (st : KortewegState) : Prop :=
  ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 1 / st.theta ∧
    subDRho C.sBaseFn (C.eFn st) (kortewegSubStateOf st) =
      -(C.pFn st) / (st.rho ^ 2 * st.theta)

/-- Iff unfolding of `KortewegThermoRelations`. -/
@[simp, grind =]
theorem kortewegThermoRelations_iff (C : KortewegConstitutive) (st : KortewegState) :
    KortewegThermoRelations C st ↔
      ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 1 / st.theta ∧
        subDRho C.sBaseFn (C.eFn st) (kortewegSubStateOf st) =
          -(C.pFn st) / (st.rho ^ 2 * st.theta) :=
  Iff.rfl

/-- Lagrange multipliers $(\Lambda^\rho, \Lambda^{\mathbf{v}}, \Lambda^e,
\Lambda^{\nabla\rho})$ for Korteweg fluids (`\eqref{prosirena entropijska nejednakost
Kortevegovi fluidi}`). -/
@[ext]
structure KortewegMultipliers where
  /-- Mass conservation multiplier $\Lambda^\rho$. -/
  lamRho : ℝ
  /-- Momentum conservation multipliers $\Lambda^{v_i}$. -/
  lamV : Vec3
  /-- Energy conservation multiplier $\Lambda^e$. -/
  lamE : ℝ
  /-- Density-gradient balance multipliers $\Lambda^{\nabla\rho}_i$. -/
  lamGradRho : Vec3

/-- Spacetime state embedding `kState F t x : KortewegState` evaluating
$(\rho, \nabla\rho, \nabla^2\rho, \theta, \nabla\theta, D)$ at `(t, x)`. -/
def kState (F : ThermoFluidFields) (t : ℝ) (x : Vec3) : KortewegState :=
  ⟨F.rho t x, spatialGrad F.rho t x, spatialHess F.rho t x,
    F.theta t x, spatialGrad F.theta t x, strainRate F.v t x⟩

@[simp, grind =] theorem kState_rho (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).rho = F.rho t x := rfl
@[simp, grind =] theorem kState_gradRho (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).gradRho = spatialGrad F.rho t x := rfl
@[simp, grind =] theorem kState_hessRho (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).hessRho = spatialHess F.rho t x := rfl
@[simp, grind =] theorem kState_theta (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).theta = F.theta t x := rfl
@[simp, grind =] theorem kState_gradTheta (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).gradTheta = spatialGrad F.theta t x := rfl
@[simp, grind =] theorem kState_strain (F : ThermoFluidFields) (t : ℝ) (x : Vec3) :
    (kState F t x).strain = strainRate F.v t x := rfl

/-- Spacetime evaluation of Korteweg specific internal energy $e(\mathcal{C}(t, x))$. -/
def kEField (F : ThermoFluidFields) (C : KortewegConstitutive) (t : ℝ) (x : Vec3) : ℝ :=
  C.eFn (kState F t x)
/-- Spacetime evaluation of Korteweg specific entropy $s(\mathcal{C}(t, x))$. -/
def kSField (F : ThermoFluidFields) (C : KortewegConstitutive) (t : ℝ) (x : Vec3) : ℝ :=
  C.sTotalFn (kState F t x)
/-- Spacetime evaluation of Korteweg stress tensor $t(\mathcal{C}(t, x))$. -/
def kTField (F : ThermoFluidFields) (C : KortewegConstitutive) (t : ℝ) (x : Vec3) : Mat3 :=
  C.tFn (kState F t x)
/-- Spacetime evaluation of Korteweg heat flux $q(\mathcal{C}(t, x))$. -/
def kQField (F : ThermoFluidFields) (C : KortewegConstitutive) (t : ℝ) (x : Vec3) : Vec3 :=
  C.qFn (kState F t x)
/-- Spacetime evaluation of Korteweg entropy flux $\varphi(\mathcal{C}(t, x))$. -/
def kPhiField (F : ThermoFluidFields) (C : KortewegConstitutive) (t : ℝ) (x : Vec3) : Vec3 :=
  C.phiFn (kState F t x)

@[simp, grind =] theorem kEField_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (t : ℝ) (x : Vec3) : kEField F C t x = C.eFn (kState F t x) := rfl
@[simp, grind =] theorem kSField_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (t : ℝ) (x : Vec3) : kSField F C t x = C.sTotalFn (kState F t x) := rfl
@[simp, grind =] theorem kTField_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (t : ℝ) (x : Vec3) : kTField F C t x = C.tFn (kState F t x) := rfl
@[simp, grind =] theorem kQField_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (t : ℝ) (x : Vec3) : kQField F C t x = C.qFn (kState F t x) := rfl
@[simp, grind =] theorem kPhiField_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (t : ℝ) (x : Vec3) : kPhiField F C t x = C.phiFn (kState F t x) := rfl

/-- Extended entropy inequality left-hand side `\eqref{prosirena entropijska nejednakost
Kortevegovi fluidi}` for Korteweg fluids at `(t, x)`. -/
def kortewegExtendedEntropyLHS (F : ThermoFluidFields) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (t : ℝ) (x : Vec3) : ℝ :=
  entropyBalanceLHS F.rho F.v (kSField F C) (kPhiField F C) t x -
    L.lamRho * massBalanceLHS F.rho F.v t x -
    (∑ i : Fin 3, L.lamV i * momentumBalanceLHS F.rho F.v (kTField F C) t x i) -
    L.lamE * energyBalanceLHS F.rho F.v (kEField F C) (kTField F C) (kQField F C) t x -
    (∑ i : Fin 3, L.lamGradRho i * gradMassBalanceLHS F.rho F.v t x i)

/-- Definitional unfolding of `kortewegExtendedEntropyLHS`. -/
theorem kortewegExtendedEntropyLHS_def (F : ThermoFluidFields) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (t : ℝ) (x : Vec3) :
    kortewegExtendedEntropyLHS F C L t x =
      entropyBalanceLHS F.rho F.v (kSField F C) (kPhiField F C) t x -
        L.lamRho * massBalanceLHS F.rho F.v t x -
        (∑ i : Fin 3, L.lamV i * momentumBalanceLHS F.rho F.v (kTField F C) t x i) -
        L.lamE * energyBalanceLHS F.rho F.v (kEField F C) (kTField F C) (kQField F C) t x -
        (∑ i : Fin 3, L.lamGradRho i * gradMassBalanceLHS F.rho F.v t x i) := rfl

/-- Heida–Málek decomposed specific internal energy
$e(\rho, \theta, \nabla\rho) = e_0(\rho, \theta) + \hat{e}(\rho, \nabla\rho)$
(`\eqref{specificna energija_Heida-Malek}`). -/
@[ext]
structure HeidaMalekEnergy where
  /-- Classical thermodynamic specific internal energy $e_0(\rho, \theta)$. -/
  e0Fn : ℝ → ℝ → ℝ
  /-- Gradient-dependent capillary internal energy $\hat{e}(\rho, \nabla\rho)$. -/
  eHatFn : ℝ → Vec3 → ℝ

/-- Total specific internal energy induced by `HeidaMalekEnergy` on `KortewegState`. -/
def HeidaMalekEnergy.totalEnergy (H : HeidaMalekEnergy) (st : KortewegState) : ℝ :=
  H.e0Fn st.rho st.theta + H.eHatFn st.rho st.gradRho

/-- Definitional unfolding of `HeidaMalekEnergy.totalEnergy`. -/
@[simp, grind =]
theorem heidaMalek_totalEnergy_def (H : HeidaMalekEnergy) (st : KortewegState) :
    H.totalEnergy st = H.e0Fn st.rho st.theta + H.eHatFn st.rho st.gradRho := rfl

/-- Thermodynamic pressure $p_0 = \rho^2 \partial e_0/\partial \rho$
(`\eqref{pritisak_Heida-Malek}`). -/
def HeidaMalekEnergy.p0Fn (H : HeidaMalekEnergy) (rho theta : ℝ) : ℝ :=
  rho ^ 2 * pDeriv1 H.e0Fn rho theta

/-- Definitional unfolding of `HeidaMalekEnergy.p0Fn`. -/
@[simp, grind =]
theorem heidaMalek_p0Fn_def (H : HeidaMalekEnergy) (rho theta : ℝ) :
    H.p0Fn rho theta = rho ^ 2 * pDeriv1 H.e0Fn rho theta := rfl

end Papers.arxiv_2604_26846
