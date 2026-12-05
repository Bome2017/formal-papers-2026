module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh Chau Le, Thi My Kieu Tran, "A phase
   field model of coupled crack and dislocations: emission, blunting, and the necessity of
   dissipative toughening", arXiv:2608.04781 (v1), https://arxiv.org/abs/2608.04781v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variational Phase-Field Model of Coupled Crack and Dislocations

Formalization of Section 2 (variational formulation: single-slip kinematics, geometrically
necessary edge dislocation density, isotropic plane-strain elastic energy with quadratic damage
degradation, linear-plus-quadratic dislocation energy, AT2 fracture energy, notched-disk geometry,
and Mode I crack-tip $K$-field) and Section 3.1 (equivalence between global energetic stability of
the dislocation-free state $\beta = 0$ and the first-variation integral criterion) from
`arXiv:2608.04781v1`.

## Main declarations

- `slipDir`, `slipNormal`, `schmidTensor`, `slipDirDeriv`, `gndDensity`: single-slip geometry,
  symmetric trace-free Schmid orientation tensor $\mathbf{P}$, slip-directional derivative
  $\partial_s \beta$, and signed geometrically necessary dislocation density
  $\rho = b^{-1}\partial_s \beta$.
- `totalStrain`, `plasticStrain`, `elasticStrain`, `isotropicStress`, `elasticEnergyDensity`:
  infinitesimal plane-strain additive decomposition
  $\boldsymbol{\varepsilon}^e = \boldsymbol{\varepsilon}(\mathbf{u}) - \beta\mathbf{P}$
  and isotropic Hooke's law with quadratic slip-energy expansion.
- `degradation`, `dislocLength`, `thresholdModulus`, `hardeningModulus`, `dislocEnergyDensity`,
  `fractureEnergyDensity`, `at2Profile`: constitutive densities $g(\alpha)$, $\psi_d$, $\psi_c$,
  and the optimal 1D AT2 damage profile $e^{-|d|/(2\ell)}$.
- `outerDisk`, `ellipticNotch`, `notchedDisk`, `notchTipRadius`, `planeStrainModulus`,
  `griffithLoad`, `modeIKField`: notched-disk domain $\Omega = \mathcal{D} \setminus \mathcal{C}$
  and plane-strain Mode I $K$-field displacement.
- `totalEnergyFunctional`, `slipEnergyFunctional`, `resolvedShearStress`,
  `isGlobalMin_zero_slip_iff_firstVariation`: total coupled energy $J[\mathbf{u}, \beta, \alpha]$,
  reduced slip functional $E[\beta]$, and equivalence of global optimality of $\beta = 0$ with
  the nonlocal first-variation inequality.

## Source correspondence

- `PCD_F.tex` (`arXiv:2608.04781v1`):
  - `\label{sec:model-kin}`, `\eqref{eq:epsp}`, `\eqref{eq:rho}`: `slipDir`, `slipNormal`,
    `schmidTensor`, `slipDirDeriv`, `gndDensity`, `totalStrain`, `plasticStrain`, `elasticStrain`.
  - `\label{sec:model-energy}`, `\eqref{eq:J}`, `\eqref{eq:g}`, `\eqref{eq:psid}`,
    `\eqref{eq:qc}`, `\eqref{eq:psic}`: `isotropicStress`, `elasticEnergyDensity`, `degradation`,
    `dislocLength`, `thresholdModulus`, `hardeningModulus`, `dislocEnergyDensity`,
    `fractureEnergyDensity`, `at2Profile`, `totalEnergyFunctional`.
  - `\label{sec:model-bc}`, `\eqref{eq:domain}`, `\eqref{eq:Kfield}`: `outerDisk`,
    `ellipticNotch`, `notchedDisk`, `notchTipRadius`, `planeStrainModulus`, `griffithLoad`,
    `modeIKField`.
  - `\label{sec:crit-primal}`, `\eqref{eq:Ebeta}`, `\eqref{eq:crit}`: `slipEnergyFunctional`,
    `resolvedShearStress`, `slipEnergy_sub_zero_integrand`,
    `isGlobalMin_zero_slip_iff_firstVariation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04781

/-! ### 1. Single-Slip Kinematics and Schmid Tensor -/

section Kinematics

/-- Unit slip direction $\mathbf{s}(\varphi) = (\cos\varphi, \sin\varphi)$ in $\mathbb{R}^2$. -/
noncomputable def slipDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

/-- Unit slip-plane normal $\mathbf{m}(\varphi) = (-\sin\varphi, \cos\varphi)$ in $\mathbb{R}^2$. -/
noncomputable def slipNormal (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ]

lemma slipDir_def (φ : ℝ) : slipDir φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by
  rw [slipDir]

lemma slipNormal_def (φ : ℝ) : slipNormal φ = WithLp.toLp 2 ![-Real.sin φ, Real.cos φ] := by
  rw [slipNormal]

@[simp, grind =]
lemma slipDir_zero (φ : ℝ) : slipDir φ 0 = Real.cos φ := by rw [slipDir]; rfl

@[simp, grind =]
lemma slipDir_one (φ : ℝ) : slipDir φ 1 = Real.sin φ := by rw [slipDir]; rfl

@[simp, grind =]
lemma slipNormal_zero (φ : ℝ) : slipNormal φ 0 = -Real.sin φ := by rw [slipNormal]; rfl

@[simp, grind =]
lemma slipNormal_one (φ : ℝ) : slipNormal φ 1 = Real.cos φ := by rw [slipNormal]; rfl

/-- The slip direction $\mathbf{s}(\varphi)$ has unit Euclidean norm. -/
theorem inner_slipDir_self (φ : ℝ) : ⟪slipDir φ, slipDir φ⟫_ℝ = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, slipDir_zero, slipDir_one, RCLike.inner_apply,
    conj_trivial]
  nlinarith [Real.cos_sq_add_sin_sq φ]

@[simp, grind =]
lemma norm_slipDir (φ : ℝ) : ‖slipDir φ‖ = 1 := by
  have h : ‖slipDir φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_slipDir_self]
  nlinarith [norm_nonneg (slipDir φ)]

/-- The slip-plane normal $\mathbf{m}(\varphi)$ has unit Euclidean norm. -/
theorem inner_slipNormal_self (φ : ℝ) : ⟪slipNormal φ, slipNormal φ⟫_ℝ = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, slipNormal_zero, slipNormal_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [Real.cos_sq_add_sin_sq φ]

@[simp, grind =]
lemma norm_slipNormal (φ : ℝ) : ‖slipNormal φ‖ = 1 := by
  have h : ‖slipNormal φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_slipNormal_self]
  nlinarith [norm_nonneg (slipNormal φ)]

/-- The slip direction and slip-plane normal are orthogonal:
$\langle\mathbf{s}, \mathbf{m}\rangle = 0$. -/
@[simp, grind =]
theorem inner_slipDir_slipNormal (φ : ℝ) : ⟪slipDir φ, slipNormal φ⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, slipDir_zero, slipDir_one, slipNormal_zero,
    slipNormal_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Schmid orientation tensor $\mathbf{P}(\varphi) = \frac{1}{2}(\mathbf{s}\otimes\mathbf{m} +
\mathbf{m}\otimes\mathbf{s})$ for a single slip system at angle $\varphi$. -/
noncomputable def schmidTensor (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * (slipDir φ i * slipNormal φ j + slipNormal φ i * slipDir φ j)

lemma schmidTensor_def (φ : ℝ) :
    schmidTensor φ = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * (slipDir φ i * slipNormal φ j + slipNormal φ i * slipDir φ j) := by
  rw [schmidTensor]

@[simp, grind =]
lemma schmidTensor_apply (φ : ℝ) (i j : Fin 2) :
    schmidTensor φ i j =
      (1 / 2 : ℝ) * (slipDir φ i * slipNormal φ j + slipNormal φ i * slipDir φ j) := by
  rw [schmidTensor]; rfl

/-- The Schmid tensor $\mathbf{P}(\varphi)$ is symmetric. -/
theorem isSymm_schmidTensor (φ : ℝ) : (schmidTensor φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schmidTensor_apply]
  ring

/-- The Schmid tensor $\mathbf{P}(\varphi)$ is trace-free:
$\mathrm{tr}(\mathbf{P}(\varphi)) = 0$. -/
@[simp, grind =]
theorem trace_schmidTensor (φ : ℝ) : (schmidTensor φ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, schmidTensor_apply, slipDir_zero,
    slipDir_one, slipNormal_zero, slipNormal_one]
  ring

/-- Frobenius inner product of two $2\times 2$ real matrices
$A : B = \sum_{i,j} A_{ij} B_{ij}$. -/
def frobeniusInner2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j

lemma frobeniusInner2_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner2 A B = ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j := by
  rw [frobeniusInner2]

lemma frobeniusInner2_comm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner2 A B = frobeniusInner2 B A := by
  simp only [frobeniusInner2_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The Schmid tensor satisfies $\mathbf{P}(\varphi) : \mathbf{P}(\varphi) = 1/2$. -/
@[simp, grind =]
theorem frobeniusInner2_schmidTensor_self (φ : ℝ) :
    frobeniusInner2 (schmidTensor φ) (schmidTensor φ) = 1 / 2 := by
  simp only [frobeniusInner2_def, Fin.sum_univ_two, schmidTensor_apply, slipDir_zero, slipDir_one,
    slipNormal_zero, slipNormal_one]
  have h1 : (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 = 1 := by
    rw [Real.cos_sq_add_sin_sq]; norm_num
  linarith [show
    ((1 / 2 : ℝ) * (Real.cos φ * -Real.sin φ + -Real.sin φ * Real.cos φ)) *
      ((1 / 2 : ℝ) * (Real.cos φ * -Real.sin φ + -Real.sin φ * Real.cos φ)) +
    ((1 / 2 : ℝ) * (Real.cos φ * Real.cos φ + -Real.sin φ * Real.sin φ)) *
      ((1 / 2 : ℝ) * (Real.cos φ * Real.cos φ + -Real.sin φ * Real.sin φ)) +
    (((1 / 2 : ℝ) * (Real.sin φ * -Real.sin φ + Real.cos φ * Real.cos φ)) *
      ((1 / 2 : ℝ) * (Real.sin φ * -Real.sin φ + Real.cos φ * Real.cos φ)) +
    ((1 / 2 : ℝ) * (Real.sin φ * Real.cos φ + Real.cos φ * Real.sin φ)) *
      ((1 / 2 : ℝ) * (Real.sin φ * Real.cos φ + Real.cos φ * Real.sin φ))) =
    (1 / 2 : ℝ) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 by ring]

/-- Directional derivative $\partial_s \beta(x) = D\beta(x)[\mathbf{s}(\varphi)]$ of scalar plastic
slip $\beta : \mathbb{R}^2 \to \mathbb{R}$ along the slip direction $\mathbf{s}(\varphi)$. -/
noncomputable def slipDirDeriv (φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ β x (slipDir φ)

lemma slipDirDeriv_def (φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    slipDirDeriv φ β x = fderiv ℝ β x (slipDir φ) := by rw [slipDirDeriv]

@[simp, grind =]
lemma slipDirDeriv_zero (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slipDirDeriv φ (fun _ ↦ 0) x = 0 := by
  simp [slipDirDeriv_def]

lemma slipDirDeriv_const_smul (φ : ℝ) (c : ℝ) {β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hβ : DifferentiableAt ℝ β x) :
    slipDirDeriv φ (fun y ↦ c * β y) x = c * slipDirDeriv φ β x := by
  change fderiv ℝ (c • β) x (slipDir φ) = c * fderiv ℝ β x (slipDir φ)
  rw [fderiv_const_smul hβ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Signed geometrically necessary edge dislocation density $\rho = b^{-1} \partial_s \beta$
(Equation `eq:rho`), where $b$ is the Burgers vector magnitude. -/
noncomputable def gndDensity (b φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / b) * slipDirDeriv φ β x

lemma gndDensity_def (b φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gndDensity b φ β x = (1 / b) * slipDirDeriv φ β x := by rw [gndDensity]

/-- Rank-one compatibility: a slip profile $\beta(x) = f(\langle \mathbf{m}(\varphi), x\rangle)$
varying solely from slip plane to slip plane has $\partial_s \beta = 0$ and $\rho = 0$. -/
theorem gndDensity_eq_zero_of_plane_profile (b φ : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin 2)) :
    gndDensity b φ (fun y ↦ f ⟪slipNormal φ, y⟫_ℝ) x = 0 := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪slipNormal φ, y⟫_ℝ)
      (innerSL ℝ (slipNormal φ)) x := (innerSL ℝ (slipNormal φ)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ f ⟪slipNormal φ, y⟫_ℝ)
      ((deriv f ⟪slipNormal φ, x⟫_ℝ) • innerSL ℝ (slipNormal φ)) x :=
    (hf ⟪slipNormal φ, x⟫_ℝ).hasDerivAt.comp_hasFDerivAt x hlin
  rw [gndDensity_def, slipDirDeriv_def, hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have horth : ⟪slipNormal φ, slipDir φ⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_slipDir_slipNormal]
  rw [horth, mul_zero, mul_zero]

/-- Total linearized strain tensor
$\boldsymbol{\varepsilon}(\mathbf{u}) = \frac{1}{2}(\nabla\mathbf{u} + (\nabla\mathbf{u})^\top)$
using `Matrix.infinitesimalStrain` on `Matrix.deformationMatrix`. -/
noncomputable def totalStrain (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

lemma totalStrain_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    totalStrain u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by
  rw [totalStrain]

/-- Plastic strain tensor $\boldsymbol{\varepsilon}^p = \beta \mathbf{P}(\varphi)$ (`eq:epsp`). -/
noncomputable def plasticStrain (φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  β x • schmidTensor φ

lemma plasticStrain_def (φ : ℝ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    plasticStrain φ β x = β x • schmidTensor φ := by rw [plasticStrain]

/-- Elastic strain tensor $\boldsymbol{\varepsilon}^e = \boldsymbol{\varepsilon}(\mathbf{u}) -
\beta \mathbf{P}(\varphi)$. -/
noncomputable def elasticStrain (φ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  totalStrain u x - plasticStrain φ β x

lemma elasticStrain_def (φ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    elasticStrain φ u β x = totalStrain u x - plasticStrain φ β x := by rw [elasticStrain]

end Kinematics

/-! ### 2. Constitutive Energy Densities -/

section EnergyDensities

/-- Isotropic plane-strain Hooke stress $\mathbb{C} : \boldsymbol{\varepsilon} =
\lambda (\mathrm{tr}\,\boldsymbol{\varepsilon}) \mathbf{I} + 2\mu \boldsymbol{\varepsilon}$. -/
noncomputable def isotropicStress (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (lam * E.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • E

lemma isotropicStress_def (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    isotropicStress lam mu E = (lam * E.trace) • 1 + (2 * mu) • E := by
  rw [isotropicStress]

/-- Isotropic elastic strain energy density $\psi_e(\boldsymbol{\varepsilon}^e) = \frac{1}{2}
\boldsymbol{\varepsilon}^e : \mathbb{C} : \boldsymbol{\varepsilon}^e$. -/
noncomputable def elasticEnergyDensity (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusInner2 E (isotropicStress lam mu E)

lemma elasticEnergyDensity_def (lam mu : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    elasticEnergyDensity lam mu E = (1 / 2 : ℝ) * frobeniusInner2 E (isotropicStress lam mu E) := by
  rw [elasticEnergyDensity]

/-- Since $\mathrm{tr}(\mathbf{P}(\varphi)) = 0$, the isotropic stiffness tensor acts on
$\mathbf{P}(\varphi)$ by pure shear:
$\mathbb{C} : \mathbf{P}(\varphi) = 2\mu \mathbf{P}(\varphi)$. -/
theorem isotropicStress_schmidTensor (lam mu φ : ℝ) :
    isotropicStress lam mu (schmidTensor φ) = (2 * mu) • schmidTensor φ := by
  rw [isotropicStress_def, trace_schmidTensor, mul_zero, zero_smul, zero_add]

/-- Pure-shear stiffness modulus along the slip system:
$\mathbf{P}(\varphi) : \mathbb{C} : \mathbf{P}(\varphi) = \mu$. -/
theorem frobeniusInner2_schmidTensor_isotropicStress (lam mu φ : ℝ) :
    frobeniusInner2 (schmidTensor φ) (isotropicStress lam mu (schmidTensor φ)) = mu := by
  rw [isotropicStress_schmidTensor, frobeniusInner2_def]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hsum :
      ∑ i : Fin 2, ∑ j : Fin 2, schmidTensor φ i j * (2 * mu * schmidTensor φ i j) =
        (2 * mu) * frobeniusInner2 (schmidTensor φ) (schmidTensor φ) := by
    rw [frobeniusInner2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, frobeniusInner2_schmidTensor_self]
  ring

/-- Because $\mathrm{tr}(\mathbf{P}) = 0$, contracting any strain $E$ with $\mathbf{P}$ picks out
only the shear part: $(2\mu)(E : \mathbf{P}) = (\mathbb{C} : E) : \mathbf{P}$. -/
lemma two_mul_frobeniusInner2_schmidTensor (lam mu φ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * mu * frobeniusInner2 E (schmidTensor φ) =
      frobeniusInner2 (isotropicStress lam mu E) (schmidTensor φ) := by
  have htr : schmidTensor φ 0 0 + schmidTensor φ 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using trace_schmidTensor φ
  simp only [frobeniusInner2_def, isotropicStress_def, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero,
    zero_add, zero_ne_one, smul_eq_mul]
  linear_combination -(lam * E.trace) * htr

/-- Exact quadratic expansion of the isotropic elastic strain energy under single-slip plastic
strain: $\psi_e(\boldsymbol{\varepsilon} - \beta \mathbf{P}) = \psi_e(\boldsymbol{\varepsilon})
- \beta (\mathbb{C}:\boldsymbol{\varepsilon}):\mathbf{P} + \frac{\mu}{2}\beta^2$. -/
theorem elasticEnergyDensity_sub_smul_schmidTensor (lam mu φ β : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) :
    elasticEnergyDensity lam mu (E - β • schmidTensor φ) =
      elasticEnergyDensity lam mu E -
        β * frobeniusInner2 (isotropicStress lam mu E) (schmidTensor φ) +
        (mu / 2) * β ^ 2 := by
  have htr : (E - β • schmidTensor φ).trace = E.trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_schmidTensor, smul_eq_mul, mul_zero, sub_zero]
  have hstress : isotropicStress lam mu (E - β • schmidTensor φ) =
      isotropicStress lam mu E - (2 * mu * β) • schmidTensor φ := by
    ext i j
    simp only [isotropicStress_def, htr, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hshear := two_mul_frobeniusInner2_schmidTensor lam mu φ E
  have hP := frobeniusInner2_schmidTensor_self φ
  rw [elasticEnergyDensity_def, elasticEnergyDensity_def, hstress, frobeniusInner2_def,
    frobeniusInner2_def, frobeniusInner2_def]
  rw [frobeniusInner2_def, frobeniusInner2_def] at hshear
  rw [frobeniusInner2_def] at hP
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_two] at hshear hP ⊢
  linear_combination -(β / 2) * hshear + (mu * β ^ 2) * hP

/-- Quadratic elastic degradation function $g(\alpha) = (1 - \eta)(1 - \alpha)^2 + \eta$ (`eq:g`)
with residual stiffness parameter $\eta > 0$. -/
noncomputable def degradation (eta alpha : ℝ) : ℝ :=
  (1 - eta) * (1 - alpha) ^ 2 + eta

lemma degradation_def (eta alpha : ℝ) :
    degradation eta alpha = (1 - eta) * (1 - alpha) ^ 2 + eta := by rw [degradation]

@[simp, grind =]
theorem degradation_zero (eta : ℝ) : degradation eta 0 = 1 := by
  rw [degradation_def]; ring

@[simp, grind =]
theorem degradation_one (eta : ℝ) : degradation eta 1 = eta := by
  rw [degradation_def]; ring

/-- For $\eta \le 1$ and $\alpha \in [0, 1]$, the degradation function satisfies
$\eta \le g(\alpha) \le 1$. -/
theorem degradation_mem_Icc {eta alpha : ℝ} (heta1 : eta ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    degradation eta alpha ∈ Icc eta 1 := by
  rw [mem_Icc, degradation_def]
  have h1 : 0 ≤ 1 - eta := sub_nonneg.mpr heta1
  have h2 : 0 ≤ 1 - alpha := sub_nonneg.mpr ha1
  have h3 : (1 - alpha) ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (1 - alpha)]
  · nlinarith

/-- Dislocation length $\ell_d = 1 / (b \rho_s)$ (`eq:qc`). -/
noncomputable def dislocLength (b rhos : ℝ) : ℝ := 1 / (b * rhos)

lemma dislocLength_def (b rhos : ℝ) : dislocLength b rhos = 1 / (b * rhos) := by rw [dislocLength]

/-- Threshold modulus $q_c = \mu k \ell_d$ (`eq:qc`). -/
noncomputable def thresholdModulus (mu k b rhos : ℝ) : ℝ := mu * k * dislocLength b rhos

lemma thresholdModulus_def (mu k b rhos : ℝ) :
    thresholdModulus mu k b rhos = mu * k * dislocLength b rhos := by rw [thresholdModulus]

/-- Quadratic hardening modulus $c_2 = \mu k \ell_d^2$ (`eq:qc`). -/
noncomputable def hardeningModulus (mu k b rhos : ℝ) : ℝ := mu * k * dislocLength b rhos ^ 2

lemma hardeningModulus_def (mu k b rhos : ℝ) :
    hardeningModulus mu k b rhos = mu * k * dislocLength b rhos ^ 2 := by rw [hardeningModulus]

/-- Ratio $c_2 / q_c = \ell_d$ whenever $\mu k \ell_d \ne 0$. -/
theorem hardeningModulus_div_thresholdModulus {mu k b rhos : ℝ}
    (hmu : mu ≠ 0) (hk : k ≠ 0) (hb : b ≠ 0) (hrhos : rhos ≠ 0) :
    hardeningModulus mu k b rhos / thresholdModulus mu k b rhos = dislocLength b rhos := by
  have hl : dislocLength b rhos ≠ 0 := by
    rw [dislocLength_def]
    positivity
  rw [hardeningModulus_def, thresholdModulus_def]
  field_simp

/-- Linear-plus-quadratic dislocation energy density $\psi_d(\partial_s\beta) =
q_c |\partial_s\beta| + \frac{c_2}{2}(\partial_s\beta)^2$ (`eq:psid`). -/
noncomputable def dislocEnergyDensity (qc c2 dsβ : ℝ) : ℝ :=
  qc * |dsβ| + (c2 / 2) * dsβ ^ 2

lemma dislocEnergyDensity_def (qc c2 dsβ : ℝ) :
    dislocEnergyDensity qc c2 dsβ = qc * |dsβ| + (c2 / 2) * dsβ ^ 2 := by
  rw [dislocEnergyDensity]

@[simp, grind =]
theorem dislocEnergyDensity_zero (qc c2 : ℝ) : dislocEnergyDensity qc c2 0 = 0 := by
  simp [dislocEnergyDensity_def]

/-- Equivalence between the GND-density form $\mu k(|\rho|/\rho_s + \frac{1}{2}\rho^2/\rho_s^2)$
and the slip-gradient form $q_c |\partial_s\beta| + \frac{c_2}{2}(\partial_s\beta)^2$
(`eq:psid`). -/
theorem dislocEnergyDensity_eq_gndForm {mu k b rhos dsβ : ℝ} (hb : 0 < b) (hrhos : 0 < rhos) :
    dislocEnergyDensity (thresholdModulus mu k b rhos) (hardeningModulus mu k b rhos) dsβ =
      mu * k * (|dsβ / b| / rhos + (1 / 2 : ℝ) * (dsβ / b) ^ 2 / rhos ^ 2) := by
  rw [dislocEnergyDensity_def, thresholdModulus_def, hardeningModulus_def, dislocLength_def,
    abs_div, abs_of_pos hb]
  field_simp

/-- Ambrosio–Tortorelli (AT2) fracture energy density
$\psi_c(\alpha, |\nabla\alpha|^2) = G_c\big(\frac{\alpha^2}{4\ell} + \ell |\nabla\alpha|^2\big)$
(`eq:psic`). -/
noncomputable def fractureEnergyDensity (Gc ell alpha gradAlphaSq : ℝ) : ℝ :=
  Gc * (alpha ^ 2 / (4 * ell) + ell * gradAlphaSq)

lemma fractureEnergyDensity_def (Gc ell alpha gradAlphaSq : ℝ) :
    fractureEnergyDensity Gc ell alpha gradAlphaSq =
      Gc * (alpha ^ 2 / (4 * ell) + ell * gradAlphaSq) := by rw [fractureEnergyDensity]

/-- Optimal 1D AT2 damage profile $\alpha(d) = \exp(-|d|/(2\ell))$. -/
noncomputable def at2Profile (ell d : ℝ) : ℝ :=
  Real.exp (-|d| / (2 * ell))

lemma at2Profile_def (ell d : ℝ) : at2Profile ell d = Real.exp (-|d| / (2 * ell)) := by
  rw [at2Profile]

/-- Pointwise equipartition of local and gradient AT2 energy densities for $\alpha(d) =
e^{-|d|/(2\ell)}$ away from $d = 0$. -/
theorem at2Profile_pointwise_equipartition {ell d : ℝ} (hell : 0 < ell) (hd : d ≠ 0) :
    at2Profile ell d ^ 2 / (4 * ell) = ell * deriv (at2Profile ell) d ^ 2 := by
  have hderiv : deriv (at2Profile ell) d =
      -(if 0 < d then (1 : ℝ) else -1) / (2 * ell) * at2Profile ell d := by
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · have habs : ∀ᶠ x in nhds d, at2Profile ell x = Real.exp (x / (2 * ell)) := by
        filter_upwards [eventually_lt_nhds hneg] with x hx
        rw [at2Profile_def, abs_of_neg hx]; ring_nf
      rw [Filter.EventuallyEq.deriv_eq habs]
      split_ifs with hlt
      · exact absurd hlt hneg.not_gt
      have h1 : HasDerivAt (fun x ↦ Real.exp (x / (2 * ell)))
          (Real.exp (d / (2 * ell)) * (1 / (2 * ell))) d := by
        simpa using ((hasDerivAt_id d).div_const (2 * ell)).exp
      rw [h1.deriv, at2Profile_def, abs_of_neg hneg]
      ring
    · exact False.elim (hd rfl)
    · have habs : ∀ᶠ x in nhds d, at2Profile ell x = Real.exp (-x / (2 * ell)) := by
        filter_upwards [eventually_gt_nhds hpos] with x hx
        rw [at2Profile_def, abs_of_pos hx]
      rw [Filter.EventuallyEq.deriv_eq habs]
      split_ifs with hlt
      swap
      · exact absurd hpos hlt
      have h1 : HasDerivAt (fun x ↦ Real.exp (-x / (2 * ell)))
          (Real.exp (-d / (2 * ell)) * (-1 / (2 * ell))) d := by
        simpa using (((hasDerivAt_id d).neg).div_const (2 * ell)).exp
      rw [h1.deriv, at2Profile_def, abs_of_pos hpos]
      ring
  rw [hderiv]
  split_ifs <;> · field_simp; ring

/-- Half-width characterization of the damage band
$\{d \in \mathbb{R} \mid e^{-|d|/(2\ell)} > 1/2\}$: $|d| < 2\ell \ln 2$, giving total band width
$4\ell \ln 2$ (Table 1). -/
theorem at2Profile_gt_half_iff {ell d : ℝ} (hell : 0 < ell) :
    (1 / 2 : ℝ) < at2Profile ell d ↔ |d| < 2 * ell * Real.log 2 := by
  rw [at2Profile_def]
  have hlog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [← hlog, Real.exp_lt_exp]
  constructor
  · intro h
    have h1 : |d| / (2 * ell) < Real.log 2 := by
      have : -Real.log 2 < -(|d| / (2 * ell)) := by simpa [neg_div] using h
      linarith
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ell)).mp h1
    linarith
  · intro h
    have h1 : |d| / (2 * ell) < Real.log 2 :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ell)).mpr (by linarith)
    simpa [neg_div] using neg_lt_neg h1

end EnergyDensities

/-! ### 3. Notched-Disk Geometry and Mode I $K$-Field -/

section GeometryAndLoading

/-- Outer unit disk $\mathcal{D} = \{(x, y) \in \mathbb{R}^2 \mid x^2 + y^2 \le 1\}$
(`eq:domain`). -/
def outerDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1}

@[simp, grind =]
lemma mem_outerDisk_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ outerDisk ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rfl

/-- Elliptic notch
$\mathcal{C}_\epsilon = \{(x, y) \in \mathbb{R}^2 \mid (x + 1)^2 + y^2 / \epsilon^2 \le 1\}$
with tip at the origin $(0, 0)$ (`eq:domain`). -/
def ellipticNotch (eps : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 + 1) ^ 2 + p 1 ^ 2 / eps ^ 2 ≤ 1}

@[simp, grind =]
lemma mem_ellipticNotch_iff (eps : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ ellipticNotch eps ↔ (p 0 + 1) ^ 2 + p 1 ^ 2 / eps ^ 2 ≤ 1 := by rfl

/-- Notched single-crystal disk $\Omega_\epsilon = \mathcal{D} \setminus \mathcal{C}_\epsilon$
(`eq:domain`). -/
def notchedDisk (eps : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  outerDisk \ ellipticNotch eps

lemma notchedDisk_def (eps : ℝ) : notchedDisk eps = outerDisk \ ellipticNotch eps := by
  rw [notchedDisk]

/-- The crack tip $(0, 0)$ lies in the elliptic notch for every $\epsilon$. -/
theorem zero_mem_ellipticNotch {eps : ℝ} : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ellipticNotch eps := by
  simp [ellipticNotch]

/-- Every point $(x, 0)$ with $0 < x \le 1$ ahead of the notch tip lies in $\Omega_\epsilon$. -/
theorem aheadTip_mem_notchedDisk {eps x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) ∈ notchedDisk eps := by
  refine ⟨?_, ?_⟩
  · simp only [outerDisk, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · simp only [ellipticNotch, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, not_le]
    nlinarith

/-- Root radius $\rho_{\mathrm{tip}} = \epsilon^2 L_0$ at the vertex $(0, 0)$ of the elliptic
notch $\mathcal{C}_\epsilon$. -/
noncomputable def notchTipRadius (eps L0 : ℝ) : ℝ := eps ^ 2 * L0

lemma notchTipRadius_def (eps L0 : ℝ) : notchTipRadius eps L0 = eps ^ 2 * L0 := by
  rw [notchTipRadius]

/-- Plane-strain elastic modulus $E' = \frac{2\mu}{1 - \nu}$. -/
noncomputable def planeStrainModulus (mu nu : ℝ) : ℝ := 2 * mu / (1 - nu)

lemma planeStrainModulus_def (mu nu : ℝ) : planeStrainModulus mu nu = 2 * mu / (1 - nu) := by
  rw [planeStrainModulus]

/-- Normalized sharp-crack Griffith load $\kappa_c = \sqrt{E' G_c} / \mu$. -/
noncomputable def griffithLoad (mu nu Gc : ℝ) : ℝ :=
  Real.sqrt (planeStrainModulus mu nu * Gc) / mu

lemma griffithLoad_def (mu nu Gc : ℝ) :
    griffithLoad mu nu Gc = Real.sqrt (planeStrainModulus mu nu * Gc) / mu := by
  rw [griffithLoad]

/-- Quadratic energy release rate relation $G_c = \mu^2 \kappa_c^2 / E'$ for $\mu > 0$,
$\nu < 1$, and $G_c \ge 0$. -/
theorem griffithLoad_sq_mul_planeStrainModulus {mu nu Gc : ℝ}
    (hmu : 0 < mu) (hnu : nu < 1) (hGc : 0 ≤ Gc) :
    (mu * griffithLoad mu nu Gc) ^ 2 / planeStrainModulus mu nu = Gc := by
  have hE : 0 < planeStrainModulus mu nu := by
    rw [planeStrainModulus_def]
    have h1 : 0 < 1 - nu := sub_pos.mpr hnu
    positivity
  rw [griffithLoad_def, mul_div_cancel₀ _ hmu.ne', Real.sq_sqrt (by positivity),
    mul_div_cancel_left₀ _ hE.ne']

/-- Plane-strain Mode I asymptotic crack-tip displacement field $\mathbf{u}^K(\kappa, r, \vartheta)$
(`eq:Kfield`) in polar coordinates $(r, \vartheta)$ centered at the crack tip. -/
noncomputable def modeIKField (nu kappa r theta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    kappa * Real.sqrt (r / (2 * Real.pi)) * Real.cos (theta / 2) *
      (1 - 2 * nu + Real.sin (theta / 2) ^ 2),
    kappa * Real.sqrt (r / (2 * Real.pi)) * Real.sin (theta / 2) *
      (2 - 2 * nu - Real.cos (theta / 2) ^ 2)
  ]

lemma modeIKField_zero (nu kappa r theta : ℝ) :
    modeIKField nu kappa r theta 0 =
      kappa * Real.sqrt (r / (2 * Real.pi)) * Real.cos (theta / 2) *
        (1 - 2 * nu + Real.sin (theta / 2) ^ 2) := by
  rw [modeIKField]; rfl

lemma modeIKField_one (nu kappa r theta : ℝ) :
    modeIKField nu kappa r theta 1 =
      kappa * Real.sqrt (r / (2 * Real.pi)) * Real.sin (theta / 2) *
        (2 - 2 * nu - Real.cos (theta / 2) ^ 2) := by
  rw [modeIKField]; rfl

/-- Directly ahead of the crack tip ($\vartheta = 0$), the Mode I $K$-field has zero vertical
displacement $u_2 = 0$ and horizontal opening $u_1 = \kappa \sqrt{r/(2\pi)}(1 - 2\nu)$. -/
theorem modeIKField_ahead_tip (nu kappa r : ℝ) :
    modeIKField nu kappa r 0 =
      WithLp.toLp 2 ![kappa * Real.sqrt (r / (2 * Real.pi)) * (1 - 2 * nu), 0] := by
  ext i
  fin_cases i <;> simp [modeIKField_zero, modeIKField_one]

end GeometryAndLoading

/-! ### 4. Total Energy Functional and Energetic Nucleation Criterion -/

section EnergeticCriterion

/-- Total coupled energy functional $J[\mathbf{u}, \beta, \alpha]$ (`eq:J`) over a domain
$\Omega \subseteq \mathbb{R}^2$ equipped with a reference area measure $\mu_{\Omega}$. -/
noncomputable def totalEnergyFunctional
    (lam mu eta φ qc c2 Gc ell : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω,
    (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
      dislocEnergyDensity qc c2 (slipDirDeriv φ β x) +
      fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ

lemma totalEnergyFunctional_def
    (lam mu eta φ qc c2 Gc ell : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u β α =
      ∫ x in Ω,
        (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
          dislocEnergyDensity qc c2 (slipDirDeriv φ β x) +
          fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ := by
  rw [totalEnergyFunctional]

/-- Reduced energy functional $E[\beta]$ (`eq:Ebeta`) at frozen displacement $\mathbf{u}$ and
damage $\alpha$ with respect to the area measure $\mu_\Omega$. -/
noncomputable def slipEnergyFunctional
    (lam mu eta φ qc c2 : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α β : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω,
    (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
      dislocEnergyDensity qc c2 (slipDirDeriv φ β x)) ∂μΩ

/-- Damage-degraded resolved shear stress (Schmid stress) $\tau(x) =
(g(\alpha(x)) \mathbb{C} : \boldsymbol{\varepsilon}(\mathbf{u}(x))) : \mathbf{P}(\varphi)$
(`eq:crit`). -/
noncomputable def resolvedShearStress
    (lam mu eta φ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  degradation eta (α x) *
    frobeniusInner2 (isotropicStress lam mu (totalStrain u x)) (schmidTensor φ)

/-- Pointwise increment of the reduced slip energy density between $\beta$ and $0$:
$e(\beta) - e(0) = -\tau \beta + \frac{1}{2} g(\alpha)\mu \beta^2 + q_c |\partial_s\beta| +
\frac{c_2}{2}(\partial_s\beta)^2$. -/
theorem slipEnergy_sub_zero_integrand
    (lam mu eta φ qc c2 : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
        dislocEnergyDensity qc c2 (slipDirDeriv φ β x)) -
      (degradation eta (α x) *
          elasticEnergyDensity lam mu (elasticStrain φ u (fun _ ↦ 0) x) +
        dislocEnergyDensity qc c2 (slipDirDeriv φ (fun _ ↦ 0) x)) =
      -(resolvedShearStress lam mu eta φ u α x * β x) +
        (1 / 2 : ℝ) * degradation eta (α x) * mu * β x ^ 2 +
        qc * |slipDirDeriv φ β x| + (c2 / 2) * slipDirDeriv φ β x ^ 2 := by
  have h0 : elasticStrain φ u (fun _ ↦ 0) x = totalStrain u x := by
    ext i j
    simp [elasticStrain_def, plasticStrain_def]
  rw [h0, slipDirDeriv_zero, dislocEnergyDensity_zero, add_zero, elasticStrain_def,
    plasticStrain_def, elasticEnergyDensity_sub_smul_schmidTensor, dislocEnergyDensity_def,
    resolvedShearStress]
  ring

/-- **Energetic Dislocation Nucleation Criterion (`\label{sec:crit-primal}`, `\eqref{eq:crit}`)**:
For convex quadratic slip-hardening energy ($0 < \eta \le 1$, $0 < \mu$, $0 \le c_2$,
and $\alpha(x) \in [0, 1]$), the dislocation-free state $\beta \equiv 0$ is a global minimizer of
$E[\beta]$ over a scale-closed family $\mathcal{A}$ of admissible slip fields if and only if the
nonlocal first-variation inequality
$$
\left|\int_\Omega \tau\,\delta\beta\,da\right| \le q_c \int_\Omega |\partial_s\delta\beta|\,da
$$
holds for every admissible $\delta\beta \in \mathcal{A}$. Notice that the quadratic hardening
modulus $c_2$ drops out of the nucleation condition completely. -/
theorem isGlobalMin_zero_slip_iff_firstVariation
    {lam mu eta φ qc c2 : ℝ} {μΩ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Adm : Set (EuclideanSpace ℝ (Fin 2) → ℝ)}
    (hΩ : MeasurableSet Ω)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (hmu : 0 < mu) (hc2 : 0 ≤ c2)
    (hα : ∀ x ∈ Ω, α x ∈ Icc 0 1)
    (hAdm_scale : ∀ t : ℝ, ∀ β ∈ Adm, (fun x ↦ t * β x) ∈ Adm)
    (hAdm_diff : ∀ β ∈ Adm, ∀ x ∈ Ω, DifferentiableAt ℝ β x)
    (hInt_base : IntegrableOn
      (fun x ↦ degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x)) Ω μΩ)
    (hInt_quad : ∀ β ∈ Adm, IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * degradation eta (α x) * mu * β x ^ 2 +
        (c2 / 2) * slipDirDeriv φ β x ^ 2) Ω μΩ)
    (hInt_work : ∀ β ∈ Adm, IntegrableOn
      (fun x ↦ resolvedShearStress lam mu eta φ u α x * β x) Ω μΩ)
    (hInt_bv : ∀ β ∈ Adm, IntegrableOn (fun x ↦ qc * |slipDirDeriv φ β x|) Ω μΩ) :
    (∀ β ∈ Adm, slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α (fun _ ↦ 0) ≤
      slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α β) ↔
    (∀ δβ ∈ Adm,
      |∫ x in Ω, resolvedShearStress lam mu eta φ u α x * δβ x ∂μΩ| ≤
        qc * ∫ x in Ω, |slipDirDeriv φ δβ x| ∂μΩ) := by
  let W : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ :=
    fun β ↦ ∫ x in Ω, resolvedShearStress lam mu eta φ u α x * β x ∂μΩ
  let BV : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ :=
    fun β ↦ qc * ∫ x in Ω, |slipDirDeriv φ β x| ∂μΩ
  let Q : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ :=
    fun β ↦ ∫ x in Ω, ((1 / 2 : ℝ) * degradation eta (α x) * mu * β x ^ 2 +
      (c2 / 2) * slipDirDeriv φ β x ^ 2) ∂μΩ
  have hQ_nonneg : ∀ β, 0 ≤ Q β := by
    intro β
    refine setIntegral_nonneg hΩ fun x hx ↦ ?_
    have hg : eta ≤ degradation eta (α x) :=
      (degradation_mem_Icc heta1 (hα x hx).1 (hα x hx).2).1
    have hg0 : 0 ≤ degradation eta (α x) := le_trans heta0.le hg
    positivity
  have hdiff : ∀ β ∈ Adm,
      slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α β -
        slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α (fun _ ↦ 0) =
      -W β + BV β + Q β := by
    intro β hβ
    have hE0 : slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α (fun _ ↦ 0) =
        ∫ x in Ω, degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x) ∂μΩ := by
      rw [slipEnergyFunctional]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      have h0 : elasticStrain φ u (fun _ ↦ 0) x = totalStrain u x := by
        ext i j; simp [elasticStrain_def, plasticStrain_def]
      rw [h0, slipDirDeriv_zero, dislocEnergyDensity_zero, add_zero]
    have hEβ : slipEnergyFunctional lam mu eta φ qc c2 μΩ Ω u α β =
        (∫ x in Ω, degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x) ∂μΩ) +
          (-W β + BV β + Q β) := by
      have hpt : EqOn
          (fun x ↦ degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
            dislocEnergyDensity qc c2 (slipDirDeriv φ β x))
          (fun x ↦ (degradation eta (α x) * elasticEnergyDensity lam mu (totalStrain u x) -
              resolvedShearStress lam mu eta φ u α x * β x) +
            (qc * |slipDirDeriv φ β x| +
              ((1 / 2 : ℝ) * degradation eta (α x) * mu * β x ^ 2 +
                (c2 / 2) * slipDirDeriv φ β x ^ 2))) Ω := by
        intro x _
        have h1 := slipEnergy_sub_zero_integrand lam mu eta φ qc c2 u α β x
        have h0 : elasticStrain φ u (fun _ ↦ 0) x = totalStrain u x := by
          ext i j; simp [elasticStrain_def, plasticStrain_def]
        rw [h0, slipDirDeriv_zero, dislocEnergyDensity_zero, add_zero] at h1
        linarith
      rw [slipEnergyFunctional, setIntegral_congr_fun hΩ hpt]
      have hsub := integral_sub hInt_base (hInt_work β hβ)
      have hadd2 := integral_add (hInt_bv β hβ) (hInt_quad β hβ)
      have hadd1 := integral_add (hInt_base.sub (hInt_work β hβ))
        ((hInt_bv β hβ).add (hInt_quad β hβ))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub hadd2
      rw [hadd1, hsub, hadd2, integral_const_mul]
      dsimp only [W, BV, Q]
      ring
    rw [hEβ, hE0]
    ring
  have hscale_W : ∀ t : ℝ, ∀ β, W (fun x ↦ t * β x) = t * W β := by
    intro t β
    dsimp only [W]
    have hfn : (fun x ↦ resolvedShearStress lam mu eta φ u α x * (t * β x)) =
        (fun x ↦ t * (resolvedShearStress lam mu eta φ u α x * β x)) := by
      ext x; ring
    rw [hfn, integral_const_mul]
  have hscale_BV : ∀ t : ℝ, ∀ β ∈ Adm, BV (fun x ↦ t * β x) = |t| * BV β := by
    intro t β hβ
    dsimp only [BV]
    have hpt : EqOn (fun x ↦ |slipDirDeriv φ (fun y ↦ t * β y) x|)
        (fun x ↦ |t| * |slipDirDeriv φ β x|) Ω := by
      intro x hx
      dsimp only
      rw [slipDirDeriv_const_smul φ t (hAdm_diff β hβ x hx), abs_mul]
    rw [setIntegral_congr_fun hΩ hpt, integral_const_mul]
    ring
  have hscale_Q : ∀ t : ℝ, ∀ β ∈ Adm, Q (fun x ↦ t * β x) = t ^ 2 * Q β := by
    intro t β hβ
    dsimp only [Q]
    have hpt : EqOn
        (fun x ↦ (1 / 2 : ℝ) * degradation eta (α x) * mu * (t * β x) ^ 2 +
          (c2 / 2) * slipDirDeriv φ (fun y ↦ t * β y) x ^ 2)
        (fun x ↦ t ^ 2 * ((1 / 2 : ℝ) * degradation eta (α x) * mu * β x ^ 2 +
          (c2 / 2) * slipDirDeriv φ β x ^ 2)) Ω := by
      intro x hx
      dsimp only
      rw [slipDirDeriv_const_smul φ t (hAdm_diff β hβ x hx)]
      ring
    rw [setIntegral_congr_fun hΩ hpt, integral_const_mul]
  constructor
  · intro hmin δβ hδβ
    by_contra hgt
    push Not at hgt
    set Δ : ℝ := |W δβ| - BV δβ
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    set s : ℝ := if 0 ≤ W δβ then 1 else -1
    have hsW : s * W δβ = |W δβ| := by
      dsimp only [s]
      split_ifs with hw
      · rw [one_mul, abs_of_nonneg hw]
      · push Not at hw
        rw [abs_of_neg hw]
        ring
    have hs_abs : |s| = 1 := by
      dsimp only [s]; split_ifs <;> norm_num
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]; split_ifs <;> norm_num
    rcases eq_or_lt_of_le (hQ_nonneg δβ) with hQ0 | hQpos
    · have hmem : (fun x ↦ s * δβ x) ∈ Adm := hAdm_scale s δβ hδβ
      have h0le := sub_nonneg.mpr (hmin _ hmem)
      rw [hdiff _ hmem, hscale_W, hscale_BV s δβ hδβ, hscale_Q s δβ hδβ, ← hQ0, mul_zero,
        add_zero, hsW, hs_abs, one_mul] at h0le
      linarith
    · set eps : ℝ := Δ / (2 * Q δβ)
      have heps : 0 < eps := div_pos hΔ (by positivity)
      set t : ℝ := s * eps
      have hmem : (fun x ↦ t * δβ x) ∈ Adm := hAdm_scale t δβ hδβ
      have h0le := sub_nonneg.mpr (hmin _ hmem)
      rw [hdiff _ hmem, hscale_W, hscale_BV t δβ hδβ, hscale_Q t δβ hδβ] at h0le
      have htW : t * W δβ = eps * |W δβ| := by
        calc t * W δβ = eps * (s * W δβ) := by dsimp only [t]; ring
          _ = eps * |W δβ| := by rw [hsW]
      have htabs : |t| = eps := by
        dsimp only [t]
        rw [abs_mul, hs_abs, one_mul, abs_of_pos heps]
      have htsq : t ^ 2 = eps ^ 2 := by
        calc t ^ 2 = s ^ 2 * eps ^ 2 := by dsimp only [t]; ring
          _ = eps ^ 2 := by rw [hs_sq, one_mul]
      rw [htW, htabs, htsq] at h0le
      have hcancel : eps ^ 2 * Q δβ = eps * (Δ / 2) := by
        dsimp only [eps]
        field_simp
      have hpos_rhs : 0 < eps * (Δ / 2) := mul_pos heps (half_pos hΔ)
      have hneg_lhs : -(eps * |W δβ|) + eps * BV δβ + eps ^ 2 * Q δβ = -(eps * (Δ / 2)) := by
        dsimp only [Δ] at hcancel ⊢
        linarith
      linarith
  · intro hvar β hβ
    have h0le : 0 ≤ -W β + BV β + Q β := by
      have h1 : W β ≤ |W β| := le_abs_self (W β)
      have h2 : |W β| ≤ BV β := hvar β hβ
      have h3 : 0 ≤ Q β := hQ_nonneg β
      linarith
    have hd := hdiff β hβ
    linarith

end EnergeticCriterion

end Papers.arxiv_2608_04781
