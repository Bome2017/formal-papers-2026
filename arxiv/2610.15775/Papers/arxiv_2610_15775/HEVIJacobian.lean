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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_15775.DGSEMSplitForm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HEVI Approximate Vertical Jacobian and Projection Identity

Formalization of the horizontally-explicit, vertically-implicit (HEVI) vertical subsystem
projection identity, approximate acoustic flux Jacobian, semi-discrete residual, and
block-tridiagonal Jacobian matrices (the full column Fréchet derivative
`hasFDerivAt_verticalResidual` resides in `Papers.arxiv_2610_15775.HEVILinearization`),
following Section 3.3 of Artiano, Rueda-Ramírez, Knoth, Ranocha, and
Gassner, *GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- **Unit-normal projection & covariant comparison**:
  `Papers.arxiv_2610_15775.mulVecCLM`, `Papers.arxiv_2610_15775.momFluxTensor`,
  `unitNormal_dot_deriv_eq_zero`, `projection_identity`,
  `unitNormal_dot_deriv_pressure_eq`, `contravariant_dot_deriv_pressure_eq`.
- **Approximate vertical acoustic flux and Jacobian spectrum**:
  `Papers.arxiv_2610_15775.verticalAcousticFlux`,
  `Papers.arxiv_2610_15775.verticalAcousticFluxJac`,
  `hasFDerivAt_verticalAcousticFlux`, `charpoly_verticalAcousticFluxJac`,
  `verticalAcousticFluxJac_mulVec_eigen`.
- **Vertical semi-discrete residual, numerical fluxes, and block-tridiagonal Jacobian**:
  `Papers.arxiv_2610_15775.verticalNumFlux`,
  `Papers.arxiv_2610_15775.verticalWallFluxBottom`,
  `Papers.arxiv_2610_15775.verticalWallFluxTop`,
  `Papers.arxiv_2610_15775.verticalResidual`,
  `Papers.arxiv_2610_15775.verticalJacobian`,
  `Papers.arxiv_2610_15775.jacBlockDiag`,
  `Papers.arxiv_2610_15775.jacBlockSub`,
  `Papers.arxiv_2610_15775.jacBlockSup`,
  `verticalResidual_eq_splitForm`, `jacBlockDiag_interior_eq_formula`,
  `verticalJacobian_subBlock`, `verticalJacobian_supBlock`, `verticalJacobian_offDiag_eq_zero`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (, lines 637–859):
    - Projection identity ( & Remark, lines 668–689):
      `momFluxTensor`, `unitNormal_dot_deriv_eq_zero`, `projection_identity`,
      `unitNormal_dot_deriv_pressure_eq`, `contravariant_dot_deriv_pressure_eq`.
    - Acoustic flux & Jacobian (, lines 694–720):
      `verticalAcousticFlux`, `verticalAcousticFluxJac`, `hasFDerivAt_verticalAcousticFlux`,
      `charpoly_verticalAcousticFluxJac`, `verticalAcousticFluxJac_mulVec_eigen`.
    - Vertical residual & numerical flux (, ,
      , lines 721–757): `verticalNumFlux`, `verticalWallFluxBottom`,
      `verticalWallFluxTop`, `verticalResidual`, `verticalResidual_eq_splitForm`.
    - Block-tridiagonal Jacobian (, , ,
      lines 758–833): `jacBlockDiag`, `jacBlockSub`, `jacBlockSup`, `verticalJacobian`,
      `jacBlockDiag_interior_eq_formula`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Kronecker

open NumericalAnalysis NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

/-! ### 1. Matrix-to-CLM Helper and Projection Identity -/

section ProjectionIdentity

/-- Continuous linear map `(n → ℝ) →L[ℝ] (m → ℝ)` induced by matrix multiplication `M *ᵥ ·`. -/
def mulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j

@[simp, grind =] lemma mulVecCLM_apply {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) : mulVecCLM M v = M *ᵥ v := by
  ext i
  simp [mulVecCLM, Matrix.mulVec, dotProduct]

/-- Momentum flux tensor `T(ρ, v, p) = ρ • (v ⊗ v) + p • I₃`. -/
def momFluxTensor (ρ : ℝ) (v : Fin 3 → ℝ) (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ • Matrix.vecMulVec v v + p • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma momFluxTensor_def (ρ : ℝ) (v : Fin 3 → ℝ) (p : ℝ) :
    momFluxTensor ρ v p = ρ • Matrix.vecMulVec v v + p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n]
    {f g : ℝ → n → ℝ} {f' g' : n → ℝ} {ξ : ℝ}
    (hf : HasDerivAt f f' ξ) (hg : HasDerivAt g g' ξ) :
    HasDerivAt (fun x ↦ f x ⬝ᵥ g x) (f' ⬝ᵥ g ξ + f ξ ⬝ᵥ g') ξ := by
  have hcoord : ∀ l : n,
      HasDerivAt (fun x ↦ f x l * g x l) (f' l * g ξ l + f ξ l * g' l) ξ := fun l ↦ by
    have hf_l : HasDerivAt (fun x ↦ f x l) (f' l) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) l).hasFDerivAt.comp_hasDerivAt
        ξ hf
    have hg_l : HasDerivAt (fun x ↦ g x l) (g' l) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) l).hasFDerivAt.comp_hasDerivAt
        ξ hg
    exact hf_l.mul hg_l
  have hsum : HasDerivAt (fun x ↦ ∑ l : n, f x l * g x l)
      (∑ l : n, (f' l * g ξ l + f ξ l * g' l)) ξ :=
    HasDerivAt.fun_sum fun l _ ↦ hcoord l
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- Differentiating a unit-length normal field `ν x ⬝ᵥ ν x = 1` gives `ν ξ ⬝ᵥ ν' = 0`. -/
theorem unitNormal_dot_deriv_eq_zero {ν : ℝ → Fin 3 → ℝ} {ν' : Fin 3 → ℝ} {ξ : ℝ}
    (hunit : ∀ x, ν x ⬝ᵥ ν x = 1) (hν : HasDerivAt ν ν' ξ) : ν ξ ⬝ᵥ ν' = 0 := by
  have hdot := hasDerivAt_dotProduct hν hν
  have hconst : HasDerivAt (fun x ↦ ν x ⬝ᵥ ν x) 0 ξ := by
    simpa only [hunit] using hasDerivAt_const ξ (1 : ℝ)
  have huniq := hdot.unique hconst
  rw [dotProduct_comm ν' (ν ξ)] at huniq
  linarith

/-- **Projection identity**: for differentiable tensor `T`, vector `Ja3`, and unit vector `ν`
(`HasDerivAt`), `ν ξ ⬝ᵥ w' = ∂_ξ (ν ⬝ᵥ T Ja3) - ν' ⬝ᵥ (T ξ *ᵥ Ja3 ξ)`. -/
theorem projection_identity {ν : ℝ → Fin 3 → ℝ} {T : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ja3 : ℝ → Fin 3 → ℝ} {ν' w' : Fin 3 → ℝ} {ξ : ℝ}
    (hν : HasDerivAt ν ν' ξ) (hw : HasDerivAt (fun x ↦ T x *ᵥ Ja3 x) w' ξ) :
    HasDerivAt (fun x ↦ ν x ⬝ᵥ (T x *ᵥ Ja3 x)) (ν' ⬝ᵥ (T ξ *ᵥ Ja3 ξ) + ν ξ ⬝ᵥ w') ξ ∧
      ν ξ ⬝ᵥ w' = deriv (fun x ↦ ν x ⬝ᵥ (T x *ᵥ Ja3 x)) ξ - ν' ⬝ᵥ (T ξ *ᵥ Ja3 ξ) := by
  have hdot := hasDerivAt_dotProduct hν hw
  refine ⟨hdot, ?_⟩
  rw [hdot.deriv]
  ring

/-- **Zero pressure Christoffel term in unit-vector form**:
when `Ja3 x = n x • ν x` with unit normal `ν x ⬝ᵥ ν x = 1`, `ν ξ ⬝ᵥ (d/dξ (p • Ja3))` equals
`d/dξ (n * p)` identically, free of `∂_ξ ν`. -/
theorem unitNormal_dot_deriv_pressure_eq {ν : ℝ → Fin 3 → ℝ} {n p : ℝ → ℝ}
    {ν' : Fin 3 → ℝ} {n' p' : ℝ} {ξ : ℝ}
    (hunit : ∀ x, ν x ⬝ᵥ ν x = 1) (hν : HasDerivAt ν ν' ξ)
    (hn : HasDerivAt n n' ξ) (hp : HasDerivAt p p' ξ) :
    let Ja3 : ℝ → Fin 3 → ℝ := fun x ↦ n x • ν x
    HasDerivAt (fun x ↦ p x • Ja3 x) (p' • Ja3 ξ + p ξ • (n' • ν ξ + n ξ • ν')) ξ ∧
      HasDerivAt (fun x ↦ n x * p x) (n' * p ξ + n ξ * p') ξ ∧
      ν ξ ⬝ᵥ (p' • Ja3 ξ + p ξ • (n' • ν ξ + n ξ • ν')) = n' * p ξ + n ξ * p' := by
  intro Ja3
  have hJa : HasDerivAt Ja3 (n' • ν ξ + n ξ • ν') ξ := (hn.smul hν).congr_deriv (add_comm _ _)
  have hpJa : HasDerivAt (fun x ↦ p x • Ja3 x) (p' • Ja3 ξ + p ξ • (n' • ν ξ + n ξ • ν')) ξ :=
    (hp.smul hJa).congr_deriv (add_comm _ _)
  have hnp : HasDerivAt (fun x ↦ n x * p x) (n' * p ξ + n ξ * p') ξ := hn.mul hp
  have horth : ν ξ ⬝ᵥ ν' = 0 := unitNormal_dot_deriv_eq_zero hunit hν
  refine ⟨hpJa, hnp, ?_⟩
  dsimp only [Ja3]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hunit ξ, horth]
  ring

/-- **Covariant pressure Christoffel term**: projecting onto `Ja3` instead of
`ν` yields the extra term `-(1/2) * p * ∂_ξ (Ja3 ⬝ᵥ Ja3)`. -/
theorem contravariant_dot_deriv_pressure_eq {Ja3 : ℝ → Fin 3 → ℝ} {p : ℝ → ℝ}
    {Ja3' : Fin 3 → ℝ} {p' : ℝ} {ξ : ℝ}
    (hJa : HasDerivAt Ja3 Ja3' ξ) (hp : HasDerivAt p p' ξ) :
    let w' : Fin 3 → ℝ := p' • Ja3 ξ + p ξ • Ja3'
    HasDerivAt (fun x ↦ p x • Ja3 x) w' ξ ∧
      HasDerivAt (fun x ↦ (Ja3 x ⬝ᵥ Ja3 x) * p x)
        ((Ja3' ⬝ᵥ Ja3 ξ + Ja3 ξ ⬝ᵥ Ja3') * p ξ + (Ja3 ξ ⬝ᵥ Ja3 ξ) * p') ξ ∧
      HasDerivAt (fun x ↦ Ja3 x ⬝ᵥ Ja3 x) (Ja3' ⬝ᵥ Ja3 ξ + Ja3 ξ ⬝ᵥ Ja3') ξ ∧
      Ja3 ξ ⬝ᵥ w' =
        ((Ja3' ⬝ᵥ Ja3 ξ + Ja3 ξ ⬝ᵥ Ja3') * p ξ + (Ja3 ξ ⬝ᵥ Ja3 ξ) * p') -
          (1 / 2 : ℝ) * p ξ * (Ja3' ⬝ᵥ Ja3 ξ + Ja3 ξ ⬝ᵥ Ja3') := by
  intro w'
  have hpJa := (hp.smul hJa).congr_deriv (add_comm _ _)
  have hnormSq := hasDerivAt_dotProduct hJa hJa
  have hprod := hnormSq.mul hp
  refine ⟨hpJa, hprod, hnormSq, ?_⟩
  dsimp only [w']
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm Ja3' (Ja3 ξ)]
  ring

end ProjectionIdentity

/-! ### 2. Approximate Vertical Acoustic Flux and Characteristic Spectrum -/

section AcousticFluxJacobian

/-- Restricted vertical acoustic flux `\tilde f^{3V,c} = n • (ρw̃, p(ρθ), θ_f * ρw̃)`
acting on `u^V = ![ρ, ρw̃, ρθ]`. -/
noncomputable def verticalAcousticFlux (p₀ R γ n θf : ℝ) (uV : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![n * uV 1, n * eosPressure p₀ R γ (uV 2), n * θf * uV 1]

lemma verticalAcousticFlux_def (p₀ R γ n θf : ℝ) (uV : Fin 3 → ℝ) :
    verticalAcousticFlux p₀ R γ n θf uV =
      ![n * uV 1, n * eosPressure p₀ R γ (uV 2), n * θf * uV 1] := by rfl

/-- Approximate vertical flux Jacobian `\partial \tilde f^{3V,c} / \partial u^V`
in the `(ρ, ρw̃, ρθ)` ordering. -/
def verticalAcousticFluxJac (n α θf : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  n • !![0, 1, 0; 0, 0, α; 0, θf, 0]

lemma verticalAcousticFluxJac_def (n α θf : ℝ) :
    verticalAcousticFluxJac n α θf = n • !![0, 1, 0; 0, 0, α; 0, θf, 0] := by rfl

@[simp, grind =] lemma verticalAcousticFluxJac_apply (n α θf : ℝ) (i j : Fin 3) :
    verticalAcousticFluxJac n α θf i j = n * !![0, 1, 0; 0, 0, α; 0, θf, 0] i j := by rfl

/-- Exact Fréchet derivative of `verticalAcousticFlux` at any state `uV` with `0 < uV 2` (`ρθ > 0`),
giving `verticalAcousticFluxJac n α θf` with `α = γ * eosPressure p₀ R γ (uV 2) / uV 2`. -/
theorem hasFDerivAt_verticalAcousticFlux {p₀ R γ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R)
    (n θf : ℝ) {uV : Fin 3 → ℝ} (hρθ : 0 < uV 2) :
    let α : ℝ := γ * eosPressure p₀ R γ (uV 2) / uV 2
    HasFDerivAt (verticalAcousticFlux p₀ R γ n θf)
      (mulVecCLM (verticalAcousticFluxJac n α θf)) uV := by
  intro α
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hcoord : ∀ j : Fin 3,
      HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) uV := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  fin_cases i
  · have hf : HasFDerivAt (fun v : Fin 3 → ℝ ↦ n * v 1)
        (n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) uV :=
      (hcoord 1).const_mul n
    refine hf.congr_fderiv ?_
    ext v
    simp [mulVecCLM, Fin.sum_univ_three, verticalAcousticFluxJac_apply]
  · have hp_deriv := (hasDerivAt_eosPressure (γ := γ) hp₀ hR hρθ).comp_hasFDerivAt uV (hcoord 2)
    have hf := hp_deriv.const_mul n
    refine hf.congr_fderiv ?_
    ext v
    simp [mulVecCLM, Fin.sum_univ_three, verticalAcousticFluxJac_apply, α]
    ring
  · have hf : HasFDerivAt (fun v : Fin 3 → ℝ ↦ n * θf * v 1)
        ((n * θf) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) uV :=
      (hcoord 1).const_mul (n * θf)
    refine hf.congr_fderiv ?_
    ext v
    simp [mulVecCLM, Fin.sum_univ_three, verticalAcousticFluxJac_apply]

/-- Characteristic polynomial of `verticalAcousticFluxJac n α θf`:
`χ(X) = X * (X^2 - C (n^2 * α * θf))`. -/
theorem charpoly_verticalAcousticFluxJac (n α θf : ℝ) :
    (verticalAcousticFluxJac n α θf).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (n ^ 2 * α * θf)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [verticalAcousticFluxJac_apply, Fin.isValue]
  ring

/-- Right eigenvectors of `verticalAcousticFluxJac n α θf` for eigenvalues `0` and `±(n * c)`
whenever `c ^ 2 = α * θf`. -/
theorem verticalAcousticFluxJac_mulVec_eigen {n α θf c : ℝ} (hc : c ^ 2 = α * θf) :
    verticalAcousticFluxJac n α θf *ᵥ ![1, 0, 0] = 0 ∧
      verticalAcousticFluxJac n α θf *ᵥ ![1, c, θf] = (n * c) • ![1, c, θf] ∧
      verticalAcousticFluxJac n α θf *ᵥ ![1, -c, θf] = (-(n * c)) • ![1, -c, θf] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · suffices n * α * θf = n * c * c by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      rw [mul_assoc, ← hc]; ring
    · suffices n * θf * c = n * c * θf by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      ring
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · suffices n * α * θf = -(n * c) * (-c) by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      rw [mul_assoc, ← hc]; ring
    · suffices n * θf * (-c) = -(n * c) * θf by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      ring

end AcousticFluxJacobian

/-! ### 3. Vertical Semi-Discrete Residual, Numerical Fluxes, and Block Jacobian -/

section VerticalResidualAndJacobian

/-- Interior-interface acoustic-LMARS numerical flux `\hat{f}_{e+1/2}`
in `(ρ, ρθ, ρw̃)` ordering, using reference sound speed `c₀`, frozen potential temperatures
`θL, θR`, and interface metric factor `nIface`. -/
noncomputable def verticalNumFlux (p₀ R γ c₀ nIface θL θR : ℝ)
    (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let pL := eosPressure p₀ R γ (uL 1)
  let pR := eosPressure p₀ R γ (uR 1)
  let wL := uL 2
  let wR := uR 2
  let θAvg := twoPointAvg θL θR
  ![nIface * (twoPointAvg wL wR - (1 / (2 * c₀)) * twoPointJump pL pR),
    nIface * (twoPointAvg (θL * wL) (θR * wR) - (θAvg / (2 * c₀)) * twoPointJump pL pR),
    nIface * (twoPointAvg pL pR - (c₀ / 2) * twoPointJump wL wR)]

/-- Bottom reflecting-wall numerical flux at `(e = 0, k = 0)` obtained from mirror state
`p_ghost = p_int`, `ρw̃_ghost = -ρw̃_int`: `f̂^ρ = 0`, `f̂^{ρθ} = 0`,
`f̂^{ρw̃} = nIface * (p_int - c₀ * ρw̃_int)`. -/
noncomputable def verticalWallFluxBottom (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, nIface * (eosPressure p₀ R γ (u 1) - c₀ * u 2)]

/-- Top reflecting-wall numerical flux at `(e = Nz - 1, k = N)` obtained from mirror state
`p_ghost = p_int`, `ρw̃_ghost = -ρw̃_int`: `f̂^ρ = 0`, `f̂^{ρθ} = 0`,
`f̂^{ρw̃} = nIface * (p_int + c₀ * ρw̃_int)`. -/
noncomputable def verticalWallFluxTop (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, nIface * (eosPressure p₀ R γ (u 1) + c₀ * u 2)]

lemma verticalNumFlux_def (p₀ R γ c₀ nIface θL θR : ℝ) (uL uR : Fin 3 → ℝ) :
    verticalNumFlux p₀ R γ c₀ nIface θL θR uL uR =
      ![nIface * (twoPointAvg (uL 2) (uR 2) -
          (1 / (2 * c₀)) * twoPointJump (eosPressure p₀ R γ (uL 1)) (eosPressure p₀ R γ (uR 1))),
        nIface * (twoPointAvg (θL * uL 2) (θR * uR 2) -
          (twoPointAvg θL θR / (2 * c₀)) *
            twoPointJump (eosPressure p₀ R γ (uL 1)) (eosPressure p₀ R γ (uR 1))),
        nIface * (twoPointAvg (eosPressure p₀ R γ (uL 1)) (eosPressure p₀ R γ (uR 1)) -
          (c₀ / 2) * twoPointJump (uL 2) (uR 2))] := by rfl

lemma verticalWallFluxBottom_def (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxBottom p₀ R γ c₀ nIface u =
      ![0, 0, nIface * (eosPressure p₀ R γ (u 1) - c₀ * u 2)] := by rfl

lemma verticalWallFluxTop_def (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxTop p₀ R γ c₀ nIface u =
      ![0, 0, nIface * (eosPressure p₀ R γ (u 1) + c₀ * u 2)] := by rfl

@[simp, grind =] lemma verticalWallFluxBottom_zero (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxBottom p₀ R γ c₀ nIface u 0 = 0 := by rfl

@[simp, grind =] lemma verticalWallFluxBottom_one (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxBottom p₀ R γ c₀ nIface u 1 = 0 := by rfl

@[simp, grind =] lemma verticalWallFluxTop_zero (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxTop p₀ R γ c₀ nIface u 0 = 0 := by rfl

@[simp, grind =] lemma verticalWallFluxTop_one (p₀ R γ c₀ nIface : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxTop p₀ R γ c₀ nIface u 1 = 0 := by rfl

/-- Consistency of `verticalWallFluxBottom` with `verticalNumFlux` evaluated against the
reflecting-wall mirror state `![u 0, u 1, -u 2]`. -/
theorem verticalWallFluxBottom_eq_mirror (p₀ R γ c₀ nIface θ : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxBottom p₀ R γ c₀ nIface u =
      verticalNumFlux p₀ R γ c₀ nIface θ θ ![u 0, u 1, -u 2] u := by
  ext c
  fin_cases c
  · simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
  · simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
  · simp only [verticalWallFluxBottom_def, verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
    change nIface * (eosPressure p₀ R γ (u 1) - c₀ * u 2) =
      nIface * ((eosPressure p₀ R γ (u 1) + eosPressure p₀ R γ (u 1)) / 2 -
        c₀ / 2 * (u 2 - -u 2))
    ring

/-- Consistency of `verticalWallFluxTop` with `verticalNumFlux` against mirror state
`![u 0, u 1, -u 2]`. -/
theorem verticalWallFluxTop_eq_mirror (p₀ R γ c₀ nIface θ : ℝ) (u : Fin 3 → ℝ) :
    verticalWallFluxTop p₀ R γ c₀ nIface u =
      verticalNumFlux p₀ R γ c₀ nIface θ θ u ![u 0, u 1, -u 2] := by
  ext c
  fin_cases c
  · simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
  · simp [verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
  · simp only [verticalWallFluxTop_def, verticalNumFlux_def, twoPointAvg_def, twoPointJump_def]
    change nIface * (eosPressure p₀ R γ (u 1) + c₀ * u 2) =
      nIface * ((eosPressure p₀ R γ (u 1) + eosPressure p₀ R γ (u 1)) / 2 -
        c₀ / 2 * (-u 2 - u 2))
    ring

/-- Lower-interface numerical flux of element `e` (reflecting bottom wall at `e.1 = 0`,
interior interface with element `e - 1` otherwise). -/
noncomputable def columnLowerNumFlux {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ)
    (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ) (e : Fin Nz) : Fin 3 → ℝ :=
  if h : e.1 = 0 then
    verticalWallFluxBottom p₀ R γ c₀ (n e 0) (fun v ↦ U e v 0)
  else
    let e' : Fin Nz := ⟨e.1 - 1, by omega⟩
    verticalNumFlux p₀ R γ c₀ (n e' (Fin.last N))
      (θ e' (Fin.last N)) (θ e 0) (fun v ↦ U e' v (Fin.last N)) (fun v ↦ U e v 0)

/-- Upper-interface numerical flux of element `e` (reflecting top wall at `e.1 + 1 = Nz`,
interior interface with element `e + 1` otherwise). -/
noncomputable def columnUpperNumFlux {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ)
    (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ) (e : Fin Nz) : Fin 3 → ℝ :=
  if h : e.1 + 1 < Nz then
    let e' : Fin Nz := ⟨e.1 + 1, h⟩
    verticalNumFlux p₀ R γ c₀ (n e (Fin.last N))
      (θ e (Fin.last N)) (θ e' 0) (fun v ↦ U e v (Fin.last N)) (fun v ↦ U e' v 0)
  else
    verticalWallFluxTop p₀ R γ c₀ (n e (Fin.last N)) (fun v ↦ U e v (Fin.last N))

lemma columnLowerNumFlux_zero {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : e.1 = 0) :
    columnLowerNumFlux p₀ R γ c₀ n θ U e =
      verticalWallFluxBottom p₀ R γ c₀ (n e 0) (fun v ↦ U e v 0) := by
  rw [columnLowerNumFlux]
  simp only [eq_true he, ↓reduceDIte]

lemma columnLowerNumFlux_pos {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : e.1 ≠ 0) :
    columnLowerNumFlux p₀ R γ c₀ n θ U e =
      verticalNumFlux p₀ R γ c₀ (n ⟨e.1 - 1, by omega⟩ (Fin.last N))
        (θ ⟨e.1 - 1, by omega⟩ (Fin.last N)) (θ e 0)
        (fun v ↦ U ⟨e.1 - 1, by omega⟩ v (Fin.last N)) (fun v ↦ U e v 0) := by
  rw [columnLowerNumFlux]
  simp only [eq_false he, ↓reduceDIte]

lemma columnUpperNumFlux_lt {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : e.1 + 1 < Nz) :
    columnUpperNumFlux p₀ R γ c₀ n θ U e =
      verticalNumFlux p₀ R γ c₀ (n e (Fin.last N))
        (θ e (Fin.last N)) (θ ⟨e.1 + 1, he⟩ 0)
        (fun v ↦ U e v (Fin.last N)) (fun v ↦ U ⟨e.1 + 1, he⟩ v 0) := by
  rw [columnUpperNumFlux]
  simp only [eq_true he, ↓reduceDIte]

lemma columnUpperNumFlux_top {Nz N : ℕ} (p₀ R γ c₀ : ℝ)
    (n θ : Fin Nz → Fin (N + 1) → ℝ) (U : Fin Nz → Fin 3 → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : ¬ e.1 + 1 < Nz) :
    columnUpperNumFlux p₀ R γ c₀ n θ U e =
      verticalWallFluxTop p₀ R γ c₀ (n e (Fin.last N)) (fun v ↦ U e v (Fin.last N)) := by
  rw [columnUpperNumFlux]
  simp only [eq_false he, ↓reduceDIte]

/-- Semi-discrete vertical column residual `R^V(U^V)` on `Fin Nz × Fin 3 × Fin (N + 1)` with
variable ordering `(ρ, ρθ, ρw̃)`. -/
noncomputable def verticalResidual (Nz N : ℕ) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (idx : Fin Nz × Fin 3 × Fin (N + 1)) : ℝ :=
  let e := idx.1
  let v := idx.2.1
  let k := idx.2.2
  let U3 : Fin Nz → Fin 3 → Fin (N + 1) → ℝ := fun e' v' m' ↦ U (e', v', m')
  let Dhat := gllStrongDiff N
  let fLow := columnLowerNumFlux p₀ R γ c₀ n θ U3 e v
  let fUp := columnUpperNumFlux p₀ R γ c₀ n θ U3 e v
  let invM := (Jvol e k * gllRefWeights N k)⁻¹
  let bdy := (if k = Fin.last N then fUp else 0) - (if k = 0 then fLow else 0)
  match v with
  | 0 => -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * U3 e 2 m) + bdy)
  | 1 => -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * θ e m * U3 e 2 m) + bdy)
  | 2 => -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * eosPressure p₀ R γ (U3 e 1 m)) + bdy) -
      g e k * U3 e 0 k

lemma verticalResidual_def (Nz N : ℕ) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v : Fin 3) (k : Fin (N + 1)) :
    verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, v, k) =
      let U3 : Fin Nz → Fin 3 → Fin (N + 1) → ℝ := fun e' v' m' ↦ U (e', v', m')
      let Dhat := gllStrongDiff N
      let fLow := columnLowerNumFlux p₀ R γ c₀ n θ U3 e v
      let fUp := columnUpperNumFlux p₀ R γ c₀ n θ U3 e v
      let invM := (Jvol e k * gllRefWeights N k)⁻¹
      let bdy := (if k = Fin.last N then fUp else 0) - (if k = 0 then fLow else 0)
      match v with
      | 0 => -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * U3 e 2 m) + bdy)
      | 1 => -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * θ e m * U3 e 2 m) + bdy)
      | 2 =>
          -invM * (∑ m : Fin (N + 1), Dhat k m * (n e m * eosPressure p₀ R γ (U3 e 1 m)) + bdy) -
            g e k * U3 e 0 k := by rfl

lemma verticalResidual_zero (Nz N : ℕ) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, 0, k) =
      -(Jvol e k * gllRefWeights N k)⁻¹ *
        (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * U (e, 2, m)) +
          ((if k = Fin.last N then
              columnUpperNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 0 else 0) -
            (if k = 0 then
              columnLowerNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 0 else 0))) := by
  rfl

lemma verticalResidual_one (Nz N : ℕ) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, 1, k) =
      -(Jvol e k * gllRefWeights N k)⁻¹ *
        (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * θ e m * U (e, 2, m)) +
          ((if k = Fin.last N then
              columnUpperNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 1 else 0) -
            (if k = 0 then
              columnLowerNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 1 else 0))) := by
  rfl

lemma verticalResidual_two (Nz N : ℕ) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, 2, k) =
      -(Jvol e k * gllRefWeights N k)⁻¹ *
        (∑ m : Fin (N + 1), gllStrongDiff N k m * (n e m * eosPressure p₀ R γ (U (e, 1, m))) +
          ((if k = Fin.last N then
              columnUpperNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 2 else 0) -
            (if k = 0 then
              columnLowerNumFlux p₀ R γ c₀ n θ (fun e' v' m' ↦ U (e', v', m')) e 2 else 0))) -
        g e k * U (e, 0, k) := by
  rfl

/-- **Split-form equivalence of `verticalResidual`**: when `1 ≤ N`, replacing
`gllStrongDiff N` acting on the nodal flux by `gllSkewMatrix N` acting on the two-point arithmetic
average leaves every component of `verticalResidual` unchanged. -/
theorem verticalResidual_eq_splitForm {Nz N : ℕ} (hN : 1 ≤ N) (p₀ R γ c₀ : ℝ)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (e : Fin Nz) (v : Fin 3) (k : Fin (N + 1)) :
    let U3 : Fin Nz → Fin 3 → Fin (N + 1) → ℝ := fun e' v' m' ↦ U (e', v', m')
    let S := gllSkewMatrix N
    let fLow := columnLowerNumFlux p₀ R γ c₀ n θ U3 e v
    let fUp := columnUpperNumFlux p₀ R γ c₀ n θ U3 e v
    let invM := (Jvol e k * gllRefWeights N k)⁻¹
    let bdy := (if k = Fin.last N then fUp else 0) - (if k = 0 then fLow else 0)
    verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, v, k) =
      match v with
      | 0 =>
          -invM * (∑ m : Fin (N + 1), S k m * twoPointAvg (n e k * U3 e 2 k) (n e m * U3 e 2 m) +
            bdy)
      | 1 =>
          -invM * (∑ m : Fin (N + 1), S k m *
            twoPointAvg (n e k * θ e k * U3 e 2 k) (n e m * θ e m * U3 e 2 m) + bdy)
      | 2 =>
          -invM * (∑ m : Fin (N + 1), S k m *
            twoPointAvg (n e k * eosPressure p₀ R γ (U3 e 1 k))
              (n e m * eosPressure p₀ R γ (U3 e 1 m)) + bdy) - g e k * U3 e 0 k := by
  intro U3 S fLow fUp invM bdy
  have hS_eq : ∀ f : Fin (N + 1) → ℝ,
      ∑ m : Fin (N + 1), S k m * twoPointAvg (f k) (f m) =
        ∑ m : Fin (N + 1), gllStrongDiff N k m * f m := fun f ↦ by
    have h := gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff (M := ℝ) hN f k
    simpa only [smul_eq_mul, twoPointAvg_def, one_div, inv_mul_eq_div] using h.trans rfl
  fin_cases v
  · rw [verticalResidual_def]
    dsimp only
    rw [← hS_eq (fun m ↦ n e m * U3 e 2 m)]
  · rw [verticalResidual_def]
    dsimp only
    rw [← hS_eq (fun m ↦ n e m * θ e m * U3 e 2 m)]
  · rw [verticalResidual_def]
    dsimp only
    rw [← hS_eq (fun m ↦ n e m * eosPressure p₀ R γ (U3 e 1 m))]

/-- Nodal boundary-damping diagonal vector `B_{n,12}^{(e)}` (zero at physical walls,
`n_{e±1/2}` at interior interfaces). -/
def bdyNDiag (Nz N : ℕ) (n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Fin (N + 1) → ℝ :=
  fun k ↦
    (if k = 0 ∧ e.1 ≠ 0 then n e 0 else 0) +
      (if k = Fin.last N ∧ e.1 + 1 < Nz then n e (Fin.last N) else 0)

/-- Nodal boundary-damping diagonal vector `B_{nθ}^{(e)}` (zero at physical walls,
`n_{e±1/2} * ⟨θ⟩_{e±1/2}` at interior interfaces). -/
noncomputable def bdyNThetaDiag (Nz N : ℕ) (n θ : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) : Fin (N + 1) → ℝ :=
  fun k ↦
    (if h : k = 0 ∧ e.1 ≠ 0 then
        n e 0 * twoPointAvg (θ ⟨e.1 - 1, by omega⟩ (Fin.last N)) (θ e 0)
      else 0) +
      (if h : k = Fin.last N ∧ e.1 + 1 < Nz then
        n e (Fin.last N) * twoPointAvg (θ e (Fin.last N)) (θ ⟨e.1 + 1, h.2⟩ 0)
      else 0)

/-- Nodal momentum boundary-damping diagonal vector `B_{n,33}^{(e)}` (`2 * n` at physical
reflecting walls so `(c₀/2) M⁻¹ B_{n,33} = c₀ n / (J ω)` at walls, and `n` at interior
interfaces). -/
def bdyNMomDiag (Nz N : ℕ) (n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) : Fin (N + 1) → ℝ :=
  fun k ↦
    (if k = 0 then (if e.1 = 0 then 2 * n e 0 else n e 0) else 0) +
      (if k = Fin.last N then
        (if e.1 + 1 < Nz then n e (Fin.last N) else 2 * n e (Fin.last N))
      else 0)

/-- Physical wall corner matrix `B_wall^{(e)}`: `-1` at `(0,0)` when `e.1 = 0` (bottom wall),
`+1` at `(N,N)` when `e.1 + 1 = Nz` (top wall), `0` elsewhere. -/
def wallBoundaryOp (Nz N : ℕ) (e : Fin Nz) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun k ↦
    (if k = 0 ∧ e.1 = 0 then (-1 : ℝ) else 0) +
      (if k = Fin.last N ∧ ¬ e.1 + 1 < Nz then (1 : ℝ) else 0)

/-- Element mass matrix `ℳ^{(e)} = diag(J^{(e)}_k ω_k)`. -/
noncomputable def elemMassMatrix (N : ℕ) (Jvol : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun k ↦ Jvol k * gllRefWeights N k

lemma bdyNDiag_def (Nz N : ℕ) (n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    bdyNDiag Nz N n e k =
      (if k = 0 ∧ e.1 ≠ 0 then n e 0 else 0) +
        (if k = Fin.last N ∧ e.1 + 1 < Nz then n e (Fin.last N) else 0) := by rfl

lemma bdyNThetaDiag_def (Nz N : ℕ) (n θ : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    bdyNThetaDiag Nz N n θ e k =
      (if _ : k = 0 ∧ e.1 ≠ 0 then
          n e 0 * twoPointAvg (θ ⟨e.1 - 1, by omega⟩ (Fin.last N)) (θ e 0)
        else 0) +
        (if h : k = Fin.last N ∧ e.1 + 1 < Nz then
          n e (Fin.last N) * twoPointAvg (θ e (Fin.last N)) (θ ⟨e.1 + 1, h.2⟩ 0)
        else 0) := by rfl

lemma bdyNMomDiag_def (Nz N : ℕ) (n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    bdyNMomDiag Nz N n e k =
      (if k = 0 then (if e.1 = 0 then 2 * n e 0 else n e 0) else 0) +
        (if k = Fin.last N then
          (if e.1 + 1 < Nz then n e (Fin.last N) else 2 * n e (Fin.last N))
        else 0) := by rfl

lemma wallBoundaryOp_apply (Nz N : ℕ) (e : Fin Nz) (k m : Fin (N + 1)) :
    wallBoundaryOp Nz N e k m =
      if k = m then
        (if k = 0 ∧ e.1 = 0 then (-1 : ℝ) else 0) +
          (if k = Fin.last N ∧ ¬ e.1 + 1 < Nz then (1 : ℝ) else 0)
      else 0 := by
  simp [wallBoundaryOp, Matrix.diagonal_apply]

lemma elemMassMatrix_apply (N : ℕ) (Jvol : Fin (N + 1) → ℝ) (k m : Fin (N + 1)) :
    elemMassMatrix N Jvol k m = if k = m then Jvol k * gllRefWeights N k else 0 := by
  simp [elemMassMatrix, Matrix.diagonal_apply]

/-- At a physical bottom wall (`e.1 = 0`, `1 ≤ N`), `bdyNDiag` and `bdyNThetaDiag` vanish at
node `0`, whereas `bdyNMomDiag` equals `2 * n e 0`. -/
theorem wallCorner_bottom {Nz N : ℕ} (hN : 1 ≤ N) (n θ : Fin Nz → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : e.1 = 0) :
    bdyNDiag Nz N n e 0 = 0 ∧ bdyNThetaDiag Nz N n θ e 0 = 0 ∧
      bdyNMomDiag Nz N n e 0 = 2 * n e 0 := by
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [bdyNDiag_def, bdyNThetaDiag_def, bdyNMomDiag_def, he, h0N]

/-- At a physical top wall (`e.1 + 1 = Nz`, `1 ≤ N`), `bdyNDiag` and `bdyNThetaDiag` vanish at
node `Fin.last N`, whereas `bdyNMomDiag` equals `2 * n e (Fin.last N)`. -/
theorem wallCorner_top {Nz N : ℕ} (hN : 1 ≤ N) (n θ : Fin Nz → Fin (N + 1) → ℝ)
    {e : Fin Nz} (he : ¬ e.1 + 1 < Nz) :
    bdyNDiag Nz N n e (Fin.last N) = 0 ∧ bdyNThetaDiag Nz N n θ e (Fin.last N) = 0 ∧
      bdyNMomDiag Nz N n e (Fin.last N) = 2 * n e (Fin.last N) := by
  have hN0 : Fin.last N ≠ (0 : Fin (N + 1)) := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [bdyNDiag_def, bdyNThetaDiag_def, bdyNMomDiag_def, he, hN0]

/-- Element-diagonal Jacobian subblock `(v, v')` of `jacBlockDiag`, grouped by `(ρ, ρθ, ρw̃)`. -/
noncomputable def jacBlockDiagSub (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (v v' : Fin 3) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let invM := Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹
  let S := gllSkewMatrix N
  let W := wallBoundaryOp Nz N e
  let Sflux := S - W
  let Spres := S + W
  let Bn := Matrix.diagonal (bdyNDiag Nz N n e)
  let Bnθ := Matrix.diagonal (bdyNThetaDiag Nz N n θ e)
  let Bnm := Matrix.diagonal (bdyNMomDiag Nz N n e)
  match v, v' with
  | 0, 1 => -(1 / (2 * c₀)) • (invM * Bn * Matrix.diagonal (α e))
  | 0, 2 => -(1 / 2 : ℝ) • (invM * Sflux * Matrix.diagonal (n e))
  | 1, 1 => -(1 / (2 * c₀)) • (invM * Bnθ * Matrix.diagonal (α e))
  | 1, 2 => -(1 / 2 : ℝ) • (invM * Sflux * Matrix.diagonal (fun m ↦ n e m * θ e m))
  | 2, 0 => -Matrix.diagonal (g e)
  | 2, 1 => -(1 / 2 : ℝ) • (invM * Spres * Matrix.diagonal (fun m ↦ n e m * α e m))
  | 2, 2 => -(c₀ / 2 : ℝ) • (invM * Bnm)
  | _, _ => 0

/-- Element-diagonal block `J^{(e,e)}` (with physical-wall boundary corners) on
`Fin 3 × Fin (N + 1)`. -/
noncomputable def jacBlockDiag (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ :=
  Matrix.of fun (v, k) (v', m) ↦ jacBlockDiagSub Nz N c₀ Jvol n θ α g e v v' k m

/-- Lower-neighbor coupling block `J^{(e, e-1)}`: rank-1 interface coupling between row node `0`
of element `e` and column node `Fin.last N` of element `e' = e - 1`. -/
noncomputable def jacBlockSub (N : ℕ) (c₀ nIface θL θAvg αL J0 : ℝ) :
    Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ :=
  let scale := nIface / (2 * J0 * gllRefWeights N 0)
  let varMat : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, αL / c₀, 1; 0, θAvg * αL / c₀, θL; 0, αL, c₀]
  let nodeMat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.single (0 : Fin (N + 1)) (Fin.last N) (1 : ℝ)
  scale • (varMat ⊗ₖ nodeMat)

/-- Upper-neighbor coupling block `J^{(e, e+1)}`: rank-1 interface coupling between row node
`Fin.last N` of element `e` and column node `0` of element `e' = e + 1`. -/
noncomputable def jacBlockSup (N : ℕ) (c₀ nIface θR θAvg αR JN : ℝ) :
    Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ :=
  let scale := -(nIface / (2 * JN * gllRefWeights N (Fin.last N)))
  let varMat : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, -(αR / c₀), 1; 0, -(θAvg * αR / c₀), θR; 0, αR, -c₀]
  let nodeMat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.single (Fin.last N) (0 : Fin (N + 1)) (1 : ℝ)
  scale • (varMat ⊗ₖ nodeMat)

/-- Global vertical column Jacobian `J^V` on `Fin Nz × Fin 3 × Fin (N + 1)`, block-tridiagonal
in the element index `e : Fin Nz`. -/
noncomputable def verticalJacobian (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) :
    Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ :=
  Matrix.of fun (e, r) (e', c) ↦
    if e = e' then
      jacBlockDiag Nz N c₀ Jvol n θ α g e r c
    else if e.1 = e'.1 + 1 then
      jacBlockSub N c₀ (n e' (Fin.last N)) (θ e' (Fin.last N))
        (twoPointAvg (θ e' (Fin.last N)) (θ e 0)) (α e' (Fin.last N)) (Jvol e 0) r c
    else if e.1 + 1 = e'.1 then
      jacBlockSup N c₀ (n e (Fin.last N)) (θ e' 0)
        (twoPointAvg (θ e (Fin.last N)) (θ e' 0)) (α e' 0) (Jvol e (Fin.last N)) r c
    else 0

lemma jacBlockDiag_apply (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (v v' : Fin 3) (k m : Fin (N + 1)) :
    jacBlockDiag Nz N c₀ Jvol n θ α g e (v, k) (v', m) =
      jacBlockDiagSub Nz N c₀ Jvol n θ α g e v v' k m := by rfl

lemma jacBlockSub_apply (N : ℕ) (c₀ nIface θL θAvg αL J0 : ℝ)
    (v v' : Fin 3) (k m : Fin (N + 1)) :
    jacBlockSub N c₀ nIface θL θAvg αL J0 (v, k) (v', m) =
      if k = 0 ∧ m = Fin.last N then
        (nIface / (2 * J0 * gllRefWeights N 0)) *
          !![0, αL / c₀, 1; 0, θAvg * αL / c₀, θL; 0, αL, c₀] v v'
      else 0 := by
  simp only [jacBlockSub, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases h : k = 0 ∧ m = Fin.last N
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd ⟨h'.1.symm, h'.2.symm⟩ h]
    simp

lemma jacBlockSup_apply (N : ℕ) (c₀ nIface θR θAvg αR JN : ℝ)
    (v v' : Fin 3) (k m : Fin (N + 1)) :
    jacBlockSup N c₀ nIface θR θAvg αR JN (v, k) (v', m) =
      if k = Fin.last N ∧ m = 0 then
        -(nIface / (2 * JN * gllRefWeights N (Fin.last N))) *
          !![0, -(αR / c₀), 1; 0, -(θAvg * αR / c₀), θR; 0, αR, -c₀] v v'
      else 0 := by
  simp only [jacBlockSup, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases h : k = Fin.last N ∧ m = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd ⟨h'.1.symm, h'.2.symm⟩ h]
    simp

@[simp, grind =] lemma verticalJacobian_diag (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (r c : Fin 3 × Fin (N + 1)) :
    verticalJacobian Nz N c₀ Jvol n θ α g (e, r) (e, c) =
      jacBlockDiag Nz N c₀ Jvol n θ α g e r c := by
  simp [verticalJacobian]

theorem verticalJacobian_subBlock (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz} (he : e.1 = e'.1 + 1)
    (r c : Fin 3 × Fin (N + 1)) :
    verticalJacobian Nz N c₀ Jvol n θ α g (e, r) (e', c) =
      jacBlockSub N c₀ (n e' (Fin.last N)) (θ e' (Fin.last N))
        (twoPointAvg (θ e' (Fin.last N)) (θ e 0)) (α e' (Fin.last N)) (Jvol e 0) r c := by
  have hne : e ≠ e' := fun h ↦ by subst h; omega
  simp [verticalJacobian, hne, he]

theorem verticalJacobian_supBlock (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz} (he : e.1 + 1 = e'.1)
    (r c : Fin 3 × Fin (N + 1)) :
    verticalJacobian Nz N c₀ Jvol n θ α g (e, r) (e', c) =
      jacBlockSup N c₀ (n e (Fin.last N)) (θ e' 0)
        (twoPointAvg (θ e (Fin.last N)) (θ e' 0)) (α e' 0) (Jvol e (Fin.last N)) r c := by
  have hne : e ≠ e' := fun h ↦ by subst h; omega
  have hnot : ¬ e.1 = e'.1 + 1 := by omega
  simp [verticalJacobian, hne, hnot, he]

/-- All off-tridiagonal blocks (`|e - e'| > 1`) of `verticalJacobian` vanish identically. -/
theorem verticalJacobian_offDiag_eq_zero (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e e' : Fin Nz}
    (hne : e ≠ e') (hsub : e.1 ≠ e'.1 + 1) (hsup : e.1 + 1 ≠ e'.1)
    (r c : Fin 3 × Fin (N + 1)) :
    verticalJacobian Nz N c₀ Jvol n θ α g (e, r) (e', c) = 0 := by
  simp [verticalJacobian, hne, hsub, hsup]

/-- For interior elements (`0 < e.1` and `e.1 + 1 < Nz`), `wallBoundaryOp Nz N e = 0`, so
`jacBlockDiagSub` reduces directly to the interior formula with pure `gllSkewMatrix N`. -/
theorem wallBoundaryOp_interior {Nz N : ℕ} {e : Fin Nz} (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) :
    wallBoundaryOp Nz N e = 0 := by
  ext k m
  simp [wallBoundaryOp_apply, he0, heN]

/-- **Interior element-diagonal block formula**: for an interior element (`e.1 ≠ 0` and
`e.1 + 1 < Nz`) with `1 ≤ N` and nonzero `Jvol e k`, `jacBlockDiagSub` equals
`-(1/2) (M^{(e)})⁻¹ [ ... ]` across all `3 × 3` subblocks. -/
theorem jacBlockDiag_interior_eq_formula {Nz N : ℕ} (hN : 1 ≤ N) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz}
    (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) (hJ : ∀ k, Jvol e k ≠ 0) (v v' : Fin 3) :
    let invM : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹
    let S := gllSkewMatrix N
    let Bn := Matrix.diagonal (bdyNDiag Nz N n e)
    let Bnθ := Matrix.diagonal (bdyNThetaDiag Nz N n θ e)
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e v v' =
      match v, v' with
      | 0, 0 => 0
      | 0, 1 => -(1 / 2 : ℝ) • (invM * ((1 / c₀) • (Bn * Matrix.diagonal (α e))))
      | 0, 2 => -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (n e)))
      | 1, 0 => 0
      | 1, 1 => -(1 / 2 : ℝ) • (invM * ((1 / c₀) • (Bnθ * Matrix.diagonal (α e))))
      | 1, 2 => -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (fun m ↦ n e m * θ e m)))
      | 2, 0 =>
          -(1 / 2 : ℝ) • (invM * ((2 : ℝ) • (elemMassMatrix N (Jvol e) * Matrix.diagonal (g e))))
      | 2, 1 => -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (fun m ↦ n e m * α e m)))
      | 2, 2 => -(1 / 2 : ℝ) • (invM * (c₀ • Bn)) := by
  intro invM S Bn Bnθ
  have hw_pos : ∀ k, 0 < gllRefWeights N k := fun k ↦ (isFSBPOperator_gll hN).weight_pos k
  have hM_ne : ∀ k, Jvol e k * gllRefWeights N k ≠ 0 := fun k ↦
    mul_ne_zero (hJ k) (hw_pos k).ne'
  have hW : wallBoundaryOp Nz N e = 0 := wallBoundaryOp_interior he0 heN
  have hBm : bdyNMomDiag Nz N n e = bdyNDiag Nz N n e := by
    ext k
    simp [bdyNMomDiag_def, bdyNDiag_def, he0, heN]
  rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
  · rfl
  · change -(1 / (2 * c₀)) • (invM * Bn * Matrix.diagonal (α e)) =
      -(1 / 2 : ℝ) • (invM * ((1 / c₀) • (Bn * Matrix.diagonal (α e))))
    rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change -(1 / 2 : ℝ) • (invM * (S - wallBoundaryOp Nz N e) * Matrix.diagonal (n e)) =
      -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (n e)))
    rw [hW, sub_zero, Matrix.mul_assoc]
  · rfl
  · change -(1 / (2 * c₀)) • (invM * Bnθ * Matrix.diagonal (α e)) =
      -(1 / 2 : ℝ) • (invM * ((1 / c₀) • (Bnθ * Matrix.diagonal (α e))))
    rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change -(1 / 2 : ℝ) •
        (invM * (S - wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * θ e m)) =
      -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (fun m ↦ n e m * θ e m)))
    rw [hW, sub_zero, Matrix.mul_assoc]
  · change -Matrix.diagonal (g e) =
      -(1 / 2 : ℝ) • (invM * ((2 : ℝ) • (elemMassMatrix N (Jvol e) * Matrix.diagonal (g e))))
    ext k m
    simp only [Matrix.neg_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smul_eq_mul, elemMassMatrix_apply, invM]
    split_ifs with hkm
    · subst hkm
      calc -(g e k)
          = -((Jvol e k * gllRefWeights N k)⁻¹ * (Jvol e k * gllRefWeights N k) * g e k) := by
              rw [inv_mul_cancel₀ (hM_ne k), one_mul]
        _ = -(1 / 2 : ℝ) * ((Jvol e k * gllRefWeights N k)⁻¹ *
              (2 * (Jvol e k * gllRefWeights N k * g e k))) := by ring
    · ring
  · change -(1 / 2 : ℝ) •
        (invM * (S + wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * α e m)) =
      -(1 / 2 : ℝ) • (invM * (S * Matrix.diagonal (fun m ↦ n e m * α e m)))
    rw [hW, add_zero, Matrix.mul_assoc]
  · change -(c₀ / 2 : ℝ) • (invM * Matrix.diagonal (bdyNMomDiag Nz N n e)) =
      -(1 / 2 : ℝ) • (invM * (c₀ • Bn))
    rw [hBm, Matrix.mul_smul, smul_smul]
    congr 1
    ring

lemma jacBlockDiagSub_00 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 0 0 = 0 := by rfl

lemma jacBlockDiagSub_01 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 0 1 =
      -(1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        Matrix.diagonal (bdyNDiag Nz N n e) * Matrix.diagonal (α e)) := by rfl

lemma jacBlockDiagSub_02 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 0 2 =
      -(1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal (n e)) := by rfl

lemma jacBlockDiagSub_10 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 1 0 = 0 := by rfl

lemma jacBlockDiagSub_11 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 1 1 =
      -(1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        Matrix.diagonal (bdyNThetaDiag Nz N n θ e) * Matrix.diagonal (α e)) := by rfl

lemma jacBlockDiagSub_12 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 1 2 =
      -(1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N - wallBoundaryOp Nz N e) *
        Matrix.diagonal (fun m ↦ n e m * θ e m)) := by rfl

lemma jacBlockDiagSub_20 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 2 0 = -Matrix.diagonal (g e) := by rfl

lemma jacBlockDiagSub_21 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 2 1 =
      -(1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N + wallBoundaryOp Nz N e) *
        Matrix.diagonal (fun m ↦ n e m * α e m)) := by rfl

lemma jacBlockDiagSub_22 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    jacBlockDiagSub Nz N c₀ Jvol n θ α g e 2 2 =
      -(c₀ / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        Matrix.diagonal (bdyNMomDiag Nz N n e)) := by rfl

end VerticalResidualAndJacobian

end Papers.arxiv_2610_15775
