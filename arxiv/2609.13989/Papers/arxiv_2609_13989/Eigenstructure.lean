module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Papers.arxiv_2609_13989.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# Eigenstructure, Hyperbolicity, and Riemann Invariants (`arxiv-2609.13989`)

This module formalizes Section 2 of:
Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of $n\times n$ hyperbolic systems
and shock stability for the viscous approximation"*, `arXiv:2609.13989`.

## Main declarations

- `Papers.arxiv_2609_13989.fluxFn`, `Papers.arxiv_2609_13989.fluxJacobian`,
  `Papers.arxiv_2609_13989.dirSpeed`, `Papers.arxiv_2609_13989.directionalFluxJacobian`:
  spatial flux $\mathbf{F}_j(\mathbf{U}) = V(\mathbf{U})\mathbf{U}$, flux Jacobian
  $\mathbf{A}(\mathbf{U})$, and directional Jacobian $\mathbf{A}_{\boldsymbol\nu}(\mathbf{U})$.
- `Papers.arxiv_2609_13989.lambdaLD`, `Papers.arxiv_2609_13989.lambdaGN`,
  `Papers.arxiv_2609_13989.dirLambdaLD`, `Papers.arxiv_2609_13989.dirLambdaGN`:
  linearly degenerate eigenvalue $V(\mathbf{U})$ and genuinely nonlinear eigenvalue
  $(k + 1) V(\mathbf{U})$, together with their directional multiples.
- `Papers.arxiv_2609_13989.eigVecTangential`, `Papers.arxiv_2609_13989.eigVecFamily`,
  `Papers.arxiv_2609_13989.eigVecBasis`: explicit right eigenvector basis of $\mathbb{R}^n$.
- `Papers.arxiv_2609_13989.isDiagonalizable_fluxJacobian`,
  `Papers.arxiv_2609_13989.isDiagonalizable_directionalFluxJacobian`: diagonalizability over
  $\mathbb{R}$ and hyperbolicity of the homogeneous system.
- `Papers.arxiv_2609_13989.linearDegeneracy_dirLambdaLD`,
  `Papers.arxiv_2609_13989.genuineNonlinearity_dirLambdaGN`,
  `Papers.arxiv_2609_13989.gradient_ratioVec_inner_self`: linear degeneracy, genuine
  nonlinearity, and the complete set of Riemann invariants $V(\mathbf{U})$ and $\theta_i$.

## Source correspondence

- `main.tex`, Section 2 (`sec: hyperbolicity`, lines 762-941):
  - `(2.1)-(2.3)` (lines 766-802): `fluxFn`, `fluxJacobian`, `dirSpeed`,
    `directionalFluxJacobian`, `fluxJacobian_apply`.
  - `lem:eigenstructure_homogeneous_system` (lines 804-921): `lambdaLD`, `lambdaGN`,
    `eigenspace_fluxJacobian_lambdaGN`, `eigenspace_fluxJacobian_lambdaLD`,
    `eigVecTangential`, `eigVecBasis`, `isDiagonalizable_fluxJacobian`,
    `isDiagonalizable_directionalFluxJacobian`.
  - Characteristic fields & Riemann invariants (lines 922-940):
    `linearDegeneracy_dirLambdaLD`, `genuineNonlinearity_dirLambdaGN`,
    `gradient_ratioVec_inner_self`.

## Formalization Notes

None in this module. Note that when $\sigma_{\boldsymbol\nu} = \sum_j \nu_j = 0$, the
directional Jacobian $\mathbf{A}_{\boldsymbol\nu}(\mathbf{U})$ vanishes identically so its
eigenspace at $0$ is all of $\mathbb{R}^n$; equality with the eigenspaces of
$\mathbf{A}(\mathbf{U})$ requires $\sigma_{\boldsymbol\nu} \neq 0$, while diagonalizability
holds unconditionally for every $\boldsymbol\nu \in \mathbb{R}^d$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### 1. Spatial Flux, Flux Jacobian, and Directional Jacobian -/

section FluxAndJacobian

/-- Homogeneous spatial flux `F_j(U) = V(U) • U` in `(1.1)`. -/
def fluxFn {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  V U • U

@[simp]
theorem fluxFn_apply {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : fluxFn V U = V U • U := by
  simp [fluxFn]

/-- Flux Jacobian `A(U) = D_U(V(U) • U)` as a continuous linear map on `ℝ^n`. -/
def fluxJacobian {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fluxFn V) U

theorem fluxJacobian_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) :
    fluxJacobian V U = fderiv ℝ (fluxFn V) U := by
  simp [fluxJacobian]

/-- Directional sum `σ_ν = ∑_{j=1}^d ν_j`. -/
def dirSpeed {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ν j

theorem dirSpeed_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) :
    dirSpeed ν = ∑ j : Fin d, ν j := by
  simp [dirSpeed]

/-- Directional flux Jacobian `A_ν(U) = ∑_{j=1}^d ν_j A(U)` in `(2.3)`. -/
def directionalFluxJacobian {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin d, ν j • fluxJacobian V U

theorem directionalFluxJacobian_eq_smul {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) :
    directionalFluxJacobian ν V U = dirSpeed ν • fluxJacobian V U := by
  rw [directionalFluxJacobian, dirSpeed, Finset.sum_smul]

@[simp]
theorem directionalFluxJacobian_apply {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U z : EuclideanSpace ℝ (Fin n)) :
    directionalFluxJacobian ν V U z = dirSpeed ν • fluxJacobian V U z := by
  rw [directionalFluxJacobian_eq_smul, smul_apply]

private theorem differentiableAt_of_admissible {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : DifferentiableAt ℝ V U := by
  rw [isAdmissibleVelocity_iff] at hV
  have hopen : IsOpen (coneC hn G) := isOpen_coneC hn hV.2.2.2.1
  exact (hV.2.2.2.2.2.2.2.1.contDiffAt (hopen.mem_nhds hU)).differentiableAt (by simp)

/-- Explicit action `A(U) z = V(U) z + ⟪∇_U V(U), z⟫ U` from `(2.10)`. -/
theorem fluxJacobian_apply {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (z : EuclideanSpace ℝ (Fin n)) :
    fluxJacobian V U z = V U • z + ⟪gradient V U, z⟫_ℝ • U := by
  have hdiff : DifferentiableAt ℝ V U := differentiableAt_of_admissible hV hU
  have hid : DifferentiableAt ℝ (id : EuclideanSpace ℝ (Fin n) → _) U := differentiableAt_id
  have hfun : fluxFn V = V • (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    ext W i
    simp [fluxFn]
  rw [fluxJacobian_def, hfun, fderiv_smul hdiff hid]
  simp [inner_gradient_left]

/-- Directional Jacobian action `A_ν(U) z = σ_ν (V(U) z + ⟪∇_U V(U), z⟫ U)`. -/
theorem directionalFluxJacobian_apply_formula {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin n)) :
    directionalFluxJacobian ν V U z = dirSpeed ν • (V U • z + ⟪gradient V U, z⟫_ℝ • U) := by
  rw [directionalFluxJacobian_apply, fluxJacobian_apply hV hU]

end FluxAndJacobian

/-! ### 2. Eigenvalues, Eigenspaces, and Explicit Right Eigenvector Basis -/

section Eigenstructure

/-- Linearly degenerate eigenvalue `λ_ld(U) = V(U)` from `(2.4)`. -/
def lambdaLD {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : ℝ :=
  V U

theorem lambdaLD_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : lambdaLD V U = V U := by
  simp [lambdaLD]

/-- Genuinely nonlinear eigenvalue `λ_g(U) = (k + 1) V(U)` from `(2.5)`. -/
def lambdaGN {n : ℕ} (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (k + 1) * V U

theorem lambdaGN_def {n : ℕ} (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) : lambdaGN k V U = (k + 1) * V U := by
  simp [lambdaGN]

/-- Directional linearly degenerate eigenvalue `λ_ld^ν(U) = σ_ν V(U)` from `(2.8)`. -/
def dirLambdaLD {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dirSpeed ν * V U

theorem dirLambdaLD_def {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) :
    dirLambdaLD ν V U = dirSpeed ν * V U := by
  simp [dirLambdaLD]

/-- Directional genuinely nonlinear eigenvalue `λ_g^ν(U) = σ_ν (k + 1) V(U)` from `(2.9)`. -/
def dirLambdaGN {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dirSpeed ν * (k + 1) * V U

theorem dirLambdaGN_def {d n : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) :
    dirLambdaGN ν k V U = dirSpeed ν * (k + 1) * V U := by
  simp [dirLambdaGN]

private theorem cone_ne_zero {n : ℕ} {hn : 0 < n}
    {G : Set (EuclideanSpace ℝ (Fin (n - 1)))} {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : U ≠ 0 := by
  intro h0
  have hpos : 0 < firstCoord hn U := (mem_coneC_iff hn G U).mp hU |>.1
  rw [firstCoord_apply, h0] at hpos
  simp at hpos

private theorem inner_gradient_V_self_pos {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : 0 < ⟪gradient V U, U⟫_ℝ := by
  rw [euler_homogeneity hV hU]
  rw [isAdmissibleVelocity_iff] at hV
  exact mul_pos hV.1 (hV.2.2.2.2.2.2.2.2.1 U hU)

private theorem gradient_V_ne_zero {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : gradient V U ≠ 0 := by
  intro h0
  have hpos := inner_gradient_V_self_pos hV hU
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Radial eigenvector identity `A(U) U = (k + 1) V(U) U`
(`lem:eigenstructure_homogeneous_system`). -/
theorem fluxJacobian_self {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : fluxJacobian V U U = lambdaGN k V U • U := by
  rw [fluxJacobian_apply hV hU, euler_homogeneity hV hU, lambdaGN_def, ← add_smul]
  congr 1
  ring

/-- Tangential eigenvector action `A(U) z = V(U) z` for `z ∈ ker ∇_U V(U)`. -/
theorem fluxJacobian_eq_smul_of_mem_ker {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ⟪gradient V U, z⟫_ℝ = 0) :
    fluxJacobian V U z = lambdaLD V U • z := by
  rw [fluxJacobian_apply hV hU, hz, zero_smul, add_zero, lambdaLD_def]

/-- Radial eigenspace characterization `E_g(U) = span {U}` from `(2.7)`. -/
theorem eigenspace_fluxJacobian_lambdaGN {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaGN k V U) = ℝ ∙ U := by
  ext z
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hz
    have hact : (fluxJacobian V U).toLinearMap z = fluxJacobian V U z := rfl
    rw [hact, fluxJacobian_apply hV hU, lambdaGN_def] at hz
    have hrhs : ((k + 1) * V U) • z = V U • z + (k * V U) • z := by
      rw [← add_smul]
      congr 1
      ring
    rw [hrhs] at hz
    have hdiff : (k * V U) • z = ⟪gradient V U, z⟫_ℝ • U := (add_left_cancel hz).symm
    rw [isAdmissibleVelocity_iff] at hV
    have hkV : k * V U ≠ 0 := mul_ne_zero hV.1.ne' (hV.2.2.2.2.2.2.2.2.1 U hU).ne'
    refine ⟨⟪gradient V U, z⟫_ℝ / (k * V U), ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← hdiff, inv_smul_smul₀ hkV]
  · rintro ⟨a, rfl⟩
    change fluxJacobian V U (a • U) = lambdaGN k V U • (a • U)
    rw [map_smul, fluxJacobian_self hV hU, smul_comm]

/-- Multiplicity `1` of the genuinely nonlinear eigenvalue `λ_g(U)`. -/
theorem finrank_eigenspace_fluxJacobian_lambdaGN {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.finrank ℝ
      (Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaGN k V U)) = 1 := by
  rw [eigenspace_fluxJacobian_lambdaGN hV hU]
  exact finrank_span_singleton (cone_ne_zero hU)

/-- `λ_g(U)` is an eigenvalue of `A(U)`. -/
theorem hasEigenvalue_fluxJacobian_lambdaGN {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.End.HasEigenvalue (fluxJacobian V U).toLinearMap (lambdaGN k V U) := by
  rw [Module.End.hasEigenvalue_iff, eigenspace_fluxJacobian_lambdaGN hV hU]
  simp [cone_ne_zero hU]

/-- Tangential eigenspace characterization `E_ld(U) = ker ∇_U V(U)` from `(2.6)`. -/
theorem eigenspace_fluxJacobian_lambdaLD {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaLD V U) =
      LinearMap.ker (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient V U) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := by
  ext z
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  change fluxJacobian V U z = lambdaLD V U • z ↔ ⟪gradient V U, z⟫_ℝ = 0
  constructor
  · intro hz
    rw [fluxJacobian_apply hV hU, lambdaLD_def] at hz
    have hsmul : ⟪gradient V U, z⟫_ℝ • U = 0 := by
      have h' : V U • z + ⟪gradient V U, z⟫_ℝ • U = V U • z + (0 : EuclideanSpace ℝ (Fin n)) := by
        simpa using hz
      exact add_left_cancel h'
    exact (smul_eq_zero.mp hsmul).resolve_right (cone_ne_zero hU)
  · exact fluxJacobian_eq_smul_of_mem_ker hV hU

/-- Multiplicity `n - 1` of the linearly degenerate eigenvalue `λ_ld(U)`. -/
theorem finrank_eigenspace_fluxJacobian_lambdaLD {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.finrank ℝ
      (Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaLD V U)) = n - 1 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient V U)
  have hsurj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / ⟪gradient V U, U⟫_ℝ) • U, ?_⟩
    simp only [L, map_smul, smul_eq_mul]
    change r / ⟪gradient V U, U⟫_ℝ *
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient V U) U = r
    rw [InnerProductSpace.toDual_apply_apply]
    exact div_mul_cancel₀ r (inner_gradient_V_self_pos hV hU).ne'
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
  rw [eigenspace_fluxJacobian_lambdaLD hV hU]
  change Module.finrank ℝ (LinearMap.ker L) = n - 1
  omega

/-- For `n > 1`, `λ_ld(U)` is an eigenvalue of `A(U)`. -/
theorem hasEigenvalue_fluxJacobian_lambdaLD {n : ℕ} {hn : 0 < n} (hn1 : 1 < n) {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.End.HasEigenvalue (fluxJacobian V U).toLinearMap (lambdaLD V U) := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hfr := finrank_eigenspace_fluxJacobian_lambdaLD hV hU
  rw [hbot, finrank_bot] at hfr
  omega

/-- Direct-sum intersection `E_g(U) ∩ E_ld(U) = {0}`
(`lem:eigenstructure_homogeneous_system`). -/
theorem eigenspace_fluxJacobian_disjoint {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Disjoint
      (Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaGN k V U))
      (Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaLD V U)) := by
  rw [eigenspace_fluxJacobian_lambdaGN hV hU, eigenspace_fluxJacobian_lambdaLD hV hU,
    Submodule.disjoint_def]
  intro z hz1 hz2
  rw [Submodule.mem_span_singleton] at hz1
  rw [LinearMap.mem_ker] at hz2
  rcases hz1 with ⟨a, rfl⟩
  have h0 : a * ⟪gradient V U, U⟫_ℝ = 0 := by
    simpa [map_smul, InnerProductSpace.toDual_apply_apply] using hz2
  have ha : a = 0 := (mul_eq_zero.mp h0).resolve_right (inner_gradient_V_self_pos hV hU).ne'
  simp [ha]

/-- Tangential right eigenvector `r_{j+2}(U) = e_{j+2} - (∂_{u_{j+2}} V(U) / (k V(U))) U`. -/
def eigVecTangential {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨j.1 + 1, by omega⟩ 1 -
    (coordPartial ⟨j.1 + 1, by omega⟩ V U / (k * V U)) • U

theorem eigVecTangential_def {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1)) :
    eigVecTangential hn k V U j =
      EuclideanSpace.single ⟨j.1 + 1, by omega⟩ 1 -
        (coordPartial ⟨j.1 + 1, by omega⟩ V U / (k * V U)) • U := by
  simp [eigVecTangential]

/-- Combined right eigenvector family `{r_g(U), r_2(U), ..., r_n(U)}` indexed by `Fin n`. -/
def eigVecFamily {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  if _hi : i.1 = 0 then U else eigVecTangential hn k V U ⟨i.1 - 1, by omega⟩

@[simp]
theorem eigVecFamily_zero {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) :
    eigVecFamily hn k V U ⟨0, hn⟩ = U := by
  simp [eigVecFamily]

@[simp]
theorem eigVecFamily_succ {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1)) :
    eigVecFamily hn k V U ⟨j.1 + 1, by omega⟩ = eigVecTangential hn k V U j := by
  simp [eigVecFamily]

/-- Orthogonality `⟪∇_U V(U), r_{j+2}(U)⟫ = 0` via Euler's homogeneity identity. -/
theorem inner_gradient_V_eigVecTangential {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (j : Fin (n - 1)) :
    ⟪gradient V U, eigVecTangential hn k V U j⟫_ℝ = 0 := by
  have hkV : k * V U ≠ 0 := by
    rw [isAdmissibleVelocity_iff] at hV
    exact mul_ne_zero hV.1.ne' (hV.2.2.2.2.2.2.2.2.1 U hU).ne'
  rw [eigVecTangential_def, inner_sub_right, inner_smul_right,
    euler_homogeneity hV hU, inner_gradient_left, ← coordPartial_apply]
  rw [div_mul_cancel₀ _ hkV, sub_self]

/-- Each `r_{j+2}(U)` is a right eigenvector of `A(U)` for `λ_ld(U)`. -/
theorem fluxJacobian_eigVecTangential {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (j : Fin (n - 1)) :
    fluxJacobian V U (eigVecTangential hn k V U j) =
      lambdaLD V U • eigVecTangential hn k V U j :=
  fluxJacobian_eq_smul_of_mem_ker hV hU (inner_gradient_V_eigVecTangential hV hU j)

/-- Linear independence of the full family `{r_g(U), r_2(U), ..., r_n(U)}` in `ℝ^n`. -/
theorem linearIndependent_eigVecFamily {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    LinearIndependent ℝ (eigVecFamily hn k V U) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let i0 : Fin n := ⟨0, hn⟩
  have hinner0 : ⟪gradient V U, ∑ i : Fin n, g i • eigVecFamily hn k V U i⟫_ℝ = 0 := by
    rw [hg, inner_zero_right]
  have hsum_inner :
      ⟪gradient V U, ∑ i : Fin n, g i • eigVecFamily hn k V U i⟫_ℝ =
        g i0 * ⟪gradient V U, U⟫_ℝ := by
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0term : ⟪gradient V U, g i0 • eigVecFamily hn k V U i0⟫_ℝ =
        g i0 * ⟪gradient V U, U⟫_ℝ := by
      rw [inner_smul_right, eigVecFamily_zero]
    have hrest :
        ∑ x ∈ Finset.univ.erase i0, ⟪gradient V U, g x • eigVecFamily hn k V U x⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      rw [inner_smul_right]
      have hvec : eigVecFamily hn k V U x = eigVecTangential hn k V U ⟨x.1 - 1, by omega⟩ := by
        simp [eigVecFamily, hx0]
      rw [hvec, inner_gradient_V_eigVecTangential hV hU, mul_zero]
    rw [h0term, hrest, add_zero]
  have hg0 : g i0 = 0 := by
    rw [hsum_inner] at hinner0
    exact (mul_eq_zero.mp hinner0).resolve_right (inner_gradient_V_self_pos hV hU).ne'
  let α : Fin n → ℝ := fun i ↦ coordPartial i V U / (k * V U)
  have hrest_vec :
      ∑ i ∈ Finset.univ.erase i0, g i • eigVecFamily hn k V U i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hg0, zero_smul, zero_add] at hg
    exact hg
  have hdecomp :
      ∑ i ∈ Finset.univ.erase i0, g i • eigVecFamily hn k V U i =
        (∑ i ∈ Finset.univ.erase i0, g i • EuclideanSpace.single i 1) -
          (∑ i ∈ Finset.univ.erase i0, g i * α i) • U := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hidx : (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    have hvec : eigVecFamily hn k V U i = EuclideanSpace.single i 1 - α i • U := by
      simp [eigVecFamily, eigVecTangential, hi0, hidx, α]
    rw [hvec, smul_sub, smul_smul]
  rw [hdecomp, sub_eq_zero] at hrest_vec
  have hcoord0 :
      (∑ i ∈ Finset.univ.erase i0, g i • EuclideanSpace.single i (1 : ℝ)) i0 =
        ((∑ i ∈ Finset.univ.erase i0, g i * α i) • U) i0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) hrest_vec
  have hlhs0 :
      (∑ i ∈ Finset.univ.erase i0, g i • EuclideanSpace.single i (1 : ℝ)) i0 = 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i0 ≠ i := (Finset.mem_erase.mp hi).1.symm
    simp [PiLp.smul_apply, hne]
  have hS0 : ∑ i ∈ Finset.univ.erase i0, g i * α i = 0 := by
    rw [hlhs0, PiLp.smul_apply, smul_eq_mul] at hcoord0
    have hu0 : U i0 ≠ 0 := by
      rw [← firstCoord_apply hn U]
      exact ((mem_coneC_iff hn G U).mp hU).1.ne'
    exact (mul_eq_zero.mp hcoord0.symm).resolve_right hu0
  rw [hS0, zero_smul] at hrest_vec
  intro i
  by_cases hi : i = i0
  · subst hi; exact hg0
  · have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hci := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hrest_vec
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hci
    rw [Finset.sum_eq_single_of_mem i hmem] at hci
    · simpa [PiLp.smul_apply, PiLp.single_apply] using hci
    · intro j _ hji
      simp [PiLp.smul_apply, hji.symm]

/-- Linear independence of `{r_2(U), ..., r_n(U)}` in `ℝ^n`. -/
theorem linearIndependent_eigVecTangential {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    LinearIndependent ℝ (eigVecTangential hn k V U) := by
  let emb : Fin (n - 1) → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Fin.ext (by have := congr_arg Fin.val hab; dsimp [emb] at this; omega)
  have hcomp : eigVecTangential hn k V U = eigVecFamily hn k V U ∘ emb := by
    ext j
    simp [emb]
  rw [hcomp]
  exact (linearIndependent_eigVecFamily hV hU).comp emb hemb

/-- `{r_2(U), ..., r_n(U)}` spans `E_ld(U) = ker ∇_U V(U)`. -/
theorem span_eigVecTangential_eq_eigenspace_lambdaLD {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Submodule.span ℝ (Set.range (eigVecTangential hn k V U)) =
      Module.End.eigenspace (fluxJacobian V U).toLinearMap (lambdaLD V U) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    exact fluxJacobian_eigVecTangential hV hU j
  · rw [finrank_span_eq_card (linearIndependent_eigVecTangential hV hU), Fintype.card_fin,
      finrank_eigenspace_fluxJacobian_lambdaLD hV hU]

/-- Explicit right eigenvector basis `{r_g(U), r_2(U), ..., r_n(U)}` of `ℝ^n`. -/
def eigVecBasis {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_eigVecFamily hV hU)
    (by simp)

@[simp]
theorem eigVecBasis_apply {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (i : Fin n) :
    eigVecBasis hV hU i = eigVecFamily hn k V U i := by
  simp [eigVecBasis]

/-- Eigenvalues `(λ_g(U), λ_ld(U), ..., λ_ld(U))` ordered along `eigVecBasis`. -/
def eigValFamily {n : ℕ} (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if i.1 = 0 then lambdaGN k V U else lambdaLD V U

/-- Action of `A(U)` on `eigVecBasis`. -/
theorem fluxJacobian_eigVecBasis {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (i : Fin n) :
    fluxJacobian V U (eigVecBasis hV hU i) =
      eigValFamily k V U i • eigVecBasis hV hU i := by
  rw [eigVecBasis_apply]
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi0
    simpa [eigValFamily] using fluxJacobian_self hV hU
  · have hvec : eigVecFamily hn k V U i = eigVecTangential hn k V U ⟨i.1 - 1, by omega⟩ := by
      simp [eigVecFamily, hi]
    simp only [eigValFamily, hi, ↓reduceIte, hvec]
    exact fluxJacobian_eigVecTangential hV hU ⟨i.1 - 1, by omega⟩

/-- `A(U)` is diagonalizable over `ℝ` for every `U ∈ 𝒞`
(`lem:eigenstructure_homogeneous_system`). -/
theorem isDiagonalizable_fluxJacobian {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    Module.End.IsDiagonalizable (fluxJacobian V U).toLinearMap :=
  (eigVecBasis hV hU).isDiagonalizable_of_apply_eq_smul
    (fun i ↦ fluxJacobian_eigVecBasis hV hU i)

/-- Action of `A_ν(U)` on `eigVecBasis`. -/
theorem directionalFluxJacobian_eigVecBasis {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    directionalFluxJacobian ν V U (eigVecBasis hV hU i) =
      (dirSpeed ν * eigValFamily k V U i) • eigVecBasis hV hU i := by
  rw [directionalFluxJacobian_apply, fluxJacobian_eigVecBasis hV hU, smul_smul]

/-- `A_ν(U)` is diagonalizable over `ℝ` for every `ν ∈ ℝ^d` and `U ∈ 𝒞` (hyperbolicity). -/
theorem isDiagonalizable_directionalFluxJacobian {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) :
    Module.End.IsDiagonalizable (directionalFluxJacobian ν V U).toLinearMap := by
  rw [directionalFluxJacobian_eq_smul]
  exact (isDiagonalizable_fluxJacobian hV hU).smul (dirSpeed ν)

/-- Hyperbolicity on the uniformly positive state space `𝒰`: `A_ν(U)` is diagonalizable for
every unit direction `ν ∈ ℝ^d` and `U ∈ 𝒰`. -/
theorem isDiagonalizable_directionalFluxJacobian_on_stateSpaceU {d n : ℕ} {hn : 0 < n}
    {k c : ℝ} {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsAdmissibleVelocity hn k c G K V)
    {U : EuclideanSpace ℝ (Fin n)} (hU : U ∈ stateSpaceU hn c K)
    (ν : EuclideanSpace ℝ (Fin d)) :
    Module.End.IsDiagonalizable (directionalFluxJacobian ν V U).toLinearMap := by
  have hV' := (isAdmissibleVelocity_iff hn k c G K V).mp hV
  exact isDiagonalizable_directionalFluxJacobian hV
    (stateSpaceU_subset_coneC hn hV'.2.1 hV'.2.2.2.2.2.2.1 hU) ν

/-- `U` is a right eigenvector of `A_ν(U)` with eigenvalue `dirLambdaGN ν k V U`. -/
theorem directionalFluxJacobian_self {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) :
    directionalFluxJacobian ν V U U = dirLambdaGN ν k V U • U := by
  rw [directionalFluxJacobian_apply, fluxJacobian_self hV hU, lambdaGN_def,
    dirLambdaGN_def, smul_smul, mul_assoc]

/-- Each `r_{j+2}(U)` is a right eigenvector of `A_ν(U)` with eigenvalue `dirLambdaLD ν V U`. -/
theorem directionalFluxJacobian_eigVecTangential {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) (j : Fin (n - 1)) :
    directionalFluxJacobian ν V U (eigVecTangential hn k V U j) =
      dirLambdaLD ν V U • eigVecTangential hn k V U j := by
  rw [directionalFluxJacobian_apply, fluxJacobian_eigVecTangential hV hU, lambdaLD_def,
    dirLambdaLD_def, smul_smul]

/-- `dirLambdaGN ν k V U` is an eigenvalue of `A_ν(U)` for every `ν ∈ ℝ^d`. -/
theorem hasEigenvalue_directionalFluxJacobian_dirLambdaGN {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) :
    Module.End.HasEigenvalue (directionalFluxJacobian ν V U).toLinearMap
      (dirLambdaGN ν k V U) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, cone_ne_zero hU⟩
  rw [Module.End.mem_eigenspace_iff]
  exact directionalFluxJacobian_self hV hU ν

/-- For `n > 1`, `dirLambdaLD ν V U` is an eigenvalue of `A_ν(U)` for every `ν ∈ ℝ^d`. -/
theorem hasEigenvalue_directionalFluxJacobian_dirLambdaLD {d n : ℕ} {hn : 0 < n}
    (hn1 : 1 < n) {k c : ℝ} {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsAdmissibleVelocity hn k c G K V)
    {U : EuclideanSpace ℝ (Fin n)} (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) :
    Module.End.HasEigenvalue (directionalFluxJacobian ν V U).toLinearMap
      (dirLambdaLD ν V U) := by
  let j0 : Fin (n - 1) := ⟨0, by omega⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨?_, (linearIndependent_eigVecTangential hV hU).ne_zero j0⟩
  rw [Module.End.mem_eigenspace_iff]
  exact directionalFluxJacobian_eigVecTangential hV hU ν j0

/-- When `σ_ν ≠ 0`, the directional eigenspaces coincide with those of `A(U)`. -/
theorem eigenspace_directionalFluxJacobian_eq_of_dirSpeed_ne_zero {d n : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : dirSpeed ν ≠ 0)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    Module.End.eigenspace (directionalFluxJacobian ν V U).toLinearMap (dirSpeed ν * μ) =
      Module.End.eigenspace (fluxJacobian V U).toLinearMap μ := by
  ext z
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change directionalFluxJacobian ν V U z = (dirSpeed ν * μ) • z ↔ fluxJacobian V U z = μ • z
  rw [directionalFluxJacobian_apply, ← smul_smul]
  exact smul_right_inj hν

end Eigenstructure

/-! ### 3. Characteristic Fields and Riemann Invariants -/

section CharacteristicFieldsAndRiemannInvariants

/-- Linear degeneracy of `λ_ld^ν`: `⟪∇_U λ_ld^ν(U), r_{j+2}(U)⟫ = 0`. -/
theorem linearDegeneracy_dirLambdaLD {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) (j : Fin (n - 1)) :
    ⟪gradient (fun W ↦ dirLambdaLD ν V W) U, eigVecTangential hn k V U j⟫_ℝ = 0 := by
  have hfun : (fun W ↦ dirLambdaLD ν V W) = dirSpeed ν • V := by
    ext W; simp [dirLambdaLD_def]
  rw [hfun, TauCeti.gradient_const_smul, RCLike.conj_to_real, inner_smul_left,
    inner_gradient_V_eigVecTangential hV hU j, mul_zero]

/-- Genuine nonlinearity formula `⟪∇_U λ_g^ν(U), r_g(U)⟫ = σ_ν k (k + 1) V(U)`. -/
theorem genuineNonlinearity_dirLambdaGN {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) (ν : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient (fun W ↦ dirLambdaGN ν k V W) U, U⟫_ℝ = dirSpeed ν * k * (k + 1) * V U := by
  have hfun : (fun W ↦ dirLambdaGN ν k V W) = (dirSpeed ν * (k + 1)) • V := by
    ext W; simp [dirLambdaGN_def, mul_assoc]
  rw [hfun, TauCeti.gradient_const_smul, inner_smul_left, euler_homogeneity hV hU]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Nonvanishing directional genuine nonlinearity whenever `σ_ν ≠ 0`. -/
theorem genuineNonlinearity_dirLambdaGN_ne_zero {d n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) {ν : EuclideanSpace ℝ (Fin d)} (hν : dirSpeed ν ≠ 0) :
    ⟪gradient (fun W ↦ dirLambdaGN ν k V W) U, U⟫_ℝ ≠ 0 := by
  rw [genuineNonlinearity_dirLambdaGN hV hU]
  rw [isAdmissibleVelocity_iff] at hV
  have hk1 : k + 1 ≠ 0 := by linarith [hV.1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hν hV.1.ne') hk1)
    (hV.2.2.2.2.2.2.2.2.1 U hU).ne'

/-- `0`-homogeneity of `ratioVec` under nonzero scalar dilations. -/
theorem ratioVec_smul {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0)
    (U : EuclideanSpace ℝ (Fin n)) :
    ratioVec hn (lam • U) = ratioVec hn U := by
  ext j
  simp [ratioVec_apply, mul_div_mul_left _ _ hlam]

/-- Each ratio `θ_{j+2}(U) = u_{j+2}/u_1` is a Riemann invariant for `r_g(U) = U`:
`⟪∇_U θ_{j+2}(U), U⟫ = 0`. -/
theorem gradient_ratioVec_inner_self {n : ℕ} (hn : 0 < n) {U : EuclideanSpace ℝ (Fin n)}
    (hU : firstCoord hn U ≠ 0) (j : Fin (n - 1)) :
    ⟪gradient (fun W ↦ ratioVec hn W j) U, U⟫_ℝ = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {W | firstCoord hn W ≠ 0}
  have hopen : IsOpen S :=
    isOpen_ne.preimage (contDiff_firstCoord hn (m := 0)).continuous
  have hcont : ContDiffOn ℝ ∞ (fun W ↦ ratioVec hn W j) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (contDiffOn_ratioVec hn (m := ∞))
  have hdiff : DifferentiableAt ℝ (fun W ↦ ratioVec hn W j) U :=
    (hcont.contDiffAt (hopen.mem_nhds hU)).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun lam : ℝ ↦ lam • U) U 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const U
  have hU1 : HasFDerivAt (fun W ↦ ratioVec hn W j)
      (fderiv ℝ (fun W ↦ ratioVec hn W j) U) ((1 : ℝ) • U) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hlhs := hU1.comp_hasDerivAt (1 : ℝ) hcurve
  have hev : ((fun W ↦ ratioVec hn W j) ∘ fun lam : ℝ ↦ lam • U) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ ratioVec hn U j := by
    filter_upwards [eventually_gt_nhds (zero_lt_one)] with lam hlam
    change ratioVec hn (lam • U) j = ratioVec hn U j
    rw [ratioVec_smul hn hlam.ne' U]
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (1 : ℝ) _)
  rwa [inner_gradient_left]

/-- Complete set of Riemann invariants `(V, θ_2, ..., θ_n)` on `𝒞`:
`∇_U V(U) ⟂ r_{j+2}(U)` and `∇_U θ_{j+2}(U) ⟂ r_g(U)`. -/
theorem riemannInvariants_orthogonal {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    (∀ j : Fin (n - 1), ⟪gradient V U, eigVecTangential hn k V U j⟫_ℝ = 0) ∧
      (∀ j : Fin (n - 1), ⟪gradient (fun W ↦ ratioVec hn W j) U, U⟫_ℝ = 0) :=
  ⟨fun j ↦ inner_gradient_V_eigVecTangential hV hU j,
    fun j ↦ gradient_ratioVec_inner_self hn ((mem_coneC_iff hn G U).mp hU).1.ne' j⟩

end CharacteristicFieldsAndRiemannInvariants

end Papers.arxiv_2609_13989
