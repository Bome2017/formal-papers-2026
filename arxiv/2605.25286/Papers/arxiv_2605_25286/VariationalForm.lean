module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Microscale Strong and Variational Forms of Continuum Mechanics

Formalization of the microscale strong and variational continuum-mechanical formulations and
reference hyperelastic constitutive relations of A. Neelakandan, K. Albe, and B. Eidel,
*Atomistic-Continuum Coupling by Homogenization* (`arXiv:2605.25286v1`), Section 2 and
Subsection 2.1, under standard Lean axioms:

1. **Double contraction, Green--Lagrange linearization, stress-power conjugacy, and
   hyperelasticity**: `tensorColon`, `greenLagrangeVar`, `greenLagrangeVarCLM`,
   `hasFDerivAt_greenStVenant`, `stress_power_conjugacy_chain`, and hyperelastic PK1 stress,
   first tangent tensor `𝔸 = ∂²ψ / ∂F ∂F`, and PK2 stress (`hyperelasticPK1`,
   `hyperelasticFirstTangent`, `fderiv_hyperelasticPK1_eq_applyMatrix_hyperelasticFirstTangent`,
   `hasMajorSymm_hyperelasticFirstTangent`, `hyperelasticPK2`).
2. **Material divergence, repaired product identity, and discrepancy witness**:
   `materialScalarDiv`, `materialDiv`, `IsInStaticEquilibrium`,
   `div_transpose_mulVec_sub_tensorColon_grad`, and a 3D counterexample on `(0, 1)³` refuting
   `Div[Pᵀ δu] - P : Grad[Pᵀ δu]` (`erratum1_paper_div_grad_identity_false`).
3. **Admissible Sobolev virtual space and polyhedral strong-to-weak equivalence**:
   `admissibleVirtualSpace`, `isClosed_admissibleVirtualSpace`, `sobolevH1VecOfContDiff`, and
   derivation of both the PK1 and Lagrangian PK2 / Green--Lagrange weak forms via polyhedral
   Gauss--Green integration (`weak_form_of_static_equilibrium_polyhedron`).

## Main declarations

- `tensorColon`, `greenLagrangeVar`, `greenLagrangeVarCLM`, `hasFDerivAt_greenStVenant`,
  `fderiv_greenStVenant`, `stress_power_conjugacy_chain`, `hyperelasticPK1`,
  `apply_eq_tensorColon_hyperelasticPK1`, `hyperelasticFirstTangent`,
  `fderiv_hyperelasticPK1_eq_applyMatrix_hyperelasticFirstTangent`,
  `hasMajorSymm_hyperelasticFirstTangent`, `hyperelasticPK2`, `mul_hyperelasticPK2_of_isUnit`,
  `hyperelasticPK1_comp_greenStVenant`, `hyperelasticPK2_comp_greenStVenant`.
- `deformationMatrix_apply_fin`, `materialScalarDiv`, `materialDiv`, `IsInStaticEquilibrium`,
  `div_transpose_mulVec_sub_tensorColon_grad`, `erratum1_paper_div_grad_identity_false`.
- `polyhedronComponentFacetTraceL`, `admissibleVirtualSpace`, `isClosed_admissibleVirtualSpace`,
  `admissibleVirtualSpace_univ_eq_range_sobolevH10VecInclL`, `sobolevH1VecOfContDiff`,
  `value_sobolevH1VecOfContDiff_ae`, `mem_admissibleVirtualSpace_sobolevH1VecOfContDiff`,
  `weak_form_of_static_equilibrium_polyhedron`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`):
  - Section 2, `\label{eq:Variational-form-Lagrange-continuum}`
    (lines 80--120): `tensorColon`, `greenLagrangeVar`, `hasFDerivAt_greenStVenant`,
    `stress_power_conjugacy_chain`, `materialScalarDiv`, `materialDiv`, `IsInStaticEquilibrium`,
    `div_transpose_mulVec_sub_tensorColon_grad`, `erratum1_paper_div_grad_identity_false`,
    `admissibleVirtualSpace`, `weak_form_of_static_equilibrium_polyhedron`.
  - Subsection 2.1,
    `\label{eq:hyperelasticity-PF}` (lines 133--141): `hyperelasticPK1`,
    `apply_eq_tensorColon_hyperelasticPK1`, `hyperelasticFirstTangent`,
    `fderiv_hyperelasticPK1_eq_applyMatrix_hyperelasticFirstTangent`,
    `hasMajorSymm_hyperelasticFirstTangent`, `hyperelasticPK2`,
    `hyperelasticPK1_comp_greenStVenant`, `hyperelasticPK2_comp_greenStVenant`.

## Formalization Notes

- Section 2, line 99 (`arXiv:2605.25286v1`): the inline identity transforming
  `(Div[P] + ρ b) · δu` writes `Div[Pᵀ · δu] - P : Grad[Pᵀ · δu]` instead of
  `Div[Pᵀ · δu] - P : Grad[δu]`. On `ℬ₀ = (0, 1)³` with `φ(X) = 2 X` (`det F = 8 > 0`), uniform
  `P(X) = 2 I`, `b = 0`, and `δu(X) = (X₀, 0, 0)`, the unamended expression equals
  `-2 ≠ Div[P] · δu = 0` (`erratum1_paper_div_grad_identity_false`); the repaired identity is
  `div_transpose_mulVec_sub_tensorColon_grad`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_25286

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
  Topology

/-! ### Part 1: Tensor Double Contraction, Green--Lagrange Linearization & Hyperelasticity -/

section TensorColon
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Double contraction `A : B = ∑ i, ∑ j, A i j * B i j` of two real `m × n` matrices. -/
def tensorColon (A B : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, A i j * B i j
theorem tensorColon_def :
    tensorColon (m := m) (n := n) = fun A B ↦ ∑ i : m, ∑ j : n, A i j * B i j := by rfl
@[grind =] theorem tensorColon_apply (A B : Matrix m n ℝ) :
    tensorColon A B = ∑ i : m, ∑ j : n, A i j * B i j := by rfl

/-- Double contraction equals the matrix trace `(Aᵀ * B).trace`. -/
theorem tensorColon_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    tensorColon A B = (Aᵀ * B).trace := by
  simp only [tensorColon_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]; exact Finset.sum_comm
open scoped Matrix.Norms.Frobenius in
/-- Double contraction agrees with the Frobenius inner product `⟪A, B⟫_ℝ` on real matrices. -/
theorem tensorColon_eq_frobenius_inner (A B : Matrix m n ℝ) : tensorColon A B = ⟪A, B⟫_ℝ :=
  (Matrix.frobenius_real_inner_eq_sum_mul A B).symm
/-- Double contraction is symmetric: `A : B = B : A`. -/
theorem tensorColon_comm (A B : Matrix m n ℝ) : tensorColon A B = tensorColon B A :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (A i j) (B i j)
@[simp, grind =] theorem tensorColon_zero_left (B : Matrix m n ℝ) : tensorColon 0 B = 0 := by
  simp [tensorColon_apply]
@[simp, grind =] theorem tensorColon_zero_right (A : Matrix m n ℝ) : tensorColon A 0 = 0 := by
  simp [tensorColon_apply]
@[simp, grind =] theorem tensorColon_add_left (A₁ A₂ B : Matrix m n ℝ) :
    tensorColon (A₁ + A₂) B = tensorColon A₁ B + tensorColon A₂ B := by
  simp only [tensorColon_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem tensorColon_add_right (A B₁ B₂ : Matrix m n ℝ) :
    tensorColon A (B₁ + B₂) = tensorColon A B₁ + tensorColon A B₂ := by
  simp only [tensorColon_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem tensorColon_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    tensorColon (c • A) B = c * tensorColon A B := by
  simp only [tensorColon_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
@[simp, grind =] theorem tensorColon_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    tensorColon A (c • B) = c * tensorColon A B := by
  rw [tensorColon_comm, tensorColon_smul_left, tensorColon_comm]
@[simp, grind =] theorem tensorColon_neg_left (A B : Matrix m n ℝ) :
    tensorColon (-A) B = -tensorColon A B := by
  simp only [tensorColon_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
@[simp, grind =] theorem tensorColon_neg_right (A B : Matrix m n ℝ) :
    tensorColon A (-B) = -tensorColon A B := by
  simp only [tensorColon_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
@[simp, grind =] theorem tensorColon_sub_left (A₁ A₂ B : Matrix m n ℝ) :
    tensorColon (A₁ - A₂) B = tensorColon A₁ B - tensorColon A₂ B := by
  rw [sub_eq_add_neg, tensorColon_add_left, tensorColon_neg_left, ← sub_eq_add_neg]
@[simp, grind =] theorem tensorColon_sub_right (A B₁ B₂ : Matrix m n ℝ) :
    tensorColon A (B₁ - B₂) = tensorColon A B₁ - tensorColon A B₂ := by
  rw [sub_eq_add_neg, tensorColon_add_right, tensorColon_neg_right, ← sub_eq_add_neg]
@[simp, grind =] theorem tensorColon_transpose (A B : Matrix m n ℝ) :
    tensorColon Aᵀ Bᵀ = tensorColon A B := by
  simp only [tensorColon_apply, Matrix.transpose_apply]; exact Finset.sum_comm
@[simp, grind =] theorem tensorColon_single_left [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (c : ℝ) (B : Matrix m n ℝ) :
    tensorColon (Matrix.single i j c) B = c * B i j := by
  simp only [tensorColon_apply, Matrix.single_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj'.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi
@[simp, grind =] theorem tensorColon_single_right [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) (c : ℝ) :
    tensorColon A (Matrix.single i j c) = A i j * c := by
  rw [tensorColon_comm, tensorColon_single_left, mul_comm]
/-- Adjointness of left matrix multiplication: `(F * S) : B = S : (Fᵀ * B)`. -/
theorem tensorColon_mul_left (F : Matrix l m ℝ) (S : Matrix m n ℝ) (B : Matrix l n ℝ) :
    tensorColon (F * S) B = tensorColon S (Fᵀ * B) := by
  rw [tensorColon_eq_trace_transpose_mul, tensorColon_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]
/-- Adjointness of right matrix multiplication: `A : (B * C) = (A * Cᵀ) : B`. -/
theorem tensorColon_mul_right (A : Matrix l n ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    tensorColon A (B * C) = tensorColon (A * Cᵀ) B := by
  simp only [tensorColon_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Contracting a symmetric matrix `S` against `Mᵀ` equals contracting `S` against `M`. -/
theorem tensorColon_symm_transpose_right {S : Matrix n n ℝ} (hS : S.IsSymm) (M : Matrix n n ℝ) :
    tensorColon S Mᵀ = tensorColon S M := by
  rw [← tensorColon_transpose S Mᵀ, hS.eq, Matrix.transpose_transpose]
/-- Contracting a symmetric matrix `S` against `Matrix.infinitesimalStrain M` equals `S : M`. -/
theorem tensorColon_symm_infinitesimalStrain {S : Matrix n n ℝ} (hS : S.IsSymm)
    (M : Matrix n n ℝ) : tensorColon S (Matrix.infinitesimalStrain M) = tensorColon S M := by
  rw [Matrix.infinitesimalStrain_def, tensorColon_smul_right, tensorColon_add_right,
    tensorColon_symm_transpose_right hS]; ring
end TensorColon

section GreenLagrangeLinearization
variable {n : Type*} [Fintype n]
/-- Linearized Green--Lagrange strain variation `δE = (1 / 2) • (Fᵀ * δF + δFᵀ * F)` at `F` in
direction `δF`. -/
def greenLagrangeVar (F δF : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (Fᵀ * δF + δFᵀ * F)
theorem greenLagrangeVar_def (F δF : Matrix n n ℝ) :
    greenLagrangeVar F δF = (1 / 2 : ℝ) • (Fᵀ * δF + δFᵀ * F) := by rfl
@[simp, grind =] theorem greenLagrangeVar_apply (F δF : Matrix n n ℝ) (i j : n) :
    greenLagrangeVar F δF i j =
      (1 / 2 : ℝ) * ((∑ k : n, F k i * δF k j) + ∑ k : n, δF k i * F k j) := by
  simp only [greenLagrangeVar_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
/-- `greenLagrangeVar F δF` is the symmetric part `Matrix.infinitesimalStrain (Fᵀ * δF)`. -/
theorem greenLagrangeVar_eq_infinitesimalStrain (F δF : Matrix n n ℝ) :
    greenLagrangeVar F δF = Matrix.infinitesimalStrain (Fᵀ * δF) := by
  rw [greenLagrangeVar_def, Matrix.infinitesimalStrain_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]
/-- At `F = 1`, `greenLagrangeVar 1 δF` reduces to `Matrix.infinitesimalStrain δF`. -/
theorem greenLagrangeVar_one_left [DecidableEq n] (δF : Matrix n n ℝ) :
    greenLagrangeVar 1 δF = Matrix.infinitesimalStrain δF := by
  rw [greenLagrangeVar_eq_infinitesimalStrain, Matrix.transpose_one, Matrix.one_mul]
/-- The Green--Lagrange strain variation `greenLagrangeVar F δF` is symmetric. -/
theorem isSymm_greenLagrangeVar (F δF : Matrix n n ℝ) : (greenLagrangeVar F δF).IsSymm := by
  rw [greenLagrangeVar_eq_infinitesimalStrain]; exact Matrix.isSymm_infinitesimalStrain (Fᵀ * δF)
@[simp, grind =] theorem greenLagrangeVar_zero_right (F : Matrix n n ℝ) :
    greenLagrangeVar F 0 = 0 := by simp [greenLagrangeVar_def]
@[simp, grind =] theorem greenLagrangeVar_zero_left (δF : Matrix n n ℝ) :
    greenLagrangeVar 0 δF = 0 := by simp [greenLagrangeVar_def]
theorem greenLagrangeVar_add_right (F δF₁ δF₂ : Matrix n n ℝ) :
    greenLagrangeVar F (δF₁ + δF₂) = greenLagrangeVar F δF₁ + greenLagrangeVar F δF₂ := by
  ext i j; simp only [greenLagrangeVar_apply, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]; ring
theorem greenLagrangeVar_smul_right (F : Matrix n n ℝ) (c : ℝ) (δF : Matrix n n ℝ) :
    greenLagrangeVar F (c • δF) = c • greenLagrangeVar F δF := by
  ext i j; simp only [greenLagrangeVar_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum, mul_assoc]; ring
@[simp, grind =] theorem greenLagrangeVar_neg_right (F δF : Matrix n n ℝ) :
    greenLagrangeVar F (-δF) = -greenLagrangeVar F δF := by
  simpa using greenLagrangeVar_smul_right F (-1 : ℝ) δF
theorem greenLagrangeVar_sub_right (F δF₁ δF₂ : Matrix n n ℝ) :
    greenLagrangeVar F (δF₁ - δF₂) = greenLagrangeVar F δF₁ - greenLagrangeVar F δF₂ := by
  rw [sub_eq_add_neg, greenLagrangeVar_add_right, greenLagrangeVar_neg_right, ← sub_eq_add_neg]
/-- Exact quadratic Taylor remainder of `Matrix.greenStVenant` around `F`:
`E(F + δF) - E(F) - δE(F)[δF] = (1 / 2) • (δFᵀ * δF)`. -/
theorem greenStVenant_add_sub_greenLagrangeVar [DecidableEq n] (F δF : Matrix n n ℝ) :
    Matrix.greenStVenant (F + δF) - Matrix.greenStVenant F - greenLagrangeVar F δF =
      (1 / 2 : ℝ) • (δFᵀ * δF) := by
  rw [Matrix.greenStVenant_def, Matrix.greenStVenant_def, greenLagrangeVar_def, ← smul_sub,
    ← smul_sub, Matrix.transpose_add, add_mul, mul_add, mul_add]; congr 1; abel
/-- Contracting a symmetric stress `S` against `Fᵀ * δF` equals `S : greenLagrangeVar F δF`. -/
theorem tensorColon_symm_greenLagrangeVar {S : Matrix n n ℝ} (hS : S.IsSymm)
    (F δF : Matrix n n ℝ) : tensorColon S (Fᵀ * δF) = tensorColon S (greenLagrangeVar F δF) := by
  rw [greenLagrangeVar_eq_infinitesimalStrain, tensorColon_symm_infinitesimalStrain hS]
/-- Stress-power conjugacy chain: whenever `P = F * S` with `S` symmetric,
`P : δF = S : (Fᵀ * δF)` and `S : (Fᵀ * δF) = S : greenLagrangeVar F δF`. -/
theorem stress_power_conjugacy_chain {P F S δF : Matrix n n ℝ} (hP : P = F * S) (hS : S.IsSymm) :
    tensorColon P δF = tensorColon S (Fᵀ * δF) ∧
      tensorColon S (Fᵀ * δF) = tensorColon S (greenLagrangeVar F δF) :=
  ⟨hP ▸ tensorColon_mul_left F S δF, tensorColon_symm_greenLagrangeVar hS F δF⟩
/-- Direct equality `(F * S) : δF = S : greenLagrangeVar F δF` for symmetric `S`. -/
theorem tensorColon_mul_symm_eq_greenLagrangeVar {S : Matrix n n ℝ} (hS : S.IsSymm)
    (F δF : Matrix n n ℝ) : tensorColon (F * S) δF = tensorColon S (greenLagrangeVar F δF) :=
  (tensorColon_mul_left F S δF).trans (tensorColon_symm_greenLagrangeVar hS F δF)
end GreenLagrangeLinearization

section FrechetGreenStVenantAndHyperelasticity
variable {d : ℕ}
/-- Continuous linear map `δF ↦ greenLagrangeVar F δF` on `Matrix (Fin d) (Fin d) ℝ`. -/
def greenLagrangeVarCLM (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := greenLagrangeVar F, map_add' := greenLagrangeVar_add_right F,
      map_smul' := fun c δF ↦ by simpa using greenLagrangeVar_smul_right F c δF }
theorem greenLagrangeVarCLM_def (F : Matrix (Fin d) (Fin d) ℝ) :
    greenLagrangeVarCLM F = LinearMap.toContinuousLinearMap
      { toFun := greenLagrangeVar F, map_add' := greenLagrangeVar_add_right F,
        map_smul' := fun c δF ↦ by simpa using greenLagrangeVar_smul_right F c δF } := by rfl
@[simp, grind =] theorem greenLagrangeVarCLM_apply (F δF : Matrix (Fin d) (Fin d) ℝ) :
    greenLagrangeVarCLM F δF = greenLagrangeVar F δF := by rfl
private def projEntry (k i : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toFun M := M k i; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (continuous_apply k)
/-- The Green--St. Venant strain map `Matrix.greenStVenant` on `Matrix (Fin d) (Fin d) ℝ` has
Fréchet derivative `greenLagrangeVarCLM F` at every `F`. -/
theorem hasFDerivAt_greenStVenant (F : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (Matrix.greenStVenant : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      (greenLagrangeVarCLM F) F := by
  have hentry : ∀ i j : Fin d,
      HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.greenStVenant M i j)
        ((projEntry i j).comp (greenLagrangeVarCLM F)) F := fun i j ↦ by
    have hsum : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∑ k : Fin d, M k i * M k j)
        (∑ k : Fin d, (F k i • projEntry k j + F k j • projEntry k i)) F :=
      HasFDerivAt.fun_sum fun k _ ↦
        (((projEntry k i).hasFDerivAt (x := F)).mul
          ((projEntry k j).hasFDerivAt (x := F))).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hscaled := (hsum.sub_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)).const_mul (1 / 2 : ℝ)
    have hfun : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.greenStVenant M i j) =
        fun M ↦ (1 / 2 : ℝ) *
          ((∑ k : Fin d, M k i * M k j) - (1 : Matrix (Fin d) (Fin d) ℝ) i j) :=
      funext fun M ↦ Matrix.greenStVenant_apply M i j
    have hclm : (1 / 2 : ℝ) • ∑ k : Fin d, (F k i • projEntry k j + F k j • projEntry k i) =
        (projEntry i j).comp (greenLagrangeVarCLM F) := by
      ext δF
      simp only [smul_apply, sum_apply, add_apply, projEntry, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, smul_eq_mul, Finset.sum_add_distrib]
      change (1 / 2 : ℝ) * ((∑ k : Fin d, F k i * δF k j) + ∑ k : Fin d, F k j * δF k i) =
        (1 / 2 : ℝ) * ((∑ k : Fin d, F k i * δF k j) + ∑ k : Fin d, δF k i * F k j)
      simp_rw [mul_comm (F _ j) (δF _ i)]
    rw [← hclm]; exact hfun ▸ hscaled
  exact hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hentry i j
/-- Explicit Fréchet derivative `fderiv ℝ Matrix.greenStVenant F δF = greenLagrangeVar F δF`. -/
theorem fderiv_greenStVenant (F δF : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (Matrix.greenStVenant : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) F δF =
      greenLagrangeVar F δF := by
  rw [(hasFDerivAt_greenStVenant F).fderiv, greenLagrangeVarCLM_apply]
private theorem matrix_eq_sum_single (ΔF : Matrix (Fin d) (Fin d) ℝ) :
    ΔF = ∑ i : Fin d, ∑ j : Fin d, ΔF i j • Matrix.single i j (1 : ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Hyperelastic first Piola--Kirchhoff stress tensor `P = ∂ψ / ∂F` with entries
`(hyperelasticPK1 ψ F) i j = fderiv ℝ ψ F (Matrix.single i j 1)`. -/
def hyperelasticPK1 (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ fderiv ℝ ψ F (Matrix.single i j 1)
theorem hyperelasticPK1_def (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    hyperelasticPK1 ψ F = Matrix.of fun i j ↦ fderiv ℝ ψ F (Matrix.single i j 1) := by rfl
@[simp, grind =] theorem hyperelasticPK1_apply (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    hyperelasticPK1 ψ F i j = fderiv ℝ ψ F (Matrix.single i j 1) := by rfl
/-- Work-conjugate Fréchet derivative representation: if `HasFDerivAt ψ L F`, then
`L ΔF = tensorColon (hyperelasticPK1 ψ F) ΔF` for every `ΔF`. -/
theorem apply_eq_tensorColon_hyperelasticPK1
    {ψ : Matrix (Fin d) (Fin d) ℝ → ℝ} {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hψ : HasFDerivAt ψ L F) (ΔF : Matrix (Fin d) (Fin d) ℝ) :
    L ΔF = tensorColon (hyperelasticPK1 ψ F) ΔF := by
  conv_lhs => rw [matrix_eq_sum_single ΔF]
  simp only [map_sum, map_smul, smul_eq_mul, ← hψ.fderiv, tensorColon_apply,
    hyperelasticPK1_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Hyperelastic first elasticity (two-point tangent) tensor `𝔸 = ∂²ψ / ∂F ∂F` with entries
`(hyperelasticFirstTangent ψ F) i j k l =
fderiv ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F (Matrix.single k l 1)`. -/
def hyperelasticFirstTangent (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) : Elasticity.FourthOrderTensor (Fin d) :=
  fun i j k l ↦ fderiv ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F (Matrix.single k l 1)
theorem hyperelasticFirstTangent_def (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    hyperelasticFirstTangent ψ F =
      fun i j k l ↦ fderiv ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F (Matrix.single k l 1) := by rfl
@[simp, grind =] theorem hyperelasticFirstTangent_apply (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (i j k l : Fin d) :
    hyperelasticFirstTangent ψ F i j k l =
      fderiv ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F (Matrix.single k l 1) := by rfl
/-- Linearization of `hyperelasticPK1 ψ` at `F`: when every entry of `hyperelasticPK1 ψ` is
differentiable at `F`, `fderiv ℝ (hyperelasticPK1 ψ) F ΔF` equals the fourth-order contraction
`Elasticity.applyMatrix (hyperelasticFirstTangent ψ F) ΔF`. -/
theorem fderiv_hyperelasticPK1_eq_applyMatrix_hyperelasticFirstTangent
    {ψ : Matrix (Fin d) (Fin d) ℝ → ℝ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hPK1 : ∀ i j, DifferentiableAt ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F)
    (ΔF : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (hyperelasticPK1 ψ) F ΔF =
      Elasticity.applyMatrix (hyperelasticFirstTangent ψ F) ΔF := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Elasticity.applyMatrix (hyperelasticFirstTangent ψ F)
        map_add' := Elasticity.applyMatrix_add_right _
        map_smul' := fun c M ↦ by simpa using Elasticity.applyMatrix_smul_right _ c M }
  have hentry : ∀ i j : Fin d,
      HasFDerivAt (fun G : Matrix (Fin d) (Fin d) ℝ ↦ hyperelasticPK1 ψ G i j)
        ((projEntry i j).comp L) F := fun i j ↦ by
    refine (hPK1 i j).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun M ↦ ?_)
    change fderiv ℝ (fun G ↦ hyperelasticPK1 ψ G i j) F M =
      Elasticity.applyMatrix (hyperelasticFirstTangent ψ F) M i j
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul, smul_eq_mul, Elasticity.applyMatrix_apply,
      hyperelasticFirstTangent_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hfd : HasFDerivAt (hyperelasticPK1 ψ) L F :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hentry i j
  rw [hfd.fderiv]; rfl
/-- Major symmetry `𝔸_{klij} = 𝔸_{ijkl}` of the hyperelastic first tangent tensor for every
`C²` strain-energy density `ψ`. -/
theorem hasMajorSymm_hyperelasticFirstTangent {ψ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (F : Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.HasMajorSymm (hyperelasticFirstTangent ψ F) := by
  rw [Elasticity.hasMajorSymm_iff]
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ ψ) F :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero F
  have hsymm : IsSymmSndFDerivAt ℝ ψ F := hψ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hentry : ∀ a b c e : Fin d,
      hyperelasticFirstTangent ψ F a b c e =
        fderiv ℝ (fderiv ℝ ψ) F (Matrix.single c e 1) (Matrix.single a b 1) := fun a b c e ↦ by
    have hcomp :=
      hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const (Matrix.single a b (1 : ℝ)) F)
    have hf : hyperelasticFirstTangent ψ F a b c e =
        (fderiv ℝ ψ F) 0 +
          ((fderiv ℝ (fderiv ℝ ψ) F) (Matrix.single c e 1)) (Matrix.single a b 1) :=
      congrArg (fun L ↦ L (Matrix.single c e 1)) hcomp.fderiv
    rw [map_zero, zero_add] at hf; exact hf
  intro i j k l
  rw [hentry k l i j, hentry i j k l]
  exact hsymm.eq (Matrix.single i j 1) (Matrix.single k l 1)

/-- Hyperelastic second Piola--Kirchhoff stress tensor `S = F⁻¹ * ∂ψ / ∂F`. -/
def hyperelasticPK2 (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := F⁻¹ * hyperelasticPK1 ψ F
theorem hyperelasticPK2_def (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    hyperelasticPK2 ψ F = F⁻¹ * hyperelasticPK1 ψ F := by rfl
@[simp, grind =] theorem hyperelasticPK2_apply (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    hyperelasticPK2 ψ F i j = (F⁻¹ * hyperelasticPK1 ψ F) i j := by rfl
/-- For an invertible deformation gradient `IsUnit F`, `F * hyperelasticPK2 ψ F =
hyperelasticPK1 ψ F`. -/
theorem mul_hyperelasticPK2_of_isUnit {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F)
    (ψ : Matrix (Fin d) (Fin d) ℝ → ℝ) : F * hyperelasticPK2 ψ F = hyperelasticPK1 ψ F := by
  rw [hyperelasticPK2_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF), Matrix.one_mul]
/-- Material frame-indifferent hyperelasticity `ψ(F) = W(E(F))`: if `W` has derivative `LW` at
`E(F)` represented by symmetric `S` (`∀ ΔE, LW ΔE = S : ΔE`), then
`hyperelasticPK1 (W ∘ Matrix.greenStVenant) F = F * S`. -/
theorem hyperelasticPK1_comp_greenStVenant
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} {LW : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ}
    {F S : Matrix (Fin d) (Fin d) ℝ}
    (hW : HasFDerivAt W LW (Matrix.greenStVenant F)) (hS : S.IsSymm)
    (hLW : ∀ ΔE, LW ΔE = tensorColon S ΔE) :
    hyperelasticPK1 (fun G ↦ W (Matrix.greenStVenant G)) F = F * S := by
  have hcomp : HasFDerivAt (fun G ↦ W (Matrix.greenStVenant G))
      (LW.comp (greenLagrangeVarCLM F)) F := hW.comp F (hasFDerivAt_greenStVenant F)
  ext i j
  have h1 := apply_eq_tensorColon_hyperelasticPK1 hcomp (Matrix.single i j 1)
  rw [tensorColon_single_right, mul_one] at h1
  rw [← h1, ContinuousLinearMap.comp_apply, greenLagrangeVarCLM_apply, hLW,
    ← tensorColon_mul_symm_eq_greenLagrangeVar hS, tensorColon_single_right, mul_one]
/-- Under `IsUnit F`, a strain-energy function `ψ(F) = W(E(F))` whose strain derivative at `E(F)`
is represented by symmetric `S` satisfies `hyperelasticPK2 (W ∘ Matrix.greenStVenant) F = S`. -/
theorem hyperelasticPK2_comp_greenStVenant
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} {LW : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ}
    {F S : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F)
    (hW : HasFDerivAt W LW (Matrix.greenStVenant F)) (hS : S.IsSymm)
    (hLW : ∀ ΔE, LW ΔE = tensorColon S ΔE) :
    hyperelasticPK2 (fun G ↦ W (Matrix.greenStVenant G)) F = S := by
  rw [hyperelasticPK2_def, hyperelasticPK1_comp_greenStVenant hW hS hLW, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).mp hF), Matrix.one_mul]
end FrechetGreenStVenantAndHyperelasticity

/-! ### Part 2: Material Divergence, Repaired Product Identity & Erratum 1 Counterexample -/

section MaterialDivergence
variable {d : ℕ}
/-- Entrywise characterization `(Matrix.deformationMatrix v X) i j =
fderiv ℝ v X (EuclideanSpace.single j 1) i` on `EuclideanSpace ℝ (Fin d)`. -/
theorem deformationMatrix_apply_fin
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Matrix.deformationMatrix v X i j = fderiv ℝ v X (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i)
    (Matrix.deformationMatrix_mulVec v X (EuclideanSpace.single j 1))
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.single_apply] using h
/-- Material scalar divergence `Div[v](X) = ∑ j, ∂_{X_j} v_j(X)` on `EuclideanSpace ℝ (Fin d)`. -/
def materialScalarDiv (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, fderiv ℝ v X (EuclideanSpace.single j 1) j
theorem materialScalarDiv_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) :
    materialScalarDiv v X = ∑ j : Fin d, fderiv ℝ v X (EuclideanSpace.single j 1) j := by rfl
@[grind =] theorem materialScalarDiv_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    materialScalarDiv v X = ∑ j : Fin d, fderiv ℝ v X (EuclideanSpace.single j 1) j := by rfl
/-- `materialScalarDiv v X` equals the matrix trace `(Matrix.deformationMatrix v X).trace`. -/
theorem materialScalarDiv_eq_trace_deformationMatrix
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    materialScalarDiv v X = (Matrix.deformationMatrix v X).trace := by
  simp only [materialScalarDiv_apply, Matrix.trace, Matrix.diag_apply,
    deformationMatrix_apply_fin]

/-- `materialScalarDiv v X` equals `LinearMap.trace ℝ _ (fderiv ℝ v X)`. -/
theorem materialScalarDiv_eq_trace_fderiv
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    materialScalarDiv v X =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ v X : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, materialScalarDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply (Fin d) ℝ j, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]

theorem materialScalarDiv_const (c X : EuclideanSpace ℝ (Fin d)) :
    materialScalarDiv (fun _ ↦ c) X = 0 := by simp [materialScalarDiv_apply]
/-- Material tensor divergence `(Div[P])_i(X) = ∑ j, ∂_{X_j} P_{ij}(X)`. -/
def materialDiv (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    ∑ j : Fin d, fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1)
theorem materialDiv_def (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) :
    materialDiv P X = WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem materialDiv_apply
    (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    materialDiv P X i =
      ∑ j : Fin d, fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1) := by rfl
theorem materialDiv_const (P₀ : Matrix (Fin d) (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    materialDiv (fun _ ↦ P₀) X = 0 := by ext i; simp [materialDiv_apply]
/-- Strong static linear momentum balance `Div[P](X) + ρ(X) • b(X) = 0` on `Ω`. -/
def IsInStaticEquilibrium (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ X ∈ Ω, materialDiv P X + ρ X • b X = 0
theorem isInStaticEquilibrium_def (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsInStaticEquilibrium P ρ b Ω = ∀ X ∈ Ω, materialDiv P X + ρ X • b X = 0 := by rfl
@[simp, grind =] theorem isInStaticEquilibrium_iff
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsInStaticEquilibrium P ρ b Ω ↔ ∀ X ∈ Ω, materialDiv P X + ρ X • b X = 0 := by rfl
theorem IsInStaticEquilibrium.mono {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsInStaticEquilibrium P ρ b Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsInStaticEquilibrium P ρ b Ω₁ :=
  fun X hX ↦ h X (hsub hX)
/-- Uniform stress with zero body force satisfies static equilibrium on every domain `Ω`. -/
theorem isInStaticEquilibrium_const_zero (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsInStaticEquilibrium (fun _ ↦ P₀) ρ 0 Ω := by intro X _; simp [materialDiv_const]

/-- Pointwise divergence product rule: if `P` is entrywise differentiable at `X` and `δu` is
differentiable at `X`, then
`Div[Pᵀ δu](X) - P(X) : Grad[δu](X) = ⟪Div[P](X), δu(X)⟫_ℝ`. -/
theorem div_transpose_mulVec_sub_tensorColon_grad
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hP : ∀ i j, DifferentiableAt ℝ (fun Y ↦ P Y i j) X) (hδu : DifferentiableAt ℝ δu X) :
    materialScalarDiv (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X -
        tensorColon (P X) (Matrix.deformationMatrix δu X) =
      ⟪materialDiv P X, δu X⟫_ℝ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)
  have hq_coord : ∀ j : Fin d, (fun Y ↦ e (q Y) j) = fun Y ↦ ∑ i : Fin d, P Y i j * δu Y i :=
    fun j ↦ funext fun Y ↦ by
      simp [e, q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let Lcoord : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦
    ∑ i : Fin d,
      (P X i j • ((ContinuousLinearMap.proj i).comp
          (e.toContinuousLinearMap.comp (fderiv ℝ δu X))) +
        δu X i • fderiv ℝ (fun Y ↦ P Y i j) X)
  have hfd_coord : ∀ j : Fin d, HasFDerivAt (fun Y ↦ e (q Y) j) (Lcoord j) X := fun j ↦ by
    rw [hq_coord j]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hP i j).hasFDerivAt.mul
      (((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).hasFDerivAt.comp X
        hδu.hasFDerivAt)
  have hfd_q : HasFDerivAt q (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lcoord))
      X := by
    simpa [Function.comp_def] using e.symm.hasFDerivAt.comp X (hasFDerivAt_pi.mpr hfd_coord)
  have hdiv : materialScalarDiv q X =
      (∑ i : Fin d, ∑ j : Fin d, P X i j * Matrix.deformationMatrix δu X i j) +
        ∑ i : Fin d, materialDiv P X i * δu X i := by
    rw [materialScalarDiv_apply, hfd_q.fderiv]
    have hev : ∀ j : Fin d,
        (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lcoord))
            (EuclideanSpace.single j 1) j =
          (∑ i : Fin d, P X i j * fderiv ℝ δu X (EuclideanSpace.single j 1) i) +
            ∑ i : Fin d, δu X i * fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1) := by
      intro j; change (Lcoord j) (EuclideanSpace.single j 1) = _
      simp [Lcoord, e, Finset.sum_add_distrib]
    simp_rw [hev, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [deformationMatrix_apply_fin]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [materialDiv_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hinner : ⟪materialDiv P X, δu X⟫_ℝ = ∑ i : Fin d, materialDiv P X i * δu X i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change materialScalarDiv q X - tensorColon (P X) (Matrix.deformationMatrix δu X) = _
  rw [hdiv, tensorColon_apply, hinner]; ring

/-- Counterexample refuting the unamended expression `Div[Pᵀ δu] - P : Grad[Pᵀ δu]` in dimension
`3` on the reference unit cube `ℬ₀ = FiniteElement.openBox 0 1`: for `φ(X) = 2 • X` (`det F = 8`),
uniform equilibrium stress `P(X) = 2 • 1` (`Div[P] = 0`), zero body force, and smooth
`δu(X) = single 0 (X 0)` vanishing on `{X | X 0 = 0}`, the unamended expression equals `-2` at
every `X ∈ ℬ₀` whereas `⟪Div[P](X), δu(X)⟫_ℝ = 0`. -/
theorem erratum1_paper_div_grad_identity_false :
    let ℬ₀ := (FiniteElement.openBox (0 : Fin 3 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 3)))
    let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun X ↦ (2 : ℝ) • X
    let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun X ↦ EuclideanSpace.single 0 (X 0)
    ℬ₀.Nonempty ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) δu ∧
      (∀ X ∈ ℬ₀,
        (Matrix.deformationMatrix φ X).det = 8 ∧ 0 < (Matrix.deformationMatrix φ X).det) ∧
      IsInStaticEquilibrium P (fun _ ↦ 1) 0 ℬ₀ ∧
      (∀ X : EuclideanSpace ℝ (Fin 3), X 0 = 0 → δu X = 0) ∧
      ∀ X ∈ ℬ₀,
        materialScalarDiv (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X -
            tensorColon (P X)
              (Matrix.deformationMatrix (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X) = -2 ∧
          ⟪materialDiv P X, δu X⟫_ℝ = 0 ∧
          materialScalarDiv (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X -
              tensorColon (P X)
                (Matrix.deformationMatrix (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X) ≠
            ⟪materialDiv P X, δu X⟫_ℝ := by
  dsimp only
  set ℬ₀ := (FiniteElement.openBox (0 : Fin 3 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 3)))
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun X ↦ (2 : ℝ) • X
  let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun X ↦ EuclideanSpace.single 0 (X 0)
  have hδu_clm : δu = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by ext X i; simp [δu, PiLp.single_apply]
  have hφ_mat : ∀ X : EuclideanSpace ℝ (Fin 3),
      Matrix.deformationMatrix φ X = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun X ↦ by
    have hfun : φ = fun Y ↦ ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin Y + 0 := by
      ext Y i; simp [φ]
    rw [hfun]; exact Matrix.deformationMatrix_affine _ 0 X
  have hq_eq : (fun Y : EuclideanSpace ℝ (Fin 3) ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) =
      fun Y ↦ ((2 : ℝ) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)).toEuclideanLin Y + 0 := by
    ext Y i; fin_cases i <;>
      simp [P, δu, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.single_apply]
  have hδu_smooth : ContDiff ℝ (⊤ : ℕ∞) δu := by
    rw [hδu_clm]; exact ContinuousLinearMap.contDiff _
  refine ⟨FiniteElement.nonempty_openBox fun _ ↦ zero_lt_one,
    (contDiff_const (c := (2 : ℝ))).smul contDiff_id, hδu_smooth,
    fun X _ ↦ by rw [hφ_mat X, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num,
    isInStaticEquilibrium_const_zero _ _ ℬ₀, fun X hX0 ↦ by simp [hX0], fun X _ ↦ ?_⟩
  have hgrad_q : Matrix.deformationMatrix (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X =
      (2 : ℝ) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ) := by
    rw [hq_eq]; exact Matrix.deformationMatrix_affine _ 0 X
  have hdiv_val : materialScalarDiv (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X = 2 := by
    rw [materialScalarDiv_eq_trace_deformationMatrix, hgrad_q]; simp [Matrix.trace]
  have hcolon_val : tensorColon (P X)
      (Matrix.deformationMatrix (fun Y ↦ (P Y)ᵀ.toEuclideanLin (δu Y)) X) = 4 := by
    rw [hgrad_q, tensorColon_smul_right, tensorColon_single_right]; simp [P]; norm_num
  have hdivP : ⟪materialDiv P X, δu X⟫_ℝ = 0 := by simp [P, materialDiv_const]
  exact ⟨by linarith, hdivP, by rw [hdiv_val, hcolon_val, hdivP]; norm_num⟩
end MaterialDivergence

/-! ### Part 3: Admissible Sobolev Space `𝒱` & Polyhedral Strong-to-Weak Equivalence -/

section PolyhedralVariationalForm
section AdmissibleSubspace
variable {d : ℕ} [NeZero d] {ι : Type*} [Finite ι]
/-- Continuous linear map extracting the `i`-th facet trace of the `a`-th displacement component
of `δu ∈ SobolevH1Vec (openPolyhedronOpens ν c)`. -/
def polyhedronComponentFacetTraceL {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (i : ι) (a : Fin d) :
    TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c) →L[ℝ]
      Lp ℝ 2
        ((MeasureTheory.Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) :
              Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c i)) :=
  (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num) hbdd i).comp
    (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.W1p volume (TauCeti.openPolyhedronOpens ν c) 2) a)
theorem polyhedronComponentFacetTraceL_def {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (i : ι) (a : Fin d) :
    polyhedronComponentFacetTraceL hbdd i a =
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num) hbdd i).comp
        (PiLp.proj 2
          (fun _ : Fin d ↦ TauCeti.W1p volume (TauCeti.openPolyhedronOpens ν c) 2) a) := by rfl
@[grind =] theorem polyhedronComponentFacetTraceL_apply
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (i : ι) (a : Fin d)
    (δu : TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c)) :
    polyhedronComponentFacetTraceL hbdd i a δu =
      TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num) hbdd i (δu a) := by rfl
/-- Admissible Sobolev virtual displacement space
`𝒱 = {δu ∈ H¹(ℬ₀)ᵈ | ∀ i ∈ dirichletFacets, ∀ a, T_i(δu_a) = 0}` on a bounded open convex
polyhedron `ℬ₀ = TauCeti.openPolyhedron ν c`. -/
def admissibleVirtualSpace {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c)) :=
  ⨅ i ∈ dirichletFacets, ⨅ a : Fin d,
    LinearMap.ker (polyhedronComponentFacetTraceL hbdd i a).toLinearMap
theorem admissibleVirtualSpace_def {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι) :
    admissibleVirtualSpace hbdd dirichletFacets =
      ⨅ i ∈ dirichletFacets, ⨅ a : Fin d,
        LinearMap.ker (polyhedronComponentFacetTraceL hbdd i a).toLinearMap := by rfl
@[simp, grind =] theorem mem_admissibleVirtualSpace_iff
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    (δu : TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c)) :
    δu ∈ admissibleVirtualSpace hbdd dirichletFacets ↔
      ∀ i ∈ dirichletFacets, ∀ a : Fin d,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num) hbdd i (δu a) = 0 := by
  simp only [admissibleVirtualSpace_def, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]; rfl
/-- `admissibleVirtualSpace` is antitone in the Dirichlet facet set `dirichletFacets`. -/
theorem admissibleVirtualSpace_anti {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) {D₁ D₂ : Set ι} (hD : D₁ ⊆ D₂) :
    admissibleVirtualSpace hbdd D₂ ≤ admissibleVirtualSpace hbdd D₁ := fun δu hδu ↦ by
  rw [mem_admissibleVirtualSpace_iff] at hδu ⊢; exact fun i hi a ↦ hδu i (hD hi) a
@[simp, grind =] theorem admissibleVirtualSpace_empty
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) :
    admissibleVirtualSpace hbdd (∅ : Set ι) = ⊤ := by ext δu; simp
/-- `admissibleVirtualSpace hbdd dirichletFacets` is a closed Hilbert subspace of
`SobolevH1Vec (openPolyhedronOpens ν c)`. -/
theorem isClosed_admissibleVirtualSpace {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι) :
    IsClosed (admissibleVirtualSpace hbdd dirichletFacets :
      Set (TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c))) := by
  have heq : (admissibleVirtualSpace hbdd dirichletFacets :
      Set (TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c))) =
      ⋂ (i : ι) (_ : i ∈ dirichletFacets) (a : Fin d),
        (polyhedronComponentFacetTraceL hbdd i a) ⁻¹' {0} := by
    ext δu; simp [mem_admissibleVirtualSpace_iff, polyhedronComponentFacetTraceL_apply]
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_iInter fun a ↦
    isClosed_singleton.preimage (polyhedronComponentFacetTraceL hbdd i a).continuous
/-- When `dirichletFacets = univ`, `admissibleVirtualSpace` coincides with the image of `H¹₀(ℬ₀)ᵈ`
under `TauCeti.PDE.sobolevH10VecInclL`. -/
theorem admissibleVirtualSpace_univ_eq_range_sobolevH10VecInclL
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) :
    admissibleVirtualSpace hbdd (Set.univ : Set ι) =
      LinearMap.range
        (TauCeti.PDE.sobolevH10VecInclL
          (Ω := TauCeti.openPolyhedronOpens ν c)).toLinearMap := by
  ext δu; rw [mem_admissibleVirtualSpace_iff, LinearMap.mem_range]
  constructor
  · intro hall
    let w : TauCeti.PDE.SobolevH10Vec (TauCeti.openPolyhedronOpens ν c) :=
      WithLp.toLp 2 fun a : Fin d ↦
        ⟨δu a,
          (TauCeti.W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
            (p := 2) (by norm_num) hbdd (δu a)).mpr fun i ↦ hall i (mem_univ i) a⟩
    refine ⟨w, ?_⟩
    rw [ContinuousLinearMap.coe_coe]
    exact PiLp.ext fun a ↦ TauCeti.PDE.sobolevH10VecInclL_apply w a
  · rintro ⟨w, hw⟩ i _ a
    have hwa : (TauCeti.PDE.sobolevH10VecInclL w) a = δu a :=
      congrArg (fun v ↦ v a) (hw : TauCeti.PDE.sobolevH10VecInclL w = δu)
    rw [← hwa, TauCeti.PDE.sobolevH10VecInclL_apply]
    exact (TauCeti.W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
      (p := 2) (by norm_num) hbdd
      (w a : TauCeti.W1p volume (TauCeti.openPolyhedronOpens ν c) 2)).mp (w a).2 i
/-- Canonical Sobolev vector representative in `H¹(ℬ₀)ᵈ` of a globally smooth vector field `δu` on
a bounded open convex polyhedron. -/
def sobolevH1VecOfContDiff {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hδu : ContDiff ℝ (⊤ : ℕ∞) δu) :
    TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c) :=
  let hex := hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  WithLp.toLp 2 fun a : Fin d ↦
    TauCeti.W1p.restrictL (le_top : TauCeti.openPolyhedronOpens ν c ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2
        ⟨fun x ↦ hex.choose x * δu x a,
          hex.choose_spec.1.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hδu),
          hex.choose_spec.2.2.2.1.mul_right, subset_univ _⟩)
omit [NeZero d] in
/-- Almost everywhere on `openPolyhedron ν c`, each component of `sobolevH1VecOfContDiff` agrees
with `δu`. -/
theorem value_sobolevH1VecOfContDiff_ae {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hδu : ContDiff ℝ (⊤ : ℕ∞) δu) (a : Fin d) :
    TauCeti.W1p.value (sobolevH1VecOfContDiff hbdd δu hδu a) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)] fun x ↦ δu x a := by
  let hex := hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  let φa : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨fun x ↦ hex.choose x * δu x a,
      hex.choose_spec.1.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hδu),
      hex.choose_spec.2.2.2.1.mul_right, subset_univ _⟩
  filter_upwards [TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : TauCeti.openPolyhedronOpens ν c ≤ ⊤) φa,
    ae_restrict_mem (TauCeti.isOpen_openPolyhedron ν c).measurableSet] with x hx hx_mem
  have h1 : hex.choose x = 1 := (hex.choose_spec.2.2.1 x (subset_closure hx_mem)).self_of_nhds
  simpa [sobolevH1VecOfContDiff, φa, h1] using hx
/-- Every smooth vector field `δu` vanishing pointwise on the Dirichlet facets defines an element
of `admissibleVirtualSpace hbdd dirichletFacets`. -/
theorem mem_admissibleVirtualSpace_sobolevH1VecOfContDiff
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) {dirichletFacets : Set ι}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hδu : ContDiff ℝ (⊤ : ℕ∞) δu)
    (hbc : ∀ i ∈ dirichletFacets, ∀ x ∈ TauCeti.polyhedronFacet ν c i, δu x = 0) :
    sobolevH1VecOfContDiff hbdd δu hδu ∈ admissibleVirtualSpace hbdd dirichletFacets := by
  rw [mem_admissibleVirtualSpace_iff]; intro i hi a
  have hcont : ContinuousOn (fun x ↦ δu x a) (closure (TauCeti.openPolyhedron ν c)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hδu.continuous).continuousOn
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by norm_num)
    hbdd i hcont (value_sobolevH1VecOfContDiff_ae hbdd δu hδu a)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [htr, ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet ν c i)]
    with x hx hx_mem
  rw [hx, hbc i hi x hx_mem]; rfl
end AdmissibleSubspace

section StrongToWeakPolyhedron
/-- Strong-to-weak variational equivalence on a bounded open convex polyhedron
`ℬ₀ = TauCeti.openPolyhedron ν c` with unit, pairwise distinct outer normals `ν` and boundary
partitioned into Dirichlet facets `dirichletFacets` and Neumann facets `dirichletFacetsᶜ`:
under `IsInStaticEquilibrium P ρ b ℬ₀`, `δu = 0` on Dirichlet facets, and
`(P X).toEuclideanLin (ν i) = t X` on Neumann facets, both the PK1 weak form and (whenever
`P X = F X * S X` with symmetric `S X`) the Lagrangian PK2 / Green--Lagrange weak form vanish. -/
theorem weak_form_of_static_equilibrium_polyhedron
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Finset ι)
    {P F S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {b t δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ∀ a k, ContDiff ℝ 1 (fun X ↦ P X a k)) (hδu : ContDiff ℝ 1 δu)
    (heq : IsInStaticEquilibrium P ρ b (TauCeti.openPolyhedron ν c))
    (hD : ∀ i ∈ dirichletFacets, ∀ X ∈ TauCeti.polyhedronFacet ν c i, δu X = 0)
    (hN : ∀ i ∈ dirichletFacetsᶜ, ∀ X ∈ TauCeti.polyhedronFacet ν c i,
      (P X).toEuclideanLin (ν i) = t X) :
    ((∫ X in TauCeti.openPolyhedron ν c,
          tensorColon (P X) (Matrix.deformationMatrix δu X)) -
        (∑ i ∈ dirichletFacetsᶜ,
          ∫ X in TauCeti.polyhedronFacet ν c i,
            ⟪t X, δu X⟫_ℝ ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) -
        (∫ X in TauCeti.openPolyhedron ν c, ρ X * ⟪b X, δu X⟫_ℝ) = 0) ∧
      ((∀ X ∈ TauCeti.openPolyhedron ν c, P X = F X * S X ∧ (S X).IsSymm) →
        (∫ X in TauCeti.openPolyhedron ν c,
            tensorColon (S X) (greenLagrangeVar (F X) (Matrix.deformationMatrix δu X))) =
          (∫ X in TauCeti.openPolyhedron ν c,
            tensorColon (P X) (Matrix.deformationMatrix δu X)) ∧
        (∫ X in TauCeti.openPolyhedron ν c,
            tensorColon (S X) (greenLagrangeVar (F X) (Matrix.deformationMatrix δu X))) -
          (∑ i ∈ dirichletFacetsᶜ,
            ∫ X in TauCeti.polyhedronFacet ν c i,
              ⟪t X, δu X⟫_ℝ ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) -
          (∫ X in TauCeti.openPolyhedron ν c, ρ X * ⟪b X, δu X⟫_ℝ) = 0) := by
  set ℬ₀ := TauCeti.openPolyhedron ν c
  set μF : Measure (EuclideanSpace ℝ (Fin d)) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  have hmeas_ℬ₀ : MeasurableSet ℬ₀ := (TauCeti.isOpen_openPolyhedron ν c).measurableSet
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun X ↦ (P X)ᵀ.toEuclideanLin (δu X)
  have hΦ_c1 : ContDiff ℝ 1 Φ := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
    have hcoord : ContDiff ℝ 1 (e ∘ Φ) := contDiff_pi.mpr fun j ↦ by
      have hfn : (fun X ↦ (e ∘ Φ) X j) = fun X ↦ ∑ a : Fin d, P X a j * δu X a := by
        ext X; simp [e, Φ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hfn]; exact ContDiff.sum fun a _ ↦
        (hP a j).mul ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hδu)
    simpa [Function.comp_def] using e.symm.contDiff.comp hcoord
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ_c1
  rw [finrank_euclideanSpace_fin, setIntegral_congr_fun hmeas_ℬ₀ fun X _ ↦
    (materialScalarDiv_eq_trace_fderiv Φ X).symm] at hgg
  have hadj : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)),
      ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ = ⟪M.toEuclideanLin v, u⟫_ℝ := fun M u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hrhs_gg : (∑ i : ι, ∫ X in TauCeti.polyhedronFacet ν c i, ⟪Φ X, ν i⟫_ℝ ∂μF) =
      ∑ i ∈ dirichletFacetsᶜ, ∫ X in TauCeti.polyhedronFacet ν c i, ⟪t X, δu X⟫_ℝ ∂μF := by
    rw [← Finset.sum_add_sum_compl dirichletFacets]
    have hD0 : ∑ i ∈ dirichletFacets,
        ∫ X in TauCeti.polyhedronFacet ν c i, ⟪Φ X, ν i⟫_ℝ ∂μF = 0 :=
      Finset.sum_eq_zero fun i hi ↦ setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by
        simp [Φ, hD i hi X hX]
    rw [hD0, zero_add]; exact Finset.sum_congr rfl fun i hi ↦
      setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet ν c i) fun X hX ↦ by
        rw [hadj (P X) (δu X) (ν i), hN i hi X hX]
  rw [hrhs_gg] at hgg
  have hint_cont : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g → IntegrableOn g ℬ₀ :=
    fun hg ↦ (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hcont_colon : Continuous fun X ↦ tensorColon (P X) (Matrix.deformationMatrix δu X) := by
    simp only [tensorColon_apply, deformationMatrix_apply_fin]
    exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun k _ ↦
      (hP a k).continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        ((hδu.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hcont_divP : Continuous fun X ↦ ⟪materialDiv P X, δu X⟫_ℝ := by
    have heq_fn : (fun X ↦ ⟪materialDiv P X, δu X⟫_ℝ) = fun X ↦ ∑ a : Fin d,
        (∑ k : Fin d, fderiv ℝ (fun Y ↦ P Y a k) X (EuclideanSpace.single k 1)) * δu X a := by
      ext X; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [heq_fn]; exact continuous_finsetSum _ fun a _ ↦
      (continuous_finsetSum _ fun k _ ↦
        ((hP a k).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hδu.continuous)
  have hpt_prod : ∀ X, materialScalarDiv Φ X =
      tensorColon (P X) (Matrix.deformationMatrix δu X) + ⟪materialDiv P X, δu X⟫_ℝ := fun X ↦ by
    have h := div_transpose_mulVec_sub_tensorColon_grad
      (fun a k ↦ (hP a k).differentiable one_ne_zero X) (hδu.differentiable one_ne_zero X)
    linarith
  have hbulk_split : (∫ X in ℬ₀, materialScalarDiv Φ X) =
      (∫ X in ℬ₀, tensorColon (P X) (Matrix.deformationMatrix δu X)) +
        ∫ X in ℬ₀, ⟪materialDiv P X, δu X⟫_ℝ := by
    simp_rw [hpt_prod]; exact integral_add (hint_cont hcont_colon) (hint_cont hcont_divP)
  have hbody_eq : (∫ X in ℬ₀, ⟪materialDiv P X, δu X⟫_ℝ) =
      -∫ X in ℬ₀, ρ X * ⟪b X, δu X⟫_ℝ := by
    have hpt_eq : ∀ X ∈ ℬ₀, ρ X * ⟪b X, δu X⟫_ℝ = -⟪materialDiv P X, δu X⟫_ℝ := fun X hX ↦ by
      have h0 : ⟪materialDiv P X + ρ X • b X, δu X⟫_ℝ = 0 := by rw [heq X hX, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left] at h0; linarith
    rw [setIntegral_congr_fun hmeas_ℬ₀ hpt_eq, integral_neg, neg_neg]
  have hpk1_weak : (∫ X in ℬ₀, tensorColon (P X) (Matrix.deformationMatrix δu X)) -
      (∑ i ∈ dirichletFacetsᶜ, ∫ X in TauCeti.polyhedronFacet ν c i, ⟪t X, δu X⟫_ℝ ∂μF) -
      (∫ X in ℬ₀, ρ X * ⟪b X, δu X⟫_ℝ) = 0 := by linarith [hgg, hbulk_split, hbody_eq]
  refine ⟨hpk1_weak, fun hFS ↦ ?_⟩
  have hlag_eq :
      (∫ X in ℬ₀, tensorColon (S X) (greenLagrangeVar (F X) (Matrix.deformationMatrix δu X))) =
        ∫ X in ℬ₀, tensorColon (P X) (Matrix.deformationMatrix δu X) :=
    setIntegral_congr_fun hmeas_ℬ₀ fun X hX ↦ by
      obtain ⟨hPFS, hSsymm⟩ := hFS X hX
      rw [hPFS, tensorColon_mul_symm_eq_greenLagrangeVar hSsymm]
  exact ⟨hlag_eq, hlag_eq ▸ hpk1_weak⟩
end StrongToWeakPolyhedron
end PolyhedralVariationalForm

end Papers.arxiv_2605_25286
end
