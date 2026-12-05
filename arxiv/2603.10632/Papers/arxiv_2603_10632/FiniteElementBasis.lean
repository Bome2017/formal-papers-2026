module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Conforming Lagrange Finite Element Basis and GLF Matrix Operators

Abstract conforming nodal Lagrange finite element basis mixin, node stencils, consistent and
lumped mass matrices, discrete convection and scattering matrices, global Lax--Friedrichs (GLF)
graph viscosity coefficients, and fundamental row-sum and domination identities.

## Main declarations

* Basis mixin & operators: `IsConformingLagrangeBasis`, `nodeStencil`, `puncturedStencil`,
  `consistentMass`, `massMatrix`, `lumpedMass`, `convectionMatrix`, `scatteringMass`,
  `lumpedScatteringMass`, `graphViscosity`.
* Stencil & matrix identities: `self_mem_nodeStencil`, `notMem_puncturedStencil_self`,
  `mem_nodeStencil_comm`, `mem_puncturedStencil_comm`, `consistentMass_eq_zero_of_notMem`,
  `scatteringMass_eq_zero_of_notMem`, `convectionMatrix_eq_zero_of_notMem`, `consistentMass_symm`,
  `scatteringMass_symm`, `graphViscosity_symm`, `basis_le_one`, `integrableOn_basis_mul`,
  `sum_consistentMass_eq_lumpedMass`, `sum_univ_consistentMass_eq_lumpedMass`, `lumpedMass_pos`,
  `consistentMass_nonneg`, `sum_scatteringMass_eq_lumpedScatteringMass`,
  `sum_univ_scatteringMass_eq_lumpedScatteringMass`, `lumpedScatteringMass_nonneg`,
  `lumpedScatteringMass_pos`, `sum_convectionMatrix_eq_zero`, `sum_univ_convectionMatrix_eq_zero`,
  `convectionMatrix_diag_eq_neg_sum_punctured`, `graphViscosity_nonneg_of_mem_puncturedStencil`,
  `mul_norm_convectionMatrix_le_graphViscosity`, `norm_convectionMatrix_le_graphViscosity_one`,
  `sum_univ_graphViscosity_eq_zero`, `sum_graphViscosity_eq_zero`, `isSymm_massMatrix`,
  `dotProduct_massMatrix_mulVec`, `posDef_massMatrix`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:highorder}`, lines 372–446 of
  `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_10632

/-! ### 1. Conforming Lagrange Finite Element Basis Mixin -/

/-- Conforming nodal Lagrange finite element basis `(φ, gradφ)` on a measurable spatial domain
`D ⊆ EuclideanSpace ℝ (Fin d)` with vertices `nodes : Fin N_h → EuclideanSpace ℝ (Fin d)`. -/
class IsConformingLagrangeBasis {d N_h : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (nodes : Fin N_h → EuclideanSpace ℝ (Fin d))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The spatial domain `D` is Lebesgue measurable. -/
  measurableSet_domain : MeasurableSet D
  /-- Every mesh vertex belongs to `D`. -/
  nodes_mem : ∀ i, nodes i ∈ D
  /-- Every basis function is continuous on `EuclideanSpace ℝ (Fin d)`. -/
  continuous_basis : ∀ i, Continuous (φ i)
  /-- Lagrange nodal Kronecker property `φ i (nodes j) = δ_{ij}`. -/
  nodal_kronecker : ∀ i j, φ i (nodes j) = if i = j then 1 else 0
  /-- Every basis function is nonnegative on `D`. -/
  basis_nonneg : ∀ i, ∀ x ∈ D, 0 ≤ φ i x
  /-- Partition of unity `∑ j, φ j x = 1` on `D`. -/
  partition_of_unity : ∀ x ∈ D, ∑ j, φ j x = 1
  /-- Every basis function is integrable on `D`. -/
  integrableOn_basis : ∀ i, IntegrableOn (φ i) D volume
  /-- Every basis function has strictly positive integral over `D`. -/
  integral_basis_pos : ∀ i, 0 < ∫ x in D, φ i x
  /-- Every product `φ i • gradφ j` is integrable on `D`. -/
  integrableOn_mul_grad : ∀ i j, IntegrableOn (fun x ↦ φ i x • gradφ j x) D volume
  /-- Basis gradients sum to zero almost everywhere on `D`. -/
  sum_grad_ae_zero : ∀ᵐ x ∂volume.restrict D, ∑ j, gradφ j x = 0
  /-- Each gradient vanishes almost everywhere on `D` where its basis function vanishes. -/
  grad_zero_ae_outside_support :
    ∀ j, ∀ᵐ x ∂volume.restrict D, φ j x = 0 → gradφ j x = 0

/-! ### 2. Stencils, Finite Element Matrices, and GLF Graph Viscosity -/

/-- Computational stencil `\mathcal{N}_i = {j | (support (φ j) ∩ support (φ i)).Nonempty}`. -/
def nodeStencil {d N_h : ℕ} (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_h) :
    Finset (Fin N_h) := by
  classical
  exact Finset.univ.filter fun j ↦ (Function.support (φ j) ∩ Function.support (φ i)).Nonempty

theorem nodeStencil_def {d N_h : ℕ} (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_h) :
    nodeStencil φ i = by
      classical
      exact Finset.univ.filter fun j ↦ (Function.support (φ j) ∩ Function.support (φ i)).Nonempty :=
  by rfl

@[simp, grind =]
theorem mem_nodeStencil_iff {d N_h : ℕ}
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    j ∈ nodeStencil φ i ↔ (Function.support (φ j) ∩ Function.support (φ i)).Nonempty := by
  classical rw [nodeStencil_def]; simp

/-- Punctured computational stencil `\mathcal{N}_i^* = \mathcal{N}_i \ {i}`. -/
def puncturedStencil {d N_h : ℕ} (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_h) :
    Finset (Fin N_h) := (nodeStencil φ i).erase i

theorem puncturedStencil_def {d N_h : ℕ} (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_h) : puncturedStencil φ i = (nodeStencil φ i).erase i := by rfl

@[simp, grind =]
theorem mem_puncturedStencil_iff {d N_h : ℕ}
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    j ∈ puncturedStencil φ i ↔ j ≠ i ∧ j ∈ nodeStencil φ i := by
  rw [puncturedStencil_def, Finset.mem_erase]

/-- Consistent mass matrix entry `m_{ij} = ∫_D φ_i φ_j dx`. -/
def consistentMass {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) : ℝ :=
  ∫ x in D, φ i x * φ j x

theorem consistentMass_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    consistentMass D φ i j = ∫ x in D, φ i x * φ j x := by rfl

/-- Consistent mass matrix `M = (m_{ij})_{i,j}` with entries `m_{ij} = ∫_D φ_i φ_j dx`. -/
def massMatrix {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin N_h) (Fin N_h) ℝ :=
  Matrix.of (consistentMass D φ)

theorem massMatrix_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) :
    massMatrix D φ = Matrix.of (consistentMass D φ) := by rfl

@[simp, grind =]
theorem massMatrix_apply {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    massMatrix D φ i j = consistentMass D φ i j := by rfl

/-- Lumped mass matrix entry `m_i = ∫_D φ_i dx`. -/
def lumpedMass {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_h) : ℝ := ∫ x in D, φ i x

theorem lumpedMass_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_h) :
    lumpedMass D φ i = ∫ x in D, φ i x := by rfl

/-- Discrete convection (gradient) matrix entry `\mathbf{c}_{ij} = ∫_D φ_i ∇φ_j dx`. -/
def convectionMatrix {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i j : Fin N_h) : EuclideanSpace ℝ (Fin d) := ∫ x in D, φ i x • gradφ j x

theorem convectionMatrix_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin N_h) :
    convectionMatrix D φ gradφ i j = ∫ x in D, φ i x • gradφ j x := by rfl

/-- Consistent scattering mass matrix entry `m_{ij}^T = ∫_D T φ_i φ_j dx`. -/
def scatteringMass {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin N_h) : ℝ := ∫ x in D, T x * φ i x * φ j x

theorem scatteringMass_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin N_h) : scatteringMass D T φ i j = ∫ x in D, T x * φ i x * φ j x := by rfl

/-- Lumped scattering mass matrix entry `m_i^T = ∫_D T φ_i dx`. -/
def lumpedScatteringMass {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_h) : ℝ := ∫ x in D, T x * φ i x

theorem lumpedScatteringMass_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_h) : lumpedScatteringMass D T φ i = ∫ x in D, T x * φ i x := by rfl

/-- Global Lax-Friedrichs (GLF) graph viscosity coefficient `d_{ij}`: equals
`lamMax * max ‖c_{ij}‖ ‖c_{ji}‖` for `j ∈ \mathcal{N}_i^*`, `-∑_{k ∈ \mathcal{N}_i^*} d_{ik}`
for `j = i`, and `0` otherwise. -/
def graphViscosity {d N_h : ℕ} (lamMax : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i j : Fin N_h) : ℝ :=
  if j ∈ puncturedStencil φ i then
    lamMax * max ‖convectionMatrix D φ gradφ i j‖ ‖convectionMatrix D φ gradφ j i‖
  else if j = i then
    -∑ k ∈ puncturedStencil φ i,
      lamMax * max ‖convectionMatrix D φ gradφ i k‖ ‖convectionMatrix D φ gradφ k i‖
  else 0

theorem graphViscosity_def {d N_h : ℕ} (lamMax : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin N_h) :
    graphViscosity lamMax D φ gradφ i j =
      if j ∈ puncturedStencil φ i then
        lamMax * max ‖convectionMatrix D φ gradφ i j‖ ‖convectionMatrix D φ gradφ j i‖
      else if j = i then
        -∑ k ∈ puncturedStencil φ i,
          lamMax * max ‖convectionMatrix D φ gradφ i k‖ ‖convectionMatrix D φ gradφ k i‖
      else 0 := by rfl

@[simp, grind =]
theorem graphViscosity_of_mem_puncturedStencil {d N_h : ℕ} (lamMax : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {i j : Fin N_h} (hj : j ∈ puncturedStencil φ i) :
    graphViscosity lamMax D φ gradφ i j =
      lamMax * max ‖convectionMatrix D φ gradφ i j‖ ‖convectionMatrix D φ gradφ j i‖ := by
  rw [graphViscosity_def, ite_eq_left hj]

@[simp, grind =]
theorem graphViscosity_self {d N_h : ℕ} (lamMax : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin N_h) :
    graphViscosity lamMax D φ gradφ i i =
      -∑ k ∈ puncturedStencil φ i,
        lamMax * max ‖convectionMatrix D φ gradφ i k‖ ‖convectionMatrix D φ gradφ k i‖ := by
  rw [graphViscosity_def, ite_eq_right (by simp), ite_eq_left rfl]

/-- Diagonal GLF viscosity equals the negated sum of off-diagonal stencil viscosities. -/
theorem graphViscosity_self_eq_neg_sum {d N_h : ℕ} (lamMax : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin N_h) :
    graphViscosity lamMax D φ gradφ i i =
      -∑ k ∈ puncturedStencil φ i, graphViscosity lamMax D φ gradφ i k := by
  rw [graphViscosity_self]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦
    (graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ hk).symm)

@[simp, grind =]
theorem graphViscosity_of_notMem {d N_h : ℕ} (lamMax : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {i j : Fin N_h} (hj : j ∉ puncturedStencil φ i) (hne : j ≠ i) :
    graphViscosity lamMax D φ gradφ i j = 0 := by
  rw [graphViscosity_def, ite_eq_right hj, ite_eq_right hne]

/-! ### 3. Fundamental Finite Element Identities -/

section Identities

variable {d N_h : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
  {nodes : Fin N_h → EuclideanSpace ℝ (Fin d)} {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma eq_zero_of_notMem_nodeStencil {i j : Fin N_h} (hj : j ∉ nodeStencil φ i)
    (x : EuclideanSpace ℝ (Fin d)) (hi : φ i x ≠ 0) : φ j x = 0 := by
  rw [mem_nodeStencil_iff, Set.not_nonempty_iff_eq_empty] at hj
  by_contra hnj
  have hmem : x ∈ Function.support (φ j) ∩ Function.support (φ i) := ⟨hnj, hi⟩
  rw [hj] at hmem; exact hmem

theorem notMem_puncturedStencil_self (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_h) : i ∉ puncturedStencil φ i := by
  rw [mem_puncturedStencil_iff]; exact fun h ↦ h.1 rfl

/-- Stencil membership is symmetric: `j ∈ \mathcal{N}_i ↔ i ∈ \mathcal{N}_j`. -/
theorem mem_nodeStencil_comm (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    j ∈ nodeStencil φ i ↔ i ∈ nodeStencil φ j := by
  rw [mem_nodeStencil_iff, mem_nodeStencil_iff, Set.inter_comm]

/-- Punctured stencil membership is symmetric: `j ∈ \mathcal{N}_i^* ↔ i ∈ \mathcal{N}_j^*`. -/
theorem mem_puncturedStencil_comm (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    j ∈ puncturedStencil φ i ↔ i ∈ puncturedStencil φ j := by
  rw [mem_puncturedStencil_iff, mem_puncturedStencil_iff, mem_nodeStencil_comm, ne_comm]

/-- Every node belongs to its own stencil under `IsConformingLagrangeBasis`. -/
theorem self_mem_nodeStencil [IsConformingLagrangeBasis D nodes φ gradφ] (i : Fin N_h) :
    i ∈ nodeStencil φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [mem_nodeStencil_iff]
  refine ⟨nodes i, ?_, ?_⟩ <;> simp [hB.nodal_kronecker i i]

/-- If `j ∉ \mathcal{N}_i`, then the consistent mass entry `m_{ij}` vanishes. -/
theorem consistentMass_eq_zero_of_notMem {i j : Fin N_h} (hj : j ∉ nodeStencil φ i) :
    consistentMass D φ i j = 0 := by
  rw [consistentMass_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hi : φ i x = 0 <;> simp [hi, eq_zero_of_notMem_nodeStencil hj x]

/-- If `j ∉ \mathcal{N}_i`, then the consistent scattering mass entry `m_{ij}^T` vanishes. -/
theorem scatteringMass_eq_zero_of_notMem (T : EuclideanSpace ℝ (Fin d) → ℝ) {i j : Fin N_h}
    (hj : j ∉ nodeStencil φ i) : scatteringMass D T φ i j = 0 := by
  rw [scatteringMass_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hi : φ i x = 0 <;> simp [hi, eq_zero_of_notMem_nodeStencil hj x]

/-- If `j ∉ \mathcal{N}_i`, then the convection matrix entry `\mathbf{c}_{ij}` vanishes. -/
theorem convectionMatrix_eq_zero_of_notMem [IsConformingLagrangeBasis D nodes φ gradφ]
    {i j : Fin N_h} (hj : j ∉ nodeStencil φ i) : convectionMatrix D φ gradφ i j = 0 := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [convectionMatrix_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hB.grad_zero_ae_outside_support j] with x hx
  by_cases hi : φ i x = 0
  · simp [hi]
  · simp [hx (eq_zero_of_notMem_nodeStencil hj x hi)]

/-- Symmetry of consistent mass matrix entries `m_{ij} = m_{ji}`. -/
theorem consistentMass_symm (i j : Fin N_h) :
    consistentMass D φ i j = consistentMass D φ j i := by simp only [consistentMass_def, mul_comm]

/-- Symmetry of consistent scattering mass matrix entries `m_{ij}^T = m_{ji}^T`. -/
theorem scatteringMass_symm (T : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_h) :
    scatteringMass D T φ i j = scatteringMass D T φ j i := by
  simp only [scatteringMass_def, mul_assoc, mul_comm (φ i _)]

/-- Symmetry of GLF graph viscosity coefficients `d_{ij} = d_{ji}`. -/
theorem graphViscosity_symm (lamMax : ℝ) (i j : Fin N_h) :
    graphViscosity lamMax D φ gradφ i j = graphViscosity lamMax D φ gradφ j i := by
  by_cases hij : j ∈ puncturedStencil φ i
  · rw [graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ hij,
      graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ
        ((mem_puncturedStencil_comm φ i j).mp hij), max_comm]
  · by_cases heq : j = i
    · subst heq; rfl
    · have hji : i ∉ puncturedStencil φ j := fun h ↦ hij ((mem_puncturedStencil_comm φ i j).mpr h)
      rw [graphViscosity_of_notMem lamMax D φ gradφ hij heq,
        graphViscosity_of_notMem lamMax D φ gradφ hji (Ne.symm heq)]

/-- Every basis function is bounded above by `1` on `D`. -/
theorem basis_le_one [IsConformingLagrangeBasis D nodes φ gradφ] (i : Fin N_h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : φ i x ≤ 1 := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  have hle : φ i x ≤ ∑ j, φ j x :=
    Finset.single_le_sum (fun j _ ↦ hB.basis_nonneg j x hx) (Finset.mem_univ i)
  rwa [hB.partition_of_unity x hx] at hle

/-- Pairwise products `φ_i * φ_j` are integrable on `D`. -/
theorem integrableOn_basis_mul [IsConformingLagrangeBasis D nodes φ gradφ] (i j : Fin N_h) :
    IntegrableOn (fun x ↦ φ i x * φ j x) D volume := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  have hmeas : AEStronglyMeasurable (fun x ↦ φ i x * φ j x) (volume.restrict D) :=
    ((hB.continuous_basis i).mul (hB.continuous_basis j)).aestronglyMeasurable
  refine (hB.integrableOn_basis j).mono' hmeas (ae_restrict_of_forall_mem hB.measurableSet_domain
    fun x hx ↦ ?_)
  have h0i := hB.basis_nonneg i x hx; have h0j := hB.basis_nonneg j x hx
  rw [Real.norm_of_nonneg (mul_nonneg h0i h0j)]
  exact mul_le_of_le_one_left h0j
    (basis_le_one (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i hx)

/-- Every consistent mass matrix entry `m_{ij}` is nonnegative. -/
theorem consistentMass_nonneg [IsConformingLagrangeBasis D nodes φ gradφ] (i j : Fin N_h) :
    0 ≤ consistentMass D φ i j := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [consistentMass_def]
  exact setIntegral_nonneg hB.measurableSet_domain fun x hx ↦
    mul_nonneg (hB.basis_nonneg i x hx) (hB.basis_nonneg j x hx)

/-- Every lumped mass entry `m_i` is strictly positive. -/
theorem lumpedMass_pos [IsConformingLagrangeBasis D nodes φ gradφ] (i : Fin N_h) :
    0 < lumpedMass D φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  exact hB.integral_basis_pos i

/-- Exact row-sum mass lumping over all nodes: `∑ j, m_{ij} = m_i`. -/
theorem sum_univ_consistentMass_eq_lumpedMass [IsConformingLagrangeBasis D nodes φ gradφ]
    (i : Fin N_h) : ∑ j : Fin N_h, consistentMass D φ i j = lumpedMass D φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  simp only [consistentMass_def, lumpedMass_def]
  rw [← integral_finsetSum _ fun j _ ↦
    integrableOn_basis_mul (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i j]
  refine setIntegral_congr_fun hB.measurableSet_domain fun x hx ↦ ?_
  rw [← Finset.mul_sum, hB.partition_of_unity x hx, mul_one]

/-- Exact row-sum mass lumping over the stencil: `∑ j ∈ \mathcal{N}_i, m_{ij} = m_i`. -/
theorem sum_consistentMass_eq_lumpedMass [IsConformingLagrangeBasis D nodes φ gradφ]
    (i : Fin N_h) : ∑ j ∈ nodeStencil φ i, consistentMass D φ i j = lumpedMass D φ i := by
  rw [← sum_univ_consistentMass_eq_lumpedMass (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ)
    i]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ consistentMass_eq_zero_of_notMem hj

/-- For bounded `AEStronglyMeasurable` coefficient `T`, `T * φ_i` is integrable on `D`. -/
theorem integrableOn_scattering_basis [IsConformingLagrangeBasis D nodes φ gradφ]
    {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C) (i : Fin N_h) :
    IntegrableOn (fun x ↦ T x * φ i x) D volume := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  obtain ⟨C, hC⟩ := hT_bdd
  have hmeas : AEStronglyMeasurable (fun x ↦ T x * φ i x) (volume.restrict D) :=
    hT_meas.mul (hB.continuous_basis i).aestronglyMeasurable
  refine ((hB.integrableOn_basis i).const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [hC, ae_restrict_mem hB.measurableSet_domain] with x hxC hxD
  have h0i := hB.basis_nonneg i x hxD
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0i]
  exact mul_le_mul_of_nonneg_right (hxC.trans (le_max_left C 0)) h0i

/-- For bounded `AEStronglyMeasurable` coefficient `T`, `T * φ_i * φ_j` is integrable on `D`. -/
theorem integrableOn_scattering_mul [IsConformingLagrangeBasis D nodes φ gradφ]
    {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C) (i j : Fin N_h) :
    IntegrableOn (fun x ↦ T x * φ i x * φ j x) D volume := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  obtain ⟨C, hC⟩ := hT_bdd
  have hmeas : AEStronglyMeasurable (fun x ↦ T x * φ i x * φ j x) (volume.restrict D) :=
    (hT_meas.mul (hB.continuous_basis i).aestronglyMeasurable).mul
      (hB.continuous_basis j).aestronglyMeasurable
  refine ((hB.integrableOn_basis i).const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [hC, ae_restrict_mem hB.measurableSet_domain] with x hxC hxD
  have h0i := hB.basis_nonneg i x hxD; have h0j := hB.basis_nonneg j x hxD
  have h1j := basis_le_one (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) j hxD
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0i, abs_of_nonneg h0j]
  calc |T x| * φ i x * φ j x
      ≤ |T x| * φ i x * 1 := mul_le_mul_of_nonneg_left h1j (mul_nonneg (abs_nonneg _) h0i)
    _ = |T x| * φ i x := mul_one _
    _ ≤ max C 0 * φ i x := mul_le_mul_of_nonneg_right (hxC.trans (le_max_left C 0)) h0i

/-- Exact row-sum scattering mass lumping over all nodes: `∑ j, m_{ij}^T = m_i^T`. -/
theorem sum_univ_scatteringMass_eq_lumpedScatteringMass
    [IsConformingLagrangeBasis D nodes φ gradφ] {T : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C) (i : Fin N_h) :
    ∑ j : Fin N_h, scatteringMass D T φ i j = lumpedScatteringMass D T φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  simp only [scatteringMass_def, lumpedScatteringMass_def]
  rw [← integral_finsetSum _ fun j _ ↦ integrableOn_scattering_mul (D := D) (nodes := nodes)
    (φ := φ) (gradφ := gradφ) hT_meas hT_bdd i j]
  refine setIntegral_congr_fun hB.measurableSet_domain fun x hx ↦ ?_
  rw [← Finset.mul_sum, hB.partition_of_unity x hx, mul_one]

/-- Exact row-sum scattering mass lumping over the computational stencil:
`∑ j ∈ \mathcal{N}_i, m_{ij}^T = m_i^T`. -/
theorem sum_scatteringMass_eq_lumpedScatteringMass
    [IsConformingLagrangeBasis D nodes φ gradφ] {T : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C) (i : Fin N_h) :
    ∑ j ∈ nodeStencil φ i, scatteringMass D T φ i j = lumpedScatteringMass D T φ i := by
  rw [← sum_univ_scatteringMass_eq_lumpedScatteringMass (D := D) (nodes := nodes) (φ := φ)
    (gradφ := gradφ) hT_meas hT_bdd i]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ scatteringMass_eq_zero_of_notMem T hj

/-- Lumped scattering mass `m_i^T` is nonnegative whenever `T ≥ 0` a.e. on `D`. -/
theorem lumpedScatteringMass_nonneg [IsConformingLagrangeBasis D nodes φ gradφ]
    {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT_nonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ T x)
    (i : Fin N_h) : 0 ≤ lumpedScatteringMass D T φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [lumpedScatteringMass_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [hT_nonneg, ae_restrict_mem hB.measurableSet_domain] with x hxT hxD
  exact mul_nonneg hxT (hB.basis_nonneg i x hxD)

/-- Lumped scattering mass `m_i^T` is strictly positive whenever `T` is bounded,
`AEStronglyMeasurable`, and strictly positive a.e. on `D`. -/
theorem lumpedScatteringMass_pos [IsConformingLagrangeBasis D nodes φ gradφ]
    {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C)
    (hT_pos : ∀ᵐ x ∂volume.restrict D, 0 < T x) (i : Fin N_h) :
    0 < lumpedScatteringMass D T φ i := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [lumpedScatteringMass_def]
  have hInt := integrableOn_scattering_basis (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ)
    hT_meas hT_bdd i
  have hnn : 0 ≤ᵐ[volume.restrict D] fun x ↦ T x * φ i x := by
    filter_upwards [hT_pos, ae_restrict_mem hB.measurableSet_domain] with x hxT hxD
    exact mul_nonneg hxT.le (hB.basis_nonneg i x hxD)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hInt]
  have hphi_nn : 0 ≤ᵐ[volume.restrict D] φ i := by
    filter_upwards [ae_restrict_mem hB.measurableSet_domain] with x hxD
    exact hB.basis_nonneg i x hxD
  have hphi_pos := hB.integral_basis_pos i
  rw [integral_pos_iff_support_of_nonneg_ae hphi_nn (hB.integrableOn_basis i)] at hphi_pos
  have hsub : (volume.restrict D) (Function.support (φ i)) ≤
      (volume.restrict D) (Function.support fun x ↦ T x * φ i x) := by
    refine measure_mono_ae ?_
    filter_upwards [hT_pos] with x hxT hxphi; exact mul_ne_zero hxT.ne' hxphi
  exact lt_of_lt_of_le hphi_pos hsub

/-- Zero row-sum of the discrete convection matrix over all nodes: `∑ j, \mathbf{c}_{ij} = 0`. -/
theorem sum_univ_convectionMatrix_eq_zero [IsConformingLagrangeBasis D nodes φ gradφ]
    (i : Fin N_h) : ∑ j : Fin N_h, convectionMatrix D φ gradφ i j = 0 := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  simp only [convectionMatrix_def]
  rw [← integral_finsetSum _ fun j _ ↦ hB.integrableOn_mul_grad i j]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hB.sum_grad_ae_zero] with x hx
  rw [← Finset.smul_sum, hx, smul_zero, Pi.zero_apply]

/-- Zero row-sum of the discrete convection matrix over the computational stencil:
`∑ j ∈ \mathcal{N}_i, \mathbf{c}_{ij} = 0`. -/
theorem sum_convectionMatrix_eq_zero [IsConformingLagrangeBasis D nodes φ gradφ] (i : Fin N_h) :
    ∑ j ∈ nodeStencil φ i, convectionMatrix D φ gradφ i j = 0 := by
  rw [← sum_univ_convectionMatrix_eq_zero (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
    convectionMatrix_eq_zero_of_notMem (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) hj

/-- Diagonal convection entry equals the negated sum of off-diagonal stencil entries:
`\mathbf{c}_{ii} = -∑ j ∈ \mathcal{N}_i^*, \mathbf{c}_{ij}`. -/
theorem convectionMatrix_diag_eq_neg_sum_punctured [IsConformingLagrangeBasis D nodes φ gradφ]
    (i : Fin N_h) :
    convectionMatrix D φ gradφ i i =
      -∑ j ∈ puncturedStencil φ i, convectionMatrix D φ gradφ i j := by
  have hsum := sum_convectionMatrix_eq_zero (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i
  have hins : insert i (puncturedStencil φ i) = nodeStencil φ i := Finset.insert_erase
    (self_mem_nodeStencil (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i)
  rw [← hins, Finset.sum_insert (notMem_puncturedStencil_self φ i)] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Off-diagonal GLF graph viscosity coefficients are nonnegative when `0 ≤ lamMax`. -/
theorem graphViscosity_nonneg_of_mem_puncturedStencil {lamMax : ℝ} (hlam : 0 ≤ lamMax)
    {i j : Fin N_h} (hj : j ∈ puncturedStencil φ i) :
    0 ≤ graphViscosity lamMax D φ gradφ i j := by
  rw [graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ hj]
  exact mul_nonneg hlam (le_max_iff.mpr (Or.inl (norm_nonneg _)))

/-- GLF domination bound `lamMax * ‖\mathbf{c}_{ij}‖ ≤ d_{ij}` for `j ∈ \mathcal{N}_i^*`. -/
theorem mul_norm_convectionMatrix_le_graphViscosity {lamMax : ℝ} (hlam : 0 ≤ lamMax)
    {i j : Fin N_h} (hj : j ∈ puncturedStencil φ i) :
    lamMax * ‖convectionMatrix D φ gradφ i j‖ ≤ graphViscosity lamMax D φ gradφ i j := by
  rw [graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ hj]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hlam

/-- Unit-speed GLF domination bound `‖\mathbf{c}_{ij}‖ ≤ d_{ij}` at `lamMax = 1`. -/
theorem norm_convectionMatrix_le_graphViscosity_one {i j : Fin N_h}
    (hj : j ∈ puncturedStencil φ i) :
    ‖convectionMatrix D φ gradφ i j‖ ≤ graphViscosity 1 D φ gradφ i j := by
  simpa using mul_norm_convectionMatrix_le_graphViscosity (D := D) (φ := φ) (gradφ := gradφ)
    zero_le_one hj

/-- Zero row-sum of GLF graph viscosity over all nodes: `∑ j, d_{ij} = 0`. -/
theorem sum_univ_graphViscosity_eq_zero (lamMax : ℝ) (i : Fin N_h) :
    ∑ j : Fin N_h, graphViscosity lamMax D φ gradφ i j = 0 := by
  have hsub : puncturedStencil φ i ⊆ Finset.univ.erase i :=
    Finset.erase_subset_erase i (Finset.subset_univ _)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_subset hsub fun j hj hnp ↦
      graphViscosity_of_notMem lamMax D φ gradφ hnp (Finset.ne_of_mem_erase hj),
    graphViscosity_self]
  have hcongr : ∑ k ∈ puncturedStencil φ i, graphViscosity lamMax D φ gradφ i k =
      ∑ k ∈ puncturedStencil φ i,
        lamMax * max ‖convectionMatrix D φ gradφ i k‖ ‖convectionMatrix D φ gradφ k i‖ :=
    Finset.sum_congr rfl fun k hk ↦ graphViscosity_of_mem_puncturedStencil lamMax D φ gradφ hk
  rw [hcongr, neg_add_cancel]

/-- Zero row-sum of GLF graph viscosity over the stencil: `∑ j ∈ \mathcal{N}_i, d_{ij} = 0`. -/
theorem sum_graphViscosity_eq_zero [IsConformingLagrangeBasis D nodes φ gradφ]
    (lamMax : ℝ) (i : Fin N_h) :
    ∑ j ∈ nodeStencil φ i, graphViscosity lamMax D φ gradφ i j = 0 := by
  rw [← sum_univ_graphViscosity_eq_zero (D := D) (φ := φ) (gradφ := gradφ) lamMax i]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hne : j ≠ i := fun h ↦ hj (h ▸ self_mem_nodeStencil (D := D) (nodes := nodes)
    (φ := φ) (gradφ := gradφ) i)
  exact graphViscosity_of_notMem lamMax D φ gradφ
    (fun h ↦ hj ((mem_puncturedStencil_iff φ i j).mp h).2) hne

/-- Symmetry of the consistent mass matrix `(massMatrix D φ)ᵀ = massMatrix D φ`. -/
theorem isSymm_massMatrix (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) :
    (massMatrix D φ).IsSymm := by
  ext i j
  simp [massMatrix_apply, consistentMass_symm]

/-- Quadratic form identity `v ⬝ᵥ (massMatrix D φ *ᵥ v) = ∫ x in D, (∑ i, v i * φ i x) ^ 2`. -/
theorem dotProduct_massMatrix_mulVec [IsConformingLagrangeBasis D nodes φ gradφ]
    (v : Fin N_h → ℝ) :
    v ⬝ᵥ (massMatrix D φ *ᵥ v) = ∫ x in D, (∑ i : Fin N_h, v i * φ i x) ^ 2 := by
  have hInt : ∀ i j : Fin N_h,
      IntegrableOn (fun x ↦ (v i * v j) * (φ i x * φ j x)) D volume := fun i j ↦
    (integrableOn_basis_mul (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i j).const_mul _
  have hsq : (fun x ↦ (∑ i : Fin N_h, v i * φ i x) ^ 2) =
      fun x ↦ ∑ i : Fin N_h, ∑ j : Fin N_h, (v i * v j) * (φ i x * φ j x) := by
    ext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j]
  simp only [dotProduct, Matrix.mulVec, massMatrix_apply, consistentMass_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hInt i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- Positive definiteness of `massMatrix D φ` whenever every open neighborhood of every mesh
vertex has strictly positive restricted Lebesgue measure on `D`. -/
theorem posDef_massMatrix [IsConformingLagrangeBasis D nodes φ gradφ]
    (hopen : ∀ i : Fin N_h, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U → nodes i ∈ U → 0 < (volume.restrict D) U) :
    (massMatrix D φ).PosDef := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_massMatrix D φ, fun v hv ↦ ?_⟩
  rw [star_trivial,
    dotProduct_massMatrix_mulVec (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) v]
  have hex : ∃ i₀ : Fin N_h, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin N_h, v i * φ i x
  have hg_cont : Continuous fun x ↦ g x ^ 2 :=
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hB.continuous_basis i)).pow 2
  have hg_int : IntegrableOn (fun x ↦ g x ^ 2) D volume := by
    have hsq : (fun x ↦ g x ^ 2) =
        fun x ↦ ∑ i : Fin N_h, ∑ j : Fin N_h, (v i * v j) * (φ i x * φ j x) := by
      ext x; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrableOn_basis_mul (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i j).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict D] fun x ↦ g x ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ sq_nonneg (g x)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hg_int]
  have hg_node : g (nodes i₀) = v i₀ := by
    dsimp [g]
    rw [Finset.sum_eq_single i₀]
    · simp [hB.nodal_kronecker i₀ i₀]
    · intro i _ hne; simp [hB.nodal_kronecker i i₀, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  exact hopen i₀ (Function.support fun x ↦ g x ^ 2) hg_cont.isOpen_support
    (by rw [Function.mem_support, hg_node]; exact pow_ne_zero 2 hi₀)

end Identities

end Papers.arxiv_2603_10632
