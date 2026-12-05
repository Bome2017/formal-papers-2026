module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Operators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_11273.Basic

/-!
# General Resistance Framework for One-Body and Two-Body Stokes Basis Representations

This module formalizes the solver-agnostic nodal sampling utilities and Section 2.1 resistance
one-body and two-body basis preconditioning framework for planar multi-particle Stokes Dirichlet
boundary value problems (`arXiv:2606.11273v1`).

Given $P$ rigid bodies with $M$ coarse collocation nodes per body, local one-body velocity
solution operators $\phi^{(i)}$ and pairwise near-contact correction operators $\eta^{(i, k)}$
assemble into global $2PM \times 2PM$ collocation matrices whose diagonal $2M \times 2M$ blocks
(for one-body bases) and isolated-pair $4M \times 4M$ blocks (for two-body bases) reduce to exact
identity matrices.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `nodalVecEquiv`, `stackBodyVecs`, `sampleNodalVel`: coarse nodal vector flattenings, $P$-body
  vector stacking, and pointwise nodal velocity sampling (complementing `rigidBodyMatrix` in
  `Papers.arxiv_2606_11273.Basic`).
* `oneBodyBasisFunc`, `IsReproducingOneBody`, `oneBodyFlow`, `oneBodyCollocMatrix`,
  `submatrix_oneBodyCollocMatrix_diag_eq_one`: resistance one-body basis functions, reproducing
  property, global flow superposition, collocation matrix, and identity diagonal blocks.
* `twoBodyBasis`, `twoBodyFlow`, `IsBoundaryPairCorrection`, `IsNodalPairCorrection`,
  `twoBodyCollocMatrix`, `isolatedPair_reproducing_twoBodyBasis`,
  `submatrix_twoBodyCollocMatrix_pair_eq_one`, `twoBodyCollocMatrix_fin_two_eq_one`: two-body
  basis construction, continuous and nodal pair Dirichlet cancellation, isolated-pair reproducing
  identities, and the $4M \times 4M$ identity pair block.

## Source correspondence

* `\label{sec:general}` — multi-particle one-body and two-body basis preconditioning framework
  (`nodalVecEquiv`, `stackBodyVecs`, `sampleNodalVel`).
* `\label{sec:general_res}`, `\label{evaluate}` — resistance one-body velocity operators, basis
  functions, reproducing property, global superposition, and identity diagonal collocation blocks
  (`oneBodyBasisFunc`, `oneBody_basis_expansion`, `IsReproducingOneBody`, `oneBodyFlow`,
  `isHomogeneousStokesOn_oneBodyFlow`, `isHomogeneousStokesOn_oneBodyFlow_exterior`,
  `oneBodyCollocMatrix`, `oneBodyCollocMatrix_mulVec_apply`,
  `submatrix_oneBodyCollocMatrix_diag_eq_one`).
* `\label{rep2}`, `\label{eta_sum}` — resistance two-body basis sums,
  pair correction boundary conditions, and isolated-pair $4M \times 4M$ identity blocks
  (`twoBodyBasis`, `twoBodyBasis_of_contacts_eq_empty`, `twoBodyBasis_of_contacts_eq_singleton`,
  `twoBodyFlow`, `isHomogeneousStokesOn_twoBodyFlow`, `IsBoundaryPairCorrection`,
  `IsNodalPairCorrection`, `isNodalPairCorrection_of_isBoundaryPairCorrection`,
  `twoBodyCollocMatrix`, `isolatedPair_reproducing_twoBodyBasis`,
  `submatrix_twoBodyCollocMatrix_pair_eq_one`, `twoBodyCollocMatrix_fin_two_eq_one`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE

/-! ### Coarse nodal vector equivalences and sampling -/

section NodalSampling

/-- Linear equivalence flattening $M$ planar velocity vectors in $\mathbb{R}^2$ into a single
nodal component vector indexed by $\mathrm{Fin}\,M \times \mathrm{Fin}\,2$. -/
def nodalVecEquiv {M : ℕ} :
    (Fin M → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin M × Fin 2 → ℝ) where
  toFun g ja := g ja.1 ja.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun μ j := WithLp.toLp 2 fun a ↦ μ (j, a)
  left_inv g := by ext j a; rfl
  right_inv μ := by ext ⟨j, a⟩; rfl

@[simp, grind =]
theorem nodalVecEquiv_apply {M : ℕ} (g : Fin M → EuclideanSpace ℝ (Fin 2))
    (ja : Fin M × Fin 2) : nodalVecEquiv g ja = g ja.1 ja.2 := rfl

@[simp, grind =]
theorem nodalVecEquiv_symm_apply {M : ℕ} (μ : Fin M × Fin 2 → ℝ) (j : Fin M) (a : Fin 2) :
    nodalVecEquiv.symm μ j a = μ (j, a) := rfl

/-- Linear equivalence stacking $P$ per-body coarse nodal vectors in $\mathbb{R}^{2M}$ into a
global vector indexed by $\mathrm{Fin}\,P \times (\mathrm{Fin}\,M \times \mathrm{Fin}\,2)$. -/
def stackBodyVecs {P M : ℕ} :
    (Fin P → Fin M × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin P × (Fin M × Fin 2) → ℝ) where
  toFun μ kja := μ kja.1 kja.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v k ja := v (k, ja)
  left_inv _ := rfl
  right_inv v := by ext ⟨k, ja⟩; rfl

@[simp, grind =]
theorem stackBodyVecs_apply {P M : ℕ} (μ : Fin P → Fin M × Fin 2 → ℝ)
    (kja : Fin P × (Fin M × Fin 2)) : stackBodyVecs μ kja = μ kja.1 kja.2 := rfl

@[simp, grind =]
theorem stackBodyVecs_symm_apply {P M : ℕ} (v : Fin P × (Fin M × Fin 2) → ℝ)
    (k : Fin P) (ja : Fin M × Fin 2) : stackBodyVecs.symm v k ja = v (k, ja) := rfl

/-- Pointwise velocity sampling operator evaluating a planar flow field
$u : \mathbb{R}^2 \to \mathbb{R}^2$ at $M$ boundary collocation nodes. -/
def sampleNodalVel {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Fin M × Fin 2 → ℝ :=
  fun ja ↦ u (nodes ja.1) ja.2

/-- Definitional unfolding of `sampleNodalVel`. -/
theorem sampleNodalVel_def {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes u = fun ja ↦ u (nodes ja.1) ja.2 := rfl

@[simp, grind =]
theorem sampleNodalVel_apply {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ja : Fin M × Fin 2) :
    sampleNodalVel nodes u ja = u (nodes ja.1) ja.2 := rfl

/-- `sampleNodalVel` factors as composition with `nodes` followed by `nodalVecEquiv`. -/
theorem sampleNodalVel_eq_nodalVecEquiv_comp {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes u = nodalVecEquiv (u ∘ nodes) := by
  ext ⟨j, a⟩; rfl

@[simp, grind =]
theorem sampleNodalVel_zero {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes 0 = 0 := by ext ⟨j, a⟩; rfl

@[simp, grind =]
theorem sampleNodalVel_add {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (u₁ + u₂) = sampleNodalVel nodes u₁ + sampleNodalVel nodes u₂ := by
  ext ⟨j, a⟩; simp

@[simp, grind =]
theorem sampleNodalVel_sub {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (u₁ - u₂) = sampleNodalVel nodes u₁ - sampleNodalVel nodes u₂ := by
  ext ⟨j, a⟩; simp

@[simp, grind =]
theorem sampleNodalVel_neg {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (-u) = -sampleNodalVel nodes u := by ext ⟨j, a⟩; simp

@[simp, grind =]
theorem sampleNodalVel_smul {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (c • u) = c • sampleNodalVel nodes u := by ext ⟨j, a⟩; simp

/-- Linearity of `sampleNodalVel` across a finite sum of planar velocity fields. -/
@[simp, grind =]
theorem sampleNodalVel_sum {M : ℕ} {ι : Type*} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (∑ i ∈ s, f i) = ∑ i ∈ s, sampleNodalVel nodes (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sampleNodalVel_add, ih]

/-- Pointwise finite-sum evaluation formula for `sampleNodalVel`. -/
theorem sampleNodalVel_fun_sum {M : ℕ} {ι : Type*} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    sampleNodalVel nodes (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, sampleNodalVel nodes (f i) := by
  rw [← sampleNodalVel_sum]; congr 1; ext x a; simp

/-- Two flow fields agreeing on a set containing all collocation nodes have identical nodal
velocity samples. -/
theorem sampleNodalVel_congr {M : ℕ} {nodes : Fin M → EuclideanSpace ℝ (Fin 2)}
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hnodes : ∀ j : Fin M, nodes j ∈ B) (heq : ∀ x ∈ B, u₁ x = u₂ x) :
    sampleNodalVel nodes u₁ = sampleNodalVel nodes u₂ := by
  ext ⟨j, a⟩; simp [heq (nodes j) (hnodes j)]

end NodalSampling

/-! ### Homogeneous Stokes sum helper and linear-algebra helpers -/

section Helpers

private lemma isHomogeneousStokesOn_sum {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {ν : ℝ} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousStokesOn_const Ω ν (0 : EuclideanSpace ℝ (Fin 2)) 0
  | @insert a s ha ih =>
    have ha_sol : IsClassicalStokesSolutionOn Ω ν 0 (u a) (p a) :=
      isHomogeneousStokesOn_iff.mp (hs a (Finset.mem_insert_self a s))
    have hs_sol : IsClassicalStokesSolutionOn Ω ν 0
        (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) :=
      isHomogeneousStokesOn_iff.mp (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hsum := ha_sol.add hΩ hs_sol
    rw [add_zero] at hsum
    rw [isHomogeneousStokesOn_iff]
    convert hsum using 1 <;> ext x <;> simp [Finset.sum_insert ha]

private lemma matrix_eq_of_mulVec_eq {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} (h : ∀ v : n → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  have hij := congrFun (h (Pi.single j (1 : ℝ))) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hij
  exact hij

private lemma pi_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (μ : α → ℝ) :
    μ = ∑ a : α, μ a • Pi.single a (1 : ℝ) := by
  ext b; simp [Finset.sum_apply, Pi.single_apply]

end Helpers

/-! ### Resistance one-body basis representations and collocation matrix -/

section ResistanceOneBody

/-- The $j$-th one-body velocity basis function $\phi^{(i)}_{ja} = \phi^{(i)}[e_{ja}]$ of body
$i$, evaluating $\phi^{(i)}$ at the standard unit vector $e_{ja} \in \mathbb{R}^{2M}$. -/
def oneBodyBasisFunc {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (ja : Fin M × Fin 2) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  φ i (Pi.single ja (1 : ℝ))

/-- Definitional unfolding of `oneBodyBasisFunc`. -/
theorem oneBodyBasisFunc_def {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (ja : Fin M × Fin 2) :
    oneBodyBasisFunc φ i ja = φ i (Pi.single ja (1 : ℝ)) := rfl

@[simp, grind =]
theorem oneBodyBasisFunc_apply {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (ja : Fin M × Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    oneBodyBasisFunc φ i ja x = φ i (Pi.single ja (1 : ℝ)) x := rfl

/-- Pointwise expansion of the one-body velocity operator $\phi^{(i)}[\mu]$ in the $2M$ unit-vector
basis functions `oneBodyBasisFunc`. -/
theorem oneBody_basis_expansion {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    φ i μ x = ∑ ja : Fin M × Fin 2, μ ja • oneBodyBasisFunc φ i ja x := by
  conv_lhs => rw [pi_eq_sum_single μ]
  rw [map_sum]
  simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, oneBodyBasisFunc_apply]

/-- Function-level basis expansion of $\phi^{(i)}[\mu]$. -/
theorem oneBody_basis_expansion_fn {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (μ : Fin M × Fin 2 → ℝ) :
    φ i μ = ∑ ja : Fin M × Fin 2, μ ja • oneBodyBasisFunc φ i ja := by
  ext x a; rw [oneBody_basis_expansion]; simp [Finset.sum_apply]

/-- Reproducing property for a family of one-body velocity solution operators: for every body $i$
and surface velocity vector $\mu$, sampling $\phi^{(i)}[\mu]$ at the coarse nodes $X^{(i)}$
recovers $\mu$. -/
def IsReproducingOneBody {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ), sampleNodalVel (X i) (φ i μ) = μ

/-- Definitional unfolding of `IsReproducingOneBody`. -/
theorem isReproducingOneBody_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    IsReproducingOneBody X φ =
      ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ), sampleNodalVel (X i) (φ i μ) = μ := rfl

@[simp, grind =]
theorem isReproducingOneBody_iff {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))} :
    IsReproducingOneBody X φ ↔
      ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ), sampleNodalVel (X i) (φ i μ) = μ := Iff.rfl

/-- `IsReproducingOneBody` holds if and only if the $2M$ basis functions `oneBodyBasisFunc` satisfy
Kronecker-delta interpolation at the coarse nodes of each body. -/
theorem isReproducingOneBody_iff_basis {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))} :
    IsReproducingOneBody X φ ↔
      ∀ (i : Fin P) (ja qb : Fin M × Fin 2),
        oneBodyBasisFunc φ i qb (X i ja.1) ja.2 =
          (Pi.single qb (1 : ℝ) : Fin M × Fin 2 → ℝ) ja := by
  constructor
  · intro h i ja qb
    rw [oneBodyBasisFunc_apply]
    exact congrFun (h i (Pi.single qb (1 : ℝ))) ja
  · intro h i μ
    ext ja
    rw [sampleNodalVel_apply, oneBody_basis_expansion, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    simp_rw [h i ja, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp

/-- Global $P$-body flow superposition $u(x) = \sum_{i = 1}^P \phi^{(i)}[\mu^{(i)}](x)$ in the
one-body basis representation. -/
def oneBodyFlow {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin P, φ i (μ i) x

/-- Definitional unfolding of `oneBodyFlow`. -/
theorem oneBodyFlow_def {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oneBodyFlow φ μ x = ∑ i : Fin P, φ i (μ i) x := rfl

@[simp, grind =]
theorem oneBodyFlow_zero {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    oneBodyFlow φ 0 = 0 := by ext x a; simp [oneBodyFlow_def]

@[simp, grind =]
theorem oneBodyFlow_add {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ₁ μ₂ : Fin P → Fin M × Fin 2 → ℝ) :
    oneBodyFlow φ (μ₁ + μ₂) = oneBodyFlow φ μ₁ + oneBodyFlow φ μ₂ := by
  ext x a; simp [oneBodyFlow_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem oneBodyFlow_smul {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (c : ℝ) (μ : Fin P → Fin M × Fin 2 → ℝ) :
    oneBodyFlow φ (c • μ) = c • oneBodyFlow φ μ := by
  ext x a; simp [oneBodyFlow_def, Finset.mul_sum]

/-- If each one-body field $(\phi^{(i)}[\mu^{(i)}], p_\phi^{(i)}[\mu^{(i)}])$ solves the
homogeneous classical Stokes equations on an open domain $\Omega \subseteq \mathbb{R}^2$, then
their global superposition `oneBodyFlow` solves the homogeneous Stokes equations on $\Omega$. -/
theorem isHomogeneousStokesOn_oneBodyFlow {P M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ}
    (hφ : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (φ i (μ i)) (pφ i (μ i))) :
    IsHomogeneousStokesOn Ω ν (oneBodyFlow φ μ) (fun x ↦ ∑ i : Fin P, pφ i (μ i) x) :=
  isHomogeneousStokesOn_sum hΩ Finset.univ fun i _ ↦ hφ i

/-- If each isolated one-body field $(\phi^{(i)}[\mu^{(i)}], p_\phi^{(i)}[\mu^{(i)}])$ solves the
homogeneous Stokes equations on the exterior $\mathbb{R}^2 \setminus \overline{\Omega^{(i)}}$ of
body $i$, then `oneBodyFlow` solves the homogeneous Stokes equations on the global fluid domain
$\mathbb{R}^2 \setminus \overline{\bigcup_i \Omega^{(i)}}$. -/
theorem isHomogeneousStokesOn_oneBodyFlow_exterior {P M : ℕ}
    {body : Fin P → Set (EuclideanSpace ℝ (Fin 2))} {ν : ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ}
    (hφ : ∀ i : Fin P,
      IsHomogeneousStokesOn (closure (body i))ᶜ ν (φ i (μ i)) (pφ i (μ i))) :
    IsHomogeneousStokesOn (closure (⋃ i : Fin P, body i))ᶜ ν
      (oneBodyFlow φ μ) (fun x ↦ ∑ i : Fin P, pφ i (μ i) x) :=
  isHomogeneousStokesOn_oneBodyFlow isClosed_closure.isOpen_compl fun i ↦
    (hφ i).mono (compl_subset_compl.mpr (closure_mono (subset_iUnion body i)))

/-- Global $2PM \times 2PM$ one-body collocation matrix evaluating each basis function
$\phi^{(i)}[e_{qb}]$ at the coarse collocation node $X^{(k)}_j$. -/
def oneBodyCollocMatrix {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  fun kja iqb ↦ φ iqb.1 (Pi.single iqb.2 (1 : ℝ)) (X kja.1 kja.2.1) kja.2.2

/-- Definitional unfolding of `oneBodyCollocMatrix`. -/
theorem oneBodyCollocMatrix_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    oneBodyCollocMatrix X φ =
      fun kja iqb ↦ φ iqb.1 (Pi.single iqb.2 (1 : ℝ)) (X kja.1 kja.2.1) kja.2.2 := rfl

@[simp, grind =]
theorem oneBodyCollocMatrix_apply {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (k : Fin P) (ja : Fin M × Fin 2) (i : Fin P) (qb : Fin M × Fin 2) :
    oneBodyCollocMatrix X φ (k, ja) (i, qb) =
      φ i (Pi.single qb (1 : ℝ)) (X k ja.1) ja.2 := rfl

/-- Applying `oneBodyCollocMatrix` to the stacked vector `stackBodyVecs μ` evaluates `oneBodyFlow`
at every coarse collocation node. -/
theorem oneBodyCollocMatrix_mulVec_apply {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (k : Fin P) (ja : Fin M × Fin 2) :
    (oneBodyCollocMatrix X φ *ᵥ stackBodyVecs μ) (k, ja) =
      oneBodyFlow φ μ (X k ja.1) ja.2 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, oneBodyFlow_def, WithLp.ofLp_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oneBody_basis_expansion φ i (μ i) (X k ja.1), WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun qb _ ↦ ?_
  rw [oneBodyCollocMatrix_apply, stackBodyVecs_apply, PiLp.smul_apply, smul_eq_mul,
    oneBodyBasisFunc_apply, mul_comm]

@[simp, grind =]
theorem oneBodyCollocMatrix_mulVec_stackBodyVecs {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) :
    oneBodyCollocMatrix X φ *ᵥ stackBodyVecs μ =
      stackBodyVecs (fun k ↦ sampleNodalVel (X k) (oneBodyFlow φ μ)) := by
  ext ⟨k, ja⟩
  rw [oneBodyCollocMatrix_mulVec_apply, stackBodyVecs_apply, sampleNodalVel_apply]

/-- Solving the $2PM \times 2PM$ linear system `oneBodyCollocMatrix X φ *ᵥ stackBodyVecs μ =
stackBodyVecs g` is equivalent to matching `oneBodyFlow φ μ` to the prescribed nodal velocity data
`g k` on every body $k$. -/
theorem oneBodyCollocMatrix_mulVec_eq_stackBodyVecs_iff {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ g : Fin P → Fin M × Fin 2 → ℝ) :
    oneBodyCollocMatrix X φ *ᵥ stackBodyVecs μ = stackBodyVecs g ↔
      ∀ k : Fin P, sampleNodalVel (X k) (oneBodyFlow φ μ) = g k := by
  rw [oneBodyCollocMatrix_mulVec_stackBodyVecs, stackBodyVecs.injective.eq_iff, funext_iff]

/-- Action of the $(k, i)$ $2M \times 2M$ block of `oneBodyCollocMatrix` on a single-body nodal
vector $v \in \mathbb{R}^{2M}$. -/
theorem submatrix_oneBodyCollocMatrix_mulVec {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (k i : Fin P) (v : Fin M × Fin 2 → ℝ) :
    (oneBodyCollocMatrix X φ).submatrix (Prod.mk k) (Prod.mk i) *ᵥ v =
      sampleNodalVel (X k) (φ i v) := by
  ext ja
  rw [Matrix.mulVec, dotProduct, sampleNodalVel_apply, oneBody_basis_expansion φ i v (X k ja.1),
    WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun qb _ ↦ ?_
  rw [Matrix.submatrix_apply, oneBodyCollocMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    oneBodyBasisFunc_apply, mul_comm]

/-- **Identity diagonal blocks of the one-body collocation matrix.** When `φ` satisfies the
one-body reproducing property `IsReproducingOneBody X φ`, every $2M \times 2M$ diagonal block of
`oneBodyCollocMatrix X φ` equals the identity matrix. -/
theorem submatrix_oneBodyCollocMatrix_diag_eq_one {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    (hφ : IsReproducingOneBody X φ) (i : Fin P) :
    (oneBodyCollocMatrix X φ).submatrix (Prod.mk i) (Prod.mk i) = 1 := by
  apply matrix_eq_of_mulVec_eq; intro v
  rw [submatrix_oneBodyCollocMatrix_mulVec, hφ i v, Matrix.one_mulVec]

end ResistanceOneBody

/-! ### Resistance two-body basis construction and isolated-pair $4M \times 4M$ identity block -/

section ResistanceTwoBody

/-- Two-body velocity basis operator $\psi^{(i)} = \phi^{(i)} + \sum_{k \in \mathcal{C}^{(i)}}
\eta^{(i, k)}$ augmenting the one-body basis of body $i$ by additive pairwise corrections over its
near-contact neighbor set `contacts i`. -/
def twoBodyBasis {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  φ i + ∑ k ∈ contacts i, η i k

/-- Definitional unfolding of `twoBodyBasis`. -/
theorem twoBodyBasis_def {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) :
    twoBodyBasis contacts φ η i = φ i + ∑ k ∈ contacts i, η i k := rfl

@[simp, grind =]
theorem twoBodyBasis_apply {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i : Fin P) (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBodyBasis contacts φ η i μ x =
      φ i μ x + ∑ k ∈ contacts i, η i k μ x := by
  simp [twoBodyBasis_def, LinearMap.sum_apply, Finset.sum_apply]

/-- When body $i$ has no near contacts (`contacts i = ∅`), its two-body basis reduces to its
one-body basis $\phi^{(i)}$. -/
theorem twoBodyBasis_of_contacts_eq_empty {P M : ℕ}
    {contacts : Fin P → Finset (Fin P)}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    {i : Fin P} (h : contacts i = ∅) :
    twoBodyBasis contacts φ η i = φ i := by simp [twoBodyBasis_def, h]

/-- When body $i$ has a single near contact $k$ (`contacts i = {k}`), its two-body basis equals
$\phi^{(i)} + \eta^{(i, k)}$. -/
theorem twoBodyBasis_of_contacts_eq_singleton {P M : ℕ}
    {contacts : Fin P → Finset (Fin P)}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    {i k : Fin P} (h : contacts i = {k}) :
    twoBodyBasis contacts φ η i = φ i + η i k := by simp [twoBodyBasis_def, h]

/-- Global $P$-body flow superposition $u(x) = \sum_{i = 1}^P \psi^{(i)}[\mu^{(i)}](x)$ in the
two-body basis representation. -/
def twoBodyFlow {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin P, twoBodyBasis contacts φ η i (μ i) x

/-- Definitional unfolding of `twoBodyFlow`. -/
theorem twoBodyFlow_def {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBodyFlow contacts φ η μ x = ∑ i : Fin P, twoBodyBasis contacts φ η i (μ i) x := rfl

/-- `twoBodyFlow` is `oneBodyFlow` instantiated with the pair-corrected basis `twoBodyBasis`. -/
theorem twoBodyFlow_eq_oneBodyFlow {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) :
    twoBodyFlow contacts φ η μ = oneBodyFlow (twoBodyBasis contacts φ η) μ := rfl

/-- Homogeneous classical Stokes PDE preservation for `twoBodyFlow` on an open fluid domain
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isHomogeneousStokesOn_twoBodyFlow {P M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pη : Fin P → Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ}
    (hφ : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (φ i (μ i)) (pφ i (μ i)))
    (hη : ∀ (i k : Fin P), k ∈ contacts i →
      IsHomogeneousStokesOn Ω ν (η i k (μ i)) (pη i k (μ i))) :
    IsHomogeneousStokesOn Ω ν (twoBodyFlow contacts φ η μ)
      (fun x ↦ ∑ i : Fin P, (pφ i (μ i) x + ∑ k ∈ contacts i, pη i k (μ i) x)) := by
  rw [twoBodyFlow_eq_oneBodyFlow]
  refine isHomogeneousStokesOn_oneBodyFlow
    (pφ := fun i νμ x ↦ pφ i νμ x + ∑ k ∈ contacts i, pη i k νμ x) hΩ fun i ↦ ?_
  have hsum_η := isHomogeneousStokesOn_sum hΩ (contacts i) fun k hk ↦ hη i k hk
  have hadd := (isHomogeneousStokesOn_iff.mp (hφ i)).add hΩ (isHomogeneousStokesOn_iff.mp hsum_η)
  rw [add_zero] at hadd
  rw [isHomogeneousStokesOn_iff]
  convert hadd using 1; ext x a; simp

/-- If each one-body field solves the homogeneous Stokes equations outside $\overline{\Omega^{(i)}}$
and each pair correction $\eta^{(i, k)}$ solves the homogeneous Stokes equations outside
$\overline{\Omega^{(i)} \cup \Omega^{(k)}}$, then `twoBodyFlow` solves the homogeneous Stokes
equations on the global exterior $\mathbb{R}^2 \setminus \overline{\bigcup_i \Omega^{(i)}}$. -/
theorem isHomogeneousStokesOn_twoBodyFlow_exterior {P M : ℕ}
    {body : Fin P → Set (EuclideanSpace ℝ (Fin 2))} {ν : ℝ}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pη : Fin P → Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ}
    (hφ : ∀ i : Fin P,
      IsHomogeneousStokesOn (closure (body i))ᶜ ν (φ i (μ i)) (pφ i (μ i)))
    (hη : ∀ (i k : Fin P), k ∈ contacts i →
      IsHomogeneousStokesOn (closure (body i ∪ body k))ᶜ ν (η i k (μ i)) (pη i k (μ i))) :
    IsHomogeneousStokesOn (closure (⋃ i : Fin P, body i))ᶜ ν
      (twoBodyFlow contacts φ η μ)
      (fun x ↦ ∑ i : Fin P, (pφ i (μ i) x + ∑ k ∈ contacts i, pη i k (μ i) x)) :=
  isHomogeneousStokesOn_twoBodyFlow isClosed_closure.isOpen_compl
    (fun i ↦ (hφ i).mono (compl_subset_compl.mpr (closure_mono (subset_iUnion body i))))
    (fun i k hk ↦ (hη i k hk).mono (compl_subset_compl.mpr (closure_mono
      (union_subset (subset_iUnion body i) (subset_iUnion body k)))))

/-- Continuous pairwise Dirichlet correction condition: for every coarse vector $\mu$, the pair
correction $\eta_{1,2}[\mu]$ vanishes on boundary $B_1$ and cancels $\phi_1[\mu]$ on boundary
$B_2$. -/
def IsBoundaryPairCorrection {M : ℕ}
    (B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ₁ η₁₂ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)), x ∈ B₁ → η₁₂ μ x = 0) ∧
    (∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)), x ∈ B₂ → η₁₂ μ x = -φ₁ μ x)

/-- Definitional unfolding of `IsBoundaryPairCorrection`. -/
theorem isBoundaryPairCorrection_def {M : ℕ}
    (B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ₁ η₁₂ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryPairCorrection B₁ B₂ φ₁ η₁₂ =
      ((∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)), x ∈ B₁ → η₁₂ μ x = 0) ∧
        (∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
          x ∈ B₂ → η₁₂ μ x = -φ₁ μ x)) := rfl

@[simp, grind =]
theorem isBoundaryPairCorrection_iff {M : ℕ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₁ η₁₂ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))} :
    IsBoundaryPairCorrection B₁ B₂ φ₁ η₁₂ ↔
      (∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)), x ∈ B₁ → η₁₂ μ x = 0) ∧
        (∀ (μ : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
          x ∈ B₂ → η₁₂ μ x = -φ₁ μ x) := Iff.rfl

/-- `IsBoundaryPairCorrection` is equivalent to enforcing zero data on $B_1$ and $-\phi_1[e_{ja}]$
on $B_2$ for each of the $2M$ unit vectors $e_{ja}$. -/
theorem isBoundaryPairCorrection_iff_basis {M : ℕ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₁ η₁₂ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))} :
    IsBoundaryPairCorrection B₁ B₂ φ₁ η₁₂ ↔
      (∀ (ja : Fin M × Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ B₁ → η₁₂ (Pi.single ja (1 : ℝ)) x = 0) ∧
      (∀ (ja : Fin M × Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ B₂ → η₁₂ (Pi.single ja (1 : ℝ)) x = -φ₁ (Pi.single ja (1 : ℝ)) x) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun ja x hx ↦ h₁ (Pi.single ja (1 : ℝ)) x hx,
      fun ja x hx ↦ h₂ (Pi.single ja (1 : ℝ)) x hx⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun μ x hx ↦ ?_, fun μ x hx ↦ ?_⟩
    · rw [pi_eq_sum_single μ, map_sum]; simp [Finset.sum_apply, h₁ _ x hx]
    · conv_lhs => rw [pi_eq_sum_single μ, map_sum]
      conv_rhs => rw [pi_eq_sum_single μ, map_sum]
      simp [Finset.sum_apply, h₂ _ x hx]

/-- Nodal collocation pair correction condition: for every coarse vector $\mu$, $\eta^{(i, k)}[\mu]$
has zero nodal velocity at $X^{(i)}$ and cancels the nodal velocity of $\phi^{(i)}[\mu]$ at
$X^{(k)}$. -/
def IsNodalPairCorrection {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i k : Fin P) : Prop :=
  (∀ μ : Fin M × Fin 2 → ℝ, sampleNodalVel (X i) (η i k μ) = 0) ∧
    (∀ μ : Fin M × Fin 2 → ℝ, sampleNodalVel (X k) (η i k μ) = -sampleNodalVel (X k) (φ i μ))

/-- Definitional unfolding of `IsNodalPairCorrection`. -/
theorem isNodalPairCorrection_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (i k : Fin P) :
    IsNodalPairCorrection X φ η i k =
      ((∀ μ : Fin M × Fin 2 → ℝ, sampleNodalVel (X i) (η i k μ) = 0) ∧
        (∀ μ : Fin M × Fin 2 → ℝ,
          sampleNodalVel (X k) (η i k μ) = -sampleNodalVel (X k) (φ i μ))) := rfl

@[simp, grind =]
theorem isNodalPairCorrection_iff {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} :
    IsNodalPairCorrection X φ η i k ↔
      (∀ μ : Fin M × Fin 2 → ℝ, sampleNodalVel (X i) (η i k μ) = 0) ∧
        (∀ μ : Fin M × Fin 2 → ℝ,
          sampleNodalVel (X k) (η i k μ) = -sampleNodalVel (X k) (φ i μ)) := Iff.rfl

/-- Continuous boundary Dirichlet cancellation on $(B_i, B_k)$ implies nodal collocation
cancellation whenever the coarse nodes $X^{(i)}$ lie on $B_i$ and $X^{(k)}$ lie on $B_k$. -/
theorem isNodalPairCorrection_of_isBoundaryPairCorrection {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {B_i B_k : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P}
    (hXi : ∀ j : Fin M, X i j ∈ B_i) (hXk : ∀ j : Fin M, X k j ∈ B_k)
    (hcorr : IsBoundaryPairCorrection B_i B_k (φ i) (η i k)) :
    IsNodalPairCorrection X φ η i k := by
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · ext ⟨j, a⟩; simp [hcorr.1 μ (X i j) (hXi j)]
  · ext ⟨j, a⟩; simp [hcorr.2 μ (X k j) (hXk j)]

/-- When $M > 0$, a reproducing one-body operator cannot have a self-canceling nodal pair
correction on the same body ($i \ne k$). -/
theorem ne_of_isReproducingOneBody_of_isNodalPairCorrection {P M : ℕ} (hM : 0 < M)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} (hφ : IsReproducingOneBody X φ) (hη : IsNodalPairCorrection X φ η i k) :
    i ≠ k := by
  rintro rfl
  let ja₀ : Fin M × Fin 2 := (⟨0, hM⟩, 0)
  have h1 := congrFun (hη.1 (Pi.single ja₀ (1 : ℝ))) ja₀
  have h2 := congrFun (hη.2 (Pi.single ja₀ (1 : ℝ))) ja₀
  rw [hφ i (Pi.single ja₀ (1 : ℝ)), h1] at h2
  simp [ja₀] at h2

/-- Global $2PM \times 2PM$ two-body collocation matrix assembling `twoBodyBasis` across all
coarse collocation nodes. -/
def twoBodyCollocMatrix {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  oneBodyCollocMatrix X (twoBodyBasis contacts φ η)

/-- Definitional unfolding of `twoBodyCollocMatrix`. -/
theorem twoBodyCollocMatrix_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    twoBodyCollocMatrix X contacts φ η =
      oneBodyCollocMatrix X (twoBodyBasis contacts φ η) := rfl

/-- Applying `twoBodyCollocMatrix` to `stackBodyVecs μ` evaluates `twoBodyFlow` at every coarse
collocation node. -/
theorem twoBodyCollocMatrix_mulVec_apply {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (k : Fin P) (ja : Fin M × Fin 2) :
    (twoBodyCollocMatrix X contacts φ η *ᵥ stackBodyVecs μ) (k, ja) =
      twoBodyFlow contacts φ η μ (X k ja.1) ja.2 :=
  oneBodyCollocMatrix_mulVec_apply X (twoBodyBasis contacts φ η) μ k ja

@[simp, grind =]
theorem twoBodyCollocMatrix_mulVec_stackBodyVecs {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) :
    twoBodyCollocMatrix X contacts φ η *ᵥ stackBodyVecs μ =
      stackBodyVecs (fun k ↦ sampleNodalVel (X k) (twoBodyFlow contacts φ η μ)) :=
  oneBodyCollocMatrix_mulVec_stackBodyVecs X (twoBodyBasis contacts φ η) μ

/-- Equivalence between the $2PM \times 2PM$ two-body collocation system and matching `twoBodyFlow`
to prescribed nodal velocity data `g` across all bodies. -/
theorem twoBodyCollocMatrix_mulVec_eq_stackBodyVecs_iff {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ g : Fin P → Fin M × Fin 2 → ℝ) :
    twoBodyCollocMatrix X contacts φ η *ᵥ stackBodyVecs μ = stackBodyVecs g ↔
      ∀ k : Fin P, sampleNodalVel (X k) (twoBodyFlow contacts φ η μ) = g k :=
  oneBodyCollocMatrix_mulVec_eq_stackBodyVecs_iff X (twoBodyBasis contacts φ η) μ g

/-- **Isolated-pair reproducing theorem for two-body resistance bases.** When bodies $i$ and $k$
have each other as their sole near contact (`contacts i = {k}`, `contacts k = {i}`), `φ` satisfies
`IsReproducingOneBody X φ`, and `η` satisfies nodal pair cancellation in both directions, the pair
bases $\psi^{(i)}$ and $\psi^{(k)}$ reproduce $\mu_1$ on $X^{(i)}$ and $\mu_2$ on $X^{(k)}$ while
vanishing on the opposite body's coarse nodes. -/
theorem isolatedPair_reproducing_twoBodyBasis {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} (hci : contacts i = {k}) (hck : contacts k = {i})
    (hφ : IsReproducingOneBody X φ)
    (hη_ik : IsNodalPairCorrection X φ η i k) (hη_ki : IsNodalPairCorrection X φ η k i)
    (μ₁ μ₂ : Fin M × Fin 2 → ℝ) :
    sampleNodalVel (X i) (twoBodyBasis contacts φ η i μ₁) = μ₁ ∧
      sampleNodalVel (X k) (twoBodyBasis contacts φ η i μ₁) = 0 ∧
      sampleNodalVel (X i) (twoBodyBasis contacts φ η k μ₂) = 0 ∧
      sampleNodalVel (X k) (twoBodyBasis contacts φ η k μ₂) = μ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hci, LinearMap.add_apply, sampleNodalVel_add,
      hφ i μ₁, hη_ik.1 μ₁, add_zero]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hci, LinearMap.add_apply, sampleNodalVel_add,
      hη_ik.2 μ₁, add_neg_cancel]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hck, LinearMap.add_apply, sampleNodalVel_add,
      hη_ki.2 μ₂, add_neg_cancel]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hck, LinearMap.add_apply, sampleNodalVel_add,
      hφ k μ₂, hη_ki.1 μ₂, add_zero]

/-- **Isolated-pair $4M \times 4M$ identity block of `twoBodyCollocMatrix`.** Under mutual
singleton contacts `contacts i = {k}` and `contacts k = {i}` with `IsReproducingOneBody X φ` and
bidirectional `IsNodalPairCorrection`, the $4M \times 4M$ principal submatrix of
`twoBodyCollocMatrix` for the pair $(i, k)$ equals the identity matrix. -/
theorem submatrix_twoBodyCollocMatrix_pair_eq_one {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} (hci : contacts i = {k}) (hck : contacts k = {i})
    (hφ : IsReproducingOneBody X φ)
    (hη_ik : IsNodalPairCorrection X φ η i k) (hη_ki : IsNodalPairCorrection X φ η k i) :
    (twoBodyCollocMatrix X contacts φ η).submatrix
      (Sum.elim (Prod.mk i) (Prod.mk k)) (Sum.elim (Prod.mk i) (Prod.mk k)) = 1 := by
  have hii : (twoBodyCollocMatrix X contacts φ η).submatrix (Prod.mk i) (Prod.mk i) = 1 := by
    apply matrix_eq_of_mulVec_eq; intro v
    rw [twoBodyCollocMatrix_def, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_reproducing_twoBodyBasis hci hck hφ hη_ik hη_ki v 0).1, Matrix.one_mulVec]
  have hki : (twoBodyCollocMatrix X contacts φ η).submatrix (Prod.mk k) (Prod.mk i) = 0 := by
    apply matrix_eq_of_mulVec_eq; intro v
    rw [twoBodyCollocMatrix_def, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_reproducing_twoBodyBasis hci hck hφ hη_ik hη_ki v 0).2.1, Matrix.zero_mulVec]
  have hik_zero : (twoBodyCollocMatrix X contacts φ η).submatrix (Prod.mk i) (Prod.mk k) = 0 := by
    apply matrix_eq_of_mulVec_eq; intro v
    rw [twoBodyCollocMatrix_def, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_reproducing_twoBodyBasis hci hck hφ hη_ik hη_ki 0 v).2.2.1, Matrix.zero_mulVec]
  have hkk : (twoBodyCollocMatrix X contacts φ η).submatrix (Prod.mk k) (Prod.mk k) = 1 := by
    apply matrix_eq_of_mulVec_eq; intro v
    rw [twoBodyCollocMatrix_def, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_reproducing_twoBodyBasis hci hck hφ hη_ik hη_ki 0 v).2.2.2, Matrix.one_mulVec]
  ext (ja | ja) (qb | qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hii ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hik_zero ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hki ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hkk ja) qb

/-- For a two-body system ($P = 2$) with mutual contacts `contacts 0 = {1}` and
`contacts 1 = {0}`, the entire $4M \times 4M$ collocation matrix `twoBodyCollocMatrix` is the
identity matrix. -/
theorem twoBodyCollocMatrix_fin_two_eq_one {M : ℕ}
    {X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)}
    {contacts : Fin 2 → Finset (Fin 2)}
    {φ : Fin 2 → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin 2 → Fin 2 → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    (hc0 : contacts 0 = {1}) (hc1 : contacts 1 = {0})
    (hφ : IsReproducingOneBody X φ)
    (hη01 : IsNodalPairCorrection X φ η 0 1) (hη10 : IsNodalPairCorrection X φ η 1 0) :
    twoBodyCollocMatrix X contacts φ η = 1 := by
  have hpair := submatrix_twoBodyCollocMatrix_pair_eq_one hc0 hc1 hφ hη01 hη10
  ext ⟨a, ja⟩ ⟨b, qb⟩
  fin_cases a <;> fin_cases b
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inl ja)) (Sum.inl qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inl ja)) (Sum.inr qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inr ja)) (Sum.inl qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inr ja)) (Sum.inr qb)

/-- In an isolated two-particle system ($P = 2$), matching `twoBodyFlow` to nodal Dirichlet data
`g` reduces directly to $\mu = g$. -/
theorem twoBodyCollocMatrix_fin_two_mulVec_eq_iff {M : ℕ}
    {X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)}
    {contacts : Fin 2 → Finset (Fin 2)}
    {φ : Fin 2 → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin 2 → Fin 2 → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    (hc0 : contacts 0 = {1}) (hc1 : contacts 1 = {0})
    (hφ : IsReproducingOneBody X φ)
    (hη01 : IsNodalPairCorrection X φ η 0 1) (hη10 : IsNodalPairCorrection X φ η 1 0)
    (μ g : Fin 2 → Fin M × Fin 2 → ℝ) :
    twoBodyCollocMatrix X contacts φ η *ᵥ stackBodyVecs μ = stackBodyVecs g ↔ μ = g := by
  rw [twoBodyCollocMatrix_fin_two_eq_one hc0 hc1 hφ hη01 hη10, Matrix.one_mulVec,
    stackBodyVecs.injective.eq_iff]

end ResistanceTwoBody

end Papers.arxiv_2606_11273
