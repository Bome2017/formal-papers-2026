module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Tight-Binding Spectra of
   Finite Incidence Geometries: From Spatial Localization to $SU(6)$ Flavor Symmetry",
   arXiv:2606.08753 (v1), https://arxiv.org/abs/2606.08753. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Tight-Binding Hamiltonians on Finite Levi Graphs

Shared definitions and general bipartite spectral machinery for `arXiv:2606.08753v1`
(P. Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization
to $SU(6)$ Flavor Symmetry*).

## Main definitions

- `Papers.«arxiv-2606.08753».incidenceMatrix`: the `P × L` point-line incidence matrix of a
  configuration `(P, L)`.
- `Papers.«arxiv-2606.08753».tightBindingMatrix`: the tight-binding Hamiltonian matrix
  `-t • (Configuration.leviGraph P L).adjMatrix K` on `P ⊕ L`.
- `Papers.«arxiv-2606.08753».tightBindingOp`: the corresponding linear operator on `P ⊕ L → K`.
- `Papers.«arxiv-2606.08753».chiralOp`: the bipartite chiral involution `+1` on `P` and `-1`
  on `L`.
- `Papers.«arxiv-2606.08753».pointSubspace`, `Papers.«arxiv-2606.08753».lineSubspace`: the
  subspaces of states supported on `P` or `L`.
- `Papers.«arxiv-2606.08753».innerProd`, `Papers.«arxiv-2606.08753».sqNorm`: the standard
  Hermitian inner product and squared Euclidean norm on `V → ℂ`.

## Main theorems

- `Papers.«arxiv-2606.08753».chiralEigenspaceEquiv`: chiral symmetry pairs `±E` eigenspaces.
- `Papers.«arxiv-2606.08753».bipartitePointLift_mem_eigenspace`,
  `Papers.«arxiv-2606.08753».bipartiteLineLift_mem_eigenspace`: constructing `±E` eigenstates
  on `P ⊕ L` from eigenvectors of `B * Bᵀ` or `Bᵀ * B`.
- `Papers.«arxiv-2606.08753».ker_tightBindingOp_eq_sup`: bipartite decoupling of the `E = 0`
  flat band into point-localized and line-localized zero modes.
- `Papers.«arxiv-2606.08753».spectrum_complete_of_finrank_sum`: general spectral completeness
  and exact eigenspace multiplicity criterion from a dimension-counting lower bound.
- `Papers.«arxiv-2606.08753».not_exists_hamiltonian_cycle_leviGraph`: unequal bipartite Levi
  graphs admit no Hamiltonian cycle.
-/

namespace Papers.arxiv_2606_08753

public section

open scoped Matrix

section IncidenceAndHamiltonian

variable (P L : Type*) [Membership P L]

/-- The `P × L` incidence matrix of a point-line configuration `(P, L)` over `K`. -/
def incidenceMatrix (K : Type*) [Zero K] [One K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] : Matrix P L K :=
  Matrix.of fun p l ↦ if p ∈ l then 1 else 0

lemma incidenceMatrix_def (K : Type*) [Zero K] [One K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] :
    incidenceMatrix P L K = Matrix.of fun p l ↦ if p ∈ l then 1 else 0 := by rfl

@[simp]
lemma incidenceMatrix_apply (K : Type*) [Zero K] [One K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (p : P) (l : L) :
    incidenceMatrix P L K p l = if p ∈ l then 1 else 0 := by rfl

/-- The tight-binding Hamiltonian matrix `-t • A` of the bipartite Levi graph
`Configuration.leviGraph P L` with hopping amplitude `t`. -/
def tightBindingMatrix {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    Matrix (P ⊕ L) (P ⊕ L) K :=
  (-t) • (Configuration.leviGraph P L).adjMatrix K

lemma tightBindingMatrix_def {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    tightBindingMatrix P L t = (-t) • (Configuration.leviGraph P L).adjMatrix K := by rfl

@[simp]
lemma tightBindingMatrix_apply_inl_inl {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) (p₁ p₂ : P) :
    tightBindingMatrix P L t (Sum.inl p₁) (Sum.inl p₂) = 0 := by
  simp [tightBindingMatrix_def, SimpleGraph.adjMatrix_apply,
    Configuration.not_leviGraph_adj_inl_inl]

@[simp]
lemma tightBindingMatrix_apply_inr_inr {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) (l₁ l₂ : L) :
    tightBindingMatrix P L t (Sum.inr l₁) (Sum.inr l₂) = 0 := by
  simp [tightBindingMatrix_def, SimpleGraph.adjMatrix_apply,
    Configuration.not_leviGraph_adj_inr_inr]

@[simp]
lemma tightBindingMatrix_apply_inl_inr {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) (p : P) (l : L) :
    tightBindingMatrix P L t (Sum.inl p) (Sum.inr l) = if p ∈ l then -t else 0 := by
  simp only [tightBindingMatrix_def, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    Configuration.leviGraph_adj_inl_inr, smul_eq_mul]
  split_ifs <;> simp

@[simp]
lemma tightBindingMatrix_apply_inr_inl {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) (l : L) (p : P) :
    tightBindingMatrix P L t (Sum.inr l) (Sum.inl p) = if p ∈ l then -t else 0 := by
  simp only [tightBindingMatrix_def, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    Configuration.leviGraph_adj_inr_inl, smul_eq_mul]
  split_ifs <;> simp

/-- The tight-binding matrix is symmetric over any ring. -/
theorem tightBindingMatrix_isSymm {K : Type*} [Ring K]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    (tightBindingMatrix P L t).IsSymm := by
  ext u v
  cases u <;> cases v <;> simp

/-- Over `ℂ` with a real hopping amplitude `t : ℝ`, the tight-binding matrix is Hermitian. -/
theorem tightBindingMatrix_isHermitian
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : ℝ) :
    (tightBindingMatrix P L (t : ℂ)).IsHermitian := by
  ext u v
  cases u <;> cases v <;> simp [Matrix.conjTranspose_apply] <;> split_ifs <;> simp

/-- The tight-binding Hamiltonian operator acting on the finite Hilbert space `P ⊕ L → K`. -/
def tightBindingOp {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    Module.End K (P ⊕ L → K) :=
  Matrix.toLin' (tightBindingMatrix P L t)

lemma tightBindingOp_def {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    tightBindingOp P L t = Matrix.toLin' (tightBindingMatrix P L t) := by rfl

@[simp]
lemma tightBindingOp_apply_inl {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (p : P) :
    tightBindingOp P L t ψ (Sum.inl p) = -t * ∑ l : L, if p ∈ l then ψ (Sum.inr l) else 0 := by
  simp only [tightBindingOp_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, tightBindingMatrix_apply_inl_inl, tightBindingMatrix_apply_inl_inr,
    zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

@[simp]
lemma tightBindingOp_apply_inr {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (l : L) :
    tightBindingOp P L t ψ (Sum.inr l) = -t * ∑ p : P, if p ∈ l then ψ (Sum.inl p) else 0 := by
  simp only [tightBindingOp_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, tightBindingMatrix_apply_inr_inr, tightBindingMatrix_apply_inr_inl,
    zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Action of `tightBindingOp` on points expressed via `incidenceMatrix`. -/
lemma tightBindingOp_apply_inl_eq_mulVec {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (p : P) :
    tightBindingOp P L t ψ (Sum.inl p) =
      -t * (incidenceMatrix P L K *ᵥ (ψ ∘ Sum.inr)) p := by
  rw [tightBindingOp_apply_inl]
  congr 1
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

/-- Action of `tightBindingOp` on lines expressed via `(incidenceMatrix)ᵀ`. -/
lemma tightBindingOp_apply_inr_eq_mulVec {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (l : L) :
    tightBindingOp P L t ψ (Sum.inr l) =
      -t * ((incidenceMatrix P L K)ᵀ *ᵥ (ψ ∘ Sum.inl)) l := by
  rw [tightBindingOp_apply_inr]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Squared tight-binding operator restricted to the point sublattice equals `t² • (B * Bᵀ)`. -/
theorem sq_tightBindingOp_apply_inl {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (p : P) :
    ((tightBindingOp P L t) ^ 2) ψ (Sum.inl p) =
      t ^ 2 * ((incidenceMatrix P L K * (incidenceMatrix P L K)ᵀ) *ᵥ (ψ ∘ Sum.inl)) p := by
  change tightBindingOp P L t (tightBindingOp P L t ψ) (Sum.inl p) = _
  rw [tightBindingOp_apply_inl_eq_mulVec]
  have hcomp : tightBindingOp P L t ψ ∘ Sum.inr =
      (-t) • ((incidenceMatrix P L K)ᵀ *ᵥ (ψ ∘ Sum.inl)) := by
    ext l
    exact tightBindingOp_apply_inr_eq_mulVec P L t ψ l
  rw [hcomp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
  ring

/-- Squared tight-binding operator restricted to the line sublattice equals `t² • (Bᵀ * B)`. -/
theorem sq_tightBindingOp_apply_inr {K : Type*} [CommRing K] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t : K) (ψ : P ⊕ L → K) (l : L) :
    ((tightBindingOp P L t) ^ 2) ψ (Sum.inr l) =
      t ^ 2 * (((incidenceMatrix P L K)ᵀ * incidenceMatrix P L K) *ᵥ (ψ ∘ Sum.inr)) l := by
  change tightBindingOp P L t (tightBindingOp P L t ψ) (Sum.inr l) = _
  rw [tightBindingOp_apply_inr_eq_mulVec]
  have hcomp : tightBindingOp P L t ψ ∘ Sum.inl =
      (-t) • (incidenceMatrix P L K *ᵥ (ψ ∘ Sum.inr)) := by
    ext p
    exact tightBindingOp_apply_inl_eq_mulVec P L t ψ p
  rw [hcomp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
  ring

end IncidenceAndHamiltonian

section ChiralSymmetry

variable (P L : Type*)

/-- The bipartite chiral symmetry involution acting as `+1` on points and `-1` on lines. -/
def chiralOp (K : Type*) [Ring K] : Module.End K (P ⊕ L → K) where
  toFun ψ := Sum.elim (fun p ↦ ψ (Sum.inl p)) (fun l ↦ -ψ (Sum.inr l))
  map_add' φ ψ := by
    ext u
    cases u with
    | inl p => rfl
    | inr l =>
      simp only [Pi.add_apply, Sum.elim_inr]
      abel
  map_smul' c ψ := by
    ext u; cases u <;> simp

lemma chiralOp_def (K : Type*) [Ring K] (ψ : P ⊕ L → K) :
    chiralOp P L K ψ = Sum.elim (fun p ↦ ψ (Sum.inl p)) (fun l ↦ -ψ (Sum.inr l)) := by rfl

@[simp]
lemma chiralOp_apply_inl (K : Type*) [Ring K] (ψ : P ⊕ L → K) (p : P) :
    chiralOp P L K ψ (Sum.inl p) = ψ (Sum.inl p) := by rfl

@[simp]
lemma chiralOp_apply_inr (K : Type*) [Ring K] (ψ : P ⊕ L → K) (l : L) :
    chiralOp P L K ψ (Sum.inr l) = -ψ (Sum.inr l) := by rfl

@[simp]
lemma chiralOp_chiralOp (K : Type*) [Ring K] (ψ : P ⊕ L → K) :
    chiralOp P L K (chiralOp P L K ψ) = ψ := by
  ext u; cases u <;> simp

/-- `chiralOp` anticommutes with `tightBindingOp`. -/
theorem tightBindingOp_chiralOp [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) (ψ : P ⊕ L → K) :
    tightBindingOp P L t (chiralOp P L K ψ) = -chiralOp P L K (tightBindingOp P L t ψ) := by
  ext u
  cases u with
  | inl p =>
    simp only [tightBindingOp_apply_inl, chiralOp_apply_inr, Pi.neg_apply, chiralOp_apply_inl]
    rw [show (∑ l : L, if p ∈ l then -ψ (Sum.inr l) else 0) =
        -(∑ l : L, if p ∈ l then ψ (Sum.inr l) else 0) by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp]
    ring
  | inr l =>
    simp only [tightBindingOp_apply_inr, chiralOp_apply_inl, Pi.neg_apply, chiralOp_apply_inr,
      neg_neg]

/-- Chiral symmetry maps `E`-eigenvectors to `(-E)`-eigenvectors. -/
theorem chiralOp_mem_eigenspace [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) {ψ : P ⊕ L → K}
    (hψ : ψ ∈ Module.End.eigenspace (tightBindingOp P L t) E) :
    chiralOp P L K ψ ∈ Module.End.eigenspace (tightBindingOp P L t) (-E) := by
  rw [Module.End.mem_eigenspace_iff] at hψ ⊢
  rw [tightBindingOp_chiralOp, hψ, map_smul, neg_smul]

/-- Linear equivalence between the `E` and `(-E)` eigenspaces induced by chiral symmetry. -/
def chiralEigenspaceEquiv [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) :
    Module.End.eigenspace (tightBindingOp P L t) E ≃ₗ[K]
      Module.End.eigenspace (tightBindingOp P L t) (-E) where
  toFun v := ⟨chiralOp P L K v.1, chiralOp_mem_eigenspace P L t E v.2⟩
  map_add' u v := by ext x; simp
  map_smul' c v := by ext x; simp
  invFun v := ⟨chiralOp P L K v.1, by
    simpa using chiralOp_mem_eigenspace P L t (-E) v.2⟩
  left_inv v := by ext x; simp
  right_inv v := by ext x; simp

@[simp]
lemma chiralEigenspaceEquiv_apply [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K)
    (v : Module.End.eigenspace (tightBindingOp P L t) E) :
    (chiralEigenspaceEquiv P L t E v : P ⊕ L → K) = chiralOp P L K v.1 := by rfl

/-- Chiral symmetry forces equal multiplicities for `E` and `-E`. -/
theorem finrank_eigenspace_neg [Membership P L] {K : Type*} [Field K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) :
    Module.finrank K (Module.End.eigenspace (tightBindingOp P L t) (-E)) =
      Module.finrank K (Module.End.eigenspace (tightBindingOp P L t) E) :=
  (chiralEigenspaceEquiv P L t E).finrank_eq.symm

end ChiralSymmetry

section BipartiteLiftAndKernel

variable (P L : Type*)

/-- Lift of a point-sublattice mode `φ : P → K` to a full state on `P ⊕ L` for energy `E ≠ 0`:
`ψ(p) = φ(p)` and `ψ(l) = -(t / E) * ∑_{p ∈ l} φ(p)`. -/
def bipartitePointLift [Membership P L] {K : Type*} [Field K] [Fintype P]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) (φ : P → K) : P ⊕ L → K :=
  Sum.elim φ (-(t / E) • ((incidenceMatrix P L K)ᵀ *ᵥ φ))

lemma bipartitePointLift_def [Membership P L] {K : Type*} [Field K] [Fintype P]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) (φ : P → K) :
    bipartitePointLift P L t E φ =
      Sum.elim φ (-(t / E) • ((incidenceMatrix P L K)ᵀ *ᵥ φ)) := by rfl

@[simp]
lemma bipartitePointLift_apply_inl [Membership P L] {K : Type*} [Field K]
    [Fintype P] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t E : K) (φ : P → K) (p : P) :
    bipartitePointLift P L t E φ (Sum.inl p) = φ p := by rfl

@[simp]
lemma bipartitePointLift_apply_inr [Membership P L] {K : Type*} [Field K]
    [Fintype P] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t E : K) (φ : P → K) (l : L) :
    bipartitePointLift P L t E φ (Sum.inr l) =
      -(t / E) * ∑ p : P, if p ∈ l then φ p else 0 := by
  simp only [bipartitePointLift_def, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- If `(B * Bᵀ) *ᵥ φ = c • φ` and `E² = t² * c` with `E ≠ 0`, then `bipartitePointLift P L t E φ`
is an exact `E`-eigenvector of `tightBindingOp P L t`. -/
theorem bipartitePointLift_mem_eigenspace [Membership P L] {K : Type*} [Field K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    {t E c : K} (hE : E ≠ 0) (hEc : E ^ 2 = t ^ 2 * c) {φ : P → K}
    (hφ : (incidenceMatrix P L K * (incidenceMatrix P L K)ᵀ) *ᵥ φ = c • φ) :
    bipartitePointLift P L t E φ ∈ Module.End.eigenspace (tightBindingOp P L t) E := by
  rw [Module.End.mem_eigenspace_iff]
  ext u
  cases u with
  | inl p =>
    rw [tightBindingOp_apply_inl_eq_mulVec]
    have hcomp : bipartitePointLift P L t E φ ∘ Sum.inr =
        -(t / E) • ((incidenceMatrix P L K)ᵀ *ᵥ φ) := by
      ext l; simp [bipartitePointLift_def]
    rw [hcomp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, hφ,
      Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, bipartitePointLift_apply_inl]
    have h1 : -t * (-(t / E) * (c * φ p)) = (t ^ 2 * c / E) * φ p := by ring
    rw [h1, ← hEc]
    field_simp [hE]
  | inr l =>
    rw [tightBindingOp_apply_inr_eq_mulVec]
    have hcomp : bipartitePointLift P L t E φ ∘ Sum.inl = φ := by
      ext p; simp [bipartitePointLift_def]
    rw [hcomp, Pi.smul_apply, smul_eq_mul]
    simp only [bipartitePointLift_def, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    field_simp [hE]

/-- Lift of a line-sublattice mode `χ : L → K` to a full state on `P ⊕ L` for energy `E ≠ 0`:
`ψ(p) = -(t / E) * ∑_{l ∋ p} χ(l)` and `ψ(l) = χ(l)`. -/
def bipartiteLineLift [Membership P L] {K : Type*} [Field K] [Fintype L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) (χ : L → K) : P ⊕ L → K :=
  Sum.elim (-(t / E) • (incidenceMatrix P L K *ᵥ χ)) χ

lemma bipartiteLineLift_def [Membership P L] {K : Type*} [Field K] [Fintype L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E : K) (χ : L → K) :
    bipartiteLineLift P L t E χ =
      Sum.elim (-(t / E) • (incidenceMatrix P L K *ᵥ χ)) χ := by rfl

@[simp]
lemma bipartiteLineLift_apply_inr [Membership P L] {K : Type*} [Field K]
    [Fintype L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t E : K) (χ : L → K) (l : L) :
    bipartiteLineLift P L t E χ (Sum.inr l) = χ l := by rfl

@[simp]
lemma bipartiteLineLift_apply_inl [Membership P L] {K : Type*} [Field K]
    [Fintype L] [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (t E : K) (χ : L → K) (p : P) :
    bipartiteLineLift P L t E χ (Sum.inl p) =
      -(t / E) * ∑ l : L, if p ∈ l then χ l else 0 := by
  simp only [bipartiteLineLift_def, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, incidenceMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

/-- If `(Bᵀ * B) *ᵥ χ = c • χ` and `E² = t² * c` with `E ≠ 0`, then `bipartiteLineLift P L t E χ`
is an exact `E`-eigenvector of `tightBindingOp P L t`. -/
theorem bipartiteLineLift_mem_eigenspace [Membership P L] {K : Type*} [Field K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    {t E c : K} (hE : E ≠ 0) (hEc : E ^ 2 = t ^ 2 * c) {χ : L → K}
    (hχ : ((incidenceMatrix P L K)ᵀ * incidenceMatrix P L K) *ᵥ χ = c • χ) :
    bipartiteLineLift P L t E χ ∈ Module.End.eigenspace (tightBindingOp P L t) E := by
  rw [Module.End.mem_eigenspace_iff]
  ext u
  cases u with
  | inl p =>
    rw [tightBindingOp_apply_inl_eq_mulVec]
    have hcomp : bipartiteLineLift P L t E χ ∘ Sum.inr = χ := by
      ext l; simp [bipartiteLineLift_def]
    rw [hcomp, Pi.smul_apply, smul_eq_mul]
    simp only [bipartiteLineLift_def, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    field_simp [hE]
  | inr l =>
    rw [tightBindingOp_apply_inr_eq_mulVec]
    have hcomp : bipartiteLineLift P L t E χ ∘ Sum.inl =
        -(t / E) • (incidenceMatrix P L K *ᵥ χ) := by
      ext p; simp [bipartiteLineLift_def]
    rw [hcomp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, hχ,
      Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, bipartiteLineLift_apply_inr]
    have h1 : -t * (-(t / E) * (c * χ l)) = (t ^ 2 * c / E) * χ l := by ring
    rw [h1, ← hEc]
    field_simp [hE]

/-- Subspace of states supported strictly on the point sublattice `P`. -/
def pointSubspace (K : Type*) [Ring K] : Submodule K (P ⊕ L → K) where
  carrier := {ψ | ∀ l : L, ψ (Sum.inr l) = 0}
  add_mem' h₁ h₂ l := by simp [h₁ l, h₂ l]
  zero_mem' l := rfl
  smul_mem' c _ h l := by simp [h l]

@[simp]
lemma mem_pointSubspace_iff (K : Type*) [Ring K] (ψ : P ⊕ L → K) :
    ψ ∈ pointSubspace P L K ↔ ∀ l : L, ψ (Sum.inr l) = 0 := by rfl

/-- Subspace of states supported strictly on the line sublattice `L`. -/
def lineSubspace (K : Type*) [Ring K] : Submodule K (P ⊕ L → K) where
  carrier := {ψ | ∀ p : P, ψ (Sum.inl p) = 0}
  add_mem' h₁ h₂ p := by simp [h₁ p, h₂ p]
  zero_mem' p := rfl
  smul_mem' c _ h p := by simp [h p]

@[simp]
lemma mem_lineSubspace_iff (K : Type*) [Ring K] (ψ : P ⊕ L → K) :
    ψ ∈ lineSubspace P L K ↔ ∀ p : P, ψ (Sum.inl p) = 0 := by rfl

/-- Point-localized and line-localized subspaces are disjoint. -/
theorem disjoint_pointSubspace_lineSubspace (K : Type*) [Ring K] :
    Disjoint (pointSubspace P L K) (lineSubspace P L K) := by
  rw [Submodule.disjoint_def]
  intro ψ hP hL
  ext u
  cases u with
  | inl p => exact hL p
  | inr l => exact hP l

/-- Every state in the zero-energy kernel decouples uniquely into a point-localized zero mode
and a line-localized zero mode. -/
theorem ker_tightBindingOp_eq_sup [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    LinearMap.ker (tightBindingOp P L t) =
      (LinearMap.ker (tightBindingOp P L t) ⊓ pointSubspace P L K) ⊔
      (LinearMap.ker (tightBindingOp P L t) ⊓ lineSubspace P L K) := by
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    let ψP : P ⊕ L → K := Sum.elim (fun p ↦ ψ (Sum.inl p)) (fun _ ↦ 0)
    let ψL : P ⊕ L → K := Sum.elim (fun _ ↦ 0) (fun l ↦ ψ (Sum.inr l))
    have hdecomp : ψ = ψP + ψL := by
      ext u; cases u <;> simp [ψP, ψL]
    rw [hdecomp]
    refine Submodule.add_mem_sup ⟨?_, fun l ↦ rfl⟩ ⟨?_, fun p ↦ rfl⟩
    · change tightBindingOp P L t ψP = 0
      ext u
      cases u with
      | inl p => simp [ψP]
      | inr l =>
        have h0 := congrFun hψ (Sum.inr l)
        simpa [ψP] using h0
    · change tightBindingOp P L t ψL = 0
      ext u
      cases u with
      | inl p =>
        have h0 := congrFun hψ (Sum.inl p)
        simpa [ψL] using h0
      | inr l => simp [ψL]
  · exact sup_le inf_le_left inf_le_left

/-- The `E = 0` eigenspace coincides with `LinearMap.ker (tightBindingOp P L t)`. -/
lemma eigenspace_zero_eq_ker [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    Module.End.eigenspace (tightBindingOp P L t) 0 = LinearMap.ker (tightBindingOp P L t) := by
  ext ψ
  simp

/-- Dimension splitting of the zero-energy flat band into point-localized and line-localized
sectors. -/
theorem finrank_ker_tightBindingOp [Membership P L] {K : Type*} [Field K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : K) :
    Module.finrank K (LinearMap.ker (tightBindingOp P L t)) =
      Module.finrank K ↥(LinearMap.ker (tightBindingOp P L t) ⊓ pointSubspace P L K) +
      Module.finrank K ↥(LinearMap.ker (tightBindingOp P L t) ⊓ lineSubspace P L K) := by
  have hdisj : Disjoint
      (LinearMap.ker (tightBindingOp P L t) ⊓ pointSubspace P L K)
      (LinearMap.ker (tightBindingOp P L t) ⊓ lineSubspace P L K) :=
    (disjoint_pointSubspace_lineSubspace P L K).mono inf_le_right inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (tightBindingOp P L t) ⊓ pointSubspace P L K)
    (LinearMap.ker (tightBindingOp P L t) ⊓ lineSubspace P L K)
  rw [← ker_tightBindingOp_eq_sup P L t, hdisj.eq_bot, finrank_bot, add_zero] at h
  exact h

end BipartiteLiftAndKernel

section InnerProduct

/-- Standard Hermitian inner product `⟨φ | ψ⟩ = ∑ v, conj(φ v) * ψ v` on `V → ℂ`. -/
def innerProd {V : Type*} [Fintype V] (φ ψ : V → ℂ) : ℂ :=
  ∑ v : V, star (φ v) * ψ v

lemma innerProd_def {V : Type*} [Fintype V] (φ ψ : V → ℂ) :
    innerProd φ ψ = ∑ v : V, star (φ v) * ψ v := by rfl

/-- Squared Euclidean norm `‖ψ‖² = ∑ v, ‖ψ v‖²` on `V → ℂ`. -/
noncomputable def sqNorm {V : Type*} [Fintype V] (ψ : V → ℂ) : ℝ :=
  ∑ v : V, ‖ψ v‖ ^ 2

lemma sqNorm_def {V : Type*} [Fintype V] (ψ : V → ℂ) :
    sqNorm ψ = ∑ v : V, ‖ψ v‖ ^ 2 := by rfl

/-- `⟨ψ | ψ⟩ = ‖ψ‖²` as a complex number. -/
theorem innerProd_self_eq_sqNorm {V : Type*} [Fintype V] (ψ : V → ℂ) :
    innerProd ψ ψ = (sqNorm ψ : ℂ) := by
  simp only [innerProd_def, sqNorm_def, Complex.ofReal_sum, Complex.ofReal_pow,
    RCLike.star_def, Complex.conj_mul']

/-- Scaling law `‖c • ψ‖² = ‖c‖² * ‖ψ‖²`. -/
theorem sqNorm_smul {V : Type*} [Fintype V] (c : ℂ) (ψ : V → ℂ) :
    sqNorm (c • ψ) = ‖c‖ ^ 2 * sqNorm ψ := by
  simp only [sqNorm_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- For real hopping amplitude `t : ℝ`, `tightBindingOp P L (t : ℂ)` is self-adjoint with
respect to `innerProd`. -/
theorem innerProd_tightBindingOp_selfAdjoint {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t : ℝ) (φ ψ : P ⊕ L → ℂ) :
    innerProd φ (tightBindingOp P L (t : ℂ) ψ) =
      innerProd (tightBindingOp P L (t : ℂ) φ) ψ := by
  simp only [innerProd_def, Fintype.sum_sum_type, tightBindingOp_apply_inl,
    tightBindingOp_apply_inr, map_mul, map_neg, RCLike.star_def, Complex.conj_ofReal,
    map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [mul_assoc, mul_left_comm, mul_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp [mul_assoc, mul_left_comm, mul_comm]

/-- Eigenvectors of `tightBindingOp P L (t : ℂ)` with distinct real eigenvalues are orthogonal. -/
theorem innerProd_eq_zero_of_ne_eigenvalue {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (t E₁ E₂ : ℝ) (hne : E₁ ≠ E₂)
    {φ ψ : P ⊕ L → ℂ}
    (hφ : tightBindingOp P L (t : ℂ) φ = (E₁ : ℂ) • φ)
    (hψ : tightBindingOp P L (t : ℂ) ψ = (E₂ : ℂ) • ψ) :
    innerProd φ ψ = 0 := by
  have h1 := innerProd_tightBindingOp_selfAdjoint t φ ψ
  rw [hφ, hψ] at h1
  have hL : innerProd φ ((E₂ : ℂ) • ψ) = (E₂ : ℂ) * innerProd φ ψ := by
    simp only [innerProd_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hR : innerProd ((E₁ : ℂ) • φ) ψ = (E₁ : ℂ) * innerProd φ ψ := by
    simp only [innerProd_def, Pi.smul_apply, smul_eq_mul, map_mul, RCLike.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hL, hR] at h1
  have hsub : ((E₂ : ℂ) - (E₁ : ℂ)) * innerProd φ ψ = 0 := by
    linear_combination h1
  have hneC : (E₂ : ℂ) - (E₁ : ℂ) ≠ 0 := by
    intro h
    apply hne
    exact Complex.ofReal_injective (sub_eq_zero.mp h).symm
  exact (mul_eq_zero.mp hsub).resolve_left hneC

end InnerProduct

section SpectralCompleteness

/-- General spectral completeness and exact multiplicity theorem: given an injective family of
candidate eigenvalues `μ : ι → K` and subspaces `W i ≤ eigenspace T (μ i)` whose dimensions
sum to at least `Fintype.card V`, every `W i` equals the full eigenspace `eigenspace T (μ i)`,
the eigenspaces span the entire space `V → K`, and `T` has no other eigenvalues. -/
theorem spectrum_complete_of_finrank_sum {K V ι : Type*} [Field K] [Fintype V] [Fintype ι]
    {T : Module.End K (V → K)} {μ : ι → K} (hμ : Function.Injective μ)
    {W : ι → Submodule K (V → K)}
    (hW : ∀ i, W i ≤ Module.End.eigenspace T (μ i))
    (hcard : Fintype.card V ≤ ∑ i : ι, Module.finrank K (W i)) :
    (∀ i, W i = Module.End.eigenspace T (μ i)) ∧
    (⨆ i : ι, Module.End.eigenspace T (μ i)) = ⊤ ∧
    (∀ lam : K, Module.End.HasEigenvalue T lam ↔ ∃ i, lam = μ i ∧ W i ≠ ⊥) := by
  have hind : iSupIndep fun i : ι ↦ Module.End.eigenspace T (μ i) :=
    (Module.End.eigenspaces_iSupIndep T).comp hμ
  have hsum_le : ∑ i : ι, Module.finrank K (Module.End.eigenspace T (μ i)) ≤ Fintype.card V := by
    have h1 := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind
    have h2 : Module.finrank K ↥(⨆ i : ι, Module.End.eigenspace T (μ i)) ≤
        Module.finrank K (V → K) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  have hle_each : ∀ i : ι, Module.finrank K (W i) ≤
      Module.finrank K (Module.End.eigenspace T (μ i)) :=
    fun i ↦ Submodule.finrank_mono (hW i)
  have hsum_W_le : ∑ i : ι, Module.finrank K (W i) ≤
      ∑ i : ι, Module.finrank K (Module.End.eigenspace T (μ i)) :=
    Finset.sum_le_sum fun i _ ↦ hle_each i
  have hsum_eq : ∑ i : ι, Module.finrank K (W i) =
      ∑ i : ι, Module.finrank K (Module.End.eigenspace T (μ i)) := by omega
  have heq_finrank : ∀ i : ι, Module.finrank K (W i) =
      Module.finrank K (Module.End.eigenspace T (μ i)) := by
    intro i
    by_contra hne
    have hlt : Module.finrank K (W i) < Module.finrank K (Module.End.eigenspace T (μ i)) :=
      lt_of_le_of_ne (hle_each i) hne
    have hstrict : ∑ j : ι, Module.finrank K (W j) <
        ∑ j : ι, Module.finrank K (Module.End.eigenspace T (μ j)) :=
      Finset.sum_lt_sum (fun j _ ↦ hle_each j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have heq_sub : ∀ i : ι, W i = Module.End.eigenspace T (μ i) := fun i ↦
    Submodule.eq_of_le_of_finrank_eq (hW i) (heq_finrank i)
  have htop : (⨆ i : ι, Module.End.eigenspace T (μ i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind, Module.finrank_fintype_fun_eq_card]
    omega
  refine ⟨heq_sub, htop, ?_⟩
  intro lam
  constructor
  · intro hlam
    rw [Module.End.hasEigenvalue_iff] at hlam
    by_contra hnot
    push Not at hnot
    have hdisj : Disjoint (Module.End.eigenspace T lam)
        (⨆ i : ι, Module.End.eigenspace T (μ i)) := by
      have hsub : (⨆ i : ι, Module.End.eigenspace T (μ i)) ≤
          ⨆ (e : K) (_ : e ≠ lam), Module.End.eigenspace T e := by
        refine iSup_le fun i ↦ ?_
        by_cases hμi : μ i = lam
        · have hbot : Module.End.eigenspace T (μ i) = ⊥ := by
            rw [← heq_sub i]
            exact hnot i hμi.symm
          rw [hbot]
          exact bot_le
        · exact le_iSup₂_of_le (μ i) hμi le_rfl
      have hdisj0 : Disjoint (Module.End.eigenspace T lam)
          (⨆ (e : K) (_ : e ≠ lam), Module.End.eigenspace T e) :=
        Module.End.eigenspaces_iSupIndep T lam
      exact hdisj0.mono_right hsub
    rw [htop, disjoint_top] at hdisj
    exact hlam hdisj
  · rintro ⟨i, rfl, hne⟩
    rw [Module.End.hasEigenvalue_iff, ← heq_sub i]
    exact hne

end SpectralCompleteness

section GraphEquivarianceAndBipartiteCycles

/-- A graph automorphism of `Configuration.leviGraph P L` induces a linear operator on
`P ⊕ L → K` by precomposition with `σ.symm`. -/
def leviPermOp {P L : Type*} [Membership P L] {K : Type*} [CommRing K]
    (σ : Configuration.leviGraph P L ≃g Configuration.leviGraph P L) :
    Module.End K (P ⊕ L → K) where
  toFun ψ u := ψ (σ.symm u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma leviPermOp_apply {P L : Type*} [Membership P L] {K : Type*} [CommRing K]
    (σ : Configuration.leviGraph P L ≃g Configuration.leviGraph P L)
    (ψ : P ⊕ L → K) (u : P ⊕ L) :
    leviPermOp σ ψ u = ψ (σ.symm u) := by rfl

/-- Any graph automorphism of `Configuration.leviGraph P L` commutes with `tightBindingOp`. -/
theorem tightBindingOp_comm_leviPermOp {P L : Type*} [Membership P L] {K : Type*} [CommRing K]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (σ : Configuration.leviGraph P L ≃g Configuration.leviGraph P L) (t : K) (ψ : P ⊕ L → K) :
    tightBindingOp P L t (leviPermOp σ ψ) = leviPermOp σ (tightBindingOp P L t ψ) := by
  ext u
  simp only [tightBindingOp_def, tightBindingMatrix_def, leviPermOp_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  rw [← Equiv.sum_comp σ.toEquiv]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hadj : (Configuration.leviGraph P L).Adj u (σ v) ↔
      (Configuration.leviGraph P L).Adj (σ.symm u) v := by
    simpa using (σ.map_rel_iff (a := σ.symm u) (b := v))
  simp [hadj]

/-- No bipartite Levi graph with unequal parts (`Fintype.card P ≠ Fintype.card L`) admits a
Hamiltonian cycle (a closed cycle visiting every vertex of `P ⊕ L` once). -/
theorem not_exists_hamiltonian_cycle_leviGraph {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (hne : Fintype.card P ≠ Fintype.card L) :
    ¬ ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
      w.IsCycle ∧ w.support.tail.toFinset = Finset.univ := by
  rintro ⟨u, w, hcyc, hcov⟩
  have hbal : ∀ {a b : P ⊕ L} (p : (Configuration.leviGraph P L).Walk a b),
      (p.support.tail.countP Sum.isLeft : ℤ) - (p.support.tail.countP Sum.isRight : ℤ) =
        (if b.isLeft then 1 else 0) - (if a.isLeft then 1 else 0) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hq : q.support = y :: q.support.tail := by
        cases q <;> rfl
      rw [hq, List.countP_cons, List.countP_cons]
      cases x <;> cases y
      · exact absurd hxy Configuration.not_leviGraph_adj_inl_inl
      · simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
          ↓reduceIte] at ih ⊢
        omega
      · simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Bool.false_eq_true,
          ↓reduceIte] at ih ⊢
        omega
      · exact absurd hxy Configuration.not_leviGraph_adj_inr_inr
  have hw0 := hbal w
  simp only [sub_self] at hw0
  have hnodup : w.support.tail.Nodup := hcyc.support_nodup
  have hcount_left : w.support.tail.countP Sum.isLeft = Fintype.card P := by
    rw [List.countP_eq_length_filter]
    have hcard : (w.support.tail.filter Sum.isLeft).length =
        (w.support.tail.toFinset.filter (fun v ↦ v.isLeft)).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1
      ext v
      simp
    rw [hcard, hcov]
    have heq : (Finset.univ.filter fun v : P ⊕ L ↦ v.isLeft) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext v; cases v <;> simp
    rw [heq, Finset.card_map, Finset.card_univ]
  have hcount_right : w.support.tail.countP Sum.isRight = Fintype.card L := by
    rw [List.countP_eq_length_filter]
    have hcard : (w.support.tail.filter Sum.isRight).length =
        (w.support.tail.toFinset.filter (fun v ↦ v.isRight)).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1
      ext v
      simp
    rw [hcard, hcov]
    have heq : (Finset.univ.filter fun v : P ⊕ L ↦ v.isRight) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v; cases v <;> simp
    rw [heq, Finset.card_map, Finset.card_univ]
  rw [hcount_left, hcount_right] at hw0
  exact hne (Int.ofNat.inj (sub_eq_zero.mp hw0))

end GraphEquivarianceAndBipartiteCycles

end

end Papers.arxiv_2606_08753
