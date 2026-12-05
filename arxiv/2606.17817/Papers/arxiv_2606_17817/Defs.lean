module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Hypergraph Seidel Matrices, Spectra, and Seidel Energy Preliminaries

This module formalizes Section 2 (*Preliminaries*, `DM.tex` lines 153–196) together with the
foundational uniformity, linearity, isomorphism, and simple-graph Seidel bridges of *Characterizing
uniform hypergraphs via Seidel matrix and Seidel energy* by Alexander Guterman and Shib Sankar Saha
(`arXiv:2606.17817v1`, `DM.tex`) under standard Lean axioms.

## Main declarations

- **Set-based hypergraph Seidel definitions (`Hypergraph V`)**:
  `IsSimpleHypergraph` (`isSimpleHypergraph_def`, `isSimpleHypergraph_iff`,
  `IsSimpleHypergraph.of_isUniform`), `pairEdges`, `pairCodegree`, `hypergraphAdjMatrix`,
  `hypergraphSeidelMatrix`, `hypergraphSeidelEigenvalues`, `hypergraphSeidelSpec`,
  `hypergraphSeidelEnergy`.
- **Uniform hypergraph Seidel API (`TauCeti.UniformHypergraph k V`)**:
  `IsLinearUniform` (`isLinearUniform_def`, `isLinearUniform_iff`,
  `isLinearUniform_iff_card_inter_le_one`, `isLinearUniform_iff_codegree_le_one`,
  `isLinearUniform_iff_simple_and_card_inter_le_one`), `isSimpleHypergraph_toHypergraph`,
  `pairCodegree_toHypergraph`, `uniformAdjMatrix`, `seidelMatrix`, `seidelEigenvalues`,
  `seidelSpec`, `seidelEnergy`, `codegree_image_eq_of_iso`, `reindex_seidelMatrix_of_iso`,
  `charpoly_seidelMatrix_eq_of_iso`, `seidelSpec_eq_of_iso`, `seidelEnergy_eq_of_iso`.
- **Simple-graph (`k = 2`) Seidel bridges (`SimpleGraph V`)**:
  `uniformAdjMatrix_toUniformHypergraph`, `seidelMatrix_toUniformHypergraph`, `graphSeidelEnergy`,
  `graphSeidelEnergy_top`, `graphSeidelEnergy_eq_of_iso`.

## Source correspondence

- Section 2 (`DM.tex`, lines 153–196) & Definition 3.2 (`\label{D:linear}`, lines 253–255):
  `IsSimpleHypergraph`, `pairEdges`, `pairCodegree`, `hypergraphAdjMatrix`,
  `hypergraphSeidelMatrix`, `hypergraphSeidelEigenvalues`, `hypergraphSeidelSpec`,
  `hypergraphSeidelEnergy`, `IsLinearUniform`, `uniformAdjMatrix`, `seidelMatrix`,
  `seidelEigenvalues`, `seidelSpec`, `seidelEnergy`, `seidelMatrix_toUniformHypergraph`,
  `graphSeidelEnergy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_17817

open Finset TauCeti
open scoped Matrix Polynomial Hypergraph

/-! ### 1. Set-Based Hypergraphs (`Hypergraph V`) -/

section HypergraphPrelims

variable {V : Type*}

/-- A set-based hypergraph `H` is *simple* if it contains no singleton hyperedge (`e.ncard ≠ 1`) and
its hyperedge family `E(H)` is a Sperner antichain under inclusion. -/
def IsSimpleHypergraph (H : Hypergraph V) : Prop :=
  (∀ e ∈ E(H), e.ncard ≠ 1) ∧ IsAntichain (· ⊆ ·) E(H)

theorem isSimpleHypergraph_def (H : Hypergraph V) :
    IsSimpleHypergraph H ↔ (∀ e ∈ E(H), e.ncard ≠ 1) ∧ IsAntichain (· ⊆ ·) E(H) := by rfl

@[simp, grind =]
theorem isSimpleHypergraph_iff {H : Hypergraph V} :
    IsSimpleHypergraph H ↔ (∀ e ∈ E(H), e.ncard ≠ 1) ∧ IsAntichain (· ⊆ ·) E(H) := by rfl

/-- Every `r`-uniform hypergraph with `2 ≤ r` is simple. -/
theorem IsSimpleHypergraph.of_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hr : 2 ≤ r) : IsSimpleHypergraph H := by
  rw [isSimpleHypergraph_iff]
  refine ⟨fun e he ↦ by rw [hu.ncard_eq he]; omega, fun e₁ he₁ e₂ he₂ hne hsub ↦ hne ?_⟩
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂])
    (hu.finite_of_mem he₂)

/-- The set $E_{ij} = \{e \in E(H) : i \in e \wedge j \in e\}$ of hyperedges of `H` containing both
vertices `i` and `j`. -/
def pairEdges (H : Hypergraph V) (i j : V) : Set (Set V) :=
  {e ∈ E(H) | i ∈ e ∧ j ∈ e}

theorem pairEdges_def (H : Hypergraph V) (i j : V) :
    pairEdges H i j = {e ∈ E(H) | i ∈ e ∧ j ∈ e} := by rfl

@[simp, grind =]
theorem mem_pairEdges_iff {H : Hypergraph V} {i j : V} {e : Set V} :
    e ∈ pairEdges H i j ↔ e ∈ E(H) ∧ i ∈ e ∧ j ∈ e := by rfl

/-- Symmetry of `pairEdges` in its two vertex arguments. -/
theorem pairEdges_comm (H : Hypergraph V) (i j : V) :
    pairEdges H i j = pairEdges H j i := by
  ext e
  simp only [mem_pairEdges_iff, and_congr_right_iff]
  intro _
  exact and_comm

@[simp]
theorem pairEdges_self (H : Hypergraph V) (i : V) : pairEdges H i i = H.incEdges i := by
  ext e
  simp [Hypergraph.mem_incEdges_iff]

/-- The *pair co-degree* $c_{ij} = |E_{ij}|$ of vertices `i` and `j` in `H`, given by the natural
cardinality `(pairEdges H i j).ncard`. -/
noncomputable def pairCodegree (H : Hypergraph V) (i j : V) : ℕ :=
  (pairEdges H i j).ncard

theorem pairCodegree_def (H : Hypergraph V) (i j : V) :
    pairCodegree H i j = (pairEdges H i j).ncard := by rfl

/-- Symmetry of the pair co-degree: $c_{ij} = c_{ji}$. -/
theorem pairCodegree_comm (H : Hypergraph V) (i j : V) :
    pairCodegree H i j = pairCodegree H j i := by
  rw [pairCodegree_def, pairCodegree_def, pairEdges_comm]

@[simp]
theorem pairCodegree_self (H : Hypergraph V) (i : V) : pairCodegree H i i = H.degree i := by
  rw [pairCodegree_def, pairEdges_self, Hypergraph.degree_def]

end HypergraphPrelims

section HypergraphMatrices

variable {V : Type*} [DecidableEq V]

/-- The *codegree adjacency matrix* $\mathcal{A}(\mathcal{H})$ of a set-based hypergraph `H` over a
semiring `R`, with zero diagonal and off-diagonal `(i, j)`-entry `(pairCodegree H i j : R)`. -/
noncomputable def hypergraphAdjMatrix (H : Hypergraph V) (R : Type*) [Semiring R] :
    Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then 0 else (pairCodegree H i j : R)

theorem hypergraphAdjMatrix_def (H : Hypergraph V) (R : Type*) [Semiring R] :
    hypergraphAdjMatrix H R =
      Matrix.of fun i j ↦ if i = j then 0 else (pairCodegree H i j : R) := by rfl

@[simp, grind =]
theorem hypergraphAdjMatrix_apply (H : Hypergraph V) (R : Type*) [Semiring R] (i j : V) :
    hypergraphAdjMatrix H R i j = if i = j then 0 else (pairCodegree H i j : R) := by rfl

theorem hypergraphAdjMatrix_apply_self (H : Hypergraph V) (R : Type*) [Semiring R] (i : V) :
    hypergraphAdjMatrix H R i i = 0 := by simp

theorem hypergraphAdjMatrix_apply_ne (H : Hypergraph V) (R : Type*) [Semiring R] {i j : V}
    (hij : i ≠ j) : hypergraphAdjMatrix H R i j = (pairCodegree H i j : R) := by simp [hij]

/-- The codegree adjacency matrix of a hypergraph is symmetric. -/
theorem isSymm_hypergraphAdjMatrix (H : Hypergraph V) (R : Type*) [Semiring R] :
    (hypergraphAdjMatrix H R).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm, pairCodegree_comm]

/-- The *Seidel matrix* $\mathcal{S}(\mathcal{H}) = J - I - 2\mathcal{A}(\mathcal{H})$ of a
set-based hypergraph `H` over a ring `R`. -/
noncomputable def hypergraphSeidelMatrix (H : Hypergraph V) (R : Type*) [Ring R] :
    Matrix V V R :=
  AssociationScheme.allOnes V R - 1 - (2 : R) • hypergraphAdjMatrix H R

theorem hypergraphSeidelMatrix_def (H : Hypergraph V) (R : Type*) [Ring R] :
    hypergraphSeidelMatrix H R =
      AssociationScheme.allOnes V R - 1 - (2 : R) • hypergraphAdjMatrix H R := by rfl

@[simp, grind =]
theorem hypergraphSeidelMatrix_apply (H : Hypergraph V) (R : Type*) [Ring R] (i j : V) :
    hypergraphSeidelMatrix H R i j = if i = j then 0 else 1 - 2 * (pairCodegree H i j : R) := by
  simp only [hypergraphSeidelMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    AssociationScheme.allOnes_apply, hypergraphAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij]

theorem hypergraphSeidelMatrix_apply_self (H : Hypergraph V) (R : Type*) [Ring R] (i : V) :
    hypergraphSeidelMatrix H R i i = 0 := by simp

theorem hypergraphSeidelMatrix_apply_ne (H : Hypergraph V) (R : Type*) [Ring R] {i j : V}
    (hij : i ≠ j) :
    hypergraphSeidelMatrix H R i j = 1 - 2 * (pairCodegree H i j : R) := by simp [hij]

/-- The Seidel matrix of a hypergraph is symmetric over any ring `R`. -/
theorem isSymm_hypergraphSeidelMatrix (H : Hypergraph V) (R : Type*) [Ring R] :
    (hypergraphSeidelMatrix H R).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm, pairCodegree_comm]

/-- Over `ℝ`, the Seidel matrix of a hypergraph is Hermitian. -/
theorem isHermitian_hypergraphSeidelMatrix_real (H : Hypergraph V) :
    (hypergraphSeidelMatrix H ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hypergraphSeidelMatrix H ℝ)

end HypergraphMatrices

section HypergraphSpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sorted real *Seidel eigenvalues* $\rho_1(\mathcal{H}) \ge \dots \ge \rho_n(\mathcal{H})$ of
a finite hypergraph `H`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def hypergraphSeidelEigenvalues (H : Hypergraph V) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_hypergraphSeidelMatrix_real H).eigenvalues₀

theorem hypergraphSeidelEigenvalues_def (H : Hypergraph V) :
    hypergraphSeidelEigenvalues H =
      (isHermitian_hypergraphSeidelMatrix_real H).eigenvalues₀ := by rfl

/-- The *Seidel spectrum* $\mathrm{Spec}(\mathcal{S}(\mathcal{H}))$ of a finite hypergraph `H`, as
the multiset of real roots of `(hypergraphSeidelMatrix H ℝ).charpoly`. -/
noncomputable def hypergraphSeidelSpec (H : Hypergraph V) : Multiset ℝ :=
  (hypergraphSeidelMatrix H ℝ).charpoly.roots

theorem hypergraphSeidelSpec_def (H : Hypergraph V) :
    hypergraphSeidelSpec H = (hypergraphSeidelMatrix H ℝ).charpoly.roots := by rfl

/-- `hypergraphSeidelSpec H` coincides with the multiset image of `hypergraphSeidelEigenvalues H`
across `Fin (Fintype.card V)`. -/
theorem hypergraphSeidelSpec_eq_map_eigenvalues (H : Hypergraph V) :
    hypergraphSeidelSpec H = Multiset.map (hypergraphSeidelEigenvalues H) Finset.univ.val := by
  rw [hypergraphSeidelSpec_def,
    (isHermitian_hypergraphSeidelMatrix_real H).roots_charpoly_eq_eigenvalues,
    hypergraphSeidelEigenvalues_def]
  let e : Fin (Fintype.card V) ≃ V :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have huniv : (Finset.univ : Finset V).val =
      Multiset.map e (Finset.univ : Finset (Fin (Fintype.card V))).val :=
    congrArg Finset.val (Finset.map_univ_equiv e).symm
  rw [huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦
    (isHermitian_hypergraphSeidelMatrix_real H).eigenvalues_apply_equivOfCardEq i

@[simp]
theorem card_hypergraphSeidelSpec (H : Hypergraph V) :
    (hypergraphSeidelSpec H).card = Fintype.card V := by
  rw [hypergraphSeidelSpec_eq_map_eigenvalues, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]

/-- The *Seidel energy* $\mathcal{E}(\mathcal{S}(\mathcal{H})) = \sum_{i=1}^n |\rho_i(\mathcal{H})|$
of a finite set-based hypergraph `H`. -/
noncomputable def hypergraphSeidelEnergy (H : Hypergraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V), |hypergraphSeidelEigenvalues H i|

theorem hypergraphSeidelEnergy_def (H : Hypergraph V) :
    hypergraphSeidelEnergy H =
      ∑ i : Fin (Fintype.card V), |hypergraphSeidelEigenvalues H i| := by rfl

/-- The Seidel energy of any finite hypergraph is nonnegative. -/
theorem hypergraphSeidelEnergy_nonneg (H : Hypergraph V) : 0 ≤ hypergraphSeidelEnergy H := by
  rw [hypergraphSeidelEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `hypergraphSeidelEnergy H` coincides with `Matrix.IsHermitian.energy` of
`hypergraphSeidelMatrix H ℝ`. -/
theorem hypergraphSeidelEnergy_eq_isHermitian_energy (H : Hypergraph V) :
    hypergraphSeidelEnergy H = (isHermitian_hypergraphSeidelMatrix_real H).energy := by
  rw [hypergraphSeidelEnergy_def, hypergraphSeidelEigenvalues_def,
    (isHermitian_hypergraphSeidelMatrix_real H).energy_eq_sum_eigenvalues₀]

/-- `hypergraphSeidelEnergy H` coincides with `Matrix.charpolyEnergy` of
`hypergraphSeidelMatrix H ℝ`. -/
theorem hypergraphSeidelEnergy_eq_charpolyEnergy (H : Hypergraph V) :
    hypergraphSeidelEnergy H = (hypergraphSeidelMatrix H ℝ).charpolyEnergy := by
  rw [hypergraphSeidelEnergy_eq_isHermitian_energy,
    (isHermitian_hypergraphSeidelMatrix_real H).energy_eq_charpolyEnergy]

/-- `hypergraphSeidelEnergy H` equals the sum of absolute values across `hypergraphSeidelSpec H`. -/
theorem hypergraphSeidelEnergy_eq_sum_abs_spec (H : Hypergraph V) :
    hypergraphSeidelEnergy H = ((hypergraphSeidelSpec H).map abs).sum := by
  rw [hypergraphSeidelEnergy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hypergraphSeidelSpec_def]

/-- `hypergraphSeidelEnergy H` coincides with `Matrix.nuclearNorm` of
`hypergraphSeidelMatrix H ℝ`. -/
theorem hypergraphSeidelEnergy_eq_nuclearNorm (H : Hypergraph V) :
    hypergraphSeidelEnergy H = Matrix.nuclearNorm (hypergraphSeidelMatrix H ℝ) := by
  rw [hypergraphSeidelEnergy_eq_isHermitian_energy, Matrix.IsHermitian.energy_def,
    (isSymm_hypergraphSeidelMatrix H ℝ).nuclearNorm_eq_sum_abs_eigenvalues]

end HypergraphSpectrumAndEnergy

/-! ### 2. Uniform Hypergraphs (`TauCeti.UniformHypergraph k V`) -/

section UniformHypergraphPrelims

variable {k : ℕ} {V : Type*}

/-- A `k`-uniform hypergraph `H` is *linear* if any two distinct hyperedges intersect in at most one
vertex (equivalently, `H.toHypergraph.IsLinear`). -/
def IsLinearUniform (H : UniformHypergraph k V) : Prop :=
  H.toHypergraph.IsLinear

theorem isLinearUniform_def (H : UniformHypergraph k V) :
    IsLinearUniform H ↔ H.toHypergraph.IsLinear := by rfl

@[simp, grind =]
theorem isLinearUniform_iff {H : UniformHypergraph k V} :
    IsLinearUniform H ↔ H.toHypergraph.IsLinear := by rfl

/-- Every `k`-uniform hypergraph with `2 ≤ k` has a simple underlying `Hypergraph`. -/
theorem isSimpleHypergraph_toHypergraph (H : UniformHypergraph k V) (hk : 2 ≤ k) :
    IsSimpleHypergraph H.toHypergraph :=
  IsSimpleHypergraph.of_isUniform H.isUniform_toHypergraph hk

/-- A `k`-uniform hypergraph `H` is linear if and only if `#(e₁ ∩ e₂) ≤ 1` for all distinct
`e₁, e₂ ∈ H.edges`. -/
theorem isLinearUniform_iff_card_inter_le_one [DecidableEq V] {H : UniformHypergraph k V} :
    IsLinearUniform H ↔ ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 := by
  rw [isLinearUniform_def, Hypergraph.isLinear_def, UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    have hsub : ((e₁ ∩ e₂ : Finset V) : Set V).Subsingleton := by
      rw [Finset.coe_inter]
      exact h ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ (fun hEq ↦ hne (Finset.coe_injective hEq))
    exact Finset.card_le_one.mpr fun x hx y hy ↦ hsub hx hy
  · rintro h _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
    have hcard := h e₁ he₁ e₂ he₂ (fun hEq ↦ hne (hEq ▸ rfl))
    exact Finset.card_le_one.mp hcard x (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
      y (Finset.mem_inter.mpr ⟨hy₁, hy₂⟩)

/-- For `2 ≤ k`, `IsLinearUniform H` is equivalent to simplicity of `H.toHypergraph` together with
`#(e₁ ∩ e₂) ≤ 1` for all distinct `e₁, e₂ ∈ H.edges`. -/
theorem isLinearUniform_iff_simple_and_card_inter_le_one [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) :
    IsLinearUniform H ↔
      IsSimpleHypergraph H.toHypergraph ∧
        ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 :=
  ⟨fun h ↦ ⟨isSimpleHypergraph_toHypergraph H hk, isLinearUniform_iff_card_inter_le_one.mp h⟩,
    fun h ↦ isLinearUniform_iff_card_inter_le_one.mpr h.2⟩

/-- A `k`-uniform hypergraph `H` is linear if and only if every pair of distinct vertices `i ≠ j`
has pair co-degree `H.codegree {i, j} ≤ 1`. -/
theorem isLinearUniform_iff_codegree_le_one [DecidableEq V] {H : UniformHypergraph k V} :
    IsLinearUniform H ↔ ∀ i j : V, i ≠ j → H.codegree {i, j} ≤ 1 := by
  rw [isLinearUniform_iff_card_inter_le_one]
  constructor
  · intro h i j hij
    rw [UniformHypergraph.codegree_def, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    by_contra hne
    have h2 : 2 ≤ #(e₁ ∩ e₂) := by
      simpa [Finset.card_pair hij] using Finset.card_le_card (Finset.subset_inter he₁.2 he₂.2)
    have h1 := h e₁ he₁.1 e₂ he₂.1 hne
    omega
  · intro h e₁ he₁ e₂ he₂ hne
    by_contra hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < #(e₁ ∩ e₂) by omega)
    rw [Finset.mem_inter] at hi hj
    have hmem₁ : e₁ ∈ H.edges.filter ({i, j} ⊆ ·) :=
      Finset.mem_filter.mpr ⟨he₁, Finset.insert_subset_iff.mpr ⟨hi.1, by simp [hj.1]⟩⟩
    have hmem₂ : e₂ ∈ H.edges.filter ({i, j} ⊆ ·) :=
      Finset.mem_filter.mpr ⟨he₂, Finset.insert_subset_iff.mpr ⟨hi.2, by simp [hj.2]⟩⟩
    have h2 : 2 ≤ H.codegree {i, j} := by
      rw [UniformHypergraph.codegree_def]
      exact Finset.one_lt_card.mpr ⟨e₁, hmem₁, e₂, hmem₂, hne⟩
    have h1 := h i j hij
    omega

/-- The set-based pair co-degree on `H.toHypergraph` agrees with `H.codegree {i, j}`. -/
@[simp, grind =]
theorem pairCodegree_toHypergraph [DecidableEq V] (H : UniformHypergraph k V) (i j : V) :
    pairCodegree H.toHypergraph i j = H.codegree {i, j} := by
  have heq : pairEdges H.toHypergraph i j =
      (fun f : Finset V ↦ (f : Set V)) ''
        ((H.edges.filter ({i, j} ⊆ ·) : Finset (Finset V)) : Set (Finset V)) := by
    ext e
    simp only [mem_pairEdges_iff, UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f, hf, rfl⟩, hi, hj⟩; exact ⟨f, ⟨hf, hi, hj⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hi, hj⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hi, hj⟩
  rw [pairCodegree_def, UniformHypergraph.codegree_def, heq,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

end UniformHypergraphPrelims

section UniformMatricesAndEnergy

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The computable *codegree adjacency matrix* $\mathcal{A}(\mathcal{H})$ of a `k`-uniform
hypergraph `H` over a semiring `R`. -/
def uniformAdjMatrix (H : UniformHypergraph k V) (R : Type*) [Semiring R] : Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then 0 else (H.codegree {i, j} : R)

theorem uniformAdjMatrix_def (H : UniformHypergraph k V) (R : Type*) [Semiring R] :
    uniformAdjMatrix H R =
      Matrix.of fun i j ↦ if i = j then 0 else (H.codegree {i, j} : R) := by rfl

@[simp, grind =]
theorem uniformAdjMatrix_apply (H : UniformHypergraph k V) (R : Type*) [Semiring R] (i j : V) :
    uniformAdjMatrix H R i j = if i = j then 0 else (H.codegree {i, j} : R) := by rfl

theorem uniformAdjMatrix_apply_self (H : UniformHypergraph k V) (R : Type*) [Semiring R] (i : V) :
    uniformAdjMatrix H R i i = 0 := by simp

theorem uniformAdjMatrix_apply_ne (H : UniformHypergraph k V) (R : Type*) [Semiring R] {i j : V}
    (hij : i ≠ j) : uniformAdjMatrix H R i j = (H.codegree {i, j} : R) := by simp [hij]

@[simp]
theorem hypergraphAdjMatrix_toHypergraph (H : UniformHypergraph k V) (R : Type*) [Semiring R] :
    hypergraphAdjMatrix H.toHypergraph R = uniformAdjMatrix H R := by
  ext i j
  simp

/-- The codegree adjacency matrix of a `k`-uniform hypergraph is symmetric. -/
theorem isSymm_uniformAdjMatrix (H : UniformHypergraph k V) (R : Type*) [Semiring R] :
    (uniformAdjMatrix H R).IsSymm := by
  rw [← hypergraphAdjMatrix_toHypergraph]
  exact isSymm_hypergraphAdjMatrix H.toHypergraph R

/-- The computable *Seidel matrix* $\mathcal{S}(\mathcal{H}) = J - I - 2\mathcal{A}(\mathcal{H})$
of a `k`-uniform hypergraph `H` over a ring `R`. -/
def seidelMatrix (H : UniformHypergraph k V) (R : Type*) [Ring R] : Matrix V V R :=
  AssociationScheme.allOnes V R - 1 - (2 : R) • uniformAdjMatrix H R

theorem seidelMatrix_def (H : UniformHypergraph k V) (R : Type*) [Ring R] :
    seidelMatrix H R =
      AssociationScheme.allOnes V R - 1 - (2 : R) • uniformAdjMatrix H R := by rfl

@[simp, grind =]
theorem seidelMatrix_apply (H : UniformHypergraph k V) (R : Type*) [Ring R] (i j : V) :
    seidelMatrix H R i j = if i = j then 0 else 1 - 2 * (H.codegree {i, j} : R) := by
  simp only [seidelMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    AssociationScheme.allOnes_apply, uniformAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij]

theorem seidelMatrix_apply_self (H : UniformHypergraph k V) (R : Type*) [Ring R] (i : V) :
    seidelMatrix H R i i = 0 := by simp

theorem seidelMatrix_apply_ne (H : UniformHypergraph k V) (R : Type*) [Ring R] {i j : V}
    (hij : i ≠ j) : seidelMatrix H R i j = 1 - 2 * (H.codegree {i, j} : R) := by simp [hij]

@[simp]
theorem hypergraphSeidelMatrix_toHypergraph (H : UniformHypergraph k V) (R : Type*) [Ring R] :
    hypergraphSeidelMatrix H.toHypergraph R = seidelMatrix H R := by
  ext i j
  simp

/-- The Seidel matrix of a `k`-uniform hypergraph is symmetric over any ring `R`. -/
theorem isSymm_seidelMatrix (H : UniformHypergraph k V) (R : Type*) [Ring R] :
    (seidelMatrix H R).IsSymm := by
  rw [← hypergraphSeidelMatrix_toHypergraph]
  exact isSymm_hypergraphSeidelMatrix H.toHypergraph R

/-- Over `ℝ`, the Seidel matrix of a `k`-uniform hypergraph is Hermitian. -/
theorem isHermitian_seidelMatrix_real (H : UniformHypergraph k V) :
    (seidelMatrix H ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_seidelMatrix H ℝ)

section FiniteUniform

variable [Fintype V]

/-- The sorted real *Seidel eigenvalues* of a finite `k`-uniform hypergraph `H`. -/
noncomputable def seidelEigenvalues (H : UniformHypergraph k V) : Fin (Fintype.card V) → ℝ :=
  hypergraphSeidelEigenvalues H.toHypergraph

theorem seidelEigenvalues_def (H : UniformHypergraph k V) :
    seidelEigenvalues H = hypergraphSeidelEigenvalues H.toHypergraph := by rfl

@[simp]
theorem hypergraphSeidelEigenvalues_toHypergraph (H : UniformHypergraph k V) :
    hypergraphSeidelEigenvalues H.toHypergraph = seidelEigenvalues H := by rfl

/-- The *Seidel spectrum* multiset $\mathrm{Spec}(\mathcal{S}(\mathcal{H}))$ of a finite
`k`-uniform hypergraph `H`. -/
noncomputable def seidelSpec (H : UniformHypergraph k V) : Multiset ℝ :=
  hypergraphSeidelSpec H.toHypergraph

theorem seidelSpec_def (H : UniformHypergraph k V) :
    seidelSpec H = hypergraphSeidelSpec H.toHypergraph := by rfl

@[simp]
theorem hypergraphSeidelSpec_toHypergraph (H : UniformHypergraph k V) :
    hypergraphSeidelSpec H.toHypergraph = seidelSpec H := by rfl

theorem seidelSpec_eq_charpoly_roots (H : UniformHypergraph k V) :
    seidelSpec H = (seidelMatrix H ℝ).charpoly.roots := by
  rw [seidelSpec_def, hypergraphSeidelSpec_def, hypergraphSeidelMatrix_toHypergraph]

theorem seidelSpec_eq_map_seidelEigenvalues (H : UniformHypergraph k V) :
    seidelSpec H = Multiset.map (seidelEigenvalues H) Finset.univ.val := by
  rw [seidelSpec_def, seidelEigenvalues_def]
  exact hypergraphSeidelSpec_eq_map_eigenvalues H.toHypergraph

@[simp]
theorem card_seidelSpec (H : UniformHypergraph k V) : (seidelSpec H).card = Fintype.card V := by
  rw [seidelSpec_def, card_hypergraphSeidelSpec]

/-- The *Seidel energy* $\mathcal{E}(\mathcal{S}(\mathcal{H}))$ of a finite `k`-uniform hypergraph
`H`. -/
noncomputable def seidelEnergy (H : UniformHypergraph k V) : ℝ :=
  hypergraphSeidelEnergy H.toHypergraph

theorem seidelEnergy_def (H : UniformHypergraph k V) :
    seidelEnergy H = hypergraphSeidelEnergy H.toHypergraph := by rfl

@[simp]
theorem hypergraphSeidelEnergy_toHypergraph (H : UniformHypergraph k V) :
    hypergraphSeidelEnergy H.toHypergraph = seidelEnergy H := by rfl

/-- The Seidel energy of any finite `k`-uniform hypergraph is nonnegative. -/
theorem seidelEnergy_nonneg (H : UniformHypergraph k V) : 0 ≤ seidelEnergy H := by
  rw [seidelEnergy_def]
  exact hypergraphSeidelEnergy_nonneg H.toHypergraph

theorem seidelEnergy_eq_sum_abs_seidelEigenvalues (H : UniformHypergraph k V) :
    seidelEnergy H = ∑ i : Fin (Fintype.card V), |seidelEigenvalues H i| := by
  rw [seidelEnergy_def, hypergraphSeidelEnergy_def, seidelEigenvalues_def]

theorem seidelEnergy_eq_sum_abs_seidelSpec (H : UniformHypergraph k V) :
    seidelEnergy H = ((seidelSpec H).map abs).sum := by
  rw [seidelEnergy_def, seidelSpec_def]
  exact hypergraphSeidelEnergy_eq_sum_abs_spec H.toHypergraph

theorem seidelEnergy_eq_charpolyEnergy (H : UniformHypergraph k V) :
    seidelEnergy H = (seidelMatrix H ℝ).charpolyEnergy := by
  rw [seidelEnergy_def, hypergraphSeidelEnergy_eq_charpolyEnergy,
    hypergraphSeidelMatrix_toHypergraph]

theorem seidelEnergy_eq_isHermitian_energy (H : UniformHypergraph k V) :
    seidelEnergy H = (isHermitian_seidelMatrix_real H).energy := by
  rw [seidelEnergy_eq_charpolyEnergy, (isHermitian_seidelMatrix_real H).energy_eq_charpolyEnergy]

theorem seidelEnergy_eq_nuclearNorm (H : UniformHypergraph k V) :
    seidelEnergy H = Matrix.nuclearNorm (seidelMatrix H ℝ) := by
  rw [seidelEnergy_def, hypergraphSeidelEnergy_eq_nuclearNorm,
    hypergraphSeidelMatrix_toHypergraph]

end FiniteUniform

end UniformMatricesAndEnergy

/-! ### 3. Isomorphism Invariance (`UniformHypergraph.Iso`) -/

section IsomorphismInvariance

variable {k : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- An isomorphism `φ : F.Iso H` preserves subset co-degrees:
`H.codegree (s.image φ) = F.codegree s`. -/
theorem codegree_image_eq_of_iso {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (φ : F.Iso H) (s : Finset U) :
    H.codegree (s.image φ) = F.codegree s := by
  rw [UniformHypergraph.codegree_def, UniformHypergraph.codegree_def]
  refine Finset.card_bij (fun e _ ↦ e.map φ.toEquiv.symm.toEmbedding) ?_
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.toEquiv.symm.toEmbedding).injective hEq) ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hs⟩
    have heF : e.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
      rw [← UniformHypergraph.Iso.symm_toEquiv]
      exact (φ.symm.map_mem_edges_iff (e := e)).mpr heH
    refine Finset.mem_filter.mpr ⟨heF, fun u hu ↦ ?_⟩
    exact Finset.mem_map.mpr ⟨φ u, hs (Finset.mem_image_of_mem φ hu),
      φ.toEquiv.symm_apply_apply u⟩
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, hs⟩
    refine ⟨f.map φ.toEquiv.toEmbedding,
      Finset.mem_filter.mpr ⟨φ.map_mem_edges_iff.mpr hfF, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_map.mpr ⟨u, hs hu, rfl⟩
    · ext u
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hvy⟩ ↦ (φ.toEquiv.symm_apply_apply y).symm.trans hvy ▸ hy,
        fun hu ↦ ⟨φ.toEquiv u, ⟨u, hu, rfl⟩, φ.toEquiv.symm_apply_apply u⟩⟩

/-- Reindexing `seidelMatrix F R` along an isomorphism `φ : F.Iso H` yields `seidelMatrix H R`. -/
theorem reindex_seidelMatrix_of_iso {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (φ : F.Iso H) (R : Type*) [Ring R] :
    Matrix.reindex φ.toEquiv φ.toEquiv (seidelMatrix F R) = seidelMatrix H R := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, seidelMatrix_apply,
    Equiv.injective _ |>.eq_iff]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have himg : ({φ.toEquiv.symm x, φ.toEquiv.symm y} : Finset U).image φ = {x, y} := by
      simp [← UniformHypergraph.Iso.coe_toEquiv]
    rw [← himg, codegree_image_eq_of_iso φ]

/-- Isomorphic finite `k`-uniform hypergraphs have equal Seidel characteristic polynomials. -/
theorem charpoly_seidelMatrix_eq_of_iso [Fintype U] [Fintype V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) (R : Type*) [CommRing R] :
    (seidelMatrix F R).charpoly = (seidelMatrix H R).charpoly := by
  rw [← reindex_seidelMatrix_of_iso φ R, Matrix.charpoly_reindex]

/-- Isomorphic finite `k`-uniform hypergraphs have equal Seidel spectra. -/
theorem seidelSpec_eq_of_iso [Fintype U] [Fintype V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) :
    seidelSpec F = seidelSpec H := by
  rw [seidelSpec_eq_charpoly_roots, seidelSpec_eq_charpoly_roots,
    charpoly_seidelMatrix_eq_of_iso φ ℝ]

/-- Isomorphic finite `k`-uniform hypergraphs have equal Seidel energies. -/
theorem seidelEnergy_eq_of_iso [Fintype U] [Fintype V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) :
    seidelEnergy F = seidelEnergy H := by
  rw [seidelEnergy_eq_charpolyEnergy, seidelEnergy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_of_charpoly_eq (charpoly_seidelMatrix_eq_of_iso φ ℝ)]

end IsomorphismInvariance

/-! ### 4. Simple-Graph (`k = 2`) Seidel Bridges (`SimpleGraph V`) -/

section SimpleGraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma codegree_toUniformHypergraph_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    G.toUniformHypergraph.codegree {u, v} = if G.Adj u v then 1 else 0 := by
  have hfilt : G.toUniformHypergraph.edges.filter ({u, v} ⊆ ·) =
      if G.Adj u v then {{u, v}} else ∅ := by
    ext e
    simp only [Finset.mem_filter]
    split_ifs with hadj
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨he, hsub⟩ ↦ (Finset.eq_of_subset_of_card_le hsub
        (by rw [G.toUniformHypergraph.edge_card e he, Finset.card_pair huv])).symm, ?_⟩
      rintro rfl
      exact ⟨G.insert_mem_toUniformHypergraph_edges.mpr hadj, Subset.rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro he hsub
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (by rw [G.toUniformHypergraph.edge_card e he, Finset.card_pair huv])
      exact hadj (G.insert_mem_toUniformHypergraph_edges.mp (hEq ▸ he))
  rw [UniformHypergraph.codegree_def, hfilt]
  split_ifs <;> simp

/-- Viewing a finite simple graph `G` as a `2`-uniform hypergraph preserves its adjacency matrix
over any semiring `R`. -/
@[simp]
theorem uniformAdjMatrix_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [Semiring R] :
    uniformAdjMatrix G.toUniformHypergraph R = G.adjMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [uniformAdjMatrix_apply_ne _ _ huv, codegree_toUniformHypergraph_of_ne G huv,
      SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

/-- Viewing a finite simple graph `G` as a `2`-uniform hypergraph preserves its Seidel matrix over
any ring `R`. -/
@[simp]
theorem seidelMatrix_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [Ring R] :
    seidelMatrix G.toUniformHypergraph R = G.seidelMatrix R := by
  rw [seidelMatrix_def, SimpleGraph.seidelMatrix_def, uniformAdjMatrix_toUniformHypergraph]

/-- The *Seidel energy* $\mathcal{E}(S(G))$ of a finite simple graph `G`, defined as the Seidel
energy of its associated `2`-uniform hypergraph `G.toUniformHypergraph`. -/
noncomputable def graphSeidelEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  seidelEnergy G.toUniformHypergraph

theorem graphSeidelEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSeidelEnergy G = seidelEnergy G.toUniformHypergraph := by rfl

@[simp]
theorem seidelEnergy_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    seidelEnergy G.toUniformHypergraph = graphSeidelEnergy G := by rfl

/-- The Seidel energy of any finite simple graph is nonnegative. -/
theorem graphSeidelEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ graphSeidelEnergy G := by
  rw [graphSeidelEnergy_def]
  exact seidelEnergy_nonneg G.toUniformHypergraph

/-- `graphSeidelEnergy G` coincides with `Matrix.charpolyEnergy` of `G.seidelMatrix ℝ`. -/
theorem graphSeidelEnergy_eq_charpolyEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSeidelEnergy G = (G.seidelMatrix ℝ).charpolyEnergy := by
  rw [graphSeidelEnergy_def, seidelEnergy_eq_charpolyEnergy, seidelMatrix_toUniformHypergraph]

/-- On a nonempty finite vertex type `V`, the Seidel energy of the complete graph `⊤` equals
$2(|V| - 1)$. -/
theorem graphSeidelEnergy_top [Nonempty V] :
    graphSeidelEnergy (⊤ : SimpleGraph V) = 2 * ((Fintype.card V : ℝ) - 1) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hre : Matrix.reindex e e ((⊤ : SimpleGraph V).seidelMatrix ℝ) =
      (-1 : ℝ) • Matrix.onesSubOne (Fin (Fintype.card V)) ℝ := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.reindex_apply, Matrix.onesSubOne_apply, hij]
  rw [graphSeidelEnergy_eq_charpolyEnergy, ← Matrix.charpolyEnergy_reindex e, hre,
    Matrix.charpolyEnergy_smul_onesSubOne hn, Nat.cast_sub hn]
  norm_num

/-- Isomorphic finite simple graphs have equal Seidel energies. -/
theorem graphSeidelEnergy_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : graphSeidelEnergy G = graphSeidelEnergy H := by
  have hre : Matrix.reindex φ.toEquiv φ.toEquiv (G.seidelMatrix ℝ) = H.seidelMatrix ℝ := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxy' : φ.toEquiv.symm x ≠ φ.toEquiv.symm y :=
        fun h ↦ hxy (φ.toEquiv.symm.injective h)
      have hadj : G.Adj (φ.toEquiv.symm x) (φ.toEquiv.symm y) ↔ H.Adj x y :=
        φ.symm.map_adj_iff
      simp [Matrix.reindex_apply, hxy, hxy', hadj]
  rw [graphSeidelEnergy_eq_charpolyEnergy, graphSeidelEnergy_eq_charpolyEnergy, ← hre,
    Matrix.charpolyEnergy_reindex]

end SimpleGraphBridge

end Papers.arxiv_2606_17817
