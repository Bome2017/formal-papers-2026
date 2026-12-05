module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partially Observed Matrices, Bipartite Observation Graphs, and `2 × 2` Minor Systems

This module defines the foundational structures for partially observed real matrices `(A, Ω)` over
polymorphic index types `R_idx` and `C_idx` (enabling direct reuse by higher-order tensor
flattenings) inside `namespace Papers.arxiv_2604_23104`:

1. **Observation slices and fullness predicates**: observed row set `obsRows Ω`, column set
   `obsCols Ω`, column slices `obsColSlice Ω j`, fullness predicates `IsRowFull` and `IsColFull`,
   and entirely nonzero vectors `IsEntirelyNonzero`.
2. **Rank-one completions and bipartite observation graphs**: `IsMatrixRankOneCompletion`,
   `IsMatrixRankOneCompletable`, `HasUniqueMatrixRankOneCompletion`, the bipartite graph
   `obsBipartiteGraph Ω` on `R_idx ⊕ C_idx`, and transposed observations `transposeObs Ω`.
3. **Homogeneous `2 × 2` minor linear system and rank-one extractability**: minor equation index
   type `ExtractableRowIdx Ω`, sparse system matrix `extractableSysMatrix A Ω`, minor solution
   subspace `extractableSolSubspace A Ω`, rank-one extractability `IsRankOneExtractable A Ω`,
   rank-nullity characterization `isRankOneExtractable_iff_rank_add_one`, and reindexing invariance
   `finrank_extractableSolSubspace_eq_of_obsEquiv`.

## Main declarations

* `Papers.arxiv_2604_23104.obsRows`, `Papers.arxiv_2604_23104.obsCols`,
  `Papers.arxiv_2604_23104.obsColSlice`, `Papers.arxiv_2604_23104.biUnion_obsColSlice`,
  `Papers.arxiv_2604_23104.IsRowFull`, `Papers.arxiv_2604_23104.IsColFull`,
  `Papers.arxiv_2604_23104.IsEntirelyNonzero`.
* `Papers.arxiv_2604_23104.IsMatrixRankOneCompletion`,
  `Papers.arxiv_2604_23104.IsMatrixRankOneCompletable`,
  `Papers.arxiv_2604_23104.HasUniqueMatrixRankOneCompletion`,
  `Papers.arxiv_2604_23104.obsBipartiteGraph`, `Papers.arxiv_2604_23104.transposeObs`,
  `Papers.arxiv_2604_23104.obsBipartiteGraphTransposeIso`.
* `Papers.arxiv_2604_23104.ExtractableRowIdx`,
  `Papers.arxiv_2604_23104.extractableSysMatrix`,
  `Papers.arxiv_2604_23104.extractableSolSubspace`,
  `Papers.arxiv_2604_23104.IsRankOneExtractable`,
  `Papers.arxiv_2604_23104.isRankOneExtractable_iff_rank_add_one`,
  `Papers.arxiv_2604_23104.finrank_extractableSolSubspace_eq_of_obsEquiv`.

## Source correspondence

Formalizes the carrier definitions and linear-system setup of Section 2 and
Equation `\label{tc_comp}` (lines 279–290) of `arXiv:2604.23104v1`:
* Equations `\label{S1S2}`, `\label{theta_j}`: `obsRows`, `obsCols`, `obsColSlice`,
  `biUnion_obsColSlice`, `card_extractableRowIdx`.
* Definition 2.1, Equations `\label{eq:mx_det}`, `\label{Bx=0_mx}`:
  `extractableSolSubspace`, `extractableSysMatrix`, `ker_mulVecLin_extractableSysMatrix`,
  `IsRankOneExtractable`, `isRankOneExtractable_iff_rank_add_one`.
* Definition 2.4 and Equation `\label{omg'}`: `IsRowFull`, `IsColFull`,
  `isRowFull_iff_forall_inl_exists_adj`, `isColFull_iff_forall_inr_exists_adj`, `transposeObs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix

/-! ### 1. Partially Observed Matrices, Observation Slices, and Bipartite Graphs -/

section ObsSets

variable {R_idx C_idx : Type*}

/-- Observed row index set `S₁ = { i | ∃ j, (i, j) ∈ Ω }` of an observation set `Ω`. -/
def obsRows [DecidableEq R_idx] (Ω : Finset (R_idx × C_idx)) : Finset R_idx := Ω.image Prod.fst

theorem obsRows_def [DecidableEq R_idx] (Ω : Finset (R_idx × C_idx)) :
    obsRows Ω = Ω.image Prod.fst := by rfl

@[simp, grind =] theorem mem_obsRows [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)}
    {i : R_idx} : i ∈ obsRows Ω ↔ ∃ j : C_idx, (i, j) ∈ Ω := by simp [obsRows, Prod.exists]

@[simp] theorem obsRows_empty [DecidableEq R_idx] :
    obsRows (∅ : Finset (R_idx × C_idx)) = ∅ := by simp [obsRows]

@[simp] theorem obsRows_nonempty_iff [DecidableEq R_idx] {Ω : Finset (R_idx × C_idx)} :
    (obsRows Ω).Nonempty ↔ Ω.Nonempty := by simp [obsRows]

/-- Observed column index set `S₂ = { j | ∃ i, (i, j) ∈ Ω }` of an observation set `Ω`. -/
def obsCols [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) : Finset C_idx := Ω.image Prod.snd

theorem obsCols_def [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    obsCols Ω = Ω.image Prod.snd := by rfl

@[simp, grind =] theorem mem_obsCols [DecidableEq C_idx] {Ω : Finset (R_idx × C_idx)}
    {j : C_idx} : j ∈ obsCols Ω ↔ ∃ i : R_idx, (i, j) ∈ Ω := by simp [obsCols, Prod.exists]

@[simp] theorem obsCols_empty [DecidableEq C_idx] :
    obsCols (∅ : Finset (R_idx × C_idx)) = ∅ := by simp [obsCols]

@[simp] theorem obsCols_nonempty_iff [DecidableEq C_idx] {Ω : Finset (R_idx × C_idx)} :
    (obsCols Ω).Nonempty ↔ Ω.Nonempty := by simp [obsCols]

/-- Observed column slice `Θ_j = { p ∈ Ω | p.2 = j }` of `Ω` at column `j`. -/
def obsColSlice [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) (j : C_idx) :
    Finset (R_idx × C_idx) := Ω.filter fun p ↦ p.2 = j

theorem obsColSlice_def [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) (j : C_idx) :
    obsColSlice Ω j = Ω.filter fun p ↦ p.2 = j := by rfl

@[simp, grind =] theorem mem_obsColSlice [DecidableEq C_idx] {Ω : Finset (R_idx × C_idx)}
    {p : R_idx × C_idx} {j : C_idx} :
    p ∈ obsColSlice Ω j ↔ p ∈ Ω ∧ p.2 = j := Finset.mem_filter

/-- The column slices `obsColSlice Ω j` over `j ∈ obsCols Ω` partition `Ω`. -/
@[simp] theorem biUnion_obsColSlice [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : (obsCols Ω).biUnion (obsColSlice Ω) = Ω := by
  ext ⟨i, j⟩
  simp only [Finset.mem_biUnion, mem_obsCols, mem_obsColSlice]
  exact ⟨fun ⟨_, _, hΩ, _⟩ ↦ hΩ, fun hΩ ↦ ⟨j, ⟨i, hΩ⟩, hΩ, rfl⟩⟩

/-- An observation set `Ω` is *row-full* if every row index appears in at least one entry of `Ω`. -/
def IsRowFull [Fintype R_idx] [DecidableEq R_idx] (Ω : Finset (R_idx × C_idx)) : Prop :=
  obsRows Ω = Finset.univ

theorem isRowFull_def [Fintype R_idx] [DecidableEq R_idx] (Ω : Finset (R_idx × C_idx)) :
    IsRowFull Ω ↔ obsRows Ω = Finset.univ := Iff.rfl

@[simp, grind =] theorem isRowFull_iff [Fintype R_idx] [DecidableEq R_idx]
    {Ω : Finset (R_idx × C_idx)} : IsRowFull Ω ↔ ∀ i : R_idx, ∃ j : C_idx, (i, j) ∈ Ω := by
  simp [IsRowFull, Finset.eq_univ_iff_forall]

/-- An observation set `Ω` is *column-full* if every column index appears in at least one entry of
`Ω`. -/
def IsColFull [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) : Prop :=
  obsCols Ω = Finset.univ

theorem isColFull_def [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    IsColFull Ω ↔ obsCols Ω = Finset.univ := Iff.rfl

@[simp, grind =] theorem isColFull_iff [Fintype C_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} : IsColFull Ω ↔ ∀ j : C_idx, ∃ i : R_idx, (i, j) ∈ Ω := by
  simp [IsColFull, Finset.eq_univ_iff_forall]

end ObsSets

section EntirelyNonzero

/-- A real vector `x : ι → ℝ` is *entirely nonzero* if every entry `x i` is nonzero. -/
def IsEntirelyNonzero {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, x i ≠ 0

theorem isEntirelyNonzero_def {ι : Type*} (x : ι → ℝ) :
    IsEntirelyNonzero x ↔ ∀ i, x i ≠ 0 := Iff.rfl

@[simp, grind =] theorem isEntirelyNonzero_iff {ι : Type*} {x : ι → ℝ} :
    IsEntirelyNonzero x ↔ ∀ i, x i ≠ 0 := Iff.rfl

/-- Scaling an entirely nonzero vector by a nonzero scalar preserves being entirely nonzero. -/
theorem IsEntirelyNonzero.smul {ι : Type*} {c : ℝ} {x : ι → ℝ}
    (hc : c ≠ 0) (hx : IsEntirelyNonzero x) : IsEntirelyNonzero (c • x) :=
  fun i ↦ mul_ne_zero hc (hx i)

theorem isEntirelyNonzero_smul_iff {ι : Type*} [Nonempty ι] {c : ℝ} {x : ι → ℝ} :
    IsEntirelyNonzero (c • x) ↔ c ≠ 0 ∧ IsEntirelyNonzero x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun h ↦ ⟨fun hc ↦ h i₀ (by simp [hc]), fun i ↦ right_ne_zero_of_mul (h i)⟩,
    fun ⟨hc, hx⟩ ↦ hx.smul hc⟩

end EntirelyNonzero

section RankOneCompletion

variable {R_idx C_idx : Type*}

/-- Vectors `a : R_idx → ℝ` and `b : C_idx → ℝ` form a *rank-one completion* of `(A, Ω)` if
`A p.1 p.2 = a p.1 * b p.2` for all observed indices `p ∈ Ω`. -/
def IsMatrixRankOneCompletion (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (a : R_idx → ℝ) (b : C_idx → ℝ) : Prop :=
  ∀ p ∈ Ω, A p.1 p.2 = a p.1 * b p.2

theorem isMatrixRankOneCompletion_def (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (a : R_idx → ℝ) (b : C_idx → ℝ) :
    IsMatrixRankOneCompletion A Ω a b ↔ ∀ p ∈ Ω, A p.1 p.2 = a p.1 * b p.2 := Iff.rfl

@[simp, grind =]
theorem isMatrixRankOneCompletion_iff {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {a : R_idx → ℝ} {b : C_idx → ℝ} :
    IsMatrixRankOneCompletion A Ω a b ↔ ∀ p ∈ Ω, A p.1 p.2 = a p.1 * b p.2 := Iff.rfl

/-- Characterization of `IsMatrixRankOneCompletion` in terms of `Matrix.vecMulVec a b`. -/
theorem isMatrixRankOneCompletion_iff_vecMulVec {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {a : R_idx → ℝ} {b : C_idx → ℝ} :
    IsMatrixRankOneCompletion A Ω a b ↔ ∀ p ∈ Ω, A p.1 p.2 = vecMulVec a b p.1 p.2 := Iff.rfl

/-- A partially observed matrix `(A, Ω)` is *rank-one completable* if there exist vectors `a` and
`b` satisfying `A p.1 p.2 = a p.1 * b p.2` on `Ω`. -/
def IsMatrixRankOneCompletable (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) : Prop :=
  ∃ (a : R_idx → ℝ) (b : C_idx → ℝ), IsMatrixRankOneCompletion A Ω a b

theorem isMatrixRankOneCompletable_def (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    IsMatrixRankOneCompletable A Ω ↔
      ∃ (a : R_idx → ℝ) (b : C_idx → ℝ), IsMatrixRankOneCompletion A Ω a b := Iff.rfl

@[simp, grind =]
theorem isMatrixRankOneCompletable_iff {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} :
    IsMatrixRankOneCompletable A Ω ↔
      ∃ (a : R_idx → ℝ) (b : C_idx → ℝ), IsMatrixRankOneCompletion A Ω a b := Iff.rfl

/-- A partially observed matrix `(A, Ω)` has a *unique rank-one completion* if it is rank-one
completable and any two rank-one completions `(u₁, u₂)` and `(v₁, v₂)` differ by nonzero scalar
multiples `u₁ = α₁ • v₁` and `u₂ = α₂ • v₂`. -/
def HasUniqueMatrixRankOneCompletion (A : Matrix R_idx C_idx ℝ)
    (Ω : Finset (R_idx × C_idx)) : Prop :=
  IsMatrixRankOneCompletable A Ω ∧
    ∀ (u₁ v₁ : R_idx → ℝ) (u₂ v₂ : C_idx → ℝ),
      IsMatrixRankOneCompletion A Ω u₁ u₂ → IsMatrixRankOneCompletion A Ω v₁ v₂ →
      (∃ α₁ : ℝ, α₁ ≠ 0 ∧ u₁ = α₁ • v₁) ∧ (∃ α₂ : ℝ, α₂ ≠ 0 ∧ u₂ = α₂ • v₂)

theorem hasUniqueMatrixRankOneCompletion_def (A : Matrix R_idx C_idx ℝ)
    (Ω : Finset (R_idx × C_idx)) : HasUniqueMatrixRankOneCompletion A Ω ↔
      IsMatrixRankOneCompletable A Ω ∧ ∀ (u₁ v₁ : R_idx → ℝ) (u₂ v₂ : C_idx → ℝ),
        IsMatrixRankOneCompletion A Ω u₁ u₂ → IsMatrixRankOneCompletion A Ω v₁ v₂ →
        (∃ α₁ : ℝ, α₁ ≠ 0 ∧ u₁ = α₁ • v₁) ∧ (∃ α₂ : ℝ, α₂ ≠ 0 ∧ u₂ = α₂ • v₂) := Iff.rfl

@[simp, grind =]
theorem hasUniqueMatrixRankOneCompletion_iff {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} : HasUniqueMatrixRankOneCompletion A Ω ↔
      IsMatrixRankOneCompletable A Ω ∧ ∀ (u₁ v₁ : R_idx → ℝ) (u₂ v₂ : C_idx → ℝ),
        IsMatrixRankOneCompletion A Ω u₁ u₂ → IsMatrixRankOneCompletion A Ω v₁ v₂ →
        (∃ α₁ : ℝ, α₁ ≠ 0 ∧ u₁ = α₁ • v₁) ∧ (∃ α₂ : ℝ, α₂ ≠ 0 ∧ u₂ = α₂ • v₂) := Iff.rfl

/-- Whenever `A` has at least one nonzero observed entry on `Ω`, any two rank-one completions
related by `u₁ = α₁ • v₁` and `u₂ = α₂ • v₂` satisfy `α₁ * α₂ = 1` and yield identical full
rank-one outer-product matrices `vecMulVec u₁ u₂ = vecMulVec v₁ v₂`. -/
theorem smul_mul_eq_one_and_vecMulVec_eq_of_completion {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {u₁ v₁ : R_idx → ℝ} {u₂ v₂ : C_idx → ℝ} {α₁ α₂ : ℝ}
    (hu : IsMatrixRankOneCompletion A Ω u₁ u₂) (hv : IsMatrixRankOneCompletion A Ω v₁ v₂)
    (h₁ : u₁ = α₁ • v₁) (h₂ : u₂ = α₂ • v₂) (hΩ : ∃ p ∈ Ω, A p.1 p.2 ≠ 0) :
    α₁ * α₂ = 1 ∧ vecMulVec u₁ u₂ = vecMulVec v₁ v₂ := by
  obtain ⟨p, hpΩ, hpne⟩ := hΩ
  have hprod : α₁ * α₂ = 1 := by
    have hA₁ := hu p hpΩ
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hA₁
    refine mul_right_cancel₀ hpne ?_
    calc
      (α₁ * α₂) * A p.1 p.2 = (α₁ * α₂) * (v₁ p.1 * v₂ p.2) := by rw [hv p hpΩ]
      _ = α₁ * v₁ p.1 * (α₂ * v₂ p.2) := by ring
      _ = 1 * A p.1 p.2 := by rw [← hA₁, one_mul]
  refine ⟨hprod, funext fun i ↦ funext fun j ↦ ?_⟩
  simp only [vecMulVec_apply, h₁, h₂, Pi.smul_apply, smul_eq_mul]
  calc
    α₁ * v₁ i * (α₂ * v₂ j) = (α₁ * α₂) * (v₁ i * v₂ j) := by ring
    _ = v₁ i * v₂ j := by rw [hprod, one_mul]

/-- If `(A, Ω)` has a unique rank-one completion and at least one nonzero observed entry, any two
rank-one completions `(u₁, u₂)` and `(v₁, v₂)` satisfy `α₁ * α₂ = 1` for their scaling factors and
define the same full matrix `vecMulVec u₁ u₂ = vecMulVec v₁ v₂`. -/
theorem HasUniqueMatrixRankOneCompletion.exists_smul_and_vecMulVec_eq {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} (huniq : HasUniqueMatrixRankOneCompletion A Ω)
    (hΩ : ∃ p ∈ Ω, A p.1 p.2 ≠ 0) {u₁ v₁ : R_idx → ℝ} {u₂ v₂ : C_idx → ℝ}
    (hu : IsMatrixRankOneCompletion A Ω u₁ u₂) (hv : IsMatrixRankOneCompletion A Ω v₁ v₂) :
    (∃ α₁ α₂ : ℝ, α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ * α₂ = 1 ∧ u₁ = α₁ • v₁ ∧ u₂ = α₂ • v₂) ∧
      vecMulVec u₁ u₂ = vecMulVec v₁ v₂ := by
  obtain ⟨⟨α₁, hα₁, hu₁⟩, ⟨α₂, hα₂, hu₂⟩⟩ := huniq.2 u₁ v₁ u₂ v₂ hu hv
  obtain ⟨hprod, hmat⟩ := smul_mul_eq_one_and_vecMulVec_eq_of_completion hu hv hu₁ hu₂ hΩ
  exact ⟨⟨α₁, α₂, hα₁, hα₂, hprod, hu₁, hu₂⟩, hmat⟩

end RankOneCompletion

section BipartiteGraphAndTranspose

variable {R_idx C_idx : Type*}

/-- Bipartite observation graph `G(V₁, V₂, Ω)` on vertex set `R_idx ⊕ C_idx` whose edges connect
`Sum.inl i` and `Sum.inr j` whenever `(i, j) ∈ Ω`. -/
def obsBipartiteGraph (Ω : Finset (R_idx × C_idx)) : SimpleGraph (R_idx ⊕ C_idx) where
  Adj u v :=
    (∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ (i, j) ∈ Ω) ∨
    (∃ i j, u = Sum.inr j ∧ v = Sum.inl i ∧ (i, j) ∈ Ω)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, j, hu, hv, hΩ⟩ ↦ Or.inr ⟨i, j, hv, hu, hΩ⟩)
    (fun ⟨i, j, hu, hv, hΩ⟩ ↦ Or.inl ⟨i, j, hv, hu, hΩ⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, rfl, h1, _⟩ | ⟨_, _, rfl, h1, _⟩ <;> cases h1⟩

theorem obsBipartiteGraph_adj_def (Ω : Finset (R_idx × C_idx)) (u v : R_idx ⊕ C_idx) :
    (obsBipartiteGraph Ω).Adj u v ↔
      (∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ (i, j) ∈ Ω) ∨
      (∃ i j, u = Sum.inr j ∧ v = Sum.inl i ∧ (i, j) ∈ Ω) := Iff.rfl

@[simp, grind =] theorem obsBipartiteGraph_adj_inl_inr (Ω : Finset (R_idx × C_idx)) (i : R_idx)
    (j : C_idx) : (obsBipartiteGraph Ω).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ∈ Ω := by
  simp [obsBipartiteGraph]

@[simp, grind =] theorem obsBipartiteGraph_adj_inr_inl (Ω : Finset (R_idx × C_idx)) (j : C_idx)
    (i : R_idx) : (obsBipartiteGraph Ω).Adj (Sum.inr j) (Sum.inl i) ↔ (i, j) ∈ Ω := by
  simp [obsBipartiteGraph]

@[simp] theorem not_obsBipartiteGraph_adj_inl_inl (Ω : Finset (R_idx × C_idx)) (i i' : R_idx) :
    ¬ (obsBipartiteGraph Ω).Adj (Sum.inl i) (Sum.inl i') := by simp [obsBipartiteGraph]

@[simp] theorem not_obsBipartiteGraph_adj_inr_inr (Ω : Finset (R_idx × C_idx)) (j j' : C_idx) :
    ¬ (obsBipartiteGraph Ω).Adj (Sum.inr j) (Sum.inr j') := by simp [obsBipartiteGraph]

/-- Decidable adjacency on `obsBipartiteGraph Ω` when row and column equality are decidable. -/
instance instDecidableRelObsBipartiteGraphAdj [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : DecidableRel (obsBipartiteGraph Ω).Adj
  | Sum.inl i, Sum.inl i' => isFalse (not_obsBipartiteGraph_adj_inl_inl Ω i i')
  | Sum.inl i, Sum.inr j =>
    decidable_of_iff ((i, j) ∈ Ω) (obsBipartiteGraph_adj_inl_inr Ω i j).symm
  | Sum.inr j, Sum.inl i =>
    decidable_of_iff ((i, j) ∈ Ω) (obsBipartiteGraph_adj_inr_inl Ω j i).symm
  | Sum.inr j, Sum.inr j' => isFalse (not_obsBipartiteGraph_adj_inr_inr Ω j j')

/-- An observation set `Ω` is row-full if and only if no left vertex `Sum.inl i` is isolated in
`obsBipartiteGraph Ω`. -/
theorem isRowFull_iff_forall_inl_exists_adj [Fintype R_idx] [DecidableEq R_idx]
    (Ω : Finset (R_idx × C_idx)) :
    IsRowFull Ω ↔ ∀ i : R_idx, ∃ v, (obsBipartiteGraph Ω).Adj (Sum.inl i) v := by
  rw [isRowFull_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨Sum.inr j, ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · exact (obsBipartiteGraph_adj_inl_inr Ω i j).mpr hj
  · rcases v with i' | j
    · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω i i' hv)
    · exact ⟨j, (obsBipartiteGraph_adj_inl_inr Ω i j).mp hv⟩

/-- An observation set `Ω` is column-full if and only if no right vertex `Sum.inr j` is isolated in
`obsBipartiteGraph Ω`. -/
theorem isColFull_iff_forall_inr_exists_adj [Fintype C_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) :
    IsColFull Ω ↔ ∀ j : C_idx, ∃ v, (obsBipartiteGraph Ω).Adj (Sum.inr j) v := by
  rw [isColFull_iff]
  refine forall_congr' fun j ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · exact (obsBipartiteGraph_adj_inr_inl Ω j i).mpr hi
  · rcases v with i | j'
    · exact ⟨i, (obsBipartiteGraph_adj_inr_inl Ω j i).mp hv⟩
    · exact False.elim (not_obsBipartiteGraph_adj_inr_inr Ω j j' hv)

/-- If `obsBipartiteGraph Ω` is connected and `C_idx` is nonempty, then `Ω` is row-full. -/
theorem isRowFull_of_connected [Fintype R_idx] [DecidableEq R_idx] [Nonempty C_idx]
    {Ω : Finset (R_idx × C_idx)} (hconn : (obsBipartiteGraph Ω).Connected) : IsRowFull Ω := by
  rw [isRowFull_iff_forall_inl_exists_adj]
  obtain ⟨j₀⟩ := ‹Nonempty C_idx›
  exact fun i ↦ (hconn (Sum.inl i) (Sum.inr j₀)).nonempty_neighborSet_left Sum.inl_ne_inr

/-- If `obsBipartiteGraph Ω` is connected and `R_idx` is nonempty, then `Ω` is column-full. -/
theorem isColFull_of_connected [Nonempty R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} (hconn : (obsBipartiteGraph Ω).Connected) : IsColFull Ω := by
  rw [isColFull_iff_forall_inr_exists_adj]
  obtain ⟨i₀⟩ := ‹Nonempty R_idx›
  exact fun j ↦ (hconn (Sum.inr j) (Sum.inl i₀)).nonempty_neighborSet_left Sum.inr_ne_inl

/-- Transposed observation set `Ω' = { (j, i) | (i, j) ∈ Ω }` associated with `Aᵀ`. -/
def transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : Finset (C_idx × R_idx) := Ω.image Prod.swap

theorem transposeObs_def [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : transposeObs Ω = Ω.image Prod.swap := by rfl

@[simp, grind =]
theorem mem_transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} {p : C_idx × R_idx} :
    p ∈ transposeObs Ω ↔ p.swap ∈ Ω := by
  simp only [transposeObs, Finset.mem_image]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ Prod.swap_swap q ▸ hq, fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩

@[simp] theorem transposeObs_transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : transposeObs (transposeObs Ω) = Ω := by ext p; simp

@[simp] theorem transposeObs_empty [DecidableEq R_idx] [DecidableEq C_idx] :
    transposeObs (∅ : Finset (R_idx × C_idx)) = ∅ := by simp [transposeObs]

@[simp] theorem obsRows_transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : obsRows (transposeObs Ω) = obsCols Ω := by ext j; simp

@[simp] theorem obsCols_transposeObs [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : obsCols (transposeObs Ω) = obsRows Ω := by ext i; simp

theorem isRowFull_transposeObs_iff [DecidableEq R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} : IsRowFull (transposeObs Ω) ↔ IsColFull Ω := by
  simp [IsRowFull, IsColFull]

theorem isColFull_transposeObs_iff [Fintype R_idx] [DecidableEq R_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} : IsColFull (transposeObs Ω) ↔ IsRowFull Ω := by
  simp [IsRowFull, IsColFull]

theorem isMatrixRankOneCompletion_transpose_iff [DecidableEq R_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {b : C_idx → ℝ} {a : R_idx → ℝ} :
    IsMatrixRankOneCompletion Aᵀ (transposeObs Ω) b a ↔ IsMatrixRankOneCompletion A Ω a b := by
  simp only [isMatrixRankOneCompletion_iff, Prod.forall, mem_transposeObs, Prod.swap_prod_mk,
    transpose_apply]
  exact ⟨fun h i j hij ↦ mul_comm (b j) (a i) ▸ h j i hij,
    fun h j i hij ↦ mul_comm (a i) (b j) ▸ h i j hij⟩

/-- Rank-one completability of `(Aᵀ, transposeObs Ω)` is equivalent to that of `(A, Ω)`. -/
theorem isMatrixRankOneCompletable_transpose [DecidableEq R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    IsMatrixRankOneCompletable Aᵀ (transposeObs Ω) ↔ IsMatrixRankOneCompletable A Ω := by
  rw [isMatrixRankOneCompletable_iff, isMatrixRankOneCompletable_iff]
  exact ⟨fun ⟨b, a, h⟩ ↦ ⟨a, b, isMatrixRankOneCompletion_transpose_iff.mp h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨b, a, isMatrixRankOneCompletion_transpose_iff.mpr h⟩⟩

/-- Canonical graph isomorphism between `obsBipartiteGraph (transposeObs Ω)` and
`obsBipartiteGraph Ω` induced by `Equiv.sumComm C_idx R_idx`. -/
def obsBipartiteGraphTransposeIso [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) : obsBipartiteGraph (transposeObs Ω) ≃g obsBipartiteGraph Ω where
  toEquiv := Equiv.sumComm C_idx R_idx
  map_rel_iff' := by rintro (j | i) (j' | i') <;> simp

@[simp] theorem obsBipartiteGraphTransposeIso_toEquiv [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) :
    (obsBipartiteGraphTransposeIso Ω).toEquiv = Equiv.sumComm C_idx R_idx := by rfl

@[simp] theorem obsBipartiteGraph_transposeObs_connected_iff [DecidableEq R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) :
    (obsBipartiteGraph (transposeObs Ω)).Connected ↔ (obsBipartiteGraph Ω).Connected :=
  (obsBipartiteGraphTransposeIso Ω).connected_iff

end BipartiteGraphAndTranspose

/-! ### 2. Homogeneous `2 × 2` Minor System, Sparse Matrix `B`, and Rank-One Extractability -/

section MinorSystem

variable {R_idx C_idx : Type*}

/-- Row index type `{ (j, i, i') // (i, j) ∈ Ω ∧ (i', j) ∈ Ω ∧ i < i' }` enumerating the
homogeneous `2 × 2` minor equations of a partially observed matrix `(A, Ω)`. -/
abbrev ExtractableRowIdx [LinearOrder R_idx] (Ω : Finset (R_idx × C_idx)) : Type _ :=
  { r : C_idx × R_idx × R_idx // (r.2.1, r.1) ∈ Ω ∧ (r.2.2, r.1) ∈ Ω ∧ r.2.1 < r.2.2 }

/-- First observed row index `⟨r.1.2.1, _⟩ : obsRows Ω` of a minor equation `r`. -/
def ExtractableRowIdx.fstObsRow [DecidableEq R_idx] [LinearOrder R_idx]
    {Ω : Finset (R_idx × C_idx)} (r : ExtractableRowIdx Ω) : obsRows Ω :=
  ⟨r.1.2.1, mem_obsRows.mpr ⟨r.1.1, r.2.1⟩⟩

/-- Second observed row index `⟨r.1.2.2, _⟩ : obsRows Ω` of a minor equation `r`. -/
def ExtractableRowIdx.sndObsRow [DecidableEq R_idx] [LinearOrder R_idx]
    {Ω : Finset (R_idx × C_idx)} (r : ExtractableRowIdx Ω) : obsRows Ω :=
  ⟨r.1.2.2, mem_obsRows.mpr ⟨r.1.1, r.2.2.1⟩⟩

@[simp] theorem ExtractableRowIdx.val_fstObsRow [DecidableEq R_idx] [LinearOrder R_idx]
    {Ω : Finset (R_idx × C_idx)} (r : ExtractableRowIdx Ω) :
    (r.fstObsRow : R_idx) = r.1.2.1 := by rfl

@[simp] theorem ExtractableRowIdx.val_sndObsRow [DecidableEq R_idx] [LinearOrder R_idx]
    {Ω : Finset (R_idx × C_idx)} (r : ExtractableRowIdx Ω) :
    (r.sndObsRow : R_idx) = r.1.2.2 := by rfl

theorem ExtractableRowIdx.fstObsRow_ne_sndObsRow [DecidableEq R_idx] [LinearOrder R_idx]
    {Ω : Finset (R_idx × C_idx)} (r : ExtractableRowIdx Ω) : r.fstObsRow ≠ r.sndObsRow :=
  fun h ↦ r.2.2.2.ne (congrArg Subtype.val h)

/-- Sparse coefficient matrix `B : Matrix (ExtractableRowIdx Ω) (obsRows Ω) ℝ` whose nullspace
`Bx = 0` encodes the `2 × 2` minor linear system `A i j * x i' - A i' j * x i = 0`. -/
def extractableSysMatrix [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    Matrix (ExtractableRowIdx Ω) (obsRows Ω) ℝ :=
  Matrix.of fun r s ↦
    if s.1 = r.1.2.1 then -A r.1.2.2 r.1.1 else if s.1 = r.1.2.2 then A r.1.2.1 r.1.1 else 0

theorem extractableSysMatrix_def [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSysMatrix A Ω = Matrix.of fun r s ↦
      if s.1 = r.1.2.1 then -A r.1.2.2 r.1.1 else if s.1 = r.1.2.2 then A r.1.2.1 r.1.1 else 0 :=
  by rfl

@[simp, grind =] theorem extractableSysMatrix_apply [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (r : ExtractableRowIdx Ω) (s : obsRows Ω) :
    extractableSysMatrix A Ω r s =
      if s.1 = r.1.2.1 then -A r.1.2.2 r.1.1 else if s.1 = r.1.2.2 then A r.1.2.1 r.1.1 else 0 :=
  by rfl

/-- Evaluating `extractableSysMatrix A Ω *ᵥ x` at row `r = (j, i, i')` produces the `2 × 2` minor
`A i j * x i' - A i' j * x i`. -/
theorem extractableSysMatrix_mulVec_apply [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx))
    (x : obsRows Ω → ℝ) (r : ExtractableRowIdx Ω) :
    (extractableSysMatrix A Ω *ᵥ x) r =
      A r.1.2.1 r.1.1 * x ⟨r.1.2.2, mem_obsRows.mpr ⟨r.1.1, r.2.2.1⟩⟩ -
        A r.1.2.2 r.1.1 * x ⟨r.1.2.1, mem_obsRows.mpr ⟨r.1.1, r.2.1⟩⟩ := by
  classical
  have hne : r.fstObsRow ≠ r.sndObsRow := r.fstObsRow_ne_sndObsRow
  have hlt_ne : r.1.2.2 ≠ r.1.2.1 := r.2.2.2.ne'
  rw [mulVec, dotProduct]
  have hsupp : ∀ s : obsRows Ω, s ∉ ({r.fstObsRow, r.sndObsRow} : Finset (obsRows Ω)) →
      extractableSysMatrix A Ω r s * x s = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 : s.1 ≠ r.1.2.1 := fun h ↦ hs.1 (Subtype.ext h)
    have h2 : s.1 ≠ r.1.2.2 := fun h ↦ hs.2 (Subtype.ext h)
    simp [extractableSysMatrix_apply, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsupp s hs), Finset.sum_pair hne]
  simp only [extractableSysMatrix_apply, ExtractableRowIdx.val_fstObsRow,
    ExtractableRowIdx.val_sndObsRow, ↓reduceIte, hlt_ne]
  ring_nf
  rfl

/-- Every row of `extractableSysMatrix A Ω` has at most two nonzero entries. -/
theorem card_filter_extractableSysMatrix_ne_zero_le_two [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (r : ExtractableRowIdx Ω) :
    (Finset.univ.filter fun s ↦ extractableSysMatrix A Ω r s ≠ 0).card ≤ 2 := by
  classical
  have hsub : (Finset.univ.filter fun s ↦ extractableSysMatrix A Ω r s ≠ 0) ⊆
      {r.fstObsRow, r.sndObsRow} := by
    intro s hs
    have hne : extractableSysMatrix A Ω r s ≠ 0 := (Finset.mem_filter.mp hs).2
    rw [extractableSysMatrix_apply] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : s.1 = r.1.2.1
    · exact Or.inl (Subtype.ext h1)
    · by_cases h2 : s.1 = r.1.2.2
      · exact Or.inr (Subtype.ext h2)
      · simp [h1, h2] at hne
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Total number of `2 × 2` minor equations:
`Fintype.card (ExtractableRowIdx Ω) = ∑ j ∈ obsCols Ω, (obsColSlice Ω j).card.choose 2`. -/
theorem card_extractableRowIdx [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    [Fintype C_idx] [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    Fintype.card (ExtractableRowIdx Ω) =
      ∑ j ∈ obsCols Ω, (obsColSlice Ω j).card.choose 2 := by
  let rowSet (j : C_idx) : Finset R_idx := (obsColSlice Ω j).image Prod.fst
  have hcard_rowSet (j : C_idx) : (rowSet j).card = (obsColSlice Ω j).card := by
    refine Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_
    have hp' : p ∈ obsColSlice Ω j := Finset.mem_coe.mp hp
    have hq' : q ∈ obsColSlice Ω j := Finset.mem_coe.mp hq
    exact Prod.ext hpq ((mem_obsColSlice.mp hp').2.trans (mem_obsColSlice.mp hq').2.symm)
  let fiber (j : C_idx) : Finset (C_idx × R_idx × R_idx) :=
    ((rowSet j ×ˢ rowSet j).filter fun p ↦ p.1 < p.2).map
      ⟨fun p ↦ (j, p.1, p.2), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : Set.PairwiseDisjoint (obsCols Ω : Set C_idx) fiber := by
    intro j₁ _ j₂ _ hj
    change Disjoint (fiber j₁) (fiber j₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h2⟩
    exact hj (Prod.mk.inj h2).1.symm
  have huniv :
      (Finset.univ.filter fun r : C_idx × R_idx × R_idx ↦
        (r.2.1, r.1) ∈ Ω ∧ (r.2.2, r.1) ∈ Ω ∧ r.2.1 < r.2.2) = (obsCols Ω).biUnion fiber := by
    ext ⟨j, i₁, i₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_obsCols,
      fiber, Finset.mem_map, Finset.mem_product, rowSet, Finset.mem_image, mem_obsColSlice]
    constructor
    · rintro ⟨h1, h2, hlt⟩
      exact ⟨j, ⟨i₁, h1⟩, (i₁, i₂),
        ⟨⟨⟨(i₁, j), ⟨h1, rfl⟩, rfl⟩, ⟨(i₂, j), ⟨h2, rfl⟩, rfl⟩⟩, hlt⟩, rfl⟩
    · rintro ⟨j', _, ⟨a, b⟩, ⟨⟨⟨p, ⟨hpΩ, hp2⟩, hp1⟩, ⟨q, ⟨hqΩ, hq2⟩, hq1⟩⟩, hlt⟩, heq⟩
      have hj' : j' = j := (Prod.mk.inj heq).1
      have hab : (a, b) = (i₁, i₂) := (Prod.mk.inj heq).2
      have ha : a = i₁ := (Prod.mk.inj hab).1
      have hb : b = i₂ := (Prod.mk.inj hab).2
      subst hj' ha hb
      have hp_eq : (a, j') = p := Prod.ext hp1.symm hp2.symm
      have hq_eq : (b, j') = q := Prod.ext hq1.symm hq2.symm
      exact ⟨hp_eq ▸ hpΩ, hq_eq ▸ hqΩ, hlt⟩
  rw [Fintype.card_subtype, huniv, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_map, Finset.card_product_filter_lt, hcard_rowSet]

/-- Solution subspace in `obsRows Ω → ℝ` of the homogeneous `2 × 2` minor linear system
`A i j * x i' - A i' j * x i = 0` for `(i, j), (i', j) ∈ Ω` with `i < i'`. -/
def extractableSolSubspace [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    Submodule ℝ (obsRows Ω → ℝ) where
  carrier := { x | ∀ (i i' : obsRows Ω) (j : C_idx),
    (i.1, j) ∈ Ω → (i'.1, j) ∈ Ω → i.1 < i'.1 → A i.1 j * x i' - A i'.1 j * x i = 0 }
  add_mem' hx hy i i' j hi hi' hlt := by
    have h1 := hx i i' j hi hi' hlt
    have h2 := hy i i' j hi hi' hlt
    simp only [Pi.add_apply]; linarith
  zero_mem' _ _ _ _ _ _ := by simp
  smul_mem' c x hx i i' j hi hi' hlt := by
    have h1 := hx i i' j hi hi' hlt
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      A i.1 j * (c * x i') - A i'.1 j * (c * x i) =
          c * (A i.1 j * x i' - A i'.1 j * x i) := by ring
      _ = 0 := by rw [h1, mul_zero]

theorem mem_extractableSolSubspace_def [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {x : obsRows Ω → ℝ} :
    x ∈ extractableSolSubspace A Ω ↔ ∀ (i i' : obsRows Ω) (j : C_idx),
      (i.1, j) ∈ Ω → (i'.1, j) ∈ Ω → i.1 < i'.1 → A i.1 j * x i' - A i'.1 j * x i = 0 := Iff.rfl

@[simp, grind =] theorem mem_extractableSolSubspace_iff [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {x : obsRows Ω → ℝ} :
    x ∈ extractableSolSubspace A Ω ↔ ∀ (i i' : obsRows Ω) (j : C_idx),
      (i.1, j) ∈ Ω → (i'.1, j) ∈ Ω → i.1 < i'.1 → A i.1 j * x i' - A i'.1 j * x i = 0 := Iff.rfl

/-- Order-free characterization of `extractableSolSubspace A Ω`: `x : obsRows Ω → ℝ` belongs to the
minor solution subspace iff `A i.1 j * x i' = A i'.1 j * x i` for all `(i.1, j), (i'.1, j) ∈ Ω`. -/
theorem mem_extractableSolSubspace_iff_forall [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {x : obsRows Ω → ℝ} :
    x ∈ extractableSolSubspace A Ω ↔ ∀ (i i' : obsRows Ω) (j : C_idx),
      (i.1, j) ∈ Ω → (i'.1, j) ∈ Ω → A i.1 j * x i' = A i'.1 j * x i := by
  rw [mem_extractableSolSubspace_iff]
  refine ⟨fun hx i i' j hi hi' ↦ ?_, fun hx i i' j hi hi' _ ↦ sub_eq_zero.mpr (hx i i' j hi hi')⟩
  rcases lt_trichotomy i.1 i'.1 with hlt | heq | hgt
  · exact sub_eq_zero.mp (hx i i' j hi hi' hlt)
  · exact Subtype.ext heq ▸ rfl
  · exact (sub_eq_zero.mp (hx i' i j hi' hi hgt)).symm

/-- The minor solution subspace `extractableSolSubspace A Ω` is independent of the choice of
linear order on `R_idx`. -/
theorem extractableSolSubspace_eq_of_linearOrder [DecidableEq R_idx]
    (l₁ l₂ : LinearOrder R_idx) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    @extractableSolSubspace R_idx C_idx _ l₁ A Ω =
      @extractableSolSubspace R_idx C_idx _ l₂ A Ω := by
  ext x
  rw [@mem_extractableSolSubspace_iff_forall R_idx C_idx _ l₁,
    @mem_extractableSolSubspace_iff_forall R_idx C_idx _ l₂]

/-- Scaling `A` by any nonzero real scalar `c` leaves `extractableSolSubspace` unchanged. -/
@[simp] theorem extractableSolSubspace_smul_of_ne_zero [DecidableEq R_idx] [LinearOrder R_idx]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    extractableSolSubspace (c • A) Ω = extractableSolSubspace A Ω := by
  ext x
  simp only [mem_extractableSolSubspace_iff_forall, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact forall_congr' fun i ↦ forall_congr' fun i' ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ mul_right_inj' hc

/-- The nullspace of `(extractableSysMatrix A Ω).mulVecLin` coincides with
`extractableSolSubspace A Ω`. -/
@[simp] theorem ker_mulVecLin_extractableSysMatrix [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    LinearMap.ker (extractableSysMatrix A Ω).mulVecLin = extractableSolSubspace A Ω := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply,
    extractableSysMatrix_mulVec_apply, mem_extractableSolSubspace_iff]
  exact ⟨fun hx i i' j hi hi' hlt ↦ by simpa using hx ⟨(j, i.1, i'.1), hi, hi', hlt⟩,
    fun hx ⟨⟨j, i₁, i₂⟩, hi₁, hi₂, hlt⟩ ↦
      hx ⟨i₁, mem_obsRows.mpr ⟨j, hi₁⟩⟩ ⟨i₂, mem_obsRows.mpr ⟨j, hi₂⟩⟩ j hi₁ hi₂ hlt⟩

/-- A partially observed matrix `(A, Ω)` is *rank-one extractable* if the solution subspace
`extractableSolSubspace A Ω` of its `2 × 2` minor linear system has dimension `1`. -/
def IsRankOneExtractable [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) : Prop :=
  Module.finrank ℝ (extractableSolSubspace A Ω) = 1

theorem isRankOneExtractable_def [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    IsRankOneExtractable A Ω ↔ Module.finrank ℝ (extractableSolSubspace A Ω) = 1 := Iff.rfl

@[simp, grind =] theorem isRankOneExtractable_iff [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} :
    IsRankOneExtractable A Ω ↔ Module.finrank ℝ (extractableSolSubspace A Ω) = 1 := Iff.rfl

/-- Vector-level characterization of rank-one extractability: `(A, Ω)` is rank-one extractable iff
`extractableSolSubspace A Ω` contains a nonzero vector spanning every solution. -/
theorem isRankOneExtractable_iff_exists_nonzero_span [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} :
    IsRankOneExtractable A Ω ↔ ∃ v ∈ extractableSolSubspace A Ω, v ≠ 0 ∧
      ∀ w ∈ extractableSolSubspace A Ω, ∃ c : ℝ, c • v = w := by
  rw [isRankOneExtractable_iff, finrank_eq_one_iff']
  constructor
  · rintro ⟨⟨v, hv⟩, hvne, hspan⟩
    refine ⟨v, hv, fun h0 ↦ hvne (Subtype.ext h0), fun w hw ↦ ?_⟩
    obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨v, hv, hvne, hspan⟩
    refine ⟨⟨v, hv⟩, fun h0 ↦ hvne (congrArg Subtype.val h0), fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hspan w hw
    exact ⟨c, Subtype.ext hc⟩

/-- Every rank-one extractable matrix admits a nontrivial solution to the `2 × 2` minor system. -/
theorem IsRankOneExtractable.exists_ne_zero [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} (hext : IsRankOneExtractable A Ω) :
    ∃ v ∈ extractableSolSubspace A Ω, v ≠ 0 := by
  obtain ⟨v, hv, hvne, _⟩ := isRankOneExtractable_iff_exists_nonzero_span.mp hext
  exact ⟨v, hv, hvne⟩

/-- When `(A, Ω)` is rank-one extractable, any solution `w` of the `2 × 2` minor system is a scalar
multiple of any fixed nontrivial solution `v`. -/
theorem IsRankOneExtractable.exists_smul_eq [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} (hext : IsRankOneExtractable A Ω)
    {v w : obsRows Ω → ℝ} (hv : v ∈ extractableSolSubspace A Ω) (hvne : v ≠ 0)
    (hw : w ∈ extractableSolSubspace A Ω) : ∃ c : ℝ, w = c • v := by
  obtain ⟨u, _, _, hspan⟩ := isRankOneExtractable_iff_exists_nonzero_span.mp hext
  obtain ⟨c₁, rfl⟩ := hspan v hv
  obtain ⟨c₂, rfl⟩ := hspan w hw
  have hc₁ : c₁ ≠ 0 := fun h ↦ hvne (by simp [h])
  exact ⟨c₂ / c₁, by rw [smul_smul, div_mul_cancel₀ _ hc₁]⟩

/-- Rank-one extractability is independent of the choice of linear order on `R_idx`. -/
theorem isRankOneExtractable_iff_of_linearOrder [DecidableEq R_idx]
    (l₁ l₂ : LinearOrder R_idx) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    @IsRankOneExtractable R_idx C_idx _ l₁ A Ω ↔
      @IsRankOneExtractable R_idx C_idx _ l₂ A Ω := by
  rw [@isRankOneExtractable_iff R_idx C_idx _ l₁, @isRankOneExtractable_iff R_idx C_idx _ l₂,
    extractableSolSubspace_eq_of_linearOrder l₁ l₂ A Ω]

/-- Rank-one extractability is invariant under scaling `A` by any nonzero scalar `c`. -/
theorem isRankOneExtractable_smul_iff [DecidableEq R_idx] [LinearOrder R_idx]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    IsRankOneExtractable (c • A) Ω ↔ IsRankOneExtractable A Ω := by
  rw [isRankOneExtractable_iff, isRankOneExtractable_iff,
    extractableSolSubspace_smul_of_ne_zero hc]

/-- Rank-nullity identity for the `2 × 2` minor system matrix:
`(extractableSysMatrix A Ω).rank + finrank (extractableSolSubspace A Ω) = (obsRows Ω).card`. -/
theorem rank_extractableSysMatrix_add_finrank_extractableSolSubspace
    [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    (extractableSysMatrix A Ω).rank + Module.finrank ℝ (extractableSolSubspace A Ω) =
      (obsRows Ω).card := by
  have hrn := (extractableSysMatrix A Ω).mulVecLin.finrank_range_add_finrank_ker
  rwa [ker_mulVecLin_extractableSysMatrix, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    at hrn

/-- Matrix-rank characterization of rank-one extractability: `(A, Ω)` is rank-one extractable if
and only if `(extractableSysMatrix A Ω).rank + 1 = (obsRows Ω).card`. -/
theorem isRankOneExtractable_iff_rank_add_one [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    IsRankOneExtractable A Ω ↔ (extractableSysMatrix A Ω).rank + 1 = (obsRows Ω).card := by
  have hrn := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  rw [isRankOneExtractable_iff]; omega

/-- Reindexing invariance of `finrank (extractableSolSubspace A Ω)` under equivalences of the
observed row and column sets preserving membership in `Ω` and observed matrix entries. -/
theorem finrank_extractableSolSubspace_eq_of_obsEquiv {R₁ C₁ R₂ C₂ : Type*}
    [DecidableEq R₁] [LinearOrder R₁] [DecidableEq C₁]
    [DecidableEq R₂] [LinearOrder R₂] [DecidableEq C₂]
    {A₁ : Matrix R₁ C₁ ℝ} {Ω₁ : Finset (R₁ × C₁)} {A₂ : Matrix R₂ C₂ ℝ} {Ω₂ : Finset (R₂ × C₂)}
    (eR : obsRows Ω₁ ≃ obsRows Ω₂) (eC : obsCols Ω₁ ≃ obsCols Ω₂)
    (hΩ : ∀ (i : obsRows Ω₁) (j : obsCols Ω₁), (i.1, j.1) ∈ Ω₁ ↔ ((eR i).1, (eC j).1) ∈ Ω₂)
    (hA : ∀ (i : obsRows Ω₁) (j : obsCols Ω₁),
      (i.1, j.1) ∈ Ω₁ → A₁ i.1 j.1 = A₂ (eR i).1 (eC j).1) :
    Module.finrank ℝ (extractableSolSubspace A₁ Ω₁) =
      Module.finrank ℝ (extractableSolSubspace A₂ Ω₂) := by
  let L : (obsRows Ω₂ → ℝ) ≃ₗ[ℝ] (obsRows Ω₁ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eR
  have hsub : (extractableSolSubspace A₂ Ω₂).map (L : (obsRows Ω₂ → ℝ) →ₗ[ℝ] _) =
      extractableSolSubspace A₁ Ω₁ := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_extractableSolSubspace_iff_forall]
    constructor
    · rintro ⟨y, hy, rfl⟩ i i' j hi hi'
      let j₁ : obsCols Ω₁ := ⟨j, mem_obsCols.mpr ⟨i.1, hi⟩⟩
      have h1 : A₁ i.1 j = A₂ (eR i).1 (eC j₁).1 := hA i j₁ hi
      have h2 : A₁ i'.1 j = A₂ (eR i').1 (eC j₁).1 := hA i' j₁ hi'
      change A₁ i.1 j * y (eR i') = A₁ i'.1 j * y (eR i)
      rw [h1, h2]
      exact hy (eR i) (eR i') (eC j₁).1 ((hΩ i j₁).mp hi) ((hΩ i' j₁).mp hi')
    · intro hx
      refine ⟨x ∘ eR.symm, fun i₂ i'₂ j₂ hi₂ hi'₂ ↦ ?_, by ext i; simp [L]⟩
      let j' : obsCols Ω₂ := ⟨j₂, mem_obsCols.mpr ⟨i₂.1, hi₂⟩⟩
      have hj' : ((eC (eC.symm j')).1 : C₂) = j₂ := by simp [j']
      have hi₁ : ((eR.symm i₂).1, (eC.symm j').1) ∈ Ω₁ :=
        (hΩ (eR.symm i₂) (eC.symm j')).mpr (by simpa [hj'] using hi₂)
      have hi'₁ : ((eR.symm i'₂).1, (eC.symm j').1) ∈ Ω₁ :=
        (hΩ (eR.symm i'₂) (eC.symm j')).mpr (by simpa [hj'] using hi'₂)
      have h1 : A₁ (eR.symm i₂).1 (eC.symm j').1 = A₂ i₂.1 j₂ := by
        simpa [hj'] using hA (eR.symm i₂) (eC.symm j') hi₁
      have h2 : A₁ (eR.symm i'₂).1 (eC.symm j').1 = A₂ i'₂.1 j₂ := by
        simpa [hj'] using hA (eR.symm i'₂) (eC.symm j') hi'₁
      have heq := hx (eR.symm i₂) (eR.symm i'₂) (eC.symm j').1 hi₁ hi'₁
      rwa [h1, h2] at heq
  exact ((L.submoduleMap (extractableSolSubspace A₂ Ω₂)).trans
    (LinearEquiv.ofEq _ _ hsub)).symm.finrank_eq

end MinorSystem

end Papers.arxiv_2604_23104
