module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.AdjacencyRowSpace
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Parter Vertices, Nut-Graph Adjunction, and Necessary Conditions

This module formalizes the Section 2 definitions and background results of
Akansha–Sivakumar (`arXiv:2601.02746v1`), working inside `namespace Papers.arxiv_2601_02746` on
canonical `SimpleGraph` and `PaperLib` adjacency row-space and main-eigenvalue carriers under
standard Lean axioms.

## Main declarations

- **Vectors, main eigenvalues, and vertex adjunction**: `IsFullVector`, `IsFullMatrix`,
  `isMainEigenvalue_zero_iff` (on `SimpleGraph.IsMainEigenvalue`), `charVec`, `addVertex`,
  `addVertices`, `IsParterVertex`.
- **Nullity-one criterion (`lem:nul1`)**: `finrank_ker_eq_one_of_full_ker`,
  `adjNullity_eq_one_of_full_ker`.
- **Parter vertex characterization (`parterchar`)**: `not_isParterVertex_iff_mem_adjRowSpace`,
  `parterchar`.
- **Two-neighbor nut-graph construction (`thm:nut_construction`)**:
  `isNutGraph_addVertex_two_iff`.
- **Necessary conditions for ACK counterexamples (`neccon`)**:
  `SatisfiesCounterexampleConds`, `satisfiesCounterexampleConds_of_not_hasAckRowSpaceVec`.

## Source correspondence

Corresponds to `arxivsub.tex` (`sec:prel`, lines 113–242):
- Preliminaries items 1–8: `IsFullVector`, `IsFullMatrix`, `SimpleGraph.IsMainEigenvalue`,
  `addVertex`, `IsParterVertex`, `charVec`.
- Item 2(b) (`thm:nut_construction`): `isNutGraph_addVertex_two_iff`.
- Theorem 1 (`parterchar`): `not_isParterVertex_iff_mem_adjRowSpace`, `parterchar`.
- Lemma 1 (`nul1`): `finrank_ker_eq_one_of_full_ker`, `adjNullity_eq_one_of_full_ker`.
- Theorem 2 (`neccon`): `SatisfiesCounterexampleConds`,
  `satisfiesCounterexampleConds_of_not_hasAckRowSpaceVec`.

## Formalization Notes

None in this module (Theorem 1 holds unconditionally even without singularity or non-isolation).
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Basic Definitions: Full Vectors/Matrices, Main Eigenvalues, Characteristic Vectors -/

/-- A real vector `x : V → ℝ` is **full** if every coordinate is nonzero. -/
def IsFullVector {V : Type*} (x : V → ℝ) : Prop :=
  ∀ v : V, x v ≠ 0

/-- Definitional expansion of `IsFullVector`. -/
theorem isFullVector_def {V : Type*} (x : V → ℝ) :
    IsFullVector x = (∀ v : V, x v ≠ 0) := by
  rfl

/-- Characterization of `IsFullVector`. -/
@[simp]
theorem isFullVector_iff {V : Type*} (x : V → ℝ) :
    IsFullVector x ↔ ∀ v : V, x v ≠ 0 := by
  rfl

/-- A real matrix `A : Matrix V W ℝ` is **full** if all its entries are nonzero. -/
def IsFullMatrix {V W : Type*} (A : Matrix V W ℝ) : Prop :=
  ∀ i : V, ∀ j : W, A i j ≠ 0

/-- Definitional expansion of `IsFullMatrix`. -/
theorem isFullMatrix_def {V W : Type*} (A : Matrix V W ℝ) :
    IsFullMatrix A = (∀ i : V, ∀ j : W, A i j ≠ 0) := by
  rfl

/-- Characterization of `IsFullMatrix`. -/
@[simp]
theorem isFullMatrix_iff {V W : Type*} (A : Matrix V W ℝ) :
    IsFullMatrix A ↔ ∀ i : V, ∀ j : W, A i j ≠ 0 := by
  rfl

private lemma classical_adjMatrix_eq {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ V G d₁ _ _ = @SimpleGraph.adjMatrix ℝ V G d₂ _ _ := by
  congr

/-- `0` is a main eigenvalue of `G` iff there exists a kernel vector with nonzero entry sum. -/
theorem isMainEigenvalue_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsMainEigenvalue 0 ↔ ∃ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 ∧ ∑ v : V, x v ≠ 0 := by
  simp [SimpleGraph.isMainEigenvalue_iff]

/-- The `{0, 1}` characteristic vector `χ_S : V → ℝ` of a finite subset `S : Finset V`. -/
noncomputable def charVec {V : Type*} (S : Finset V) (v : V) : ℝ :=
  by classical exact if v ∈ S then 1 else 0

/-- Definitional expansion of `charVec`. -/
theorem charVec_def {V : Type*} (S : Finset V) :
    charVec S = fun v ↦ by classical exact if v ∈ S then 1 else 0 := by
  rfl

/-- Evaluation of `charVec S` at `v`. -/
@[simp]
theorem charVec_apply {V : Type*} (S : Finset V) [DecidablePred (· ∈ S)] (v : V) :
    charVec S v = if v ∈ S then 1 else 0 := by
  rw [charVec_def]
  dsimp only
  congr

/-- `charVec S v` takes only values `0` or `1`. -/
theorem charVec_zero_or_one {V : Type*} (S : Finset V) (v : V) :
    charVec S v = 0 ∨ charVec S v = 1 := by
  classical
  rw [charVec_apply]
  split_ifs <;> simp

/-- `charVec S` is nonzero iff `S` is nonempty. -/
@[simp]
theorem charVec_ne_zero_iff {V : Type*} (S : Finset V) :
    charVec S ≠ 0 ↔ S.Nonempty := by
  classical
  constructor
  · intro hne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    apply hne
    ext v
    simp [charVec_apply]
  · rintro ⟨v, hv⟩ h0
    have := congrFun h0 v
    simp [charVec_apply, hv] at this

/-- Dot product of `charVec S` with a vector `x` equals `∑ v ∈ S, x v`. -/
@[simp]
theorem charVec_dotProduct {V : Type*} [Fintype V] (S : Finset V) (x : V → ℝ) :
    charVec S ⬝ᵥ x = ∑ v ∈ S, x v := by
  classical
  simp only [dotProduct, charVec_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

/-- Dot product of `x` with `charVec S` equals `∑ v ∈ S, x v`. -/
@[simp]
theorem dotProduct_charVec {V : Type*} [Fintype V] (x : V → ℝ) (S : Finset V) :
    x ⬝ᵥ charVec S = ∑ v ∈ S, x v := by
  rw [dotProduct_comm, charVec_dotProduct]

/-- `charVec S` equals row `u` of `G.adjMatrix ℝ` iff `S = G.neighborFinset u`. -/
theorem charVec_eq_adjMatrix_row_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : V) :
    charVec S = G.adjMatrix ℝ u ↔ S = G.neighborFinset u := by
  classical
  constructor
  · intro h
    ext v
    have hv := congrFun h v
    simp only [charVec_apply, adjMatrix_apply] at hv
    rw [mem_neighborFinset]
    split_ifs at hv with h1 h2 h2
    · exact iff_of_true h1 h2
    · norm_num at hv
    · norm_num at hv
    · exact iff_of_false h1 h2
  · rintro rfl
    ext v
    simp [charVec_apply, adjMatrix_apply, mem_neighborFinset]

/-! ### 2. Single and Multiple Vertex Adjunction -/

/-- Adjoining a single new vertex `none` to `G : SimpleGraph V` with neighborhood `S.map .some`. -/
def addVertex {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v ∈ S
    | some u, none => u ∈ S
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

/-- Definitional expansion of `addVertex`. -/
theorem addVertex_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (a b : Option V) :
    (addVertex G S).Adj a b =
      match a, b with
      | some u, some v => G.Adj u v
      | none, some v => v ∈ S
      | some u, none => u ∈ S
      | none, none => False := by
  rfl

@[simp]
theorem addVertex_adj_some_some {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (addVertex G S).Adj (some u) (some v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem addVertex_adj_none_some {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    (addVertex G S).Adj none (some v) ↔ v ∈ S :=
  Iff.rfl

@[simp]
theorem addVertex_adj_some_none {V : Type*} (G : SimpleGraph V) (S : Finset V) (u : V) :
    (addVertex G S).Adj (some u) none ↔ u ∈ S :=
  Iff.rfl

theorem not_addVertex_adj_none_none {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    ¬ (addVertex G S).Adj none none := by
  rw [addVertex_def]
  exact not_false

/-- Decidable adjacency on `addVertex G S` whenever `G.Adj` and membership in `S` are decidable. -/
instance instDecidableRelAddVertexAdj {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ S)] :
    DecidableRel (addVertex G S).Adj
  | none, none => isFalse (not_addVertex_adj_none_none G S)
  | none, some v => decidable_of_iff (v ∈ S) (addVertex_adj_none_some G S v).symm
  | some u, none => decidable_of_iff (u ∈ S) (addVertex_adj_some_none G S u).symm
  | some u, some v => decidable_of_iff (G.Adj u v) (addVertex_adj_some_some G S u v).symm

/-- The neighbor finset of the new vertex `none` in `addVertex G S` is `S.map Embedding.some`. -/
@[simp]
theorem addVertex_neighborFinset_none {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel (addVertex G S).Adj] :
    (addVertex G S).neighborFinset none = S.map ⟨some, Option.some_injective V⟩ := by
  ext a
  rcases a with _ | v
  · simp [mem_neighborFinset]
  · simp [mem_neighborFinset]

/-- Adjoining a vertex adjacent to at least one vertex of a connected graph yields a connected
graph. -/
theorem connected_addVertex {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) : (addVertex G S).Connected := by
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨fun a b ↦ ?_⟩
  have hsome : ∀ u v : V, (addVertex G S).Reachable (some u) (some v) := by
    intro u v
    obtain ⟨w⟩ := hG u v
    exact ⟨w.map ⟨some, fun hadj ↦ hadj⟩⟩
  obtain ⟨s₀, hs₀⟩ := hS
  have hns : (addVertex G S).Reachable none (some s₀) :=
    Adj.reachable ((addVertex_adj_none_some G S s₀).mpr hs₀)
  rcases a with _ | u <;> rcases b with _ | v
  · exact Reachable.refl none
  · exact hns.trans (hsome s₀ v)
  · exact (hsome u s₀).trans hns.symm
  · exact hsome u v

/-- A universal vertex `r ∈ S` of `G` remains universal as `some r` in `addVertex G S`. -/
theorem IsUniversal.addVertex_some {V : Type*} {G : SimpleGraph V} {r : V} (hr : G.IsUniversal r)
    {S : Finset V} (hrS : r ∈ S) : (addVertex G S).IsUniversal (some r) := by
  intro a hne
  rcases a with _ | v
  · exact (addVertex_adj_some_none G S r).mpr hrS
  · exact (addVertex_adj_some_some G S r v).mpr (hr fun h ↦ hne (congrArg some h))

/-- Explicit block action of `(addVertex G S).adjMatrix ℝ` on `y : Option V → ℝ`. -/
theorem addVertex_adjMatrix_mulVec_some {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel (addVertex G S).Adj] [DecidableRel G.Adj] (y : Option V → ℝ) (u : V) :
    ((addVertex G S).adjMatrix ℝ *ᵥ y) (some u) =
      (G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v))) u + y none * charVec S u := by
  classical
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  have hmem : ∀ a : Option V,
      a ∈ (addVertex G S).neighborFinset (some u) ↔
        (a = none ∧ u ∈ S) ∨ ∃ v ∈ G.neighborFinset u, a = some v := by
    rintro (_ | v) <;> simp [mem_neighborFinset]
  by_cases hu : u ∈ S
  · have hsub : (addVertex G S).neighborFinset (some u) =
        insert none ((G.neighborFinset u).map ⟨some, Option.some_injective V⟩) := by
      ext a
      rw [Finset.mem_insert, Finset.mem_map, hmem]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v, hv, rfl⟩
      · rintro (rfl | ⟨v, hv, -, rfl⟩)
        · exact Or.inl ⟨rfl, hu⟩
        · exact Or.inr ⟨v, hv, rfl⟩
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_map]
    simp [charVec_apply, hu, add_comm]
  · have hsub : (addVertex G S).neighborFinset (some u) =
        (G.neighborFinset u).map ⟨some, Option.some_injective V⟩ := by
      ext a
      rw [Finset.mem_map, hmem]
      constructor
      · rintro (⟨-, h'⟩ | ⟨v, hv, rfl⟩)
        · exact absurd h' hu
        · exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, -, rfl⟩
        exact Or.inr ⟨v, hv, rfl⟩
    rw [hsub, Finset.sum_map]
    simp [charVec_apply, hu]

/-- Explicit value of `((addVertex G S).adjMatrix ℝ *ᵥ y) none`. -/
theorem addVertex_adjMatrix_mulVec_none {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel (addVertex G S).Adj] (y : Option V → ℝ) :
    ((addVertex G S).adjMatrix ℝ *ᵥ y) none = charVec S ⬝ᵥ (fun v ↦ y (some v)) := by
  classical
  rw [adjMatrix_mulVec_apply, addVertex_neighborFinset_none, Finset.sum_map, charVec_dotProduct]
  rfl

/-- Characterization of `(addVertex G S).adjMatrix ℝ *ᵥ y = 0` as block equations. -/
theorem addVertex_adjMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel (addVertex G S).Adj] [DecidableRel G.Adj] (y : Option V → ℝ) :
    (addVertex G S).adjMatrix ℝ *ᵥ y = 0 ↔
      G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) + y none • charVec S = 0 ∧
        charVec S ⬝ᵥ (fun v ↦ y (some v)) = 0 := by
  constructor
  · intro hy
    refine ⟨funext fun u ↦ ?_, ?_⟩
    · have h := congrFun hy (some u)
      rw [addVertex_adjMatrix_mulVec_some] at h
      simpa [mul_comm] using h
    · have h := congrFun hy none
      rw [addVertex_adjMatrix_mulVec_none] at h
      simpa using h
  · rintro ⟨h1, h2⟩
    ext a
    rcases a with _ | u
    · simpa [addVertex_adjMatrix_mulVec_none] using h2
    · have hu := congrFun h1 u
      rw [addVertex_adjMatrix_mulVec_some, Pi.zero_apply]
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hu

/-- Adjoining `k` independent new vertices `Sum.inr i` (`i : Fin k`) to `G : SimpleGraph V`
with respective neighborhoods `S i : Finset V`. -/
def addVertices {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V) :
    SimpleGraph (V ⊕ Fin k) where
  Adj a b :=
    match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr i => u ∈ S i
    | .inr i, .inl v => v ∈ S i
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | i) (v | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | i) h
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- Definitional expansion of `addVertices`. -/
theorem addVertices_def {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V)
    (a b : V ⊕ Fin k) :
    (addVertices G S).Adj a b =
      match a, b with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr i => u ∈ S i
      | .inr i, .inl v => v ∈ S i
      | .inr _, .inr _ => False := by
  rfl

@[simp]
theorem addVertices_adj_inl_inl {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V)
    (u v : V) :
    (addVertices G S).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem addVertices_adj_inl_inr {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V)
    (u : V) (i : Fin k) :
    (addVertices G S).Adj (.inl u) (.inr i) ↔ u ∈ S i :=
  Iff.rfl

@[simp]
theorem addVertices_adj_inr_inl {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V)
    (i : Fin k) (v : V) :
    (addVertices G S).Adj (.inr i) (.inl v) ↔ v ∈ S i :=
  Iff.rfl

@[simp]
theorem not_addVertices_adj_inr_inr {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Fin k → Finset V)
    (i j : Fin k) :
    ¬ (addVertices G S).Adj (.inr i) (.inr j) := by
  rw [addVertices_def]
  exact not_false

/-- Decidable adjacency on `addVertices G S`. -/
instance instDecidableRelAddVerticesAdj {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (S : Fin k → Finset V) [DecidableRel G.Adj] [∀ i, DecidablePred (· ∈ S i)] :
    DecidableRel (addVertices G S).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) (addVertices_adj_inl_inl G S u v).symm
  | .inl u, .inr i => decidable_of_iff (u ∈ S i) (addVertices_adj_inl_inr G S u i).symm
  | .inr i, .inl v => decidable_of_iff (v ∈ S i) (addVertices_adj_inr_inl G S i v).symm
  | .inr i, .inr j => isFalse (not_addVertices_adj_inr_inr G S i j)

/-- Characterization of `(addVertices G S).adjMatrix ℝ *ᵥ z = 0` as block equations. -/
theorem addVertices_adjMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (S : Fin k → Finset V)
    [DecidableRel (addVertices G S).Adj] [DecidableRel G.Adj] (z : V ⊕ Fin k → ℝ) :
    (addVertices G S).adjMatrix ℝ *ᵥ z = 0 ↔
      G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v)) +
          ∑ i : Fin k, z (.inr i) • charVec (S i) = 0 ∧
        ∀ i : Fin k, charVec (S i) ⬝ᵥ (fun v ↦ z (.inl v)) = 0 := by
  classical
  have hlhs : ∀ u : V,
      ((addVertices G S).adjMatrix ℝ *ᵥ z) (.inl u) =
        (G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v))) u +
          ∑ i : Fin k, z (.inr i) * charVec (S i) u := by
    intro u
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      addVertices_adj_inl_inl, addVertices_adj_inl_inr, charVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hrhs : ∀ i : Fin k,
      ((addVertices G S).adjMatrix ℝ *ᵥ z) (.inr i) =
        charVec (S i) ⬝ᵥ (fun v ↦ z (.inl v)) := by
    intro i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      addVertices_adj_inr_inl, not_addVertices_adj_inr_inr, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, charVec_apply, mul_comm]
  constructor
  · intro hz
    refine ⟨funext fun u ↦ ?_, fun i ↦ ?_⟩
    · have h := congrFun hz (.inl u)
      rw [hlhs u] at h
      simpa using h
    · have h := congrFun hz (.inr i)
      rw [hrhs i] at h
      exact h
  · rintro ⟨h1, h2⟩
    ext a
    rcases a with u | i
    · have hu := congrFun h1 u
      rw [hlhs u]
      simpa using hu
    · rw [hrhs i]
      exact h2 i

/-! ### 3. Parter Vertices and Lemma 1 (`nul1`) -/

/-- The newly adjoined vertex in `addVertex G S` is a **Parter vertex** (Sciriha et al., 2025)
if adjoining it decreases the real adjacency nullity by `1`. -/
def IsParterVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  (addVertex G S).adjNullity + 1 = G.adjNullity

/-- Definitional expansion of `IsParterVertex`. -/
theorem isParterVertex_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    IsParterVertex G S = ((addVertex G S).adjNullity + 1 = G.adjNullity) := by
  rfl

/-- Under `0 < G.adjNullity`, `IsParterVertex G S` is equivalent to `η(G + v) = η(G) - 1`. -/
theorem isParterVertex_iff_eq_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hpos : 0 < G.adjNullity) :
    IsParterVertex G S ↔ (addVertex G S).adjNullity = G.adjNullity - 1 := by
  rw [isParterVertex_def]
  omega

/-- **Lemma 1 (`nul1`)** for matrices: if `B : Matrix V V ℝ` is singular and every nonzero
vector in `ker B` is nowhere zero, then `dim ker B = 1`. -/
theorem finrank_ker_eq_one_of_full_ker {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hsing : ¬ IsUnit B.det)
    (hfull : ∀ x : V → ℝ, B *ᵥ x = 0 → x ≠ 0 → ∀ v : V, x v ≠ 0) :
    Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 1 := by
  have hne_V : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hsing (by simp [Matrix.det_isEmpty])
  obtain ⟨v₀⟩ := hne_V
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    have hdet0 : B.det = 0 := by
      by_contra hd
      exact hsing (isUnit_iff_ne_zero.mpr hd)
    obtain ⟨x, hx_ne, hx_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact ⟨⟨x, hx_ker⟩, fun h0 ↦ hx_ne (congrArg Subtype.val h0)⟩
  by_contra hne1
  have hge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by omega
  have hex2 : ∃ y z : LinearMap.ker B.mulVecLin, LinearIndependent ℝ ![y, z] := by
    let b := Module.Basis.ofVectorSpace ℝ (LinearMap.ker B.mulVecLin)
    let ι := Module.Basis.ofVectorSpaceIndex ℝ (LinearMap.ker B.mulVecLin)
    have hfin : Finite ι := Module.Finite.finite_basis b
    let _ := Fintype.ofFinite ι
    have hcard : 2 ≤ Fintype.card ι := by
      simpa [Module.finrank_eq_card_basis b] using hge2
    have h1lt : 1 < Fintype.card ι := by omega
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1lt
    refine ⟨b i, b j, ?_⟩
    have hli_comp : LinearIndependent ℝ (b ∘ ![i, j]) :=
      b.linearIndependent.comp (![i, j]) (fun a c hab ↦ by
        fin_cases a <;> fin_cases c
        · rfl
        · exact absurd hab hij
        · exact absurd hab.symm hij
        · rfl)
    have heq : (b ∘ ![i, j]) = ![b i, b j] := by
      ext k
      fin_cases k <;> rfl
    rwa [heq] at hli_comp
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩, hli⟩ := hex2
  have hy_ne : y ≠ 0 := by
    intro h0
    have := hli.ne_zero (0 : Fin 2)
    exact this (Subtype.ext h0)
  have hz_ne : z ≠ 0 := by
    intro h0
    have := hli.ne_zero (1 : Fin 2)
    exact this (Subtype.ext h0)
  have hy0 : y v₀ ≠ 0 := hfull y hy hy_ne v₀
  have hz0 : z v₀ ≠ 0 := hfull z hz hz_ne v₀
  let w : V → ℝ := z v₀ • y - y v₀ • z
  have hw_ker : B *ᵥ w = 0 := by
    have hy' : B *ᵥ y = 0 := hy
    have hz' : B *ᵥ z = 0 := hz
    simp only [w, mulVec_sub, mulVec_smul, hy', hz', smul_zero, sub_zero]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcomb := Fintype.linearIndependent_iff.mp hli ![z v₀, -y v₀] (by
      rw [Fin.sum_univ_two]
      ext v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply]
      have hvw := congrFun hw0 v
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvw
      linarith) 0
    exact hz0 hcomb
  exact hfull w hw_ker hw_ne v₀ (by simp [w, mul_comm])

/-- **Lemma 1 (`nul1`)** for graphs: a singular finite graph whose nonzero kernel vectors are
nowhere zero has `adjNullity = 1`. -/
theorem adjNullity_eq_one_of_full_ker {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hsing : ¬ IsUnit (G.adjMatrix ℝ).det)
    (hfull : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x ≠ 0 → ∀ v : V, x v ≠ 0) :
    G.adjNullity = 1 := by
  rw [adjNullity_eq_finrank_ker]
  exact finrank_ker_eq_one_of_full_ker hsing hfull

/-! ### 4. Theorem 1: Parter Vertex Characterization (`parterchar`) -/

private lemma ker_addVertex_of_mem_adjRowSpace {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel (addVertex G S).Adj] [DecidableRel G.Adj]
    (hmem : charVec S ∈ G.adjRowSpace) :
    ∃ u : V → ℝ, G.adjMatrix ℝ *ᵥ u = charVec S ∧
      ∀ y : Option V → ℝ,
        (addVertex G S).adjMatrix ℝ *ᵥ y = 0 ↔
          (∃ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 ∧
            (fun v ↦ y (some v)) = x - y none • u) ∧
            y none * (charVec S ⬝ᵥ u) = 0 := by
  rw [adjRowSpace_eq_range_mulVecLin] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hu' : G.adjMatrix ℝ *ᵥ u = charVec S := hu
  refine ⟨u, hu', fun y ↦ ?_⟩
  rw [addVertex_adjMatrix_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    let x : V → ℝ := (fun v ↦ y (some v)) + y none • u
    have hx_ker : G.adjMatrix ℝ *ᵥ x = 0 := by
      simp only [x, mulVec_add, mulVec_smul]
      rw [hu']
      exact h1
    have hy_eq : (fun v ↦ y (some v)) = x - y none • u := by
      ext v; simp [x]
    have hxu : charVec S ⬝ᵥ x = 0 := by
      rw [← hu', dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq,
        hx_ker, zero_dotProduct]
    have h2' : charVec S ⬝ᵥ x - y none * (charVec S ⬝ᵥ u) = 0 := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub, ← hy_eq]
      exact h2
    rw [hxu, zero_sub, neg_eq_zero] at h2'
    exact ⟨⟨x, hx_ker, hy_eq⟩, h2'⟩
  · rintro ⟨⟨x, hx_ker, hy_eq⟩, hq⟩
    have hxu : charVec S ⬝ᵥ x = 0 := by
      rw [← hu', dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq,
        hx_ker, zero_dotProduct]
    refine ⟨?_, ?_⟩
    · rw [hy_eq, mulVec_sub, mulVec_smul, hx_ker, hu', zero_sub, neg_add_cancel]
    · rw [hy_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxu, hq, sub_zero]

/-- **Theorem 1 (`parterchar`, general form)**: the new vertex in `addVertex G S` is *not* a
Parter vertex if and only if `charVec S ∈ G.adjRowSpace`. -/
theorem not_isParterVertex_iff_mem_adjRowSpace {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    ¬ IsParterVertex G S ↔ charVec S ∈ G.adjRowSpace := by
  classical
  rw [isParterVertex_def, adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]
  by_cases hmem : charVec S ∈ G.adjRowSpace
  · refine iff_of_true ?_ hmem
    obtain ⟨u, _, hker_iff⟩ := ker_addVertex_of_mem_adjRowSpace G S hmem
    by_cases hq : charVec S ⬝ᵥ u = 0
    · let ι : LinearMap.ker (G.adjMatrix ℝ).mulVecLin →ₗ[ℝ]
          LinearMap.ker ((addVertex G S).adjMatrix ℝ).mulVecLin :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨fun a ↦ match a with | none => 0 | some v => x v,
            (hker_iff _).mpr ⟨⟨x, hx, by ext v; simp⟩, by simp⟩⟩
          map_add' := fun x y ↦ Subtype.ext (funext fun a ↦ by rcases a with _ | v <;> simp)
          map_smul' := fun c x ↦ Subtype.ext (funext fun a ↦ by rcases a with _ | v <;> simp) }
      have hinj : Function.Injective ι := fun x y hxy ↦ Subtype.ext (funext fun v ↦
        congrFun (congrArg Subtype.val hxy) (some v))
      have hle : Module.finrank ℝ (LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≤
          Module.finrank ℝ (LinearMap.ker ((addVertex G S).adjMatrix ℝ).mulVecLin) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      omega
    · let e : LinearMap.ker ((addVertex G S).adjMatrix ℝ).mulVecLin ≃ₗ[ℝ]
          LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨fun v ↦ y (some v), by
            obtain ⟨⟨x, hx, hy_eq⟩, hyn⟩ := (hker_iff y).mp hy
            have hy0 : y none = 0 := (mul_eq_zero.mp hyn).resolve_right hq
            simpa [hy_eq, hy0] using hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨fun a ↦ match a with | none => 0 | some v => x v,
            (hker_iff _).mpr ⟨⟨x, hx, by ext v; simp⟩, by simp⟩⟩
          left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun a ↦ by
            obtain ⟨⟨x, hx, hy_eq⟩, hyn⟩ := (hker_iff y).mp hy
            have hy0 : y none = 0 := (mul_eq_zero.mp hyn).resolve_right hq
            rcases a with _ | v
            · exact hy0.symm
            · rfl)
          right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext (funext fun v ↦ rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun v ↦ rfl) }
      have heq : Module.finrank ℝ (LinearMap.ker ((addVertex G S).adjMatrix ℝ).mulVecLin) =
          Module.finrank ℝ (LinearMap.ker (G.adjMatrix ℝ).mulVecLin) :=
        e.finrank_eq
      omega
  · refine iff_of_false (not_not.mpr ?_) hmem
    have hnot_orth : ∃ x₀ : V → ℝ, G.adjMatrix ℝ *ᵥ x₀ = 0 ∧ charVec S ⬝ᵥ x₀ ≠ 0 := by
      have := (G.mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero (charVec S)).not.mp hmem
      push Not at this
      exact this
    obtain ⟨x₀, hx₀_ker, hx₀_dot⟩ := hnot_orth
    let ψ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ charVec S ⬝ᵥ x.1
        map_add' := fun x y ↦ dotProduct_add _ _ _
        map_smul' := fun c x ↦ dotProduct_smul _ _ _ }
    let φ : LinearMap.ker ((addVertex G S).adjMatrix ℝ).mulVecLin →ₗ[ℝ] LinearMap.ker ψ :=
      { toFun := fun ⟨y, hy⟩ ↦ by
          rw [LinearMap.mem_ker, mulVecLin_apply, addVertex_adjMatrix_mulVec_eq_zero_iff] at hy
          have hyn : y none = 0 := by
            have h0 := congrArg (x₀ ⬝ᵥ ·) hy.1
            rw [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_mulVec,
              ← mulVec_transpose, G.isSymm_adjMatrix.eq, hx₀_ker, zero_dotProduct, zero_add,
              smul_eq_mul, dotProduct_comm] at h0
            exact (mul_eq_zero.mp h0).resolve_right hx₀_dot
          have hxker : G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0 := by
            simpa [hyn] using hy.1
          exact ⟨⟨fun v ↦ y (some v), hxker⟩, hy.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
        rw [LinearMap.mem_ker, mulVecLin_apply, addVertex_adjMatrix_mulVec_eq_zero_iff] at hy₁ hy₂
        have hy₁0 : y₁ none = 0 := by
          have h0 := congrArg (x₀ ⬝ᵥ ·) hy₁.1
          rw [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_mulVec,
            ← mulVec_transpose, G.isSymm_adjMatrix.eq, hx₀_ker, zero_dotProduct, zero_add,
            smul_eq_mul, dotProduct_comm] at h0
          exact (mul_eq_zero.mp h0).resolve_right hx₀_dot
        have hy₂0 : y₂ none = 0 := by
          have h0 := congrArg (x₀ ⬝ᵥ ·) hy₂.1
          rw [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_mulVec,
            ← mulVec_transpose, G.isSymm_adjMatrix.eq, hx₀_ker, zero_dotProduct, zero_add,
            smul_eq_mul, dotProduct_comm] at h0
          exact (mul_eq_zero.mp h0).resolve_right hx₀_dot
        refine Subtype.ext (funext fun a ↦ ?_)
        rcases a with _ | v
        · exact hy₁0.trans hy₂0.symm
        · exact congrFun (congrArg (fun p ↦ p.1.1) heq) v
      · rintro ⟨⟨x, hx⟩, hdot⟩
        refine ⟨⟨fun a ↦ match a with | none => 0 | some v => x v, ?_⟩,
          Subtype.ext (Subtype.ext rfl)⟩
        rw [LinearMap.mem_ker, mulVecLin_apply, addVertex_adjMatrix_mulVec_eq_zero_iff]
        exact ⟨by simpa using hx, hdot⟩
    have h_iso := (LinearEquiv.ofBijective φ hφ_bij).finrank_eq
    have hrangeψ : LinearMap.range ψ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨(r / (charVec S ⬝ᵥ x₀)) • ⟨x₀, hx₀_ker⟩, ?_⟩
      change charVec S ⬝ᵥ ((r / (charVec S ⬝ᵥ x₀)) • x₀) = r
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀_dot]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrangeψ, finrank_top, Module.finrank_self] at hrn
    omega

/-- **Theorem 1 (`parterchar`)**: the new vertex in `addVertex G S` is not a Parter vertex iff
`charVec S ∈ G.adjRowSpace` (generalizing the preprint's statement by dropping the redundant
singularity, non-isolation, and non-duplication assumptions). -/
theorem parterchar {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (addVertex G S).adjNullity + 1 ≠ G.adjNullity ↔ charVec S ∈ G.adjRowSpace := by
  have h1 := not_isParterVertex_iff_mem_adjRowSpace G S
  rw [isParterVertex_def] at h1
  exact h1

/-- Alternate subtraction form of **Theorem 1 (`parterchar`)** matching `η(G + v) ≠ η(G) - 1` for
a singular base graph (`0 < G.adjNullity`). -/
theorem parterchar_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hsing : 0 < G.adjNullity) :
    (addVertex G S).adjNullity ≠ G.adjNullity - 1 ↔ charVec S ∈ G.adjRowSpace := by
  have h1 := not_isParterVertex_iff_mem_adjRowSpace G S
  rw [isParterVertex_iff_eq_sub_one G S hsing] at h1
  exact h1

/-! ### 5. Item 2(b): Two-Neighbor Nut-Graph Adjunction (`thm:nut_construction`) -/

/-- **Item 2(b) (`thm:nut_construction`)**: adjoining a new vertex to a nonsingular graph `H`
adjacent to two distinct vertices `i, j : V` produces a nut graph iff `B = (H.adjMatrix ℝ)⁻¹`
satisfies `B i i + B j j + 2 * B i j = 0` and `∀ u, B u i + B u j ≠ 0`. -/
theorem isNutGraph_addVertex_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hinv : IsUnit (H.adjMatrix ℝ).det)
    {i j : V} (hij : i ≠ j) :
    (addVertex H {i, j}).IsNutGraph ↔
      let B := (H.adjMatrix ℝ)⁻¹
      B i i + B j j + 2 * B i j = 0 ∧ ∀ u : V, B u i + B u j ≠ 0 := by
  classical
  let A := H.adjMatrix ℝ
  let B := A⁻¹
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hinv
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hinv
  have hBsymm : B.IsSymm := by
    have hsym : A.IsSymm := H.isSymm_adjMatrix
    rw [Matrix.IsSymm]
    calc
      Bᵀ = Bᵀ * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = Bᵀ * Aᵀ * B := by rw [← Matrix.mul_assoc, hsym.eq]
      _ = (A * B)ᵀ * B := by rw [Matrix.transpose_mul]
      _ = B := by rw [hAB, Matrix.transpose_one, Matrix.one_mul]
  let c : V → ℝ := charVec {i, j}
  have hc_eq : c = Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) := by
    ext u
    simp only [c, charVec_apply, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply,
      Pi.single_apply]
    by_cases hui : u = i <;> by_cases huj : u = j
    · exact absurd (hui.symm.trans huj) hij
    · subst hui; simp [hij]
    · subst huj; simp [hij.symm]
    · simp [hui, huj]
  have hBc : ∀ u : V, (B *ᵥ c) u = B u i + B u j := by
    intro u
    rw [hc_eq, mulVec_add]
    simp [mulVec_single]
  have hcBc : c ⬝ᵥ (B *ᵥ c) = B i i + B j j + 2 * B i j := by
    change charVec {i, j} ⬝ᵥ (B *ᵥ c) = B i i + B j j + 2 * B i j
    rw [charVec_dotProduct, Finset.sum_pair hij, hBc i, hBc j, hBsymm.apply j i]
    ring
  have hnt : Nontrivial (Option V) := ⟨⟨some i, none, Option.some_ne_none i⟩⟩
  have hker_iff : ∀ y : Option V → ℝ,
      (addVertex H {i, j}).adjMatrix ℝ *ᵥ y = 0 ↔
        (fun v ↦ y (some v)) = -(y none) • (B *ᵥ c) ∧
          y none * (B i i + B j j + 2 * B i j) = 0 := by
    intro y
    rw [addVertex_adjMatrix_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : A *ᵥ (fun v ↦ y (some v)) = -(y none • c) := eq_neg_of_add_eq_zero_left h1
      have hy_eq : (fun v ↦ y (some v)) = -(y none) • (B *ᵥ c) := by
        calc
          (fun v ↦ y (some v)) = (1 : Matrix V V ℝ) *ᵥ (fun v ↦ y (some v)) := by simp
          _ = (B * A) *ᵥ (fun v ↦ y (some v)) := by rw [hBA]
          _ = B *ᵥ (A *ᵥ (fun v ↦ y (some v))) := by rw [Matrix.mulVec_mulVec]
          _ = B *ᵥ (-(y none • c)) := by rw [h1']
          _ = -(y none) • (B *ᵥ c) := by rw [mulVec_neg, mulVec_smul, neg_smul]
      rw [hy_eq, dotProduct_smul, smul_eq_mul, hcBc, neg_mul, neg_eq_zero] at h2
      exact ⟨hy_eq, h2⟩
    · rintro ⟨hy_eq, hq⟩
      refine ⟨?_, ?_⟩
      · have hABc : A *ᵥ (B *ᵥ c) = c := by
          rw [mulVec_mulVec, hAB, one_mulVec]
        rw [hy_eq, mulVec_smul, hABc, neg_smul, neg_add_cancel]
      · rw [hy_eq, dotProduct_smul, smul_eq_mul, hcBc, neg_mul, hq, neg_zero]
  let y₀ : Option V → ℝ := fun a ↦ match a with | none => 1 | some v => -(B *ᵥ c) v
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 none)
  constructor
  · intro hnut
    have hy₀_ker : (addVertex H {i, j}).adjMatrix ℝ *ᵥ y₀ = 0 := by
      have hnull : 0 < (addVertex H {i, j}).adjNullity := by
        have := ((isNutGraph_iff (addVertex H {i, j})).mp hnut).2.1
        omega
      obtain ⟨z, hz_ne, hz_ker⟩ :=
        (adjNullity_pos_iff_exists_mulVec_eq_zero (addVertex H {i, j})).mp hnull
      have hz_none : z none ≠ 0 :=
        ((isNutGraph_iff (addVertex H {i, j})).mp hnut).2.2 z hz_ker hz_ne none
      obtain ⟨hz_eq, hqz⟩ := (hker_iff z).mp hz_ker
      have hquad : B i i + B j j + 2 * B i j = 0 := (mul_eq_zero.mp hqz).resolve_left hz_none
      exact (hker_iff y₀).mpr ⟨by ext v; simp [y₀], by simp [y₀, hquad]⟩
    obtain ⟨_, hquad⟩ := (hker_iff y₀).mp hy₀_ker
    have hquad0 : B i i + B j j + 2 * B i j = 0 := by simpa [y₀] using hquad
    refine ⟨hquad0, fun u hu0 ↦ ?_⟩
    have hne := ((isNutGraph_iff (addVertex H {i, j})).mp hnut).2.2 y₀ hy₀_ker hy₀_ne (some u)
    have hval : y₀ (some u) = -(B u i + B u j) := by simp [y₀, hBc u]
    exact hne (by rw [hval, hu0, neg_zero])
  · rintro ⟨hquad, hfull⟩
    have hy₀_ker : (addVertex H {i, j}).adjMatrix ℝ *ᵥ y₀ = 0 := by
      refine (hker_iff y₀).mpr ⟨by ext v; simp [y₀], ?_⟩
      change 1 * (B i i + B j j + 2 * B i j) = 0
      rw [one_mul]
      exact hquad
    have hy₀_full : ∀ a : Option V, y₀ a ≠ 0 := by
      rintro (_ | u)
      · exact one_ne_zero
      · have hval : y₀ (some u) = -(B u i + B u j) := by simp [y₀, hBc u]
        rw [hval, neg_ne_zero]
        exact hfull u
    have hker_span : ∀ z : Option V → ℝ,
        (addVertex H {i, j}).adjMatrix ℝ *ᵥ z = 0 → z = z none • y₀ := by
      intro z hz
      obtain ⟨hz_eq, _⟩ := (hker_iff z).mp hz
      ext a
      rcases a with _ | v
      · simp [y₀]
      · have hv := congrFun hz_eq v
        simpa [y₀] using hv
    have hy₀_mem_ne :
        (⟨y₀, hy₀_ker⟩ : LinearMap.ker ((addVertex H {i, j}).adjMatrix ℝ).mulVecLin) ≠ 0 :=
      fun h0 ↦ hy₀_ne (congrArg Subtype.val h0)
    have hnull : (addVertex H {i, j}).adjNullity = 1 := by
      rw [adjNullity_eq_finrank_ker,
        finrank_eq_one_iff_of_ne_zero' ⟨y₀, hy₀_ker⟩ hy₀_mem_ne]
      rintro ⟨z, hz⟩
      exact ⟨z none, Subtype.ext (hker_span z hz).symm⟩
    rw [isNutGraph_iff]
    refine ⟨hnt, hnull, fun z hz_ker hz_ne a ↦ ?_⟩
    rw [hker_span z hz_ker, Pi.smul_apply, smul_eq_mul]
    have hzn : z none ≠ 0 := fun hz0 ↦ hz_ne (by rw [hker_span z hz_ker, hz0, zero_smul])
    exact mul_ne_zero hzn (hy₀_full a)

/-! ### 6. Theorem 2: Eight Necessary Conditions for ACK Counterexamples (`neccon`) -/

/-- The class `𝒞` of structural conditions satisfied by any potential connected counterexample to
the Akbari–Cameron–Khosrovshahi conjecture (Theorem 2 / Sciriha et al., 2025, Theorem 5.1). -/
def SatisfiesCounterexampleConds {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsCoreGraph ∧
    (by classical exact G.IsMainEigenvalue 0) ∧
    (∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) ∧
    (∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) ∧
    (¬ ∃ d : ℕ, ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree d) ∧
    G.Connected ∧
    ¬ G.IsBipartite ∧
    (G.diam = 2 ∨ G.diam = 3)

/-- Definitional expansion of `SatisfiesCounterexampleConds`. -/
theorem satisfiesCounterexampleConds_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SatisfiesCounterexampleConds G =
      (G.IsCoreGraph ∧
        (by classical exact G.IsMainEigenvalue 0) ∧
        (∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) ∧
        (∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) ∧
        (¬ ∃ d : ℕ, ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree d) ∧
        G.Connected ∧
        ¬ G.IsBipartite ∧
        (G.diam = 2 ∨ G.diam = 3)) := by
  rfl

/-- Characterization of `SatisfiesCounterexampleConds` for a decidable adjacency relation. -/
@[simp]
theorem satisfiesCounterexampleConds_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] :
    SatisfiesCounterexampleConds G ↔
      G.IsCoreGraph ∧
        G.IsMainEigenvalue 0 ∧
        (∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) ∧
        (∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) ∧
        (¬ ∃ d : ℕ, G.IsRegularOfDegree d) ∧
        G.Connected ∧
        ¬ G.IsBipartite ∧
        (G.diam = 2 ∨ G.diam = 3) := by
  rw [satisfiesCounterexampleConds_def]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_)
  · simp only [SimpleGraph.isMainEigenvalue_iff, classical_adjMatrix_eq G _ inst]
  · constructor
    · intro h ⟨d, hd⟩
      exact h ⟨d, inst, hd⟩
    · rintro h ⟨d, inst', hd⟩
      refine h ⟨d, fun v ↦ ?_⟩
      have hdv := hd v
      change (G.neighborFinset v).card = d at hdv
      rw [← card_neighborFinset_eq_degree]
      convert hdv

private lemma hasAck_of_one_mem_adjRowSpace {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (hone : (fun _ : V ↦ (1 : ℝ)) ∈ G.adjRowSpace) :
    G.HasAckRowSpaceVec := by
  classical
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ Or.inr rfl, hone, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    exact one_ne_zero (congrFun h0 v₀)
  · rintro ⟨u, hu⟩
    have huu := congrFun hu u
    simp [adjMatrix_apply] at huu

private lemma triangle_of_not_hasAck {V : Type*} {G : SimpleGraph V}
    (hnack : ¬ G.HasAckRowSpaceVec) {u v : V} (huv : G.Adj u v) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  classical
  by_contra hnone
  push Not at hnone
  apply hnack
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  let w : V → ℝ := G.adjMatrix ℝ u + G.adjMatrix ℝ v
  have hw_mem : w ∈ G.adjRowSpace := by
    rw [adjRowSpace_eq_span_range]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨u, rfl⟩) (Submodule.subset_span ⟨v, rfl⟩)
  have hw_01 : ∀ z : V, w z = 0 ∨ w z = 1 := by
    intro z
    simp only [w, Pi.add_apply, adjMatrix_apply]
    by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z
    · exact absurd hvz (hnone z huz)
    · simp [huz, hvz]
    · simp [huz, hvz]
    · simp [huz, hvz]
  have hw_ne : w ≠ 0 := by
    intro h0
    have hv := congrFun h0 v
    simp [w, adjMatrix_apply, huv] at hv
  have hw_not_row : w ∉ Set.range (G.adjMatrix ℝ) := by
    rintro ⟨z, hz⟩
    have hzu : (G.adjMatrix ℝ z) u = 1 := by
      rw [hz]; simp [w, adjMatrix_apply, huv.symm]
    have hzv : (G.adjMatrix ℝ z) v = 1 := by
      rw [hz]; simp [w, adjMatrix_apply, huv]
    have hadj_zu : G.Adj z u := by
      by_contra h
      simp [adjMatrix_apply, h] at hzu
    have hadj_zv : G.Adj z v := by
      by_contra h
      simp [adjMatrix_apply, h] at hzv
    exact hnone z hadj_zu.symm hadj_zv.symm
  exact ⟨w, hw_ne, hw_01, hw_mem, hw_not_row⟩

private lemma isCoreGraph_of_not_hasAck {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnack : ¬ G.HasAckRowSpaceVec) :
    G.IsCoreGraph := by
  classical
  rw [isCoreGraph_iff]
  refine ⟨hconn.nonempty, fun v ↦ ?_⟩
  by_contra hnot
  have hev : Pi.single v (1 : ℝ) ∈ G.adjRowSpace := by
    rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]
    intro x hx
    rw [dotProduct_comm, dotProduct_single, mul_one]
    by_contra hxv
    exact hnot ((isCoreVertex_iff G v).mpr ⟨x, hx, hxv⟩)
  by_cases hleaf : ∃ u : V, Pi.single v (1 : ℝ) = G.adjMatrix ℝ u
  · obtain ⟨u, hu⟩ := hleaf
    have huniv : ∀ w : V, G.Adj u w ↔ w = v := by
      intro w
      have hw := congrFun hu w
      simp only [Pi.single_apply, adjMatrix_apply] at hw
      constructor
      · intro hadj
        by_contra hne
        simp [hne, hadj] at hw
      · rintro rfl
        by_contra hnadj
        simp [hnadj] at hw
    have huv : G.Adj u v := (huniv v).mpr rfl
    obtain ⟨w, huw, hvw⟩ := triangle_of_not_hasAck hnack huv
    have hwv : w = v := (huniv w).mp huw
    subst hwv
    exact G.loopless.irrefl w hvw
  · apply hnack
    rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
    refine ⟨Pi.single v (1 : ℝ), ?_, fun w ↦ ?_, hev, ?_⟩
    · intro h0
      have h0v := congrFun h0 v
      simp only [Pi.single_eq_same, Pi.zero_apply] at h0v
      exact one_ne_zero h0v
    · by_cases hwv : w = v <;> simp [hwv]
    · rintro ⟨u, hu⟩
      exact hleaf ⟨u, hu.symm⟩

private lemma exists_dist_eq_four_of_four_le_diam {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hge4 : 4 ≤ G.diam) :
    ∃ a c : V, G.dist a c = 4 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
  have huv4 : 4 ≤ G.dist u v := by simpa [huv_dist] using hge4
  obtain ⟨p, hp_len⟩ := (hconn u v).exists_walk_length_eq_dist
  let a := p.getVert (0 : ℕ)
  let c := p.getVert (4 : ℕ)
  refine ⟨a, c, ?_⟩
  let q := p.take 4
  have hq_len : q.length = 4 := by
    change (p.take 4).length = 4
    rw [Walk.take_length]
    omega
  have hle : G.dist a c ≤ 4 := by
    have ha : a = u := p.getVert_zero
    have hdist := SimpleGraph.dist_le (q.copy ha.symm rfl)
    simpa [hq_len] using hdist
  have hge : 4 ≤ G.dist a c := by
    let r := p.drop 4
    have ha : a = u := p.getVert_zero
    have hr_len : r.length = p.length - 4 := Walk.drop_length p 4
    have htri := hconn.dist_triangle (u := u) (v := c) (w := v)
    have hcv : G.dist c v ≤ r.length := SimpleGraph.dist_le r
    rw [← hp_len] at htri
    rw [ha]
    omega
  omega

/-- **Theorem 2 (`neccon`)**: every finite connected simple graph with at least one edge that fails
`HasAckRowSpaceVec` satisfies all eight necessary conditions of `SatisfiesCounterexampleConds`. -/
theorem satisfiesCounterexampleConds_of_not_hasAckRowSpaceVec {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    (hnack : ¬ G.HasAckRowSpaceVec) :
    SatisfiesCounterexampleConds G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨e₀, he₀⟩ := hedge
  induction e₀ using Sym2.ind with
  | _ a b =>
  have hab_adj : G.Adj a b := by simpa [mem_edgeSet] using he₀
  have hnt : Nontrivial V := ⟨⟨a, b, hab_adj.ne⟩⟩
  have hcore : G.IsCoreGraph := isCoreGraph_of_not_hasAck hconn hnack
  have hmain : G.IsMainEigenvalue 0 := by
    rw [isMainEigenvalue_zero_iff]
    by_contra hnone
    push Not at hnone
    have hone : (fun _ : V ↦ (1 : ℝ)) ∈ G.adjRowSpace := by
      rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]
      intro x hx
      simpa [dotProduct] using hnone x hx
    exact hnack (hasAck_of_one_mem_adjRowSpace G hone)
  have htri_edge : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w :=
    fun _ _ huv ↦ triangle_of_not_hasAck hnack huv
  have htri_vert : ∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v := by
    intro v
    obtain ⟨u, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    obtain ⟨w, hvw, huw⟩ := htri_edge v u huv
    exact ⟨u, w, huv, huw, hvw.symm⟩
  have hnot_reg : ¬ ∃ d : ℕ, G.IsRegularOfDegree d := by
    rintro ⟨d, hd⟩
    have hd_pos : 0 < d := by
      obtain ⟨w, haw⟩ := hconn.preconnected.exists_adj_of_nontrivial a
      have := (G.degree_pos_iff_exists_adj a).mpr ⟨w, haw⟩
      rw [hd a] at this
      exact this
    have hone : (fun _ : V ↦ (1 : ℝ)) ∈ G.adjRowSpace := by
      have hsum : ∑ u : V, G.adjMatrix ℝ u = (d : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, mul_one]
        have hdeg : (∑ u : V, G.adjMatrix ℝ u v) = ((G.neighborFinset v).card : ℝ) := by
          simp only [adjMatrix_apply]
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]
          refine Finset.sum_congr (by ext u; simp [mem_neighborFinset, adj_comm]) ?_
          intro _ _
          norm_num
        have hsum_val : (∑ u : V, G.adjMatrix ℝ u) v = ∑ u : V, G.adjMatrix ℝ u v :=
          Finset.sum_apply v Finset.univ (fun u ↦ G.adjMatrix ℝ u)
        rw [hsum_val, hdeg, card_neighborFinset_eq_degree, hd v]
      have hsum_mem : (∑ u : V, G.adjMatrix ℝ u) ∈ G.adjRowSpace := by
        rw [adjRowSpace_eq_span_range]
        exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨u, rfl⟩
      rw [hsum] at hsum_mem
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      simpa [inv_smul_smul₀ hd0] using Submodule.smul_mem _ (d : ℝ)⁻¹ hsum_mem
    exact hnack (hasAck_of_one_mem_adjRowSpace G hone)
  have hnot_bip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    obtain ⟨w, haw, hbw⟩ := htri_edge a b hab_adj
    have hc1 := c.valid hab_adj
    have hc2 := c.valid haw
    have hc3 := c.valid hbw
    have hlt1 := (c a).isLt
    have hlt2 := (c b).isLt
    have hlt3 := (c w).isLt
    omega
  have hdiam_ge2 : 2 ≤ G.diam := by
    by_contra hlt
    have hle1 : G.diam ≤ 1 := by omega
    have hediam_ne : G.ediam ≠ ⊤ := (connected_iff_ediam_ne_top).mp hconn
    have htop : G = ⊤ := by
      ext u v
      simp only [top_adj]
      refine ⟨fun hadj ↦ hadj.ne, fun hne ↦ ?_⟩
      have hdist_le : G.dist u v ≤ 1 := (dist_le_diam hediam_ne).trans hle1
      have hdist_pos : 0 < G.dist u v :=
        Nat.pos_of_ne_zero fun h0 ↦ hne ((hconn.dist_eq_zero_iff).mp h0)
      have hdist1 : G.dist u v = 1 := by omega
      exact dist_eq_one_iff_adj.mp hdist1
    apply hnot_reg
    refine ⟨Fintype.card V - 1, fun v ↦ ?_⟩
    have hnf : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    have hd_top : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    simp [htop]
  have hdiam_le3 : G.diam ≤ 3 := by
    by_contra hlt
    have hge4 : 4 ≤ G.diam := by omega
    obtain ⟨u, v, huv_dist⟩ := exists_dist_eq_four_of_four_le_diam hconn hge4
    obtain ⟨p, hp_len⟩ := (hconn u v).exists_walk_length_eq_dist
    let v₀ := p.getVert 0
    let v₁ := p.getVert 1
    let v₃ := p.getVert 3
    let v₄ := p.getVert 4
    have hv₀ : v₀ = u := p.getVert_zero
    have hv₄ : v₄ = v := by
      have hp4 : p.length = 4 := hp_len.trans huv_dist
      simpa [v₄, hp4] using p.getVert_length
    have h01_adj : G.Adj v₀ v₁ := p.adj_getVert_succ (by omega)
    have h34_adj : G.Adj v₃ v₄ := p.adj_getVert_succ (by omega)
    have hdist03 : G.dist v₀ v₃ = 3 := by
      have hle : G.dist v₀ v₃ ≤ 3 := by
        have hlen : (p.take 3).length = 3 := by
          rw [Walk.take_length]
          omega
        simpa [v₀, hv₀, v₃, hlen] using SimpleGraph.dist_le (p.take 3)
      have htri := hconn.dist_triangle (u := v₀) (v := v₃) (w := v₄)
      have hd34 : G.dist v₃ v₄ = 1 := dist_eq_one_iff_adj.mpr h34_adj
      have h04 : G.dist v₀ v₄ = 4 := by rw [hv₀, hv₄, huv_dist]
      omega
    have h01 : ∀ z : V, (G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃) z = 0 ∨
        (G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃) z = 1 := by
      intro z
      simp only [Pi.add_apply, adjMatrix_apply]
      by_cases h0z : G.Adj v₀ z <;> by_cases h3z : G.Adj v₃ z
      · exfalso
        have hd1 : G.dist v₀ z = 1 := dist_eq_one_iff_adj.mpr h0z
        have hd2 : G.dist z v₃ = 1 := dist_eq_one_iff_adj.mpr h3z.symm
        have htri := hconn.dist_triangle (u := v₀) (v := z) (w := v₃)
        omega
      · simp [h0z, h3z]
      · simp [h0z, h3z]
      · simp [h0z, h3z]
    have hne0 : G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃ ≠ 0 := by
      intro h0
      have hv₁ := congrFun h0 v₁
      have hn3v₁ : ¬ G.Adj v₃ v₁ := by
        intro h31
        have hd01 : G.dist v₀ v₁ = 1 := dist_eq_one_iff_adj.mpr h01_adj
        have hd13 : G.dist v₁ v₃ = 1 := dist_eq_one_iff_adj.mpr h31.symm
        have htri := hconn.dist_triangle (u := v₀) (v := v₁) (w := v₃)
        omega
      simp [adjMatrix_apply, h01_adj, hn3v₁] at hv₁
    have hrow_ne : ∀ r : V, G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃ ≠ G.adjMatrix ℝ r := by
      intro r hr
      have hv₁_eq : (G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃) v₁ = G.adjMatrix ℝ r v₁ := congrFun hr v₁
      have hv₄_eq : (G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃) v₄ = G.adjMatrix ℝ r v₄ := congrFun hr v₄
      have hn3v₁ : ¬ G.Adj v₃ v₁ := by
        intro h31
        have hd01 : G.dist v₀ v₁ = 1 := dist_eq_one_iff_adj.mpr h01_adj
        have hd13 : G.dist v₁ v₃ = 1 := dist_eq_one_iff_adj.mpr h31.symm
        have htri := hconn.dist_triangle (u := v₀) (v := v₁) (w := v₃)
        omega
      have hr1 : G.Adj r v₁ := by
        by_contra h
        simp [adjMatrix_apply, h01_adj, hn3v₁, h] at hv₁_eq
      have hn0v₄ : ¬ G.Adj v₀ v₄ := by
        intro h04
        have hd04 : G.dist v₀ v₄ = 1 := dist_eq_one_iff_adj.mpr h04
        rw [hv₀, hv₄, huv_dist] at hd04
        omega
      have hr4 : G.Adj r v₄ := by
        by_contra h
        simp [adjMatrix_apply, hn0v₄, h34_adj, h] at hv₄_eq
      have hd01 : G.dist v₀ v₁ = 1 := dist_eq_one_iff_adj.mpr h01_adj
      have hd1r : G.dist v₁ r = 1 := dist_eq_one_iff_adj.mpr hr1.symm
      have hdr4 : G.dist r v₄ = 1 := dist_eq_one_iff_adj.mpr hr4
      have htri1 := hconn.dist_triangle (u := v₀) (v := r) (w := v₄)
      have htri2 := hconn.dist_triangle (u := v₀) (v := v₁) (w := r)
      have h04 : G.dist v₀ v₄ = 4 := by rw [hv₀, hv₄, huv_dist]
      omega
    exfalso
    apply hnack
    rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
    refine ⟨G.adjMatrix ℝ v₀ + G.adjMatrix ℝ v₃, hne0, h01, ?_, ?_⟩
    · rw [adjRowSpace_eq_span_range]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨v₀, rfl⟩) (Submodule.subset_span ⟨v₃, rfl⟩)
    · rintro ⟨r, hr⟩
      exact hrow_ne r hr.symm
  exact (satisfiesCounterexampleConds_iff G).mpr
    ⟨hcore, hmain, htri_vert, htri_edge, hnot_reg, hconn, hnot_bip, by omega⟩

end Papers.arxiv_2601_02746
