module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   Arundhati Rakshit, "The number of Pfaffian orientations on punctured polygonally cellulated
   surfaces", arXiv:2605.23548v1, https://arxiv.org/abs/2605.23548v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23548.CellulatedSurface
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Directed Bipartite Matchings and Existence of Pfaffian Orientations

This module develops the directed bipartite graph construction, matching sign involution,
acyclic matching existence, and explicit construction of Pfaffian orientations on punctured
closed polygonally cellulated orientable surfaces for
*The number of Pfaffian orientations on punctured polygonally cellulated surfaces*
(`arXiv:2605.23548`).

## Main declarations

* `Papers.«arxiv-2605.23548».dag_exists_outDegree_zero`: every finite nonempty DAG has a vertex of
  out-degree `0` (Proposition `\label{dag}`).
* `Papers.«arxiv-2605.23548».bipartiteDigraph`, `Papers.«arxiv-2605.23548».IsPerfectMatching`,
  `Papers.«arxiv-2605.23548».PerfectMatching`, `Papers.«arxiv-2605.23548».modifiedDigraph`:
  the directed bipartite graph `G(K')`, perfect matchings, and the modified digraph `G_M`.
* `Papers.«arxiv-2605.23548».matchingPerm`, `Papers.«arxiv-2605.23548».matchingSign`,
  `Papers.«arxiv-2605.23548».sum_matchingSign_eq_det`,
  `Papers.«arxiv-2605.23548».sum_matchingSign_ne_zero`,
  `Papers.«arxiv-2605.23548».nonempty_perfectMatching`:
  matching permutations, signs `Λ(M)`, determinant identity, and nonvanishing
  (Lemma `\label{sign}`).
* `Papers.«arxiv-2605.23548».modifiedDigraph_outDegree_inl`,
  `Papers.«arxiv-2605.23548».modifiedDigraph_inDegree_inr`,
  `Papers.«arxiv-2605.23548».modifiedDigraph_inDegree_inl_of_internal`,
  `Papers.«arxiv-2605.23548».modifiedDigraph_inDegree_inl_of_external`,
  `Papers.«arxiv-2605.23548».modifiedDigraph_inDegree_le_one`,
  `Papers.«arxiv-2605.23548».modifiedDigraph_eq_of_adj`:
  degree laws in `G_M` (repaired Observation `\label{deg}`).
* `Papers.«arxiv-2605.23548».sum_cyclic_matchingSign_eq_zero`:
  sign-reversing involution on cyclic matchings (Lemma `\label{inv}`).
* `Papers.«arxiv-2605.23548».exists_acyclic_perfectMatching`,
  `Papers.«arxiv-2605.23548».exists_pfaffianOrientation`:
  existence of acyclic matchings (Corollary `\label{acyc}`) and Pfaffian orientations
  (Theorem `\label{exis}`).

## Source correspondence

* Section 2.1 Proposition `\label{dag}` (`pfaff.tex:260-262`): `dag_exists_outDegree_zero`.
* Section 2 & 3.2 Construction (`pfaff.tex:253-256, 504-507`): `bipartiteDigraph`,
  `IsPerfectMatching`, `modifiedDigraph`, `matchingPerm`, `matchingSign`.
* Section 3.2 Lemma `\label{sign}` (`pfaff.tex:508-527`): `sum_matchingSign_eq_det`,
  `sum_matchingSign_ne_zero`, `nonempty_perfectMatching`.
* Section 3.2 Observation `\label{deg}` (`pfaff.tex:534-540`):
  `modifiedDigraph_outDegree_inl`, `modifiedDigraph_inDegree_inr`,
  `modifiedDigraph_inDegree_inl_of_internal`, `modifiedDigraph_inDegree_inl_of_external`,
  `modifiedDigraph_inDegree_le_one`, `modifiedDigraph_eq_of_adj`.
* Section 3.2 Lemma `\label{inv}` (`pfaff.tex:541-567`): `sum_cyclic_matchingSign_eq_zero`.
* Section 3.2 Corollary `\label{acyc}` (`pfaff.tex:569-575`): `exists_acyclic_perfectMatching`.
* Section 3.2 Theorem `\label{exis}` (`pfaff.tex:578-585`): `exists_pfaffianOrientation`.

## Formalization notes

* Observation 1(a) (`pfaff.tex:537`): the paper claims `\indeg_{G_M}(v) = 1` for every
  `v \in R`, which fails when `v \in R` is an external edge (where `\indeg_{G_M}(v) = 0`). The
  repaired sharp form proved here gives `\indeg_{G_M}(v) = 1` for internal `v \in R`, `0` for
  external `v \in R`, and `\indeg_{G_M}(v) \le 1` for all vertices of `G_M`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_23548

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel Relation

section DirectedAcyclic

/-- Proposition `\label{dag}` (`pfaff.tex:260-262`): every finite nonempty directed acyclic graph
has at least one vertex of out-degree `0`. -/
theorem dag_exists_outDegree_zero {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (h : D.IsAcyclic) : ∃ v : V, D.outDegree v = 0 := by
  obtain ⟨v, hv⟩ := h.exists_isSink
  exact ⟨v, Digraph.isSink_iff_outDegree_eq_zero.mp hv⟩

end DirectedAcyclic

section BipartiteAndMatchings

variable (S : SurfaceModel.{u, v, w}) (f₀ : S.Face) (R : Finset S.graph.GeomEdge)

/-- The directed bipartite graph `G(K')` on `↥R ⊕ PuncturedFace S f₀`, with an arc from a
punctured face `f` to a basis edge `e` whenever `e` lies on the boundary of `f`. -/
def bipartiteDigraph : Digraph (↥R ⊕ PuncturedFace S f₀) where
  Adj u v := ∃ (f : PuncturedFace S f₀) (e : ↥R),
    u = Sum.inr f ∧ v = Sum.inl e ∧ e.1 ∈ faceGeomEdges S f.1

theorem bipartiteDigraph_def :
    bipartiteDigraph S f₀ R =
      ⟨fun u v ↦ ∃ (f : PuncturedFace S f₀) (e : ↥R),
        u = Sum.inr f ∧ v = Sum.inl e ∧ e.1 ∈ faceGeomEdges S f.1⟩ :=
  (rfl)

variable {S f₀ R}

theorem bipartiteDigraph_adj_iff {u v : ↥R ⊕ PuncturedFace S f₀} :
    (bipartiteDigraph S f₀ R).Adj u v ↔
      ∃ (f : PuncturedFace S f₀) (e : ↥R),
        u = Sum.inr f ∧ v = Sum.inl e ∧ e.1 ∈ faceGeomEdges S f.1 :=
  Iff.rfl

@[simp]
theorem bipartiteDigraph_adj_inr_inl (f : PuncturedFace S f₀) (e : ↥R) :
    (bipartiteDigraph S f₀ R).Adj (Sum.inr f) (Sum.inl e) ↔ e.1 ∈ faceGeomEdges S f.1 := by
  refine ⟨?_, fun h ↦ ⟨f, e, rfl, rfl, h⟩⟩
  rintro ⟨_, _, hf, he, h⟩; cases hf; cases he; exact h

@[simp]
theorem bipartiteDigraph_adj_inl (e : ↥R) (v : ↥R ⊕ PuncturedFace S f₀) :
    ¬ (bipartiteDigraph S f₀ R).Adj (Sum.inl e) v := by
  rintro ⟨_, _, h, _⟩; cases h

@[simp]
theorem bipartiteDigraph_adj_inr_inr (f g : PuncturedFace S f₀) :
    ¬ (bipartiteDigraph S f₀ R).Adj (Sum.inr f) (Sum.inr g) := by
  rintro ⟨_, _, _, h, _⟩; cases h

variable (S f₀ R)

/-- A finite set `M` of pairs `(f, e)` is a perfect matching in `G(K')` if every pair is an edge
of `G(K')` and every punctured face and every edge in `R` appears in a unique pair of `M`. -/
def IsPerfectMatching (M : Finset (PuncturedFace S f₀ × ↥R)) : Prop :=
  (∀ p ∈ M, p.2.1 ∈ faceGeomEdges S p.1.1) ∧
    (∀ f : PuncturedFace S f₀, ∃! e : ↥R, (f, e) ∈ M) ∧
    (∀ e : ↥R, ∃! f : PuncturedFace S f₀, (f, e) ∈ M)

theorem isPerfectMatching_def (M : Finset (PuncturedFace S f₀ × ↥R)) :
    IsPerfectMatching S f₀ R M =
      ((∀ p ∈ M, p.2.1 ∈ faceGeomEdges S p.1.1) ∧
        (∀ f : PuncturedFace S f₀, ∃! e : ↥R, (f, e) ∈ M) ∧
        (∀ e : ↥R, ∃! f : PuncturedFace S f₀, (f, e) ∈ M)) :=
  (rfl)

variable {S f₀ R}

@[simp, grind =]
theorem isPerfectMatching_iff {M : Finset (PuncturedFace S f₀ × ↥R)} :
    IsPerfectMatching S f₀ R M ↔
      (∀ p ∈ M, p.2.1 ∈ faceGeomEdges S p.1.1) ∧
        (∀ f : PuncturedFace S f₀, ∃! e : ↥R, (f, e) ∈ M) ∧
        (∀ e : ↥R, ∃! f : PuncturedFace S f₀, (f, e) ∈ M) :=
  Iff.rfl

variable (S f₀ R)

/-- The type of perfect matchings in the bipartite digraph `G(K')`. -/
abbrev PerfectMatching : Type (max v w) :=
  {M : Finset (PuncturedFace S f₀ × ↥R) // IsPerfectMatching S f₀ R M}

variable {S f₀ R}

/-- The unique punctured face matched to edge `e : ↥R` in a perfect matching `M`. -/
noncomputable def matchFace (M : PerfectMatching S f₀ R) (e : ↥R) : PuncturedFace S f₀ :=
  Classical.choose ((isPerfectMatching_iff.mp M.2).2.2 e).exists

theorem matchFace_def (M : PerfectMatching S f₀ R) (e : ↥R) :
    matchFace M e = Classical.choose ((isPerfectMatching_iff.mp M.2).2.2 e).exists :=
  (rfl)

/-- The unique edge `e : ↥R` matched to punctured face `f` in a perfect matching `M`. -/
noncomputable def matchEdge (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) : ↥R :=
  Classical.choose ((isPerfectMatching_iff.mp M.2).2.1 f).exists

theorem matchEdge_def (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) :
    matchEdge M f = Classical.choose ((isPerfectMatching_iff.mp M.2).2.1 f).exists :=
  (rfl)

theorem mem_of_matchFace (M : PerfectMatching S f₀ R) (e : ↥R) :
    (matchFace M e, e) ∈ M.1 :=
  Classical.choose_spec ((isPerfectMatching_iff.mp M.2).2.2 e).exists

theorem mem_of_matchEdge (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) :
    (f, matchEdge M f) ∈ M.1 :=
  Classical.choose_spec ((isPerfectMatching_iff.mp M.2).2.1 f).exists

theorem matchFace_eq_iff {M : PerfectMatching S f₀ R} {e : ↥R} {f : PuncturedFace S f₀} :
    matchFace M e = f ↔ (f, e) ∈ M.1 := by
  refine ⟨fun h ↦ h ▸ mem_of_matchFace M e, fun hf ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := (isPerfectMatching_iff.mp M.2).2.2 e
  exact (huniq (matchFace M e) (mem_of_matchFace M e)).trans (huniq f hf).symm

theorem matchEdge_eq_iff {M : PerfectMatching S f₀ R} {f : PuncturedFace S f₀} {e : ↥R} :
    matchEdge M f = e ↔ (f, e) ∈ M.1 := by
  refine ⟨fun h ↦ h ▸ mem_of_matchEdge M f, fun he ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := (isPerfectMatching_iff.mp M.2).2.1 f
  exact (huniq (matchEdge M f) (mem_of_matchEdge M f)).trans (huniq e he).symm

theorem mem_iff_matchFace_eq {M : PerfectMatching S f₀ R} {f : PuncturedFace S f₀} {e : ↥R} :
    (f, e) ∈ M.1 ↔ matchFace M e = f :=
  matchFace_eq_iff.symm

theorem mem_iff_matchEdge_eq {M : PerfectMatching S f₀ R} {f : PuncturedFace S f₀} {e : ↥R} :
    (f, e) ∈ M.1 ↔ matchEdge M f = e :=
  matchEdge_eq_iff.symm

theorem matchFace_mem_faceGeomEdges (M : PerfectMatching S f₀ R) (e : ↥R) :
    e.1 ∈ faceGeomEdges S (matchFace M e).1 :=
  (isPerfectMatching_iff.mp M.2).1 _ (mem_of_matchFace M e)

theorem matchEdge_mem_faceGeomEdges (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) :
    (matchEdge M f).1 ∈ faceGeomEdges S f.1 :=
  (isPerfectMatching_iff.mp M.2).1 _ (mem_of_matchEdge M f)

/-- The bijection `↥R ≃ PuncturedFace S f₀` induced by a perfect matching `M`. -/
noncomputable def matchEquiv (M : PerfectMatching S f₀ R) : ↥R ≃ PuncturedFace S f₀ where
  toFun := matchFace M
  invFun := matchEdge M
  left_inv e := matchEdge_eq_iff.mpr (mem_of_matchFace M e)
  right_inv f := matchFace_eq_iff.mpr (mem_of_matchEdge M f)

theorem matchEquiv_def (M : PerfectMatching S f₀ R) :
    matchEquiv M =
      ⟨matchFace M, matchEdge M,
        fun e ↦ matchEdge_eq_iff.mpr (mem_of_matchFace M e),
        fun f ↦ matchFace_eq_iff.mpr (mem_of_matchEdge M f)⟩ :=
  (rfl)

@[simp]
theorem matchEquiv_apply (M : PerfectMatching S f₀ R) (e : ↥R) :
    matchEquiv M e = matchFace M e :=
  (rfl)

@[simp]
theorem matchEquiv_symm_apply (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) :
    (matchEquiv M).symm f = matchEdge M f :=
  (rfl)

@[simp]
theorem matchEdge_matchFace (M : PerfectMatching S f₀ R) (e : ↥R) :
    matchEdge M (matchFace M e) = e :=
  (matchEquiv M).left_inv e

@[simp]
theorem matchFace_matchEdge (M : PerfectMatching S f₀ R) (f : PuncturedFace S f₀) :
    matchFace M (matchEdge M f) = f :=
  (matchEquiv M).right_inv f

theorem perfectMatching_ext {M₁ M₂ : PerfectMatching S f₀ R}
    (h : ∀ e : ↥R, matchFace M₁ e = matchFace M₂ e) : M₁ = M₂ := by
  apply Subtype.ext; ext ⟨f, e⟩; simp [mem_iff_matchFace_eq, h e]

variable (S f₀ R)

/-- The modified bipartite digraph `G_M` obtained from `G(K')` by reversing the direction of
every edge belonging to `M`. -/
def modifiedDigraph (M : PerfectMatching S f₀ R) : Digraph (↥R ⊕ PuncturedFace S f₀) where
  Adj u v := match u, v with
    | Sum.inl e, Sum.inr f => (f, e) ∈ M.1
    | Sum.inr f, Sum.inl e => e.1 ∈ faceGeomEdges S f.1 ∧ (f, e) ∉ M.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False

theorem modifiedDigraph_def (M : PerfectMatching S f₀ R) :
    modifiedDigraph S f₀ R M =
      ⟨fun u v ↦ match u, v with
        | Sum.inl e, Sum.inr f => (f, e) ∈ M.1
        | Sum.inr f, Sum.inl e => e.1 ∈ faceGeomEdges S f.1 ∧ (f, e) ∉ M.1
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False⟩ :=
  (rfl)

variable {S f₀ R}

@[simp]
theorem modifiedDigraph_adj_inl_inr (M : PerfectMatching S f₀ R)
    (e : ↥R) (f : PuncturedFace S f₀) :
    (modifiedDigraph S f₀ R M).Adj (Sum.inl e) (Sum.inr f) ↔ (f, e) ∈ M.1 :=
  Iff.rfl

@[simp]
theorem modifiedDigraph_adj_inr_inl (M : PerfectMatching S f₀ R)
    (f : PuncturedFace S f₀) (e : ↥R) :
    (modifiedDigraph S f₀ R M).Adj (Sum.inr f) (Sum.inl e) ↔
      e.1 ∈ faceGeomEdges S f.1 ∧ (f, e) ∉ M.1 :=
  Iff.rfl

@[simp]
theorem modifiedDigraph_adj_inl_inl (M : PerfectMatching S f₀ R) (e₁ e₂ : ↥R) :
    ¬ (modifiedDigraph S f₀ R M).Adj (Sum.inl e₁) (Sum.inl e₂) :=
  id

@[simp]
theorem modifiedDigraph_adj_inr_inr (M : PerfectMatching S f₀ R) (f₁ f₂ : PuncturedFace S f₀) :
    ¬ (modifiedDigraph S f₀ R M).Adj (Sum.inr f₁) (Sum.inr f₂) :=
  id

theorem modifiedDigraph_adj_inl_inr_iff_matchFace (M : PerfectMatching S f₀ R)
    (e : ↥R) (f : PuncturedFace S f₀) :
    (modifiedDigraph S f₀ R M).Adj (Sum.inl e) (Sum.inr f) ↔ matchFace M e = f :=
  mem_iff_matchFace_eq

end BipartiteAndMatchings

section MatchingSignAndDeterminant

variable {S : SurfaceModel.{u, v, w}} {f₀ : S.Face} {R : Finset S.graph.GeomEdge}

/-- The permutation `π_M` of `Fin R.card` associated to a perfect matching `M` relative to fixed
orderings `eR : Fin R.card ≃ ↥R` and `eF : Fin R.card ≃ PuncturedFace S f₀`. -/
noncomputable def matchingPerm (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) : Equiv.Perm (Fin R.card) :=
  eR.trans ((matchEquiv M).trans eF.symm)

theorem matchingPerm_def (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) :
    matchingPerm eR eF M = eR.trans ((matchEquiv M).trans eF.symm) :=
  (rfl)

@[simp]
theorem matchingPerm_apply (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (i : Fin R.card) :
    matchingPerm eR eF M i = eF.symm (matchFace M (eR i)) :=
  (rfl)

theorem apply_matchingPerm (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (i : Fin R.card) :
    eF (matchingPerm eR eF M i) = matchFace M (eR i) :=
  eF.apply_symm_apply _

theorem mem_matchingPerm (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (i : Fin R.card) :
    (eF (matchingPerm eR eF M i), eR i) ∈ M.1 := by
  rw [apply_matchingPerm]; exact mem_of_matchFace M (eR i)

variable (S) in
/-- The sign `Λ(M) = sgn(π_M) ∏_{(f, e) ∈ M} ⟨f, e⟩` of a perfect matching `M`. -/
noncomputable def matchingSign (σ : S.Face → Bool) (O₀ : Set S.graph.E) (f₀ : S.Face)
    (R : Finset S.graph.GeomEdge) (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) : ℤ :=
  (Equiv.Perm.sign (matchingPerm eR eF M) : ℤ) *
    ∏ p ∈ M.1, incidenceNumber S σ O₀ p.1.1 p.2.1

theorem matchingSign_def (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    (O₀ : Set S.graph.E) (f₀ : S.Face) (R : Finset S.graph.GeomEdge)
    (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) :
    matchingSign S σ O₀ f₀ R eR eF M =
      (Equiv.Perm.sign (matchingPerm eR eF M) : ℤ) *
        ∏ p ∈ M.1, incidenceNumber S σ O₀ p.1.1 p.2.1 :=
  (rfl)

private lemma prod_matching_eq_prod_univ (M : PerfectMatching S f₀ R)
    (g : PuncturedFace S f₀ × ↥R → ℤ) :
    ∏ p ∈ M.1, g p = ∏ e : ↥R, g (matchFace M e, e) := by
  refine Finset.prod_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun e _ ↦ ⟨(matchFace M e, e), mem_of_matchFace M e, rfl⟩)
    (fun p hp ↦ congrArg g (Prod.ext (matchFace_eq_iff.mpr hp).symm rfl))
  intro p₁ hp₁ p₂ hp₂ heq
  exact Prod.ext ((matchFace_eq_iff.mpr hp₁).symm.trans ((congrArg (matchFace M) heq).trans
    (matchFace_eq_iff.mpr hp₂))) heq

theorem matchingSign_eq_one_or_neg_one (σ : S.Face → Bool) (O₀ : Set S.graph.E)
    (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) :
    matchingSign S σ O₀ f₀ R eR eF M = 1 ∨ matchingSign S σ O₀ f₀ R eR eF M = -1 := by
  rw [matchingSign_def]
  have hprod : ∏ p ∈ M.1, incidenceNumber S σ O₀ p.1.1 p.2.1 = 1 ∨
      ∏ p ∈ M.1, incidenceNumber S σ O₀ p.1.1 p.2.1 = -1 := by
    rw [prod_matching_eq_prod_univ]
    induction Finset.univ (α := ↥R) using Finset.cons_induction with
    | empty => left; simp
    | @cons e _ _ ih =>
      rw [Finset.prod_cons]
      rcases incidenceNumber_eq_one_or_neg_one (σ := σ) (O₀ := O₀)
        (matchFace_mem_faceGeomEdges M e) with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (matchingPerm eR eF M)) with hs | hs <;>
    rcases hprod with hp | hp <;> simp [hs, hp]

theorem matchingSign_ne_zero (σ : S.Face → Bool) (O₀ : Set S.graph.E)
    (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) :
    matchingSign S σ O₀ f₀ R eR eF M ≠ 0 := by
  rcases matchingSign_eq_one_or_neg_one σ O₀ eR eF M with h | h <;> simp [h]

private noncomputable def matchingOfPerm (eR : Fin R.card ≃ ↥R)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (τ : Equiv.Perm (Fin R.card))
    (hτ : ∀ i : Fin R.card, (eR i).1 ∈ faceGeomEdges S (eF (τ i)).1) :
    PerfectMatching S f₀ R := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin R.card ↦ (eF (τ i), eR i)), ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hτ i
  · intro f
    let i₀ : Fin R.card := τ.symm (eF.symm f)
    refine ⟨eR i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, by simp [i₀]⟩, fun e he ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hj' : j = i₀ := τ.injective (eF.injective ((congrArg Prod.fst hj).trans (by simp [i₀])))
    exact hj'.symm ▸ (congrArg Prod.snd hj).symm
  · intro e
    let i₀ : Fin R.card := eR.symm e
    refine ⟨eF (τ i₀), Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, by simp [i₀]⟩, fun f hf ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf
    have hj' : j = i₀ := eR.injective ((congrArg Prod.snd hj).trans (by simp [i₀]))
    exact hj'.symm ▸ (congrArg Prod.fst hj).symm

private lemma matchingOfPerm_matchFace (eR : Fin R.card ≃ ↥R)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (τ : Equiv.Perm (Fin R.card))
    (hτ : ∀ i : Fin R.card, (eR i).1 ∈ faceGeomEdges S (eF (τ i)).1) (i : Fin R.card) :
    matchFace (matchingOfPerm eR eF τ hτ) (eR i) = eF (τ i) := by
  classical rw [matchFace_eq_iff]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

variable (S) in
/-- Lemma `\label{sign}` (`pfaff.tex:508-527`, determinant identity): the sum of `Λ(M)` over all
perfect matchings `M` in `G(K')` equals the determinant of the `R × F(K')` submatrix `∂_R`. -/
theorem sum_matchingSign_eq_det (σ : S.Face → Bool) (O₀ : Set S.graph.E) (f₀ : S.Face)
    (R : Finset S.graph.GeomEdge) (eR : Fin R.card ≃ ↥R)
    (eF : Fin R.card ≃ PuncturedFace S f₀) [Fintype (PerfectMatching S f₀ R)] :
    ∑ M : PerfectMatching S f₀ R, matchingSign S σ O₀ f₀ R eR eF M =
      ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
        (fun i ↦ (eR i).1) (fun j ↦ eF j)).det := by
  classical
  let A : Matrix (Fin R.card) (Fin R.card) ℤ :=
    (puncturedIncidenceMatrix S σ O₀ f₀).submatrix (fun i ↦ (eR i).1) (fun j ↦ eF j)
  change _ = A.det
  rw [← Matrix.det_transpose, Matrix.det_apply']
  let P := fun τ : Equiv.Perm (Fin R.card) ↦
    ∀ i : Fin R.card, (eR i).1 ∈ faceGeomEdges S (eF (τ i)).1
  have hsub :
      (∑ τ : Equiv.Perm (Fin R.card),
        ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, A.transpose (τ i) i) =
      ∑ τ : Equiv.Perm (Fin R.card) with P τ,
        ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, A.transpose (τ i) i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_forall] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hzero : A.transpose (τ i₀) i₀ = 0 := by
      simp only [A, Matrix.transpose_apply, Matrix.submatrix_apply,
        puncturedIncidenceMatrix_apply]
      exact incidenceNumber_eq_zero_of_notMem hi₀
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (f := fun i ↦ A.transpose (τ i) i) (Finset.mem_univ i₀) hzero)
  calc
    ∑ M : PerfectMatching S f₀ R, matchingSign S σ O₀ f₀ R eR eF M
      = ∑ τ : Equiv.Perm (Fin R.card) with P τ,
          ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, A.transpose (τ i) i := by
        refine Finset.sum_bij' (fun M _ ↦ matchingPerm eR eF M)
          (fun τ hτ ↦ matchingOfPerm eR eF τ (Finset.mem_filter.mp hτ).2) ?_ ?_ ?_ ?_ ?_
        · intro M _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          rw [apply_matchingPerm]
          exact matchFace_mem_faceGeomEdges M (eR i)
        · intro _ _; exact Finset.mem_univ _
        · intro M _
          apply perfectMatching_ext
          intro e
          obtain ⟨i, rfl⟩ := eR.surjective e
          rw [matchingOfPerm_matchFace, apply_matchingPerm]
        · intro τ _
          ext i
          simp [matchingPerm_apply, matchingOfPerm_matchFace]
        · intro M _
          rw [matchingSign_def, prod_matching_eq_prod_univ, ← Fintype.prod_equiv eR
            (fun i ↦ incidenceNumber S σ O₀ (matchFace M (eR i)).1 (eR i).1)
            (fun e ↦ incidenceNumber S σ O₀ (matchFace M e).1 e.1) (fun _ ↦ rfl)]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [A]
    _ = ∑ τ : Equiv.Perm (Fin R.card),
          ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, A.transpose (τ i) i := hsub.symm

variable (S) in
/-- Lemma `\label{sign}` (`pfaff.tex:508-527`, nonvanishing): whenever `det(∂_R) ≠ 0`, the sum
of matching signs `∑ M, Λ(M)` is nonzero. -/
theorem sum_matchingSign_ne_zero (σ : S.Face → Bool) (O₀ : Set S.graph.E) (f₀ : S.Face)
    (R : Finset S.graph.GeomEdge) (eR : Fin R.card ≃ ↥R)
    (eF : Fin R.card ≃ PuncturedFace S f₀) [Fintype (PerfectMatching S f₀ R)]
    (hdet : ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
      (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0) :
    ∑ M : PerfectMatching S f₀ R, matchingSign S σ O₀ f₀ R eR eF M ≠ 0 := by
  rw [sum_matchingSign_eq_det]
  exact hdet

variable (S) in
/-- Corollary of Lemma `\label{sign}`: whenever `det(∂_R) ≠ 0`, `G(K')` admits at least one
perfect matching. -/
theorem nonempty_perfectMatching (σ : S.Face → Bool) (O₀ : Set S.graph.E) (f₀ : S.Face)
    (R : Finset S.graph.GeomEdge) (eR : Fin R.card ≃ ↥R)
    (eF : Fin R.card ≃ PuncturedFace S f₀)
    (hdet : ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
      (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0) :
    Nonempty (PerfectMatching S f₀ R) := by
  classical
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  have _ : Fintype (PerfectMatching S f₀ R) := Fintype.ofFinite _
  have hne := sum_matchingSign_ne_zero S σ O₀ f₀ R eR eF hdet
  by_contra hemp
  have : IsEmpty (PerfectMatching S f₀ R) := not_nonempty_iff.mp hemp
  exact hne (by simp)

end MatchingSignAndDeterminant

section ModifiedDigraphDegrees

variable {S : SurfaceModel.{u, v, w}} {f₀ : S.Face} {R : Finset S.graph.GeomEdge}

/-- Every vertex `v` of `G_M` has at most one in-neighbor in `G_M`. -/
theorem modifiedDigraph_eq_of_adj (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {M : PerfectMatching S f₀ R} {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}
    (h1 : (modifiedDigraph S f₀ R M).Adj u₁ v)
    (h2 : (modifiedDigraph S f₀ R M).Adj u₂ v) : u₁ = u₂ := by
  cases v with
  | inr f =>
    cases u₁ <;> cases u₂
    · have he₁ := (modifiedDigraph_adj_inl_inr M _ f).mp h1
      have he₂ := (modifiedDigraph_adj_inl_inr M _ f).mp h2
      exact congrArg Sum.inl ((matchEdge_eq_iff.mpr he₁).symm.trans (matchEdge_eq_iff.mpr he₂))
    · exact absurd h2 (modifiedDigraph_adj_inr_inr _ _ _)
    · exact absurd h1 (modifiedDigraph_adj_inr_inr _ _ _)
    · exact absurd h1 (modifiedDigraph_adj_inr_inr _ _ _)
  | inl e =>
    cases u₁ <;> cases u₂
    · exact absurd h1 (modifiedDigraph_adj_inl_inl _ _ _)
    · exact absurd h1 (modifiedDigraph_adj_inl_inl _ _ _)
    · exact absurd h2 (modifiedDigraph_adj_inl_inl _ _ _)
    · obtain ⟨hm₁, hn₁⟩ := (modifiedDigraph_adj_inr_inl M _ e).mp h1
      obtain ⟨hm₂, hn₂⟩ := (modifiedDigraph_adj_inr_inl M _ e).mp h2
      obtain ⟨fa, fb, _, _, _, hall⟩ := two_distinct_faces_of_geomEdge hS hdist e.1
      have hmM : e.1 ∈ faceGeomEdges S (matchFace M e).1 := matchFace_mem_faceGeomEdges M e
      have hn₁' : _ ≠ (matchFace M e).1 := fun h ↦
        hn₁ (mem_iff_matchFace_eq.mpr (Subtype.ext h.symm))
      have hn₂' : _ ≠ (matchFace M e).1 := fun h ↦
        hn₂ (mem_iff_matchFace_eq.mpr (Subtype.ext h.symm))
      rcases hall (matchFace M e).1 hmM with hM | hM <;>
        rcases hall _ hm₁ with h₁ | h₁ <;> rcases hall _ hm₂ with h₂ | h₂ <;>
        first
        | exact absurd (h₁.trans hM.symm) hn₁'
        | exact absurd (h₂.trans hM.symm) hn₂'
        | exact congrArg Sum.inr (Subtype.ext (h₁.trans h₂.symm))

/-- Observation `\label{deg}`(a) (`pfaff.tex:537`, out-degree part): every `e ∈ R` has
out-degree `1` in `G_M`. -/
theorem modifiedDigraph_outDegree_inl (M : PerfectMatching S f₀ R)
    [Fintype (PuncturedFace S f₀)] (e : ↥R) :
    (modifiedDigraph S f₀ R M).outDegree (Sum.inl e) = 1 := by
  rw [Digraph.outDegree_def]
  have hset : (modifiedDigraph S f₀ R M).outNeighborSet (Sum.inl e) =
      {Sum.inr (matchFace M e)} := by
    ext v; rw [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
    cases v with
    | inl _ => simp
    | inr f =>
      simp only [modifiedDigraph_adj_inl_inr, mem_iff_matchFace_eq, Sum.inr.injEq, eq_comm]
  rw [hset, Set.ncard_singleton]

/-- Observation `\label{deg}`(b) (`pfaff.tex:538`): every `f ∈ F(K')` has in-degree `1` in `G_M`.
-/
theorem modifiedDigraph_inDegree_inr (M : PerfectMatching S f₀ R)
    [Fintype (PuncturedFace S f₀)] (f : PuncturedFace S f₀) :
    (modifiedDigraph S f₀ R M).inDegree (Sum.inr f) = 1 := by
  rw [Digraph.inDegree_def]
  have hset : (modifiedDigraph S f₀ R M).inNeighborSet (Sum.inr f) =
      {Sum.inl (matchEdge M f)} := by
    ext u; rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    cases u with
    | inl e =>
      simp only [modifiedDigraph_adj_inl_inr, mem_iff_matchEdge_eq, Sum.inl.injEq, eq_comm]
    | inr _ => simp
  rw [hset, Set.ncard_singleton]

/-- Repaired Observation `\label{deg}`(a) (`pfaff.tex:537`, internal case): every internal basis
edge `e ∈ R` has in-degree `1` in `G_M`. -/
theorem modifiedDigraph_inDegree_inl_of_internal (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) [Fintype (PuncturedFace S f₀)]
    (M : PerfectMatching S f₀ R) {e : ↥R} (he : IsInternalEdge S f₀ e.1) :
    (modifiedDigraph S f₀ R M).inDegree (Sum.inl e) = 1 := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hall⟩ := internalEdge_two_faces hS hdist he
  rw [Digraph.inDegree_def]
  have hset : ∀ {fa fb : PuncturedFace S f₀}, fa ≠ fb → e.1 ∈ faceGeomEdges S fb.1 →
      (∀ f, e.1 ∈ faceGeomEdges S f.1 → f = fa ∨ f = fb) → matchFace M e = fa →
      (modifiedDigraph S f₀ R M).inNeighborSet (Sum.inl e) = {Sum.inr fb} :=
    fun hab hfb hfa hM ↦ by
      ext u; rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
      cases u with
      | inl _ => simp
      | inr f =>
        simp only [modifiedDigraph_adj_inr_inl, mem_iff_matchFace_eq, hM, Sum.inr.injEq]
        exact ⟨fun ⟨hm, hne1⟩ ↦ (hfa f hm).resolve_left (Ne.symm hne1), fun h ↦ h ▸ ⟨hfb, hab⟩⟩
  rcases hall (matchFace M e) (matchFace_mem_faceGeomEdges M e) with hM | hM
  · rw [hset hne hf₂ hall hM, Set.ncard_singleton]
  · rw [hset hne.symm hf₁ (fun f hf ↦ (hall f hf).symm) hM, Set.ncard_singleton]

/-- Repaired Observation `\label{deg}`(a) (`pfaff.tex:537`, external case): every external basis
edge `e ∈ R` has in-degree `0` in `G_M`. -/
theorem modifiedDigraph_inDegree_inl_of_external (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) [Fintype (PuncturedFace S f₀)]
    (M : PerfectMatching S f₀ R) {e : ↥R} (he : IsExternalEdge S f₀ e.1) :
    (modifiedDigraph S f₀ R M).inDegree (Sum.inl e) = 0 := by
  obtain ⟨f, _, huniq⟩ := externalEdge_existsUnique_face hS hdist he
  have hMf : matchFace M e = f := huniq (matchFace M e) (matchFace_mem_faceGeomEdges M e)
  rw [Digraph.inDegree_eq_zero_iff]
  intro u hu
  cases u with
  | inl _ => exact modifiedDigraph_adj_inl_inl M _ _ hu
  | inr g =>
    obtain ⟨hm, hnot⟩ := (modifiedDigraph_adj_inr_inl M g e).mp hu
    exact hnot (mem_iff_matchFace_eq.mpr (hMf.trans (huniq g hm).symm))

/-- Repaired Observation `\label{deg}` (`pfaff.tex:534-540`, unified bound): every vertex of `G_M`
has in-degree at most `1`. -/
theorem modifiedDigraph_inDegree_le_one (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    [Fintype (PuncturedFace S f₀)] (M : PerfectMatching S f₀ R)
    (v : ↥R ⊕ PuncturedFace S f₀) :
    (modifiedDigraph S f₀ R M).inDegree v ≤ 1 := by
  cases v with
  | inl e =>
    by_cases he : IsExternalEdge S f₀ e.1
    · rw [modifiedDigraph_inDegree_inl_of_external hS hdist M he]; omega
    · rw [isExternalEdge_iff] at he
      rw [modifiedDigraph_inDegree_inl_of_internal hS hdist M (isInternalEdge_iff.mpr he)]
  | inr f => rw [modifiedDigraph_inDegree_inr]

end ModifiedDigraphDegrees

section CycleInvolution

private def cycleComp {V : Type*} (D : Digraph V) (c : V) : Set V :=
  {w : V | TransGen D.Adj c w ∧ TransGen D.Adj w c}

private lemma mem_cycleComp_self {V : Type*} {D : Digraph V} {c : V}
    (hc : TransGen D.Adj c c) : c ∈ cycleComp D c :=
  ⟨hc, hc⟩

private lemma mem_cycleComp_of_adj {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c u v : V} (hv : v ∈ cycleComp D c) (huv : D.Adj u v) : u ∈ cycleComp D c := by
  obtain ⟨w, hcw, hwv⟩ := TransGen.tail'_iff.mp hv.1
  obtain rfl : u = w := hinj huv hwv
  have huc : TransGen D.Adj u c := hv.2.head huv
  rcases reflTransGen_iff_eq_or_transGen.mp hcw with rfl | hcu
  · exact ⟨hv.1.trans hv.2, huc⟩
  · exact ⟨hcu, huc⟩

private lemma exists_adj_in_cycleComp {V : Type*} {D : Digraph V} {c v : V}
    (hv : v ∈ cycleComp D c) : ∃ w ∈ cycleComp D c, D.Adj v w := by
  obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp (hv.2.trans hv.1)
  refine ⟨w, ⟨hv.1.tail hvw, ?_⟩, hvw⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv'
  · exact hv.2
  · exact hwv'.trans hv.2

private lemma cycleComp_existsUnique_adj {V : Type*} [Finite V] {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v : V} (hv : v ∈ cycleComp D c) :
    (∃! w : V, w ∈ cycleComp D c ∧ D.Adj v w) ∧
      (∃! u : V, u ∈ cycleComp D c ∧ D.Adj u v) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let DC := D.induce (cycleComp D c)
  have hout_pos : ∀ x : cycleComp D c, 1 ≤ DC.outDegree x := fun x ↦ by
    obtain ⟨w, hw, hxw⟩ := exists_adj_in_cycleComp x.2
    exact Digraph.outDegree_pos_iff.mpr ⟨⟨w, hw⟩, Digraph.induce_adj.mpr hxw⟩
  have hin_le : ∀ x : cycleComp D c, DC.inDegree x ≤ 1 := fun x ↦ by
    rw [Digraph.inDegree_eq_card_filter, Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact Subtype.ext (hinj (Digraph.induce_adj.mp hu₁) (Digraph.induce_adj.mp hu₂))
  have hbal := Digraph.sum_outDegree_eq_sum_inDegree DC
  have h1 : ∑ _ : cycleComp D c, 1 ≤ ∑ x, DC.outDegree x :=
    Finset.sum_le_sum fun x _ ↦ hout_pos x
  have h2 : ∑ x, DC.inDegree x ≤ ∑ _ : cycleComp D c, 1 :=
    Finset.sum_le_sum fun x _ ↦ hin_le x
  have hout_eq : DC.outDegree ⟨v, hv⟩ = 1 :=
    ((Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hout_pos y)).mp
      (le_antisymm h1 (hbal ▸ h2)) ⟨v, hv⟩ (Finset.mem_univ _)).symm
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout_eq
  obtain ⟨w, hw⟩ := hout_eq
  have hmem : ∀ x : cycleComp D c, DC.Adj ⟨v, hv⟩ x ↔ x = w := fun x ↦ by
    simpa [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp hw x
  refine ⟨⟨w.1, ⟨w.2, Digraph.induce_adj.mp ((hmem w).mpr rfl)⟩, fun w' ⟨hw', hvw'⟩ ↦ ?_⟩, ?_⟩
  · exact congrArg Subtype.val ((hmem ⟨w', hw'⟩).mp (Digraph.induce_adj.mpr hvw'))
  · obtain ⟨u, _, huv⟩ := TransGen.tail'_iff.mp hv.1
    exact ⟨u, ⟨mem_cycleComp_of_adj hinj hv huv, huv⟩, fun _ ⟨_, hu'v⟩ ↦ hinj hu'v huv⟩

private noncomputable def nextInComp {V : Type*} (D : Digraph V) (C : Set V) (v : V) : V := by
  classical exact if h : ∃ w ∈ C, D.Adj v w then Classical.choose h else v

private noncomputable def prevInComp {V : Type*} (D : Digraph V) (C : Set V) (v : V) : V := by
  classical exact if h : ∃ u ∈ C, D.Adj u v then Classical.choose h else v

private lemma nextInComp_spec {V : Type*} {D : Digraph V}
    {c v : V} (hv : v ∈ cycleComp D c) :
    nextInComp D (cycleComp D c) v ∈ cycleComp D c ∧
      D.Adj v (nextInComp D (cycleComp D c) v) := by
  have hex : ∃ w ∈ cycleComp D c, D.Adj v w := exists_adj_in_cycleComp hv
  dsimp only [nextInComp]; split_ifs
  exact Classical.choose_spec ‹_›

private lemma nextInComp_eq_of_adj {V : Type*} [Finite V] {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v w : V} (hv : v ∈ cycleComp D c) (hw : w ∈ cycleComp D c) (hvw : D.Adj v w) :
    nextInComp D (cycleComp D c) v = w := by
  obtain ⟨⟨w₀, _, huniq⟩, -⟩ := cycleComp_existsUnique_adj hinj hv
  exact (huniq _ (nextInComp_spec hv)).trans (huniq w ⟨hw, hvw⟩).symm

private lemma prevInComp_spec {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v : V} (hv : v ∈ cycleComp D c) :
    prevInComp D (cycleComp D c) v ∈ cycleComp D c ∧
      D.Adj (prevInComp D (cycleComp D c) v) v := by
  obtain ⟨u, _, huv⟩ := TransGen.tail'_iff.mp hv.1
  have hex : ∃ x ∈ cycleComp D c, D.Adj x v := ⟨u, mem_cycleComp_of_adj hinj hv huv, huv⟩
  dsimp only [prevInComp]; split_ifs
  exact Classical.choose_spec ‹_›

private lemma prevInComp_eq_of_adj {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c u v : V} (hv : v ∈ cycleComp D c) (huv : D.Adj u v) :
    prevInComp D (cycleComp D c) v = u :=
  hinj (prevInComp_spec hinj hv).2 huv

private lemma prevInComp_nextInComp {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v : V} (hv : v ∈ cycleComp D c) :
    prevInComp D (cycleComp D c) (nextInComp D (cycleComp D c) v) = v :=
  prevInComp_eq_of_adj hinj (nextInComp_spec hv).1 (nextInComp_spec hv).2

private lemma nextInComp_prevInComp {V : Type*} [Finite V] {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v : V} (hv : v ∈ cycleComp D c) :
    nextInComp D (cycleComp D c) (prevInComp D (cycleComp D c) v) = v :=
  nextInComp_eq_of_adj hinj (prevInComp_spec hinj hv).1 hv (prevInComp_spec hinj hv).2

private lemma iterate_prevInComp_mem {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c v : V} (hv : v ∈ cycleComp D c) :
    ∀ n : ℕ, (prevInComp D (cycleComp D c))^[n] v ∈ cycleComp D c
  | 0 => hv
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (prevInComp_spec hinj (iterate_prevInComp_mem hinj hv n)).1

private lemma iterate_nextInComp_mem {V : Type*} {D : Digraph V}
    {c v : V} (hv : v ∈ cycleComp D c) :
    ∀ n : ℕ, (nextInComp D (cycleComp D c))^[n] v ∈ cycleComp D c
  | 0 => hv
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (nextInComp_spec (iterate_nextInComp_mem hv n)).1

private lemma exists_iterate_nextInComp_eq {V : Type*} [Finite V] {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    {c x y : V} (hx : x ∈ cycleComp D c) (hy : y ∈ cycleComp D c) (hxy : TransGen D.Adj x y) :
    ∃ n : ℕ, 0 < n ∧ (nextInComp D (cycleComp D c))^[n] x = y := by
  induction hxy with
  | single hadj => exact ⟨1, Nat.one_pos, nextInComp_eq_of_adj hinj hx hy hadj⟩
  | @tail u v _ huv ih =>
    have hu : u ∈ cycleComp D c := mem_cycleComp_of_adj hinj hy huv
    obtain ⟨n, _, hn⟩ := ih hu
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [Function.iterate_succ_apply', hn, nextInComp_eq_of_adj hinj hu hy huv]

private lemma iterate_prevInComp_of_iterate_nextInComp {V : Type*} {D : Digraph V}
    (hinj : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂) {c : V} :
    ∀ (n : ℕ) {x : V}, x ∈ cycleComp D c →
      (prevInComp D (cycleComp D c))^[n] ((nextInComp D (cycleComp D c))^[n] x) = x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      prevInComp_nextInComp hinj (iterate_nextInComp_mem hx n)]
    exact iterate_prevInComp_of_iterate_nextInComp hinj n hx

private lemma transGen_iff_of_reverseOn {V : Type*} {D D' : Digraph V} {C : Set V}
    (h1 : ∀ u ∈ C, ∀ v ∈ C, D'.Adj u v ↔ D.Adj v u)
    (h2 : ∀ u ∉ C, ∀ v ∉ C, D'.Adj u v ↔ D.Adj u v)
    (h4 : ∀ u ∉ C, ∀ v ∈ C, ¬ D'.Adj u v ∧ ¬ D.Adj u v) :
    (∀ {x y : V}, TransGen D'.Adj x y → y ∈ C → x ∈ C ∧ TransGen D.Adj y x) ∧
      (∀ {x y : V}, TransGen D'.Adj x y → x ∉ C → y ∉ C ∧ TransGen D.Adj x y) := by
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · induction hxy with
    | single hadj =>
      intro hy; have hx : _ ∈ C := by_contra fun hnx ↦ (h4 _ hnx _ hy).1 hadj
      exact ⟨hx, .single ((h1 _ hx _ hy).mp hadj)⟩
    | @tail u v _ huv ih =>
      intro hv; have hu : u ∈ C := by_contra fun hnu ↦ (h4 u hnu _ hv).1 huv
      obtain ⟨hx, hux⟩ := ih hu; exact ⟨hx, TransGen.head ((h1 u hu _ hv).mp huv) hux⟩
  · induction hxy with
    | single hadj =>
      intro hx; have hy : _ ∉ C := fun hy ↦ (h4 _ hx _ hy).1 hadj
      exact ⟨hy, .single ((h2 _ hx _ hy).mp hadj)⟩
    | @tail u v _ huv ih =>
      intro hx; obtain ⟨hu, hxu⟩ := ih hx; have hv : _ ∉ C := fun hv ↦ (h4 u hu _ hv).1 huv
      exact ⟨hv, hxu.tail ((h2 u hu _ hv).mp huv)⟩

private lemma exists_cyclicFace_of_not_isAcyclic {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    {M : PerfectMatching S f₀ R} (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    ∃ i : Fin R.card,
      TransGen (modifiedDigraph S f₀ R M).Adj (Sum.inr (eF i)) (Sum.inr (eF i)) := by
  rw [Digraph.isAcyclic_iff] at hcyc; push Not at hcyc
  obtain ⟨w, hw⟩ := hcyc
  cases w with
  | inr f => exact ⟨eF.symm f, by simpa using hw⟩
  | inl e =>
    obtain ⟨u, heu, hue⟩ := TransGen.head'_iff.mp hw
    cases u with
    | inl _ => exact absurd heu (modifiedDigraph_adj_inl_inl _ _ _)
    | inr f =>
      refine ⟨eF.symm f, ?_⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hue with h | hue'
      · cases h
      · simpa using hue'.tail heu

private noncomputable def cyclicFaceIndices {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) : Finset (Fin R.card) := by
  classical
  exact Finset.univ.filter fun i : Fin R.card ↦
    TransGen (modifiedDigraph S f₀ R M).Adj (Sum.inr (eF i)) (Sum.inr (eF i))

private lemma cyclicFaceIndices_nonempty {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    {M : PerfectMatching S f₀ R} (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    (cyclicFaceIndices eF M).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := exists_cyclicFace_of_not_isAcyclic eF hcyc
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private noncomputable def minCyclicFace {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    {M : PerfectMatching S f₀ R} (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    PuncturedFace S f₀ :=
  eF ((cyclicFaceIndices eF M).min' (cyclicFaceIndices_nonempty eF hcyc))

private lemma minCyclicFace_mem {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    {M : PerfectMatching S f₀ R} (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    TransGen (modifiedDigraph S f₀ R M).Adj
      (Sum.inr (minCyclicFace eF hcyc)) (Sum.inr (minCyclicFace eF hcyc)) := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.min'_mem _ (cyclicFaceIndices_nonempty eF hcyc))).2

private lemma inl_mem_cycleComp_iff_matchFace {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {M : PerfectMatching S f₀ R} {c : ↥R ⊕ PuncturedFace S f₀} (e : ↥R) :
    Sum.inl e ∈ cycleComp (modifiedDigraph S f₀ R M) c ↔
      Sum.inr (matchFace M e) ∈ cycleComp (modifiedDigraph S f₀ R M) c := by
  let D := modifiedDigraph S f₀ R M
  have hinj : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  constructor
  · intro he
    have hnext := nextInComp_spec he
    cases hw : nextInComp D (cycleComp D c) (Sum.inl e) with
    | inl _ => exact absurd (hw ▸ hnext.2) (modifiedDigraph_adj_inl_inl _ _ _)
    | inr f =>
      rw [hw] at hnext
      have hmf : matchFace M e = f := (modifiedDigraph_adj_inl_inr_iff_matchFace M e f).mp hnext.2
      exact hmf ▸ hnext.1
  · intro hf
    exact mem_cycleComp_of_adj hinj hf
      ((modifiedDigraph_adj_inl_inr M e _).mpr (mem_of_matchFace M e))

private noncomputable def revMatchFace {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic)
    (e : ↥R) : PuncturedFace S f₀ := by
  classical
  let D := modifiedDigraph S f₀ R M
  let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
  exact if Sum.inl e ∈ C then
    match prevInComp D C (Sum.inl e) with | Sum.inr f => f | Sum.inl _ => matchFace M e
  else matchFace M e

private noncomputable def revMatchEdge {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic)
    (f : PuncturedFace S f₀) : ↥R := by
  classical
  let D := modifiedDigraph S f₀ R M
  let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
  exact if Sum.inr f ∈ C then
    match nextInComp D C (Sum.inr f) with | Sum.inl e => e | Sum.inr _ => matchEdge M f
  else matchEdge M f

private lemma inr_revMatchFace_eq {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) {e : ↥R}
    (he : Sum.inl e ∈ cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) :
    Sum.inr (revMatchFace eF M hcyc e) =
      prevInComp (modifiedDigraph S f₀ R M)
        (cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) (Sum.inl e) := by
  have hinj : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀},
      (modifiedDigraph S f₀ R M).Adj u₁ v → (modifiedDigraph S f₀ R M).Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  have hp := prevInComp_spec hinj he
  dsimp only [revMatchFace]; split_ifs
  cases hp_val : prevInComp (modifiedDigraph S f₀ R M)
      (cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) (Sum.inl e) with
  | inl e' => exact absurd (hp_val ▸ hp.2) (modifiedDigraph_adj_inl_inl _ _ _)
  | inr f' => rfl

private lemma revMatchFace_of_notMem {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) {e : ↥R}
    (he : Sum.inl e ∉ cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) :
    revMatchFace eF M hcyc e = matchFace M e := by
  dsimp only [revMatchFace]; split_ifs; rfl

private lemma inl_revMatchEdge_eq {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic)
    {f : PuncturedFace S f₀}
    (hf : Sum.inr f ∈ cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) :
    Sum.inl (revMatchEdge eF M hcyc f) =
      nextInComp (modifiedDigraph S f₀ R M)
        (cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) (Sum.inr f) := by
  have hn := nextInComp_spec hf
  dsimp only [revMatchEdge]; split_ifs
  cases hn_val : nextInComp (modifiedDigraph S f₀ R M)
      (cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) (Sum.inr f) with
  | inl e' => rfl
  | inr f' => exact absurd (hn_val ▸ hn.2) (modifiedDigraph_adj_inr_inr _ _ _)

private lemma revMatchEdge_of_notMem {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic)
    {f : PuncturedFace S f₀}
    (hf : Sum.inr f ∉ cycleComp (modifiedDigraph S f₀ R M) (Sum.inr (minCyclicFace eF hcyc))) :
    revMatchEdge eF M hcyc f = matchEdge M f := by
  dsimp only [revMatchEdge]; split_ifs; rfl

private noncomputable def revCycleMatching {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    PerfectMatching S f₀ R := by
  classical
  let D := modifiedDigraph S f₀ R M
  let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
  have hinj : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  have hleft : ∀ e : ↥R, revMatchEdge eF M hcyc (revMatchFace eF M hcyc e) = e := fun e ↦ by
    by_cases he : Sum.inl e ∈ C
    · have hrf : Sum.inr (revMatchFace eF M hcyc e) ∈ C :=
        (inr_revMatchFace_eq hS hdist eF M hcyc he).symm ▸ (prevInComp_spec hinj he).1
      apply Sum.inl.inj
      rw [inl_revMatchEdge_eq eF M hcyc hrf,
        inr_revMatchFace_eq hS hdist eF M hcyc he, nextInComp_prevInComp hinj he]
    · have hnf : Sum.inr (matchFace M e) ∉ C :=
        fun h ↦ he ((inl_mem_cycleComp_iff_matchFace hS hdist e).mpr h)
      rw [revMatchFace_of_notMem _ _ _ he, revMatchEdge_of_notMem _ _ _ hnf, matchEdge_matchFace]
  have hright : ∀ f : PuncturedFace S f₀,
      revMatchFace eF M hcyc (revMatchEdge eF M hcyc f) = f := fun f ↦ by
    by_cases hf : Sum.inr f ∈ C
    · have hre : Sum.inl (revMatchEdge eF M hcyc f) ∈ C :=
        (inl_revMatchEdge_eq eF M hcyc hf).symm ▸ (nextInComp_spec hf).1
      apply Sum.inr.inj
      rw [inr_revMatchFace_eq hS hdist eF M hcyc hre,
        inl_revMatchEdge_eq eF M hcyc hf, prevInComp_nextInComp hinj hf]
    · have hne : Sum.inl (matchEdge M f) ∉ C := fun h ↦ by
        have hm := (inl_mem_cycleComp_iff_matchFace hS hdist (matchEdge M f)).mp h
        rw [matchFace_matchEdge] at hm
        exact hf hm
      rw [revMatchEdge_of_notMem _ _ _ hf, revMatchFace_of_notMem _ _ _ hne, matchFace_matchEdge]
  refine ⟨Finset.univ.image (fun e : ↥R ↦ (revMatchFace eF M hcyc e, e)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    by_cases he : Sum.inl e ∈ C
    · have hp := prevInComp_spec hinj he
      rw [← inr_revMatchFace_eq hS hdist eF M hcyc he] at hp
      exact ((modifiedDigraph_adj_inr_inl M _ e).mp hp.2).1
    · rw [revMatchFace_of_notMem _ _ _ he]; exact matchFace_mem_faceGeomEdges M e
  · intro f
    refine ⟨revMatchEdge eF M hcyc f,
      Finset.mem_image.mpr ⟨revMatchEdge eF M hcyc f, Finset.mem_univ _, by rw [hright f]⟩,
      fun e he ↦ ?_⟩
    obtain ⟨e', _, he'⟩ := Finset.mem_image.mp he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he'
    exact (hleft e').symm
  · intro e
    refine ⟨revMatchFace eF M hcyc e,
      Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, fun f hf ↦ ?_⟩
    obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hf
    obtain ⟨rfl, heeq⟩ := Prod.ext_iff.mp he'
    exact congrArg (revMatchFace eF M hcyc) heeq

private lemma revCycleMatching_matchFace {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) (e : ↥R) :
    matchFace (revCycleMatching hS hdist eF M hcyc) e = revMatchFace eF M hcyc e := by
  classical
  rw [matchFace_eq_iff]; exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩

private lemma revCycleMatching_adj_cases {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    let D := modifiedDigraph S f₀ R M
    let D' := modifiedDigraph S f₀ R (revCycleMatching hS hdist eF M hcyc)
    let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
    (∀ u ∈ C, ∀ v ∈ C, D'.Adj u v ↔ D.Adj v u) ∧
      (∀ u ∉ C, ∀ v ∉ C, D'.Adj u v ↔ D.Adj u v) ∧
      (∀ u ∉ C, ∀ v ∈ C, ¬ D'.Adj u v ∧ ¬ D.Adj u v) := by
  intro D D' C
  have hinj : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  have hmatch_eq : ∀ e : ↥R, Sum.inl e ∉ C →
      matchFace (revCycleMatching hS hdist eF M hcyc) e = matchFace M e := fun e he ↦ by
    rw [revCycleMatching_matchFace, revMatchFace_of_notMem _ _ _ he]
  have h1 : ∀ u ∈ C, ∀ v ∈ C, D'.Adj u v ↔ D.Adj v u := fun u hu v hv ↦ by
    cases u <;> cases v <;> simp only [D, D', modifiedDigraph_adj_inl_inl,
      modifiedDigraph_adj_inr_inr]
    · rename_i e f
      simp only [modifiedDigraph_adj_inl_inr, mem_iff_matchFace_eq, revCycleMatching_matchFace]
      have hrf := inr_revMatchFace_eq hS hdist eF M hcyc hu
      refine ⟨fun hf ↦ ?_, fun hfe ↦ ?_⟩
      · rw [hf] at hrf; exact hrf ▸ (prevInComp_spec hinj hu).2
      · rw [prevInComp_eq_of_adj hinj hu hfe] at hrf; exact Sum.inr.inj hrf
    · rename_i f e
      simp only [modifiedDigraph_adj_inr_inl, mem_iff_matchFace_eq, revCycleMatching_matchFace,
        modifiedDigraph_adj_inl_inr]
      have hrf := inr_revMatchFace_eq hS hdist eF M hcyc hv
      refine ⟨fun ⟨hm, hne⟩ ↦ by_contra fun hnot ↦ ?_, fun hfe ↦ ?_⟩
      · have heq := prevInComp_eq_of_adj hinj hv ((modifiedDigraph_adj_inr_inl M f e).mpr
          ⟨hm, fun hm' ↦ hnot (mem_iff_matchFace_eq.mp hm')⟩)
        rw [heq] at hrf; exact hne (Sum.inr.inj hrf)
      · refine ⟨hfe ▸ matchFace_mem_faceGeomEdges M e, fun hne ↦ ?_⟩
        rw [hne] at hrf
        have hp := (prevInComp_spec hinj hv).2
        rw [← hrf] at hp
        exact ((modifiedDigraph_adj_inr_inl M f e).mp hp).2 (mem_iff_matchFace_eq.mpr hfe)
  have h2 : ∀ u ∉ C, ∀ v ∉ C, D'.Adj u v ↔ D.Adj u v := fun u hu v hv ↦ by
    cases u <;> cases v <;> simp [D, D', hmatch_eq, hu, hv, mem_iff_matchFace_eq]
  have h4 : ∀ u ∉ C, ∀ v ∈ C, ¬ D'.Adj u v ∧ ¬ D.Adj u v := fun u hu v hv ↦ by
    have hnotD : ¬ D.Adj u v := fun hadj ↦ hu (mem_cycleComp_of_adj hinj hv hadj)
    refine ⟨?_, hnotD⟩
    cases u <;> cases v <;> simp only [D', modifiedDigraph_adj_inl_inl,
      modifiedDigraph_adj_inr_inr, not_false_eq_true]
    · rename_i e f
      intro hadj
      rw [modifiedDigraph_adj_inl_inr, mem_iff_matchFace_eq, hmatch_eq e hu] at hadj
      exact hnotD ((modifiedDigraph_adj_inl_inr M e f).mpr (mem_iff_matchFace_eq.mpr hadj))
    · rename_i f e
      intro hadj
      obtain ⟨hm, _⟩ := (modifiedDigraph_adj_inr_inl _ f e).mp hadj
      exact hnotD ((modifiedDigraph_adj_inr_inl M f e).mpr ⟨hm, fun hfe ↦
        hu ((mem_iff_matchFace_eq.mp hfe) ▸ (inl_mem_cycleComp_iff_matchFace hS hdist e).mp hv)⟩)
  exact ⟨h1, h2, h4⟩

private lemma revCycleMatching_preserves_cyclic {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    let D := modifiedDigraph S f₀ R M
    let D' := modifiedDigraph S f₀ R (revCycleMatching hS hdist eF M hcyc)
    (∀ w, TransGen D'.Adj w w ↔ TransGen D.Adj w w) ∧
      ¬ D'.IsAcyclic ∧
      (∀ (hcyc' : ¬ D'.IsAcyclic),
        minCyclicFace eF hcyc' = minCyclicFace eF hcyc ∧
        cycleComp D' (Sum.inr (minCyclicFace eF hcyc')) =
          cycleComp D (Sum.inr (minCyclicFace eF hcyc))) := by
  classical
  intro D D'
  obtain ⟨h1, h2, h4⟩ := revCycleMatching_adj_cases hS hdist eF M hcyc
  obtain ⟨hrev, hstay⟩ := transGen_iff_of_reverseOn h1 h2 h4
  obtain ⟨hrev', hstay'⟩ := transGen_iff_of_reverseOn
    (fun u hu v hv ↦ (h1 v hv u hu).symm) (fun u hu v hv ↦ (h2 u hu v hv).symm)
    (fun u hu v hv ↦ ⟨(h4 u hu v hv).2, (h4 u hu v hv).1⟩)
  have hww : ∀ w, TransGen D'.Adj w w ↔ TransGen D.Adj w w := fun w ↦ by
    by_cases hw : w ∈ cycleComp D (Sum.inr (minCyclicFace eF hcyc))
    · exact ⟨fun h ↦ (hrev h hw).2, fun h ↦ (hrev' h hw).2⟩
    · exact ⟨fun h ↦ (hstay h hw).2, fun h ↦ (hstay' h hw).2⟩
  have hcyc' : ¬ D'.IsAcyclic := fun h ↦ hcyc fun w hw ↦ h w ((hww w).mpr hw)
  refine ⟨hww, hcyc', fun hc' ↦ ?_⟩
  have hset : cyclicFaceIndices eF (revCycleMatching hS hdist eF M hcyc) =
      cyclicFaceIndices eF M := by
    ext i
    simp only [cyclicFaceIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hww (Sum.inr (eF i))
  have hmin_idx : ∀ {s₁ s₂ : Finset (Fin R.card)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
      s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by rintro s₁ _ h₁ h₂ rfl; rfl
  have hmin : minCyclicFace eF hc' = minCyclicFace eF hcyc := congrArg eF (hmin_idx _ _ hset)
  refine ⟨hmin, ?_⟩
  rw [hmin]
  have hc_mem : Sum.inr (minCyclicFace eF hcyc) ∈
      cycleComp D (Sum.inr (minCyclicFace eF hcyc)) :=
    mem_cycleComp_self (minCyclicFace_mem eF hcyc)
  ext w
  refine ⟨fun ⟨hcw, hwc⟩ ↦ ?_, fun ⟨hcw, hwc⟩ ↦ ?_⟩
  · obtain ⟨hwC, hwc'⟩ := hrev hwc hc_mem; exact ⟨hwc', (hrev hcw hwC).2⟩
  · obtain ⟨hwC, hwc'⟩ := hrev' hwc hc_mem; exact ⟨hwc', (hrev' hcw hwC).2⟩

private lemma revCycleMatching_involutive {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (eF : Fin R.card ≃ PuncturedFace S f₀) (M : PerfectMatching S f₀ R)
    (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    let M' := revCycleMatching hS hdist eF M hcyc
    have hcyc' : ¬ (modifiedDigraph S f₀ R M').IsAcyclic :=
      (revCycleMatching_preserves_cyclic hS hdist eF M hcyc).2.1
    revCycleMatching hS hdist eF M' hcyc' = M := by
  intro M' hcyc'
  let D := modifiedDigraph S f₀ R M
  let D' := modifiedDigraph S f₀ R M'
  let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
  obtain ⟨-, -, hcomp⟩ := revCycleMatching_preserves_cyclic hS hdist eF M hcyc
  obtain ⟨-, hC⟩ := hcomp hcyc'
  have hinj' : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}, D'.Adj u₁ v → D'.Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  obtain ⟨h1, _, _⟩ := revCycleMatching_adj_cases hS hdist eF M hcyc
  apply perfectMatching_ext; intro e
  rw [revCycleMatching_matchFace]
  by_cases he : Sum.inl e ∈ C
  · have he' : Sum.inl e ∈ cycleComp D' (Sum.inr (minCyclicFace eF hcyc')) := hC ▸ he
    apply Sum.inr.inj
    rw [inr_revMatchFace_eq hS hdist eF M' hcyc' he']
    have hnext := nextInComp_spec he
    rw [prevInComp_eq_of_adj hinj' he' ((h1 _ hnext.1 _ he).mpr hnext.2)]
    cases hn : nextInComp D C (Sum.inl e) with
    | inl _ => exact absurd (hn ▸ hnext.2) (modifiedDigraph_adj_inl_inl _ _ _)
    | inr f =>
      exact congrArg Sum.inr
        ((modifiedDigraph_adj_inl_inr_iff_matchFace M e f).mp (hn ▸ hnext.2)).symm
  · have he' : Sum.inl e ∉ cycleComp D' (Sum.inr (minCyclicFace eF hcyc')) := by rwa [hC]
    rw [revMatchFace_of_notMem _ _ _ he', revCycleMatching_matchFace,
      revMatchFace_of_notMem _ _ _ he]

private lemma revCycleMatching_sign_neg {S : SurfaceModel.{u, v, w}} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {σ : S.Face → Bool} {O₀ : Set S.graph.E}
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀)
    (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    (M : PerfectMatching S f₀ R) (hcyc : ¬ (modifiedDigraph S f₀ R M).IsAcyclic) :
    matchingSign S σ O₀ f₀ R eR eF (revCycleMatching hS hdist eF M hcyc) =
      - matchingSign S σ O₀ f₀ R eR eF M := by
  classical
  let M' := revCycleMatching hS hdist eF M hcyc
  let D := modifiedDigraph S f₀ R M
  let C := cycleComp D (Sum.inr (minCyclicFace eF hcyc))
  have hinj : ∀ {u₁ u₂ v : ↥R ⊕ PuncturedFace S f₀}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun h1 h2 ↦ modifiedDigraph_eq_of_adj hS hdist h1 h2
  let S_R : Finset (↥R) := Finset.univ.filter fun e : ↥R ↦ Sum.inl e ∈ C
  let k : ℕ := S_R.card
  let π := matchingPerm eR eF M
  let π' := matchingPerm eR eF M'
  let ρ : Equiv.Perm (Fin R.card) := π⁻¹ * π'
  have hρ_apply : ∀ i : Fin R.card,
      eR (ρ i) = matchEdge M (revMatchFace eF M hcyc (eR i)) := fun i ↦ by
    change eR (π.symm (π' i)) = _
    have hπsym : ∀ j : Fin R.card, π.symm j = eR.symm (matchEdge M (eF j)) := fun j ↦ by
      apply π.injective; simp [π, matchingPerm_apply]
    rw [hπsym, Equiv.apply_symm_apply]
    simp [π', matchingPerm_apply, M', revCycleMatching_matchFace]
  have hρ_ne_iff : ∀ i : Fin R.card, ρ i ≠ i ↔ Sum.inl (eR i) ∈ C := fun i ↦ by
    refine ⟨fun hne ↦ by_contra fun henot ↦ hne (eR.injective (by
        rw [hρ_apply, revMatchFace_of_notMem _ _ _ henot, matchEdge_matchFace])),
      fun he heq ↦ ?_⟩
    have hface : revMatchFace eF M hcyc (eR i) = matchFace M (eR i) := by
      have := congrArg (matchFace M) (congrArg eR heq)
      rwa [hρ_apply, matchFace_matchEdge] at this
    have hrf := inr_revMatchFace_eq hS hdist eF M hcyc he
    rw [hface] at hrf
    exact ((modifiedDigraph_adj_inr_inl M _ _).mp (hrf ▸ (prevInComp_spec hinj he).2)).2
      (mem_of_matchFace M (eR i))
  have hsupp_card : ρ.support.card = k := by
    have hsupp : ρ.support = Finset.univ.filter fun i : Fin R.card ↦ Sum.inl (eR i) ∈ C := by
      ext i; simp [Equiv.Perm.mem_support, hρ_ne_iff]
    rw [hsupp]
    refine Finset.card_bij (fun i _ ↦ eR i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ eR.injective h)
      (fun e he ↦ ⟨eR.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp he).2⟩, by simp⟩)
  have hstep_prev : ∀ i : Fin R.card, Sum.inl (eR i) ∈ C →
      Sum.inl (eR (ρ i)) = prevInComp D C (prevInComp D C (Sum.inl (eR i))) := fun i he ↦ by
    have hrf := inr_revMatchFace_eq hS hdist eF M hcyc he
    have hfC : Sum.inr (revMatchFace eF M hcyc (eR i)) ∈ C := hrf ▸ (prevInComp_spec hinj he).1
    have hprev2 : Sum.inl (matchEdge M (revMatchFace eF M hcyc (eR i))) =
        prevInComp D C (Sum.inr (revMatchFace eF M hcyc (eR i))) :=
      (prevInComp_eq_of_adj hinj hfC
        ((modifiedDigraph_adj_inl_inr M _ _).mpr (mem_of_matchEdge M _))).symm
    rw [hρ_apply, hprev2, hrf]
  have hiter_prev : ∀ (t : ℕ) (i : Fin R.card), Sum.inl (eR i) ∈ C →
      Sum.inl (eR ((ρ ^ t) i)) = (prevInComp D C)^[2 * t] (Sum.inl (eR i)) := fun t ↦ by
    induction t with
    | zero => intro i _; simp
    | succ t ih =>
      intro i he
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hit_mem : Sum.inl (eR ((ρ ^ t) i)) ∈ C :=
        (ih i he).symm ▸ iterate_prevInComp_mem hinj he (2 * t)
      rw [hstep_prev ((ρ ^ t) i) hit_mem, ih i he,
        ← Function.iterate_succ_apply' (prevInComp D C),
        ← Function.iterate_succ_apply' (prevInComp D C)]
      rfl
  have hflip : ∀ w ∈ C, (prevInComp D C w).isLeft = !w.isLeft := fun w hw ↦ by
    have hp := (prevInComp_spec hinj hw).2
    cases w <;> cases h1 : prevInComp D C _
    · exact absurd (h1 ▸ hp) (modifiedDigraph_adj_inl_inl _ _ _)
    · simp
    · simp
    · exact absurd (h1 ▸ hp) (modifiedDigraph_adj_inr_inr _ _ _)
  have hparity : ∀ (n : ℕ) (v : ↥R ⊕ PuncturedFace S f₀), v ∈ C →
      ((prevInComp D C)^[n] v).isLeft = if n % 2 = 0 then v.isLeft else !v.isLeft := fun n ↦ by
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply', hflip _ (iterate_prevInComp_mem hinj hv n), ih v hv]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm, Nat.add_mod]
  have hρ_cycle : ρ.IsCycle := by
    have hfmin_mem : Sum.inr (minCyclicFace eF hcyc) ∈ C :=
      mem_cycleComp_self (minCyclicFace_mem eF hcyc)
    have hnext₀ := nextInComp_spec hfmin_mem
    cases hw₀_val : nextInComp D C (Sum.inr (minCyclicFace eF hcyc)) with
    | inr _ => exact absurd (hw₀_val ▸ hnext₀.2) (modifiedDigraph_adj_inr_inr _ _ _)
    | inl e₀ =>
      have hw₀ : Sum.inl e₀ ∈ C := hw₀_val ▸ hnext₀.1
      refine ⟨eR.symm e₀, (hρ_ne_iff (eR.symm e₀)).mpr (by simpa using hw₀), fun j hj ↦ ?_⟩
      have hj_mem : Sum.inl (eR j) ∈ C := (hρ_ne_iff j).mp hj
      obtain ⟨n, _, hn⟩ := exists_iterate_nextInComp_eq hinj hj_mem hw₀ (hj_mem.2.trans hw₀.1)
      have hprev_eq : (prevInComp D C)^[n] (Sum.inl e₀) = Sum.inl (eR j) :=
        hn ▸ iterate_prevInComp_of_iterate_nextInComp hinj n hj_mem
      have hpar := hparity n (Sum.inl e₀) hw₀
      rw [hprev_eq] at hpar
      have hn_even : n % 2 = 0 := by_contra fun hodd ↦ by simp [hodd] at hpar
      obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
      refine ⟨(t : ℤ), ?_⟩
      rw [zpow_natCast]; apply eR.injective; apply Sum.inl.inj
      rw [hiter_prev t (eR.symm e₀) (by simpa using hw₀)]
      simpa [← ht] using hprev_eq
  have hsign_perm :
      (Equiv.Perm.sign π' : ℤ) = (Equiv.Perm.sign π : ℤ) * (-(-1 : ℤ) ^ k) := by
    have hmul : π' = π * ρ := by simp [ρ]
    rw [hmul, Equiv.Perm.sign_mul, Units.val_mul, hρ_cycle.sign, hsupp_card]; simp
  have hprod_eq :
      (∏ p ∈ M'.1, incidenceNumber S σ O₀ p.1.1 p.2.1) =
        (-1 : ℤ) ^ k * ∏ p ∈ M.1, incidenceNumber S σ O₀ p.1.1 p.2.1 := by
    rw [prod_matching_eq_prod_univ M', prod_matching_eq_prod_univ M,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ↥R ↦ Sum.inl e ∈ C),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ↥R ↦ Sum.inl e ∈ C)
        (fun e ↦ incidenceNumber S σ O₀ (matchFace M e).1 e.1)]
    have hneg_part : (∏ e ∈ S_R, incidenceNumber S σ O₀ (matchFace M' e).1 e.1) =
        (-1 : ℤ) ^ k * ∏ e ∈ S_R, incidenceNumber S σ O₀ (matchFace M e).1 e.1 := by
      have hflip_inc : ∀ e ∈ S_R, incidenceNumber S σ O₀ (matchFace M' e).1 e.1 =
          - incidenceNumber S σ O₀ (matchFace M e).1 e.1 := fun e he ↦ by
        have heC : Sum.inl e ∈ C := (Finset.mem_filter.mp he).2
        have hp := (prevInComp_spec hinj heC).2
        rw [← inr_revMatchFace_eq hS hdist eF M hcyc heC] at hp
        have hne_f : (matchFace M' e).1 ≠ (matchFace M e).1 := fun hval ↦
          ((modifiedDigraph_adj_inr_inl M _ _).mp
            (((revCycleMatching_matchFace hS hdist eF M hcyc e) ▸ Subtype.ext hval) ▸ hp)).2
            (mem_of_matchFace M e)
        exact incidenceNumber_neg_of_ne hdist hσ hO₀ hne_f
          (matchFace_mem_faceGeomEdges M' e) (matchFace_mem_faceGeomEdges M e)
      rw [Finset.prod_congr rfl hflip_inc, Finset.prod_neg]
    have hsame_part :
        (∏ e ∈ Finset.univ.filter (fun e : ↥R ↦ ¬ Sum.inl e ∈ C),
          incidenceNumber S σ O₀ (matchFace M' e).1 e.1) =
        ∏ e ∈ Finset.univ.filter (fun e : ↥R ↦ ¬ Sum.inl e ∈ C),
          incidenceNumber S σ O₀ (matchFace M e).1 e.1 :=
      Finset.prod_congr rfl fun e he ↦ by
        rw [revCycleMatching_matchFace,
          revMatchFace_of_notMem _ _ _ (Finset.mem_filter.mp he).2]
    rw [hneg_part, hsame_part, mul_assoc]
  rw [matchingSign_def, matchingSign_def, hsign_perm, hprod_eq, ← mul_assoc,
    mul_assoc (Equiv.Perm.sign π : ℤ),
    show (-(-1 : ℤ) ^ k) * (-1 : ℤ) ^ k = -1 by rw [neg_mul, ← mul_pow]; simp]
  ring

variable (S) in
/-- Lemma `\label{inv}` (`pfaff.tex:541-567`): the sum of `Λ(M)` over all cyclic perfect
matchings `M` of `G(K')` vanishes. -/
theorem sum_cyclic_matchingSign_eq_zero {σ : S.Face → Bool} {O₀ : Set S.graph.E}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀)
    (f₀ : S.Face) (R : Finset S.graph.GeomEdge)
    (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀)
    [Fintype (PerfectMatching S f₀ R)]
    [DecidablePred (fun M : PerfectMatching S f₀ R ↦ ¬ (modifiedDigraph S f₀ R M).IsAcyclic)] :
    ∑ M : PerfectMatching S f₀ R with ¬ (modifiedDigraph S f₀ R M).IsAcyclic,
      matchingSign S σ O₀ f₀ R eR eF M = 0 := by
  refine Finset.sum_involution
    (fun M hM ↦ revCycleMatching hS hdist eF M (Finset.mem_filter.mp hM).2)
    (fun M hM ↦ ?_) (fun M hM _ ↦ ?_) (fun M hM ↦ ?_) (fun M hM ↦ ?_)
  · rw [revCycleMatching_sign_neg hS hdist hσ hO₀ eR eF M (Finset.mem_filter.mp hM).2]; ring
  · intro heq
    have hsign := revCycleMatching_sign_neg hS hdist hσ hO₀ eR eF M (Finset.mem_filter.mp hM).2
    rw [heq] at hsign
    have hnz := matchingSign_ne_zero σ O₀ eR eF M; omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (revCycleMatching_preserves_cyclic hS hdist eF M (Finset.mem_filter.mp hM).2).2.1⟩
  · exact revCycleMatching_involutive hS hdist eF M (Finset.mem_filter.mp hM).2

end CycleInvolution

section ExistenceOfAcyclicAndPfaffian

/-- Corollary `\label{acyc}` (`pfaff.tex:569-575`): for any closed orientable cellulated surface
`S` with distinct face edges and any punctured face `f₀`, there exists a row basis `R` of
`[∂(K')]` and an acyclic perfect matching `M` in `G(K')`. -/
theorem exists_acyclic_perfectMatching {S : SurfaceModel.{u, v, w}} {σ : S.Face → Bool}
    {O₀ : Set S.graph.E} (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face) :
    ∃ (R : Finset S.graph.GeomEdge) (M : PerfectMatching S f₀ R),
      (modifiedDigraph S f₀ R M).IsAcyclic := by
  classical
  obtain ⟨R, hRcard, hdet⟩ := exists_rowBasis_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  have _ : Fintype (PerfectMatching S f₀ R) := Fintype.ofFinite _
  let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eF : Fin R.card ≃ PuncturedFace S f₀ :=
    (Fintype.equivFinOfCardEq (by rw [hRcard, Nat.card_eq_fintype_card])).symm
  have hsum_ne := sum_matchingSign_ne_zero S σ O₀ f₀ R eR eF (hdet eR eF)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (PerfectMatching S f₀ R))
    (fun M ↦ ¬ (modifiedDigraph S f₀ R M).IsAcyclic) (matchingSign S σ O₀ f₀ R eR eF)
  rw [sum_cyclic_matchingSign_eq_zero S hS hdist hσ hO₀ f₀ R eR eF, zero_add] at hsplit
  have hacyc_ne :
      ∑ M : PerfectMatching S f₀ R with ¬ ¬ (modifiedDigraph S f₀ R M).IsAcyclic,
        matchingSign S σ O₀ f₀ R eR eF M ≠ 0 := by rwa [hsplit]
  obtain ⟨M, hM, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hacyc_ne
  exact ⟨R, M, not_not.mp (Finset.mem_filter.mp hM).2⟩

private def toggleEdge (S : SurfaceModel.{u, v, w}) (O : Set S.graph.E)
    (e : S.graph.GeomEdge) : Set S.graph.E :=
  {d : S.graph.E | S.graph.toGeomEdge d = e ↔ d ∉ O}

private lemma mem_toggleEdge_iff {S : SurfaceModel.{u, v, w}} {O : Set S.graph.E}
    {e : S.graph.GeomEdge} {d : S.graph.E} :
    d ∈ toggleEdge S O e ↔ (S.graph.toGeomEdge d = e ↔ d ∉ O) :=
  Iff.rfl

private lemma isOrientation_toggleEdge {S : SurfaceModel.{u, v, w}} {O : Set S.graph.E}
    (hO : S.graph.IsOrientation O) (e : S.graph.GeomEdge) :
    S.graph.IsOrientation (toggleEdge S O e) := by
  rw [S.graph.isOrientation_iff]; intro d
  rw [mem_toggleEdge_iff, mem_toggleEdge_iff, S.graph.toGeomEdge_rev,
    (S.graph.isOrientation_iff O).mp hO d]
  tauto

private noncomputable def badCount (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    (f₀ : S.Face) (O : Set S.graph.E) (f : PuncturedFace S f₀) : ℕ :=
  Nat.card {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O}

private lemma toGeomEdge_orientedSide {S : SurfaceModel.{u, v, w}} (σ : S.Face → Bool)
    (f : S.Face) (i : Fin (S.sides f)) :
    S.graph.toGeomEdge (S.orientedSide σ ⟨f, i⟩) = S.graph.toGeomEdge (S.side f i) := by
  cases hs : σ f
  · rw [orientedSide_of_eq_false _ hs, S.graph.toGeomEdge_rev, S.outgoing_def]
  · rw [orientedSide_of_eq_true _ hs, S.outgoing_def]

private lemma badCount_toggleEdge_of_notMem {S : SurfaceModel.{u, v, w}}
    (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E)
    {e : S.graph.GeomEdge} {f : PuncturedFace S f₀} (he : e ∉ faceGeomEdges S f.1) :
    badCount S σ f₀ (toggleEdge S O e) f = badCount S σ f₀ O f := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  have hne : S.graph.toGeomEdge (S.orientedSide σ ⟨f.1, i⟩) ≠ e := fun h ↦
    he (mem_faceGeomEdges_iff.mpr ⟨i, (toGeomEdge_orientedSide σ f.1 i).symm.trans h⟩)
  rw [mem_toggleEdge_iff]; tauto

private lemma odd_badCount_toggleEdge_of_mem {S : SurfaceModel.{u, v, w}}
    (hdist : HasDistinctFaceEdges S) (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E)
    {e : S.graph.GeomEdge} {f : PuncturedFace S f₀} (he : e ∈ faceGeomEdges S f.1)
    (heven : ¬ Odd (badCount S σ f₀ O f)) :
    Odd (badCount S σ f₀ (toggleEdge S O e) f) := by
  classical
  obtain ⟨i₀, hi₀⟩ := mem_faceGeomEdges_iff.mp he
  have hinj := (hasDistinctFaceEdges_iff_forall_injective.mp hdist) f.1
  let s := Finset.univ.filter fun i : Fin (S.sides f.1) ↦ S.orientedSide σ ⟨f.1, i⟩ ∉ O
  let s' := Finset.univ.filter fun i : Fin (S.sides f.1) ↦
    S.orientedSide σ ⟨f.1, i⟩ ∉ toggleEdge S O e
  have hcard : ∀ O', badCount S σ f₀ O' f =
      (Finset.univ.filter fun i : Fin (S.sides f.1) ↦ S.orientedSide σ ⟨f.1, i⟩ ∉ O').card :=
    fun O' ↦ by rw [badCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hiff : ∀ i : Fin (S.sides f.1),
      i ∈ s' ↔ (if i = i₀ then i ∉ s else i ∈ s) := fun i ↦ by
    simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and, mem_toggleEdge_iff]
    by_cases hi : i = i₀
    · subst hi; simp [toGeomEdge_orientedSide, hi₀]
    · have hne : S.graph.toGeomEdge (S.orientedSide σ ⟨f.1, i⟩) ≠ e := by
        rw [toGeomEdge_orientedSide, ← hi₀]; exact fun h ↦ hi (hinj h)
      simp [hi, hne]
  have hcard_s : badCount S σ f₀ O f = s.card := hcard O
  have hcard_s' : badCount S σ f₀ (toggleEdge S O e) f = s'.card := hcard (toggleEdge S O e)
  rw [hcard_s']
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp heven
  rw [hcard_s] at hm
  by_cases hi₀_mem : i₀ ∈ s
  · have hs'_eq : s' = s.erase i₀ := by
      ext i; rw [Finset.mem_erase, hiff i]; by_cases hi : i = i₀ <;> simp [hi, hi₀_mem]
    have hsucc := Finset.card_erase_add_one hi₀_mem
    rw [hs'_eq]; exact Nat.odd_iff.mpr (by omega)
  · have hs'_eq : s' = insert i₀ s := by
      ext i; rw [Finset.mem_insert, hiff i]; by_cases hi : i = i₀ <;> simp [hi, hi₀_mem]
    rw [hs'_eq, Finset.card_insert_of_notMem hi₀_mem]; exact Nat.odd_iff.mpr (by omega)

/-- Theorem `\label{exis}` (`pfaff.tex:578-585`): every punctured closed orientable polygonally
cellulated surface with distinct face edges admits a Pfaffian orientation. -/
theorem exists_pfaffianOrientation {S : SurfaceModel.{u, v, w}} {σ : S.Face → Bool}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ)
    (f₀ : S.Face) :
    ∃ O : Set S.graph.E, IsPfaffianOrientation S σ f₀ O := by
  classical
  obtain ⟨O₀, hO₀⟩ := exists_isOrientation S.graph
  obtain ⟨R, M, hacyc⟩ := exists_acyclic_perfectMatching hS hdist hσ hO₀ f₀
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  let D := modifiedDigraph S f₀ R M
  have hind : ∀ (n : ℕ) (S_rem : Finset (PuncturedFace S f₀)) (O_cur : Set S.graph.E),
      S_rem.card = n → S.graph.IsOrientation O_cur →
      (∀ f ∉ S_rem, Odd (badCount S σ f₀ O_cur f)) →
      (∀ f ∉ S_rem, ∀ e ∈ S_rem.image (matchEdge M), e.1 ∉ faceGeomEdges S f.1) →
      ∃ O : Set S.graph.E, IsPfaffianOrientation S σ f₀ O := by
    intro n; induction n with
    | zero =>
      intro S_rem O_cur hcard hO_cur hodd _
      have hempty : S_rem = ∅ := Finset.card_eq_zero.mp hcard
      exact ⟨O_cur, isPfaffianOrientation_iff.mpr ⟨hO_cur, fun f ↦ hodd f (by simp [hempty])⟩⟩
    | succ n ih =>
      intro S_rem O_cur hcard hO_cur hodd hdisj
      have hSne : S_rem.Nonempty := Finset.card_pos.mp (by omega)
      let V_rem : Set (↥R ⊕ PuncturedFace S f₀) :=
        {v | match v with | Sum.inl e => matchFace M e ∈ S_rem | Sum.inr f => f ∈ S_rem}
      have _ : Nonempty V_rem := let ⟨f, hf⟩ := hSne; ⟨⟨Sum.inr f, hf⟩⟩
      obtain ⟨v₁, hv₁⟩ := dag_exists_outDegree_zero (D := D.induce V_rem) (hacyc.induce V_rem)
      have hv₁_sink : ∀ w : V_rem, ¬ D.Adj v₁.1 w.1 := fun w hw ↦
        Digraph.outDegree_eq_zero_iff.mp hv₁ w (Digraph.induce_adj.mpr hw)
      have hv₁_inr : ∃ f₁ ∈ S_rem, v₁.1 = Sum.inr f₁ := by
        cases hv : v₁.1 with
        | inr f₁ => exact ⟨f₁, by simpa [V_rem, hv] using v₁.2, rfl⟩
        | inl e₁ =>
          exact absurd (hv ▸ (modifiedDigraph_adj_inl_inr M e₁ _).mpr (mem_of_matchFace M e₁))
            (hv₁_sink ⟨Sum.inr (matchFace M e₁), by simpa [V_rem, hv] using v₁.2⟩)
      obtain ⟨f₁, hf₁, hv₁_eq⟩ := hv₁_inr
      let e₁ := matchEdge M f₁
      let O_next := if Odd (badCount S σ f₀ O_cur f₁) then O_cur else toggleEdge S O_cur e₁.1
      have hO_next : S.graph.IsOrientation O_next := by
        dsimp only [O_next]; split_ifs; exacts [hO_cur, isOrientation_toggleEdge hO_cur e₁.1]
      have hodd_next : ∀ f ∉ S_rem.erase f₁, Odd (badCount S σ f₀ O_next f) := fun f hf ↦ by
        by_cases hff₁ : f = f₁
        · subst hff₁; dsimp only [O_next]; split_ifs with hbad
          · exact hbad
          · exact odd_badCount_toggleEdge_of_mem hdist σ f₀ O_cur
              (matchEdge_mem_faceGeomEdges M f) hbad
        · have hf_old : f ∉ S_rem := fun h ↦ hf (Finset.mem_erase.mpr ⟨hff₁, h⟩)
          have hsame : badCount S σ f₀ O_next f = badCount S σ f₀ O_cur f := by
            dsimp only [O_next]; split_ifs
            · rfl
            · exact badCount_toggleEdge_of_notMem σ f₀ O_cur
                (hdisj f hf_old e₁ (Finset.mem_image_of_mem _ hf₁))
          rw [hsame]; exact hodd f hf_old
      have hdisj_next : ∀ f ∉ S_rem.erase f₁,
          ∀ e ∈ (S_rem.erase f₁).image (matchEdge M), e.1 ∉ faceGeomEdges S f.1 := by
        intro f hf e he
        obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hf'ne, hf'in⟩ := Finset.mem_erase.mp hf'
        by_cases hff₁ : f = f₁
        · subst hff₁; intro hgeom
          apply hv₁_sink ⟨Sum.inl (matchEdge M f'), by simpa [V_rem] using hf'in⟩
          rw [hv₁_eq]
          exact (modifiedDigraph_adj_inr_inl M f (matchEdge M f')).mpr ⟨hgeom, fun hmem ↦
            hf'ne ((matchEquiv M).symm.injective (mem_iff_matchEdge_eq.mp hmem)).symm⟩
        · exact hdisj f (fun h ↦ hf (Finset.mem_erase.mpr ⟨hff₁, h⟩))
            (matchEdge M f') (Finset.mem_image_of_mem _ hf'in)
      exact ih (S_rem.erase f₁) O_next (by have := Finset.card_erase_add_one hf₁; omega)
        hO_next hodd_next hdisj_next
  exact hind (Finset.univ : Finset (PuncturedFace S f₀)).card Finset.univ O₀ rfl hO₀
    (fun f hf ↦ absurd (Finset.mem_univ f) hf) (fun f hf ↦ absurd (Finset.mem_univ f) hf)

end ExistenceOfAcyclicAndPfaffian

end Papers.arxiv_2605_23548
