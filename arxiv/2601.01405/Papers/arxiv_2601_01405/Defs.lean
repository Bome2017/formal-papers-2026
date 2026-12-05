module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay-Anne Bulauan, John Rick Manzanares,
   "Efficient Cover Construction for Ball Mapper via Accelerated Range Queries",
   arXiv:2601.01405v1, https://arxiv.org/abs/2601.01405v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Ball Mapper: Core Definitions and Nerve Structure

This module formalizes the core mathematical definitions from Section 2 (Sections 2.1 and 2.3)
of *Efficient Cover Construction for Ball Mapper via Accelerated Range Queries*
(`arXiv:2601.01405v1`):

* `IsEpsilonNet` (Section 2.1, Definition 2.1): an `ε`-net of a metric space `(X, d)` with
  `ε > 0`, covering every point within open balls of radius `ε` and separating distinct landmarks
  by at least `ε`.
* `coverNerve` and `epsilonNetNerve` (Section 2.1, Definition 2.2): the nerve of a nonempty
  cover and specifically of the open `ε`-ball cover centered at the landmarks, represented via
  Mathlib's `AbstractSimplicialComplex`.
* `ballMapperGraph` (Section 2.1, Definition 2.2): the Ball Mapper graph on the landmark set as
  a Mathlib `SimpleGraph`, together with its exact identification with the 1-skeleton
  `(epsilonNetNerve hε N).skeleton 1` (via TauCeti's `AbstractSimplicialComplex.skeleton` and
  Mathlib's `Geometry.AbstractSimplicialComplex.ofSimpleGraph`).
* `landmarkBall`, `meanColoring`, `minColoring`, `maxColoring`, `rangeColoring`,
  `varianceColoring`, and `IsRangeBoundedColoring` (Section 2.3): Ball Mapper coloring
  constructions and the min-max range condition.
* `lipschitzWith_iff_abs_sub_le` (Section 2.3, Definition 2.3): equivalence between
  Mathlib's `LipschitzWith k f` and the real-valued `k`-Lipschitz inequality.
-/

public section

namespace Papers.arxiv_2601_01405

section EpsilonNet

variable {X : Type*} [MetricSpace X]

/-- Definition 2.1 (Section 2.1): an `ε`-net of a metric space `X` is a subset `N ⊆ X`
for `ε > 0` such that every point of `X` lies within distance `< ε` of some landmark in `N`,
and distinct landmarks in `N` are at distance at least `ε`. -/
structure IsEpsilonNet (ε : ℝ) (N : Set X) : Prop where
  /-- The scale parameter `ε` is strictly positive. -/
  eps_pos : 0 < ε
  /-- Every point of `X` is covered by the open `ε`-ball around some landmark in `N`. -/
  covering : ∀ x : X, ∃ n ∈ N, dist x n < ε
  /-- Distinct landmarks in `N` are separated by distance at least `ε`. -/
  separated : N.Pairwise fun n₁ n₂ ↦ ε ≤ dist n₁ n₂

/-- The open `ε`-balls centered at the landmarks of an `ε`-net cover the entire space `X`
(Section 2.1, Definition 2.1). -/
theorem IsEpsilonNet.iUnion_ball_eq_univ {ε : ℝ} {N : Set X} (hN : IsEpsilonNet ε N) :
    (⋃ c ∈ N, Metric.ball c ε) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Metric.mem_ball, Set.mem_univ, iff_true]
  obtain ⟨n, hn, hdist⟩ := hN.covering x
  exact ⟨n, hn, hdist⟩

/-- An `ε`-net of a nonempty metric space is nonempty. -/
theorem IsEpsilonNet.nonempty {ε : ℝ} {N : Set X} (hN : IsEpsilonNet ε N) [Nonempty X] :
    N.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨n, hn, _⟩ := hN.covering x
  exact ⟨n, hn⟩

/-- Distinct landmarks in an `ε`-net have distance at least `ε`. -/
theorem IsEpsilonNet.dist_ge_of_ne {ε : ℝ} {N : Set X} (hN : IsEpsilonNet ε N)
    {n₁ n₂ : X} (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (hne : n₁ ≠ n₂) :
    ε ≤ dist n₁ n₂ :=
  hN.separated hn₁ hn₂ hne

end EpsilonNet

section NerveAndGraph

/-- The nerve of a family `U : ι → Set X` of nonempty sets, represented as an
`AbstractSimplicialComplex ι`: a nonempty finite set `σ` of indices is a face iff the
common intersection `⋂ i ∈ σ, U i` is nonempty. -/
def coverNerve {X ι : Type*} (U : ι → Set X) (hU : ∀ i : ι, (U i).Nonempty) :
    AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, ?_⟩
    intro τ hτσ hτne
    refine ⟨hτne, ?_⟩
    obtain ⟨x, hx⟩ := hσ.2
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact hx i (hτσ hi)
  singleton_mem := by
    intro i
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    simpa using hU i

/-- Membership characterization for `coverNerve`. -/
theorem mem_coverNerve_iff {X ι : Type*} {U : ι → Set X} {hU : ∀ i : ι, (U i).Nonempty}
    {σ : Finset ι} :
    σ ∈ coverNerve U hU ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty :=
  Iff.rfl

/-- Definition 2.2 (Section 2.1): the nerve of the open `ε`-ball cover induced by a
landmark set `N ⊆ X` for `ε > 0`. Vertices are elements of `N`, and a nonempty finite subset
`σ` of landmarks spans a simplex iff the corresponding open `ε`-balls have nonempty common
intersection in `X`. -/
def epsilonNetNerve {X : Type*} [MetricSpace X] {ε : ℝ} (hε : 0 < ε) (N : Set X) :
    AbstractSimplicialComplex N :=
  coverNerve (fun c : N ↦ Metric.ball (c : X) ε) (fun c ↦ ⟨c.1, Metric.mem_ball_self hε⟩)

/-- Membership characterization for `epsilonNetNerve`. -/
theorem mem_epsilonNetNerve_iff {X : Type*} [MetricSpace X] {ε : ℝ} (hε : 0 < ε) {N : Set X}
    {σ : Finset N} :
    σ ∈ epsilonNetNerve hε N ↔
      σ.Nonempty ∧ (⋂ c ∈ σ, Metric.ball (c : X) ε).Nonempty :=
  Iff.rfl

/-- The combinatorial dimension of a nonempty simplex `σ` is `|σ| - 1` (Section 2.1). -/
def simplexDim {ι : Type*} (σ : Finset ι) : ℕ :=
  σ.card - 1

/-- A nonempty simplex belongs to the `k`-skeleton iff it belongs to the complex and has
dimension at most `k` (Section 2.1, Definition 2.2). -/
theorem mem_skeleton_iff_simplexDim {ι : Type*} {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ K.skeleton k ↔ σ ∈ K ∧ simplexDim σ ≤ k := by
  rw [AbstractSimplicialComplex.mem_skeleton, simplexDim]
  have hpos : 1 ≤ σ.card := Finset.one_le_card.mpr hσ
  constructor
  · rintro ⟨hK, hcard⟩
    exact ⟨hK, by omega⟩
  · rintro ⟨hK, hdim⟩
    exact ⟨hK, by omega⟩

/-- The Ball Mapper graph (Section 2.1, Definition 2.2): the simple graph on the landmark
set `N` in which two distinct landmarks `u, v` are adjacent iff their open `ε`-balls
intersect in `X`. -/
def ballMapperGraph {X : Type*} [MetricSpace X] (ε : ℝ) (N : Set X) : SimpleGraph N where
  Adj u v := u ≠ v ∧ (Metric.ball (u : X) ε ∩ Metric.ball (v : X) ε).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `ballMapperGraph`. -/
theorem ballMapperGraph_adj_iff {X : Type*} [MetricSpace X] {ε : ℝ} {N : Set X} {u v : N} :
    (ballMapperGraph ε N).Adj u v ↔
      u ≠ v ∧ (Metric.ball (u : X) ε ∩ Metric.ball (v : X) ε).Nonempty :=
  Iff.rfl

/-- Adjacent landmarks in `ballMapperGraph ε N` have distance strictly less than `2 * ε`. -/
theorem ballMapperGraph_adj_dist_lt {X : Type*} [MetricSpace X] {ε : ℝ} {N : Set X} {u v : N}
    (hadj : (ballMapperGraph ε N).Adj u v) :
    dist (u : X) (v : X) < 2 * ε := by
  obtain ⟨_, x, hxu, hxv⟩ := hadj
  rw [Metric.mem_ball] at hxu hxv
  calc
    dist (u : X) (v : X) ≤ dist (u : X) x + dist x (v : X) := dist_triangle _ _ _
    _ = dist x (u : X) + dist x (v : X) := by rw [dist_comm]
    _ < ε + ε := add_lt_add hxu hxv
    _ = 2 * ε := by ring

/-- Distinct landmarks `u, v` are adjacent in `ballMapperGraph ε N` iff `{u, v}` is a
1-simplex of the nerve's 1-skeleton. -/
theorem pair_mem_skeleton_one_iff_adj {X : Type*} [MetricSpace X] [DecidableEq X]
    {ε : ℝ} (hε : 0 < ε) {N : Set X} {u v : N} (huv : u ≠ v) :
    ({u, v} : Finset N) ∈ (epsilonNetNerve hε N).skeleton 1 ↔
      (ballMapperGraph ε N).Adj u v := by
  rw [AbstractSimplicialComplex.mem_skeleton, mem_epsilonNetNerve_iff, ballMapperGraph_adj_iff]
  constructor
  · rintro ⟨⟨_, x, hx⟩, _⟩
    refine ⟨huv, x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hx
    exact ⟨hx u (Or.inl rfl), hx v (Or.inr rfl)⟩
  · rintro ⟨_, x, hxu, hxv⟩
    refine ⟨⟨Finset.insert_nonempty u {v}, x, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton]
      rintro c (rfl | rfl)
      · exact hxu
      · exact hxv
    · exact (Finset.card_pair huv).le

/-- Exact equivalence (Section 2.1, Definition 2.2): the abstract simplicial complex
associated to `ballMapperGraph ε N` is identically equal to the 1-skeleton of
`epsilonNetNerve hε N`. -/
theorem ofSimpleGraph_ballMapperGraph_eq_skeleton {X : Type*} [MetricSpace X] [DecidableEq X]
    {ε : ℝ} (hε : 0 < ε) (N : Set X) :
    Geometry.AbstractSimplicialComplex.ofSimpleGraph (ballMapperGraph ε N) =
      (epsilonNetNerve hε N).skeleton 1 := by
  apply SetLike.ext
  intro σ
  change σ ∈ ({s : Finset N | ∃ v, s = {v}} ∪
      Sym2.toFinset '' (ballMapperGraph ε N).edgeSet) ↔
    σ ∈ (epsilonNetNerve hε N).skeleton 1
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image,
    AbstractSimplicialComplex.mem_skeleton, mem_epsilonNetNerve_iff]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · refine ⟨⟨Finset.singleton_nonempty v, v.1, ?_⟩, by simp⟩
      simp [Metric.mem_ball_self hε]
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : (ballMapperGraph ε N).Adj u v := he
        have huv : u ≠ v := hadj.ne
        have hmem : ({u, v} : Finset N) ∈ (epsilonNetNerve hε N).skeleton 1 :=
          (pair_mem_skeleton_one_iff_adj hε huv).mpr hadj
        rw [AbstractSimplicialComplex.mem_skeleton, mem_epsilonNetNerve_iff] at hmem
        simpa [Sym2.toFinset_mk_eq] using hmem
  · rintro ⟨⟨hne, x, hx⟩, hcard⟩
    have hpos : 1 ≤ σ.card := Finset.one_le_card.mpr hne
    have hcases : σ.card = 1 ∨ σ.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inl ⟨v, rfl⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      right
      refine ⟨s(u, v), ?_, ?_⟩
      · change (ballMapperGraph ε N).Adj u v
        rw [ballMapperGraph_adj_iff]
        simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hx
        exact ⟨huv, x, hx u (Or.inl rfl), hx v (Or.inr rfl)⟩
      · simp [Sym2.toFinset_mk_eq]

end NerveAndGraph

section ColoringAndLipschitz

variable {X : Type*} [MetricSpace X]

/-- Definition 2.3 (Section 2.3): Mathlib's `LipschitzWith k f` for a real-valued
function `f : X → ℝ` is equivalent to `|f x - f y| ≤ k * dist x y` for all `x, y ∈ X`. -/
theorem lipschitzWith_iff_abs_sub_le {k : NNReal} {f : X → ℝ} :
    LipschitzWith k f ↔ ∀ x y : X, |f x - f y| ≤ (k : ℝ) * dist x y := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq]

variable [Fintype X]

/-- The finite dataset subset `X_i = X ∩ B(l_i, ε)` covered by the open `ε`-ball around a
landmark `l` (Section 2.3). -/
noncomputable def landmarkBall (ε : ℝ) (l : X) : Finset X :=
  by
    classical
    exact Finset.univ.filter fun x ↦ dist x l < ε

/-- Membership in `landmarkBall ε l` is equivalent to `dist x l < ε`. -/
@[simp]
theorem mem_landmarkBall {ε : ℝ} {l x : X} : x ∈ landmarkBall ε l ↔ dist x l < ε := by
  classical
  simp [landmarkBall]

/-- Every landmark lies in its own `landmarkBall` when `0 < ε`. -/
theorem self_mem_landmarkBall {ε : ℝ} (hε : 0 < ε) (l : X) : l ∈ landmarkBall ε l := by
  simpa [mem_landmarkBall] using hε

/-- For `0 < ε`, every `landmarkBall ε l` is nonempty. -/
theorem landmarkBall_nonempty {ε : ℝ} (hε : 0 < ε) (l : X) : (landmarkBall ε l).Nonempty :=
  ⟨l, self_mem_landmarkBall hε l⟩

/-- Any two points in `landmarkBall ε l` are at distance strictly less than `2 * ε`. -/
theorem dist_lt_two_mul_of_mem_landmarkBall {ε : ℝ} {l x y : X}
    (hx : x ∈ landmarkBall ε l) (hy : y ∈ landmarkBall ε l) :
    dist x y < 2 * ε := by
  rw [mem_landmarkBall] at hx hy
  calc
    dist x y ≤ dist x l + dist l y := dist_triangle x l y
    _ = dist x l + dist y l := by rw [dist_comm l y]
    _ < ε + ε := add_lt_add hx hy
    _ = 2 * ε := by ring

/-- The average (mean) coloring of a Ball Mapper graph (Section 2.3):
`c(l_i) = (1 / |X_i|) * ∑_{x ∈ X_i} f(x)`. -/
noncomputable def meanColoring (ε : ℝ) (f : X → ℝ) (N : Set X) (l : N) : ℝ :=
  (∑ x ∈ landmarkBall ε (l : X), f x) / ((landmarkBall ε (l : X)).card : ℝ)

/-- Equation for `meanColoring` at a landmark `l`. -/
theorem meanColoring_eq (ε : ℝ) (f : X → ℝ) (N : Set X) (l : N) :
    meanColoring ε f N l =
      (∑ x ∈ landmarkBall ε (l : X), f x) / ((landmarkBall ε (l : X)).card : ℝ) := by
  rfl

/-- The minimum coloring `c(l_i) = min_{x ∈ X_i} f(x)` (Section 2.3). -/
noncomputable def minColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) : ℝ :=
  (landmarkBall ε (l : X)).inf' (landmarkBall_nonempty hε l.1) f

/-- Equation for `minColoring` at a landmark `l`. -/
theorem minColoring_eq {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) :
    minColoring hε f N l = (landmarkBall ε (l : X)).inf' (landmarkBall_nonempty hε l.1) f := by
  rfl

/-- The maximum coloring `c(l_i) = max_{x ∈ X_i} f(x)` (Section 2.3). -/
noncomputable def maxColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) : ℝ :=
  (landmarkBall ε (l : X)).sup' (landmarkBall_nonempty hε l.1) f

/-- Equation for `maxColoring` at a landmark `l`. -/
theorem maxColoring_eq {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) :
    maxColoring hε f N l = (landmarkBall ε (l : X)).sup' (landmarkBall_nonempty hε l.1) f := by
  rfl

/-- The range coloring `c(l_i) = max_{x ∈ X_i} f(x) - min_{x ∈ X_i} f(x)` (Section 2.3). -/
noncomputable def rangeColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) : ℝ :=
  maxColoring hε f N l - minColoring hε f N l

/-- Equation for `rangeColoring` at a landmark `l`. -/
theorem rangeColoring_eq {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (l : N) :
    rangeColoring hε f N l = maxColoring hε f N l - minColoring hε f N l := by
  rfl

/-- The empirical variance coloring
`c(l_i) = (1 / |X_i|) * ∑_{x ∈ X_i} (f(x) - mean(l_i))^2` (Section 2.3). -/
noncomputable def varianceColoring (ε : ℝ) (f : X → ℝ) (N : Set X) (l : N) : ℝ :=
  (∑ x ∈ landmarkBall ε (l : X), (f x - meanColoring ε f N l) ^ 2) /
    ((landmarkBall ε (l : X)).card : ℝ)

/-- Equation for `varianceColoring` at a landmark `l`. -/
theorem varianceColoring_eq (ε : ℝ) (f : X → ℝ) (N : Set X) (l : N) :
    varianceColoring ε f N l =
      (∑ x ∈ landmarkBall ε (l : X), (f x - meanColoring ε f N l) ^ 2) /
        ((landmarkBall ε (l : X)).card : ℝ) := by
  rfl

/-- The range-bounded coloring hypothesis of Propositions 2.4 and 2.5 (Section 2.3):
for every landmark `l ∈ N`, `min_{x ∈ X_l} f(x) ≤ c(l) ≤ max_{x ∈ X_l} f(x)`. -/
def IsRangeBoundedColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) (c : N → ℝ) : Prop :=
  ∀ l : N,
    (landmarkBall ε (l : X)).inf' (landmarkBall_nonempty hε l.1) f ≤ c l ∧
      c l ≤ (landmarkBall ε (l : X)).sup' (landmarkBall_nonempty hε l.1) f

/-- Characterization of `IsRangeBoundedColoring` by the `inf'`/`sup'` inequalities on each
landmark ball. -/
theorem isRangeBoundedColoring_iff {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} {N : Set X} {c : N → ℝ} :
    IsRangeBoundedColoring hε f N c ↔
      ∀ l : N,
        (landmarkBall ε (l : X)).inf' (landmarkBall_nonempty hε l.1) f ≤ c l ∧
          c l ≤ (landmarkBall ε (l : X)).sup' (landmarkBall_nonempty hε l.1) f :=
  Iff.rfl

/-- Equivalence characterizing `IsRangeBoundedColoring` by witness points in each ball. -/
theorem isRangeBoundedColoring_iff_exists {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} {N : Set X}
    {c : N → ℝ} :
    IsRangeBoundedColoring hε f N c ↔
      ∀ l : N, (∃ x ∈ landmarkBall ε (l : X), f x ≤ c l) ∧
        (∃ y ∈ landmarkBall ε (l : X), c l ≤ f y) := by
  constructor
  · intro hc l
    obtain ⟨hmin, hmax⟩ := hc l
    obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_inf' (landmarkBall_nonempty hε l.1) f
    obtain ⟨y, hy, hfy⟩ := Finset.exists_mem_eq_sup' (landmarkBall_nonempty hε l.1) f
    exact ⟨⟨x, hx, hfx ▸ hmin⟩, ⟨y, hy, hfy ▸ hmax⟩⟩
  · intro hc l
    obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hc l
    exact ⟨(Finset.inf'_le f hx).trans hfx, hfy.trans (Finset.le_sup' f hy)⟩

end ColoringAndLipschitz

end Papers.arxiv_2601_01405

end
