module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 12", arXiv:2606.21571 (v1), https://arxiv.org/abs/2606.21571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Topology.Coarse.AssouadNagataProduct
public import PaperLib.Topology.FixedPoint.SimulationFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Digital Images, Digital Continuity, and Digital Metric Spaces

Formalization of Section 2 ("Preliminaries") of Laurence Boxer, *Remarks on Fixed Point Assertions
in Digital Topology, 12*, arXiv:2606.21571v1 (`main-06-19-26.tex`,
lines 107–475), reusing canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.AdjOrEq`,
`Combinatorics.Grid.cuAdjGraph`, `SimpleGraph.IsDigitalContinuous`,
`SimpleGraph.Connected.metricSpace`, `Metric.IsUniformlyDiscreteSpace`, `Function.IsCoincidencePt`).

## Main declarations

- **Adjacency, paths, components, and digital continuity**:
  - `Papers.«arxiv-2606.21571».cuAdj_one_adj_iff_sum_abs`,
    `Papers.«arxiv-2606.21571».cuAdj_n_adj_iff`,
    `Papers.«arxiv-2606.21571».cuAdjGraph_adjOrEq_iff`.
  - `Papers.«arxiv-2606.21571».IsDigitalPath`,
    `Papers.«arxiv-2606.21571».exists_isDigitalPath_iff_exists_walk`,
    `Papers.«arxiv-2606.21571».preconnected_induce_iff_exists_isDigitalPath`,
    `Papers.«arxiv-2606.21571».digitalComponent`,
    `Papers.«arxiv-2606.21571».preconnected_induce_digitalComponent`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_induce_iff_preconnected_subset`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_induce_iff_adjOrEq`,
    `Papers.«arxiv-2606.21571».isDigitalContinuous_restrict_iff_adjOrEq`,
    `Papers.«arxiv-2606.21571».eq_of_preconnected_of_adj_eq`.
- **Digital metric spaces, uniform discreteness, and completeness**:
  - `Papers.«arxiv-2606.21571».toLp`, `Papers.«arxiv-2606.21571».toEuclidean`,
    `Papers.«arxiv-2606.21571».lpMetricSpace`, `Papers.«arxiv-2606.21571».manhattanMetricSpace`,
    `Papers.«arxiv-2606.21571».euclideanMetricSpace`, `Papers.«arxiv-2606.21571».lpDist`,
    `Papers.«arxiv-2606.21571».lpTriangleCounterexampleSet`,
    `Papers.«arxiv-2606.21571».not_lpDist_triangle_of_lt_one`.
  - `Papers.«arxiv-2606.21571».isUniformlyDiscreteSpace_iff_lt_imp_eq`,
    `Papers.«arxiv-2606.21571».isUniformlyDiscreteSpace_of_finite`,
    `Papers.«arxiv-2606.21571».isUniformlyDiscreteSpace_lpMetricSpace`,
    `Papers.«arxiv-2606.21571».isUniformlyDiscreteSpace_euclideanMetricSpace`,
    `Papers.«arxiv-2606.21571».isUniformlyDiscreteSpace_shortestPathMetricSpace`,
    `Papers.«arxiv-2606.21571».IsEventuallyConstant`,
    `Papers.«arxiv-2606.21571».isEventuallyConstant_of_cauchySeq`,
    `Papers.«arxiv-2606.21571».completeSpace_of_isUniformlyDiscreteSpace`.
- **Fixed point property, digital contractions, and sharpness witnesses**:
  - `Papers.«arxiv-2606.21571».HasFixedPointProperty`,
    `Papers.«arxiv-2606.21571».hasFixedPointProperty_iff_encard_eq_one`,
    `Papers.«arxiv-2606.21571».hasFixedPointProperty_iff_ncard_eq_one`.
  - `Papers.«arxiv-2606.21571».IsStrictDigitalContraction`,
    `Papers.«arxiv-2606.21571».not_exists_isStrictDigitalContraction_of_nonempty`,
    `Papers.«arxiv-2606.21571».IsDigitalContraction`,
    `Papers.«arxiv-2606.21571».IsDigitalContraction.existsUnique_fixedPt`,
    `Papers.«arxiv-2606.21571».existsUnique_fixedPt_of_isUniformlyDiscreteSpace`,
    `Papers.«arxiv-2606.21571».existsUnique_fixedPt_euclidean_of_isDigitalContraction`.
  - `Papers.«arxiv-2606.21571».negPowersOfTwoSet`, `Papers.«arxiv-2606.21571».halvingMap`,
    `Papers.«arxiv-2606.21571».not_exists_isFixedPt_halvingMap`,
    `Papers.«arxiv-2606.21571».posIntLineSet`, `Papers.«arxiv-2606.21571».dyadicExpMetricSpace`,
    `Papers.«arxiv-2606.21571».posIntLineShift`,
    `Papers.«arxiv-2606.21571».not_isUniformlyDiscreteSpace_dyadicExp`,
    `Papers.«arxiv-2606.21571».EgeKaracaAssertion`,
    `Papers.«arxiv-2606.21571».not_egeKaracaAssertion`.

## Source correspondence

- Subsection 2.1 (lines 119–238, `\label{cu-adj-Def}`, `\label{path}`):
  `cuAdj_one_adj_iff_sum_abs`, `cuAdj_n_adj_iff`, `cuAdjGraph_adjOrEq_iff`, `IsDigitalPath`,
  `exists_isDigitalPath_iff_exists_walk`, `preconnected_induce_iff_exists_isDigitalPath`,
  `digitalComponent`, `preconnected_induce_digitalComponent`,
  `isDigitalContinuous_induce_iff_preconnected_subset`, `isDigitalContinuous_induce_iff_adjOrEq`,
  `isDigitalContinuous_restrict_iff_adjOrEq`, `eq_of_preconnected_of_adj_eq`.
- Subsection 2.2 (lines 240–315, `\label{DigMetSp}`, `\label{unifDiscrete}`,
  `\label{eventuallyConst}`): `toLp`, `toEuclidean`, `lpMetricSpace`, `manhattanMetricSpace`,
  `euclideanMetricSpace`, `lpDist`, `lpTriangleCounterexampleSet`, `not_lpDist_triangle_of_lt_one`,
  `isUniformlyDiscreteSpace_iff_lt_imp_eq`, `isUniformlyDiscreteSpace_of_finite`,
  `isUniformlyDiscreteSpace_lpMetricSpace`, `IsEventuallyConstant`,
  `isEventuallyConstant_of_cauchySeq`, `completeSpace_of_isUniformlyDiscreteSpace`.
- Subsection 2.3 (lines 418–447, `\label{BEKLLthm}`): `HasFixedPointProperty`,
  `hasFixedPointProperty_iff_encard_eq_one`, `hasFixedPointProperty_iff_ncard_eq_one`.
- Subsection 2.4 (lines 449–475, `\label{EgeKaracaAssertion}`): `IsStrictDigitalContraction`,
  `not_exists_isStrictDigitalContraction_of_nonempty`, `IsDigitalContraction`,
  `existsUnique_fixedPt_of_isUniformlyDiscreteSpace`,
  `existsUnique_fixedPt_euclidean_of_isDigitalContraction`, `negPowersOfTwoSet`, `halvingMap`,
  `not_exists_isFixedPt_halvingMap`, `posIntLineSet`, `dyadicExpMetricSpace`, `posIntLineShift`,
  `not_isUniformlyDiscreteSpace_dyadicExp`, `EgeKaracaAssertion`, `not_egeKaracaAssertion`.
-/

public section

namespace Papers.arxiv_2606_21571

open Finset
open scoped ENNReal NNReal Topology

/-! ### 1. $c_u$-Adjacency Characterizations on $\mathbb{Z}^n$ -/

section CuAdj
variable {n u : ℕ} {x y : Fin n → ℤ}

private lemma int_abs_sub_ne_one_imp_eq_iff (a b : ℤ) :
    (|a - b| ≠ 1 → a = b) ↔ |a - b| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle hne ↦ ?_⟩
  · by_cases h1 : |a - b| = 1 <;> [omega; simp [h h1]]
  · have h0 : 0 ≤ |a - b| := abs_nonneg _
    exact sub_eq_zero.mp (abs_eq_zero.mp (by omega))

/-- Two points in `Fin n → ℤ` are $c_1$-adjacent iff their $\ell_1$ coordinate difference sum
equals `1`. -/
theorem cuAdj_one_adj_iff_sum_abs :
    (Combinatorics.Grid.cuAdjGraph n 1).Adj x y ↔ ∑ i : Fin n, |x i - y i| = 1 := by
  rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    ← Int.natCast_inj, Nat.cast_one, Combinatorics.Grid.natCast_intL1Dist]

/-- For `u = n`, $c_n$-adjacency on `Fin n → ℤ` holds iff `x ≠ y` and `|x j - y j| ≤ 1` for
all `j : Fin n`. -/
theorem cuAdj_n_adj_iff :
    (Combinatorics.Grid.cuAdjGraph n n).Adj x y ↔ x ≠ y ∧ ∀ j : Fin n, |x j - y j| ≤ 1 := by
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  simp only [int_abs_sub_ne_one_imp_eq_iff]
  exact ⟨fun ⟨hne, _, hle⟩ ↦ ⟨hne, hle⟩,
    fun ⟨hne, hle⟩ ↦ ⟨hne, (Finset.card_filter_le _ _).trans (by simp), hle⟩⟩

/-- Reflexive $c_u$-adjacency characterization in `Combinatorics.Grid.cuAdjGraph n u`. -/
theorem cuAdjGraph_adjOrEq_iff :
    (Combinatorics.Grid.cuAdjGraph n u).AdjOrEq x y ↔
      (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
        ∀ j : Fin n, |x j - y j| ≤ 1 := by
  rw [SimpleGraph.adjOrEq_iff, Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  simp only [int_abs_sub_ne_one_imp_eq_iff]
  refine ⟨?_, fun ⟨hcard, hle⟩ ↦ ?_⟩
  · rintro (⟨_, hcard, hle⟩ | rfl) <;> [exact ⟨hcard, hle⟩; exact ⟨by simp, by simp⟩]
  · exact (eq_or_ne x y).elim Or.inr fun hne ↦ Or.inl ⟨hne, hcard, hle⟩

end CuAdj

/-! ### 2. Strict Digital Paths, Connectedness, Components, and Digital Continuity -/

section PathsAndConnectedness
variable {α : Type*} {κ : SimpleGraph α} {X X' : Set α}

/-- A strict `κ`-path of length `n` in `X` from `x` to `y` (`\label{path}`): a sequence
`P : Fin (n + 1) → α` in `X` starting at `x`, ending at `y`, with strict `κ`-adjacent consecutive
vertices. -/
@[expose] def IsDigitalPath (κ : SimpleGraph α) (X : Set α) (x y : α) (n : ℕ)
    (P : Fin (n + 1) → α) : Prop :=
  (∀ i, P i ∈ X) ∧ P 0 = x ∧ (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧
    P (Fin.last n) = y

/-- Definitional unfolding of `IsDigitalPath`. -/
theorem isDigitalPath_def (κ : SimpleGraph α) (X : Set α) (x y : α) (n : ℕ)
    (P : Fin (n + 1) → α) : IsDigitalPath κ X x y n P = ((∀ i, P i ∈ X) ∧ P 0 = x ∧
      (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧ P (Fin.last n) = y) := rfl

@[simp, grind =] theorem isDigitalPath_iff {x y : α} {n : ℕ} {P : Fin (n + 1) → α} :
    IsDigitalPath κ X x y n P ↔ (∀ i, P i ∈ X) ∧ P 0 = x ∧
      (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧ P (Fin.last n) = y := Iff.rfl

theorem IsDigitalPath.start_mem {x y : α} {n : ℕ} {P : Fin (n + 1) → α}
    (hP : IsDigitalPath κ X x y n P) : x ∈ X := hP.2.1 ▸ hP.1 0

theorem IsDigitalPath.end_mem {x y : α} {n : ℕ} {P : Fin (n + 1) → α}
    (hP : IsDigitalPath κ X x y n P) : y ∈ X := hP.2.2.2 ▸ hP.1 (Fin.last n)

theorem IsDigitalPath.mono_set {x y : α} {n : ℕ} {P : Fin (n + 1) → α} (hsub : X ⊆ X')
    (hP : IsDigitalPath κ X x y n P) : IsDigitalPath κ X' x y n P :=
  ⟨fun i ↦ hsub (hP.1 i), hP.2.1, hP.2.2.1, hP.2.2.2⟩

private lemma walk_of_isDigitalPath :
    ∀ {n : ℕ} {x y : α} {P : Fin (n + 1) → α} (hx : x ∈ X) (hy : y ∈ X),
      IsDigitalPath κ X x y n P → ∃ w : (κ.induce X).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length = n
  | 0, x, y, _, hx, hy, ⟨_, h0, _, hlast⟩ =>
    ⟨SimpleGraph.Walk.nil.copy rfl (Subtype.ext (h0.symm.trans hlast)), by simp⟩
  | n + 1, x, y, P, hx, hy, ⟨hmem, h0, hadj, hlast⟩ => by
    have htail : IsDigitalPath κ X (P 1) y n (fun j : Fin (n + 1) ↦ P j.succ) :=
      ⟨fun j ↦ hmem j.succ, rfl, fun j ↦ by simpa only [Fin.succ_castSucc] using hadj j.succ,
        hlast⟩
    obtain ⟨w', hw'⟩ := walk_of_isDigitalPath (hmem 1) hy htail
    have hadj0 : (κ.induce X).Adj ⟨x, hx⟩ ⟨P 1, hmem 1⟩ := by
      change κ.Adj x (P 1); rw [← h0]; exact hadj 0
    exact ⟨SimpleGraph.Walk.cons hadj0 w', by simp [hw']⟩

/-- Existence of a strict `κ`-path of length `n` in `X` from `x` to `y` is equivalent to
existence of a walk of length `n` from `⟨x, hx⟩` to `⟨y, hy⟩` in `κ.induce X`. -/
theorem exists_isDigitalPath_iff_exists_walk {x y : α} (hx : x ∈ X) (hy : y ∈ X) {n : ℕ} :
    (∃ P, IsDigitalPath κ X x y n P) ↔
      ∃ w : (κ.induce X).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length = n := by
  refine ⟨fun ⟨P, hP⟩ ↦ walk_of_isDigitalPath hx hy hP, fun ⟨w, hw⟩ ↦ ?_⟩
  refine ⟨fun i : Fin (n + 1) ↦ (w.getVert i.1).1, fun i ↦ (w.getVert i.1).2,
    congrArg Subtype.val w.getVert_zero, fun i ↦ w.adj_getVert_succ (by rw [hw]; exact i.2), ?_⟩
  dsimp only; rw [Fin.val_last, ← hw]; exact congrArg Subtype.val w.getVert_length

/-- `(κ.induce X).Preconnected` is equivalent to the existence of strict `κ`-paths in `X`
between every pair of points in `X`. -/
theorem preconnected_induce_iff_exists_isDigitalPath :
    (κ.induce X).Preconnected ↔ ∀ x ∈ X, ∀ y ∈ X, ∃ n P, IsDigitalPath κ X x y n P := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨w⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨w.length, (exists_isDigitalPath_iff_exists_walk hx hy).mpr ⟨w, rfl⟩⟩
  · obtain ⟨n, P, hP⟩ := h u.1 u.2 v.1 v.2
    obtain ⟨w, _⟩ := (exists_isDigitalPath_iff_exists_walk u.2 v.2).mp ⟨P, hP⟩
    exact ⟨w⟩

/-- The `κ`-component of `x` in `X`: all vertices in `X` reachable from `x` by a `κ`-path in
`X`. -/
@[expose] def digitalComponent (κ : SimpleGraph α) (X : Set α) (x : α) : Set α :=
  {y ∈ X | ∃ n P, IsDigitalPath κ X x y n P}

/-- Definitional unfolding of `digitalComponent`. -/
theorem digitalComponent_def (κ : SimpleGraph α) (X : Set α) (x : α) :
    digitalComponent κ X x = {y ∈ X | ∃ n P, IsDigitalPath κ X x y n P} := rfl

@[simp, grind =] theorem mem_digitalComponent_iff {x y : α} :
    y ∈ digitalComponent κ X x ↔ y ∈ X ∧ ∃ n P, IsDigitalPath κ X x y n P := Iff.rfl

theorem digitalComponent_subset (κ : SimpleGraph α) (X : Set α) (x : α) :
    digitalComponent κ X x ⊆ X := fun _ hy ↦ hy.1

theorem mem_digitalComponent_self {x : α} (hx : x ∈ X) : x ∈ digitalComponent κ X x :=
  ⟨hx, 0, fun _ ↦ x, fun _ ↦ hx, rfl, fun i ↦ Fin.elim0 i, rfl⟩

private lemma mem_digitalComponent_iff_reachable {x y : α} (hx : x ∈ X) :
    y ∈ digitalComponent κ X x ↔ ∃ hy : y ∈ X, (κ.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  refine ⟨fun ⟨hy, n, P, hP⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, ⟨w⟩⟩ ↦ ⟨hy, w.length, ?_⟩⟩
  · obtain ⟨w, _⟩ := (exists_isDigitalPath_iff_exists_walk hx hy).mp ⟨P, hP⟩; exact ⟨w⟩
  · exact (exists_isDigitalPath_iff_exists_walk hx hy).mpr ⟨w, rfl⟩

/-- Every `κ`-component in `X` induces a preconnected subgraph. -/
theorem preconnected_induce_digitalComponent (κ : SimpleGraph α) (X : Set α) (x : α) :
    (κ.induce (digitalComponent κ X x)).Preconnected := by
  by_cases hx : x ∈ X
  · rw [preconnected_induce_iff_exists_isDigitalPath]
    intro a ha b hb
    obtain ⟨haX, ⟨wa⟩⟩ := (mem_digitalComponent_iff_reachable hx).mp ha
    obtain ⟨hbX, ⟨wb⟩⟩ := (mem_digitalComponent_iff_reachable hx).mp hb
    let w : (κ.induce X).Walk ⟨a, haX⟩ ⟨b, hbX⟩ := wa.reverse.append wb
    refine ⟨w.length, fun i : Fin (w.length + 1) ↦ (w.getVert i.1).1, fun i ↦ ?_,
      congrArg Subtype.val w.getVert_zero, fun i ↦ w.adj_getVert_succ i.2, ?_⟩
    · exact (mem_digitalComponent_iff_reachable hx).mpr
        ⟨(w.getVert i.1).2, SimpleGraph.Reachable.trans ⟨wa⟩ ⟨w.take i.1⟩⟩
    · dsimp only; rw [Fin.val_last]; exact congrArg Subtype.val w.getVert_length
  · have hemp : digitalComponent κ X x = ∅ := by
      ext y; simp only [mem_digitalComponent_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨_, _, hP⟩; exact hx hP.start_mem
    rw [hemp]; rintro ⟨_, h⟩; exact h.elim

/-- Every `κ`-connected subset `X' ⊆ X` containing `x` lies in `digitalComponent κ X x`. -/
theorem subset_digitalComponent_of_preconnected (hsub : X' ⊆ X)
    (hconn : (κ.induce X').Preconnected) {x : α} (hx : x ∈ X') :
    X' ⊆ digitalComponent κ X x := fun y hy ↦
  let ⟨n, P, hP⟩ := preconnected_induce_iff_exists_isDigitalPath.mp hconn x hx y hy
  ⟨hsub hy, n, P, hP.mono_set hsub⟩

/-- If `(κ.induce X).Preconnected` and `x ∈ X`, then `digitalComponent κ X x = X`. -/
theorem digitalComponent_eq_self (hconn : (κ.induce X).Preconnected) {x : α} (hx : x ∈ X) :
    digitalComponent κ X x = X :=
  Set.Subset.antisymm (digitalComponent_subset κ X x)
    (subset_digitalComponent_of_preconnected Set.Subset.rfl hconn hx)

end PathsAndConnectedness

section Continuity
variable {α β γ : Type*} {κ : SimpleGraph α} {lam : SimpleGraph β} {X : Set α} {Y : Set β}

private lemma mem_of_mem_val_image {V : Type*} {S : Set V} {A : Set S} {z : V}
    (hz : z ∈ Subtype.val '' A) : ∃ hx : z ∈ S, (⟨z, hx⟩ : S) ∈ A := by
  obtain ⟨⟨w, hwS⟩, hwA, rfl⟩ := hz
  exact ⟨hwS, hwA⟩

private def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) (A : Set S) :
    (G.induce S).induce A ≃g G.induce (Subtype.val '' A) where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1.1, u.1, u.2, rfl⟩
      invFun := fun v ↦ ⟨⟨v.1, (mem_of_mem_val_image v.2).1⟩, (mem_of_mem_val_image v.2).2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

/-- `SimpleGraph.IsDigitalContinuous (κ.induce X) (lam.induce Y) f` agrees with Rosenfeld's
connected-subset image condition on `S ⊆ X`. -/
theorem isDigitalContinuous_induce_iff_preconnected_subset {f : X → Y} :
    (κ.induce X).IsDigitalContinuous (lam.induce Y) f ↔
      ∀ S ⊆ X, (κ.induce S).Preconnected →
        (lam.induce (Subtype.val '' (f '' (Subtype.val ⁻¹' S)))).Preconnected := by
  refine ⟨fun hf S hS hconn ↦ ?_, fun hf A hA ↦ ?_⟩
  · have hA : ((κ.induce X).induce (Subtype.val ⁻¹' S)).Preconnected := by
      have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set X) = S :=
        Set.image_preimage_eq_iff.mpr (by simpa using hS)
      exact (induceInduceIso κ X (Subtype.val ⁻¹' S)).preconnected_iff.mpr (by rwa [himg])
    exact (induceInduceIso lam Y (f '' (Subtype.val ⁻¹' S))).preconnected_iff.mp (hf _ hA)
  · have hconn : (κ.induce (Subtype.val '' A)).Preconnected :=
      (induceInduceIso κ X A).preconnected_iff.mp hA
    have hpre : (Subtype.val ⁻¹' (Subtype.val '' A) : Set X) = A :=
      Subtype.val_injective.preimage_image A
    have hsub : Subtype.val '' A ⊆ X := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    have hstep := hf (Subtype.val '' A) hsub hconn
    rw [hpre] at hstep
    exact (induceInduceIso lam Y (f '' A)).preconnected_iff.mpr hstep

/-- Rosenfeld–Boxer adjacency characterization of `(κ.induce X).IsDigitalContinuous (lam.induce Y)`
(lines 186–193). -/
theorem isDigitalContinuous_induce_iff_adjOrEq {f : X → Y} :
    (κ.induce X).IsDigitalContinuous (lam.induce Y) f ↔
      ∀ ⦃x y : X⦄, κ.Adj x.1 y.1 → lam.AdjOrEq (f x).1 (f y).1 := by
  rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]
  refine ⟨fun h x y hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · rcases SimpleGraph.adjOrEq_iff.mp (h hadj) with hadj' | heq
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj')
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr (congrArg Subtype.val heq))
  · rcases SimpleGraph.adjOrEq_iff.mp (h hadj) with hadj' | heq
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj')
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr (Subtype.ext heq))

/-- Adjacency characterization for an ambient function `f : α → β` with `Set.MapsTo f X Y`. -/
theorem isDigitalContinuous_restrict_iff_adjOrEq {f : α → β} (hmaps : Set.MapsTo f X Y) :
    (κ.induce X).IsDigitalContinuous (lam.induce Y) (hmaps.restrict f X Y) ↔
      ∀ x ∈ X, ∀ y ∈ X, κ.Adj x y → lam.AdjOrEq (f x) (f y) := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  exact ⟨fun h x hx y hy hadj ↦ h (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hadj,
    fun h x y hadj ↦ h x.1 x.2 y.1 y.2 hadj⟩

/-- On a `κ`-preconnected digital image `X`, any `f : X → γ` agreeing on `κ`-adjacent pairs is
constant. -/
theorem eq_of_preconnected_of_adj_eq {f : X → γ} (hconn : (κ.induce X).Preconnected)
    (hstep : ∀ x y : X, κ.Adj x.1 y.1 → f x = f y) (x y : X) : f x = f y := by
  obtain ⟨w⟩ := hconn x y
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

end Continuity

/-! ### 3. Digital Metric Spaces, $\ell_p$ Metrics, and Erratum Witness -/

section DigitalMetrics

/-- Canonical embedding of `ι → ℤ` into `PiLp p (fun _ : ι ↦ ℝ)`. -/
@[expose] def toLp {ι : Type*} (p : ℝ≥0∞) (x : ι → ℤ) : PiLp p (fun _ : ι ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ (x i : ℝ))

/-- Definitional unfolding of `toLp`. -/
theorem toLp_def {ι : Type*} (p : ℝ≥0∞) (x : ι → ℤ) :
    toLp p x = WithLp.toLp p (fun i ↦ (x i : ℝ)) := rfl

@[simp, grind =] theorem toLp_apply {ι : Type*} (p : ℝ≥0∞) (x : ι → ℤ) (i : ι) :
    toLp p x i = (x i : ℝ) := rfl

/-- Injectivity of the lattice embedding `toLp p`. -/
theorem toLp_injective (ι : Type*) (p : ℝ≥0∞) : Function.Injective (toLp (ι := ι) p) :=
  fun _ _ h ↦ funext fun i ↦
    Int.cast_injective (congrArg (fun z : PiLp p (fun _ : ι ↦ ℝ) ↦ z i) h)

@[simp, grind =] theorem toLp_inj {ι : Type*} {p : ℝ≥0∞} {x y : ι → ℤ} :
    toLp p x = toLp p y ↔ x = y := (toLp_injective ι p).eq_iff

/-- Canonical embedding of `ι → ℤ` into `EuclideanSpace ℝ ι`. -/
@[expose] def toEuclidean {ι : Type*} (x : ι → ℤ) : EuclideanSpace ℝ ι := toLp 2 x

/-- Definitional unfolding of `toEuclidean`. -/
theorem toEuclidean_def {ι : Type*} (x : ι → ℤ) : toEuclidean x = toLp 2 x := rfl

@[simp, grind =] theorem toEuclidean_apply {ι : Type*} (x : ι → ℤ) (i : ι) :
    toEuclidean x i = (x i : ℝ) := rfl

/-- Injectivity of the Euclidean lattice embedding `toEuclidean`. -/
theorem toEuclidean_injective (ι : Type*) : Function.Injective (toEuclidean (ι := ι)) :=
  toLp_injective ι 2

@[simp, grind =] theorem toEuclidean_inj {ι : Type*} {x y : ι → ℤ} :
    toEuclidean x = toEuclidean y ↔ x = y := (toEuclidean_injective ι).eq_iff

/-- The $\ell_p$ `MetricSpace` structure (`1 ≤ p`) on a digital image `X : Set (ι → ℤ)`. -/
@[instance_reducible, expose]
noncomputable def lpMetricSpace {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Set (ι → ℤ)) : MetricSpace X :=
  MetricSpace.induced (fun x : X ↦ toLp p x.1)
    ((toLp_injective ι p).comp Subtype.val_injective) inferInstance

/-- Definitional unfolding of `lpMetricSpace`. -/
theorem lpMetricSpace_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (ι → ℤ)) :
    lpMetricSpace p X = MetricSpace.induced (fun x : X ↦ toLp p x.1)
      ((toLp_injective ι p).comp Subtype.val_injective) inferInstance := rfl

theorem lpMetricSpace_dist_eq {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Set (ι → ℤ)} (a b : X) :
    @Dist.dist X (lpMetricSpace p X).toDist a b = dist (toLp p a.1) (toLp p b.1) := rfl

/-- The Manhattan ($\ell_1$) `MetricSpace` structure on a digital image `X : Set (ι → ℤ)`. -/
@[instance_reducible, expose]
noncomputable def manhattanMetricSpace {ι : Type*} [Fintype ι] (X : Set (ι → ℤ)) : MetricSpace X :=
  lpMetricSpace 1 X

/-- Definitional unfolding of `manhattanMetricSpace`. -/
theorem manhattanMetricSpace_def {ι : Type*} [Fintype ι] (X : Set (ι → ℤ)) :
    manhattanMetricSpace X = lpMetricSpace 1 X := rfl

/-- The Euclidean ($\ell_2$) `MetricSpace` structure on a digital image `X : Set (ι → ℤ)`. -/
@[instance_reducible, expose]
noncomputable def euclideanMetricSpace {ι : Type*} [Fintype ι] (X : Set (ι → ℤ)) : MetricSpace X :=
  lpMetricSpace 2 X

/-- Definitional unfolding of `euclideanMetricSpace`. -/
theorem euclideanMetricSpace_def {ι : Type*} [Fintype ι] (X : Set (ι → ℤ)) :
    euclideanMetricSpace X = lpMetricSpace 2 X := rfl

/-- Raw real-exponent $\ell_p$ expression `((∑ i, |x i - y i| ^ p) ^ (1 / p))` on `ι → ℤ`. -/
@[expose] noncomputable def lpDist {ι : Type*} [Fintype ι] (p : ℝ) (x y : ι → ℤ) : ℝ :=
  (∑ i : ι, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpDist`. -/
theorem lpDist_def {ι : Type*} [Fintype ι] (p : ℝ) (x y : ι → ℤ) :
    lpDist p x y = (∑ i : ι, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p) := rfl

/-- For finite `p ≥ 1`, distance in `lpMetricSpace p X` agrees with `lpDist p.toReal`. -/
theorem lpMetricSpace_dist_eq_lpDist {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {X : Set (ι → ℤ)} (a b : X) :
    @Dist.dist X (lpMetricSpace p X).toDist a b = lpDist p.toReal a.1 b.1 := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lpMetricSpace_dist_eq, PiLp.dist_eq_sum hp0]; simp only [toLp_apply, Real.dist_eq, lpDist]

/-- Distance in `manhattanMetricSpace X` equals the coordinatewise absolute-difference sum. -/
theorem manhattanMetricSpace_dist_eq {ι : Type*} [Fintype ι] {X : Set (ι → ℤ)} (a b : X) :
    @Dist.dist X (manhattanMetricSpace X).toDist a b = ∑ i : ι, |(a.1 i : ℝ) - (b.1 i : ℝ)| := by
  rw [manhattanMetricSpace_def, lpMetricSpace_dist_eq, PiLp.dist_eq_of_L1]
  simp only [toLp_apply, Real.dist_eq]

/-- Distance in `euclideanMetricSpace X` equals `Real.sqrt` of the sum of squared differences. -/
theorem euclideanMetricSpace_dist_eq {ι : Type*} [Fintype ι] {X : Set (ι → ℤ)} (a b : X) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b =
      Real.sqrt (∑ i : ι, ((a.1 i : ℝ) - (b.1 i : ℝ)) ^ 2) := by
  rw [euclideanMetricSpace_def, lpMetricSpace_dist_eq, PiLp.dist_eq_of_L2]
  simp only [toLp_apply, Real.dist_eq, sq_abs]

/-- Distinct integer-lattice points have `lpDist p x y ≥ 1` for every `p > 0`. -/
theorem one_le_lpDist_of_ne {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {x y : ι → ℤ}
    (hne : x ≠ y) : 1 ≤ lpDist p x y := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi₀)
  have hsum : (1 : ℝ) ≤ ∑ i : ι, |(x i : ℝ) - (y i : ℝ)| ^ p :=
    (Real.one_le_rpow h1 hp.le).trans
      (Finset.single_le_sum (f := fun i : ι ↦ |(x i : ℝ) - (y i : ℝ)| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (mem_univ i₀))
  exact Real.one_le_rpow hsum (one_div_nonneg.mpr hp.le)

/-- Distinct points in `lpMetricSpace p X` lie at distance at least `1`. -/
theorem one_le_dist_lpMetricSpace_of_ne {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Set (ι → ℤ)} {a b : X} (hne : a ≠ b) :
    1 ≤ @Dist.dist X (lpMetricSpace p X).toDist a b := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Subtype.val_injective.ne hne)
  have h1 : (1 : ℝ) ≤ dist (toLp p a.1 i₀) (toLp p b.1 i₀) := by
    rw [toLp_apply, toLp_apply, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi₀)
  exact h1.trans (PiLp.dist_apply_le (toLp p a.1) (toLp p b.1) i₀)

/-- Any two $c_1$-adjacent points in `Fin n → ℤ` satisfy `lpDist p x y = 1` for `p > 0`. -/
theorem lpDist_eq_one_of_cuAdj_one {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ}
    (hadj : (Combinatorics.Grid.cuAdjGraph n 1).Adj x y) : lpDist p x y = 1 := by
  rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
    SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord] at hadj
  obtain ⟨i₀, hother, hi₀⟩ := hadj
  rw [lpDist, Finset.sum_eq_single i₀]
  · have habs : |(x i₀ : ℝ) - (y i₀ : ℝ)| = 1 := by
      rw [← Int.cast_sub, ← Int.cast_abs, hi₀, Int.cast_one]
    rw [habs, Real.one_rpow, Real.one_rpow]
  · intro j _ hji; rw [hother j hji, sub_self, abs_zero, Real.zero_rpow hp.ne']
  · intro h; exact (h (mem_univ i₀)).elim

/-- Three-point L-shaped planar digital image witnessing failure of the $\ell_p$ triangle
inequality when `0 < p < 1`. -/
@[expose] def lpTriangleCounterexampleSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1]}

/-- Definitional unfolding of `lpTriangleCounterexampleSet`. -/
theorem lpTriangleCounterexampleSet_def :
    lpTriangleCounterexampleSet = {![0, 0], ![1, 0], ![1, 1]} := rfl

/-- The counterexample digital image `lpTriangleCounterexampleSet` is finite. -/
theorem finite_lpTriangleCounterexampleSet : lpTriangleCounterexampleSet.Finite :=
  ((Set.finite_singleton ![1, 1]).insert ![1, 0]).insert ![0, 0]

/-- The counterexample digital image `lpTriangleCounterexampleSet` is $c_1$-connected. -/
theorem preconnected_induce_lpTriangleCounterexampleSet :
    ((Combinatorics.Grid.cuAdjGraph 2 1).induce lpTriangleCounterexampleSet).Preconnected := by
  have hadj01 : (Combinatorics.Grid.cuAdjGraph 2 1).Adj ![0, 0] ![1, 0] := by
    rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  have hadj12 : (Combinatorics.Grid.cuAdjGraph 2 1).Adj ![1, 0] ![1, 1] := by
    rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  let mid : lpTriangleCounterexampleSet := ⟨![1, 0], Or.inr (Or.inl rfl)⟩
  have hreach_mid : ∀ u : lpTriangleCounterexampleSet,
      ((Combinatorics.Grid.cuAdjGraph 2 1).induce lpTriangleCounterexampleSet).Reachable u mid := by
    rintro ⟨v, rfl | rfl | rfl⟩
    · exact SimpleGraph.Adj.reachable hadj01
    · exact SimpleGraph.Reachable.refl mid
    · exact SimpleGraph.Adj.reachable hadj12.symm
  exact fun u v ↦ (hreach_mid u).trans (hreach_mid v).symm

/-- For `0 < p < 1`, `lpDist p` fails the triangle inequality on `lpTriangleCounterexampleSet`. -/
theorem not_lpDist_triangle_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    lpDist p ![0, 0] ![1, 0] + lpDist p ![1, 0] ![1, 1] < lpDist p ![0, 0] ![1, 1] := by
  have hadj01 : (Combinatorics.Grid.cuAdjGraph 2 1).Adj ![0, 0] ![1, 0] := by
    rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  have hadj12 : (Combinatorics.Grid.cuAdjGraph 2 1).Adj ![1, 0] ![1, 1] := by
    rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  rw [lpDist_eq_one_of_cuAdj_one hp0 hadj01, lpDist_eq_one_of_cuAdj_one hp0 hadj12]
  have hdiag : lpDist p ![0, 0] ![1, 1] = (2 : ℝ) ^ (1 / p) := by
    rw [lpDist, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
      Int.cast_one, zero_sub, abs_neg, abs_one, Real.one_rpow]; norm_num
  rw [hdiag]
  simpa only [Real.rpow_one, one_add_one_eq_two] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (one_lt_one_div hp0 hp1)

end DigitalMetrics

/-! ### 4. Uniform Discreteness, Eventually Constant Cauchy Sequences, and Completeness -/

section UniformDiscreteness

/-- Equivalence between `Metric.IsUniformlyDiscreteSpace X` and the `dist x y < ε → x = y`
formulation in Subsection 2.2 (`\label{unifDiscrete}`). -/
theorem isUniformlyDiscreteSpace_iff_lt_imp_eq {X : Type*} [PseudoMetricSpace X] :
    Metric.IsUniformlyDiscreteSpace X ↔ ∃ ε > 0, ∀ x y : X, dist x y < ε → x = y := by
  rw [Metric.isUniformlyDiscreteSpace_iff]
  refine ⟨fun ⟨ε, hε, hsep⟩ ↦ ⟨ε, hε, fun x y hlt ↦ by_contra fun hne ↦ ?_⟩,
    fun ⟨ε, hε, hsep⟩ ↦ ⟨ε, hε, fun x y hne ↦ not_lt.mp fun hlt ↦ hne (hsep x y hlt)⟩⟩
  exact hlt.not_ge (hsep x y hne)

/-- Every finite metric space is uniformly discrete (`\label{unifDiscrete}`). -/
theorem isUniformlyDiscreteSpace_of_finite {X : Type*} [MetricSpace X] [Finite X] :
    Metric.IsUniformlyDiscreteSpace X := by
  cases nonempty_fintype X; classical
  let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  rw [Metric.isUniformlyDiscreteSpace_iff]
  by_cases hS : S.Nonempty
  · let D : Finset ℝ := S.image fun p : X × X ↦ dist p.1 p.2
    have hD : D.Nonempty := hS.image _
    obtain ⟨p₀, hp₀S, hmin_eq⟩ := Finset.mem_image.mp (D.min'_mem hD)
    refine ⟨D.min' hD, hmin_eq ▸ dist_pos.mpr (Finset.mem_filter.mp hp₀S).2, fun x y hne ↦ ?_⟩
    exact D.min'_le (dist x y)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun x y hne ↦ ?_⟩
    have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hne⟩
    rw [hS] at hmem; exact (Finset.notMem_empty _ hmem).elim

/-- Every digital image `X` equipped with `lpMetricSpace p X` is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_lpMetricSpace {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Set (ι → ℤ)) :
    @Metric.IsUniformlyDiscreteSpace X (lpMetricSpace p X).toPseudoMetricSpace :=
  ⟨1, zero_lt_one, fun _ _ hne ↦ one_le_dist_lpMetricSpace_of_ne p (X := X) hne⟩

/-- Every digital image equipped with `euclideanMetricSpace` is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_euclideanMetricSpace {ι : Type*} [Fintype ι] (X : Set (ι → ℤ)) :
    @Metric.IsUniformlyDiscreteSpace X (euclideanMetricSpace X).toPseudoMetricSpace :=
  isUniformlyDiscreteSpace_lpMetricSpace 2 X

/-- Every connected digital image equipped with its shortest-path metric is uniformly discrete
(`\label{unifDiscrete}`). -/
theorem isUniformlyDiscreteSpace_shortestPathMetricSpace {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) :
    @Metric.IsUniformlyDiscreteSpace V hG.metricSpace.toPseudoMetricSpace :=
  hG.isUniformlyDiscreteSpace_metricSpace

/-- A sequence `u : ℕ → α` is eventually constant if `∃ m > 0, ∀ n > m, u n = u m`. -/
@[expose] def IsEventuallyConstant {α : Type*} (u : ℕ → α) : Prop :=
  ∃ m > 0, ∀ n > m, u n = u m

/-- Definitional unfolding of `IsEventuallyConstant`. -/
theorem isEventuallyConstant_def {α : Type*} (u : ℕ → α) :
    IsEventuallyConstant u = (∃ m > 0, ∀ n > m, u n = u m) := rfl

@[simp, grind =] theorem isEventuallyConstant_iff {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ m > 0, ∀ n > m, u n = u m := Iff.rfl

/-- Equivalence of `IsEventuallyConstant` with `∃ m : ℕ, ∀ n ≥ m, u n = u m`. -/
theorem isEventuallyConstant_iff_exists_ge {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ m : ℕ, ∀ n ≥ m, u n = u m := by
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, fun n hnm ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, Nat.succ_pos m, ?_⟩⟩
  · rcases eq_or_lt_of_le hnm with rfl | hgt <;> [rfl; exact hm n hgt]
  · exact fun n hn ↦ (hm n (by omega)).trans (hm (m + 1) (Nat.le_succ m)).symm

/-- Filter characterization of `IsEventuallyConstant` via `Filter.atTop`. -/
theorem isEventuallyConstant_iff_eventually_eq {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ a : α, ∀ᶠ n in Filter.atTop, u n = a := by
  rw [isEventuallyConstant_iff_exists_ge]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨u m, Filter.eventually_atTop.mpr ⟨m, hm⟩⟩, fun ⟨_, ha⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ha
  exact ⟨m, fun n hnm ↦ (hm n hnm).trans (hm m le_rfl).symm⟩

/-- In a uniformly discrete metric space, every Cauchy sequence is eventually constant
(`\label{eventuallyConst}`). -/
theorem isEventuallyConstant_of_cauchySeq {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) {u : ℕ → X} (hu : CauchySeq u) :
    IsEventuallyConstant u := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hX
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  exact isEventuallyConstant_iff_exists_ge.mpr ⟨N, fun n hn ↦ hsep (u n) (u N) (hN n hn N le_rfl)⟩

/-- Every uniformly discrete metric space is complete (`\label{eventuallyConst}`). -/
theorem completeSpace_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) : CompleteSpace X :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦ by
    obtain ⟨a, ha⟩ :=
      isEventuallyConstant_iff_eventually_eq.mp (isEventuallyConstant_of_cauchySeq hX hu)
    exact ⟨a, tendsto_const_nhds.congr' (ha.mono fun _ hn ↦ hn.symm)⟩

end UniformDiscreteness

/-! ### 5. Fixed Point Property, Digital Contractions, and Sharpness Witnesses -/

section FixedPointProperty
variable {α : Type*} {κ : SimpleGraph α} {X : Set α}

/-- Fixed point property of `(X, κ)`: every `κ`-continuous self-map `f : X → X` admits a fixed
point (`\label{BEKLLthm}`). -/
@[expose] def HasFixedPointProperty (κ : SimpleGraph α) (X : Set α) : Prop :=
  ∀ f : X → X, (κ.induce X).IsDigitalContinuous (κ.induce X) f → ∃ x : X, Function.IsFixedPt f x

/-- Definitional unfolding of `HasFixedPointProperty`. -/
theorem hasFixedPointProperty_def (κ : SimpleGraph α) (X : Set α) : HasFixedPointProperty κ X =
    (∀ f : X → X, (κ.induce X).IsDigitalContinuous (κ.induce X) f →
      ∃ x : X, Function.IsFixedPt f x) := rfl

@[simp, grind =] theorem hasFixedPointProperty_iff : HasFixedPointProperty κ X ↔
    ∀ f : X → X, (κ.induce X).IsDigitalContinuous (κ.induce X) f →
      ∃ x : X, Function.IsFixedPt f x := Iff.rfl

private lemma twoValMap_no_fixedPt {a b : α} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    [DecidableEq α] (x : X) :
    ¬ Function.IsFixedPt (fun z : X ↦ if z.1 = a then (⟨b, hb⟩ : X) else ⟨a, ha⟩) x := by
  intro hfix; have hval := congrArg Subtype.val hfix; dsimp only at hval; split_ifs at hval with hxa
  · change b = x.1 at hval; exact hab (hxa.symm.trans hval.symm)
  · change a = x.1 at hval; exact hxa hval.symm

private lemma hasFixedPointProperty_iff_exists_eq_singleton :
    HasFixedPointProperty κ X ↔ ∃ a : α, X = {a} := by
  refine ⟨fun hFPP ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ fun _ _ ↦ ⟨⟨a, rfl⟩, Subsingleton.elim _ _⟩⟩
  obtain ⟨x₀, -⟩ := hFPP id (SimpleGraph.isDigitalContinuous_id (κ.induce X))
  have hsub : X.Subsingleton := by
    by_contra hnot; have hnt : X.Nontrivial := Set.not_subsingleton_iff.mp hnot; classical
    by_cases hadj_ex : ∃ a ∈ X, ∃ b ∈ X, κ.Adj a b
    · obtain ⟨a, ha, b, hb, hab_adj⟩ := hadj_ex
      let f : X → X := fun z ↦ if z.1 = a then ⟨b, hb⟩ else ⟨a, ha⟩
      have hf : (κ.induce X).IsDigitalContinuous (κ.induce X) f := by
        rw [isDigitalContinuous_induce_iff_adjOrEq]; intro u v _
        by_cases hua : u.1 = a <;> by_cases hva : v.1 = a <;>
          simp only [f, hua, hva, ↓reduceIte]
        · exact SimpleGraph.adjOrEq_refl _ _
        · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hab_adj.symm)
        · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hab_adj)
        · exact SimpleGraph.adjOrEq_refl _ _
      obtain ⟨x, hx⟩ := hFPP f hf; exact twoValMap_no_fixedPt ha hb (κ.ne_of_adj hab_adj) x hx
    · obtain ⟨a, ha, b, hb, hab⟩ := hnt
      obtain ⟨x, hx⟩ := hFPP (fun z ↦ if z.1 = a then ⟨b, hb⟩ else ⟨a, ha⟩)
        (isDigitalContinuous_induce_iff_adjOrEq.mpr fun u v huv ↦
          (hadj_ex ⟨u.1, u.2, v.1, v.2, huv⟩).elim)
      exact twoValMap_no_fixedPt ha hb hab x hx
  exact ⟨x₀.1, Set.eq_singleton_iff_unique_mem.mpr ⟨x₀.2, fun _ hy ↦ hsub hy x₀.2⟩⟩

/-- A digital image `(X, κ)` has the fixed point property iff `X.encard = 1`
(`\label{BEKLLthm}`). -/
theorem hasFixedPointProperty_iff_encard_eq_one : HasFixedPointProperty κ X ↔ X.encard = 1 :=
  hasFixedPointProperty_iff_exists_eq_singleton.trans Set.encard_eq_one.symm

/-- A digital image `(X, κ)` has the fixed point property iff `X.ncard = 1`
(`\label{BEKLLthm}`). -/
theorem hasFixedPointProperty_iff_ncard_eq_one : HasFixedPointProperty κ X ↔ X.ncard = 1 :=
  hasFixedPointProperty_iff_exists_eq_singleton.trans Set.ncard_eq_one.symm

end FixedPointProperty

section DigitalContractions

/-- Literal strict-inequality formulation from line 457 of `arXiv:2606.21571v1`:
`∃ c, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) < c * dist x y`. -/
@[expose] def IsStrictDigitalContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) < c * dist x y

/-- Definitional unfolding of `IsStrictDigitalContraction`. -/
theorem isStrictDigitalContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsStrictDigitalContraction f =
      (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) < c * dist x y) := rfl

/-- On any nonempty pseudometric space, no map satisfies `IsStrictDigitalContraction`
(setting `y = x` yields `0 < 0`). -/
theorem not_exists_isStrictDigitalContraction_of_nonempty {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] : ¬ ∃ f : X → X, IsStrictDigitalContraction f := by
  rintro ⟨f, c, _, _, hlt⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := hlt x x
  simp at h

/-- Digital contraction on a pseudometric space: `∃ c, 0 < c ∧ c < 1 ∧ ∀ x y, dist (f x) (f y) ≤
c * dist x y`. -/
@[expose] def IsDigitalContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-- Definitional unfolding of `IsDigitalContraction`. -/
theorem isDigitalContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsDigitalContraction f =
      (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) := rfl

@[simp, grind =] theorem isDigitalContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y := Iff.rfl

/-- Equivalence between `IsDigitalContraction` and `∃ (K : ℝ≥0), 0 < K ∧ ContractingWith K f`. -/
theorem isDigitalContraction_iff_exists_contractingWith {X : Type*} [MetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔ ∃ (K : ℝ≥0), 0 < K ∧ ContractingWith K f :=
  ⟨fun ⟨c, hc0, hc1, hle⟩ ↦ ⟨⟨c, hc0.le⟩, hc0, NNReal.coe_lt_one.mp hc1,
      LipschitzWith.of_dist_le_mul hle⟩,
    fun ⟨K, hK0, hK⟩ ↦ ⟨K, hK0, NNReal.coe_lt_one.mpr hK.1, hK.2.dist_le_mul⟩⟩

/-- Every digital contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem IsDigitalContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (hf : IsDigitalContraction f) : ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨K, _, hK⟩ := isDigitalContraction_iff_exists_contractingWith.mp hf
  exact ⟨hK.fixedPoint f, hK.fixedPoint_isFixedPt, fun _ hy ↦ hK.fixedPoint_unique hy⟩

/-- Repaired digital Banach contraction principle (Subsection 2.4): every digital contraction on a
nonempty uniformly discrete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_isUniformlyDiscreteSpace {X : Type*}
    [MetricSpace X] [Nonempty X] (hX : Metric.IsUniformlyDiscreteSpace X) {f : X → X}
    (hf : IsDigitalContraction f) : ∃! x : X, Function.IsFixedPt f x :=
  @IsDigitalContraction.existsUnique_fixedPt X _ (completeSpace_of_isUniformlyDiscreteSpace hX) _
    f hf

/-- Unique fixed point of any digital contraction on a nonempty Euclidean digital metric space. -/
theorem existsUnique_fixedPt_euclidean_of_isDigitalContraction {ι : Type*} [Fintype ι]
    {X : Set (ι → ℤ)} (hX : X.Nonempty) {f : X → X}
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f) :
    ∃! x : X, Function.IsFixedPt f x :=
  @existsUnique_fixedPt_of_isUniformlyDiscreteSpace X (euclideanMetricSpace X)
    hX.to_subtype (isUniformlyDiscreteSpace_euclideanMetricSpace X) f hf

/-- Subset `{2 ^ (-n) | n : ℕ} ⊆ ℝ` witnessing why uniform discreteness / completeness cannot be
omitted from the digital Banach contraction principle. -/
@[expose] noncomputable def negPowersOfTwoSet : Set ℝ := Set.range (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹)

/-- Definitional unfolding of `negPowersOfTwoSet`. -/
theorem negPowersOfTwoSet_def :
    negPowersOfTwoSet = Set.range (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) := rfl

private lemma two_pow_succ_inv_eq (n : ℕ) :
    ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
  rw [pow_succ, mul_inv, div_eq_mul_inv]

/-- The halving self-map `x ↦ x / 2` on `negPowersOfTwoSet`. -/
@[expose] noncomputable def halvingMap (x : negPowersOfTwoSet) : negPowersOfTwoSet :=
  ⟨x.1 / 2, by
    obtain ⟨n, hn⟩ := x.2
    dsimp only at hn
    exact ⟨n + 1, by dsimp only; rw [two_pow_succ_inv_eq, hn]⟩⟩

/-- Definitional unfolding of `halvingMap`. -/
theorem halvingMap_def (x : negPowersOfTwoSet) :
    halvingMap x = ⟨x.1 / 2, by
      obtain ⟨n, hn⟩ := x.2
      dsimp only at hn
      exact ⟨n + 1, by dsimp only; rw [two_pow_succ_inv_eq, hn]⟩⟩ := rfl

/-- `halvingMap` is a digital contraction with constant `1 / 2` on `negPowersOfTwoSet`. -/
theorem isDigitalContraction_halvingMap : IsDigitalContraction halvingMap := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
  change |x.1 / 2 - y.1 / 2| ≤ 1 / 2 * |x.1 - y.1|
  have hsub : x.1 / 2 - y.1 / 2 = (1 / 2 : ℝ) * (x.1 - y.1) := by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `halvingMap` has no fixed point in `negPowersOfTwoSet`. -/
theorem not_exists_isFixedPt_halvingMap :
    ¬ ∃ x : negPowersOfTwoSet, Function.IsFixedPt halvingMap x := by
  rintro ⟨⟨_, n, rfl⟩, hfix⟩
  have hval : ((2 : ℝ) ^ n)⁻¹ / 2 = ((2 : ℝ) ^ n)⁻¹ := congrArg Subtype.val hfix
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) n)
  linarith

/-- Positive integer ray `{x : Fin 1 → ℤ | 1 ≤ x 0} ⊆ ℤ¹` serving as a genuine digital metric
space counterexample (via `dyadicExpMetricSpace`) to Remark `\label{unifDiscrete}` and
Theorem `\label{EgeKaracaAssertion}`. -/
@[expose] def posIntLineSet : Set (Fin 1 → ℤ) := {x | 1 ≤ x 0}

theorem posIntLineSet_def : posIntLineSet = {x : Fin 1 → ℤ | 1 ≤ x 0} := rfl

@[simp, grind =] theorem mem_posIntLineSet {x : Fin 1 → ℤ} : x ∈ posIntLineSet ↔ 1 ≤ x 0 := Iff.rfl

theorem posIntLineSet_nonempty : posIntLineSet.Nonempty := ⟨![1], by simp⟩

/-- Dyadic exponential embedding `x ↦ 2 ^ (-(x 0))` of `Fin 1 → ℤ` into `ℝ`. -/
@[expose] noncomputable def dyadicExpEmbed (x : Fin 1 → ℤ) : ℝ := (2 : ℝ) ^ (-(x 0))

theorem dyadicExpEmbed_def (x : Fin 1 → ℤ) : dyadicExpEmbed x = (2 : ℝ) ^ (-(x 0)) := rfl

theorem dyadicExpEmbed_injective : Function.Injective dyadicExpEmbed := by
  intro x y hxy
  have hneg : -(x 0) = -(y 0) :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hxy
  ext i; rw [Fin.eq_zero i]; omega

/-- Genuine digital metric `d(x, y) = |2 ^ (-x_0) - 2 ^ (-y_0)|` on `posIntLineSet`. -/
@[instance_reducible, expose]
noncomputable def dyadicExpMetricSpace : MetricSpace posIntLineSet :=
  MetricSpace.induced (fun x : posIntLineSet ↦ dyadicExpEmbed x.1)
    (dyadicExpEmbed_injective.comp Subtype.val_injective) inferInstance

theorem dyadicExpMetricSpace_def :
    dyadicExpMetricSpace = MetricSpace.induced (fun x : posIntLineSet ↦ dyadicExpEmbed x.1)
      (dyadicExpEmbed_injective.comp Subtype.val_injective) inferInstance := rfl

theorem dyadicExpMetricSpace_dist_eq (a b : posIntLineSet) :
    @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist a b =
      |(2 : ℝ) ^ (-(a.1 0)) - (2 : ℝ) ^ (-(b.1 0))| := rfl

/-- Unit right-shift `x ↦ x + 1` on `posIntLineSet`. -/
@[expose] def posIntLineShift (x : posIntLineSet) : posIntLineSet :=
  ⟨fun _ ↦ x.1 0 + 1, by have := x.2; simp only [mem_posIntLineSet] at this ⊢; omega⟩

theorem posIntLineShift_def (x : posIntLineSet) :
    posIntLineShift x =
      ⟨fun _ ↦ x.1 0 + 1, by have := x.2; simp only [mem_posIntLineSet] at this ⊢; omega⟩ := rfl

@[simp, grind =] theorem posIntLineShift_apply_zero (x : posIntLineSet) :
    (posIntLineShift x).1 0 = x.1 0 + 1 := rfl

private lemma posIntLineShift_iterate_apply_zero (k : ℕ) :
    (posIntLineShift^[k] ⟨![1], by simp⟩).1 0 = 1 + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', posIntLineShift_apply_zero, ih]
    omega

/-- `posIntLineSet` is $c_1$-connected in `ℤ¹`. -/
theorem connected_cuAdj_posIntLineSet :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce posIntLineSet).Connected := by
  let _ : Nonempty posIntLineSet := posIntLineSet_nonempty.to_subtype
  refine ⟨fun u v ↦ ?_⟩
  let base : posIntLineSet := ⟨![1], by simp⟩
  have hreach_base : ∀ w : posIntLineSet,
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce posIntLineSet).Reachable base w := by
    rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w 0 = 1 + (k : ℤ) := ⟨(w 0 - 1).toNat, by simp at hw; omega⟩
    have hw_eq : (⟨w, hw⟩ : posIntLineSet) = (posIntLineShift^[k]) base := by
      apply Subtype.ext; ext j
      rw [Fin.eq_zero j]
      exact hk.trans (posIntLineShift_iterate_apply_zero k).symm
    rw [hw_eq]
    clear hk hw w hw_eq
    induction k with
    | zero => exact SimpleGraph.Reachable.refl base
    | succ k ih =>
      have hadj : ((Combinatorics.Grid.cuAdjGraph 1 1).induce posIntLineSet).Adj
          ((posIntLineShift^[k]) base) ((posIntLineShift^[k + 1]) base) := by
        rw [SimpleGraph.induce_adj, cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_one]
        rw [Function.iterate_succ_apply', posIntLineShift_apply_zero]; norm_num
      exact ih.trans hadj.reachable
  exact (hreach_base u).symm.trans (hreach_base v)

/-- `posIntLineShift` is $c_1$-continuous on `posIntLineSet`. -/
theorem isDigitalContinuous_posIntLineShift :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce posIntLineSet).IsDigitalContinuous
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce posIntLineSet) posIntLineShift := by
  rw [isDigitalContinuous_induce_iff_adjOrEq]
  intro x y hadj
  rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_one] at hadj
  refine SimpleGraph.adjOrEq_iff.mpr (Or.inl ?_)
  rw [cuAdj_one_adj_iff_sum_abs, Fin.sum_univ_one, posIntLineShift_apply_zero,
    posIntLineShift_apply_zero]
  simpa using hadj

/-- `posIntLineShift` contracts distances in `dyadicExpMetricSpace` by exact factor `1 / 2`. -/
theorem dist_posIntLineShift_eq (x y : posIntLineSet) :
    @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist (posIntLineShift x) (posIntLineShift y) =
      (1 / 2 : ℝ) * @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist x y := by
  simp only [dyadicExpMetricSpace_dist_eq, posIntLineShift_apply_zero]
  have hneg : ∀ z : ℤ, (2 : ℝ) ^ (-(z + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-z) := fun z ↦ by
    rw [show -(z + 1) = (-1 : ℤ) + (-z) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_neg_one, one_div]
  rw [hneg (x.1 0), hneg (y.1 0), ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `posIntLineShift` is a digital contraction with factor `1 / 2` on `dyadicExpMetricSpace`. -/
theorem isDigitalContraction_posIntLineShift :
    @IsDigitalContraction posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace
      posIntLineShift :=
  ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ (dist_posIntLineShift_eq x y).le⟩

/-- `posIntLineShift` has no fixed point. -/
theorem not_exists_isFixedPt_posIntLineShift :
    ¬ ∃ x : posIntLineSet, Function.IsFixedPt posIntLineShift x := by
  rintro ⟨x, hx⟩
  have h0 := congrFun (congrArg Subtype.val hx) 0
  rw [posIntLineShift_apply_zero] at h0
  omega

/-- `(posIntLineSet, dyadicExpMetricSpace)` is NOT uniformly discrete (`\label{unifDiscrete}`). -/
theorem not_isUniformlyDiscreteSpace_dyadicExp :
    ¬ @Metric.IsUniformlyDiscreteSpace posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace := by
  rw [@isUniformlyDiscreteSpace_iff_lt_imp_eq posIntLineSet
    dyadicExpMetricSpace.toPseudoMetricSpace]
  rintro ⟨ε, hε, hsep⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let x : posIntLineSet := ⟨fun _ ↦ (k : ℤ) + 1, by simp⟩
  let y : posIntLineSet := ⟨fun _ ↦ (k : ℤ) + 2, by simp only [mem_posIntLineSet]; omega⟩
  have hdist : @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist x y < ε := by
    rw [dyadicExpMetricSpace_dist_eq]
    have hx : (2 : ℝ) ^ (-(x.1 0)) = (1 / 2 : ℝ) ^ k / 2 := by
      simp only [x, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
        zpow_one, one_div, inv_pow]; ring
    have hy : (2 : ℝ) ^ (-(y.1 0)) = (1 / 2 : ℝ) ^ k / 4 := by
      simp only [y, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
        one_div, inv_pow]
      norm_num; ring
    rw [hx, hy, show (1 / 2 : ℝ) ^ k / 2 - (1 / 2 : ℝ) ^ k / 4 = (1 / 2 : ℝ) ^ k / 4 by ring,
      abs_of_nonneg (by positivity)]
    linarith
  have hxy := hsep x y hdist
  have h0 := congrFun (congrArg Subtype.val hxy) 0
  simp [x, y] at h0

/-- Assertion `\label{EgeKaracaAssertion}` (`[EgeKaraca-Ban]`): every continuous digital
contraction on a nonempty connected digital metric space has a unique fixed point. -/
@[expose] def EgeKaracaAssertion : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)),
    (κ.induce X).Connected → ∀ (d : MetricSpace X) (f : X → X),
      (κ.induce X).IsDigitalContinuous (κ.induce X) f →
      @IsDigitalContraction X d.toPseudoMetricSpace f → ∃! x : X, Function.IsFixedPt f x

theorem egeKaracaAssertion_def : EgeKaracaAssertion =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)),
      (κ.induce X).Connected → ∀ (d : MetricSpace X) (f : X → X),
        (κ.induce X).IsDigitalContinuous (κ.induce X) f →
        @IsDigitalContraction X d.toPseudoMetricSpace f → ∃! x : X, Function.IsFixedPt f x) := rfl

/-- Refutation of `EgeKaracaAssertion` without uniform discreteness / completeness, witnessed by
`(posIntLineSet, dyadicExpMetricSpace, cuAdjGraph 1 1)` and `posIntLineShift`. -/
theorem not_egeKaracaAssertion : ¬ EgeKaracaAssertion := fun h ↦ by
  obtain ⟨x, hx, -⟩ :=
    h 1 posIntLineSet (Combinatorics.Grid.cuAdjGraph 1 1) connected_cuAdj_posIntLineSet
      dyadicExpMetricSpace posIntLineShift isDigitalContinuous_posIntLineShift
      isDigitalContraction_posIntLineShift
  exact not_exists_isFixedPt_posIntLineShift ⟨x, hx⟩

end DigitalContractions

end Papers.arxiv_2606_21571
