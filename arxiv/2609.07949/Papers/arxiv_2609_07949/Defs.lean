module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeContraction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Core Definitions for Unit-Demand Multicommodity Flow on Trees

This module defines the core combinatorial and linear-programming objects for weighted
unit-demand multicommodity flow on trees, leaf-to-leaf labeled path systems, leaf bin
partitions, and bounded-congestion path colorings, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.usesEdge`: membership of an edge in the unique tree path of a
  labeled request.
- `Papers.arxiv_2609_07949.edgeLoad`: number of requests in a subset using a given edge.
- `Papers.arxiv_2609_07949.requestWeight`: total weight `w(S) = ∑ f ∈ S, w f` of a request
  subset.
- `Papers.arxiv_2609_07949.IsFeasibleSubset`: integral capacity feasibility on every tree edge.
- `Papers.arxiv_2609_07949.fractionalEdgeLoad`, `Papers.arxiv_2609_07949.lpObjective`,
  `Papers.arxiv_2609_07949.IsLPFeasible`: fractional edge load, LP objective, and LP
  feasibility constraints `(0 ≤ x_f ≤ 1` and edge load `≤ u_e)`.
- `Papers.arxiv_2609_07949.optIntegralValue`, `Papers.arxiv_2609_07949.optLPValue`,
  `Papers.arxiv_2609_07949.achievableGapRatios`,
  `Papers.arxiv_2609_07949.treeMCFIntegralityGap`: optimal integral value, optimal LP value,
  and global integrality gap infimum over instances with positive LP optimum.
- `Papers.arxiv_2609_07949.IsLeafPathSystem`, `Papers.arxiv_2609_07949.pathsEndingAt`,
  `Papers.arxiv_2609_07949.IsValidLeafBinning`, `Papers.arxiv_2609_07949.RespectsLeafBins`,
  `Papers.arxiv_2609_07949.IsValidPathColoring`: leaf-to-leaf path collections, leaf bin
  partitions, and capacity-respecting colorings.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:introduction` (`eq:lp`, lines 48--73) and `sec:trees` (lines 181--209).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Labeled Requests, Loads, and Integral Feasibility -/

section RequestsAndLoads

variable {V ι : Type*} {T : SimpleGraph V}

/-- Whether edge `e` lies on the unique path in `T` between the endpoints `s f` and `t f` of
labeled request `f`. -/
def usesEdge (hT : T.IsTree) (s t : ι → V) (f : ι) (e : Sym2 V) : Prop :=
  e ∈ (hT.uniquePath (s f) (t f)).edges

theorem usesEdge_def (hT : T.IsTree) (s t : ι → V) (f : ι) (e : Sym2 V) :
    usesEdge hT s t f e = (e ∈ (hT.uniquePath (s f) (t f)).edges) := by rfl

@[simp, grind =]
theorem usesEdge_iff {hT : T.IsTree} {s t : ι → V} {f : ι} {e : Sym2 V} :
    usesEdge hT s t f e ↔ e ∈ (hT.uniquePath (s f) (t f)).edges := by rfl

theorem usesEdge_mem_edgeSet {hT : T.IsTree} {s t : ι → V} {f : ι} {e : Sym2 V}
    (h : usesEdge hT s t f e) : e ∈ T.edgeSet :=
  Walk.edges_subset_edgeSet _ (usesEdge_iff.mp h)

theorem usesEdge_symm_endpoints (hT : T.IsTree) (s t : ι → V) (f : ι) (e : Sym2 V) :
    usesEdge hT t s f e ↔ usesEdge hT s t f e := by
  rw [usesEdge_iff, usesEdge_iff, ← hT.uniquePath_reverse (s f) (t f), Walk.edges_reverse,
    List.mem_reverse]

theorem not_usesEdge_of_eq_endpoints (hT : T.IsTree) {s t : ι → V} {f : ι} (heq : s f = t f)
    (e : Sym2 V) : ¬usesEdge hT s t f e := by
  rw [usesEdge_iff, heq, hT.uniquePath_self]
  simp

/-- The integral load of a request subset `S` on edge `e`: the number of requests `f ∈ S` whose
unique tree path uses `e`. -/
noncomputable def edgeLoad (hT : T.IsTree) (s t : ι → V) (S : Finset ι) (e : Sym2 V) : ℕ :=
  {f : ι | f ∈ S ∧ usesEdge hT s t f e}.ncard

theorem edgeLoad_def (hT : T.IsTree) (s t : ι → V) (S : Finset ι) (e : Sym2 V) :
    edgeLoad hT s t S e = {f : ι | f ∈ S ∧ usesEdge hT s t f e}.ncard := by rfl

theorem edgeLoad_eq_card_filter [DecidableEq V] (hT : T.IsTree) (s t : ι → V) (S : Finset ι)
    (e : Sym2 V) :
    edgeLoad hT s t S e = (S.filter fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges).card := by
  rw [edgeLoad_def]
  have hset : {f : ι | f ∈ S ∧ usesEdge hT s t f e} =
      ((S.filter fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges) : Set ι) := by
    ext f
    simp
  rw [hset, Set.ncard_coe_finset]

@[simp]
theorem edgeLoad_empty (hT : T.IsTree) (s t : ι → V) (e : Sym2 V) :
    edgeLoad hT s t ∅ e = 0 := by
  simp [edgeLoad_def]

theorem edgeLoad_mono {hT : T.IsTree} {s t : ι → V} {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂)
    (e : Sym2 V) : edgeLoad hT s t S₁ e ≤ edgeLoad hT s t S₂ e := by
  classical
  rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

theorem edgeLoad_le_card (hT : T.IsTree) (s t : ι → V) (S : Finset ι) (e : Sym2 V) :
    edgeLoad hT s t S e ≤ S.card := by
  classical
  rw [edgeLoad_eq_card_filter]
  exact Finset.card_filter_le _ _

theorem edgeLoad_union_disjoint [DecidableEq ι] {hT : T.IsTree} {s t : ι → V}
    {S₁ S₂ : Finset ι} (hdj : Disjoint S₁ S₂) (e : Sym2 V) :
    edgeLoad hT s t (S₁ ∪ S₂) e = edgeLoad hT s t S₁ e + edgeLoad hT s t S₂ e := by
  classical
  rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter, edgeLoad_eq_card_filter,
    Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj)

/-- Total weight `w(S) = ∑ f ∈ S, w f` of a finite subset `S` of requests. -/
def requestWeight (w : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ f ∈ S, w f

theorem requestWeight_def (w : ι → ℝ) :
    requestWeight w = fun S : Finset ι ↦ ∑ f ∈ S, w f := by rfl

@[simp, grind =]
theorem requestWeight_apply (w : ι → ℝ) (S : Finset ι) :
    requestWeight w S = ∑ f ∈ S, w f := by rfl

theorem requestWeight_empty (w : ι → ℝ) : requestWeight w ∅ = 0 := by
  simp

theorem requestWeight_nonneg {w : ι → ℝ} {S : Finset ι} (hw : ∀ f ∈ S, 0 ≤ w f) :
    0 ≤ requestWeight w S := by
  rw [requestWeight_apply]
  exact Finset.sum_nonneg hw

/-- A subset `S` of requests is capacity-feasible on `T` if its load on every edge `e` of `T` is
at most `u e`. -/
def IsFeasibleSubset (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : ι → V)
    (S : Finset ι) : Prop :=
  ∀ e ∈ T.edgeSet, edgeLoad hT s t S e ≤ u e

theorem isFeasibleSubset_def (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (s t : ι → V) (S : Finset ι) :
    IsFeasibleSubset T hT u s t S = (∀ e ∈ T.edgeSet, edgeLoad hT s t S e ≤ u e) := by rfl

@[simp, grind =]
theorem isFeasibleSubset_iff {hT : T.IsTree} {u : Sym2 V → ℕ} {s t : ι → V} {S : Finset ι} :
    IsFeasibleSubset T hT u s t S ↔ ∀ e ∈ T.edgeSet, edgeLoad hT s t S e ≤ u e := by rfl

theorem isFeasibleSubset_empty (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (s t : ι → V) : IsFeasibleSubset T hT u s t ∅ := by
  rw [isFeasibleSubset_iff]
  intro e _
  simp

theorem IsFeasibleSubset.subset {hT : T.IsTree} {u : Sym2 V → ℕ} {s t : ι → V}
    {S₁ S₂ : Finset ι} (h₂ : IsFeasibleSubset T hT u s t S₂) (hsub : S₁ ⊆ S₂) :
    IsFeasibleSubset T hT u s t S₁ := by
  rw [isFeasibleSubset_iff] at h₂ ⊢
  exact fun e he ↦ (edgeLoad_mono hsub e).trans (h₂ e he)

end RequestsAndLoads

/-! ### 2. LP Relaxation and Integrality Gap -/

section LPRelaxation

variable {V ι : Type*} {T : SimpleGraph V}

/-- Fractional load `∑_{f ∈ F : e ∈ Path(f)} x_f` of an assignment `x` on edge `e`. -/
noncomputable def fractionalEdgeLoad (hT : T.IsTree) (F : Finset ι) (s t : ι → V) (x : ι → ℝ)
    (e : Sym2 V) : ℝ :=
  ∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0

theorem fractionalEdgeLoad_def (hT : T.IsTree) (F : Finset ι) (s t : ι → V) (x : ι → ℝ)
    (e : Sym2 V) :
    fractionalEdgeLoad hT F s t x e =
      ∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0 := by rfl

theorem fractionalEdgeLoad_eq_sum_filter [DecidableEq V] (hT : T.IsTree) (F : Finset ι)
    (s t : ι → V) (x : ι → ℝ) (e : Sym2 V) :
    fractionalEdgeLoad hT F s t x e =
      ∑ f ∈ F.filter (fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges), x f := by
  rw [fractionalEdgeLoad_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : e ∈ (hT.uniquePath (s f) (t f)).edges <;> simp [h]

@[simp]
theorem fractionalEdgeLoad_empty (hT : T.IsTree) (s t : ι → V) (x : ι → ℝ) (e : Sym2 V) :
    fractionalEdgeLoad hT ∅ s t x e = 0 := by
  simp [fractionalEdgeLoad_def]

@[simp]
theorem fractionalEdgeLoad_zero (hT : T.IsTree) (F : Finset ι) (s t : ι → V) (e : Sym2 V) :
    fractionalEdgeLoad hT F s t 0 e = 0 := by
  simp [fractionalEdgeLoad_def]

/-- Linear programming objective `∑ f ∈ F, w f * x f`. -/
def lpObjective (F : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ f ∈ F, w f * x f

theorem lpObjective_def (F : Finset ι) (w x : ι → ℝ) :
    lpObjective F w x = ∑ f ∈ F, w f * x f := by rfl

@[simp, grind =]
theorem lpObjective_apply (F : Finset ι) (w x : ι → ℝ) :
    lpObjective F w x = ∑ f ∈ F, w f * x f := by rfl

theorem lpObjective_empty (w x : ι → ℝ) : lpObjective (∅ : Finset ι) w x = 0 := by
  simp

theorem lpObjective_zero (F : Finset ι) (w : ι → ℝ) : lpObjective F w 0 = 0 := by
  simp

/-- Feasibility for the unit-demand tree multicommodity flow LP relaxation:
`∑_{f ∈ F : e ∈ Path(f)} x_f ≤ u_e` on every edge `e` of `T`, and `0 ≤ x_f ≤ 1` for every
`f ∈ F`. -/
def IsLPFeasible (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (F : Finset ι)
    (s t : ι → V) (x : ι → ℝ) : Prop :=
  (∀ e ∈ T.edgeSet, fractionalEdgeLoad hT F s t x e ≤ (u e : ℝ)) ∧
    ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1

theorem isLPFeasible_def (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (F : Finset ι)
    (s t : ι → V) (x : ι → ℝ) :
    IsLPFeasible T hT u F s t x =
      ((∀ e ∈ T.edgeSet, fractionalEdgeLoad hT F s t x e ≤ (u e : ℝ)) ∧
        ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) := by rfl

@[simp, grind =]
theorem isLPFeasible_iff {hT : T.IsTree} {u : Sym2 V → ℕ} {F : Finset ι} {s t : ι → V}
    {x : ι → ℝ} :
    IsLPFeasible T hT u F s t x ↔
      (∀ e ∈ T.edgeSet, fractionalEdgeLoad hT F s t x e ≤ (u e : ℝ)) ∧
        ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1 := by rfl

theorem isLPFeasible_zero (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (F : Finset ι)
    (s t : ι → V) : IsLPFeasible T hT u F s t 0 := by
  rw [isLPFeasible_iff]
  refine ⟨fun e _ ↦ ?_, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  rw [fractionalEdgeLoad_zero]
  exact Nat.cast_nonneg _

theorem lpObjective_nonneg_of_isLPFeasible {hT : T.IsTree} {u : Sym2 V → ℕ} {F : Finset ι}
    {s t : ι → V} {w x : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f) (hx : IsLPFeasible T hT u F s t x) :
    0 ≤ lpObjective F w x := by
  rw [isLPFeasible_iff] at hx
  rw [lpObjective_apply]
  exact Finset.sum_nonneg fun f hf ↦ mul_nonneg (hw f hf) (hx.2 f hf).1

theorem lpObjective_le_requestWeight_of_isLPFeasible {hT : T.IsTree} {u : Sym2 V → ℕ}
    {F : Finset ι} {s t : ι → V} {w x : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f)
    (hx : IsLPFeasible T hT u F s t x) :
    lpObjective F w x ≤ requestWeight w F := by
  rw [isLPFeasible_iff] at hx
  rw [lpObjective_apply, requestWeight_apply]
  refine Finset.sum_le_sum fun f hf ↦ ?_
  calc
    w f * x f ≤ w f * 1 := mul_le_mul_of_nonneg_left (hx.2 f hf).2 (hw f hf)
    _ = w f := mul_one _

/-- Every capacity-feasible subset `S ⊆ F` induces a `{0, 1}` LP-feasible indicator vector with
LP objective equal to `requestWeight w S`. -/
theorem exists_isLPFeasible_indicator_of_isFeasibleSubset {hT : T.IsTree} {u : Sym2 V → ℕ}
    {F S : Finset ι} {s t : ι → V} (w : ι → ℝ) (hSF : S ⊆ F)
    (hS : IsFeasibleSubset T hT u s t S) :
    ∃ x : ι → ℝ, IsLPFeasible T hT u F s t x ∧ lpObjective F w x = requestWeight w S := by
  classical
  rw [isFeasibleSubset_iff] at hS
  refine ⟨fun f ↦ if f ∈ S then 1 else 0, ?_, ?_⟩
  · rw [isLPFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun f _ ↦ ?_⟩
    · rw [fractionalEdgeLoad_eq_sum_filter]
      have hsum : (∑ f ∈ F.filter (fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges),
          if f ∈ S then (1 : ℝ) else 0) = (edgeLoad hT s t S e : ℝ) := by
        rw [edgeLoad_eq_card_filter, ← Finset.sum_filter]
        have hfilt : (F.filter (fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges)).filter (· ∈ S) =
            S.filter (fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges) := by
          ext f
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hp⟩, hfS⟩ ↦ ⟨hfS, hp⟩, fun ⟨hfS, hp⟩ ↦ ⟨⟨hSF hfS, hp⟩, hfS⟩⟩
        rw [hfilt]
        simp
      rw [hsum]
      exact_mod_cast hS e he
    · by_cases hfS : f ∈ S <;> simp [hfS]
  · rw [lpObjective_apply, requestWeight_apply]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSF]

/-- Maximum weight of an integral capacity-feasible subset `S ⊆ F`. -/
noncomputable def optIntegralValue (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) : ℝ :=
  sSup (requestWeight w '' {S : Finset ι | S ⊆ F ∧ IsFeasibleSubset T hT u s t S})

theorem optIntegralValue_def (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) :
    optIntegralValue T hT u F s t w =
      sSup (requestWeight w '' {S : Finset ι | S ⊆ F ∧ IsFeasibleSubset T hT u s t S}) := by rfl

theorem bddAbove_integralValueSet (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) :
    BddAbove (requestWeight w '' {S : Finset ι | S ⊆ F ∧ IsFeasibleSubset T hT u s t S}) := by
  classical
  have hfin : ({S : Finset ι | S ⊆ F ∧ IsFeasibleSubset T hT u s t S}).Finite :=
    F.powerset.finite_toSet.subset fun S hS ↦ Finset.mem_powerset.mpr hS.1
  exact (hfin.image (requestWeight w)).bddAbove

theorem requestWeight_le_optIntegralValue {hT : T.IsTree} {u : Sym2 V → ℕ} {F S : Finset ι}
    {s t : ι → V} (w : ι → ℝ) (hSF : S ⊆ F) (hS : IsFeasibleSubset T hT u s t S) :
    requestWeight w S ≤ optIntegralValue T hT u F s t w := by
  rw [optIntegralValue_def]
  exact le_csSup (bddAbove_integralValueSet T hT u F s t w) ⟨S, ⟨hSF, hS⟩, rfl⟩

theorem optIntegralValue_nonneg (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) :
    0 ≤ optIntegralValue T hT u F s t w := by
  simpa using requestWeight_le_optIntegralValue w (Finset.empty_subset F)
    (isFeasibleSubset_empty T hT u s t)

theorem exists_isFeasibleSubset_eq_optIntegralValue (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (F : Finset ι) (s t : ι → V) (w : ι → ℝ) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      requestWeight w S = optIntegralValue T hT u F s t w := by
  classical
  let Feas := F.powerset.filter fun S ↦ IsFeasibleSubset T hT u s t S
  have hFeas_ne : Feas.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), isFeasibleSubset_empty T hT u s t⟩⟩
  obtain ⟨S₀, hS₀, hmax⟩ := Feas.exists_max_image (requestWeight w) hFeas_ne
  obtain ⟨hSF₀, hfeas₀⟩ := Finset.mem_filter.mp hS₀
  rw [Finset.mem_powerset] at hSF₀
  refine ⟨S₀, hSF₀, hfeas₀, le_antisymm (requestWeight_le_optIntegralValue w hSF₀ hfeas₀) ?_⟩
  rw [optIntegralValue_def]
  refine csSup_le ⟨0, ∅, ⟨Finset.empty_subset F, isFeasibleSubset_empty T hT u s t⟩,
    requestWeight_empty w⟩ ?_
  rintro _ ⟨S, ⟨hSF, hS⟩, rfl⟩
  exact hmax S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSF, hS⟩)

/-- Optimal value of the unit-demand tree multicommodity flow LP relaxation over `F`. -/
noncomputable def optLPValue (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) : ℝ :=
  sSup (lpObjective F w '' {x : ι → ℝ | IsLPFeasible T hT u F s t x})

theorem optLPValue_def (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (F : Finset ι)
    (s t : ι → V) (w : ι → ℝ) :
    optLPValue T hT u F s t w =
      sSup (lpObjective F w '' {x : ι → ℝ | IsLPFeasible T hT u F s t x}) := by rfl

theorem bddAbove_lpValueSet (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (F : Finset ι) (s t : ι → V) {w : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f) :
    BddAbove (lpObjective F w '' {x : ι → ℝ | IsLPFeasible T hT u F s t x}) := by
  refine ⟨requestWeight w F, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact lpObjective_le_requestWeight_of_isLPFeasible hw hx

theorem lpObjective_le_optLPValue {hT : T.IsTree} {u : Sym2 V → ℕ} {F : Finset ι}
    {s t : ι → V} {w x : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f) (hx : IsLPFeasible T hT u F s t x) :
    lpObjective F w x ≤ optLPValue T hT u F s t w := by
  rw [optLPValue_def]
  exact le_csSup (bddAbove_lpValueSet T hT u F s t hw) ⟨x, hx, rfl⟩

theorem optIntegralValue_le_optLPValue {hT : T.IsTree} {u : Sym2 V → ℕ} {F : Finset ι}
    {s t : ι → V} {w : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f) :
    optIntegralValue T hT u F s t w ≤ optLPValue T hT u F s t w := by
  obtain ⟨S, hSF, hS, heq⟩ := exists_isFeasibleSubset_eq_optIntegralValue T hT u F s t w
  obtain ⟨x, hx, hobj⟩ := exists_isLPFeasible_indicator_of_isFeasibleSubset w hSF hS
  rw [← heq, ← hobj]
  exact lpObjective_le_optLPValue hw hx

/-- Set of integrality-gap ratios `optIntegralValue / optLPValue` achieved by finite
unit-demand multicommodity flow instances on trees with positive integer edge capacities,
nonnegative request weights, and strictly positive LP optimum. -/
def achievableGapRatios : Set ℝ :=
  {r : ℝ | ∃ (n m : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (u : Sym2 (Fin n) → ℕ)
    (s t : Fin m → Fin n) (w : Fin m → ℝ),
    (∀ e ∈ T.edgeSet, 1 ≤ u e) ∧ (∀ f, 0 ≤ w f) ∧
    0 < optLPValue T hT u Finset.univ s t w ∧
    r = optIntegralValue T hT u Finset.univ s t w / optLPValue T hT u Finset.univ s t w}

theorem achievableGapRatios_def :
    achievableGapRatios =
      {r : ℝ | ∃ (n m : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (u : Sym2 (Fin n) → ℕ)
        (s t : Fin m → Fin n) (w : Fin m → ℝ),
        (∀ e ∈ T.edgeSet, 1 ≤ u e) ∧ (∀ f, 0 ≤ w f) ∧
        0 < optLPValue T hT u Finset.univ s t w ∧
        r = optIntegralValue T hT u Finset.univ s t w /
          optLPValue T hT u Finset.univ s t w} := by rfl

theorem bddBelow_achievableGapRatios : BddBelow achievableGapRatios := by
  rw [achievableGapRatios_def]
  refine ⟨0, ?_⟩
  rintro r ⟨n, m, T, hT, u, s, t, w, _, _, hpos, rfl⟩
  exact div_nonneg (optIntegralValue_nonneg T hT u Finset.univ s t w) hpos.le

/-- The integrality gap of weighted unit-demand multicommodity flow on trees: the infimum, over
all finite tree instances with positive LP optimum, of the ratio `optIntegralValue / optLPValue`.
-/
noncomputable def treeMCFIntegralityGap : ℝ :=
  sInf achievableGapRatios

theorem treeMCFIntegralityGap_def : treeMCFIntegralityGap = sInf achievableGapRatios := by rfl

end LPRelaxation

/-! ### 3. Leaf-to-Leaf Path Systems, Leaf Bin Partitions, and Path Colorings -/

section LeafBinsAndColorings

variable {V ι : Type*} {T : SimpleGraph V}

/-- `P` is a collection of labeled paths in `T`, each joining two distinct leaves of `T`. -/
def IsLeafPathSystem (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (P : Finset ι)
    (s t : ι → V) : Prop :=
  ∀ p ∈ P, s p ∈ T.leaves ∧ t p ∈ T.leaves ∧ s p ≠ t p

theorem isLeafPathSystem_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj]
    (P : Finset ι) (s t : ι → V) :
    IsLeafPathSystem T P s t = (∀ p ∈ P, s p ∈ T.leaves ∧ t p ∈ T.leaves ∧ s p ≠ t p) := by rfl

@[simp, grind =]
theorem isLeafPathSystem_iff [Fintype V] [DecidableRel T.Adj] {P : Finset ι} {s t : ι → V} :
    IsLeafPathSystem T P s t ↔ ∀ p ∈ P, s p ∈ T.leaves ∧ t p ∈ T.leaves ∧ s p ≠ t p := by rfl

/-- The finset of labeled paths in `P` that have vertex `a` as an endpoint. -/
def pathsEndingAt (P : Finset ι) (s t : ι → V) [DecidableEq V] (a : V) : Finset ι :=
  P.filter fun p ↦ s p = a ∨ t p = a

theorem pathsEndingAt_def (P : Finset ι) (s t : ι → V) [DecidableEq V] (a : V) :
    pathsEndingAt P s t a = P.filter fun p ↦ s p = a ∨ t p = a := by rfl

@[simp, grind =]
theorem mem_pathsEndingAt_iff [DecidableEq V] {P : Finset ι} {s t : ι → V} {a : V} {p : ι} :
    p ∈ pathsEndingAt P s t a ↔ p ∈ P ∧ (s p = a ∨ t p = a) := by
  rw [pathsEndingAt_def, Finset.mem_filter]

/-- In a tree `T`, a path between two distinct vertices uses a leaf edge `s(a, v)` (`a ∈ T.leaves`,
`T.Adj a v`) if and only if `a` is one of its two endpoints. -/
theorem usesEdge_leaf_edge_iff [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {s t : ι → V}
    {p : ι} (hp_ne : s p ≠ t p) {a v : V} (ha : a ∈ T.leaves) (hav : T.Adj a v) :
    usesEdge hT s t p s(a, v) ↔ s p = a ∨ t p = a := by
  classical
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha
  constructor
  · intro hmem
    rw [usesEdge_iff] at hmem
    have ha_supp : a ∈ (hT.uniquePath (s p) (t p)).support :=
      Walk.fst_mem_support_of_mem_edges _ hmem
    by_contra hnot
    push Not at hnot
    have happ := hT.uniquePath_append_of_mem_support ha_supp
    set p₁ := hT.uniquePath (s p) a
    set p₂ := hT.uniquePath a (t p)
    have hp₁ : ¬p₁.Nil := Walk.not_nil_of_ne hnot.1
    have hp₂ : ¬p₂.Nil := Walk.not_nil_of_ne hnot.2.symm
    have hadj₁ : T.Adj a p₁.penultimate := (p₁.adj_penultimate hp₁).symm
    have hadj₂ : T.Adj a p₂.snd := p₂.adj_snd hp₂
    have hne : p₁.penultimate ≠ p₂.snd := fun heq ↦ by
      have hpath : (p₁.append p₂).IsPath := happ ▸ hT.uniquePath_isPath (s p) (t p)
      have h1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
      have h2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
      rw [heq] at h1
      exact (hpath.ne_of_mem_support_of_append hadj₂.ne.symm h1 h2) rfl
    exact hne ((huniq _ hadj₁).trans (huniq _ hadj₂).symm)
  · rintro (hsa | hta)
    · rw [usesEdge_iff, hsa]
      have hne' : a ≠ t p := hsa ▸ hp_ne
      rcases hq : hT.uniquePath a (t p) with _ | ⟨hadj_snd, rest⟩
      · exact (hne' rfl).elim
      · have hsnd : _ = v := (huniq _ hadj_snd).trans (huniq _ hav).symm
        simp [hsnd]
    · rw [← usesEdge_symm_endpoints, usesEdge_iff, hta]
      have hne' : a ≠ s p := hta ▸ hp_ne.symm
      rcases hq : hT.uniquePath a (s p) with _ | ⟨hadj_snd, rest⟩
      · exact (hne' rfl).elim
      · have hsnd : _ = v := (huniq _ hadj_snd).trans (huniq _ hav).symm
        simp [hsnd]

theorem card_pathsEndingAt_eq_edgeLoad_leaf [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {a v : V} (ha : a ∈ T.leaves) (hav : T.Adj a v) :
    (pathsEndingAt P s t a).card = edgeLoad hT s t P s(a, v) := by
  rw [isLeafPathSystem_iff] at hP
  rw [edgeLoad_eq_card_filter, pathsEndingAt_def]
  refine congrArg Finset.card (Finset.filter_congr fun p hp ↦ ?_)
  exact (usesEdge_leaf_edge_iff hT (hP p hp).2.2 ha hav).symm

/-- Conditions (i), (ii), and (iii) of the leaf-bin coloring hypotheses:
(i) every bin at a leaf contains at most `6` paths;
(ii) every leaf `a` with incident edge `s(a, v)` has at most `u s(a, v)` bins;
(iii) every internal edge `s(x, y)` is used by at most `4 * u s(x, y) + 2` paths in `P`. -/
def IsValidLeafBinning (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (u : Sym2 V → ℕ) (P : Finset ι) [DecidableEq ι] (s t : ι → V)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) : Prop :=
  (∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6) ∧
    (∀ a ∈ T.leaves, ∀ v : V, T.Adj a v → (bins a).parts.card ≤ u s(a, v)) ∧
    ∀ x y : V, T.IsInternalEdge x y → edgeLoad hT s t P s(x, y) ≤ 4 * u s(x, y) + 2

theorem isValidLeafBinning_def (T : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) (u : Sym2 V → ℕ) (P : Finset ι) [DecidableEq ι]
    (s t : ι → V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    IsValidLeafBinning T hT u P s t bins =
      ((∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6) ∧
        (∀ a ∈ T.leaves, ∀ v : V, T.Adj a v → (bins a).parts.card ≤ u s(a, v)) ∧
        ∀ x y : V, T.IsInternalEdge x y →
          edgeLoad hT s t P s(x, y) ≤ 4 * u s(x, y) + 2) := by rfl

@[simp, grind =]
theorem isValidLeafBinning_iff [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {hT : T.IsTree} {u : Sym2 V → ℕ} {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)} :
    IsValidLeafBinning T hT u P s t bins ↔
      (∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6) ∧
        (∀ a ∈ T.leaves, ∀ v : V, T.Adj a v → (bins a).parts.card ≤ u s(a, v)) ∧
        ∀ x y : V, T.IsInternalEdge x y →
          edgeLoad hT s t P s(x, y) ≤ 4 * u s(x, y) + 2 := by rfl

/-- A coloring `col : ι → α` assigns pairwise distinct colors to the paths within every
prescribed bin at every leaf of `T`. -/
def RespectsLeafBins (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) {α : Type*} (col : ι → α) : Prop :=
  ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι)

theorem respectsLeafBins_def (T : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) {α : Type*} (col : ι → α) :
    RespectsLeafBins T bins col =
      (∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι)) := by rfl

@[simp, grind =]
theorem respectsLeafBins_iff [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)} {α : Type*} {col : ι → α} :
    RespectsLeafBins T bins col ↔
      ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by rfl

/-- A coloring `col : ι → α` respects edge capacities `u` on `P` if for every color `c` and
every edge `e ∈ T.edgeSet`, at most `u e` paths of color `c` in `P` use `e`. -/
def IsValidPathColoring (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (P : Finset ι)
    (s t : ι → V) {α : Type*} (col : ι → α) : Prop :=
  ∀ (c : α), ∀ e ∈ T.edgeSet, {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p e}.ncard ≤ u e

theorem isValidPathColoring_def (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ)
    (P : Finset ι) (s t : ι → V) {α : Type*} (col : ι → α) :
    IsValidPathColoring T hT u P s t col =
      (∀ (c : α), ∀ e ∈ T.edgeSet,
        {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p e}.ncard ≤ u e) := by rfl

@[simp, grind =]
theorem isValidPathColoring_iff {hT : T.IsTree} {u : Sym2 V → ℕ} {P : Finset ι} {s t : ι → V}
    {α : Type*} {col : ι → α} :
    IsValidPathColoring T hT u P s t col ↔
      ∀ (c : α), ∀ e ∈ T.edgeSet,
        {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p e}.ncard ≤ u e := by rfl

/-- Any coloring that gives pairwise distinct colors within each bin at leaf `a` uses each color
`c` at most `(bins a).parts.card ≤ u s(a, v)` times on the leaf edge `s(a, v)`. -/
theorem colorLoad_leaf_edge_le_of_respectsLeafBins [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {u : Sym2 V → ℕ} {P : Finset ι} [DecidableEq ι]
    {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)} {α : Type*} {col : ι → α}
    {a v : V} (hbin_inj : ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι))
    (ha : a ∈ T.leaves) (hav : T.Adj a v)
    (hbin_card : (bins a).parts.card ≤ u s(a, v)) (c : α) :
    {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p s(a, v)}.ncard ≤ u s(a, v) := by
  classical
  rw [isLeafPathSystem_iff] at hP
  let S := P.filter fun p ↦ col p = c ∧ usesEdge hT s t p s(a, v)
  have hS_eq : {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p s(a, v)} = (S : Set ι) := by
    ext p
    simp [S]
  rw [hS_eq, Set.ncard_coe_finset]
  have hS_sub : S ⊆ pathsEndingAt P s t a := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact mem_pathsEndingAt_iff.mpr ⟨hp.1, (usesEdge_leaf_edge_iff hT (hP p hp.1).2.2 ha hav).mp
      hp.2.2⟩
  refine (Finset.card_le_card_of_injOn (fun p ↦ (bins a).part p)
    (fun p hp ↦ ((bins a).part_mem).mpr (hS_sub hp)) ?_).trans hbin_card
  intro p₁ hp₁ p₂ hp₂ heq
  have heq' : (bins a).part p₁ = (bins a).part p₂ := heq
  have hp₁B : p₁ ∈ (bins a).part p₁ := (bins a).mem_part (hS_sub hp₁)
  have hp₂B : p₂ ∈ (bins a).part p₁ := heq' ▸ (bins a).mem_part (hS_sub hp₂)
  have hc₁ : col p₁ = c := (Finset.mem_filter.mp hp₁).2.1
  have hc₂ : col p₂ = c := (Finset.mem_filter.mp hp₂).2.1
  exact hbin_inj _ (((bins a).part_mem).mpr (hS_sub hp₁)) hp₁B hp₂B (hc₁.trans hc₂.symm)

end LeafBinsAndColorings

end Papers.arxiv_2609_07949
