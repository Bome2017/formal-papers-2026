module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14048.CommunityDynamics

/-!
# Concrete Two-Community Non-Vacuity Witness (`K₃` Bridged to `K₂`)

This module provides an explicit 5-vertex two-community network witness verifying non-vacuity and
joint satisfiability of every hypothesis across Sections 2–4 of Hoang Phi Dung and
Nguyen Hong Phuc, *An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`):

1. **Concrete graph and community partition**: `twoCommunityGraph` on `Fin 5` consists of a
   triangle `communityOne = {0, 1, 2}` (`K₃`) bridged via edge `{2, 3}` to
   `communityTwo = {3, 4}` (`K₂`).
2. **Exact thresholds, ranks, and strict separation**: `τ₀ = 1 / 2`, `τ₁ = 1`,
   `communityRank` = `1` and `2`, `sortedEpidemicThresholdSet` = `(1 / 2, 1)`, and strict
   global-to-local separation `τ < τ₀ < τ₁`.
3. **Case 1, Case 2, and Remark 2 witnesses**: explicit admissible `(β, δ)` realizations of
   Case 1 (`β / δ = 0.95 τ`, `Q_g(t) → 0`), Case 2 (`β / δ = (τ_min + τ_max) / 2 = 3 / 4` at
   `β = 3 / 8`, `δ = 1 / 2`, converging to `Q_g(p*) > 0`), and Remark 2 boundary infection
   crossing (`Q₁(0) = 0`, `Q₁(1) > 0`, and simultaneous finite-time positivity across both
   communities).

## Main declarations

- **Graph & partition**: `twoCommunityAdj`, `twoCommunityGraph`, `twoCommunityGraph_connected`,
  `communityOne`, `communityTwo`, `twoCommunityPartition`,
  `twoCommunityGraph_isCommunityPartition`.
- **Thresholds, ranks & separation**: `localEpidemicThreshold_communityOne`,
  `localEpidemicThreshold_communityTwo`, `communityRank_communityOne`,
  `communityRank_communityTwo`, `sortedEpidemicThresholdSet_twoCommunityPartition_zero`,
  `sortedEpidemicThresholdSet_twoCommunityPartition_one`, `globalEpidemicThreshold_lt_communityOne`,
  `twoCommunity_strict_threshold_separation`.
- **Dynamic regime & Remark 2 witnesses**: `twoCommunityInit`,
  `twoCommunity_case1_witness`, `twoCommunity_case2_witness`,
  `aggregateInfectionQuantity_communityTwo_init`,
  `aggregateInfectionQuantity_communityTwo_step_one_pos`, `twoCommunity_simultaneous_pos`.

## Source correspondence

Supports non-vacuity and joint hypothesis satisfiability for all theorems corresponding to
`Dung-Phuc-Eidt2026.tex` Sections 2–4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter
open scoped Matrix

section TwoCommunityWitness

/-- Adjacency predicate on `Fin 5` consisting of the triangle `{0, 1, 2}` (`K₃`), the edge
`{3, 4}` (`K₂`), and the single bridge edge `{2, 3}`. -/
@[expose] def twoCommunityAdj (a b : Fin 5) : Prop :=
  a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))

/-- Decidability instance for the two-community graph adjacency relation `twoCommunityAdj`. -/
instance instDecidableRelTwoCommunityAdj : DecidableRel twoCommunityAdj :=
  fun a b ↦ inferInstanceAs (Decidable
    (a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))))

/-- Concrete 5-vertex two-community network (`K₃` on `{0, 1, 2}` bridged to `K₂` on `{3, 4}`
via `{2, 3}`). -/
@[expose] def twoCommunityGraph : SimpleGraph (Fin 5) where
  Adj := twoCommunityAdj
  symm := ⟨by
    intro a b hab
    rcases hab with ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun _ ha ↦ ha.1 rfl⟩

/-- Decidability instance for `twoCommunityGraph.Adj`. -/
instance instDecidableRelTwoCommunityGraphAdj : DecidableRel twoCommunityGraph.Adj :=
  instDecidableRelTwoCommunityAdj

/-- `twoCommunityGraph` is connected. -/
theorem twoCommunityGraph_connected : twoCommunityGraph.Connected := by
  have h2 : ∀ x : Fin 5, twoCommunityGraph.Reachable 2 x := by
    intro x
    fin_cases x
    · exact Adj.reachable (by decide : twoCommunityGraph.Adj 2 0)
    · exact Adj.reachable (by decide : twoCommunityGraph.Adj 2 1)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide : twoCommunityGraph.Adj 2 3)
    · exact (Adj.reachable (by decide : twoCommunityGraph.Adj 2 3)).trans
        (Adj.reachable (by decide : twoCommunityGraph.Adj 3 4))
  refine ⟨fun a b ↦ (h2 a).symm.trans (h2 b)⟩

/-- First community `C₀ = {0, 1, 2}` (triangle `K₃`) in `twoCommunityGraph`. -/
@[expose] def communityOne : Set (Fin 5) := {0, 1, 2}

/-- Second community `C₁ = {3, 4}` (edge `K₂`) in `twoCommunityGraph`. -/
@[expose] def communityTwo : Set (Fin 5) := {3, 4}

/-- Decidability instance for membership in `communityOne`. -/
instance instDecidablePredCommunityOne : DecidablePred (· ∈ communityOne) :=
  fun x ↦ inferInstanceAs (Decidable (x ∈ ({0, 1, 2} : Set (Fin 5))))

/-- Decidability instance for membership in `communityTwo`. -/
instance instDecidablePredCommunityTwo : DecidablePred (· ∈ communityTwo) :=
  fun x ↦ inferInstanceAs (Decidable (x ∈ ({3, 4} : Set (Fin 5))))

/-- Two-community partition `![{0, 1, 2}, {3, 4}]` of `Fin 5`. -/
@[expose] def twoCommunityPartition : Fin 2 → Set (Fin 5) :=
  ![communityOne, communityTwo]

/-- Decidability instance for membership in each community `twoCommunityPartition g`. -/
instance instDecidablePredTwoCommunityPartition (g : Fin 2) :
    DecidablePred (· ∈ twoCommunityPartition g) :=
  match g with
  | ⟨0, _⟩ => instDecidablePredCommunityOne
  | ⟨1, _⟩ => instDecidablePredCommunityTwo

private def isoCommunityOneCompleteThree :
    (twoCommunityGraph.induce communityOne) ≃g completeGraph (Fin 3) where
  toFun x := ⟨x.1.val, by
    have hx := x.2
    simp only [communityOne, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx <;> simp [hx]⟩
  invFun i := ⟨⟨i.val, by omega⟩, by fin_cases i <;> simp [communityOne]⟩
  left_inv x := by ext; rfl
  right_inv i := by ext; rfl
  map_rel_iff' := by
    intro a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [communityOne, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [twoCommunityGraph, twoCommunityAdj]

private def isoCommunityTwoTopTwo :
    (twoCommunityGraph.induce communityTwo) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun x := ⟨x.1.val - 3, by
    have hx := x.2
    simp only [communityTwo, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx <;> simp [hx]⟩
  invFun i := ⟨⟨i.val + 3, by omega⟩, by fin_cases i <;> simp [communityTwo]⟩
  left_inv x := by
    ext
    have hx := x.2
    simp only [communityTwo, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx <;> simp [hx]
  right_inv i := by
    ext
    fin_cases i <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [communityTwo, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [twoCommunityGraph, twoCommunityAdj]

/-- `twoCommunityPartition` is a valid community partition of `twoCommunityGraph`. -/
theorem twoCommunityGraph_isCommunityPartition :
    IsCommunityPartition twoCommunityGraph twoCommunityPartition := by
  rw [isCommunityPartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hne
    fin_cases g <;> fin_cases h
    · exact absurd rfl hne
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx0 hx1
      fin_cases x <;> simp [twoCommunityPartition, communityOne, communityTwo] at hx0 hx1
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx0 hx1
      fin_cases x <;> simp [twoCommunityPartition, communityOne, communityTwo] at hx0 hx1
    · exact absurd rfl hne
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp [twoCommunityPartition, communityOne]⟩
    · exact ⟨0, by simp [twoCommunityPartition, communityOne]⟩
    · exact ⟨0, by simp [twoCommunityPartition, communityOne]⟩
    · exact ⟨1, by simp [twoCommunityPartition, communityTwo]⟩
    · exact ⟨1, by simp [twoCommunityPartition, communityTwo]⟩
  · intro g
    fin_cases g
    · exact ⟨⟨⟨0, by simp [twoCommunityPartition, communityOne]⟩,
        ⟨1, by simp [twoCommunityPartition, communityOne]⟩, by decide⟩⟩
    · exact ⟨⟨⟨3, by simp [twoCommunityPartition, communityTwo]⟩,
        ⟨4, by simp [twoCommunityPartition, communityTwo]⟩, by decide⟩⟩
  · intro g
    fin_cases g
    · exact isoCommunityOneCompleteThree.connected_iff.mpr connected_top
    · exact isoCommunityTwoTopTwo.connected_iff.mpr connected_top

private lemma localEpidemicThreshold_congr {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : Set V} (h : C₁ = C₂)
    [instF₁ : Fintype C₁] [instD₁ : DecidableRel (G.induce C₁).Adj]
    [instF₂ : Fintype C₂] [instD₂ : DecidableRel (G.induce C₂).Adj] :
    @localEpidemicThreshold V G C₁ instF₁ instD₁ =
      @localEpidemicThreshold V G C₂ instF₂ instD₂ := by
  subst h
  rw [@localEpidemicThreshold_def V G C₁ instF₁ instD₁,
    @localEpidemicThreshold_def V G C₁ instF₂ instD₂,
    @globalEpidemicThreshold_def C₁ instF₁ (G.induce C₁) instD₁,
    @globalEpidemicThreshold_def C₁ instF₂ (G.induce C₁) instD₂]
  exact congrArg Inv.inv
    (@SimpleGraph.Iso.adjSpectralRadius_eq (↑C₁) instF₁ (↑C₁) instF₂
      (G.induce C₁) (G.induce C₁) instD₁ instD₂ SimpleGraph.Iso.refl)

/-- The local epidemic threshold of `communityOne = {0, 1, 2}` (`K₃`) in `twoCommunityGraph`
is `1 / 2`. -/
theorem localEpidemicThreshold_communityOne :
    localEpidemicThreshold twoCommunityGraph communityOne = (1 / 2 : ℝ) := by
  have hspec : (twoCommunityGraph.induce communityOne).adjSpectralRadius = 2 := by
    rw [Iso.adjSpectralRadius_eq isoCommunityOneCompleteThree,
      adjSpectralRadius_completeGraph_fin_three]
  rw [localEpidemicThreshold_def, globalEpidemicThreshold_def, hspec]
  norm_num

/-- The local epidemic threshold of `communityTwo = {3, 4}` (`K₂`) in `twoCommunityGraph`
is `1`. -/
theorem localEpidemicThreshold_communityTwo :
    localEpidemicThreshold twoCommunityGraph communityTwo = 1 := by
  have hspec : (twoCommunityGraph.induce communityTwo).adjSpectralRadius = 1 := by
    rw [Iso.adjSpectralRadius_eq isoCommunityTwoTopTwo, adjSpectralRadius_top_fin_two]
  rw [localEpidemicThreshold_def, globalEpidemicThreshold_def, hspec]
  norm_num

private lemma localEpidemicThreshold_twoCommunityPartition_zero :
    localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 0) = (1 / 2 : ℝ) :=
  (localEpidemicThreshold_congr rfl).trans localEpidemicThreshold_communityOne

private lemma localEpidemicThreshold_twoCommunityPartition_one :
    localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 1) = 1 :=
  (localEpidemicThreshold_congr rfl).trans localEpidemicThreshold_communityTwo

/-- `communityOne` has 1-based ordinal rank `1` in `twoCommunityPartition`. -/
theorem communityRank_communityOne :
    communityRank twoCommunityGraph twoCommunityPartition 0 = 1 := by
  have h01 :
      localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 0) <
        localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 1) := by
    rw [localEpidemicThreshold_twoCommunityPartition_zero,
      localEpidemicThreshold_twoCommunityPartition_one]
    norm_num
  have hrlt := communityRank_lt_of_localEpidemicThreshold_lt
    twoCommunityGraph twoCommunityPartition h01
  have hr0 := communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 0
  have hr1 := communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 1
  simp only [Set.mem_Icc] at hr0 hr1
  omega

/-- `communityTwo` has 1-based ordinal rank `2` in `twoCommunityPartition`. -/
theorem communityRank_communityTwo :
    communityRank twoCommunityGraph twoCommunityPartition 1 = 2 := by
  have h01 :
      localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 0) <
        localEpidemicThreshold twoCommunityGraph (twoCommunityPartition 1) := by
    rw [localEpidemicThreshold_twoCommunityPartition_zero,
      localEpidemicThreshold_twoCommunityPartition_one]
    norm_num
  have hrlt := communityRank_lt_of_localEpidemicThreshold_lt
    twoCommunityGraph twoCommunityPartition h01
  have hr0 := communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 0
  have hr1 := communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 1
  simp only [Set.mem_Icc] at hr0 hr1
  omega

/-- First entry `τ_{(1)}` of `sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition`
is `1 / 2`. -/
theorem sortedEpidemicThresholdSet_twoCommunityPartition_zero :
    sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨0, by norm_num⟩ =
      (1 / 2 : ℝ) := by
  have hsub :=
    sortedEpidemicThresholdSet_communityRank_sub_one twoCommunityGraph twoCommunityPartition 0
  have hidx :
      (⟨communityRank twoCommunityGraph twoCommunityPartition 0 - 1,
          (Nat.sub_lt (communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 0).1
            Nat.one_pos).trans_le
            (communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 0).2⟩ : Fin 2) =
        ⟨0, by norm_num⟩ := by
    ext
    dsimp only
    rw [communityRank_communityOne]
  rw [hidx] at hsub
  rw [hsub]
  exact localEpidemicThreshold_twoCommunityPartition_zero

/-- Second entry `τ_{(2)}` of `sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition`
is `1`. -/
theorem sortedEpidemicThresholdSet_twoCommunityPartition_one :
    sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨1, by norm_num⟩ = 1 := by
  have hsub :=
    sortedEpidemicThresholdSet_communityRank_sub_one twoCommunityGraph twoCommunityPartition 1
  have hidx :
      (⟨communityRank twoCommunityGraph twoCommunityPartition 1 - 1,
          (Nat.sub_lt (communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 1).1
            Nat.one_pos).trans_le
            (communityRank_mem_Icc twoCommunityGraph twoCommunityPartition 1).2⟩ : Fin 2) =
        ⟨1, by norm_num⟩ := by
    ext
    dsimp only
    rw [communityRank_communityTwo]
  rw [hidx] at hsub
  rw [hsub]
  exact localEpidemicThreshold_twoCommunityPartition_one

private def triangleSubgraph : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ a.val < 3 ∧ b.val < 3
  symm := ⟨fun _ _ ⟨hne, ha, hb⟩ ↦ ⟨hne.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ha ↦ ha.1 rfl⟩

private instance instDecidableRelTriangleSubgraphAdj : DecidableRel triangleSubgraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ a.val < 3 ∧ b.val < 3))

private lemma triangleSubgraph_lt_twoCommunityGraph :
    triangleSubgraph < twoCommunityGraph := by
  refine lt_of_le_of_ne (fun _ _ ⟨hne, ha, hb⟩ ↦ ⟨hne, Or.inl ⟨ha, hb⟩⟩) fun heq ↦ ?_
  have hadj : twoCommunityGraph.Adj 2 3 := by decide
  rw [← heq] at hadj
  exact absurd hadj (by decide)

private lemma two_le_triangleSubgraph_adjSpectralRadius :
    (2 : ℝ) ≤ triangleSubgraph.adjSpectralRadius := by
  let c : Fin 5 → ℝ := ![1, 1, 1, 0, 0]
  have hc_ne : c ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num [c] at this
  refine triangleSubgraph.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  have hcc : c ⬝ᵥ c = 3 := by
    simp only [c, dotProduct, Fin.sum_univ_five]
    norm_num
  have hcHc : c ⬝ᵥ (triangleSubgraph.adjMatrix ℝ *ᵥ c) = 6 := by
    simp only [c, Matrix.mulVec, dotProduct, Fin.sum_univ_five, adjMatrix_apply]
    simp only [triangleSubgraph]
    norm_num
  linarith

/-- Strict separation between the global epidemic threshold of `twoCommunityGraph` and the
local epidemic threshold of `communityOne = {0, 1, 2}`:
`globalEpidemicThreshold twoCommunityGraph < localEpidemicThreshold twoCommunityGraph {0, 1, 2}`. -/
theorem globalEpidemicThreshold_lt_communityOne :
    globalEpidemicThreshold twoCommunityGraph <
      localEpidemicThreshold twoCommunityGraph communityOne := by
  have hlt_spec : (2 : ℝ) < twoCommunityGraph.adjSpectralRadius :=
    two_le_triangleSubgraph_adjSpectralRadius.trans_lt
      (twoCommunityGraph_connected.adjSpectralRadius_lt_of_lt_right
        triangleSubgraph_lt_twoCommunityGraph)
  rw [localEpidemicThreshold_communityOne, globalEpidemicThreshold_def]
  have hinv : (twoCommunityGraph.adjSpectralRadius)⁻¹ < (2 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hlt_spec
  linarith

/-- Strict two-community threshold hierarchy on `twoCommunityGraph`:
`τ < τ₀ < τ₁` where `τ₀ = 1 / 2` (`{0, 1, 2}`) and `τ₁ = 1` (`{3, 4}`). -/
theorem twoCommunity_strict_threshold_separation :
    globalEpidemicThreshold twoCommunityGraph <
        localEpidemicThreshold twoCommunityGraph communityOne ∧
      localEpidemicThreshold twoCommunityGraph communityOne <
        localEpidemicThreshold twoCommunityGraph communityTwo := by
  refine ⟨globalEpidemicThreshold_lt_communityOne, ?_⟩
  rw [localEpidemicThreshold_communityOne, localEpidemicThreshold_communityTwo]
  norm_num

/-- Initial infection vector supported on `communityOne = {0, 1, 2}` with value `1 / 2` on
`{0, 1, 2}` and `0` on `communityTwo = {3, 4}`. -/
noncomputable def twoCommunityInit : Fin 5 → ℝ :=
  fun i ↦ if i.val < 3 then (1 / 2 : ℝ) else 0

private lemma twoCommunityInit_mem_Icc (j : Fin 5) :
    twoCommunityInit j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [twoCommunityInit]
  split_ifs <;> constructor <;> norm_num

private lemma twoCommunityInit_seed : ∃ s : Fin 5, 0 < twoCommunityInit s :=
  ⟨2, by simp [twoCommunityInit]⟩

/-- Sub-threshold satisfiability witness on `twoCommunityGraph`: choosing `δ = 1 / 2` and
`β = (95 / 100) * τ * (1 / 2)` yields `0 < β < 1`, `β / δ = 0.95 τ`, and `Q_g(t) → 0` for
every community `g`. -/
theorem twoCommunity_case1_witness :
    ∃ β δ : ℝ, 0 < β ∧ β < 1 ∧ 0 < δ ∧ δ < 1 ∧
      effectiveSpreadingRate β δ = (95 / 100 : ℝ) * globalEpidemicThreshold twoCommunityGraph ∧
      ∀ (g : Fin 2), Tendsto (fun t ↦ aggregateInfectionQuantity (twoCommunityPartition g)
        (sisTrajectory twoCommunityGraph β δ twoCommunityInit t)) atTop (nhds 0) := by
  let δ : ℝ := (1 / 2 : ℝ)
  let β : ℝ := (95 / 100 : ℝ) * globalEpidemicThreshold twoCommunityGraph * δ
  have hrate : effectiveSpreadingRate β δ =
      (95 / 100 : ℝ) * globalEpidemicThreshold twoCommunityGraph := by
    rw [effectiveSpreadingRate_def]
    simp only [β, δ]
    ring
  obtain ⟨hβ₀, _, hβ₁, _⟩ :=
    case1_rate_bounds twoCommunityGraph_connected (by norm_num : (0 : ℝ) < δ)
      (by norm_num : δ ≤ 1) hrate
  refine ⟨β, δ, hβ₀, hβ₁, by norm_num, by norm_num, hrate, fun g ↦ ?_⟩
  exact tendsto_aggregateInfectionQuantity_zero_case1 twoCommunityGraph_connected
    (by norm_num : (0 : ℝ) < δ) (by norm_num : δ ≤ 1) hrate
    (twoCommunityPartition g) twoCommunityInit_mem_Icc

/-- Midpoint satisfiability witness on `twoCommunityGraph`: with `β = 3 / 8` and `δ = 1 / 2`, we
have `β / δ = 3 / 4 = (τ_min + τ_max) / 2` and `Q_g(t) → Q_g(p*) > 0` for both communities
`g ∈ {0, 1}`. -/
theorem twoCommunity_case2_witness (g : Fin 2) :
    effectiveSpreadingRate (3 / 8) (1 / 2) =
        (sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨0, by norm_num⟩ +
          sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨1, by norm_num⟩) / 2 ∧
      0 < aggregateInfectionQuantity (twoCommunityPartition g)
        (sisEndemicEquilibrium twoCommunityGraph (3 / 8) (1 / 2)) ∧
      Tendsto (fun t ↦ aggregateInfectionQuantity (twoCommunityPartition g)
        (sisTrajectory twoCommunityGraph (3 / 8) (1 / 2) twoCommunityInit t))
        atTop (nhds (aggregateInfectionQuantity (twoCommunityPartition g)
          (sisEndemicEquilibrium twoCommunityGraph (3 / 8) (1 / 2)))) := by
  have hsep :
      sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨0, by norm_num⟩ <
        sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨1, by norm_num⟩ := by
    rw [sortedEpidemicThresholdSet_twoCommunityPartition_zero,
      sortedEpidemicThresholdSet_twoCommunityPartition_one]
    norm_num
  have hrate :
      effectiveSpreadingRate (3 / 8) (1 / 2) =
        (sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition ⟨0, by norm_num⟩ +
          sortedEpidemicThresholdSet twoCommunityGraph twoCommunityPartition
            ⟨1, by norm_num⟩) / 2 := by
    rw [effectiveSpreadingRate_def, sortedEpidemicThresholdSet_twoCommunityPartition_zero,
      sortedEpidemicThresholdSet_twoCommunityPartition_one]
    norm_num
  obtain ⟨hpos, hlim⟩ := tendsto_aggregateInfectionQuantity_pos_case2
    twoCommunityGraph twoCommunityGraph_connected (by norm_num) twoCommunityPartition
    twoCommunityGraph_isCommunityPartition (by norm_num) (by norm_num) hsep hrate g
    twoCommunityInit_mem_Icc twoCommunityInit_seed
  exact ⟨hrate, hpos, hlim⟩

/-- Initially `communityTwo = {3, 4}` has zero aggregate infection (`Q₁(0) = 0`). -/
theorem aggregateInfectionQuantity_communityTwo_init :
    aggregateInfectionQuantity communityTwo twoCommunityInit = 0 := by
  rw [aggregateInfectionQuantity_eq_zero_iff]
  · intro i
    rcases i with ⟨i, hi⟩
    simp only [communityTwo, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> simp [twoCommunityInit]
  · intro i
    exact (twoCommunityInit_mem_Icc i).1

/-- Concrete one-step bridge propagation: after a single time step (`t = 1`) with `β = 1 / 2` and
`δ = 1 / 2`, infection crosses `{2, 3}` so `Q₁(1) > 0` in `communityTwo = {3, 4}`. -/
theorem aggregateInfectionQuantity_communityTwo_step_one_pos :
    0 < aggregateInfectionQuantity communityTwo
      (sisTrajectory twoCommunityGraph (1 / 2) (1 / 2) twoCommunityInit 1) := by
  have h2_pos : 0 < twoCommunityInit 2 := by simp [twoCommunityInit]
  have h23 : twoCommunityGraph.Adj 2 3 := by decide
  have h3_pos : 0 < sisTrajectory twoCommunityGraph (1 / 2) (1 / 2) twoCommunityInit 1 3 := by
    rw [sisTrajectory_succ, sisTrajectory_zero]
    exact sisStep_pos_of_adj twoCommunityGraph (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) twoCommunityInit_mem_Icc h23 h2_pos
  rw [aggregateInfectionQuantity_def]
  let c3 : communityTwo := ⟨3, by simp [communityTwo]⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset communityTwo),
      0 ≤ sisTrajectory twoCommunityGraph (1 / 2) (1 / 2) twoCommunityInit 1 i.1 := fun i _ ↦
    (sisTrajectory_mem_Icc twoCommunityGraph (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) twoCommunityInit_mem_Icc 1 i.1).1
  exact h3_pos.trans_le (Finset.single_le_sum hnonneg (Finset.mem_univ c3))

/-- Concrete simultaneous all-community positivity on `twoCommunityGraph` at `β = 3 / 8`,
`δ = 1 / 2` starting from `twoCommunityInit`. -/
theorem twoCommunity_simultaneous_pos :
    ∃ T : ℕ, ∀ t ≥ T, ∀ g : Fin 2,
      0 < aggregateInfectionQuantity (twoCommunityPartition g)
        (sisTrajectory twoCommunityGraph (3 / 8) (1 / 2) twoCommunityInit t) :=
  exists_time_forall_aggregateInfectionQuantity_pos twoCommunityGraph twoCommunityGraph_connected
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) twoCommunityInit_mem_Icc
    twoCommunityInit_seed twoCommunityPartition twoCommunityGraph_isCommunityPartition

end TwoCommunityWitness

end Papers.arxiv_2607_14048
