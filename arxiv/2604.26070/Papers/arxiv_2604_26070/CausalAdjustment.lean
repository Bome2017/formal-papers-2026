module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Wendland, Nicolas Freitag, Maik
   Kschischo, "Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time",
   arXiv:2604.26070 (v3), https://arxiv.org/abs/2604.26070. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26070.StateSpaceObservability
public import Papers.arxiv_2604_26070.ConditionalFrontDoor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Step Temporal DTR Identification and Continuous-Time Causal Adjustment

This module proves the multi-step temporal conditional front-door admissibility theorem, the
continuous-time and discrete-time state-space causal adjustment identities under hidden
confounding and dynamic treatment regimes, and the deterministic Neural ODE Dirac reduction and
observable collapse under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.26070».multiStepDTRAdj`,
  `Papers.«arxiv-2604.26070».multiStepDTRDigraph`,
  `Papers.«arxiv-2604.26070».isAcyclic_multiStepDTRDigraph`,
  `Papers.«arxiv-2604.26070».isConditionalFrontDoorSet_multiStepDTRDigraph`,
  `Papers.«arxiv-2604.26070».isConditionalFrontDoorSet_multiStepDTRDigraph_oneStep`
- `Papers.«arxiv-2604.26070».stateSpaceCausalForecast`,
  `Papers.«arxiv-2604.26070».causalAdjustment_eq_condFrontdoor_latent`,
  `Papers.«arxiv-2604.26070».causalAdjustment_discreteHistory_eq`,
  `Papers.«arxiv-2604.26070».causalAdjustment_continuousTime_eq`
- `Papers.«arxiv-2604.26070».deterministicOdeFlow`,
  `Papers.«arxiv-2604.26070».controlledTrajectory_eq_deterministicOdeFlow`,
  `Papers.«arxiv-2604.26070».stateSpaceCausalForecast_diracFlow`,
  `Papers.«arxiv-2604.26070».stateSpaceCausalForecast_diracFiltering_diracFlow`,
  `Papers.«arxiv-2604.26070».stateSpaceCausalForecast_controlledOde_collapse`

## Source correspondence

Corresponds to `arXiv:2604.26070v3`:
- Section 4.1, Theorem 4.3 (`\label{thm:obsid}`), Equation `\eqref{eq:outcome_ident}`:
  `stateSpaceCausalForecast`, `causalAdjustment_eq_condFrontdoor_latent`,
  `causalAdjustment_continuousTime_eq`.
- Section 4.1.1 and Appendix A.1 (`\label{secapp:ident_derivation}`), Equation
  `\eqref{eq:discrete_time_adjust}`: `multiStepDTRAdj`, `multiStepDTRDigraph`,
  `isAcyclic_multiStepDTRDigraph`, `isConditionalFrontDoorSet_multiStepDTRDigraph` (requiring
  `isDTR = false ∨ L ≤ 1` because intermediate outcomes `Y_{t_l}` open collider/backdoor paths
  under DTRs when `L ≥ 2`), `causalAdjustment_discreteHistory_eq`.
- Deterministic ODE Dirac transition `p(z_{t+s} | a_{[t,t+s)}, z_t) = δ(z_{t+s} - z_t - ∫ f dτ)`
  and observable filtering collapse: `deterministicOdeFlow`,
  `controlledTrajectory_eq_deterministicOdeFlow`, `stateSpaceCausalForecast_diracFlow`,
  `stateSpaceCausalForecast_diracFiltering_diracFlow`,
  `stateSpaceCausalForecast_controlledOde_collapse`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2604_26070

/-! ### 1. Multi-step temporal DTR causal DAG and conditional front-door admissibility -/

section MultiStepTemporalDTR

/-- Directed adjacency relation for the multi-step temporal state-space causal DAG on
`Fin (K + L + 1) × TemporalVar`, with optional dynamic treatment regime (DTR) feedback arcs
when `isDTR = true`. -/
@[expose] def multiStepDTRAdj (K L : ℕ) (isDTR : Bool)
    (u v : Fin (K + L + 1) × TemporalVar) : Prop :=
  (v.1.1 = u.1.1 + 1 ∧ u.2 = .eps ∧ v.2 = .eps) ∨
  (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .trt) ∨
  (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .out) ∨
  (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .trt) ∨
  (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .state) ∨
  (v.1.1 = u.1.1 + 1 ∧ u.2 = .state ∧ v.2 = .state) ∨
  (v.1 = u.1 ∧ u.2 = .state ∧ v.2 = .out) ∨
  (isDTR = true ∧ u.1.1 ≤ v.1.1 ∧ u.2 = .out ∧ v.2 = .trt) ∨
  (isDTR = true ∧ u.1.1 < v.1.1 ∧ u.2 = .trt ∧ v.2 = .trt)

/-- Definitional equation for `multiStepDTRAdj`. -/
theorem multiStepDTRAdj_def (K L : ℕ) (isDTR : Bool) (u v : Fin (K + L + 1) × TemporalVar) :
    multiStepDTRAdj K L isDTR u v =
      ((v.1.1 = u.1.1 + 1 ∧ u.2 = .eps ∧ v.2 = .eps) ∨
       (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .trt) ∨
       (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .out) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .trt) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .state) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .state ∧ v.2 = .state) ∨
       (v.1 = u.1 ∧ u.2 = .state ∧ v.2 = .out) ∨
       (isDTR = true ∧ u.1.1 ≤ v.1.1 ∧ u.2 = .out ∧ v.2 = .trt) ∨
       (isDTR = true ∧ u.1.1 < v.1.1 ∧ u.2 = .trt ∧ v.2 = .trt)) := rfl

/-- Simplification characterization for `multiStepDTRAdj`. -/
@[simp]
theorem multiStepDTRAdj_iff {K L : ℕ} {isDTR : Bool} {u v : Fin (K + L + 1) × TemporalVar} :
    multiStepDTRAdj K L isDTR u v ↔
      ((v.1.1 = u.1.1 + 1 ∧ u.2 = .eps ∧ v.2 = .eps) ∨
       (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .trt) ∨
       (v.1 = u.1 ∧ u.2 = .eps ∧ v.2 = .out) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .trt) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .trt ∧ v.2 = .state) ∨
       (v.1.1 = u.1.1 + 1 ∧ u.2 = .state ∧ v.2 = .state) ∨
       (v.1 = u.1 ∧ u.2 = .state ∧ v.2 = .out) ∨
       (isDTR = true ∧ u.1.1 ≤ v.1.1 ∧ u.2 = .out ∧ v.2 = .trt) ∨
       (isDTR = true ∧ u.1.1 < v.1.1 ∧ u.2 = .trt ∧ v.2 = .trt)) := .rfl

/-- Multi-step temporal state-space causal digraph on `Fin (K + L + 1) × TemporalVar` across `K`
historical steps `0, ..., K` and `L` forecast steps `K + 1, ..., K + L`. -/
@[expose] def multiStepDTRDigraph (K L : ℕ) (isDTR : Bool) :
    Digraph (Fin (K + L + 1) × TemporalVar) where
  Adj u v := multiStepDTRAdj K L isDTR u v

/-- Definitional equation for `multiStepDTRDigraph`. -/
theorem multiStepDTRDigraph_def (K L : ℕ) (isDTR : Bool) :
    multiStepDTRDigraph K L isDTR = ⟨fun u v ↦ multiStepDTRAdj K L isDTR u v⟩ := rfl

/-- Adjacency characterization in `multiStepDTRDigraph K L isDTR`. -/
@[simp]
theorem multiStepDTRDigraph_adj (K L : ℕ) (isDTR : Bool) (u v : Fin (K + L + 1) × TemporalVar) :
    (multiStepDTRDigraph K L isDTR).Adj u v ↔ multiStepDTRAdj K L isDTR u v := .rfl

private def multiStepRoleRank : TemporalVar → ℕ
  | .eps => 0
  | .state => 1
  | .out => 2
  | .trt => 3

private def multiStepNodeRank {K L : ℕ} (p : Fin (K + L + 1) × TemporalVar) : ℕ :=
  p.1.val * 4 + multiStepRoleRank p.2

private lemma multiStepDTRAdj_rank_lt {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (h : multiStepDTRAdj K L isDTR u v) :
    multiStepNodeRank u < multiStepNodeRank v := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]; omega
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h1, h2, h3]
  · simp [multiStepNodeRank, multiStepRoleRank, h2, h3]; omega
  · simp [multiStepNodeRank, multiStepRoleRank, h2, h3]; omega

private lemma multiStepDTRDigraph_transGen_rank_lt {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar}
    (h : Relation.TransGen (multiStepDTRDigraph K L isDTR).Adj u v) :
    multiStepNodeRank u < multiStepNodeRank v := by
  induction h with
  | single hadj => exact multiStepDTRAdj_rank_lt hadj
  | tail _ hadj ih => exact ih.trans (multiStepDTRAdj_rank_lt hadj)

/-- The multi-step temporal causal digraph `multiStepDTRDigraph K L isDTR` is acyclic for every
grid partition `(K, L)` and both DTR modes `isDTR : Bool`. -/
theorem isAcyclic_multiStepDTRDigraph (K L : ℕ) (isDTR : Bool) :
    (multiStepDTRDigraph K L isDTR).IsAcyclic :=
  fun v hv ↦ Nat.lt_irrefl (multiStepNodeRank v) (multiStepDTRDigraph_transGen_rank_lt hv)

private lemma multiStepDTRAdj_slice_le {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (h : multiStepDTRAdj K L isDTR u v) :
    u.1.1 ≤ v.1.1 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
    ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
  · omega
  · simp [h1]
  · simp [h1]
  · omega
  · omega
  · omega
  · simp [h1]
  · exact h1
  · exact le_of_lt h1

private lemma multiStepDTRAdj_from_state {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (hu : u.2 = .state)
    (h : multiStepDTRAdj K L isDTR u v) :
    (v.1.1 = u.1.1 + 1 ∧ v.2 = .state) ∨ (v.1 = u.1 ∧ v.2 = .out) := by
  rcases h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ |
    ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩
  all_goals simp_all

private lemma multiStepDTRAdj_to_state {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (hv : v.2 = .state)
    (h : multiStepDTRAdj K L isDTR u v) :
    v.1.1 = u.1.1 + 1 ∧ (u.2 = .trt ∨ u.2 = .state) := by
  rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ |
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, _, h3⟩
  all_goals simp_all

private lemma multiStepDTRAdj_from_out {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (hu : u.2 = .out)
    (h : multiStepDTRAdj K L isDTR u v) :
    isDTR = true ∧ u.1.1 ≤ v.1.1 ∧ v.2 = .trt := by
  rcases h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ |
    ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h0, h1, _, h3⟩ | ⟨_, _, h2, _⟩
  all_goals simp_all

private lemma multiStepDTRAdj_to_out {K L : ℕ} {isDTR : Bool}
    {u v : Fin (K + L + 1) × TemporalVar} (hv : v.2 = .out)
    (h : multiStepDTRAdj K L isDTR u v) :
    v.1 = u.1 ∧ (u.2 = .eps ∨ u.2 = .state) := by
  rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ |
    ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, _, h3⟩
  all_goals simp_all

private def multiStepReachInvar (K L : ℕ) (p : Fin (K + L + 1) × TemporalVar) : Prop :=
  (p.2 = .trt ∧ K ≤ p.1.1) ∨
  (p.2 = .state ∧ K < p.1.1 ∧ p.1.1 < K + L) ∨
  (p.2 = .out ∧ K < p.1.1 ∧ p.1.1 < K + L)

private lemma multiStepReachInvar_step {K L : ℕ} {isDTR : Bool}
    {b c : Fin (K + L + 1) × TemporalVar}
    (hb : multiStepReachInvar K L b) (hcM : c ≠ (⟨K + L, by omega⟩, .state))
    (hadj : multiStepDTRAdj K L isDTR b c) :
    multiStepReachInvar K L c := by
  have hc_le : c.1.1 ≤ K + L := Nat.lt_succ_iff.mp c.1.2
  rcases hb with ⟨hb_trt, hbK⟩ | ⟨hb_st, hbK, hbKL⟩ | ⟨hb_out, hbK, hbKL⟩
  · rcases hadj with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ |
      ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, h1, _, h3⟩
    all_goals try (simp [hb_trt] at h2)
    · exact .inl ⟨h3, by omega⟩
    · have hne : c.1.1 ≠ K + L := fun heq ↦ hcM (Prod.ext (Fin.ext heq) h3)
      exact .inr (.inl ⟨h3, by omega, by omega⟩)
    · exact .inl ⟨h3, by omega⟩
  · rcases multiStepDTRAdj_from_state hb_st hadj with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have hne : c.1.1 ≠ K + L := fun heq ↦ hcM (Prod.ext (Fin.ext heq) h3)
      exact .inr (.inl ⟨h3, by omega, by omega⟩)
    · have hval : c.1.1 = b.1.1 := congr_arg Fin.val h1
      exact .inr (.inr ⟨h3, by omega, by omega⟩)
  · obtain ⟨_, h1, h3⟩ := multiStepDTRAdj_from_out hb_out hadj
    exact .inl ⟨h3, by omega⟩

private lemma multiStep_ancOne_bound {K L : ℕ} {isDTR : Bool} (hL1 : 1 ≤ L)
    {u : Fin (K + L + 1) × TemporalVar}
    (hu : u ∈ ((multiStepDTRDigraph K L isDTR).deleteOutEdges
        {p | ∃ l : Fin (K + L + 1), K ≤ l.1 ∧ l.1 < K + L ∧ p = (l, .trt)}).ancestorSet
      ({p | ∃ l : Fin (K + L + 1), K ≤ l.1 ∧ l.1 < K + L ∧ p = (l, .trt)} ∪
       {(⟨K + L, by omega⟩, .state)} ∪
       ({(⟨K, by omega⟩, .state), (⟨K, by omega⟩, .out)} ∪
         {p | ∃ k : Fin (K + L + 1), k.1 < K ∧ (p = (k, .trt) ∨ p = (k, .out))}))) :
    u.1.1 < K + L ∨ u.2 = .state := by
  rcases hu with ⟨s, hs, hus⟩
  have hs' : s.1.1 < K + L ∨ s.2 = .state := by
    rcases hs with (⟨l, _, hlKL, rfl⟩ | hsM) | (hsW₁ | ⟨k, hkK, rfl | rfl⟩)
    · exact .inl hlKL
    · rw [Set.mem_singleton_iff] at hsM
      exact .inr (by simp [hsM])
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsW₁
      rcases hsW₁ with rfl | rfl
      · exact .inr rfl
      · exact .inl (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
  induction hus using Relation.ReflTransGen.head_induction_on with
  | refl => exact hs'
  | @head a b hab _ ih =>
    rw [Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hab
    have hle := multiStepDTRAdj_slice_le hab.2
    rcases ih with hb | hb
    · exact .inl (lt_of_le_of_lt hle hb)
    · obtain ⟨h1, _⟩ := multiStepDTRAdj_to_state hb hab.2
      exact .inl (by omega)

private lemma multiStep_ancTwo_no_out {K L : ℕ} {isDTR : Bool}
    (hDTR : isDTR = false) {u : Fin (K + L + 1) × TemporalVar}
    (hu : u ∈ ((multiStepDTRDigraph K L isDTR).deleteOutEdges
        {(⟨K + L, by omega⟩, .state)}).ancestorSet
      ({(⟨K + L, by omega⟩, .state)} ∪ {(⟨K + L, by omega⟩, .out)} ∪
       ({p | ∃ l : Fin (K + L + 1), K ≤ l.1 ∧ l.1 < K + L ∧ p = (l, .trt)} ∪
        ({(⟨K, by omega⟩, .state), (⟨K, by omega⟩, .out)} ∪
          {p | ∃ k : Fin (K + L + 1), k.1 < K ∧ (p = (k, .trt) ∨ p = (k, .out))})))) :
    u.1.1 ≤ K ∨ u = (⟨K + L, by omega⟩, .out) ∨ u.2 ≠ .out := by
  rcases hu with ⟨s, hs, hus⟩
  have hs' : s.1.1 ≤ K ∨ s = (⟨K + L, by omega⟩, .out) ∨ s.2 ≠ .out := by
    rcases hs with (hsM | hsY) | (⟨l, _, _, rfl⟩ | (hsW₁ | ⟨k, hkK, rfl | rfl⟩))
    · rw [Set.mem_singleton_iff] at hsM
      exact .inr (.inr (by simp [hsM]))
    · rw [Set.mem_singleton_iff] at hsY
      exact .inr (.inl hsY)
    · exact .inr (.inr (by simp))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsW₁
      rcases hsW₁ with rfl | rfl <;> exact .inl (by simp)
    · exact .inl (le_of_lt hkK)
    · exact .inl (le_of_lt hkK)
  induction hus using Relation.ReflTransGen.head_induction_on with
  | refl => exact hs'
  | @head a b hab _ ih =>
    rw [Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hab
    have hle := multiStepDTRAdj_slice_le hab.2
    rcases ih with hb | hb | hb
    · exact .inl (le_trans hle hb)
    · subst hb
      obtain ⟨_, h2⟩ := multiStepDTRAdj_to_out rfl hab.2
      rcases h2 with h2 | h2 <;> exact .inr (.inr (by simp [h2]))
    · by_cases ha : a.2 = .out
      · obtain ⟨h0, _⟩ := multiStepDTRAdj_from_out ha hab.2
        simp [hDTR] at h0
      · exact .inr (.inr ha)

/-- **Multi-step temporal conditional front-door admissibility**: in `multiStepDTRDigraph K L isDTR`
(for arbitrary horizon `K, L` when `isDTR = false`, and for one-step forecast horizon `L ≤ 1`
with arbitrary history partition `K` when `isDTR = true`), the future latent state
`M = {(K + L, .state)}` satisfies `IsConditionalFrontDoorSet` relative to the future treatment
sequence `A = {(l, .trt) | K ≤ l < K + L}` and target outcome `Y = {(K + L, .out)}` given the
historical state and observation set
`W = {(K, .state), (K, .out)} ∪ {(k, .trt), (k, .out) | k < K}`.

The hypothesis `hL : isDTR = false ∨ L ≤ 1` is necessary because when `isDTR = true` and `L ≥ 2`,
intermediate future outcomes `Y_{t_l}` (`K < l < K + L`) are not in `W` yet feed into future
treatments `A_{t_l} ∈ A`, opening backdoor and collider paths. -/
theorem isConditionalFrontDoorSet_multiStepDTRDigraph (K L : ℕ) (isDTR : Bool)
    (hL : isDTR = false ∨ L ≤ 1) :
    IsConditionalFrontDoorSet (multiStepDTRDigraph K L isDTR)
      {p | ∃ l : Fin (K + L + 1), K ≤ l.1 ∧ l.1 < K + L ∧ p = (l, .trt)}
      {(⟨K + L, by omega⟩, .out)}
      {(⟨K + L, by omega⟩, .state)}
      ({(⟨K, by omega⟩, .state), (⟨K, by omega⟩, .out)} ∪
        {p | ∃ k : Fin (K + L + 1), k.1 < K ∧ (p = (k, .trt) ∨ p = (k, .out))}) := by
  let idxK : Fin (K + L + 1) := ⟨K, by omega⟩
  let idxKL : Fin (K + L + 1) := ⟨K + L, by omega⟩
  let A : Set (Fin (K + L + 1) × TemporalVar) :=
    {p | ∃ l : Fin (K + L + 1), K ≤ l.1 ∧ l.1 < K + L ∧ p = (l, .trt)}
  let Y : Set (Fin (K + L + 1) × TemporalVar) := {(idxKL, .out)}
  let M : Set (Fin (K + L + 1) × TemporalVar) := {(idxKL, .state)}
  let W : Set (Fin (K + L + 1) × TemporalVar) :=
    {(idxK, .state), (idxK, .out)} ∪
      {p | ∃ k : Fin (K + L + 1), k.1 < K ∧ (p = (k, .trt) ∨ p = (k, .out))}
  refine ⟨?_, ?_, ?_⟩
  · intro a ha y hy hp
    rcases ha with ⟨l, hlK, _, rfl⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hreach : ∀ {z : Fin (K + L + 1) × TemporalVar},
        DirectedPathAvoids (multiStepDTRDigraph K L isDTR) M (l, .trt) z →
          multiStepReachInvar K L z := by
      intro z hz
      induction hz with
      | refl => exact .inl ⟨rfl, hlK⟩
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨_, hcM, hadj⟩
        rw [Set.mem_singleton_iff] at hcM
        rw [multiStepDTRDigraph_adj] at hadj
        exact multiStepReachInvar_step ih hcM hadj
    rcases hreach hp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h2⟩
    · simp at h1
    · simp at h1
    · simp at h2
  · rw [Digraph.isDSeparated_iff_isMoralSeparated]
    intro x hx y hy hxA hyA p
    rcases hx with ⟨l, hlK, hlKL, rfl⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hL1 : 1 ≤ L := by omega
    let D₁ := (multiStepDTRDigraph K L isDTR).deleteOutEdges A
    let Anc₁ := D₁.ancestorSet (A ∪ M ∪ W)
    have hstep : ∀ u v : Anc₁, (D₁.induce Anc₁).moralGraph.Adj u v →
        (v.1.2 = .state ∧ K < v.1.1.1) →
        (u.1 ∈ W ∨ (u.1.2 = .state ∧ K < u.1.1.1)) := by
      intro u v hadj ⟨hv_st, hvK⟩
      have hu_bound := multiStep_ancOne_bound hL1 u.2
      rcases hadj with ⟨_, hadj₁ | hadj₂ | ⟨c, hc₁, hc₂⟩⟩
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hadj₁
        obtain ⟨h1, h2 | h2⟩ := multiStepDTRAdj_to_state hv_st hadj₁.2
        · exfalso
          apply hadj₁.1
          exact ⟨u.1.1, by omega, by omega, Prod.ext rfl h2⟩
        · by_cases huK : u.1.1.1 = K
          · left
            apply Set.mem_union_left
            rw [Set.mem_insert_iff]
            exact .inl (Prod.ext (Fin.ext huK) h2)
          · exact .inr ⟨h2, by omega⟩
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hadj₂
        rcases multiStepDTRAdj_from_state hv_st hadj₂.2 with ⟨h1, h3⟩ | ⟨h1, h3⟩
        · exact .inr ⟨h3, by omega⟩
        · rcases hu_bound with huKL | hu_st
          · rcases hL with hDTR | hL_le
            · exfalso
              rcases u.2 with ⟨s, hs, hus⟩
              have hne : u.1 ≠ s := by
                intro heq
                rw [← heq] at hs
                rcases hs with (⟨m, _, _, hm⟩ | hsM) | (hsW₁ | ⟨k, hkK, hk | hk⟩)
                · have htr : u.1.2 = .trt := congr_arg Prod.snd hm
                  simp [h3] at htr
                · rw [Set.mem_singleton_iff] at hsM
                  have hst : u.1.2 = .state := congr_arg Prod.snd hsM
                  simp [h3] at hst
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsW₁
                  rcases hsW₁ with hm | hm
                  · have hst : u.1.2 = .state := congr_arg Prod.snd hm
                    simp [h3] at hst
                  · have hval : u.1.1.1 = K := congr_arg Fin.val (congr_arg Prod.fst hm)
                    omega
                · have htr : u.1.2 = .trt := congr_arg Prod.snd hk
                  simp [h3] at htr
                · have hval : u.1.1.1 = k.1 := congr_arg Fin.val (congr_arg Prod.fst hk)
                  omega
              rcases Relation.ReflTransGen.cases_head hus with rfl | ⟨w, hw, _⟩
              · exact hne rfl
              · rw [Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hw
                obtain ⟨h0, _⟩ := multiStepDTRAdj_from_out h3 hw.2
                simp [hDTR] at h0
            · omega
          · simp [h3] at hu_st
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hc₁ hc₂
        have hc_bound := multiStep_ancOne_bound hL1 c.2
        rcases multiStepDTRAdj_from_state hv_st hc₂.2 with ⟨_, h3⟩ | ⟨h1, h3⟩
        · obtain ⟨h1', h2' | h2'⟩ := multiStepDTRAdj_to_state h3 hc₁.2
          · exfalso
            apply hc₁.1
            exact ⟨u.1.1, by omega, by omega, Prod.ext rfl h2'⟩
          · by_cases huK : u.1.1.1 = K
            · left
              apply Set.mem_union_left
              rw [Set.mem_insert_iff]
              exact .inl (Prod.ext (Fin.ext huK) h2')
            · exact .inr ⟨h2', by omega⟩
        · rcases hc_bound with hcKL | hc_st
          · rcases hL with hDTR | hL_le
            · exfalso
              rcases c.2 with ⟨s, hs, hcs⟩
              have hne : c.1 ≠ s := by
                intro heq
                rw [← heq] at hs
                rcases hs with (⟨m, _, _, hm⟩ | hsM) | (hsW₁ | ⟨k, hkK, hk | hk⟩)
                · have htr : c.1.2 = .trt := congr_arg Prod.snd hm
                  simp [h3] at htr
                · rw [Set.mem_singleton_iff] at hsM
                  have hst : c.1.2 = .state := congr_arg Prod.snd hsM
                  simp [h3] at hst
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsW₁
                  rcases hsW₁ with hm | hm
                  · have hst : c.1.2 = .state := congr_arg Prod.snd hm
                    simp [h3] at hst
                  · have hval : c.1.1.1 = K := congr_arg Fin.val (congr_arg Prod.fst hm)
                    omega
                · have htr : c.1.2 = .trt := congr_arg Prod.snd hk
                  simp [h3] at htr
                · have hval : c.1.1.1 = k.1 := congr_arg Fin.val (congr_arg Prod.fst hk)
                  omega
              rcases Relation.ReflTransGen.cases_head hcs with rfl | ⟨w, hw, _⟩
              · exact hne rfl
              · rw [Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hw
                obtain ⟨h0, _⟩ := multiStepDTRAdj_from_out h3 hw.2
                simp [hDTR] at h0
            · omega
          · simp [h3] at hc_st
    have hwalk : ∀ {a b : Anc₁} (q : (D₁.induce Anc₁).moralGraph.Walk a b),
        (b.1.2 = .state ∧ K < b.1.1.1) →
        (∃ v ∈ q.support, (v : Fin (K + L + 1) × TemporalVar) ∈ W) ∨
        (a.1.2 = .state ∧ K < a.1.1.1) := by
      intro a b q hb
      induction q with
      | nil => exact .inr hb
      | @cons u v w hadj rest ih =>
        rcases ih hb with ⟨z, hz_mem, hzW⟩ | hv
        · exact .inl ⟨z, List.mem_cons_of_mem _ hz_mem, hzW⟩
        · rcases hstep u v hadj hv with huW | hu
          · exact .inl ⟨u, List.mem_cons_self, huW⟩
          · exact .inr hu
    rcases hwalk p ⟨rfl, by simp; omega⟩ with hW | hstart
    · exact hW
    · simp at hstart
  · rw [Digraph.isDSeparated_iff_isMoralSeparated]
    intro x hx y hy hxA hyA p
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨⟨(idxKL, .out), hyA⟩, p.end_mem_support, ?_⟩
      apply Set.mem_union_right
      apply Set.mem_union_left
      simp [idxKL]
    · let D₂ := (multiStepDTRDigraph K L isDTR).deleteOutEdges M
      let Anc₂ := D₂.ancestorSet (M ∪ Y ∪ (A ∪ W))
      have hstep : ∀ u v : Anc₂, (D₂.induce Anc₂).moralGraph.Adj u v →
          (u.1.2 = .state ∧ K < u.1.1.1) →
          (v.1 ∈ A ∪ W ∨ (v.1.2 = .state ∧ K < v.1.1.1)) := by
        intro u v hadj ⟨hu_st, huK⟩
        rcases hadj with ⟨_, hadj₁ | hadj₂ | ⟨c, hc₁, hc₂⟩⟩
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hadj₁
          rcases multiStepDTRAdj_from_state hu_st hadj₁.2 with ⟨h1, h3⟩ | ⟨h1, h3⟩
          · exact .inr ⟨h3, by omega⟩
          · rcases hL with hDTR | hL_le
            · exfalso
              rcases multiStep_ancTwo_no_out hDTR v.2 with hvK | hvY | hv_out'
              · omega
              · apply hadj₁.1
                rw [Set.mem_singleton_iff]
                have hvKL : v.1.1 = idxKL := congr_arg Prod.fst hvY
                exact Prod.ext (by rw [← h1, hvKL]) hu_st
              · exact hv_out' h3
            · have hu_ne_KL : u.1.1.1 ≠ K + L := fun heq ↦
                hadj₁.1 (Set.mem_singleton_iff.mpr (Prod.ext (Fin.ext heq) hu_st))
              have hv_le : v.1.1.1 ≤ K + L := Nat.lt_succ_iff.mp v.1.1.2
              rw [h1] at hv_le
              omega
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hadj₂
          obtain ⟨h1, h2 | h2⟩ := multiStepDTRAdj_to_state hu_st hadj₂.2
          · left
            apply Set.mem_union_left
            exact ⟨v.1.1, by omega, by omega, Prod.ext rfl h2⟩
          · by_cases hvK : v.1.1.1 = K
            · left
              apply Set.mem_union_right
              apply Set.mem_union_left
              rw [Set.mem_insert_iff]
              exact .inl (Prod.ext (Fin.ext hvK) h2)
            · exact .inr ⟨h2, by omega⟩
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, multiStepDTRDigraph_adj] at hc₁ hc₂
          rcases multiStepDTRAdj_from_state hu_st hc₁.2 with ⟨_, h3⟩ | ⟨h1, h3⟩
          · obtain ⟨h1', h2' | h2'⟩ := multiStepDTRAdj_to_state h3 hc₂.2
            · left
              apply Set.mem_union_left
              exact ⟨v.1.1, by omega, by omega, Prod.ext rfl h2'⟩
            · by_cases hvK : v.1.1.1 = K
              · left
                apply Set.mem_union_right
                apply Set.mem_union_left
                rw [Set.mem_insert_iff]
                exact .inl (Prod.ext (Fin.ext hvK) h2')
              · exact .inr ⟨h2', by omega⟩
          · rcases hL with hDTR | hL_le
            · exfalso
              rcases multiStep_ancTwo_no_out hDTR c.2 with hcK | hcY | hc_out'
              · omega
              · apply hc₁.1
                rw [Set.mem_singleton_iff]
                have hcKL : c.1.1 = idxKL := congr_arg Prod.fst hcY
                exact Prod.ext (by rw [← h1, hcKL]) hu_st
              · exact hc_out' h3
            · have hu_ne_KL : u.1.1.1 ≠ K + L := fun heq ↦
                hc₁.1 (Set.mem_singleton_iff.mpr (Prod.ext (Fin.ext heq) hu_st))
              have hc_le : c.1.1.1 ≤ K + L := Nat.lt_succ_iff.mp c.1.1.2
              rw [h1] at hc_le
              omega
      have hwalk : ∀ {a b : Anc₂} (q : (D₂.induce Anc₂).moralGraph.Walk a b),
          (a.1.2 = .state ∧ K < a.1.1.1) →
          (∃ v ∈ q.support, (v : Fin (K + L + 1) × TemporalVar) ∈ A ∪ W) ∨
          (b.1.2 = .state ∧ K < b.1.1.1) := by
        intro a b q ha
        induction q with
        | nil => exact .inr ha
        | @cons u v w hadj rest ih =>
          rcases hstep u v hadj ha with hvAW | hv
          · exact .inl ⟨v, List.mem_cons_of_mem _ rest.start_mem_support, hvAW⟩
          · rcases ih hv with ⟨z, hz_mem, hzAW⟩ | hw
            · exact .inl ⟨z, List.mem_cons_of_mem _ hz_mem, hzAW⟩
            · exact .inr hw
      rcases hwalk p ⟨rfl, by simp; omega⟩ with hAW | hend
      · exact hAW
      · simp at hend

/-- Single-step forecast horizon (`L = 1`) corollary of
`isConditionalFrontDoorSet_multiStepDTRDigraph` for arbitrary historical grid length `K` and both
DTR modes `isDTR : Bool` (recovering the three-slice theorem when `K = 1`). -/
theorem isConditionalFrontDoorSet_multiStepDTRDigraph_oneStep (K : ℕ) (isDTR : Bool) :
    IsConditionalFrontDoorSet (multiStepDTRDigraph K 1 isDTR)
      {(⟨K, by omega⟩, .trt)}
      {(⟨K + 1, by omega⟩, .out)}
      {(⟨K + 1, by omega⟩, .state)}
      ({(⟨K, by omega⟩, .state), (⟨K, by omega⟩, .out)} ∪
        {p | ∃ k : Fin (K + 1 + 1), k.1 < K ∧ (p = (k, .trt) ∨ p = (k, .out))}) := by
  have h := isConditionalFrontDoorSet_multiStepDTRDigraph K 1 isDTR (.inr le_rfl)
  have hA : {p : Fin (K + 1 + 1) × TemporalVar |
      ∃ l : Fin (K + 1 + 1), K ≤ l.1 ∧ l.1 < K + 1 ∧ p = (l, .trt)} =
      {(⟨K, by omega⟩, .trt)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hl1, hl2, rfl⟩
      have hl : l = ⟨K, by omega⟩ := by ext; dsimp only; omega
      simp [hl]
    · rintro rfl
      exact ⟨(⟨K, by omega⟩ : Fin (K + 1 + 1)), le_rfl, Nat.lt_succ_self K, rfl⟩
  rwa [hA] at h

end MultiStepTemporalDTR

/-! ### 2. State-space causal adjustment operator (`eq:outcome_ident`, `eq:discrete_time_adjust`) -/

section StateSpaceCausalAdjustment

variable {𝒪 𝒴 𝒵 𝒜 : Type*}
  [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Two-step state-space causal forecasting measure `P_{Y_{t+s}(a) | Y_t = y_t, O = hist}`
(Equations `\eqref{eq:outcome_ident}` and `\eqref{eq:discrete_time_adjust}`): marginalizes the
filtering posterior `z_t ~ κFilt (hist, y_t)` through the controlled state transition kernel
`z_{t+s} ~ κDyn (z_t, a)` and observation emission kernel `y_{t+s} ~ κObs z_{t+s}`. -/
@[expose] noncomputable def stateSpaceCausalForecast
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) : Measure 𝒴 :=
  κObs ∘ₘ
    (κDyn.comap (fun z_t ↦ (z_t, a)) (measurable_id.prodMk measurable_const) ∘ₘ
      κFilt (hist, y_t))

/-- Definitional equation for `stateSpaceCausalForecast`. -/
theorem stateSpaceCausalForecast_def
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a =
      κObs ∘ₘ
        (κDyn.comap (fun z_t ↦ (z_t, a)) (measurable_id.prodMk measurable_const) ∘ₘ
          κFilt (hist, y_t)) := rfl

/-- Iterated Lebesgue-integral evaluation of `stateSpaceCausalForecast` on a measurable outcome
event `B : Set 𝒴`. -/
@[simp]
theorem stateSpaceCausalForecast_apply
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) {B : Set 𝒴} (hB : MeasurableSet B) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a B =
      ∫⁻ z_t, ∫⁻ z_ts, κObs z_ts B ∂(κDyn (z_t, a)) ∂(κFilt (hist, y_t)) := by
  rw [stateSpaceCausalForecast_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.lintegral_bind (Kernel.aemeasurable _) (κObs.measurable_coe hB).aemeasurable]
  simp only [Kernel.comap_apply]

/-- `stateSpaceCausalForecast` preserves $s$-finiteness. -/
instance instSFiniteStateSpaceCausalForecast
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) [IsSFiniteKernel κFilt]
    (κDyn : Kernel (𝒵 × 𝒜) 𝒵) [IsSFiniteKernel κDyn]
    (κObs : Kernel 𝒵 𝒴) [IsSFiniteKernel κObs]
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) :
    SFinite (stateSpaceCausalForecast κFilt κDyn κObs hist y_t a) := by
  rw [stateSpaceCausalForecast_def]; infer_instance

/-- `stateSpaceCausalForecast` preserves finiteness when `κFilt`, `κDyn`, and `κObs` are finite.
-/
instance instIsFiniteMeasureStateSpaceCausalForecast
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) [IsFiniteKernel κFilt]
    (κDyn : Kernel (𝒵 × 𝒜) 𝒵) [IsFiniteKernel κDyn]
    (κObs : Kernel 𝒵 𝒴) [IsFiniteKernel κObs]
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) :
    IsFiniteMeasure (stateSpaceCausalForecast κFilt κDyn κObs hist y_t a) := by
  rw [stateSpaceCausalForecast_def]; infer_instance

/-- `stateSpaceCausalForecast` is a probability measure for Markov `κFilt`, `κDyn`, and `κObs`. -/
instance instIsProbabilityMeasureStateSpaceCausalForecast
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) [IsMarkovKernel κFilt]
    (κDyn : Kernel (𝒵 × 𝒜) 𝒵) [IsMarkovKernel κDyn]
    (κObs : Kernel 𝒵 𝒴) [IsMarkovKernel κObs]
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) :
    IsProbabilityMeasure (stateSpaceCausalForecast κFilt κDyn κObs hist y_t a) := by
  rw [stateSpaceCausalForecast_def]; infer_instance

/-- **State-space causal adjustment identity from conditional front-door identification**:
under Markov hidden confounding `κU`, conditional Bayesian inverse `π` of the treatment policy `κX`,
state-space emission Markov independence `κY_lat = κObs ∘ proj_Z`, and state-space transition
Markov independence `κM = κDyn ∘ (proj_Z, proj_A)`, integrating both the observable conditional
front-door adjustment law `condFrontdoorMeasure` and the latent interventional law
`latentCondFrontdoorLaw` over the filtering posterior `z_t ~ κFilt (hist, y_t)` yields
`stateSpaceCausalForecast κFilt κDyn κObs hist y_t a`. -/
theorem causalAdjustment_eq_condFrontdoor_latent
    {𝒰 : Type*} [MeasurableSpace 𝒰]
    (κU : Kernel (𝒵 × (𝒪 × 𝒴)) 𝒰) [IsMarkovKernel κU]
    (κA : Kernel (𝒵 × (𝒪 × 𝒴)) 𝒜)
    {κX : Kernel ((𝒵 × (𝒪 × 𝒴)) × 𝒰) 𝒜} [IsMarkovKernel κX]
    (hκA : ∀ w : 𝒵 × (𝒪 × 𝒴), κA w =
      (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id)) ∘ₘ κU w)
    {π : Kernel ((𝒵 × (𝒪 × 𝒴)) × 𝒜) 𝒰} [IsSFiniteKernel π]
    (hπ : IsCondBayesianInverse κU κX π)
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵)
    (κDyn : Kernel (𝒵 × 𝒜) 𝒵) [IsSFiniteKernel κDyn]
    (κObs : Kernel 𝒵 𝒴)
    (hist : 𝒪) (y_t : 𝒴) (a : 𝒜)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    (∫⁻ z_t, condFrontdoorMeasure κA
        (κDyn.comap (fun p : (𝒵 × (𝒪 × 𝒴)) × 𝒜 ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (obsCondFrontdoorOutcomeKernel π (κObs.comap Prod.snd measurable_snd))
        (z_t, (hist, y_t)) a B ∂(κFilt (hist, y_t)) =
      stateSpaceCausalForecast κFilt κDyn κObs hist y_t a B) ∧
    (∫⁻ z_t, latentCondFrontdoorLaw κU
        (κDyn.comap (fun p : (𝒵 × (𝒪 × 𝒴)) × 𝒜 ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (κObs.comap Prod.snd measurable_snd)
        (z_t, (hist, y_t)) a B ∂(κFilt (hist, y_t)) =
      stateSpaceCausalForecast κFilt κDyn κObs hist y_t a B) := by
  let κM : Kernel ((𝒵 × (𝒪 × 𝒴)) × 𝒜) 𝒵 :=
    κDyn.comap (fun p : (𝒵 × (𝒪 × 𝒴)) × 𝒜 ↦ (p.1.1, p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let κY_lat : Kernel (((𝒵 × (𝒪 × 𝒴)) × 𝒰) × 𝒵) 𝒴 :=
    κObs.comap Prod.snd measurable_snd
  have hlat_eq :
      ∫⁻ z_t, latentCondFrontdoorLaw κU κM κY_lat
        (z_t, (hist, y_t)) a B ∂(κFilt (hist, y_t)) =
      stateSpaceCausalForecast κFilt κDyn κObs hist y_t a B := by
    rw [stateSpaceCausalForecast_apply κFilt κDyn κObs hist y_t a hB]
    refine lintegral_congr fun z_t ↦ ?_
    rw [latentCondFrontdoorLaw_apply κU κM κY_lat (z_t, (hist, y_t)) a hB]
    simp only [κM, κY_lat, Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
  have hobs_eq_lat :
      ∫⁻ z_t, condFrontdoorMeasure κA κM (obsCondFrontdoorOutcomeKernel π κY_lat)
        (z_t, (hist, y_t)) a B ∂(κFilt (hist, y_t)) =
      ∫⁻ z_t, latentCondFrontdoorLaw κU κM κY_lat
        (z_t, (hist, y_t)) a B ∂(κFilt (hist, y_t)) := by
    refine lintegral_congr fun z_t ↦ ?_
    rw [condFrontdoorMeasure_obsOutcomeKernel_of_eq κU κA hκA hπ κM κY_lat (z_t, (hist, y_t)) a]
  exact ⟨hobs_eq_lat.trans hlat_eq, hlat_eq⟩

/-- **Discrete-time history causal adjustment identity**
(Equation `\eqref{eq:discrete_time_adjust}`, Appendix A.1): specialization of
`causalAdjustment_eq_condFrontdoor_latent` to finite discrete observation histories
`o_{0:K} : Fin K → Ea × Ey` on `[0, t)` and interventional treatment trajectories `a : 𝒜` on
`[t, t + s)`. -/
theorem causalAdjustment_discreteHistory_eq
    {Ea Ey 𝒰 : Type*} [MeasurableSpace Ea] [MeasurableSpace Ey] [MeasurableSpace 𝒰]
    (K : ℕ)
    (κU : Kernel (𝒵 × ((Fin K → Ea × Ey) × Ey)) 𝒰) [IsMarkovKernel κU]
    (κA : Kernel (𝒵 × ((Fin K → Ea × Ey) × Ey)) 𝒜)
    {κX : Kernel ((𝒵 × ((Fin K → Ea × Ey) × Ey)) × 𝒰) 𝒜} [IsMarkovKernel κX]
    (hκA : ∀ w : 𝒵 × ((Fin K → Ea × Ey) × Ey), κA w =
      (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id)) ∘ₘ κU w)
    {π : Kernel ((𝒵 × ((Fin K → Ea × Ey) × Ey)) × 𝒜) 𝒰} [IsSFiniteKernel π]
    (hπ : IsCondBayesianInverse κU κX π)
    (κFilt : Kernel ((Fin K → Ea × Ey) × Ey) 𝒵)
    (κDyn : Kernel (𝒵 × 𝒜) 𝒵) [IsSFiniteKernel κDyn]
    (κObs : Kernel 𝒵 Ey)
    (o_hist : Fin K → Ea × Ey) (y_t : Ey) (a : 𝒜)
    {B : Set Ey} (hB : MeasurableSet B) :
    ∫⁻ z_t, condFrontdoorMeasure κA
        (κDyn.comap (fun p : (𝒵 × ((Fin K → Ea × Ey) × Ey)) × 𝒜 ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (obsCondFrontdoorOutcomeKernel π (κObs.comap Prod.snd measurable_snd))
        (z_t, (o_hist, y_t)) a B ∂(κFilt (o_hist, y_t)) =
      stateSpaceCausalForecast κFilt κDyn κObs o_hist y_t a B :=
  (causalAdjustment_eq_condFrontdoor_latent κU κA hκA hπ κFilt κDyn κObs o_hist y_t a hB).1

/-- **Continuous-time causal adjustment identity** (Equation `\eqref{eq:outcome_ident}`,
Section 4.1): specialization of `causalAdjustment_eq_condFrontdoor_latent` to continuous-time
historical paths `o_{[0,t)} : Set.Ico 0 t → Ea × Ey` and hypothetical continuous-time treatment
trajectories `a_{[t,t+s)} : Set.Ico t (t + s) → Ea`. -/
theorem causalAdjustment_continuousTime_eq
    {Ea Ey 𝒰 : Type*} [MeasurableSpace Ea] [MeasurableSpace Ey] [MeasurableSpace 𝒰]
    (t s : ℝ)
    (κU : Kernel (𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey)) 𝒰) [IsMarkovKernel κU]
    (κA : Kernel (𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey)) (Set.Ico t (t + s) → Ea))
    {κX : Kernel ((𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey)) × 𝒰) (Set.Ico t (t + s) → Ea)}
      [IsMarkovKernel κX]
    (hκA : ∀ w : 𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey), κA w =
      (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id)) ∘ₘ κU w)
    {π : Kernel ((𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey)) × (Set.Ico t (t + s) → Ea)) 𝒰}
      [IsSFiniteKernel π]
    (hπ : IsCondBayesianInverse κU κX π)
    (κFilt : Kernel ((Set.Ico 0 t → Ea × Ey) × Ey) 𝒵)
    (κDyn : Kernel (𝒵 × (Set.Ico t (t + s) → Ea)) 𝒵) [IsSFiniteKernel κDyn]
    (κObs : Kernel 𝒵 Ey)
    (o_hist : Set.Ico 0 t → Ea × Ey) (y_t : Ey) (a_fut : Set.Ico t (t + s) → Ea)
    {B : Set Ey} (hB : MeasurableSet B) :
    ∫⁻ z_t, condFrontdoorMeasure κA
        (κDyn.comap
          (fun p : (𝒵 × ((Set.Ico 0 t → Ea × Ey) × Ey)) × (Set.Ico t (t + s) → Ea) ↦
            (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (obsCondFrontdoorOutcomeKernel π (κObs.comap Prod.snd measurable_snd))
        (z_t, (o_hist, y_t)) a_fut B ∂(κFilt (o_hist, y_t)) =
      stateSpaceCausalForecast κFilt κDyn κObs o_hist y_t a_fut B :=
  (causalAdjustment_eq_condFrontdoor_latent κU κA hκA hπ κFilt κDyn κObs o_hist y_t a_fut hB).1

end StateSpaceCausalAdjustment

/-! ### 3. Deterministic ODE Dirac transition and observable filtering collapse -/

section DeterministicOdeDiracCollapse

/-- Integral flow map `z_t + ∫ τ in t..(t + s), f (z τ) (a τ)` advancing a continuous-time
controlled state trajectory across the forecast interval `[t, t + s]`. -/
@[expose] noncomputable def deterministicOdeFlow {Ez Ea : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (z : ℝ → Ez) (a : ℝ → Ea) (t s : ℝ) : Ez :=
  z t + ∫ τ in t..(t + s), f (z τ) (a τ)

/-- Definitional equation for `deterministicOdeFlow`. -/
theorem deterministicOdeFlow_def {Ez Ea : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (z : ℝ → Ez) (a : ℝ → Ea) (t s : ℝ) :
    deterministicOdeFlow f z a t s = z t + ∫ τ in t..(t + s), f (z τ) (a τ) := rfl

/-- Pointwise evaluation of `deterministicOdeFlow`. -/
@[simp]
theorem deterministicOdeFlow_apply {Ez Ea : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (z : ℝ → Ez) (a : ℝ → Ea) (t s : ℝ) :
    deterministicOdeFlow f z a t s = z t + ∫ τ in t..(t + s), f (z τ) (a τ) := rfl

/-- **Fundamental theorem of calculus for controlled ODE trajectories**: any controlled
trajectory `z` of `ż(τ) = f(z(τ), a(τ))` on `[t, t + s]` (`0 ≤ s`) with interval-integrable
vector field satisfies `z (t + s) = deterministicOdeFlow f z a t s`. -/
theorem controlledTrajectory_eq_deterministicOdeFlow {Ez Ea : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t s : ℝ}
    (hz : IsControlledTrajectory f a z t s)
    (hint : IntervalIntegrable (fun τ ↦ f (z τ) (a τ)) volume t (t + s)) :
    z (t + s) = deterministicOdeFlow f z a t s := by
  have hle : t ≤ t + s := le_add_of_nonneg_right hz.nonneg
  have hderiv : ∀ τ ∈ Set.Ioo t (t + s), HasDerivAt z (f (z τ) (a τ)) τ := fun τ hτ ↦
    (hz.hasDerivWithinAt ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hz.continuousOn hderiv hint
  rw [deterministicOdeFlow_apply, hftc, add_sub_cancel]

/-- **Dirac transition specialization**
(`p(z_{t+s} | a_{[t,t+s)}, z_t) = δ(z_{t+s} - flow(z_t, a))`, p. 262 & p. 684): when the latent
transition kernel `κDyn (z_t, a)` is the point mass `Measure.dirac (flow z_t a)`,
`stateSpaceCausalForecast` reduces to pushing the filtering posterior `κFilt (hist, y_t)` forward
along `z_t ↦ flow z_t a` and applying `κObs`. -/
theorem stateSpaceCausalForecast_diracFlow
    {𝒪 𝒴 𝒵 𝒜 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (flow : 𝒵 → 𝒜 → 𝒵) (hist : 𝒪) (y_t : 𝒴) (a : 𝒜)
    (hflow : Measurable (fun z_t ↦ flow z_t a))
    (hκDyn : ∀ z_t : 𝒵, κDyn (z_t, a) = Measure.dirac (flow z_t a)) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a =
      κObs ∘ₘ (κFilt (hist, y_t)).map (fun z_t ↦ flow z_t a) := by
  ext B hB
  rw [stateSpaceCausalForecast_apply κFilt κDyn κObs hist y_t a hB,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (κObs.measurable_coe hB) hflow]
  refine lintegral_congr fun z_t ↦ ?_
  rw [hκDyn z_t, lintegral_dirac' (flow z_t a) (κObs.measurable_coe hB)]

/-- Pointwise Lebesgue-integral evaluation of `stateSpaceCausalForecast` under a deterministic
Dirac transition `κDyn (z_t, a) = Measure.dirac (flow z_t a)`. -/
theorem stateSpaceCausalForecast_diracFlow_apply
    {𝒪 𝒴 𝒵 𝒜 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (flow : 𝒵 → 𝒜 → 𝒵) (hist : 𝒪) (y_t : 𝒴) (a : 𝒜)
    (hκDyn : ∀ z_t : 𝒵, κDyn (z_t, a) = Measure.dirac (flow z_t a))
    {B : Set 𝒴} (hB : MeasurableSet B) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a B =
      ∫⁻ z_t, κObs (flow z_t a) B ∂(κFilt (hist, y_t)) := by
  rw [stateSpaceCausalForecast_apply κFilt κDyn κObs hist y_t a hB]
  refine lintegral_congr fun z_t ↦ ?_
  rw [hκDyn z_t, lintegral_dirac' (flow z_t a) (κObs.measurable_coe hB)]

/-- **Observable filtering collapse** (Section 4.1, p. 262): when uniform observability
concentrates the filtering posterior at the unique reconstructed state
`κFilt (hist, y_t) = Measure.dirac z_hat` and the latent dynamics is deterministic
`κDyn (z_t, a) = Measure.dirac (flow z_t a)`, the causal forecast distribution collapses to
`κObs (flow z_hat a)`. -/
theorem stateSpaceCausalForecast_diracFiltering_diracFlow
    {𝒪 𝒴 𝒵 𝒜 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (κFilt : Kernel (𝒪 × 𝒴) 𝒵) (κDyn : Kernel (𝒵 × 𝒜) 𝒵) (κObs : Kernel 𝒵 𝒴)
    (flow : 𝒵 → 𝒜 → 𝒵) (hist : 𝒪) (y_t : 𝒴) (a : 𝒜) (z_hat : 𝒵)
    (hflow : Measurable (fun z_t ↦ flow z_t a))
    (hFilt : κFilt (hist, y_t) = Measure.dirac z_hat)
    (hκDyn : ∀ z_t : 𝒵, κDyn (z_t, a) = Measure.dirac (flow z_t a)) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a = κObs (flow z_hat a) := by
  ext B hB
  rw [stateSpaceCausalForecast_diracFlow_apply κFilt κDyn κObs flow hist y_t a hκDyn hB,
    hFilt]
  exact lintegral_dirac' (f := fun z_t ↦ κObs (flow z_t a) B)
    z_hat ((κObs.measurable_coe hB).comp hflow)

/-- **End-to-end deterministic Observable Neural ODE forecast collapse**: under uniform
observability and Lipschitz dynamics on `U`, any controlled trajectory `z` on `[0, t + s]` (`0 < t`,
`0 ≤ s`) whose historical outputs match `y_hist` on `[0, t]` has terminal state `z t` uniquely
determined by `(a_hist, y_hist)`, and when the filtering posterior concentrates at that
reconstructed state `z_hat` and the ODE flow `flow z_t a_fut` advances controlled trajectories via
`deterministicOdeFlow`, `stateSpaceCausalForecast` equals `κObs (z (t + s))`. -/
theorem stateSpaceCausalForecast_controlledOde_collapse
    {𝒪 Ez Ea Ey : Type*}
    [MeasurableSpace 𝒪] [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [MeasurableSpace Ez] [MeasurableSpace Ea] [MeasurableSpace Ey]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez} {L : NNReal} {t s : ℝ}
    (hObs : UniformlyObservable f h U) (ht : 0 < t)
    {a_hist a_fut : ℝ → Ea} {z : ℝ → Ez}
    (hLip_hist : ∀ τ ∈ Set.Icc 0 t, LipschitzOnWith L (fun x ↦ f x (a_hist τ)) U)
    (hz_hist : IsControlledTrajectory f a_hist z 0 t)
    (hz_fut : IsControlledTrajectory f a_fut z t s)
    (hU_hist : Set.MapsTo z (Set.Icc 0 t) U)
    (hint : IntervalIntegrable (fun τ ↦ f (z τ) (a_fut τ)) volume t (t + s))
    (κFilt : Kernel (𝒪 × Ey) Ez) (κDyn : Kernel (Ez × (ℝ → Ea)) Ez) (κObs : Kernel Ez Ey)
    (flow : Ez → (ℝ → Ea) → Ez) (hist : 𝒪) (y_t : Ey) (z_hat : Ez)
    (hflow_meas : Measurable (fun z₀ ↦ flow z₀ a_fut))
    (hflow_eq : flow (z t) a_fut = deterministicOdeFlow f z a_fut t s)
    (hFilt : κFilt (hist, y_t) = Measure.dirac z_hat)
    (hz_hat : ∃ z₀ : ℝ → Ez,
      IsControlledTrajectory f a_hist z₀ 0 t ∧
      Set.MapsTo z₀ (Set.Icc 0 t) U ∧
      (∀ τ ∈ Set.Icc 0 t, outputTrajectory h z₀ τ = outputTrajectory h z τ) ∧
      z₀ t = z_hat)
    (hκDyn : ∀ z₀ : Ez, κDyn (z₀, a_fut) = Measure.dirac (flow z₀ a_fut)) :
    stateSpaceCausalForecast κFilt κDyn κObs hist y_t a_fut = κObs (z (t + s)) := by
  obtain ⟨z₀, hz₀_traj, hz₀_U, hy₀, rfl⟩ := hz_hat
  have hz_eq : z₀ t = z t :=
    hObs.terminal_eq_of_lipschitz ht hLip_hist hz₀_traj hz_hist hz₀_U hU_hist hy₀
  rw [stateSpaceCausalForecast_diracFiltering_diracFlow
      κFilt κDyn κObs flow hist y_t a_fut (z₀ t) hflow_meas hFilt hκDyn,
    hz_eq, hflow_eq, ← controlledTrajectory_eq_deterministicOdeFlow hz_fut hint]

end DeterministicOdeDiracCollapse

end Papers.arxiv_2604_26070
