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

public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Statistics.Causal.Intervention

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Front-Door Criterion and Temporal State-Space Identification

This module formalizes the graphical and measure-theoretic conditional front-door (CFD)
identification theory underlying Observable Neural ODEs (ObsNODEs) under standard Lean axioms.
We define Pearl–Xu conditional front-door admissibility on arbitrary digraphs, prove acyclicity
and conditional front-door admissibility of the latent state $Z_{t+s}$ relative to
$(A_t, Y_{t+s})$ given $W = \{Z_t, Y_t, A_0, Y_0\}$ in the three-slice temporal causal DAG both
with and without dynamic treatment regime (DTR) feedback arcs, prove the measure-theoretic
conditional front-door adjustment theorem on arbitrary measurable spaces, specialize it to the
discrete finite-sum adjustment formula, and derive the state-space filtering adjustment reduction.

## Main declarations

- `Papers.«arxiv-2604.26070».DirectedPathAvoids`,
  `Papers.«arxiv-2604.26070».IsConditionalFrontDoorSet`
- `Papers.«arxiv-2604.26070».TemporalVar`, `Papers.«arxiv-2604.26070».temporalDTRAdj`,
  `Papers.«arxiv-2604.26070».temporalDTRDigraph`,
  `Papers.«arxiv-2604.26070».isAcyclic_temporalDTRDigraph`,
  `Papers.«arxiv-2604.26070».isConditionalFrontDoorSet_temporalDTRDigraph`
- `Papers.«arxiv-2604.26070».condFrontdoorMeasure`,
  `Papers.«arxiv-2604.26070».latentCondFrontdoorLaw`,
  `Papers.«arxiv-2604.26070».obsCondFrontdoorOutcomeKernel`,
  `Papers.«arxiv-2604.26070».IsCondBayesianInverse`,
  `Papers.«arxiv-2604.26070».condFrontdoorMeasure_obsOutcomeKernel`,
  `Papers.«arxiv-2604.26070».discreteKernel`,
  `Papers.«arxiv-2604.26070».condFrontdoorMeasure_fintype_apply`,
  `Papers.«arxiv-2604.26070».condFrontdoorMeasure_fintype_sum`,
  `Papers.«arxiv-2604.26070».condFrontdoorMeasure_stateSpace_eq`

## Source correspondence

Corresponds to `arXiv:2604.26070v3`:
- Section 3.2.1, Theorem 3.2 (`\label{thm:CFD}`): `DirectedPathAvoids`,
  `IsConditionalFrontDoorSet`, `condFrontdoorMeasure`, `latentCondFrontdoorLaw`,
  `obsCondFrontdoorOutcomeKernel`, `IsCondBayesianInverse`,
  `condFrontdoorMeasure_obsOutcomeKernel`.
- Equation `\eqref{eq:cfd_adjust}`: `discreteKernel`, `condFrontdoorMeasure_fintype_apply`,
  `condFrontdoorMeasure_fintype_sum`.
- Section 4, Figure 1 (`\label{fig:fig1dags}`): `TemporalVar`, `temporalDTRAdj`,
  `temporalDTRDigraph`, `isAcyclic_temporalDTRDigraph`.
- Section 4.1.1, Theorem 4.3 (`\label{thm:obsid}`), and Appendix A.1
  (`\label{secapp:ident_derivation}`): `isConditionalFrontDoorSet_temporalDTRDigraph`,
  `condFrontdoorMeasure_stateSpace_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_26070

/-! ### 1. Graphical conditional front-door criterion -/

section GraphicalCFD

variable {V : Type*}

/-- Directed reachability from `u` to `v` in `D` along arcs whose endpoints avoid `M`. -/
@[expose] def DirectedPathAvoids (D : Digraph V) (M : Set V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ x ∉ M ∧ y ∉ M ∧ D.Adj x y) u v

/-- Definitional equation for `DirectedPathAvoids`. -/
theorem directedPathAvoids_def (D : Digraph V) (M : Set V) (u v : V) :
    DirectedPathAvoids D M u v =
      Relation.ReflTransGen (fun x y ↦ x ∉ M ∧ y ∉ M ∧ D.Adj x y) u v := rfl

/-- Characterization of `DirectedPathAvoids D M u v`. -/
@[simp, grind =] theorem directedPathAvoids_iff {D : Digraph V} {M : Set V} {u v : V} :
    DirectedPathAvoids D M u v ↔
      Relation.ReflTransGen (fun x y ↦ x ∉ M ∧ y ∉ M ∧ D.Adj x y) u v := .rfl

/-- Reflexivity of `DirectedPathAvoids`. -/
theorem DirectedPathAvoids.refl (D : Digraph V) (M : Set V) (u : V) :
    DirectedPathAvoids D M u u := Relation.ReflTransGen.refl

/-- A single directed arc `D.Adj u v` with both endpoints outside `M` forms a path avoiding `M`.
-/
theorem DirectedPathAvoids.single {D : Digraph V} {M : Set V} {u v : V}
    (hu : u ∉ M) (hv : v ∉ M) (hadj : D.Adj u v) : DirectedPathAvoids D M u v :=
  Relation.ReflTransGen.single ⟨hu, hv, hadj⟩

/-- Transitivity of `DirectedPathAvoids`. -/
theorem DirectedPathAvoids.trans {D : Digraph V} {M : Set V} {u v w : V}
    (huv : DirectedPathAvoids D M u v) (hvw : DirectedPathAvoids D M v w) :
    DirectedPathAvoids D M u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Weakening `DirectedPathAvoids D M u v` to unconstrained directed reachability. -/
theorem DirectedPathAvoids.reflTransGen_adj {D : Digraph V} {M : Set V} {u v : V}
    (h : DirectedPathAvoids D M u v) : Relation.ReflTransGen D.Adj u v :=
  Relation.ReflTransGen.mono (fun _ _ step ↦ step.2.2) u v h

/-- Graphical conditional front-door criterion: `M` is conditional front-door admissible
relative to `(A, Y)` with conditioning set `W` in a digraph `D` if (i) no directed path from `A`
to `Y` avoids `M`, (ii) `W` $d$-separates `A` from `M` in `D.deleteOutEdges A`, and (iii) `A ∪ W`
$d$-separates `M` from `Y` in `D.deleteOutEdges M`. -/
@[expose] def IsConditionalFrontDoorSet (D : Digraph V) (A Y M W : Set V) : Prop :=
  (∀ a ∈ A, ∀ y ∈ Y, ¬ DirectedPathAvoids D M a y) ∧
    (D.deleteOutEdges A).IsDSeparated A M W ∧
    (D.deleteOutEdges M).IsDSeparated M Y (A ∪ W)

/-- Definitional equation for `IsConditionalFrontDoorSet`. -/
theorem isConditionalFrontDoorSet_def (D : Digraph V) (A Y M W : Set V) :
    IsConditionalFrontDoorSet D A Y M W =
      ((∀ a ∈ A, ∀ y ∈ Y, ¬ DirectedPathAvoids D M a y) ∧
        (D.deleteOutEdges A).IsDSeparated A M W ∧
        (D.deleteOutEdges M).IsDSeparated M Y (A ∪ W)) := rfl

/-- Characterization of `IsConditionalFrontDoorSet D A Y M W`. -/
@[simp, grind =] theorem isConditionalFrontDoorSet_iff {D : Digraph V} {A Y M W : Set V} :
    IsConditionalFrontDoorSet D A Y M W ↔
      (∀ a ∈ A, ∀ y ∈ Y, ¬ DirectedPathAvoids D M a y) ∧
        (D.deleteOutEdges A).IsDSeparated A M W ∧
        (D.deleteOutEdges M).IsDSeparated M Y (A ∪ W) := .rfl

end GraphicalCFD

/-! ### 2. Temporal causal DAG and conditional front-door admissibility -/

section TemporalCausalDAG

/-- The four variable roles at each time slice in the temporal state-space causal graph:
unobserved confounder `eps` ($\epsilon$), treatment `trt` ($A$), latent state `state` ($Z$), and
observed outcome `out` ($Y$). -/
inductive TemporalVar : Type
  | eps
  | trt
  | state
  | out
  deriving DecidableEq, Repr, BEq

/-- Enumerable `Fintype` structure on the four temporal variable roles. -/
instance instFintypeTemporalVar : Fintype TemporalVar where
  elems := {.eps, .trt, .state, .out}
  complete v := by cases v <;> simp

/-- Computable adjacency relation for the three-slice temporal causal DAG on
`Fin 3 × TemporalVar`, with optional dynamic treatment regime (DTR) feedback edges when
`isDTR = true`. -/
@[expose] def temporalDTRAdj (isDTR : Bool) (u v : Fin 3 × TemporalVar) : Bool :=
  (u == (0, .eps) && v == (1, .eps)) ||
  (u == (1, .eps) && v == (2, .eps)) ||
  (u.1 == v.1 && u.2 == .eps && (v.2 == .trt || v.2 == .out)) ||
  (u == (0, .trt) && v == (1, .trt)) ||
  (u == (1, .trt) && v == (2, .trt)) ||
  (u == (0, .trt) && v == (1, .state)) ||
  (u == (1, .trt) && v == (2, .state)) ||
  (u == (0, .state) && v == (1, .state)) ||
  (u == (1, .state) && v == (2, .state)) ||
  (u.1 == v.1 && u.2 == .state && v.2 == .out) ||
  (isDTR &&
    ((decide (u.1.1 ≤ v.1.1) && u.2 == .out && v.2 == .trt) ||
     (u == (0, .trt) && v == (2, .trt))))

/-- Three-slice temporal state-space causal DAG on `Fin 3 × TemporalVar` across time points `0`,
`t`, and `t + s`. When `isDTR = false`, treatments depend only on prior treatments and hidden
confounders; when `isDTR = true`, treatments additionally depend on current and past outcomes and
long-range treatment history. -/
@[expose] def temporalDTRDigraph (isDTR : Bool) : Digraph (Fin 3 × TemporalVar) where
  Adj u v := temporalDTRAdj isDTR u v = true

/-- Definitional equation for `temporalDTRDigraph`. -/
theorem temporalDTRDigraph_def (isDTR : Bool) :
    temporalDTRDigraph isDTR = ⟨fun u v ↦ temporalDTRAdj isDTR u v = true⟩ := rfl

/-- Adjacency characterization in `temporalDTRDigraph isDTR`. -/
@[simp, grind =] theorem temporalDTRDigraph_adj (isDTR : Bool) (u v : Fin 3 × TemporalVar) :
    (temporalDTRDigraph isDTR).Adj u v ↔ temporalDTRAdj isDTR u v = true := .rfl

private def temporalVarRank : TemporalVar → ℕ
  | .eps => 0
  | .state => 1
  | .out => 2
  | .trt => 3

private def temporalNodeRank (p : Fin 3 × TemporalVar) : ℕ :=
  p.1.val * 4 + temporalVarRank p.2

private lemma temporalDTRDigraph_rank_lt (isDTR : Bool) (u v : Fin 3 × TemporalVar)
    (h : temporalDTRAdj isDTR u v = true) : temporalNodeRank u < temporalNodeRank v := by
  cases isDTR <;> revert u v <;> decide

private lemma temporalDTRDigraph_transGen_rank_lt (isDTR : Bool) {u v : Fin 3 × TemporalVar}
    (h : Relation.TransGen (temporalDTRDigraph isDTR).Adj u v) :
    temporalNodeRank u < temporalNodeRank v := by
  induction h with
  | single hadj => exact temporalDTRDigraph_rank_lt isDTR _ _ hadj
  | tail _ hadj ih => exact ih.trans (temporalDTRDigraph_rank_lt isDTR _ _ hadj)

/-- The three-slice temporal causal DAG `temporalDTRDigraph isDTR` is acyclic both with and
without dynamic treatment regime feedback arcs. -/
theorem isAcyclic_temporalDTRDigraph (isDTR : Bool) :
    (temporalDTRDigraph isDTR).IsAcyclic :=
  fun v hv ↦ Nat.lt_irrefl (temporalNodeRank v) (temporalDTRDigraph_transGen_rank_lt isDTR hv)

private def cfdTreatmentSet : Set (Fin 3 × TemporalVar) := {(1, .trt)}

private def cfdOutcomeSet : Set (Fin 3 × TemporalVar) := {(2, .out)}

private def cfdMediatorSet : Set (Fin 3 × TemporalVar) := {(2, .state)}

private def cfdConditioningSet : Set (Fin 3 × TemporalVar) :=
  {(1, .state), (1, .out), (0, .trt), (0, .out)}

private def ancOneFinset : Finset (Fin 3 × TemporalVar) :=
  {(0, .eps), (0, .trt), (0, .state), (0, .out),
   (1, .eps), (1, .trt), (1, .state), (1, .out), (2, .state)}

private def ancTwoFinset : Finset (Fin 3 × TemporalVar) :=
  {(0, .eps), (0, .trt), (0, .state), (0, .out),
   (1, .eps), (1, .trt), (1, .state), (1, .out),
   (2, .eps), (2, .state), (2, .out)}

private lemma ancOne_backward_closed (isDTR : Bool) :
    ∀ a b : Fin 3 × TemporalVar, b ∈ ancOneFinset →
      a ≠ (1, .trt) → temporalDTRAdj isDTR a b = true → a ∈ ancOneFinset := by
  cases isDTR <;> decide

private lemma ancTwo_backward_closed (isDTR : Bool) :
    ∀ a b : Fin 3 × TemporalVar, b ∈ ancTwoFinset →
      a ≠ (2, .state) → temporalDTRAdj isDTR a b = true → a ∈ ancTwoFinset := by
  cases isDTR <;> decide

private lemma mem_ancOneFinset_of_mem_ancestorSet (isDTR : Bool) {u : Fin 3 × TemporalVar}
    (hu : u ∈ ((temporalDTRDigraph isDTR).deleteOutEdges cfdTreatmentSet).ancestorSet
      (cfdTreatmentSet ∪ cfdMediatorSet ∪ cfdConditioningSet)) :
    u ∈ ancOneFinset := by
  rcases hu with ⟨s, hs, hus⟩
  have hs' : s ∈ ancOneFinset := by
    simp only [cfdTreatmentSet, cfdMediatorSet, cfdConditioningSet, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with (rfl | rfl) | (rfl | rfl | rfl | rfl) <;> decide
  induction hus using Relation.ReflTransGen.head_induction_on with
  | refl => exact hs'
  | @head a b hab _ ih =>
    rw [Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hab
    exact ancOne_backward_closed isDTR a b ih hab.1 hab.2

private lemma mem_ancTwoFinset_of_mem_ancestorSet (isDTR : Bool) {u : Fin 3 × TemporalVar}
    (hu : u ∈ ((temporalDTRDigraph isDTR).deleteOutEdges cfdMediatorSet).ancestorSet
      (cfdMediatorSet ∪ cfdOutcomeSet ∪ (cfdTreatmentSet ∪ cfdConditioningSet))) :
    u ∈ ancTwoFinset := by
  rcases hu with ⟨s, hs, hus⟩
  have hs' : s ∈ ancTwoFinset := by
    simp only [cfdTreatmentSet, cfdOutcomeSet, cfdMediatorSet, cfdConditioningSet, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;> decide
  induction hus using Relation.ReflTransGen.head_induction_on with
  | refl => exact hs'
  | @head a b hab _ ih =>
    rw [Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hab
    exact ancTwo_backward_closed isDTR a b ih hab.1 hab.2

private lemma cfd_part1_step (isDTR : Bool) :
    ∀ b c : Fin 3 × TemporalVar, (b = (1, .trt) ∨ b = (2, .trt)) →
      c ≠ (2, .state) → temporalDTRAdj isDTR b c = true →
      c = (1, .trt) ∨ c = (2, .trt) := by
  cases isDTR <;> decide

private lemma cfd_part2_moral_neighbor (isDTR : Bool) :
    ∀ u : Fin 3 × TemporalVar, u ∈ ancOneFinset →
      (temporalDTRAdj isDTR (2, .state) u = true ∨
       (u ≠ (1, .trt) ∧ temporalDTRAdj isDTR u (2, .state) = true) ∨
       ∃ c ∈ ancOneFinset,
         temporalDTRAdj isDTR (2, .state) c = true ∧
         temporalDTRAdj isDTR u c = true) →
      u = (1, .state) := by
  cases isDTR <;> decide

private lemma cfd_part3_moral_neighbor (isDTR : Bool) :
    ∀ u : Fin 3 × TemporalVar, u ∈ ancTwoFinset →
      u ≠ (2, .state) → temporalDTRAdj isDTR u (2, .state) = true →
      u = (1, .state) ∨ u = (1, .trt) := by
  cases isDTR <;> decide

/-- In the three-slice temporal causal DAG `temporalDTRDigraph isDTR` (both with and without
dynamic treatment regime feedback arcs), the future latent state `{(2, .state)}` fulfills the
conditional front-door criterion relative to `({(1, .trt)}, {(2, .out)})` with conditioning set
`{(1, .state), (1, .out), (0, .trt), (0, .out)}`. -/
theorem isConditionalFrontDoorSet_temporalDTRDigraph (isDTR : Bool) :
    IsConditionalFrontDoorSet (temporalDTRDigraph isDTR)
      {(1, .trt)} {(2, .out)} {(2, .state)}
      {(1, .state), (1, .out), (0, .trt), (0, .out)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha y hy hp
    rw [Set.mem_singleton_iff] at ha hy
    subst ha hy
    have hreach : ∀ {z : Fin 3 × TemporalVar},
        DirectedPathAvoids (temporalDTRDigraph isDTR) {(2, .state)} (1, .trt) z →
          z = (1, .trt) ∨ z = (2, .trt) := by
      intro z hz
      induction hz with
      | refl => exact .inl rfl
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨_, hcM, hadj⟩
        rw [Set.mem_singleton_iff] at hcM
        rw [temporalDTRDigraph_adj] at hadj
        exact cfd_part1_step isDTR b c ih hcM hadj
    rcases hreach hp with h | h <;> exact absurd h (by decide)
  · rw [Digraph.isDSeparated_iff_isMoralSeparated]
    intro x hx y hy hxA hyA p
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    cases hrev : p.reverse with
    | @cons _ u _ hadj q =>
      have hu_mem : u ∈ p.support := by
        have hu_rev : u ∈ p.reverse.support := by
          rw [hrev]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu_rev
        exact hu_rev
      have hu_anc : u.1 ∈ ancOneFinset := mem_ancOneFinset_of_mem_ancestorSet isDTR u.2
      have hu_eq : u.1 = (1, .state) := by
        refine cfd_part2_moral_neighbor isDTR u.1 hu_anc ?_
        rcases hadj with ⟨_, hadj₁ | hadj₂ | ⟨c, hc₁, hc₂⟩⟩
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hadj₁
          exact .inl hadj₁.2
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hadj₂
          exact .inr (.inl hadj₂)
        · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hc₁ hc₂
          exact .inr (.inr ⟨c.1, mem_ancOneFinset_of_mem_ancestorSet isDTR c.2,
            hc₁.2, hc₂.2⟩)
      exact ⟨u, hu_mem, by simp [hu_eq]⟩
  · rw [Digraph.isDSeparated_iff_isMoralSeparated]
    intro x hx y hy hxA hyA p
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    rcases p with _ | ⟨hadj, q⟩
    rename_i u
    have hu_mem : u ∈ (SimpleGraph.Walk.cons hadj q).support :=
      List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
    have hu_anc : u.1 ∈ ancTwoFinset := mem_ancTwoFinset_of_mem_ancestorSet isDTR u.2
    have hu_or : u.1 = (1, .state) ∨ u.1 = (1, .trt) := by
      rcases hadj with ⟨_, hadj₁ | hadj₂ | ⟨c, hc₁, _⟩⟩
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hadj₁
        exact absurd hadj₁.1 (by simp)
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hadj₂
        exact cfd_part3_moral_neighbor isDTR u.1 hu_anc hadj₂.1 hadj₂.2
      · rw [Digraph.induce_adj, Digraph.deleteOutEdges_adj, temporalDTRDigraph_adj] at hc₁
        exact absurd hc₁.1 (by simp)
    refine ⟨u, hu_mem, ?_⟩
    rcases hu_or with h | h <;> simp [h]

end TemporalCausalDAG

/-! ### 3. Measure-theoretic conditional front-door adjustment theorem -/

section MeasureTheoreticCFD

variable {𝒲 𝒰 𝒜 ℳ 𝒴 : Type*}
  [MeasurableSpace 𝒲] [MeasurableSpace 𝒰] [MeasurableSpace 𝒜]
  [MeasurableSpace ℳ] [MeasurableSpace 𝒴]

/-- Conditional front-door adjustment measure `P_{Y | do(A := a), W = w}` given covariates
`w : 𝒲` and intervention `a : 𝒜`, obtained by evaluating `ProbabilityTheory.frontdoorMeasure`
on the `w`-fiber `(κA w, κM((w, ·)), κY((w, ·), ·))`. -/
@[expose] noncomputable def condFrontdoorMeasure (κA : Kernel 𝒲 𝒜) (κM : Kernel (𝒲 × 𝒜) ℳ)
    (κY : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) : Measure 𝒴 :=
  ProbabilityTheory.frontdoorMeasure (κA w)
    (κM.comap (fun a₀ ↦ (w, a₀)) (measurable_const.prodMk measurable_id))
    (κY.comap (fun am : 𝒜 × ℳ ↦ ((w, am.1), am.2))
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) a

/-- Definitional equation for `condFrontdoorMeasure`. -/
theorem condFrontdoorMeasure_def (κA : Kernel 𝒲 𝒜) (κM : Kernel (𝒲 × 𝒜) ℳ)
    (κY : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) :
    condFrontdoorMeasure κA κM κY w a =
      ProbabilityTheory.frontdoorMeasure (κA w)
        (κM.comap (fun a₀ ↦ (w, a₀)) (measurable_const.prodMk measurable_id))
        (κY.comap (fun am : 𝒜 × ℳ ↦ ((w, am.1), am.2))
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) a := rfl

/-- Iterated Lebesgue-integral evaluation of `condFrontdoorMeasure κA κM κY w a B` under
$s$-finiteness of `κA`. -/
theorem condFrontdoorMeasure_apply (κA : Kernel 𝒲 𝒜) [IsSFiniteKernel κA]
    (κM : Kernel (𝒲 × 𝒜) ℳ) (κY : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    condFrontdoorMeasure κA κM κY w a B =
      ∫⁻ m, ∫⁻ a', κY ((w, a'), m) B ∂(κA w) ∂(κM (w, a)) := by
  rw [condFrontdoorMeasure_def, ProbabilityTheory.frontdoorMeasure_apply _ _ _ _ hB]
  simp only [Kernel.comap_apply]

/-- `condFrontdoorMeasure` preserves $s$-finiteness when `κM` and `κY` are $s$-finite. -/
instance instSFiniteCondFrontdoorMeasure (κA : Kernel 𝒲 𝒜)
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsSFiniteKernel κM]
    (κY : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴) [IsSFiniteKernel κY] (w : 𝒲) (a : 𝒜) :
    SFinite (condFrontdoorMeasure κA κM κY w a) := by
  rw [condFrontdoorMeasure_def]; infer_instance

/-- `condFrontdoorMeasure` is a probability measure for Markov `κA`, `κM`, `κY`. -/
instance instIsProbabilityMeasureCondFrontdoorMeasure (κA : Kernel 𝒲 𝒜) [IsMarkovKernel κA]
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsMarkovKernel κM]
    (κY : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴) [IsMarkovKernel κY] (w : 𝒲) (a : 𝒜) :
    IsProbabilityMeasure (condFrontdoorMeasure κA κM κY w a) := by
  rw [condFrontdoorMeasure_def]; infer_instance

/-- True latent interventional outcome law under `do(A := a)` given covariates `w : 𝒲` in the
conditional front-door model, marginalizing `u ~ κU w` and `m ~ κM (w, a)`. -/
@[expose] noncomputable def latentCondFrontdoorLaw (κU : Kernel 𝒲 𝒰) (κM : Kernel (𝒲 × 𝒜) ℳ)
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) : Measure 𝒴 :=
  ProbabilityTheory.latentFrontdoorLaw (κU w)
    (κM.comap (fun a₀ ↦ (w, a₀)) (measurable_const.prodMk measurable_id))
    (κY.comap (fun um : 𝒰 × ℳ ↦ ((w, um.1), um.2))
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) a

/-- Definitional equation for `latentCondFrontdoorLaw`. -/
theorem latentCondFrontdoorLaw_def (κU : Kernel 𝒲 𝒰) (κM : Kernel (𝒲 × 𝒜) ℳ)
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) :
    latentCondFrontdoorLaw κU κM κY w a =
      ProbabilityTheory.latentFrontdoorLaw (κU w)
        (κM.comap (fun a₀ ↦ (w, a₀)) (measurable_const.prodMk measurable_id))
        (κY.comap (fun um : 𝒰 × ℳ ↦ ((w, um.1), um.2))
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) a := rfl

/-- Iterated Lebesgue-integral evaluation of `latentCondFrontdoorLaw κU κM κY w a B` under
$s$-finiteness of `κM`. -/
theorem latentCondFrontdoorLaw_apply (κU : Kernel 𝒲 𝒰)
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsSFiniteKernel κM]
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) {B : Set 𝒴} (hB : MeasurableSet B) :
    latentCondFrontdoorLaw κU κM κY w a B =
      ∫⁻ u, ∫⁻ m, κY ((w, u), m) B ∂(κM (w, a)) ∂(κU w) := by
  rw [latentCondFrontdoorLaw_def, ProbabilityTheory.latentFrontdoorLaw_apply _ _ _ _ hB]
  simp only [Kernel.comap_apply]

/-- `latentCondFrontdoorLaw` preserves $s$-finiteness when `κU`, `κM`, `κY` are $s$-finite. -/
instance instSFiniteLatentCondFrontdoorLaw (κU : Kernel 𝒲 𝒰) [IsSFiniteKernel κU]
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsSFiniteKernel κM]
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) [IsSFiniteKernel κY] (w : 𝒲) (a : 𝒜) :
    SFinite (latentCondFrontdoorLaw κU κM κY w a) := by
  rw [latentCondFrontdoorLaw_def]; infer_instance

/-- `latentCondFrontdoorLaw` is a probability measure for Markov `κU`, `κM`, `κY`. -/
instance instIsProbabilityMeasureLatentCondFrontdoorLaw (κU : Kernel 𝒲 𝒰) [IsMarkovKernel κU]
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsMarkovKernel κM]
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) [IsMarkovKernel κY] (w : 𝒲) (a : 𝒜) :
    IsProbabilityMeasure (latentCondFrontdoorLaw κU κM κY w a) := by
  rw [latentCondFrontdoorLaw_def]; infer_instance

/-- Observable conditional outcome kernel `κ_{Y | W, A, M}^{obs} : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴`
integrating out the latent confounder `u ~ π (w, a')` in `κY ((w, u), m)`. -/
@[expose] noncomputable def obsCondFrontdoorOutcomeKernel (π : Kernel (𝒲 × 𝒜) 𝒰)
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) : Kernel ((𝒲 × 𝒜) × ℳ) 𝒴 :=
  (κY.comap (fun q : 𝒲 × (𝒰 × ℳ) ↦ ((q.1, q.2.1), q.2.2))
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) ∘ₖ
    ((Kernel.id ∥ₖ (π ∥ₖ Kernel.id)).comap (fun p : (𝒲 × 𝒜) × ℳ ↦ (p.1.1, p))
      ((measurable_fst.comp measurable_fst).prodMk measurable_id))

/-- Definitional equation for `obsCondFrontdoorOutcomeKernel`. -/
theorem obsCondFrontdoorOutcomeKernel_def (π : Kernel (𝒲 × 𝒜) 𝒰)
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) :
    obsCondFrontdoorOutcomeKernel π κY =
      (κY.comap (fun q : 𝒲 × (𝒰 × ℳ) ↦ ((q.1, q.2.1), q.2.2))
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))) ∘ₖ
        ((Kernel.id ∥ₖ (π ∥ₖ Kernel.id)).comap (fun p : (𝒲 × 𝒜) × ℳ ↦ (p.1.1, p))
          ((measurable_fst.comp measurable_fst).prodMk measurable_id)) := rfl

/-- Lebesgue-integral evaluation of `obsCondFrontdoorOutcomeKernel π κY ((w, a'), m)` on `B`. -/
theorem obsCondFrontdoorOutcomeKernel_apply_lintegral (π : Kernel (𝒲 × 𝒜) 𝒰)
    [IsSFiniteKernel π] (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a' : 𝒜) (m : ℳ)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    obsCondFrontdoorOutcomeKernel π κY ((w, a'), m) B =
      ∫⁻ u, κY ((w, u), m) B ∂(π (w, a')) := by
  let reidx : 𝒲 × (𝒰 × ℳ) → (𝒲 × 𝒰) × ℳ := fun q ↦ ((q.1, q.2.1), q.2.2)
  have hreidx : Measurable reidx :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  rw [obsCondFrontdoorOutcomeKernel_def, Kernel.comp_apply' _ _ _ hB, Kernel.comap_apply,
    Kernel.parallelComp_apply, Kernel.id_apply,
    lintegral_prod _ ((κY.comap reidx hreidx).measurable_coe hB).aemeasurable]
  dsimp only
  have hmeas_dirac : Measurable (fun x : 𝒲 ↦
      ∫⁻ y : 𝒰 × ℳ, ((κY.comap reidx hreidx) (x, y)) B ∂(π ∥ₖ Kernel.id) ((w, a'), m)) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := Kernel.const 𝒲 ((π ∥ₖ Kernel.id) ((w, a'), m)))
      ((κY.comap reidx hreidx).measurable_coe hB)
  rw [lintegral_dirac' w hmeas_dirac]
  simp only [Kernel.comap_apply, reidx]
  have hslice : Measurable (fun um : 𝒰 × ℳ ↦ κY ((w, um.1), um.2) B) :=
    (κY.measurable_coe hB).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [Kernel.lintegral_parallelComp _ hslice]
  simp only [Kernel.id_apply]
  have h1 (u : 𝒰) : ∫⁻ m', κY ((w, u), m') B ∂Measure.dirac m = κY ((w, u), m) B :=
    lintegral_dirac' m
      ((κY.measurable_coe hB).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id))
  simp_rw [h1]

/-- `obsCondFrontdoorOutcomeKernel` preserves $s$-finiteness. -/
instance instIsSFiniteKernelObsCondFrontdoorOutcomeKernel (π : Kernel (𝒲 × 𝒜) 𝒰)
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) [IsSFiniteKernel κY] :
    IsSFiniteKernel (obsCondFrontdoorOutcomeKernel π κY) := by
  rw [obsCondFrontdoorOutcomeKernel_def]; infer_instance

/-- `obsCondFrontdoorOutcomeKernel` preserves finiteness when `π` and `κY` are finite. -/
instance instIsFiniteKernelObsCondFrontdoorOutcomeKernel (π : Kernel (𝒲 × 𝒜) 𝒰)
    [IsFiniteKernel π] (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) [IsFiniteKernel κY] :
    IsFiniteKernel (obsCondFrontdoorOutcomeKernel π κY) := by
  rw [obsCondFrontdoorOutcomeKernel_def]; infer_instance

/-- `obsCondFrontdoorOutcomeKernel` preserves the Markov property. -/
instance instIsMarkovKernelObsCondFrontdoorOutcomeKernel (π : Kernel (𝒲 × 𝒜) 𝒰)
    [IsMarkovKernel π] (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) [IsMarkovKernel κY] :
    IsMarkovKernel (obsCondFrontdoorOutcomeKernel π κY) := by
  rw [obsCondFrontdoorOutcomeKernel_def]; infer_instance

private lemma obsCondFrontdoorOutcomeKernel_comap_slice (π : Kernel (𝒲 × 𝒜) 𝒰)
    [IsSFiniteKernel π] (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) :
    (obsCondFrontdoorOutcomeKernel π κY).comap (fun am : 𝒜 × ℳ ↦ ((w, am.1), am.2))
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) =
      ProbabilityTheory.obsFrontdoorOutcomeKernel
        (π.comap (fun a' ↦ (w, a')) (measurable_const.prodMk measurable_id))
        (κY.comap (fun um : 𝒰 × ℳ ↦ ((w, um.1), um.2))
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) := by
  ext ⟨a', m⟩ B hB
  rw [Kernel.comap_apply, obsCondFrontdoorOutcomeKernel_apply_lintegral π κY w a' m hB,
    ProbabilityTheory.obsFrontdoorOutcomeKernel_apply_lintegral _ _ a' m hB]
  simp only [Kernel.comap_apply]

/-- Conditional Bayesian-inverse predicate: `π : Kernel (𝒲 × 𝒜) 𝒰` is a conditional Bayesian
inverse of `κX : Kernel (𝒲 × 𝒰) 𝒜` given `κU : Kernel 𝒲 𝒰` if on every covariate fiber `w : 𝒲`,
the `w`-slice of `π` is a Bayesian inverse of the `w`-slice of `κX` with respect to `κU w`. -/
@[expose] def IsCondBayesianInverse (κU : Kernel 𝒲 𝒰) (κX : Kernel (𝒲 × 𝒰) 𝒜)
    (π : Kernel (𝒲 × 𝒜) 𝒰) : Prop :=
  ∀ w : 𝒲, ProbabilityTheory.IsBayesianInverse (κU w)
    (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id))
    (π.comap (fun a' ↦ (w, a')) (measurable_const.prodMk measurable_id))

/-- Definitional equation for `IsCondBayesianInverse`. -/
theorem isCondBayesianInverse_def (κU : Kernel 𝒲 𝒰) (κX : Kernel (𝒲 × 𝒰) 𝒜)
    (π : Kernel (𝒲 × 𝒜) 𝒰) :
    IsCondBayesianInverse κU κX π =
      (∀ w : 𝒲, ProbabilityTheory.IsBayesianInverse (κU w)
        (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id))
        (π.comap (fun a' ↦ (w, a')) (measurable_const.prodMk measurable_id))) := rfl

/-- Characterization of `IsCondBayesianInverse κU κX π`. -/
@[simp, grind =] theorem isCondBayesianInverse_iff {κU : Kernel 𝒲 𝒰} {κX : Kernel (𝒲 × 𝒰) 𝒜}
    {π : Kernel (𝒲 × 𝒜) 𝒰} :
    IsCondBayesianInverse κU κX π ↔
      ∀ w : 𝒲, ProbabilityTheory.IsBayesianInverse (κU w)
        (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id))
        (π.comap (fun a' ↦ (w, a')) (measurable_const.prodMk measurable_id)) := .rfl

/-- **Measure-theoretic conditional front-door adjustment theorem**: when `κX` is a Markov
treatment mechanism and `π` is an $s$-finite conditional Bayesian inverse of `(κU, κX)`, the
observable conditional front-door adjustment measure coincides on every covariate fiber `w : 𝒲`
and intervention `a : 𝒜` with the true latent interventional law
`latentCondFrontdoorLaw κU κM κY w a`. -/
theorem condFrontdoorMeasure_obsOutcomeKernel (κU : Kernel 𝒲 𝒰) [IsSFiniteKernel κU]
    {κX : Kernel (𝒲 × 𝒰) 𝒜} [IsMarkovKernel κX]
    {π : Kernel (𝒲 × 𝒜) 𝒰} [IsSFiniteKernel π]
    (hπ : IsCondBayesianInverse κU κX π)
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsSFiniteKernel κM]
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) :
    condFrontdoorMeasure
      (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id) ∘ₖ κU)
      κM (obsCondFrontdoorOutcomeKernel π κY) w a =
      latentCondFrontdoorLaw κU κM κY w a := by
  rw [condFrontdoorMeasure_def, latentCondFrontdoorLaw_def, Kernel.comp_apply,
    obsCondFrontdoorOutcomeKernel_comap_slice]
  exact ProbabilityTheory.frontdoorMeasure_obsFrontdoorOutcomeKernel (hπ w) _ _ a

/-- Fiberwise corollary of `condFrontdoorMeasure_obsOutcomeKernel` parameterized by an explicit
observable treatment kernel `κA : Kernel 𝒲 𝒜` satisfying `κA w = κX((w, ·)) ∘ₘ κU w`. -/
theorem condFrontdoorMeasure_obsOutcomeKernel_of_eq (κU : Kernel 𝒲 𝒰) [IsSFiniteKernel κU]
    (κA : Kernel 𝒲 𝒜) {κX : Kernel (𝒲 × 𝒰) 𝒜} [IsMarkovKernel κX]
    (hκA : ∀ w : 𝒲, κA w =
      (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id)) ∘ₘ κU w)
    {π : Kernel (𝒲 × 𝒜) 𝒰} [IsSFiniteKernel π]
    (hπ : IsCondBayesianInverse κU κX π)
    (κM : Kernel (𝒲 × 𝒜) ℳ) [IsSFiniteKernel κM]
    (κY : Kernel ((𝒲 × 𝒰) × ℳ) 𝒴) (w : 𝒲) (a : 𝒜) :
    condFrontdoorMeasure κA κM (obsCondFrontdoorOutcomeKernel π κY) w a =
      latentCondFrontdoorLaw κU κM κY w a := by
  have heq : condFrontdoorMeasure κA κM (obsCondFrontdoorOutcomeKernel π κY) w a =
      condFrontdoorMeasure
        (κX.comap (fun u ↦ (w, u)) (measurable_const.prodMk measurable_id) ∘ₖ κU)
        κM (obsCondFrontdoorOutcomeKernel π κY) w a := by
    simp only [condFrontdoorMeasure_def, Kernel.comp_apply, hκA w]
  rw [heq]
  exact condFrontdoorMeasure_obsOutcomeKernel κU hπ κM κY w a

end MeasureTheoreticCFD

/-! ### 4. Discrete finite-sum specialization and state-space reduction -/

section DiscreteAndStateSpace

section DiscreteFintype

/-- Transition kernel on countable discrete spaces induced by a weight table `f : α → β → ℝ≥0∞`
with respect to counting measure. -/
@[expose] noncomputable def discreteKernel {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β → ℝ≥0∞) : Kernel α β :=
  Kernel.ofFunOfCountable (fun a ↦ Measure.count.withDensity (f a))

/-- Definitional equation for `discreteKernel`. -/
theorem discreteKernel_def {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β → ℝ≥0∞) :
    discreteKernel f = Kernel.ofFunOfCountable (fun a ↦ Measure.count.withDensity (f a)) := rfl

/-- Singleton evaluation of `discreteKernel f a` equals `f a b`. -/
@[simp, grind =] theorem discreteKernel_apply {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → β → ℝ≥0∞) (a : α) (b : β) :
    discreteKernel f a {b} = f a b := by
  change (Measure.count.withDensity (f a)) {b} = f a b
  rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma lintegral_discreteKernel {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → β → ℝ≥0∞) (a : α) (g : β → ℝ≥0∞) :
    ∫⁻ b, g b ∂(discreteKernel f a) = ∑ b : β, g b * f a b := by
  change ∫⁻ b, g b ∂(Measure.count.withDensity (f a)) = ∑ b : β, g b * f a b
  rw [lintegral_withDensity_eq_lintegral_mul₀ (Measurable.of_discrete.aemeasurable)
      (Measurable.of_discrete.aemeasurable),
    lintegral_count, tsum_fintype]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

private lemma isFiniteKernel_discreteKernel {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → β → ℝ≥0∞) (hf : ∀ a b, f a b ≠ ∞) : IsFiniteKernel (discreteKernel f) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hlt : ∑ a' : α, ∑ b : β, f a' b < ∞ :=
    ENNReal.sum_lt_top.mpr fun a' _ ↦ ENNReal.sum_lt_top.mpr fun b _ ↦ (hf a' b).lt_top
  refine ⟨⟨1 + ∑ a' : α, ∑ b : β, f a' b, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hlt⟩,
    fun a ↦ ?_⟩⟩
  change (Measure.count.withDensity (f a)) Set.univ ≤ 1 + ∑ a' : α, ∑ b : β, f a' b
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count, tsum_fintype]
  exact (Finset.single_le_sum (f := fun a' : α ↦ ∑ b : β, f a' b)
    (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

/-- Discrete finite-sum evaluation of `condFrontdoorMeasure`: for finite discrete spaces and
probability mass functions `pW`, `pA_W`, `pM_AW`, `pY_AMW` (assuming `pA_W w a' ≠ ∞`),
integrating `condFrontdoorMeasure` on `{y}` against `Measure.count.withDensity pW` produces the
exact three-fold finite sum over `(w, m, a')`. -/
theorem condFrontdoorMeasure_fintype_apply
    {𝒲 𝒜 ℳ 𝒴 : Type*}
    [Fintype 𝒲] [Fintype 𝒜] [Fintype ℳ]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (pW : 𝒲 → ℝ≥0∞) (pA_W : 𝒲 → 𝒜 → ℝ≥0∞) (hpA_fin : ∀ w a', pA_W w a' ≠ ∞)
    (pM_AW : 𝒜 → 𝒲 → ℳ → ℝ≥0∞) (pY_AMW : 𝒜 → ℳ → 𝒲 → 𝒴 → ℝ≥0∞)
    (a : 𝒜) (y : 𝒴) :
    ∫⁻ w, condFrontdoorMeasure
        (discreteKernel pA_W)
        (discreteKernel (fun wa : 𝒲 × 𝒜 ↦ pM_AW wa.2 wa.1))
        (discreteKernel (fun wam : (𝒲 × 𝒜) × ℳ ↦ pY_AMW wam.1.2 wam.2 wam.1.1))
        w a {y} ∂(Measure.count.withDensity pW) =
      ∑ w : 𝒲, ∑ m : ℳ, ∑ a' : 𝒜,
        pY_AMW a' m w y * pA_W w a' * pM_AW a w m * pW w := by
  have hfin : IsFiniteKernel (discreteKernel pA_W) := isFiniteKernel_discreteKernel pA_W hpA_fin
  rw [lintegral_withDensity_eq_lintegral_mul₀ (Measurable.of_discrete.aemeasurable)
      (Measurable.of_discrete.aemeasurable),
    lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Pi.mul_apply]
  rw [condFrontdoorMeasure_apply _ _ _ w a (measurableSet_singleton y),
    lintegral_discreteKernel]
  simp_rw [lintegral_discreteKernel, discreteKernel_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ ↦ by ring

/-- Discrete finite-sum conditional front-door identification identity: under the conditional
Bayes relation `pA_W w a' * pU_AW w a' u = pU_W w u * pA_UW w u a'` and the observable outcome
marginalization `pY_AMW a' m w y = ∑ u, pY_UMW u m w y * pU_AW w a' u`, the finite-sum
conditional front-door formula recovers the latent interventional sum over `(w, u, m)`. -/
theorem condFrontdoorMeasure_fintype_sum
    {𝒲 𝒰 𝒜 ℳ 𝒴 : Type*}
    [Fintype 𝒲] [Fintype 𝒰] [Fintype 𝒜] [Fintype ℳ]
    (pW : 𝒲 → ℝ≥0∞) (pU_W : 𝒲 → 𝒰 → ℝ≥0∞)
    (pA_UW : 𝒲 → 𝒰 → 𝒜 → ℝ≥0∞) (pA_W : 𝒲 → 𝒜 → ℝ≥0∞)
    (pU_AW : 𝒲 → 𝒜 → 𝒰 → ℝ≥0∞)
    (pM_AW : 𝒜 → 𝒲 → ℳ → ℝ≥0∞)
    (pY_UMW : 𝒰 → ℳ → 𝒲 → 𝒴 → ℝ≥0∞)
    (pY_AMW : 𝒜 → ℳ → 𝒲 → 𝒴 → ℝ≥0∞)
    (hbayes : ∀ w a' u, pA_W w a' * pU_AW w a' u = pU_W w u * pA_UW w u a')
    (hsumA : ∀ w u, ∑ a' : 𝒜, pA_UW w u a' = 1)
    (hobsY : ∀ a' m w y, pY_AMW a' m w y = ∑ u : 𝒰, pY_UMW u m w y * pU_AW w a' u)
    (a : 𝒜) (y : 𝒴) :
    ∑ w : 𝒲, ∑ m : ℳ, ∑ a' : 𝒜,
      pY_AMW a' m w y * pA_W w a' * pM_AW a w m * pW w =
      ∑ w : 𝒲, ∑ u : 𝒰, ∑ m : ℳ,
        pY_UMW u m w y * pM_AW a w m * pU_W w u * pW w := by
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  calc
    ∑ m : ℳ, ∑ a' : 𝒜, pY_AMW a' m w y * pA_W w a' * pM_AW a w m * pW w
      = ∑ m : ℳ, ∑ a' : 𝒜, ∑ u : 𝒰,
          pY_UMW u m w y * (pA_W w a' * pU_AW w a' u) * pM_AW a w m * pW w := by
        simp_rw [hobsY, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a' _ ↦
          Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ m : ℳ, ∑ a' : 𝒜, ∑ u : 𝒰,
          pY_UMW u m w y * pU_W w u * pA_UW w u a' * pM_AW a w m * pW w := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a' _ ↦
          Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hbayes]
        ring
    _ = ∑ u : 𝒰, ∑ m : ℳ,
          pY_UMW u m w y * pM_AW a w m * pU_W w u * pW w * (∑ a' : 𝒜, pA_UW w u a') := by
        conv_lhs => enter [2, m]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
    _ = ∑ u : 𝒰, ∑ m : ℳ, pY_UMW u m w y * pM_AW a w m * pU_W w u * pW w := by
        simp [hsumA]

end DiscreteFintype

section StateSpaceReduction

variable {𝒲_lat 𝒲_obs 𝒜 ℳ 𝒴 : Type*}
  [MeasurableSpace 𝒲_lat] [MeasurableSpace 𝒲_obs]
  [MeasurableSpace 𝒜] [MeasurableSpace ℳ] [MeasurableSpace 𝒴]

/-- **State-space filtering adjustment reduction**: when the conditioning context splits as
`W = 𝒲_lat × 𝒲_obs` (representing latent current state `z_t` and observed history `(y_t, o)`),
`κA` is a Markov treatment policy, the outcome kernel `κY` depends only on the future latent
state `m : ℳ` via `κObs : Kernel ℳ 𝒴`, and the mediator kernel `κM` depends only on
`(z_t, a) : 𝒲_lat × 𝒜` via `κDyn : Kernel (𝒲_lat × 𝒜) ℳ`, integrating `condFrontdoorMeasure`
against the filtering kernel `κFilt : Kernel 𝒲_obs 𝒲_lat` reduces to the two-step state-space
forecasting integral over `z_t ~ κFilt hist` and `z_ts ~ κDyn (z_t, a)`. -/
theorem condFrontdoorMeasure_stateSpace_eq
    (κA : Kernel (𝒲_lat × 𝒲_obs) 𝒜) [IsMarkovKernel κA]
    (κDyn : Kernel (𝒲_lat × 𝒜) ℳ) (κObs : Kernel ℳ 𝒴)
    (κFilt : Kernel 𝒲_obs 𝒲_lat) (hist : 𝒲_obs) (a : 𝒜)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    ∫⁻ z_t, condFrontdoorMeasure κA
        (κDyn.comap (fun p : (𝒲_lat × 𝒲_obs) × 𝒜 ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (κObs.comap Prod.snd measurable_snd)
        (z_t, hist) a B ∂(κFilt hist) =
      ∫⁻ z_t, ∫⁻ z_ts, κObs z_ts B ∂(κDyn (z_t, a)) ∂(κFilt hist) := by
  refine lintegral_congr fun z_t ↦ ?_
  rw [condFrontdoorMeasure_apply _ _ _ _ _ hB]
  simp only [Kernel.comap_apply, lintegral_const, measure_univ, mul_one]

end StateSpaceReduction

end DiscreteAndStateSpace

end Papers.arxiv_2604_26070
