module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léo Baty, Axel Parmentier, "Managing delay
   in tail assignment: from minimum turn time to stochastic routing at Air France",
   arXiv:2602.10866v1, https://arxiv.org/abs/2602.10866v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.GesselViennot
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2602_10866.DelayModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk Delay Propagation, Sample Average Approximation, and Set-Partitioning Master

This module formalizes Section 2.5, Section 3.3, and the shared set-partitioning master definitions
of Section 4.1 / Appendix A.3.1 (`main.tex:213–221, 312–348, 1024–1031`) of Baty and Parmentier
(`arXiv:2602.10866v1`) under standard Lean axioms:

1. **Walk-level delay propagation and scenario leg delay costs**: per-arc delay propagation
   `arcPropDelay`, parameterized walk propagation `walkPropDelayFrom` and `walkPropDelay`,
   leg-only delay cost `actLegDelayCost` (Remark 1), `vertexScenarioDelayCost`, and walk scenario
   delay cost `walkScenarioDelayCostFrom` and `walkScenarioDelayCost` with concatenation and
   monotonicity properties.
2. **Sample average approximation (SAA) objective**: route SAA delay cost `routeSAADelayCost`,
   total route cost `routeTotalCost`, and fleet-wide SAA objective `decisionTotalSAACost`.
3. **Activity arrival delays and leg-summed equivalence**: route activity arrival delay
   `routeActivityArrDelay`, fleet activity arrival delay `decisionArrDelay`, stepwise arrival-delay
   propagation across route arcs, and equivalence between route-summed and leg-summed SAA delay
   costs (`sum_walkScenarioDelayCost_eq_legs_sum`, `decisionTotalSAACost_eq_legs_sum`).
4. **Finite route enumeration and set-partitioning master predicates**: finite route sets
   `allRoutesFinset`, binary route-selection constraints `IsSetPartitioningMIPFeasible`, and
   route-weighted master objective `setPartitioningMIPObj`.

## Main declarations

- `Papers.arxiv_2602_10866.arcPropDelay`, `Papers.arxiv_2602_10866.walkPropDelayFrom`,
  `Papers.arxiv_2602_10866.walkPropDelay`
- `Papers.arxiv_2602_10866.actLegDelayCost`, `Papers.arxiv_2602_10866.vertexScenarioDelayCost`,
  `Papers.arxiv_2602_10866.walkScenarioDelayCostFrom`,
  `Papers.arxiv_2602_10866.walkScenarioDelayCost`
- `Papers.arxiv_2602_10866.routeSAADelayCost`, `Papers.arxiv_2602_10866.routeTotalCost`,
  `Papers.arxiv_2602_10866.decisionTotalSAACost`,
  `Papers.arxiv_2602_10866.decisionTotalSAACost_eq`
- `Papers.arxiv_2602_10866.routeActivityArrDelay`, `Papers.arxiv_2602_10866.decisionArrDelay`,
  `Papers.arxiv_2602_10866.decisionArrDelay_eq_of_source_arrow`,
  `Papers.arxiv_2602_10866.decisionArrDelay_eq_of_act_arrow`,
  `Papers.arxiv_2602_10866.sum_walkScenarioDelayCost_eq_legs_sum`,
  `Papers.arxiv_2602_10866.decisionTotalSAACost_eq_legs_sum`
- `Papers.arxiv_2602_10866.allRoutesFinset`,
  `Papers.arxiv_2602_10866.IsSetPartitioningMIPFeasible`,
  `Papers.arxiv_2602_10866.setPartitioningMIPObj`

## Source correspondence

- `main.tex`, Section 2.4–2.5, Remark 1, eq. (5)
  (`main.tex:209–221`), Section 3.3, eqs. (15)–(16) (`main.tex:312–325`), Section 4.1, eq. (17)
  (`main.tex:330–348`), and Appendix A.3.1, eq. (40) (`main.tex:1024–1031`): `arcPropDelay`,
  `walkPropDelayFrom`, `walkPropDelay`, `actLegDelayCost`, `vertexScenarioDelayCost`,
  `walkScenarioDelayCostFrom`, `walkScenarioDelayCost`, `routeSAADelayCost`, `routeTotalCost`,
  `decisionTotalSAACost`, `decisionTotalSAACost_eq`, `routeActivityArrDelay`, `decisionArrDelay`,
  `decisionArrDelay_eq_of_source_arrow`, `decisionArrDelay_eq_of_act_arrow`,
  `sum_walkScenarioDelayCost_eq_legs_sum`, `decisionTotalSAACost_eq_legs_sum`,
  `allRoutesFinset`, `IsSetPartitioningMIPFeasible`, `setPartitioningMIPObj`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2602_10866

/-! ### 1. Walk-Level Delay Propagation and Scenario Delay Costs -/

section SAAWalkCosts
variable {I V K Scen : Type*} (S : ActivitySchedule I V K) (cDelay : DelayCostFunction)
  (ε : V → Scen → ℝ) (s : Scen)

/-- Propagated delay across connection arc `(u, w)` in scenario `s` from incoming propagated delay
`d`. -/
def arcPropDelay (u w : ConnVertex V) (d : ℝ) : ℝ :=
  match u, w with
  | .act v, .act v' => max (ε v s + d - S.slack v v') 0
  | _, _ => 0

@[simp, grind =] theorem arcPropDelay_act_act (v v' : V) (d : ℝ) :
    arcPropDelay S ε s (.act v) (.act v') d = max (ε v s + d - S.slack v v') 0 := by rfl
@[simp, grind =] theorem arcPropDelay_source (w : ConnVertex V) (d : ℝ) :
    arcPropDelay S ε s .source w d = 0 := by rfl
@[simp, grind =] theorem arcPropDelay_act_sink (v : V) (d : ℝ) :
    arcPropDelay S ε s (.act v) .sink d = 0 := by rfl
@[simp, grind =] theorem arcPropDelay_act_source (v : V) (d : ℝ) :
    arcPropDelay S ε s (.act v) .source d = 0 := by rfl
@[simp, grind =] theorem arcPropDelay_sink (w : ConnVertex V) (d : ℝ) :
    arcPropDelay S ε s .sink w d = 0 := by rfl

theorem arcPropDelay_nonneg (u w : ConnVertex V) (d : ℝ) : 0 ≤ arcPropDelay S ε s u w d := by
  cases u <;> cases w <;> simp

/-- `arcPropDelay S ε s u w` belongs to `Optimization.IsMonoConvexPWL` for every arc `(u, w)`. -/
theorem isMonoConvexPWL_arcPropDelay (u w : ConnVertex V) :
    Optimization.IsMonoConvexPWL (arcPropDelay S ε s u w) := by
  cases u with
  | source => exact Optimization.isMonoConvexPWL_const le_rfl
  | sink => exact Optimization.isMonoConvexPWL_const le_rfl
  | act v =>
    cases w with
    | source => exact Optimization.isMonoConvexPWL_const le_rfl
    | sink => exact Optimization.isMonoConvexPWL_const le_rfl
    | act v' =>
      have heq : arcPropDelay S ε s (.act v) (.act v') =
          fun d ↦ max (1 * d + (ε v s - S.slack v v')) 0 := by
        ext d; rw [arcPropDelay_act_act]; congr 1; ring
      rw [heq]; exact Optimization.isMonoConvexPWL_hinge 1 (ε v s - S.slack v v') zero_le_one

/-- `arcPropDelay S ε s u w` is monotone in the incoming propagated delay `d`. -/
theorem monotone_arcPropDelay (u w : ConnVertex V) : Monotone (arcPropDelay S ε s u w) :=
  (isMonoConvexPWL_arcPropDelay S ε s u w).monotone

/-- Propagated delay at endpoint `y` of a walk `p : x ⟶ y` starting from incoming delay `d₀` at
`x`. -/
def walkPropDelayFrom {G : Digraph (ConnVertex V)} (d₀ : ℝ) {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) : ℝ :=
  @Quiver.Path.rec (ConnVertex V) ⟨G.AdjHom⟩ x (fun _ _ ↦ ℝ) d₀
    (fun {u w} _ _ d ↦ arcPropDelay S ε s u w d) y p

@[simp, grind =] theorem walkPropDelayFrom_nil {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    (x : ConnVertex V) :
    walkPropDelayFrom S ε s d₀
      (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk G.AdjHom x x) = d₀ := by rfl

@[simp, grind =] theorem walkPropDelayFrom_cons {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    {x u w : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x u) (e : G.AdjHom u w) :
    walkPropDelayFrom S ε s d₀ (p.cons e) =
      arcPropDelay S ε s u w (walkPropDelayFrom S ε s d₀ p) := by rfl

@[simp, grind =] theorem walkPropDelayFrom_comp {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    {x y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y)
    (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkPropDelayFrom S ε s d₀ (p.comp q) =
      walkPropDelayFrom S ε s (walkPropDelayFrom S ε s d₀ p) q := by
  induction q with
  | nil => rfl
  | @cons u w q' e ih =>
    change arcPropDelay S ε s u w (walkPropDelayFrom S ε s d₀ (p.comp q')) =
      arcPropDelay S ε s u w (walkPropDelayFrom S ε s (walkPropDelayFrom S ε s d₀ p) q')
    rw [ih]

/-- `walkPropDelayFrom` is monotone in the initial propagated delay `d₀`. -/
theorem walkPropDelayFrom_mono {G : Digraph (ConnVertex V)} {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    walkPropDelayFrom S ε s d₁ p ≤ walkPropDelayFrom S ε s d₂ p := by
  induction p with
  | nil => exact hd
  | @cons u w q e ih => exact monotone_arcPropDelay S ε s u w ih

/-- Propagated delay at endpoint `x` of a partial route `p` from `source` to `x` in scenario `s`.
-/
def walkPropDelay {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) : ℝ :=
  walkPropDelayFrom S ε s 0 p

lemma walkPropDelay_def {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) :
    walkPropDelay S ε s p = walkPropDelayFrom S ε s 0 p := by rfl

@[simp, grind =] theorem walkPropDelay_nil {G : Digraph (ConnVertex V)} :
    walkPropDelay S ε s
      (TauCeti.ArrowWalk.nil ConnVertex.source : TauCeti.ArrowWalk G.AdjHom .source .source) = 0 :=
  by rfl

@[simp, grind =] theorem walkPropDelay_cons {G : Digraph (ConnVertex V)} {u w : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source u) (e : G.AdjHom u w) :
    walkPropDelay S ε s (p.cons e) = arcPropDelay S ε s u w (walkPropDelay S ε s p) := by rfl

@[simp, grind =] theorem walkPropDelay_comp {G : Digraph (ConnVertex V)} {y z : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source y) (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkPropDelay S ε s (p.comp q) = walkPropDelayFrom S ε s (walkPropDelay S ε s p) q :=
  walkPropDelayFrom_comp S ε s 0 p q

/-- Propagated delay along any partial walk from `source` is non-negative. -/
theorem walkPropDelay_nonneg {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) : 0 ≤ walkPropDelay S ε s p := by
  induction p with
  | nil => exact le_rfl
  | @cons u w q e _ => rw [walkPropDelay_cons]; exact arcPropDelay_nonneg S ε s u w _

/-- Pushing a walk along a spanning subdigraph inclusion preserves `walkPropDelay`. -/
@[simp] theorem walkPropDelay_mapArrowWalk_id {H G : Digraph (ConnVertex V)} (hle : H ≤ G)
    {x : ConnVertex V} (p : TauCeti.ArrowWalk H.AdjHom .source x) :
    walkPropDelay S ε s (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom G) p) =
      walkPropDelay S ε s p := by
  induction p with
  | nil => rfl
  | @cons u w q e ih =>
    change walkPropDelay S ε s
      (TauCeti.ArrowWalk.cons (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom G) q)
        ⟨hle e.down⟩) = _
    rw [walkPropDelay_cons, walkPropDelay_cons, ih]; rfl

/-- Delay cost incurred by activity `v` at arrival delay `arrDel`, charging `cDelay arrDel` when
`v ∈ S.legs` and `0` on maintenances. -/
noncomputable def actLegDelayCost (v : V) (arrDel : ℝ) : ℝ :=
  by classical exact if v ∈ S.legs then cDelay arrDel else 0

@[simp] theorem actLegDelayCost_of_mem_legs {v : V} (hv : v ∈ S.legs) (arrDel : ℝ) :
    actLegDelayCost S cDelay v arrDel = cDelay arrDel := by simp [actLegDelayCost, hv]
@[simp] theorem actLegDelayCost_of_not_mem_legs {v : V} (hv : v ∉ S.legs) (arrDel : ℝ) :
    actLegDelayCost S cDelay v arrDel = 0 := by simp [actLegDelayCost, hv]

theorem actLegDelayCost_nonneg (v : V) (arrDel : ℝ) : 0 ≤ actLegDelayCost S cDelay v arrDel := by
  classical by_cases hv : v ∈ S.legs <;> simp [actLegDelayCost, hv, cDelay.eval_nonneg]

theorem monotone_actLegDelayCost (v : V) : Monotone (actLegDelayCost S cDelay v) := by
  intro x y hxy
  by_cases hv : v ∈ S.legs
  · rw [actLegDelayCost_of_mem_legs S cDelay hv, actLegDelayCost_of_mem_legs S cDelay hv]
    exact cDelay.monotone_eval hxy
  · rw [actLegDelayCost_of_not_mem_legs S cDelay hv, actLegDelayCost_of_not_mem_legs S cDelay hv]

/-- Scenario delay cost incurred when leaving vertex `u` with incoming propagated delay `d`. -/
noncomputable def vertexScenarioDelayCost (u : ConnVertex V) (d : ℝ) : ℝ :=
  match u with | .act v => actLegDelayCost S cDelay v (ε v s + d) | _ => 0

@[simp, grind =] theorem vertexScenarioDelayCost_source (d : ℝ) :
    vertexScenarioDelayCost S cDelay ε s .source d = 0 := by rfl
@[simp, grind =] theorem vertexScenarioDelayCost_sink (d : ℝ) :
    vertexScenarioDelayCost S cDelay ε s .sink d = 0 := by rfl
@[simp, grind =] theorem vertexScenarioDelayCost_act (v : V) (d : ℝ) :
    vertexScenarioDelayCost S cDelay ε s (.act v) d = actLegDelayCost S cDelay v (ε v s + d) := by
  rfl

/-- `vertexScenarioDelayCost S cDelay ε s u` belongs to `Optimization.IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_vertexScenarioDelayCost (u : ConnVertex V) :
    Optimization.IsMonoConvexPWL (vertexScenarioDelayCost S cDelay ε s u) := by
  cases u with
  | source => exact Optimization.isMonoConvexPWL_const le_rfl
  | sink => exact Optimization.isMonoConvexPWL_const le_rfl
  | act v =>
    classical
    by_cases hv : v ∈ S.legs
    · have heq : vertexScenarioDelayCost S cDelay ε s (.act v) =
          fun d ↦ cDelay (1 * d + ε v s) := by
        ext d; simp [hv, add_comm, one_mul]
      rw [heq]; exact cDelay.isMonoConvexPWL_eval.comp_affine zero_le_one (ε v s)
    · have heq : vertexScenarioDelayCost S cDelay ε s (.act v) = fun _ ↦ 0 := by
        ext d; simp [hv]
      rw [heq]; exact Optimization.isMonoConvexPWL_const le_rfl

/-- `vertexScenarioDelayCost S cDelay ε s u` is monotone in `d`. -/
theorem monotone_vertexScenarioDelayCost (u : ConnVertex V) :
    Monotone (vertexScenarioDelayCost S cDelay ε s u) :=
  (isMonoConvexPWL_vertexScenarioDelayCost S cDelay ε s u).monotone

/-- Accumulated scenario leg delay cost along an arbitrary walk `p : x ⟶ y` starting from incoming
propagated delay `d₀` at `x`. -/
noncomputable def walkScenarioDelayCostFrom {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    {x y : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y) : ℝ :=
  @Quiver.Path.rec (ConnVertex V) ⟨G.AdjHom⟩ x (fun _ _ ↦ ℝ) 0
    (fun {u _} q _ acc ↦
      acc + vertexScenarioDelayCost S cDelay ε s u (walkPropDelayFrom S ε s d₀ q)) y p

@[simp, grind =] theorem walkScenarioDelayCostFrom_nil {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    (x : ConnVertex V) :
    walkScenarioDelayCostFrom S cDelay ε s d₀
      (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk G.AdjHom x x) = 0 := by rfl

@[simp, grind =] theorem walkScenarioDelayCostFrom_cons {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    {x u w : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x u) (e : G.AdjHom u w) :
    walkScenarioDelayCostFrom S cDelay ε s d₀ (p.cons e) =
      walkScenarioDelayCostFrom S cDelay ε s d₀ p +
        vertexScenarioDelayCost S cDelay ε s u (walkPropDelayFrom S ε s d₀ p) := by rfl

@[simp, grind =] theorem walkScenarioDelayCostFrom_comp {G : Digraph (ConnVertex V)} (d₀ : ℝ)
    {x y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y)
    (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkScenarioDelayCostFrom S cDelay ε s d₀ (p.comp q) =
      walkScenarioDelayCostFrom S cDelay ε s d₀ p +
        walkScenarioDelayCostFrom S cDelay ε s (walkPropDelayFrom S ε s d₀ p) q := by
  induction q with
  | nil => simp
  | @cons u w q' e ih =>
    change walkScenarioDelayCostFrom S cDelay ε s d₀ (p.comp q') +
        vertexScenarioDelayCost S cDelay ε s u (walkPropDelayFrom S ε s d₀ (p.comp q')) =
      walkScenarioDelayCostFrom S cDelay ε s d₀ p +
        (walkScenarioDelayCostFrom S cDelay ε s (walkPropDelayFrom S ε s d₀ p) q' +
          vertexScenarioDelayCost S cDelay ε s u
            (walkPropDelayFrom S ε s (walkPropDelayFrom S ε s d₀ p) q'))
    rw [ih, walkPropDelayFrom_comp, add_assoc]

/-- `walkScenarioDelayCostFrom` is monotone in the initial propagated delay `d₀`. -/
theorem walkScenarioDelayCostFrom_mono {G : Digraph (ConnVertex V)} {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    walkScenarioDelayCostFrom S cDelay ε s d₁ p ≤
      walkScenarioDelayCostFrom S cDelay ε s d₂ p := by
  induction p with
  | nil => exact le_rfl
  | @cons u w q e ih =>
    rw [walkScenarioDelayCostFrom_cons, walkScenarioDelayCostFrom_cons]
    exact add_le_add ih
      (monotone_vertexScenarioDelayCost S cDelay ε s u (walkPropDelayFrom_mono S ε s q hd))

/-- Accumulated scenario leg delay cost along a partial walk `p` from `source` to `x`. -/
noncomputable def walkScenarioDelayCost {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) : ℝ :=
  walkScenarioDelayCostFrom S cDelay ε s 0 p

lemma walkScenarioDelayCost_def {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) :
    walkScenarioDelayCost S cDelay ε s p = walkScenarioDelayCostFrom S cDelay ε s 0 p := by rfl

@[simp, grind =] theorem walkScenarioDelayCost_nil {G : Digraph (ConnVertex V)} :
    walkScenarioDelayCost S cDelay ε s
      (TauCeti.ArrowWalk.nil ConnVertex.source : TauCeti.ArrowWalk G.AdjHom .source .source) = 0 :=
  by rfl

@[simp, grind =] theorem walkScenarioDelayCost_cons {G : Digraph (ConnVertex V)}
    {u w : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom .source u) (e : G.AdjHom u w) :
    walkScenarioDelayCost S cDelay ε s (p.cons e) =
      walkScenarioDelayCost S cDelay ε s p +
        vertexScenarioDelayCost S cDelay ε s u (walkPropDelay S ε s p) := by rfl

@[simp, grind =] theorem walkScenarioDelayCost_comp {G : Digraph (ConnVertex V)}
    {y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom .source y)
    (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkScenarioDelayCost S cDelay ε s (p.comp q) =
      walkScenarioDelayCost S cDelay ε s p +
        walkScenarioDelayCostFrom S cDelay ε s (walkPropDelay S ε s p) q :=
  walkScenarioDelayCostFrom_comp S cDelay ε s 0 p q

/-- Accumulated scenario delay cost along any walk is non-negative. -/
theorem walkScenarioDelayCost_nonneg {G : Digraph (ConnVertex V)} {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) : 0 ≤ walkScenarioDelayCost S cDelay ε s p := by
  induction p with
  | nil => exact le_rfl
  | @cons u _ q e ih =>
    rw [walkScenarioDelayCost_cons]
    refine add_nonneg ih ?_; cases u <;> simp [actLegDelayCost_nonneg]

/-- Pushing a walk along a spanning subdigraph inclusion preserves `walkScenarioDelayCost`. -/
@[simp] theorem walkScenarioDelayCost_mapArrowWalk_id {H G : Digraph (ConnVertex V)} (hle : H ≤ G)
    {x : ConnVertex V} (p : TauCeti.ArrowWalk H.AdjHom .source x) :
    walkScenarioDelayCost S cDelay ε s
        (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom G) p) =
      walkScenarioDelayCost S cDelay ε s p := by
  induction p with
  | nil => rfl
  | @cons u w q e ih =>
    change walkScenarioDelayCost S cDelay ε s
      (TauCeti.ArrowWalk.cons (Digraph.Hom.mapArrowWalk (⟨id, fun h ↦ hle h⟩ : H.Hom G) q)
        ⟨hle e.down⟩) = _
    rw [walkScenarioDelayCost_cons, walkScenarioDelayCost_cons, ih, walkPropDelay_mapArrowWalk_id]
    rfl

end SAAWalkCosts

/-! ### 2. Sample Average Approximation Objective -/

section SAAObjective
variable {I V K Scen : Type*} (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
  (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
  (ε : V → Scen → ℝ) [Fintype Scen]

/-- Sample-average-approximation expected delay cost of a route `r` across scenarios `Scen`. -/
noncomputable def routeSAADelayCost {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) : ℝ :=
  (∑ s : Scen, walkScenarioDelayCost S cDelay ε s r) / (Fintype.card Scen : ℝ)

lemma routeSAADelayCost_def {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) :
    routeSAADelayCost S cDelay ε r =
      (∑ s : Scen, walkScenarioDelayCost S cDelay ε s r) / (Fintype.card Scen : ℝ) := by rfl

theorem routeSAADelayCost_nonneg {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) : 0 ≤ routeSAADelayCost S cDelay ε r := by
  rw [routeSAADelayCost_def]
  exact div_nonneg (Finset.sum_nonneg fun s _ ↦ walkScenarioDelayCost_nonneg S cDelay ε s r)
    (Nat.cast_nonneg _)

variable [Fintype V] {D : I → Digraph (ConnVertex V)}

/-- Total cost `c^i_r` of route `r` for aircraft `i`, summing operational and SAA delay costs. -/
noncomputable def routeTotalCost (i : I) (r : AircraftRoute D i) : ℝ :=
  routeOperationalCost S legCost connCost i r + routeSAADelayCost S cDelay ε r

lemma routeTotalCost_def (i : I) (r : AircraftRoute D i) :
    routeTotalCost S legCost connCost cDelay ε i r =
      routeOperationalCost S legCost connCost i r + routeSAADelayCost S cDelay ε r := by rfl

variable [Fintype I]

/-- Fleet-wide total SAA cost of a routing decision `routes : ∀ i : I, AircraftRoute D i`. -/
noncomputable def decisionTotalSAACost (routes : ∀ i : I, AircraftRoute D i) : ℝ :=
  ∑ i : I, routeTotalCost S legCost connCost cDelay ε i (routes i)

lemma decisionTotalSAACost_def (routes : ∀ i : I, AircraftRoute D i) :
    decisionTotalSAACost S legCost connCost cDelay ε routes =
      ∑ i : I, routeTotalCost S legCost connCost cDelay ε i (routes i) := by rfl

/-- Fleet-wide SAA cost decomposes into total operational cost across the fleet plus the empirical
mean over scenarios `s : Scen` of fleet-wide scenario delay costs. -/
theorem decisionTotalSAACost_eq (routes : ∀ i : I, AircraftRoute D i) :
    decisionTotalSAACost S legCost connCost cDelay ε routes =
      (∑ i : I, routeOperationalCost S legCost connCost i (routes i)) +
        (∑ s : Scen, ∑ i : I, walkScenarioDelayCost S cDelay ε s (routes i)) /
          (Fintype.card Scen : ℝ) := by
  simp only [decisionTotalSAACost_def, routeTotalCost_def, routeSAADelayCost_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]

end SAAObjective

/-! ### 3. Activity Arrival Delays and Leg-Summed Objective Equivalence -/

section DecisionArrDelay
variable {I V K Scen : Type*} (S : ActivitySchedule I V K) (ε : V → Scen → ℝ) (s : Scen)

private lemma exists_prefix_sfx_of_mem_vertices_ne_target {G : Digraph (ConnVertex V)}
    {z : ConnVertex V} (q : TauCeti.ArrowWalk G.AdjHom .source z) {v : V}
    (hv : ConnVertex.act v ∈ q.vertices) (hne : ConnVertex.act v ≠ z) :
    ∃ (p : TauCeti.ArrowWalk G.AdjHom .source (.act v))
      (sfx : TauCeti.ArrowWalk G.AdjHom (.act v) z), q = p.comp sfx := by
  obtain ⟨y', h, hmem, -⟩ := exists_outgoing_arrow_of_mem_vertices_of_ne q hv hne
  obtain ⟨p, q₂, hq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
  exact ⟨p, ((TauCeti.ArrowWalk.nil (.act v)).cons ⟨h⟩).comp q₂, hq⟩

/-- Arrival delay `ξ^a_{v, s}` of a visited activity `v` along a route `r` in an acyclic digraph
`G`, evaluated as `ε v s + walkPropDelay S ε s p` at the unique prefix walk `p : source ⟶ act v` of
`r`. -/
noncomputable def routeActivityArrDelay {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) {v : V} (hv : routeVisits r v) : ℝ :=
  ε v s + walkPropDelay S ε s
    (exists_prefix_sfx_of_mem_vertices_ne_target r (routeVisits_iff.mp hv)
      (ConnVertex.act_ne_sink v)).choose

/-- On an acyclic digraph `G`, `routeActivityArrDelay` agrees with `ε v s + walkPropDelay S ε s p`
for every prefix decomposition `r = p.comp sfx` at `act v`. -/
theorem routeActivityArrDelay_eq_of_comp {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic)
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) {v : V} (hv : routeVisits r v)
    {p : TauCeti.ArrowWalk G.AdjHom .source (.act v)}
    {sfx : TauCeti.ArrowWalk G.AdjHom (.act v) .sink} (hr : r = p.comp sfx) :
    routeActivityArrDelay S ε s r hv = ε v s + walkPropDelay S ε s p := by
  unfold routeActivityArrDelay
  have hp_eq := prefix_walk_unique_of_comp_eq hG
    ((exists_prefix_sfx_of_mem_vertices_ne_target r (routeVisits_iff.mp hv)
      (ConnVertex.act_ne_sink v)).choose_spec.choose_spec.symm.trans hr)
  rw [hp_eq]

private lemma walkScenarioDelayCost_eq_sum_prefixes {G : Digraph (ConnVertex V)} [Fintype V]
    [DecidableEq V] (cDelay : DelayCostFunction) (hG : G.IsAcyclic) {z : ConnVertex V}
    (q : TauCeti.ArrowWalk G.AdjHom .source z) (val : V → ℝ)
    (hval : ∀ (v : V) (p : TauCeti.ArrowWalk G.AdjHom .source (.act v))
      (sfx : TauCeti.ArrowWalk G.AdjHom (.act v) z),
      q = p.comp sfx → val v = ε v s + walkPropDelay S ε s p) :
    walkScenarioDelayCost S cDelay ε s q =
      ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ ConnVertex.act ℓ ∈ q.arrows.map (fun e ↦ e.1)),
        cDelay (val ℓ) := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil]
  | @cons u w q' e ih =>
    let q₀ : TauCeti.ArrowWalk G.AdjHom .source u := q'
    let qe : TauCeti.ArrowWalk G.AdjHom .source w := TauCeti.ArrowWalk.cons q₀ e
    have hnodup : qe.vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def _).mp (hG.isPath_arrowWalk _)
    have hnodup_src : (qe.arrows.map (fun a ↦ a.1)).Nodup := by
      rw [arrowWalk_vertices_eq_map_source_append] at hnodup
      exact (List.nodup_append.mp hnodup).1
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton] at hnodup_src
    have hu_not_mem : u ∉ q₀.arrows.map (fun a ↦ a.1) := fun hmem ↦
      (List.nodup_append.mp hnodup_src).2.2 u hmem u (List.mem_singleton.mpr rfl) rfl
    have ih' := ih fun v p sfx hq' ↦
      hval v p (TauCeti.ArrowWalk.cons sfx e) (by rw [hq']; rfl)
    change walkScenarioDelayCost S cDelay ε s qe =
      ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ ConnVertex.act ℓ ∈ qe.arrows.map (fun e ↦ e.1)),
        cDelay (val ℓ)
    rw [walkScenarioDelayCost_cons]
    change walkScenarioDelayCost S cDelay ε s q' + _ = _
    rw [ih']
    cases u with
    | source =>
      have hflt : S.legsFinset.filter
          (fun ℓ ↦ ConnVertex.act ℓ ∈ qe.arrows.map (fun a ↦ a.1)) =
          S.legsFinset.filter (fun ℓ ↦ ConnVertex.act ℓ ∈ q₀.arrows.map (fun a ↦ a.1)) := by
        ext ℓ; simp [qe, q₀, TauCeti.ArrowWalk.arrows_cons]
      rw [hflt]; simp [q₀]
    | sink =>
      have hflt : S.legsFinset.filter
          (fun ℓ ↦ ConnVertex.act ℓ ∈ qe.arrows.map (fun a ↦ a.1)) =
          S.legsFinset.filter (fun ℓ ↦ ConnVertex.act ℓ ∈ q₀.arrows.map (fun a ↦ a.1)) := by
        ext ℓ; simp [qe, q₀, TauCeti.ArrowWalk.arrows_cons]
      rw [hflt]; simp [q₀]
    | act v₀ =>
      have hv₀_val : val v₀ = ε v₀ s + walkPropDelay S ε s q₀ :=
        hval v₀ q₀ ((TauCeti.ArrowWalk.nil (ConnVertex.act v₀)).cons e) rfl
      by_cases hv₀ : v₀ ∈ S.legs
      · have hflt : S.legsFinset.filter
            (fun ℓ ↦ ConnVertex.act ℓ ∈ qe.arrows.map (fun a ↦ a.1)) =
            insert v₀ (S.legsFinset.filter
              (fun ℓ ↦ ConnVertex.act ℓ ∈ q₀.arrows.map (fun a ↦ a.1))) := by
          ext ℓ
          simp only [qe, q₀, Finset.mem_filter, Finset.mem_insert, ActivitySchedule.mem_legsFinset,
            TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton, ConnVertex.act_inj]
          exact ⟨fun ⟨hℓ, h⟩ ↦ h.elim (fun hp ↦ Or.inr ⟨hℓ, hp⟩) Or.inl,
            fun h ↦ h.elim (fun h_eq ↦ ⟨h_eq ▸ hv₀, Or.inr h_eq⟩) fun ⟨hℓ, hp⟩ ↦ ⟨hℓ, Or.inl hp⟩⟩
        have hnot : v₀ ∉ S.legsFinset.filter
            (fun ℓ ↦ ConnVertex.act ℓ ∈ q₀.arrows.map (fun a ↦ a.1)) := by
          simp [hu_not_mem]
        rw [hflt, Finset.sum_insert hnot]
        simp [q₀, hv₀, hv₀_val, add_comm]
      · have hflt : S.legsFinset.filter
            (fun ℓ ↦ ConnVertex.act ℓ ∈ qe.arrows.map (fun a ↦ a.1)) =
            S.legsFinset.filter
              (fun ℓ ↦ ConnVertex.act ℓ ∈ q₀.arrows.map (fun a ↦ a.1)) := by
          ext ℓ
          simp only [qe, q₀, Finset.mem_filter, ActivitySchedule.mem_legsFinset,
            TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton, ConnVertex.act_inj]
          constructor
          · rintro ⟨hℓ, hmem | rfl⟩
            · exact ⟨hℓ, hmem⟩
            · exact (hv₀ hℓ).elim
          · rintro ⟨hℓ, hmem⟩; exact ⟨hℓ, Or.inl hmem⟩
        rw [hflt]; simp [q₀, hv₀]

/-- Arrival delay `ξ^a_{v, s}` of activity `v : V` in scenario `s` under a feasible fleet routing
decision `routes`. -/
noncomputable def decisionArrDelay {D : I → Digraph (ConnVertex V)}
    {routes : ∀ i : I, AircraftRoute D i} (hfeas : IsFeasibleDecision D routes) (v : V) : ℝ :=
  let hv := isFeasibleDecision_iff.mp hfeas v
  routeActivityArrDelay S ε s (routes hv.choose) hv.choose_spec.1

/-- If aircraft `i` visits `v` under `hfeas`, `decisionArrDelay` equals `routeActivityArrDelay` on
`routes i`. -/
theorem decisionArrDelay_eq_routeActivityArrDelay {D : I → Digraph (ConnVertex V)}
    {routes : ∀ i : I, AircraftRoute D i} (hfeas : IsFeasibleDecision D routes)
    {i : I} {v : V} (hv : routeVisits (routes i) v) :
    decisionArrDelay S ε s hfeas v = routeActivityArrDelay S ε s (routes i) hv := by
  unfold decisionArrDelay
  have hi : i = (isFeasibleDecision_iff.mp hfeas v).choose :=
    (isFeasibleDecision_iff.mp hfeas v).choose_spec.2 i hv
  subst hi; rfl

private lemma comp_nil_cons_comp_eq {W : Type*} {Q : W → W → Type*} {a b c d : W}
    (p : TauCeti.ArrowWalk Q a b) (e : Q b c) (q : TauCeti.ArrowWalk Q c d) :
    p.comp (((TauCeti.ArrowWalk.nil b).cons e).comp q) = (p.cons e).comp q := by
  induction q with
  | nil => rfl
  | @cons u w q' e' ih => exact congrArg (fun t ↦ TauCeti.ArrowWalk.cons t e') ih

/-- When aircraft `i`'s route enters `act v` directly from `source`, `decisionArrDelay` equals the
intrinsic root delay `ε v s` (Remark 3). -/
theorem decisionArrDelay_eq_of_source_arrow {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) {i : I} {v : V} {h : (D i).Adj .source (.act v)}
    (hmem : ⟨.source, .act v, ⟨h⟩⟩ ∈ (routes i).arrows) :
    decisionArrDelay S ε s hfeas v = ε v s := by
  have hv : routeVisits (routes i) v := by
    rw [routeVisits_iff, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  obtain ⟨p₀, q₂, hq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
  have hp₀_len : p₀.length = 0 :=
    (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp (hacyc i)) .source p₀
  have hp₀ : p₀ = TauCeti.ArrowWalk.nil ConnVertex.source := by
    cases p₀ with
    | nil => rfl
    | @cons _ _ p' _ => simp [TauCeti.ArrowWalk.length] at hp₀_len
  let p : TauCeti.ArrowWalk (D i).AdjHom .source (.act v) :=
    (TauCeti.ArrowWalk.nil ConnVertex.source).cons ⟨h⟩
  have hr : routes i = p.comp q₂ := by
    rw [hq, hp₀]; exact comp_nil_cons_comp_eq (TauCeti.ArrowWalk.nil ConnVertex.source) ⟨h⟩ q₂
  rw [decisionArrDelay_eq_routeActivityArrDelay S ε s hfeas hv,
    routeActivityArrDelay_eq_of_comp S ε s (hacyc i) (routes i) hv hr]
  simp [p]

/-- When aircraft `i`'s route traverses an activity-to-activity arc `(act u, act v)`,
`decisionArrDelay` satisfies `ξ^a_{v, s} = ε v s + max (ξ^a_{u, s} - S.slack u v) 0`. -/
theorem decisionArrDelay_eq_of_act_arrow {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) {i : I} {u v : V} {h : (D i).Adj (.act u) (.act v)}
    (hmem : ⟨.act u, .act v, ⟨h⟩⟩ ∈ (routes i).arrows) :
    decisionArrDelay S ε s hfeas v =
      ε v s + max (decisionArrDelay S ε s hfeas u - S.slack u v) 0 := by
  have hu : routeVisits (routes i) u :=
    routeVisits_iff.mpr (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (routes i) hmem)
  have hv : routeVisits (routes i) v := by
    rw [routeVisits_iff, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  obtain ⟨p_u, q₂, hq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
  have hr_u : routes i = p_u.comp (((TauCeti.ArrowWalk.nil (.act u)).cons ⟨h⟩).comp q₂) := hq
  have hr_v : routes i = (p_u.cons ⟨h⟩).comp q₂ := hq.trans (comp_nil_cons_comp_eq p_u ⟨h⟩ q₂)
  rw [decisionArrDelay_eq_routeActivityArrDelay S ε s hfeas hv,
    routeActivityArrDelay_eq_of_comp S ε s (hacyc i) (routes i) hv hr_v,
    decisionArrDelay_eq_routeActivityArrDelay S ε s hfeas hu,
    routeActivityArrDelay_eq_of_comp S ε s (hacyc i) (routes i) hu hr_u,
    walkPropDelay_cons, arcPropDelay_act_act]

/-- Under a feasible routing decision on acyclic subdigraphs, summing `walkScenarioDelayCost` across
all aircraft equals summing `cDelay (decisionArrDelay ... ℓ)` over all flight legs `ℓ ∈ S.legs`. -/
theorem sum_walkScenarioDelayCost_eq_legs_sum [Fintype I] [Fintype V]
    (cDelay : DelayCostFunction) {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) :
    ∑ i : I, walkScenarioDelayCost S cDelay ε s (routes i) =
      ∑ ℓ ∈ S.legsFinset, cDelay (decisionArrDelay S ε s hfeas ℓ) := by
  classical
  have hroute : ∀ i : I, walkScenarioDelayCost S cDelay ε s (routes i) =
      ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits (routes i) ℓ),
        cDelay (decisionArrDelay S ε s hfeas ℓ) := by
    intro i
    have h1 := walkScenarioDelayCost_eq_sum_prefixes S ε s cDelay (hacyc i) (routes i)
      (decisionArrDelay S ε s hfeas) fun v p sfx hr ↦ by
        have hv : routeVisits (routes i) v := by
          rw [routeVisits_iff, hr, TauCeti.ArrowWalk.vertices_comp,
            TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows sfx]
          exact List.mem_append_right _ List.mem_cons_self
        rw [decisionArrDelay_eq_routeActivityArrDelay S ε s hfeas hv]
        exact routeActivityArrDelay_eq_of_comp S ε s (hacyc i) (routes i) hv hr
    rw [h1]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ℓ
    rw [Finset.mem_filter, Finset.mem_filter, routeVisits_iff,
      arrowWalk_vertices_eq_map_source_append (routes i), List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨h, h2⟩ ↦ ⟨h, Or.inl h2⟩,
      fun ⟨h, h2⟩ ↦ ⟨h, h2.resolve_right (ConnVertex.act_ne_sink ℓ)⟩⟩
  simp_rw [hroute, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨i₀, hi₀, huniq⟩ := isFeasibleDecision_iff.mp hfeas ℓ
  rw [Finset.sum_eq_single i₀]
  · have hi₀' : ConnVertex.act ℓ ∈ (routes i₀).vertices := routeVisits_iff.mp hi₀
    simp [hi₀']
  · intro j _ hj
    have hnot : ConnVertex.act ℓ ∉ (routes j).vertices :=
      fun h ↦ hj (huniq j (routeVisits_iff.mpr h))
    simp [hnot]
  · intro hi₀_mem; exact (hi₀_mem (Finset.mem_univ i₀)).elim

/-- Fleet-wide SAA objective of a feasible decision equals total operational cost plus the scenario
mean of leg delay costs `∑ ℓ ∈ S.legsFinset, cDelay (decisionArrDelay ... ℓ)` (eqs. (5) & (31)). -/
theorem decisionTotalSAACost_eq_legs_sum [Fintype I] [Fintype V] [Fintype Scen]
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) :
    decisionTotalSAACost S legCost connCost cDelay ε routes =
      (∑ i : I, routeOperationalCost S legCost connCost i (routes i)) +
        (∑ s : Scen, ∑ ℓ ∈ S.legsFinset, cDelay (decisionArrDelay S ε s hfeas ℓ)) /
          (Fintype.card Scen : ℝ) := by
  rw [decisionTotalSAACost_eq]
  congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_walkScenarioDelayCost_eq_legs_sum S ε s cDelay hacyc hfeas

end DecisionArrDelay

/-! ### 4. Finite Route Enumeration and Set-Partitioning Master Formulation -/

section SetPartitioningDefs
variable {I V K : Type*}

/-- Finite set of all `source`-to-`sink` routes in an acyclic route digraph `G` over a finite
activity type `V`. -/
noncomputable def allRoutesFinset [Finite V] {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) :
    Finset (TauCeti.ArrowWalk G.AdjHom .source .sink) :=
  TauCeti.arrowWalkFinset (G.isAcyclic_iff_quiverIsAcyclic.mp hG) .source .sink

@[simp]
theorem mem_allRoutesFinset [Finite V] {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic)
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) : r ∈ allRoutesFinset hG := by
  simp [allRoutesFinset, TauCeti.arrowWalkFinset_def]

/-- Feasibility predicate for the set-partitioning MIP over route subsets `Rset i` (eqs. (17b–17d)
and (40b–40d)): every route variable `y i r` (`r ∈ Rset i`) is binary, every flight leg `ℓ ∈ S.legs`
is covered with total weight `1`, and every aircraft `i` selects total route weight `1`. -/
def IsSetPartitioningMIPFeasible [Fintype I] (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (y : ∀ i : I, AircraftRoute D i → ℝ) : Prop :=
  (∀ i : I, ∀ r ∈ Rset i, Optimization.IsBinary (y i r)) ∧
  (∀ ℓ ∈ S.legs, by classical exact
    ∑ i : I, ∑ r ∈ (Rset i).filter (fun r ↦ routeVisits r ℓ), y i r = 1) ∧
  ∀ i : I, ∑ r ∈ Rset i, y i r = 1

lemma isSetPartitioningMIPFeasible_def [Fintype I] (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (y : ∀ i : I, AircraftRoute D i → ℝ) :
    IsSetPartitioningMIPFeasible S Rset y =
      ((∀ i : I, ∀ r ∈ Rset i, Optimization.IsBinary (y i r)) ∧
        (∀ ℓ ∈ S.legs, by classical exact
          ∑ i : I, ∑ r ∈ (Rset i).filter (fun r ↦ routeVisits r ℓ), y i r = 1) ∧
        ∀ i : I, ∑ r ∈ Rset i, y i r = 1) := by rfl

/-- Objective `∑ i, ∑ r ∈ Rset i, c^i_r * y^i_r` of the set-partitioning MIP (eqs. (17a) & (40a)).
-/
noncomputable def setPartitioningMIPObj [Fintype I] [Fintype V] {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (y : ∀ i : I, AircraftRoute D i → ℝ) : ℝ :=
  ∑ i : I, ∑ r ∈ Rset i, routeTotalCost S legCost connCost cDelay ε i r * y i r

lemma setPartitioningMIPObj_def [Fintype I] [Fintype V] {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (y : ∀ i : I, AircraftRoute D i → ℝ) :
    setPartitioningMIPObj S legCost connCost cDelay ε Rset y =
      ∑ i : I, ∑ r ∈ Rset i, routeTotalCost S legCost connCost cDelay ε i r * y i r := by rfl

end SetPartitioningDefs

end Papers.arxiv_2602_10866
