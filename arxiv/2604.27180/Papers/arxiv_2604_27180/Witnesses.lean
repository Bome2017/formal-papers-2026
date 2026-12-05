module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thuy Anh Nguyen, Harsha Nagarajan,
   Robert Ferrando, Russell Bent, David Fobes, "Efficient Graph Partitioning under Resource
   Constraints: A Cutting-Plane Framework for Distribution Grids", arXiv:2604.27180,
   https://arxiv.org/abs/2604.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27180.CuttingPlane

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Concrete 6-Node Switching Grid, Global Optimality, and Separation Witnesses

This module constructs a non-degenerate 6-node, 3-block distribution switching grid `sampleGrid`
forming a 6-cycle across three base blocks, together with explicit feasible, optimal, cyclic,
under-led, and over-led operating decisions demonstrating joint intended-domain non-vacuity,
global optimality, finite cutting-plane convergence, cycle-cut separation, and lower/upper
leader-cut separation for `arXiv:2604.27180`.

## Main declarations

* **Concrete switching network and objective**: `sampleGrid`,
  `instDecidableRelSampleGridAdj`, `instIsSwitchNetworkSampleGrid`, `sampleObj`, `sampleObj_def`,
  `sampleObj_apply`, and `continuous_sampleObj`.
* **Global optimum and cutting-plane convergence**: `xOpt`, `sampleObj_xOpt`,
  `isMonolithicFeasible_xOpt`, `isMinOn_sampleObj_xOpt`, and `cuttingPlaneSeq_converges_sampleGrid`.
* **Cycle-cut separation witness**: `xCyclic`, `isRelaxedFeasible_xCyclic`,
  `not_isMcfRadial_xCyclic`, and `cycle_cut_separation_witness`.
* **Leader-cut separation witnesses**: `xZeroLeader`, `isRelaxedFeasible_xZeroLeader`,
  `isMcfRadial_xZeroLeader`, `not_isCCLeaderBounded_xZeroLeader`,
  `leader_lb_cut_separation_witness`, `xTwoLeaders`, `isRelaxedFeasible_xTwoLeaders`,
  `isMcfRadial_xTwoLeaders`, `not_isCCLeaderBounded_xTwoLeaders`, and
  `leader_ub_cut_separation_witness`.

## Source correspondence

* Section 3 & Section 5.4 (Monolithic Feasibility, Global Optimality, and Finite Convergence):
  `sampleGrid`, `sampleObj`, `xOpt`, `isMonolithicFeasible_xOpt`, `isMinOn_sampleObj_xOpt`, and
  `cuttingPlaneSeq_converges_sampleGrid`.
* Section 5.2 (Cycle-Elimination Separation): `xCyclic`, `isRelaxedFeasible_xCyclic`,
  `not_isMcfRadial_xCyclic`, and `cycle_cut_separation_witness`.
* Section 5.3 (Lower and Upper Leader-Allocation Separation): `xZeroLeader`,
  `leader_lb_cut_separation_witness`, `xTwoLeaders`, and `leader_ub_cut_separation_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27180

/-! ### 1. Concrete 6-Node, 3-Block Switching Grid and Objective -/

/-- Canonical 6-node, 3-block switching grid forming a 6-cycle with intra-block fixed edges
`s(0, 1)`, `s(2, 3)`, `s(4, 5)` and controllable switches `s(1, 2)`, `s(3, 4)`, `s(5, 0)`. -/
def sampleGrid : SwitchNetwork (Fin 6) (Fin 3) where
  graph :=
    { Adj := fun u v ↦ (u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  switches := {s(1, 2), s(3, 4), s(5, 0)}
  blockOf u := ⟨u.1 / 2, by omega⟩
  edgeDir :=
    Sym2.lift ⟨fun u v ↦ (min u v, max u v),
      fun u v ↦ Prod.ext (min_comm u v) (max_comm u v)⟩
  role u := if u = 0 ∨ u = 4 then .provider else if u = 3 then .intermediary else .consumer
  demand u := if u = 1 ∨ u = 5 then 2 else if u = 2 then 1 else 0
  genMin _ := 0
  genMax u := if u = 0 ∨ u = 4 then 5 else 0
  flowMax _ := 5
  kappa := 1

/-- Decidable adjacency instance for `sampleGrid.graph`. -/
instance instDecidableRelSampleGridAdj : DecidableRel sampleGrid.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1))

/-- Structural well-formedness instance for `sampleGrid`. -/
instance instIsSwitchNetworkSampleGrid : IsSwitchNetwork sampleGrid where
  switches_subset := by
    intro e he
    simp only [Finset.mem_coe, sampleGrid, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      · rw [SimpleGraph.mem_edgeSet]
        decide
  fixed_within_block := fun u v hadj hnot ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [sampleGrid, Sym2.eq_swap]
  block_connected ℓ := by
    fin_cases ℓ <;> dsimp
    · refine ⟨0, rfl, fun v hv ↦ ?_⟩
      fin_cases v <;> dsimp at hv ⊢ <;> try exact absurd hv (by decide)
      · exact .refl 0
      · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; decide)
    · refine ⟨2, rfl, fun v hv ↦ ?_⟩
      fin_cases v <;> dsimp at hv ⊢ <;> try exact absurd hv (by decide)
      · exact .refl 2
      · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; decide)
    · refine ⟨4, rfl, fun v hv ↦ ?_⟩
      fin_cases v <;> dsimp at hv ⊢ <;> try exact absurd hv (by decide)
      · exact .refl 4
      · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; decide)
  edgeDir_mk := fun {e} _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      dsimp [sampleGrid]
      rcases le_total u v with huv | huv
      · rw [min_eq_left huv, max_eq_right huv]
      · rw [min_eq_right huv, max_eq_left huv, Sym2.eq_swap]
  genMin_le_genMax g _ := by fin_cases g <;> simp [sampleGrid]
  flowMax_nonneg _ := by simp [sampleGrid]
  one_le_kappa := by simp [sampleGrid]

/-- Linear objective functional on `sampleGrid`, penalizing inactive base blocks with weight `10`
and closed switches with unit weight. -/
def sampleObj (x : GridDecision (Fin 6) (Fin 3)) : ℝ :=
  10 * (∑ ℓ : Fin 3, (1 - x.zBl ℓ)) + ∑ e ∈ sampleGrid.switches, x.zSw e

/-- Definitional unfolding lemma for `sampleObj`. -/
theorem sampleObj_def (x : GridDecision (Fin 6) (Fin 3)) :
    sampleObj x = 10 * (∑ ℓ : Fin 3, (1 - x.zBl ℓ)) + ∑ e ∈ sampleGrid.switches, x.zSw e :=
  rfl

/-- Pointwise evaluation lemma for `sampleObj`. -/
@[simp, grind =]
theorem sampleObj_apply (x : GridDecision (Fin 6) (Fin 3)) :
    sampleObj x = 10 * (∑ ℓ : Fin 3, (1 - x.zBl ℓ)) + ∑ e ∈ sampleGrid.switches, x.zSw e :=
  rfl

section StructuralLemmas

private lemma sampleGrid_edgeFinset :
    sampleGrid.graph.edgeFinset =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private lemma sampleGrid_fixedEdges :
    sampleGrid.fixedEdges = {s(0, 1), s(2, 3), s(4, 5)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [sampleGrid.mem_fixedEdges_iff, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private lemma sampleGrid_providers : sampleGrid.providers = {0, 4} := by
  ext v
  rw [sampleGrid.mem_providers_iff]
  fin_cases v <;> decide

private lemma sampleGrid_blockProviders_zero : sampleGrid.blockProviders 0 = {0} := by
  ext v; rw [sampleGrid.mem_blockProviders_iff]; fin_cases v <;> decide

private lemma sampleGrid_blockProviders_one : sampleGrid.blockProviders 1 = ∅ := by
  ext v; rw [sampleGrid.mem_blockProviders_iff]; fin_cases v <;> decide

private lemma sampleGrid_blockProviders_two : sampleGrid.blockProviders 2 = {4} := by
  ext v; rw [sampleGrid.mem_blockProviders_iff]; fin_cases v <;> decide

private lemma sampleGrid_blockConsumers_zero : sampleGrid.blockConsumers 0 = {1} := by
  ext v; rw [sampleGrid.mem_blockConsumers_iff]; fin_cases v <;> decide

private lemma sampleGrid_blockConsumers_one : sampleGrid.blockConsumers 1 = {2} := by
  ext v; rw [sampleGrid.mem_blockConsumers_iff]; fin_cases v <;> decide

private lemma sampleGrid_blockConsumers_two : sampleGrid.blockConsumers 2 = {5} := by
  ext v; rw [sampleGrid.mem_blockConsumers_iff]; fin_cases v <;> decide

private lemma sampleGrid_incidentSwitches_zero :
    sampleGrid.incidentSwitches 0 = {s(1, 2), s(5, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [sampleGrid.mem_incidentSwitches_iff]
    fin_cases u <;> fin_cases v <;> decide

private lemma sampleGrid_incidentSwitches_one :
    sampleGrid.incidentSwitches 1 = {s(1, 2), s(3, 4)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [sampleGrid.mem_incidentSwitches_iff]
    fin_cases u <;> fin_cases v <;> decide

private lemma sampleGrid_incidentSwitches_two :
    sampleGrid.incidentSwitches 2 = {s(3, 4), s(5, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [sampleGrid.mem_incidentSwitches_iff]
    fin_cases u <;> fin_cases v <;> decide

private lemma sampleGrid_ccExternalSwitches_univ :
    sampleGrid.ccExternalSwitches Finset.univ = ∅ := by
  ext e
  rw [sampleGrid.mem_ccExternalSwitches_iff]
  simp

private lemma sampleGrid_ccBlockSet_univ :
    sampleGrid.ccBlockSet Finset.univ = Finset.univ := by
  ext ℓ
  rw [sampleGrid.mem_ccBlockSet_iff]
  simp only [Finset.mem_univ, true_and, iff_true]
  fin_cases ℓ <;> dsimp
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩

private lemma sampleGrid_ccCandidateLeaders_univ :
    sampleGrid.ccCandidateLeaders Finset.univ = {0, 4} := by
  ext g
  rw [sampleGrid.mem_ccCandidateLeaders_iff]
  fin_cases g <;> decide

private lemma sampleGrid_sum_switches (f : Sym2 (Fin 6) → ℝ) :
    ∑ e ∈ sampleGrid.switches, f e = f s(1, 2) + f s(3, 4) + f s(5, 0) := by
  change ∑ e ∈ ({s(1, 2), s(3, 4), s(5, 0)} : Finset (Sym2 (Fin 6))), f e = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sampleGrid_blockNetOutflow (rFlow : Sym2 (Fin 6) → ℝ) (ℓ : Fin 3) :
    sampleGrid.blockNetOutflow rFlow ℓ =
      match ℓ with
      | 0 => rFlow s(1, 2) + rFlow s(5, 0)
      | 1 => -rFlow s(1, 2) + rFlow s(3, 4)
      | 2 => -rFlow s(3, 4) - rFlow s(5, 0) := by
  rw [sampleGrid.blockNetOutflow_def, sampleGrid_edgeFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases ℓ <;> dsimp <;> simp [sampleGrid]
  ring

private lemma sampleGrid_isResourceBalanced_of_std {x : GridDecision (Fin 6) (Fin 3)}
    (hzBl : ∀ ℓ, x.zBl ℓ = 1) (hrGen0 : x.rGen 0 = 3) (hrGen4 : x.rGen 4 = 2)
    (hf12 : x.rFlow s(1, 2) = 1) (hf34 : x.rFlow s(3, 4) = 0)
    (hf50 : x.rFlow s(5, 0) = 0) :
    IsResourceBalanced sampleGrid x := by
  rw [isResourceBalanced_iff]
  intro ℓ
  rw [sampleGrid_blockNetOutflow]
  fin_cases ℓ <;> dsimp
  · rw [sampleGrid_blockProviders_zero, sampleGrid_blockConsumers_zero, Finset.sum_singleton,
      Finset.sum_singleton, hzBl 0, hrGen0, hf12, hf50]
    simp [sampleGrid]; norm_num
  · rw [sampleGrid_blockProviders_one, sampleGrid_blockConsumers_one, Finset.sum_empty,
      Finset.sum_singleton, hzBl 1, hf12, hf34]
    simp [sampleGrid]
  · rw [sampleGrid_blockProviders_two, sampleGrid_blockConsumers_two, Finset.sum_singleton,
      Finset.sum_singleton, hzBl 2, hrGen4, hf34, hf50]
    simp [sampleGrid]

private lemma sampleGrid_isGenCapacity_of_std {x : GridDecision (Fin 6) (Fin 3)}
    (hzBl : ∀ ℓ, x.zBl ℓ = 1) (hrGen0 : 0 ≤ x.rGen 0 ∧ x.rGen 0 ≤ 5)
    (hrGen4 : 0 ≤ x.rGen 4 ∧ x.rGen 4 ≤ 5) :
    IsGenCapacityFeasible sampleGrid x := by
  rw [isGenCapacityFeasible_iff_providers, sampleGrid_providers]
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg4
  · simpa [sampleGrid, hzBl] using hrGen0
  · rw [Finset.mem_singleton.mp hg4]
    simpa [sampleGrid, hzBl] using hrGen4

private lemma sampleGrid_isBlockConsistent_of_zBl_one {x : GridDecision (Fin 6) (Fin 3)}
    (hzBl : ∀ ℓ, x.zBl ℓ = 1) (hzSw : ∀ e ∈ sampleGrid.switches, x.zSw e ≤ 1) :
    IsBlockConsistent sampleGrid x := by
  rw [isBlockConsistent_iff]
  intro e he u _ v _
  rw [hzBl, hzBl, sub_self, abs_zero]
  linarith [hzSw e he]

end StructuralLemmas

/-- Continuity of `sampleObj` in the product topology on `GridDecision (Fin 6) (Fin 3)`. -/
theorem continuous_sampleObj : Continuous sampleObj := by
  have hfn : sampleObj = fun x : GridDecision (Fin 6) (Fin 3) ↦
      10 * ((1 - x.zBl 0) + (1 - x.zBl 1) + (1 - x.zBl 2)) +
        (x.zSw s(1, 2) + x.zSw s(3, 4) + x.zSw s(5, 0)) := by
    ext x
    rw [sampleObj_def, Fin.sum_univ_three, sampleGrid_sum_switches]
  rw [hfn]
  have hBl : ∀ ℓ : Fin 3, Continuous (fun x : GridDecision (Fin 6) (Fin 3) ↦ 1 - x.zBl ℓ) :=
    fun ℓ ↦ continuous_const.sub ((continuous_apply ℓ).comp continuous_zBl)
  have hSw : ∀ e : Sym2 (Fin 6),
      Continuous (fun x : GridDecision (Fin 6) (Fin 3) ↦ x.zSw e) :=
    fun e ↦ (continuous_apply e).comp continuous_zSw
  exact (continuous_const.mul (((hBl 0).add (hBl 1)).add (hBl 2))).add
    (((hSw s(1, 2)).add (hSw s(3, 4))).add (hSw s(5, 0)))

/-! ### 2. Global Optimum, Joint Non-Vacuity, and Cutting-Plane Convergence (`xOpt`) -/

/-- Monolithic-feasible global optimal decision vector on `sampleGrid`, activating all three
blocks with a single closed switch `s(1, 2)` and objective value `1`. -/
def xOpt : GridDecision (Fin 6) (Fin 3) where
  zSw e := if e = s(1, 2) then 1 else 0
  zBl _ := 1
  zLdr v := if v = 0 ∨ v = 4 then 1 else 0
  rGen v := if v = 0 then 3 else if v = 4 then 2 else 0
  rFlow e := if e = s(0, 1) ∨ e = s(4, 5) then 2 else if e = s(1, 2) then 1 else 0

/-- Objective value `sampleObj xOpt = 1`. -/
theorem sampleObj_xOpt : sampleObj xOpt = 1 := by
  rw [sampleObj_def, sampleGrid_sum_switches]
  simp [xOpt]

private lemma isBinaryDecision_xOpt : IsBinaryDecision sampleGrid xOpt := by
  rw [isBinaryDecision_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
      simpa [sampleGrid] using he
    rcases he' with rfl | rfl | rfl <;>
      simp [xOpt, Optimization.isBinary_iff]
  · intro e he
    have hne : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp [sampleGrid])
    simp [xOpt, hne]
  · intro _; simp [xOpt, Optimization.isBinary_iff]
  · intro g hg
    rw [sampleGrid_providers] at hg
    rcases Finset.mem_insert.mp hg with rfl | hg4
    · simp [xOpt, Optimization.isBinary_iff]
    · rw [Finset.mem_singleton.mp hg4]; simp [xOpt, Optimization.isBinary_iff]
  · intro g hg
    rw [sampleGrid_providers] at hg
    fin_cases g <;> simp_all [xOpt]
  · intro g hg
    rw [sampleGrid_providers] at hg
    fin_cases g <;> simp_all [xOpt]
  · intro e he
    rw [sampleGrid_edgeFinset] at he
    have h1 : e ≠ s(0, 1) := fun h ↦ he (by subst h; simp)
    have h2 : e ≠ s(4, 5) := fun h ↦ he (by subst h; simp)
    have h3 : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp)
    simp [xOpt, h1, h2, h3]

private lemma isBlockConsistent_xOpt : IsBlockConsistent sampleGrid xOpt :=
  sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e _ ↦ by
    dsimp [xOpt]; split_ifs <;> norm_num

private lemma activeGraph_xOpt_adj {u v : Fin 6} :
    (sampleGrid.activeGraph xOpt.zSw).Adj u v → (u.1 < 4 ↔ v.1 < 4) := by
  rw [sampleGrid.activeGraph_adj]
  rintro ⟨hadj, hcond⟩
  fin_cases u <;> fin_cases v <;> simp_all [sampleGrid, xOpt, Sym2.eq_swap]

private lemma activeGraph_xOpt_not_reachable_zero_four :
    ¬ (sampleGrid.activeGraph xOpt.zSw).Reachable 0 4 := by
  rintro ⟨w⟩
  have hkeep : ∀ {a b : Fin 6}, (sampleGrid.activeGraph xOpt.zSw).Walk a b →
      a.1 < 4 → b.1 < 4 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      intro hx
      exact ih ((activeGraph_xOpt_adj hadj).mp hx)
  exact absurd (hkeep w (by decide)) (by decide)

private lemma isMcfRadial_xOpt : IsMcfRadial sampleGrid xOpt.zSw := by
  classical
  rw [← cyclomaticNumber_activeGraph_eq_zero_iff sampleGrid xOpt.zSw]
  have hedge_le : (sampleGrid.activeGraph xOpt.zSw).edgeFinset.card ≤ 4 := by
    have hsub : (sampleGrid.activeGraph xOpt.zSw).edgeFinset ⊆
        ({s(0, 1), s(1, 2), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sampleGrid.activeGraph_adj] at he
        fin_cases u <;> fin_cases v <;> simp_all [sampleGrid, xOpt, Sym2.eq_swap]
    exact (Finset.card_le_card hsub).trans (by decide)
  have h01 : (sampleGrid.activeGraph xOpt.zSw).Adj 0 1 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h12 : (sampleGrid.activeGraph xOpt.zSw).Adj 1 2 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr (by simp [xOpt])⟩
  have h23 : (sampleGrid.activeGraph xOpt.zSw).Adj 2 3 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h45 : (sampleGrid.activeGraph xOpt.zSw).Adj 4 5 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  let f : Bool → (sampleGrid.activeGraph xOpt.zSw).ConnectedComponent :=
    fun b ↦ (sampleGrid.activeGraph xOpt.zSw).connectedComponentMk (if b then 0 else 4)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    fin_cases v
    · exact ⟨true, rfl⟩
    · exact ⟨true, SimpleGraph.ConnectedComponent.sound h01.reachable⟩
    · exact ⟨true, SimpleGraph.ConnectedComponent.sound (h01.reachable.trans h12.reachable)⟩
    · exact ⟨true, SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans (h12.reachable.trans h23.reachable))⟩
    · exact ⟨false, rfl⟩
    · exact ⟨false, SimpleGraph.ConnectedComponent.sound h45.reachable⟩
  have hcc_le : Nat.card (sampleGrid.activeGraph xOpt.zSw).ConnectedComponent ≤ 2 := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_surjective f hsurj
  have hid := cyclomaticNumber_activeGraph_add_card_verts sampleGrid xOpt.zSw
  rw [Fintype.card_fin] at hid
  omega

private lemma isCCLeaderBounded_xOpt : IsCCLeaderBounded sampleGrid xOpt := by
  classical
  rw [isCCLeaderBounded_iff]
  have h01 : (sampleGrid.activeGraph xOpt.zSw).Adj 0 1 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h12 : (sampleGrid.activeGraph xOpt.zSw).Adj 1 2 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr (by simp [xOpt])⟩
  have h23 : (sampleGrid.activeGraph xOpt.zSw).Adj 2 3 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h45 : (sampleGrid.activeGraph xOpt.zSw).Adj 4 5 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  intro c
  obtain ⟨v, hv⟩ := c.exists_rep
  have hcc_cases : c = (sampleGrid.activeGraph xOpt.zSw).connectedComponentMk 0 ∨
      c = (sampleGrid.activeGraph xOpt.zSw).connectedComponentMk 4 := by
    rw [← hv]
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inl (SimpleGraph.ConnectedComponent.sound h01.reachable.symm)
    · exact Or.inl (SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans h12.reachable).symm)
    · exact Or.inl (SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans (h12.reachable.trans h23.reachable)).symm)
    · exact Or.inr rfl
    · exact Or.inr (SimpleGraph.ConnectedComponent.sound h45.reachable.symm)
  rcases hcc_cases with rfl | rfl <;> rw [ccActivation_mk sampleGrid isBlockConsistent_xOpt]
  · have hprov : sampleGrid.ccProviders xOpt.zSw
        ((sampleGrid.activeGraph xOpt.zSw).connectedComponentMk 0) = {0} := by
      ext g
      rw [sampleGrid.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g
      · simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, rfl⟩⟩
      · simp [sampleGrid]
      · simp [sampleGrid]
      · simp [sampleGrid]
      · simp only [Finset.mem_singleton]
        refine ⟨fun ⟨_, hreach⟩ ↦ ?_, by decide⟩
        exact absurd (SimpleGraph.ConnectedComponent.exact hreach).symm
          activeGraph_xOpt_not_reachable_zero_four
      · simp [sampleGrid]
    rw [hprov, Finset.sum_singleton]
    simp [xOpt, sampleGrid]
  · have hprov : sampleGrid.ccProviders xOpt.zSw
        ((sampleGrid.activeGraph xOpt.zSw).connectedComponentMk 4) = {4} := by
      ext g
      rw [sampleGrid.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g
      · simp only [Finset.mem_singleton]
        refine ⟨fun ⟨_, hreach⟩ ↦ ?_, by decide⟩
        exact absurd (SimpleGraph.ConnectedComponent.exact hreach)
          activeGraph_xOpt_not_reachable_zero_four
      · simp [sampleGrid]
      · simp [sampleGrid]
      · simp [sampleGrid]
      · simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, rfl⟩⟩
      · simp [sampleGrid]
    rw [hprov, Finset.sum_singleton]
    simp [xOpt, sampleGrid]

/-- `xOpt` belongs to the full monolithic feasible set `IsMonolithicFeasible`. -/
theorem isMonolithicFeasible_xOpt :
    IsMonolithicFeasible sampleGrid (fun _ ↦ True) xOpt := by
  have hres : IsResourceBalanced sampleGrid xOpt :=
    sampleGrid_isResourceBalanced_of_std (fun _ ↦ rfl) rfl rfl (by simp [xOpt]) (by simp [xOpt])
      (by simp [xOpt])
  have hgen : IsGenCapacityFeasible sampleGrid xOpt :=
    sampleGrid_isGenCapacity_of_std (fun _ ↦ rfl) (by norm_num [xOpt]) (by norm_num [xOpt])
  have hflow : IsFlowLimitFeasible sampleGrid xOpt := by
    rw [isFlowLimitFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [sampleGrid_fixedEdges] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp [xOpt, sampleGrid]; norm_num
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · simp [xOpt, sampleGrid]
        · rw [Finset.mem_singleton.mp he'']; simp [xOpt, sampleGrid]; norm_num
    · have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
        simpa [sampleGrid] using he
      rcases he' with rfl | rfl | rfl <;> simp [xOpt, sampleGrid]
  have hbl := isBlockLeaderLimit_of_isCCLeaderBounded sampleGrid isBinaryDecision_xOpt
    isBlockConsistent_xOpt isCCLeaderBounded_xOpt
  rw [isMonolithicFeasible_iff, isRelaxedFeasible_iff]
  exact ⟨isMcfRadial_xOpt, isCCLeaderBounded_xOpt,
    hres, hgen, hflow, isBlockConsistent_xOpt, hbl, trivial, isBinaryDecision_xOpt⟩

/-- Global optimality of `xOpt` over the monolithic feasible region of `sampleGrid`. -/
theorem isMinOn_sampleObj_xOpt :
    IsMinOn sampleObj
      {x : GridDecision (Fin 6) (Fin 3) | IsMonolithicFeasible sampleGrid (fun _ ↦ True) x}
      xOpt := by
  intro x hx
  rw [Set.mem_ofPred_eq, isMonolithicFeasible_iff, isRelaxedFeasible_iff] at hx
  rcases hx with ⟨_, _, _, _, _, _, hbl, _, hbin⟩
  rw [isBinaryDecision_iff] at hbin
  rw [isBlockLeaderLimit_iff] at hbl
  have hzBl_nonneg : ∀ ℓ : Fin 3, 0 ≤ 1 - x.zBl ℓ :=
    fun ℓ ↦ (hbin.2.2.1 ℓ).one_sub.nonneg
  have hzSw_nonneg : ∀ e ∈ sampleGrid.switches, 0 ≤ x.zSw e :=
    fun e he ↦ (hbin.1 e he).nonneg
  change sampleObj xOpt ≤ sampleObj x
  rw [sampleObj_xOpt, sampleObj_def]
  by_cases hall : ∀ ℓ : Fin 3, x.zBl ℓ = 1
  · have h1 := (hbl 1).1
    rw [sampleGrid_blockProviders_one, Finset.sum_empty, hall 1] at h1
    have hinc_le : ∑ e ∈ sampleGrid.incidentSwitches 1, x.zSw e ≤
        ∑ e ∈ sampleGrid.switches, x.zSw e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e he _ ↦ hzSw_nonneg e he)
      exact (sampleGrid.mem_incidentSwitches_iff.mp he).1
    have hsumBl_nonneg : 0 ≤ ∑ ℓ : Fin 3, (1 - x.zBl ℓ) :=
      Finset.sum_nonneg fun ℓ _ ↦ hzBl_nonneg ℓ
    linarith
  · push Not at hall
    obtain ⟨ℓ₀, hne1⟩ := hall
    have h0 : x.zBl ℓ₀ = 0 := (hbin.2.2.1 ℓ₀).eq_zero_of_ne_one hne1
    have h1_le : 1 ≤ ∑ ℓ : Fin 3, (1 - x.zBl ℓ) := by
      have hle := Finset.single_le_sum (f := fun ℓ ↦ 1 - x.zBl ℓ)
        (fun ℓ _ ↦ hzBl_nonneg ℓ) (Finset.mem_univ ℓ₀)
      linarith
    have hsumSw_nonneg : 0 ≤ ∑ e ∈ sampleGrid.switches, x.zSw e :=
      Finset.sum_nonneg fun e he ↦ hzSw_nonneg e he
    linarith

/-- Instantiation of `finite_convergence_and_global_optimality` on `sampleGrid` and `sampleObj`,
showing finite termination in at most `256` steps at a monolithic global optimum of value `1`. -/
theorem cuttingPlaneSeq_converges_sampleGrid :
    ∃ τ ≤ 256,
      IsMonolithicFeasible sampleGrid (fun _ ↦ True)
        (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 ∧
      IsMinOn sampleObj
        {x : GridDecision (Fin 6) (Fin 3) | IsMonolithicFeasible sampleGrid (fun _ ↦ True) x}
        (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 ∧
      sampleObj (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 = 1 ∧
      ∀ k ≥ τ, cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj k =
        cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ := by
  have hconv := finite_convergence_and_global_optimality sampleGrid
    (C4 := fun _ ↦ True) isClosed_univ continuous_sampleObj ⟨xOpt, isMonolithicFeasible_xOpt⟩
  have hpow : 2 ^ (sampleGrid.switches.card + Fintype.card (Fin 3) +
      sampleGrid.providers.card) = 256 := by
    rw [sampleGrid_providers]
    have hsw : sampleGrid.switches.card = 3 := by decide
    have hpr : ({0, 4} : Finset (Fin 6)).card = 2 := by decide
    rw [hsw, hpr, Fintype.card_fin]
    norm_num
  rw [hpow] at hconv
  obtain ⟨τ, hτ_le, hmono, hmin, hconst⟩ := hconv
  have hval : sampleObj (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 = 1 := by
    have hle1 : sampleObj (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 ≤ 1 := by
      rw [← sampleObj_xOpt]
      exact hmin isMonolithicFeasible_xOpt
    have hle2 : 1 ≤ sampleObj (cuttingPlaneSeq sampleGrid (fun _ ↦ True) sampleObj τ).2 := by
      rw [← sampleObj_xOpt]
      exact isMinOn_sampleObj_xOpt hmono
    exact le_antisymm hle1 hle2
  exact ⟨τ, hτ_le, hmono, hmin, hval, hconst⟩

/-! ### 3. Cycle-Cut Separation Witness (`xCyclic`) -/

/-- Relaxed-feasible cyclic decision vector on `sampleGrid` closing all three switches and
routing resource flow along the 6-cycle. -/
def xCyclic : GridDecision (Fin 6) (Fin 3) where
  zSw e := if e ∈ sampleGrid.switches then 1 else 0
  zBl _ := 1
  zLdr v := if v = 0 then 1 else 0
  rGen v := if v = 0 then 5 else 0
  rFlow e := if e = s(0, 1) ∨ e = s(5, 0) then 2 else if e = s(1, 2) then 1 else 0

/-- `xCyclic` satisfies the relaxed feasible region `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_xCyclic :
    IsRelaxedFeasible sampleGrid (fun _ ↦ True) xCyclic := by
  have hres : IsResourceBalanced sampleGrid xCyclic := by
    rw [isResourceBalanced_iff]
    intro ℓ
    rw [sampleGrid_blockNetOutflow]
    fin_cases ℓ <;> dsimp
    · rw [sampleGrid_blockProviders_zero, sampleGrid_blockConsumers_zero, Finset.sum_singleton,
        Finset.sum_singleton]
      simp [sampleGrid, xCyclic, Sym2.eq_swap]; norm_num
    · rw [sampleGrid_blockProviders_one, sampleGrid_blockConsumers_one, Finset.sum_empty,
        Finset.sum_singleton]
      simp [sampleGrid, xCyclic]
    · rw [sampleGrid_blockProviders_two, sampleGrid_blockConsumers_two, Finset.sum_singleton,
        Finset.sum_singleton]
      simp [sampleGrid, xCyclic, Sym2.eq_swap]
  have hgen : IsGenCapacityFeasible sampleGrid xCyclic :=
    sampleGrid_isGenCapacity_of_std (fun _ ↦ rfl) (by norm_num [xCyclic]) (by norm_num [xCyclic])
  have hflow : IsFlowLimitFeasible sampleGrid xCyclic := by
    rw [isFlowLimitFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [sampleGrid_fixedEdges] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp [xCyclic, sampleGrid]; norm_num
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · simp [xCyclic, sampleGrid]
        · rw [Finset.mem_singleton.mp he'']; simp [xCyclic, sampleGrid]
    · have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
        simpa [sampleGrid] using he
      rcases he' with rfl | rfl | rfl
      · simp [xCyclic, sampleGrid]
      · simp [xCyclic, sampleGrid]
      · simp [xCyclic, sampleGrid]; norm_num
  have hcons : IsBlockConsistent sampleGrid xCyclic :=
    sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e he ↦ by
      simp [xCyclic, he]
  have hbl : IsBlockLeaderLimit sampleGrid xCyclic := by
    rw [isBlockLeaderLimit_iff]
    intro ℓ
    fin_cases ℓ <;> dsimp
    · rw [sampleGrid_incidentSwitches_zero, sampleGrid_blockProviders_zero,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xCyclic, sampleGrid]
    · rw [sampleGrid_incidentSwitches_one, sampleGrid_blockProviders_one,
        Finset.sum_pair (by decide), Finset.sum_empty]
      simp [xCyclic, sampleGrid]
    · rw [sampleGrid_incidentSwitches_two, sampleGrid_blockProviders_two,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xCyclic, sampleGrid]
  have hbin : IsBinaryDecision sampleGrid xCyclic := by
    rw [isBinaryDecision_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp [xCyclic, he, Optimization.isBinary_iff]
    · intro e he; simp [xCyclic, he]
    · intro _; simp [xCyclic, Optimization.isBinary_iff]
    · intro g hg
      rw [sampleGrid_providers] at hg
      rcases Finset.mem_insert.mp hg with rfl | hg4
      · simp [xCyclic, Optimization.isBinary_iff]
      · rw [Finset.mem_singleton.mp hg4]; simp [xCyclic, Optimization.isBinary_iff]
    · intro g hg
      rw [sampleGrid_providers] at hg
      fin_cases g <;> simp_all [xCyclic]
    · intro g hg
      rw [sampleGrid_providers] at hg
      fin_cases g <;> simp_all [xCyclic]
    · intro e he
      rw [sampleGrid_edgeFinset] at he
      have h1 : e ≠ s(0, 1) := fun h ↦ he (by subst h; simp)
      have h2 : e ≠ s(5, 0) := fun h ↦ he (by subst h; simp)
      have h3 : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp)
      simp [xCyclic, h1, h2, h3]
  rw [isRelaxedFeasible_iff]
  exact ⟨hres, hgen, hflow, hcons, hbl, trivial, hbin⟩

private lemma activeGraph_xCyclic_adj {u v : Fin 6} (hadj : sampleGrid.graph.Adj u v) :
    (sampleGrid.activeGraph xCyclic.zSw).Adj u v := by
  rw [sampleGrid.activeGraph_adj]
  refine ⟨hadj, ?_⟩
  by_cases hsw : s(u, v) ∈ sampleGrid.switches
  · exact Or.inr (by simp [xCyclic, hsw])
  · exact Or.inl hsw

private def sampleCycleWalk : (sampleGrid.activeGraph xCyclic.zSw).Walk 0 0 :=
  SimpleGraph.Walk.cons (v := 1) (activeGraph_xCyclic_adj (by decide))
    (SimpleGraph.Walk.cons (v := 2) (activeGraph_xCyclic_adj (by decide))
      (SimpleGraph.Walk.cons (v := 3) (activeGraph_xCyclic_adj (by decide))
        (SimpleGraph.Walk.cons (v := 4) (activeGraph_xCyclic_adj (by decide))
          (SimpleGraph.Walk.cons (v := 5) (activeGraph_xCyclic_adj (by decide))
            (SimpleGraph.Walk.cons (v := 0) (activeGraph_xCyclic_adj (by decide)) .nil)))))

private lemma sampleCycleWalk_isCycle : sampleCycleWalk.IsCycle := by
  refine ⟨⟨⟨?_⟩, by simp [sampleCycleWalk]⟩, ?_⟩ <;> simp [sampleCycleWalk]

private lemma cycleSwitchSet_sampleCycleWalk :
    sampleGrid.cycleSwitchSet sampleCycleWalk = sampleGrid.switches := by
  ext e
  rw [sampleGrid.mem_cycleSwitchSet_iff]
  simp only [sampleCycleWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · exact (·.2)
  · intro he
    refine ⟨?_, he⟩
    have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
      simpa [sampleGrid] using he
    rcases he' with rfl | rfl | rfl <;> simp

/-- `xCyclic` fails multi-commodity flow radiality `IsMcfRadial` due to the active 6-cycle. -/
theorem not_isMcfRadial_xCyclic : ¬ IsMcfRadial sampleGrid xCyclic.zSw := by
  rw [isMcfRadial_iff_isAcyclic, SimpleGraph.not_isAcyclic_iff_exists_isCycle]
  exact ⟨0, sampleCycleWalk, sampleCycleWalk_isCycle⟩

/-- Cycle-cut separation witness: the cycle cut on `sampleGrid.switches` eliminates `xCyclic`
while preserving `xOpt` and every binary MCF-radial switch configuration. -/
theorem cycle_cut_separation_witness :
    ¬ IsCycleCutFeasible sampleGrid.switches xCyclic.zSw ∧
      IsCycleCutFeasible sampleGrid.switches xOpt.zSw ∧
      ∀ zSw : Sym2 (Fin 6) → ℝ,
        (∀ e ∈ sampleGrid.switches, Optimization.IsBinary (zSw e)) →
        IsMcfRadial sampleGrid zSw → IsCycleCutFeasible sampleGrid.switches zSw := by
  have hfixed := fixedGraph_isAcyclic_of_isMcfRadial sampleGrid isMcfRadial_xOpt
  have hval := cycle_cut_validity sampleGrid sampleCycleWalk sampleCycleWalk_isCycle hfixed
  rw [cycleSwitchSet_sampleCycleWalk] at hval
  have hxOpt_bin : ∀ e ∈ sampleGrid.switches, Optimization.IsBinary (xOpt.zSw e) :=
    (isBinaryDecision_iff sampleGrid xOpt).mp isBinaryDecision_xOpt |>.1
  exact ⟨hval.2.2.1, hval.2.2.2 xOpt.zSw hxOpt_bin isMcfRadial_xOpt, hval.2.2.2⟩

/-! ### 4. Leader-Cut Separation Witnesses (`xZeroLeader`, `xTwoLeaders`) -/

/-- Relaxed-feasible and MCF-radial decision vector on `sampleGrid` connecting all three blocks
into one active component with zero active leaders, violating `IsCCLeaderBounded`. -/
def xZeroLeader : GridDecision (Fin 6) (Fin 3) where
  zSw e := if e = s(1, 2) ∨ e = s(3, 4) then 1 else 0
  zBl _ := 1
  zLdr _ := 0
  rGen v := if v = 0 then 3 else if v = 4 then 2 else 0
  rFlow e := if e = s(0, 1) ∨ e = s(4, 5) then 2 else if e = s(1, 2) then 1 else 0

/-- Relaxed-feasible and MCF-radial decision vector on `sampleGrid` connecting all three blocks
into one active component with two active leaders (`0` and `4`), violating `kappa = 1`. -/
def xTwoLeaders : GridDecision (Fin 6) (Fin 3) where
  zSw e := if e = s(1, 2) ∨ e = s(3, 4) then 1 else 0
  zBl _ := 1
  zLdr v := if v = 0 ∨ v = 4 then 1 else 0
  rGen v := if v = 0 then 3 else if v = 4 then 2 else 0
  rFlow e := if e = s(0, 1) ∨ e = s(4, 5) then 2 else if e = s(1, 2) then 1 else 0

private lemma isMcfRadial_path_zSw {zSw : Sym2 (Fin 6) → ℝ}
    (hz12 : zSw s(1, 2) = 1) (hz34 : zSw s(3, 4) = 1) (hz50 : zSw s(5, 0) = 0) :
    IsMcfRadial sampleGrid zSw := by
  classical
  rw [← cyclomaticNumber_activeGraph_eq_zero_iff sampleGrid zSw]
  have hedge_le : (sampleGrid.activeGraph zSw).edgeFinset.card ≤ 5 := by
    have hsub : (sampleGrid.activeGraph zSw).edgeFinset ⊆
        ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sampleGrid.activeGraph_adj] at he
        fin_cases u <;> fin_cases v
        all_goals
          simp_all [sampleGrid, Sym2.eq_swap]
    exact (Finset.card_le_card hsub).trans (by decide)
  have h01 : (sampleGrid.activeGraph zSw).Adj 0 1 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h12 : (sampleGrid.activeGraph zSw).Adj 1 2 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr hz12⟩
  have h23 : (sampleGrid.activeGraph zSw).Adj 2 3 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h34 : (sampleGrid.activeGraph zSw).Adj 3 4 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr hz34⟩
  have h45 : (sampleGrid.activeGraph zSw).Adj 4 5 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  let f : Unit → (sampleGrid.activeGraph zSw).ConnectedComponent :=
    fun _ ↦ (sampleGrid.activeGraph zSw).connectedComponentMk 0
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    refine ⟨(), ?_⟩
    fin_cases v
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound h01.reachable
    · exact SimpleGraph.ConnectedComponent.sound (h01.reachable.trans h12.reachable)
    · exact SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans (h12.reachable.trans h23.reachable))
    · exact SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable)))
    · exact SimpleGraph.ConnectedComponent.sound
        (h01.reachable.trans (h12.reachable.trans
          (h23.reachable.trans (h34.reachable.trans h45.reachable))))
  have hcc_le : Nat.card (sampleGrid.activeGraph zSw).ConnectedComponent ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_surjective f hsurj
  have hid := cyclomaticNumber_activeGraph_add_card_verts sampleGrid zSw
  rw [Fintype.card_fin] at hid
  omega

private lemma isFlowLimitFeasible_path {x : GridDecision (Fin 6) (Fin 3)}
    (hz12 : x.zSw s(1, 2) = 1) (hz34 : x.zSw s(3, 4) = 1) (hz50 : x.zSw s(5, 0) = 0)
    (hrFlow : x.rFlow = xOpt.rFlow) :
    IsFlowLimitFeasible sampleGrid x := by
  rw [isFlowLimitFeasible_iff, hrFlow]
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [sampleGrid_fixedEdges] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [xOpt, sampleGrid]; norm_num
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · simp [xOpt, sampleGrid]
      · rw [Finset.mem_singleton.mp he'']; simp [xOpt, sampleGrid]; norm_num
  · have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
      simpa [sampleGrid] using he
    rcases he' with rfl | rfl | rfl
    · simp [hz12, xOpt, sampleGrid]
    · simp [hz34, xOpt, sampleGrid]
    · simp [hz50, xOpt, sampleGrid]

private lemma isBinaryDecision_path_zSw {x : GridDecision (Fin 6) (Fin 3)}
    (hzSw : x.zSw = fun e ↦ if e = s(1, 2) ∨ e = s(3, 4) then 1 else 0) :
    (∀ e ∈ sampleGrid.switches, Optimization.IsBinary (x.zSw e)) ∧
      (∀ e ∉ sampleGrid.switches, x.zSw e = 0) := by
  rw [hzSw]
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have he' : e = s(1, 2) ∨ e = s(3, 4) ∨ e = s(5, 0) := by
      simpa [sampleGrid] using he
    rcases he' with rfl | rfl | rfl <;> simp [Optimization.isBinary_iff]
  · have h1 : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp [sampleGrid])
    have h2 : e ≠ s(3, 4) := fun h ↦ he (by subst h; simp [sampleGrid])
    simp [h1, h2]

/-- `xZeroLeader` satisfies the relaxed feasible region `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_xZeroLeader :
    IsRelaxedFeasible sampleGrid (fun _ ↦ True) xZeroLeader := by
  have hres : IsResourceBalanced sampleGrid xZeroLeader :=
    sampleGrid_isResourceBalanced_of_std (fun _ ↦ rfl) rfl rfl (by simp [xZeroLeader])
      (by simp [xZeroLeader]) (by simp [xZeroLeader])
  have hgen : IsGenCapacityFeasible sampleGrid xZeroLeader :=
    sampleGrid_isGenCapacity_of_std (fun _ ↦ rfl) (by norm_num [xZeroLeader])
      (by norm_num [xZeroLeader])
  have hflow := isFlowLimitFeasible_path (x := xZeroLeader)
    (by simp [xZeroLeader]) (by simp [xZeroLeader]) (by simp [xZeroLeader]) rfl
  have hcons : IsBlockConsistent sampleGrid xZeroLeader :=
    sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e _ ↦ by
      dsimp [xZeroLeader]; split_ifs <;> norm_num
  have hbl : IsBlockLeaderLimit sampleGrid xZeroLeader := by
    rw [isBlockLeaderLimit_iff]
    intro ℓ
    fin_cases ℓ <;> dsimp
    · rw [sampleGrid_incidentSwitches_zero, sampleGrid_blockProviders_zero,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xZeroLeader, sampleGrid]
    · rw [sampleGrid_incidentSwitches_one, sampleGrid_blockProviders_one,
        Finset.sum_pair (by decide), Finset.sum_empty]
      simp [xZeroLeader, sampleGrid]
    · rw [sampleGrid_incidentSwitches_two, sampleGrid_blockProviders_two,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xZeroLeader, sampleGrid]
  have hbinSw := isBinaryDecision_path_zSw (x := xZeroLeader) rfl
  have hbin : IsBinaryDecision sampleGrid xZeroLeader := by
    rw [isBinaryDecision_iff]
    refine ⟨hbinSw.1, hbinSw.2, fun _ ↦ by simp [xZeroLeader, Optimization.isBinary_iff],
      fun _ _ ↦ by simp [xZeroLeader, Optimization.isBinary_iff],
      fun _ _ ↦ by simp [xZeroLeader], ?_, ?_⟩
    · intro g hg
      rw [sampleGrid_providers] at hg
      fin_cases g <;> simp_all [xZeroLeader]
    · intro e he
      rw [sampleGrid_edgeFinset] at he
      have h1 : e ≠ s(0, 1) := fun h ↦ he (by subst h; simp)
      have h2 : e ≠ s(4, 5) := fun h ↦ he (by subst h; simp)
      have h3 : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp)
      simp [xZeroLeader, h1, h2, h3]
  rw [isRelaxedFeasible_iff]
  exact ⟨hres, hgen, hflow, hcons, hbl, trivial, hbin⟩

/-- `xZeroLeader` satisfies multi-commodity flow radiality `IsMcfRadial`. -/
theorem isMcfRadial_xZeroLeader : IsMcfRadial sampleGrid xZeroLeader.zSw :=
  isMcfRadial_path_zSw (by simp [xZeroLeader]) (by simp [xZeroLeader]) (by simp [xZeroLeader])

/-- `xZeroLeader` violates connected-component leader bounds `IsCCLeaderBounded`. -/
theorem not_isCCLeaderBounded_xZeroLeader :
    ¬ IsCCLeaderBounded sampleGrid xZeroLeader := by
  intro hcc
  rw [isCCLeaderBounded_iff] at hcc
  have hcons : IsBlockConsistent sampleGrid xZeroLeader :=
    sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e _ ↦ by
      dsimp [xZeroLeader]; split_ifs <;> norm_num
  let c := (sampleGrid.activeGraph xZeroLeader.zSw).connectedComponentMk 0
  have hlb := (hcc c).1
  rw [ccActivation_mk sampleGrid hcons 0] at hlb
  have hsum0 : ∑ g ∈ sampleGrid.ccProviders xZeroLeader.zSw c, xZeroLeader.zLdr g = 0 :=
    Finset.sum_eq_zero fun g _ ↦ rfl
  rw [hsum0] at hlb
  dsimp [xZeroLeader] at hlb
  linarith

private lemma linearLeaderCut_preserving_univ
    {x : GridDecision (Fin 6) (Fin 3)} (hbin : IsBinaryDecision sampleGrid x)
    (hcc : IsCCLeaderBounded sampleGrid x) :
    IsNonlinearLeaderCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} x := by
  refine isNonlinearLeaderCutFeasible_of_reachable sampleGrid ⟨0, Finset.mem_univ 0⟩
    (fun _ _ _ ↦ by simp) (fun u _ v _ ↦ ?_) hbin hcc
  let G := sampleGrid.graph.deleteEdges
    ((sampleGrid.switches : Set (Sym2 (Fin 6))) \
      (({s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))))
  have h01 : G.Adj 0 1 := by rw [SimpleGraph.deleteEdges_adj]; decide
  have h12 : G.Adj 1 2 := by rw [SimpleGraph.deleteEdges_adj]; decide
  have h23 : G.Adj 2 3 := by rw [SimpleGraph.deleteEdges_adj]; decide
  have h34 : G.Adj 3 4 := by rw [SimpleGraph.deleteEdges_adj]; decide
  have h45 : G.Adj 4 5 := by rw [SimpleGraph.deleteEdges_adj]; decide
  have hreach0 : ∀ w : Fin 6, G.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable))
    · exact h01.reachable.trans (h12.reachable.trans
        (h23.reachable.trans (h34.reachable.trans h45.reachable)))
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Lower leader-cut separation witness: the linearized lower leader cut on `C = Finset.univ`
and `S_in = {s(1, 2), s(3, 4)}` eliminates `xZeroLeader` while preserving `xOpt` and every binary
`IsCCLeaderBounded` configuration. -/
theorem leader_lb_cut_separation_witness :
    ¬ IsLinearLeaderLbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} xZeroLeader ∧
      IsLinearLeaderLbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} xOpt ∧
      ∀ x : GridDecision (Fin 6) (Fin 3),
        IsBinaryDecision sampleGrid x → IsCCLeaderBounded sampleGrid x →
        IsLinearLeaderLbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} x := by
  have hSin : ({s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) ⊆ sampleGrid.switches := by
    intro e he; simp only [sampleGrid, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl <;> simp
  have hpres : ∀ x : GridDecision (Fin 6) (Fin 3),
      IsBinaryDecision sampleGrid x → IsCCLeaderBounded sampleGrid x →
      IsLinearLeaderLbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} x := by
    intro x hbin hcc
    have hbin' := (isBinaryDecision_iff sampleGrid x).mp hbin
    rw [linear_lb_cut_iff_nonlinear sampleGrid Finset.univ hSin hbin'.1 hbin'.2.2.1
      hbin'.2.2.2.1]
    exact (linearLeaderCut_preserving_univ hbin hcc).1
  refine ⟨?_, hpres xOpt isBinaryDecision_xOpt isCCLeaderBounded_xOpt, hpres⟩
  rw [isLinearLeaderLbCutFeasible_iff, sampleGrid_ccExternalSwitches_univ,
    sampleGrid_ccBlockSet_univ, sampleGrid_ccCandidateLeaders_univ, Finset.sum_empty,
    Finset.card_empty, Finset.sum_pair (by decide), Finset.card_pair (by decide),
    Finset.card_univ, Fintype.card_fin, Finset.sum_pair (by decide)]
  simp [xZeroLeader]
  norm_num

/-- `xTwoLeaders` satisfies the relaxed feasible region `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_xTwoLeaders :
    IsRelaxedFeasible sampleGrid (fun _ ↦ True) xTwoLeaders := by
  have hres : IsResourceBalanced sampleGrid xTwoLeaders :=
    sampleGrid_isResourceBalanced_of_std (fun _ ↦ rfl) rfl rfl (by simp [xTwoLeaders])
      (by simp [xTwoLeaders]) (by simp [xTwoLeaders])
  have hgen : IsGenCapacityFeasible sampleGrid xTwoLeaders :=
    sampleGrid_isGenCapacity_of_std (fun _ ↦ rfl) (by norm_num [xTwoLeaders])
      (by norm_num [xTwoLeaders])
  have hflow := isFlowLimitFeasible_path (x := xTwoLeaders)
    (by simp [xTwoLeaders]) (by simp [xTwoLeaders]) (by simp [xTwoLeaders]) rfl
  have hcons : IsBlockConsistent sampleGrid xTwoLeaders :=
    sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e _ ↦ by
      dsimp [xTwoLeaders]; split_ifs <;> norm_num
  have hbl : IsBlockLeaderLimit sampleGrid xTwoLeaders := by
    rw [isBlockLeaderLimit_iff]
    intro ℓ
    fin_cases ℓ <;> dsimp
    · rw [sampleGrid_incidentSwitches_zero, sampleGrid_blockProviders_zero,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xTwoLeaders, sampleGrid]
    · rw [sampleGrid_incidentSwitches_one, sampleGrid_blockProviders_one,
        Finset.sum_pair (by decide), Finset.sum_empty]
      simp [xTwoLeaders, sampleGrid]
    · rw [sampleGrid_incidentSwitches_two, sampleGrid_blockProviders_two,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      simp [xTwoLeaders, sampleGrid]
  have hbinSw := isBinaryDecision_path_zSw (x := xTwoLeaders) rfl
  have hbin : IsBinaryDecision sampleGrid xTwoLeaders := by
    rw [isBinaryDecision_iff]
    refine ⟨hbinSw.1, hbinSw.2, fun _ ↦ by simp [xTwoLeaders, Optimization.isBinary_iff],
      ?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [sampleGrid_providers] at hg
      rcases Finset.mem_insert.mp hg with rfl | hg4
      · simp [xTwoLeaders, Optimization.isBinary_iff]
      · rw [Finset.mem_singleton.mp hg4]; simp [xTwoLeaders, Optimization.isBinary_iff]
    · intro g hg
      rw [sampleGrid_providers] at hg
      fin_cases g <;> simp_all [xTwoLeaders]
    · intro g hg
      rw [sampleGrid_providers] at hg
      fin_cases g <;> simp_all [xTwoLeaders]
    · intro e he
      rw [sampleGrid_edgeFinset] at he
      have h1 : e ≠ s(0, 1) := fun h ↦ he (by subst h; simp)
      have h2 : e ≠ s(4, 5) := fun h ↦ he (by subst h; simp)
      have h3 : e ≠ s(1, 2) := fun h ↦ he (by subst h; simp)
      simp [xTwoLeaders, h1, h2, h3]
  rw [isRelaxedFeasible_iff]
  exact ⟨hres, hgen, hflow, hcons, hbl, trivial, hbin⟩

/-- `xTwoLeaders` satisfies multi-commodity flow radiality `IsMcfRadial`. -/
theorem isMcfRadial_xTwoLeaders : IsMcfRadial sampleGrid xTwoLeaders.zSw :=
  isMcfRadial_path_zSw (by simp [xTwoLeaders]) (by simp [xTwoLeaders]) (by simp [xTwoLeaders])

/-- `xTwoLeaders` violates connected-component leader bounds `IsCCLeaderBounded`. -/
theorem not_isCCLeaderBounded_xTwoLeaders :
    ¬ IsCCLeaderBounded sampleGrid xTwoLeaders := by
  intro hcc
  rw [isCCLeaderBounded_iff] at hcc
  have hcons : IsBlockConsistent sampleGrid xTwoLeaders :=
    sampleGrid_isBlockConsistent_of_zBl_one (fun _ ↦ rfl) fun e _ ↦ by
      dsimp [xTwoLeaders]; split_ifs <;> norm_num
  let c := (sampleGrid.activeGraph xTwoLeaders.zSw).connectedComponentMk 0
  have hub := (hcc c).2
  rw [ccActivation_mk sampleGrid hcons 0] at hub
  have h01 : (sampleGrid.activeGraph xTwoLeaders.zSw).Adj 0 1 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h12 : (sampleGrid.activeGraph xTwoLeaders.zSw).Adj 1 2 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr (by simp [xTwoLeaders])⟩
  have h23 : (sampleGrid.activeGraph xTwoLeaders.zSw).Adj 2 3 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inl (by decide)⟩
  have h34 : (sampleGrid.activeGraph xTwoLeaders.zSw).Adj 3 4 := by
    rw [sampleGrid.activeGraph_adj]; refine ⟨by decide, Or.inr (by simp [xTwoLeaders])⟩
  have hprov : sampleGrid.ccProviders xTwoLeaders.zSw c = {0, 4} := by
    ext g
    rw [sampleGrid.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
    fin_cases g
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, rfl⟩⟩
    · simp [sampleGrid]
    · simp [sampleGrid]
    · simp [sampleGrid]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by decide, SimpleGraph.ConnectedComponent.sound ?_⟩⟩
      exact (h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable))).symm
    · simp [sampleGrid]
  rw [hprov, Finset.sum_pair (by decide)] at hub
  simp [xTwoLeaders, sampleGrid] at hub
  linarith

/-- Upper leader-cut separation witness: the linearized upper leader cut on `C = Finset.univ`
and `S_in = {s(1, 2), s(3, 4)}` eliminates `xTwoLeaders` while preserving `xOpt` and every binary
`IsCCLeaderBounded` configuration. -/
theorem leader_ub_cut_separation_witness :
    ¬ IsLinearLeaderUbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} xTwoLeaders ∧
      IsLinearLeaderUbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} xOpt ∧
      ∀ x : GridDecision (Fin 6) (Fin 3),
        IsBinaryDecision sampleGrid x → IsCCLeaderBounded sampleGrid x →
        IsLinearLeaderUbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} x := by
  have hSin : ({s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) ⊆ sampleGrid.switches := by
    intro e he; simp only [sampleGrid, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl <;> simp
  have hkap : (sampleGrid.kappa : ℝ) ≤
      (sampleGrid.ccCandidateLeaders Finset.univ).card := by
    rw [sampleGrid_ccCandidateLeaders_univ, Finset.card_pair (by decide)]
    simp [sampleGrid]
  have hpres : ∀ x : GridDecision (Fin 6) (Fin 3),
      IsBinaryDecision sampleGrid x → IsCCLeaderBounded sampleGrid x →
      IsLinearLeaderUbCutFeasible sampleGrid Finset.univ {s(1, 2), s(3, 4)} x := by
    intro x hbin hcc
    have hbin' := (isBinaryDecision_iff sampleGrid x).mp hbin
    rw [linear_ub_cut_iff_nonlinear sampleGrid Finset.univ hSin hkap hbin'.1 hbin'.2.2.1
      hbin'.2.2.2.1]
    exact (linearLeaderCut_preserving_univ hbin hcc).2
  refine ⟨?_, hpres xOpt isBinaryDecision_xOpt isCCLeaderBounded_xOpt, hpres⟩
  rw [isLinearLeaderUbCutFeasible_iff, sampleGrid_ccExternalSwitches_univ,
    sampleGrid_ccBlockSet_univ, sampleGrid_ccCandidateLeaders_univ, Finset.sum_empty,
    Finset.card_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp [sampleGrid, xTwoLeaders]

end Papers.arxiv_2604_27180
