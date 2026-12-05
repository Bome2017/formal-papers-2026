module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart van Rossum, Rui Chen, and Andrea Lodi,
   "Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes", arXiv:2604.23748 (v1),
   https://arxiv.org/abs/2604.23748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23748.Examples
public import Papers.arxiv_2604_23748.Lifting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict Strengthening Witness for Forward-Lifted TSP-Optimality Cuts

Formalization of the concrete forward-lifting example in Section 4.3 (`\label{subsec:lifting}`,
`main.tex:229-236`) of Bart van Rossum, Rui Chen, and Andrea Lodi,
*Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes* (`arXiv:2604.23748v1`):

1. **Exact lifted arc set of `P = [0, 1, 2, 3]` on `liftingInst`**
   (`liftingInst_forwardLiftSet_eq`):
   computes `\bigcup_{h=1}^3 \Delta^+_h(P) = \{(2, 1), (2, 4)\}` for `P = [0, 1, 2, 3]`,
   isolating the elementarity-lifted arc `(2, 1)` (`\Delta^{E,+}_3(P)`) and the
   TSP-optimality-lifted arc `(2, 4)` (`\Delta^{TSP,+}_3(P)`).
2. **Strict dominance over the base TSP-optimality cut**
   (`liftingInst_forwardLiftedCut_strictly_stronger`):
   exhibits a nonnegative route-flow vector `x` on `liftingInst` satisfying the base cut
   `\eqref{eq:tsp_cut}` (`LHS = 2 ≤ 2`) while strictly violating the forward-lifted cut
   `\eqref{eq:lifted_cut}` (`LHS = 4 > 2`).

## Main declarations

- `Papers.arxiv_2604_23748.liftingInst_forwardLiftSet_eq`
- `Papers.arxiv_2604_23748.liftingInst_forwardLiftedCut_strictly_stronger`

## Source correspondence

- `main.tex` (`\label{subsec:lifting}`, `main.tex:229-236`),
  `figures/lifting.tex`:
  `liftingInst_forwardLiftSet_eq`, `liftingInst_forwardLiftedCut_strictly_stronger`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section LiftingFigureWitness

private lemma liftingInst_not_isTSPViolating_013 :
    ¬ IsTSPViolatingPath liftingInst [0, 1, 3] := by
  rw [isTSPViolatingPath_def]
  rintro ⟨_, P', hP'len, hP'head, hP'last, hP'nd, hP'mem, hP'lt⟩
  have hlen3 : P'.length = 3 := by
    have hperm : (Digraph.pathInterior P').Perm [1] :=
      (List.perm_ext_iff_of_nodup hP'nd (by decide)).mpr fun v ↦ by
        simpa [Digraph.pathInterior_def] using hP'mem v
    have hcard := hperm.length_eq
    rw [Digraph.pathInterior_def, List.length_dropLast, List.length_tail] at hcard
    simp only [List.length_cons, List.length_nil] at hcard
    omega
  cases P' with
  | nil => simp at hlen3
  | cons a rest =>
    cases rest with
    | nil => simp at hlen3
    | cons b rest' =>
      cases rest' with
      | nil => simp at hlen3
      | cons c rest'' =>
        cases rest'' with
        | cons _ _ => simp at hlen3
        | nil =>
          have ha : a = 0 := Option.some.inj (by simpa using hP'head)
          have hc : c = 3 := Option.some.inj (by simpa using hP'last)
          have hb : b = 1 := by
            have hm := (hP'mem b).mp (by simp [Digraph.pathInterior_def])
            simpa [Digraph.pathInterior_def] using hm
          subst ha hb hc
          exact lt_irrefl _ hP'lt

private lemma liftingInst_not_isTSPViolating_014 :
    ¬ IsTSPViolatingPath liftingInst [0, 1, 4] := by
  rw [isTSPViolatingPath_def]
  rintro ⟨_, P', hP'len, hP'head, hP'last, hP'nd, hP'mem, hP'lt⟩
  have hlen3 : P'.length = 3 := by
    have hperm : (Digraph.pathInterior P').Perm [1] :=
      (List.perm_ext_iff_of_nodup hP'nd (by decide)).mpr fun v ↦ by
        simpa [Digraph.pathInterior_def] using hP'mem v
    have hcard := hperm.length_eq
    rw [Digraph.pathInterior_def, List.length_dropLast, List.length_tail] at hcard
    simp only [List.length_cons, List.length_nil] at hcard
    omega
  cases P' with
  | nil => simp at hlen3
  | cons a rest =>
    cases rest with
    | nil => simp at hlen3
    | cons b rest' =>
      cases rest' with
      | nil => simp at hlen3
      | cons c rest'' =>
        cases rest'' with
        | cons _ _ => simp at hlen3
        | nil =>
          have ha : a = 0 := Option.some.inj (by simpa using hP'head)
          have hc : c = 4 := Option.some.inj (by simpa using hP'last)
          have hb : b = 1 := by
            have hm := (hP'mem b).mp (by simp [Digraph.pathInterior_def])
            simpa [Digraph.pathInterior_def] using hm
          subst ha hb hc
          exact lt_irrefl _ hP'lt

/-- Exact forward-lifting arc set `\bigcup_{h=1}^3 \Delta^+_h(P) = \{(2, 1), (2, 4)\}` for the
TSP-violating path `P = [0, 1, 2, 3]` on `liftingInst`. -/
theorem liftingInst_forwardLiftSet_eq :
    forwardLiftSet liftingInst [0, 1, 2, 3] = {(2, 1), (2, 4)} := by
  classical
  ext a
  rw [forwardLiftSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨h, hh, ha⟩
    rw [Finset.mem_Icc] at hh
    have hh_ub : h ≤ 3 := by
      have : ([0, 1, 2, 3] : List (Fin 5)).length = 4 := rfl
      omega
    have hh_lb : 1 ≤ h := hh.1
    rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union] at ha
    interval_cases h
    · rw [forwardElemLift_one_eq_empty, forwardTSPLift_one_eq_empty] at ha
      rcases ha with (he | ht) | hc
      · simp at he
      · simp at ht
      · rw [forwardCapLift_def] at hc
        split_ifs at hc with hlen1
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          rw [Finset.mem_filter] at hj
          exfalso
          fin_cases j <;> simp [liftingInst_def] at hj
        · exfalso; revert hlen1; decide
    · rcases ha with (he | ht) | hc
      · rw [forwardElemLift_def] at he
        split_ifs at he with hlen2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          have hj' := Finset.mem_filter.mp hj
          have hj1 : j.1 = 1 := by
            have := Finset.mem_Icc.mp j.2
            omega
          simp only [hj1, Nat.sub_self, List.getElem_cons_zero] at hj'
          exact absurd rfl hj'.2
        · exfalso; revert hlen2; decide
      · rw [forwardTSPLift_def] at ht
        split_ifs at ht with hlen2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have hj' := (@Finset.mem_filter (Fin 5) _ (Classical.decPred _) Finset.univ j).mp hj
          fin_cases j
          · simp at hj'
          · simp at hj'
          · simp at hj'
          · exact absurd hj'.2.2 liftingInst_not_isTSPViolating_013
          · exact absurd hj'.2.2 liftingInst_not_isTSPViolating_014
        · exfalso; revert hlen2; decide
      · rw [forwardCapLift_def] at hc
        split_ifs at hc with hlen2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          rw [Finset.mem_filter] at hj
          exfalso
          fin_cases j <;> simp [liftingInst_def] at hj
        · exfalso; revert hlen2; decide
    · rcases ha with (he | ht) | hc
      · rw [forwardElemLift_def] at he
        split_ifs at he with hlen3
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          have hj' := Finset.mem_filter.mp hj
          have hj12 : j.1 = 1 ∨ j.1 = 2 := by
            have := Finset.mem_Icc.mp j.2
            omega
          rcases hj12 with hj1 | hj2
          · simp only [hj1, Nat.sub_self, List.getElem_cons_zero] at hj'
            exact absurd rfl hj'.2
          · simp [hj2]
        · exfalso; revert hlen3; decide
      · rw [forwardTSPLift_def] at ht
        split_ifs at ht with hlen3
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have hj' := (@Finset.mem_filter (Fin 5) _ (Classical.decPred _) Finset.univ j).mp hj
          fin_cases j
          · simp at hj'
          · simp at hj'
          · simp at hj'
          · simp at hj'
          · simp
        · exfalso; revert hlen3; decide
      · rw [forwardCapLift_def] at hc
        split_ifs at hc with hlen3
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          rw [Finset.mem_filter] at hj
          exfalso
          fin_cases j <;> simp [liftingInst_def] at hj
        · exfalso; revert hlen3; decide
  · intro ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union]
      left; left
      rw [forwardElemLift_def]
      split_ifs with hlen3
      · exact Finset.mem_image.mpr
          ⟨⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              show (1 : Fin 5) ≠ 0 by decide⟩, rfl⟩
      · exfalso; revert hlen3; decide
    · refine ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union]
      left; right
      rw [forwardTSPLift_def]
      split_ifs with hlen3
      · refine Finset.mem_image.mpr ⟨4, ?_, rfl⟩
        exact (@Finset.mem_filter (Fin 5) _ (Classical.decPred _) Finset.univ 4).mpr
          ⟨Finset.mem_univ 4, by decide, by simpa using liftingInst_isTSPViolating_ext⟩
      · exfalso; revert hlen3; decide

private def witnessRoute1 : Route (Fin 5) := ⟨[1, 2, 4]⟩

private def witnessRoute2 : Route (Fin 5) := ⟨[2, 1]⟩

private lemma witnessRoute1_arcs :
    witnessRoute1.arcs liftingInst = [(0, 1), (1, 2), (2, 4), (4, 0)] := by
  rw [Route.arcs_def, Route.vertices_def]
  decide

private lemma witnessRoute2_arcs :
    witnessRoute2.arcs liftingInst = [(0, 2), (2, 1), (1, 0)] := by
  rw [Route.arcs_def, Route.vertices_def]
  decide

/-- Strict dominance of the forward-lifted cut `\eqref{eq:lifted_cut}` (`main.tex:235`) over the
base TSP-optimality cut `\eqref{eq:tsp_cut}` (`main.tex:231`) on `liftingInst`: the unit flow on
routes `[1, 2, 4]` and `[2, 1]` satisfies `x(A(P)) = 2 ≤ 2` while violating the lifted cut
with `x(A(P) ∪ \bigcup_{h=1}^3 \Delta^+_h(P)) = 4 > 2`. -/
theorem liftingInst_forwardLiftedCut_strictly_stronger :
    ∃ x : FeasibleRoute liftingInst → ℝ,
      (∀ r, 0 ≤ x r) ∧
      IsTSPCutSatisfied liftingInst [0, 1, 2, 3] x ∧
      ¬ IsForwardLiftedCutSatisfied liftingInst [0, 1, 2, 3] x := by
  classical
  have hr1_feas : witnessRoute1.IsFeasibleRoute liftingInst := by
    rw [Route.isFeasibleRoute_iff]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [Route.load_def]; decide
  have hr2_feas : witnessRoute2.IsFeasibleRoute liftingInst := by
    rw [Route.isFeasibleRoute_iff]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [Route.load_def]; decide
  let r1 : FeasibleRoute liftingInst := ⟨witnessRoute1, hr1_feas⟩
  let r2 : FeasibleRoute liftingInst := ⟨witnessRoute2, hr2_feas⟩
  let x : FeasibleRoute liftingInst → ℝ := fun r ↦ if r = r1 ∨ r = r2 then 1 else 0
  have hx_nn : ∀ r, 0 ≤ x r := fun r ↦ by
    dsimp [x]; split_ifs <;> norm_num
  have hr1_ne_r2 : r1 ≠ r2 := by
    intro h
    have := congrArg (fun r : FeasibleRoute liftingInst ↦ r.1.customers) h
    simp [r1, r2, witnessRoute1, witnessRoute2] at this
  have harc_eval : ∀ a : Fin 5 × Fin 5,
      arcFlow liftingInst x a =
        (if a ∈ witnessRoute1.arcs liftingInst then 1 else 0) +
        (if a ∈ witnessRoute2.arcs liftingInst then 1 else 0) := by
    intro a
    rw [arcFlow_def]
    have hmem2 : r2 ∈ Finset.univ.erase r1 :=
      Finset.mem_erase.mpr ⟨hr1_ne_r2.symm, Finset.mem_univ r2⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
      ← Finset.add_sum_erase _ _ hmem2]
    have hzero : ∀ r ∈ (Finset.univ.erase r1).erase r2,
        arcInd liftingInst r.1 a * x r = 0 := by
      intro r hr
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      have hx0 : x r = 0 := by dsimp [x]; simp [hr.1, hr.2.1]
      rw [hx0, mul_zero]
    rw [Finset.sum_eq_zero hzero, add_zero]
    have hx1 : x r1 = 1 := by simp [x]
    have hx2 : x r2 = 1 := by simp [x]
    rw [hx1, hx2, mul_one, mul_one, arcInd_def, arcInd_def]
  have harc_flow_val : ∀ a : Fin 5 × Fin 5,
      arcFlow liftingInst x a =
        (if a ∈ ([(0, 1), (1, 2), (2, 4), (4, 0)] : List (Fin 5 × Fin 5)) then 1 else 0) +
        (if a ∈ ([(0, 2), (2, 1), (1, 0)] : List (Fin 5 × Fin 5)) then 1 else 0) := by
    intro a
    rw [harc_eval, witnessRoute1_arcs, witnessRoute2_arcs]
  have hpath_eq : pathArcSet ([0, 1, 2, 3] : List (Fin 5)) = {(0, 1), (1, 2), (2, 3)} := by
    rw [pathArcSet_def]
    decide
  have hbase_flow : arcSetFlow liftingInst x (pathArcSet [0, 1, 2, 3]) = 2 := by
    rw [arcSetFlow_def, hpath_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [harc_flow_val]
    norm_num
  have hcard_eq : ((pathArcSet ([0, 1, 2, 3] : List (Fin 5))).card : ℝ) = 3 := by
    rw [hpath_eq]
    norm_num
  have hbase_sat : IsTSPCutSatisfied liftingInst [0, 1, 2, 3] x := by
    rw [isTSPCutSatisfied_def, hbase_flow, hcard_eq]
    norm_num
  have hlifted_flow :
      arcSetFlow liftingInst x (pathArcSet [0, 1, 2, 3] ∪ forwardLiftSet liftingInst [0, 1, 2, 3]) =
        4 := by
    rw [arcSetFlow_def, hpath_eq, liftingInst_forwardLiftSet_eq]
    have hunion :
        ({(0, 1), (1, 2), (2, 3)} : Finset (Fin 5 × Fin 5)) ∪ {(2, 1), (2, 4)} =
          {(0, 1), (1, 2), (2, 1), (2, 3), (2, 4)} := by
      decide
    rw [hunion]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [harc_flow_val]
    norm_num
  refine ⟨x, hx_nn, hbase_sat, ?_⟩
  rw [isForwardLiftedCutSatisfied_iff, hlifted_flow, hcard_eq]
  norm_num

end LiftingFigureWitness

end Papers.arxiv_2604_23748
