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

public import Papers.arxiv_2604_23748.CutsAndSeparation

import Mathlib.Tactic.Linarith

/-!
# Lifted TSP-Optimality Cuts (Forward and Backward Lifting)

Formalization of Section 4.3 of Bart van Rossum, Rui Chen, and
Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes*
(`arXiv:2604.23748v1`):

1. **Forward lifting arc sets (`\Delta^{E,+}_h`, `\Delta^{TSP,+}_h`, `\Delta^{Q,+}_h`,
   `\Delta^+_h`)**:
   for a path `P = (v_1, \ldots, v_p)` and prefix index `h \in \{1, \ldots, p - 1\}`, outgoing
   arcs `(v_h, j)` that render the partial prefix `(v_1, \ldots, v_h)` infeasible via
   elementarity (`forwardElemLift`), TSP-suboptimality (`forwardTSPLift`), or vehicle capacity
   (`forwardCapLift`), together with pairwise disjointness across steps `h`, disjointness from
   `A(P)`, and the exact summation rewriting `\eqref{eq:lifted_cut_rewritten}`.
2. **Proposition 1 (`forward_lifted_cut_valid_of_isTSPMILPFeasible`,
   `forward_lifted_cut_valid_of_isFVRPTSPSolution`)**:
   validity of the forward-lifted TSP-optimality cut `\eqref{eq:lifted_cut}` for every
   TSP-violating route subpath `P` on admissible CVRP instances by induction on `h = 1, \ldots,
   p - 1`, together with strict strengthening `forward_lifted_cut_implies_tsp_cut` of the base
   cut `\eqref{eq:tsp_cut}`.
3. **Backward lifting (`\Delta^{E,-}_h`, `\Delta^{TSP,-}_h`, `\Delta^{Q,-}_h`, `\Delta^-_h`,
   `\eqref{eq:backward_lifted_cut}`)**:
   analogous suffix-extending incoming arc sets (`backwardElemLift`, `backwardTSPLift`,
   `backwardCapLift`, `backwardLiftStep`, `backwardLiftSet`), validity of the backward-lifted
   TSP-optimality cut (`backward_lifted_cut_valid_of_isTSPMILPFeasible`,
   `backward_lifted_cut_valid_of_isFVRPTSPSolution`) by backward induction from `h = p` down to
   `2`, and implication `backward_lifted_cut_implies_tsp_cut` of `\eqref{eq:tsp_cut}`.

## Main declarations

- `Papers.arxiv_2604_23748.forwardElemLift`, `Papers.arxiv_2604_23748.forwardTSPLift`,
  `Papers.arxiv_2604_23748.forwardCapLift`, `Papers.arxiv_2604_23748.forwardLiftStep`,
  `Papers.arxiv_2604_23748.forwardLiftSet`,
  `Papers.arxiv_2604_23748.IsForwardLiftedCutSatisfied`
- `Papers.arxiv_2604_23748.arcSetFlow_union_forwardLiftSet`,
  `Papers.arxiv_2604_23748.forward_lifted_cut_lhs_eq_sum`,
  `Papers.arxiv_2604_23748.forward_lifted_cut_valid_of_isTSPMILPFeasible`,
  `Papers.arxiv_2604_23748.forward_lifted_cut_valid_of_isFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.forward_lifted_cut_implies_tsp_cut`
- `Papers.arxiv_2604_23748.backwardElemLift`, `Papers.arxiv_2604_23748.backwardTSPLift`,
  `Papers.arxiv_2604_23748.backwardCapLift`, `Papers.arxiv_2604_23748.backwardLiftStep`,
  `Papers.arxiv_2604_23748.backwardLiftSet`,
  `Papers.arxiv_2604_23748.IsBackwardLiftedCutSatisfied`
- `Papers.arxiv_2604_23748.arcSetFlow_union_backwardLiftSet`,
  `Papers.arxiv_2604_23748.backward_lifted_cut_lhs_eq_sum`,
  `Papers.arxiv_2604_23748.backward_lifted_cut_valid_of_isTSPMILPFeasible`,
  `Papers.arxiv_2604_23748.backward_lifted_cut_valid_of_isFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.backward_lifted_cut_implies_tsp_cut`

## Source correspondence

- `main.tex` (`\label{subsec:lifting}`,
  `\eqref{eq:lifted_cut}`): `forwardElemLift`, `forwardTSPLift`, `forwardCapLift`,
  `forwardLiftStep`, `forwardLiftSet`, `IsForwardLiftedCutSatisfied`.
- `main.tex` (Proposition 1, `\eqref{eq:lifted_cut_rewritten}`):
  `forward_lifted_cut_lhs_eq_sum`, `forward_lifted_cut_valid_of_isTSPMILPFeasible`,
  `forward_lifted_cut_valid_of_isFVRPTSPSolution`, `forward_lifted_cut_implies_tsp_cut`.
- `main.tex` (`\eqref{eq:backward_lifted_cut}`):
  `backwardElemLift`, `backwardTSPLift`, `backwardCapLift`, `backwardLiftStep`,
  `backwardLiftSet`, `IsBackwardLiftedCutSatisfied`,
  `backward_lifted_cut_valid_of_isTSPMILPFeasible`,
  `backward_lifted_cut_valid_of_isFVRPTSPSolution`, `backward_lifted_cut_implies_tsp_cut`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section SharedLiftingHelpers
variable {V : Type*}

private lemma three_le_length_of_isTSPViolatingPath {I : CVRPInstance V} {P : List V}
    (hP : IsTSPViolatingPath I P) : 3 ≤ P.length :=
  by_contra fun hlt ↦ not_isTSPViolatingPath_of_length_le_two (by omega) hP

private lemma take_succ_eq_append : ∀ {P : List V} {m : ℕ} (hm : m < P.length),
    P.take (m + 1) = P.take m ++ [P[m]'hm]
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, hm => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    rw [take_succ_eq_append (Nat.succ_lt_succ_iff.mp hm)]

private lemma drop_sub_one_eq_cons {P : List V} {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m - 1 < P.length) :
    P.drop (m - 1) = P[m - 1]'hm2 :: P.drop m := by
  refine List.ext_getElem (by simp; omega) fun q hq1 hq2 ↦ ?_
  cases q with
  | zero => simp
  | succ q' => rw [List.getElem_drop, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

private lemma getElem_mem_pathInterior_of_bounds {P : List V} {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 1 < P.length) :
    P[m]'(by omega) ∈ Digraph.pathInterior P := by
  rw [Digraph.pathInterior_def]
  have hlen : m - 1 < P.tail.dropLast.length := by
    rw [List.length_dropLast, List.length_tail]; omega
  have heq : P.tail.dropLast[m - 1]'hlen = P[m]'(by omega) := by
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
  exact heq ▸ List.getElem_mem hlen

private lemma getElem_mem_customers_of_isRouteSubpath [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} (hP : IsRouteSubpath I P) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 1 < P.length) :
    P[m]'(by omega) ∈ I.customers := by
  rw [CVRPInstance.mem_customers_iff]
  exact hP.2.2.1 _ (getElem_mem_pathInterior_of_bounds hm1 hm2)

private lemma mem_customers_of_mem_vertices_ne_depot {I : CVRPInstance V} {r : Route V}
    {v : V} (hv : v ∈ r.vertices I) (hdep : v ≠ I.depot) : v ∈ r.customers := by
  rw [r.vertices_def] at hv
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | hc | h0
  · exact absurd h0 hdep
  · exact hc
  · exact absurd h0 hdep

private lemma not_infix_of_nodup_demand_gt_capacity {I : CVRPInstance V}
    (hI : I.IsAdmissible) {r : Route V} (hr : r.IsFeasibleRoute I) {L : List V}
    (hLnd : L.Nodup) (hLcap : (L.map I.demand).sum > I.capacity) :
    ¬ ∃ pre suf : List V, pre ++ L ++ suf = r.vertices I := by
  classical
  have hsum_eq : ∀ M : List V,
      ((M.filter fun v ↦ decide (v ≠ I.depot)).map I.demand).sum = (M.map I.demand).sum := by
    intro M; simp only [decide_not]
    induction M with
    | nil => simp
    | cons a t ih => by_cases ha : a = I.depot <;> simp [ha, hI.demand_depot, ih]
  rintro ⟨pre, suf, heq⟩
  have hL'sub : L.filter (fun v ↦ decide (v ≠ I.depot)) ⊆ r.customers := by
    intro v hv
    rw [List.mem_filter, decide_eq_true_eq] at hv
    exact mem_customers_of_mem_vertices_ne_depot (by rw [← heq]; simp [List.mem_append, hv.1]) hv.2
  obtain ⟨L', hperm, hsubl⟩ := (hLnd.filter _).subperm hL'sub
  have hsub_sum : ∀ {A B : List ℕ}, List.Sublist A B → A.sum ≤ B.sum := by
    intro A B h; induction h with
    | slnil => exact le_refl _ | cons _ _ ih => simp; omega | cons_cons _ _ ih => simp; omega
  have hsum_le : ((L.filter fun v ↦ decide (v ≠ I.depot)).map I.demand).sum ≤ r.load I := by
    rw [r.load_def, ← (hperm.map I.demand).sum_eq]; exact hsub_sum (hsubl.map I.demand)
  have := hr.load_le; have := hsum_eq L; omega

private lemma arcFlow_eq_zero_of_demand_add_gt_capacity [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) (x : FeasibleRoute I → ℝ)
    {u v : V} (huv : u ≠ v) (hcap : I.demand u + I.demand v > I.capacity) :
    arcFlow I x (u, v) = 0 := by
  rw [arcFlow_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases ha : (u, v) ∈ r.1.arcs I
  · exfalso
    rw [r.1.arcs_def, mem_pathArcs_iff_exists] at ha
    obtain ⟨idx, hidx, hL0, hL1⟩ := ha
    have hdrop : (r.1.vertices I).drop idx = [u, v] ++ (r.1.vertices I).drop (idx + 2) := by
      refine List.ext_getElem (by simp; omega) fun q hq1 hq2 ↦ ?_
      rw [List.getElem_drop]
      rcases q with _ | _ | q'
      · simpa using hL0
      · simpa using hL1
      · rw [List.getElem_append_right (by simp), List.getElem_drop]
        congr 1; simp only [List.length_cons, List.length_nil]; omega
    have hinf : (r.1.vertices I).take idx ++ [u, v] ++ (r.1.vertices I).drop (idx + 2) =
        r.1.vertices I := by
      rw [List.append_assoc, ← hdrop, List.take_append_drop]
    have hsum : (([u, v] : List V).map I.demand).sum > I.capacity := by simp; omega
    exact not_infix_of_nodup_demand_gt_capacity hI r.2 (by simp [huv]) hsum ⟨_, _, hinf⟩
  · rw [arcInd_eq_zero_iff.mpr ha, zero_mul]

private lemma dup_customer_impossible_in_vertices {I : CVRPInstance V}
    {r : Route V} (hr : r.IsFeasibleRoute I) {A B : List V} {c : V}
    (heq : A ++ c :: B = r.vertices I) (hcA : c ∈ A) (hc_dep : c ≠ I.depot) : False := by
  obtain ⟨k, hk, hAk⟩ := List.getElem_of_mem hcA
  have hlen : (r.vertices I).length = A.length + (B.length + 1) := by rw [← heq]; simp
  have hget_v : ∀ (i : ℕ) (hi : i < (r.vertices I).length),
      (r.vertices I)[i]'hi = (A ++ c :: B)[i]'(heq ▸ hi) := by
    intro i hi
    have hcongr : ∀ {L₁ L₂ : List V} (h : L₁ = L₂) (h1 : i < L₁.length),
        L₁[i]'h1 = L₂[i]'(h ▸ h1) := by intro L₁ L₂ h; subst h; intro; rfl
    exact hcongr heq.symm hi
  have hk_dl : k < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
  have hA_dl : A.length < (r.vertices I).dropLast.length := by
    rw [List.length_dropLast]
    by_cases hB : B = []
    · subst hB
      have hlast := congrArg List.getLast? heq
      rw [r.vertices_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast hc_dep
    · have : 0 < B.length := List.length_pos_iff.mpr hB
      omega
  have h1 : (r.vertices I).dropLast[k]'hk_dl = c := by
    rw [List.getElem_dropLast, hget_v, List.getElem_append_left hk]; exact hAk
  have h2 : (r.vertices I).dropLast[A.length]'hA_dl = c := by
    rw [List.getElem_dropLast, hget_v, List.getElem_append_right (le_refl _)]; simp
  have hidx : (⟨k, hk_dl⟩ : Fin (r.vertices I).dropLast.length) = ⟨A.length, hA_dl⟩ :=
    (List.nodup_iff_injective_getElem.mp hr.vertices_dropLast_nodup) (h1.trans h2.symm)
  have : k = A.length := Fin.mk.inj hidx
  omega

private lemma arcSetFlow_union_three_eq_zero [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r) {A B C : Finset (V × V)}
    (hA : A = ∅) (hB : B = ∅) (hC : ∀ a ∈ C, arcFlow I x a = 0) :
    arcSetFlow I x (A ∪ B ∪ C) = 0 := by
  have hunion_le : ∀ S T : Finset (V × V),
      arcSetFlow I x (S ∪ T) ≤ arcSetFlow I x S + arcSetFlow I x T := by
    intro S T
    rw [arcSetFlow_def, arcSetFlow_def, arcSetFlow_def]
    have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := arcFlow I x)
    have h2 : 0 ≤ ∑ a ∈ S ∩ T, arcFlow I x a := Finset.sum_nonneg fun a _ ↦ arcFlow_nonneg hx_nn a
    linarith
  have hle1 := hunion_le (A ∪ B) C
  have hle2 := hunion_le A B
  have h0A : arcSetFlow I x A = 0 := by simp [hA, arcSetFlow_def]
  have h0B : arcSetFlow I x B = 0 := by simp [hB, arcSetFlow_def]
  have h0C : arcSetFlow I x C = 0 := by rw [arcSetFlow_def]; exact Finset.sum_eq_zero hC
  have hge0 : 0 ≤ arcSetFlow I x (A ∪ B ∪ C) := arcSetFlow_nonneg hx_nn _
  linarith

private lemma pathArcSet_flow_eq_sum_range [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) (x : FeasibleRoute I → ℝ) :
    arcSetFlow I x (pathArcSet P) =
      ∑ k ∈ (Finset.range (P.length - 1)).attach,
        arcFlow I x
          (P[k.1]'(by have := Finset.mem_range.mp k.2; omega),
           P[k.1 + 1]'(by have := Finset.mem_range.mp k.2; omega)) := by
  rw [arcSetFlow_def, pathArcSet_def, List.sum_toFinset (arcFlow I x) hP.pathArcs_nodup,
    ← Fin.sum_univ_getElem ((pathArcs P).map (arcFlow I x))]
  have hlen : (pathArcs P).length = P.length - 1 := pathArcs_length P
  refine Finset.sum_bij
    (s := (Finset.univ : Finset (Fin ((pathArcs P).map (arcFlow I x)).length)))
    (t := (Finset.range (P.length - 1)).attach)
    (fun b _ ↦ ⟨b.1, Finset.mem_range.mpr (by
      have hb := b.2; simp only [List.length_map, hlen] at hb; exact hb)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Fin.ext (Subtype.ext_iff.mp h))
    (fun k _ ↦ ⟨⟨k.1, by
      have hk := Finset.mem_range.mp k.2
      simp only [List.length_map, hlen]; exact hk⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun b _ ↦ ?_)
  simp [pathArcs_def]

private lemma pos_of_sum_gt_card_sub_one {T : Finset ℕ} {f : ℕ → ℝ}
    (hfT : ∀ h ∈ T, f h ≤ 1) (hgt : (T.card : ℝ) - 1 < ∑ h ∈ T, f h)
    {h₀ : ℕ} (hh₀ : h₀ ∈ T) : 0 < f h₀ := by
  have herase_le : ∑ h ∈ T.erase h₀, f h ≤ ((T.erase h₀).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    exact Finset.sum_le_sum fun h hh ↦ hfT h (Finset.mem_of_mem_erase hh)
  have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨h₀, hh₀⟩
  have hcard_erase : ((T.erase h₀).card : ℝ) = (T.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hh₀, Nat.cast_sub hcard_pos, Nat.cast_one]
  have hsum_eq : ∑ h ∈ T, f h = f h₀ + ∑ h ∈ T.erase h₀, f h :=
    (Finset.add_sum_erase T f hh₀).symm
  linarith only [herase_le, hcard_erase, hsum_eq, hgt]

private lemma exists_arcFlow_eq_one_of_step_pos [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {x : FeasibleRoute I → ℝ} {e : V × V} {step : Finset (V × V)}
    (hpos_sum : 0 < arcFlow I x e + arcSetFlow I x step) (hne1 : arcFlow I x e ≠ 1)
    (he_bin : IsBinary (arcFlow I x e)) (hbin : ∀ a ∈ step, IsBinary (arcFlow I x a)) :
    ∃ a ∈ step, arcFlow I x a = 1 := by
  have he0 : arcFlow I x e = 0 := he_bin.resolve_right hne1
  have hpos : 0 < arcSetFlow I x step := by linarith
  rw [arcSetFlow_def] at hpos
  obtain ⟨a, ha_step, ha_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  exact ⟨a, ha_step, (hbin a ha_step).resolve_left ha_ne0⟩

private lemma isBinary_arcFlow_solIndicator [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)}
    (hpart : ∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers)
    {a : V × V} (ha : a.1 ≠ I.depot ∨ a.2 ≠ I.depot) :
    IsBinary (arcFlow I (solIndicator S) a) := by
  by_cases hex : ∃ r ∈ S, a ∈ r.1.arcs I
  · exact Or.inr ((arcFlow_solIndicator_eq_one_iff hpart ha).mpr hex)
  · exact Or.inl (arcFlow_solIndicator_eq_zero_iff.mpr hex)

private lemma exists_isTSPMILPFeasible_of_isFVRPTSPSolution [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {S : Finset (FeasibleRoute I)}
    (hS : IsFVRPTSPSolution I S) :
    ∃ M η γ : ℝ, IsTSPMILPFeasible I M η γ (solIndicator S) := by
  let M : ℝ := ∑ r : FeasibleRoute I, |r.1.length I|
  have hM : ∀ r : FeasibleRoute I, r.1.length I ≤ M := fun r ↦
    (le_abs_self (r.1.length I)).trans
      (Finset.single_le_sum (f := fun r' : FeasibleRoute I ↦ |r'.1.length I|)
        (fun r' _ ↦ abs_nonneg _) (Finset.mem_univ r))
  obtain ⟨η, γ, htsp⟩ := (isFVRPTSPSolution_iff_exists_isTSPMILPFeasible hI hM S).mp hS
  exact ⟨M, η, γ, htsp⟩

end SharedLiftingHelpers

section ForwardLifting
variable {V : Type*}

/-- Forward elementarity lifting arc set `\Delta^{E,+}_h(P) = \{(v_h, v_j) : 1 \le j \le h - 1,
v_j \ne 0\}` for 1-indexed step `h` along path `P`. -/
def forwardElemLift [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    Finset (V × V) :=
  if hh : h - 1 < P.length then
    ((Finset.Icc 1 (h - 1)).attach.filter fun j ↦
      P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega) ≠ I.depot).image
      fun j ↦ (P[h - 1]'hh, P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega))
  else ∅

lemma forwardElemLift_def [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    forwardElemLift I P h =
      if hh : h - 1 < P.length then
        ((Finset.Icc 1 (h - 1)).attach.filter fun j ↦
          P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega) ≠ I.depot).image
          fun j ↦ (P[h - 1]'hh, P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega))
      else ∅ := rfl

@[simp] theorem forwardElemLift_one_eq_empty [DecidableEq V] (I : CVRPInstance V) (P : List V) :
    forwardElemLift I P 1 = ∅ := by
  rw [forwardElemLift_def]
  split_ifs
  · ext a; simp
  · rfl

/-- Forward TSP-optimality lifting arc set `\Delta^{TSP,+}_h(P) = \{(v_h, j) : j \notin
\{v_1, \ldots, v_{h+1}\}, (v_1, \ldots, v_h, j) \text{ is TSP-violating}\}`. -/
noncomputable def forwardTSPLift [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (h : ℕ) : Finset (V × V) :=
  @dite _ (h - 1 < P.length) (Classical.propDecidable _)
    (fun hh ↦ (@Finset.filter V
      (fun j ↦ j ∉ P.take (h + 1) ∧ IsTSPViolatingPath I (P.take h ++ [j]))
      (Classical.decPred _) Finset.univ).image fun j ↦ (P[h - 1]'hh, j))
    (fun _ ↦ ∅)

lemma forwardTSPLift_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    forwardTSPLift I P h =
      @dite _ (h - 1 < P.length) (Classical.propDecidable _)
        (fun hh ↦ (@Finset.filter V
          (fun j ↦ j ∉ P.take (h + 1) ∧ IsTSPViolatingPath I (P.take h ++ [j]))
          (Classical.decPred _) Finset.univ).image fun j ↦ (P[h - 1]'hh, j))
        (fun _ ↦ ∅) := rfl

@[simp] theorem forwardTSPLift_one_eq_empty [Fintype V] [DecidableEq V]
    (I : CVRPInstance V) (P : List V) : forwardTSPLift I P 1 = ∅ := by
  classical
  rw [forwardTSPLift_def]
  split_ifs with hh
  · ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    intro j hviol _
    exact not_isTSPViolatingPath_of_length_le_two (by simp) hviol.2
  · rfl

/-- Forward capacity lifting arc set `\Delta^{Q,+}_h(P) = \{(v_h, j) : j \notin
\{v_1, \ldots, v_{h+1}\}, \sum_{i=1}^h d_{v_i} + d_j > Q\}`. -/
def forwardCapLift [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    Finset (V × V) :=
  if hh : h - 1 < P.length then
    (Finset.univ.filter fun j ↦
      j ∉ P.take (h + 1) ∧ ((P.take h).map I.demand).sum + I.demand j > I.capacity).image
      fun j ↦ (P[h - 1]'hh, j)
  else ∅

lemma forwardCapLift_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    forwardCapLift I P h = if hh : h - 1 < P.length then
      (Finset.univ.filter fun j ↦
        j ∉ P.take (h + 1) ∧ ((P.take h).map I.demand).sum + I.demand j > I.capacity).image
        fun j ↦ (P[h - 1]'hh, j)
    else ∅ := rfl

/-- Combined forward lifting arc set `\Delta^+_h(P) = \Delta^{E,+}_h(P) \cup \Delta^{TSP,+}_h(P)
\cup \Delta^{Q,+}_h(P)` at 1-indexed step `h`. -/
noncomputable def forwardLiftStep [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (h : ℕ) : Finset (V × V) :=
  forwardElemLift I P h ∪ forwardTSPLift I P h ∪ forwardCapLift I P h

lemma forwardLiftStep_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    forwardLiftStep I P h = forwardElemLift I P h ∪ forwardTSPLift I P h ∪ forwardCapLift I P h :=
  rfl

/-- Total forward lifting arc set `\bigcup_{h=1}^{p-1} \Delta^+_h(P)` along path `P`. -/
noncomputable def forwardLiftSet [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) : Finset (V × V) :=
  (Finset.Icc 1 (P.length - 1)).biUnion (forwardLiftStep I P)

lemma forwardLiftSet_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) :
    forwardLiftSet I P = (Finset.Icc 1 (P.length - 1)).biUnion (forwardLiftStep I P) := rfl

/-- Satisfaction of the forward-lifted TSP-optimality cut `\eqref{eq:lifted_cut}`:
`x(A(P) \cup \bigcup_{h=1}^{p-1} \Delta^+_h(P)) \le |A(P)| - 1`. -/
def IsForwardLiftedCutSatisfied [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V)
    (x : FeasibleRoute I → ℝ) : Prop :=
  arcSetFlow I x (pathArcSet P ∪ forwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1

lemma isForwardLiftedCutSatisfied_def [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (x : FeasibleRoute I → ℝ) : IsForwardLiftedCutSatisfied I P x =
      (arcSetFlow I x (pathArcSet P ∪ forwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1) := rfl

@[simp, grind =] theorem isForwardLiftedCutSatisfied_iff [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} {x : FeasibleRoute I → ℝ} :
    IsForwardLiftedCutSatisfied I P x ↔
      arcSetFlow I x (pathArcSet P ∪ forwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1 :=
  Iff.rfl

private lemma fst_eq_of_mem_forwardLiftStep [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} {h : ℕ} (hh : h - 1 < P.length) {a : V × V}
    (ha : a ∈ forwardLiftStep I P h) :
    a.1 = P[h - 1]'hh := by
  classical
  rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union] at ha
  rcases ha with (he | ht) | hc
  · rw [forwardElemLift_def] at he
    split_ifs at he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rfl
  · rw [forwardTSPLift_def] at ht
    split_ifs at ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; rfl
  · rw [forwardCapLift_def] at hc
    split_ifs at hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc; rfl

private lemma forwardLiftStep_pairwiseDisjoint [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} (hP : IsRouteSubpath I P) :
    (Finset.Icc 1 (P.length - 1) : Set ℕ).PairwiseDisjoint (forwardLiftStep I P) := by
  intro h₁ hh₁ h₂ hh₂ hne
  simp only [Finset.mem_coe, Finset.mem_Icc] at hh₁ hh₂
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  have hf1 : a.1 = P[h₁ - 1]'(by omega) := fst_eq_of_mem_forwardLiftStep (by omega) ha₁
  have hf2 : a.1 = P[h₂ - 1]'(by omega) := fst_eq_of_mem_forwardLiftStep (by omega) ha₂
  have h1_dl : h₁ - 1 < P.dropLast.length := by rw [List.length_dropLast]; omega
  have h2_dl : h₂ - 1 < P.dropLast.length := by rw [List.length_dropLast]; omega
  have hdl_eq : P.dropLast[h₁ - 1]'h1_dl = P.dropLast[h₂ - 1]'h2_dl := by
    simp only [List.getElem_dropLast]
    exact hf1.symm.trans hf2
  have hidx : (⟨h₁ - 1, h1_dl⟩ : Fin P.dropLast.length) = ⟨h₂ - 1, h2_dl⟩ :=
    (List.nodup_iff_injective_getElem.mp hP.dropLast_nodup) hdl_eq
  have : h₁ - 1 = h₂ - 1 := Fin.mk.inj hidx
  omega

/-- Disjointness of `pathArcSet P` and the forward lifting arc set `forwardLiftSet I P`. -/
theorem disjoint_pathArcSet_forwardLiftSet [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) :
    Disjoint (pathArcSet P) (forwardLiftSet I P) := by
  classical
  rw [Finset.disjoint_left]
  intro a hap hal
  rw [forwardLiftSet_def, Finset.mem_biUnion] at hal
  obtain ⟨h, hh_mem, hah⟩ := hal
  rw [Finset.mem_Icc] at hh_mem
  have hf1 : a.1 = P[h - 1]'(by omega) := fst_eq_of_mem_forwardLiftStep (by omega) hah
  rw [mem_pathArcSet_iff, mem_pathArcs_iff_exists] at hap
  obtain ⟨i, hi, hi1, hi2⟩ := hap
  have hi_dl : i < P.dropLast.length := by rw [List.length_dropLast]; omega
  have hh_dl : h - 1 < P.dropLast.length := by rw [List.length_dropLast]; omega
  have hdl_eq : P.dropLast[i]'hi_dl = P.dropLast[h - 1]'hh_dl := by
    simp only [List.getElem_dropLast]
    exact hi1.trans hf1
  have hidx : (⟨i, hi_dl⟩ : Fin P.dropLast.length) = ⟨h - 1, hh_dl⟩ :=
    (List.nodup_iff_injective_getElem.mp hP.dropLast_nodup) hdl_eq
  have hi_eq : i = h - 1 := Fin.mk.inj hidx
  have ha2 : a.2 = P[h]'(by omega) := by rw [← hi2]; congr 1; omega
  have hmem_take : P[h]'(by omega) ∈ P.take (h + 1) := by
    have hh_take : h < (P.take (h + 1)).length := by simp; omega
    have hget : (P.take (h + 1))[h]'hh_take = P[h]'(by omega) := List.getElem_take
    exact hget ▸ List.getElem_mem hh_take
  rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union] at hah
  rcases hah with (he | ht) | hc
  · rw [forwardElemLift_def] at he
    split_ifs at he with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp he
      rw [Finset.mem_filter] at hj
      have hj_bounds := Finset.mem_Icc.mp j.2
      have hPh_eq : P[h]'(by omega) = P[j.1 - 1]'(by omega) :=
        ha2.symm.trans (congrArg Prod.snd hja).symm
      by_cases hh_last : h < P.length - 1
      · have hh2_dl : h < P.dropLast.length := by rw [List.length_dropLast]; omega
        have hj_dl : j.1 - 1 < P.dropLast.length := by rw [List.length_dropLast]; omega
        have hdl2 : P.dropLast[h]'hh2_dl = P.dropLast[j.1 - 1]'hj_dl := by
          simp only [List.getElem_dropLast]; exact hPh_eq
        have hidx2 : (⟨h, hh2_dl⟩ : Fin P.dropLast.length) = ⟨j.1 - 1, hj_dl⟩ :=
          (List.nodup_iff_injective_getElem.mp hP.dropLast_nodup) hdl2
        have : h = j.1 - 1 := Fin.mk.inj hidx2
        omega
      · have hh_eq : h = P.length - 1 := by omega
        have hne : P ≠ [] := List.ne_nil_of_length_pos (by have := hP.1; omega)
        have hlast_eq : P.getLast hne = P[h]'(by omega) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        by_cases hj1 : j.1 = 1
        · have hhead_eq : P.head hne = P[j.1 - 1]'(by omega) := by
            rw [List.head_eq_getElem_zero]; congr 1; omega
          have hhl : P.head hne = P.getLast hne := hhead_eq.trans (hPh_eq.symm.trans hlast_eq.symm)
          exact hj.2 (hhead_eq.symm.trans (hP.2.2.2.2.2 hne hhl).2)
        · have hint : P[j.1 - 1]'(by omega) ∈ Digraph.pathInterior P :=
            getElem_mem_pathInterior_of_bounds (m := j.1 - 1) (by omega) (by omega)
          exact hP.2.2.2.2.1 hne ((hlast_eq.trans hPh_eq) ▸ hint)
    · omega
  · rw [forwardTSPLift_def] at ht
    split_ifs at ht with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ht
      have hj' := (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ j).mp hj
      have hj_eq : j = P[h]'(by omega) := (congrArg Prod.snd hja).trans ha2
      exact hj'.2.1 (hj_eq ▸ hmem_take)
    · omega
  · rw [forwardCapLift_def] at hc
    split_ifs at hc with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp hc
      have hj' := Finset.mem_filter.mp hj
      have hj_eq : j = P[h]'(by omega) := (congrArg Prod.snd hja).trans ha2
      exact hj'.2.1 (hj_eq ▸ hmem_take)
    · omega

/-- Exact splitting `x(A(P) \cup \bigcup_{h=1}^{p-1} \Delta^+_h(P)) = x(A(P)) +
x(\bigcup_{h=1}^{p-1} \Delta^+_h(P))` in `\eqref{eq:lifted_cut}`. -/
theorem arcSetFlow_union_forwardLiftSet [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) (x : FeasibleRoute I → ℝ) :
    arcSetFlow I x (pathArcSet P ∪ forwardLiftSet I P) =
      arcSetFlow I x (pathArcSet P) + arcSetFlow I x (forwardLiftSet I P) := by
  rw [arcSetFlow_def, arcSetFlow_def, arcSetFlow_def,
    Finset.sum_union (disjoint_pathArcSet_forwardLiftSet hP)]

/-- Rewriting `\eqref{eq:lifted_cut_rewritten}` of the forward-lifted cut left-hand side as a sum
over steps `h = 1, \ldots, p - 1`. -/
theorem forward_lifted_cut_lhs_eq_sum [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) (x : FeasibleRoute I → ℝ) :
    arcSetFlow I x (pathArcSet P) + arcSetFlow I x (forwardLiftSet I P) =
      ∑ h ∈ (Finset.Icc 1 (P.length - 1)).attach,
        (arcFlow I x
          (P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega),
           P[h.1]'(by have := Finset.mem_Icc.mp h.2; omega)) +
          arcSetFlow I x (forwardLiftStep I P h.1)) := by
  have h2 := hP.1
  have hpath :
      arcSetFlow I x (pathArcSet P) =
        ∑ h ∈ (Finset.Icc 1 (P.length - 1)).attach,
          arcFlow I x
            (P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega),
             P[h.1]'(by have := Finset.mem_Icc.mp h.2; omega)) := by
    rw [pathArcSet_flow_eq_sum_range hP]
    refine Finset.sum_bij
      (fun k _ ↦ ⟨k.1 + 1,
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp k.2; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; dsimp at this; omega))
      (fun h _ ↦ by
        have hh := Finset.mem_Icc.mp h.2
        exact ⟨⟨h.1 - 1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_univ _,
          Subtype.ext (by dsimp; omega)⟩)
      (fun k _ ↦ by congr 1)
  have hlift :
      arcSetFlow I x (forwardLiftSet I P) =
        ∑ h ∈ (Finset.Icc 1 (P.length - 1)).attach, arcSetFlow I x (forwardLiftStep I P h.1) := by
    simp only [arcSetFlow_def]
    rw [forwardLiftSet_def, Finset.sum_biUnion (forwardLiftStep_pairwiseDisjoint hP),
      ← Finset.sum_attach (Finset.Icc 1 (P.length - 1))
        (fun h ↦ ∑ a ∈ forwardLiftStep I P h, arcFlow I x a)]
  rw [hpath, hlift, ← Finset.sum_add_distrib]

/-- First auxiliary fact in Proposition 1: for `2 \le h \le p - 1`, `v_h \in N` by
`\eqref{aspt:depot}`, so degree conservation yields `x_{v_h, v_{h+1}} + x(\Delta^+_h(P)) \le 1`. -/
theorem forward_step_sum_le_one_of_mem_Icc [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) {x : FeasibleRoute I → ℝ}
    (hx_nn : ∀ r, 0 ≤ x r)
    (hx_part : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {h : ℕ} (hh1 : 2 ≤ h) (hh2 : h ≤ P.length - 1) :
    arcFlow I x (P[h - 1]'(by omega), P[h]'(by omega)) +
      arcSetFlow I x (forwardLiftStep I P h) ≤ 1 := by
  have hcust : P[h - 1]'(by omega) ∈ I.customers :=
    getElem_mem_customers_of_isRouteSubpath hP (by omega) (by omega)
  have hnot_mem : (P[h - 1]'(by omega), P[h]'(by omega)) ∉ forwardLiftStep I P h := by
    intro hmem
    have ha_path : (P[h - 1]'(by omega), P[h]'(by omega)) ∈ pathArcSet P := by
      rw [mem_pathArcSet_iff, mem_pathArcs_iff_exists]
      exact ⟨h - 1, by omega, rfl, by congr 1; omega⟩
    have ha_lift : (P[h - 1]'(by omega), P[h]'(by omega)) ∈ forwardLiftSet I P := by
      rw [forwardLiftSet_def, Finset.mem_biUnion]
      exact ⟨h, Finset.mem_Icc.mpr ⟨by omega, hh2⟩, hmem⟩
    exact Finset.disjoint_left.mp (disjoint_pathArcSet_forwardLiftSet hP) ha_path ha_lift
  have hle := arcSetFlow_le_one_of_common_fst hx_nn hx_part hcust
    (A := insert (P[h - 1]'(by omega), P[h]'(by omega)) (forwardLiftStep I P h))
    (fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rfl
      · exact fst_eq_of_mem_forwardLiftStep (by omega) ha')
  rwa [arcSetFlow_def, Finset.sum_insert hnot_mem, ← arcSetFlow_def] at hle

/-- Third auxiliary fact in Proposition 1: every arc `a \in \Delta^{Q,+}_1(P)` has `x_a = 0` on
MILP-feasible solutions of admissible instances. -/
theorem arcFlow_eq_zero_of_mem_forwardCapLift_one [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {P : List V} (hP : IsRouteSubpath I P)
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x)
    {a : V × V} (ha : a ∈ forwardCapLift I P 1) :
    arcFlow I x a = 0 := by
  have _ := hx.binary
  have h2 := hP.1
  rw [forwardCapLift_def] at ha
  split_ifs at ha with hh'
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter] at hj
    have hj_ne : P[0]'(by omega) ≠ j := by
      intro heq
      have h0_take : P[0]'(by omega) ∈ P.take 2 := by
        have : 0 < (P.take 2).length := by simp; omega
        have hget : (P.take 2)[0]'this = P[0]'(by omega) := List.getElem_take
        exact hget ▸ List.getElem_mem this
      exact hj.2.1 (heq ▸ h0_take)
    have htake1 : ((P.take 1).map I.demand).sum = I.demand (P[0]'(by omega)) := by
      cases P with | nil => simp at h2 | cons _ _ => simp
    exact arcFlow_eq_zero_of_demand_add_gt_capacity hI x hj_ne (by rw [← htake1]; exact hj.2.2)
  · omega

/-- Combined step-1 vanishing `x(\Delta^+_1(P)) = 0` in Proposition 1. -/
theorem arcSetFlow_forwardLiftStep_one_eq_zero [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {P : List V} (hP : IsRouteSubpath I P)
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x) :
    arcSetFlow I x (forwardLiftStep I P 1) = 0 :=
  arcSetFlow_union_three_eq_zero (fun r ↦ (hx.binary r).nonneg)
    (forwardElemLift_one_eq_empty I P) (forwardTSPLift_one_eq_empty I P)
    fun _ ha ↦ arcFlow_eq_zero_of_mem_forwardCapLift_one hI hP hx ha

/-- **Proposition 1** (MILP form): for every admissible CVRP instance and every TSP-violating
route subpath `P`, the forward-lifted TSP-optimality cut `\eqref{eq:lifted_cut}` is satisfied by
every F-CVRP-TSP MILP-feasible solution `(η, γ, x)`. -/
theorem forward_lifted_cut_valid_of_isTSPMILPFeasible [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {M η γ : ℝ} {x : FeasibleRoute I → ℝ}
    (hx : IsTSPMILPFeasible I M η γ x) {P : List V} (hP : IsTSPViolatingPath I P) :
    IsForwardLiftedCutSatisfied I P x := by
  classical
  by_contra hviol
  rw [isForwardLiftedCutSatisfied_iff, not_le] at hviol
  have hsub := hP.1
  have h3 := three_le_length_of_isTSPViolatingPath hP
  have hmilp := hx.isMILPFeasible
  have hnn : ∀ r, 0 ≤ x r := fun r ↦ (hmilp.binary r).nonneg
  have hS := hx.isFVRPTSPSolution_selectedRoutes
  have hx_eq : x = solIndicator (selectedRoutes x) :=
    (solIndicator_selectedRoutes hmilp.binary).symm
  have hpart : ∀ i ∈ I.customers, ∃! r ∈ selectedRoutes x, i ∈ r.1.customers :=
    fun i hi ↦ hS.isFeasibleSolution.existsUnique_route hi
  rw [arcSetFlow_union_forwardLiftSet hsub, forward_lifted_cut_lhs_eq_sum hsub,
    hsub.pathArcSet_card] at hviol
  let f : ℕ → ℝ := fun h ↦
    if hh : 1 ≤ h ∧ h ≤ P.length - 1 then
      arcFlow I x (P[h - 1]'(by omega), P[h]'(by omega)) +
        arcSetFlow I x (forwardLiftStep I P h)
    else 0
  have hf_val : ∀ (h : ℕ) (hh1 : 1 ≤ h) (hh2 : h ≤ P.length - 1),
      f h = arcFlow I x (P[h - 1]'(by omega), P[h]'(by omega)) +
        arcSetFlow I x (forwardLiftStep I P h) := by
    intro h hh1 hh2; dsimp only [f]; split_ifs with hcond
    · rfl
    · exact absurd ⟨hh1, hh2⟩ hcond
  have hsum_eq :
      ∑ h ∈ (Finset.Icc 1 (P.length - 1)).attach,
        (arcFlow I x
          (P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega),
           P[h.1]'(by have := Finset.mem_Icc.mp h.2; omega)) +
          arcSetFlow I x (forwardLiftStep I P h.1)) =
      ∑ h ∈ Finset.Icc 1 (P.length - 1), f h := by
    rw [← Finset.sum_attach (Finset.Icc 1 (P.length - 1)) f]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hh := Finset.mem_Icc.mp h.2
    exact (hf_val h.1 hh.1 hh.2).symm
  rw [hsum_eq] at hviol
  have hf1 : f 1 ≤ 1 := by
    rw [hf_val 1 (le_refl _) (by omega),
      arcSetFlow_forwardLiftStep_one_eq_zero hI hsub hmilp, add_zero]
    exact arcFlow_le_one_of_snd_mem_customers hnn (fun _ hi ↦ hmilp.partition hi)
      (getElem_mem_customers_of_isRouteSubpath hsub (by omega) (by omega))
  have hfT : ∀ h ∈ Finset.Icc 1 (P.length - 1), f h ≤ 1 := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    by_cases h1 : h = 1
    · exact h1 ▸ hf1
    · rw [hf_val h hh'.1 hh'.2]
      exact forward_step_sum_le_one_of_mem_Icc hsub hnn (fun _ hi ↦ hmilp.partition hi)
        (by omega) hh'.2
  have hcard1 : ((Finset.Icc 1 (P.length - 1)).card : ℝ) - 1 =
      ((P.length - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.card_Icc]; simp
  have hpos_all : ∀ h ∈ Finset.Icc 1 (P.length - 1), 0 < f h :=
    fun _ hh ↦ pos_of_sum_gt_card_sub_one hfT (hcard1 ▸ hviol) hh
  have hne0 : (P[0]'(by omega), P[1]'(by omega)).1 ≠ I.depot ∨
      (P[0]'(by omega), P[1]'(by omega)).2 ≠ I.depot :=
    Or.inr ((CVRPInstance.mem_customers_iff).mp
      (getElem_mem_customers_of_isRouteSubpath hsub (by omega) (by omega)))
  have h1_flow : arcFlow I x (P[0]'(by omega), P[1]'(by omega)) = 1 := by
    have hpos1 := hpos_all 1 (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)
    rw [hf_val 1 (le_refl _) (by omega),
      arcSetFlow_forwardLiftStep_one_eq_zero hI hsub hmilp, add_zero] at hpos1
    have hbin1 : IsBinary (arcFlow I x (P[0]'(by omega), P[1]'(by omega))) := by
      rw [hx_eq]; exact isBinary_arcFlow_solIndicator hpart hne0
    exact hbin1.resolve_left (ne_of_gt hpos1)
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ P.length - 1),
      ∃ (r₀ : FeasibleRoute I) (pre suf : List V),
        r₀ ∈ selectedRoutes x ∧ pre ++ P.take (k + 1) ++ suf = r₀.1.vertices I := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hm2
      cases m with
      | zero =>
        have h1_sol : arcFlow I (solIndicator (selectedRoutes x))
            (P[0]'(by omega), P[1]'(by omega)) = 1 := hx_eq ▸ h1_flow
        obtain ⟨r₀, hr₀S, ha0⟩ := (arcFlow_solIndicator_eq_one_iff hpart hne0).mp h1_sol
        rw [r₀.1.arcs_def I, mem_pathArcs_iff_exists] at ha0
        obtain ⟨idx, hidx, hL0, hL1⟩ := ha0
        have htake2 : P.take 2 = [P[0]'(by omega), P[1]'(by omega)] := by
          cases P with
          | nil => simp at h3
          | cons a rest =>
            cases rest with
            | nil => simp at h3
            | cons b rest' => simp
        refine ⟨r₀, (r₀.1.vertices I).take idx, (r₀.1.vertices I).drop (idx + 2), hr₀S, ?_⟩
        rw [htake2]
        have hdrop : (r₀.1.vertices I).drop idx =
            [P[0]'(by omega), P[1]'(by omega)] ++ (r₀.1.vertices I).drop (idx + 2) := by
          refine List.ext_getElem (by simp; omega) fun q hq1 hq2 ↦ ?_
          rw [List.getElem_drop]
          rcases q with _ | _ | q'
          · simpa using hL0
          · simpa using hL1
          · rw [List.getElem_append_right (by simp), List.getElem_drop]
            congr 1; simp only [List.length_cons, List.length_nil]; omega
        rw [List.append_assoc, ← hdrop, List.take_append_drop]
      | succ m' =>
        let k := m' + 2
        obtain ⟨r₀, pre, suf, hr₀S, hvert⟩ := ih (by omega) (by omega)
        have hvk_cust : P[k - 1]'(by omega) ∈ I.customers :=
          getElem_mem_customers_of_isRouteSubpath hsub (by omega) (by omega)
        have hvk_dep : P[k - 1]'(by omega) ≠ I.depot :=
          (CVRPInstance.mem_customers_iff).mp hvk_cust
        have hsuf_ne : suf ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at hvert
          have hlast := congrArg List.getLast? hvert
          rw [r₀.1.vertices_getLast? I] at hlast
          have htk_ne : P.take k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          rw [List.getLast?_append_of_ne_nil _ htk_ne,
            List.getLast?_eq_some_getLast htk_ne] at hlast
          have htk_last : (P.take k).getLast htk_ne = P[k - 1]'(by omega) := by
            rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; simp; omega
          exact hvk_dep (htk_last.symm.trans (Option.some.inj hlast))
        obtain ⟨w, suf', rfl⟩ := List.exists_cons_of_ne_nil hsuf_ne
        have htk_split : P.take (m' + 1 + 1) = P.take (k - 1) ++ [P[k - 1]'(by omega)] :=
          take_succ_eq_append (P := P) (m := m' + 1) (by omega)
        have harc_w : (P[k - 1]'(by omega), w) ∈ r₀.1.arcs I := by
          rw [r₀.1.arcs_def I, ← hvert, htk_split]
          have hpre_full :
              pre ++ (P.take (k - 1) ++ [P[k - 1]'(by omega)]) ++ (w :: suf') =
                (pre ++ P.take (k - 1)) ++ (P[k - 1]'(by omega) :: w :: suf') := by
            simp only [List.append_assoc, List.singleton_append]
          rw [hpre_full, mem_pathArcs_iff_exists]
          refine ⟨(pre ++ P.take (k - 1)).length, by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (le_refl _)]; simp
          · rw [List.getElem_append_right (by omega)]; simp
        have hw_flow : arcFlow I x (P[k - 1]'(by omega), w) = 1 := by
          rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart (Or.inl hvk_dep)]
          exact ⟨r₀, hr₀S, harc_w⟩
        have hfk := hpos_all k (Finset.mem_Icc.mpr ⟨by omega, hm2⟩)
        rw [hf_val k (by omega) hm2] at hfk
        obtain ⟨_, _, hw_uniq⟩ :=
          existsUnique_arcFlow_out_eq_one hmilp.binary (fun _ hi ↦ hmilp.partition hi) hvk_cust
        have hstep_flow : arcFlow I x (P[k - 1]'(by omega), P[k]'(by omega)) = 1 := by
          by_contra hne1
          obtain ⟨a, ha_step, ha_one⟩ := exists_arcFlow_eq_one_of_step_pos hfk hne1
            (by rw [hx_eq]; exact isBinary_arcFlow_solIndicator hpart (Or.inl hvk_dep))
            (fun a ha ↦ by
              have ha_fst := fst_eq_of_mem_forwardLiftStep (by omega) ha
              rw [hx_eq]
              exact isBinary_arcFlow_solIndicator hpart (Or.inl (ha_fst ▸ hvk_dep)))
          have ha_fst : a.1 = P[k - 1]'(by omega) :=
            fst_eq_of_mem_forwardLiftStep (by omega) ha_step
          have ha_pair : (P[k - 1]'(by omega), a.2) = a := Prod.ext ha_fst.symm rfl
          have ha2_eq_w : a.2 = w :=
            (hw_uniq a.2 (ha_pair ▸ ha_one)).trans (hw_uniq w hw_flow).symm
          have ha_eq_w : a = (P[k - 1]'(by omega), w) := Prod.ext ha_fst ha2_eq_w
          rw [ha_eq_w] at ha_step
          have hinf : pre ++ (P.take k ++ [w]) ++ suf' = r₀.1.vertices I := by
            simpa [List.append_assoc] using hvert
          rw [forwardLiftStep_def, Finset.mem_union, Finset.mem_union] at ha_step
          rcases ha_step with (he | ht) | hc
          · rw [forwardElemLift_def] at he
            split_ifs at he with hh'
            · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp he
              have hj' := Finset.mem_filter.mp hj
              have hj_bounds := Finset.mem_Icc.mp j.2
              have hw_eq_j : P[j.1 - 1]'(by omega) = w := congrArg Prod.snd hja
              have hmem_tk : w ∈ P.take k := by
                have hj_tk : j.1 - 1 < (P.take k).length := by simp; omega
                have hget : (P.take k)[j.1 - 1]'hj_tk = P[j.1 - 1]'(by omega) := List.getElem_take
                exact hw_eq_j ▸ hget ▸ List.getElem_mem hj_tk
              have hdup_eq : (pre ++ P.take k) ++ (w :: suf') = r₀.1.vertices I := by
                simpa [List.append_assoc] using hvert
              exact dup_customer_impossible_in_vertices r₀.2 hdup_eq
                (List.mem_append_right _ hmem_tk) (hw_eq_j ▸ hj'.2)
            · omega
          · rw [forwardTSPLift_def] at ht
            split_ifs at ht with hh'
            · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ht
              have hj' := (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ j).mp hj
              have hj_eq : j = w := congrArg Prod.snd hja
              exact not_isTSPOptimalRoute_of_infix_isTSPViolatingPath r₀.2
                (hj_eq ▸ hinf) hj'.2.2 (hS.tspOptimal hr₀S)
            · omega
          · rw [forwardCapLift_def] at hc
            split_ifs at hc with hh'
            · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp hc
              have hj' := Finset.mem_filter.mp hj
              have hw_eq_j : j = w := congrArg Prod.snd hja
              have htk_nd : (P.take k).Nodup := by
                have hpref : P.take k <+: P.dropLast := by
                  refine ⟨P.dropLast.drop k, ?_⟩
                  refine List.ext_getElem
                    (by simp [List.length_append, List.length_dropLast]; omega) fun q hq1 hq2 ↦ ?_
                  have htk_len : (P.take k).length = k := by
                    rw [List.length_take, Nat.min_eq_left (by omega)]
                  by_cases hqk : q < (P.take k).length
                  · rw [List.getElem_append_left hqk, List.getElem_take, List.getElem_dropLast]
                  · rw [List.getElem_append_right (by omega), List.getElem_drop]
                    congr 1; rw [htk_len]; omega
                exact hpref.nodup hsub.dropLast_nodup
              have hw_not_tk : w ∉ P.take k := by
                intro hmem
                have hsub_tk : P.take k ⊆ P.take (k + 1) := by
                  intro z hz
                  obtain ⟨q, hq, hzq⟩ := List.getElem_of_mem hz
                  have hq' : q < (P.take (k + 1)).length := by simp at hq ⊢; omega
                  have hget : (P.take (k + 1))[q]'hq' = (P.take k)[q]'hq := by
                    simp [List.getElem_take]
                  exact hzq ▸ hget ▸ List.getElem_mem hq'
                exact hj'.2.1 (hw_eq_j ▸ hsub_tk hmem)
              have hL_nd : (P.take k ++ [w]).Nodup :=
                List.nodup_append.mpr ⟨htk_nd, List.nodup_singleton w, fun a ha b hb hab ↦ by
                  simp only [List.mem_singleton] at hb
                  exact hw_not_tk (hab.trans hb ▸ ha)⟩
              have hL_cap : ((P.take k ++ [w]).map I.demand).sum > I.capacity := by
                simpa [List.map_append, List.sum_append, hw_eq_j] using hj'.2.2
              exact not_infix_of_nodup_demand_gt_capacity hI r₀.2 hL_nd hL_cap ⟨pre, suf', hinf⟩
            · omega
        have hw_eq_Pk : w = P[k]'(by omega) :=
          (hw_uniq w hw_flow).trans (hw_uniq (P[k]'(by omega)) hstep_flow).symm
        refine ⟨r₀, pre, suf', hr₀S, ?_⟩
        rw [take_succ_eq_append (by omega), ← hw_eq_Pk]
        simpa [List.append_assoc] using hvert
  obtain ⟨r₀, pre, suf, hr₀S, hvert⟩ := hind (P.length - 1) (by omega) (le_refl _)
  have htake_all : P.take (P.length - 1 + 1) = P := by
    have : P.length - 1 + 1 = P.length := by omega
    rw [this, List.take_length]
  rw [htake_all] at hvert
  exact not_isTSPOptimalRoute_of_infix_isTSPViolatingPath r₀.2 hvert hP (hS.tspOptimal hr₀S)

/-- **Proposition 1** (solution-set form): for every admissible CVRP instance, every feasible
F-CVRP-TSP solution `S`, and every TSP-violating route subpath `P`, `solIndicator S` satisfies the
forward-lifted TSP-optimality cut `\eqref{eq:lifted_cut}`. -/
theorem forward_lifted_cut_valid_of_isFVRPTSPSolution [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {S : Finset (FeasibleRoute I)}
    (hS : IsFVRPTSPSolution I S) {P : List V} (hP : IsTSPViolatingPath I P) :
    IsForwardLiftedCutSatisfied I P (solIndicator S) := by
  obtain ⟨_, _, _, htsp⟩ := exists_isTSPMILPFeasible_of_isFVRPTSPSolution hI hS
  exact forward_lifted_cut_valid_of_isTSPMILPFeasible hI htsp hP

/-- Strengthening dominance: on any nonnegative route assignment `x`, satisfaction of the
forward-lifted TSP-optimality cut `\eqref{eq:lifted_cut}` implies satisfaction of the base
TSP-optimality cut `\eqref{eq:tsp_cut}`. -/
theorem forward_lifted_cut_implies_tsp_cut [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hlift : IsForwardLiftedCutSatisfied I P x) :
    IsTSPCutSatisfied I P x := by
  rw [isForwardLiftedCutSatisfied_iff, arcSetFlow_union_forwardLiftSet hP] at hlift
  rw [isTSPCutSatisfied_iff]
  linarith [arcSetFlow_nonneg hx_nn (forwardLiftSet I P)]

end ForwardLifting

section BackwardLifting
variable {V : Type*}

/-- Backward elementarity lifting arc set `\Delta^{E,-}_h(P) = \{(v_j, v_h) : h + 1 \le j \le p,
v_j \ne 0\}` for 1-indexed step `h` along path `P`. -/
def backwardElemLift [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    Finset (V × V) :=
  if hh : h - 1 < P.length then
    ((Finset.Icc (h + 1) P.length).attach.filter fun j ↦
      P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega) ≠ I.depot).image
      fun j ↦ (P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega), P[h - 1]'hh)
  else ∅

lemma backwardElemLift_def [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    backwardElemLift I P h =
      if hh : h - 1 < P.length then
        ((Finset.Icc (h + 1) P.length).attach.filter fun j ↦
          P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega) ≠ I.depot).image
          fun j ↦ (P[j.1 - 1]'(by have := Finset.mem_Icc.mp j.2; omega), P[h - 1]'hh)
      else ∅ := rfl

@[simp] theorem backwardElemLift_length_eq_empty [DecidableEq V]
    (I : CVRPInstance V) (P : List V) : backwardElemLift I P P.length = ∅ := by
  rw [backwardElemLift_def]
  split_ifs
  · ext a; simp
  · rfl

/-- Backward TSP-optimality lifting arc set `\Delta^{TSP,-}_h(P) = \{(j, v_h) : j \notin
\{v_{h-1}, \ldots, v_p\}, (j, v_h, \ldots, v_p) \text{ is TSP-violating}\}`. -/
noncomputable def backwardTSPLift [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (h : ℕ) : Finset (V × V) :=
  @dite _ (h - 1 < P.length) (Classical.propDecidable _)
    (fun hh ↦ (@Finset.filter V
      (fun j ↦ j ∉ P.drop (h - 2) ∧ IsTSPViolatingPath I (j :: P.drop (h - 1)))
      (Classical.decPred _) Finset.univ).image fun j ↦ (j, P[h - 1]'hh))
    (fun _ ↦ ∅)

lemma backwardTSPLift_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    backwardTSPLift I P h =
      @dite _ (h - 1 < P.length) (Classical.propDecidable _)
        (fun hh ↦ (@Finset.filter V
          (fun j ↦ j ∉ P.drop (h - 2) ∧ IsTSPViolatingPath I (j :: P.drop (h - 1)))
          (Classical.decPred _) Finset.univ).image fun j ↦ (j, P[h - 1]'hh))
        (fun _ ↦ ∅) := rfl

@[simp] theorem backwardTSPLift_length_eq_empty [Fintype V] [DecidableEq V]
    (I : CVRPInstance V) (P : List V) : backwardTSPLift I P P.length = ∅ := by
  classical
  rw [backwardTSPLift_def]
  split_ifs with hh
  · ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    intro j hviol _
    have hlen : (j :: P.drop (P.length - 1)).length ≤ 2 := by simp; omega
    exact not_isTSPViolatingPath_of_length_le_two hlen hviol.2
  · rfl

/-- Backward capacity lifting arc set `\Delta^{Q,-}_h(P) = \{(j, v_h) : j \notin
\{v_{h-1}, \ldots, v_p\}, d_j + \sum_{i=h}^p d_{v_i} > Q\}`. -/
def backwardCapLift [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    Finset (V × V) :=
  if hh : h - 1 < P.length then
    (Finset.univ.filter fun j ↦
      j ∉ P.drop (h - 2) ∧ I.demand j + ((P.drop (h - 1)).map I.demand).sum > I.capacity).image
      fun j ↦ (j, P[h - 1]'hh)
  else ∅

lemma backwardCapLift_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    backwardCapLift I P h = if hh : h - 1 < P.length then
      (Finset.univ.filter fun j ↦
        j ∉ P.drop (h - 2) ∧
          I.demand j + ((P.drop (h - 1)).map I.demand).sum > I.capacity).image
        fun j ↦ (j, P[h - 1]'hh)
    else ∅ := rfl

/-- Combined backward lifting arc set `\Delta^-_h(P) = \Delta^{E,-}_h(P) \cup \Delta^{TSP,-}_h(P)
\cup \Delta^{Q,-}_h(P)` at 1-indexed step `h`. -/
noncomputable def backwardLiftStep [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (h : ℕ) : Finset (V × V) :=
  backwardElemLift I P h ∪ backwardTSPLift I P h ∪ backwardCapLift I P h

lemma backwardLiftStep_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) (h : ℕ) :
    backwardLiftStep I P h =
      backwardElemLift I P h ∪ backwardTSPLift I P h ∪ backwardCapLift I P h := rfl

/-- Total backward lifting arc set `\bigcup_{h=2}^{p} \Delta^-_h(P)` along path `P`. -/
noncomputable def backwardLiftSet [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) : Finset (V × V) :=
  (Finset.Icc 2 P.length).biUnion (backwardLiftStep I P)

lemma backwardLiftSet_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V) :
    backwardLiftSet I P = (Finset.Icc 2 P.length).biUnion (backwardLiftStep I P) := rfl

/-- Satisfaction of the backward-lifted TSP-optimality cut `\eqref{eq:backward_lifted_cut}`:
`x(A(P) \cup \bigcup_{h=2}^p \Delta^-_h(P)) \le |A(P)| - 1`. -/
def IsBackwardLiftedCutSatisfied [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V)
    (x : FeasibleRoute I → ℝ) : Prop :=
  arcSetFlow I x (pathArcSet P ∪ backwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1

lemma isBackwardLiftedCutSatisfied_def [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (P : List V) (x : FeasibleRoute I → ℝ) : IsBackwardLiftedCutSatisfied I P x =
      (arcSetFlow I x (pathArcSet P ∪ backwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1) := rfl

@[simp, grind =] theorem isBackwardLiftedCutSatisfied_iff [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} {x : FeasibleRoute I → ℝ} :
    IsBackwardLiftedCutSatisfied I P x ↔
      arcSetFlow I x (pathArcSet P ∪ backwardLiftSet I P) ≤ ((pathArcSet P).card : ℝ) - 1 :=
  Iff.rfl

private lemma snd_eq_of_mem_backwardLiftStep [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} {h : ℕ} (hh : h - 1 < P.length) {a : V × V}
    (ha : a ∈ backwardLiftStep I P h) :
    a.2 = P[h - 1]'hh := by
  classical
  rw [backwardLiftStep_def, Finset.mem_union, Finset.mem_union] at ha
  rcases ha with (he | ht) | hc
  · rw [backwardElemLift_def] at he
    split_ifs at he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rfl
  · rw [backwardTSPLift_def] at ht
    split_ifs at ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; rfl
  · rw [backwardCapLift_def] at hc
    split_ifs at hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc; rfl

private lemma backwardLiftStep_pairwiseDisjoint [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {P : List V} (hP : IsRouteSubpath I P) :
    (Finset.Icc 2 P.length : Set ℕ).PairwiseDisjoint (backwardLiftStep I P) := by
  intro h₁ hh₁ h₂ hh₂ hne
  simp only [Finset.mem_coe, Finset.mem_Icc] at hh₁ hh₂
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  have hs1 : a.2 = P[h₁ - 1]'(by omega) := snd_eq_of_mem_backwardLiftStep (by omega) ha₁
  have hs2 : a.2 = P[h₂ - 1]'(by omega) := snd_eq_of_mem_backwardLiftStep (by omega) ha₂
  have h1_tl : h₁ - 2 < P.tail.length := by rw [List.length_tail]; omega
  have h2_tl : h₂ - 2 < P.tail.length := by rw [List.length_tail]; omega
  have htl_eq : P.tail[h₁ - 2]'h1_tl = P.tail[h₂ - 2]'h2_tl := by
    rw [List.getElem_tail, List.getElem_tail]
    have hi1 : h₁ - 2 + 1 = h₁ - 1 := by omega
    have hi2 : h₂ - 2 + 1 = h₂ - 1 := by omega
    simpa [hi1, hi2] using hs1.symm.trans hs2
  have hidx : (⟨h₁ - 2, h1_tl⟩ : Fin P.tail.length) = ⟨h₂ - 2, h2_tl⟩ :=
    (List.nodup_iff_injective_getElem.mp hP.tail_nodup) htl_eq
  have : h₁ - 2 = h₂ - 2 := Fin.mk.inj hidx
  omega

/-- Disjointness of `pathArcSet P` and the backward lifting arc set `backwardLiftSet I P`. -/
theorem disjoint_pathArcSet_backwardLiftSet [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) :
    Disjoint (pathArcSet P) (backwardLiftSet I P) := by
  classical
  rw [Finset.disjoint_left]
  intro a hap hal
  rw [backwardLiftSet_def, Finset.mem_biUnion] at hal
  obtain ⟨h, hh_mem, hah⟩ := hal
  rw [Finset.mem_Icc] at hh_mem
  have hs2 : a.2 = P[h - 1]'(by omega) := snd_eq_of_mem_backwardLiftStep (by omega) hah
  rw [mem_pathArcSet_iff, mem_pathArcs_iff_exists] at hap
  obtain ⟨i, hi, hi1, hi2⟩ := hap
  have hi_tl : i < P.tail.length := by rw [List.length_tail]; omega
  have hh_tl : h - 2 < P.tail.length := by rw [List.length_tail]; omega
  have htl_eq : P.tail[i]'hi_tl = P.tail[h - 2]'hh_tl := by
    rw [List.getElem_tail, List.getElem_tail]
    have hh_idx : h - 2 + 1 = h - 1 := by omega
    simpa [hh_idx] using hi2.trans hs2
  have hidx : (⟨i, hi_tl⟩ : Fin P.tail.length) = ⟨h - 2, hh_tl⟩ :=
    (List.nodup_iff_injective_getElem.mp hP.tail_nodup) htl_eq
  have hi_eq : i = h - 2 := Fin.mk.inj hidx
  have ha1 : a.1 = P[h - 2]'(by omega) := by rw [← hi1]; congr 1
  have hmem_drop : P[h - 2]'(by omega) ∈ P.drop (h - 2) := by
    have h0 : 0 < (P.drop (h - 2)).length := by simp; omega
    have hget : (P.drop (h - 2))[0]'h0 = P[h - 2]'(by omega) := by simp
    exact hget ▸ List.getElem_mem h0
  rw [backwardLiftStep_def, Finset.mem_union, Finset.mem_union] at hah
  rcases hah with (he | ht) | hc
  · rw [backwardElemLift_def] at he
    split_ifs at he with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp he
      rw [Finset.mem_filter] at hj
      have hj_bounds := Finset.mem_Icc.mp j.2
      have hPh2_eq : P[h - 2]'(by omega) = P[j.1 - 1]'(by omega) :=
        ha1.symm.trans (congrArg Prod.fst hja).symm
      by_cases hh3 : 3 ≤ h
      · have hh_tl2 : h - 3 < P.tail.length := by rw [List.length_tail]; omega
        have hj_tl2 : j.1 - 2 < P.tail.length := by rw [List.length_tail]; omega
        have htl2 : P.tail[h - 3]'hh_tl2 = P.tail[j.1 - 2]'hj_tl2 := by
          rw [List.getElem_tail, List.getElem_tail]
          have hi1' : h - 3 + 1 = h - 2 := by omega
          have hi2' : j.1 - 2 + 1 = j.1 - 1 := by omega
          simpa [hi1', hi2'] using hPh2_eq
        have hidx2 : (⟨h - 3, hh_tl2⟩ : Fin P.tail.length) = ⟨j.1 - 2, hj_tl2⟩ :=
          (List.nodup_iff_injective_getElem.mp hP.tail_nodup) htl2
        have : h - 3 = j.1 - 2 := Fin.mk.inj hidx2
        omega
      · have hh2 : h = 2 := by omega
        have hne : P ≠ [] := List.ne_nil_of_length_pos (by have := hP.1; omega)
        have hhead_eq : P.head hne = P[h - 2]'(by omega) := by
          rw [List.head_eq_getElem_zero]; congr 1; omega
        by_cases hj_last : j.1 = P.length
        · have hlast_eq : P.getLast hne = P[j.1 - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have hhl : P.head hne = P.getLast hne := hhead_eq.trans (hPh2_eq.trans hlast_eq.symm)
          exact hj.2 (hlast_eq.symm.trans (hhl.symm.trans (hP.2.2.2.2.2 hne hhl).2))
        · have hint : P[j.1 - 1]'(by omega) ∈ Digraph.pathInterior P :=
            getElem_mem_pathInterior_of_bounds (m := j.1 - 1) (by omega) (by omega)
          exact hP.2.2.2.1 hne ((hhead_eq.trans hPh2_eq) ▸ hint)
    · omega
  · rw [backwardTSPLift_def] at ht
    split_ifs at ht with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ht
      have hj' := (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ j).mp hj
      have hj_eq : j = P[h - 2]'(by omega) := (congrArg Prod.fst hja).trans ha1
      exact hj'.2.1 (hj_eq ▸ hmem_drop)
    · omega
  · rw [backwardCapLift_def] at hc
    split_ifs at hc with hh'
    · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp hc
      have hj' := Finset.mem_filter.mp hj
      have hj_eq : j = P[h - 2]'(by omega) := (congrArg Prod.fst hja).trans ha1
      exact hj'.2.1 (hj_eq ▸ hmem_drop)
    · omega

/-- Exact splitting `x(A(P) \cup \bigcup_{h=2}^p \Delta^-_h(P)) = x(A(P)) +
x(\bigcup_{h=2}^p \Delta^-_h(P))` in `\eqref{eq:backward_lifted_cut}`. -/
theorem arcSetFlow_union_backwardLiftSet [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) (x : FeasibleRoute I → ℝ) :
    arcSetFlow I x (pathArcSet P ∪ backwardLiftSet I P) =
      arcSetFlow I x (pathArcSet P) + arcSetFlow I x (backwardLiftSet I P) := by
  rw [arcSetFlow_def, arcSetFlow_def, arcSetFlow_def,
    Finset.sum_union (disjoint_pathArcSet_backwardLiftSet hP)]

/-- Rewriting of the backward-lifted cut left-hand side as a sum over steps
`h = 2, \ldots, p`. -/
theorem backward_lifted_cut_lhs_eq_sum [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) (x : FeasibleRoute I → ℝ) :
    arcSetFlow I x (pathArcSet P) + arcSetFlow I x (backwardLiftSet I P) =
      ∑ h ∈ (Finset.Icc 2 P.length).attach,
        (arcFlow I x
          (P[h.1 - 2]'(by have := Finset.mem_Icc.mp h.2; omega),
           P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega)) +
          arcSetFlow I x (backwardLiftStep I P h.1)) := by
  have h2 := hP.1
  have hpath :
      arcSetFlow I x (pathArcSet P) =
        ∑ h ∈ (Finset.Icc 2 P.length).attach,
          arcFlow I x
            (P[h.1 - 2]'(by have := Finset.mem_Icc.mp h.2; omega),
             P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega)) := by
    rw [pathArcSet_flow_eq_sum_range hP]
    refine Finset.sum_bij
      (fun k _ ↦ ⟨k.1 + 2,
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp k.2; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; dsimp at this; omega))
      (fun h _ ↦ by
        have hh := Finset.mem_Icc.mp h.2
        exact ⟨⟨h.1 - 2, Finset.mem_range.mpr (by omega)⟩, Finset.mem_univ _,
          Subtype.ext (by dsimp; omega)⟩)
      (fun k _ ↦ by congr 1)
  have hlift :
      arcSetFlow I x (backwardLiftSet I P) =
        ∑ h ∈ (Finset.Icc 2 P.length).attach, arcSetFlow I x (backwardLiftStep I P h.1) := by
    simp only [arcSetFlow_def]
    rw [backwardLiftSet_def, Finset.sum_biUnion (backwardLiftStep_pairwiseDisjoint hP),
      ← Finset.sum_attach (Finset.Icc 2 P.length)
        (fun h ↦ ∑ a ∈ backwardLiftStep I P h, arcFlow I x a)]
  rw [hpath, hlift, ← Finset.sum_add_distrib]

/-- For `2 \le h \le p - 1`, `v_h \in N`, so incoming degree conservation yields
`x_{v_{h-1}, v_h} + x(\Delta^-_h(P)) \le 1`. -/
theorem backward_step_sum_le_one_of_mem_Icc [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) {x : FeasibleRoute I → ℝ}
    (hx_nn : ∀ r, 0 ≤ x r)
    (hx_part : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {h : ℕ} (hh1 : 2 ≤ h) (hh2 : h ≤ P.length - 1) :
    arcFlow I x (P[h - 2]'(by omega), P[h - 1]'(by omega)) +
      arcSetFlow I x (backwardLiftStep I P h) ≤ 1 := by
  have hcust : P[h - 1]'(by omega) ∈ I.customers :=
    getElem_mem_customers_of_isRouteSubpath hP (by omega) (by omega)
  have hnot_mem : (P[h - 2]'(by omega), P[h - 1]'(by omega)) ∉ backwardLiftStep I P h := by
    intro hmem
    have hdisj := Finset.disjoint_left.mp (disjoint_pathArcSet_backwardLiftSet hP)
    have ha_path : (P[h - 2]'(by omega), P[h - 1]'(by omega)) ∈ pathArcSet P := by
      rw [mem_pathArcSet_iff, mem_pathArcs_iff_exists]
      exact ⟨h - 2, by omega, rfl, by congr 1; omega⟩
    have ha_lift : (P[h - 2]'(by omega), P[h - 1]'(by omega)) ∈ backwardLiftSet I P := by
      rw [backwardLiftSet_def, Finset.mem_biUnion]
      exact ⟨h, Finset.mem_Icc.mpr ⟨hh1, by omega⟩, hmem⟩
    exact hdisj ha_path ha_lift
  have hle := arcSetFlow_le_one_of_common_snd hx_nn hx_part hcust
    (A := insert (P[h - 2]'(by omega), P[h - 1]'(by omega)) (backwardLiftStep I P h))
    (fun a ha ↦ by
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · rfl
      · exact snd_eq_of_mem_backwardLiftStep (by omega) ha')
  rw [arcSetFlow_def, Finset.sum_insert hnot_mem, ← arcSetFlow_def] at hle
  exact hle

/-- Every arc `a \in \Delta^{Q,-}_p(P)` at the final vertex `h = p` has `x_a = 0` on
MILP-feasible solutions of admissible instances. -/
theorem arcFlow_eq_zero_of_mem_backwardCapLift_length [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {P : List V} (hP : IsRouteSubpath I P)
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x)
    {a : V × V} (ha : a ∈ backwardCapLift I P P.length) :
    arcFlow I x a = 0 := by
  have _ := hx.binary
  have h2 := hP.1
  rw [backwardCapLift_def] at ha
  split_ifs at ha with hh'
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter] at hj
    have hj_ne : j ≠ P[P.length - 1]'(by omega) := by
      intro heq
      have hlast_drop : P[P.length - 1]'(by omega) ∈ P.drop (P.length - 2) := by
        have h1 : 1 < (P.drop (P.length - 2)).length := by simp; omega
        have hget : (P.drop (P.length - 2))[1]'h1 = P[P.length - 1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        exact hget ▸ List.getElem_mem h1
      exact hj.2.1 (heq ▸ hlast_drop)
    have hdrop1 : ((P.drop (P.length - 1)).map I.demand).sum =
        I.demand (P[P.length - 1]'(by omega)) := by
      have hlen1 : (P.drop (P.length - 1)).length = 1 := by simp; omega
      obtain ⟨v_last, hv_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hget0 : (P.drop (P.length - 1))[0]'(by omega) = P[P.length - 1]'(by omega) := by simp
      have hv_val : v_last = P[P.length - 1]'(by omega) := by rw [← hget0]; simp [hv_eq]
      rw [hv_eq, hv_val]; simp
    have hcap : I.demand j + I.demand (P[P.length - 1]'(by omega)) > I.capacity := by
      rw [← hdrop1]; exact hj.2.2
    exact arcFlow_eq_zero_of_demand_add_gt_capacity hI x hj_ne hcap
  · omega

/-- Combined step-`p` vanishing `x(\Delta^-_p(P)) = 0` for backward lifting. -/
theorem arcSetFlow_backwardLiftStep_length_eq_zero [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {P : List V} (hP : IsRouteSubpath I P)
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x) :
    arcSetFlow I x (backwardLiftStep I P P.length) = 0 :=
  arcSetFlow_union_three_eq_zero (fun r ↦ (hx.binary r).nonneg)
    (backwardElemLift_length_eq_empty I P) (backwardTSPLift_length_eq_empty I P)
    fun _ ha ↦ arcFlow_eq_zero_of_mem_backwardCapLift_length hI hP hx ha

/-- **Backward lifting validity** (MILP form): for every admissible CVRP instance and every
TSP-violating route subpath `P`, the backward-lifted TSP-optimality cut
`\eqref{eq:backward_lifted_cut}` is satisfied by every F-CVRP-TSP MILP-feasible solution
`(η, γ, x)`. -/
theorem backward_lifted_cut_valid_of_isTSPMILPFeasible [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {M η γ : ℝ} {x : FeasibleRoute I → ℝ}
    (hx : IsTSPMILPFeasible I M η γ x) {P : List V} (hP : IsTSPViolatingPath I P) :
    IsBackwardLiftedCutSatisfied I P x := by
  classical
  by_contra hviol
  rw [isBackwardLiftedCutSatisfied_iff, not_le] at hviol
  have hsub := hP.1
  have h3 := three_le_length_of_isTSPViolatingPath hP
  have hmilp := hx.isMILPFeasible
  have hnn : ∀ r, 0 ≤ x r := fun r ↦ (hmilp.binary r).nonneg
  have hS := hx.isFVRPTSPSolution_selectedRoutes
  have hx_eq : x = solIndicator (selectedRoutes x) :=
    (solIndicator_selectedRoutes hmilp.binary).symm
  have hpart : ∀ i ∈ I.customers, ∃! r ∈ selectedRoutes x, i ∈ r.1.customers :=
    fun i hi ↦ hS.isFeasibleSolution.existsUnique_route hi
  rw [arcSetFlow_union_backwardLiftSet hsub, backward_lifted_cut_lhs_eq_sum hsub,
    hsub.pathArcSet_card] at hviol
  let f : ℕ → ℝ := fun h ↦
    if hh : 2 ≤ h ∧ h ≤ P.length then
      arcFlow I x (P[h - 2]'(by omega), P[h - 1]'(by omega)) +
        arcSetFlow I x (backwardLiftStep I P h)
    else 0
  have hf_val : ∀ (h : ℕ) (hh1 : 2 ≤ h) (hh2 : h ≤ P.length),
      f h = arcFlow I x (P[h - 2]'(by omega), P[h - 1]'(by omega)) +
        arcSetFlow I x (backwardLiftStep I P h) := by
    intro h hh1 hh2; dsimp only [f]; split_ifs with hcond
    · rfl
    · exact absurd ⟨hh1, hh2⟩ hcond
  have hsum_eq :
      ∑ h ∈ (Finset.Icc 2 P.length).attach,
        (arcFlow I x
          (P[h.1 - 2]'(by have := Finset.mem_Icc.mp h.2; omega),
           P[h.1 - 1]'(by have := Finset.mem_Icc.mp h.2; omega)) +
          arcSetFlow I x (backwardLiftStep I P h.1)) =
      ∑ h ∈ Finset.Icc 2 P.length, f h := by
    rw [← Finset.sum_attach (Finset.Icc 2 P.length) f]
    exact Finset.sum_congr rfl fun h _ ↦ by
      have hh := Finset.mem_Icc.mp h.2; exact (hf_val h.1 hh.1 hh.2).symm
  rw [hsum_eq] at hviol
  have hnep : (P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)).1 ≠ I.depot ∨
      (P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)).2 ≠ I.depot :=
    Or.inl (hsub.2.2.1 _ (getElem_mem_pathInterior_of_bounds (by omega) (by omega)))
  have hfp : f P.length ≤ 1 := by
    rw [hf_val P.length (by omega) (le_refl _),
      arcSetFlow_backwardLiftStep_length_eq_zero hI hsub hmilp, add_zero]
    exact arcFlow_le_one_of_fst_mem_customers hnn (fun _ hi ↦ hmilp.partition hi)
      (getElem_mem_customers_of_isRouteSubpath hsub (by omega) (by omega))
  have hfT : ∀ h ∈ Finset.Icc 2 P.length, f h ≤ 1 := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    by_cases hp : h = P.length
    · exact hp ▸ hfp
    · rw [hf_val h hh'.1 hh'.2]
      exact backward_step_sum_le_one_of_mem_Icc hsub hnn (fun _ hi ↦ hmilp.partition hi)
        hh'.1 (by omega)
  have hcard1 : ((Finset.Icc 2 P.length).card : ℝ) - 1 = ((P.length - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.card_Icc]; congr 2
  have hpos_all : ∀ h ∈ Finset.Icc 2 P.length, 0 < f h :=
    fun _ hh ↦ pos_of_sum_gt_card_sub_one hfT (hcard1 ▸ hviol) hh
  have hp_flow : arcFlow I x (P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) = 1 := by
    have hposp := hpos_all P.length (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    rw [hf_val P.length (by omega) (le_refl _),
      arcSetFlow_backwardLiftStep_length_eq_zero hI hsub hmilp, add_zero] at hposp
    have hbinp :
        IsBinary (arcFlow I x (P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))) := by
      rw [hx_eq]; exact isBinary_arcFlow_solIndicator hpart hnep
    exact hbinp.resolve_left (ne_of_gt hposp)
  have hind : ∀ (d : ℕ) (hd : d ≤ P.length - 2),
      ∃ (r₀ : FeasibleRoute I) (pre suf : List V),
        r₀ ∈ selectedRoutes x ∧ pre ++ P.drop (P.length - 2 - d) ++ suf = r₀.1.vertices I := by
    intro d
    induction d with
    | zero =>
      intro _
      have hp_sol : arcFlow I (solIndicator (selectedRoutes x))
          (P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) = 1 := hx_eq ▸ hp_flow
      obtain ⟨r₀, hr₀S, hap⟩ := (arcFlow_solIndicator_eq_one_iff hpart hnep).mp hp_sol
      rw [r₀.1.arcs_def I, mem_pathArcs_iff_exists] at hap
      obtain ⟨idx, hidx, hL0, hL1⟩ := hap
      have hdrop2 : P.drop (P.length - 2) =
          [P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)] := by
        refine List.ext_getElem (by simp; omega) fun q hq1 hq2 ↦ ?_
        rcases q with _ | _ | q'
        · simp
        · rw [List.getElem_drop]; simp; congr 1; omega
        · simp at hq1; omega
      refine ⟨r₀, (r₀.1.vertices I).take idx, (r₀.1.vertices I).drop (idx + 2), hr₀S, ?_⟩
      have hsub0 : P.length - 2 - 0 = P.length - 2 := by omega
      rw [hsub0, hdrop2]
      have hdrop : (r₀.1.vertices I).drop idx =
          [P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)] ++
            (r₀.1.vertices I).drop (idx + 2) := by
        refine List.ext_getElem (by simp; omega) fun q hq1 hq2 ↦ ?_
        rw [List.getElem_drop]
        rcases q with _ | _ | q'
        · simpa using hL0
        · simpa using hL1
        · rw [List.getElem_append_right (by simp), List.getElem_drop]
          congr 1; simp only [List.length_cons, List.length_nil]; omega
      rw [List.append_assoc, ← hdrop, List.take_append_drop]
    | succ d' ih =>
      intro hd
      obtain ⟨r₀, pre, suf, hr₀S, hvert⟩ := ih (by omega)
      let h := P.length - 1 - d'
      have hh_bounds : 2 ≤ h ∧ h ≤ P.length - 1 := by dsimp only [h]; omega
      have hidx_eq : P.length - 2 - d' = h - 1 := by dsimp only [h]; omega
      rw [hidx_eq] at hvert
      have hvh_cust : P[h - 1]'(by omega) ∈ I.customers :=
        getElem_mem_customers_of_isRouteSubpath hsub (by omega) (by omega)
      have hvh_dep : P[h - 1]'(by omega) ≠ I.depot :=
        (CVRPInstance.mem_customers_iff).mp hvh_cust
      have hpre_ne : pre ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hvert
        have hhead := congrArg List.head? hvert
        rw [r₀.1.vertices_head? I] at hhead
        have hdr_ne : P.drop (h - 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        rw [List.head?_append_of_ne_nil _ hdr_ne, List.head?_eq_some_head hdr_ne] at hhead
        have hdr_head : (P.drop (h - 1)).head hdr_ne = P[h - 1]'(by omega) := by
          rw [List.head_eq_getElem_zero, List.getElem_drop]; simp
        exact hvh_dep (hdr_head.symm.trans (Option.some.inj hhead))
      let pre' : List V := pre.dropLast
      let u : V := pre.getLast hpre_ne
      have hpre_eq : pre = pre' ++ [u] := (List.dropLast_append_getLast hpre_ne).symm
      rw [hpre_eq] at hvert
      have harc_u : (u, P[h - 1]'(by omega)) ∈ r₀.1.arcs I := by
        rw [r₀.1.arcs_def I, ← hvert, drop_sub_one_eq_cons (by omega) (by omega)]
        have hfull :
            (pre' ++ [u]) ++ (P[h - 1]'(by omega) :: P.drop h) ++ suf =
              pre' ++ (u :: P[h - 1]'(by omega) :: (P.drop h ++ suf)) := by simp [List.append_assoc]
        rw [hfull, mem_pathArcs_iff_exists]
        refine ⟨pre'.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_right (le_refl _)]; simp
        · rw [List.getElem_append_right (by omega)]; simp
      have hu_flow : arcFlow I x (u, P[h - 1]'(by omega)) = 1 := by
        rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart (Or.inr hvh_dep)]
        exact ⟨r₀, hr₀S, harc_u⟩
      have hfh_cur := hpos_all h (Finset.mem_Icc.mpr ⟨hh_bounds.1, by omega⟩)
      rw [hf_val h hh_bounds.1 (by omega)] at hfh_cur
      obtain ⟨_, _, hu_uniq⟩ :=
        existsUnique_arcFlow_in_eq_one hmilp.binary (fun _ hi ↦ hmilp.partition hi) hvh_cust
      have hstep_flow : arcFlow I x (P[h - 2]'(by omega), P[h - 1]'(by omega)) = 1 := by
        by_contra hne1
        obtain ⟨a, ha_step, ha_one⟩ := exists_arcFlow_eq_one_of_step_pos hfh_cur hne1
          (by rw [hx_eq]; exact isBinary_arcFlow_solIndicator hpart (Or.inr hvh_dep))
          (fun a ha ↦ by
            have ha_snd := snd_eq_of_mem_backwardLiftStep (by omega) ha
            rw [hx_eq]; exact isBinary_arcFlow_solIndicator hpart (Or.inr (ha_snd ▸ hvh_dep)))
        have ha_snd : a.2 = P[h - 1]'(by omega) := snd_eq_of_mem_backwardLiftStep (by omega) ha_step
        have ha_pair : (a.1, P[h - 1]'(by omega)) = a := Prod.ext rfl ha_snd.symm
        have ha1_eq_u : a.1 = u :=
          (hu_uniq a.1 (ha_pair ▸ ha_one)).trans (hu_uniq u hu_flow).symm
        have ha_eq_u : a = (u, P[h - 1]'(by omega)) := Prod.ext ha1_eq_u ha_snd
        rw [ha_eq_u] at ha_step
        have hinf : pre' ++ (u :: P.drop (h - 1)) ++ suf = r₀.1.vertices I := by
          simpa [List.append_assoc] using hvert
        rw [backwardLiftStep_def, Finset.mem_union, Finset.mem_union] at ha_step
        rcases ha_step with (he | ht) | hc
        · rw [backwardElemLift_def] at he
          split_ifs at he with hh'
          · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp he
            have hj' := Finset.mem_filter.mp hj
            have hj_bounds := Finset.mem_Icc.mp j.2
            have hu_eq_j : P[j.1 - 1]'(by omega) = u := congrArg Prod.fst hja
            have hmem_dr : u ∈ P.drop (h - 1) := by
              have hj_dr : j.1 - h < (P.drop (h - 1)).length := by simp; omega
              have hget : (P.drop (h - 1))[j.1 - h]'hj_dr = P[j.1 - 1]'(by omega) := by
                rw [List.getElem_drop]; congr 1; omega
              exact hu_eq_j ▸ hget ▸ List.getElem_mem hj_dr
            obtain ⟨L₁, L₂, hdr_u⟩ := List.append_of_mem hmem_dr
            have hdup_eq : (pre' ++ [u] ++ L₁) ++ (u :: (L₂ ++ suf)) = r₀.1.vertices I := by
              rw [hdr_u] at hvert; simpa [List.append_assoc] using hvert
            exact dup_customer_impossible_in_vertices r₀.2 hdup_eq (by simp) (hu_eq_j ▸ hj'.2)
          · omega
        · rw [backwardTSPLift_def] at ht
          split_ifs at ht with hh'
          · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ht
            have hj' := (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ j).mp hj
            have hj_eq : j = u := congrArg Prod.fst hja
            exact not_isTSPOptimalRoute_of_infix_isTSPViolatingPath r₀.2
              (hj_eq ▸ hinf) hj'.2.2 (hS.tspOptimal hr₀S)
          · omega
        · rw [backwardCapLift_def] at hc
          split_ifs at hc with hh'
          · obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp hc
            have hj' := Finset.mem_filter.mp hj
            have hu_eq_j : j = u := congrArg Prod.fst hja
            have hdr_nd : (P.drop (h - 1)).Nodup := by
              have hsuf_tl : P.drop (h - 1) <:+ P.tail := by
                refine ⟨P.tail.take (h - 2), ?_⟩
                refine List.ext_getElem
                  (by simp [List.length_append, List.length_tail]; omega) fun q hq1 hq2 ↦ ?_
                by_cases hqh : q < (P.tail.take (h - 2)).length
                · rw [List.getElem_append_left hqh, List.getElem_take]
                · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_tail]
                  congr 1; simp only [List.length_take, List.length_tail] at hqh ⊢; omega
              exact hsuf_tl.nodup hsub.tail_nodup
            have hu_not_dr : u ∉ P.drop (h - 1) := by
              intro hmem
              have hsub_dr : P.drop (h - 1) ⊆ P.drop (h - 2) := by
                intro z hz
                obtain ⟨q, hq, hzq⟩ := List.getElem_of_mem hz
                have hq' : q + 1 < (P.drop (h - 2)).length := by simp at hq ⊢; omega
                have hget : (P.drop (h - 2))[q + 1]'hq' = (P.drop (h - 1))[q]'hq := by
                  rw [List.getElem_drop, List.getElem_drop]; congr 1; omega
                exact hzq ▸ hget ▸ List.getElem_mem hq'
              exact hj'.2.1 (hu_eq_j ▸ hsub_dr hmem)
            exact not_infix_of_nodup_demand_gt_capacity hI r₀.2
              (List.nodup_cons.mpr ⟨hu_not_dr, hdr_nd⟩)
              (by simpa [hu_eq_j] using hj'.2.2) ⟨pre', suf, hinf⟩
          · omega
      have hu_eq_Ph2 : u = P[h - 2]'(by omega) :=
        (hu_uniq u hu_flow).trans (hu_uniq (P[h - 2]'(by omega)) hstep_flow).symm
      have hdr2 : P.drop (P.length - 2 - (d' + 1)) = P[h - 2]'(by omega) :: P.drop (h - 1) := by
        have hstep_sub : P.length - 2 - (d' + 1) = h - 2 := by dsimp only [h]; omega
        have hh_sub : h - 1 - 1 = h - 2 := by omega
        simpa [hstep_sub, hh_sub] using
          drop_sub_one_eq_cons (P := P) (m := h - 1) (by omega) (by omega)
      refine ⟨r₀, pre', suf, hr₀S, ?_⟩
      rw [hdr2, ← hu_eq_Ph2]
      simpa [List.append_assoc] using hvert
  obtain ⟨r₀, pre, suf, hr₀S, hvert⟩ := hind (P.length - 2) (le_refl _)
  have hdrop0 : P.drop (P.length - 2 - (P.length - 2)) = P := by
    have : P.length - 2 - (P.length - 2) = 0 := by omega
    rw [this, List.drop_zero]
  rw [hdrop0] at hvert
  exact not_isTSPOptimalRoute_of_infix_isTSPViolatingPath r₀.2 hvert hP (hS.tspOptimal hr₀S)

/-- **Backward lifting validity** (solution-set form): for every admissible CVRP instance, every
feasible F-CVRP-TSP solution `S`, and every TSP-violating route subpath `P`, `solIndicator S`
satisfies the backward-lifted TSP-optimality cut `\eqref{eq:backward_lifted_cut}`. -/
theorem backward_lifted_cut_valid_of_isFVRPTSPSolution [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (hI : I.IsAdmissible) {S : Finset (FeasibleRoute I)}
    (hS : IsFVRPTSPSolution I S) {P : List V} (hP : IsTSPViolatingPath I P) :
    IsBackwardLiftedCutSatisfied I P (solIndicator S) := by
  obtain ⟨_, _, _, htsp⟩ := exists_isTSPMILPFeasible_of_isFVRPTSPSolution hI hS
  exact backward_lifted_cut_valid_of_isTSPMILPFeasible hI htsp hP

/-- Strengthening dominance: on any nonnegative route assignment `x`, satisfaction of the
backward-lifted TSP-optimality cut `\eqref{eq:backward_lifted_cut}` implies satisfaction of the
base TSP-optimality cut `\eqref{eq:tsp_cut}`. -/
theorem backward_lifted_cut_implies_tsp_cut [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} (hP : IsRouteSubpath I P) {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hlift : IsBackwardLiftedCutSatisfied I P x) :
    IsTSPCutSatisfied I P x := by
  rw [isBackwardLiftedCutSatisfied_iff, arcSetFlow_union_backwardLiftSet hP] at hlift
  rw [isTSPCutSatisfied_iff]
  linarith [arcSetFlow_nonneg hx_nn (backwardLiftSet I P)]

end BackwardLifting

end Papers.arxiv_2604_23748
