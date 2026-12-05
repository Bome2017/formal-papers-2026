module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.APXHardnessDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# APX-Hardness of Hitting Horizontal Segments and Vertical Lines (Section 6)

Completes the formalization of Theorem `thm:apxhard` (`main.tex:938-1190`) of Raman, Sarkar, and
Yadav, *"Hitting Axis-Parallel Segments with Weighted Points"* (arXiv:2605.14499).

Building on `APXHardnessDefs`, we prove the exact optimum identity `OPT_HS = B + m - OPT_2SAT`,
majority-color hitting-set normalization (`m - satCount ≤ |H| - B`), polynomial-time computability
of `max2SAT3ToHS` and `recoverAssignmentRaw`, construct the `LReduction` with
`optimumFactor = 14` and `errorFactor = 1`, and conclude that a PTAS for hitting horizontal
segments and vertical lines implies a PTAS for `Max-2SAT(3)`.

## Main definitions

* `Papers.arxiv_2605_14499.horSegVertLine_lReduction`: explicit polynomial-time L-reduction
  from `max2SAT3Problem` to `horSegVertLineHSProblem`.

## Main results

* `Papers.arxiv_2605_14499.horSegVertLine_optimum_eq`: `OPT_HS = B + (m - OPT_2SAT)`.
* `Papers.arxiv_2605_14499.horSegVertLine_ptas_implies_max2SAT3_ptas`: Theorem `thm:apxhard`.
-/

public section

namespace Papers.arxiv_2605_14499

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Exact optimum relation and error bound -/

/-- Baseline budget `B = ∑_{i=0}^{n-1} (d_i + 2)` of the variable gadgets. -/
@[expose] def budgetB (a : Max2SAT3Input) : ℕ :=
  ∑ i ∈ Finset.range a.1.1, (varOccCount a.1.2 i + 2)

private theorem budgetB_le_six_mul (a : Max2SAT3Input) :
    budgetB a ≤ 6 * a.1.2.length := by
  have hsum : budgetB a = 2 * a.1.2.length + 2 * a.1.1 := by
    unfold budgetB
    rw [Finset.sum_add_distrib, sum_varOccCount_eq_two_mul a.2.1, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  have hn := validMax2SAT3_n_le_two_mul a.2
  omega

/-- Canonical green (`val = true`) or red (`val = false`) hitting set for variable gadget `G_i`. -/
private def canonicalGadgetSet (n m : ℕ) (clauses : List Clause2) (i : ℕ) (val : Bool) :
    List DiscretePt :=
  (varGadgetPts n m clauses i).zipIdx.filterMap fun p =>
    if (p.2 % 2 = 0) = val then some p.1 else none

private theorem canonicalGadgetSet_subset (n m : ℕ) (clauses : List Clause2) (i : ℕ) (val : Bool) :
    ∀ p ∈ canonicalGadgetSet n m clauses i val, p ∈ varGadgetPts n m clauses i := by
  intro p hp
  simp only [canonicalGadgetSet, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hp
  rcases hp with ⟨⟨q, k⟩, hget, hsome⟩
  split_ifs at hsome with hcond
  · simp only [Option.some.injEq] at hsome
    subst hsome
    exact List.mem_of_getElem? hget

private theorem canonicalGadgetSet_length {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) (i : ℕ) (val : Bool) :
    (canonicalGadgetSet n clauses.length clauses i val).length = varOccCount clauses i + 2 := by
  have hlen_even : ∀ (l : List DiscretePt) (b : ℕ) (k : ℕ), l.length = 2 * b →
      ((l.zipIdx k).filterMap fun p =>
        if (p.2 % 2 = 0) = val then some p.1 else none).length = b := by
    intro l b
    induction b generalizing l with
    | zero =>
      intro k hl
      have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this; simp
    | succ b ih =>
      intro k hl
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp at hl
      · simp at hl; omega
      · have hrest : rest.length = 2 * b := by simp at hl; omega
        simp only [List.zipIdx_cons, List.filterMap_cons]
        by_cases h : (k % 2 = 0) = (val = true)
        · have h' : ¬(((k + 1) % 2 = 0) = (val = true)) := by
            cases val <;> simp at h ⊢ <;> omega
          simp only [h, ↓reduceIte, h', List.length_cons]
          rw [ih rest (k + 2) hrest]
        · have h' : ((k + 1) % 2 = 0) = (val = true) := by
            cases val <;> simp at h ⊢ <;> omega
          simp only [h, ↓reduceIte, h', List.length_cons]
          rw [ih rest (k + 2) hrest]
  exact hlen_even _ (varOccCount clauses i + 2) 0 (varGadgetPts_length hcl i)

private theorem mem_canonicalGadgetSet_of_getElem {n m : ℕ} {clauses : List Clause2}
    {i k : ℕ} {val : Bool}
    (hk : k < (varGadgetPts n m clauses i).length) (hpar : (k % 2 = 0) = val) :
    (varGadgetPts n m clauses i)[k] ∈ canonicalGadgetSet n m clauses i val := by
  simp only [canonicalGadgetSet, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  refine ⟨((varGadgetPts n m clauses i)[k], k), by rw [List.getElem?_eq_getElem hk], ?_⟩
  simp [hpar]

private theorem unsatIdx_card_eq (clauses : List Clause2) (α : List Bool) :
    (Finset.univ.filter fun j : Fin clauses.length =>
      evalClause2 α clauses[j.val] = false).card =
    clauses.length - satCount clauses α := by
  set unsat := Finset.univ.filter fun j : Fin clauses.length =>
    evalClause2 α clauses[j.val] = false
  set sat := Finset.univ.filter fun j : Fin clauses.length =>
    evalClause2 α clauses[j.val] = true
  have hsat_card : sat.card = satCount clauses α := by
    rw [satCount_eq_countP, List.countP_eq_length_filter]
    have hfin : sat.card =
        (List.finRange clauses.length).countP (fun j => evalClause2 α clauses[j.val]) := by
      rw [List.countP_eq_length_filter]
      have hnd : ((List.finRange clauses.length).filter fun j =>
          evalClause2 α clauses[j.val]).Nodup := (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext j; simp [sat]
    rw [hfin, ← List.countP_eq_length_filter]
    have hmap : clauses = (List.finRange clauses.length).map fun j => clauses[j.val] := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    conv_rhs => rw [hmap]
    rw [List.countP_map]; rfl
  have hcompl : sat.card + unsat.card = clauses.length := by
    have hdisj : Disjoint sat unsat := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; rw [h1] at h2; cases h2
    have hunion : sat ∪ unsat = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        sat, unsat]
      cases evalClause2 α clauses[j.val] <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Forward bound: every valid assignment `α` produces a hitting set of size at most
`budgetB a + (m - satCount clauses α)`. -/
private theorem optimum_hs_le_budget_add_unsat (a : Max2SAT3Input) (α : List Bool) :
    horSegVertLineHSProblem.optimum (max2SAT3ToHS a) ≤
      budgetB a + (a.1.2.length - satCount a.1.2 α) := by
  classical
  set n := a.1.1
  set clauses := a.1.2
  let Sv : Finset DiscretePt :=
    (Finset.range n).biUnion fun i =>
      (canonicalGadgetSet n clauses.length clauses i (α.getD i false)).toFinset
  let unsatIdx : Finset (Fin clauses.length) :=
    Finset.univ.filter fun j => evalClause2 α clauses[j.val] = false
  let litPtOf (j : Fin clauses.length) : DiscretePt :=
    (n + 4 * j.val + 4, 2 * clauses[j.val].1.1 + 1)
  let Sc : Finset DiscretePt := unsatIdx.image litPtOf
  let S : Finset DiscretePt := Sv ∪ Sc
  let sol : List DiscretePt := (max2SAT3ToHS a).1.1.filter fun p => decide (p ∈ S)
  have hpts_eq : (max2SAT3ToHS a).1.1 =
      (List.range n).flatMap (varGadgetPts n clauses.length clauses) := max2SAT3ToHS_points a
  have hhor_eq : (max2SAT3ToHS a).1.2.1 =
      (List.range n).flatMap (varGadgetHorSegs n clauses.length clauses) := max2SAT3ToHS_horSegs a
  have hvert_eq : (max2SAT3ToHS a).1.2.2 =
      ((List.range n).flatMap fun i => [n - i, n + 4 * clauses.length + 6 + i]) ++
      ((List.range clauses.length).map fun j => n + 4 * j + 4) := max2SAT3ToHS_vertLines a
  have hS_sub_P : ∀ p ∈ S, p ∈ (max2SAT3ToHS a).1.1 := by
    intro p hp
    rw [hpts_eq, List.mem_flatMap]
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨i, hi, hpi⟩
      exact ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi),
        canonicalGadgetSet_subset n clauses.length clauses i _ p (List.mem_toFinset.mp hpi)⟩
    · rw [Finset.mem_image] at hp
      rcases hp with ⟨j, _, rfl⟩
      have hc := a.2.1 clauses[j.val] (List.getElem_mem j.isLt)
      have hocc : (j.val, clauses[j.val].1.2) ∈ varOccs clauses clauses[j.val].1.1 :=
        (mem_varOccs_iff fun c' hc' => (a.2.1 c' hc').2.2).mpr ⟨j.isLt, Or.inl rfl⟩
      obtain ⟨_, _, _, hidx, hxget⟩ := varTopXs_getElem_mem_clause a.2.1 hocc
      refine ⟨clauses[j.val].1.1, List.mem_range.mpr hc.1, ?_⟩
      rw [mem_varGadgetPts_iff]
      left
      exact ⟨n + 4 * j.val + 4, hxget ▸ List.getElem_mem hidx, rfl⟩
  have hsol_mem : ∀ p, p ∈ sol ↔ p ∈ S := by
    intro p
    simp only [sol, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS_sub_P p h, h⟩⟩
  have hsol_nd : sol.Nodup := (max2SAT3ToHS a).2.1.filter _
  have hsol_len : sol.length = S.card := by
    have hto : sol.toFinset = S := by ext p; rw [List.mem_toFinset, hsol_mem]
    rw [← hto, List.toFinset_card_of_nodup hsol_nd]
  have hmem_can_sol : ∀ (i : ℕ) (hilt : i < n) (p : DiscretePt),
      p ∈ canonicalGadgetSet n clauses.length clauses i (α.getD i false) → p ∈ sol := by
    intro i hilt p hp
    exact (hsol_mem p).mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hilt, List.mem_toFinset.mpr hp⟩))
  have hfeas : horSegVertLineHSProblem.Feasible (max2SAT3ToHS a) sol := by
    refine ⟨hsol_nd, fun p hp => (List.mem_filter.mp hp).1, ?_, ?_⟩
    · intro h hh
      rw [hhor_eq, List.mem_flatMap] at hh
      rcases hh with ⟨i, hi, hhi⟩
      have hilt : i < n := List.mem_range.mp hi
      have hxs_len : (varTopXs n clauses.length clauses i).length =
          2 * varOccCount clauses i + 2 := varTopXs_length a.2.1 i
      have hpts_len : (varGadgetPts n clauses.length clauses i).length =
          (varTopXs n clauses.length clauses i).length + 2 :=
        varGadgetPts_length_eq_top_add_two n clauses.length clauses i
      rw [mem_varGadgetHorSegs_iff] at hhi
      rcases hhi with ⟨⟨x1, x2⟩, hzip, rfl⟩ | rfl
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzip
        simp only [List.length_zip, List.length_tail] at hk
        simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
        have hpw := varTopXs_pairwise_lt (clauses := clauses) hilt
        have hxlt : x1 < x2 := by
          rw [← hget.1, ← hget.2]
          exact (List.pairwise_iff_getElem.mp hpw) k (k + 1) (by omega) (by omega) (by omega)
        have hpick : ∃ q ∈ ({k, k + 1} : Finset ℕ),
            q < (varTopXs n clauses.length clauses i).length ∧
            (q % 2 = 0) = (α.getD i false) := by
          by_cases hpar : (k % 2 = 0) = (α.getD i false)
          · exact ⟨k, by simp, by omega, hpar⟩
          · refine ⟨k + 1, by simp, by omega, ?_⟩
            have h1 : (k % 2 = 0) ≠ (α.getD i false = true) := hpar
            cases hα : α.getD i false
            · rw [hα] at h1
              simp only [Bool.false_eq_true, ne_eq, eq_iff_iff, iff_false, not_not] at h1
              simp only [Bool.false_eq_true, eq_iff_iff, iff_false]; omega
            · rw [hα] at h1
              simp only [ne_eq, eq_iff_iff, iff_true] at h1
              simp only [eq_iff_iff, iff_true]; omega
        rcases hpick with ⟨q, hqmem, hqlt, hqpar⟩
        have hqpts := varGadgetPts_getElem_top n clauses.length clauses i q hqlt
        have hmem_can : ((varTopXs n clauses.length clauses i)[q], 2 * i + 1) ∈
            canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
          rw [← hqpts]
          exact mem_canonicalGadgetSet_of_getElem (by omega) hqpar
        refine ⟨((varTopXs n clauses.length clauses i)[q], 2 * i + 1),
          hmem_can_sol i hilt _ hmem_can, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
        rw [discretePtHitsHorSeg_eq_true]
        rcases hqmem with rfl | rfl
        · rw [hget.1]; exact ⟨rfl, le_rfl, le_of_lt hxlt⟩
        · rw [hget.2]; exact ⟨rfl, le_of_lt hxlt, le_rfl⟩
      · cases hval : α.getD i false
        · have hmem_can : (n - i, 2 * i) ∈
              canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
            rw [hval, ← varGadgetPts_getElem_botLeft n clauses.length clauses i]
            exact mem_canonicalGadgetSet_of_getElem (by omega) (by rw [hxs_len]; simp; omega)
          refine ⟨(n - i, 2 * i), hmem_can_sol i hilt _ hmem_can, ?_⟩
          rw [discretePtHitsHorSeg_eq_true]
          dsimp only
          exact ⟨rfl, le_rfl, by omega⟩
        · have hmem_can : (n + 4 * clauses.length + 6 + i, 2 * i) ∈
              canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
            rw [hval, ← varGadgetPts_getElem_botRight n clauses.length clauses i]
            exact mem_canonicalGadgetSet_of_getElem (by omega) (by rw [hxs_len]; simp)
          refine ⟨(n + 4 * clauses.length + 6 + i, 2 * i), hmem_can_sol i hilt _ hmem_can, ?_⟩
          rw [discretePtHitsHorSeg_eq_true]
          dsimp only
          exact ⟨rfl, by omega, le_rfl⟩
    · intro v hv
      rw [hvert_eq, List.mem_append] at hv
      rcases hv with hv | hv
      · rw [List.mem_flatMap] at hv
        rcases hv with ⟨i, hi, hvi⟩
        have hilt : i < n := List.mem_range.mp hi
        have hxs_len : (varTopXs n clauses.length clauses i).length =
            2 * varOccCount clauses i + 2 := varTopXs_length a.2.1 i
        have hpts_len : (varGadgetPts n clauses.length clauses i).length =
            (varTopXs n clauses.length clauses i).length + 2 :=
          varGadgetPts_length_eq_top_add_two n clauses.length clauses i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
        rcases hvi with rfl | rfl
        · cases hval : α.getD i false
          · have hmem_can : (n - i, 2 * i) ∈
                canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
              rw [hval, ← varGadgetPts_getElem_botLeft n clauses.length clauses i]
              exact mem_canonicalGadgetSet_of_getElem (by omega) (by rw [hxs_len]; simp; omega)
            exact ⟨(n - i, 2 * i), hmem_can_sol i hilt _ hmem_can,
              (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
          · have hmem_can : (n - i, 2 * i + 1) ∈
                canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
              have hget : (varGadgetPts n clauses.length clauses i)[0]'(by omega) =
                  (n - i, 2 * i + 1) := by
                rw [varGadgetPts_getElem_top n clauses.length clauses i 0 (by omega),
                  varTopXs_getElem_zero]
              rw [hval, ← hget]
              exact mem_canonicalGadgetSet_of_getElem (by omega) (by simp)
            exact ⟨(n - i, 2 * i + 1), hmem_can_sol i hilt _ hmem_can,
              (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
        · cases hval : α.getD i false
          · have hmem_can : (n + 4 * clauses.length + 6 + i, 2 * i + 1) ∈
                canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
              have hget : (varGadgetPts n clauses.length clauses i)[
                  (varTopXs n clauses.length clauses i).length - 1]'(by omega) =
                  (n + 4 * clauses.length + 6 + i, 2 * i + 1) := by
                rw [varGadgetPts_getElem_top n clauses.length clauses i _ (by omega),
                  varTopXs_getElem_last]
              rw [hval, ← hget]
              exact mem_canonicalGadgetSet_of_getElem (by omega) (by rw [hxs_len]; simp)
            exact ⟨(n + 4 * clauses.length + 6 + i, 2 * i + 1), hmem_can_sol i hilt _ hmem_can,
              (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
          · have hmem_can : (n + 4 * clauses.length + 6 + i, 2 * i) ∈
                canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
              rw [hval, ← varGadgetPts_getElem_botRight n clauses.length clauses i]
              exact mem_canonicalGadgetSet_of_getElem (by omega) (by rw [hxs_len]; simp)
            exact ⟨(n + 4 * clauses.length + 6 + i, 2 * i), hmem_can_sol i hilt _ hmem_can,
              (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
      · rw [List.mem_map] at hv
        rcases hv with ⟨j, hj, rfl⟩
        have hjlt : j < clauses.length := List.mem_range.mp hj
        by_cases hsat : evalClause2 α clauses[j] = true
        · have hlit : ∃ l : Lit, (clauses[j].1 = l ∨ clauses[j].2 = l) ∧
              evalLit α l = true := by
            rw [evalClause2_eq_true] at hsat
            rcases hsat with h1 | h2
            · exact ⟨clauses[j].1, Or.inl rfl, h1⟩
            · exact ⟨clauses[j].2, Or.inr rfl, h2⟩
          rcases hlit with ⟨⟨i, s⟩, hlmem, hleval⟩
          have hilt : i < n := by
            have hc := a.2.1 clauses[j] (List.getElem_mem hjlt)
            rcases hlmem with h | h <;> rw [h] at hc <;> first | exact hc.1 | exact hc.2.1
          have hval_eq : α.getD i false = s := (evalLit_eq_true α (i, s)).mp hleval
          have hocc : (j, s) ∈ varOccs clauses i :=
            (mem_varOccs_iff fun c' hc' => (a.2.1 c' hc').2.2).mpr ⟨hjlt, hlmem⟩
          obtain ⟨r, _, _, hidx, hxget⟩ := varTopXs_getElem_mem_clause a.2.1 hocc
          set q := if s then 2 * r + 2 else 2 * r + 1
          have hqlt_pts : q < (varGadgetPts n clauses.length clauses i).length := by
            rw [varGadgetPts_length_eq_top_add_two]
            have : q < (varTopXs n clauses.length clauses i).length := hidx
            omega
          have hqpts : (varGadgetPts n clauses.length clauses i)[q]'hqlt_pts =
              (n + 4 * j + 4, 2 * i + 1) := by
            rw [varGadgetPts_getElem_top n clauses.length clauses i q hidx, hxget]
          have hqpar : (q % 2 = 0) = α.getD i false := by
            rw [hval_eq]; dsimp only [q]; cases s <;> simp
          have hmem_can : (n + 4 * j + 4, 2 * i + 1) ∈
              canonicalGadgetSet n clauses.length clauses i (α.getD i false) := by
            rw [← hqpts]
            exact mem_canonicalGadgetSet_of_getElem hqlt_pts hqpar
          exact ⟨(n + 4 * j + 4, 2 * i + 1), hmem_can_sol i hilt _ hmem_can,
            (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
        · have hfalse : evalClause2 α clauses[j] = false := Bool.eq_false_iff.mpr hsat
          have hmem_Sc : litPtOf ⟨j, hjlt⟩ ∈ Sc :=
            Finset.mem_image.mpr ⟨⟨j, hjlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩, rfl⟩
          exact ⟨litPtOf ⟨j, hjlt⟩, (hsol_mem _).mpr (Finset.mem_union_right _ hmem_Sc),
            (discretePtHitsVertLine_eq_true _ _).mpr rfl⟩
  have hSv_card : Sv.card ≤ budgetB a := by
    calc Sv.card
        ≤ ∑ i ∈ Finset.range n,
            (canonicalGadgetSet n clauses.length clauses i (α.getD i false)).toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range n,
            (canonicalGadgetSet n clauses.length clauses i (α.getD i false)).length :=
          Finset.sum_le_sum fun i _ => List.toFinset_card_le _
      _ = budgetB a := by
          unfold budgetB
          refine Finset.sum_congr rfl fun i _ => canonicalGadgetSet_length a.2.1 i _
  have hSc_card : Sc.card ≤ clauses.length - satCount clauses α :=
    Finset.card_image_le.trans (le_of_eq (unsatIdx_card_eq clauses α))
  have hopt_le := horSegVertLineHSProblem.optimum_le_value rfl hfeas
  change horSegVertLineHSProblem.optimum (max2SAT3ToHS a) ≤ sol.length at hopt_le
  have hS_le : S.card ≤ Sv.card + Sc.card := Finset.card_union_le Sv Sc
  omega

/-- Converse bound: for every feasible hitting set `H`, the recovered assignment satisfies
`m - satCount clauses (recoverAssignmentRaw a.1 H) ≤ H.length - budgetB a` (and
`budgetB a ≤ H.length`). -/
private theorem unsat_recover_le_hs_sub_budget (a : Max2SAT3Input) (H : List DiscretePt)
    (hH : horSegVertLineHSProblem.Feasible (max2SAT3ToHS a) H) :
    budgetB a ≤ H.length ∧
      a.1.2.length - satCount a.1.2 (recoverAssignmentRaw a.1 H) ≤ H.length - budgetB a := by
  classical
  set n := a.1.1
  set clauses := a.1.2
  set α := recoverAssignmentRaw a.1 H
  have hpts_eq : (max2SAT3ToHS a).1.1 =
      (List.range n).flatMap (varGadgetPts n clauses.length clauses) := max2SAT3ToHS_points a
  have hhor_eq : (max2SAT3ToHS a).1.2.1 =
      (List.range n).flatMap (varGadgetHorSegs n clauses.length clauses) := max2SAT3ToHS_horSegs a
  have hvert_eq : (max2SAT3ToHS a).1.2.2 =
      ((List.range n).flatMap fun i => [n - i, n + 4 * clauses.length + 6 + i]) ++
      ((List.range clauses.length).map fun j => n + 4 * j + 4) := max2SAT3ToHS_vertLines a
  let Hi (i : ℕ) : Finset DiscretePt :=
    H.toFinset.filter fun p => p ∈ varGadgetPts n clauses.length clauses i
  let gCnt (i : ℕ) : ℕ :=
    (varOccs clauses i).countP fun occ =>
      decide (occ.2 = true ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)
  let rCnt (i : ℕ) : ℕ :=
    (varOccs clauses i).countP fun occ =>
      decide (occ.2 = false ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)
  have hH_sum : H.length = ∑ i ∈ Finset.range n, (Hi i).card := by
    rw [← List.toFinset_card_of_nodup hH.1]
    have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) Hi := by
      intro i₁ _ i₂ _ hne
      change Disjoint (Hi i₁) (Hi i₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hy1 := varGadgetPts_y (Finset.mem_filter.mp hp1).2
      have hy2 := varGadgetPts_y (Finset.mem_filter.mp hp2).2
      omega
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Hi]
    constructor
    · intro hp
      have hpP := hH.2.1 p (List.mem_toFinset.mp hp)
      rw [hpts_eq, List.mem_flatMap] at hpP
      rcases hpP with ⟨i, hi, hpi⟩
      exact ⟨i, List.mem_range.mp hi, hp, hpi⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hgadget : ∀ i < n,
      varOccCount clauses i + 2 ≤ (Hi i).card ∧
      min (gCnt i) (rCnt i) ≤ (Hi i).card - (varOccCount clauses i + 2) := by
    intro i hilt
    set b := varOccCount clauses i + 2
    set xs := varTopXs n clauses.length clauses i
    set pts := varGadgetPts n clauses.length clauses i
    have hxs_len : xs.length = 2 * varOccCount clauses i + 2 := varTopXs_length a.2.1 i
    have hpts_len : pts.length = 2 * b := varGadgetPts_length a.2.1 i
    have hpts_nd : pts.Nodup := varGadgetPts_nodup hilt
    let S : Finset (Fin (2 * b)) :=
      Finset.univ.filter fun k => pts[k.val]'(by omega) ∈ H
    have hS_card : S.card = (Hi i).card := by
      refine Finset.card_bij (fun k _ => pts[k.val]'(by omega)) ?_ ?_ ?_
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, List.getElem_mem _⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hpts_nd).mp heq)
      · intro p hp
        obtain ⟨hpH, hpG⟩ := Finset.mem_filter.mp hp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpG
        exact ⟨⟨k, hpts_len ▸ hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          List.mem_toFinset.mp hpH⟩, rfl⟩
    have hx_bounds : ∀ p ∈ (max2SAT3ToHS a).1.1,
        (p.1 = n - i → p ∈ pts ∧ (p = (n - i, 2 * i + 1) ∨ p = (n - i, 2 * i))) ∧
        (p.1 = n + 4 * clauses.length + 6 + i → p ∈ pts ∧
          (p = (n + 4 * clauses.length + 6 + i, 2 * i + 1) ∨
            p = (n + 4 * clauses.length + 6 + i, 2 * i))) := by
      intro p hpP
      rw [hpts_eq, List.mem_flatMap] at hpP
      rcases hpP with ⟨i', hi', hpi'⟩
      have hi'lt : i' < n := List.mem_range.mp hi'
      have hx_in : ∀ x ∈ varTopXs n clauses.length clauses i',
          x = n - i' ∨ (n + 3 ≤ x ∧ x ≤ n + 4 * clauses.length + 1) ∨
            x = n + 4 * clauses.length + 6 + i' := by
        intro x hx
        rw [mem_varTopXs_iff] at hx
        rcases hx with rfl | ⟨occ, hocc, hxf⟩ | hx3
        · exact Or.inl rfl
        · right; left
          have hlt := varOccs_lt_length hocc
          split_ifs at hxf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf <;>
            rcases hxf with rfl | rfl <;> omega
        · exact Or.inr (Or.inr hx3)
      constructor
      · intro hxL
        have hi_eq : i' = i := by
          rw [mem_varGadgetPts_iff] at hpi'
          rcases hpi' with ⟨x, hx, rfl⟩ | rfl | rfl
          · rcases hx_in x hx with rfl | hb | rfl <;> omega
          · omega
          · omega
        subst hi_eq
        refine ⟨hpi', ?_⟩
        rcases varGadgetPts_y hpi' with hy | hy
        · exact Or.inr (Prod.ext hxL hy)
        · exact Or.inl (Prod.ext hxL hy)
      · intro hxR
        have hi_eq : i' = i := by
          rw [mem_varGadgetPts_iff] at hpi'
          rcases hpi' with ⟨x, hx, rfl⟩ | rfl | rfl
          · rcases hx_in x hx with rfl | hb | rfl <;> omega
          · omega
          · omega
        subst hi_eq
        refine ⟨hpi', ?_⟩
        rcases varGadgetPts_y hpi' with hy | hy
        · exact Or.inr (Prod.ext hxR hy)
        · exact Or.inl (Prod.ext hxR hy)
    have hhit : ∀ k : ℕ, (hk : k < 2 * b) →
        (⟨k, hk⟩ : Fin (2 * b)) ∈ S ∨
        (⟨(k + 1) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)) ∈ S := by
      intro k hk
      by_cases hk1 : k + 1 < xs.length
      · have hmem_hor : (2 * i + 1, (xs[k], xs[k + 1])) ∈ (max2SAT3ToHS a).1.2.1 := by
          rw [hhor_eq, List.mem_flatMap]
          refine ⟨i, List.mem_range.mpr hilt, ?_⟩
          rw [mem_varGadgetHorSegs_iff]
          left
          refine ⟨(xs[k], xs[k + 1]), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨k, by
            change k < (xs.zip xs.tail).length
            rw [List.length_zip, List.length_tail]; omega, by simp [xs]⟩
        obtain ⟨p, hpH, hphit⟩ := hH.2.2.1 _ hmem_hor
        rw [discretePtHitsHorSeg_eq_true] at hphit
        dsimp only at hphit
        have hpP := hH.2.1 p hpH
        rw [hpts_eq, List.mem_flatMap] at hpP
        rcases hpP with ⟨i', _, hpi'⟩
        have hy' := varGadgetPts_y hpi'
        have hi_eq : i' = i := by omega
        subst i'
        have hpx : ∃ q : ℕ, ∃ hq : q < xs.length, p = (xs[q], 2 * i + 1) := by
          rw [mem_varGadgetPts_iff] at hpi'
          rcases hpi' with ⟨x, hx, rfl⟩ | rfl | rfl
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hx
            exact ⟨q, hq, rfl⟩
          · omega
          · omega
        rcases hpx with ⟨q, hq, rfl⟩
        have hpw := varTopXs_pairwise_lt (clauses := clauses) hilt
        have hqk : q = k ∨ q = k + 1 := by
          by_contra hne
          push Not at hne
          by_cases hlt : q < k
          · have hlt' : xs[q] < xs[k]'(by omega) :=
              (List.pairwise_iff_getElem.mp hpw) q k hq (by change k < xs.length; omega) hlt
            omega
          · have hgt : k + 1 < q := by omega
            have hgt' : xs[k + 1] < xs[q] :=
              (List.pairwise_iff_getElem.mp hpw) (k + 1) q (by change k + 1 < xs.length; omega)
                hq hgt
            omega
        rcases hqk with rfl | rfl
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [varGadgetPts_getElem_top n clauses.length clauses i q hq]
          exact hpH
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmod : (k + 1) % (2 * b) = k + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [varGadgetPts_getElem_top n clauses.length clauses i (k + 1) hk1]
          exact hpH
      · by_cases hk2 : k = xs.length - 1
        · have hmem_v : n + 4 * clauses.length + 6 + i ∈ (max2SAT3ToHS a).1.2.2 := by
            rw [hvert_eq, List.mem_append]
            left; rw [List.mem_flatMap]
            exact ⟨i, List.mem_range.mpr hilt, by simp⟩
          obtain ⟨p, hpH, hphit⟩ := hH.2.2.2 _ hmem_v
          rw [discretePtHitsVertLine_eq_true] at hphit
          obtain ⟨_, hp_eq⟩ := (hx_bounds p (hH.2.1 p hpH)).2 hphit
          have hget_top : pts[k]'(by omega) = (n + 4 * clauses.length + 6 + i, 2 * i + 1) := by
            simp only [hk2, pts, xs]
            rw [varGadgetPts_getElem_top n clauses.length clauses i _ (by rw [hxs_len]; omega),
              varTopXs_getElem_last]
          have hget_bot : pts[(k + 1) % (2 * b)]'(by
              rw [hpts_len]; exact Nat.mod_lt _ (by omega)) =
              (n + 4 * clauses.length + 6 + i, 2 * i) := by
            have hmod : (k + 1) % (2 * b) = xs.length := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod, pts, xs]
            exact varGadgetPts_getElem_botRight n clauses.length clauses i
          rcases hp_eq with rfl | rfl
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget_top.symm ▸ hpH⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget_bot.symm ▸ hpH⟩
        · by_cases hk3 : k = xs.length
          · have hmem_hor : (2 * i, (n - i, n + 4 * clauses.length + 6 + i)) ∈
                (max2SAT3ToHS a).1.2.1 := by
              rw [hhor_eq, List.mem_flatMap]
              exact ⟨i, List.mem_range.mpr hilt,
                (mem_varGadgetHorSegs_iff _ _ _ _ _).mpr (Or.inr rfl)⟩
            obtain ⟨p, hpH, hphit⟩ := hH.2.2.1 _ hmem_hor
            rw [discretePtHitsHorSeg_eq_true] at hphit
            have hpP := hH.2.1 p hpH
            rw [hpts_eq, List.mem_flatMap] at hpP
            rcases hpP with ⟨i', _, hpi'⟩
            have hy' := varGadgetPts_y hpi'
            have hi_eq : i' = i := by omega
            subst i'
            have hp_eq : p = (n + 4 * clauses.length + 6 + i, 2 * i) ∨ p = (n - i, 2 * i) := by
              rw [mem_varGadgetPts_iff] at hpi'
              rcases hpi' with ⟨_, _, rfl⟩ | rfl | rfl
              · omega
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hget0 : pts[k]'(by omega) = (n + 4 * clauses.length + 6 + i, 2 * i) := by
              simp only [hk3, pts, xs]
              exact varGadgetPts_getElem_botRight n clauses.length clauses i
            have hget1 : pts[(k + 1) % (2 * b)]'(by
                rw [hpts_len]; exact Nat.mod_lt _ (by omega)) = (n - i, 2 * i) := by
              have hmod : (k + 1) % (2 * b) = xs.length + 1 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp only [hmod, pts, xs]
              exact varGadgetPts_getElem_botLeft n clauses.length clauses i
            rcases hp_eq with rfl | rfl
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget0.symm ▸ hpH⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget1.symm ▸ hpH⟩
          · have hk4 : k = xs.length + 1 := by omega
            have hmem_v : n - i ∈ (max2SAT3ToHS a).1.2.2 := by
              rw [hvert_eq, List.mem_append]
              left; rw [List.mem_flatMap]
              exact ⟨i, List.mem_range.mpr hilt, by simp⟩
            obtain ⟨p, hpH, hphit⟩ := hH.2.2.2 _ hmem_v
            rw [discretePtHitsVertLine_eq_true] at hphit
            obtain ⟨_, hp_eq⟩ := (hx_bounds p (hH.2.1 p hpH)).1 hphit
            have hget_bot : pts[k]'(by omega) = (n - i, 2 * i) := by
              simp only [hk4, pts, xs]
              exact varGadgetPts_getElem_botLeft n clauses.length clauses i
            have hget_top : pts[(k + 1) % (2 * b)]'(by
                rw [hpts_len]; exact Nat.mod_lt _ (by omega)) = (n - i, 2 * i + 1) := by
              have hmod : (k + 1) % (2 * b) = 0 := by
                have : k + 1 = 2 * b := by omega
                rw [this, Nat.mod_self]
              simp only [hmod, pts]
              rw [varGadgetPts_getElem_top n clauses.length clauses i 0 (by rw [hxs_len]; omega),
                varTopXs_getElem_zero]
            rcases hp_eq with rfl | rfl
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget_top.symm ▸ hpH⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget_bot.symm ▸ hpH⟩
    have hge : b ≤ (Hi i).card := hS_card ▸ even_cycle_hitting_set_card_ge S hhit
    refine ⟨hge, ?_⟩
    have hgr_sum : gCnt i + rCnt i ≤ varOccCount clauses i := by
      have hcount_sum : ∀ (l : List (ℕ × Bool)),
          (l.countP fun occ => decide (occ.2 = true ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)) +
          (l.countP fun occ => decide (occ.2 = false ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)) ≤
          l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.countP_cons, List.countP_cons, List.length_cons]
          have h1 :
              (if decide (x.2 = true ∧ (n + 4 * x.1 + 4, 2 * i + 1) ∈ H) = true
                then 1 else 0) +
              (if decide (x.2 = false ∧ (n + 4 * x.1 + 4, 2 * i + 1) ∈ H) = true
                then 1 else 0) ≤ 1 := by
            cases x.2 <;> by_cases hm : (n + 4 * x.1 + 4, 2 * i + 1) ∈ H <;> simp [hm]
          omega
      have := hcount_sum (varOccs clauses i)
      rwa [varOccs_length a.2.1 i] at this
    have hdle : varOccCount clauses i ≤ 3 := (a.2.2 i hilt).2
    by_cases hmin0 : min (gCnt i) (rCnt i) = 0
    · omega
    · have hg_pos : 0 < gCnt i := by omega
      have hr_pos : 0 < rCnt i := by omega
      obtain ⟨⟨jg, sg⟩, hg_occ, hg_pred⟩ := List.countP_pos_iff.mp hg_pos
      obtain ⟨⟨jr, sr⟩, hr_occ, hr_pred⟩ := List.countP_pos_iff.mp hr_pos
      obtain ⟨hsg, hg_H⟩ := of_decide_eq_true hg_pred
      obtain ⟨hsr, hr_H⟩ := of_decide_eq_true hr_pred
      dsimp only at hsg hsr
      subst hsg; subst hsr
      obtain ⟨rg, _, _, hidx_g, hxget_g⟩ := varTopXs_getElem_mem_clause a.2.1 hg_occ
      obtain ⟨rr, _, _, hidx_r, hxget_r⟩ := varTopXs_getElem_mem_clause a.2.1 hr_occ
      simp only [↓reduceIte] at hidx_g hxget_g
      simp only [Bool.false_eq_true, ↓reduceIte] at hidx_r hxget_r
      have hidx_g' : 2 * rg + 2 < (varTopXs n clauses.length clauses i).length := hidx_g
      have hidx_r' : 2 * rr + 1 < (varTopXs n clauses.length clauses i).length := hidx_r
      have hxs_len' :
          (varTopXs n clauses.length clauses i).length = 2 * varOccCount clauses i + 2 :=
        hxs_len
      have heven : ∃ x ∈ S, x.val % 2 = 0 := by
        refine ⟨⟨2 * rg + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by dsimp only; omega⟩
        rw [varGadgetPts_getElem_top n clauses.length clauses i (2 * rg + 2) hidx_g, hxget_g]
        exact hg_H
      have hodd : ∃ x ∈ S, x.val % 2 = 1 := by
        refine ⟨⟨2 * rr + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by dsimp only; omega⟩
        rw [varGadgetPts_getElem_top n clauses.length clauses i (2 * rr + 1) hidx_r, hxget_r]
        exact hr_H
      have hmixed := hS_card ▸ even_cycle_hitting_set_mixed_card_ge S hhit heven hodd
      omega
  have hB_le : budgetB a ≤ H.length := by
    rw [hH_sum]
    exact Finset.sum_le_sum fun i hi => (hgadget i (Finset.mem_range.mp hi)).1
  refine ⟨hB_le, ?_⟩
  let unsatIdx : Finset (Fin clauses.length) :=
    Finset.univ.filter fun j => evalClause2 α clauses[j.val] = false
  let minorSet (i : ℕ) : Finset (Fin clauses.length) :=
    Finset.univ.filter fun j =>
      ∃ s : Bool, (j.val, s) ∈ varOccs clauses i ∧
        s = !(decide (rCnt i ≤ gCnt i)) ∧
        (n + 4 * j.val + 4, 2 * i + 1) ∈ H
  have hminor_card : ∀ i < n, (minorSet i).card = min (gCnt i) (rCnt i) := by
    intro i _
    set want : Bool := !(decide (rCnt i ≤ gCnt i))
    have hcnt : ∀ (b : Bool),
        (Finset.univ.filter fun j : Fin clauses.length =>
          (j.val, b) ∈ varOccs clauses i ∧ (n + 4 * j.val + 4, 2 * i + 1) ∈ H).card =
        (varOccs clauses i).countP fun occ =>
          decide (occ.2 = b ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H) := by
      intro b
      set filt := (varOccs clauses i).filter fun occ =>
        decide (occ.2 = b ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)
      rw [List.countP_eq_length_filter]
      have hnd_occ : (varOccs clauses i).Nodup :=
        (varOccs_pairwise_lt clauses i).imp fun h heq => Nat.ne_of_lt h (congrArg Prod.fst heq)
      rw [← List.toFinset_card_of_nodup (hnd_occ.filter _)]
      refine Finset.card_bij (fun j _ => (j.val, b)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hj.1, trivial, hj.2⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (Prod.mk.inj heq).1
      · intro occ hocc
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hocc
        rcases occ with ⟨j, s⟩
        rcases hocc with ⟨hmem, rfl, hHmem⟩
        exact ⟨⟨j, varOccs_lt_length hmem⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, hHmem⟩, rfl⟩
    have heq_set : minorSet i = Finset.univ.filter fun j : Fin clauses.length =>
        (j.val, want) ∈ varOccs clauses i ∧ (n + 4 * j.val + 4, 2 * i + 1) ∈ H := by
      ext j
      simp only [minorSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, h1, h2, h3⟩ => by subst h2; exact ⟨h1, h3⟩,
        fun ⟨h1, h2⟩ => ⟨want, h1, rfl, h2⟩⟩
    rw [heq_set, hcnt want]
    by_cases hrg : rCnt i ≤ gCnt i
    · have hw : want = false := by simp [want, hrg]
      rw [hw, Nat.min_eq_right hrg]
    · have hw : want = true := by simp [want, hrg]
      rw [hw, Nat.min_eq_left (by omega)]
  have hunsat_sub : unsatIdx ⊆ (Finset.range n).biUnion minorSet := by
    intro j hj
    have hfalse : evalClause2 α clauses[j.val] = false := (Finset.mem_filter.mp hj).2
    have hmem_v : n + 4 * j.val + 4 ∈ (max2SAT3ToHS a).1.2.2 := by
      rw [hvert_eq, List.mem_append]
      right
      exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
    obtain ⟨p, hpH, hphit⟩ := hH.2.2.2 _ hmem_v
    rw [discretePtHitsVertLine_eq_true] at hphit
    have hpP := hH.2.1 p hpH
    rw [hpts_eq, List.mem_flatMap] at hpP
    rcases hpP with ⟨i, hi, hpi⟩
    have hilt : i < n := List.mem_range.mp hi
    have hocc_ex : ∃ s : Bool, (j.val, s) ∈ varOccs clauses i ∧
        p = (n + 4 * j.val + 4, 2 * i + 1) := by
      rw [mem_varGadgetPts_iff] at hpi
      rcases hpi with ⟨x, hx, rfl⟩ | rfl | rfl
      · dsimp only at hphit
        subst hphit
        rw [mem_varTopXs_iff] at hx
        rcases hx with hx0 | ⟨occ, hocc, hxf⟩ | hx1
        · omega
        · split_ifs at hxf with hs
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
            rcases hxf with h1 | h2
            · omega
            · have hj_eq : occ.1 = j.val := by omega
              exact ⟨true, by rwa [← hj_eq, ← hs], rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
            rcases hxf with h1 | h2
            · have hj_eq : occ.1 = j.val := by omega
              have hsf : occ.2 = false := Bool.eq_false_iff.mpr hs
              exact ⟨false, by rwa [← hj_eq, ← hsf], rfl⟩
            · omega
        · have := j.isLt; omega
      · dsimp only at hphit; have := j.isLt; omega
      · dsimp only at hphit; omega
    rcases hocc_ex with ⟨s, hocc, rfl⟩
    obtain ⟨_, hlit_mem⟩ := (mem_varOccs_iff fun c' hc' => (a.2.1 c' hc').2.2).mp hocc
    have hlit_false : evalLit α (i, s) = false := by
      rw [evalClause2_eq_false] at hfalse
      rcases hlit_mem with h1 | h2
      · rw [← h1]; exact hfalse.1
      · rw [← h2]; exact hfalse.2
    have hα_get : α.getD i false = decide (rCnt i ≤ gCnt i) := recoverAssignmentRaw_getD a H hilt
    have hs_eq : s = !(decide (rCnt i ≤ gCnt i)) := by
      have hne := (evalLit_eq_false α (i, s)).mp hlit_false
      rw [hα_get] at hne
      cases s <;> cases hdec : decide (rCnt i ≤ gCnt i) <;> simp [hdec] at hne ⊢
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hilt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hocc, hs_eq, hpH⟩⟩
  calc clauses.length - satCount clauses α
      = unsatIdx.card := (unsatIdx_card_eq clauses α).symm
    _ ≤ ((Finset.range n).biUnion minorSet).card := Finset.card_le_card hunsat_sub
    _ ≤ ∑ i ∈ Finset.range n, (minorSet i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range n, min (gCnt i) (rCnt i) :=
        Finset.sum_congr rfl fun i hi => hminor_card i (Finset.mem_range.mp hi)
    _ ≤ ∑ i ∈ Finset.range n, ((Hi i).card - (varOccCount clauses i + 2)) :=
        Finset.sum_le_sum fun i hi => (hgadget i (Finset.mem_range.mp hi)).2
    _ = H.length - budgetB a := by
        rw [hH_sum, budgetB]
        have hsum_add :
            ∑ i ∈ Finset.range n, ((Hi i).card - (varOccCount clauses i + 2)) +
            ∑ i ∈ Finset.range n, (varOccCount clauses i + 2) =
            ∑ i ∈ Finset.range n, (Hi i).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle := (hgadget i (Finset.mem_range.mp hi)).1
          omega
        change ∑ i ∈ Finset.range n, ((Hi i).card - (varOccCount clauses i + 2)) =
          ∑ i ∈ Finset.range n, (Hi i).card - ∑ i ∈ Finset.range n, (varOccCount clauses i + 2)
        omega

/-- Exact optimum identity: `OPT_HS = B + m - OPT_2SAT`. -/
theorem horSegVertLine_optimum_eq (a : Max2SAT3Input) :
    horSegVertLineHSProblem.optimum (max2SAT3ToHS a) =
      budgetB a + (a.1.2.length - max2SAT3Problem.optimum a) := by
  obtain ⟨αopt, _, hαval⟩ := max2SAT3Problem.exists_optimum a
  have hle : horSegVertLineHSProblem.optimum (max2SAT3ToHS a) ≤
      budgetB a + (a.1.2.length - max2SAT3Problem.optimum a) := by
    rw [← hαval]
    exact optimum_hs_le_budget_add_unsat a αopt
  obtain ⟨Hopt, hHfeas, hHval⟩ := horSegVertLineHSProblem.exists_optimum (max2SAT3ToHS a)
  obtain ⟨hBle, hunsat⟩ := unsat_recover_le_hs_sub_budget a Hopt hHfeas
  have hrec_feas : max2SAT3Problem.Feasible a (recoverAssignmentRaw a.1 Hopt) :=
    (max2SAT3Problem_feasible_iff a _).mpr (recoverAssignmentRaw_length a Hopt)
  have hrec_le : satCount a.1.2 (recoverAssignmentRaw a.1 Hopt) ≤ max2SAT3Problem.optimum a :=
    max2SAT3Problem.value_le_optimum rfl hrec_feas
  change Hopt.length = horSegVertLineHSProblem.optimum (max2SAT3ToHS a) at hHval
  omega

/-! ### Polynomial-time computability of `max2SAT3ToHS` and `recoverAssignmentRaw` -/

private theorem computableInPolyTime_congr {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (h : ∀ x, f x = g x) : ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private theorem computableInPolyTime_varOccs :
    ComputableInPolyTime (fun p : List Clause2 × ℕ => varOccs p.1 p.2)
      (encPair (encList encClause2) encNat) (encList (encPair encNat encBool)) := by
  have hzip : ComputableInPolyTime (fun p : List Clause2 × ℕ => p.1.zipIdx)
      (encPair (encList encClause2) encNat) (encList (encPair encClause2 encUnary)) :=
    (ComputableInPolyTime.zipIdx encClause2).comp (ComputableInPolyTime.fst _ _)
  have hres : ComputableInPolyTime
      (fun p : List Clause2 × ℕ =>
        p.1.zipIdx.flatMap fun q =>
          if q.1.1.1 = p.2 then [(q.2, q.1.1.2)]
          else if q.1.2.1 = p.2 then [(q.2, q.1.2.2)]
          else [])
      (encPair (encList encClause2) encNat) (encList (encPair encNat encBool)) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hp1 : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.2.1.1.1)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encNat :=
      (ComputableInPolyTime.snd _ _).fst'.fst'.fst'
    have hp2 : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.2.1.2.1)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encNat :=
      (ComputableInPolyTime.snd _ _).fst'.snd'.fst'
    have hi : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.1.2)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encNat :=
      (ComputableInPolyTime.fst _ _).snd'
    have hj : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.2.2)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _).snd'
    have hs1 : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.2.1.1.2)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encBool :=
      (ComputableInPolyTime.snd _ _).fst'.fst'.snd'
    have hs2 : ComputableInPolyTime
        (fun q : (List Clause2 × ℕ) × (Clause2 × ℕ) => q.2.1.2.2)
        (encPair (encPair (encList encClause2) encNat) (encPair encClause2 encUnary)) encBool :=
      (ComputableInPolyTime.snd _ _).fst'.snd'.snd'
    have hc1 := ComputableInPolyTime.decide_eq' hp1 hi
    have hc2 := ComputableInPolyTime.decide_eq' hp2 hi
    have hpair1 := (ComputableInPolyTime.cons (encPair encNat encBool)).comp
      ((hj.prod hs1).prod (ComputableInPolyTime.const []))
    have hpair2 := (ComputableInPolyTime.cons (encPair encNat encBool)).comp
      ((hj.prod hs2).prod (ComputableInPolyTime.const []))
    have helse := ComputableInPolyTime.ite' hc2 hpair2 (ComputableInPolyTime.const [])
    simpa only [decide_eq_true_eq, Function.comp_def] using
      ComputableInPolyTime.ite' hc1 hpair1 helse
  exact computableInPolyTime_congr hres fun _ => rfl

private theorem computableInPolyTime_varTopXs :
    ComputableInPolyTime (fun p : (ℕ × (ℕ × List Clause2)) × ℕ =>
        varTopXs p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encNat (encPair encNat (encList encClause2))) encNat)
      (encList encNat) := by
  let encP := encPair (encPair encNat (encPair encNat (encList encClause2))) encNat
  have hn : ComputableInPolyTime (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => p.1.2.1) encP encNat :=
    (ComputableInPolyTime.fst _ _).snd'.fst'
  have hcl : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => p.1.2.2) encP (encList encClause2) :=
    (ComputableInPolyTime.fst _ _).snd'.snd'
  have hi : ComputableInPolyTime (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hoccs : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => varOccs p.1.2.2 p.2)
      encP (encList (encPair encNat encBool)) :=
    computableInPolyTime_varOccs.comp (hcl.prod hi)
  have hflat : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List Clause2)) × ℕ =>
        (varOccs p.1.2.2 p.2).flatMap fun occ =>
          if occ.2 then [p.1.1 + 4 * occ.1 + 3, p.1.1 + 4 * occ.1 + 4]
          else [p.1.1 + 4 * occ.1 + 4, p.1.1 + 4 * occ.1 + 5])
      encP (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hoccs ?_
    have hn' := hn.comp (ComputableInPolyTime.fst encP (encPair encNat encBool))
    have hj' := (ComputableInPolyTime.snd encP (encPair encNat encBool)).fst'
    have hs' := (ComputableInPolyTime.snd encP (encPair encNat encBool)).snd'
    have h4j : ComputableInPolyTime
        (fun q : ((ℕ × (ℕ × List Clause2)) × ℕ) × (ℕ × Bool) => 4 * q.2.1)
        (encPair encP (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hj'
    have hbase := ComputableInPolyTime.binary_add' hn' h4j
    have h3 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 3)
    have h4 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 4)
    have h5 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 5)
    have hl1 := (ComputableInPolyTime.cons encNat).comp
      (h3.prod ((ComputableInPolyTime.cons encNat).comp (h4.prod (ComputableInPolyTime.const []))))
    have hl2 := (ComputableInPolyTime.cons encNat).comp
      (h4.prod ((ComputableInPolyTime.cons encNat).comp (h5.prod (ComputableInPolyTime.const []))))
    exact ComputableInPolyTime.ite' hs' hl1 hl2
  have hleft := ComputableInPolyTime.binary_sub' hn hi
  have hright : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List Clause2)) × ℕ => p.1.1 + 4 * p.1.2.1 + 6 + p.2) encP encNat := by
    fun_prop
  have hsing := (ComputableInPolyTime.cons encNat).comp
    (hright.prod (ComputableInPolyTime.const []))
  have happ := (ComputableInPolyTime.listAppend encNat).comp (hflat.prod hsing)
  have hres := (ComputableInPolyTime.cons encNat).comp (hleft.prod happ)
  exact computableInPolyTime_congr hres fun _ => rfl

private theorem computableInPolyTime_max2SAT3_ctx :
    ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ => ((q.1.1.1, (q.1.1.2.length, q.1.1.2)), q.2))
      (encPair encMax2SAT3Input encUnary)
      (encPair (encPair encNat (encPair encNat (encList encClause2))) encNat) := by
  have hval : ComputableInPolyTime (fun a : Max2SAT3Input => a.1)
      encMax2SAT3Input encMax2SAT3Raw := ComputableInPolyTime.of_eq fun _ => rfl
  have hn := hval.fst'
  have hcl := hval.snd'
  have hm := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encClause2).comp hcl)
  have hf := ComputableInPolyTime.fst encMax2SAT3Input encUnary
  have hi := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encMax2SAT3Input encUnary)
  exact ((hn.comp hf).prod ((hm.comp hf).prod (hcl.comp hf))).prod hi

private theorem computableInPolyTime_max2SAT3_hrn :
    ComputableInPolyTime
      (fun a : Max2SAT3Input => List.range (min (2 * a.1.2.length) a.1.1))
      encMax2SAT3Input (encList encUnary) := by
  have hval : ComputableInPolyTime (fun a : Max2SAT3Input => a.1)
      encMax2SAT3Input encMax2SAT3Raw := ComputableInPolyTime.of_eq fun _ => rfl
  have hmu := (ComputableInPolyTime.length_list encClause2).comp hval.snd'
  have hnu := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmu) hval.fst'
  exact ComputableInPolyTime.range.comp hnu

private theorem computableInPolyTime_max2SAT3_xBounds :
    ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ => (q.1.1.1 - q.2, q.1.1.1 + 4 * q.1.1.2.length + 6 + q.2))
      (encPair encMax2SAT3Input encUnary) (encPair encNat encNat) := by
  have hval : ComputableInPolyTime (fun a : Max2SAT3Input => a.1)
      encMax2SAT3Input encMax2SAT3Raw := ComputableInPolyTime.of_eq fun _ => rfl
  have hf := ComputableInPolyTime.fst encMax2SAT3Input encUnary
  have hi := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encMax2SAT3Input encUnary)
  have hn' := hval.fst'.comp hf
  have hm' := (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encClause2).comp hval.snd')).comp hf
  have hxL := ComputableInPolyTime.binary_sub' hn' hi
  have hxR := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hn'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hm'))
      (ComputableInPolyTime.const 6)) hi
  exact hxL.prod hxR

private theorem computableInPolyTime_max2SAT3_pts :
    ComputableInPolyTime
      (fun a : Max2SAT3Input =>
        (List.range (min (2 * a.1.2.length) a.1.1)).flatMap
          (varGadgetPts a.1.1 a.1.2.length a.1.2))
      encMax2SAT3Input (encList encDiscretePt) := by
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_max2SAT3_hrn ?_
  have hi := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encMax2SAT3Input encUnary)
  have hxs : ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ => varTopXs q.1.1.1 q.1.1.2.length q.1.1.2 q.2)
      (encPair encMax2SAT3Input encUnary) (encList encNat) :=
    computableInPolyTime_varTopXs.comp computableInPolyTime_max2SAT3_ctx
  have hyBot := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi
  have hyTop := ComputableInPolyTime.binary_add' hyBot (ComputableInPolyTime.const 1)
  have htop : ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ =>
        (varTopXs q.1.1.1 q.1.1.2.length q.1.1.2 q.2).map fun x => (x, 2 * q.2 + 1))
      (encPair encMax2SAT3Input encUnary) (encList encDiscretePt) :=
    ComputableInPolyTime.mapWithInput hxs
      ((ComputableInPolyTime.snd _ _).prod (hyTop.comp (ComputableInPolyTime.fst _ _)))
  have hxL := computableInPolyTime_max2SAT3_xBounds.fst'
  have hxR := computableInPolyTime_max2SAT3_xBounds.snd'
  have hbot := (ComputableInPolyTime.cons encDiscretePt).comp
    ((hxR.prod hyBot).prod
      ((ComputableInPolyTime.cons encDiscretePt).comp
        ((hxL.prod hyBot).prod (ComputableInPolyTime.const []))))
  have hres := (ComputableInPolyTime.listAppend encDiscretePt).comp (htop.prod hbot)
  exact computableInPolyTime_congr hres fun _ => rfl

private theorem computableInPolyTime_max2SAT3_hor :
    ComputableInPolyTime
      (fun a : Max2SAT3Input =>
        (List.range (min (2 * a.1.2.length) a.1.1)).flatMap
          (varGadgetHorSegs a.1.1 a.1.2.length a.1.2))
      encMax2SAT3Input (encList encDiscreteHorSeg) := by
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_max2SAT3_hrn ?_
  have hi := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encMax2SAT3Input encUnary)
  have hxs : ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ => varTopXs q.1.1.1 q.1.1.2.length q.1.1.2 q.2)
      (encPair encMax2SAT3Input encUnary) (encList encNat) :=
    computableInPolyTime_varTopXs.comp computableInPolyTime_max2SAT3_ctx
  have hyBot := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi
  have hyTop := ComputableInPolyTime.binary_add' hyBot (ComputableInPolyTime.const 1)
  have hzip : ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ =>
        let xs := varTopXs q.1.1.1 q.1.1.2.length q.1.1.2 q.2
        xs.zip xs.tail)
      (encPair encMax2SAT3Input encUnary) (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp
      (hxs.prod ((ComputableInPolyTime.listTail encNat).comp hxs))
  have htop : ComputableInPolyTime
      (fun q : Max2SAT3Input × ℕ =>
        let xs := varTopXs q.1.1.1 q.1.1.2.length q.1.1.2 q.2
        (xs.zip xs.tail).map fun p => (2 * q.2 + 1, p))
      (encPair encMax2SAT3Input encUnary) (encList encDiscreteHorSeg) :=
    ComputableInPolyTime.mapWithInput hzip
      ((hyTop.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hbot := (ComputableInPolyTime.cons encDiscreteHorSeg).comp
    ((hyBot.prod computableInPolyTime_max2SAT3_xBounds).prod (ComputableInPolyTime.const []))
  have hres := (ComputableInPolyTime.listAppend encDiscreteHorSeg).comp (htop.prod hbot)
  exact computableInPolyTime_congr hres fun _ => rfl

private theorem computableInPolyTime_max2SAT3_vert :
    ComputableInPolyTime
      (fun a : Max2SAT3Input =>
        ((List.range (min (2 * a.1.2.length) a.1.1)).flatMap fun i =>
          [a.1.1 - i, a.1.1 + 4 * a.1.2.length + 6 + i]) ++
        ((List.range a.1.2.length).map fun j => a.1.1 + 4 * j + 4))
      encMax2SAT3Input (encList encNat) := by
  have hval : ComputableInPolyTime (fun a : Max2SAT3Input => a.1)
      encMax2SAT3Input encMax2SAT3Raw := ComputableInPolyTime.of_eq fun _ => rfl
  have hmu := (ComputableInPolyTime.length_list encClause2).comp hval.snd'
  have hrm := ComputableInPolyTime.range.comp hmu
  have hv1 : ComputableInPolyTime
      (fun a : Max2SAT3Input =>
        (List.range (min (2 * a.1.2.length) a.1.1)).flatMap fun i =>
          [a.1.1 - i, a.1.1 + 4 * a.1.2.length + 6 + i])
      encMax2SAT3Input (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_max2SAT3_hrn ?_
    have hxL := computableInPolyTime_max2SAT3_xBounds.fst'
    have hxR := computableInPolyTime_max2SAT3_xBounds.snd'
    simpa only [Function.comp_def] using (ComputableInPolyTime.cons encNat).comp
      (hxL.prod ((ComputableInPolyTime.cons encNat).comp
        (hxR.prod (ComputableInPolyTime.const []))))
  have hv2 : ComputableInPolyTime
      (fun a : Max2SAT3Input =>
        (List.range a.1.2.length).map fun j => a.1.1 + 4 * j + 4)
      encMax2SAT3Input (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrm ?_
    have hf := ComputableInPolyTime.fst encMax2SAT3Input encUnary
    have hj := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encMax2SAT3Input encUnary)
    have hn' := hval.fst'.comp hf
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hn'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hj))
      (ComputableInPolyTime.const 4)
  simpa only [Function.comp_def] using
    (ComputableInPolyTime.listAppend encNat).comp (hv1.prod hv2)

private theorem computableInPolyTime_max2SAT3ToHS :
    ComputableInPolyTime max2SAT3ToHS encMax2SAT3Input encHorSegVertLineInput := by
  have hraw : ComputableInPolyTime (fun a : Max2SAT3Input => max2SAT3ToHSRaw a.1)
      encMax2SAT3Input encHorSegVertLineRaw := by
    have hprod := computableInPolyTime_max2SAT3_pts.prod
      (computableInPolyTime_max2SAT3_hor.prod computableInPolyTime_max2SAT3_vert)
    exact computableInPolyTime_congr hprod fun _ => rfl
  exact hraw.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_recoverAssignment :
    ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt =>
        recoverAssignmentRaw p.1.1 p.2)
      (encPair encMax2SAT3Input (encList encDiscretePt)) encBits := by
  let encP := encPair encMax2SAT3Input (encList encDiscretePt)
  have hval : ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt => p.1.1)
      encP encMax2SAT3Raw :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt => p.1.1.1)
      encP encNat := hval.fst'
  have hcl : ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt => p.1.1.2)
      encP (encList encClause2) := hval.snd'
  have hH : ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt => p.2)
      encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
  have hmu : ComputableInPolyTime (fun p : Max2SAT3Input × List DiscretePt => p.1.1.2.length)
      encP encUnary := (ComputableInPolyTime.length_list encClause2).comp hcl
  have hnu : ComputableInPolyTime
      (fun p : Max2SAT3Input × List DiscretePt => min (2 * p.1.1.2.length) p.1.1.1)
      encP encUnary :=
    ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmu) hn
  have hrn : ComputableInPolyTime
      (fun p : Max2SAT3Input × List DiscretePt => List.range (min (2 * p.1.1.2.length) p.1.1.1))
      encP (encList encUnary) := ComputableInPolyTime.range.comp hnu
  have hlist_raw : ComputableInPolyTime
      (fun p : Max2SAT3Input × List DiscretePt =>
        (List.range (min (2 * p.1.1.2.length) p.1.1.1)).map fun i =>
          decide
            (((varOccs p.1.1.2 i).countP fun occ =>
                decide (occ.2 = false ∧ (p.1.1.1 + 4 * occ.1 + 4, 2 * i + 1) ∈ p.2)) ≤
              ((varOccs p.1.1.2 i).countP fun occ =>
                decide (occ.2 = true ∧ (p.1.1.1 + 4 * occ.1 + 4, 2 * i + 1) ∈ p.2))))
      encP (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput hrn ?_
    have hf := ComputableInPolyTime.fst encP encUnary
    have hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary)
    have hoccs : ComputableInPolyTime
        (fun q : (Max2SAT3Input × List DiscretePt) × ℕ => varOccs q.1.1.1.2 q.2)
        (encPair encP encUnary) (encList (encPair encNat encBool)) :=
      computableInPolyTime_varOccs.comp ((hcl.comp hf).prod hi)
    have hcount (b : Bool) : ComputableInPolyTime
        (fun q : (Max2SAT3Input × List DiscretePt) × ℕ =>
          (varOccs q.1.1.1.2 q.2).countP fun occ =>
            decide (occ.2 = b ∧ (q.1.1.1.1 + 4 * occ.1 + 4, 2 * q.2 + 1) ∈ q.1.2))
        (encPair encP encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput hoccs ?_
      have hf2 := ComputableInPolyTime.fst (encPair encP encUnary) (encPair encNat encBool)
      have hocc := ComputableInPolyTime.snd (encPair encP encUnary) (encPair encNat encBool)
      have hn2 := (hn.comp hf).comp hf2
      have hi2 := hi.comp hf2
      have hH2 := (hH.comp hf).comp hf2
      have hx : ComputableInPolyTime
          (fun r : ((Max2SAT3Input × List DiscretePt) × ℕ) × (ℕ × Bool) =>
            r.1.1.1.1.1 + 4 * r.2.1 + 4)
          (encPair (encPair encP encUnary) (encPair encNat encBool)) encNat := by
        have hj2 := hocc.fst'
        fun_prop
      have hy : ComputableInPolyTime
          (fun r : ((Max2SAT3Input × List DiscretePt) × ℕ) × (ℕ × Bool) =>
            2 * r.1.2 + 1)
          (encPair (encPair encP encUnary) (encPair encNat encBool)) encNat := by fun_prop
      have hmem := ComputableInPolyTime.decide_mem hH2 (hx.prod hy)
      have hsb := ComputableInPolyTime.decide_eq' hocc.snd' (ComputableInPolyTime.const b)
      exact ComputableInPolyTime.decide_and hsb hmem
    exact ComputableInPolyTime.unary_le' (hcount false) (hcount true)
  have hlist : ComputableInPolyTime
      (fun p : Max2SAT3Input × List DiscretePt => recoverAssignmentRaw p.1.1 p.2)
      encP (encList encBool) := computableInPolyTime_congr hlist_raw fun _ => rfl
  exact (bits_encList_polyTime encBool).2.comp hlist

/-! ### Theorem `thm:apxhard`: L-reduction and APX-hardness -/

/-- Explicit polynomial-time L-reduction from `Max-2SAT(3)` to Minimum Hitting Set for horizontal
segments and vertical lines (`optimumFactor = 14`, `errorFactor = 1`). -/
noncomputable def horSegVertLine_lReduction :
    LReduction max2SAT3Problem horSegVertLineHSProblem where
  mapInstance := max2SAT3ToHS
  recover p := recoverAssignmentRaw p.1.1 p.2
  computableInPolyTime_mapInstance := computableInPolyTime_max2SAT3ToHS
  computableInPolyTime_recover := computableInPolyTime_recoverAssignment
  optimumFactor := 14
  optimumFactor_pos := by omega
  errorFactor := 1
  errorFactor_pos := by omega
  feasible_recover a H _ :=
    (max2SAT3Problem_feasible_iff a _).mpr (recoverAssignmentRaw_length a H)
  optimum_bound a := by
    rw [horSegVertLine_optimum_eq]
    have hB := budgetB_le_six_mul a
    have hm := max2SAT3_clauses_le_two_mul_optimum a
    omega
  error_bound a H hH := by
    obtain ⟨hBle, hunsat⟩ := unsat_recover_le_hs_sub_budget a H hH
    have hopt_hs := horSegVertLine_optimum_eq a
    have hrec_feas : max2SAT3Problem.Feasible a (recoverAssignmentRaw a.1 H) :=
      (max2SAT3Problem_feasible_iff a _).mpr (recoverAssignmentRaw_length a H)
    have hsat_le : satCount a.1.2 (recoverAssignmentRaw a.1 H) ≤ max2SAT3Problem.optimum a :=
      max2SAT3Problem.value_le_optimum rfl hrec_feas
    have hopt_le_m : max2SAT3Problem.optimum a ≤ a.1.2.length := by
      obtain ⟨α, _, hval⟩ := max2SAT3Problem.exists_optimum a
      rw [← hval]
      exact List.countP_le_length
    have hH_ge : horSegVertLineHSProblem.optimum (max2SAT3ToHS a) ≤ H.length :=
      horSegVertLineHSProblem.optimum_le_value rfl hH
    change Nat.dist (satCount a.1.2 (recoverAssignmentRaw a.1 H)) (max2SAT3Problem.optimum a) ≤
      1 * Nat.dist H.length (horSegVertLineHSProblem.optimum (max2SAT3ToHS a))
    rw [one_mul, Nat.dist_eq_sub_of_le hsat_le, Nat.dist_eq_sub_of_le_right hH_ge]
    omega

/-- **Theorem `thm:apxhard` (Section 6)**: Any PTAS for Minimum Hitting Set on horizontal line
segments and vertical lines with a finite point set implies a PTAS for `Max-2SAT(3)`. -/
theorem horSegVertLine_ptas_implies_max2SAT3_ptas :
    horSegVertLineHSProblem.PTAS → max2SAT3Problem.PTAS :=
  horSegVertLine_lReduction.ptas

end Papers.arxiv_2605_14499
