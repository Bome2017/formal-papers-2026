module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Ergezer, "Witness-split +
   window-cardinality refinement for $r_3(N)$: Architecture, empirical results, and a structural
   hard pocket", arXiv:2606.04016, https://arxiv.org/abs/2606.04016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04016.Splitting

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Verified 43-witness, unit gap for $r_3(212)$, Problem `R3-212-UB`, and non-vacuity witnesses

This module formalizes the frontier `N = 212` results from Sections 1, 3.1, 4.6, 5.1, and 5.3 of
Mehmet Ergezer, *"Witness-split + window-cardinality refinement for $r_3(N)$: Architecture,
empirical results, and a structural hard pocket"* (`arXiv:2606.04016`), together with unconditional
non-degenerate joint-hypothesis witnesses for the general theorems in `Defs`, `Model`, and
`Splitting`.

## Main definitions

* `Papers.arxiv_2606_04016.witness43List`, `Papers.arxiv_2606_04016.witness43`: an explicit
  43-element 3-AP-free subset of `[1, 211] ⊆ [1, 212]` containing the dense middle cluster
  `{48, 67, 68, 70, 75, 76, 91}`.
* `Papers.arxiv_2606_04016.ProblemR3_212_UB`: formal statement of the open decision problem
  `Problem (R3-212-UB)` (§5.1): does there exist a 44-element 3-AP-free subset of `[1, 212]`?

## Main results

* `Papers.arxiv_2606_04016.threeAPFree_witness43`, `Papers.arxiv_2606_04016.r3_211_ge_43`,
  `Papers.arxiv_2606_04016.r3_212_ge_43`: kernel-verified unconditional lower bounds
  `43 ≤ r_3(211)` and `43 ≤ r_3(212)` (§1, §3.1, §4.6).
* `Papers.arxiv_2606_04016.r3_212_bounds` and `Papers.arxiv_2606_04016.r3_212_unit_gap`:
  unconditional sandwich `43 ≤ r_3(212) ≤ r_3(211) + 1` and unit gap `r_3(212) ∈ {43, 44}`
  assuming OEIS A003002 `r_3(211) = 43` (§1, §4.6, §5.1).
* `Papers.arxiv_2606_04016.endpoint_forcing_212`,
  `Papers.arxiv_2606_04016.problemR3_212_UB_iff_eq_44`,
  `Papers.arxiv_2606_04016.not_problemR3_212_UB_iff_eq_43`,
  `Papers.arxiv_2606_04016.problemR3_212_UB_iff_full_model`,
  `Papers.arxiv_2606_04016.r3_212_eq_43_of_refinementTree`: complete equivalence and
  minimum-viable proof requirements for `N = 212, K = 44` (§5.1, §5.3).
* `Papers.arxiv_2606_04016.nonvacuity_fullModel_feasible_5_4`,
  `Papers.arxiv_2606_04016.nonvacuity_refinementTree_infeasible_6_5`,
  `Papers.arxiv_2606_04016.nonvacuity_lrat_refutation_chunk`: unconditional non-degenerate
  intended-domain witnesses exercising the feasible full model, a closed refinement tree, and a
  kernel-checked LRAT certificate (`Cslib.Logic.PL.CNF.checkLRAT`).
-/

public section

namespace Papers.arxiv_2606_04016

open Finset Cslib.Logic.PL

/-! ### 1. Verified computable 3-AP-free checker for strictly sorted lists -/

/-- Computable strict-monotonicity check for a list of natural numbers. -/
private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma pairwise_lt_of_isStrictSorted :
    ∀ {l : List ℕ}, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_isStrictSorted h.2
    refine List.Pairwise.cons ?_ htail
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons htail hc')

/-- Membership check in a strictly sorted list (short-circuiting once past `x`). -/
private def sortedMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys =>
    if x < y then false
    else if x == y then true
    else sortedMem x ys

private lemma sortedMem_eq_true_of_mem {x : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → x ∈ l → sortedMem x l = true
  | [], _, hx => nomatch hx
  | y :: ys, hpw, hx => by
    simp only [sortedMem]
    have hhead : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hpw).1
    have htail : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hyx : y < x := hhead x hx'
      have hnotlt : ¬ (x < y) := not_lt.mpr hyx.le
      have hne : (x == y) = false := beq_false_of_ne (ne_of_gt hyx)
      simp only [hnotlt, ↓reduceIte, hne, Bool.false_eq_true]
      exact sortedMem_eq_true_of_mem htail hx'

/-- Pairwise midpoint check on a strictly sorted list (recursion depth bounded by `l.length`). -/
private def checkPairsSorted : List ℕ → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun c ↦ decide ((a + c) % 2 ≠ 0) || !sortedMem ((a + c) / 2) rest) &&
      checkPairsSorted rest

private lemma no_triple_of_checkPairsSorted :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → checkPairsSorted l = true →
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a < b → b < c → a + c ≠ 2 * b
  | [], _, _, _, ha, _, _, _, _, _, _, _ => nomatch ha
  | x :: xs, hpw, hchk, a, ha, b, hb, c, hc, hab, hbc, habc => by
    simp only [checkPairsSorted, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hchk
    have hhead : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
    have htail : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact lt_irrefl _ hab
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact lt_irrefl _ (lt_trans hab hbc)
        · rcases hchk.1 c hc' with hodd | hnotmem
          · exact hodd (by omega)
          · have hmid : (a + c) / 2 = b := by omega
            rw [hmid, sortedMem_eq_true_of_mem htail hb'] at hnotmem
            exact Bool.noConfusion hnotmem
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact lt_asymm (hhead a ha') hab
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact lt_asymm (hhead a ha') (lt_trans hab hbc)
        · exact no_triple_of_checkPairsSorted htail hchk.2 a ha' b hb' c hc' hab hbc habc

private lemma threeAPFree_of_sorted_and_checkPairsSorted {l : List ℕ}
    (hsort : isStrictSorted l = true)
    (hchk : checkPairsSorted l = true) :
    ThreeAPFree (l.toFinset : Set ℕ) := by
  have hpw := pairwise_lt_of_isStrictSorted hsort
  rw [threeAPFree_iff_no_ordered_triple]
  intro a ha b hb c hc hab hbc
  exact no_triple_of_checkPairsSorted hpw hchk a
    (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    b (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
    c (List.mem_toFinset.mp (Finset.mem_coe.mp hc)) hab hbc

/-! ### 2. Explicit 43-element lower-bound witness for $r_3(211)$ and $r_3(212)$ (§1, §3.1) -/

/-- An explicit strictly sorted 43-element 3-AP-free subset of `[1, 211] ⊆ [1, 212]`
(`main.tex:189-190`, `main.tex:535-539`), containing the dense middle cluster
`{48, 67, 68, 70, 75, 76, 91}` highlighted in §4.1–§4.2. -/
public def witness43List : List ℕ :=
  [3, 4, 9, 11, 12, 16, 22, 24, 25, 27, 31, 48, 52, 54, 55, 57, 63, 67, 68, 70, 75, 76, 91,
   142, 145, 150, 152, 156, 161, 164, 165, 168, 181, 182, 187, 189, 190, 195, 202, 204, 205,
   207, 211]

/-- The verified 43-element 3-AP-free finset witness inside `[1, 211] ⊆ [1, 212]`. -/
public def witness43 : Finset ℕ := witness43List.toFinset

private lemma witness43List_sorted : isStrictSorted witness43List = true := rfl

private lemma witness43List_checkPairs : checkPairsSorted witness43List = true := rfl

private lemma witness43List_bounds :
    witness43List.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 211)) = true := rfl

/-- `witness43` has exact cardinality `43`. -/
public theorem card_witness43 : #witness43 = 43 := by
  have hnd : witness43List.Nodup :=
    (pairwise_lt_of_isStrictSorted witness43List_sorted).imp fun h ↦ ne_of_lt h
  rw [witness43, List.toFinset_card_of_nodup hnd]
  rfl

/-- `witness43` is contained in `[1, 211]`. -/
public theorem witness43_subset_211 : witness43 ⊆ Finset.Icc 1 211 := by
  intro x hx
  have hxL : x ∈ witness43List := List.mem_toFinset.mp hx
  have hall := List.all_eq_true.mp witness43List_bounds x hxL
  simp only [decide_eq_true_eq] at hall
  exact Finset.mem_Icc.mpr hall

/-- `witness43` is contained in `[1, 212]`. -/
public theorem witness43_subset_212 : witness43 ⊆ Finset.Icc 1 212 := by
  intro x hx
  have h := Finset.mem_Icc.mp (witness43_subset_211 hx)
  exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩

/-- Kernel-verified 3-AP-freeness of `witness43` under standard Lean axioms (`main.tex:189-190`). -/
public theorem threeAPFree_witness43 : ThreeAPFree (witness43 : Set ℕ) :=
  threeAPFree_of_sorted_and_checkPairsSorted witness43List_sorted witness43List_checkPairs

/-- Unconditional lower bound `r_3(211) ≥ 43`. -/
public theorem r3_211_ge_43 : 43 ≤ rothNumberNat 211 :=
  (le_rothNumberNat_iff_exists_threeAPFree_Icc 211 43).mpr
    ⟨witness43, witness43_subset_211, threeAPFree_witness43, card_witness43⟩

/-- **Unconditional lower bound** `r_3(212) ≥ 43` (`main.tex:189-190`, `main.tex:535-539`,
`main.tex:1140`). -/
public theorem r3_212_ge_43 : 43 ≤ rothNumberNat 212 :=
  (le_rothNumberNat_iff_exists_threeAPFree_Icc 212 43).mpr
    ⟨witness43, witness43_subset_212, threeAPFree_witness43, card_witness43⟩

/-! ### 3. Unit-gap theorem, endpoint forcing at $N = 212$, and Problem `R3-212-UB` -/

/-- Unconditional bounds `43 ≤ r_3(212) ≤ r_3(211) + 1` (`main.tex:1140-1143`). -/
public theorem r3_212_bounds :
    43 ≤ rothNumberNat 212 ∧ rothNumberNat 212 ≤ rothNumberNat 211 + 1 := by
  refine ⟨r3_212_ge_43, ?_⟩
  have h := rothNumberNat_le_pred_add_one (N := 212) (by omega)
  rwa [show 212 - 1 = 211 by rfl] at h

/-- **Unit-gap theorem** (`main.tex:154`, `main.tex:1140-1143`, `main.tex:1174`):
combining our verified lower bound `r_3(212) ≥ 43` with Cariboni's OEIS A003002 value
`r_3(211) = 43` pins `r_3(212) ∈ {43, 44}`. -/
public theorem r3_212_unit_gap (h211 : rothNumberNat 211 = 43) :
    rothNumberNat 212 = 43 ∨ rothNumberNat 212 = 44 := by
  have ⟨hlo, hhi⟩ := r3_212_bounds
  rw [h211] at hhi
  omega

/-- **Endpoint forcing for `N = 212, K = 44`** (`main.tex:191-194`, `main.tex:341-348`,
`main.tex:1165-1168`): assuming `r_3(211) = 43`, any 44-element 3-AP-free subset of `[1, 212]`
must contain both endpoints `1` and `212`. -/
public theorem endpoint_forcing_212 (h211 : rothNumberNat 211 = 43) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 212) (hfree : ThreeAPFree (A : Set ℕ)) (hcard : #A = 44) :
    1 ∈ A ∧ 212 ∈ A :=
  endpoint_forcing (N := 212) (K := 44) (by omega)
    (by rw [show 212 - 1 = 211 by rfl, h211]; omega) hA hfree hcard

/-- **Problem (`R3-212-UB`)** (`main.tex:1163-1174`): existence of a 44-element 3-AP-free subset
of `[1, 212]`. -/
public def ProblemR3_212_UB : Prop :=
  ∃ A ⊆ Finset.Icc 1 212, ThreeAPFree (A : Set ℕ) ∧ #A = 44

/-- Assuming `r_3(211) = 43`, `ProblemR3_212_UB` holds iff `r_3(212) = 44` (`main.tex:1174`). -/
public theorem problemR3_212_UB_iff_eq_44 (h211 : rothNumberNat 211 = 43) :
    ProblemR3_212_UB ↔ rothNumberNat 212 = 44 := by
  rw [ProblemR3_212_UB, ← le_rothNumberNat_iff_exists_threeAPFree_Icc]
  have hgap := r3_212_unit_gap h211
  omega

/-- Assuming `r_3(211) = 43`, infeasibility of `ProblemR3_212_UB` is equivalent to
`r_3(212) = 43` (`main.tex:1174`). -/
public theorem not_problemR3_212_UB_iff_eq_43 (h211 : rothNumberNat 211 = 43) :
    ¬ ProblemR3_212_UB ↔ rothNumberNat 212 = 43 := by
  rw [problemR3_212_UB_iff_eq_44 h211]
  have hgap := r3_212_unit_gap h211
  omega

/-- Assuming `r_3(211) = 43`, `ProblemR3_212_UB` is equivalent to feasibility of the full
endpoint-forced, window-bounded, lex-symmetry-broken decision-form model (`main.tex:1168-1171`). -/
public theorem problemR3_212_UB_iff_full_model (h211 : rothNumberNat 211 = 43) :
    ProblemR3_212_UB ↔ ∃ x, SatisfiesFullModel 212 44 x := by
  rw [ProblemR3_212_UB, ← le_rothNumberNat_iff_exists_threeAPFree_Icc,
    satisfiesFullModel_feasible_iff (N := 212) (K := 44) (by omega)
      (by rw [show 212 - 1 = 211 by rfl, h211]; omega)]

/-- **Minimum-viable proof certification for `r_3(212) = 43`** (`main.tex:1243-1265`):
assuming `r_3(211) = 43`, closing all leaves of any recursive refinement tree rooted at the
endpoint-forced chunk `⟨{1, 212}, ∅⟩` certifies `r_3(212) = 43`. -/
public theorem r3_212_eq_43_of_refinementTree (h211 : rothNumberNat 211 = 43)
    (t : RefinementTree ⟨{1, 212}, ∅⟩)
    (hclosed : t.AllLeavesInfeasible 212 44) :
    rothNumberNat 212 = 43 := by
  have hle : rothNumberNat 212 ≤ 43 :=
    rothNumberNat_le_pred_of_refinementTree (N := 212) (K := 44) (by omega) (by omega)
      (by rw [show 212 - 1 = 211 by rfl, h211]; omega) t hclosed
  have hge := r3_212_ge_43
  omega

/-- **Single-layer sweep certification for `r_3(212) = 43`** (`main.tex:1249-1251`):
closing every surviving AP-pruned chunk of any split prefix `P ⊆ [1, 212]` over `⟨{1, 212}, ∅⟩`
certifies `r_3(212) = 43`. -/
public theorem r3_212_eq_43_of_depth_sweep (h211 : rothNumberNat 211 = 43)
    {P : List ℕ} (hP : ∀ v ∈ P, v ∈ Finset.Icc 1 212)
    (hsweep : ∀ cid ∈ survivingChunkIds ⟨{1, 212}, ∅⟩ P,
      ¬ (chunkFromId ⟨{1, 212}, ∅⟩ P cid).Feasible 212 44) :
    rothNumberNat 212 = 43 :=
  r3_212_eq_43_of_refinementTree h211
    (RefinementTree.split ⟨{1, 212}, ∅⟩ P fun _ _ ↦ RefinementTree.leaf _)
    ((RefinementTree.allLeavesInfeasible_split 212 44 _ _ _).mpr
      ⟨hP, fun cid hcid ↦ (RefinementTree.allLeavesInfeasible_leaf 212 44 _).mpr
        (hsweep cid hcid)⟩)

/-! ### 4. Unconditional non-degenerate intended-domain joint witnesses -/

/-- Unconditional non-degenerate feasible joint-hypothesis witness (`N = 5, K = 4`):
`r_3(4) = 3 = 4 - 1`, and `{1, 2, 4, 5} ⊆ [1, 5]` satisfies the full CP-SAT model
(decision-form 3-AP + cardinality, endpoint forcing `{1, 5}`, active window bounds, and lex
reflection symmetry breaking). -/
public theorem nonvacuity_fullModel_feasible_5_4 :
    1 ≤ 5 ∧ rothNumberNat (5 - 1) = 4 - 1 ∧
      SatisfiesFullModel 5 4 (charAssign {1, 2, 4, 5}) := by
  have hsub : ({1, 2, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 5 := by decide
  have hfree : ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) := by
    rw [threeAPFree_iff_no_ordered_triple]
    intro a ha b hb c hc hab hbc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    omega
  have hcard : #({1, 2, 4, 5} : Finset ℕ) = 4 := by decide
  have hsup : supportOn 5 (charAssign {1, 2, 4, 5}) = {1, 2, 4, 5} :=
    supportOn_charAssign hsub
  refine ⟨by omega, by rw [show 5 - 1 = 4 by rfl, rothNumberNat_four],
    (satisfiesFullModel_iff 5 4 _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [satisfies_endpointForcedModel_iff (by omega), hsup]
    exact ⟨hfree, hcard, by decide, by decide⟩
  · exact satisfiesWindowBounds_of_threeAPFree (by rwa [hsup])
  · refine lexSymBreak_of_reflect_eq fun i ↦ ?_
    rw [Bool.eq_iff_iff, charAssign_eq_true, charAssign_eq_true]
    fin_cases i <;> decide

/-- Unconditional non-degenerate infeasible refinement-tree witness (`N = 6, K = 5`):
`r_3(5) = 4 = 5 - 1`, and splitting the endpoint-forced root chunk `⟨{1, 6}, ∅⟩` on `[2, 3, 4, 5]`
yields a closed `RefinementTree` certifying `r_3(6) ≤ 4` via
`rothNumberNat_le_pred_of_refinementTree`. -/
public theorem nonvacuity_refinementTree_infeasible_6_5 :
    ∃ t : RefinementTree ⟨{1, 6}, ∅⟩,
      1 ≤ 6 ∧ 1 ≤ 5 ∧ rothNumberNat (6 - 1) = 5 - 1 ∧
        t.AllLeavesInfeasible 6 5 ∧ rothNumberNat 6 ≤ 4 := by
  let P : List ℕ := [2, 3, 4, 5]
  let t : RefinementTree ⟨{1, 6}, ∅⟩ :=
    RefinementTree.split ⟨{1, 6}, ∅⟩ P fun _ _ ↦ RefinementTree.leaf _
  have hP : ∀ v ∈ P, v ∈ Finset.Icc 1 6 := by
    intro v hv
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hleaves : ∀ cid ∈ survivingChunkIds ⟨{1, 6}, ∅⟩ P,
      ¬ (chunkFromId ⟨{1, 6}, ∅⟩ P cid).Feasible 6 5 := by
    intro cid _ hfeas
    obtain ⟨x, hmod, -⟩ := (Chunk.feasible_iff 6 5 _).mp hfeas
    have hle5 : 5 ≤ rothNumberNat 6 :=
      (decisionForm_feasible_iff_le_rothNumberNat 6 5).mp ⟨x, hmod⟩
    rw [rothNumberNat_six] at hle5
    omega
  have hclosed : t.AllLeavesInfeasible 6 5 :=
    (RefinementTree.allLeavesInfeasible_split 6 5 _ _ _).mpr
      ⟨hP, fun cid hcid ↦ (RefinementTree.allLeavesInfeasible_leaf 6 5 _).mpr
        (hleaves cid hcid)⟩
  have hprev : rothNumberNat (6 - 1) = 5 - 1 := by
    rw [show 6 - 1 = 5 by rfl, rothNumberNat_five]
  have hcert : rothNumberNat 6 ≤ 4 :=
    rothNumberNat_le_pred_of_refinementTree (N := 6) (K := 5) (by omega) (by omega)
      (by omega) t hclosed
  exact ⟨t, by omega, by omega, hprev, hclosed, hcert⟩

/-- Unconditional kernel-checked LRAT certificate witness (`Cslib.Logic.PL.CNF.checkLRAT`):
for the chunk `⟨{1, 2, 3}, ∅⟩` on `N = 6`, an explicit 1-step LRAT proof refutes its CNF encoding
and proves infeasibility via `infeasible_of_sound_cnf_checkLRAT`. -/
public theorem nonvacuity_lrat_refutation_chunk :
    let φ : CNF ℕ := [(1, true)] :: [(2, true)] :: [(3, true)] :: threeAPCNF 6
    let cert : Array Std.Tactic.BVDecide.LRAT.IntAction := #[.addEmpty 100 #[1, 2, 3, 4]]
    CNF.checkLRAT φ cert = true ∧ ¬ (Chunk.mk {1, 2, 3} ∅).Feasible 6 4 := by
  dsimp only
  have hcheck :
      CNF.checkLRAT ([(1, true)] :: [(2, true)] :: [(3, true)] :: threeAPCNF 6)
        #[.addEmpty 100 #[1, 2, 3, 4]] = true := rfl
  refine ⟨hcheck, ?_⟩
  rw [Chunk.feasible_iff]
  refine infeasible_of_sound_cnf_checkLRAT (P := fun x ↦
    SatisfiesPB (decisionFormModel 6 4) x ∧ (Chunk.mk {1, 2, 3} ∅).Satisfies x) ?_ _ hcheck
  rintro x ⟨hmod, hsat⟩
  obtain ⟨hin, -⟩ := (Chunk.satisfies_iff _ x).mp hsat
  obtain ⟨hfree, -⟩ := (satisfies_decisionFormModel_iff 6 4 x).mp hmod
  have h1 : x 1 = true := hin 1 (by decide)
  have h2 : x 2 = true := hin 2 (by decide)
  have h3 : x 3 = true := hin 3 (by decide)
  simp only [CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1, h2, h3, (eval_threeAPCNF_iff 6 x).mpr hfree⟩

end Papers.arxiv_2606_04016
