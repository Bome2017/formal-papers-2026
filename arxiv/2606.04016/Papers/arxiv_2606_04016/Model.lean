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

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.LRAT
public import CslibFrontier.Logics.Propositional.PseudoBoolean
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2606_04016.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decision-form CP-SAT / pseudo-Boolean model, window bounds, CNF, and Tseitin redundancy

This module formalizes the constraint models and mathematical equivalences from Sections 2.1, 2.3,
3.2, 4.3, 4.4, 5.3, and 5.4 of Mehmet Ergezer, *"Witness-split + window-cardinality refinement for
$r_3(N)$: Architecture, empirical results, and a structural hard pocket"* (`arXiv:2606.04016`),
reusing `Cslib.Logic.PL.PBConstr` (`CslibFrontier.Logics.Propositional.PseudoBoolean`) and
`Cslib.Logic.PL.CNF` / `Cslib.Logic.PL.CNF.checkLRAT`
(`CslibFrontier.Logics.Propositional.CNF.LRAT`).

## Main definitions

* `Papers.arxiv_2606_04016.threeAPPBConstr`, `Papers.arxiv_2606_04016.cardGePBConstr`,
  `Papers.arxiv_2606_04016.cardLePBConstr`, `Papers.arxiv_2606_04016.windowPBConstr`,
  `Papers.arxiv_2606_04016.pinInPBConstr`, `Papers.arxiv_2606_04016.pinOutPBConstr`:
  canonical `Cslib.Logic.PL.PBConstr` encodings of 3-AP triple inequalities, cardinality bounds,
  OEIS window-cardinality inequalities, and variable pins.
* `Papers.arxiv_2606_04016.ineqFormModel`, `Papers.arxiv_2606_04016.decisionFormModel`,
  `Papers.arxiv_2606_04016.endpointForcedModel`, `Papers.arxiv_2606_04016.SatisfiesFullModel`:
  the inequality-form, decision-form, endpoint-forced, and full (window + lex) models.
* `Papers.arxiv_2606_04016.activeWindows`: the active window-cardinality family
  `{(L, a) : 1 ≤ L ≤ N - 1, r_3(L) < min(L, K), 1 ≤ a ≤ N - L + 1}`.
* `Papers.arxiv_2606_04016.SatisfiesThreeAPLP`: rational LP relaxation of the 3-AP triple
  inequalities on `[0, 1]^N`.
* `Papers.arxiv_2606_04016.threeAPCNF`, `Papers.arxiv_2606_04016.pairAndTseitinCNF`,
  `Papers.arxiv_2606_04016.SatisfiesPairAndTseitin`: CNF and pair-AND Tseitin encodings.

## Main results

* `Papers.arxiv_2606_04016.decisionForm_iff_ineqForm` and
  `Papers.arxiv_2606_04016.rothNumberNat_le_pred_iff_decisionForm_infeasible`: decision-form vs.
  inequality-form equisatisfiability and upper-bound characterization (§2.1).
* `Papers.arxiv_2606_04016.satisfiesFullModel_feasible_iff`: soundness and completeness of
  combining decision-form, endpoint forcing, window-cardinality inequalities, and lex reflection
  symmetry breaking (§2.1, §2.3).
* `Papers.arxiv_2606_04016.window_cardinality_bound` and
  `Papers.arxiv_2606_04016.card_activeWindows`: validity and exact count `(N - 1)(N - 2)/2 - 1`
  of window-cardinality inequalities (`22,154` at `N = 212, K = 44`, §2.3, §3.2).
* `Papers.arxiv_2606_04016.window_not_implied_by_threeAP_lp`: proof that window-cardinality
  inequalities are strictly stronger than the LP relaxation of 3-AP triples alone (§2.3).
* `Papers.arxiv_2606_04016.pairAndTseitin_iff_threeAPFree`: mathematical redundancy of the
  targeted pair-AND Tseitin encoding (§4.4).
* `Papers.arxiv_2606_04016.infeasible_of_sound_cnf_checkLRAT`: LRAT certificate soundness bridge
  to `Cslib.Logic.PL.CNF.checkLRAT` (§4.3, §5.3).
-/

public section

namespace Papers.arxiv_2606_04016

open Finset Cslib.Logic.PL

/-! ### 1. Computable 3-AP triple enumeration and pseudo-Boolean constraint primitives -/

/-- Computable duplicate-free enumeration of all 3-AP triples `(a, b, c)` in `[1, N]`
with `1 ≤ a < b < c ≤ N` and `a + c = 2 * b`. -/
@[expose]
public def threeAPTriplesList (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 N).flatMap fun a ↦
    (List.range' 1 ((N - a) / 2)).map fun d ↦ (a, a + d, a + 2 * d)

/-- Membership in `threeAPTriplesList N` coincides with membership in `threeAPTriples N`. -/
public theorem mem_threeAPTriplesList {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ threeAPTriplesList N ↔ t ∈ threeAPTriples N := by
  rcases t with ⟨a, b, c⟩
  simp only [threeAPTriplesList, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    mem_threeAPTriples, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ⟨ha1, haN⟩, d, ⟨hd1, hdN⟩, rfl, rfl, rfl⟩
    refine ⟨ha1, by omega, by omega, by omega, by omega⟩
  · rintro ⟨ha1, hab, hbc, hcN, habc⟩
    refine ⟨a, ⟨ha1, by omega⟩, b - a, ⟨by omega, by omega⟩, rfl, by omega, by omega⟩

/-- `threeAPTriplesList N` has no duplicate entries. -/
public theorem nodup_threeAPTriplesList (N : ℕ) : (threeAPTriplesList N).Nodup := by
  rw [threeAPTriplesList, List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun d₁ d₂ h ↦ ?_) List.nodup_range'
    simp only [Prod.mk.injEq] at h
    omega
  · refine List.Pairwise.imp (fun {a₁ a₂} hne ↦ ?_) List.nodup_range'
    intro t ht₁ ht₂
    simp only [List.mem_map] at ht₁ ht₂
    obtain ⟨d₁, _, rfl⟩ := ht₁
    obtain ⟨d₂, _, hEq⟩ := ht₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- The length of `threeAPTriplesList N` equals `#(threeAPTriples N) = (N - 1) ^ 2 / 4`. -/
public theorem length_threeAPTriplesList (N : ℕ) :
    (threeAPTriplesList N).length = (N - 1) ^ 2 / 4 := by
  have hEq : (threeAPTriplesList N).toFinset = threeAPTriples N := by
    ext t
    simp only [List.mem_toFinset, mem_threeAPTriplesList]
  rw [← List.toFinset_card_of_nodup (nodup_threeAPTriplesList N), hEq, card_threeAPTriples]

/-- Satisfaction of a list of pseudo-Boolean constraints (`Cslib.Logic.PL.PBConstr`). -/
public def SatisfiesPB (F : List PBConstr) (x : ℕ → Bool) : Prop :=
  ∀ c ∈ F, c.Holds x

/-- Helper: `PBConstr.lhs` of unit-weight positive literals over a list `xs`. -/
private lemma lhs_map_pos (x : ℕ → Bool) (xs : List ℕ) :
    PBConstr.lhs x (xs.map fun i ↦ (1, (i, true))) = (xs.map fun i ↦ (x i).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, PBConstr.lhs_cons, List.sum_cons, ih, PBConstr.termVal,
      Literal.eval_mk, one_mul]
    cases x i <;> rfl

/-- Helper: `PBConstr.lhs` of unit-weight negative literals over a list `xs` sums with the
positive count to `xs.length`. -/
private lemma lhs_map_neg_add_pos (x : ℕ → Bool) (xs : List ℕ) :
    PBConstr.lhs x (xs.map fun i ↦ (1, (i, false))) + (xs.map fun i ↦ (x i).toNat).sum =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, PBConstr.lhs_cons, List.sum_cons, List.length_cons,
      PBConstr.termVal, Literal.eval_mk, one_mul]
    cases x i <;> simp <;> omega

/-- Helper: sum over `List.range' a L` equals the Finset sum over `Finset.Ico a (a + L)`. -/
private lemma list_sum_range'_eq_finset_sum_Ico (f : ℕ → ℕ) (a L : ℕ) :
    ((List.range' a L).map f).sum = ∑ i ∈ Finset.Ico a (a + L), f i := by
  have hto : (List.range' a L).toFinset = Finset.Ico a (a + L) := by
    ext i
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico]
  rw [← hto, List.sum_toFinset _ List.nodup_range']

/-- Helper: sum over `List.range' 1 N` equals the Finset sum over `Finset.Icc 1 N`. -/
private lemma list_sum_range'_one_eq_finset_sum_Icc (f : ℕ → ℕ) (N : ℕ) :
    ((List.range' 1 N).map f).sum = ∑ i ∈ Finset.Icc 1 N, f i := by
  rw [list_sum_range'_eq_finset_sum_Ico]
  congr 1
  ext i
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Pseudo-Boolean constraint encoding `x_a + x_b + x_c ≤ 2` as `¬x_a + ¬x_b + ¬x_c ≥ 1`
(`main.tex:308`). -/
public def threeAPPBConstr (a b c : ℕ) : PBConstr :=
  ⟨[(1, (a, false)), (1, (b, false)), (1, (c, false))], 1⟩

/-- Exact arithmetic semantics of `threeAPPBConstr`: `x_a + x_b + x_c ≤ 2`. -/
public theorem holds_threeAPPBConstr_iff (x : ℕ → Bool) (a b c : ℕ) :
    (threeAPPBConstr a b c).Holds x ↔ (x a).toNat + (x b).toNat + (x c).toNat ≤ 2 := by
  simp only [PBConstr.Holds, threeAPPBConstr, PBConstr.lhs_cons, PBConstr.lhs_nil,
    PBConstr.termVal, Literal.eval_mk, one_mul, add_zero]
  cases x a <;> cases x b <;> cases x c <;> decide

/-- Pseudo-Boolean constraint encoding `∑_{i ∈ xs} x_i ≥ bound`. -/
public def listSumAtLeastPB (xs : List ℕ) (bound : ℕ) : PBConstr :=
  ⟨xs.map fun i ↦ (1, (i, true)), bound⟩

/-- Pseudo-Boolean constraint encoding `∑_{i ∈ xs} x_i ≤ bound` via `∑ ¬x_i ≥ xs.length - bound`. -/
public def listSumAtMostPB (xs : List ℕ) (bound : ℕ) : PBConstr :=
  ⟨xs.map fun i ↦ (1, (i, false)), xs.length - bound⟩

/-- Exact semantics of `listSumAtLeastPB`. -/
public theorem holds_listSumAtLeastPB_iff (x : ℕ → Bool) (xs : List ℕ) (bound : ℕ) :
    (listSumAtLeastPB xs bound).Holds x ↔ bound ≤ (xs.map fun i ↦ (x i).toNat).sum := by
  simp only [PBConstr.Holds, listSumAtLeastPB, lhs_map_pos]

/-- Exact semantics of `listSumAtMostPB`. -/
public theorem holds_listSumAtMostPB_iff (x : ℕ → Bool) (xs : List ℕ) (bound : ℕ) :
    (listSumAtMostPB xs bound).Holds x ↔ (xs.map fun i ↦ (x i).toNat).sum ≤ bound := by
  simp only [PBConstr.Holds, listSumAtMostPB]
  have h := lhs_map_neg_add_pos x xs
  omega

/-- Lower cardinality constraint `∑_{i ∈ [1, N]} x_i ≥ K` (`main.tex:309`). -/
public def cardGePBConstr (N K : ℕ) : PBConstr :=
  listSumAtLeastPB (List.range' 1 N) K

/-- Upper cardinality constraint `∑_{i ∈ [1, N]} x_i ≤ K` (paired with `cardGePBConstr` for
decision-form equality `∑_{i ∈ [1, N]} x_i = K`, `main.tex:316`). -/
public def cardLePBConstr (N K : ℕ) : PBConstr :=
  listSumAtMostPB (List.range' 1 N) K

/-- Window-cardinality inequality `∑_{i ∈ [a, a + L - 1]} x_i ≤ r_3(L)` (`main.tex:400`). -/
public def windowPBConstr (a L : ℕ) : PBConstr :=
  listSumAtMostPB (List.range' a L) (rothNumberNat L)

/-- Unit pseudo-Boolean constraint pinning variable `v` IN (`x_v = 1`). -/
public def pinInPBConstr (v : ℕ) : PBConstr :=
  ⟨[(1, (v, true))], 1⟩

/-- Unit pseudo-Boolean constraint pinning variable `v` OUT (`x_v = 0`). -/
public def pinOutPBConstr (v : ℕ) : PBConstr :=
  ⟨[(1, (v, false))], 1⟩

/-- Semantics of `cardGePBConstr N K`: `K ≤ #(supportOn N x)`. -/
public theorem holds_cardGePBConstr_iff (x : ℕ → Bool) (N K : ℕ) :
    (cardGePBConstr N K).Holds x ↔ K ≤ #(supportOn N x) := by
  rw [cardGePBConstr, holds_listSumAtLeastPB_iff, list_sum_range'_one_eq_finset_sum_Icc,
    ← card_supportOn_eq_sum_toNat]

/-- Semantics of `cardLePBConstr N K`: `#(supportOn N x) ≤ K`. -/
public theorem holds_cardLePBConstr_iff (x : ℕ → Bool) (N K : ℕ) :
    (cardLePBConstr N K).Holds x ↔ #(supportOn N x) ≤ K := by
  rw [cardLePBConstr, holds_listSumAtMostPB_iff, list_sum_range'_one_eq_finset_sum_Icc,
    ← card_supportOn_eq_sum_toNat]

/-- Semantics of `windowPBConstr a L`: `∑_{i ∈ [a, a + L)} x_i ≤ r_3(L)`. -/
public theorem holds_windowPBConstr_iff (x : ℕ → Bool) (a L : ℕ) :
    (windowPBConstr a L).Holds x ↔
      (∑ i ∈ Finset.Ico a (a + L), (x i).toNat) ≤ rothNumberNat L := by
  rw [windowPBConstr, holds_listSumAtMostPB_iff, list_sum_range'_eq_finset_sum_Ico]

/-- Semantics of `pinInPBConstr v`: `x v = true`. -/
public theorem holds_pinInPBConstr_iff (x : ℕ → Bool) (v : ℕ) :
    (pinInPBConstr v).Holds x ↔ x v = true := by
  simp only [PBConstr.Holds, pinInPBConstr, PBConstr.lhs_cons, PBConstr.lhs_nil,
    PBConstr.termVal, Literal.eval_mk, one_mul, add_zero]
  cases x v <;> decide

/-- Semantics of `pinOutPBConstr v`: `x v = false`. -/
public theorem holds_pinOutPBConstr_iff (x : ℕ → Bool) (v : ℕ) :
    (pinOutPBConstr v).Holds x ↔ x v = false := by
  simp only [PBConstr.Holds, pinOutPBConstr, PBConstr.lhs_cons, PBConstr.lhs_nil,
    PBConstr.termVal, Literal.eval_mk, one_mul, add_zero]
  cases x v <;> decide

/-! ### 2. Inequality-form and decision-form models (§2.1) -/

/-- The inequality-form CP-SAT / pseudo-Boolean model: 3-AP triple inequalities plus
`∑_{i ∈ [1, N]} x_i ≥ K` (`main.tex:307-310`). -/
public def ineqFormModel (N K : ℕ) : List PBConstr :=
  cardGePBConstr N K :: (threeAPTriplesList N).map (fun t ↦ threeAPPBConstr t.1 t.2.1 t.2.2)

/-- The decision-form CP-SAT / pseudo-Boolean model: 3-AP triple inequalities plus
`∑_{i ∈ [1, N]} x_i = K` (`main.tex:312-317`). -/
public def decisionFormModel (N K : ℕ) : List PBConstr :=
  cardLePBConstr N K :: ineqFormModel N K

/-- The endpoint-forced decision-form model adding `x_1 = x_N = 1` (`main.tex:341-348`). -/
public def endpointForcedModel (N K : ℕ) : List PBConstr :=
  pinInPBConstr 1 :: pinInPBConstr N :: decisionFormModel N K

/-- Exact semantic characterization of `ineqFormModel N K`. -/
public theorem satisfies_ineqFormModel_iff (N K : ℕ) (x : ℕ → Bool) :
    SatisfiesPB (ineqFormModel N K) x ↔
      ThreeAPFree (supportOn N x : Set ℕ) ∧ K ≤ #(supportOn N x) := by
  simp only [SatisfiesPB, ineqFormModel, List.mem_cons, List.mem_map, forall_eq_or_imp,
    holds_cardGePBConstr_iff, threeAPFree_supportOn_iff]
  constructor
  · rintro ⟨hcard, htri⟩
    refine ⟨fun t ht ↦ ?_, hcard⟩
    exact (holds_threeAPPBConstr_iff x t.1 t.2.1 t.2.2).mp
      (htri _ ⟨t, mem_threeAPTriplesList.mpr ht, rfl⟩)
  · rintro ⟨hfree, hcard⟩
    refine ⟨hcard, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (holds_threeAPPBConstr_iff x t.1 t.2.1 t.2.2).mpr
      (hfree t (mem_threeAPTriplesList.mp ht))

/-- Exact semantic characterization of `decisionFormModel N K`. -/
public theorem satisfies_decisionFormModel_iff (N K : ℕ) (x : ℕ → Bool) :
    SatisfiesPB (decisionFormModel N K) x ↔
      ThreeAPFree (supportOn N x : Set ℕ) ∧ #(supportOn N x) = K := by
  simp only [SatisfiesPB, decisionFormModel, List.mem_cons, forall_eq_or_imp,
    holds_cardLePBConstr_iff]
  change ( #(supportOn N x) ≤ K ∧ SatisfiesPB (ineqFormModel N K) x ) ↔ _
  rw [satisfies_ineqFormModel_iff]
  constructor
  · rintro ⟨hle, hfree, hge⟩
    exact ⟨hfree, le_antisymm hle hge⟩
  · rintro ⟨hfree, heq⟩
    exact ⟨heq.le, hfree, heq.ge⟩

/-- Exact semantic characterization of `endpointForcedModel N K` (for `1 ≤ N`). -/
public theorem satisfies_endpointForcedModel_iff {N K : ℕ} (hN : 1 ≤ N) (x : ℕ → Bool) :
    SatisfiesPB (endpointForcedModel N K) x ↔
      ThreeAPFree (supportOn N x : Set ℕ) ∧ #(supportOn N x) = K ∧
        1 ∈ supportOn N x ∧ N ∈ supportOn N x := by
  simp only [SatisfiesPB, endpointForcedModel, List.mem_cons, forall_eq_or_imp,
    holds_pinInPBConstr_iff]
  change (x 1 = true ∧ x N = true ∧ SatisfiesPB (decisionFormModel N K) x) ↔ _
  rw [satisfies_decisionFormModel_iff, mem_supportOn, mem_supportOn]
  constructor
  · rintro ⟨h1, hN', hfree, hcard⟩
    exact ⟨hfree, hcard, ⟨le_rfl, hN, h1⟩, ⟨hN, le_rfl, hN'⟩⟩
  · rintro ⟨hfree, hcard, ⟨_, _, h1⟩, ⟨_, _, hN'⟩⟩
    exact ⟨h1, hN', hfree, hcard⟩

/-- Feasibility of `decisionFormModel N K` is equivalent to `K ≤ r_3(N)`. -/
public theorem decisionForm_feasible_iff_le_rothNumberNat (N K : ℕ) :
    (∃ x, SatisfiesPB (decisionFormModel N K) x) ↔ K ≤ rothNumberNat N := by
  rw [le_rothNumberNat_iff_exists_threeAPFree_Icc]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hfree, hcard⟩ := (satisfies_decisionFormModel_iff N K x).mp hx
    exact ⟨supportOn N x, supportOn_subset N x, hfree, hcard⟩
  · rintro ⟨A, hAsub, hfree, hcard⟩
    refine ⟨charAssign A, (satisfies_decisionFormModel_iff N K _).mpr ?_⟩
    rw [supportOn_charAssign hAsub]
    exact ⟨hfree, hcard⟩

/-- Feasibility of `ineqFormModel N K` is equivalent to `K ≤ r_3(N)`. -/
public theorem ineqForm_feasible_iff_le_rothNumberNat (N K : ℕ) :
    (∃ x, SatisfiesPB (ineqFormModel N K) x) ↔ K ≤ rothNumberNat N := by
  rw [le_rothNumberNat_iff_exists_threeAPFree_Icc_ge]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hfree, hcard⟩ := (satisfies_ineqFormModel_iff N K x).mp hx
    exact ⟨supportOn N x, supportOn_subset N x, hfree, hcard⟩
  · rintro ⟨A, hAsub, hfree, hcard⟩
    refine ⟨charAssign A, (satisfies_ineqFormModel_iff N K _).mpr ?_⟩
    rw [supportOn_charAssign hAsub]
    exact ⟨hfree, hcard⟩

/-- **Decision-form vs. inequality-form equisatisfiability** (`main.tex:312-326`). -/
public theorem decisionForm_iff_ineqForm (N K : ℕ) :
    (∃ x, SatisfiesPB (decisionFormModel N K) x) ↔ (∃ x, SatisfiesPB (ineqFormModel N K) x) := by
  rw [decisionForm_feasible_iff_le_rothNumberNat, ineqForm_feasible_iff_le_rothNumberNat]

/-- **Upper-bound certificate equivalence** (`main.tex:325-326`): for `K ≥ 1`, `r_3(N) ≤ K - 1`
holds iff the decision-form model for `(N, K)` is infeasible. -/
public theorem rothNumberNat_le_pred_iff_decisionForm_infeasible {N K : ℕ} (hK : 1 ≤ K) :
    rothNumberNat N ≤ K - 1 ↔ ¬ ∃ x, SatisfiesPB (decisionFormModel N K) x := by
  rw [decisionForm_feasible_iff_le_rothNumberNat]
  omega

/-! ### 3. Window-cardinality pruning and exact inequality count (§2.3, §3.2, §5.3) -/

/-- **Window-cardinality bound** (`main.tex:396-407`): for any 3-AP-free set `A` and any
length-`L` interval `[a, a + L)`, `#(A ∩ [a, a + L)) ≤ r_3(L)`, independently of `a`. -/
public theorem window_cardinality_bound {A : Finset ℕ} (hfree : ThreeAPFree (A : Set ℕ))
    (a L : ℕ) :
    #(A ∩ Finset.Ico a (a + L)) ≤ rothNumberNat L := by
  have hsub : ThreeAPFree ((A ∩ Finset.Ico a (a + L) : Finset ℕ) : Set ℕ) :=
    hfree.mono (by exact_mod_cast Finset.inter_subset_left)
  have hle := hsub.le_addRothNumber (Finset.inter_subset_right : A ∩ Finset.Ico a (a + L) ⊆ _)
  rw [addRothNumber_Ico] at hle
  simpa only [Nat.add_sub_cancel_left] using hle

/-- Closed-interval form of the window-cardinality bound for `L ≥ 1`:
`#(A ∩ [a, a + L - 1]) ≤ r_3(L)` (`main.tex:400`). -/
public theorem window_cardinality_bound_Icc {A : Finset ℕ} (hfree : ThreeAPFree (A : Set ℕ))
    {a L : ℕ} (hL : 1 ≤ L) :
    #(A ∩ Finset.Icc a (a + L - 1)) ≤ rothNumberNat L := by
  have hEq : Finset.Icc a (a + L - 1) = Finset.Ico a (a + L) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hEq]
  exact window_cardinality_bound hfree a L

/-- Every assignment with 3-AP-free support on `[1, N]` satisfies every window-cardinality
pseudo-Boolean constraint inside `[1, N]` (`main.tex:396-407`). -/
public theorem holds_windowPBConstr_of_threeAPFree {N a L : ℕ} {x : ℕ → Bool}
    (ha : 1 ≤ a) (haN : a + L ≤ N + 1) (hfree : ThreeAPFree (supportOn N x : Set ℕ)) :
    (windowPBConstr a L).Holds x := by
  rw [holds_windowPBConstr_iff]
  have hsub : Finset.Ico a (a + L) ⊆ Finset.Icc 1 N := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
    omega
  rw [← card_supportOn_inter_eq_sum_toNat hsub x]
  exact window_cardinality_bound hfree a L

/-- The active window family `{(L, a) : 1 ≤ L ≤ N - 1, r_3(L) < min(L, K), 1 ≤ a ≤ N - L + 1}`
(`main.tex:410-413`, `main.tex:688-690`). -/
public def activeWindows (N K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (N - 1)).filter (fun L ↦ rothNumberNat L < min L K)).biUnion fun L ↦
    (Finset.Icc 1 (N - L + 1)).image (fun a ↦ (L, a))

/-- Membership characterization for `activeWindows N K`. -/
public theorem mem_activeWindows {N K : ℕ} {p : ℕ × ℕ} :
    p ∈ activeWindows N K ↔
      1 ≤ p.1 ∧ p.1 ≤ N - 1 ∧ rothNumberNat p.1 < min p.1 K ∧
        1 ≤ p.2 ∧ p.2 ≤ N - p.1 + 1 := by
  rcases p with ⟨L, a⟩
  simp only [activeWindows, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨L', ⟨⟨hL1, hLN⟩, hlt⟩, a', ⟨ha1, haN⟩, rfl, rfl⟩
    exact ⟨hL1, hLN, hlt, ha1, haN⟩
  · rintro ⟨hL1, hLN, hlt, ha1, haN⟩
    exact ⟨L, ⟨⟨hL1, hLN⟩, hlt⟩, a, ⟨ha1, haN⟩, rfl, rfl⟩

/-- Satisfaction of all active window-cardinality pseudo-Boolean inequalities (`main.tex:400`). -/
public def SatisfiesWindowBounds (N K : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ p ∈ activeWindows N K, (windowPBConstr p.2 p.1).Holds x

/-- Window-cardinality inequalities are valid consequences of 3-AP-freeness on `[1, N]`. -/
public theorem satisfiesWindowBounds_of_threeAPFree {N K : ℕ} {x : ℕ → Bool}
    (hfree : ThreeAPFree (supportOn N x : Set ℕ)) :
    SatisfiesWindowBounds N K x := by
  intro ⟨L, a⟩ hp
  obtain ⟨hL1, hLN, _, ha1, haN⟩ := mem_activeWindows.mp hp
  exact holds_windowPBConstr_of_threeAPFree ha1 (by omega) hfree

/-- Full CP-SAT model of §2.1 + §2.3: decision-form 3-AP + cardinality constraints, endpoint
forcing `x_1 = x_N = 1`, OEIS window-cardinality inequalities, and lex reflection symmetry
breaking (`main.tex:751-754`). -/
public def SatisfiesFullModel (N K : ℕ) (x : ℕ → Bool) : Prop :=
  SatisfiesPB (endpointForcedModel N K) x ∧ SatisfiesWindowBounds N K x ∧ lexSymBreak N x

/-- Semantic characterization of `SatisfiesFullModel`. -/
public theorem satisfiesFullModel_iff (N K : ℕ) (x : ℕ → Bool) :
    SatisfiesFullModel N K x ↔
      SatisfiesPB (endpointForcedModel N K) x ∧ SatisfiesWindowBounds N K x ∧ lexSymBreak N x :=
  Iff.rfl

/-- **Soundness and completeness of the full CP-SAT model** (`main.tex:300-348`,
`main.tex:394-413`): assuming `1 ≤ N` and `r_3(N - 1) < K`, the full model (decision-form +
endpoint forcing + window bounds + lex reflection symmetry breaking) is satisfiable iff
`K ≤ r_3(N)`. -/
public theorem satisfiesFullModel_feasible_iff {N K : ℕ} (hN : 1 ≤ N)
    (hprev : rothNumberNat (N - 1) < K) :
    (∃ x, SatisfiesFullModel N K x) ↔ K ≤ rothNumberNat N := by
  constructor
  · rintro ⟨x, hend, -, -⟩
    obtain ⟨hfree, hcard, -, -⟩ := (satisfies_endpointForcedModel_iff hN x).mp hend
    exact (le_rothNumberNat_iff_exists_threeAPFree_Icc N K).mpr
      ⟨supportOn N x, supportOn_subset N x, hfree, hcard⟩
  · intro hK
    obtain ⟨A, hAsub, hfree, hcard⟩ :=
      (le_rothNumberNat_iff_exists_threeAPFree_Icc N K).mp hK
    have hendA : 1 ∈ A ∧ N ∈ A := endpoint_forcing hN hprev hAsub hfree hcard
    let x := charAssign A
    have hsupx : supportOn N x = A := supportOn_charAssign hAsub
    rcases lexSymBreak_or_reflectAssign N x with hlex | hlex
    · refine ⟨x, ?_, ?_, hlex⟩
      · rw [satisfies_endpointForcedModel_iff hN, hsupx]
        exact ⟨hfree, hcard, hendA.1, hendA.2⟩
      · exact satisfiesWindowBounds_of_threeAPFree (by rwa [hsupx])
    · refine ⟨reflectAssign N x, ?_, ?_, hlex⟩
      · rw [satisfies_endpointForcedModel_iff hN, supportOn_reflectAssign, hsupx]
        exact ⟨(threeAPFree_reflectSet_iff hAsub).mpr hfree,
          (card_reflectSet hAsub).trans hcard,
          ((endpoints_reflectSet_iff hAsub).mpr hendA).1,
          ((endpoints_reflectSet_iff hAsub).mpr hendA).2⟩
      · refine satisfiesWindowBounds_of_threeAPFree ?_
        rw [supportOn_reflectAssign, hsupx]
        exact (threeAPFree_reflectSet_iff hAsub).mpr hfree

/-- **Non-trivial window length characterization**: `r_3(L) < L ↔ 3 ≤ L` (`main.tex:397`). -/
public theorem rothNumberNat_lt_self_iff (L : ℕ) : rothNumberNat L < L ↔ 3 ≤ L := by
  constructor
  · intro h
    by_contra hlt
    have hcases : L = 0 ∨ L = 1 ∨ L = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp at h
    · simp at h
    · simp at h
  · intro hL
    have hle : rothNumberNat L ≤ L := rothNumberNat_le L
    by_contra hnot
    have heq : rothNumberNat L = L := by omega
    obtain ⟨t, htsub, htcard, htfree⟩ := rothNumberNat_spec L
    have hteq : t = Finset.range L :=
      Finset.eq_of_subset_of_card_le htsub (by rw [htcard, heq, Finset.card_range])
    rw [hteq] at htfree
    have h02 := htfree (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 0 < L)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 1 < L)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 2 < L))) (by decide)
    omega

/-- Helper sum identity `∑ L ∈ [3, N - 1], (N - L + 1) = (N - 1) * (N - 2) / 2 - 1` for `N ≥ 3`. -/
private lemma sum_window_counts {N : ℕ} (hN : 3 ≤ N) :
    ∑ L ∈ Finset.Icc 3 (N - 1), (N - L + 1) = (N - 1) * (N - 2) / 2 - 1 := by
  have hbij : ∑ L ∈ Finset.Icc 3 (N - 1), (N - L + 1) = ∑ m ∈ Finset.Icc 2 (N - 2), m := by
    refine Finset.sum_bij (fun L _ ↦ N - L + 1) ?_ ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_Icc] at hL ⊢
      omega
    · intro L₁ hL₁ L₂ hL₂ hEq
      simp only [Finset.mem_Icc] at hL₁ hL₂
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨N + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hsum : ∑ m ∈ Finset.Icc 2 (N - 2), m + 1 = ∑ m ∈ Finset.range (N - 1), m := by
    have hsplit : Finset.range (N - 1) = insert 0 (insert 1 (Finset.Icc 2 (N - 2))) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · omega
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hgauss : 2 * ∑ m ∈ Finset.range (N - 1), m = (N - 1) * (N - 2) := by
    have h := Finset.sum_range_id_mul_two (N - 1)
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at h
    linarith
  omega

/-- **Exact count of active window-cardinality inequalities** (`main.tex:410-413`, `main.tex:689`):
whenever `N ≥ 3` and `r_3(N - 1) < K`, the active window family has exact size
`(N - 1) * (N - 2) / 2 - 1`. -/
public theorem card_activeWindows {N K : ℕ} (hN : 3 ≤ N) (hprev : rothNumberNat (N - 1) < K) :
    #(activeWindows N K) = (N - 1) * (N - 2) / 2 - 1 := by
  have hfilt : (Finset.Icc 1 (N - 1)).filter (fun L ↦ rothNumberNat L < min L K) =
      Finset.Icc 3 (N - 1) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_Icc, lt_min_iff, rothNumberNat_lt_self_iff]
    constructor
    · rintro ⟨⟨_, hLN⟩, h3, _⟩
      exact ⟨h3, hLN⟩
    · rintro ⟨h3, hLN⟩
      exact ⟨⟨by omega, hLN⟩, h3, lt_of_le_of_lt (rothNumberNat.mono hLN) hprev⟩
  rw [activeWindows, hfilt, Finset.card_biUnion]
  · have hinner : ∀ L ∈ Finset.Icc 3 (N - 1),
        #((Finset.Icc 1 (N - L + 1)).image (fun a ↦ (L, a))) = N - L + 1 := by
      intro L hL
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl hinner]
    exact sum_window_counts hN
  · intro L₁ _ L₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨L, a⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1
    obtain ⟨_, _, hEq, _⟩ := h2
    exact hne hEq.symm

/-- Exact count of OEIS window-cardinality inequalities for `N = 212, K = 44`: `22,154`
(`main.tex:413, 690, 753, 987, 1260`). -/
public theorem card_activeWindows_212 (h211 : rothNumberNat 211 = 43) :
    #(activeWindows 212 44) = 22154 := by
  have hprev : rothNumberNat (212 - 1) < 44 := by
    rw [show 212 - 1 = 211 by rfl, h211]
    omega
  rw [card_activeWindows (by omega) hprev]

/-! ### 4. Small exact Roth numbers and LP-relaxation separation (§2.3, §5.4) -/

/-- Exact value `r_3(3) = 2`. -/
public theorem rothNumberNat_three : rothNumberNat 3 = 2 := by
  have hlt : rothNumberNat 3 < 3 := (rothNumberNat_lt_self_iff 3).mpr le_rfl
  have hge : 2 ≤ rothNumberNat 3 := by
    rw [← rothNumberNat_two]
    exact rothNumberNat.mono (by omega)
  omega

/-- Exact value `r_3(4) = 3`. -/
public theorem rothNumberNat_four : rothNumberNat 4 = 3 := by
  have hlt : rothNumberNat 4 ≤ 3 := by
    have := rothNumberNat_le_pred_add_one (N := 4) (by omega)
    rw [show 4 - 1 = 3 by rfl, rothNumberNat_three] at this
    exact this
  have hge : 3 ≤ rothNumberNat 4 := by
    refine (le_rothNumberNat_iff_exists_threeAPFree_Icc 4 3).mpr
      ⟨{1, 2, 4}, by decide, ?_, by decide⟩
    rw [threeAPFree_iff_no_ordered_triple]
    intro a ha b hb c hc hab hbc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    omega
  omega

/-- Exact value `r_3(5) = 4`. -/
public theorem rothNumberNat_five : rothNumberNat 5 = 4 := by
  have hle : rothNumberNat 5 ≤ 4 := by
    have := rothNumberNat_le_pred_add_one (N := 5) (by omega)
    rw [show 5 - 1 = 4 by rfl, rothNumberNat_four] at this
    exact this
  have hge : 4 ≤ rothNumberNat 5 := by
    refine (le_rothNumberNat_iff_exists_threeAPFree_Icc 5 4).mpr
      ⟨{1, 2, 4, 5}, by decide, ?_, by decide⟩
    rw [threeAPFree_iff_no_ordered_triple]
    intro a ha b hb c hc hab hbc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    omega
  omega

/-- Exact value `r_3(6) = 4`. -/
public theorem rothNumberNat_six : rothNumberNat 6 = 4 := by
  have hge : 4 ≤ rothNumberNat 6 := by
    rw [← rothNumberNat_five]
    exact rothNumberNat.mono (by omega)
  have hle : rothNumberNat 6 ≤ 4 := by
    by_contra hgt
    obtain ⟨A, hAsub, hfree, hcard⟩ :=
      (le_rothNumberNat_iff_exists_threeAPFree_Icc 6 5).mp (by omega)
    have hnotall : ∃ x ∈ Finset.Icc 1 6, x ∉ A := by
      by_contra hall
      push Not at hall
      have hEq : A = Finset.Icc 1 6 := Finset.Subset.antisymm hAsub hall
      rw [hEq] at hcard
      norm_num at hcard
    obtain ⟨x, hxI, hxnot⟩ := hnotall
    have hmem : ∀ y ∈ Finset.Icc 1 6, y ≠ x → y ∈ A := by
      intro y hy hne
      by_contra hynot
      have hsub : A ⊆ ((Finset.Icc 1 6).erase x).erase y := by
        intro z hz
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hynot (h ▸ hz), fun h => hxnot (h ▸ hz), hAsub hz⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hy⟩),
        Finset.card_erase_of_mem hxI, Nat.card_Icc] at hc
      omega
    rw [threeAPFree_iff_no_ordered_triple] at hfree
    simp only [Finset.mem_Icc] at hxI
    have hcases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfree 2 (hmem 2 (by decide) (by omega)) 3 (hmem 3 (by decide) (by omega))
        4 (hmem 4 (by decide) (by omega)) (by omega) (by omega) (by omega)
    · exact hfree 3 (hmem 3 (by decide) (by omega)) 4 (hmem 4 (by decide) (by omega))
        5 (hmem 5 (by decide) (by omega)) (by omega) (by omega) (by omega)
    · exact hfree 4 (hmem 4 (by decide) (by omega)) 5 (hmem 5 (by decide) (by omega))
        6 (hmem 6 (by decide) (by omega)) (by omega) (by omega) (by omega)
    · exact hfree 1 (hmem 1 (by decide) (by omega)) 2 (hmem 2 (by decide) (by omega))
        3 (hmem 3 (by decide) (by omega)) (by omega) (by omega) (by omega)
    · exact hfree 1 (hmem 1 (by decide) (by omega)) 2 (hmem 2 (by decide) (by omega))
        3 (hmem 3 (by decide) (by omega)) (by omega) (by omega) (by omega)
    · exact hfree 1 (hmem 1 (by decide) (by omega)) 2 (hmem 2 (by decide) (by omega))
        3 (hmem 3 (by decide) (by omega)) (by omega) (by omega) (by omega)
  omega

/-- Exact value `r_3(7) = 4`. -/
public theorem rothNumberNat_seven : rothNumberNat 7 = 4 := by
  have hge : 4 ≤ rothNumberNat 7 := by
    rw [← rothNumberNat_six]
    exact rothNumberNat.mono (by omega)
  have hle : rothNumberNat 7 ≤ 4 := by
    by_contra hgt
    obtain ⟨A, hAsub, hfree, hcard⟩ :=
      (le_rothNumberNat_iff_exists_threeAPFree_Icc 7 5).mp (by omega)
    have hend : 1 ∈ A ∧ 7 ∈ A :=
      endpoint_forcing (N := 7) (K := 5) (by omega)
        (by rw [show 7 - 1 = 6 by rfl, rothNumberNat_six]; omega)
        hAsub hfree hcard
    rw [threeAPFree_iff_no_ordered_triple] at hfree
    have h4 : 4 ∉ A := fun h4m ↦
      hfree 1 hend.1 4 h4m 7 hend.2 (by omega) (by omega) (by omega)
    -- Remaining 3 elements of A \ {1, 7} must come from {2, 3, 5, 6}, with at most 1 of {2, 3}
    -- and at most 1 of {5, 6} (since {1,2,3} and {5,6,7} are 3-APs) — contradiction!
    have h23 : ¬ (2 ∈ A ∧ 3 ∈ A) := fun ⟨h2, h3⟩ ↦
      hfree 1 hend.1 2 h2 3 h3 (by omega) (by omega) (by omega)
    have h56 : ¬ (5 ∈ A ∧ 6 ∈ A) := fun ⟨h5, h6⟩ ↦
      hfree 5 h5 6 h6 7 hend.2 (by omega) (by omega) (by omega)
    have hsub : A ⊆ {1, 7} ∪ (A ∩ {2, 3}) ∪ (A ∩ {5, 6}) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hAsub hx)
      have hne4 : x ≠ 4 := fun h => h4 (h ▸ hx)
      have hcases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hx]
    have hc23 : #(A ∩ {2, 3}) ≤ 1 := by
      by_contra hgt1
      have hle2 : #(A ∩ {2, 3}) ≤ #({2, 3} : Finset ℕ) :=
        Finset.card_le_card Finset.inter_subset_right
      have heq : A ∩ {2, 3} = {2, 3} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by norm_num at hle2 ⊢; omega)
      have h2 : 2 ∈ A ∩ {2, 3} := by rw [heq]; decide
      have h3 : 3 ∈ A ∩ {2, 3} := by rw [heq]; decide
      exact h23 ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h3).1⟩
    have hc56 : #(A ∩ {5, 6}) ≤ 1 := by
      by_contra hgt1
      have hle2 : #(A ∩ {5, 6}) ≤ #({5, 6} : Finset ℕ) :=
        Finset.card_le_card Finset.inter_subset_right
      have heq : A ∩ {5, 6} = {5, 6} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by norm_num at hle2 ⊢; omega)
      have h5 : 5 ∈ A ∩ {5, 6} := by rw [heq]; decide
      have h6 : 6 ∈ A ∩ {5, 6} := by rw [heq]; decide
      exact h56 ⟨(Finset.mem_inter.mp h5).1, (Finset.mem_inter.mp h6).1⟩
    have hcardle : #A ≤ #({1, 7} : Finset ℕ) + #(A ∩ {2, 3}) + #(A ∩ {5, 6}) :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hc17 : #({1, 7} : Finset ℕ) = 2 := by decide
    omega
  omega

/-- Rational LP relaxation of the 3-AP triple inequalities on `[0, 1]^N` (`main.tex:394-395`). -/
public def SatisfiesThreeAPLP (N : ℕ) (x : ℕ → ℚ) : Prop :=
  (∀ i ∈ Finset.Icc 1 N, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ t ∈ threeAPTriples N, x t.1 + x t.2.1 + x t.2.2 ≤ 2

/-- **Strict LP strength of window-cardinality inequalities** (`main.tex:394-395`):
for every window `[a, a + 6] ⊆ [1, N]`, the uniform fractional point `x ≡ 2 / 3` satisfies all
3-AP triple inequalities and `[0, 1]` box bounds, yet strictly violates the length-`7`
window-cardinality inequality `∑_{i ∈ [a, a + 6]} x_i ≤ r_3(7) = 4` on `[a, a + 6] ⊆ [1, N]`. -/
public theorem window_not_implied_by_threeAP_lp {N a : ℕ} (ha : 1 ≤ a) (haN : a + 6 ≤ N) :
    Finset.Icc a (a + 6) ⊆ Finset.Icc 1 N ∧
      ∃ x : ℕ → ℚ, SatisfiesThreeAPLP N x ∧
        (rothNumberNat 7 : ℚ) < ∑ i ∈ Finset.Icc a (a + 6), x i := by
  refine ⟨fun i hi ↦ ?_, fun _ ↦ (2 : ℚ) / 3, ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro _ _
    constructor <;> norm_num
  · intro _ _
    norm_num
  · rw [rothNumberNat_seven, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hlen : a + 6 + 1 - a = 7 := by omega
    rw [hlen]
    norm_num

/-- **Multi-window partition bound** (`main.tex:1291-1295`): for any finite family of windows
`Ico (a j) (a j + L j)`, a 3-AP-free set `A` has at most `∑_j r_3(L_j)` elements in their
union. -/
public theorem multi_window_partition_bound {ι : Type*} {s : Finset ι}
    {a L : ι → ℕ} {A : Finset ℕ} (hfree : ThreeAPFree (A : Set ℕ)) :
    #(A ∩ s.biUnion (fun j ↦ Finset.Ico (a j) (a j + L j))) ≤
      ∑ j ∈ s, rothNumberNat (L j) := by
  have hsub : A ∩ s.biUnion (fun j ↦ Finset.Ico (a j) (a j + L j)) ⊆
      s.biUnion (fun j ↦ A ∩ Finset.Ico (a j) (a j + L j)) := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxA, j, hjs, hxj⟩ := hx
    exact ⟨j, hjs, hxA, hxj⟩
  calc
    #(A ∩ s.biUnion (fun j ↦ Finset.Ico (a j) (a j + L j)))
        ≤ #(s.biUnion (fun j ↦ A ∩ Finset.Ico (a j) (a j + L j))) := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ s, #(A ∩ Finset.Ico (a j) (a j + L j)) := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ s, rothNumberNat (L j) :=
        Finset.sum_le_sum fun j _ ↦ window_cardinality_bound hfree (a j) (L j)

/-! ### 5. Pure-CNF encoding, LRAT soundness, and Pair-AND Tseitin redundancy (§4.3, §4.4) -/

/-- Pure CNF encoding of all 3-AP triple clauses `¬x_a ∨ ¬x_b ∨ ¬x_c` on `[1, N]`
(`main.tex:1043`, using `Cslib.Logic.PL.CNF`). -/
@[expose]
public def threeAPCNF (N : ℕ) : CNF ℕ :=
  (threeAPTriplesList N).map fun t ↦ [(t.1, false), (t.2.1, false), (t.2.2, false)]

/-- Exact semantic equivalence between `threeAPCNF N` and `ThreeAPFree (supportOn N x)`. -/
public theorem eval_threeAPCNF_iff (N : ℕ) (x : ℕ → Bool) :
    (threeAPCNF N).eval x = true ↔ ThreeAPFree (supportOn N x : Set ℕ) := by
  rw [threeAPCNF, CNF.eval_map_eq_true_iff, threeAPFree_supportOn_iff]
  constructor
  · intro h t ht
    have hc := h t (mem_threeAPTriplesList.mpr ht)
    rw [Clause.eval_eq_true_iff] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨l, rfl | rfl | rfl, hl⟩ <;> simp only at hl <;>
      cases hx1 : x t.1 <;> cases hx2 : x t.2.1 <;> cases hx3 : x t.2.2 <;>
      simp_all
  · intro h t ht
    have hle := h t (mem_threeAPTriplesList.mp ht)
    rw [Clause.eval_eq_true_iff]
    cases hx1 : x t.1
    · exact ⟨(t.1, false), by simp, hx1⟩
    · cases hx2 : x t.2.1
      · exact ⟨(t.2.1, false), by simp, hx2⟩
      · cases hx3 : x t.2.2
        · exact ⟨(t.2.2, false), by simp, hx3⟩
        · simp [hx1, hx2, hx3] at hle

/-- **LRAT refutation soundness bridge** (`main.tex:1050-1056`, `main.tex:1252-1257`):
if every assignment satisfying a problem predicate `P` satisfies a CNF encoding `φ`, and
`Cslib.Logic.PL.CNF.checkLRAT φ cert = true`, then `P` is infeasible. -/
public theorem infeasible_of_sound_cnf_checkLRAT {P : (ℕ → Bool) → Prop} {φ : CNF ℕ}
    (hsound : ∀ x, P x → φ.eval x = true)
    (cert : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hcheck : CNF.checkLRAT φ cert = true) :
    ¬ ∃ x, P x := by
  rintro ⟨x, hx⟩
  exact CNF.not_satisfiable_of_checkLRAT hcheck ⟨x, hsound x hx⟩

/-- Targeted pair-AND Tseitin system on midpoint subset `M` (`main.tex:1092`, `main.tex:1099-1102`):
for every 3-AP triple `(a, b, c)` in `[1, N]` with `b ∈ M`, the auxiliary variable `pair a c`
satisfies `pair a c = (x a && x c)` and `pair a c + x b ≤ 1`; for triples with `b ∉ M`, the
standard constraint `x_a + x_b + x_c ≤ 2` is retained. -/
public def SatisfiesPairAndTseitin (N : ℕ) (M : Finset ℕ) (x : ℕ → Bool)
    (pair : ℕ → ℕ → Bool) : Prop :=
  (∀ t ∈ threeAPTriples N, t.2.1 ∈ M →
    pair t.1 t.2.2 = (x t.1 && x t.2.2) ∧ (pair t.1 t.2.2).toNat + (x t.2.1).toNat ≤ 1) ∧
  (∀ t ∈ threeAPTriples N, t.2.1 ∉ M →
    (x t.1).toNat + (x t.2.1).toNat + (x t.2.2).toNat ≤ 2)

/-- **Mathematical redundancy of pair-AND Tseitin constraints** (`main.tex:1099-1102`):
for any midpoint subset `M` (in particular `[67, 91]` as in §4.4), an assignment `x` is 3-AP-free
on `[1, N]` iff it extends to a solution `(x, pair)` of the targeted pair-AND Tseitin system. -/
public theorem pairAndTseitin_iff_threeAPFree (N : ℕ) (M : Finset ℕ) (x : ℕ → Bool) :
    (∃ pair, SatisfiesPairAndTseitin N M x pair) ↔ ThreeAPFree (supportOn N x : Set ℕ) := by
  rw [threeAPFree_supportOn_iff]
  constructor
  · rintro ⟨pair, hM, hnotM⟩ t ht
    by_cases hb : t.2.1 ∈ M
    · obtain ⟨hdef, hle⟩ := hM t ht hb
      rw [hdef] at hle
      cases hx1 : x t.1 <;> cases hx2 : x t.2.1 <;> cases hx3 : x t.2.2 <;> simp_all
    · exact hnotM t ht hb
  · intro hfree
    refine ⟨fun a c ↦ x a && x c, ?_, ?_⟩
    · intro t ht _
      refine ⟨rfl, ?_⟩
      have hle := hfree t ht
      cases hx1 : x t.1 <;> cases hx2 : x t.2.1 <;> cases hx3 : x t.2.2 <;> simp_all
    · intro t ht _
      exact hfree t ht

/-- CNF encoding of a single pair-AND Tseitin triple `(a, b, c)` with auxiliary variable `p`:
`(¬p ∨ x_a) ∧ (¬p ∨ x_c) ∧ (p ∨ ¬x_a ∨ ¬x_c) ∧ (¬p ∨ ¬x_b)`. -/
public def pairAndTseitinTripleCNF (a b c p : ℕ) : CNF ℕ :=
  [[(p, false), (a, true)],
   [(p, false), (c, true)],
   [(p, true), (a, false), (c, false)],
   [(p, false), (b, false)]]

/-- Exact Boolean semantics of `pairAndTseitinTripleCNF`: `σ p = (σ a && σ c)` and
`σ p + σ b ≤ 1`. -/
public theorem eval_pairAndTseitinTripleCNF_iff (σ : ℕ → Bool) (a b c p : ℕ) :
    (pairAndTseitinTripleCNF a b c p).eval σ = true ↔
      σ p = (σ a && σ c) ∧ (σ p).toNat + (σ b).toNat ≤ 1 := by
  simp only [pairAndTseitinTripleCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.and_eq_true, Bool.or_eq_true, Bool.or_false,
    Bool.and_true, beq_iff_eq]
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ p <;> decide

end Papers.arxiv_2606_04016
