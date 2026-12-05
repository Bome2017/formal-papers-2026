module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Generic Discrete Resource-Balancing Counterexample

This module formalizes the abstract discrete resource-balancing counterexample from Appendix D
of Marco Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive
Highly Composite Numbers* (`arXiv:2608.17045`), under standard Lean axioms.

## Main declarations

- `sourceItemSet`, `targetItemSet`, `itemStateWeight`, `itemStateValue`, `applyItemMove`,
  `itemScheduleStates`, `IsItemSchedule`, `IsFeasibleItemSchedule`,
  `generic_scheduling_counterexample`.

## Source correspondence

Appendix D of
`hcn_transition_geometry.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Generic Discrete Resource-Balancing Counterexample -/

/-- Initial item set `Sum.inl '' univ` of all `a` removable source items in `Fin a ⊕ Fin b`. -/
def sourceItemSet (a b : ℕ) : Finset (Fin a ⊕ Fin b) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem sourceItemSet_def (a b : ℕ) :
    sourceItemSet a b = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
@[simp] theorem mem_sourceItemSet_inl {a b : ℕ} (i : Fin a) : Sum.inl i ∈ sourceItemSet a b := by
  simp [sourceItemSet_def]
@[simp] theorem notMem_sourceItemSet_inr {a b : ℕ} (j : Fin b) :
    Sum.inr j ∉ sourceItemSet a b := by simp [sourceItemSet_def]

/-- Final item set `Sum.inr '' univ` of all `b` insertable target items in `Fin a ⊕ Fin b`. -/
def targetItemSet (a b : ℕ) : Finset (Fin a ⊕ Fin b) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
theorem targetItemSet_def (a b : ℕ) :
    targetItemSet a b = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl
@[simp] theorem notMem_targetItemSet_inl {a b : ℕ} (i : Fin a) :
    Sum.inl i ∉ targetItemSet a b := by simp [targetItemSet_def]
@[simp] theorem mem_targetItemSet_inr {a b : ℕ} (j : Fin b) : Sum.inr j ∈ targetItemSet a b := by
  simp [targetItemSet_def]

/-- Total resource weight of a discrete item state `S ⊆ Fin a ⊕ Fin b`. -/
def itemStateWeight {a b : ℕ} (w_src : Fin a → ℚ) (w_tgt : Fin b → ℚ)
    (S : Finset (Fin a ⊕ Fin b)) : ℚ := ∑ x ∈ S, Sum.elim w_src w_tgt x
theorem itemStateWeight_def {a b : ℕ} (w_src : Fin a → ℚ) (w_tgt : Fin b → ℚ)
    (S : Finset (Fin a ⊕ Fin b)) :
    itemStateWeight w_src w_tgt S = ∑ x ∈ S, Sum.elim w_src w_tgt x := rfl
@[simp, grind =] theorem itemStateWeight_sourceItemSet {a b : ℕ} (w_src : Fin a → ℚ)
    (w_tgt : Fin b → ℚ) : itemStateWeight w_src w_tgt (sourceItemSet a b) = ∑ i : Fin a, w_src i :=
  by simp [itemStateWeight_def, sourceItemSet_def]
@[simp, grind =] theorem itemStateWeight_targetItemSet {a b : ℕ} (w_src : Fin a → ℚ)
    (w_tgt : Fin b → ℚ) : itemStateWeight w_src w_tgt (targetItemSet a b) = ∑ j : Fin b, w_tgt j :=
  by simp [itemStateWeight_def, targetItemSet_def]

/-- Total value (entropy analogue) of a discrete item state `S ⊆ Fin a ⊕ Fin b`. -/
def itemStateValue {a b : ℕ} (v_src : Fin a → ℚ) (v_tgt : Fin b → ℚ)
    (S : Finset (Fin a ⊕ Fin b)) : ℚ := ∑ x ∈ S, Sum.elim v_src v_tgt x
theorem itemStateValue_def {a b : ℕ} (v_src : Fin a → ℚ) (v_tgt : Fin b → ℚ)
    (S : Finset (Fin a ⊕ Fin b)) :
    itemStateValue v_src v_tgt S = ∑ x ∈ S, Sum.elim v_src v_tgt x := rfl
@[simp, grind =] theorem itemStateValue_sourceItemSet {a b : ℕ} (v_src : Fin a → ℚ)
    (v_tgt : Fin b → ℚ) : itemStateValue v_src v_tgt (sourceItemSet a b) = ∑ i : Fin a, v_src i :=
  by simp [itemStateValue_def, sourceItemSet_def]
@[simp, grind =] theorem itemStateValue_targetItemSet {a b : ℕ} (v_src : Fin a → ℚ)
    (v_tgt : Fin b → ℚ) : itemStateValue v_src v_tgt (targetItemSet a b) = ∑ j : Fin b, v_tgt j :=
  by simp [itemStateValue_def, targetItemSet_def]

/-- Single atomic item move on `S`: remove `Sum.inl i` or insert `Sum.inr j`. -/
def applyItemMove {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) :
    Fin a ⊕ Fin b → Finset (Fin a ⊕ Fin b)
  | Sum.inl i => S.erase (Sum.inl i)
  | Sum.inr j => insert (Sum.inr j) S
@[simp, grind =] theorem applyItemMove_inl {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (i : Fin a) :
    applyItemMove S (Sum.inl i) = S.erase (Sum.inl i) := rfl
@[simp, grind =] theorem applyItemMove_inr {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (j : Fin b) :
    applyItemMove S (Sum.inr j) = insert (Sum.inr j) S := rfl

/-- Sequence of item states visited along `moves` starting from `S`. -/
def itemScheduleStates {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) :
    List (Fin a ⊕ Fin b) → List (Finset (Fin a ⊕ Fin b))
  | [] => [S]
  | mv :: rest => S :: itemScheduleStates (applyItemMove S mv) rest
@[simp, grind =] theorem itemScheduleStates_nil {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) :
    itemScheduleStates S [] = [S] := rfl
@[simp, grind =] theorem itemScheduleStates_cons {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (mv : Fin a ⊕ Fin b) (rest : List (Fin a ⊕ Fin b)) :
    itemScheduleStates S (mv :: rest) = S :: itemScheduleStates (applyItemMove S mv) rest := rfl

/-- Complete non-repeating schedule on `Fin a ⊕ Fin b`. -/
def IsItemSchedule (a b : ℕ) (moves : List (Fin a ⊕ Fin b)) : Prop :=
  moves.Nodup ∧ ∀ x : Fin a ⊕ Fin b, x ∈ moves
theorem isItemSchedule_def (a b : ℕ) (moves : List (Fin a ⊕ Fin b)) :
    IsItemSchedule a b moves = (moves.Nodup ∧ ∀ x : Fin a ⊕ Fin b, x ∈ moves) := rfl
@[simp, grind =] theorem isItemSchedule_iff {a b : ℕ} {moves : List (Fin a ⊕ Fin b)} :
    IsItemSchedule a b moves ↔ moves.Nodup ∧ ∀ x : Fin a ⊕ Fin b, x ∈ moves := Iff.rfl

/-- A schedule `moves` is `W`-feasible if every visited state from `sourceItemSet a b` has
weight `≤ W`. -/
def IsFeasibleItemSchedule {a b : ℕ} (W : ℚ) (w_src : Fin a → ℚ) (w_tgt : Fin b → ℚ)
    (moves : List (Fin a ⊕ Fin b)) : Prop :=
  IsItemSchedule a b moves ∧
    ∀ S ∈ itemScheduleStates (sourceItemSet a b) moves, itemStateWeight w_src w_tgt S ≤ W
theorem isFeasibleItemSchedule_def {a b : ℕ} (W : ℚ) (w_src : Fin a → ℚ) (w_tgt : Fin b → ℚ)
    (moves : List (Fin a ⊕ Fin b)) : IsFeasibleItemSchedule W w_src w_tgt moves =
      (IsItemSchedule a b moves ∧
        ∀ S ∈ itemScheduleStates (sourceItemSet a b) moves,
          itemStateWeight w_src w_tgt S ≤ W) := rfl
@[simp, grind =] theorem isFeasibleItemSchedule_iff {a b : ℕ} {W : ℚ} {w_src : Fin a → ℚ}
    {w_tgt : Fin b → ℚ} {moves : List (Fin a ⊕ Fin b)} :
    IsFeasibleItemSchedule W w_src w_tgt moves ↔ IsItemSchedule a b moves ∧
      ∀ S ∈ itemScheduleStates (sourceItemSet a b) moves,
        itemStateWeight w_src w_tgt S ≤ W := Iff.rfl

private lemma foldl_applyItemMove_mem {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (l : List (Fin a ⊕ Fin b)) :
    (∀ i : Fin a, Sum.inl i ∈ l.foldl applyItemMove S ↔ Sum.inl i ∈ S ∧ Sum.inl i ∉ l) ∧
      (∀ j : Fin b, Sum.inr j ∈ l.foldl applyItemMove S ↔ Sum.inr j ∈ S ∨ Sum.inr j ∈ l) := by
  induction l generalizing S with
  | nil => simp
  | cons mv rest ih =>
    obtain ⟨ih_l, ih_r⟩ := ih (applyItemMove S mv)
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [List.foldl_cons, ih_l i, List.mem_cons, not_or]
      cases mv with
      | inl i' => simp only [applyItemMove_inl, Finset.mem_erase, ne_eq, Sum.inl.injEq]; tauto
      | inr j' => simp only [applyItemMove_inr, Finset.mem_insert, reduceCtorEq]; tauto
    · rw [List.foldl_cons, ih_r j, List.mem_cons]
      cases mv with
      | inl i' => simp only [applyItemMove_inl, Finset.mem_erase, reduceCtorEq]; tauto
      | inr j' => simp only [applyItemMove_inr, Finset.mem_insert, Sum.inr.injEq]; tauto

private lemma itemScheduleStates_length {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (moves : List (Fin a ⊕ Fin b)) : (itemScheduleStates S moves).length = moves.length + 1 := by
  induction moves generalizing S with | nil => rfl | cons _ _ ih => simp [ih]

private lemma itemScheduleStates_getElem {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (moves : List (Fin a ⊕ Fin b)) (k : ℕ) (hk : k ≤ moves.length) :
    (itemScheduleStates S moves)[k]'(by rw [itemScheduleStates_length]; omega) =
      (moves.take k).foldl applyItemMove S := by
  induction moves generalizing S k with
  | nil => have hk0 : k = 0 := Nat.le_zero.mp (by simpa using hk); subst hk0; rfl
  | cons mv tl ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' ≤ tl.length := Nat.le_of_succ_le_succ hk
      simp [ih (applyItemMove S mv) k' hk']

theorem IsItemSchedule.getLast?_itemScheduleStates {a b : ℕ} {moves : List (Fin a ⊕ Fin b)}
    (h : IsItemSchedule a b moves) :
    (itemScheduleStates (sourceItemSet a b) moves).getLast? = some (targetItemSet a b) := by
  have hlen := itemScheduleStates_length (sourceItemSet a b) moves
  have hne : itemScheduleStates (sourceItemSet a b) moves ≠ [] :=
    List.ne_nil_of_length_pos (by omega)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  have hidx : (itemScheduleStates (sourceItemSet a b) moves).length - 1 = moves.length := by omega
  have heq_end : (itemScheduleStates (sourceItemSet a b) moves)[
      (itemScheduleStates (sourceItemSet a b) moves).length - 1] =
      moves.foldl applyItemMove (sourceItemSet a b) := by
    simpa [hidx, List.take_length] using itemScheduleStates_getElem _ moves moves.length le_rfl
  rw [heq_end]; congr 1; ext x
  obtain ⟨hmem_l, hmem_r⟩ := foldl_applyItemMove_mem (sourceItemSet a b) moves
  cases x with
  | inl i => simp [hmem_l i, h.2 (Sum.inl i)]
  | inr j => simp [hmem_r j, h.2 (Sum.inr j)]

/-- Generic discrete resource-balancing counterexample: for `w_src = 3`, `v_src = 1` on `Fin 2`
and `w_tgt = 5 / 2`, `v_tgt = 2 / 3` on `Fin 3` under ceiling `15 / 2`, source and target both have
value `2`, target weight `15 / 2 > 6`, a feasible schedule exists, and every feasible schedule
visits a state of value `2 / 3 < 2 - 1`. -/
theorem generic_scheduling_counterexample :
    let w_src : Fin 2 → ℚ := fun _ ↦ 3
    let v_src : Fin 2 → ℚ := fun _ ↦ 1
    let w_tgt : Fin 3 → ℚ := fun _ ↦ 5 / 2
    let v_tgt : Fin 3 → ℚ := fun _ ↦ 2 / 3
    itemStateValue v_src v_tgt (sourceItemSet 2 3) = 2 ∧
      itemStateValue v_src v_tgt (targetItemSet 2 3) = 2 ∧
      itemStateWeight w_src w_tgt (sourceItemSet 2 3) = 6 ∧
      itemStateWeight w_src w_tgt (targetItemSet 2 3) = 15 / 2 ∧
      itemStateWeight w_src w_tgt (sourceItemSet 2 3) <
        itemStateWeight w_src w_tgt (targetItemSet 2 3) ∧
      (∃ moves, IsFeasibleItemSchedule (15 / 2) w_src w_tgt moves) ∧
      ∀ moves, IsFeasibleItemSchedule (15 / 2) w_src w_tgt moves →
        ∃ S ∈ itemScheduleStates (sourceItemSet 2 3) moves,
          itemStateValue v_src v_tgt S = 2 / 3 ∧
            itemStateValue v_src v_tgt S <
              itemStateValue v_src v_tgt (sourceItemSet 2 3) - 1 := by
  intro w_src v_src w_tgt v_tgt
  have hval_src : itemStateValue v_src v_tgt (sourceItemSet 2 3) = 2 := by simp [v_src]
  have hval_tgt : itemStateValue v_src v_tgt (targetItemSet 2 3) = 2 := by simp [v_tgt]; norm_num
  have hw_src : itemStateWeight w_src w_tgt (sourceItemSet 2 3) = 6 := by simp [w_src]; norm_num
  have hw_tgt : itemStateWeight w_src w_tgt (targetItemSet 2 3) = 15 / 2 := by
    simp [w_tgt]; norm_num
  have hex_feas : ∃ moves, IsFeasibleItemSchedule (15 / 2) w_src w_tgt moves := by
    refine ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inr 2], ⟨⟨by decide, ?_⟩, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i <;> decide
      · fin_cases j <;> decide
    · intro S hS
      simp only [itemScheduleStates_cons, itemScheduleStates_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [itemStateWeight_def, sourceItemSet_def, w_src, w_tgt]; norm_num)
  refine ⟨hval_src, hval_tgt, hw_src, hw_tgt, by linarith, hex_feas, fun moves hfeas ↦ ?_⟩
  obtain ⟨⟨hnodup, hall⟩, hw_le⟩ := hfeas
  have hlen_moves : moves.length = 5 := by
    have htf : moves.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      List.mem_toFinset.mpr (hall x)
    have hc := List.toFinset_card_of_nodup hnodup; rw [htf] at hc; simpa using hc.symm
  have hlen_st := itemScheduleStates_length (sourceItemSet 2 3) moves
  set S₃ := (itemScheduleStates (sourceItemSet 2 3) moves)[3]'(by omega)
  set A := (Finset.univ : Finset (Fin 2)).filter fun i ↦ Sum.inl i ∉ moves.take 3
  set A' := (Finset.univ : Finset (Fin 2)).filter fun i ↦ Sum.inl i ∈ moves.take 3
  set B := (Finset.univ : Finset (Fin 3)).filter fun j ↦ Sum.inr j ∈ moves.take 3
  obtain ⟨hm_l, hm_r⟩ := foldl_applyItemMove_mem (sourceItemSet 2 3) (moves.take 3)
  have hget3 := itemScheduleStates_getElem (sourceItemSet 2 3) moves 3 (by omega)
  have hS₃_eq : S₃ = A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; change x ∈ (itemScheduleStates (sourceItemSet 2 3) moves)[3]'(by omega) ↔ _
    rw [hget3]; cases x with | inl i => simp [hm_l i, A, B] | inr j => simp [hm_r j, A, B]
  have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
      (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro _ hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2; cases h
  have hA_sum : A.card + A'.card = 2 := by
    have hdjA : Disjoint A A' := by rw [Finset.disjoint_left]; simp [A, A']
    have hunA : A ∪ A' = Finset.univ := by ext i; simp [A, A']; tauto
    rw [← Finset.card_union_of_disjoint hdjA, hunA]; simp
  have hT_sum : A'.card + B.card = 3 := by
    have hT_card : (moves.take 3).toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, min_eq_left (by omega)]
    have hT_eq : (moves.take 3).toFinset =
        A'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [A', B]
    have hdjT : Disjoint (A'.map ⟨Sum.inl, Sum.inl_injective⟩)
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro _ hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2; cases h
    rw [hT_eq, Finset.card_union_of_disjoint hdjT, Finset.card_map, Finset.card_map] at hT_card
    exact hT_card
  have hBA : B.card = A.card + 1 := by omega
  have hw₃ : itemStateWeight w_src w_tgt S₃ = (A.card : ℚ) * 3 + (B.card : ℚ) * (5 / 2) := by
    rw [itemStateWeight_def, hS₃_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp [w_src, w_tgt]
  have hv₃ : itemStateValue v_src v_tgt S₃ = (A.card : ℚ) * 1 + (B.card : ℚ) * (2 / 3) := by
    rw [itemStateValue_def, hS₃_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp [v_src, v_tgt]
  have hw₃_le : (A.card : ℚ) * 3 + (B.card : ℚ) * (5 / 2) ≤ 15 / 2 :=
    hw₃ ▸ hw_le S₃ (List.getElem_mem (by omega))
  have hBA_q : (B.card : ℚ) = (A.card : ℚ) + 1 := by exact_mod_cast hBA
  have hA0 : A.card = 0 := by
    by_contra hA_ne; have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA_ne
    have : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hA1
    linarith
  have hB1 : B.card = 1 := by omega
  refine ⟨S₃, List.getElem_mem (by omega), ?_, ?_⟩
  · rw [hv₃, hA0, hB1]; norm_num
  · rw [hv₃, hval_src, hA0, hB1]; norm_num

end Papers.arxiv_2608_17045
