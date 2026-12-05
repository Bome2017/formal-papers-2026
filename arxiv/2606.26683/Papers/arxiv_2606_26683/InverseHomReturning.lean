module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.LanguageHom
public import Papers.arxiv_2606_26683.LangC

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2606_26683.Pumping

/-!
# Non-Closure under Inverse Non-Erasing Homomorphism: Returning Case (Section 3.2)

This module formalizes Lemma 7 (`lem:invhom1:pos`) and Theorem 8 (`thm:invhom1:neg`) of
Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`), proving that neither `ℒ(DFAwtl)` nor
`ℒ(NFAwtl)` is closed under inverse non-erasing homomorphism.

## Main definitions

* `Papers.arxiv_2606_26683.ABCDHash`, `Papers.arxiv_2606_26683.langCD`,
  `Papers.arxiv_2606_26683.homCD`: alphabet, witness language `L_{cd}`, and homomorphism for
  Lemma 7 and Theorem 8.

## Main results

* `langCD_isDFAwtlLanguage`: **Lemma 7** (`lem:invhom1:pos`), `L_{cd} ∈ ℒ(DFAwtl)`.
* `dfawtl_not_closed_inv_nonerasing_hom`, `nfawtl_not_closed_inv_nonerasing_hom`:
  **Theorem 8** (`thm:invhom1:neg`).
-/

namespace Papers.arxiv_2606_26683

public section

/-! ### Lemma 7 (`lem:invhom1:pos`): `L_{cd} ∈ ℒ(DFAwtl)` -/

/-- Five-letter alphabet `{a, b, c, d, #}` used in Lemma 7 and Theorem 8. -/
inductive ABCDHash : Type where
  /-- Input symbol `a`. -/
  | a
  /-- Input symbol `b`. -/
  | b
  /-- Input symbol `c`. -/
  | c
  /-- Input symbol `d`. -/
  | d
  /-- Separator symbol `#`. -/
  | hash
  deriving DecidableEq

/-- `Fintype` instance for `ABCDHash`. -/
instance instFintypeABCDHash : Fintype ABCDHash :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c | ⟨3, _⟩ => .d | ⟨4, _⟩ => .hash
      invFun := fun | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .hash => 4
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Language `L_{cd} = { u # v | u ∈ {a, c}*, v ∈ {b, c, d}*, |uv|_c = |v|_d }`. -/
def langCD : Language ABCDHash :=
  { w | ∃ u v : List ABCDHash,
      w = u ++ .hash :: v ∧
      (∀ x ∈ u, x = .a ∨ x = .c) ∧
      (∀ x ∈ v, x = .b ∨ x = .c ∨ x = .d) ∧
      (u ++ v).count .c = v.count .d }

/-- Membership characterization of `langCD`. -/
theorem mem_langCD_iff {w : List ABCDHash} :
    w ∈ langCD ↔
      ∃ u v : List ABCDHash,
        w = u ++ .hash :: v ∧
        (∀ x ∈ u, x = .a ∨ x = .c) ∧
        (∀ x ∈ v, x = .b ∨ x = .c ∨ x = .d) ∧
        (u ++ v).count .c = v.count .d :=
  Iff.rfl

private inductive CDState : Type where
  | q0 | q1 | q2 | q3
  deriving DecidableEq

private instance : Fintype CDState :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0, _⟩ => .q0 | ⟨1, _⟩ => .q1 | ⟨2, _⟩ => .q2 | ⟨3, _⟩ => .q3
      invFun := fun | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Exact 4-state `DFAwtl` from Lemma 7 (`lem:invhom1:pos`) accepting `L_{cd}`. -/
private def autCD : TranslucentNFA CDState ABCDHash where
  start := .q0
  translucent
    | .q0 => {.c}
    | .q1 => {.b, .d}
    | .q2 => {.b, .c}
    | .q3 => {.b}
  step s x :=
    match s, x with
    | .q0, .a => {.q0}
    | .q0, .hash => {.q1}
    | .q1, .c => {.q2}
    | .q2, .d => {.q1}
    | _, _ => ∅
  endStep
    | .q1 => .returnTo {.q3}
    | .q3 => .accept
    | .q0 | .q2 => .returnTo ∅

private theorem autCD_det : autCD.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s x => ?_, fun s => ?_⟩
  · cases s <;> cases x <;> simp [autCD, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autCD, Set.subsingleton_singleton, Set.subsingleton_empty]

private theorem exists_first_not_pred {α : Type} (P : α → Prop) :
    ∀ (l : List α), (∃ c ∈ l, ¬ P c) →
      ∃ x c y, l = x ++ c :: y ∧ (∀ z ∈ x, P z) ∧ ¬ P c := by
  classical
  intro l h
  induction l with
  | nil => obtain ⟨_, hmem, _⟩ := h; cases hmem
  | cons a as ih =>
    by_cases ha : P a
    · have has : ∃ c ∈ as, ¬ P c := by
        obtain ⟨c, hc, hnc⟩ := h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd ha hnc
        · exact ⟨c, hc, hnc⟩
      obtain ⟨x, c, y, rfl, hx, hnc⟩ := ih has
      refine ⟨a :: x, c, y, rfl, fun z hz => ?_, hnc⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact hx z hz
    · exact ⟨[], a, as, rfl, (fun _ hz => by cases hz), ha⟩

private theorem autCD_q3_iff (w : List ABCDHash) :
    RetStepsPlus autCD (.running .q3 w) .accept ↔ ∀ x ∈ w, x = .b := by
  constructor
  · intro hacc
    rcases TranslucentNFA.retStepsPlus_cases_head hacc with h1 | ⟨_, h1, hrest⟩
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
      · cases hc_eq
      · cases hc_eq
      · exact fun x hx => by simpa [autCD] using hvt x hx
    · rcases TranslucentNFA.retStep_running_cases h1 with
        ⟨_, _, x, _, _, _, _, _, hq⟩ | ⟨_, _, _, _, hend, _⟩ | ⟨hc_eq, _, _⟩
      · cases x <;> simp [autCD] at hq
      · simp [autCD] at hend
      · subst hc_eq
        rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · intro hb
    exact Relation.TransGen.single
      (RetStep.acceptEnd (M := autCD) .q3 w (fun x hx => by simp [autCD, hb x hx]) rfl)

private theorem autCD_q1_iff (w : List ABCDHash) :
    RetStepsPlus autCD (.running .q1 w) .accept ↔
      (∀ x ∈ w, x = .b ∨ x = .c ∨ x = .d) ∧ w.count .c = w.count .d := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.retStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
        · cases hc_eq
        · cases hc_eq
        · simp [autCD] at hend
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨r, targets, hc1_eq, hvt₁, hend₁, hr₁⟩ | ⟨hc1_eq, _, _⟩
        · have hc₁_c : c₁ = .c ∧ q₁ = .q2 := by
            cases c₁ with
            | c => exact ⟨rfl, hq₁⟩
            | _ => cases hq₁
          obtain ⟨rfl, rfl⟩ := hc₁_c
          rw [hc1_eq] at hrest
          rcases TranslucentNFA.retStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
          · rcases TranslucentNFA.retStep_running_cases h2 with
              ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
            · cases hc_eq
            · cases hc_eq
            · simp [autCD] at hend
          · rcases TranslucentNFA.retStep_running_cases h2 with
              ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
              ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
            · have hc₂_d : c₂ = .d ∧ q₂ = .q1 := by
                cases c₂ with
                | d => exact ⟨rfl, hq₂⟩
                | _ => cases hq₂
              obtain ⟨rfl, rfl⟩ := hc₂_d
              rw [hc2_eq] at hrest₂
              have hlen_lt : (x₂ ++ y₂).length < len := by
                have h1len : (x₁ ++ y₁).length = (x₂ ++ .d :: y₂).length :=
                  congrArg List.length hv₂
                rw [← hn, hv₁]; simp at h1len ⊢; omega
              obtain ⟨hbcd, hcnt⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₂
              refine ⟨fun z hz => ?_, ?_⟩
              · rw [hv₁] at hz
                rcases List.mem_append.1 hz with hz | hz
                · have hbd : z = .b ∨ z = .d := by simpa [autCD] using hx₁ z hz
                  rcases hbd with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                · rcases List.mem_cons.1 hz with rfl | hz
                  · exact Or.inr (Or.inl rfl)
                  · have hmem : z ∈ x₂ ++ .d :: y₂ := hv₂ ▸ List.mem_append_right _ hz
                    simp only [List.mem_append, List.mem_cons] at hmem
                    rcases hmem with hz | rfl | hz
                    · exact hbcd z (List.mem_append_left _ hz)
                    · exact Or.inr (Or.inr rfl)
                    · exact hbcd z (List.mem_append_right _ hz)
              · have hc_eq := congrArg (List.count ABCDHash.c) hv₂
                have hd_eq := congrArg (List.count ABCDHash.d) hv₂
                rw [hv₁]
                simp at hc_eq hd_eq hcnt ⊢
                omega
            · simp only [autCD, EndTransition.returnTo.injEq] at hend
              subst hend; exact absurd hr (Set.notMem_empty _)
            · simp [autCD] at hend
        · simp only [autCD, EndTransition.returnTo.injEq] at hend₁
          subst hend₁; simp only [Set.mem_singleton_iff] at hr₁; subst hr₁
          rw [hc1_eq] at hrest
          have hb : ∀ x ∈ w, x = .b := (autCD_q3_iff w).1 hrest
          refine ⟨fun x hx => Or.inl (hb x hx), ?_⟩
          have hc0 : w.count .c = 0 := List.count_eq_zero.2 (fun h => by cases hb .c h)
          have hd0 : w.count .d = 0 := List.count_eq_zero.2 (fun h => by cases hb .d h)
          rw [hc0, hd0]
        · subst hc1_eq
          rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨hbcd, hcnt⟩
      by_cases hc : ABCDHash.c ∈ w
      · obtain ⟨x₁, c₁, y₁, rfl, hx₁, hnc₁⟩ :=
          exists_first_not_pred (fun z : ABCDHash => z = .b ∨ z = .d) w
            ⟨.c, hc, by rintro (h | h) <;> cases h⟩
        have hc₁_c : c₁ = .c := by
          rcases hbcd c₁ (by simp) with h | h | h
          · exact absurd (Or.inl h) hnc₁
          · exact h
          · exact absurd (Or.inr h) hnc₁
        subst hc₁_c
        have hd_mem : ABCDHash.d ∈ x₁ ++ y₁ := by
          by_contra hnd
          have hd0 : (x₁ ++ y₁).count .d = 0 := List.count_eq_zero.2 hnd
          simp at hcnt hd0
          omega
        obtain ⟨x₂, c₂, y₂, heq₂, hx₂, hnc₂⟩ :=
          exists_first_not_pred (fun z : ABCDHash => z = .b ∨ z = .c) (x₁ ++ y₁)
            ⟨.d, hd_mem, by rintro (h | h) <;> cases h⟩
        have hc₂_d : c₂ = .d := by
          have hmem : c₂ ∈ x₁ ++ .c :: y₁ := by
            have : c₂ ∈ x₁ ++ y₁ := by rw [heq₂]; simp
            rcases List.mem_append.1 this with h | h <;> simp [h]
          rcases hbcd c₂ hmem with h | h | h
          · exact absurd (Or.inl h) hnc₂
          · exact absurd (Or.inr h) hnc₂
          · exact h
        subst hc₂_d
        have hlen_lt : (x₂ ++ y₂).length < len := by
          have h1 := congrArg List.length heq₂
          rw [← hn]; simp at h1 ⊢; omega
        have hsub : RetStepsPlus autCD (.running .q1 (x₂ ++ y₂)) .accept := by
          refine (ih _ hlen_lt (x₂ ++ y₂) rfl).2 ⟨fun z hz => ?_, ?_⟩
          · have : z ∈ x₁ ++ y₁ := by
              rw [heq₂]; rcases List.mem_append.1 hz with h | h <;> simp [h]
            exact hbcd z (by rcases List.mem_append.1 this with h | h <;> simp [h])
          · have hc_eq := congrArg (List.count ABCDHash.c) heq₂
            have hd_eq := congrArg (List.count ABCDHash.d) heq₂
            simp at hc_eq hd_eq hcnt ⊢
            omega
        have s1 : RetStep autCD (.running .q1 (x₁ ++ .c :: y₁)) (.running .q2 (x₁ ++ y₁)) :=
          RetStep.consume (M := autCD) .q1 .q2 x₁ .c y₁
            (fun z hz => by simp [autCD, hx₁ z hz]) (by simp [autCD]) (by simp [autCD])
        have s2 : RetStep autCD (.running .q2 (x₁ ++ y₁)) (.running .q1 (x₂ ++ y₂)) := by
          rw [heq₂]
          exact RetStep.consume (M := autCD) .q2 .q1 x₂ .d y₂
            (fun z hz => by simp [autCD, hx₂ z hz]) (by simp [autCD]) (by simp [autCD])
        exact Relation.TransGen.head s1 (Relation.TransGen.head s2 hsub)
      · have hc0 : w.count .c = 0 := List.count_eq_zero.2 hc
        have hd0 : w.count .d = 0 := by omega
        have hnd : ABCDHash.d ∉ w := List.count_eq_zero.1 hd0
        have hb : ∀ x ∈ w, x = .b := fun x hx => by
          rcases hbcd x hx with h | h | h
          · exact h
          · exact absurd (h ▸ hx) hc
          · exact absurd (h ▸ hx) hnd
        have s1 : RetStep autCD (.running .q1 w) (.running .q3 w) :=
          RetStep.returnEnd (M := autCD) .q1 .q3 w {.q3}
            (fun x hx => by simp [autCD, hb x hx]) rfl rfl
        exact Relation.TransGen.head s1 ((autCD_q3_iff w).2 hb)

/-- **Lemma 7** (`lem:invhom1:pos`): `L_{cd}` belongs to `ℒ(DFAwtl)`. -/
theorem langCD_isDFAwtlLanguage : IsDFAwtlLanguage langCD := by
  rw [isDFAwtlLanguage_iff]
  refine ⟨CDState, inferInstance, autCD, autCD_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_retLanguage_iff, mem_langCD_iff]
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.retStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
        · cases hc_eq
        · cases hc_eq
        · simp [autCD] at hend
      · rcases TranslucentNFA.retStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_c : ∀ z ∈ x₁, z = .c := fun z hz => by simpa [autCD] using hx₁ z hz
          cases c₁ with
          | b | c | d => simp [autCD] at hq₁
          | a =>
            simp only [autCD, Set.mem_singleton_iff] at hq₁; subst hq₁
            rw [hc1_eq] at hrest
            have hlen_lt : (x₁ ++ y₁).length < len := by rw [← hn, hv₁]; simp
            obtain ⟨u, v, huv, hu, hv, hcnt⟩ := (ih _ hlen_lt (x₁ ++ y₁) rfl).1 hrest
            have hle : x₁.length ≤ u.length := by
              by_contra hlt
              push Not at hlt
              have hmem : ABCDHash.hash ∈ x₁ := by
                have h1 := congrArg (fun l => l[u.length]?) huv
                have h2 : (u ++ .hash :: v)[u.length]? = some .hash := by simp
                rw [h2] at h1
                have h3 : (x₁ ++ y₁)[u.length]? = some x₁[u.length] := by
                  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
                rw [h3, Option.some.injEq] at h1
                exact h1 ▸ List.getElem_mem hlt
              cases hx₁_c .hash hmem
            have hpref : x₁ = u.take x₁.length := by
              have := congrArg (List.take x₁.length) huv
              simp only [List.take_left', List.take_append_of_le_length hle] at this
              exact this
            have hsuf : y₁ = u.drop x₁.length ++ .hash :: v := by
              have := congrArg (List.drop x₁.length) huv
              simp only [List.drop_left', List.drop_append_of_le_length hle] at this
              exact this
            refine ⟨x₁ ++ .a :: u.drop x₁.length, v, ?_, ?_, hv, ?_⟩
            · rw [hv₁, hsuf]; simp [List.append_assoc]
            · intro z hz
              simp only [List.mem_append, List.mem_cons] at hz
              rcases hz with hz | rfl | hz
              · exact Or.inr (hx₁_c z hz)
              · exact Or.inl rfl
              · exact hu z (List.mem_of_mem_drop hz)
            · have hu_split : u = x₁ ++ u.drop x₁.length := by
                conv_lhs => rw [← List.take_append_drop x₁.length u, ← hpref]
              rw [hu_split] at hcnt
              simp at hcnt ⊢
              omega
          | hash =>
            simp only [autCD, Set.mem_singleton_iff] at hq₁; subst hq₁
            rw [hc1_eq] at hrest
            obtain ⟨hbcd, hcnt⟩ := (autCD_q1_iff (x₁ ++ y₁)).1 hrest
            refine ⟨x₁, y₁, hv₁, fun z hz => Or.inr (hx₁_c z hz),
              fun z hz => hbcd z (List.mem_append_right _ hz), ?_⟩
            have hd_x₁ : x₁.count .d = 0 :=
              List.count_eq_zero.2 (fun h => by cases hx₁_c .d h)
            simp only [List.count_append, hd_x₁, Nat.zero_add] at hcnt ⊢
            exact hcnt
        · simp only [autCD, EndTransition.returnTo.injEq] at hend
          subst hend; exact absurd hr (Set.notMem_empty _)
        · subst hc1_eq
          rcases TranslucentNFA.retStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨u, v, rfl, hu, hv, hcnt⟩
      by_cases ha : ABCDHash.a ∈ u
      · obtain ⟨x₁, c₁, y₁, rfl, hx₁, hnc₁⟩ :=
          exists_first_not_pred (fun z : ABCDHash => z = .c) u ⟨.a, ha, by decide⟩
        have hc₁_a : c₁ = .a := by
          rcases hu c₁ (by simp) with h | h
          · exact h
          · exact absurd h hnc₁
        subst hc₁_a
        have hlen_lt : (x₁ ++ y₁ ++ .hash :: v).length < len := by
          rw [← hn]; simp
        have hsub : RetStepsPlus autCD (.running .q0 (x₁ ++ y₁ ++ .hash :: v)) .accept := by
          refine (ih _ hlen_lt _ rfl).2 ⟨x₁ ++ y₁, v, rfl, fun z hz => ?_, hv, ?_⟩
          · rcases List.mem_append.1 hz with hz | hz
            · exact Or.inr (hx₁ z hz)
            · exact hu z (by simp [hz])
          · simp at hcnt ⊢
            omega
        have s1 : RetStep autCD (.running .q0 (x₁ ++ .a :: y₁ ++ .hash :: v))
            (.running .q0 (x₁ ++ y₁ ++ .hash :: v)) := by
          simpa [List.append_assoc] using
            RetStep.consume (M := autCD) .q0 .q0 x₁ .a (y₁ ++ .hash :: v)
              (fun z hz => by simp [autCD, hx₁ z hz]) (by simp [autCD]) (by simp [autCD])
        exact Relation.TransGen.head s1 hsub
      · have hu_c : ∀ z ∈ u, z = .c := fun z hz => by
          rcases hu z hz with h | h
          · exact absurd (h ▸ hz) ha
          · exact h
        have s1 : RetStep autCD (.running .q0 (u ++ .hash :: v)) (.running .q1 (u ++ v)) :=
          RetStep.consume (M := autCD) .q0 .q1 u .hash v
            (fun z hz => by simp [autCD, hu_c z hz]) (by simp [autCD]) (by simp [autCD])
        have hq1 : RetStepsPlus autCD (.running .q1 (u ++ v)) .accept := by
          refine (autCD_q1_iff (u ++ v)).2 ⟨fun z hz => ?_, ?_⟩
          · rcases List.mem_append.1 hz with hz | hz
            · exact Or.inr (Or.inl (hu_c z hz))
            · exact hv z hz
          · have hd_u : u.count .d = 0 := List.count_eq_zero.2 (fun h => by cases hu_c .d h)
            simp only [List.count_append, hd_u, Nat.zero_add] at hcnt ⊢
            exact hcnt
        exact Relation.TransGen.head s1 hq1

/-! ### Theorem 8 (`thm:invhom1:neg`): Returning non-closure under inverse non-erasing hom -/

/-- Non-erasing homomorphism `h : {a, b, #}* → {a, b, c, d, #}*` mapping `a ↦ ac`, `b ↦ bd`,
`# ↦ #`. -/
def homCD : Language.Hom ABHash ABCDHash :=
  Language.Hom.lift (fun
    | .a => [.a, .c]
    | .b => [.b, .d]
    | .hash => [.hash])

/-- `homCD` is non-erasing. -/
theorem homCD_isNonErasing : IsNonErasing homCD := by
  rw [isNonErasing_iff]
  intro c
  cases c <;> simp [homCD, Language.Hom.lift_eq_flatMap]

/-- Target preimage language `{ a^n # b^n | n ≥ 0 }`. -/
def langAnHashBn : Language ABHash :=
  { w | ∃ n : ℕ, w = List.replicate n .a ++ .hash :: List.replicate n .b }

/-- Membership characterization of `langAnHashBn`. -/
theorem mem_langAnHashBn_iff {w : List ABHash} :
    w ∈ langAnHashBn ↔ ∃ n : ℕ, w = List.replicate n .a ++ .hash :: List.replicate n .b :=
  Iff.rfl

private theorem homCD_apply_eq (w : List ABHash) :
    homCD w = w.flatMap (fun | .a => [.a, .c] | .b => [.b, .d] | .hash => [.hash]) :=
  rfl

private theorem homCD_count_hash (w : List ABHash) :
    (homCD w).count .hash = w.count .hash := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homCD_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homCD_apply_eq] at ih ⊢ <;> omega

private theorem homCD_count_c (w : List ABHash) : (homCD w).count .c = w.count .a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homCD_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homCD_apply_eq] at ih ⊢ <;> omega

private theorem homCD_count_d (w : List ABHash) : (homCD w).count .d = w.count .b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homCD_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homCD_apply_eq] at ih ⊢ <;> omega

/-- `homCD⁻¹(L_{cd}) = { a^n # b^n | n ≥ 0 }`. -/
theorem langCD_preimage_homCD : langCD.preimage homCD = langAnHashBn := by
  ext w
  rw [Language.mem_preimage, mem_langCD_iff, mem_langAnHashBn_iff]
  constructor
  · rintro ⟨u, v, huv, hu, hv, hcnt⟩
    have hhash_cnt : w.count .hash = 1 := by
      have h1 := homCD_count_hash w
      rw [huv, List.count_append, List.count_cons_self] at h1
      have hu_nh : u.count .hash = 0 := List.count_eq_zero.2 (fun h => by
        rcases hu .hash h with h' | h' <;> cases h')
      have hv_nh : v.count .hash = 0 := List.count_eq_zero.2 (fun h => by
        rcases hv .hash h with h' | h' | h' <;> cases h')
      omega
    have hhash_mem : ABHash.hash ∈ w := List.count_pos_iff.1 (by omega)
    obtain ⟨w₁, c, w₂, rfl, hw₁_nh, hnc⟩ :=
      exists_first_not_pred (fun z : ABHash => z ≠ .hash) w ⟨.hash, hhash_mem, by simp⟩
    have hc_h : c = .hash := Classical.byContradiction hnc
    subst hc_h
    have hw₂_nh : ∀ z ∈ w₂, z ≠ .hash := by
      intro z hz hzh; subst hzh
      have hpos : 0 < w₂.count .hash := List.count_pos_iff.2 hz
      simp [List.count_append] at hhash_cnt
      omega
    have heq_map : homCD w₁ ++ .hash :: homCD w₂ = u ++ .hash :: v := by
      rw [← huv, Language.Hom.map_append, Language.Hom.map_cons]
      rfl
    have hmu_nh : ∀ z ∈ homCD w₁, z ≠ .hash := by
      intro z hz hzh; subst hzh
      have hpos : 0 < (homCD w₁).count .hash := List.count_pos_iff.2 hz
      rw [homCD_count_hash] at hpos
      have hmem := List.count_pos_iff.1 hpos
      exact hw₁_nh .hash hmem rfl
    have hu_nh : ∀ z ∈ u, z ≠ .hash := fun z hz hzh => by
      subst hzh; rcases hu .hash hz with h | h <;> cases h
    obtain ⟨hu_eq, _, hv_eq⟩ := TranslucentNFA.list_split_first_visible
      (S := {z : ABCDHash | z ≠ .hash}) hmu_nh (by simp) hu_nh (by simp) heq_map
    have hw₁_a : ∀ z ∈ w₁, z = .a := by
      intro z hz
      cases z with
      | a => rfl
      | hash => exact absurd rfl (hw₁_nh .hash hz)
      | b =>
        have hmb : ABCDHash.b ∈ homCD w₁ := by
          rw [homCD_apply_eq, List.mem_flatMap]; exact ⟨.b, hz, by simp⟩
        rw [hu_eq] at hmb
        rcases hu .b hmb with h | h <;> cases h
    have hw₂_b : ∀ z ∈ w₂, z = .b := by
      intro z hz
      cases z with
      | b => rfl
      | hash => exact absurd rfl (hw₂_nh .hash hz)
      | a =>
        have hma : ABCDHash.a ∈ homCD w₂ := by
          rw [homCD_apply_eq, List.mem_flatMap]; exact ⟨.a, hz, by simp⟩
        rw [hv_eq] at hma
        rcases hv .a hma with h | h | h <;> cases h
    have hrep_of_all : ∀ {c : ABHash} {l : List ABHash}, (∀ z ∈ l, z = c) →
        l = List.replicate l.length c := by
      intro c l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [hl x List.mem_cons_self, List.length_cons, List.replicate_succ]
        exact congrArg (c :: ·) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
    let n := w₁.length
    let m := w₂.length
    have hw₁_rep : w₁ = List.replicate n .a := hrep_of_all hw₁_a
    have hw₂_rep : w₂ = List.replicate m .b := hrep_of_all hw₂_b
    rw [← hu_eq, ← hv_eq, List.count_append, homCD_count_c, homCD_count_c, homCD_count_d] at hcnt
    rw [hw₁_rep, hw₂_rep] at hcnt
    simp [List.count_replicate, beq_iff_eq] at hcnt
    have hlen : n = m := by omega
    exact ⟨n, by rw [hw₁_rep, hw₂_rep, hlen]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨homCD (List.replicate n .a), homCD (List.replicate n .b), ?_, ?_, ?_, ?_⟩
    · rw [Language.Hom.map_append, Language.Hom.map_cons]; rfl
    · intro x hx
      rw [homCD_apply_eq, List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [(List.mem_replicate.1 hy).2] at hxy
      simpa using hxy
    · intro x hx
      rw [homCD_apply_eq, List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [(List.mem_replicate.1 hy).2] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rw [List.count_append, homCD_count_c, homCD_count_c, homCD_count_d]
      simp [List.count_replicate]

private inductive RetStepN {Q α : Type} (M : TranslucentNFA Q α) :
    ℕ → RetConfig Q α → RetConfig Q α → Prop where
  | refl (c : RetConfig Q α) : RetStepN M 0 c c
  | step {n : ℕ} {c₁ c₂ c₃ : RetConfig Q α}
      (hs : RetStep M c₁ c₂) (hr : RetStepN M n c₂ c₃) : RetStepN M (n + 1) c₁ c₃

private theorem RetStepN.to_retSteps {Q α : Type} {M : TranslucentNFA Q α}
    {n : ℕ} {c₁ c₂ : RetConfig Q α} (h : RetStepN M n c₁ c₂) : RetSteps M c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step hs _ ih => exact Relation.ReflTransGen.head hs ih

private theorem retStepN_trans {Q α : Type} {M : TranslucentNFA Q α}
    {n₁ n₂ : ℕ} {c₁ c₂ c₃ : RetConfig Q α}
    (h₁ : RetStepN M n₁ c₁ c₂) (h₂ : RetStepN M n₂ c₂ c₃) :
    RetStepN M (n₁ + n₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact RetStepN.step hs (ih h₂)

private theorem exists_retStepN_of_retStepsPlus {Q α : Type} {M : TranslucentNFA Q α}
    {c₁ c₂ : RetConfig Q α} (h : RetStepsPlus M c₁ c₂) :
    ∃ n, 0 < n ∧ RetStepN M n c₁ c₂ := by
  induction h using Relation.TransGen.head_induction_on with
  | single hs => exact ⟨1, Nat.one_pos, RetStepN.step hs (RetStepN.refl _)⟩
  | head hs _ ih =>
    obtain ⟨n, _, hn⟩ := ih
    exact ⟨n + 1, Nat.succ_pos _, RetStepN.step hs hn⟩

private inductive RetPrefixStep {Q : Type} (M : TranslucentNFA Q ABHash) :
    Q → Q × ℕ → Prop where
  | consumeA {q q' : Q} (hna : ABHash.a ∉ M.translucent q) (hq' : q' ∈ M.step q .a) :
      RetPrefixStep M q (q', 1)
  | retAll {q r : Q} {targets : Set Q} (hall : ∀ z : ABHash, z ∈ M.translucent q)
      (hend : M.endStep q = .returnTo targets) (hr : r ∈ targets) :
      RetPrefixStep M q (r, 0)

private def RetPrefixTrace {Q : Type} (M : TranslucentNFA Q ABHash) :
    Q → Q → List (Q × ℕ) → Prop
  | q, r, [] => q = r
  | q, r, step :: rest => RetPrefixStep M q step ∧ RetPrefixTrace M step.1 r rest

private def rpDa {Q : Type} (ts : List (Q × ℕ)) : ℕ := (ts.map Prod.snd).sum

private theorem RetPrefixTrace.append {Q : Type} {M : TranslucentNFA Q ABHash}
    {q₁ q₂ q₃ : Q} {ts₁ ts₂ : List (Q × ℕ)}
    (h₁ : RetPrefixTrace M q₁ q₂ ts₁) (h₂ : RetPrefixTrace M q₂ q₃ ts₂) :
    RetPrefixTrace M q₁ q₃ (ts₁ ++ ts₂) := by
  induction ts₁ generalizing q₁ with
  | nil => cases h₁; exact h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem RetPrefixTrace.da_le_len {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : RetPrefixTrace M q r ts) : rpDa ts ≤ ts.length := by
  induction ts generalizing q with
  | nil => simp [rpDa]
  | cons s rest ih =>
    have h1 : s.2 ≤ 1 := by cases h.1 <;> simp
    have h2 := ih h.2
    simp only [rpDa, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

private theorem RetPrefixTrace.to_retStepN {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : RetPrefixTrace M q r ts)
    (m : ℕ) (hm : rpDa ts ≤ m) (suf : List ABHash) :
    RetStepN M ts.length (.running q (List.replicate m .a ++ suf))
      (.running r (List.replicate (m - rpDa ts) .a ++ suf)) := by
  induction ts generalizing q m with
  | nil => cases h; simp [rpDa, RetStepN.refl]
  | cons s rest ih =>
    have hda : rpDa (s :: rest) = s.2 + rpDa rest := rfl
    rw [hda] at hm ⊢
    cases h.1 with
    | @consumeA q' hna hq' =>
      have hm1 : m = (m - 1) + 1 := by omega
      have s1 : RetStep M (.running q (List.replicate m .a ++ suf))
          (.running q' (List.replicate (m - 1) .a ++ suf)) := by
        rw [hm1, List.replicate_succ, List.cons_append]
        simpa using RetStep.consume (M := M) q q' [] .a (List.replicate (m - 1) .a ++ suf)
          (fun _ hz => by cases hz) hna hq'
      have s2 := ih h.2 (m - 1) (by omega)
      simpa [Nat.sub_sub, Nat.add_comm] using RetStepN.step s1 s2
    | @retAll r' targets hall hend hr =>
      have s1 : RetStep M (.running q (List.replicate m .a ++ suf))
          (.running r' (List.replicate m .a ++ suf)) :=
        RetStep.returnEnd (M := M) q r' _ targets (fun z _ => hall z) hend hr
      have s2 := ih h.2 m (by omega)
      simpa using RetStepN.step s1 s2

private theorem RetPrefixTrace.stateAt_split {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : RetPrefixTrace M q r ts) :
    ∀ i ≤ ts.length,
      let s := match (ts.take i).getLast? with | none => q | some p => p.1
      RetPrefixTrace M q s (ts.take i) ∧ RetPrefixTrace M s r (ts.drop i) := by
  induction ts generalizing q with
  | nil => intro i hi; have hi0 : i = 0 := Nat.le_zero.1 hi; subst hi0; exact ⟨rfl, h⟩
  | cons p rest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨rfl, h⟩
    | succ i' =>
      have hsub := ih h.2 i' (Nat.le_of_succ_le_succ hi)
      have hlast : ((p :: rest).take (i' + 1)).getLast? =
          match (rest.take i').getLast? with | none => some p | some p' => some p' := by
        simp only [List.take_succ_cons]
        cases hrt : rest.take i' with
        | nil => simp
        | cons x xs =>
          simp only [List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
      cases hrt : (rest.take i').getLast? with
      | none => simp only [hlast, hrt] at hsub ⊢; exact ⟨⟨h.1, hsub.1⟩, hsub.2⟩
      | some p' => simp only [hlast, hrt] at hsub ⊢; exact ⟨⟨h.1, hsub.1⟩, hsub.2⟩

private theorem list_three_way' {α : Type} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
  have ha := List.take_append_drop (j - i) (l.drop i)
  have hb : (l.drop i).drop (j - i) = l.drop j := by rw [List.drop_drop]; congr 1; omega
  rw [hb] at ha; rw [List.append_assoc, ha, List.take_append_drop]

private theorem mem_ret_of_steps {Q α : Type} {M : TranslucentNFA Q α} {L : Language α}
    (hL : M.retLanguage = L) {w : List α}
    (h : RetSteps M (.running M.start w) .accept) : w ∈ L := by
  rw [← hL, TranslucentNFA.mem_retLanguage_iff]
  exact TranslucentNFA.retSteps_accept_iff_plus.1 h

/-- `{ a^n # b^n | n ≥ 0 }` is not accepted by any `NFAwtl` (direct elementary proof). -/
theorem anHashBn_not_isNFAwtlLanguage : ¬ IsNFAwtlLanguage langAnHashBn := by
  classical
  rw [isNFAwtlLanguage_iff]
  rintro ⟨Q, _, M, hL⟩
  set K := Fintype.card Q
  set n := K + 2
  have hw_mem : List.replicate n .a ++ .hash :: List.replicate n .b ∈ M.retLanguage := by
    rw [hL]; exact ⟨n, rfl⟩
  have hex_N : ∃ N, RetStepN M N
      (.running M.start (List.replicate n .a ++ .hash :: List.replicate n .b)) .accept := by
    rw [TranslucentNFA.mem_retLanguage_iff] at hw_mem
    obtain ⟨N, _, hN⟩ := exists_retStepN_of_retStepsPlus hw_mem
    exact ⟨N, hN⟩
  set Nmin := Nat.find hex_N
  have hNmin := Nat.find_spec hex_N
  have hmin : ∀ N' < Nmin, ¬ RetStepN M N'
      (.running M.start (List.replicate n .a ++ .hash :: List.replicate n .b)) .accept :=
    fun N' hlt => Nat.find_min hex_N hlt
  have hnot_neq : ∀ m₁ m₂, m₁ ≠ m₂ →
      List.replicate m₁ .a ++ .hash :: List.replicate m₂ .b ∉ langAnHashBn := by
    rintro m₁ m₂ hne ⟨k, hk⟩
    have hca := congrArg (List.count ABHash.a) hk
    have hcb := congrArg (List.count ABHash.b) hk
    simp [List.count_append, List.count_replicate] at hca hcb
    omega
  suffices ∀ rem t, t + rem = K →
      ∀ (s₀ : Q) (ts : List (Q × ℕ)) (nRem : ℕ),
        ts.length = t → RetPrefixTrace M M.start s₀ ts → t + nRem = Nmin →
        RetStepN M nRem
          (.running s₀ (List.replicate (n - rpDa ts) .a ++ .hash :: List.replicate n .b)) .accept →
        False by
    exact this K 0 (Nat.zero_add K) M.start [] Nmin rfl rfl (Nat.zero_add _)
      (by simpa [rpDa] using hNmin)
  intro rem
  induction rem with
  | zero =>
    intro t ht s₀ ts nRem hlen htrace hsteps hrem
    have htK : t = K := by omega
    subst htK
    let st : Fin (K + 1) → Q := fun i =>
      match (ts.take i.val).getLast? with | none => M.start | some p => p.1
    obtain ⟨i, j, hij, hst⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt st (by simp [K] : Fintype.card Q < Fintype.card _)
    have hsplice : ∀ (a b : Fin (K + 1)), a.val < b.val → st a = st b → False := by
      intro a b hab hstab
      have hsp_a := htrace.stateAt_split a.val (by omega)
      have hsp_b := htrace.stateAt_split b.val (by omega)
      have hsp_b2 : RetPrefixTrace M (st a) s₀ (ts.drop b.val) := by rw [hstab]; exact hsp_b.2
      have hts' := hsp_a.1.append hsp_b2
      set midSlice := (ts.drop a.val).take (b.val - a.val)
      have hda_eq : rpDa (ts.take a.val ++ ts.drop b.val) + rpDa midSlice = rpDa ts := by
        conv_rhs => rw [list_three_way' ts (Nat.le_of_lt hab)]
        simp only [rpDa, midSlice, List.map_append, List.sum_append]; omega
      have hlen_lt : (ts.take a.val ++ ts.drop b.val).length < ts.length := by
        simp; omega
      have hda_le : rpDa ts ≤ K := hlen ▸ htrace.da_le_len
      set d := rpDa midSlice
      have hs_run := hts'.to_retStepN (n - d) (by omega) (.hash :: List.replicate n .b)
      have hsub : n - d - rpDa (ts.take a.val ++ ts.drop b.val) = n - rpDa ts := by omega
      rw [hsub] at hs_run
      have htot := retStepN_trans hs_run hrem
      by_cases hd : 0 < d
      · exact hnot_neq (n - d) n (by omega) (mem_ret_of_steps hL htot.to_retSteps)
      · have hd0 : d = 0 := by omega
        rw [hd0, Nat.sub_zero] at htot
        exact hmin _ (by omega) htot
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
    · exact hsplice i j hlt hst
    · exact hsplice j i hlt hst.symm
  | succ rem ih =>
    intro t ht s₀ ts nRem hlen htrace hsteps hrem
    have hda_le : rpDa ts ≤ t := hlen ▸ htrace.da_le_len
    have hm_ge : 2 ≤ n - rpDa ts := by omega
    cases hrem with
    | @step n₁ _ _ _ hstep hrest =>
      rcases TranslucentNFA.retStep_running_cases hstep with
        ⟨q₁, x, c, y, hv, hc_eq, hx, hc, hq₁⟩ |
        ⟨r, targets, hc_eq, hvt, hend, hr⟩ |
        ⟨_, hvt, hend⟩
      · by_cases hta : ABHash.a ∈ M.translucent s₀
        · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible hta hx hc hv
          by_cases hth : ABHash.hash ∈ M.translucent s₀
          · have hc_b : c = .b := by
              cases c with | a => exact absurd hta hc | hash => exact absurd hth hc | b => rfl
            subst hc_b
            have hx'_h : x' = [.hash] ∧ y = List.replicate (n - 1) .b := by
              have hn_rep : List.replicate n ABHash.b = .b :: List.replicate (n - 1) .b := by
                have h1 : n = (n - 1) + 1 := by omega
                conv_lhs => rw [h1, List.replicate_succ]
              have hsuf' : [.hash] ++ .b :: List.replicate (n - 1) .b = x' ++ .b :: y := by
                simpa [hn_rep] using hsuf
              obtain ⟨h1, _, h2⟩ := TranslucentNFA.list_split_first_visible (S := M.translucent s₀)
                (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hth) hc
                (fun z hz => hx z (by simp [hz])) hc hsuf'
              exact ⟨h1.symm, h2.symm⟩
            obtain ⟨rfl, rfl⟩ := hx'_h
            rw [hc_eq] at hrest
            have s1 := (htrace.to_retStepN n (by omega)
              (.b :: .hash :: List.replicate (n - 1) .b)).to_retSteps
            have s2 : RetStep M
                (.running s₀ (List.replicate (n - rpDa ts) .a ++
                  .b :: .hash :: List.replicate (n - 1) .b))
                (.running q₁ ((List.replicate (n - rpDa ts) .a ++ [.hash]) ++
                  List.replicate (n - 1) .b)) := by
              simpa [List.append_assoc] using RetStep.consume (M := M) s₀ q₁
                (List.replicate (n - rpDa ts) .a) .b (.hash :: List.replicate (n - 1) .b)
                (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta) hc hq₁
            have hmem := mem_ret_of_steps hL
              (s1.trans (Relation.ReflTransGen.head s2 hrest.to_retSteps))
            obtain ⟨k, hk⟩ := hmem
            have hidx := congrArg (fun l => l[n]?) hk
            have hl : (List.replicate n ABHash.a ++ .b :: .hash :: List.replicate (n - 1) .b)[n]? =
                some .b := by simp
            rw [hl] at hidx
            have hkn : n = k := by
              simpa [List.count_append, List.count_replicate, beq_iff_eq] using
                congrArg (List.count ABHash.a) hk
            subst hkn
            simp at hidx
          · have hx'_nil : x' = [] := by
              cases x' with
              | nil => rfl
              | cons d ds =>
                simp only [List.cons_append, List.cons.injEq] at hsuf
                exact absurd (hsuf.1 ▸ hx d (by simp)) hth
            subst hx'_nil
            simp only [List.nil_append, List.cons.injEq] at hsuf
            obtain ⟨rfl, rfl⟩ := hsuf
            rw [hc_eq, List.append_nil] at hrest
            have s1 := (htrace.to_retStepN (n - 1) (by omega)
              (.hash :: .a :: List.replicate n .b)).to_retSteps
            have s2 : RetStep M
                (.running s₀ (List.replicate (n - 1 - rpDa ts) .a ++
                  .hash :: .a :: List.replicate n .b))
                (.running q₁ (List.replicate (n - rpDa ts) .a ++ List.replicate n .b)) := by
              have hmerge : List.replicate (n - 1 - rpDa ts) ABHash.a ++ .a :: List.replicate n .b =
                  List.replicate (n - rpDa ts) .a ++ List.replicate n .b := by
                have h1 : n - 1 - rpDa ts + 1 = n - rpDa ts := by omega
                conv_rhs => rw [← h1, List.replicate_succ', List.append_assoc]
                rfl
              rw [← hmerge]
              exact RetStep.consume (M := M) s₀ q₁ (List.replicate (n - 1 - rpDa ts) .a)
                .hash (.a :: List.replicate n .b)
                (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta) hth hq₁
            have hmem := mem_ret_of_steps hL
              (s1.trans (Relation.ReflTransGen.head s2 hrest.to_retSteps))
            obtain ⟨k, hk⟩ := hmem
            have hca := congrArg (List.count ABHash.a) hk
            have hcb := congrArg (List.count ABHash.b) hk
            simp [List.count_append, List.count_replicate] at hca hcb
            have hkn : k = n := by omega
            subst hkn
            have hidx := congrArg (fun l => l[n - 1]?) hk
            have h1 : (List.replicate (n - 1) ABHash.a ++
                .hash :: .a :: List.replicate n .b)[n - 1]? =
                some .hash := by simp
            have h2 : (List.replicate n ABHash.a ++ .hash :: List.replicate n .b)[n - 1]? =
                some .a := by
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
              simp
            rw [h1, h2] at hidx; cases hidx
        · have hx_nil : x = [] := by
            cases x with
            | nil => rfl
            | cons d ds =>
              have h1 : n - rpDa ts = (n - rpDa ts - 1) + 1 := by omega
              have hrep : List.replicate (n - rpDa ts) ABHash.a =
                  .a :: List.replicate (n - rpDa ts - 1) .a := by
                conv_lhs => rw [h1, List.replicate_succ]
              rw [hrep, List.cons_append, List.cons_append, List.cons.injEq] at hv
              exact absurd (hv.1 ▸ hx d List.mem_cons_self) hta
          subst hx_nil
          have hcy : c = .a ∧
              y = List.replicate (n - rpDa ts - 1) .a ++ .hash :: List.replicate n .b := by
            have h1 : n - rpDa ts = (n - rpDa ts - 1) + 1 := by omega
            have hrep : List.replicate (n - rpDa ts) ABHash.a =
                .a :: List.replicate (n - rpDa ts - 1) .a := by
              conv_lhs => rw [h1, List.replicate_succ]
            rw [hrep, List.cons_append, List.nil_append, List.cons.injEq] at hv
            exact ⟨hv.1.symm, hv.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hcy
          rw [hc_eq, List.nil_append] at hrest
          have htrace' : RetPrefixTrace M M.start q₁ (ts ++ [(q₁, 1)]) :=
            htrace.append ⟨RetPrefixStep.consumeA hta hq₁, rfl⟩
          have hda' : rpDa (ts ++ [(q₁, 1)]) = rpDa ts + 1 := by simp [rpDa]
          exact ih (t + 1) (by omega) q₁ (ts ++ [(q₁, 1)]) n₁ (by simp [hlen]) htrace' (by omega)
            (by have hsub : n - rpDa ts - 1 = n - rpDa (ts ++ [(q₁, 1)]) := by omega
                rwa [hsub] at hrest)
      · have hall : ∀ z : ABHash, z ∈ M.translucent s₀ := fun z => by
          cases z with
          | a => exact hvt .a (by simp [List.mem_replicate]; omega)
          | hash => exact hvt .hash (by simp)
          | b => exact hvt .b (by simp [List.mem_replicate])
        rw [hc_eq] at hrest
        have htrace' : RetPrefixTrace M M.start r (ts ++ [(r, 0)]) :=
          htrace.append ⟨RetPrefixStep.retAll hall hend hr, rfl⟩
        have hda' : rpDa (ts ++ [(r, 0)]) = rpDa ts := by simp [rpDa]
        exact ih (t + 1) (by omega) r (ts ++ [(r, 0)]) n₁ (by simp [hlen]) htrace' (by omega)
          (by rwa [hda'])
      · have hall : ∀ z : ABHash, z ∈ M.translucent s₀ := fun z => by
          cases z with
          | a => exact hvt .a (by simp [List.mem_replicate]; omega)
          | hash => exact hvt .hash (by simp)
          | b => exact hvt .b (by simp [List.mem_replicate])
        have s1 :=
          (htrace.to_retStepN n (by omega) (.hash :: List.replicate (n + 1) .b)).to_retSteps
        have s2 := RetStep.acceptEnd (M := M) s₀
          (List.replicate (n - rpDa ts) .a ++ .hash :: List.replicate (n + 1) .b)
          (fun z _ => hall z) hend
        exact hnot_neq n (n + 1) (by omega)
          (mem_ret_of_steps hL (s1.trans (Relation.ReflTransGen.single s2)))

/-- **Theorem 8** (`thm:invhom1:neg`, deterministic part): `ℒ(DFAwtl)` is not closed under
inverse non-erasing homomorphism. -/
theorem dfawtl_not_closed_inv_nonerasing_hom :
    ∃ (L : Language ABCDHash) (h : Language.Hom ABHash ABCDHash),
      IsDFAwtlLanguage L ∧ IsNonErasing h ∧ ¬ IsDFAwtlLanguage (L.preimage h) :=
  ⟨langCD, homCD, langCD_isDFAwtlLanguage, homCD_isNonErasing, by
    rw [langCD_preimage_homCD]
    exact fun h => anHashBn_not_isNFAwtlLanguage (isNFAwtlLanguage_of_isDFAwtlLanguage h)⟩

/-- **Theorem 8** (`thm:invhom1:neg`, nondeterministic part): `ℒ(NFAwtl)` is not closed under
inverse non-erasing homomorphism. -/
theorem nfawtl_not_closed_inv_nonerasing_hom :
    ∃ (L : Language ABCDHash) (h : Language.Hom ABHash ABCDHash),
      IsNFAwtlLanguage L ∧ IsNonErasing h ∧ ¬ IsNFAwtlLanguage (L.preimage h) :=
  ⟨langCD, homCD, isNFAwtlLanguage_of_isDFAwtlLanguage langCD_isDFAwtlLanguage,
    homCD_isNonErasing, by rw [langCD_preimage_homCD]; exact anHashBn_not_isNFAwtlLanguage⟩


end

end Papers.arxiv_2606_26683
