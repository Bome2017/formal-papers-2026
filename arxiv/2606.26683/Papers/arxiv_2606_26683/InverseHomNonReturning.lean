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
public import Papers.arxiv_2606_26683.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2606_26683.Pumping

/-!
# Non-Closure under Inverse Non-Erasing Homomorphism: Non-Returning Case (Section 3.2)

This module formalizes Lemma 9 (`lem:invhom2:pos`) and Theorem 10 (`lem:invhom2:neg`) of
Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`), proving that neither `ℒ(nrDFAwtl)` nor
`ℒ(nrNFAwtl)` is closed under inverse non-erasing homomorphism.

## Main definitions

* `Papers.arxiv_2606_26683.ACHash`, `Papers.arxiv_2606_26683.BHash`: alphabets `{a, c, #}`
  and `{b, #}`.
* `Papers.arxiv_2606_26683.langAC`, `Papers.arxiv_2606_26683.homAC`: witness language
  `L_{ac}` and non-erasing homomorphism `b ↦ ac`, `# ↦ #`.
* `Papers.arxiv_2606_26683.langBnHashBn`: `{ b^n # b^n | n ≥ 0 }`.

## Main results

* `langAC_isNRDFAwtlLanguage`: **Lemma 9** (`lem:invhom2:pos`), `L_{ac} ∈ ℒ(nrDFAwtl)`.
* `hash_mem_langAC_preimage_homAC`: witness `# ∈ h⁻¹(L_{ac})` (`n ≥ 0` vs `n ≥ 1`).
* `nrdfawtl_not_closed_inv_nonerasing_hom`, `nrnfawtl_not_closed_inv_nonerasing_hom`:
  **Theorem 10** (`lem:invhom2:neg`).
-/

namespace Papers.arxiv_2606_26683

public section

private theorem exists_first_not_pred' {α : Type} (P : α → Prop) :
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

private def nrbDa {Q : Type} (ts : List (Q × ℕ)) : ℕ := (ts.map Prod.snd).sum

private theorem list_three_way'' {α : Type} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
  have ha := List.take_append_drop (j - i) (l.drop i)
  have hb : (l.drop i).drop (j - i) = l.drop j := by rw [List.drop_drop]; congr 1; omega
  rw [hb] at ha; rw [List.append_assoc, ha, List.take_append_drop]

/-! ### Lemma 9 (`lem:invhom2:pos`): `L_{ac} ∈ ℒ(nrDFAwtl)` -/

/-- Three-letter alphabet `{a, c, #}` used in Lemma 9 and Theorem 10. -/
inductive ACHash : Type where
  /-- Input symbol `a`. -/
  | a
  /-- Input symbol `c`. -/
  | c
  /-- Separator symbol `#`. -/
  | hash
  deriving DecidableEq

/-- `Fintype` instance for `ACHash`. -/
instance instFintypeACHash : Fintype ACHash :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .c | ⟨2, _⟩ => .hash
      invFun := fun | .a => 0 | .c => 1 | .hash => 2
      left_inv := fun ⟨i, hi⟩ => by match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Two-letter alphabet `{b, #}` used in Theorem 10. -/
inductive BHash : Type where
  /-- Input symbol `b`. -/
  | b
  /-- Separator symbol `#`. -/
  | hash
  deriving DecidableEq

/-- `Fintype` instance for `BHash`. -/
instance instFintypeBHash : Fintype BHash :=
  Fintype.ofEquiv Bool
    { toFun := fun | false => .b | true => .hash
      invFun := fun | .b => false | .hash => true
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Language `L_{ac} = { u # v | u, v ∈ {a, c}*, |u|_a = |v|_c }`. -/
def langAC : Language ACHash :=
  { w | ∃ u v : List ACHash,
      w = u ++ .hash :: v ∧
      (∀ x ∈ u, x ≠ .hash) ∧
      (∀ x ∈ v, x ≠ .hash) ∧
      u.count .a = v.count .c }

/-- Membership characterization of `langAC`. -/
theorem mem_langAC_iff {w : List ACHash} :
    w ∈ langAC ↔
      ∃ u v : List ACHash,
        w = u ++ .hash :: v ∧
        (∀ x ∈ u, x ≠ .hash) ∧
        (∀ x ∈ v, x ≠ .hash) ∧
        u.count .a = v.count .c :=
  Iff.rfl

private inductive ACState : Type where
  | q0 | q1 | q2 | q3 | q4
  deriving DecidableEq

private instance : Fintype ACState :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | ⟨0, _⟩ => .q0 | ⟨1, _⟩ => .q1 | ⟨2, _⟩ => .q2 | ⟨3, _⟩ => .q3 | ⟨4, _⟩ => .q4
      invFun := fun | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Exact 5-state `nrDFAwtl` from Lemma 9 (`lem:invhom2:pos`) accepting `L_{ac}`. -/
private def autAC : TranslucentNFA ACState ACHash where
  start := .q0
  translucent
    | .q0 => {.a}
    | .q1 => {.c}
    | .q2 => ∅
    | .q3 => {.a}
    | .q4 => {.c}
  step s x :=
    match s, x with
    | .q0, .c => {.q0}
    | .q0, .hash => {.q1}
    | .q1, .a => {.q1}
    | .q2, .a => {.q3}
    | .q3, .c => {.q4}
    | _, _ => ∅
  endStep
    | .q1 | .q4 => .returnTo {.q2}
    | .q2 => .accept
    | .q0 | .q3 => .returnTo ∅

private theorem autAC_det : autAC.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s x => ?_, fun s => ?_⟩
  · cases s <;> cases x <;> simp [autAC, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autAC, Set.subsingleton_singleton, Set.subsingleton_empty]

private theorem replicate_eq_all_eq' {α : Type} {c : α} {l : List α} (h : ∀ z ∈ l, z = c) :
    l = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a = c := h a List.mem_cons_self
    subst ha; rw [List.length_cons, List.replicate_succ]
    exact congrArg (a :: ·) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

private theorem autAC_q2_iff (w : List ACHash) :
    NRStepsPlus autAC (.running [] .q2 w) .accept ↔
      ∃ k : ℕ, w = List.replicate k .a ++ List.replicate k .c := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
        · cases hc_eq
        · cases hc_eq
        · cases w with
          | nil => exact ⟨0, rfl⟩
          | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autAC])
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autAC])
          subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
          have hc₁_a : c₁ = .a ∧ q₁ = .q3 := by
            cases c₁ with
            | a => exact ⟨rfl, hq₁⟩
            | _ => cases hq₁
          obtain ⟨rfl, rfl⟩ := hc₁_a
          rw [hc1_eq, List.nil_append] at hrest
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
            · cases hc_eq
            · cases hc_eq
            · simp [autAC] at hend
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
              ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
            · have hx₂_a : x₂ = List.replicate x₂.length .a :=
                replicate_eq_all_eq' (fun z hz => by simpa [autAC] using hx₂ z hz)
              have hc₂_c : c₂ = .c ∧ q₂ = .q4 := by
                cases c₂ with
                | c => exact ⟨rfl, hq₂⟩
                | _ => cases hq₂
              obtain ⟨rfl, rfl⟩ := hc₂_c
              rw [hc2_eq, List.nil_append] at hrest₂
              rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
              · rcases TranslucentNFA.nrStep_running_cases h3 with
                  ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                · cases hc_eq
                · cases hc_eq
                · simp [autAC] at hend
              · rcases TranslucentNFA.nrStep_running_cases h3 with
                  ⟨_, _, c₃, _, _, _, _, _, hq₃⟩ |
                  ⟨r, targets, hc3_eq, hvt₃, hend₃, hr₃⟩ | ⟨_, _, hend₃⟩
                · cases c₃ <;> simp [autAC] at hq₃
                · simp only [autAC, EndTransition.returnTo.injEq] at hend₃
                  subst hend₃; simp only [Set.mem_singleton_iff] at hr₃; subst hr₃
                  have hy₂_c : y₂ = List.replicate y₂.length .c :=
                    replicate_eq_all_eq' (fun z hz => by simpa [autAC] using hvt₃ z hz)
                  rw [hc3_eq] at hrest₃
                  have hlen_lt : (x₂ ++ y₂).length < len := by rw [← hn, hv₂]; simp; omega
                  obtain ⟨k, hk⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₃
                  let n₁ := x₂.length
                  let n₂ := y₂.length
                  have hx₂_a' : x₂ = List.replicate n₁ .a := hx₂_a
                  have hy₂_c' : y₂ = List.replicate n₂ .c := hy₂_c
                  have hca : n₁ = k := by
                    have h := congrArg (List.count ACHash.a) hk
                    rw [hx₂_a', hy₂_c'] at h
                    simpa [List.count_replicate, beq_iff_eq] using h
                  have hcc : n₂ = k := by
                    have h := congrArg (List.count ACHash.c) hk
                    rw [hx₂_a', hy₂_c'] at h
                    simpa [List.count_replicate, beq_iff_eq] using h
                  refine ⟨k + 1, ?_⟩
                  rw [hv₂, hx₂_a', hy₂_c', hca, hcc]
                  simp [List.replicate_succ]
                · simp [autAC] at hend₃
            · simp only [autAC, EndTransition.returnTo.injEq] at hend
              subst hend; exact absurd hr (Set.notMem_empty _)
            · simp [autAC] at hend
        · simp [autAC] at hend
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨k, rfl⟩
      cases k with
      | zero =>
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autAC) [] .q2 [] (fun _ h => by cases h) rfl)
      | succ k' =>
        have hsub : NRStepsPlus autAC
            (.running [] .q2 (List.replicate k' .a ++ List.replicate k' .c)) .accept :=
          (ih (2 * k') (by rw [← hn]; simp; omega) _ (by simp; omega)).2 ⟨k', rfl⟩
        have s1 : NRStep autAC
            (.running [] .q2 (List.replicate (k' + 1) .a ++ List.replicate (k' + 1) .c))
            (.running [] .q3 (List.replicate k' .a ++ List.replicate (k' + 1) .c)) := by
          rw [List.replicate_succ (n := k'), List.cons_append]
          exact NRStep.consume (M := autAC) [] .q2 .q3 [] .a _
            (fun _ h => by cases h) (by simp [autAC]) (by simp [autAC])
        have s2 : NRStep autAC
            (.running [] .q3 (List.replicate k' .a ++ List.replicate (k' + 1) .c))
            (.running (List.replicate k' .a) .q4 (List.replicate k' .c)) := by
          simpa [List.replicate_succ] using
            NRStep.consume (M := autAC) [] .q3 .q4 (List.replicate k' .a) .c (List.replicate k' .c)
              (fun z hz => by simp [autAC, (List.mem_replicate.1 hz).2])
              (by simp [autAC]) (by simp [autAC])
        have s3 : NRStep autAC
            (.running (List.replicate k' .a) .q4 (List.replicate k' .c))
            (.running [] .q2 (List.replicate k' .a ++ List.replicate k' .c)) :=
          NRStep.returnEnd (M := autAC) _ .q4 .q2 _ {.q2}
            (fun z hz => by simp [autAC, (List.mem_replicate.1 hz).2]) rfl rfl
        exact Relation.TransGen.head s1 (Relation.TransGen.head s2 (Relation.TransGen.head s3 hsub))

private theorem autAC_q1_iff (k m : ℕ) (v : List ACHash) :
    NRStepsPlus autAC (.running (List.replicate k .a ++ List.replicate m .c) .q1 v) .accept ↔
      (∀ x ∈ v, x ≠ .hash) ∧ k = m + v.count .c := by
  induction hn : v.length using Nat.strong_induction_on generalizing m v with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
        · cases hc_eq
        · cases hc_eq
        · simp [autAC] at hend
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨r, targets, hc1_eq, hvt₁, hend₁, hr₁⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_c : x₁ = List.replicate x₁.length .c :=
            replicate_eq_all_eq' (fun z hz => by simpa [autAC] using hx₁ z hz)
          have hc₁_a : c₁ = .a ∧ q₁ = .q1 := by
            cases c₁ with
            | a => exact ⟨rfl, hq₁⟩
            | _ => cases hq₁
          obtain ⟨rfl, rfl⟩ := hc₁_a
          rw [hc1_eq, hx₁_c, List.append_assoc, ← List.replicate_add] at hrest
          have hlen_lt : y₁.length < len := by rw [← hn, hv₁]; simp; omega
          obtain ⟨hnh, hcnt⟩ := (ih _ hlen_lt (m + x₁.length) y₁ rfl).1 hrest
          refine ⟨fun z hz => ?_, ?_⟩
          · rw [hv₁, hx₁_c] at hz
            simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hz
            rcases hz with ⟨_, rfl⟩ | rfl | hz
            · decide
            · decide
            · exact hnh z hz
          · rw [hv₁, hx₁_c]
            simp at hcnt ⊢
            omega
        · simp only [autAC, EndTransition.returnTo.injEq] at hend₁
          subst hend₁; simp only [Set.mem_singleton_iff] at hr₁; subst hr₁
          have hv_c : v = List.replicate v.length .c :=
            replicate_eq_all_eq' (fun z hz => by simpa [autAC] using hvt₁ z hz)
          rw [hc1_eq, hv_c, List.append_assoc, ← List.replicate_add] at hrest
          obtain ⟨j, hj⟩ := (autAC_q2_iff _).1 hrest
          have hca := congrArg (List.count ACHash.a) hj
          have hcc := congrArg (List.count ACHash.c) hj
          simp [List.count_replicate, beq_iff_eq] at hca hcc
          refine ⟨fun z hz => by rw [hv_c] at hz; rw [(List.mem_replicate.1 hz).2]; decide, ?_⟩
          rw [hv_c]; simp; omega
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨hnh, hcnt⟩
      by_cases ha : ACHash.a ∈ v
      · obtain ⟨x₁, c₁, y₁, rfl, hx₁, hnc₁⟩ :=
          exists_first_not_pred' (fun z : ACHash => z = .c) v ⟨.a, ha, by decide⟩
        have hc₁_a : c₁ = .a := by
          cases c₁ with
          | a => rfl
          | c => exact absurd rfl hnc₁
          | hash => exact absurd rfl (hnh .hash (by simp))
        subst hc₁_a
        have hx₁_c : x₁ = List.replicate x₁.length .c := replicate_eq_all_eq' hx₁
        have hlen_lt : y₁.length < len := by rw [← hn]; simp; omega
        have hsub : NRStepsPlus autAC
            (.running (List.replicate k .a ++ List.replicate (m + x₁.length) .c) .q1 y₁)
            .accept := by
          refine (ih _ hlen_lt (m + x₁.length) y₁ rfl).2
            ⟨fun z hz => hnh z (by simp [hz]), ?_⟩
          rw [hx₁_c] at hcnt
          simp at hcnt
          omega
        have s1 : NRStep autAC
            (.running (List.replicate k .a ++ List.replicate m .c) .q1 (x₁ ++ .a :: y₁))
            (.running (List.replicate k .a ++ List.replicate (m + x₁.length) .c) .q1 y₁) := by
          have hmerge : (List.replicate k ACHash.a ++ List.replicate m .c) ++ x₁ =
              List.replicate k .a ++ List.replicate (m + x₁.length) .c := by
            conv_lhs => rw [hx₁_c]
            rw [List.append_assoc, ← List.replicate_add]
          rw [← hmerge]
          exact NRStep.consume (M := autAC) _ .q1 .q1 x₁ .a y₁
            (fun z hz => by simp [autAC, hx₁ z hz]) (by simp [autAC]) (by simp [autAC])
        exact Relation.TransGen.head s1 hsub
      · have hv_c : v = List.replicate v.length .c := replicate_eq_all_eq' (fun z hz => by
          cases z with
          | c => rfl
          | a => exact absurd hz ha
          | hash => exact absurd rfl (hnh .hash hz))
        have hkeq : k = m + v.length := by
          rw [hv_c] at hcnt; simpa using hcnt
        have s1 : NRStep autAC
            (.running (List.replicate k .a ++ List.replicate m .c) .q1 v)
            (.running [] .q2 (List.replicate k .a ++ List.replicate k .c)) := by
          have hmerge : (List.replicate k ACHash.a ++ List.replicate m .c) ++ v =
              List.replicate k .a ++ List.replicate k .c := by
            rw [hv_c, List.append_assoc, ← List.replicate_add, ← hkeq]
          rw [← hmerge]
          exact NRStep.returnEnd (M := autAC) _ .q1 .q2 v {.q2}
            (fun z hz => by rw [hv_c] at hz; simp [autAC, (List.mem_replicate.1 hz).2]) rfl rfl
        exact Relation.TransGen.head s1 ((autAC_q2_iff _).2 ⟨k, rfl⟩)

private theorem autAC_q0_iff (r : ℕ) (w : List ACHash) :
    NRStepsPlus autAC (.running (List.replicate r .a) .q0 w) .accept ↔
      ∃ u v : List ACHash, w = u ++ .hash :: v ∧
        (∀ x ∈ u, x ≠ .hash) ∧ (∀ x ∈ v, x ≠ .hash) ∧ r + u.count .a = v.count .c := by
  induction hn : w.length using Nat.strong_induction_on generalizing r w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
        · cases hc_eq
        · cases hc_eq
        · simp [autAC] at hend
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_a : x₁ = List.replicate x₁.length .a :=
            replicate_eq_all_eq' (fun z hz => by simpa [autAC] using hx₁ z hz)
          cases c₁ with
          | a => simp [autAC] at hq₁
          | c =>
            simp only [autAC, Set.mem_singleton_iff] at hq₁; subst hq₁
            rw [hc1_eq, hx₁_a, ← List.replicate_add] at hrest
            have hlen_lt : y₁.length < len := by rw [← hn, hv₁]; simp; omega
            obtain ⟨u, v, rfl, hu, hv, hcnt⟩ := (ih _ hlen_lt (r + x₁.length) y₁ rfl).1 hrest
            refine ⟨x₁ ++ .c :: u, v, by rw [hv₁]; simp [List.append_assoc], ?_, hv, ?_⟩
            · intro z hz
              rw [hx₁_a] at hz
              simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hz
              rcases hz with ⟨_, rfl⟩ | rfl | hz
              · decide
              · decide
              · exact hu z hz
            · rw [hx₁_a]
              simp at hcnt ⊢
              omega
          | hash =>
            simp only [autAC, Set.mem_singleton_iff] at hq₁; subst hq₁
            rw [hc1_eq, hx₁_a, ← List.replicate_add] at hrest
            have hrest' : NRStepsPlus autAC
                (.running (List.replicate (r + x₁.length) .a ++ List.replicate 0 .c) .q1 y₁)
                .accept := by simpa using hrest
            obtain ⟨hv, hcnt⟩ := (autAC_q1_iff (r + x₁.length) 0 y₁).1 hrest'
            refine ⟨x₁, y₁, hv₁,
              fun z hz => by rw [hx₁_a] at hz; rw [(List.mem_replicate.1 hz).2]; decide, hv, ?_⟩
            rw [hx₁_a]; simp; omega
        · simp only [autAC, EndTransition.returnTo.injEq] at hend
          subst hend; exact absurd hr (Set.notMem_empty _)
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨u, v, rfl, hu, hv, hcnt⟩
      by_cases hc : ACHash.c ∈ u
      · obtain ⟨x₁, c₁, y₁, rfl, hx₁, hnc₁⟩ :=
          exists_first_not_pred' (fun z : ACHash => z = .a) u ⟨.c, hc, by decide⟩
        have hc₁_c : c₁ = .c := by
          cases c₁ with
          | c => rfl
          | a => exact absurd rfl hnc₁
          | hash => exact absurd rfl (hu .hash (by simp))
        subst hc₁_c
        have hx₁_a : x₁ = List.replicate x₁.length .a := replicate_eq_all_eq' hx₁
        have hlen_lt : (y₁ ++ .hash :: v).length < len := by rw [← hn]; simp; omega
        have hsub : NRStepsPlus autAC
            (.running (List.replicate (r + x₁.length) .a) .q0 (y₁ ++ .hash :: v)) .accept := by
          refine (ih _ hlen_lt (r + x₁.length) _ rfl).2
            ⟨y₁, v, rfl, fun z hz => hu z (by simp [hz]), hv, ?_⟩
          rw [hx₁_a] at hcnt
          simp at hcnt
          omega
        have s1 : NRStep autAC
            (.running (List.replicate r .a) .q0 (x₁ ++ .c :: y₁ ++ .hash :: v))
            (.running (List.replicate (r + x₁.length) .a) .q0 (y₁ ++ .hash :: v)) := by
          have hmerge : List.replicate r ACHash.a ++ x₁ = List.replicate (r + x₁.length) .a := by
            conv_lhs => rw [hx₁_a]
            rw [← List.replicate_add]
          rw [← hmerge]
          simpa [List.append_assoc] using
            NRStep.consume (M := autAC) (List.replicate r .a) .q0 .q0 x₁ .c (y₁ ++ .hash :: v)
              (fun z hz => by simp [autAC, hx₁ z hz]) (by simp [autAC]) (by simp [autAC])
        exact Relation.TransGen.head s1 hsub
      · have hu_a : u = List.replicate u.length .a := replicate_eq_all_eq' (fun z hz => by
          cases z with
          | a => rfl
          | c => exact absurd hz hc
          | hash => exact absurd rfl (hu .hash hz))
        have s1 : NRStep autAC (.running (List.replicate r .a) .q0 (u ++ .hash :: v))
            (.running (List.replicate (r + u.length) .a ++ List.replicate 0 .c) .q1 v) := by
          have hmerge : List.replicate r ACHash.a ++ u =
              List.replicate (r + u.length) .a ++ List.replicate 0 .c := by
            conv_lhs => rw [hu_a]
            rw [← List.replicate_add, List.replicate_zero, List.append_nil]
          rw [← hmerge]
          exact NRStep.consume (M := autAC) (List.replicate r .a) .q0 .q1 u .hash v
            (fun z hz => by rw [hu_a] at hz; simp [autAC, (List.mem_replicate.1 hz).2])
            (by simp [autAC]) (by simp [autAC])
        have hq1 : NRStepsPlus autAC
            (.running (List.replicate (r + u.length) .a ++ List.replicate 0 .c) .q1 v) .accept := by
          refine (autAC_q1_iff (r + u.length) 0 v).2 ⟨hv, ?_⟩
          rw [hu_a] at hcnt; simp at hcnt; omega
        exact Relation.TransGen.head s1 hq1

/-- **Lemma 9** (`lem:invhom2:pos`): `L_{ac}` belongs to `ℒ(nrDFAwtl)`. -/
theorem langAC_isNRDFAwtlLanguage : IsNRDFAwtlLanguage langAC := by
  rw [isNRDFAwtlLanguage_iff]
  refine ⟨ACState, inferInstance, autAC, autAC_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_nrLanguage_iff, mem_langAC_iff]
  simpa [autAC] using autAC_q0_iff 0 w

/-! ### Theorem 10 (`lem:invhom2:neg`): Non-returning non-closure under inverse non-erasing hom -/

/-- Non-erasing homomorphism `h : {b, #}* → {a, c, #}*` mapping `b ↦ ac`, `# ↦ #`. -/
def homAC : Language.Hom BHash ACHash :=
  Language.Hom.lift (fun | .b => [.a, .c] | .hash => [.hash])

/-- `homAC` is non-erasing. -/
theorem homAC_isNonErasing : IsNonErasing homAC := by
  rw [isNonErasing_iff]
  intro c
  cases c <;> simp [homAC, Language.Hom.lift_eq_flatMap]

/-- Target preimage language `{ b^n # b^n | n ≥ 0 }`. -/
def langBnHashBn : Language BHash :=
  { w | ∃ n : ℕ, w = List.replicate n .b ++ .hash :: List.replicate n .b }

/-- Membership characterization of `langBnHashBn`. -/
theorem mem_langBnHashBn_iff {w : List BHash} :
    w ∈ langBnHashBn ↔ ∃ n : ℕ, w = List.replicate n .b ++ .hash :: List.replicate n .b :=
  Iff.rfl

private theorem homAC_apply_eq (w : List BHash) :
    homAC w = w.flatMap (fun | .b => [.a, .c] | .hash => [.hash]) :=
  rfl

private theorem homAC_count_hash (w : List BHash) : (homAC w).count .hash = w.count .hash := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homAC_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homAC_apply_eq] at ih ⊢ <;> omega

private theorem homAC_count_a (w : List BHash) : (homAC w).count .a = w.count .b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homAC_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homAC_apply_eq] at ih ⊢ <;> omega

private theorem homAC_count_c (w : List BHash) : (homAC w).count .c = w.count .b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [homAC_apply_eq, List.flatMap_cons, List.count_append]
    cases x <;> simp [homAC_apply_eq] at ih ⊢ <;> omega

/-- `homAC⁻¹(L_{ac}) = { b^n # b^n | n ≥ 0 }`. -/
theorem langAC_preimage_homAC : langAC.preimage homAC = langBnHashBn := by
  ext w
  rw [Language.mem_preimage, mem_langAC_iff, mem_langBnHashBn_iff]
  constructor
  · rintro ⟨u, v, huv, hu, hv, hcnt⟩
    have hhash_cnt : w.count .hash = 1 := by
      have h1 := homAC_count_hash w
      rw [huv, List.count_append, List.count_cons_self] at h1
      have hu_nh : u.count .hash = 0 := List.count_eq_zero.2 (fun h => hu .hash h rfl)
      have hv_nh : v.count .hash = 0 := List.count_eq_zero.2 (fun h => hv .hash h rfl)
      omega
    have hhash_mem : BHash.hash ∈ w := List.count_pos_iff.1 (by omega)
    obtain ⟨w₁, c, w₂, rfl, hw₁_nh, hnc⟩ :=
      exists_first_not_pred' (fun z : BHash => z ≠ .hash) w ⟨.hash, hhash_mem, by simp⟩
    have hc_h : c = .hash := Classical.byContradiction hnc
    subst hc_h
    have hw₂_nh : ∀ z ∈ w₂, z ≠ .hash := by
      intro z hz hzh; subst hzh
      have hpos : 0 < w₂.count .hash := List.count_pos_iff.2 hz
      simp [List.count_append] at hhash_cnt
      omega
    have heq_map : homAC w₁ ++ .hash :: homAC w₂ = u ++ .hash :: v := by
      rw [← huv, Language.Hom.map_append, Language.Hom.map_cons]; rfl
    have hmu_nh : ∀ z ∈ homAC w₁, z ≠ .hash := by
      intro z hz hzh; subst hzh
      have hpos : 0 < (homAC w₁).count .hash := List.count_pos_iff.2 hz
      rw [homAC_count_hash] at hpos
      exact hw₁_nh .hash (List.count_pos_iff.1 hpos) rfl
    obtain ⟨hu_eq, _, hv_eq⟩ := TranslucentNFA.list_split_first_visible
      (S := {z : ACHash | z ≠ .hash}) hmu_nh (by simp) hu (by simp) heq_map
    let n₁ := w₁.length
    let n₂ := w₂.length
    have hw₁_b : w₁ = List.replicate n₁ .b := replicate_eq_all_eq' (fun z hz => by
      cases z with | b => rfl | hash => exact absurd rfl (hw₁_nh .hash hz))
    have hw₂_b : w₂ = List.replicate n₂ .b := replicate_eq_all_eq' (fun z hz => by
      cases z with | b => rfl | hash => exact absurd rfl (hw₂_nh .hash hz))
    rw [← hu_eq, ← hv_eq, homAC_count_a, homAC_count_c, hw₁_b, hw₂_b] at hcnt
    have hlen : n₁ = n₂ := by simpa using hcnt
    exact ⟨n₁, by rw [hw₁_b, hw₂_b, hlen]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨homAC (List.replicate n .b), homAC (List.replicate n .b), ?_, ?_, ?_, ?_⟩
    · rw [Language.Hom.map_append, Language.Hom.map_cons]; rfl
    · intro x hx
      rw [homAC_apply_eq, List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [(List.mem_replicate.1 hy).2] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl <;> decide
    · intro x hx
      rw [homAC_apply_eq, List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [(List.mem_replicate.1 hy).2] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl <;> decide
    · rw [homAC_count_a, homAC_count_c]

/-- Witness for the `n ≥ 0` vs `n ≥ 1` remark in Theorem 10 (`main.tex:813`): `# ∈ homAC⁻¹(L_{ac})`
because `homAC [#] = [#] = [] ++ # :: [] ∈ L_{ac}`. -/
theorem hash_mem_langAC_preimage_homAC : [.hash] ∈ langAC.preimage homAC := by
  rw [langAC_preimage_homAC, mem_langBnHashBn_iff]
  exact ⟨0, rfl⟩

private inductive NRBPrefixStep {Q : Type} (M : TranslucentNFA Q BHash) :
    Q → Q × ℕ → Prop where
  | consumeB {q q' : Q} (hnb : BHash.b ∉ M.translucent q) (hq' : q' ∈ M.step q .b) :
      NRBPrefixStep M q (q', 1)
  | retAll {q r : Q} {targets : Set Q} (hall : ∀ z : BHash, z ∈ M.translucent q)
      (hend : M.endStep q = .returnTo targets) (hr : r ∈ targets) :
      NRBPrefixStep M q (r, 0)

private def NRBPrefixTrace {Q : Type} (M : TranslucentNFA Q BHash) :
    Q → Q → List (Q × ℕ) → Prop
  | q, r, [] => q = r
  | q, r, s :: rest => NRBPrefixStep M q s ∧ NRBPrefixTrace M s.1 r rest

private theorem NRBPrefixTrace.append {Q : Type} {M : TranslucentNFA Q BHash}
    {q₁ q₂ q₃ : Q} {ts₁ ts₂ : List (Q × ℕ)}
    (h₁ : NRBPrefixTrace M q₁ q₂ ts₁) (h₂ : NRBPrefixTrace M q₂ q₃ ts₂) :
    NRBPrefixTrace M q₁ q₃ (ts₁ ++ ts₂) := by
  induction ts₁ generalizing q₁ with
  | nil => cases h₁; exact h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem NRBPrefixTrace.da_le_len {Q : Type} {M : TranslucentNFA Q BHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : NRBPrefixTrace M q r ts) : nrbDa ts ≤ ts.length := by
  induction ts generalizing q with
  | nil => simp [nrbDa]
  | cons s rest ih =>
    have h1 : s.2 ≤ 1 := by cases h.1 <;> simp
    have h2 := ih h.2
    simp only [nrbDa, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

private theorem NRBPrefixTrace.to_nrStepN {Q : Type} {M : TranslucentNFA Q BHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : NRBPrefixTrace M q r ts)
    (m : ℕ) (hm : nrbDa ts ≤ m) (suf : List BHash) :
    NRStepN M ts.length (.running [] q (List.replicate m .b ++ suf))
      (.running [] r (List.replicate (m - nrbDa ts) .b ++ suf)) := by
  induction ts generalizing q m with
  | nil => cases h; simp [nrbDa, NRStepN.refl]
  | cons s rest ih =>
    have hda : nrbDa (s :: rest) = s.2 + nrbDa rest := rfl
    rw [hda] at hm ⊢
    cases h.1 with
    | @consumeB q' hnb hq' =>
      have hm1 : m = (m - 1) + 1 := by omega
      have s1 : NRStep M (.running [] q (List.replicate m .b ++ suf))
          (.running [] q' (List.replicate (m - 1) .b ++ suf)) := by
        rw [hm1, List.replicate_succ, List.cons_append]
        simpa using NRStep.consume (M := M) [] q q' [] .b (List.replicate (m - 1) .b ++ suf)
          (fun _ hz => by cases hz) hnb hq'
      have s2 := ih h.2 (m - 1) (by omega)
      simpa [Nat.sub_sub, Nat.add_comm] using NRStepN.step s1 s2
    | @retAll r' targets hall hend hr =>
      have s1 : NRStep M (.running [] q (List.replicate m .b ++ suf))
          (.running [] r' (List.replicate m .b ++ suf)) :=
        NRStep.returnEnd (M := M) [] q r' _ targets (fun z _ => hall z) hend hr
      have s2 := ih h.2 m (by omega)
      simpa using NRStepN.step s1 s2

private theorem NRBPrefixTrace.stateAt_split {Q : Type} {M : TranslucentNFA Q BHash}
    {q r : Q} {ts : List (Q × ℕ)} (h : NRBPrefixTrace M q r ts) :
    ∀ i ≤ ts.length,
      let s := match (ts.take i).getLast? with | none => q | some p => p.1
      NRBPrefixTrace M q s (ts.take i) ∧ NRBPrefixTrace M s r (ts.drop i) := by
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

private theorem nrStepN_trans' {Q α : Type} {M : TranslucentNFA Q α}
    {n₁ n₂ : ℕ} {c₁ c₂ c₃ : NRConfig Q α}
    (h₁ : NRStepN M n₁ c₁ c₂) (h₂ : NRStepN M n₂ c₂ c₃) : NRStepN M (n₁ + n₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact NRStepN.step hs (ih h₂)

private theorem mem_nr_of_steps' {Q α : Type} {M : TranslucentNFA Q α} {L : Language α}
    (hL : M.nrLanguage = L) {w : List α}
    (h : NRSteps M (.running [] M.start w) .accept) : w ∈ L := by
  rw [← hL, TranslucentNFA.mem_nrLanguage_iff]
  exact TranslucentNFA.nrSteps_accept_iff_plus.1 h

/-- `{ b^n # b^n | n ≥ 0 }` is not accepted by any `nrNFAwtl`. -/
theorem bnHashBn_not_isNRNFAwtlLanguage : ¬ IsNRNFAwtlLanguage langBnHashBn := by
  classical
  rw [isNRNFAwtlLanguage_iff]
  rintro ⟨Q, _, M, hL⟩
  set K := Fintype.card Q
  set n := K + 3
  have hw_mem : List.replicate n .b ++ .hash :: List.replicate n .b ∈ M.nrLanguage := by
    rw [hL]; exact ⟨n, rfl⟩
  have hex_N : ∃ N, NRStepN M N
      (.running [] M.start (List.replicate n .b ++ .hash :: List.replicate n .b)) .accept := by
    rw [TranslucentNFA.mem_nrLanguage_iff] at hw_mem
    obtain ⟨N, _, hN⟩ := exists_nrStepN_of_nrStepsPlus hw_mem
    exact ⟨N, hN⟩
  set Nmin := Nat.find hex_N
  have hNmin := Nat.find_spec hex_N
  have hmin : ∀ N' < Nmin, ¬ NRStepN M N'
      (.running [] M.start (List.replicate n .b ++ .hash :: List.replicate n .b)) .accept :=
    fun N' hlt => Nat.find_min hex_N hlt
  have hnot_neq : ∀ m₁ m₂, m₁ ≠ m₂ →
      List.replicate m₁ .b ++ .hash :: List.replicate m₂ .b ∉ langBnHashBn := by
    rintro m₁ m₂ hne ⟨k, hk⟩
    have h1 := congrArg (List.takeWhile (· == .b)) hk
    have htw : ∀ m r, List.takeWhile (· == BHash.b) (List.replicate m .b ++ .hash :: r) =
        List.replicate m .b := by
      intro m r
      induction m with
      | zero => rfl
      | succ m' ihm => simp [List.replicate_succ, ihm]
    rw [htw, htw] at h1
    have hmk : m₁ = k := by simpa using congrArg List.length h1
    have hlen := congrArg List.length hk
    simp at hlen; omega
  suffices ∀ rem t, t + rem = K →
      ∀ (s₀ : Q) (ts : List (Q × ℕ)) (nRem : ℕ),
        ts.length = t → NRBPrefixTrace M M.start s₀ ts → t + nRem = Nmin →
        NRStepN M nRem
          (.running [] s₀ (List.replicate (n - nrbDa ts) .b ++ .hash :: List.replicate n .b))
          .accept →
        False by
    exact this K 0 (Nat.zero_add K) M.start [] Nmin rfl rfl (Nat.zero_add _)
      (by simpa [nrbDa] using hNmin)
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
      have hsp_b2 : NRBPrefixTrace M (st a) s₀ (ts.drop b.val) := by rw [hstab]; exact hsp_b.2
      have hts' := hsp_a.1.append hsp_b2
      set midSlice := (ts.drop a.val).take (b.val - a.val)
      have hda_eq : nrbDa (ts.take a.val ++ ts.drop b.val) + nrbDa midSlice = nrbDa ts := by
        conv_rhs => rw [list_three_way'' ts (Nat.le_of_lt hab)]
        simp only [nrbDa, midSlice, List.map_append, List.sum_append]; omega
      have hlen_lt : (ts.take a.val ++ ts.drop b.val).length < ts.length := by simp; omega
      have hda_le : nrbDa ts ≤ K := hlen ▸ htrace.da_le_len
      set d := nrbDa midSlice
      have hs_run := hts'.to_nrStepN (n - d) (by omega) (.hash :: List.replicate n .b)
      have hsub : n - d - nrbDa (ts.take a.val ++ ts.drop b.val) = n - nrbDa ts := by omega
      rw [hsub] at hs_run
      have htot := nrStepN_trans' hs_run hrem
      by_cases hd : 0 < d
      · exact hnot_neq (n - d) n (by omega) (mem_nr_of_steps' hL htot.to_nrSteps)
      · have hd0 : d = 0 := by omega
        rw [hd0, Nat.sub_zero] at htot
        exact hmin _ (by omega) htot
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
    · exact hsplice i j hlt hst
    · exact hsplice j i hlt hst.symm
  | succ rem ih =>
    intro t ht s₀ ts nRem hlen htrace hsteps hrem
    have hda_le : nrbDa ts ≤ t := hlen ▸ htrace.da_le_len
    cases hrem with
    | @step n₁ _ _ _ hstep hrest =>
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨q₁, x, c, y, hv, hc_eq, hx, hc, hq₁⟩ |
        ⟨r, targets, hc_eq, hvt, hend, hr⟩ |
        ⟨_, hvt, hend⟩
      · by_cases htb : BHash.b ∈ M.translucent s₀
        · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible htb hx hc hv
          have hc_h : c = .hash := by cases c with | b => exact absurd htb hc | hash => rfl
          subst hc_h
          have hx'_nil : x' = [] := by
            cases x' with
            | nil => rfl
            | cons d ds =>
              simp only [List.cons_append, List.cons.injEq] at hsuf
              exact absurd (hsuf.1 ▸ hx d (by simp)) hc
          subst hx'_nil
          simp only [List.nil_append, List.cons.injEq] at hsuf
          have hy_eq : y = List.replicate n .b := hsuf.2.symm
          subst hy_eq
          rw [hc_eq, List.nil_append, List.append_nil] at hrest
          have hq₁_acc : NRStepsPlus M
              (.running (List.replicate (n - nrbDa ts) .b) q₁ (List.replicate n .b ++ []))
              .accept :=
            TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest.to_nrSteps)
          obtain ⟨x₂, hx₂_le, q₂, hcb, hq₂_acc, hterm⟩ := extract_pureLetterChain hq₁_acc
          simp only [List.append_nil] at hq₂_acc
          by_cases hbig : K ≤ x₂
          · obtain ⟨x₂', hx₂'_lt, _, hcb'⟩ := hcb.pump hbig
            set d := x₂ - x₂'
            have s1 :=
              (htrace.to_nrStepN n (by omega) (.hash :: List.replicate (n - d) .b)).to_nrSteps
            have s2 := NRStep.consume (M := M) [] s₀ q₁ (List.replicate (n - nrbDa ts) .b)
              .hash (List.replicate (n - d) .b)
              (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb) hc hq₁
            have heq : n - d - x₂' = n - x₂ := by omega
            have s3 : NRSteps M
                (.running (List.replicate (n - nrbDa ts) .b) q₁ (List.replicate (n - d) .b))
                (.running (List.replicate (n - nrbDa ts) .b) q₂ (List.replicate (n - x₂) .b)) := by
              rw [← heq]
              simpa using hcb'.to_nrSteps (by omega) (List.replicate (n - nrbDa ts) .b) []
            have htot := s1.trans (Relation.ReflTransGen.head (by simpa using s2)
              (s3.trans hq₂_acc.to_reflTransGen))
            exact hnot_neq n (n - d) (by omega) (mem_nr_of_steps' hL htot)
          · push Not at hbig
            have htb₂ : BHash.b ∈ M.translucent q₂ := by
              rcases hterm with rfl | h
              · omega
              · exact h
            obtain ⟨_, _, hrun₂⟩ := exists_nrStepN_of_nrStepsPlus hq₂_acc
            cases hrun₂ with
            | step hstep₂ hrest₂ =>
              rcases TranslucentNFA.nrStep_running_cases hstep₂ with
                ⟨_, _, cb, _, hvb, _, _, hcb_not, _⟩ |
                ⟨r₂, targets₂, hc2_eq, _, hend₂, hr₂⟩ |
                ⟨_, _, hend₂⟩
              · have hcb_eq : cb = .b :=
                  (List.mem_replicate.1 (by rw [hvb]; simp :
                    cb ∈ List.replicate (n - x₂) BHash.b)).2
                subst hcb_eq; exact absurd htb₂ hcb_not
              · rw [hc2_eq] at hrest₂
                have s1 := (htrace.to_nrStepN (n + 1) (by omega)
                  (.hash :: List.replicate (n - 1) .b)).to_nrSteps
                have s2 := NRStep.consume (M := M) [] s₀ q₁ (List.replicate (n + 1 - nrbDa ts) .b)
                  .hash (List.replicate (n - 1) .b)
                  (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb) hc hq₁
                have s3 : NRSteps M
                    (.running (List.replicate (n + 1 - nrbDa ts) .b) q₁ (List.replicate (n - 1) .b))
                    (.running (List.replicate (n + 1 - nrbDa ts) .b) q₂
                      (List.replicate (n - 1 - x₂) .b)) := by
                  simpa using hcb.to_nrSteps (by omega) (List.replicate (n + 1 - nrbDa ts) .b) []
                have s4 : NRStep M
                    (.running (List.replicate (n + 1 - nrbDa ts) .b) q₂
                      (List.replicate (n - 1 - x₂) .b))
                    (.running [] r₂
                      (List.replicate (n - nrbDa ts) .b ++ List.replicate (n - x₂) .b)) := by
                  have hmerge : List.replicate (n + 1 - nrbDa ts) BHash.b ++
                      List.replicate (n - 1 - x₂) .b =
                      List.replicate (n - nrbDa ts) .b ++ List.replicate (n - x₂) .b := by
                    rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
                  rw [← hmerge]
                  exact NRStep.returnEnd (M := M) _ q₂ r₂ _ targets₂
                    (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb₂) hend₂ hr₂
                have htot := s1.trans (Relation.ReflTransGen.head (by simpa using s2)
                  (s3.trans (Relation.ReflTransGen.head s4 hrest₂.to_nrSteps)))
                exact hnot_neq (n + 1) (n - 1) (by omega) (mem_nr_of_steps' hL htot)
              · have s1 := (htrace.to_nrStepN (n + 1) (by omega)
                  (.hash :: List.replicate n .b)).to_nrSteps
                have s2 := NRStep.consume (M := M) [] s₀ q₁ (List.replicate (n + 1 - nrbDa ts) .b)
                  .hash (List.replicate n .b)
                  (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb) hc hq₁
                have s3 : NRSteps M
                    (.running (List.replicate (n + 1 - nrbDa ts) .b) q₁ (List.replicate n .b))
                    (.running (List.replicate (n + 1 - nrbDa ts) .b) q₂
                      (List.replicate (n - x₂) .b)) := by
                  simpa using hcb.to_nrSteps hx₂_le (List.replicate (n + 1 - nrbDa ts) .b) []
                have s4 := NRStep.acceptEnd (M := M) (List.replicate (n + 1 - nrbDa ts) .b) q₂
                  (List.replicate (n - x₂) .b)
                  (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb₂) hend₂
                have htot := s1.trans (Relation.ReflTransGen.head (by simpa using s2)
                  (s3.trans (Relation.ReflTransGen.single s4)))
                exact hnot_neq (n + 1) n (by omega) (mem_nr_of_steps' hL htot)
        · have hx_nil : x = [] := by
            cases x with
            | nil => rfl
            | cons d ds =>
              have h1 : n - nrbDa ts = (n - nrbDa ts - 1) + 1 := by omega
              have hrep : List.replicate (n - nrbDa ts) BHash.b =
                  .b :: List.replicate (n - nrbDa ts - 1) .b := by
                conv_lhs => rw [h1, List.replicate_succ]
              rw [hrep, List.cons_append, List.cons_append, List.cons.injEq] at hv
              exact absurd (hv.1 ▸ hx d List.mem_cons_self) htb
          subst hx_nil
          have hcy : c = .b ∧
              y = List.replicate (n - nrbDa ts - 1) .b ++ .hash :: List.replicate n .b := by
            have h1 : n - nrbDa ts = (n - nrbDa ts - 1) + 1 := by omega
            have hrep : List.replicate (n - nrbDa ts) BHash.b =
                .b :: List.replicate (n - nrbDa ts - 1) .b := by
              conv_lhs => rw [h1, List.replicate_succ]
            rw [hrep, List.cons_append, List.nil_append, List.cons.injEq] at hv
            exact ⟨hv.1.symm, hv.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hcy
          rw [hc_eq, List.nil_append] at hrest
          have htrace' : NRBPrefixTrace M M.start q₁ (ts ++ [(q₁, 1)]) :=
            htrace.append ⟨NRBPrefixStep.consumeB htb hq₁, rfl⟩
          have hda' : nrbDa (ts ++ [(q₁, 1)]) = nrbDa ts + 1 := by simp [nrbDa]
          exact ih (t + 1) (by omega) q₁ (ts ++ [(q₁, 1)]) n₁ (by simp [hlen]) htrace' (by omega)
            (by have hsub : n - nrbDa ts - 1 = n - nrbDa (ts ++ [(q₁, 1)]) := by omega
                rwa [hsub] at hrest)
      · have hall : ∀ z : BHash, z ∈ M.translucent s₀ := fun z => by
          cases z with
          | b => exact hvt .b (by simp [List.mem_replicate])
          | hash => exact hvt .hash (by simp)
        rw [hc_eq, List.nil_append] at hrest
        have htrace' : NRBPrefixTrace M M.start r (ts ++ [(r, 0)]) :=
          htrace.append ⟨NRBPrefixStep.retAll hall hend hr, rfl⟩
        have hda' : nrbDa (ts ++ [(r, 0)]) = nrbDa ts := by simp [nrbDa]
        exact ih (t + 1) (by omega) r (ts ++ [(r, 0)]) n₁ (by simp [hlen]) htrace' (by omega)
          (by rwa [hda'])
      · have hall : ∀ z : BHash, z ∈ M.translucent s₀ := fun z => by
          cases z with
          | b => exact hvt .b (by simp [List.mem_replicate])
          | hash => exact hvt .hash (by simp)
        have s1 := (htrace.to_nrStepN (n + 1) (by omega) (.hash :: List.replicate n .b)).to_nrSteps
        have s2 := NRStep.acceptEnd (M := M) [] s₀
          (List.replicate (n + 1 - nrbDa ts) .b ++ .hash :: List.replicate n .b)
          (fun z _ => hall z) hend
        exact hnot_neq (n + 1) n (by omega)
          (mem_nr_of_steps' hL (s1.trans (Relation.ReflTransGen.single s2)))

/-- **Theorem 10** (`lem:invhom2:neg`, deterministic part): `ℒ(nrDFAwtl)` is not closed under
inverse non-erasing homomorphism. -/
theorem nrdfawtl_not_closed_inv_nonerasing_hom :
    ∃ (L : Language ACHash) (h : Language.Hom BHash ACHash),
      IsNRDFAwtlLanguage L ∧ IsNonErasing h ∧ ¬ IsNRDFAwtlLanguage (L.preimage h) :=
  ⟨langAC, homAC, langAC_isNRDFAwtlLanguage, homAC_isNonErasing, by
    rw [langAC_preimage_homAC]
    exact fun h => bnHashBn_not_isNRNFAwtlLanguage (isNRNFAwtlLanguage_of_isNRDFAwtlLanguage h)⟩

/-- **Theorem 10** (`lem:invhom2:neg`, nondeterministic part): `ℒ(nrNFAwtl)` is not closed under
inverse non-erasing homomorphism. -/
theorem nrnfawtl_not_closed_inv_nonerasing_hom :
    ∃ (L : Language ACHash) (h : Language.Hom BHash ACHash),
      IsNRNFAwtlLanguage L ∧ IsNonErasing h ∧ ¬ IsNRNFAwtlLanguage (L.preimage h) :=
  ⟨langAC, homAC, isNRNFAwtlLanguage_of_isNRDFAwtlLanguage langAC_isNRDFAwtlLanguage,
    homAC_isNonErasing, by rw [langAC_preimage_homAC]; exact bnHashBn_not_isNRNFAwtlLanguage⟩

end

end Papers.arxiv_2606_26683
