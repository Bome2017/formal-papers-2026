module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_15757.Assignments

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Switching Bound for Circulant Coefficients

This module formalizes Step 4 and the main uniform coefficient bound (`\label{thm:permanent}`,
`\label{eq:permanent}`, `\label{eq:two}`, `\label{eq:three}`, Section 4), the Appendix C
quaternary binomial ratio bound (`quaternaryBinomRatio_le_inv_sub_one`), and the Appendix D.3
switching and equality-family examples (`\label{ex:switching}`) from Julius A. Zeiss, *"Optimal
entanglement-assisted source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».card_validAssignments_mul_sub_one_le_of_two_le_le_sub_two`:
  Step 4, Case 1 ($2 \le r_c \le q\ell - 2$).
* `Papers.«arxiv-2609.15757».validAssignments_eq_empty_of_count_eq_sub_one`:
  Step 4, Case 2 ($r_c = q\ell - 1$).
* `Papers.«arxiv-2609.15757».card_validAssignments_mul_sub_one_le_of_forall_le_one`:
  Step 4, Case 3 ($\forall c, r_c \le 1$, forcing $\ell = 1$ and $q$ odd).
* `Papers.«arxiv-2609.15757».card_validAssignments_mul_sub_one_le`,
  `Papers.«arxiv-2609.15757».card_validAssignments_le_div_sub_one`:
  the uniform coefficient bound $|E_r| \le \frac{1}{n-1}\binom{n}{r_0, \ldots, r_{q-1}}$.
* `Papers.«arxiv-2609.15757».quaternaryBinomRatio`,
  `Papers.«arxiv-2609.15757».quaternaryBinomRatio_symm`,
  `Papers.«arxiv-2609.15757».quaternaryBinomRatio_one`,
  `Papers.«arxiv-2609.15757».quaternaryBinomRatio_le_inv_sub_one`.
* `Papers.«arxiv-2609.15757».equalityFamilyComp`,
  `Papers.«arxiv-2609.15757».multinomialCount_equalityFamilyComp`,
  `Papers.«arxiv-2609.15757».card_validAssignments_equalityFamilyComp`,
  `Papers.«arxiv-2609.15757».card_invalidAssignments_equalityFamilyComp`.

## Source correspondence

* Step 4, Cases 1–3 (`\label{eq:two}`, `\label{eq:three}`, Section 4):
  `card_validAssignments_mul_sub_one_le_of_two_le_le_sub_two`,
  `validAssignments_eq_empty_of_count_eq_sub_one`,
  `card_validAssignments_mul_sub_one_le_of_forall_le_one`.
* `\label{thm:permanent}`, `\label{eq:permanent}` (Section 4):
  `card_validAssignments_mul_sub_one_le`, `card_validAssignments_le_div_sub_one`.
* Appendix C quaternary binomial ratio estimate: `quaternaryBinomRatio`,
  `quaternaryBinomRatio_symm`, `quaternaryBinomRatio_one`,
  `quaternaryBinomRatio_le_inv_sub_one`.
* `\label{ex:switching}` (Appendix D.3): `card_assignmentsOfComp_three_one`,
  `card_validAssignments_three_one`, `card_invalidAssignments_three_one`,
  `equalityFamilyComp`, `multinomialCount_equalityFamilyComp`,
  `card_validAssignments_equalityFamilyComp`, `card_invalidAssignments_equalityFamilyComp`,
  `multinomialCount_equalityFamilyComp_six`, `card_validAssignments_equalityFamilyComp_six`,
  `card_invalidAssignments_equalityFamilyComp_six`.

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_15757

/-! ### 1. Step 4, Case 1: A Letter Occurs Between 2 and n - 2 Times -/

private theorem card_four_le {α : Type*} [DecidableEq α] (a₁ a₂ a₃ a₄ : α) :
    ({a₁, a₂, a₃, a₄} : Finset α).card ≤ 4 :=
  (card_insert_le a₁ _).trans (Nat.add_le_add_right ((card_insert_le a₂ _).trans
    (Nat.add_le_add_right ((card_insert_le a₃ _).trans (by simp)) 1)) 1)

private theorem card_six_le {α : Type*} [DecidableEq α] (a₁ a₂ a₃ a₄ a₅ a₆ : α) :
    ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset α).card ≤ 6 :=
  (card_insert_le a₁ _).trans (Nat.add_le_add_right ((card_insert_le a₂ _).trans
    (Nat.add_le_add_right (card_four_le a₃ a₄ a₅ a₆) 1)) 1)

private def letterPermitted {ℓ q : ℕ} (c : ZMod q) (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) : Prop :=
  (w u = c ∧ w v ≠ c) ∨ (w u ≠ c ∧ w v = c)

private instance instDecidableLetterPermitted {ℓ q : ℕ} (c : ZMod q)
    (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    Decidable (letterPermitted c w u v) :=
  inferInstanceAs (Decidable ((w u = c ∧ w v ≠ c) ∨ (w u ≠ c ∧ w v = c)))

private lemma not_letterPermitted_of_eq {ℓ q : ℕ} {v_inv : BlockPos ℓ q → ZMod q} {c : ZMod q}
    {x y : BlockPos ℓ q} (hx : v_inv x = c) (hy : v_inv y = c) :
    ¬ ((v_inv x = c ∧ v_inv y ≠ c) ∨ (v_inv x ≠ c ∧ v_inv y = c)) := by
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> contradiction

private lemma not_letterPermitted_of_ne {ℓ q : ℕ} {v_inv : BlockPos ℓ q → ZMod q} {c : ZMod q}
    {x y : BlockPos ℓ q} (hx : v_inv x ≠ c) (hy : v_inv y ≠ c) :
    ¬ ((v_inv x = c ∧ v_inv y ≠ c) ∨ (v_inv x ≠ c ∧ v_inv y = c)) := by
  rintro (⟨h, _⟩ | ⟨_, h⟩) <;> contradiction

private theorem card_permittedPairs_letterPermitted {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    (hr : IsComposition (q * ℓ) r) (c : ZMod q)
    {w : BlockPos ℓ q → ZMod q} (hw : w ∈ assignmentsOfComp ℓ q r) :
    (permittedPairs (letterPermitted c) w).card = 2 * (r c * (q * ℓ - r c)) := by
  rw [mem_assignmentsOfComp] at hw
  let A : Finset (BlockPos ℓ q) := univ.filter (fun x ↦ w x = c)
  let B : Finset (BlockPos ℓ q) := univ.filter (fun x ↦ w x ≠ c)
  have hA : A.card = r c := by
    have hc : freqComp w c = r c := by rw [hw]
    simpa [A, freqComp_apply] using hc
  have hAB : A.card + B.card = q * ℓ :=
    (card_filter_add_card_filter_not (s := univ) (fun x : BlockPos ℓ q ↦ w x = c)).trans
      (by simpa using card_blockPos ℓ q)
  have hrc_le : r c ≤ q * ℓ := le_of_isComposition hr c
  have hB : B.card = q * ℓ - r c := by omega
  have hEq : permittedPairs (letterPermitted c) w = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨u, v⟩
    simp only [mem_permittedPairs, letterPermitted, mem_union, mem_product, mem_filter, mem_univ,
      true_and, A, B]
  have hdisj : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [mem_product, mem_filter, mem_univ, true_and, A, B] at h1 h2
    exact h2.1 h1.1
  rw [hEq, card_union_of_disjoint hdisj, card_product, card_product, hA, hB]; ring

private theorem card_permittedRepairs_letterPermitted_le {ℓ q : ℕ} [NeZero q]
    (c : ZMod q) (v_inv : BlockPos ℓ q → ZMod q) :
    (permittedRepairs (letterPermitted c) v_inv).card ≤ 4 := by
  by_cases hne_empty : (permittedRepairs (letterPermitted c) v_inv).Nonempty
  · rcases hne_empty with ⟨⟨u, v⟩, huv_mem⟩
    rw [mem_permittedRepairs] at huv_mem
    rcases huv_mem with ⟨hperm_uv, hval_w⟩
    set w := swapAssignment v_inv u v
    have hvinv : v_inv = swapAssignment w u v := (swapAssignment_swapAssignment v_inv u v).symm
    have hwuv : w u ≠ w v := by
      simp only [w, swapAssignment_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases hperm_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h ↦ h2 (h.trans h1)
      · exact fun h ↦ h1 (h.symm.trans h2)
    obtain ⟨u₀, hu₀⟩ := hval_w.2 (targetMap v_inv u)
    obtain ⟨v₀, hv₀⟩ := hval_w.2 (targetMap v_inv v)
    have hu₀' : targetMap w u₀ = targetMap (swapAssignment w u v) u := by rw [← hvinv, hu₀]
    have hv₀' : targetMap w v₀ = targetMap (swapAssignment w u v) v := by rw [← hvinv, hv₀]
    have hu₀u : u₀ ≠ u := fun h ↦
      targetMap_swapAssignment_ne_old_left hval_w hwuv u (by rw [← hu₀', h])
    have hu₀v : u₀ ≠ v := fun h ↦
      targetMap_swapAssignment_ne_old_right hval_w hwuv u (by rw [← hu₀', h])
    have hv₀u : v₀ ≠ u := fun h ↦
      targetMap_swapAssignment_ne_old_left hval_w hwuv v (by rw [← hv₀', h])
    have hv₀v : v₀ ≠ v := fun h ↦
      targetMap_swapAssignment_ne_old_right hval_w hwuv v (by rw [← hv₀', h])
    have htu₀ : targetMap v_inv u₀ = targetMap v_inv u := by
      calc
        targetMap v_inv u₀ = targetMap (swapAssignment w u v) u₀ := by rw [hvinv]
        _ = targetMap w u₀ := targetMap_swapAssignment_of_ne_of_ne w hu₀u hu₀v
        _ = targetMap v_inv u := hu₀
    have htv₀ : targetMap v_inv v₀ = targetMap v_inv v := by
      calc
        targetMap v_inv v₀ = targetMap (swapAssignment w u v) v₀ := by rw [hvinv]
        _ = targetMap w v₀ := targetMap_swapAssignment_of_ne_of_ne w hv₀u hv₀v
        _ = targetMap v_inv v := hv₀
    by_cases hne : targetMap (swapAssignment w u v) u ≠ targetMap (swapAssignment w u v) v
    · have hloc : ∀ u' v', (u', v') ∈ permittedRepairs (letterPermitted c) v_inv →
          ((u' = u ∨ u' = u₀) ∧ (v' = v ∨ v' = v₀)) ∨
            ((u' = v ∨ u' = v₀) ∧ (v' = u ∨ v' = u₀)) := by
        intro u' v' hmem
        rw [mem_permittedRepairs] at hmem
        have hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v') := by
          simpa [← hvinv] using hmem.2
        simpa using repair_mem_of_ne_new_targets hval_w hwuv hu₀' hv₀' hne hrep
      rcases hperm_uv with ⟨huc, hvc⟩ | ⟨huc, hvc⟩
      · have hu₀c : v_inv u₀ ≠ c := fun h ↦
          hu₀u (eq_of_targetMap_eq_of_apply_eq v_inv h huc htu₀)
        by_cases hv₀c : v_inv v₀ = c
        · refine (card_le_card (t := {(u, v), (v, u), (u₀, v₀), (v₀, u₀)}) ?_).trans
            (card_four_le _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · exact False.elim (not_letterPermitted_of_eq huc hv₀c hp)
          · exact False.elim (not_letterPermitted_of_ne hu₀c hvc hp)
          · simp
          · simp
          · exact False.elim (not_letterPermitted_of_ne hvc hu₀c hp)
          · exact False.elim (not_letterPermitted_of_eq hv₀c huc hp)
          · simp
        · refine (card_le_card (t := {(u, v), (v, u), (u, v₀), (v₀, u)}) ?_).trans
            (card_four_le _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · simp
          · exact False.elim (not_letterPermitted_of_ne hu₀c hvc hp)
          · exact False.elim (not_letterPermitted_of_ne hu₀c hv₀c hp)
          · simp
          · exact False.elim (not_letterPermitted_of_ne hvc hu₀c hp)
          · simp
          · exact False.elim (not_letterPermitted_of_ne hv₀c hu₀c hp)
      · have hv₀c : v_inv v₀ ≠ c := fun h ↦
          hv₀v (eq_of_targetMap_eq_of_apply_eq v_inv h hvc htv₀)
        by_cases hu₀c : v_inv u₀ = c
        · refine (card_le_card (t := {(u, v), (v, u), (u₀, v₀), (v₀, u₀)}) ?_).trans
            (card_four_le _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · exact False.elim (not_letterPermitted_of_ne huc hv₀c hp)
          · exact False.elim (not_letterPermitted_of_eq hu₀c hvc hp)
          · simp
          · simp
          · exact False.elim (not_letterPermitted_of_eq hvc hu₀c hp)
          · exact False.elim (not_letterPermitted_of_ne hv₀c huc hp)
          · simp
        · refine (card_le_card (t := {(u, v), (v, u), (u₀, v), (v, u₀)}) ?_).trans
            (card_four_le _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · exact False.elim (not_letterPermitted_of_ne huc hv₀c hp)
          · simp
          · exact False.elim (not_letterPermitted_of_ne hu₀c hv₀c hp)
          · simp
          · simp
          · exact False.elim (not_letterPermitted_of_ne hv₀c huc hp)
          · exact False.elim (not_letterPermitted_of_ne hv₀c hu₀c hp)
    · push Not at hne
      have hloc : ∀ u' v', (u', v') ∈ permittedRepairs (letterPermitted c) v_inv →
          (u' = u ∨ u' = v ∨ u' = u₀) ∧ (v' = u ∨ v' = v ∨ v' = u₀) := by
        intro u' v' hmem
        rw [mem_permittedRepairs] at hmem
        have hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v') := by
          simpa [← hvinv] using hmem.2
        simpa using repair_mem_of_eq_new_targets hval_w hwuv hu₀' hne hrep
      rcases hperm_uv with ⟨huc, hvc⟩ | ⟨huc, hvc⟩
      · have hu₀c : v_inv u₀ ≠ c := fun h ↦
          hu₀u (eq_of_targetMap_eq_of_apply_eq v_inv h huc htu₀)
        refine (card_le_card (t := {(u, v), (v, u), (u, u₀), (u₀, u)}) ?_).trans
          (card_four_le _ _ _ _)
        rintro ⟨u', v'⟩ hmem
        have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
        have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
        rcases hloc u' v' hmem with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
        · exact False.elim (not_letterPermitted_of_eq huc huc hp)
        · simp
        · simp
        · simp
        · exact False.elim (not_letterPermitted_of_ne hvc hvc hp)
        · exact False.elim (not_letterPermitted_of_ne hvc hu₀c hp)
        · simp
        · exact False.elim (not_letterPermitted_of_ne hu₀c hvc hp)
        · exact False.elim (not_letterPermitted_of_ne hu₀c hu₀c hp)
      · have htv : targetMap v_inv u₀ = targetMap v_inv v :=
          htu₀.trans (by simpa [← hvinv] using hne)
        have hu₀c : v_inv u₀ ≠ c := fun h ↦
          hu₀v (eq_of_targetMap_eq_of_apply_eq v_inv h hvc htv)
        refine (card_le_card (t := {(u, v), (v, u), (v, u₀), (u₀, v)}) ?_).trans
          (card_four_le _ _ _ _)
        rintro ⟨u', v'⟩ hmem
        have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
        have hp : (v_inv u' = c ∧ v_inv v' ≠ c) ∨ (v_inv u' ≠ c ∧ v_inv v' = c) := hmem'.1
        rcases hloc u' v' hmem with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
        · exact False.elim (not_letterPermitted_of_ne huc huc hp)
        · simp
        · exact False.elim (not_letterPermitted_of_ne huc hu₀c hp)
        · simp
        · exact False.elim (not_letterPermitted_of_eq hvc hvc hp)
        · simp
        · exact False.elim (not_letterPermitted_of_ne hu₀c huc hp)
        · simp
        · exact False.elim (not_letterPermitted_of_ne hu₀c hu₀c hp)
  · rw [not_nonempty_iff_eq_empty] at hne_empty; simp [hne_empty]

/-- Step 4, Case 1: if some letter $c$ occurs between $2$ and $q\ell - 2$ times, then
$(q\ell - 1)|E_r| \le |W_r|$. -/
theorem card_validAssignments_mul_sub_one_le_of_two_le_le_sub_two {ℓ q : ℕ} [NeZero q]
    {r : ZMod q → ℕ} (hr : IsComposition (q * ℓ) r) {c : ZMod q}
    (hc1 : 2 ≤ r c) (hc2 : r c ≤ q * ℓ - 2) :
    (q * ℓ - 1) * (validAssignments ℓ q r).card ≤ (assignmentsOfComp ℓ q r).card := by
  have h_ne : ∀ w ∈ validAssignments ℓ q r, ∀ u v, letterPermitted c w u v → w u ≠ w v := by
    rintro w _ u v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact fun h ↦ h2 (h.symm.trans h1)
    · exact fun h ↦ h1 (h.trans h2)
  have h_swap : ∀ w ∈ assignmentsOfComp ℓ q r, ∀ u v,
      letterPermitted c (swapAssignment w u v) u v ↔ letterPermitted c w u v := by
    intro w _ u v
    simp only [letterPermitted, swapAssignment_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    tauto
  have hd : ∀ w ∈ validAssignments ℓ q r,
      2 * (r c * (q * ℓ - r c)) ≤ (permittedPairs (letterPermitted c) w).card := by
    intro w hw
    rw [card_permittedPairs_letterPermitted hr c (mem_assignmentsOfComp.mpr
      (mem_validAssignments.mp hw).1)]
  have hR : ∀ v ∈ invalidAssignments ℓ q r,
      (permittedRepairs (letterPermitted c) v).card ≤ 4 :=
    fun v _ ↦ card_permittedRepairs_letterPermitted_le c v
  have hswitch :=
    add_mul_card_validAssignments_le_mul_card_assignmentsOfComp r (letterPermitted c)
      h_ne h_swap hd hR
  have hprod : 2 * (q * ℓ - 2) ≤ r c * (q * ℓ - r c) := by
    set a := r c - 2
    set b := q * ℓ - 2 - r c
    have h1 : r c = a + 2 := by omega
    have h2 : q * ℓ - r c = b + 2 := by omega
    have h3 : q * ℓ - 2 = a + b + 2 := by omega
    rw [h2, h1, h3]
    have h4 : 2 * (a + b + 2) + a * b = (a + 2) * (b + 2) := by ring
    omega
  have h4 : 4 * (q * ℓ - 1) ≤ 2 * (r c * (q * ℓ - r c)) + 4 := by omega
  have hmul :
      4 * ((q * ℓ - 1) * (validAssignments ℓ q r).card) ≤
        4 * (assignmentsOfComp ℓ q r).card := by
    calc
      4 * ((q * ℓ - 1) * (validAssignments ℓ q r).card)
        = (4 * (q * ℓ - 1)) * (validAssignments ℓ q r).card := by ring
      _ ≤ (2 * (r c * (q * ℓ - r c)) + 4) * (validAssignments ℓ q r).card :=
        Nat.mul_le_mul_right _ h4
      _ ≤ 4 * (assignmentsOfComp ℓ q r).card := hswitch
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-! ### 2. Step 4, Cases 2–3 and the Uniform Coefficient Bound (Theorem 4.1) -/

/-- Step 4, Case 2: if some letter $c$ occurs $q\ell - 1$ times (with $q\ell \ge 1$), then no valid
assignment has composition $r$, i.e., $E_r = \varnothing$. -/
theorem validAssignments_eq_empty_of_count_eq_sub_one {ℓ q : ℕ} [NeZero q]
    {r : ZMod q → ℕ} (hn : 1 ≤ q * ℓ) {c : ZMod q} (hc : r c = q * ℓ - 1) :
    validAssignments ℓ q r = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_validAssignments] at hw
  rcases hw with ⟨hcomp, hval⟩
  let S : Finset (BlockPos ℓ q) := univ.filter (fun x ↦ w x ≠ c)
  have hScard : S.card = 1 := by
    have h1 := card_filter_add_card_filter_not (s := univ) (fun x : BlockPos ℓ q ↦ w x = c)
    have h2 : (univ.filter (fun x : BlockPos ℓ q ↦ w x = c)).card = q * ℓ - 1 := by
      have hfc : freqComp w c = q * ℓ - 1 := by rw [hcomp, hc]
      simpa [freqComp_apply] using hfc
    have h3 : (univ : Finset (BlockPos ℓ q)).card = q * ℓ := by simpa using card_blockPos ℓ q
    have h1' : (univ.filter (fun x : BlockPos ℓ q ↦ w x = c)).card + S.card =
        (univ : Finset (BlockPos ℓ q)).card := h1
    omega
  obtain ⟨u₀, hu₀⟩ := card_eq_one.mp hScard
  have hmemS : ∀ x : BlockPos ℓ q, w x ≠ c ↔ x = u₀ := by
    intro x
    have hx : x ∈ S ↔ x ∈ ({u₀} : Finset (BlockPos ℓ q)) := by rw [hu₀]
    simpa [S] using hx
  have hwu₀ : w u₀ ≠ c := (hmemS u₀).mpr rfl
  let v₀ : BlockPos ℓ q := (u₀.1, u₀.2 + w u₀ - c)
  have hshift : fixedShift c v₀ = targetMap w u₀ := by ext <;> simp [v₀]
  have hv₀_ne : v₀ ≠ u₀ := by
    intro hEq; rw [hEq, targetMap_eq_fixedShift] at hshift
    exact hwu₀ (fixedShift_right_injective u₀ hshift).symm
  have hwv₀ : w v₀ = c := by by_contra hne; exact hv₀_ne ((hmemS v₀).mp hne)
  have htarget : targetMap w v₀ = targetMap w u₀ := by
    rw [targetMap_eq_fixedShift, hwv₀, hshift]
  exact hv₀_ne (hval.1 htarget)

private theorem injective_of_mem_assignmentsOfComp_of_forall_eq_one {ℓ q : ℕ} [NeZero q]
    {r : ZMod q → ℕ} (hr1 : ∀ c : ZMod q, r c = 1)
    {w : BlockPos ℓ q → ZMod q} (hw : w ∈ assignmentsOfComp ℓ q r) :
    Function.Injective w := by
  rw [mem_assignmentsOfComp] at hw
  intro x₁ x₂ hEq
  have hcard : (univ.filter (fun x : BlockPos ℓ q ↦ w x = w x₁)).card ≤ 1 := by
    have h1 : freqComp w (w x₁) = 1 := by rw [hw, hr1]
    rw [freqComp_apply] at h1; omega
  exact card_le_one.mp hcard x₁ (mem_filter.mpr ⟨mem_univ x₁, rfl⟩)
    x₂ (mem_filter.mpr ⟨mem_univ x₂, hEq.symm⟩)

private theorem repair_new_target_eq_old {q : ℕ} {w : BlockPos 1 q → ZMod q}
    (hw : IsValidAssignment w) {u v p s : BlockPos 1 q} (hwuv : w u ≠ w v)
    (hs : targetMap (swapAssignment w u v) s = targetMap (swapAssignment w u v) v)
    (hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) p s)) :
    p.2 - s.2 = (targetMap w u).2 - (targetMap (swapAssignment w u v) v).2 ∨
      p.2 - s.2 = (targetMap w v).2 - (targetMap (swapAssignment w u v) v).2 := by
  set v_inv := swapAssignment w u v
  obtain ⟨x₁, hx₁⟩ := hrep.2 (targetMap w u)
  obtain ⟨x₂, hx₂⟩ := hrep.2 (targetMap w v)
  have hx₁_mem : x₁ = p ∨ x₁ = s := by
    by_contra h; push Not at h
    rw [targetMap_swapAssignment_of_ne_of_ne v_inv h.1 h.2] at hx₁
    exact targetMap_swapAssignment_ne_old_left hw hwuv x₁ hx₁
  have hx₂_mem : x₂ = p ∨ x₂ = s := by
    by_contra h; push Not at h
    rw [targetMap_swapAssignment_of_ne_of_ne v_inv h.1 h.2] at hx₂
    exact targetMap_swapAssignment_ne_old_right hw hwuv x₂ hx₂
  have hx₁₂ : x₁ ≠ x₂ := fun hEq ↦
    (ne_of_apply_ne w hwuv) (hw.1 ((hEq ▸ hx₁).symm.trans hx₂))
  have hp_eq : p = x₁ ∨ p = x₂ := by
    rcases hx₁_mem with rfl | rfl
    · exact Or.inl rfl
    · rcases hx₂_mem with rfl | rfl
      · exact Or.inr rfl
      · exact (hx₁₂ rfl).elim
  have hvs : v_inv s = (targetMap v_inv v).2 - s.2 := by
    have hs2 : s.2 + v_inv s = (targetMap v_inv v).2 := congr_arg Prod.snd hs
    linear_combination hs2
  have hp_snd : (targetMap (swapAssignment v_inv p s) p).2 =
      p.2 - s.2 + (targetMap v_inv v).2 := by
    rw [targetMap_swapAssignment_left, fixedShift_apply, hvs]; ring
  rcases hp_eq with rfl | rfl
  · left
    have h1 := congr_arg Prod.snd hx₁
    rw [hp_snd] at h1; linear_combination h1
  · right
    have h2 := congr_arg Prod.snd hx₂
    rw [hp_snd] at h2; linear_combination h2

private theorem not_all_four_repairs_of_odd {q : ℕ} (hodd : Odd q)
    {w : BlockPos 1 q → ZMod q} (hw : IsValidAssignment w)
    {u v u₀ v₀ : BlockPos 1 q} (hwuv : w u ≠ w v)
    (hu₀u : u₀ ≠ u) (hv₀v : v₀ ≠ v)
    (htv₀ : targetMap (swapAssignment w u v) v₀ = targetMap (swapAssignment w u v) v)
    (h11 : IsValidAssignment (swapAssignment (swapAssignment w u v) u v))
    (h12 : IsValidAssignment (swapAssignment (swapAssignment w u v) u v₀))
    (h21 : IsValidAssignment (swapAssignment (swapAssignment w u v) u₀ v))
    (h22 : IsValidAssignment (swapAssignment (swapAssignment w u v) u₀ v₀)) :
    False := by
  set v_inv := swapAssignment w u v
  set h : ZMod q := (targetMap w u).2 - (targetMap v_inv v).2
  set k : ZMod q := (targetMap w v).2 - (targetMap v_inv v).2
  have huv : u ≠ v := ne_of_apply_ne w hwuv
  have hhk : h ≠ k := fun hEq ↦
    huv (hw.1 (Prod.ext (Subsingleton.elim _ _) (sub_left_inj.mp hEq)))
  have hp12 : u.2 ≠ u₀.2 := fun hEq ↦ hu₀u (Prod.ext (Subsingleton.elim _ _) hEq.symm)
  have hs12 : v.2 ≠ v₀.2 := fun hEq ↦ hv₀v (Prod.ext (Subsingleton.elim _ _) hEq.symm)
  have d11 := repair_new_target_eq_old hw hwuv rfl h11
  have d12 := repair_new_target_eq_old hw hwuv htv₀ h12
  have d21 := repair_new_target_eq_old hw hwuv rfl h21
  have d22 := repair_new_target_eq_old hw hwuv htv₀ h22
  change u.2 - v.2 = h ∨ u.2 - v.2 = k at d11
  change u.2 - v₀.2 = h ∨ u.2 - v₀.2 = k at d12
  change u₀.2 - v.2 = h ∨ u₀.2 - v.2 = k at d21
  change u₀.2 - v₀.2 = h ∨ u₀.2 - v₀.2 = k at d22
  have hne_row1 : u.2 - v.2 ≠ u.2 - v₀.2 := fun hEq ↦ hs12 (by linear_combination -hEq)
  have hne_row2 : u₀.2 - v.2 ≠ u₀.2 - v₀.2 := fun hEq ↦ hs12 (by linear_combination -hEq)
  have hne_col1 : u.2 - v.2 ≠ u₀.2 - v.2 := fun hEq ↦ hp12 (by linear_combination hEq)
  have hne_col2 : u.2 - v₀.2 ≠ u₀.2 - v₀.2 := fun hEq ↦ hp12 (by linear_combination hEq)
  have h2hk : (2 : ZMod q) * (h - k) = 0 := by
    rcases d11 with h1 | h1 <;> rcases d12 with h2 | h2
    · exact (hne_row1 (h1.trans h2.symm)).elim
    · rcases d21 with h3 | h3
      · exact (hne_col1 (h1.trans h3.symm)).elim
      · rcases d22 with h4 | h4
        · calc
            (2 : ZMod q) * (h - k) = (h - k) - (k - h) := by ring
            _ = ((u.2 - v.2) - (u.2 - v₀.2)) - ((u₀.2 - v.2) - (u₀.2 - v₀.2)) := by
              rw [h1, h2, h3, h4]
            _ = 0 := by ring
        · exact (hne_row2 (h3.trans h4.symm)).elim
    · rcases d21 with h3 | h3
      · rcases d22 with h4 | h4
        · exact (hne_row2 (h3.trans h4.symm)).elim
        · calc
            (2 : ZMod q) * (h - k) = (h - k) - (k - h) := by ring
            _ = ((u.2 - v₀.2) - (u.2 - v.2)) - ((u₀.2 - v₀.2) - (u₀.2 - v.2)) := by
              rw [h1, h2, h3, h4]
            _ = 0 := by ring
      · exact (hne_col1 (h1.trans h3.symm)).elim
    · exact (hne_row1 (h1.trans h2.symm)).elim
  rcases hodd with ⟨m, hm⟩
  have hm' : (2 : ZMod q) * (m : ZMod q) + 1 = 0 := by
    have hq0 : ((2 * m + 1 : ℕ) : ZMod q) = 0 := by
      rw [← hm]
      exact ZMod.natCast_self q
    push_cast at hq0
    exact hq0
  have hzero : h - k = 0 := by
    calc
      h - k = ((2 : ZMod q) * (m : ZMod q) + 1) * (h - k) -
          (m : ZMod q) * ((2 : ZMod q) * (h - k)) := by ring
      _ = 0 * (h - k) - (m : ZMod q) * 0 := by rw [hm', h2hk]
      _ = 0 := by ring
  exact hhk (sub_eq_zero.mp hzero)

private def allPermitted {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) : Prop :=
  w u ≠ w v

private instance instDecidableAllPermitted {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) :
    Decidable (allPermitted w u v) :=
  inferInstanceAs (Decidable (w u ≠ w v))

private theorem card_permittedRepairs_allPermitted_le_six {q : ℕ} [NeZero q] (hodd : Odd q)
    (v_inv : BlockPos 1 q → ZMod q) :
    (permittedRepairs allPermitted v_inv).card ≤ 6 := by
  by_cases hne_empty : (permittedRepairs allPermitted v_inv).Nonempty
  · rcases hne_empty with ⟨⟨u, v⟩, huv_mem⟩
    rw [mem_permittedRepairs] at huv_mem
    rcases huv_mem with ⟨hperm_uv, hval_w⟩
    set w := swapAssignment v_inv u v
    have hvinv : v_inv = swapAssignment w u v := (swapAssignment_swapAssignment v_inv u v).symm
    have hwuv : w u ≠ w v := by
      simp only [w, swapAssignment_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact Ne.symm hperm_uv
    obtain ⟨u₀, hu₀⟩ := hval_w.2 (targetMap v_inv u)
    obtain ⟨v₀, hv₀⟩ := hval_w.2 (targetMap v_inv v)
    have hu₀' : targetMap w u₀ = targetMap (swapAssignment w u v) u := by rw [← hvinv, hu₀]
    have hv₀' : targetMap w v₀ = targetMap (swapAssignment w u v) v := by rw [← hvinv, hv₀]
    have hu₀u : u₀ ≠ u := fun h ↦
      targetMap_swapAssignment_ne_old_left hval_w hwuv u (by rw [← hu₀', h])
    have hu₀v : u₀ ≠ v := fun h ↦
      targetMap_swapAssignment_ne_old_right hval_w hwuv u (by rw [← hu₀', h])
    have hv₀u : v₀ ≠ u := fun h ↦
      targetMap_swapAssignment_ne_old_left hval_w hwuv v (by rw [← hv₀', h])
    have hv₀v : v₀ ≠ v := fun h ↦
      targetMap_swapAssignment_ne_old_right hval_w hwuv v (by rw [← hv₀', h])
    have htv₀ : targetMap (swapAssignment w u v) v₀ = targetMap (swapAssignment w u v) v := by
      rw [targetMap_swapAssignment_of_ne_of_ne w hv₀u hv₀v, hv₀']
    by_cases hne : targetMap (swapAssignment w u v) u ≠ targetMap (swapAssignment w u v) v
    · have hloc : ∀ u' v', (u', v') ∈ permittedRepairs allPermitted v_inv →
          ((u' = u ∨ u' = u₀) ∧ (v' = v ∨ v' = v₀)) ∨
            ((u' = v ∨ u' = v₀) ∧ (v' = u ∨ v' = u₀)) := by
        intro u' v' hmem
        rw [mem_permittedRepairs] at hmem
        have hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v') := by
          simpa [← hvinv] using hmem.2
        simpa using repair_mem_of_ne_new_targets hval_w hwuv hu₀' hv₀' hne hrep
      have h11 : IsValidAssignment (swapAssignment (swapAssignment w u v) u v) := by
        simpa [← hvinv] using hval_w
      by_cases h12 : IsValidAssignment (swapAssignment (swapAssignment w u v) u v₀)
      · by_cases h21 : IsValidAssignment (swapAssignment (swapAssignment w u v) u₀ v)
        · have h22 : ¬ IsValidAssignment (swapAssignment (swapAssignment w u v) u₀ v₀) :=
            fun h22 ↦ not_all_four_repairs_of_odd hodd hval_w hwuv hu₀u hv₀v htv₀ h11 h12 h21 h22
          have h22' : ¬ IsValidAssignment (swapAssignment v_inv u₀ v₀) := by
            simpa [← hvinv] using h22
          have h22'' : ¬ IsValidAssignment (swapAssignment v_inv v₀ u₀) := by
            rwa [swapAssignment_comm] at h22'
          refine (card_le_card (t := {(u, v), (v, u), (u, v₀), (v₀, u), (u₀, v), (v, u₀)})
            ?_).trans (card_six_le _ _ _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hval' : IsValidAssignment (swapAssignment v_inv u' v') := hmem'.2
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · simp
          · simp
          · exact False.elim (h22' hval')
          · simp
          · simp
          · simp
          · exact False.elim (h22'' hval')
        · have h21' : ¬ IsValidAssignment (swapAssignment v_inv u₀ v) := by
            simpa [← hvinv] using h21
          have h21'' : ¬ IsValidAssignment (swapAssignment v_inv v u₀) := by
            rwa [swapAssignment_comm] at h21'
          refine (card_le_card (t := {(u, v), (v, u), (u, v₀), (v₀, u), (u₀, v₀), (v₀, u₀)})
            ?_).trans (card_six_le _ _ _ _ _ _)
          rintro ⟨u', v'⟩ hmem
          have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
          have hval' : IsValidAssignment (swapAssignment v_inv u' v') := hmem'.2
          rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
          · simp
          · simp
          · exact False.elim (h21' hval')
          · simp
          · simp
          · exact False.elim (h21'' hval')
          · simp
          · simp
      · have h12' : ¬ IsValidAssignment (swapAssignment v_inv u v₀) := by
          simpa [← hvinv] using h12
        have h12'' : ¬ IsValidAssignment (swapAssignment v_inv v₀ u) := by
          rwa [swapAssignment_comm] at h12'
        refine (card_le_card (t := {(u, v), (v, u), (u₀, v), (v, u₀), (u₀, v₀), (v₀, u₀)})
          ?_).trans (card_six_le _ _ _ _ _ _)
        rintro ⟨u', v'⟩ hmem
        have hmem' := hmem; rw [mem_permittedRepairs] at hmem'
        have hval' : IsValidAssignment (swapAssignment v_inv u' v') := hmem'.2
        rcases hloc u' v' hmem with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
        · simp
        · exact False.elim (h12' hval')
        · simp
        · simp
        · simp
        · simp
        · exact False.elim (h12'' hval')
        · simp
    · push Not at hne
      refine (card_le_card (t := {(u, v), (v, u), (u, u₀), (u₀, u), (v, u₀), (u₀, v)})
        ?_).trans (card_six_le _ _ _ _ _ _)
      rintro ⟨u', v'⟩ hmem
      rw [mem_permittedRepairs] at hmem
      have hne' : u' ≠ v' := ne_of_apply_ne v_inv hmem.1
      have hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v') := by
        simpa [← hvinv] using hmem.2
      have hloc := repair_mem_of_eq_new_targets hval_w hwuv hu₀' hne hrep
      simp only [mem_insert, mem_singleton] at hloc
      rcases hloc with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
      · exact (hne' rfl).elim
      · simp
      · simp
      · simp
      · exact (hne' rfl).elim
      · simp
      · simp
      · simp
      · exact (hne' rfl).elim
  · rw [not_nonempty_iff_eq_empty] at hne_empty; simp [hne_empty]

/-- Step 4, Case 3: if $r_c \le 1$ for every $c \in \mathbb{Z}_q$ (with $q \ge 2$, $\ell \ge 1$,
and $(q - 1)\ell$ even), then $\ell = 1$, $r = (1, \ldots, 1)$, $q$ is odd, and
$(q\ell - 1)|E_r| \le |W_r|$. -/
theorem card_validAssignments_mul_sub_one_le_of_forall_le_one {ℓ q : ℕ} [NeZero q]
    {r : ZMod q → ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hpar : Even ((q - 1) * ℓ))
    (hr : IsComposition (q * ℓ) r) (hle : ∀ c : ZMod q, r c ≤ 1) :
    (q * ℓ - 1) * (validAssignments ℓ q r).card ≤ (assignmentsOfComp ℓ q r).card := by
  have hsum_le : q * ℓ ≤ q := by
    calc
      q * ℓ = ∑ c : ZMod q, r c := hr.symm
      _ ≤ ∑ _c : ZMod q, 1 := sum_le_sum (fun c _ ↦ hle c)
      _ = q := by simp
  have hℓ1 : ℓ = 1 := by nlinarith
  subst hℓ1
  have hr1 : ∀ c : ZMod q, r c = 1 := by
    have hEq : ∑ c : ZMod q, r c = ∑ _c : ZMod q, 1 := by simpa using hr
    intro c
    exact (sum_eq_sum_iff_of_le (fun x _ ↦ hle x)).mp hEq c (mem_univ c)
  have hodd : Odd q := by rcases hpar with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have h_ne : ∀ w ∈ validAssignments 1 q r, ∀ u v, allPermitted w u v → w u ≠ w v :=
    fun _ _ _ _ h ↦ h
  have h_swap : ∀ w ∈ assignmentsOfComp 1 q r, ∀ u v,
      allPermitted (swapAssignment w u v) u v ↔ allPermitted w u v := by
    intro w _ u v
    simp only [allPermitted, swapAssignment_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ne_comm]
  have hd : ∀ w ∈ validAssignments 1 q r,
      q * (q - 1) ≤ (permittedPairs allPermitted w).card := by
    intro w hw
    have hinj : Function.Injective w :=
      injective_of_mem_assignmentsOfComp_of_forall_eq_one hr1
        (mem_assignmentsOfComp.mpr (mem_validAssignments.mp hw).1)
    have hEq : permittedPairs allPermitted w = (univ : Finset (BlockPos 1 q)).offDiag := by
      ext ⟨u, v⟩
      simp [mem_permittedPairs, allPermitted, mem_offDiag, hinj.ne_iff]
    rw [hEq, offDiag_card]
    have hcard : (univ : Finset (BlockPos 1 q)).card = q := by simp
    rw [hcard, Nat.mul_sub_left_distrib, mul_one]
  have hR : ∀ v ∈ invalidAssignments 1 q r,
      (permittedRepairs allPermitted v).card ≤ 6 :=
    fun v _ ↦ card_permittedRepairs_allPermitted_le_six hodd v
  have hswitch :=
    add_mul_card_validAssignments_le_mul_card_assignmentsOfComp r allPermitted h_ne h_swap hd hR
  have h6 : 6 * (q * 1 - 1) ≤ q * (q - 1) + 6 := by
    rcases hodd with ⟨m, hm⟩
    by_cases hm1 : m ≤ 1
    · have hq3 : q = 3 := by omega
      rw [hq3]
    · set a := q - 5
      have hq5 : q = a + 5 := by omega
      have hq4 : q - 1 = a + 4 := by omega
      have hq4' : q * 1 - 1 = a + 4 := by omega
      rw [hq4', hq4, hq5]
      have hid : 6 * (a + 4) + (a * a + 3 * a + 2) = (a + 5) * (a + 4) + 6 := by ring
      omega
  have hmul :
      6 * ((q * 1 - 1) * (validAssignments 1 q r).card) ≤
        6 * (assignmentsOfComp 1 q r).card := by
    calc
      6 * ((q * 1 - 1) * (validAssignments 1 q r).card)
        = (6 * (q * 1 - 1)) * (validAssignments 1 q r).card := by ring
      _ ≤ (q * (q - 1) + 6) * (validAssignments 1 q r).card := Nat.mul_le_mul_right _ h6
      _ ≤ 6 * (assignmentsOfComp 1 q r).card := hswitch
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Uniform coefficient bound (natural-number form): for $q \ge 2$, $\ell \ge 1$, $n = q\ell$ with
$(q - 1)\ell$ even, and every nonmonochromatic composition $r$ of $n$,
$(q\ell - 1)|E_r| \le \binom{n}{r_0, \ldots, r_{q-1}}$. -/
theorem card_validAssignments_mul_sub_one_le {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hpar : Even ((q - 1) * ℓ))
    (hr : IsComposition (q * ℓ) r) (hmono : ¬ IsMonochromatic (q * ℓ) r) :
    (q * ℓ - 1) * (validAssignments ℓ q r).card ≤ multinomialCount r := by
  rw [← card_assignmentsOfComp hr]
  by_cases h1 : ∃ c : ZMod q, 2 ≤ r c ∧ r c ≤ q * ℓ - 2
  · obtain ⟨c, hc1, hc2⟩ := h1
    exact card_validAssignments_mul_sub_one_le_of_two_le_le_sub_two hr hc1 hc2
  · by_cases h2 : ∃ c : ZMod q, r c = q * ℓ - 1
    · obtain ⟨c, hc⟩ := h2
      have hn : 1 ≤ q * ℓ := Nat.mul_pos (by omega) hℓ
      rw [validAssignments_eq_empty_of_count_eq_sub_one hn hc]; simp
    · push Not at h1 h2
      have hle : ∀ c : ZMod q, r c ≤ 1 := by
        intro c
        have hrc_le : r c ≤ q * ℓ := le_of_isComposition hr c
        have hrc_ne_n : r c ≠ q * ℓ := fun h ↦ hmono ⟨c, h⟩
        have hrc_ne_n1 : r c ≠ q * ℓ - 1 := h2 c
        by_cases hrc2 : 2 ≤ r c
        · have := h1 c hrc2; omega
        · omega
      exact card_validAssignments_mul_sub_one_le_of_forall_le_one hq hℓ hpar hr hle

/-- Uniform coefficient bound (real ratio form): for $q \ge 2$, $\ell \ge 1$, $n = q\ell$ with
$(q - 1)\ell$ even, and every nonmonochromatic composition $r$ of $n$,
$|E_r| / \binom{n}{r_0, \ldots, r_{q-1}} \le 1 / (q\ell - 1)$. -/
theorem card_validAssignments_le_div_sub_one {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hpar : Even ((q - 1) * ℓ))
    (hr : IsComposition (q * ℓ) r) (hmono : ¬ IsMonochromatic (q * ℓ) r) :
    ((validAssignments ℓ q r).card : ℝ) / (multinomialCount r : ℝ) ≤
      1 / ((q * ℓ : ℝ) - 1) := by
  have hn2 : 2 ≤ q * ℓ := by nlinarith
  have hn1_pos : (0 : ℝ) < (q * ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < (q * ℓ : ℕ) := by exact_mod_cast hn2
    push_cast at this; linarith
  have hmult_pos : (0 : ℝ) < (multinomialCount r : ℝ) := by
    exact_mod_cast multinomialCount_pos r
  have hnat := card_validAssignments_mul_sub_one_le hq hℓ hpar hr hmono
  have hreal : (((q * ℓ - 1) * (validAssignments ℓ q r).card : ℕ) : ℝ) ≤
      (multinomialCount r : ℝ) := by exact_mod_cast hnat
  have hcast : (((q * ℓ - 1) * (validAssignments ℓ q r).card : ℕ) : ℝ) =
      ((q * ℓ : ℝ) - 1) * ((validAssignments ℓ q r).card : ℝ) := by
    have h1 : 1 ≤ q * ℓ := by omega
    push_cast [h1]; ring
  rw [hcast] at hreal
  rw [div_le_div_iff₀ hmult_pos hn1_pos, one_mul, mul_comm]
  exact hreal

/-! ### 3. Appendix C: Quaternary Binomial Ratio Estimate -/

/-- The quaternary binomial ratio $R_m = \binom{2\ell}{m} / \binom{4\ell}{2m}$ for $n = 4\ell$. -/
noncomputable def quaternaryBinomRatio (ℓ m : ℕ) : ℝ :=
  ((2 * ℓ).choose m : ℝ) / ((4 * ℓ).choose (2 * m) : ℝ)

/-- Definitional expansion of `quaternaryBinomRatio`. -/
theorem quaternaryBinomRatio_def (ℓ m : ℕ) :
    quaternaryBinomRatio ℓ m = ((2 * ℓ).choose m : ℝ) / ((4 * ℓ).choose (2 * m) : ℝ) := rfl

/-- Symmetry of the quaternary binomial ratio: $R_{2\ell - m} = R_m$ for $m \le 2\ell$. -/
theorem quaternaryBinomRatio_symm {ℓ m : ℕ} (hm : m ≤ 2 * ℓ) :
    quaternaryBinomRatio ℓ (2 * ℓ - m) = quaternaryBinomRatio ℓ m := by
  simp only [quaternaryBinomRatio_def]
  have h1 : (2 * ℓ).choose (2 * ℓ - m) = (2 * ℓ).choose m := Nat.choose_symm hm
  have h2 : 2 * (2 * ℓ - m) = 4 * ℓ - 2 * m := by omega
  have h3 : (4 * ℓ).choose (4 * ℓ - 2 * m) = (4 * ℓ).choose (2 * m) :=
    Nat.choose_symm (by omega)
  rw [h1, h2, h3]

/-- Evaluation at $m = 1$: $R_1 = 1 / (4\ell - 1)$ for $\ell \ge 1$. -/
theorem quaternaryBinomRatio_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    quaternaryBinomRatio ℓ 1 = 1 / ((4 * ℓ : ℝ) - 1) := by
  simp only [quaternaryBinomRatio_def, mul_one, Nat.choose_one_right]
  have hchoose2 : (4 * ℓ).choose 2 = (2 * ℓ) * (4 * ℓ - 1) := by
    rw [Nat.choose_two_right]
    have hmul : 4 * ℓ * (4 * ℓ - 1) = 2 * ((2 * ℓ) * (4 * ℓ - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by positivity)]
  rw [hchoose2]
  have h1 : 1 ≤ 4 * ℓ := by omega
  have h2ℓ_ne : ((2 * ℓ : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast [h1] at h2ℓ_ne ⊢
  rw [← div_div, div_self h2ℓ_ne]

private theorem quaternaryBinom_cross_le {ℓ m : ℕ} (hm : m + 1 ≤ ℓ) :
    (2 * ℓ).choose (m + 1) * (4 * ℓ).choose (2 * m) ≤
      (2 * ℓ).choose m * (4 * ℓ).choose (2 * (m + 1)) := by
  have hc1 := Nat.choose_succ_right_eq (2 * ℓ) m
  have hc2 := Nat.choose_succ_right_eq (4 * ℓ) (2 * m)
  have hc3 := Nat.choose_succ_right_eq (4 * ℓ) (2 * m + 1)
  have hsub1 : 2 * (2 * ℓ - m) = 4 * ℓ - 2 * m := by omega
  have h2m2 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h2m2]
  have hid :
      ((2 * ℓ).choose (m + 1) * (4 * ℓ).choose (2 * m)) *
          ((4 * ℓ - (2 * m + 1)) * (2 * m + 2)) =
        ((2 * ℓ).choose m * (4 * ℓ).choose (2 * m + 2)) *
          ((2 * m + 1) * (2 * m + 2)) := by
    calc
      ((2 * ℓ).choose (m + 1) * (4 * ℓ).choose (2 * m)) *
          ((4 * ℓ - (2 * m + 1)) * (2 * m + 2))
        = ((2 * ℓ).choose (m + 1) * (m + 1)) * 2 * (4 * ℓ).choose (2 * m) *
            (4 * ℓ - (2 * m + 1)) := by ring
      _ = (2 * ℓ).choose m * (2 * (2 * ℓ - m)) * (4 * ℓ).choose (2 * m) *
            (4 * ℓ - (2 * m + 1)) := by rw [hc1]; ring
      _ = (2 * ℓ).choose m * ((4 * ℓ).choose (2 * m) * (4 * ℓ - 2 * m)) *
            (4 * ℓ - (2 * m + 1)) := by rw [hsub1]; ring
      _ = (2 * ℓ).choose m * ((4 * ℓ).choose (2 * m + 1) * (4 * ℓ - (2 * m + 1))) *
            (2 * m + 1) := by rw [← hc2]; ring
      _ = ((2 * ℓ).choose m * (4 * ℓ).choose (2 * m + 2)) *
            ((2 * m + 1) * (2 * m + 2)) := by rw [← hc3]; ring
  have hle_fac : (2 * m + 1) * (2 * m + 2) ≤ (4 * ℓ - (2 * m + 1)) * (2 * m + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpos_fac : 0 < (4 * ℓ - (2 * m + 1)) * (2 * m + 2) := Nat.mul_pos (by omega) (by omega)
  have hmul_le :
      ((2 * ℓ).choose (m + 1) * (4 * ℓ).choose (2 * m)) *
          ((4 * ℓ - (2 * m + 1)) * (2 * m + 2)) ≤
        ((2 * ℓ).choose m * (4 * ℓ).choose (2 * m + 2)) *
          ((4 * ℓ - (2 * m + 1)) * (2 * m + 2)) := by
    rw [hid]; exact Nat.mul_le_mul_left _ hle_fac
  exact Nat.le_of_mul_le_mul_right hmul_le hpos_fac

private theorem quaternaryBinomRatio_step_le {ℓ m : ℕ} (hm : m + 1 ≤ ℓ) :
    quaternaryBinomRatio ℓ (m + 1) ≤ quaternaryBinomRatio ℓ m := by
  simp only [quaternaryBinomRatio_def]
  have hpos1 : (0 : ℝ) < ((4 * ℓ).choose (2 * (m + 1)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < ((4 * ℓ).choose (2 * m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_div_iff₀ hpos1 hpos2]
  exact_mod_cast quaternaryBinom_cross_le hm

private theorem quaternaryBinomRatio_le_one_of_le_ell {ℓ m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ ℓ) :
    quaternaryBinomRatio ℓ m ≤ quaternaryBinomRatio ℓ 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact le_rfl
    · exact (quaternaryBinomRatio_step_le hm2).trans (ih (by omega) (by omega))

/-- Quaternary binomial ratio bound: for $\ell \ge 1$ and $1 \le m \le 2\ell - 1$,
$R_m = \binom{2\ell}{m} / \binom{4\ell}{2m} \le 1 / (4\ell - 1)$. -/
theorem quaternaryBinomRatio_le_inv_sub_one {ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * ℓ - 1) :
    quaternaryBinomRatio ℓ m ≤ 1 / ((4 * ℓ : ℝ) - 1) := by
  rw [← quaternaryBinomRatio_one hℓ]
  by_cases hm_le : m ≤ ℓ
  · exact quaternaryBinomRatio_le_one_of_le_ell hm1 hm_le
  · rw [← quaternaryBinomRatio_symm (by omega)]
    exact quaternaryBinomRatio_le_one_of_le_ell (by omega) (by omega)

/-! ### 4. Appendix D.3: Worked Switching Examples and the Equality Family -/

/-- For $q = 3$, $\ell = 1$, and composition $r = (1, 1, 1)$, there are $|W_r| = 6$ assignments. -/
theorem card_assignmentsOfComp_three_one :
    (assignmentsOfComp 1 3 (fun _ ↦ 1)).card = 6 := by decide

/-- For $q = 3$, $\ell = 1$, and composition $r = (1, 1, 1)$, there are $|E_r| = 3$ valid
assignments. -/
theorem card_validAssignments_three_one :
    (validAssignments 1 3 (fun _ ↦ 1)).card = 3 := by decide

/-- For $q = 3$, $\ell = 1$, and composition $r = (1, 1, 1)$, there are $|I_r| = 3$ invalid
assignments. -/
theorem card_invalidAssignments_three_one :
    (invalidAssignments 1 3 (fun _ ↦ 1)).card = 3 := by decide

/-- The equality-family composition $r = (n - 2, 1, 1)$ on $\mathbb{Z}_3$. -/
def equalityFamilyComp (n : ℕ) : ZMod 3 → ℕ :=
  ![n - 2, 1, 1]

/-- Definitional expansion of `equalityFamilyComp`. -/
theorem equalityFamilyComp_def (n : ℕ) :
    equalityFamilyComp n = ![n - 2, 1, 1] := rfl

/-- Evaluation of `equalityFamilyComp`. -/
@[simp, grind =]
theorem equalityFamilyComp_apply (n : ℕ) (c : ZMod 3) :
    equalityFamilyComp n c = (![n - 2, 1, 1] : ZMod 3 → ℕ) c := rfl

/-- For $n \ge 2$, the equality-family composition $r = (n - 2, 1, 1)$ on $\mathbb{Z}_3$ has
multinomial count $\binom{n}{n-2, 1, 1} = n(n - 1)$. -/
theorem multinomialCount_equalityFamilyComp {n : ℕ} (hn : 2 ≤ n) :
    multinomialCount (equalityFamilyComp n) = n * (n - 1) := by
  rw [multinomialCount_def]
  have huniv : (univ : Finset (ZMod 3)) = insert (2 : ZMod 3) (insert (1 : ZMod 3) {0}) := by
    decide
  have h2 : (2 : ZMod 3) ∉ (insert (1 : ZMod 3) {0} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({0} : Finset (ZMod 3)) := by decide
  rw [huniv, Nat.multinomial_insert h2, Nat.multinomial_insert h1, Nat.multinomial_singleton,
    sum_insert h1, sum_singleton]
  change (1 + (1 + (n - 2))).choose 1 * ((1 + (n - 2)).choose 1 * 1) = n * (n - 1)
  have hn1 : 1 + (1 + (n - 2)) = n := by omega
  have hn2 : 1 + (n - 2) = n - 1 := by omega
  rw [hn1, hn2, Nat.choose_one_right, Nat.choose_one_right, mul_one]

/-- The valid assignment of composition `(3 * ℓ - 2, 1, 1)` placing `1` at position `p₁`, `2` at
`(p₁.1, p₁.2 + 1)`, and `0` everywhere else. -/
private def eqFamValidWord {ℓ : ℕ} (p₁ : BlockPos ℓ 3) : BlockPos ℓ 3 → ZMod 3 :=
  fun x ↦ if x = p₁ then 1 else if x = (p₁.1, p₁.2 + 1) then 2 else 0

private lemma eqFamValidWord_shift_ne {ℓ : ℕ} (p₁ : BlockPos ℓ 3) :
    (p₁.1, p₁.2 + 1) ≠ p₁ := by
  intro h
  have h2 : p₁.2 + (1 : ZMod 3) = p₁.2 + 0 := (congr_arg Prod.snd h).trans (add_zero _).symm
  exact (by decide : (1 : ZMod 3) ≠ 0) (add_left_cancel h2)

private lemma eqFamValidWord_mem_validAssignments {ℓ : ℕ} (p₁ : BlockPos ℓ 3) :
    eqFamValidWord p₁ ∈ validAssignments ℓ 3 (equalityFamilyComp (3 * ℓ)) := by
  have hne := eqFamValidWord_shift_ne p₁
  let p₂ : BlockPos ℓ 3 := (p₁.1, p₁.2 + 1)
  have hne' : p₁ ≠ p₂ := hne.symm
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have hcomp : freqComp (eqFamValidWord p₁) = equalityFamilyComp (3 * ℓ) := by
    ext c
    fin_cases c
    · change (univ.filter fun x ↦ eqFamValidWord p₁ x = 0).card = 3 * ℓ - 2
      have hfilt : (univ.filter fun x ↦ eqFamValidWord p₁ x = 0) =
          (univ : Finset (BlockPos ℓ 3)) \ {p₁, (p₁.1, p₁.2 + 1)} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
        by_cases hx1 : x = p₁
        · simp [hx1, eqFamValidWord, h10]
        · by_cases hx2 : x = (p₁.1, p₁.2 + 1)
          · simp [hx2, eqFamValidWord, hne, h20]
          · simp [eqFamValidWord, hx1, hx2]
      rw [hfilt, card_sdiff_of_subset (subset_univ _), card_pair hne',
        show (univ : Finset (BlockPos ℓ 3)).card = 3 * ℓ by simpa using card_blockPos ℓ 3]
    · change (univ.filter fun x ↦ eqFamValidWord p₁ x = 1).card = 1
      have hfilt : (univ.filter fun x ↦ eqFamValidWord p₁ x = 1) = {p₁} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hx1 : x = p₁
        · simp [hx1, eqFamValidWord]
        · by_cases hx2 : x = (p₁.1, p₁.2 + 1)
          · simp [hx2, eqFamValidWord, hne, h12.symm]
          · simp [eqFamValidWord, hx1, hx2, h10.symm]
      rw [hfilt, card_singleton]
    · change (univ.filter fun x ↦ eqFamValidWord p₁ x = 2).card = 1
      have hfilt : (univ.filter fun x ↦ eqFamValidWord p₁ x = 2) = {(p₁.1, p₁.2 + 1)} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hx1 : x = p₁
        · simp [hx1, eqFamValidWord, h12, hne.symm]
        · by_cases hx2 : x = (p₁.1, p₁.2 + 1)
          · simp [hx2, eqFamValidWord, hne]
          · simp [eqFamValidWord, hx1, hx2, h20.symm]
      rw [hfilt, card_singleton]
  have hval : IsValidAssignment (eqFamValidWord p₁) := by
    have htarget : targetMap (eqFamValidWord p₁) = Equiv.swap p₁ p₂ := by
      ext x
      · by_cases hx1 : x = p₁
        · subst hx1; simp [targetMap_apply, eqFamValidWord, p₂]
        · by_cases hx2 : x = p₂
          · subst hx2; simp [targetMap_apply, eqFamValidWord, hne, p₂]
          · simp [targetMap_apply, eqFamValidWord, hx1, hx2, p₂,
              Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      · by_cases hx1 : x = p₁
        · subst hx1; simp [targetMap_apply, eqFamValidWord, p₂]
        · by_cases hx2 : x = p₂
          · subst hx2
            simp only [targetMap_apply, eqFamValidWord, hne, ↓reduceIte, p₂, Equiv.swap_apply_right]
            have h3 : (3 : ZMod 3) = 0 := by decide
            calc (p₁.2 + 1) + 2 = p₁.2 + (3 : ZMod 3) := by ring
              _ = p₁.2 := by rw [h3, add_zero]
          · simp [targetMap_apply, eqFamValidWord, hx1, hx2, p₂,
              Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    rw [isValidAssignment_iff, htarget]
    exact Equiv.bijective _
  exact mem_validAssignments.mpr ⟨hcomp, hval⟩

private lemma exists_unique_eqFamValidWord_of_mem_validAssignments
    {ℓ : ℕ} {w : BlockPos ℓ 3 → ZMod 3}
    (hw : w ∈ validAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))) :
    ∃ p₁ : BlockPos ℓ 3, eqFamValidWord p₁ = w := by
  rw [mem_validAssignments] at hw
  rcases hw with ⟨hcomp, hval⟩
  have h1c : (univ.filter fun x : BlockPos ℓ 3 ↦ w x = 1).card = 1 := by
    have hfc : freqComp w 1 = 1 := by rw [hcomp]; simp [equalityFamilyComp]
    simpa [freqComp_apply] using hfc
  have h2c : (univ.filter fun x : BlockPos ℓ 3 ↦ w x = 2).card = 1 := by
    have hfc : freqComp w 2 = 1 := by rw [hcomp]; simp [equalityFamilyComp]
    simpa [freqComp_apply] using hfc
  obtain ⟨p₁, hp₁⟩ := card_eq_one.mp h1c
  obtain ⟨p₂, hp₂⟩ := card_eq_one.mp h2c
  have hp₁_mem : ∀ x, w x = 1 ↔ x = p₁ := fun x ↦ by
    simpa using (Finset.ext_iff.mp hp₁ x)
  have hp₂_mem : ∀ x, w x = 2 ↔ x = p₂ := fun x ↦ by
    simpa using (Finset.ext_iff.mp hp₂ x)
  have hw1 : w p₁ = 1 := (hp₁_mem p₁).mpr rfl
  have hw2 : w p₂ = 2 := (hp₂_mem p₂).mpr rfl
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    rw [h, hw2] at hw1
    exact (by decide : (2 : ZMod 3) ≠ 1) hw1
  have hother : ∀ x, x ≠ p₁ → x ≠ p₂ → w x = 0 := by
    intro x hx1 hx2
    have hne1 : w x ≠ 1 := fun h ↦ hx1 ((hp₁_mem x).mp h)
    have hne2 : w x ≠ 2 := fun h ↦ hx2 ((hp₂_mem x).mp h)
    have hlt : (w x).val < 3 := ZMod.val_lt (w x)
    have hv : (w x).val = 0 ∨ (w x).val = 1 ∨ (w x).val = 2 := by omega
    have hcases : w x = 0 ∨ w x = 1 ∨ w x = 2 := by
      rw [← ZMod.natCast_zmod_val (w x)]
      rcases hv with hv | hv | hv <;> simp [hv]
    rcases hcases with h0 | h1 | h2
    · exact h0
    · exact absurd h1 hne1
    · exact absurd h2 hne2
  let t : BlockPos ℓ 3 := (p₁.1, p₁.2 + 1)
  have ht_eq : targetMap w p₁ = t := by
    ext <;> simp [targetMap_apply, hw1, t]
  have ht_ne_p1 : t ≠ p₁ := eqFamValidWord_shift_ne p₁
  have ht_eq_p2 : t = p₂ := by
    by_contra ht_ne_p2
    have hwt : w t = 0 := hother t ht_ne_p1 ht_ne_p2
    have htt : targetMap w t = t := by ext <;> simp [targetMap_apply, hwt]
    exact ht_ne_p1 (hval.1 (htt.trans ht_eq.symm))
  refine ⟨p₁, funext fun x ↦ ?_⟩
  by_cases hx1 : x = p₁
  · subst hx1; simp [eqFamValidWord, hw1]
  · by_cases hx2 : x = t
    · subst hx2
      have hL : eqFamValidWord p₁ t = 2 := by simp [eqFamValidWord, ht_ne_p1, t]
      rw [hL, ht_eq_p2, hw2]
    · have hx_ne_p2 : x ≠ p₂ := ht_eq_p2 ▸ hx2
      have hx_ne_t : x ≠ (p₁.1, p₁.2 + 1) := hx2
      have hL : eqFamValidWord p₁ x = 0 := by simp [eqFamValidWord, hx1, hx_ne_t]
      rw [hL, hother x hx1 hx_ne_p2]

/-- For $q = 3$ and $n = 3\ell$, the equality-family composition $(n - 2, 1, 1)$
has exactly $|E_r| = n$ valid assignments. -/
theorem card_validAssignments_equalityFamilyComp (ℓ : ℕ) :
    (validAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))).card = 3 * ℓ := by
  have hcard :
      (validAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))).card = Fintype.card (BlockPos ℓ 3) := by
    refine (Finset.card_bij (fun (p₁ : BlockPos ℓ 3) _ ↦ eqFamValidWord p₁)
      (fun p₁ _ ↦ eqFamValidWord_mem_validAssignments p₁) ?_ ?_).symm
    · intro p₁ _ p₂ _ hEq
      have hval := congr_fun hEq p₁
      by_contra hpne
      have h1eq : eqFamValidWord p₁ p₁ = 1 := by simp [eqFamValidWord]
      rw [h1eq] at hval
      by_cases hshift : p₁ = (p₂.1, p₂.2 + 1)
      · have h2' : eqFamValidWord p₂ p₁ = 2 := by
          simp [eqFamValidWord, hshift, eqFamValidWord_shift_ne p₂]
        rw [h2'] at hval
        exact (by decide : (1 : ZMod 3) ≠ 2) hval
      · have h2' : eqFamValidWord p₂ p₁ = 0 := by simp [eqFamValidWord, hpne, hshift]
        rw [h2'] at hval
        exact (by decide : (1 : ZMod 3) ≠ 0) hval
    · intro w hw
      obtain ⟨p₁, hp₁⟩ := exists_unique_eqFamValidWord_of_mem_validAssignments hw
      exact ⟨p₁, mem_univ p₁, hp₁⟩
  simpa using hcard.trans (card_blockPos ℓ 3)

/-- For $q = 3$, $\ell \ge 1$, and $n = 3\ell$, the equality-family composition $(n - 2, 1, 1)$
has exactly $|I_r| = n(n - 2)$ invalid assignments. -/
theorem card_invalidAssignments_equalityFamilyComp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (invalidAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))).card = (3 * ℓ) * (3 * ℓ - 2) := by
  have hpart := card_validAssignments_add_card_invalidAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))
  have hcomp : IsComposition (3 * ℓ) (equalityFamilyComp (3 * ℓ)) := by
    rw [isComposition_iff]
    have huniv : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    change (3 * ℓ - 2) + (1 + 1) = 3 * ℓ
    omega
  have hW : (assignmentsOfComp ℓ 3 (equalityFamilyComp (3 * ℓ))).card = (3 * ℓ) * (3 * ℓ - 1) := by
    rw [card_assignmentsOfComp hcomp, multinomialCount_equalityFamilyComp (by omega)]
  have hV : (validAssignments ℓ 3 (equalityFamilyComp (3 * ℓ))).card = 3 * ℓ :=
    card_validAssignments_equalityFamilyComp ℓ
  rw [hV, hW] at hpart
  have hid : (3 * ℓ) * (3 * ℓ - 1) = 3 * ℓ + (3 * ℓ) * (3 * ℓ - 2) := by
    set n := 3 * ℓ
    have hn2 : 2 ≤ n := by omega
    calc
      n * (n - 1) = n * (1 + (n - 2)) := by congr 1; omega
      _ = n + n * (n - 2) := by ring
  omega

/-- At $n = 6$, the equality-family composition $r = (4, 1, 1)$ has $30$ assignments. -/
theorem multinomialCount_equalityFamilyComp_six :
    multinomialCount (equalityFamilyComp 6) = 30 := by
  rw [multinomialCount_equalityFamilyComp (by omega)]

/-- At $n = 6$ ($\ell = 2$), the equality-family composition $r = (4, 1, 1)$ has $6$ valid
assignments. -/
theorem card_validAssignments_equalityFamilyComp_six :
    (validAssignments 2 3 (equalityFamilyComp 6)).card = 6 :=
  card_validAssignments_equalityFamilyComp 2

/-- At $n = 6$ ($\ell = 2$), the equality-family composition $r = (4, 1, 1)$ has $24$ invalid
assignments. -/
theorem card_invalidAssignments_equalityFamilyComp_six :
    (invalidAssignments 2 3 (equalityFamilyComp 6)).card = 24 :=
  card_invalidAssignments_equalityFamilyComp (ℓ := 2) (by omega)

end Papers.arxiv_2609_15757
