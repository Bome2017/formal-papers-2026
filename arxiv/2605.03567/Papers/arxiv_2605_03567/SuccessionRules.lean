module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2605_03567.EcoGeneration

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Succession Rules `Ω_{h,k}` and `Ω_{h,2}` and Label-Count Recurrences

This module formalizes the succession-rule portion of Section 3 of
`arXiv:2605.03567`:
- the succession rules `Ω_{h,k}` (Eq. `\label{rule_hk}`, `main.tex:209–223`, for `h ≥ 4, k ≥ 3`)
  and `Ω_{h,2}` (Eq. `\label{rule_h2}`, `main.tex:103–111`, for `h ≥ 3`);
- the exact label-count recurrences feeding Section 4's generating-function equations.

## Main definitions

- `Papers.arxiv_2605_03567.EcoLabel`: labels `{(1), ..., (h), (h_0), ..., (h_{k-3})}` of
  `Ω_{h,k}`, together with `ecoLabel`, `omegaMult`, and `labelCount`.
- `Papers.arxiv_2605_03567.ecoLabelTwo`: labels `{(1), ..., (h)}` of `Ω_{h,2}` (`k = 2`),
  together with `omegaTwoMult`.

## Main results

- `Papers.arxiv_2605_03567.successionRule_omega_hk`: exact label multiplicities of `θ(P)`
  matching Eq..
- `Papers.arxiv_2605_03567.successionRule_omega_h2`: exact label multiplicities of `θ(P)` for
  `k = 2`, `h ≥ 3`, matching Eq..
- `Papers.arxiv_2605_03567.labelCount_num_succ`, `Papers.arxiv_2605_03567.labelCount_high_succ`:
  exact recurrence equations for label counts by semilength.
-/

public section

namespace Papers.arxiv_2605_03567

open Finset

/-! ### Compact cardinality helpers for range filters -/

private theorem card_filter_range_eq_one {n a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (ha : a < n) (hP : ∀ r < n, P r ↔ r = a) :
    ((Finset.range n).filter P).card = 1 := by
  have hfilt : (Finset.range n).filter P = {a} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hpr⟩; exact (hP r hr).mp hpr
    · intro hr; rw [hr]; exact ⟨ha, (hP a ha).mpr rfl⟩
  rw [hfilt, Finset.card_singleton]

private theorem card_filter_range_eq_zero {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ r < n, ¬ P r) :
    ((Finset.range n).filter P).card = 0 := by
  have hfilt : (Finset.range n).filter P = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    exact hP r
  rw [hfilt, Finset.card_empty]

private theorem card_filter_range_eq_two {n a b : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (hP : ∀ r < n, P r ↔ r = a ∨ r = b) :
    ((Finset.range n).filter P).card = 2 := by
  have hfilt : (Finset.range n).filter P = {a, b} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hpr⟩; exact (hP r hr).mp hpr
    · rintro (hr | hr)
      · rw [hr]; exact ⟨ha, (hP a ha).mpr (Or.inl rfl)⟩
      · rw [hr]; exact ⟨hb, (hP b hb).mpr (Or.inr rfl)⟩
  rw [hfilt, Finset.card_pair hab]

/-! ### Succession rule `Ω_{h,k}` (Eq. `\label{rule_hk}`, `h ≥ 4, k ≥ 3`) -/

/-- The labels `{(1), (2), ..., (h), (h_0), (h_1), ..., (h_{k-3})}` of the succession rule
`Ω_{h,k}` (`main.tex:209–223,231`).
Here `num i` denotes label `(i.val + 1)` and `high s` denotes label `(h_s)`. -/
inductive EcoLabel (h k : ℕ) where
  | num (i : Fin h) : EcoLabel h k
  | high (s : Fin (k - 2)) : EcoLabel h k
  deriving DecidableEq

private theorem num_val_eq_of_eq {h k : ℕ} {i j : Fin h}
    (heq : (EcoLabel.num i : EcoLabel h k) = .num j) : i.val = j.val :=
  congrArg (fun x : EcoLabel h k ↦ match x with | .num u => u.val | .high _ => 0) heq

/-- Equivalence `EcoLabel h k ≃ Fin h ⊕ Fin (k - 2)` supplying `Fintype`. -/
def ecoLabelEquivSum (h k : ℕ) : EcoLabel h k ≃ Fin h ⊕ Fin (k - 2) where
  toFun
    | .num i => Sum.inl i
    | .high s => Sum.inr s
  invFun
    | Sum.inl i => .num i
    | Sum.inr s => .high s
  left_inv
    | .num _ => rfl
    | .high _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

@[simp]
theorem ecoLabelEquivSum_symm_inl (h k : ℕ) (i : Fin h) :
    (ecoLabelEquivSum h k).symm (Sum.inl i) = .num i := by
  rfl

@[simp]
theorem ecoLabelEquivSum_symm_inr (h k : ℕ) (s : Fin (k - 2)) :
    (ecoLabelEquivSum h k).symm (Sum.inr s) = .high s := by
  rfl

instance instFintypeEcoLabel (h k : ℕ) : Fintype (EcoLabel h k) :=
  Fintype.ofEquiv _ (ecoLabelEquivSum h k).symm

/-- Assign to a restricted path `p ∈ 𝒟^{(h,k)}` its succession-rule label `ℓ(p)`
(`main.tex:185–201,224,230–231`), valid for `h ≥ 2, k ≥ 3`. -/
def ecoLabel {h k : ℕ} (hh : 2 ≤ h) (p : DyckWord) : EcoLabel h k :=
  if p = 0 then
    .num ⟨0, by omega⟩
  else if ht : initUpRun p < h then
    .num ⟨initUpRun p, ht⟩
  else if hval : initHighValleys p < k - 2 then
    .high ⟨initHighValleys p, hval⟩
  else
    .num ⟨h - 2, by omega⟩

/-- The production number `F(L) ∈ {1, ..., h}` determined by a label `L : EcoLabel h k`. -/
def labelProduction {h k : ℕ} : EcoLabel h k → ℕ
  | .num i => i.val + 1
  | .high _ => h

/-- For every `p`, `activeSiteBound h k p = labelProduction (ecoLabel hh p)` when `h ≥ 2, k ≥ 3`. -/
theorem activeSiteBound_eq_labelProduction {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) (p : DyckWord) :
    activeSiteBound h k p = labelProduction (ecoLabel (k := k) hh p) := by
  rw [activeSiteBound_eq]
  unfold ecoLabel labelProduction
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ite_false]
    by_cases ht : initUpRun p < h
    · simp [ht]
    · simp only [ht, dite_false, ite_false]
      by_cases hv : initHighValleys p + 2 < k
      · have hv' : initHighValleys p < k - 2 := by omega
        simp [hv, hv']
      · have hv' : ¬ initHighValleys p < k - 2 := by omega
        simp only [hv, hv', ite_false, dite_false]
        omega

/-- Helper computing the label of `insertUD p r` at an active site `r` of `p ∈ 𝒟^{(h,k)}`. -/
theorem ecoLabel_insertUD {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) {p : DyckWord}
    (hp : IsRestrictedDyck h k p) {r : ℕ} (hr : r < activeSiteBound h k p) :
    ecoLabel (k := k) hh (insertUD p r) =
      if hlt : r + 1 < h then
        .num ⟨r + 1, hlt⟩
      else if p = 0 then
        .num ⟨0, by omega⟩
      else if initUpRun p = h - 1 then
        .high ⟨0, by omega⟩
      else if hv : initHighValleys p + 1 < k - 2 then
        .high ⟨initHighValleys p + 1, hv⟩
      else
        .num ⟨h - 2, by omega⟩ := by
  have hp_ht := ((isRestrictedDyck_iff h k p).mp hp).1
  have hr_up := le_initUpRun_of_lt_activeSiteBound hp_ht hr
  have hne : insertUD p r ≠ 0 := insertUD_ne_zero p r
  have hinit : initUpRun (insertUD p r) = r + 1 := initUpRun_insertUD hr_up
  unfold ecoLabel
  rw [ite_eq_right hne, hinit]
  by_cases hlt : r + 1 < h
  · simp [hlt]
  · simp only [hlt, dite_false]
    have hr_top : r = h - 1 := by
      rw [activeSiteBound_eq] at hr
      split_ifs at hr <;> omega
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, initUpRun_zero] at hr_up; omega
    rw [ite_eq_right hp0]
    have hup_le : initUpRun p ≤ h := (initUpRun_le_height p).trans hp_ht
    by_cases hup : initUpRun p = h - 1
    · rw [ite_eq_left hup]
      have hval0 : initHighValleys (insertUD p r) = 0 := by
        have hr' : r = initUpRun p := by omega
        rw [hr']
        exact initHighValleys_insertUD_self hp0
      rw [hval0]
      simp [show 0 < k - 2 by omega]
    · rw [ite_eq_right hup]
      have hup_h : initUpRun p = h := by omega
      have hval1 : initHighValleys (insertUD p r) = initHighValleys p + 1 := by
        have hr' : r = initUpRun p - 1 := by omega
        rw [hr']
        exact initHighValleys_insertUD_pred hp0
      rw [hval1]

/-- Number of children of `p` produced with label `L` under `θ`. -/
def ecoChildLabelCount {h k : ℕ} (hh : 2 ≤ h) (p : DyckWord) (L : EcoLabel h k) : ℕ :=
  ((ecoChildren h k p).filter (fun q ↦ ecoLabel (k := k) hh q = L)).card

/-- The theoretical production multiplicity of label `L'` from parent label `L` specified by
succession rule `Ω_{h,k}` (Eq. `\label{rule_hk}`, `main.tex:209–223`). -/
def omegaMult {h k : ℕ} (L L' : EcoLabel h k) : ℕ :=
  match L, L' with
  | .num i, .num j =>
    if i.val = 0 then
      if j.val = 1 then 1 else 0
    else if i.val + 1 < h then
      if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then 1 else 0
    else
      if 1 ≤ j.val ∧ j.val ≤ h - 1 then 1 else 0
  | .num i, .high s =>
    if i.val + 1 = h ∧ s.val = 0 then 1 else 0
  | .high s, .num j =>
    if s.val + 1 = k - 2 then
      (if 1 ≤ j.val ∧ j.val ≤ h - 1 then 1 else 0) + (if j.val = h - 2 then 1 else 0)
    else
      if 1 ≤ j.val ∧ j.val ≤ h - 1 then 1 else 0
  | .high s, .high t =>
    if t.val = s.val + 1 then 1 else 0

/-- **Succession rule `Ω_{h,k}` (Eq. `\label{rule_hk}`, `main.tex:209–223`)**:
for every `h ≥ 4`, `k ≥ 3`, `p ∈ 𝒟^{(h,k)}`, and target label `L'`, the number of children of `p`
under `θ` carrying label `L'` depends solely on `ecoLabel p` and equals `omegaMult`. -/
theorem successionRule_omega_hk {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) {p : DyckWord}
    (hp : IsRestrictedDyck h k p) (L' : EcoLabel h k) :
    ecoChildLabelCount (by omega : 2 ≤ h) p L' =
      omegaMult (ecoLabel (k := k) (by omega : 2 ≤ h) p) L' := by
  have hh2 : 2 ≤ h := by omega
  have hp_ht := ((isRestrictedDyck_iff h k p).mp hp).1
  have hcard : ecoChildLabelCount hh2 p L' =
      ((Finset.range (activeSiteBound h k p)).filter
        (fun r ↦ ecoLabel (k := k) hh2 (insertUD p r) = L')).card := by
    unfold ecoChildLabelCount
    rw [ecoChildren_eq_image, Finset.filter_image]
    refine Finset.card_image_of_injOn ?_
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := le_initUpRun_of_lt_activeSiteBound hp_ht
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
    have h2 := le_initUpRun_of_lt_activeSiteBound hp_ht
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
    have hinit := congrArg initUpRun heq
    rw [initUpRun_insertUD h1, initUpRun_insertUD h2] at hinit
    omega
  rw [hcard]
  by_cases hp0 : p = 0
  · subst hp0
    have hbd : activeSiteBound h k 0 = 1 := activeSiteBound_zero h k
    have hlab : ecoLabel (k := k) hh2 0 = .num ⟨0, by omega⟩ := by simp [ecoLabel]
    have hchild0 : ecoLabel (k := k) hh2 (insertUD 0 0) = .num ⟨1, by omega⟩ := by
      rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega)]
      simp [show 0 + 1 < h by omega]
    rw [hbd, hlab]
    cases L' with
    | num j =>
      simp only [omegaMult, ite_true]
      by_cases hj : j.val = 1
      · rw [ite_eq_left hj]
        exact card_filter_range_eq_one (a := 0) (by omega) fun r hr ↦ by
          have hr0 : r = 0 := by omega
          subst hr0; rw [hchild0]
          exact ⟨fun _ ↦ rfl, fun _ ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
      · rw [ite_eq_right hj]
        exact card_filter_range_eq_zero fun r hr heq ↦ by
          have hr0 : r = 0 := by omega
          subst hr0; rw [hchild0] at heq
          have hv := congrArg (fun x : EcoLabel h k ↦
            match x with | .num u => u.val | .high _ => 0) heq
          exact hj hv.symm
    | high s =>
      simp only [omegaMult, show ¬ ((0 : ℕ) + 1 = h ∧ s.val = 0) by omega, ite_false]
      exact card_filter_range_eq_zero fun r hr heq ↦ by
        have hr0 : r = 0 := by omega
        subst hr0; rw [hchild0] at heq; cases heq
  · have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp0
    have ht_le : initUpRun p ≤ h := (initUpRun_le_height p).trans hp_ht
    by_cases ht_lt : initUpRun p < h - 1
    · set t := initUpRun p
      have hbd : activeSiteBound h k p = t + 1 := by
        rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_left (by omega)]
      have hlab : ecoLabel (k := k) hh2 p = .num ⟨t, by omega⟩ := by
        unfold ecoLabel; rw [ite_eq_right hp0, dite_eq_left (by omega)]
      have hchild : ∀ (r : ℕ) (hr : r < t + 1),
          ecoLabel (k := k) hh2 (insertUD p r) = .num ⟨r + 1, by omega⟩ := by
        intro r hr
        rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; exact hr), dite_eq_left (by omega)]
      rw [hbd, hlab]
      cases L' with
      | num j =>
        simp only [omegaMult, show t ≠ 0 by omega, ite_false, show t + 1 < h by omega, ite_true]
        by_cases hj : 1 ≤ j.val ∧ j.val ≤ t + 1
        · rw [ite_eq_left hj]
          exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
            rw [hchild r hr]
            constructor
            · intro heq; have : r + 1 = j.val := num_val_eq_of_eq heq; omega
            · rintro rfl; exact congrArg EcoLabel.num (Fin.ext (by dsimp; omega))
        · rw [ite_eq_right hj]
          exact card_filter_range_eq_zero fun r hr heq ↦ by
            rw [hchild r hr] at heq; have : r + 1 = j.val := num_val_eq_of_eq heq; omega
      | high s =>
        simp only [omegaMult, show ¬ (t + 1 = h ∧ s.val = 0) by omega, ite_false]
        exact card_filter_range_eq_zero fun r hr heq ↦ by
          rw [hchild r hr] at heq; cases heq
    · by_cases ht_hm1 : initUpRun p = h - 1
      · have hbd : activeSiteBound h k p = h := by
          rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_left (by omega)]; omega
        have hlab : ecoLabel (k := k) hh2 p = .num ⟨h - 1, by omega⟩ := by
          unfold ecoLabel; rw [ite_eq_right hp0, dite_eq_left (by omega)]
          exact congrArg EcoLabel.num (Fin.ext (by dsimp; omega))
        have hchild_lt : ∀ (r : ℕ) (hr : r < h - 1),
            ecoLabel (k := k) hh2 (insertUD p r) = .num ⟨r + 1, by omega⟩ := by
          intro r hr
          rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega), dite_eq_left (by omega)]
        have hchild_top : ecoLabel (k := k) hh2 (insertUD p (h - 1)) = .high ⟨0, by omega⟩ := by
          rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega),
            dite_eq_right (by omega), ite_eq_right hp0, ite_eq_left ht_hm1]
        rw [hbd, hlab]
        cases L' with
        | num j =>
          simp only [omegaMult, show h - 1 ≠ 0 by omega, ite_false,
            show ¬ (h - 1 + 1 < h) by omega]
          by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
          · rw [ite_eq_left hj]
            exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
              by_cases htop : r = h - 1
              · rw [htop, hchild_top]
                exact ⟨fun heq ↦ (by cases heq), fun e ↦ by omega⟩
              · rw [hchild_lt r (by omega)]
                exact ⟨fun heq ↦ (by have : r + 1 = j.val := num_val_eq_of_eq heq; omega),
                  fun e ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
          · rw [ite_eq_right hj]
            exact card_filter_range_eq_zero fun r hr heq ↦ by
              by_cases htop : r = h - 1
              · rw [htop, hchild_top] at heq; cases heq
              · rw [hchild_lt r (by omega)] at heq
                have : r + 1 = j.val := num_val_eq_of_eq heq; omega
        | high s =>
          simp only [omegaMult, show h - 1 + 1 = h by omega, true_and]
          by_cases hs : s.val = 0
          · rw [ite_eq_left hs]
            exact card_filter_range_eq_one (a := h - 1) (by omega) fun r hr ↦ by
              by_cases htop : r = h - 1
              · rw [htop, hchild_top]
                exact ⟨fun _ ↦ rfl, fun _ ↦ congrArg EcoLabel.high (Fin.ext (by dsimp; omega))⟩
              · rw [hchild_lt r (by omega)]
                exact ⟨fun heq ↦ (by cases heq), fun e ↦ absurd e htop⟩
          · rw [ite_eq_right hs]
            exact card_filter_range_eq_zero fun r hr heq ↦ by
              by_cases htop : r = h - 1
              · rw [htop, hchild_top] at heq
                have hv := congrArg (fun x : EcoLabel h k ↦
                  match x with | .high u => u.val | .num _ => 1) heq
                exact hs hv.symm
              · rw [hchild_lt r (by omega)] at heq; cases heq
      · have ht_h : initUpRun p = h := by omega
        have hv_lt : initHighValleys p < k - 1 := initHighValleys_lt_of_isRestricted hp ht_h
        by_cases hv_max : initHighValleys p = k - 2
        · have hbd : activeSiteBound h k p = h - 1 := by
            rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_right (by omega),
              ite_eq_right (by omega)]
          have hlab : ecoLabel (k := k) hh2 p = .num ⟨h - 2, by omega⟩ := by
            unfold ecoLabel
            rw [ite_eq_right hp0, dite_eq_right (by omega), dite_eq_right (by omega)]
          have hchild_lt : ∀ (r : ℕ) (hr : r < h - 1),
              ecoLabel (k := k) hh2 (insertUD p r) = .num ⟨r + 1, by omega⟩ := by
            intro r hr
            rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; exact hr), dite_eq_left (by omega)]
          rw [hbd, hlab]
          cases L' with
          | num j =>
            simp only [omegaMult, show h - 2 ≠ 0 by omega, ite_false,
              show h - 2 + 1 = h - 1 by omega, show h - 1 < h by omega, ite_true]
            by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
            · rw [ite_eq_left hj]
              exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
                rw [hchild_lt r hr]
                exact ⟨fun heq ↦ (by have : r + 1 = j.val := num_val_eq_of_eq heq; omega),
                  fun e ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
            · rw [ite_eq_right hj]
              exact card_filter_range_eq_zero fun r hr heq ↦ by
                rw [hchild_lt r hr] at heq; have : r + 1 = j.val := num_val_eq_of_eq heq; omega
          | high s =>
            simp only [omegaMult, show ¬ (h - 2 + 1 = h ∧ s.val = 0) by omega, ite_false]
            exact card_filter_range_eq_zero fun r hr heq ↦ by
              rw [hchild_lt r hr] at heq; cases heq
        · set ℓ := initHighValleys p
          have hℓ_lt : ℓ < k - 2 := by omega
          have hbd : activeSiteBound h k p = h := by
            rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_right (by omega),
              ite_eq_left (by omega)]
          have hlab : ecoLabel (k := k) hh2 p = .high ⟨ℓ, hℓ_lt⟩ := by
            unfold ecoLabel
            rw [ite_eq_right hp0, dite_eq_right (by omega), dite_eq_left hℓ_lt]
          have hchild_lt : ∀ (r : ℕ) (hr : r < h - 1),
              ecoLabel (k := k) hh2 (insertUD p r) = .num ⟨r + 1, by omega⟩ := by
            intro r hr
            rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega), dite_eq_left (by omega)]
          rw [hbd, hlab]
          by_cases hℓ_last : ℓ + 1 = k - 2
          · have hchild_top :
                ecoLabel (k := k) hh2 (insertUD p (h - 1)) = .num ⟨h - 2, by omega⟩ := by
              rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega),
                dite_eq_right (by omega), ite_eq_right hp0, ite_eq_right (by omega),
                dite_eq_right (by omega)]
            cases L' with
            | num j =>
              simp only [omegaMult, hℓ_last, ite_true]
              by_cases hj_dup : j.val = h - 2
              · have hj_rng : 1 ≤ j.val ∧ j.val ≤ h - 1 := by omega
                rw [ite_eq_left hj_rng, ite_eq_left hj_dup]
                exact card_filter_range_eq_two (a := h - 3) (b := h - 1)
                  (by omega) (by omega) (by omega) fun r hr ↦ by
                  by_cases htop : r = h - 1
                  · rw [htop, hchild_top]
                    exact ⟨fun _ ↦ Or.inr rfl,
                      fun _ ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
                  · rw [hchild_lt r (by omega)]
                    exact ⟨fun heq ↦ (by have : r + 1 = j.val := num_val_eq_of_eq heq; left; omega),
                      fun hOr ↦ by
                        rcases hOr with rfl | hbad
                        · exact congrArg EcoLabel.num (Fin.ext (by dsimp; omega))
                        · exact absurd hbad htop⟩
              · rw [ite_eq_right hj_dup, add_zero]
                by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
                · rw [ite_eq_left hj]
                  exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
                    by_cases htop : r = h - 1
                    · rw [htop, hchild_top]
                      exact ⟨fun heq ↦ by
                          have hv := congrArg (fun x : EcoLabel h k ↦
                            match x with | .num u => u.val | .high _ => 0) heq
                          exact absurd hv.symm hj_dup,
                        fun e ↦ by omega⟩
                    · rw [hchild_lt r (by omega)]
                      exact ⟨fun heq ↦ (by have : r + 1 = j.val := num_val_eq_of_eq heq; omega),
                        fun e ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
                · rw [ite_eq_right hj]
                  exact card_filter_range_eq_zero fun r hr heq ↦ by
                    by_cases htop : r = h - 1
                    · rw [htop, hchild_top] at heq
                      have hv := congrArg (fun x : EcoLabel h k ↦
                        match x with | .num u => u.val | .high _ => 0) heq
                      exact hj_dup hv.symm
                    · rw [hchild_lt r (by omega)] at heq
                      have : r + 1 = j.val := num_val_eq_of_eq heq; omega
            | high t =>
              simp only [omegaMult, show t.val ≠ ℓ + 1 by omega, ite_false]
              exact card_filter_range_eq_zero fun r hr heq ↦ by
                by_cases htop : r = h - 1
                · rw [htop, hchild_top] at heq; cases heq
                · rw [hchild_lt r (by omega)] at heq; cases heq
          · have hℓ1_lt : ℓ + 1 < k - 2 := by omega
            have hchild_top :
                ecoLabel (k := k) hh2 (insertUD p (h - 1)) = .high ⟨ℓ + 1, hℓ1_lt⟩ := by
              rw [ecoLabel_insertUD hh2 hk hp (by rw [hbd]; omega),
                dite_eq_right (by omega), ite_eq_right hp0, ite_eq_right (by omega),
                dite_eq_left hℓ1_lt]
            cases L' with
            | num j =>
              simp only [omegaMult, hℓ_last, ite_false]
              by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
              · rw [ite_eq_left hj]
                exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
                  by_cases htop : r = h - 1
                  · rw [htop, hchild_top]
                    exact ⟨fun heq ↦ (by cases heq), fun e ↦ by omega⟩
                  · rw [hchild_lt r (by omega)]
                    exact ⟨fun heq ↦ (by have : r + 1 = j.val := num_val_eq_of_eq heq; omega),
                      fun e ↦ congrArg EcoLabel.num (Fin.ext (by dsimp; omega))⟩
              · rw [ite_eq_right hj]
                exact card_filter_range_eq_zero fun r hr heq ↦ by
                  by_cases htop : r = h - 1
                  · rw [htop, hchild_top] at heq; cases heq
                  · rw [hchild_lt r (by omega)] at heq
                    have : r + 1 = j.val := num_val_eq_of_eq heq; omega
            | high t =>
              simp only [omegaMult]
              by_cases ht_eq : t.val = ℓ + 1
              · rw [ite_eq_left ht_eq]
                exact card_filter_range_eq_one (a := h - 1) (by omega) fun r hr ↦ by
                  by_cases htop : r = h - 1
                  · rw [htop, hchild_top]
                    exact ⟨fun _ ↦ rfl,
                      fun _ ↦ congrArg EcoLabel.high (Fin.ext (by dsimp; omega))⟩
                  · rw [hchild_lt r (by omega)]
                    exact ⟨fun heq ↦ (by cases heq), fun e ↦ absurd e htop⟩
              · rw [ite_eq_right ht_eq]
                exact card_filter_range_eq_zero fun r hr heq ↦ by
                  by_cases htop : r = h - 1
                  · rw [htop, hchild_top] at heq
                    have hv := congrArg (fun x : EcoLabel h k ↦
                      match x with | .high u => u.val | .num _ => 0) heq
                    exact ht_eq hv.symm
                  · rw [hchild_lt r (by omega)] at heq; cases heq

/-! ### Succession rule `Ω_{h,2}` (Eq. `\label{rule_h2}`, `h ≥ 3, k = 2`) -/

/-- Label in `Fin h` (representing `(i.val + 1)`) for a path in `𝒟^{(h,2)}` (`h ≥ 3`). -/
def ecoLabelTwo {h : ℕ} (hh : 3 ≤ h) (p : DyckWord) : Fin h :=
  if p = 0 then ⟨0, by omega⟩
  else if ht : initUpRun p < h then ⟨initUpRun p, ht⟩
  else ⟨h - 2, by omega⟩

/-- Production multiplicity of label `j` from label `i` in `Ω_{h,2}` (`main.tex:103–111`). -/
def omegaTwoMult {h : ℕ} (i j : Fin h) : ℕ :=
  if i.val = 0 then
    if j.val = 1 then 1 else 0
  else if i.val + 1 < h then
    if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then 1 else 0
  else
    (if 1 ≤ j.val ∧ j.val ≤ h - 1 then 1 else 0) + (if j.val = h - 2 then 1 else 0)

/-- **Succession rule `Ω_{h,2}` (Eq. `\label{rule_h2}`, `main.tex:103–111`)**:
for `h ≥ 3` and `p ∈ 𝒟^{(h,2)}`, the number of children in `θ(p)` with label `j` equals
`omegaTwoMult (ecoLabelTwo hh p) j`. -/
theorem successionRule_omega_h2 {h : ℕ} (hh : 3 ≤ h) {p : DyckWord}
    (hp : IsRestrictedDyck h 2 p) (j : Fin h) :
    ((ecoChildren h 2 p).filter (fun q ↦ ecoLabelTwo hh q = j)).card =
      omegaTwoMult (ecoLabelTwo hh p) j := by
  have hp_ht := ((isRestrictedDyck_iff h 2 p).mp hp).1
  have hcard : ((ecoChildren h 2 p).filter (fun q ↦ ecoLabelTwo hh q = j)).card =
      ((Finset.range (activeSiteBound h 2 p)).filter
        (fun r ↦ ecoLabelTwo hh (insertUD p r) = j)).card := by
    rw [ecoChildren_eq_image, Finset.filter_image]
    refine Finset.card_image_of_injOn ?_
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := le_initUpRun_of_lt_activeSiteBound hp_ht
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
    have h2 := le_initUpRun_of_lt_activeSiteBound hp_ht
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
    have hinit := congrArg initUpRun heq
    rw [initUpRun_insertUD h1, initUpRun_insertUD h2] at hinit
    omega
  rw [hcard]
  have hchild : ∀ r < activeSiteBound h 2 p,
      ecoLabelTwo hh (insertUD p r) =
        if hlt : r + 1 < h then ⟨r + 1, hlt⟩ else ⟨h - 2, by omega⟩ := by
    intro r hr
    have hr_up := le_initUpRun_of_lt_activeSiteBound hp_ht hr
    unfold ecoLabelTwo
    rw [ite_eq_right (insertUD_ne_zero p r), initUpRun_insertUD hr_up]
  by_cases hp0 : p = 0
  · subst hp0
    have hbd : activeSiteBound h 2 0 = 1 := activeSiteBound_zero h 2
    have hlab : ecoLabelTwo hh 0 = ⟨0, by omega⟩ := by simp [ecoLabelTwo]
    have hc0 : ecoLabelTwo hh (insertUD 0 0) = ⟨1, by omega⟩ := by
      rw [hchild 0 (by rw [hbd]; omega), dite_eq_left (by omega)]
    rw [hbd, hlab]
    simp only [omegaTwoMult, ite_true]
    by_cases hj : j.val = 1
    · rw [ite_eq_left hj]
      exact card_filter_range_eq_one (a := 0) (by omega) fun r hr ↦ by
        have hr0 : r = 0 := by omega
        subst hr0; rw [hc0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ Fin.ext (by dsimp; omega)⟩
    · rw [ite_eq_right hj]
      exact card_filter_range_eq_zero fun r hr heq ↦ by
        have hr0 : r = 0 := by omega
        subst hr0; rw [hc0] at heq; exact hj (congrArg Fin.val heq).symm
  · have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp0
    have ht_le : initUpRun p ≤ h := (initUpRun_le_height p).trans hp_ht
    by_cases ht_lt : initUpRun p < h - 1
    · set t := initUpRun p
      have hbd : activeSiteBound h 2 p = t + 1 := by
        rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_left (by omega)]
      have hlab : ecoLabelTwo hh p = ⟨t, by omega⟩ := by
        unfold ecoLabelTwo; rw [ite_eq_right hp0, dite_eq_left (by omega)]
      rw [hbd, hlab]
      simp only [omegaTwoMult, show t ≠ 0 by omega, ite_false, show t + 1 < h by omega, ite_true]
      by_cases hj : 1 ≤ j.val ∧ j.val ≤ t + 1
      · rw [ite_eq_left hj]
        exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
          rw [hchild r (by rw [hbd]; exact hr), dite_eq_left (by omega)]
          exact ⟨fun heq ↦ (by have := congrArg Fin.val heq; dsimp at this; omega),
            fun e ↦ Fin.ext (by dsimp; omega)⟩
      · rw [ite_eq_right hj]
        exact card_filter_range_eq_zero fun r hr heq ↦ by
          rw [hchild r (by rw [hbd]; exact hr), dite_eq_left (by omega)] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
    · by_cases ht_hm1 : initUpRun p = h - 1
      · have hbd : activeSiteBound h 2 p = h := by
          rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_left (by omega)]; omega
        have hlab : ecoLabelTwo hh p = ⟨h - 1, by omega⟩ := by
          unfold ecoLabelTwo; rw [ite_eq_right hp0, dite_eq_left (by omega)]
          exact Fin.ext (by dsimp; omega)
        rw [hbd, hlab]
        simp only [omegaTwoMult, show h - 1 ≠ 0 by omega, ite_false,
          show ¬ (h - 1 + 1 < h) by omega]
        by_cases hj_dup : j.val = h - 2
        · have hj_rng : 1 ≤ j.val ∧ j.val ≤ h - 1 := by omega
          rw [ite_eq_left hj_rng, ite_eq_left hj_dup]
          exact card_filter_range_eq_two (a := h - 3) (b := h - 1)
            (by omega) (by omega) (by omega) fun r hr ↦ by
            rw [hchild r (by rw [hbd]; exact hr)]
            by_cases htop : r = h - 1
            · rw [dite_eq_right (by omega)]
              exact ⟨fun _ ↦ Or.inr htop, fun _ ↦ Fin.ext (by dsimp; omega)⟩
            · rw [dite_eq_left (by omega)]
              exact ⟨fun heq ↦ (by have := congrArg Fin.val heq; dsimp at this; left; omega),
                fun hOr ↦ by
                  rcases hOr with rfl | hbad
                  · exact Fin.ext (by dsimp; omega)
                  · exact absurd hbad htop⟩
        · rw [ite_eq_right hj_dup, add_zero]
          by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
          · rw [ite_eq_left hj]
            exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
              rw [hchild r (by rw [hbd]; exact hr)]
              by_cases htop : r = h - 1
              · rw [dite_eq_right (by omega)]
                exact ⟨fun heq ↦ by
                    have := congrArg Fin.val heq; dsimp at this; exact absurd this.symm hj_dup,
                  fun e ↦ by omega⟩
              · rw [dite_eq_left (by omega)]
                exact ⟨fun heq ↦ (by have := congrArg Fin.val heq; dsimp at this; omega),
                  fun e ↦ Fin.ext (by dsimp; omega)⟩
          · rw [ite_eq_right hj]
            exact card_filter_range_eq_zero fun r hr heq ↦ by
              rw [hchild r (by rw [hbd]; exact hr)] at heq
              by_cases htop : r = h - 1
              · rw [dite_eq_right (by omega)] at heq
                have := congrArg Fin.val heq; dsimp at this; omega
              · rw [dite_eq_left (by omega)] at heq
                have := congrArg Fin.val heq; dsimp at this; omega
      · have hbd : activeSiteBound h 2 p = h - 1 := by
          rw [activeSiteBound_eq, ite_eq_right hp0, ite_eq_right (by omega),
            ite_eq_right (by omega)]
        have hlab : ecoLabelTwo hh p = ⟨h - 2, by omega⟩ := by
          unfold ecoLabelTwo; rw [ite_eq_right hp0, dite_eq_right (by omega)]
        rw [hbd, hlab]
        simp only [omegaTwoMult, show h - 2 ≠ 0 by omega, ite_false,
          show h - 2 + 1 = h - 1 by omega, show h - 1 < h by omega, ite_true]
        by_cases hj : 1 ≤ j.val ∧ j.val ≤ h - 1
        · rw [ite_eq_left hj]
          exact card_filter_range_eq_one (a := j.val - 1) (by omega) fun r hr ↦ by
            rw [hchild r (by rw [hbd]; exact hr), dite_eq_left (by omega)]
            exact ⟨fun heq ↦ (by have := congrArg Fin.val heq; dsimp at this; omega),
              fun e ↦ Fin.ext (by dsimp; omega)⟩
        · rw [ite_eq_right hj]
          exact card_filter_range_eq_zero fun r hr heq ↦ by
            rw [hchild r (by rw [hbd]; exact hr), dite_eq_left (by omega)] at heq
            have := congrArg Fin.val heq; dsimp at this; omega

/-! ### Label counts by semilength and exact ECO recurrences -/

/-- Number of paths in `𝒟_n^{(h,k)}` carrying label `L`. -/
def labelCount {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) (L : EcoLabel h k) : ℕ :=
  Fintype.card { p : RestrictedDyck h k n // ecoLabel (k := k) hh p.val = L }

theorem labelCount_eq_card {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) (L : EcoLabel h k) :
    labelCount (k := k) hh n L =
      Fintype.card { p : RestrictedDyck h k n // ecoLabel (k := k) hh p.val = L } := by
  rfl

/-- Partition of `D_n^{(h,k)}` by label:
`D_n^{(h,k)} = ∑_{i : Fin h} labelCount n (num i) + ∑_{s : Fin (k - 2)} labelCount n (high s)`. -/
theorem restrictedDyckCount_eq_sum_labelCount {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    restrictedDyckCount h k n =
      (∑ i : Fin h, labelCount (k := k) hh n (.num i)) +
      (∑ s : Fin (k - 2), labelCount (k := k) hh n (.high s)) := by
  rw [restrictedDyckCount_eq_card]
  unfold labelCount
  have hpart :
      Fintype.card (RestrictedDyck h k n) =
        ∑ L : EcoLabel h k,
          Fintype.card { p : RestrictedDyck h k n // ecoLabel (k := k) hh p.val = L } := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : RestrictedDyck h k n ↦
      ecoLabel (k := k) hh p.val)).symm
  rw [hpart, Fintype.sum_equiv (ecoLabelEquivSum h k)
    (fun L ↦ Fintype.card { p : RestrictedDyck h k n // ecoLabel (k := k) hh p.val = L })
    (fun x ↦ Fintype.card { p : RestrictedDyck h k n //
      ecoLabel (k := k) hh p.val = (ecoLabelEquivSum h k).symm x })
    (fun L ↦ by simp)]
  rw [Fintype.sum_sum_type]
  rfl

/-- Master ECO count identity: for every target label `L'`,
`labelCount (n + 1) L' = ∑ L, omegaMult L L' * labelCount n L`. -/
theorem labelCount_succ_eq_sum {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (n : ℕ) (L' : EcoLabel h k) :
    labelCount (k := k) (by omega : 2 ≤ h) (n + 1) L' =
      ∑ L : EcoLabel h k,
        omegaMult L L' * labelCount (k := k) (by omega : 2 ≤ h) n L := by
  have hh2 : 2 ≤ h := by omega
  unfold labelCount
  let fiber (p : RestrictedDyck h k n) : Finset DyckWord :=
    (ecoChildren h k p.val).filter (fun q ↦ ecoLabel (k := k) hh2 q = L')
  let e : { q' : RestrictedDyck h k (n + 1) // ecoLabel (k := k) hh2 q'.val = L' } ≃
      Σ p : RestrictedDyck h k n, { w : DyckWord // w ∈ fiber p } :=
    { toFun := fun q' ↦
        have hq'0 : q'.1.val ≠ 0 := by
          intro h0; have := q'.1.semilength_eq; rw [h0, DyckWord.semilength_zero] at this; omega
        have hsemi : (removeFirstPeak q'.1.val).semilength = n := by
          have := semilength_removeFirstPeak hq'0; have := q'.1.semilength_eq; omega
        let p : RestrictedDyck h k n :=
          ⟨removeFirstPeak q'.1.val, hsemi,
            isRestrictedDyck_removeFirstPeak (by omega) hq'0 q'.1.isRestricted⟩
        ⟨p, ⟨q'.1.val, Finset.mem_filter.mpr
          ⟨mem_ecoChildren_removeFirstPeak hh2 (by omega) hq'0 q'.1.isRestricted, q'.2⟩⟩⟩
      invFun := fun ⟨p, ⟨w, hw⟩⟩ ↦
        have hw' := Finset.mem_filter.mp hw
        have hsemi : w.semilength = n + 1 := by
          rcases mem_ecoChildren_iff.mp hw'.1 with ⟨r, _, heq⟩
          rw [← heq, semilength_insertUD, p.semilength_eq]
        have hres : IsRestrictedDyck h k w := by
          rcases mem_ecoChildren_iff.mp hw'.1 with ⟨r, hr, heq⟩
          rw [← heq]
          exact isRestrictedDyck_insertUD_active hh2 (by omega) p.isRestricted hr
        ⟨⟨w, hsemi, hres⟩, hw'.2⟩
      left_inv := fun ⟨⟨w, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨p, ⟨w, hw⟩⟩ ↦ by
        have hw' := Finset.mem_filter.mp hw
        rcases mem_ecoChildren_iff.mp hw'.1 with ⟨r, hr, heq⟩
        have hp_ht := ((isRestrictedDyck_iff h k p.val).mp p.isRestricted).1
        have hr_up := le_initUpRun_of_lt_activeSiteBound hp_ht hr
        have hrem : removeFirstPeak w = p.val := by
          rw [← heq, removeFirstPeak_insertUD hr_up]
        dsimp only
        generalize_proofs h1 h2
        have hp_eq : (⟨removeFirstPeak w, h1, h2⟩ : RestrictedDyck h k n) = p :=
          RestrictedDyck.ext hrem
        subst hp_eq
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ p : RestrictedDyck h k n,
      Fintype.card { w : DyckWord // w ∈ fiber p } =
        omegaMult (ecoLabel (k := k) hh2 p.val) L' := by
    intro p
    rw [Fintype.card_coe]
    exact successionRule_omega_hk hh hk p.isRestricted L'
  simp_rw [hfib]
  rw [Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun p : RestrictedDyck h k n ↦
      ecoLabel (k := k) hh2 p.val)).symm
    (fun p ↦ omegaMult (ecoLabel (k := k) hh2 p.val) L')
    (fun x ↦ omegaMult x.1 L')
    (fun _ ↦ rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rfl

/-- Base case: the only path of semilength `0` is `ε`, which has label `(1)`. -/
theorem labelCount_zero {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) (L : EcoLabel h k) :
    labelCount (k := k) hh 0 L = if L = .num ⟨0, by omega⟩ then 1 else 0 := by
  unfold labelCount
  let huniq : Unique (RestrictedDyck h k 0) :=
    { default := ⟨0, DyckWord.semilength_zero, isRestrictedDyck_zero h k hk⟩
      uniq := fun p ↦ by
        ext1
        have hlen : p.val.toList.length = 0 := by
          rw [← DyckWord.two_mul_semilength_eq_length, p.semilength_eq]
        exact DyckWord.toList_eq_nil.mp (List.eq_nil_of_length_eq_zero hlen) }
  by_cases hL : L = .num ⟨0, by omega⟩
  · subst hL
    rw [ite_eq_left rfl]
    have huniq' : Unique { p : RestrictedDyck h k 0 //
        ecoLabel (k := k) hh p.val = .num ⟨0, by omega⟩ } :=
      { default := ⟨huniq.default, by
          change ecoLabel (k := k) hh (0 : DyckWord) = .num ⟨0, by omega⟩
          simp [ecoLabel]⟩
        uniq := fun ⟨p, _⟩ ↦ Subtype.ext (huniq.uniq p) }
    exact Fintype.card_unique
  · rw [ite_eq_right hL]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hp0 : p = huniq.default := huniq.uniq p
    rw [hp0] at hp
    have h0 : ecoLabel (k := k) hh (0 : DyckWord) = .num ⟨0, by omega⟩ := by simp [ecoLabel]
    exact hL (hp.symm.trans h0)

/-- For `n ≥ 1`, no path in `𝒟_n^{(h,k)}` has label `(1)`. -/
theorem labelCount_num_zero_succ {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (n : ℕ) :
    labelCount (k := k) (by omega : 2 ≤ h) (n + 1) (.num ⟨0, by omega⟩) = 0 := by
  rw [labelCount_succ_eq_sum hh hk n]
  refine Finset.sum_eq_zero fun L _ ↦ ?_
  cases L with
  | num i =>
    have hm : omegaMult (h := h) (k := k) (.num i) (.num ⟨0, by omega⟩) = 0 := by
      unfold omegaMult; dsimp only; split_ifs <;> omega
    rw [hm, zero_mul]
  | high s =>
    have hm : omegaMult (h := h) (k := k) (.high s) (.num ⟨0, by omega⟩) = 0 := by
      unfold omegaMult; dsimp only; split_ifs <;> omega
    rw [hm, zero_mul]

/-- Explicit recurrence for `labelCount (n + 1) (.num j)` (`1 ≤ j.val ≤ h - 1`, corresponding to
labels `(2), ..., (h)` in Section 4, `main.tex:283–357`). -/
theorem labelCount_num_succ {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (n : ℕ) {j : Fin h}
    (hj : 1 ≤ j.val) :
    labelCount (k := k) (by omega : 2 ≤ h) (n + 1) (.num j) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ j.val - 1 ≤ i.val),
        labelCount (k := k) (by omega : 2 ≤ h) n (.num i)) +
      (∑ s : Fin (k - 2), labelCount (k := k) (by omega : 2 ≤ h) n (.high s)) +
      if j.val = h - 2 then
        labelCount (k := k) (by omega : 2 ≤ h) n (.high ⟨k - 3, by omega⟩)
      else 0 := by
  have hh2 : 2 ≤ h := by omega
  rw [labelCount_succ_eq_sum hh hk n (.num j)]
  have hsum_eq :
      ∑ L : EcoLabel h k, omegaMult L (.num j) * labelCount (k := k) hh2 n L =
        ∑ x : Fin h ⊕ Fin (k - 2),
          omegaMult ((ecoLabelEquivSum h k).symm x) (.num j) *
            labelCount (k := k) hh2 n ((ecoLabelEquivSum h k).symm x) :=
    Fintype.sum_equiv (ecoLabelEquivSum h k)
      (fun L ↦ omegaMult L (.num j) * labelCount (k := k) hh2 n L)
      (fun x ↦ omegaMult ((ecoLabelEquivSum h k).symm x) (.num j) *
        labelCount (k := k) hh2 n ((ecoLabelEquivSum h k).symm x))
      (fun _ ↦ by simp)
  rw [hsum_eq, Fintype.sum_sum_type]
  simp only [ecoLabelEquivSum, Equiv.coe_fn_symm_mk]
  have h1 :
      ∑ i : Fin h,
          omegaMult (h := h) (k := k) (.num i) (.num j) * labelCount (k := k) hh2 n (.num i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ j.val - 1 ≤ i.val),
        labelCount (k := k) hh2 n (.num i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [omegaMult]
    by_cases hcond : j.val - 1 ≤ i.val
    · rw [ite_eq_left hcond]
      split_ifs <;> first | (simp; done) | omega
    · rw [ite_eq_right hcond]
      split_ifs <;> first | (simp; done) | omega
  have h2 :
      ∑ s : Fin (k - 2),
          omegaMult (h := h) (k := k) (.high s) (.num j) * labelCount (k := k) hh2 n (.high s) =
      (∑ s : Fin (k - 2), labelCount (k := k) hh2 n (.high s)) +
      if j.val = h - 2 then
        labelCount (k := k) hh2 n (.high ⟨k - 3, by omega⟩)
      else 0 := by
    have hterm : ∀ s : Fin (k - 2),
        omegaMult (.high s) (.num j) * labelCount (k := k) hh2 n (.high s) =
          labelCount (k := k) hh2 n (.high s) +
          if s.val + 1 = k - 2 ∧ j.val = h - 2 then
            labelCount (k := k) hh2 n (.high s)
          else 0 := by
      intro s
      simp only [omegaMult]
      have hj_rng : 1 ≤ j.val ∧ j.val ≤ h - 1 := ⟨hj, by omega⟩
      by_cases hs : s.val + 1 = k - 2
      · rw [ite_eq_left hs, ite_eq_left hj_rng]
        by_cases hj2 : j.val = h - 2
        · simp [hs, hj2]; omega
        · simp [hs, hj2]
      · rw [ite_eq_right hs, ite_eq_left hj_rng]
        simp [hs]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    by_cases hj2 : j.val = h - 2
    · rw [ite_eq_left hj2]
      rw [Finset.sum_eq_single ⟨k - 3, by omega⟩]
      · simp [hj2, show k - 3 + 1 = k - 2 by omega]
      · intro s _ hs
        have hne : s.val + 1 ≠ k - 2 := fun e ↦ hs (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hj2]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hj2]
  rw [h1, h2, add_assoc]

/-- Explicit recurrence for `labelCount (n + 1) (.high s)` (`s = 0, ..., k - 3`, corresponding to
`T_0, ..., T_{k-3}` in Section 4, `main.tex:358–366`). -/
theorem labelCount_high_succ {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (n : ℕ) (s : Fin (k - 2)) :
    labelCount (k := k) (by omega : 2 ≤ h) (n + 1) (.high s) =
      if s.val = 0 then
        labelCount (k := k) (by omega : 2 ≤ h) n (.num ⟨h - 1, by omega⟩)
      else
        labelCount (k := k) (by omega : 2 ≤ h) n (.high ⟨s.val - 1, by omega⟩) := by
  have hh2 : 2 ≤ h := by omega
  rw [labelCount_succ_eq_sum hh hk n (.high s)]
  have hsum_eq :
      ∑ L : EcoLabel h k, omegaMult L (.high s) * labelCount (k := k) hh2 n L =
        ∑ x : Fin h ⊕ Fin (k - 2),
          omegaMult ((ecoLabelEquivSum h k).symm x) (.high s) *
            labelCount (k := k) hh2 n ((ecoLabelEquivSum h k).symm x) :=
    Fintype.sum_equiv (ecoLabelEquivSum h k)
      (fun L ↦ omegaMult L (.high s) * labelCount (k := k) hh2 n L)
      (fun x ↦ omegaMult ((ecoLabelEquivSum h k).symm x) (.high s) *
        labelCount (k := k) hh2 n ((ecoLabelEquivSum h k).symm x))
      (fun _ ↦ by simp)
  rw [hsum_eq, Fintype.sum_sum_type]
  simp only [ecoLabelEquivSum, Equiv.coe_fn_symm_mk]
  by_cases hs : s.val = 0
  · rw [ite_eq_left hs]
    have h1 :
        ∑ i : Fin h,
            omegaMult (h := h) (k := k) (.num i) (.high s) * labelCount (k := k) hh2 n (.num i) =
        labelCount (k := k) hh2 n (.num ⟨h - 1, by omega⟩) := by
      rw [Finset.sum_eq_single ⟨h - 1, by omega⟩]
      · simp [omegaMult, hs, show h - 1 + 1 = h by omega]
      · intro i _ hi
        have hne : i.val + 1 ≠ h := fun e ↦ hi (Fin.ext (by dsimp; omega))
        simp [omegaMult, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 :
        ∑ t : Fin (k - 2),
          omegaMult (h := h) (k := k) (.high t) (.high s) * labelCount (k := k) hh2 n (.high t) =
          0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [omegaMult, hs]
    rw [h1, h2, add_zero]
  · rw [ite_eq_right hs]
    have h1 :
        ∑ i : Fin h,
          omegaMult (h := h) (k := k) (.num i) (.high s) * labelCount (k := k) hh2 n (.num i) =
          0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [omegaMult, hs]
    have h2 :
        ∑ t : Fin (k - 2),
          omegaMult (h := h) (k := k) (.high t) (.high s) * labelCount (k := k) hh2 n (.high t) =
        labelCount (k := k) hh2 n (.high ⟨s.val - 1, by omega⟩) := by
      rw [Finset.sum_eq_single ⟨s.val - 1, by omega⟩]
      · unfold omegaMult
        dsimp only
        rw [ite_eq_left (by omega : s.val = s.val - 1 + 1), one_mul]
      · intro t _ ht
        have hne : s.val ≠ t.val + 1 := fun e ↦ ht (Fin.ext (by dsimp; omega))
        simp [omegaMult, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2, zero_add]

end Papers.arxiv_2605_03567
