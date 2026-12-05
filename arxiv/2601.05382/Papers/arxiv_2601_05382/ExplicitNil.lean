module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.NilpotentMould

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit Computation of `Nil^•` on Words of Length at Most 3

Formalizes Section 5.2 (`\label{varnilpo}`, lines 781–1026) of Jacky Cresson and Jordy Palafox,
"Variance of vector fields -- Definition and properties" (`arXiv:2601.05382`):

- Overdetermined variance induction identities `(cal1)`, `(calr)`, `(cali)`, the diagonal `∇`
  recursion `(807)`, and their universal weight-space counterparts (valid without distinctness).
- Remark 1 non-injectivity witness (`d = 2`, `λ = (i, -i)` on prepared indices `(m, m)`).
- Lemmas 1, 2, and 3 computing `Nil^•` on all words of lengths `1`, `2`, and `3`, repairs of the
  Table 1 errata and Table 2 omissions, and explicit counterexamples to the Table 1 errata.

## Main declarations

- `Papers.arxiv_2601_05382.Mould.nilMould_eq_pullback`,
  `Papers.arxiv_2601_05382.Mould.nilMould_cal1`,
  `Papers.arxiv_2601_05382.Mould.nilMould_calr`,
  `Papers.arxiv_2601_05382.Mould.nilMould_cali`,
  `Papers.arxiv_2601_05382.Mould.nilMould_nabla_eq`,
  `Papers.arxiv_2601_05382.Mould.nilMould_cal1_weight`,
  `Papers.arxiv_2601_05382.Mould.nilMould_calr_weight`,
  `Papers.arxiv_2601_05382.Mould.nilMould_cali_weight`.
- `Papers.arxiv_2601_05382.remark1_noninjective_weight`.
- `Papers.arxiv_2601_05382.Mould.lemma1_nonres`, `Papers.arxiv_2601_05382.Mould.lemma1_res`,
  `Papers.arxiv_2601_05382.Mould.lemma2_nonres_nonzero`, ...,
  `Papers.arxiv_2601_05382.Mould.lemma3_nonres_row1`, ...,
  `Papers.arxiv_2601_05382.Mould.lemma3_res_all_nonzero`.
- `Papers.arxiv_2601_05382.Mould.counterexample_lemma3_row3`,
  `Papers.arxiv_2601_05382.Mould.counterexample_lemma3_row4`,
  `Papers.arxiv_2601_05382.Mould.counterexample_lemma3_row8`.

## Source correspondence

- `main.tex` (Section 5.2, lines 781–1026).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Lemma 3, Table 1, Row 3 (`(ω', ω, -ω') ↦ 0`): omits `ω ≠ ω'`; at `ω = ω'`,
  `Nil^{ω,ω,-ω} = -ω⁻² ≠ 0` (`counterexample_lemma3_row3`).
- Lemma 3, Table 1, Row 4 (`(ω, -ω, ω') ↦ ω⁻¹ω'⁻¹`): omits `ω ≠ ω'`; at `ω = ω'`,
  `Nil^{ω,-ω,ω} = 2ω⁻² ≠ ω⁻²` (`counterexample_lemma3_row4`).
- Lemma 3, Table 1, Row 8 (`(ω, 0, 0) ↦ ω⁻²`): true value is `-ω⁻²` (`counterexample_lemma3_row8`).
- Lemma 3, Table 2: omits `ω ≠ 0` on rows 2–4 and omits `ω₁, ω₂, ω₃ ≠ 0, ω₁ + ω₂ + ω₃ = 0`
  (`lemma3_res_all_nonzero`).
-/

public section

namespace Papers.arxiv_2601_05382

namespace Mould

/-! ### 1. Pullback characterization and overdetermined variance equations -/

section OverdeterminedInduction

/-- Universal pullback identity: `nilMould ω` depends on a word solely via its weight list. -/
theorem nilMould_eq_pullback {α : Type*} (ω : α → ℂ) (w : List α) :
    nilMould ω w = nilMould id (w.map ω) := by
  have hid : pullbackMould (id : ℂ → ℂ) preNormLogUniv = preNormLogUniv := by
    ext u; simp [pullbackMould_apply]
  have hidR : pullbackMould (id : ℂ → ℂ) preNormResUniv = preNormResUniv := by
    ext u; simp [pullbackMould_apply]
  have hnilId :
      nilMould id = expMould preNormLogUniv * preNormResUniv * expMould (-preNormLogUniv) := by
    rw [nilMould_def, preNormP_def, preNormQ_def, preNormR_def, preNormLog_def, hid, hidR]
  have hnil :
      nilMould ω =
        pullbackMould ω
          (expMould preNormLogUniv * preNormResUniv * expMould (-preNormLogUniv)) := by
    rw [nilMould_def, preNormP_def, preNormQ_def, preNormR_def, preNormLog_def,
      pullbackMould_mul, pullbackMould_mul, pullbackMould_expMould, pullbackMould_expMould,
      pullbackMould_neg]
  rw [hnil, ← hnilId, pullbackMould_apply]

/-- Composition identity for `nilMould` under alphabet maps. -/
theorem nilMould_comp {α β : Type*} (f : α → β) (ω : β → ℂ) (w : List α) :
    nilMould (ω ∘ f) w = nilMould ω (w.map f) := by
  rw [nilMould_eq_pullback (ω ∘ f) w, nilMould_eq_pullback ω (w.map f), List.map_map]

private lemma varAt_eq_of_eq {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α)
    (M : Mould α) {w : List α} {i : Fin w.length} (h : w[i] = c) :
    varAt ω c M w i =
      ω c * M w + evalOpt M (conf? w i.val) - evalOpt M (conb? w i.val) := by
  change (if w[i] = c then _ else _) = _
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne)]

private lemma varAt_eq_zero_of_ne {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α)
    (M : Mould α) {w : List α} {i : Fin w.length} (h : w[i] ≠ c) :
    varAt ω c M w i = 0 := by
  change (if w[i] = c then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]

private lemma conf?_eq_some {α : Type*} [Add α] {w : List α} {i : ℕ} (hi : i + 1 < w.length) :
    conf? w i = some (w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2)) := by
  change (if h : _ then _ else _) = _
  rw [dite_eq_left hi]

private lemma conb?_eq_some {α : Type*} [Add α] {w : List α} {i : ℕ}
    (hi0 : 0 < i) (hi1 : i < w.length) :
    conb? w i = some (w.take (i - 1) ++ (w[i - 1] + w[i]) :: w.drop (i + 1)) := by
  change (if h : _ then _ else _) = _
  rw [dite_eq_left ⟨hi0, hi1⟩]

private lemma getLast?_eq_some_mem {α : Type*} {w : List α} {x : α}
    (h : w.getLast? = some x) : x ∈ w := by
  cases w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton u a =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
      List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp

private lemma letterMould_mul_eq_zero {α : Type*} [DecidableEq α] (M : Mould α) (c : α)
    {w : List α} (hw : 0 < w.length) (h0 : w[0] ≠ c) : (letterMould c * M) w = 0 := by
  cases w with
  | nil => simp at hw
  | cons a u => rw [letterMould_mul]; exact ite_eq_right_iff.mpr fun ha ↦ absurd ha h0

private lemma mul_letterMould_eq_zero {α : Type*} [DecidableEq α] (M : Mould α) (c : α)
    {w : List α} (hw : 0 < w.length) (hl : w[w.length - 1] ≠ c) :
    (M * letterMould c) w = 0 := by
  rw [mul_letterMould]
  split_ifs with hcond
  · have hlast : w.getLast? = some w[w.length - 1] := by
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hw), List.getLast_eq_getElem]
    exact absurd (Option.some.inj (hlast.symm.trans hcond.2)) hl
  · rfl

/-- Left variance recursion for `nilMould` when the first letter does not recur in the tail. -/
theorem nilMould_cal1 {α : Type*} [Add α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) (n₁ n₂ : α) (u : List α) (h : n₁ ∉ n₂ :: u) :
    ω n₁ * nilMould ω (n₁ :: n₂ :: u) + nilMould ω ((n₁ + n₂) :: u) = nilMould ω (n₂ :: u) := by
  classical
  have hvar := congrArg (fun M : Mould α ↦ M (n₁ :: n₂ :: u)) (varMould_nilMould hω n₁)
  rw [varMould_apply] at hvar
  change ∑ i : Fin ((n₂ :: u).length + 1),
      varAt ω n₁ (nilMould ω) (n₁ :: n₂ :: u) i = _ at hvar
  rw [Fin.sum_univ_succ] at hvar
  have hhead : varAt ω n₁ (nilMould ω) (n₁ :: n₂ :: u) 0 =
      ω n₁ * nilMould ω (n₁ :: n₂ :: u) + nilMould ω ((n₁ + n₂) :: u) := by
    rw [varAt_eq_of_eq ω n₁ (nilMould ω) rfl]
    simp only [Fin.val_zero]
    rw [conf?_eq_some (by simp), conb?_zero, evalOpt_none, evalOpt_some, sub_zero]
    rfl
  have htail :
      ∑ j : Fin (n₂ :: u).length, varAt ω n₁ (nilMould ω) (n₁ :: n₂ :: u) j.succ = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      varAt_eq_zero_of_ne ω n₁ (nilMould ω) fun heq ↦ h (heq ▸ List.getElem_mem j.isLt)
  have hL : (letterMould n₁ * nilMould ω) (n₁ :: n₂ :: u) = nilMould ω (n₂ :: u) := by
    rw [letterMould_mul]; simp
  have hR : (nilMould ω * letterMould n₁) (n₁ :: n₂ :: u) = 0 := by
    rw [mul_letterMould]
    split_ifs with hcond
    · have hget := hcond.2
      rw [List.getLast?_cons_cons] at hget
      exact absurd (getLast?_eq_some_mem hget) h
    · rfl
  rw [hhead, htail, add_zero, sub_apply, hL, hR, sub_zero] at hvar
  exact hvar

/-- Right variance recursion for `nilMould` when the last letter does not recur in the prefix. -/
theorem nilMould_calr {α : Type*} [Add α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) (u : List α) (a b : α) (h : b ∉ u ++ [a]) :
    ω b * nilMould ω (u ++ [a, b]) - nilMould ω (u ++ [a + b]) = -nilMould ω (u ++ [a]) := by
  classical
  let w : List α := u ++ [a, b]
  have hwlen : w.length = u.length + 2 := by simp [w]
  let idx : Fin w.length := ⟨u.length + 1, by omega⟩
  have hvar := congrArg (fun M : Mould α ↦ M w) (varMould_nilMould hω b)
  rw [varMould_apply] at hvar
  have hsplit : w = (u ++ [a]) ++ [b] := by simp [w]
  have hw_idx : w[idx] = b := by change (u ++ [a, b])[u.length + 1]'(by simp) = b; simp
  have hsum : ∑ i : Fin w.length, varAt ω b (nilMould ω) w i =
      varAt ω b (nilMould ω) w idx := by
    refine Finset.sum_eq_single idx ?_ fun hmem ↦ absurd (Finset.mem_univ idx) hmem
    intro j _ hj
    have hjlt : j.val < u.length + 1 := by
      have hne : j.val ≠ u.length + 1 := fun heq ↦ hj (Fin.ext heq); omega
    have hmem : w[j] ∈ u ++ [a] := by
      by_cases hju : j.val < u.length
      · rw [show w[j] = u[j.val] from List.getElem_append_left hju]
        exact List.mem_append_left [a] (List.getElem_mem hju)
      · have hjeq : j.val = u.length := by omega
        have heq : w[j] = a := by change (u ++ [a, b])[j.val]'j.isLt = a; simp [hjeq]
        rw [heq]; simp
    exact varAt_eq_zero_of_ne ω b (nilMould ω) fun heq ↦ h (heq ▸ hmem)
  have hidx_val : varAt ω b (nilMould ω) w idx =
      ω b * nilMould ω w - nilMould ω (u ++ [a + b]) := by
    rw [varAt_eq_of_eq ω b (nilMould ω) hw_idx, conf?_eq_none (by simp [idx, hwlen]),
      conb?_eq_some (by simp [idx]) idx.isLt]
    have ha_eq : w[idx.val - 1] = a := by change (u ++ [a, b])[u.length]'(by simp) = a; simp
    have hb_eq : w[idx.val]'idx.isLt = b := hw_idx
    rw [show w.take (idx.val - 1) = u by simp [w, idx], ha_eq, hb_eq,
      List.drop_eq_nil_of_le (by simp [idx, hwlen]), evalOpt_none, evalOpt_some, add_zero]
  have hL : (letterMould b * nilMould ω) w = 0 := by
    refine letterMould_mul_eq_zero (nilMould ω) b (by omega) fun heq ↦ h ?_
    dsimp [w] at heq
    cases u with
    | nil => simp at heq; simp [heq]
    | cons x u' => simp at heq; simp [heq]
  have hR : (nilMould ω * letterMould b) w = nilMould ω (u ++ [a]) := by
    have hcond : w ≠ [] ∧ w.getLast? = some b := by
      refine ⟨by simp [w], ?_⟩
      rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]; simp
    rw [mul_letterMould, ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot),
      show w.dropLast = u ++ [a] by rw [hsplit, List.dropLast_concat]]
  rw [hsum, hidx_val, sub_apply, hL, hR, zero_sub] at hvar
  exact hvar

/-- Interior variance equation for `nilMould` at a unique interior letter. -/
theorem nilMould_cali {α : Type*} [Add α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) (w : List α) (i : Fin w.length)
    (hi0 : 0 < i.val) (hi1 : i.val + 1 < w.length)
    (h : ∀ j : Fin w.length, j ≠ i → w[j] ≠ w[i]) :
    ω w[i] * nilMould ω w - evalOpt (nilMould ω) (conb? w i.val) +
      evalOpt (nilMould ω) (conf? w i.val) = 0 := by
  classical
  have hwpos : 0 < w.length := Nat.lt_trans hi0 (Nat.lt_of_succ_lt hi1)
  have hvar := congrArg (fun M : Mould α ↦ M w) (varMould_nilMould hω w[i])
  rw [varMould_apply] at hvar
  have hsum : ∑ j : Fin w.length, varAt ω w[i] (nilMould ω) w j =
      varAt ω w[i] (nilMould ω) w i := by
    refine Finset.sum_eq_single i ?_ fun hmem ↦ absurd (Finset.mem_univ i) hmem
    intro j _ hj
    exact varAt_eq_zero_of_ne ω w[i] (nilMould ω) (h j hj)
  have hL : (letterMould w[i] * nilMould ω) w = 0 :=
    letterMould_mul_eq_zero (nilMould ω) w[i] hwpos
      (h ⟨0, hwpos⟩ fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega)
  have hR : (nilMould ω * letterMould w[i]) w = 0 :=
    mul_letterMould_eq_zero (nilMould ω) w[i] hwpos
      (h ⟨w.length - 1, Nat.sub_lt hwpos Nat.one_pos⟩ fun heq ↦ by
        have := congrArg Fin.val heq; simp at this; omega)
  rw [hsum, varAt_eq_of_eq ω w[i] (nilMould ω) rfl, sub_apply, hL, hR, sub_zero] at hvar
  linear_combination hvar

/-- Diagonal `∇` recursion for `nilMould` on words of length `≥ 2`. -/
theorem nilMould_nabla_eq {α : Type*} (ω : α → ℂ) (a b : α) (u : List α) :
    ((a :: (u ++ [b])).map ω).sum * nilMould ω (a :: (u ++ [b])) =
      nilMould ω (u ++ [b]) - nilMould ω (a :: u) := by
  have h := congrArg (fun M : Mould α ↦ M (a :: (u ++ [b]))) (nablaMould_nilMould ω)
  rw [nablaMould_apply, sub_apply, unitMould_mul, mul_unitMould] at h
  have hdrop : (a :: (u ++ [b])).dropLast = a :: u := by
    change ((a :: u) ++ [b]).dropLast = a :: u
    exact List.dropLast_concat
  simpa [hdrop] using h

/-- Diagonal `∇` identity for `nilMould` on length-1 words. -/
theorem nilMould_nabla_singleton {α : Type*} (ω : α → ℂ) (a : α) :
    ω a * nilMould ω [a] = 0 := by
  have h := congrArg (fun M : Mould α ↦ M [a]) (nablaMould_nilMould ω)
  simpa [nablaMould_apply, unitMould_mul, mul_unitMould] using h

/-- Diagonal `∇` recursion specialized to length-2 words. -/
theorem nilMould_nabla_pair {α : Type*} (ω : α → ℂ) (a b : α) :
    (ω a + ω b) * nilMould ω [a, b] = nilMould ω [b] - nilMould ω [a] := by
  simpa [add_assoc] using nilMould_nabla_eq ω a b []

/-- Diagonal `∇` recursion specialized to length-3 words. -/
theorem nilMould_nabla_triple {α : Type*} (ω : α → ℂ) (a b c : α) :
    (ω a + ω b + ω c) * nilMould ω [a, b, c] = nilMould ω [b, c] - nilMould ω [a, b] := by
  simpa [add_assoc] using nilMould_nabla_eq ω a c [b]

private def tagWithIdx : ℕ → List ℂ → List (ℕ × ℂ)
  | _, [] => []
  | k, z :: zs => (k, z) :: tagWithIdx (k + 1) zs

private lemma tagWithIdx_map_snd (k : ℕ) (ws : List ℂ) :
    (tagWithIdx k ws).map Prod.snd = ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons z zs ih => simp [tagWithIdx, ih]

private lemma tagWithIdx_fst_ge (k : ℕ) (ws : List ℂ) {p : ℕ × ℂ}
    (hp : p ∈ tagWithIdx k ws) : k ≤ p.1 := by
  induction ws generalizing k with
  | nil => simp [tagWithIdx] at hp
  | cons z zs ih =>
    simp only [tagWithIdx, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact le_rfl
    · exact le_trans (Nat.le_succ k) (ih (k + 1) hp')

private lemma tagWithIdx_fst_lt (k : ℕ) (ws : List ℂ) {p : ℕ × ℂ}
    (hp : p ∈ tagWithIdx k ws) : p.1 < k + ws.length := by
  induction ws generalizing k with
  | nil => simp [tagWithIdx] at hp
  | cons z zs ih =>
    simp only [tagWithIdx, List.mem_cons, List.length_cons] at hp ⊢
    rcases hp with rfl | hp'
    · omega
    · have := ih (k + 1) hp'; omega

/-- Universal weight-space left variance recursion, valid without letter distinctness. -/
theorem nilMould_cal1_weight (ω₁ ω₂ : ℂ) (ws : List ℂ) :
    ω₁ * nilMould id (ω₁ :: ω₂ :: ws) + nilMould id ((ω₁ + ω₂) :: ws) =
      nilMould id (ω₂ :: ws) := by
  let u : List (ℕ × ℂ) := tagWithIdx 2 ws
  have hnot : ((0, ω₁) : ℕ × ℂ) ∉ (1, ω₂) :: u := by
    intro hmem
    rw [List.mem_cons] at hmem
    rcases hmem with h01 | hmem'
    · have := congrArg Prod.fst h01; norm_num at this
    · have := tagWithIdx_fst_ge 2 ws hmem'; omega
  have hcal := nilMould_cal1 (ω := (Prod.snd : ℕ × ℂ → ℂ)) (fun _ _ ↦ rfl)
    (0, ω₁) (1, ω₂) u hnot
  simpa [u, nilMould_eq_pullback, tagWithIdx_map_snd] using hcal

/-- Universal weight-space right variance recursion, valid without letter distinctness. -/
theorem nilMould_calr_weight (ws : List ℂ) (ωp ωr : ℂ) :
    ωr * nilMould id (ws ++ [ωp, ωr]) - nilMould id (ws ++ [ωp + ωr]) =
      -nilMould id (ws ++ [ωp]) := by
  let u : List (ℕ × ℂ) := tagWithIdx 0 ws
  have hnot : ((ws.length + 1, ωr) : ℕ × ℂ) ∉ u ++ [(ws.length, ωp)] := by
    intro hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem' | heq
    · have := tagWithIdx_fst_lt 0 ws hmem'; omega
    · have := congrArg Prod.fst heq; dsimp at this; omega
  have hcal := nilMould_calr (ω := (Prod.snd : ℕ × ℂ → ℂ)) (fun _ _ ↦ rfl) u
    (ws.length, ωp) (ws.length + 1, ωr) hnot
  simpa [u, nilMould_eq_pullback, tagWithIdx_map_snd] using hcal

/-- Universal weight-space interior variance recursion on length-3 weight lists. -/
theorem nilMould_cali_weight (ω₁ ω₂ ω₃ : ℂ) :
    ω₂ * nilMould id [ω₁, ω₂, ω₃] - nilMould id [ω₁ + ω₂, ω₃] +
      nilMould id [ω₁, ω₂ + ω₃] = 0 := by
  let w : List (ℕ × ℂ) := [(0, ω₁), (1, ω₂), (2, ω₃)]
  let i : Fin w.length := ⟨1, by simp [w]⟩
  have huniq : ∀ j : Fin w.length, j ≠ i → w[j] ≠ w[i] := by
    intro j hj heq
    have hfst := congrArg Prod.fst heq
    fin_cases j <;> simp_all [w, i]
  have hcal := nilMould_cali (ω := (Prod.snd : ℕ × ℂ → ℂ)) (fun _ _ ↦ rfl) w i
    (by simp [i]) (by simp [w, i]) huniq
  have hconb : conb? w i.val = some [(0 + 1, ω₁ + ω₂), (2, ω₃)] :=
    conb?_eq_some (by simp [i]) (by simp [w, i])
  have hconf : conf? w i.val = some [(0, ω₁), (1 + 2, ω₂ + ω₃)] :=
    conf?_eq_some (by simp [w, i])
  rw [hconb, hconf, evalOpt_some, evalOpt_some] at hcal
  simpa [w, i, nilMould_eq_pullback] using hcal

end OverdeterminedInduction

end Mould

/-! ### 2. Remark 1: Non-injectivity of weights on prepared indices -/

section RemarkOne

/-- Explicit family for Remark 1: for `d = 2` and `λ = (i, -i)`, every prepared index
`n_m = (m, m)` (`m ≥ 1`) satisfies `IsPreparedIndex n_m` and `weight λ n_m = 0`, showing
`n ↦ ω(n)` fails to be injective on prepared indices and has infinite `0`-fiber. -/
theorem remark1_noninjective_weight :
    let lam : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    (∀ m : ℕ, 1 ≤ m →
      IsPreparedIndex ![(m : ℤ), (m : ℤ)] ∧ weight lam ![(m : ℤ), (m : ℤ)] = 0) ∧
    ¬ Set.InjOn (weight lam) {n : Fin 2 → ℤ | IsPreparedIndex n} ∧
    {n : Fin 2 → ℤ | IsPreparedIndex n ∧ weight lam n = 0}.Infinite := by
  intro lam
  have hmem : ∀ m : ℕ, 1 ≤ m →
      IsPreparedIndex ![(m : ℤ), (m : ℤ)] ∧ weight lam ![(m : ℤ), (m : ℤ)] = 0 := by
    intro m hm
    refine ⟨isPreparedIndex_iff.mpr ⟨⟨0, by simp, fun j hj ↦ ?_⟩, ?_⟩, ?_⟩
    · fin_cases j
      · exact absurd rfl hj
      · simp
    · simp [totalDeg_def]; omega
    · simp [weight_def, lam]
  have hinj : ¬ Set.InjOn (weight lam) {n : Fin 2 → ℤ | IsPreparedIndex n} := by
    intro h
    have h1 := hmem 1 (le_refl 1)
    have h2 := hmem 2 (by decide)
    have h0 := congrFun (h h1.1 h2.1 (h1.2.trans h2.2.symm)) 0
    simp at h0
  have hinf : {n : Fin 2 → ℤ | IsPreparedIndex n ∧ weight lam n = 0}.Infinite := by
    let f : ℕ → (Fin 2 → ℤ) := fun m ↦ ![((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)]
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun m ↦ hmem (m + 1) (by omega)
    intro a b hab
    have h0 : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := congrFun hab 0
    omega
  exact ⟨hmem, hinj, hinf⟩

end RemarkOne

/-! ### 3. Lemma 1 and Lemma 2: Explicit values of `Nil^•` on words of length 1 and 2 -/

namespace Mould

section LemmaOneAndTwo

/-- Non-resonant length-1 evaluation: `Nil^[n] = 0` when `ω(n) ≠ 0`. -/
theorem lemma1_nonres {α : Type*} (ω : α → ℂ) {n : α} (h : ω n ≠ 0) :
    nilMould ω [n] = 0 := by simpa [h] using nilMould_singleton ω n

/-- Resonant length-1 evaluation: `Nil^[n] = 1` when `ω(n) = 0`. -/
theorem lemma1_res {α : Type*} (ω : α → ℂ) {n : α} (h : ω n = 0) :
    nilMould ω [n] = 1 := by simpa [h] using nilMould_singleton ω n

/-- Non-resonant length-2 evaluation with all weights nonzero: `Nil^[n₁, n₂] = 0`. -/
theorem lemma2_nonres_nonzero {α : Type*} (ω : α → ℂ) {n₁ n₂ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ ≠ 0) (h₁₂ : ω n₁ + ω n₂ ≠ 0) :
    nilMould ω [n₁, n₂] = 0 := by
  have hnab := nilMould_nabla_pair ω n₁ n₂
  rw [lemma1_nonres ω h₂, lemma1_nonres ω h₁, sub_self] at hnab
  exact (mul_eq_zero.mp hnab).resolve_left h₁₂

/-- Non-resonant length-2 evaluation at weights `(0, ω)` with `ω ≠ 0`: `Nil^[n₁, n₂] = -ω⁻¹`. -/
theorem lemma2_nonres_zero_left {α : Type*} (ω : α → ℂ) {n₁ n₂ : α}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ ≠ 0) : nilMould ω [n₁, n₂] = -(ω n₂)⁻¹ := by
  have hnab := nilMould_nabla_pair ω n₁ n₂
  rw [h₁, zero_add, lemma1_nonres ω h₂, lemma1_res ω h₁, zero_sub] at hnab
  have hmul := congrArg ((ω n₂)⁻¹ * ·) hnab
  rw [← mul_assoc, inv_mul_cancel₀ h₂, one_mul] at hmul
  simpa [mul_neg, mul_one] using hmul

/-- Non-resonant length-2 evaluation at weights `(ω, 0)` with `ω ≠ 0`: `Nil^[n₁, n₂] = ω⁻¹`. -/
theorem lemma2_nonres_zero_right {α : Type*} (ω : α → ℂ) {n₁ n₂ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ = 0) : nilMould ω [n₁, n₂] = (ω n₁)⁻¹ := by
  have hnab := nilMould_nabla_pair ω n₁ n₂
  rw [h₂, add_zero, lemma1_res ω h₂, lemma1_nonres ω h₁, sub_zero] at hnab
  have hmul := congrArg ((ω n₁)⁻¹ * ·) hnab
  rwa [← mul_assoc, inv_mul_cancel₀ h₁, one_mul, mul_one] at hmul

/-- Resonant length-2 evaluation at weights `(0, 0)`: `Nil^[n₁, n₂] = 0`. -/
theorem lemma2_res_zero_zero {α : Type*} (ω : α → ℂ) {n₁ n₂ : α}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = 0) : nilMould ω [n₁, n₂] = 0 :=
  nilMould_all_zero ω (by simp) fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption

/-- Resonant length-2 evaluation at weights `(ω, -ω)` with `ω ≠ 0`: `Nil^[n₁, n₂] = -ω⁻¹`. -/
theorem lemma2_res_opp {α : Type*} (ω : α → ℂ) {n₁ n₂ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ = -ω n₁) : nilMould ω [n₁, n₂] = -(ω n₁)⁻¹ := by
  rw [nilMould_eq_pullback, List.map_cons, List.map_cons, List.map_nil, h₂]
  have hcal := nilMould_cal1_weight (ω n₁) (-ω n₁) []
  rw [add_neg_cancel, lemma1_res id rfl, lemma1_nonres id (neg_ne_zero.mpr h₁)] at hcal
  have heq : ω n₁ * nilMould id [ω n₁, -ω n₁] = -1 := eq_neg_of_add_eq_zero_left hcal
  have hmul := congrArg ((ω n₁)⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ h₁, one_mul] at hmul
  simpa using hmul

end LemmaOneAndTwo

/-! ### 4. Lemma 3: Explicit values of `Nil^•` on words of length 3 (with repairs) -/

section LemmaThree

private lemma nilMould_eq_of_nabla_triple {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α}
    (hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0) :
    nilMould ω [n₁, n₂, n₃] =
      (ω n₁ + ω n₂ + ω n₃)⁻¹ * (nilMould ω [n₂, n₃] - nilMould ω [n₁, n₂]) := by
  have hmul := congrArg ((ω n₁ + ω n₂ + ω n₃)⁻¹ * ·) (nilMould_nabla_triple ω n₁ n₂ n₃)
  rwa [← mul_assoc, inv_mul_cancel₀ hsum, one_mul] at hmul

/-- Strengthened non-resonant length-3 vanishing: `Nil^[n₁, n₂, n₃] = 0` when all three letters
are nonzero and `ω₁ + ω₂ ≠ 0`, `ω₂ + ω₃ ≠ 0`, `ω₁ + ω₂ + ω₃ ≠ 0` (`ω₁ + ω₃ ≠ 0` is unused). -/
theorem lemma3_nonres_all_nonzero {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ ≠ 0) (h₃ : ω n₃ ≠ 0)
    (h₁₂ : ω n₁ + ω n₂ ≠ 0) (h₂₃ : ω n₂ + ω n₃ ≠ 0) (hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 0 := by
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_nonzero ω h₂ h₃ h₂₃, lemma2_nonres_nonzero ω h₁ h₂ h₁₂, sub_self, mul_zero]

/-- Non-resonant length-3 evaluation (first generic case with all pairwise sums nonzero). -/
theorem lemma3_nonres_row1 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ ≠ 0) (h₃ : ω n₃ ≠ 0)
    (h₁₂ : ω n₁ + ω n₂ ≠ 0) (h₂₃ : ω n₂ + ω n₃ ≠ 0)
    (hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 0 :=
  lemma3_nonres_all_nonzero ω h₁ h₂ h₃ h₁₂ h₂₃ hsum

/-- Non-resonant length-3 evaluation at `(w, w', -w')` with `w, w', w + w' ≠ 0`. -/
theorem lemma3_nonres_row2 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = w') (h₃ : ω n₃ = -w')
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hww' : w + w' ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w⁻¹ * w'⁻¹) := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simp [h₁, h₂, h₃, hw]
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_res_opp ω (h₂ ▸ hw') (h₃.trans (congrArg Neg.neg h₂.symm)),
    lemma2_nonres_nonzero ω (h₁ ▸ hw) (h₂ ▸ hw') (by simpa [h₁, h₂] using hww')]
  simp [h₁, h₂, h₃, sub_zero, mul_neg]

/-- Degenerate subcase of `(w, w', -w')` at `w = -w'`: `(-w', w', -w')` with `w' ≠ 0`. -/
theorem lemma3_nonres_row2_neg {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w' : ℂ}
    (h₁ : ω n₁ = -w') (h₂ : ω n₂ = w') (h₃ : ω n₃ = -w') (hw' : w' ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 2 * (w' ^ 2)⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simp [h₁, h₂, h₃, hw']
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_res_opp ω (h₂ ▸ hw') (h₃.trans (congrArg Neg.neg h₂.symm)),
    lemma2_res_opp ω (by simp [h₁, hw']) (by simp [h₁, h₂])]
  simp only [h₁, h₂, h₃, inv_neg, sub_neg_eq_add]
  field_simp [hw']; ring

/-- Repaired non-resonant length-3 evaluation at `(w', w, -w')` with `w ≠ w'`. -/
theorem lemma3_nonres_row3 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = w') (h₂ : ω n₂ = w) (h₃ : ω n₃ = -w')
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hww' : w + w' ≠ 0) (hne : w ≠ w') :
    nilMould ω [n₁, n₂, n₃] = 0 := by
  refine lemma3_nonres_all_nonzero ω (h₁ ▸ hw') (h₂ ▸ hw) (by simp [h₃, hw']) ?_ ?_ ?_
  · simpa [h₁, h₂, add_comm] using hww'
  · simpa [h₂, h₃, sub_eq_add_neg] using sub_ne_zero.mpr hne
  · simp [h₁, h₂, h₃, hw]

/-- Degenerate subcase `(w, w, -w)` with `w ≠ 0`, yielding `-(w ^ 2)⁻¹` rather than `0`. -/
theorem lemma3_nonres_row3_eq {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = w) (h₃ : ω n₃ = -w) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w ^ 2)⁻¹ := by
  have h2w : w + w ≠ 0 := fun h ↦
    hw ((mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * w = 0)).resolve_left (by norm_num))
  rw [lemma3_nonres_row2 ω h₁ h₂ h₃ hw hw h2w]
  field_simp [hw]

/-- Repaired non-resonant length-3 evaluation at `(w, -w, w')` with `w ≠ w'`. -/
theorem lemma3_nonres_row4 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = -w) (h₃ : ω n₃ = w')
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hne : w ≠ w') :
    nilMould ω [n₁, n₂, n₃] = w⁻¹ * w'⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simp [h₁, h₂, h₃, hw']
  have h23 : ω n₂ + ω n₃ ≠ 0 := by
    simpa [h₂, h₃, sub_eq_add_neg, neg_add_eq_sub] using sub_ne_zero.mpr hne.symm
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_nonzero ω (by simp [h₂, hw]) (h₃ ▸ hw') h23,
    lemma2_res_opp ω (h₁ ▸ hw) (by simp [h₁, h₂])]
  simp [h₁, h₂, h₃, mul_comm]

/-- Degenerate subcase `(w, -w, w)` with `w ≠ 0`, yielding `2 * (w ^ 2)⁻¹` rather than `w⁻²`. -/
theorem lemma3_nonres_row4_eq {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = -w) (h₃ : ω n₃ = w) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 2 * (w ^ 2)⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simp [h₁, h₂, h₃, hw]
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_res_opp ω (by simp [h₂, hw]) (by simp [h₂, h₃]),
    lemma2_res_opp ω (h₁ ▸ hw) (by simp [h₁, h₂])]
  simp only [h₁, h₂, h₃, add_neg_cancel, zero_add, inv_neg, sub_neg_eq_add]
  field_simp [hw]; ring

/-- Non-resonant length-3 evaluation at `(0, w, w')` with `w, w', w + w' ≠ 0`. -/
theorem lemma3_nonres_row5 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = w) (h₃ : ω n₃ = w')
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hww' : w + w' ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = w⁻¹ * (w + w')⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hww'
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_nonzero ω (h₂ ▸ hw) (h₃ ▸ hw') (by simpa [h₂, h₃] using hww'),
    lemma2_nonres_zero_left ω h₁ (h₂ ▸ hw)]
  simp [h₁, h₂, h₃, mul_comm]

/-- Non-resonant length-3 evaluation at `(w, 0, w')` with `w, w', w + w' ≠ 0`. -/
theorem lemma3_nonres_row6 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = 0) (h₃ : ω n₃ = w')
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hww' : w + w' ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w⁻¹ * w'⁻¹) := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hww'
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_zero_left ω h₂ (h₃ ▸ hw'), lemma2_nonres_zero_right ω (h₁ ▸ hw) h₂,
    h₁, h₂, h₃, add_zero]
  field_simp [hw, hw', hww']; ring

/-- Non-resonant length-3 evaluation at `(w, w', 0)` with `w, w', w + w' ≠ 0`. -/
theorem lemma3_nonres_row7 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w w' : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = w') (h₃ : ω n₃ = 0)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hww' : w + w' ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = w'⁻¹ * (w + w')⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hww'
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_zero_right ω (h₂ ▸ hw') h₃,
    lemma2_nonres_nonzero ω (h₁ ▸ hw) (h₂ ▸ hw') (by simpa [h₁, h₂] using hww')]
  simp [h₁, h₂, h₃, mul_comm]

/-- Repaired non-resonant length-3 evaluation at `(w, 0, 0)` with `w ≠ 0`: `-(w ^ 2)⁻¹`. -/
theorem lemma3_nonres_row8 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = 0) (h₃ : ω n₃ = 0) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w ^ 2)⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hw
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_res_zero_zero ω h₂ h₃, lemma2_nonres_zero_right ω (h₁ ▸ hw) h₂,
    h₁, h₂, h₃, add_zero, add_zero, zero_sub]
  field_simp [hw]

/-- Non-resonant length-3 evaluation at `(0, w, 0)` with `w ≠ 0`: `2 * (w ^ 2)⁻¹`. -/
theorem lemma3_nonres_row9 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = w) (h₃ : ω n₃ = 0) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 2 * (w ^ 2)⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hw
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_zero_right ω (h₂ ▸ hw) h₃, lemma2_nonres_zero_left ω h₁ (h₂ ▸ hw),
    h₁, h₂, h₃, zero_add, add_zero, sub_neg_eq_add]
  field_simp [hw]; ring

/-- Non-resonant length-3 evaluation at `(0, 0, w)` with `w ≠ 0`: `-(w ^ 2)⁻¹`. -/
theorem lemma3_nonres_row10 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = 0) (h₃ : ω n₃ = w) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w ^ 2)⁻¹ := by
  have hsum : ω n₁ + ω n₂ + ω n₃ ≠ 0 := by simpa [h₁, h₂, h₃] using hw
  rw [nilMould_eq_of_nabla_triple ω hsum,
    lemma2_nonres_zero_left ω h₂ (h₃ ▸ hw), lemma2_res_zero_zero ω h₁ h₂,
    h₁, h₂, h₃, zero_add, zero_add, sub_zero]
  field_simp [hw]

/-- Resonant length-3 evaluation at `(0, 0, 0)`: `0`. -/
theorem lemma3_res_row1 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = 0) (h₃ : ω n₃ = 0) : nilMould ω [n₁, n₂, n₃] = 0 :=
  nilMould_all_zero ω (by simp) fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

/-- Resonant length-3 evaluation at `(0, w, -w)` with `w ≠ 0`: `-(w ^ 2)⁻¹`. -/
theorem lemma3_res_row2 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = 0) (h₂ : ω n₂ = w) (h₃ : ω n₃ = -w) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w ^ 2)⁻¹ := by
  rw [nilMould_eq_pullback, List.map_cons, List.map_cons, List.map_cons, List.map_nil, h₁, h₂, h₃]
  have hcal := nilMould_cali_weight 0 w (-w)
  have h2a : nilMould (id : ℂ → ℂ) [w, -w] = -w⁻¹ := lemma2_res_opp id hw rfl
  have h2b : nilMould (id : ℂ → ℂ) [0, 0] = 0 := lemma2_res_zero_zero id rfl rfl
  rw [zero_add, add_neg_cancel, h2a, h2b] at hcal
  have heq : w * nilMould id [0, w, -w] = -w⁻¹ := by linear_combination hcal
  have hmul := congrArg (w⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul] at hmul
  rw [hmul]; field_simp [hw]

/-- Resonant length-3 evaluation at `(w, 0, -w)` with `w ≠ 0`: `2 * (w ^ 2)⁻¹`. -/
theorem lemma3_res_row3 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = 0) (h₃ : ω n₃ = -w) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = 2 * (w ^ 2)⁻¹ := by
  rw [nilMould_eq_pullback, List.map_cons, List.map_cons, List.map_cons, List.map_nil, h₁, h₂, h₃]
  have hcal := nilMould_cal1_weight w 0 [-w]
  have h2a : nilMould (id : ℂ → ℂ) [w, -w] = -w⁻¹ := lemma2_res_opp id hw rfl
  have h2b : nilMould (id : ℂ → ℂ) [0, -w] = w⁻¹ := by
    simpa [inv_neg, neg_neg] using lemma2_nonres_zero_left (id : ℂ → ℂ) rfl (neg_ne_zero.mpr hw)
  rw [add_zero, h2a, h2b] at hcal
  have heq : w * nilMould id [w, 0, -w] = 2 * w⁻¹ := by linear_combination hcal
  have hmul := congrArg (w⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul] at hmul
  rw [hmul]; field_simp [hw]

/-- Resonant length-3 evaluation at `(w, -w, 0)` with `w ≠ 0`: `-(w ^ 2)⁻¹`. -/
theorem lemma3_res_row4 {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α} {w : ℂ}
    (h₁ : ω n₁ = w) (h₂ : ω n₂ = -w) (h₃ : ω n₃ = 0) (hw : w ≠ 0) :
    nilMould ω [n₁, n₂, n₃] = -(w ^ 2)⁻¹ := by
  rw [nilMould_eq_pullback, List.map_cons, List.map_cons, List.map_cons, List.map_nil, h₁, h₂, h₃]
  have hcal := nilMould_cal1_weight w (-w) [0]
  have h2a : nilMould (id : ℂ → ℂ) [0, 0] = 0 := lemma2_res_zero_zero id rfl rfl
  have h2b : nilMould (id : ℂ → ℂ) [-w, 0] = -w⁻¹ := by
    simpa [inv_neg] using lemma2_nonres_zero_right (id : ℂ → ℂ) (neg_ne_zero.mpr hw) rfl
  rw [add_neg_cancel, h2a, h2b] at hcal
  have heq : w * nilMould id [w, -w, 0] = -w⁻¹ := by linear_combination hcal
  have hmul := congrArg (w⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul] at hmul
  rw [hmul]; field_simp [hw]

/-- Resonant length-3 evaluation when all letters are nonzero (`ω₁, ω₂, ω₃ ≠ 0`,
`ω₁ + ω₂ + ω₃ = 0`): `Nil^[n₁, n₂, n₃] = -(ω₁⁻¹ * ω₃⁻¹)`. -/
theorem lemma3_res_all_nonzero {α : Type*} (ω : α → ℂ) {n₁ n₂ n₃ : α}
    (h₁ : ω n₁ ≠ 0) (h₂ : ω n₂ ≠ 0) (h₃ : ω n₃ ≠ 0) (hsum : ω n₁ + ω n₂ + ω n₃ = 0) :
    nilMould ω [n₁, n₂, n₃] = -((ω n₁)⁻¹ * (ω n₃)⁻¹) := by
  rw [nilMould_eq_pullback, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  have h12 : ω n₁ + ω n₂ = -ω n₃ := eq_neg_of_add_eq_zero_left hsum
  have h23 : ω n₂ + ω n₃ ≠ 0 := fun h ↦ h₁ (by linear_combination hsum - h)
  have hcal := nilMould_cal1_weight (ω n₁) (ω n₂) [ω n₃]
  have h2a : nilMould (id : ℂ → ℂ) [-ω n₃, ω n₃] = (ω n₃)⁻¹ := by
    simpa [inv_neg, neg_neg] using
      lemma2_res_opp (id : ℂ → ℂ) (neg_ne_zero.mpr h₃) (neg_neg (ω n₃)).symm
  have h2b : nilMould (id : ℂ → ℂ) [ω n₂, ω n₃] = 0 := lemma2_nonres_nonzero id h₂ h₃ h23
  rw [h12, h2a, h2b] at hcal
  have heq : ω n₁ * nilMould id [ω n₁, ω n₂, ω n₃] = -(ω n₃)⁻¹ := by linear_combination hcal
  have hmul := congrArg ((ω n₁)⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ h₁, one_mul] at hmul
  rw [hmul]; ring

end LemmaThree

/-! ### 5. Explicit counterexamples to the three Table 1 errata -/

section ErrataCounterexamples

/-- Counterexample falsifying the un-repaired `(w', w, -w') ↦ 0` claim without `w ≠ w'`:
at `w = w' = 1`, `Nil^[1, 1, -1] = -1 ≠ 0`. -/
theorem counterexample_lemma3_row3 :
    nilMould id [(1 : ℂ), 1, -1] = -1 ∧ nilMould id [(1 : ℂ), 1, -1] ≠ 0 := by
  have h := lemma3_nonres_row3_eq (id : ℂ → ℂ) rfl rfl rfl (one_ne_zero : (1 : ℂ) ≠ 0)
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- Counterexample falsifying the un-repaired `(w, -w, w') ↦ w⁻¹ * w'⁻¹` claim without `w ≠ w'`:
at `w = w' = 1`, `Nil^[1, -1, 1] = 2 ≠ 1⁻¹ * 1⁻¹`. -/
theorem counterexample_lemma3_row4 :
    nilMould id [(1 : ℂ), -1, 1] = 2 ∧
      nilMould id [(1 : ℂ), -1, 1] ≠ (1 : ℂ)⁻¹ * (1 : ℂ)⁻¹ := by
  have h := lemma3_nonres_row4_eq (id : ℂ → ℂ) rfl rfl rfl (one_ne_zero : (1 : ℂ) ≠ 0)
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- Counterexample falsifying the `+w⁻²` sign at `(w, 0, 0)`: at `w = 1`,
`Nil^[1, 0, 0] = -1 ≠ (1 ^ 2)⁻¹`. -/
theorem counterexample_lemma3_row8 :
    nilMould id [(1 : ℂ), 0, 0] = -1 ∧ nilMould id [(1 : ℂ), 0, 0] ≠ ((1 : ℂ) ^ 2)⁻¹ := by
  have h := lemma3_nonres_row8 (id : ℂ → ℂ) rfl rfl rfl (one_ne_zero : (1 : ℂ) ≠ 0)
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- Prepared vector field realization of all three counterexamples using `d = 2`,
`λ = (1, -1)`, and genuine prepared indices `a = (2, 1)`, `b = (1, 2)`, `z = (1, 1)`. -/
theorem exists_prepared_counterexample_lemma3_errata :
    ∃ (lam : Fin 2 → ℂ) (a b z : Fin 2 → ℤ),
      IsPreparedIndex a ∧ IsPreparedIndex b ∧ IsPreparedIndex z ∧
      weight lam a = 1 ∧ weight lam b = -1 ∧ weight lam z = 0 ∧
      nilMould (weight lam) [a, a, b] = -1 ∧
      nilMould (weight lam) [a, b, a] = 2 ∧
      nilMould (weight lam) [a, z, z] = -1 := by
  have hprep : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 1 ≤ x + y → IsPreparedIndex ![x, y] :=
    fun x y hx hy hxy ↦ isPreparedIndex_iff.mpr
      ⟨⟨0, by simp; omega, fun j hj ↦ by fin_cases j <;> simp_all⟩, by simp [totalDeg_def]; omega⟩
  refine ⟨![1, -1], ![2, 1], ![1, 2], ![1, 1], hprep 2 1 (by decide) (by decide) (by decide),
    hprep 1 2 (by decide) (by decide) (by decide), hprep 1 1 (by decide) (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [weight_def]; norm_num
  · simp [weight_def]; norm_num
  · simp [weight_def]
  · rw [nilMould_eq_pullback]; simp [weight_def]; norm_num [counterexample_lemma3_row3.1]
  · rw [nilMould_eq_pullback]; simp [weight_def]; norm_num [counterexample_lemma3_row4.1]
  · rw [nilMould_eq_pullback]; simp [weight_def]; norm_num [counterexample_lemma3_row8.1]

end ErrataCounterexamples

end Mould

end Papers.arxiv_2601_05382
