module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.Defs

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 (Part 1): Jump Functions and the Jump-Gap Lemma

This module formalizes Definition 1 (`\label{def:jump-function}`, `main.tex:552-584`), the
monotonicity remark (`main.tex:591-599`), Claims `\label{cl:lower-bound}` and
`\label{cl:upper-bound}` (`main.tex:729-771`), and Lemma `\label{lem:jump-gap}`
(`main.tex:645-656`) from Section 3.1 of Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`).

## Main definitions and results

- `segStart`, `segEnd`, `jumpMap`, `jumpDepth`: Definition 1.
- `lt_jumpMap`, `jumpMap_mono_time`, `jumpMap_mono_idx`, `jumpDepth_anti`: monotonicity of jump
  maps and anti-monotonicity of jump depth (`main.tex:591-599`).
- `claim_upper_bound`, `claim_lower_bound_of_gt`, `claim_lower_bound_of_eq`, `lemma_jump_gap`:
  Claims 8–9 and Lemma 7, proved with the non-absorption condition
  $g_j^{s-1}(\ell) < k$.
- `not_lemma_jump_gap_at_cap`, `not_claim_lower_bound_literal`: concrete finite counterexamples
  showing that the boundary non-absorption condition in Lemma 7 and the $+1$ shift in the exact-hit
  case $g_j^{t+1}(0) = \ell$ of Claim 8 cannot be omitted.
-/

public section

namespace Papers.arxiv_2602_19649

section JumpFunction

variable {α : Type*} [DecidableEq α]

/-- Left inclusive index $i_\ell + 1$ of the segment after the $\ell$-th substitution position,
with convention $i_0 + 1 = 0$ (`i_0 = -1`, `main.tex:555`). -/
@[expose] def segStart (edits : List ℕ) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => edits[ℓ]?.getD 0 + 1

/-- Exclusive right endpoint $i_{\ell'}$ corresponding to inclusive $i_{\ell'} - 1$ for
$1 \le \ell' \le k$ (`main.tex:569-571`). -/
@[expose] def segEnd (edits : List ℕ) (ℓ' : ℕ) : ℕ :=
  edits[ℓ' - 1]?.getD 0

/-- Jump-map $g_t : \mathbb{N} \to \mathbb{N}$ on $\{0, \dots, k\}$ (`\label{def:jump-function}`,
`main.tex:559-575`), extended by $g_t(\ell) = k$ for $\ell \ge k$. -/
@[expose] def jumpMap (w w' : List α) (edits : List ℕ) (t ℓ : ℕ) : ℕ :=
  if edits.length ≤ ℓ then
    edits.length
  else if subword w (segStart edits ℓ) (segEnd edits (ℓ + 1)) <:+: w'.take t then
    Nat.findGreatest
      (fun ℓ' ↦ ℓ < ℓ' ∧ subword w (segStart edits ℓ) (segEnd edits ℓ') <:+: w'.take t)
      edits.length
  else
    ℓ + 1

/-- Base case `segStart edits 0 = 0`. -/
@[simp] theorem segStart_zero (edits : List ℕ) : segStart edits 0 = 0 := rfl

theorem segStart_eq_getElem {edits : List ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hle : ℓ ≤ edits.length) :
    segStart edits ℓ = edits[ℓ - 1]'(by omega) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm : m < edits.length := by omega
  simp [segStart, List.getElem?_eq_getElem hm]

theorem segEnd_eq_getElem {edits : List ℕ} {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ') (hle : ℓ' ≤ edits.length) :
    segEnd edits ℓ' = edits[ℓ' - 1]'(by omega) := by
  have hm : ℓ' - 1 < edits.length := by omega
  simp [segEnd, List.getElem?_eq_getElem hm]

theorem segStart_mono {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ edits.length) :
    segStart edits ℓ₁ ≤ segStart edits ℓ₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos ℓ₁ with rfl | hpos
    · exact Nat.zero_le _
    · rw [segStart_eq_getElem hpos (by omega), segStart_eq_getElem (by omega) h2]
      have hlt_idx : ℓ₁ - 1 < ℓ₂ - 1 := by omega
      have hget := List.pairwise_iff_getElem.mp hsorted (ℓ₁ - 1) (ℓ₂ - 1)
        (by omega) (by omega) hlt_idx
      omega

theorem segEnd_strictMono {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ edits.length) :
    segEnd edits ℓ₁ < segEnd edits ℓ₂ := by
  rw [segEnd_eq_getElem h1 (by omega), segEnd_eq_getElem (by omega) h2]
  exact List.pairwise_iff_getElem.mp hsorted (ℓ₁ - 1) (ℓ₂ - 1) (by omega) (by omega) (by omega)

theorem segStart_lt_segEnd_add_two {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {ℓ : ℕ} (hℓ : ℓ + 1 < edits.length) :
    segStart edits ℓ < segEnd edits (ℓ + 2) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · rw [segStart, segEnd_eq_getElem (by omega) (by omega)]
    have h01 : edits[0]'(by omega) < edits[1]'hℓ :=
      List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) hℓ (by omega)
    have heq : edits[0 + 2 - 1]'(by omega) = edits[1]'hℓ := rfl
    rw [heq]
    omega
  · rw [segStart_eq_getElem hpos (by omega), segEnd_eq_getElem (by omega) (by omega)]
    have h1 : edits[ℓ - 1]'(by omega) < edits[ℓ]'(by omega) :=
      List.pairwise_iff_getElem.mp hsorted (ℓ - 1) ℓ (by omega) (by omega) (by omega)
    have h2 : edits[ℓ]'(by omega) < edits[ℓ + 1]'hℓ :=
      List.pairwise_iff_getElem.mp hsorted ℓ (ℓ + 1) (by omega) hℓ (by omega)
    have heq : edits[ℓ + 2 - 1]'(by omega) = edits[ℓ + 1]'hℓ := by congr 1
    rw [heq]
    omega

/-- Remark (i) (`main.tex:594`): for all $0 \le \ell < k$, $g_t(\ell) > \ell$. -/
theorem lt_jumpMap (w w' : List α) (edits : List ℕ) (t : ℕ) {ℓ : ℕ} (hℓ : ℓ < edits.length) :
    ℓ < jumpMap w w' edits t ℓ := by
  have hnot : ¬ (edits.length ≤ ℓ) := not_le.mpr hℓ
  simp only [jumpMap, hnot, ↓reduceIte]
  split_ifs with hmatch
  · have hle : ℓ + 1 ≤ Nat.findGreatest
        (fun ℓ' ↦ ℓ < ℓ' ∧ subword w (segStart edits ℓ) (segEnd edits ℓ') <:+: w'.take t)
        edits.length :=
      Nat.le_findGreatest (P := fun ℓ' ↦
        ℓ < ℓ' ∧ subword w (segStart edits ℓ) (segEnd edits ℓ') <:+: w'.take t)
        (by omega) ⟨by omega, hmatch⟩
    omega
  · omega

/-- `jumpMap` never exceeds `edits.length`. -/
theorem jumpMap_le_length (w w' : List α) (edits : List ℕ) (t : ℕ) {ℓ : ℕ}
    (_hℓ : ℓ ≤ edits.length) :
    jumpMap w w' edits t ℓ ≤ edits.length := by
  unfold jumpMap
  split_ifs with hge hmatch
  · exact le_rfl
  · exact Nat.findGreatest_le _
  · omega

@[simp] theorem jumpMap_of_length_le (w w' : List α) (edits : List ℕ) (t : ℕ) {ℓ : ℕ}
    (hℓ : edits.length ≤ ℓ) :
    jumpMap w w' edits t ℓ = edits.length := by
  simp [jumpMap, hℓ]

theorem le_jumpMap (w w' : List α) (edits : List ℕ) (t ℓ : ℕ) :
    min edits.length (ℓ + 1) ≤ jumpMap w w' edits t ℓ := by
  by_cases hℓ : ℓ < edits.length
  · have := lt_jumpMap w w' edits t hℓ
    omega
  · rw [jumpMap_of_length_le w w' edits t (by omega)]
    omega

/-- If `jumpMap w w' edits t ℓ > ℓ + 1` (with `ℓ < edits.length`), then the corresponding subword
from `segStart edits ℓ` to `segEnd edits (jumpMap ...)` occurs in `w'.take t`. -/
theorem subword_jumpMap_isInfix {w w' : List α} {edits : List ℕ} {t ℓ : ℕ}
    (hℓ : ℓ < edits.length) (hgt : ℓ + 1 < jumpMap w w' edits t ℓ) :
    subword w (segStart edits ℓ) (segEnd edits (jumpMap w w' edits t ℓ)) <:+: w'.take t := by
  have hnot : ¬ (edits.length ≤ ℓ) := not_le.mpr hℓ
  unfold jumpMap at hgt ⊢
  simp only [hnot, ↓reduceIte] at hgt ⊢
  split_ifs at hgt ⊢ with hmatch
  · have hspec := Nat.findGreatest_spec
      (P := fun ℓ' ↦ ℓ < ℓ' ∧ subword w (segStart edits ℓ) (segEnd edits ℓ') <:+: w'.take t)
      (show ℓ + 1 ≤ edits.length by omega) ⟨by omega, hmatch⟩
    exact hspec.2
  · omega

/-- Lower-bounding `jumpMap w w' edits t ℓ` whenever a valid target `ℓ'` matches in `w'.take t`. -/
theorem le_jumpMap_of_isInfix {w w' : List α} {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {t ℓ ℓ' : ℕ} (hlt : ℓ < ℓ') (hle : ℓ' ≤ edits.length)
    (hinf : subword w (segStart edits ℓ) (segEnd edits ℓ') <:+: w'.take t) :
    ℓ' ≤ jumpMap w w' edits t ℓ := by
  have hℓ : ℓ < edits.length := lt_of_lt_of_le hlt hle
  have hnot : ¬ (edits.length ≤ ℓ) := not_le.mpr hℓ
  have hfirst : subword w (segStart edits ℓ) (segEnd edits (ℓ + 1)) <:+: w'.take t := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
    · exact hinf
    · have hmono := segEnd_strictMono hsorted (by omega) hgt hle
      exact (subword_isInfix_subword le_rfl hmono.le).trans hinf
  simp only [jumpMap, hnot, hfirst, ↓reduceIte]
  exact Nat.le_findGreatest
    (P := fun m ↦ ℓ < m ∧ subword w (segStart edits ℓ) (segEnd edits m) <:+: w'.take t)
    hle ⟨hlt, hinf⟩

/-- Remark (ii) (`main.tex:595`): for $t \le t'$, $g_t(\ell) \le g_{t'}(\ell)$. -/
theorem jumpMap_mono_time (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {t t' : ℕ} (htt' : t ≤ t') (ℓ : ℕ) :
    jumpMap w w' edits t ℓ ≤ jumpMap w w' edits t' ℓ := by
  by_cases hℓ : edits.length ≤ ℓ
  · simp [hℓ]
  · push Not at hℓ
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (lt_jumpMap w w' edits t hℓ)) with heq | hgt
    · rw [← heq]
      exact Nat.succ_le_of_lt (lt_jumpMap w w' edits t' hℓ)
    · have hinf := subword_jumpMap_isInfix hℓ hgt
      have hpre : w'.take t <+: w'.take t' := List.take_prefix_take_left htt'
      exact le_jumpMap_of_isInfix hsorted (lt_jumpMap w w' edits t hℓ)
        (jumpMap_le_length w w' edits t hℓ.le) (hinf.trans hpre.isInfix)

/-- Remark (iii) (`main.tex:596`): for $\ell \le \ell'$, $g_t(\ell) \le g_t(\ell')$. -/
theorem jumpMap_mono_idx (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    (t : ℕ) {ℓ ℓ' : ℕ} (hℓℓ' : ℓ ≤ ℓ') :
    jumpMap w w' edits t ℓ ≤ jumpMap w w' edits t ℓ' := by
  by_cases hge' : edits.length ≤ ℓ'
  · rw [jumpMap_of_length_le w w' edits t hge']
    by_cases hge : edits.length ≤ ℓ
    · simp [hge]
    · exact jumpMap_le_length w w' edits t (by omega)
  · push Not at hge'
    have hge : ℓ < edits.length := lt_of_le_of_lt hℓℓ' hge'
    rcases eq_or_lt_of_le hℓℓ' with rfl | _hstrict
    · exact le_rfl
    · rcases le_or_gt (jumpMap w w' edits t ℓ) (ℓ' + 1) with hsmall | hlarge
      · exact hsmall.trans (Nat.succ_le_of_lt (lt_jumpMap w w' edits t hge'))
      · have hgt : ℓ + 1 < jumpMap w w' edits t ℓ := by omega
        have hinf := subword_jumpMap_isInfix hge hgt
        have hstart : segStart edits ℓ ≤ segStart edits ℓ' :=
          segStart_mono hsorted hℓℓ' hge'.le
        have hsub : subword w (segStart edits ℓ') (segEnd edits (jumpMap w w' edits t ℓ)) <:+:
            w'.take t :=
          (subword_isInfix_subword hstart le_rfl).trans hinf
        exact le_jumpMap_of_isInfix hsorted (by omega)
          (jumpMap_le_length w w' edits t hge.le) hsub

theorem iterate_jumpMap_mono_idx (w w' : List α) {edits : List ℕ}
    (hsorted : edits.Pairwise (· < ·)) (t u : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (jumpMap w w' edits t)^[u] a ≤ (jumpMap w w' edits t)^[u] b := by
  induction u generalizing a b with
  | zero => exact hab
  | succ u ih =>
    simp only [Function.iterate_succ_apply']
    exact jumpMap_mono_idx w w' hsorted t (ih hab)

theorem iterate_jumpMap_mono_time (w w' : List α) {edits : List ℕ}
    (hsorted : edits.Pairwise (· < ·)) {t t' : ℕ} (htt' : t ≤ t') (u a : ℕ) :
    (jumpMap w w' edits t)^[u] a ≤ (jumpMap w w' edits t')^[u] a := by
  induction u generalizing a with
  | zero => exact le_rfl
  | succ u ih =>
    simp only [Function.iterate_succ_apply']
    exact (jumpMap_mono_time w w' hsorted htt' _).trans
      (jumpMap_mono_idx w w' hsorted t' (ih a))

theorem min_le_iterate_jumpMap (w w' : List α) (edits : List ℕ) (t u a : ℕ) :
    min edits.length (a + u) ≤ (jumpMap w w' edits t)^[u] a := by
  induction u generalizing a with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply]
    have h1 := le_jumpMap w w' edits t a
    by_cases ha : a < edits.length
    · have hlt := lt_jumpMap w w' edits t ha
      have h2 := ih (jumpMap w w' edits t a)
      omega
    · rw [jumpMap_of_length_le w w' edits t (by omega)]
      have h2 := ih edits.length
      omega

theorem iterate_jumpMap_le_length (w w' : List α) (edits : List ℕ) (t u : ℕ) {a : ℕ}
    (ha : a ≤ edits.length) :
    (jumpMap w w' edits t)^[u] a ≤ edits.length := by
  induction u generalizing a with
  | zero => exact ha
  | succ u ih =>
    rw [Function.iterate_succ_apply]
    exact ih (jumpMap_le_length w w' edits t ha)

theorem exists_iterate_jumpMap_ge_length (w w' : List α) (edits : List ℕ) (t : ℕ) :
    ∃ s, edits.length ≤ (jumpMap w w' edits t)^[s] 0 := by
  refine ⟨edits.length, ?_⟩
  have := min_le_iterate_jumpMap w w' edits t edits.length 0
  omega

/-- Jump-depth $\|g_t\| = \min \{s : g_t^{(s)}(0) \ge k\}$ (`\label{def:jump-function}`,
`main.tex:579-583`). -/
@[expose] def jumpDepth (w w' : List α) (edits : List ℕ) (t : ℕ) : ℕ :=
  Nat.find (exists_iterate_jumpMap_ge_length w w' edits t)

theorem iterate_jumpDepth_ge (w w' : List α) (edits : List ℕ) (t : ℕ) :
    edits.length ≤ (jumpMap w w' edits t)^[jumpDepth w w' edits t] 0 :=
  Nat.find_spec (exists_iterate_jumpMap_ge_length w w' edits t)

theorem jumpDepth_le_iff (w w' : List α) (edits : List ℕ) (t s : ℕ) :
    jumpDepth w w' edits t ≤ s ↔ edits.length ≤ (jumpMap w w' edits t)^[s] 0 := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := iterate_jumpDepth_ge w w' edits t
    have hle := iterate_jumpMap_le_length w w' edits t (jumpDepth w w' edits t) (Nat.zero_le _)
    have heq : (jumpMap w w' edits t)^[jumpDepth w w' edits t] 0 = edits.length := by omega
    rw [Nat.add_comm, Function.iterate_add_apply, heq]
    have hfix : ∀ m, (jumpMap w w' edits t)^[m] edits.length = edits.length := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [Function.iterate_succ_apply', ih]
    rw [hfix]
  · exact Nat.find_min' (exists_iterate_jumpMap_ge_length w w' edits t)

theorem lt_jumpDepth_iff (w w' : List α) (edits : List ℕ) (t s : ℕ) :
    s < jumpDepth w w' edits t ↔ (jumpMap w w' edits t)^[s] 0 < edits.length := by
  rw [← not_le, jumpDepth_le_iff, not_le]

/-- Remark (iv) (`main.tex:597`): for $t \le t'$, $\|g_{t'}\| \le \|g_t\|$. -/
theorem jumpDepth_anti (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {t t' : ℕ} (htt' : t ≤ t') :
    jumpDepth w w' edits t' ≤ jumpDepth w w' edits t := by
  rw [jumpDepth_le_iff]
  exact (iterate_jumpDepth_ge w w' edits t).trans
    (iterate_jumpMap_mono_time w w' hsorted htt' _ 0)

/-- At $t = 0$, $g_0(\ell) = \ell + 1$ for all $0 \le \ell < k$ (`main.tex:637`). -/
theorem jumpMap_zero (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    (hbound : ∀ p ∈ edits, p < w.length) {ℓ : ℕ} (hℓ : ℓ < edits.length) :
    jumpMap w w' edits 0 ℓ = ℓ + 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hinf := subword_jumpMap_isInfix hℓ hgt
    simp only [List.take_zero, List.infix_nil] at hinf
    have h2le : ℓ + 2 ≤ jumpMap w w' edits 0 ℓ := by omega
    have hjle := jumpMap_le_length w w' edits 0 hℓ.le
    have hlt_seg : segStart edits ℓ < segEnd edits (ℓ + 2) :=
      segStart_lt_segEnd_add_two hsorted (by omega)
    have hseg_le : segEnd edits (ℓ + 2) ≤ segEnd edits (jumpMap w w' edits 0 ℓ) := by
      rcases eq_or_lt_of_le h2le with heq | hstrict
      · rw [heq]
      · exact (segEnd_strictMono hsorted (by omega) hstrict hjle).le
    have hend_lt : segEnd edits (jumpMap w w' edits 0 ℓ) ≤ w.length := by
      rw [segEnd_eq_getElem (by omega) hjle]
      exact (hbound _ (List.getElem_mem (by omega))).le
    have hlen := congrArg List.length hinf
    rw [length_subword hend_lt] at hlen
    simp only [List.length_nil] at hlen
    omega
  · exact Nat.succ_le_of_lt (lt_jumpMap w w' edits 0 hℓ)

/-- $\|g_0\| = k$ (`main.tex:637`). -/
theorem jumpDepth_zero (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    (hbound : ∀ p ∈ edits, p < w.length) :
    jumpDepth w w' edits 0 = edits.length := by
  have hit : ∀ s ≤ edits.length, (jumpMap w w' edits 0)^[s] 0 = s := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact jumpMap_zero w w' hsorted hbound (by omega)
  apply le_antisymm
  · rw [jumpDepth_le_iff, hit edits.length le_rfl]
  · by_contra hlt
    push Not at hlt
    have hge := iterate_jumpDepth_ge w w' edits 0
    rw [hit _ hlt.le] at hge
    omega

/-- When $k \ge 1$, $\|g_t\| \ge 1$ for every $t$ (`main.tex:637`). -/
theorem one_le_jumpDepth (w w' : List α) {edits : List ℕ} (hk : 1 ≤ edits.length) (t : ℕ) :
    1 ≤ jumpDepth w w' edits t := by
  rw [Nat.succ_le_iff, lt_jumpDepth_iff]
  simp
  omega

/-! ## Claims 8–9 and Lemma 7 (`\label{lem:jump-gap}`, `main.tex:645-793`) -/

/-- Claim `\label{cl:upper-bound}` (`main.tex:754-771`): if $g_j^t(0) \le \ell$ and
$g_j^s(\ell) \le \ell + m$, then $g_j^{t+s}(0) \le \ell + m$. -/
theorem claim_upper_bound (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {j t s ℓ m : ℕ} (ht : (jumpMap w w' edits j)^[t] 0 ≤ ℓ)
    (hs : (jumpMap w w' edits j)^[s] ℓ ≤ ℓ + m) :
    (jumpMap w w' edits j)^[t + s] 0 ≤ ℓ + m := by
  rw [Nat.add_comm t s, Function.iterate_add_apply]
  exact (iterate_jumpMap_mono_idx w w' hsorted j s ht).trans hs

/-- Claim `\label{cl:lower-bound}` (`main.tex:729-752`) in the strict-overshoot case
$g_j^{t+1}(0) \ge \ell + 1$: $g_{j'}^{t+2}(0) \ge \ell + m$. -/
theorem claim_lower_bound_of_gt (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {j j' t ℓ m : ℕ} (hjj' : j ≤ j')
    (ht1 : ℓ + 1 ≤ (jumpMap w w' edits j)^[t + 1] 0)
    (hj' : ℓ + m ≤ jumpMap w w' edits j' (ℓ + 1)) :
    ℓ + m ≤ (jumpMap w w' edits j')^[t + 2] 0 := by
  have hstep : ℓ + 1 ≤ (jumpMap w w' edits j')^[t + 1] 0 :=
    ht1.trans (iterate_jumpMap_mono_time w w' hsorted hjj' (t + 1) 0)
  have heq : (jumpMap w w' edits j')^[t + 2] 0 =
      jumpMap w w' edits j' ((jumpMap w w' edits j')^[t + 1] 0) :=
    Function.iterate_succ_apply' _ (t + 1) 0
  rw [heq]
  exact hj'.trans (jumpMap_mono_idx w w' hsorted j' hstep)

/-- Claim `\label{cl:lower-bound}` in the exact-hit case $g_j^{t+1}(0) = \ell < k$:
$g_{j'}^{t+3}(0) \ge \ell + m$ (matching the $+1$ shift in $g_j^{t+1+s}(0) = g_j^s(\ell)$). -/
theorem claim_lower_bound_of_eq (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {j j' t ℓ m : ℕ} (hjj' : j ≤ j') (hℓk : ℓ < edits.length)
    (ht1 : (jumpMap w w' edits j)^[t + 1] 0 = ℓ)
    (hj' : ℓ + m ≤ jumpMap w w' edits j' (ℓ + 1)) :
    ℓ + m ≤ (jumpMap w w' edits j')^[t + 3] 0 := by
  have ht2 : ℓ + 1 ≤ (jumpMap w w' edits j)^[t + 2] 0 := by
    have heq : (jumpMap w w' edits j)^[t + 2] 0 =
        jumpMap w w' edits j ((jumpMap w w' edits j)^[t + 1] 0) :=
      Function.iterate_succ_apply' _ (t + 1) 0
    rw [heq, ht1]
    exact Nat.succ_le_of_lt (lt_jumpMap w w' edits j hℓk)
  exact claim_lower_bound_of_gt w w' hsorted hjj' ht2 hj'

/-- **Sharp Lemma 7** (`\label{lem:jump-gap}`, `main.tex:645-656`): for $0 \le j \le j'$ and
$s \ge 2$, if $g_j^{s-1}(\ell) < k$ (not yet absorbed at the fixed point $k$),
$g_j^s(\ell) \le \ell + m$, and $g_{j'}(\ell + 1) \ge \ell + m$, then
$\|g_j\| - \|g_{j'}\| \ge s - 2$. -/
theorem lemma_jump_gap (w w' : List α) {edits : List ℕ} (hsorted : edits.Pairwise (· < ·))
    {j j' ℓ m s : ℕ} (hjj' : j ≤ j') (hs2 : 2 ≤ s)
    (hcap : (jumpMap w w' edits j)^[s - 1] ℓ < edits.length)
    (hjs : (jumpMap w w' edits j)^[s] ℓ ≤ ℓ + m)
    (hj' : ℓ + m ≤ jumpMap w w' edits j' (ℓ + 1)) :
    s - 2 ≤ jumpDepth w w' edits j - jumpDepth w w' edits j' := by
  have hℓk : ℓ < edits.length := by
    have hmono := min_le_iterate_jumpMap w w' edits j (s - 1) ℓ
    omega
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · -- Case ℓ = 0
    have hdepth_ge : s ≤ jumpDepth w w' edits j := by
      by_contra hlt
      push Not at hlt
      have hge := (jumpDepth_le_iff w w' edits j (s - 1)).mp (by omega)
      omega
    set o := jumpDepth w w' edits j - s
    have hsum : s + o = jumpDepth w w' edits j := Nat.add_sub_of_le hdepth_ge
    have hreach : edits.length ≤ (jumpMap w w' edits j)^[s + o] 0 :=
      hsum ▸ iterate_jumpDepth_ge w w' edits j
    have hj'2 : m ≤ (jumpMap w w' edits j')^[2] 0 := by
      have h1 : 1 ≤ jumpMap w w' edits j' 0 :=
        Nat.succ_le_of_lt (lt_jumpMap w w' edits j' hℓk)
      simpa [Function.iterate_succ_apply'] using
        hj'.trans (jumpMap_mono_idx w w' hsorted j' h1)
    have hj'_fin : edits.length ≤ (jumpMap w w' edits j')^[2 + o] 0 := by
      rw [Nat.add_comm 2 o, Function.iterate_add_apply]
      calc edits.length
          ≤ (jumpMap w w' edits j)^[s + o] 0 := hreach
        _ = (jumpMap w w' edits j)^[o] ((jumpMap w w' edits j)^[s] 0) := by
            rw [Nat.add_comm s o, Function.iterate_add_apply]
        _ ≤ (jumpMap w w' edits j)^[o] m :=
            iterate_jumpMap_mono_idx w w' hsorted j o (by simpa using hjs)
        _ ≤ (jumpMap w w' edits j')^[o] m :=
            iterate_jumpMap_mono_time w w' hsorted hjj' o m
        _ ≤ (jumpMap w w' edits j')^[o] ((jumpMap w w' edits j')^[2] 0) :=
            iterate_jumpMap_mono_idx w w' hsorted j' o hj'2
    have hle' : jumpDepth w w' edits j' ≤ 2 + o :=
      (jumpDepth_le_iff w w' edits j' (2 + o)).mpr hj'_fin
    omega
  · -- Case ℓ ≥ 1: t = max { u : g_j^u(0) < ℓ }
    let t := Nat.findGreatest (fun u ↦ (jumpMap w w' edits j)^[u] 0 < ℓ) edits.length
    have ht_lt : (jumpMap w w' edits j)^[t] 0 < ℓ :=
      Nat.findGreatest_spec (P := fun u ↦ (jumpMap w w' edits j)^[u] 0 < ℓ)
        (Nat.zero_le edits.length) (by simpa using hℓpos)
    have ht_max : ℓ ≤ (jumpMap w w' edits j)^[t + 1] 0 := by
      by_contra hlt
      push Not at hlt
      have hbd : t + 1 ≤ edits.length := by
        have := min_le_iterate_jumpMap w w' edits j (t + 1) 0
        omega
      have := Nat.le_findGreatest (P := fun u ↦ (jumpMap w w' edits j)^[u] 0 < ℓ) hbd hlt
      omega
    rcases eq_or_lt_of_le ht_max with hhit | hover
    · -- Exact hit: g_j^{t+1}(0) = ℓ
      have hts_lt : (jumpMap w w' edits j)^[t + s] 0 < edits.length := by
        have heq : t + s = (t + 1) + (s - 1) := by omega
        rw [heq, Nat.add_comm (t + 1) (s - 1), Function.iterate_add_apply, ← hhit]
        exact hcap
      have hdepth_ge : t + s + 1 ≤ jumpDepth w w' edits j := by
        rw [Nat.succ_le_iff, lt_jumpDepth_iff]
        exact hts_lt
      set o := jumpDepth w w' edits j - (t + s + 1)
      have hsum : (t + s + 1) + o = jumpDepth w w' edits j := Nat.add_sub_of_le hdepth_ge
      have hreach : edits.length ≤ (jumpMap w w' edits j)^[(t + s + 1) + o] 0 :=
        hsum ▸ iterate_jumpDepth_ge w w' edits j
      have hup : (jumpMap w w' edits j)^[t + s + 1] 0 ≤ ℓ + m := by
        have heq : t + s + 1 = (t + 1) + s := by omega
        rw [heq, Nat.add_comm (t + 1) s, Function.iterate_add_apply, ← hhit]
        exact hjs
      have hlow := claim_lower_bound_of_eq w w' hsorted hjj' hℓk hhit.symm hj'
      have hj'_fin : edits.length ≤ (jumpMap w w' edits j')^[(t + 3) + o] 0 := by
        rw [Nat.add_comm (t + 3) o, Function.iterate_add_apply]
        calc edits.length
            ≤ (jumpMap w w' edits j)^[(t + s + 1) + o] 0 := hreach
          _ = (jumpMap w w' edits j)^[o] ((jumpMap w w' edits j)^[t + s + 1] 0) := by
              rw [Nat.add_comm (t + s + 1) o, Function.iterate_add_apply]
          _ ≤ (jumpMap w w' edits j)^[o] (ℓ + m) :=
              iterate_jumpMap_mono_idx w w' hsorted j o hup
          _ ≤ (jumpMap w w' edits j')^[o] (ℓ + m) :=
              iterate_jumpMap_mono_time w w' hsorted hjj' o (ℓ + m)
          _ ≤ (jumpMap w w' edits j')^[o] ((jumpMap w w' edits j')^[t + 3] 0) :=
              iterate_jumpMap_mono_idx w w' hsorted j' o hlow
      have hle' : jumpDepth w w' edits j' ≤ (t + 3) + o :=
        (jumpDepth_le_iff w w' edits j' ((t + 3) + o)).mpr hj'_fin
      omega
    · -- Strict overshoot: g_j^{t+1}(0) ≥ ℓ + 1
      have hts_lt : (jumpMap w w' edits j)^[t + s - 1] 0 < edits.length := by
        have heq : t + s - 1 = t + (s - 1) := by omega
        rw [heq, Nat.add_comm t (s - 1), Function.iterate_add_apply]
        exact lt_of_le_of_lt (iterate_jumpMap_mono_idx w w' hsorted j (s - 1) ht_lt.le) hcap
      have hdepth_ge : t + s ≤ jumpDepth w w' edits j := by
        have hlt : t + s - 1 < jumpDepth w w' edits j :=
          (lt_jumpDepth_iff w w' edits j (t + s - 1)).mpr hts_lt
        omega
      set o := jumpDepth w w' edits j - (t + s)
      have hsum : (t + s) + o = jumpDepth w w' edits j := Nat.add_sub_of_le hdepth_ge
      have hreach : edits.length ≤ (jumpMap w w' edits j)^[(t + s) + o] 0 :=
        hsum ▸ iterate_jumpDepth_ge w w' edits j
      have hup := claim_upper_bound w w' hsorted ht_lt.le hjs
      have hlow := claim_lower_bound_of_gt w w' hsorted hjj' hover hj'
      have hj'_fin : edits.length ≤ (jumpMap w w' edits j')^[(t + 2) + o] 0 := by
        rw [Nat.add_comm (t + 2) o, Function.iterate_add_apply]
        calc edits.length
            ≤ (jumpMap w w' edits j)^[(t + s) + o] 0 := hreach
          _ = (jumpMap w w' edits j)^[o] ((jumpMap w w' edits j)^[t + s] 0) := by
              rw [Nat.add_comm (t + s) o, Function.iterate_add_apply]
          _ ≤ (jumpMap w w' edits j)^[o] (ℓ + m) :=
              iterate_jumpMap_mono_idx w w' hsorted j o hup
          _ ≤ (jumpMap w w' edits j')^[o] (ℓ + m) :=
              iterate_jumpMap_mono_time w w' hsorted hjj' o (ℓ + m)
          _ ≤ (jumpMap w w' edits j')^[o] ((jumpMap w w' edits j')^[t + 2] 0) :=
              iterate_jumpMap_mono_idx w w' hsorted j' o hlow
      have hle' : jumpDepth w w' edits j' ≤ (t + 2) + o :=
        (jumpDepth_le_iff w w' edits j' ((t + 2) + o)).mpr hj'_fin
      omega

/-- **Boundary counterexample to unguarded Lemma 7** (`\label{lem:jump-gap}`, `main.tex:645-656`):
when $g_j^{s-1}(\ell) = k$ hits the absorbing fixed point $g_j(k) = k$ early
(`w = [0, 0, 0, 0, 0]`, `w' = [0, 1, 2, 3, 0]`, `edits = [1, 2, 3]`, $j = 1 < j' = 2 < 5$,
$\ell = 0$, $m = s = 3$), all literal hypotheses hold ($g_1^3(0) = 3 \le 3$ and
$g_2(1) = 3 \ge 3$), yet $\|g_1\| = \|g_2\| = 2$, so $\|g_1\| - \|g_2\| = 0 < 1 = s - 2$. -/
theorem not_lemma_jump_gap_at_cap :
    ∃ (w w' : List (Fin 4)) (edits : List ℕ) (j j' ℓ m s : ℕ),
      w'.length = w.length ∧
      edits.Pairwise (· < ·) ∧
      mismatchPositions w w' = edits.toFinset ∧
      j < j' ∧ j' < w.length ∧ 2 ≤ s ∧ s ≤ m ∧
      ℓ + m ≤ edits.length ∧
      (jumpMap w w' edits j)^[s] ℓ ≤ ℓ + m ∧
      ℓ + m ≤ jumpMap w w' edits j' (ℓ + 1) ∧
      jumpDepth w w' edits j - jumpDepth w w' edits j' < s - 2 := by
  let w : List (Fin 4) := [0, 0, 0, 0, 0]
  let w' : List (Fin 4) := [0, 1, 2, 3, 0]
  let edits : List ℕ := [1, 2, 3]
  refine ⟨w, w', edits, 1, 2, 0, 3, 3, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hd1 : jumpDepth w w' edits 1 = 2 := by
    apply le_antisymm
    · rw [jumpDepth_le_iff]
      decide
    · rw [Nat.succ_le_iff, lt_jumpDepth_iff]
      decide
  have hd2 : jumpDepth w w' edits 2 = 2 := by
    apply le_antisymm
    · rw [jumpDepth_le_iff]
      decide
    · rw [Nat.succ_le_iff, lt_jumpDepth_iff]
      decide
  rw [hd1, hd2]
  omega

/-- **Boundary counterexample to literal Claim 8** (`\label{cl:lower-bound}`, `main.tex:729-731`)
in the exact-hit case $g_j^{t+1}(0) = \ell$: for `w = [4, 0, 0, 0, 0]`, `w' = [1, 2, 0, 3, 0]`,
`edits = [0, 1, 3]`, $j = 0 \le j' = 3$, $t = 0$, $\ell = 1$, $m = 2$, we have
$g_0^0(0) = 0 \le \ell \le g_0^1(0) = 1$ and $g_3(\ell + 1) = g_3(2) = 3 \ge \ell + m$, yet
$g_3^{t+2}(0) = g_3^2(0) = 2 < 3 = \ell + m$ (whereas $g_3^{t+3}(0) = 3 \ge \ell + m$ as in
`claim_lower_bound_of_eq`). -/
theorem not_claim_lower_bound_literal :
    ∃ (w w' : List (Fin 5)) (edits : List ℕ) (j j' t ℓ m : ℕ),
      w'.length = w.length ∧
      edits.Pairwise (· < ·) ∧
      mismatchPositions w w' = edits.toFinset ∧
      j ≤ j' ∧ j' < w.length ∧ ℓ + m ≤ edits.length ∧
      (jumpMap w w' edits j)^[t] 0 ≤ ℓ ∧
      ℓ ≤ (jumpMap w w' edits j)^[t + 1] 0 ∧
      ℓ + m ≤ jumpMap w w' edits j' (ℓ + 1) ∧
      (jumpMap w w' edits j')^[t + 2] 0 < ℓ + m := by
  let w : List (Fin 5) := [4, 0, 0, 0, 0]
  let w' : List (Fin 5) := [1, 2, 0, 3, 0]
  let edits : List ℕ := [0, 1, 3]
  exact ⟨w, w', edits, 0, 3, 0, 1, 2, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end JumpFunction

end Papers.arxiv_2602_19649
