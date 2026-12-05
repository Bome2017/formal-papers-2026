module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.SturmianRenorm

/-!
# Ferenczi–Mauduit Substitutions, Uniform Recurrence, and Complexity Backward Bound

This module develops the substitution, block-tracing, uniform recurrence transfer, and complexity
calculation (`p_w(n) = n + d - 1` for `n ≥ 1`) for the Ferenczi–Mauduit characterization of
quasi-Sturmian words (Chapter 2, Section 2, Theorem `th:quasi_Sturmians` of Mélodie Andrieu's
lecture notes *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on
Words*, `arXiv:2603.07816`), proved directly under standard Lean axioms. The forward graph
decomposition, full equivalence `quasi_sturmian_iff_ferenczi_mauduit`, and Chapter 2 §3 frequency
exercise are formalized in `Papers.arxiv_2603_07816.FerencziMauduitTheorem`.

## Main declarations

* Partition and substitution: `QuasiSturmianPartition`, `quasiSturmianSubst`,
  `QuasiSturmianPartition.subst_ne_nil`, `nextBranch`, `nextBranch_ne_of_partition`,
  `substList_quasi_getLast_ne`, `suffix_of_substList_suffix`, `count_substList_fin2`.
* Block parsing and special-factor transport: `strictMono_substPrefixLen`,
  `exists_substPrefixLen_bracket`, `infSlice_substInf_eq`, `substInf_eq_block_getElem_of_lt`,
  `substInf_eq_block_getElem`, `substInf_quasi_eq_cL_iff`, `substInf_quasi_eq_cR_iff`,
  `substList_quasi_isRightSpecial`.
* Uniform recurrence transfer: `isUniformlyRecurrent_shiftWord`, `isUniformlyRecurrent_substInf`,
  `isUniformlyRecurrent_of_ferenczi_mauduit`.
* Backward complexity identity: `oneSidedComplexity_quasiSturmian_eq`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Ch. 2 §2, Theorem `th:quasi_Sturmians` (L1230–1246, definitions and backward direction).

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Quasi-Sturmian Partitions, Substitutions, and Block Lemmas -/

section PartitionAndSubst

/-- A partition of `Fin d` into three ordered lists `lA, lB, lC` with `lC ≠ []` and
`lA ≠ [] ∨ lB ≠ []`, representing `{1, ..., d} = A ⊔ B ⊔ C` in Theorem `th:quasi_Sturmians`. -/
def QuasiSturmianPartition (d : ℕ) (lA lB lC : List (Fin d)) : Prop :=
  (lA ++ lB ++ lC).Nodup ∧ (∀ x : Fin d, x ∈ lA ++ lB ++ lC) ∧ lC ≠ [] ∧ (lA ≠ [] ∨ lB ≠ [])

/-- Definitional expansion of `QuasiSturmianPartition`. -/
theorem quasiSturmianPartition_def (d : ℕ) (lA lB lC : List (Fin d)) :
    QuasiSturmianPartition d lA lB lC =
      ((lA ++ lB ++ lC).Nodup ∧ (∀ x : Fin d, x ∈ lA ++ lB ++ lC) ∧
        lC ≠ [] ∧ (lA ≠ [] ∨ lB ≠ [])) := by rfl

@[simp]
theorem quasiSturmianPartition_iff {d : ℕ} {lA lB lC : List (Fin d)} :
    QuasiSturmianPartition d lA lB lC ↔
      (lA ++ lB ++ lC).Nodup ∧ (∀ x : Fin d, x ∈ lA ++ lB ++ lC) ∧
        lC ≠ [] ∧ (lA ≠ [] ∨ lB ≠ []) := Iff.rfl

/-- The Ferenczi–Mauduit substitution `σ : 0 ↦ lC ++ lA, 1 ↦ lC ++ lB` on `Fin 2`. -/
def quasiSturmianSubst {α : Type*} (lA lB lC : List α) : Fin 2 → List α
  | 0 => lC ++ lA
  | 1 => lC ++ lB

/-- Definitional expansion of `quasiSturmianSubst`. -/
theorem quasiSturmianSubst_def {α : Type*} (lA lB lC : List α) :
    quasiSturmianSubst lA lB lC = fun a : Fin 2 ↦ match a with
      | 0 => lC ++ lA
      | 1 => lC ++ lB := by
  funext a; fin_cases a <;> rfl

@[simp]
theorem quasiSturmianSubst_zero {α : Type*} (lA lB lC : List α) :
    quasiSturmianSubst lA lB lC 0 = lC ++ lA := by rfl

@[simp]
theorem quasiSturmianSubst_one {α : Type*} (lA lB lC : List α) :
    quasiSturmianSubst lA lB lC 1 = lC ++ lB := by rfl

/-- Every block image under `quasiSturmianSubst` is nonempty whenever `lC ≠ []`. -/
theorem quasiSturmianSubst_ne_nil {α : Type*} {lA lB lC : List α} (hC : lC ≠ []) (a : Fin 2) :
    quasiSturmianSubst lA lB lC a ≠ [] := by
  fin_cases a <;> simp [List.append_eq_nil_iff, hC]

/-- The shared block `lC` in a `QuasiSturmianPartition` is nonempty. -/
theorem QuasiSturmianPartition.c_ne_nil {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) : lC ≠ [] :=
  hpart.2.2.1

/-- Every block image under `quasiSturmianSubst` is nonempty for a valid partition. -/
theorem QuasiSturmianPartition.subst_ne_nil {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (a : Fin 2) :
    quasiSturmianSubst lA lB lC a ≠ [] :=
  quasiSturmianSubst_ne_nil hpart.c_ne_nil a

/-- The three partition lists `lA, lB, lC` are individually duplicate-free and pairwise disjoint. -/
theorem partition_nodup_and_disjoint {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) :
    lA.Nodup ∧ lB.Nodup ∧ lC.Nodup ∧ lA.Disjoint lB ∧ lA.Disjoint lC ∧ lB.Disjoint lC := by
  rcases hpart with ⟨hnodup, -, -, -⟩
  rw [List.nodup_append] at hnodup; rcases hnodup with ⟨hnAB, hnC, hABC⟩
  rw [List.nodup_append] at hnAB; rcases hnAB with ⟨hnA, hnB, hAB⟩
  exact ⟨hnA, hnB, hnC, fun x hxA hxB ↦ hAB x hxA x hxB rfl,
    fun x hxA hxC ↦ hABC x (List.mem_append_left lB hxA) x hxC rfl,
    fun x hxB hxC ↦ hABC x (List.mem_append_right lA hxB) x hxC rfl⟩

/-- The letter immediately following `lC` along a branch `l` (returning `lC.head` if `l = []`). -/
def nextBranch {d : ℕ} (l lC : List (Fin d)) (hC : lC ≠ []) : Fin d :=
  (l ++ lC).head (fun h ↦ hC (List.append_eq_nil_iff.mp h).2)

/-- Definitional expansion of `nextBranch`. -/
theorem nextBranch_def {d : ℕ} (l lC : List (Fin d)) (hC : lC ≠ []) :
    nextBranch l lC hC = (l ++ lC).head (fun h ↦ hC (List.append_eq_nil_iff.mp h).2) := by rfl

/-- When `l` is nonempty, `nextBranch l lC hC` equals `l.head`. -/
theorem nextBranch_of_ne {d : ℕ} {l lC : List (Fin d)} (hC : lC ≠ []) (hl : l ≠ []) :
    nextBranch l lC hC = l.head hl := by simp only [nextBranch, List.head_append_left hl]

/-- When `l` is empty, `nextBranch l lC hC` equals `lC.head`. -/
theorem nextBranch_of_nil {d : ℕ} {l lC : List (Fin d)} (hC : lC ≠ []) (hl : l = []) :
    nextBranch l lC hC = lC.head hC := by subst hl; simp only [nextBranch, List.nil_append]

private lemma nextBranch_mem_left_of_ne {d : ℕ} {l lC : List (Fin d)} (hC : lC ≠ [])
    (hl : l ≠ []) : nextBranch l lC hC ∈ l := nextBranch_of_ne hC hl ▸ List.head_mem hl

private lemma nextBranch_mem_right_of_nil {d : ℕ} {l lC : List (Fin d)} (hC : lC ≠ [])
    (hl : l = []) : nextBranch l lC hC ∈ lC := nextBranch_of_nil hC hl ▸ List.head_mem hC

/-- The two branch entry vertices `nextBranch lA lC` and `nextBranch lB lC` are distinct. -/
theorem nextBranch_ne_of_partition {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) :
    nextBranch lA lC hpart.c_ne_nil ≠ nextBranch lB lC hpart.c_ne_nil := by
  obtain ⟨-, -, -, hAB, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  have hC := hpart.c_ne_nil; intro heq
  by_cases hA : lA = []
  · exact hBC (nextBranch_mem_left_of_ne hC (hpart.2.2.2.resolve_left (not_not.mpr hA)))
      (heq ▸ nextBranch_mem_right_of_nil hC hA)
  · by_cases hB : lB = []
    · exact hAC (nextBranch_mem_left_of_ne hC hA) (heq ▸ nextBranch_mem_right_of_nil hC hB)
    · exact hAB (nextBranch_mem_left_of_ne hC hA) (heq ▸ nextBranch_mem_left_of_ne hC hB)

/-- The two block images `σ 0` and `σ 1` under `quasiSturmianSubst` have distinct last letters. -/
theorem substList_quasi_getLast_ne {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) :
    (quasiSturmianSubst lA lB lC 0).getLast (hpart.subst_ne_nil 0) ≠
      (quasiSturmianSubst lA lB lC 1).getLast (hpart.subst_ne_nil 1) := by
  obtain ⟨-, -, -, hAB, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  have hmem : ∀ {l : List (Fin d)} (hne : lC ++ l ≠ []),
      (l = [] → (lC ++ l).getLast hne ∈ lC) ∧ (l ≠ [] → (lC ++ l).getLast hne ∈ l) :=
    fun {l} _ ↦ ⟨fun hl ↦ by simp only [hl, List.append_nil]; exact List.getLast_mem _,
      fun hl ↦ by simp only [List.getLast_append_right hl]; exact List.getLast_mem _⟩
  have h0 := hmem (l := lA) (hpart.subst_ne_nil 0); have h1 := hmem (l := lB) (hpart.subst_ne_nil 1)
  intro heq; by_cases hA : lA = []
  · exact hBC (h1.2 (hpart.2.2.2.resolve_left (not_not.mpr hA))) (heq ▸ h0.1 hA)
  · by_cases hB : lB = []
    · exact hAC (h0.2 hA) (heq ▸ h1.1 hB)
    · exact hAB (h0.2 hA) (heq ▸ h1.2 hB)

/-- `quasiSturmianSubst` is a suffix code: `σ(u₁) <:+ σ(u₂)` implies `u₁ <:+ u₂`. -/
theorem suffix_of_substList_suffix {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) :
    ∀ u₁ u₂ : List (Fin 2),
      substList (quasiSturmianSubst lA lB lC) u₁ <:+
        substList (quasiSturmianSubst lA lB lC) u₂ → u₁ <:+ u₂ := by
  let σ := quasiSturmianSubst lA lB lC; have hne := hpart.subst_ne_nil
  have hlast_ne := substList_quasi_getLast_ne hpart
  intro u₁; induction u₁ using List.reverseRecOn with
  | nil => intro _ _; exact List.nil_suffix
  | append_singleton u₁ a₁ ih =>
    intro u₂ hsuf; cases u₂ using List.reverseRecOn with
    | nil =>
      rw [substList_append, substList_singleton, substList_nil, List.suffix_nil] at hsuf
      exact absurd hsuf (List.append_ne_nil_of_right_ne_nil _ (hne a₁))
    | append_singleton u₂ a₂ =>
      rw [substList_append, substList_singleton, substList_append, substList_singleton] at hsuf
      have hl₁ : substList σ u₁ ++ σ a₁ ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hne a₁)
      have hl₂ : substList σ u₂ ++ σ a₂ ≠ [] := List.append_ne_nil_of_right_ne_nil _ (hne a₂)
      obtain ⟨t, ht⟩ := hsuf
      have hgl : (σ a₁).getLast (hne a₁) = (σ a₂).getLast (hne a₂) := by
        have h := congrArg (·.getLast?) ht
        rwa [List.getLast?_eq_some_getLast hl₂, List.getLast?_eq_some_getLast
            (List.append_ne_nil_of_right_ne_nil t hl₁), Option.some.injEq,
          List.getLast_append_right hl₁, List.getLast_append_right (hne a₁),
          List.getLast_append_right (hne a₂)] at h
      have ha : a₁ = a₂ := by
        fin_cases a₁ <;> fin_cases a₂ <;>
          first | rfl | exact absurd hgl hlast_ne | exact absurd hgl.symm hlast_ne
      subst ha; rw [← List.append_assoc] at ht
      obtain ⟨r, hr⟩ := ih u₂ ⟨t, List.append_cancel_right ht⟩
      exact ⟨r, by rw [← List.append_assoc, hr]⟩

/-- Letter count formula for `substList` over `Fin 2`. -/
theorem count_substList_fin2 {β : Type*} [DecidableEq β] (σ : Fin 2 → List β) (x : β)
    (u : List (Fin 2)) :
    (substList σ u).count x = u.count 0 * (σ 0).count x + u.count 1 * (σ 1).count x := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.count_append, List.count_cons, List.count_cons, ih]
    fin_cases a <;> simp <;> ring

end PartitionAndSubst

/-! ### 2. Uniform Recurrence Transfer and Backward Direction of `th:quasi_Sturmians` -/

section UniformRecurrenceAndBackward

/-- Prefix lengths of a substitution are monotone. -/
theorem substPrefixLen_mono {α β : Type*} (σ : α → List β) (z : ℕ → α) :
    Monotone (substPrefixLen σ z) :=
  monotone_nat_of_le_succ fun n ↦ by rw [substPrefixLen_succ]; omega

/-- Prefix lengths of a non-erasing substitution are strictly monotone. -/
theorem strictMono_substPrefixLen {α β : Type*} {σ : α → List β} (hσ : ∀ a, σ a ≠ [])
    (z : ℕ → α) : StrictMono (substPrefixLen σ z) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [substPrefixLen_succ]; have := List.length_pos_iff.mpr (hσ (z n)); omega

/-- Every index `x : ℕ` lies in a unique substitution block `[substPrefixLen m, ... m + 1)`. -/
theorem exists_substPrefixLen_bracket {α β : Type*} (σ : α → List β)
    (hσ : ∀ a, σ a ≠ []) (z : ℕ → α) (x : ℕ) :
    ∃ m, substPrefixLen σ z m ≤ x ∧ x < substPrefixLen σ z (m + 1) := by
  classical
  have hex : ∃ m, x < substPrefixLen σ z (m + 1) :=
    ⟨x, by have := le_substPrefixLen_of_nonempty hσ z (x + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => rw [substPrefixLen_zero]; exact Nat.zero_le _
  | succ m' => have := Nat.find_min hex (show m' < Nat.find hex by omega); omega

/-- Contiguous slices of `substInf σ hσ z` starting at block boundaries `substPrefixLen σ z r`. -/
theorem infSlice_substInf_eq {α β : Type*} (σ : α → List β) (hσ : ∀ a, σ a ≠ [])
    (z : ℕ → α) (r len : ℕ) :
    infSlice (substInf σ hσ z) (substPrefixLen σ z r)
        (substList σ (infSlice z r len)).length = substList σ (infSlice z r len) := by
  have h1 := prefixWord_substInf σ hσ z (r + len)
  have hlen : substPrefixLen σ z (r + len) =
      substPrefixLen σ z r + (substList σ (infSlice z r len)).length := by
    rw [substPrefixLen_def, prefixWord_def, infSlice_add, Nat.zero_add,
      substList_append, List.length_append, ← prefixWord_def, ← substPrefixLen_def]
  rw [hlen, prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, prefixWord_substInf] at h1
  conv_rhs at h1 =>
    rw [prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, substList_append]
  exact List.append_cancel_left h1

/-- Left shifts preserve uniform recurrence of one-sided infinite words. -/
theorem isUniformlyRecurrent_shiftWord {α : Type*} {w : ℕ → α}
    (hw : IsUniformlyRecurrentOneSided w) (m : ℕ) :
    IsUniformlyRecurrentOneSided (shiftWord m w) := fun u hu ↦ by
  obtain ⟨R, hR⟩ := hw u (oneSidedWordFactors_shiftWord_subset m w hu)
  refine ⟨R, fun j ↦ let ⟨i, hji, hijR, hi⟩ := hR (j + m); ⟨i - m, by omega, by omega, ?_⟩⟩
  rwa [infSlice_shiftWord, Nat.sub_add_cancel (by omega)]

/-- Non-erasing substitutions preserve uniform recurrence over finite alphabets. -/
theorem isUniformlyRecurrent_substInf {α β : Type*} [Finite α]
    (σ : α → List β) (hσ : ∀ a, σ a ≠ []) {w₀ : ℕ → α}
    (hw₀ : IsUniformlyRecurrentOneSided w₀) :
    IsUniformlyRecurrentOneSided (substInf σ hσ w₀) := by
  cases nonempty_fintype α
  let M : ℕ := Finset.univ.sup fun a : α ↦ (σ a).length
  have hM : ∀ a : α, (σ a).length ≤ M :=
    fun a ↦ Finset.le_sup (f := fun a : α ↦ (σ a).length) (Finset.mem_univ a)
  have hP_add_ge : ∀ r t, substPrefixLen σ w₀ r + t ≤ substPrefixLen σ w₀ (r + t) := fun r t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show r + (t + 1) = (r + t) + 1 by omega, substPrefixLen_succ]
      have hpos := List.length_pos_iff.mpr (hσ (w₀ (r + t))); omega
  have hP_add_le : ∀ r t, substPrefixLen σ w₀ (r + t) ≤ substPrefixLen σ w₀ r + t * M :=
    fun r t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show r + (t + 1) = (r + t) + 1 by omega, substPrefixLen_succ, Nat.succ_mul]
      have := hM (w₀ (r + t)); omega
  have hlen_v : ∀ r K, substPrefixLen σ w₀ r + (substList σ (infSlice w₀ r K)).length =
      substPrefixLen σ w₀ (r + K) := fun r K ↦ by
    rw [substPrefixLen_def, substPrefixLen_def, prefixWord_def, prefixWord_def, infSlice_add,
      Nat.zero_add, substList_append, List.length_append]
  intro u ⟨pos, hpos⟩
  by_cases hu_nil : u = []
  · subst hu_nil; exact ⟨0, fun j ↦ ⟨j, le_rfl, le_rfl, rfl⟩⟩
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_nil
  obtain ⟨r₁, hr₁_le, hr₁_lt⟩ := exists_substPrefixLen_bracket σ hσ w₀ pos
  let K : ℕ := u.length; let off : ℕ := pos - substPrefixLen σ w₀ r₁
  have hlen_ge : substPrefixLen σ w₀ r₁ + off + u.length ≤ substPrefixLen σ w₀ (r₁ + K) := by
    have h1 := hP_add_ge (r₁ + 1) (K - 1)
    rw [show r₁ + 1 + (K - 1) = r₁ + K by omega] at h1; omega
  have hoff_end : off + u.length ≤ (substList σ (infSlice w₀ r₁ K)).length := by
    have := hlen_v r₁ K; omega
  have hu_in_v : ((substList σ (infSlice w₀ r₁ K)).drop off).take u.length = u := by
    have hdrop := congrArg (fun l ↦ (l.drop off).take u.length) (infSlice_substInf_eq σ hσ w₀ r₁ K)
    rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega),
      show substPrefixLen σ w₀ r₁ + off = pos by omega, hpos] at hdrop
    exact hdrop.symm
  obtain ⟨R₀, hR₀⟩ := hw₀ (infSlice w₀ r₁ K) ⟨r₁, by rw [length_infSlice]⟩
  refine ⟨(R₀ + 1) * M, fun j ↦ ?_⟩
  obtain ⟨r₀, _, hr₀_lt⟩ := exists_substPrefixLen_bracket σ hσ w₀ j
  have hr₀_le : substPrefixLen σ w₀ (r₀ + 1) ≤ j + M := by
    have := hM (w₀ r₀); rw [substPrefixLen_succ] at hr₀_lt ⊢; omega
  obtain ⟨r, hr1, hr2, hr3⟩ := hR₀ (r₀ + 1); rw [length_infSlice] at hr2 hr3
  have hmono := substPrefixLen_mono σ w₀ hr1
  have hr2_le : substPrefixLen σ w₀ (r + K) ≤ substPrefixLen σ w₀ (r₀ + 1) + R₀ * M :=
    (substPrefixLen_mono σ w₀ hr2).trans (hP_add_le (r₀ + 1) R₀)
  have hlen_vr := hlen_v r K; rw [hr3] at hlen_vr
  refine ⟨substPrefixLen σ w₀ r + off, by omega, by rw [Nat.add_mul, one_mul]; omega, ?_⟩
  have hblk := infSlice_substInf_eq σ hσ w₀ r K; rw [hr3] at hblk
  have hdrop := congrArg (fun l ↦ (l.drop off).take u.length) hblk
  rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)] at hdrop
  exact hdrop.trans hu_in_v

/-- Any Ferenczi–Mauduit shifted substitution of a Sturmian word is uniformly recurrent. -/
theorem isUniformlyRecurrent_of_ferenczi_mauduit {d : ℕ} {m : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) :
    IsUniformlyRecurrentOneSided
      (shiftWord m (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀)) :=
  isUniformlyRecurrent_shiftWord
    (isUniformlyRecurrent_substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil
      hw₀.isUniformlyRecurrent) m

private lemma mem_usedLetters_substInf_of_mem {α β : Type*} {σ : α → List β}
    (hσ : ∀ a, σ a ≠ []) {w₀ : ℕ → α} {a : α} {x : β}
    (ha : a ∈ usedLetters w₀) (hx : x ∈ σ a) : x ∈ usedLetters (substInf σ hσ w₀) := by
  obtain ⟨r, hr⟩ := mem_usedLetters_iff.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hblk := infSlice_substInf_eq σ hσ w₀ r 1; rw [infSlice_one, substList_singleton, hr] at hblk
  refine mem_usedLetters_iff.mpr ⟨substPrefixLen σ w₀ r + j, ?_⟩
  have hget := congrArg (·[j]?) hblk
  rw [List.getElem?_eq_getElem (by simp only [length_infSlice]; exact hj),
    List.getElem?_eq_getElem hj] at hget
  simpa only [getElem_infSlice, Option.some.injEq] using hget

private lemma usedLetters_substInf_quasi {d : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) :
    usedLetters (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨r, hr⟩ := hw₀.mem_factors_zero_one
  rw [List.length_cons, List.length_singleton, infSlice_two] at hr
  have h0 : (0 : Fin 2) ∈ usedLetters w₀ := mem_usedLetters_iff.mpr ⟨r, (List.cons.inj hr).1⟩
  have h1 : (1 : Fin 2) ∈ usedLetters w₀ :=
    mem_usedLetters_iff.mpr ⟨r + 1, (List.cons.inj (List.cons.inj hr).2).1⟩
  have hx := hpart.2.1 x; simp only [List.mem_append] at hx
  rcases hx with (hxA | hxB) | hxC
  · exact mem_usedLetters_substInf_of_mem hpart.subst_ne_nil h0 (by simp [hxA])
  · exact mem_usedLetters_substInf_of_mem hpart.subst_ne_nil h1 (by simp [hxB])
  · exact mem_usedLetters_substInf_of_mem hpart.subst_ne_nil h0 (by simp [hxC])

private lemma oneSidedComplexity_quasiSturmian_one {d : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) :
    oneSidedComplexity (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) 1 = d := by
  rw [← ncard_usedLetters_eq_complexity_one, usedLetters_substInf_quasi hw₀ hpart, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private def branchTail {α : Type*} (lA lB : List α) : Fin 2 → List α
  | 0 => lA
  | 1 => lB

private lemma quasiSturmianSubst_eq_append_branchTail {α : Type*} (lA lB lC : List α) (a : Fin 2) :
    quasiSturmianSubst lA lB lC a = lC ++ branchTail lA lB a := by fin_cases a <;> rfl

/-- Value of `substInf σ hσ w₀` at an index `s` inside block `r`. -/
theorem substInf_eq_block_getElem_of_lt {α β : Type*} {σ : α → List β}
    (hσ : ∀ a, σ a ≠ []) (w₀ : ℕ → α) (r s : ℕ) (hr : substPrefixLen σ w₀ r ≤ s)
    (hs : s < substPrefixLen σ w₀ (r + 1)) :
    substInf σ hσ w₀ s = (σ (w₀ r))[s - substPrefixLen σ w₀ r]'(by
      rw [substPrefixLen_succ] at hs; omega) := by
  rw [substInf_eq_getElem hσ w₀ (by rwa [← substPrefixLen_def])]
  simp only [prefixWord_succ, substList_append, substList_singleton]
  rw [List.getElem_append_right (by rw [← substPrefixLen_def]; exact hr)]
  congr 1; rw [← substPrefixLen_def]

/-- Decompose any index `t` of `substInf σ hσ w₀` into its block index `r` and offset. -/
theorem substInf_eq_block_getElem {α β : Type*} {σ : α → List β} (hσ : ∀ a, σ a ≠ [])
    (w₀ : ℕ → α) (t : ℕ) :
    ∃ r : ℕ, substPrefixLen σ w₀ r ≤ t ∧ t < substPrefixLen σ w₀ (r + 1) ∧
      ∃ h : t - substPrefixLen σ w₀ r < (σ (w₀ r)).length,
        substInf σ hσ w₀ t = (σ (w₀ r))[t - substPrefixLen σ w₀ r]'h := by
  obtain ⟨r, hr_le, hr_lt⟩ := exists_substPrefixLen_bracket σ hσ w₀ t
  have hr_lt' := hr_lt; rw [substPrefixLen_succ] at hr_lt'
  exact ⟨r, hr_le, hr_lt, by omega, substInf_eq_block_getElem_of_lt hσ w₀ r t hr_le hr_lt⟩

private lemma quasiSturmianSubst_head {α : Type*} {lA lB lC : List α} (hC : lC ≠ [])
    (a : Fin 2) :
    (quasiSturmianSubst lA lB lC a)[0]'(List.length_pos_iff.mpr (quasiSturmianSubst_ne_nil hC a)) =
      lC.head hC := by
  rw [List.head_eq_getElem_zero]
  simp only [quasiSturmianSubst_eq_append_branchTail,
    List.getElem_append_left (List.length_pos_iff.mpr hC)]

private lemma substInf_quasi_eq_c_getElem_iff {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) {k : ℕ} (hk : k < lC.length)
    (t : ℕ) :
    substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t = lC[k] ↔
      ∃ r, t = substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + k := by
  obtain ⟨-, -, hnC, -, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  constructor
  · intro hzt
    obtain ⟨r, hr_le, _, hoff, h0⟩ := substInf_eq_block_getElem hpart.subst_ne_nil w₀ t
    simp only [h0, quasiSturmianSubst_eq_append_branchTail] at hzt
    have hlt_C : t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r < lC.length := by
      by_contra hge; rw [List.getElem_append_right (Nat.le_of_not_lt hge)] at hzt
      have hmem := hzt ▸ List.getElem_mem (l := branchTail lA lB (w₀ r))
        (n := t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r - lC.length)
        (by rw [quasiSturmianSubst_eq_append_branchTail, List.length_append] at hoff; omega)
      rcases fin2_eq_or_eq_one_sub 0 (w₀ r) with ha | ha <;>
        simp only [ha, show (1 : Fin 2) - 0 = 1 by decide, branchTail] at hmem
      · exact hAC hmem (List.getElem_mem hk)
      · exact hBC hmem (List.getElem_mem hk)
    rw [List.getElem_append_left hlt_C] at hzt
    exact ⟨r, by have := (hnC.getElem_inj_iff).mp hzt; omega⟩
  · rintro ⟨r, rfl⟩
    have hk_len : k < (quasiSturmianSubst lA lB lC (w₀ r)).length := by
      rw [quasiSturmianSubst_eq_append_branchTail, List.length_append]; omega
    have hblk := infSlice_substInf_eq (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ r 1
    rw [infSlice_one, substList_singleton] at hblk
    have hget := congrArg (·[k]?) hblk
    rw [List.getElem?_eq_getElem (by simp only [length_infSlice]; exact hk_len),
      List.getElem?_eq_getElem hk_len] at hget
    simpa [getElem_infSlice, quasiSturmianSubst_eq_append_branchTail,
      List.getElem_append_left hk] using hget

/-- The left-special entry `lC.head` occurs in `substInf (quasiSturmianSubst ...)` exactly at
block boundaries `substPrefixLen`. -/
theorem substInf_quasi_eq_cL_iff {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) (t : ℕ) :
    substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t = lC.head hpart.c_ne_nil ↔
      ∃ r, t = substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r := by
  rw [List.head_eq_getElem_zero]
  simpa using substInf_quasi_eq_c_getElem_iff hpart w₀ (List.length_pos_iff.mpr hpart.c_ne_nil) t

/-- The right-special exit `lC.getLast` occurs in `substInf (quasiSturmianSubst ...)` exactly at
the end of each `lC` prefix. -/
theorem substInf_quasi_eq_cR_iff {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) (t : ℕ) :
    substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t = lC.getLast hpart.c_ne_nil ↔
      ∃ r, t + 1 = substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + lC.length := by
  have hC := hpart.c_ne_nil; have hC_pos : 0 < lC.length := List.length_pos_iff.mpr hC
  rw [List.getLast_eq_getElem hC, substInf_quasi_eq_c_getElem_iff hpart w₀ (by omega) t]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r, by omega⟩⟩

private lemma branchTail_append_subst_head {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (a c : Fin 2)
    (hne : branchTail lA lB a ++ quasiSturmianSubst lA lB lC c ≠ []) :
    (branchTail lA lB a ++ quasiSturmianSubst lA lB lC c)[0]'(List.length_pos_iff.mpr hne) =
      if a = 0 then nextBranch lA lC hpart.2.2.1 else nextBranch lB lC hpart.2.2.1 := by
  have hStep : ∀ {l : List (Fin d)} (hne' : l ++ quasiSturmianSubst lA lB lC c ≠ []),
      (l ++ quasiSturmianSubst lA lB lC c)[0]'(List.length_pos_iff.mpr hne') =
        nextBranch l lC hpart.2.2.1 := fun {l} _ ↦ by
    by_cases hl : l = []
    · subst hl; simp only [List.nil_append, quasiSturmianSubst_head hpart.2.2.1 c,
        nextBranch_of_nil hpart.2.2.1 rfl]
    · rw [List.getElem_append_left (List.length_pos_iff.mpr hl),
        nextBranch_of_ne hpart.2.2.1 hl, List.head_eq_getElem_zero]
  fin_cases a <;> simpa [branchTail] using hStep hne

private lemma substInf_quasi_succ_of_eq_cR {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) {t r : ℕ}
    (ht : t + 1 = substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + lC.length) :
    substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ (t + 1) =
      if w₀ r = 0 then nextBranch lA lC hpart.2.2.1 else nextBranch lB lC hpart.2.2.1 := by
  have hblk := infSlice_substInf_eq (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ r 2
  rw [infSlice_two, substList_cons, substList_singleton] at hblk
  have hlen : lC.length <
      (quasiSturmianSubst lA lB lC (w₀ r) ++ quasiSturmianSubst lA lB lC (w₀ (r + 1))).length := by
    have := List.length_pos_iff.mpr (hpart.subst_ne_nil (w₀ (r + 1)))
    rw [List.length_append, quasiSturmianSubst_eq_append_branchTail, List.length_append]; omega
  have hget := congrArg (·[lC.length]?) hblk
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hlen),
    List.getElem?_eq_getElem hlen] at hget
  simp only [getElem_infSlice, ← ht, Option.some.injEq] at hget
  rw [hget]
  simpa only [quasiSturmianSubst_eq_append_branchTail, List.append_assoc,
    List.getElem_append_right le_rfl, Nat.sub_self] using
    branchTail_append_subst_head hpart (w₀ r) (w₀ (r + 1))
      (List.append_ne_nil_of_right_ne_nil _ (hpart.subst_ne_nil _))

private def ListStep {d : ℕ} (l : List (Fin d)) (nxt x y : Fin d) : Prop :=
  ∃ i, ∃ hi : i < l.length, l[i] = x ∧ y = if h : i + 1 < l.length then l[i + 1] else nxt

private lemma listStep_mem {d : ℕ} {l : List (Fin d)} {nxt x y : Fin d} (h : ListStep l nxt x y) :
    x ∈ l := let ⟨_, hi, hix, _⟩ := h; hix ▸ List.getElem_mem hi

private lemma listStep_unique {d : ℕ} {l : List (Fin d)} (hn : l.Nodup) {nxt x y₁ y₂ : Fin d}
    (h1 : ListStep l nxt x y₁) (h2 : ListStep l nxt x y₂) : y₁ = y₂ := by
  obtain ⟨i, _, rfl, rfl⟩ := h1; obtain ⟨j, _, hji, rfl⟩ := h2
  have hij := (hn.getElem_inj_iff).mp hji; subst hij; rfl

private lemma substInf_quasi_succ_unique_of_ne_cR {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) {t₁ t₂ : ℕ}
    (heq : substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t₁ =
      substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t₂)
    (hne : substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t₁ ≠
      lC.getLast hpart.2.2.1) :
    substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ (t₁ + 1) =
      substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ (t₂ + 1) := by
  have hC := hpart.2.2.1
  let Adj (x y : Fin d) : Prop :=
    (∃ i, ∃ hi : i + 1 < lC.length, lC[i] = x ∧ lC[i + 1] = y) ∨
      ListStep lA (lC.head hC) x y ∨ ListStep lB (lC.head hC) x y
  have hadj_of : ∀ {t : ℕ},
      substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t ≠ lC.getLast hC →
      Adj (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t)
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ (t + 1)) := by
    intro t hne_t
    obtain ⟨r, hr_le, hr_lt, hoff, h0⟩ := substInf_eq_block_getElem hpart.subst_ne_nil w₀ t
    rw [substPrefixLen_succ] at hr_lt
    have hne_lastC : t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + 1 ≠ lC.length :=
      fun h ↦ hne_t ((substInf_quasi_eq_cR_iff hpart w₀ t).mpr ⟨r, by omega⟩)
    rcases Nat.lt_or_ge (t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r) lC.length with
        hltC | hleC
    · have hltC1 : t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + 1 < lC.length := by omega
      have hltC1' : t + 1 - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r < lC.length := by
        omega
      have h1 := substInf_eq_block_getElem_of_lt hpart.subst_ne_nil w₀ r (t + 1) (by omega)
        (by rw [substPrefixLen_succ, quasiSturmianSubst_eq_append_branchTail, List.length_append]
            omega)
      refine Or.inl ⟨t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r, hltC1, ?_, ?_⟩
      · simp only [h0, quasiSturmianSubst_eq_append_branchTail, List.getElem_append_left hltC]
      · simp only [h1, quasiSturmianSubst_eq_append_branchTail, List.getElem_append_left hltC1']
        congr 1; omega
    · have hstep_tail : ∀ {l : List (Fin d)}, branchTail lA lB (w₀ r) = l →
          ListStep l (lC.head hC)
            (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ t)
            (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ (t + 1)) := by
        intro l hw
        have hlen_l : t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r - lC.length <
            l.length := by
          rw [quasiSturmianSubst_eq_append_branchTail, hw, List.length_append] at hoff; omega
        refine ⟨t - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r - lC.length, hlen_l,
          by simp only [h0, quasiSturmianSubst_eq_append_branchTail, hw,
            List.getElem_append_right hleC], ?_⟩
        split_ifs with hlt1
        · have h1 := substInf_eq_block_getElem_of_lt hpart.subst_ne_nil w₀ r (t + 1) (by omega)
            (by rw [substPrefixLen_succ, quasiSturmianSubst_eq_append_branchTail, hw,
              List.length_append]; omega)
          simp only [h1, quasiSturmianSubst_eq_append_branchTail, hw, List.getElem_append_right
            (by omega : lC.length ≤ t + 1 - substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r)]
          congr 1; omega
        · exact (substInf_quasi_eq_cL_iff hpart w₀ (t + 1)).mpr ⟨r + 1, by
            rw [substPrefixLen_succ, quasiSturmianSubst_eq_append_branchTail, hw,
              List.length_append]; omega⟩
      rcases fin2_eq_or_eq_one_sub 0 (w₀ r) with ha | ha
      · exact Or.inr (Or.inl (hstep_tail (by rw [ha, branchTail])))
      · exact Or.inr (Or.inr (hstep_tail (by
          rw [ha, show (1 : Fin 2) - 0 = 1 by decide, branchTail])))
  obtain ⟨hnA, hnB, hnC, hAB, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  rcases hadj_of hne with ⟨i, hi, hix, hiy⟩ | ha1 | hb1 <;>
    rcases heq ▸ hadj_of (heq ▸ hne) with ⟨j, hj, hjx, hjy⟩ | ha2 | hb2
  · have hij := (hnC.getElem_inj_iff).mp (hix.trans hjx.symm); subst hij; exact hiy.symm.trans hjy
  · exact absurd (listStep_mem ha2) (fun h ↦ hAC h (hix ▸ List.getElem_mem _))
  · exact absurd (listStep_mem hb2) (fun h ↦ hBC h (hix ▸ List.getElem_mem _))
  · exact absurd (listStep_mem ha1) (fun h ↦ hAC h (hjx ▸ List.getElem_mem _))
  · exact listStep_unique hnA ha1 ha2
  · exact absurd (listStep_mem hb2) (hAB (listStep_mem ha1))
  · exact absurd (listStep_mem hb1) (fun h ↦ hBC h (hjx ▸ List.getElem_mem _))
  · exact absurd (listStep_mem ha2) (hAB.symm (listStep_mem hb1))
  · exact listStep_unique hnB hb1 hb2

private lemma infSlice_eq_append_singleton_elems {α : Type*} {z : ℕ → α} {p : ℕ}
    {u : List α} {b : α} (hu : 1 ≤ u.length)
    (hi : infSlice z p (u.length + 1) = u ++ [b]) :
    z (p + (u.length - 1)) = u[u.length - 1]'(by omega) ∧ z (p + u.length) = b := by
  have h1 := congrArg (·[u.length - 1]?) hi; have h2 := congrArg (·[u.length]?) hi
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h1
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h2
  simp only [getElem_infSlice, List.getElem_append_left (by omega : u.length - 1 < u.length),
    List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
    Option.some.injEq] at h1 h2
  exact ⟨h1, h2⟩

private lemma rightExtensions_quasi_subsingleton_of_ne_cR {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) {u : List (Fin d)}
    (hu : 1 ≤ u.length) (hne : u[u.length - 1]'(by omega) ≠ lC.getLast hpart.2.2.1) :
    (rightExtensions (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀)
      u).Subsingleton := by
  intro b₁ hb₁ b₂ hb₂
  rw [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff] at hb₁ hb₂
  obtain ⟨i₁, hi₁⟩ := hb₁; obtain ⟨i₂, hi₂⟩ := hb₂
  rw [List.length_append, List.length_singleton] at hi₁ hi₂
  obtain ⟨hl₁, hb₁'⟩ := infSlice_eq_append_singleton_elems hu hi₁
  obtain ⟨hl₂, hb₂'⟩ := infSlice_eq_append_singleton_elems hu hi₂
  rw [← hb₁', ← hb₂', show i₁ + u.length = i₁ + (u.length - 1) + 1 by omega,
    show i₂ + u.length = i₂ + (u.length - 1) + 1 by omega]
  exact substInf_quasi_succ_unique_of_ne_cR hpart w₀ (hl₁.trans hl₂.symm) (hl₁ ▸ hne)

private lemma rightExtensions_quasi_subset_pair {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) (w₀ : ℕ → Fin 2) {u : List (Fin d)}
    (hu : 1 ≤ u.length) (heq : u[u.length - 1]'(by omega) = lC.getLast hpart.2.2.1) :
    rightExtensions (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u ⊆
      {nextBranch lA lC hpart.2.2.1, nextBranch lB lC hpart.2.2.1} := by
  classical
  intro b hb; rw [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff] at hb
  obtain ⟨i, hi⟩ := hb; rw [List.length_append, List.length_singleton] at hi
  obtain ⟨h1, h2⟩ := infSlice_eq_append_singleton_elems hu hi
  obtain ⟨r, hr⟩ := (substInf_quasi_eq_cR_iff hpart w₀ (i + (u.length - 1))).mp (h1.trans heq)
  have hs := substInf_quasi_succ_of_eq_cR hpart w₀ hr
  rw [show i + (u.length - 1) + 1 = i + u.length by omega, h2] at hs
  rw [hs]; split_ifs <;> simp

private lemma length_le_substList_length {α β : Type*} {σ : α → List β}
    (hσ : ∀ a, σ a ≠ []) (u : List α) : u.length ≤ (substList σ u).length := by
  induction u with
  | nil => simp
  | cons a r ih =>
    rw [List.length_cons, substList_cons, List.length_append]
    have := List.length_pos_iff.mpr (hσ a); omega

private lemma substList_quasi_append_factor {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) {w₀ : ℕ → Fin 2} {v : List (Fin 2)} {a : Fin 2}
    (hva : v ++ [a] ∈ oneSidedWordFactors w₀) :
    (substList (quasiSturmianSubst lA lB lC) v ++ lC) ++
      [if a = 0 then nextBranch lA lC hpart.2.2.1 else nextBranch lB lC hpart.2.2.1] ∈
      oneSidedWordFactors (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) := by
  obtain ⟨c, hc⟩ := rightExtensions_nonempty w₀ hva
  obtain ⟨r, hr⟩ := mem_oneSidedWordFactors_iff.mp (mem_rightExtensions_iff.mp hc)
  have hblk := infSlice_substInf_eq (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ r
    (v ++ [a] ++ [c]).length
  rw [hr, substList_append, substList_append, substList_singleton, substList_singleton] at hblk
  have hne : branchTail lA lB a ++ quasiSturmianSubst lA lB lC c ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (hpart.subst_ne_nil c)
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
  have hx : x = if a = 0 then nextBranch lA lC hpart.2.2.1
      else nextBranch lB lC hpart.2.2.1 := by
    simpa only [hxs, List.getElem_cons_zero] using branchTail_append_subst_head hpart a c hne
  rw [quasiSturmianSubst_eq_append_branchTail, ← List.append_assoc _ lC, List.append_assoc
    (substList (quasiSturmianSubst lA lB lC) v ++ lC), hxs, ← List.singleton_append, hx] at hblk
  rw [← List.append_assoc] at hblk
  exact mem_oneSidedWordFactors_of_append_right (v := xs)
    ⟨substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r, by rw [← hblk, length_infSlice]⟩

/-- Every right-special factor `v` of `w₀` transports to a right-special factor
`substList (quasiSturmianSubst lA lB lC) v ++ lC` of `substInf (quasiSturmianSubst ...) _ w₀`. -/
theorem substList_quasi_isRightSpecial {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) {w₀ : ℕ → Fin 2} {v : List (Fin 2)}
    (hv : IsRightSpecial w₀ v) :
    IsRightSpecial (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀)
      (substList (quasiSturmianSubst lA lB lC) v ++ lC) := by
  rw [isRightSpecial_fin2_iff] at hv
  have h0 := substList_quasi_append_factor hpart hv.1
  have h1 := substList_quasi_append_factor hpart hv.2
  simp only [↓reduceIte, Fin.reduceEq] at h0 h1
  exact isRightSpecial_iff.mpr ⟨mem_oneSidedWordFactors_of_append_right h0,
    nextBranch lA lC hpart.2.2.1, nextBranch lB lC hpart.2.2.1, nextBranch_ne_of_partition hpart,
    mem_rightExtensions_iff.mpr h0, mem_rightExtensions_iff.mpr h1⟩

private lemma exists_rightSpecial_quasiSturmian {d : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) {n : ℕ} (hn : 1 ≤ n) :
    ∃ u ∈ oneSidedLanguageOfLength
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n,
      IsRightSpecial (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u := by
  obtain ⟨v, ⟨hvL, hvRS⟩, -⟩ := hw₀.existsUnique_rightSpecial n
  have hv_len : v.length = n := length_eq_of_mem_oneSidedLanguageOfLength hvL
  let T := substList (quasiSturmianSubst lA lB lC) v ++ lC
  have hv_σ := length_le_substList_length hpart.subst_ne_nil v
  have hC_pos := List.length_pos_iff.mpr hpart.2.2.1
  have hT_len : n < T.length := by simp only [T, List.length_append]; omega
  let u := T.drop (T.length - n)
  have hu_len : u.length = n := by simp [u, List.length_drop]; omega
  rcases isRightSpecial_iff.mp (substList_quasi_isRightSpecial hpart hvRS) with
    ⟨-, a, b, hab, ha, hb⟩
  have hfac : ∀ {nxt : Fin d}, nxt ∈ rightExtensions
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) T →
      nxt ∈ rightExtensions (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u :=
    fun hT ↦ mem_rightExtensions_iff.mpr (mem_oneSidedWordFactors_of_append_left (by
      rw [mem_rightExtensions_iff] at hT
      rwa [show T.take (T.length - n) ++ (u ++ [_]) = T ++ [_] by
        dsimp only [u]; rw [← List.append_assoc, List.take_append_drop]]))
  exact ⟨u, mem_oneSidedLanguageOfLength_iff_factors.mpr
    ⟨mem_oneSidedWordFactors_of_append_right (mem_rightExtensions_iff.mp (hfac ha)), hu_len⟩,
    isRightSpecial_iff.mpr ⟨mem_oneSidedWordFactors_of_append_right
      (mem_rightExtensions_iff.mp (hfac ha)), a, b, hab, hfac ha, hfac hb⟩⟩

private lemma suffix_of_append_suffix_of_length_le {α : Type*} {u A B : List α}
    (hsuf : u <:+ A ++ B) (hlen : u.length ≤ B.length) : u <:+ B := by
  obtain ⟨t, ht⟩ := hsuf
  have ht_ge : A.length ≤ t.length := by
    have := congrArg List.length ht; simp only [List.length_append] at this; omega
  have hdrop := congrArg (List.drop A.length) ht
  rw [List.drop_left, List.drop_append_of_le_length ht_ge] at hdrop
  exact ⟨t.drop A.length, hdrop⟩

private lemma suffix_cancel_right {α : Type*} {u v s : List α} (h : u ++ s <:+ v ++ s) :
    u <:+ v := by
  obtain ⟨t, ht⟩ := h; rw [← List.append_assoc] at ht; exact ⟨t, List.append_cancel_right ht⟩

private lemma eq_of_suffix_of_length_eq {α : Type*} {a b L : List α}
    (ha : a <:+ L) (hb : b <:+ L) (hle : a.length = b.length) : a = b := by
  obtain ⟨t₁, ht₁⟩ := ha; obtain ⟨t₂, ht₂⟩ := hb
  have hd := congrArg (List.drop t₁.length) (ht₁.trans ht₂.symm)
  have hl1 := congrArg List.length ht₁; have hl2 := congrArg List.length ht₂
  simp only [List.length_append] at hl1 hl2
  rwa [List.drop_left, show t₁.length = t₂.length by omega, List.drop_left] at hd

private lemma getElem_rev_of_suffix {α : Type*} {s Y : List α} (hs : s <:+ Y) {k : ℕ}
    (hk : k < s.length) :
    s[s.length - 1 - k]'(by omega) = Y[Y.length - 1 - k]'(by have := hs.length_le; omega) := by
  obtain ⟨t, rfl⟩ := hs
  simp only [List.length_append,
    List.getElem_append_right (by omega : t.length ≤ t.length + s.length - 1 - k)]
  congr 1; omega

private lemma sturmian_rightSpecial_suffix {w₀ : ℕ → Fin 2} (hw₀ : IsSturmian w₀)
    {v₁ v₂ : List (Fin 2)} (h1 : IsRightSpecial w₀ v₁) (h2 : IsRightSpecial w₀ v₂)
    (hle : v₁.length ≤ v₂.length) : v₁ <:+ v₂ := by
  let s := v₂.drop (v₂.length - v₁.length)
  have hs_len : s.length = v₁.length := by simp [s, List.length_drop]; omega
  rw [isRightSpecial_fin2_iff] at h2
  have hs_rs : IsRightSpecial w₀ s := isRightSpecial_fin2_iff.mpr ⟨
    mem_oneSidedWordFactors_of_append_left
      (by rw [← List.append_assoc, List.take_append_drop]; exact h2.1),
    mem_oneSidedWordFactors_of_append_left
      (by rw [← List.append_assoc, List.take_append_drop]; exact h2.2)⟩
  obtain ⟨_, _, huniq⟩ := hw₀.existsUnique_rightSpecial v₁.length
  rw [(huniq v₁ ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecial_iff.mp h1).1, rfl⟩,
      h1⟩).trans (huniq s ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr
      ⟨(isRightSpecial_iff.mp hs_rs).1, hs_len⟩, hs_rs⟩).symm]
  exact List.drop_suffix _ _

private lemma suffix_substList_rightSpecial {d : ℕ} {lA lB lC : List (Fin d)}
    (hpart : QuasiSturmianPartition d lA lB lC) {w₀ : ℕ → Fin 2}
    {s : List (Fin d)} {x₀ x₁ : List (Fin 2)} (hs_pos : 1 ≤ s.length)
    (hs₀ : s <:+ substList (quasiSturmianSubst lA lB lC) x₀)
    (hs₁ : s <:+ substList (quasiSturmianSubst lA lB lC) x₁)
    (hf₀ : x₀ ++ [0] ∈ oneSidedWordFactors w₀)
    (hf₁ : x₁ ++ [1] ∈ oneSidedWordFactors w₀) :
    ∃ v : List (Fin 2), 1 ≤ v.length ∧ IsRightSpecial w₀ v ∧
      (substList (quasiSturmianSubst lA lB lC) (v.drop 1)).length < s.length ∧
      s <:+ substList (quasiSturmianSubst lA lB lC) v := by
  classical
  have hex : ∃ k, s.length ≤
      (substList (quasiSturmianSubst lA lB lC) (x₀.drop (x₀.length - k))).length :=
    ⟨x₀.length, by simpa [Nat.sub_self] using hs₀.length_le⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_le : k ≤ x₀.length := Nat.find_le (by simpa [Nat.sub_self] using hs₀.length_le)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : Nat.find hex = 0 := by omega
    rw [hk0', Nat.sub_zero, List.drop_length, substList_nil, List.length_nil] at hk_spec
    omega
  have hsuf_sub : ∀ (x : List (Fin 2)) (m : ℕ),
      substList (quasiSturmianSubst lA lB lC) (x.drop m) <:+
        substList (quasiSturmianSubst lA lB lC) x := fun x m ↦
    ⟨substList (quasiSturmianSubst lA lB lC) (x.take m),
      by rw [← substList_append, List.take_append_drop]⟩
  have hagree : ∀ j ≤ k, x₀.drop (x₀.length - j) = x₁.drop (x₁.length - j) := fun j ↦ by
    induction j with
    | zero => intro _; simp [List.drop_length]
    | succ j ih =>
      intro hj
      have hlt_len : (substList (quasiSturmianSubst lA lB lC) (x₀.drop (x₀.length - j))).length <
          s.length := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
      have hih := ih (by omega)
      have hj_lt₁ : j < x₁.length := by
        by_contra hge; have heq := hih; rw [show x₁.length - j = 0 by omega, List.drop_zero] at heq
        have := hs₁.length_le; rw [heq] at hlt_len; omega
      have hdrop0 : x₀.drop (x₀.length - (j + 1)) =
          x₀[x₀.length - (j + 1)]'(by omega) :: x₀.drop (x₀.length - j) := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
      have hdrop1 : x₁.drop (x₁.length - (j + 1)) =
          x₁[x₁.length - (j + 1)]'(by omega) :: x₁.drop (x₁.length - j) := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
      let suf := x₀.drop (x₀.length - j)
      have hsuf_lt : (substList (quasiSturmianSubst lA lB lC) suf).length < s.length := hlt_len
      have hget_last : ∀ {a : Fin 2} {x : List (Fin 2)},
          substList (quasiSturmianSubst lA lB lC) (a :: suf) <:+
            substList (quasiSturmianSubst lA lB lC) x →
          s <:+ substList (quasiSturmianSubst lA lB lC) x →
          (quasiSturmianSubst lA lB lC a).getLast (hpart.subst_ne_nil a) =
            s[s.length - 1 - (substList (quasiSturmianSubst lA lB lC) suf).length]'(by omega) := by
        intro a x hax hsx
        have hlen_a := List.length_pos_iff.mpr (hpart.subst_ne_nil a)
        rw [substList_cons] at hax
        rw [getElem_rev_of_suffix hsx hsuf_lt,
          ← getElem_rev_of_suffix hax (by rw [List.length_append]; omega)]
        rw [List.getLast_eq_getElem (hpart.subst_ne_nil a),
          List.getElem_append_left (by rw [List.length_append]; omega)]
        congr 1; rw [List.length_append]; omega
      have ha_last := (hget_last (hdrop0 ▸ hsuf_sub x₀ (x₀.length - (j + 1))) hs₀).trans
        (hget_last (hih.symm ▸ hdrop1 ▸ hsuf_sub x₁ (x₁.length - (j + 1))) hs₁).symm
      have ha_eq : x₀[x₀.length - (j + 1)] = x₁[x₁.length - (j + 1)] := by
        rcases fin2_eq_or_eq_one_sub 0 (x₀[x₀.length - (j + 1)]) with h0 | h0 <;>
          rcases fin2_eq_or_eq_one_sub 0 (x₁[x₁.length - (j + 1)]) with h1 | h1 <;>
          try exact h0.trans h1.symm
        · simp only [h0, h1, show (1 : Fin 2) - 0 = 1 by decide] at ha_last
          exact absurd ha_last (substList_quasi_getLast_ne hpart)
        · simp only [h0, h1, show (1 : Fin 2) - 0 = 1 by decide] at ha_last
          exact absurd ha_last.symm (substList_quasi_getLast_ne hpart)
      rw [hdrop0, hdrop1, ha_eq, hih]
  let v := x₀.drop (x₀.length - k)
  have hv_eq : x₁.drop (x₁.length - k) = v := (hagree k le_rfl).symm
  refine ⟨v, by simp [v, List.length_drop]; omega, isRightSpecial_fin2_iff.mpr
    ⟨mem_oneSidedWordFactors_of_append_left (by
      rwa [show x₀.take (x₀.length - k) ++ (v ++ [0]) = x₀ ++ [0] by
        rw [← List.append_assoc, List.take_append_drop]]),
      mem_oneSidedWordFactors_of_append_left (by
        rwa [show x₁.take (x₁.length - k) ++ (v ++ [1]) = x₁ ++ [1] by
          rw [← List.append_assoc, ← hv_eq, List.take_append_drop]])⟩,
    by rw [show v.drop 1 = x₀.drop (x₀.length - (k - 1)) by
        simp only [v, List.drop_drop]; congr 1; omega]
       exact Nat.lt_of_not_ge (Nat.find_min hex (by omega)),
    suffix_of_append_suffix_of_length_le
      ((by rw [← substList_append, List.take_append_drop] :
        substList (quasiSturmianSubst lA lB lC) x₀ =
          substList (quasiSturmianSubst lA lB lC) (x₀.take (x₀.length - k)) ++
          substList (quasiSturmianSubst lA lB lC) v) ▸ hs₀) hk_spec⟩

private lemma rightSpecial_quasiSturmian_unique {d : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) {n : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ : List (Fin d)}
    (hu₁ : u₁ ∈ oneSidedLanguageOfLength
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n ∧
      IsRightSpecial (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u₁)
    (hu₂ : u₂ ∈ oneSidedLanguageOfLength
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n ∧
      IsRightSpecial (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u₂) :
    u₁ = u₂ := by
  have hC := hpart.2.2.1
  have hextract : ∀ {u : List (Fin d)},
      u ∈ oneSidedLanguageOfLength
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n →
      IsRightSpecial (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u →
      ∃ x₀ x₁ : List (Fin 2),
        x₀ ++ [0] ∈ oneSidedWordFactors w₀ ∧ x₁ ++ [1] ∈ oneSidedWordFactors w₀ ∧
        u <:+ substList (quasiSturmianSubst lA lB lC) x₀ ++ lC ∧
        u <:+ substList (quasiSturmianSubst lA lB lC) x₁ ++ lC := by
    intro u huL huRS
    have hu_len : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength huL
    have hlast_cR : u[u.length - 1]'(by omega) = lC.getLast hC := by
      by_contra hne; rcases (isRightSpecial_iff.mp huRS) with ⟨-, a, b, hab, ha, hb⟩
      exact hab (rightExtensions_quasi_subsingleton_of_ne_cR hpart w₀ (by omega) hne ha hb)
    have hsub_pair := rightExtensions_quasi_subset_pair hpart w₀ (by omega) hlast_cR
    have hocc : ∀ a : Fin 2, ∃ x : List (Fin 2), x ++ [a] ∈ oneSidedWordFactors w₀ ∧
        u <:+ substList (quasiSturmianSubst lA lB lC) x ++ lC := fun a ↦ by
      have ha_ext : u ++ [if a = 0 then nextBranch lA lC hC else nextBranch lB lC hC] ∈
          oneSidedWordFactors
            (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) := by
        rcases (isRightSpecial_iff.mp huRS) with ⟨-, x, y, hxy, hx, hy⟩
        have hx' := hsub_pair hx; have hy' := hsub_pair hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
        rw [← mem_rightExtensions_iff]
        split_ifs <;> rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
          first | exact absurd rfl hxy | exact hx | exact hy
      obtain ⟨p, hp_eq⟩ := mem_oneSidedWordFactors_iff.mp ha_ext
      rw [List.length_append, List.length_singleton, hu_len] at hp_eq
      obtain ⟨hp1, hp2⟩ := infSlice_eq_append_singleton_elems (by omega : 1 ≤ u.length)
        (by rwa [hu_len])
      obtain ⟨r, hr⟩ := (substInf_quasi_eq_cR_iff hpart w₀ (p + (n - 1))).mp
        (by rw [← hu_len]; exact hp1.trans hlast_cR)
      have hsuc := substInf_quasi_succ_of_eq_cR hpart w₀ hr
      rw [show p + (n - 1) + 1 = p + n by omega, show substInf (quasiSturmianSubst lA lB lC)
        hpart.subst_ne_nil w₀ (p + n) = if a = 0 then nextBranch lA lC hC
        else nextBranch lB lC hC from by rw [← hu_len]; exact hp2] at hsuc
      have hwr : w₀ r = a := by
        by_contra hne; rcases fin2_eq_or_eq_one_sub 0 (w₀ r) with hwa | hwa <;> fin_cases a
        · exact hne hwa
        · simp only [hwa, ↓reduceIte] at hsuc; exact nextBranch_ne_of_partition hpart hsuc.symm
        · simp only [hwa, show (1 : Fin 2) - 0 = 1 by decide, Fin.reduceEq, ↓reduceIte] at hsuc
          exact nextBranch_ne_of_partition hpart hsuc
        · exact hne (by simpa using hwa)
      have hpref_r : prefixWord (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀)
            (substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + lC.length) =
          substList (quasiSturmianSubst lA lB lC) (prefixWord w₀ r) ++ lC := by
        rw [prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, prefixWord_substInf]
        congr 1
        have hblk := infSlice_substInf_eq (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀ r 1
        rw [infSlice_one, substList_singleton] at hblk
        have htake := congrArg (List.take lC.length) hblk
        rwa [infSlice_take, quasiSturmianSubst_eq_append_branchTail,
          Nat.min_eq_left (by rw [List.length_append]; omega), List.take_left] at htake
      have hu_pref : u <:+ substList (quasiSturmianSubst lA lB lC) (prefixWord w₀ r) ++ lC := by
        rw [← hpref_r,
          show substPrefixLen (quasiSturmianSubst lA lB lC) w₀ r + lC.length = p + n by omega]
        refine ⟨prefixWord (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) p, ?_⟩
        rw [prefixWord_def, prefixWord_def, infSlice_add, Nat.zero_add]; congr 1
        have htk := congrArg (List.take n) hp_eq
        rwa [infSlice_take, Nat.min_eq_left (Nat.le_succ n),
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          eq_comm] at htk
      exact ⟨prefixWord w₀ r, ⟨0, by rw [List.length_append, List.length_singleton,
        length_prefixWord, ← hwr, ← prefixWord_succ, prefixWord_def]⟩, hu_pref⟩
    obtain ⟨x₀, hf₀, hsuf₀⟩ := hocc 0; obtain ⟨x₁, hf₁, hsuf₁⟩ := hocc 1
    exact ⟨x₀, x₁, hf₀, hf₁, hsuf₀, hsuf₁⟩
  obtain ⟨x₁₀, x₁₁, hf₁₀, hf₁₁, hsuf₁₀, hsuf₁₁⟩ := hextract hu₁.1 hu₁.2
  obtain ⟨x₂₀, x₂₁, hf₂₀, hf₂₁, hsuf₂₀, hsuf₂₁⟩ := hextract hu₂.1 hu₂.2
  have hu₁_len : u₁.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu₁.1
  have hu₂_len : u₂.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu₂.1
  by_cases hC_le : n ≤ lC.length
  · exact eq_of_suffix_of_length_eq (suffix_of_append_suffix_of_length_le hsuf₁₀ (by omega))
      (suffix_of_append_suffix_of_length_le hsuf₂₀ (by omega)) (by omega)
  · have hdecomp : ∀ {u : List (Fin d)} {x : List (Fin 2)},
        u.length = n → u <:+ substList (quasiSturmianSubst lA lB lC) x ++ lC →
        u = u.take (n - lC.length) ++ lC ∧
          u.take (n - lC.length) <:+ substList (quasiSturmianSubst lA lB lC) x := by
      intro u x hu_len hx
      have hdrop : u.drop (n - lC.length) = lC := eq_of_suffix_of_length_eq
        ((List.drop_suffix _ _).trans hx) (List.suffix_append _ _) (by simp [hu_len]; omega)
      have hu_eq : u = u.take (n - lC.length) ++ lC := by
        conv_lhs => rw [← List.take_append_drop (n - lC.length) u, hdrop]
      exact ⟨hu_eq, suffix_cancel_right (hu_eq ▸ hx)⟩
    obtain ⟨hu₁_eq, hs₁₀⟩ := hdecomp hu₁_len hsuf₁₀; obtain ⟨-, hs₁₁⟩ := hdecomp hu₁_len hsuf₁₁
    obtain ⟨hu₂_eq, hs₂₀⟩ := hdecomp hu₂_len hsuf₂₀; obtain ⟨-, hs₂₁⟩ := hdecomp hu₂_len hsuf₂₁
    have hs₁_len : (u₁.take (n - lC.length)).length = n - lC.length := by simp [hu₁_len]
    have hs₂_len : (u₂.take (n - lC.length)).length = n - lC.length := by simp [hu₂_len]
    obtain ⟨v₁, _, hv₁_rs, hlt₁, hsv₁⟩ :=
      suffix_substList_rightSpecial hpart (by omega) hs₁₀ hs₁₁ hf₁₀ hf₁₁
    obtain ⟨v₂, _, hv₂_rs, hlt₂, hsv₂⟩ :=
      suffix_substList_rightSpecial hpart (by omega) hs₂₀ hs₂₁ hf₂₀ hf₂₁
    have hnot_lt : ∀ {va vb : List (Fin 2)} {sa sb : List (Fin d)},
        sa.length = n - lC.length → sb.length = n - lC.length → IsRightSpecial w₀ va →
        IsRightSpecial w₀ vb → sa <:+ substList (quasiSturmianSubst lA lB lC) va →
        (substList (quasiSturmianSubst lA lB lC) (vb.drop 1)).length < sb.length →
        ¬ (va.length < vb.length) := fun {va vb sa sb} hsa hsb hr1 hr2 hs1 hlt hltv ↦ by
      obtain ⟨t, ht⟩ := sturmian_rightSpecial_suffix hw₀ hr1 hr2 hltv.le
      have ht_pos : 1 ≤ t.length := by
        have := congrArg List.length ht; simp only [List.length_append] at this; omega
      obtain ⟨r, hr⟩ : va <:+ vb.drop 1 := ⟨t.drop 1, by
        have hd := congrArg (List.drop 1) ht; rwa [List.drop_append_of_le_length ht_pos] at hd⟩
      have hlen_le : (substList (quasiSturmianSubst lA lB lC) va).length ≤
          (substList (quasiSturmianSubst lA lB lC) (vb.drop 1)).length := by
        rw [← hr, substList_append, List.length_append]; omega
      have := hs1.length_le; omega
    have hlen_eq : v₁.length = v₂.length := by
      rcases lt_trichotomy v₁.length v₂.length with hlt | heq | hgt
      · exact absurd hlt (hnot_lt hs₁_len hs₂_len hv₁_rs hv₂_rs hsv₁ hlt₂)
      · exact heq
      · exact absurd hgt (hnot_lt hs₂_len hs₁_len hv₂_rs hv₁_rs hsv₂ hlt₁)
    obtain ⟨_, _, huniq⟩ := hw₀.existsUnique_rightSpecial v₁.length
    have hv₁_eq_v₂ : v₁ = v₂ :=
      (huniq v₁ ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecial_iff.mp hv₁_rs).1,
          rfl⟩, hv₁_rs⟩).trans
        (huniq v₂ ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecial_iff.mp hv₂_rs).1,
          hlen_eq.symm⟩, hv₂_rs⟩).symm
    rw [hu₁_eq, hu₂_eq, eq_of_suffix_of_length_eq hsv₁ (hv₁_eq_v₂ ▸ hsv₂) (by omega)]

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (h : s.Subsingleton) :
    s.ncard ≤ 1 := by
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ h hy hx⟩, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1

/-- Backward direction of Theorem `th:quasi_Sturmians`: the substitution image of any Sturmian
word under `quasiSturmianSubst` has complexity `p_w(n) = n + d - 1` for all `n ≥ 1`. -/
theorem oneSidedComplexity_quasiSturmian_eq {d : ℕ} {w₀ : ℕ → Fin 2}
    {lA lB lC : List (Fin d)} (hw₀ : IsSturmian w₀)
    (hpart : QuasiSturmianPartition d lA lB lC) :
    ∀ n ≥ 1, oneSidedComplexity
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n = n + d - 1 := by
  classical
  have h1 := oneSidedComplexity_quasiSturmian_one hw₀ hpart
  have hstep : ∀ n ≥ 1, oneSidedComplexity
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) (n + 1) -
      oneSidedComplexity
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n = 1 := fun n hn ↦ by
    rw [oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one]
    obtain ⟨u₀, hu₀L, hu₀RS⟩ := exists_rightSpecial_quasiSturmian hw₀ hpart hn
    have hfin := oneSidedLanguageOfLength_finite
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) n
    have hu₀_len : u₀.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu₀L
    have hlast : u₀[u₀.length - 1]'(by omega) = lC.getLast hpart.2.2.1 := by
      by_contra hne
      have := ncard_le_one_of_subsingleton
        (rightExtensions_quasi_subsingleton_of_ne_cR hpart w₀ (by omega) hne)
      have := (isRightSpecial_iff_two_le_ncard.mp hu₀RS).2; omega
    have hcard_u₀ : (rightExtensions
        (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u₀).ncard = 2 := by
      have hge2 := (isRightSpecial_iff_two_le_ncard.mp hu₀RS).2
      have hle2 : (rightExtensions
          (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u₀).ncard ≤ 2 :=
        (Set.ncard_le_ncard (rightExtensions_quasi_subset_pair hpart w₀ (by omega) hlast)
          (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      omega
    have hother : ∀ u ∈ hfin.toFinset.erase u₀,
        (rightExtensions
          (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u).ncard - 1 = 0 :=
      fun u hu ↦ by
      have huL := hfin.mem_toFinset.mp (Finset.mem_erase.mp hu).2
      have hlt2 : (rightExtensions
          (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) u).ncard < 2 := by
        by_contra hge2
        exact (Finset.mem_erase.mp hu).1 (rightSpecial_quasiSturmian_unique hw₀ hpart hn
          ⟨huL, isRightSpecial_iff_two_le_ncard.mpr
            ⟨(mem_oneSidedLanguageOfLength_iff_factors.mp huL).1, by omega⟩⟩ ⟨hu₀L, hu₀RS⟩)
      omega
    rw [← Finset.add_sum_erase _ _ (hfin.mem_toFinset.mpr hu₀L), Finset.sum_eq_zero hother,
      hcard_u₀, add_zero]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h1
  | succ k hk ih =>
    have := oneSidedComplexity_mono
      (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) (Nat.le_succ k)
    have := hstep k hk; omega

end UniformRecurrenceAndBackward

end Papers.arxiv_2603_07816
