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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.MorseHedlund

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Unary and `d`-bonacci Tightness Witnesses for Tijdeman's Theorem

This module constructs the unary (`d = 1`) and `d`-bonacci Arnoux–Rauzy (`d ≥ 2`) infinite words
and proves the complexity upper bound `p(n) ≤ (d - 1)n + 1` via the canonical right-special suffix
tower, as part of the existence and tightness half of Tijdeman's theorem (`th:Tijdeman`, Chapter 2,
Section 4) in Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an
introduction to Combinatorics on Words* (`arXiv:2603.07816`), under standard Lean axioms.

## Main declarations

* Unary witness (`d = 1`): `hasLetterFreq_constOneWord`, `hasLetterFreqs_constOneWord`,
  `letterFreq_constOneWord`, `areRationallyIndependent_letterFreq_constOneWord`,
  `isDAry_constOneWord`.
* `d`-bonacci substitution and fixed point (`d ≥ 2`): `dbonacciSubst`, `dbonacciBlock`,
  `dbonacciIter`, `dbonacciWord`, `substInf_dbonacciWord`, `substInf_dbonacciBlock_dbonacciWord`.
* Block interval indexing: `exists_strictMono_between`, `substPrefixLen_strictMono`.
* Right-special suffix tower and complexity upper bound: `dbonacciRS`,
  `isRightSpecial_dbonacciWord_suffix_dbonacciRS`, `isRightSpecial_dbonacciWord_unique`,
  `oneSidedComplexity_dbonacciWord_le`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` lines 1303–1315
(`arXiv:2603.07816`):
* Ch. 2 §4, Theorem `th:Tijdeman` (L1310–1312): `dbonacciWord`,
  `oneSidedComplexity_dbonacciWord_le`, `isDAry_constOneWord`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Unary Tightness Witness (`d = 1`) -/

section UnaryWitness

/-- In `constOneWord : ℕ → Fin 1`, letter `0` has frequency `1`. -/
theorem hasLetterFreq_constOneWord : HasLetterFreq constOneWord 0 1 := by
  rw [hasLetterFreq_iff]
  have hcnt : ∀ n : ℕ, letterCountInPrefix constOneWord 0 n = n := fun n ↦ by
    simpa [Fin.sum_univ_one] using sum_letterCountInPrefix constOneWord n
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hcnt n, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Every letter of `Fin 1` admits an asymptotic frequency in `constOneWord`. -/
theorem hasLetterFreqs_constOneWord : HasLetterFreqs constOneWord :=
  hasLetterFreqs_iff.mpr fun a ↦ ⟨1, Subsingleton.elim a 0 ▸ hasLetterFreq_constOneWord⟩

/-- The asymptotic frequency of letter `0` in `constOneWord` is `1`. -/
theorem letterFreq_constOneWord : letterFreq constOneWord 0 = 1 :=
  hasLetterFreq_constOneWord.letterFreq_eq

/-- The letter frequency family of `constOneWord` is rationally independent. -/
theorem areRationallyIndependent_letterFreq_constOneWord :
    AreRationallyIndependent (letterFreq constOneWord) := by
  rw [areRationallyIndependent_iff, Fintype.linearIndependent_iff]; intro c hc i
  rw [Fin.sum_univ_one, letterFreq_constOneWord, Rat.smul_def, mul_one, Rat.cast_eq_zero] at hc
  rwa [Subsingleton.elim i 0]

/-- `constOneWord` is a `1`-ary infinite word. -/
theorem isDAry_constOneWord : IsDAry 1 constOneWord :=
  isDAry_iff.mpr (oneSidedComplexity_constOneWord 1)

end UnaryWitness

/-! ### 2. The `d`-bonacci Substitution and Fixed Point (`d ≥ 2`) -/

section DbonacciWord

/-- The `d`-bonacci (Arnoux–Rauzy) substitution on `Fin d` (`d ≥ 2`):
`i ↦ [0, i + 1]` for `i + 1 < d`, and `d - 1 ↦ [0]`. -/
def dbonacciSubst (d : ℕ) (hd : 2 ≤ d) (a : Fin d) : List (Fin d) :=
  if h : a.1 + 1 < d then [⟨0, by omega⟩, ⟨a.1 + 1, h⟩] else [⟨0, by omega⟩]

/-- Definitional expansion of `dbonacciSubst`. -/
theorem dbonacciSubst_def (d : ℕ) (hd : 2 ≤ d) (a : Fin d) :
    dbonacciSubst d hd a =
      if h : a.1 + 1 < d then [⟨0, by omega⟩, ⟨a.1 + 1, h⟩] else [⟨0, by omega⟩] := by rfl

/-- Evaluation of `dbonacciSubst` on a non-final letter `a.1 + 1 < d`. -/
theorem dbonacciSubst_lt (d : ℕ) (hd : 2 ≤ d) {a : Fin d} (h : a.1 + 1 < d) :
    dbonacciSubst d hd a = [⟨0, by omega⟩, ⟨a.1 + 1, h⟩] := by
  rw [dbonacciSubst_def, dite_eq_left h]

/-- Evaluation of `dbonacciSubst` on the final letter `a.1 = d - 1`. -/
theorem dbonacciSubst_last (d : ℕ) (hd : 2 ≤ d) {a : Fin d} (h : ¬ a.1 + 1 < d) :
    dbonacciSubst d hd a = [⟨0, by omega⟩] := by
  rw [dbonacciSubst_def, dite_eq_right h]

/-- Every image of a letter under `dbonacciSubst` is nonempty. -/
theorem dbonacciSubst_ne_nil (d : ℕ) (hd : 2 ≤ d) (a : Fin d) : dbonacciSubst d hd a ≠ [] := by
  rw [dbonacciSubst_def]; split_ifs <;> simp

private lemma substList_iterate_eq {α : Type*} (σ : α → List α) :
    ∀ (k : ℕ) (u : List α), (substList σ)^[k] u = substList (fun a ↦ (substList σ)^[k] [a]) u
  | 0, u => by simp [substList_def]
  | k + 1, u => by
    rw [Function.iterate_succ_apply', substList_iterate_eq σ k u, substList_comp]
    congr 1; funext a; rw [Function.iterate_succ_apply']

private lemma substList_ne_nil {α : Type*} {σ : α → List α} (hσ : ∀ a, σ a ≠ [])
    {u : List α} (hu : u ≠ []) : substList σ u ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u => rw [substList_cons]; exact List.append_ne_nil_of_left_ne_nil (hσ a) _

private lemma length_le_length_substList {α : Type*} {σ : α → List α} (hσ : ∀ a, σ a ≠ []) :
    ∀ u : List α, u.length ≤ (substList σ u).length
  | [] => by simp
  | a :: u => by
    rw [substList_cons, List.length_cons, List.length_append]
    have := List.length_pos_iff.mpr (hσ a); have := length_le_length_substList hσ u; omega

/-- The `k`-th iterate `σ_d^k(a)` of `dbonacciSubst` on a letter `a : Fin d`. -/
def dbonacciBlock (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (a : Fin d) : List (Fin d) :=
  (substList (dbonacciSubst d hd))^[k] [a]

/-- Definitional expansion of `dbonacciBlock`. -/
theorem dbonacciBlock_def (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (a : Fin d) :
    dbonacciBlock d hd k a = (substList (dbonacciSubst d hd))^[k] [a] := by rfl

/-- The `k`-th `d`-bonacci block `U_k = σ_d^k(0)`. -/
def dbonacciIter (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : List (Fin d) :=
  dbonacciBlock d hd k ⟨0, by omega⟩

/-- Definitional expansion of `dbonacciIter`. -/
theorem dbonacciIter_def (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    dbonacciIter d hd k = dbonacciBlock d hd k ⟨0, by omega⟩ := by rfl

/-- The `0`-th `d`-bonacci block on `a` is `[a]`. -/
@[simp] theorem dbonacciBlock_zero (d : ℕ) (hd : 2 ≤ d) (a : Fin d) :
    dbonacciBlock d hd 0 a = [a] := by rfl

/-- The `0`-th `d`-bonacci iterate is `[0]`. -/
@[simp] theorem dbonacciIter_zero (d : ℕ) (hd : 2 ≤ d) :
    dbonacciIter d hd 0 = [⟨0, by omega⟩] := by rfl

/-- Recurrence step for `dbonacciBlock`: `σ_d^(k + 1)(a) = σ_d(σ_d^k(a))`. -/
theorem dbonacciBlock_succ (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (a : Fin d) :
    dbonacciBlock d hd (k + 1) a = substList (dbonacciSubst d hd) (dbonacciBlock d hd k a) := by
  rw [dbonacciBlock_def, dbonacciBlock_def, Function.iterate_succ_apply']

/-- Recurrence step for `dbonacciIter`: `U_{k + 1} = σ_d(U_k)`. -/
theorem dbonacciIter_succ (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    dbonacciIter d hd (k + 1) = substList (dbonacciSubst d hd) (dbonacciIter d hd k) :=
  dbonacciBlock_succ d hd k ⟨0, by omega⟩

/-- Concatenation formula `σ_d^(k + 1)(a) = U_k ++ σ_d^k(a + 1)` when `a.1 + 1 < d`. -/
theorem dbonacciBlock_succ_lt (d : ℕ) (hd : 2 ≤ d) (k : ℕ) {a : Fin d} (h : a.1 + 1 < d) :
    dbonacciBlock d hd (k + 1) a =
      dbonacciIter d hd k ++ dbonacciBlock d hd k ⟨a.1 + 1, h⟩ := by
  rw [dbonacciIter_def, dbonacciBlock_def, dbonacciBlock_def, dbonacciBlock_def,
    Function.iterate_succ_apply, substList_singleton, dbonacciSubst_lt d hd h,
    substList_iterate_eq]
  simp [substList_cons]

/-- Concatenation formula `σ_d^(k + 1)(d - 1) = U_k` for the last letter. -/
theorem dbonacciBlock_succ_last (d : ℕ) (hd : 2 ≤ d) (k : ℕ) {a : Fin d} (h : ¬ a.1 + 1 < d) :
    dbonacciBlock d hd (k + 1) a = dbonacciIter d hd k := by
  rw [dbonacciIter_def, dbonacciBlock_def, dbonacciBlock_def,
    Function.iterate_succ_apply, substList_singleton, dbonacciSubst_last d hd h]

/-- Every `dbonacciBlock` is nonempty. -/
theorem dbonacciBlock_ne_nil (d : ℕ) (hd : 2 ≤ d) :
    ∀ (k : ℕ) (a : Fin d), dbonacciBlock d hd k a ≠ []
  | 0, _ => by simp
  | k + 1, a =>
    dbonacciBlock_succ d hd k a ▸
      substList_ne_nil (dbonacciSubst_ne_nil d hd) (dbonacciBlock_ne_nil d hd k a)

/-- For every `a : Fin d` and `k ≥ d - a.1`, `σ_d^k(a) = U_{k-1} ++ ... ++ U_{k - (d - a)}`. -/
theorem dbonacciBlock_eq_flatMap (d : ℕ) (hd : 2 ≤ d) :
    ∀ (m : ℕ) (a : Fin d), d - a.1 = m → ∀ (k : ℕ), m ≤ k →
      dbonacciBlock d hd k a = (List.range m).flatMap fun r ↦ dbonacciIter d hd (k - 1 - r)
  | 0, a, hm, _, _ => by omega
  | 1, a, hm, k, hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [dbonacciBlock_succ_last d hd k' (by omega)]; simp
  | m + 2, a, hm, k, hk => by
    have hlt : a.1 + 1 < d := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [dbonacciBlock_succ_lt d hd k' hlt, dbonacciBlock_eq_flatMap d hd (m + 1) ⟨a.1 + 1, hlt⟩
      (by dsimp; omega) k' (by omega)]
    conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1; exact List.flatMap_congr fun r _ ↦ by congr 1; omega

/-- The `d`-step concatenation recurrence `U_{k + d} = U_{k + d - 1} ++ ... ++ U_k`. -/
theorem dbonacciIter_add_d (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    dbonacciIter d hd (k + d) =
      (List.range d).flatMap fun r ↦ dbonacciIter d hd (k + d - 1 - r) :=
  dbonacciBlock_eq_flatMap d hd d ⟨0, by omega⟩ (by simp) (k + d) (Nat.le_add_left d k)

/-- Monotonicity of `dbonacciIter` under prefix ordering. -/
theorem dbonacciIter_prefix (d : ℕ) (hd : 2 ≤ d) {k m : ℕ} (h : k ≤ m) :
    dbonacciIter d hd k <+: dbonacciIter d hd m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih =>
    exact ih.trans (by
      rw [dbonacciIter_def, dbonacciIter_def, dbonacciBlock_succ_lt d hd m (by dsimp; omega)]
      exact List.prefix_append _ _)

/-- The `k`-th `d`-bonacci block has length at least `k + 1`. -/
theorem le_length_dbonacciIter (d : ℕ) (hd : 2 ≤ d) :
    ∀ k : ℕ, k + 1 ≤ (dbonacciIter d hd k).length
  | 0 => by simp
  | k + 1 => by
    have hlt : (⟨0, by omega⟩ : Fin d).1 + 1 < d := by dsimp; omega
    rw [dbonacciIter_def, dbonacciBlock_succ_lt d hd k hlt, List.length_append]
    have := List.length_pos_iff.mpr (dbonacciBlock_ne_nil d hd k ⟨_, hlt⟩)
    have := le_length_dbonacciIter d hd k; omega

/-- The `d`-bonacci infinite word: the unique infinite fixed point of `dbonacciSubst d hd`. -/
def dbonacciWord (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Fin d :=
  (dbonacciIter d hd n)[n]'(by have := le_length_dbonacciIter d hd n; omega)

/-- Definitional expansion of `dbonacciWord`. -/
theorem dbonacciWord_def (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    dbonacciWord d hd n =
      (dbonacciIter d hd n)[n]'(by have := le_length_dbonacciIter d hd n; omega) := by rfl

/-- Any sufficiently long `dbonacciIter` computes `dbonacciWord d hd n`. -/
theorem dbonacciWord_eq_getElem (d : ℕ) (hd : 2 ≤ d) {k n : ℕ}
    (hn : n < (dbonacciIter d hd k).length) : dbonacciWord d hd n = (dbonacciIter d hd k)[n] := by
  rw [dbonacciWord_def]; rcases le_total k n with hle | hle
  · exact (List.IsPrefix.getElem (dbonacciIter_prefix d hd hle) hn).symm
  · exact List.IsPrefix.getElem (dbonacciIter_prefix d hd hle) _

/-- The prefix of `dbonacciWord d hd` of length `(dbonacciIter d hd k).length` is `U_k`. -/
theorem prefixWord_dbonacciWord (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    prefixWord (dbonacciWord d hd) (dbonacciIter d hd k).length = dbonacciIter d hd k :=
  List.ext_getElem (by rw [length_prefixWord]) fun j hj _ ↦ by
    rw [getElem_prefixWord]; exact dbonacciWord_eq_getElem d hd (by rwa [length_prefixWord] at hj)

/-- `dbonacciWord d hd` is a fixed point of every iterate `dbonacciBlock d hd K`. -/
theorem substInf_dbonacciBlock_dbonacciWord (d : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    substInf (dbonacciBlock d hd K) (dbonacciBlock_ne_nil d hd K) (dbonacciWord d hd) =
      dbonacciWord d hd := funext fun n ↦ by
  have hlen : n < (dbonacciIter d hd (K + n)).length := by
    have := le_length_dbonacciIter d hd (K + n); omega
  have hsub : substList (dbonacciBlock d hd K)
      (prefixWord (dbonacciWord d hd) (dbonacciIter d hd n).length) =
      dbonacciIter d hd (K + n) := by
    rw [prefixWord_dbonacciWord, dbonacciIter_def, dbonacciIter_def, dbonacciBlock_def,
      dbonacciBlock_def, Function.iterate_add_apply, substList_iterate_eq (dbonacciSubst d hd) K]
    rfl
  rw [substInf_eq_getElem (dbonacciBlock_ne_nil d hd K) (dbonacciWord d hd)
      (k := (dbonacciIter d hd n).length) (by rwa [hsub]), dbonacciWord_eq_getElem d hd hlen]
  simp only [hsub]

/-- `dbonacciWord d hd` is a fixed point of `dbonacciSubst d hd`. -/
theorem substInf_dbonacciWord (d : ℕ) (hd : 2 ≤ d) :
    substInf (dbonacciSubst d hd) (dbonacciSubst_ne_nil d hd) (dbonacciWord d hd) =
      dbonacciWord d hd := by
  have h1 : dbonacciBlock d hd 1 = dbonacciSubst d hd := funext fun a ↦ by
    rw [dbonacciBlock_succ, dbonacciBlock_zero, substList_singleton]
  have h := substInf_dbonacciBlock_dbonacciWord d hd 1
  funext n; rw [← congrFun h n, substInf_def, substInf_def]; simp only [h1]

end DbonacciWord

/-! ### 3. Right-Special Suffix Tower and Complexity Upper Bound -/

section ComplexityUpperBound

/-- The canonical right-special suffix tower `R_0 = [0]`, `R_{k + 1} = σ_d(R_k) ++ [0]`. -/
def dbonacciRS (d : ℕ) (hd : 2 ≤ d) : ℕ → List (Fin d)
  | 0 => [⟨0, by omega⟩]
  | k + 1 => substList (dbonacciSubst d hd) (dbonacciRS d hd k) ++ [⟨0, by omega⟩]

/-- Base value `dbonacciRS d hd 0 = [0]`. -/
@[simp] theorem dbonacciRS_zero (d : ℕ) (hd : 2 ≤ d) :
    dbonacciRS d hd 0 = [⟨0, by omega⟩] := by rfl

/-- Step formula for `dbonacciRS d hd (k + 1)`. -/
theorem dbonacciRS_succ (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : dbonacciRS d hd (k + 1) =
    substList (dbonacciSubst d hd) (dbonacciRS d hd k) ++ [⟨0, by omega⟩] := by rfl

/-- Each `dbonacciRS d hd k` is a suffix of `dbonacciRS d hd (k + 1)`. -/
theorem dbonacciRS_suffix (d : ℕ) (hd : 2 ≤ d) :
    ∀ k : ℕ, dbonacciRS d hd k <:+ dbonacciRS d hd (k + 1)
  | 0 => List.suffix_append _ _
  | k + 1 => by
    obtain ⟨t, ht⟩ := dbonacciRS_suffix d hd k
    refine ⟨substList (dbonacciSubst d hd) t, ?_⟩
    conv_rhs => rw [dbonacciRS_succ d hd (k + 1), ← ht, substList_append, List.append_assoc]
    rfl

/-- Suffix monotonicity of the tower `dbonacciRS d hd`. -/
theorem dbonacciRS_suffix_of_le (d : ℕ) (hd : 2 ≤ d) {k m : ℕ} (h : k ≤ m) :
    dbonacciRS d hd k <:+ dbonacciRS d hd m := by
  induction m, h using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ m _ ih => exact ih.trans (dbonacciRS_suffix d hd m)

private lemma substList_dbonacciSubst_head (d : ℕ) (hd : 2 ≤ d) {u : List (Fin d)} (hu : u ≠ []) :
    (substList (dbonacciSubst d hd) u)[0]'(List.length_pos_iff.mpr
      (substList_ne_nil (dbonacciSubst_ne_nil d hd) hu)) = ⟨0, by omega⟩ := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
    simp only [substList_cons]
    by_cases h : a.1 + 1 < d <;> simp [dbonacciSubst_lt, dbonacciSubst_last, h]

private lemma substList_dbonacciSubst_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (substList (dbonacciSubst d hd)) := by
  let σ := dbonacciSubst d hd; have hne := dbonacciSubst_ne_nil d hd
  have hbad : ∀ (x : Fin d) (u v : List (Fin d)) (hx : x.1 + 1 < d),
      ⟨x.1 + 1, hx⟩ :: substList σ u ≠ substList σ v := fun x u v hx he ↦ by
    have hv : v ≠ [] := fun h0 ↦ List.cons_ne_nil _ _ (by rwa [h0, substList_nil] at he)
    have h0 := congrArg (·[0]?) he
    rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (List.length_pos_iff.mpr
      (substList_ne_nil hne hv)), substList_dbonacciSubst_head d hd hv, Option.some.injEq] at h0
    have := congrArg Fin.val h0; dsimp at this; omega
  intro u₁; induction u₁ with
  | nil =>
    rintro (_ | ⟨_, _⟩) heq
    · rfl
    · rw [substList_nil] at heq; exact absurd heq.symm (substList_ne_nil hne (List.cons_ne_nil _ _))
  | cons a₁ u₁ ih =>
    rintro (_ | ⟨a₂, u₂⟩) heq
    · rw [substList_nil] at heq; exact absurd heq (substList_ne_nil hne (List.cons_ne_nil _ _))
    · simp only [substList_cons] at heq
      by_cases h₁ : a₁.1 + 1 < d <;> by_cases h₂ : a₂.1 + 1 < d
      · rw [dbonacciSubst_lt d hd h₁, dbonacciSubst_lt d hd h₂] at heq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact congrArg₂ List.cons
          (Fin.ext (by have := congrArg Fin.val heq.2.1; dsimp at this; omega)) (ih heq.2.2)
      · rw [dbonacciSubst_lt d hd h₁, dbonacciSubst_last d hd h₂] at heq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact absurd heq.2 (hbad a₁ u₁ u₂ h₁)
      · rw [dbonacciSubst_last d hd h₁, dbonacciSubst_lt d hd h₂] at heq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact absurd heq.2.symm (hbad a₂ u₂ u₁ h₂)
      · rw [dbonacciSubst_last d hd h₁, dbonacciSubst_last d hd h₂] at heq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact congrArg₂ List.cons (Fin.ext (by omega)) (ih heq.2)

/-- Every `p : ℕ` lies in `[f m, f (m + 1))` for some `m` when `f : ℕ → ℕ` is strictly
increasing with `f 0 = 0`. -/
theorem exists_strictMono_between {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) (p : ℕ) :
    ∃ m : ℕ, f m ≤ p ∧ p < f (m + 1) := by
  induction p with
  | zero => exact ⟨0, by rw [hf0], by have := hf Nat.zero_lt_one; rwa [hf0] at this⟩
  | succ p ih =>
    obtain ⟨m, hle, hlt⟩ := ih
    by_cases h : p + 1 < f (m + 1)
    · exact ⟨m, by omega, h⟩
    · have hsucc := hf (show m + 1 < m + 1 + 1 by omega)
      exact ⟨m + 1, by omega, by omega⟩

/-- For any non-erasing substitution `σ` and word `w`, `substPrefixLen σ w` is strictly
increasing. -/
theorem substPrefixLen_strictMono {α : Type*} {σ : α → List α} (hσ : ∀ a, σ a ≠ [])
    (w : ℕ → α) : StrictMono (substPrefixLen σ w) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [substPrefixLen_succ]; have := List.length_pos_iff.mpr (hσ (w m)); omega

private lemma dbonacciWord_block_coords (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    let σ := dbonacciSubst d hd; let w := dbonacciWord d hd; let P := substPrefixLen σ w
    w (P m) = ⟨0, by omega⟩ ∧
      (∀ h : (w m).1 + 1 < d, P (m + 1) = P m + 2 ∧ w (P m + 1) = ⟨(w m).1 + 1, h⟩) ∧
      (¬ (w m).1 + 1 < d → P (m + 1) = P m + 1) := by
  intro σ w P
  have hpr : ∀ k, prefixWord w (P k) = substList σ (prefixWord w k) := fun k ↦ by
    have h := prefixWord_substInf σ (dbonacciSubst_ne_nil d hd) w k
    rwa [substInf_dbonacciWord d hd] at h
  have hpref : prefixWord w (P (m + 1)) = prefixWord w (P m) ++ σ (w m) := by
    rw [hpr, prefixWord_succ, substList_append, substList_singleton, ← hpr]
  have hget : ∀ j (hj : j < (σ (w m)).length), w (P m + j) = (σ (w m))[j] := fun j hj ↦ by
    have hlt : P m + j < (prefixWord w (P (m + 1))).length := by
      rw [length_prefixWord]; dsimp only [P]; rw [substPrefixLen_succ]; omega
    rw [← getElem_prefixWord _ _ _ hlt]; simp only [hpref]
    rw [List.getElem_append_right (by rw [length_prefixWord]; omega)]; simp [length_prefixWord]
  refine ⟨?_, fun h ↦ ⟨by dsimp only [P, σ]; rw [substPrefixLen_succ, dbonacciSubst_lt d hd h]; rfl,
    ?_⟩, fun h ↦ by dsimp only [P, σ]; rw [substPrefixLen_succ, dbonacciSubst_last d hd h]; rfl⟩
  · have h0 := hget 0 (List.length_pos_iff.mpr (dbonacciSubst_ne_nil d hd _))
    rw [Nat.add_zero] at h0
    by_cases hlt : (w m).1 + 1 < d
    · simpa [σ, dbonacciSubst_lt d hd hlt] using h0
    · simpa [σ, dbonacciSubst_last d hd hlt] using h0
  · dsimp only [σ] at hget ⊢
    simpa [dbonacciSubst_lt d hd h] using hget 1 (by rw [dbonacciSubst_lt d hd h]; simp)

private lemma dbonacciWord_eq_zero_or_succ (d : ℕ) (hd : 2 ≤ d) (p : ℕ) :
    (dbonacciWord d hd p = ⟨0, by omega⟩ ↔
      ∃ m : ℕ, p = substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) m) ∧
    (dbonacciWord d hd p = ⟨0, by omega⟩ ∨ dbonacciWord d hd (p + 1) = ⟨0, by omega⟩) := by
  obtain ⟨m, hle, hlt⟩ := exists_strictMono_between
    (substPrefixLen_strictMono (dbonacciSubst_ne_nil d hd) (dbonacciWord d hd))
    (substPrefixLen_zero _ _) p
  obtain ⟨hw0, h1, h2⟩ := dbonacciWord_block_coords d hd m
  by_cases h : (dbonacciWord d hd m).1 + 1 < d
  · obtain ⟨hP, hw1⟩ := h1 h
    rcases (by omega : p = substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) m ∨
        p = substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) m + 1) with rfl | rfl
    · exact ⟨⟨fun _ ↦ ⟨m, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ (dbonacciWord_block_coords d hd k).1⟩,
        Or.inl hw0⟩
    · refine ⟨⟨fun hp ↦ by rw [hw1] at hp; have := congrArg Fin.val hp; dsimp at this; omega,
        fun ⟨k, hk⟩ ↦ hk ▸ (dbonacciWord_block_coords d hd k).1⟩, Or.inr ?_⟩
      have hP1 :
          substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) m + 1 + 1 =
            substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) (m + 1) := by omega
      rw [hP1]
      exact (dbonacciWord_block_coords d hd (m + 1)).1
  · have := h2 h
    have hp : p = substPrefixLen (dbonacciSubst d hd) (dbonacciWord d hd) m := by omega
    exact ⟨⟨fun _ ↦ ⟨m, hp⟩, fun ⟨k, hk⟩ ↦ hk ▸ (dbonacciWord_block_coords d hd k).1⟩,
      Or.inl (hp ▸ hw0)⟩

private def dbonacciPrev (d : ℕ) (hd : 2 ≤ d) (b : Fin d) : Fin d :=
  if b.1 = 0 then ⟨d - 1, by omega⟩ else ⟨b.1 - 1, by omega⟩

private lemma infSlice_getElem_eq {α : Type*} {w : ℕ → α} {i : ℕ} {l : List α}
    (h : InfiniteWord.infSlice w i l.length = l) {j : ℕ} (hj : j < l.length) :
    w (i + j) = l[j] := by
  have hg := congrArg (·[j]?) h
  rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_infSlice]; exact hj),
    List.getElem?_eq_getElem hj, InfiniteWord.getElem_infSlice, Option.some.injEq] at hg; exact hg

private lemma isRightSpecial_dbonacciWord_last_eq_zero (d : ℕ) (hd : 2 ≤ d) {u : List (Fin d)}
    (hu : IsRightSpecial (dbonacciWord d hd) u) (hne : u ≠ []) :
    u.getLast hne = ⟨0, by omega⟩ := by
  by_contra hlast; obtain ⟨_, b₁, b₂, hne_b, hb₁, hb₂⟩ := isRightSpecial_iff.mp hu
  have hext : ∀ b ∈ rightExtensions (dbonacciWord d hd) u, b = ⟨0, by omega⟩ := fun b hb ↦ by
    obtain ⟨i, hi⟩ := mem_rightExtensions_iff.mp hb
    have hlen : 0 < u.length := List.length_pos_iff.mpr hne
    have hlast_eq : dbonacciWord d hd (i + (u.length - 1)) = u.getLast hne := by
      simpa [List.getElem_append_left (by omega : u.length - 1 < u.length),
        ← List.getLast_eq_getElem hne] using infSlice_getElem_eq hi (j := u.length - 1) (by simp)
    have hb_eq : dbonacciWord d hd (i + u.length) = b := by
      simpa [List.getElem_append_right le_rfl] using
        infSlice_getElem_eq hi (j := u.length) (by simp)
    rcases (dbonacciWord_eq_zero_or_succ d hd (i + (u.length - 1))).2 with h0 | h1
    · exact absurd (hlast_eq.symm.trans h0) hlast
    · rwa [show i + (u.length - 1) + 1 = i + u.length by omega, hb_eq] at h1
  exact hne_b ((hext b₁ hb₁).trans (hext b₂ hb₂).symm)

private lemma desubstitute_rightSpecial_dbonacciWord (d : ℕ) (hd : 2 ≤ d) {u : List (Fin d)}
    (hu : IsRightSpecial (dbonacciWord d hd) u) (hlen : 2 ≤ u.length) :
    ∃ v : List (Fin d), u <:+ substList (dbonacciSubst d hd) v ++ [⟨0, by omega⟩] ∧
      IsRightSpecial (dbonacciWord d hd) v ∧ v.length < u.length := by
  let σ := dbonacciSubst d hd; let w := dbonacciWord d hd; let P := substPrefixLen σ w
  let z0 : Fin d := ⟨0, by omega⟩; have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : u.getLast hne = z0 := isRightSpecial_dbonacciWord_last_eq_zero d hd hu hne
  let u' : List (Fin d) := if u[0]'(by omega) = z0 then u else z0 :: u
  have hu_suf : u <:+ u' := by
    dsimp only [u']; split_ifs
    · exact List.suffix_rfl
    · exact ⟨[z0], rfl⟩
  have hu'_len : 2 ≤ u'.length := by
    dsimp only [u']; split_ifs
    · exact hlen
    · simp only [List.length_cons]; omega
  have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu'_head : u'[0]'(by omega) = z0 := by
    dsimp only [u']; split_ifs with h0
    · exact h0
    · rfl
  have hu'_last : u'.getLast hu'_ne = z0 := by
    dsimp only [u']; split_ifs
    · exact hlast
    · rw [List.getLast_cons hne]; exact hlast
  have hu'_ext : ∀ b ∈ rightExtensions w u, b ∈ rightExtensions w u' := fun b hb ↦ by
    dsimp only [u']; split_ifs with h0
    · exact hb
    · obtain ⟨i, hi⟩ := mem_rightExtensions_iff.mp hb
      have hwi : w i = u[0]'(by omega) := by
        simpa [List.getElem_append_left (by omega : 0 < u.length)] using
          infSlice_getElem_eq hi (j := 0) (by simp)
      have hi_pos : 1 ≤ i := by
        by_contra h0i; have hi0 : i = 0 := by omega
        have hw0 : w 0 = z0 := by
          simpa [substPrefixLen_zero] using (dbonacciWord_block_coords d hd 0).1
        rw [hi0] at hwi; exact h0 (hwi.symm.trans hw0)
      have hwprev : w (i - 1) = z0 := by
        rcases (dbonacciWord_eq_zero_or_succ d hd (i - 1)).2 with hprev | hcurr
        · exact hprev
        · change w (i - 1 + 1) = z0 at hcurr
          rw [Nat.sub_add_cancel hi_pos, hwi] at hcurr; exact absurd hcurr h0
      refine mem_rightExtensions_iff.mpr ⟨i - 1, ?_⟩
      rw [List.cons_append, List.length_cons, Nat.add_comm _ 1, InfiniteWord.infSlice_add,
        InfiniteWord.infSlice_one, Nat.sub_add_cancel hi_pos, hi, hwprev, List.singleton_append]
  have hparse : ∀ b ∈ rightExtensions w u', ∃ v : List (Fin d),
      u' = substList σ v ++ [z0] ∧ dbonacciPrev d hd b ∈ rightExtensions w v := fun b hb ↦ by
    obtain ⟨i, hi⟩ := mem_rightExtensions_iff.mp hb
    have hwi : w i = z0 := by
      have hg := infSlice_getElem_eq hi (j := 0) (by simp)
      rw [Nat.add_zero, List.getElem_append_left (by omega : 0 < u'.length)] at hg
      exact hg.trans hu'_head
    have hwend : w (i + (u'.length - 1)) = z0 := by
      have hg := infSlice_getElem_eq hi (j := u'.length - 1) (by simp)
      rw [List.getElem_append_left (by omega : u'.length - 1 < u'.length),
        ← List.getLast_eq_getElem hu'_ne] at hg; exact hg.trans hu'_last
    have hwb : w (i + u'.length) = b := by
      simpa [List.getElem_append_right le_rfl] using
        infSlice_getElem_eq hi (j := u'.length) (by simp)
    obtain ⟨m₁, hm₁⟩ := (dbonacciWord_eq_zero_or_succ d hd i).1.mp hwi
    obtain ⟨m₂, hm₂⟩ := (dbonacciWord_eq_zero_or_succ d hd (i + (u'.length - 1))).1.mp hwend
    have hPm₁ : P m₁ = i := hm₁.symm
    have hPm₂ : P m₂ = i + (u'.length - 1) := hm₂.symm
    have hm_lt : m₁ < m₂ :=
      (substPrefixLen_strictMono (dbonacciSubst_ne_nil d hd) w).lt_iff_lt.mp
        (by change P m₁ < P m₂; rw [hPm₁, hPm₂]; omega)
    let v : List (Fin d) := InfiniteWord.infSlice w m₁ (m₂ - m₁)
    have hdrop : u'.dropLast = substList σ v := by
      have htake := congrArg (List.take (u'.length - 1)) hi
      rw [InfiniteWord.infSlice_take, List.length_append, List.length_singleton,
        Nat.min_eq_left (by omega), List.take_append_of_le_length (by omega),
        ← List.dropLast_eq_take] at htake
      have hpr : ∀ k, prefixWord w (P k) = substList σ (prefixWord w k) := fun k ↦ by
        have h := prefixWord_substInf σ (dbonacciSubst_ne_nil d hd) w k
        rwa [substInf_dbonacciWord d hd] at h
      have h1 : prefixWord w (P m₂) =
          prefixWord w (P m₁) ++ InfiniteWord.infSlice w i (u'.length - 1) := by
        rw [prefixWord_def, prefixWord_def, hPm₂, hPm₁, InfiniteWord.infSlice_add, Nat.zero_add]
      have h2 : prefixWord w (P m₂) = prefixWord w (P m₁) ++ substList σ v := by
        rw [hpr, hpr, ← substList_append, prefixWord_def, prefixWord_def,
          ← Nat.add_sub_cancel' hm_lt.le, InfiniteWord.infSlice_add, Nat.zero_add]
      exact htake.symm.trans (List.append_cancel_left (h1.symm.trans h2))
    have hwm₂ : w m₂ = dbonacciPrev d hd b := by
      have hnext : w (P m₂ + 1) = b := by
        rw [show P m₂ + 1 = i + u'.length by rw [hPm₂]; omega]; exact hwb
      obtain ⟨_, h1, h2⟩ := dbonacciWord_block_coords d hd m₂; unfold dbonacciPrev
      by_cases hlt : (w m₂).1 + 1 < d
      · obtain ⟨_, hw1⟩ := h1 hlt
        have hw1' : w (P m₂ + 1) = ⟨(w m₂).1 + 1, hlt⟩ := hw1
        split_ifs with h0
        · rw [← hnext, hw1'] at h0; dsimp at h0; omega
        · exact Fin.ext (by rw [← hnext, hw1']; simp)
      · have hw1' : b = z0 := by
          rw [← hnext, ← h2 hlt]
          exact (dbonacciWord_block_coords d hd (m₂ + 1)).1
        split_ifs with h0
        · exact Fin.ext (by dsimp; omega)
        · exact absurd (congrArg Fin.val hw1') h0
    refine ⟨v, by rw [← hdrop, ← hu'_last, List.dropLast_append_getLast hu'_ne],
      mem_rightExtensions_iff.mpr ⟨m₁, ?_⟩⟩
    rw [List.length_append, List.length_singleton, InfiniteWord.length_infSlice,
      InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, Nat.add_sub_cancel' hm_lt.le, hwm₂]
  obtain ⟨_, b₁, b₂, hne_b, hb₁, hb₂⟩ := isRightSpecial_iff.mp hu
  obtain ⟨v₁, hv₁_eq, hv₁_ext⟩ := hparse b₁ (hu'_ext b₁ hb₁)
  obtain ⟨v₂, hv₂_eq, hv₂_ext⟩ := hparse b₂ (hu'_ext b₂ hb₂)
  obtain rfl : v₁ = v₂ :=
    substList_dbonacciSubst_injective d hd (List.append_cancel_right (hv₁_eq.symm.trans hv₂_eq))
  have hprev_inj : Function.Injective (dbonacciPrev d hd) := fun x y heq ↦ by
    apply Fin.ext; unfold dbonacciPrev at heq
    split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp at this; omega)
  refine ⟨v₁, hv₁_eq ▸ hu_suf, isRightSpecial_iff.mpr
    ⟨mem_oneSidedWordFactors_of_append_right (mem_rightExtensions_iff.mp hv₁_ext),
      _, _, fun h ↦ hne_b (hprev_inj h), hv₁_ext, hv₂_ext⟩, ?_⟩
  dsimp only [u'] at hv₁_eq; split_ifs at hv₁_eq with h0
  · have := length_le_length_substList (dbonacciSubst_ne_nil d hd) v₁
    dsimp only [σ] at hv₁_eq
    have h := congrArg List.length hv₁_eq
    rw [List.length_append, List.length_singleton] at h; omega
  · cases v₁ with
    | nil => simp only [List.length_nil]; omega
    | cons c vt =>
      have hc : c.1 + 1 < d := by
        by_contra hnot
        have hrhs : substList σ (c :: vt) ++ [z0] = z0 :: (substList σ vt ++ [z0]) := by
          dsimp only [σ]
          rw [substList_cons, dbonacciSubst_last d hd hnot, List.singleton_append, List.cons_append]
        have h1 : u[0]'(by omega) = (substList σ vt ++ [z0])[0]'(by simp) := by
          have hget := congrArg (·[1]?) hv₁_eq; rw [hrhs] at hget
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp),
            Option.some.injEq] at hget
          exact hget
        have hhead : (substList σ vt ++ [z0])[0]'(by simp) = z0 := by
          cases vt with
          | nil => simp
          | cons a vt' =>
            rw [List.getElem_append_left (List.length_pos_iff.mpr
              (substList_ne_nil (dbonacciSubst_ne_nil d hd) (List.cons_ne_nil _ _)))]
            exact substList_dbonacciSubst_head d hd (List.cons_ne_nil _ _)
        exact h0 (h1.trans hhead)
      have hlen_eq := congrArg List.length hv₁_eq
      dsimp only [σ] at hlen_eq
      rw [List.length_cons, List.length_append, List.length_singleton, substList_cons,
        List.length_append, dbonacciSubst_lt d hd hc] at hlen_eq
      have := length_le_length_substList (dbonacciSubst_ne_nil d hd) vt
      simp only [List.length_cons, List.length_nil] at hlen_eq ⊢; omega

/-- Every right-special factor `u` of `dbonacciWord d hd` is a suffix of `dbonacciRS d hd u.length`.
-/
theorem isRightSpecial_dbonacciWord_suffix_dbonacciRS (d : ℕ) (hd : 2 ≤ d) :
    ∀ n : ℕ, ∀ u : List (Fin d), u.length = n →
      IsRightSpecial (dbonacciWord d hd) u → u <:+ dbonacciRS d hd n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen hu; rcases n with _ | _ | n'
    · rw [List.eq_nil_of_length_eq_zero hlen]; exact List.nil_suffix
    · cases u with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen; subst hlen
        have hlast := isRightSpecial_dbonacciWord_last_eq_zero d hd hu (List.cons_ne_nil a [])
        simp only [List.getLast_singleton] at hlast; subst hlast; exact dbonacciRS_suffix d hd 0
    · obtain ⟨v, hu_suf, hv_rs, hv_lt⟩ := desubstitute_rightSpecial_dbonacciWord d hd hu (by omega)
      obtain ⟨t, ht⟩ := (ih v.length (by omega) v rfl hv_rs).trans
        (dbonacciRS_suffix_of_le d hd (by omega : v.length ≤ n' + 1))
      refine hu_suf.trans ⟨substList (dbonacciSubst d hd) t, ?_⟩
      rw [dbonacciRS_succ d hd (n' + 1), ← ht, substList_append, List.append_assoc]

/-- For every length `n`, `dbonacciWord d hd` has at most one right-special factor of length `n`. -/
theorem isRightSpecial_dbonacciWord_unique (d : ℕ) (hd : 2 ≤ d) {u₁ u₂ : List (Fin d)}
    (hlen : u₁.length = u₂.length) (h₁ : IsRightSpecial (dbonacciWord d hd) u₁)
    (h₂ : IsRightSpecial (dbonacciWord d hd) u₂) : u₁ = u₂ := by
  obtain ⟨t₁, ht₁⟩ := isRightSpecial_dbonacciWord_suffix_dbonacciRS d hd u₁.length u₁ rfl h₁
  obtain ⟨t₂, ht₂⟩ := isRightSpecial_dbonacciWord_suffix_dbonacciRS d hd u₁.length u₂ hlen.symm h₂
  have ht_len : t₁.length = t₂.length := by
    have h1 := congrArg List.length ht₁; have h2 := congrArg List.length ht₂
    rw [List.length_append] at h1 h2; omega
  have hd1 := congrArg (List.drop t₁.length) ht₁; have hd2 := congrArg (List.drop t₂.length) ht₂
  rw [List.drop_left] at hd1 hd2; rw [← ht_len] at hd2; exact hd1.trans hd2.symm

/-- Complexity upper bound for the `d`-bonacci word: `p(n) ≤ (d - 1)n + 1` for all `n : ℕ`. -/
theorem oneSidedComplexity_dbonacciWord_le (d : ℕ) (hd : 2 ≤ d) :
    ∀ n : ℕ, InfiniteWord.oneSidedComplexity (dbonacciWord d hd) n ≤ (d - 1) * n + 1
  | 0 => by rw [oneSidedComplexity_zero]; omega
  | n + 1 => by
    have ih := oneSidedComplexity_dbonacciWord_le d hd n
    have hmono := oneSidedComplexity_mono (dbonacciWord d hd) (Nat.le_succ n)
    have hdiff := oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one (dbonacciWord d hd) n
    set s := (InfiniteWord.oneSidedLanguageOfLength_finite (dbonacciWord d hd) n).toFinset
    have hnot_rs : ∀ u ∈ s, ¬ IsRightSpecial (dbonacciWord d hd) u →
        (rightExtensions (dbonacciWord d hd) u).ncard - 1 = 0 := fun u hu hnot ↦ by
      have hfac :=
        (mem_oneSidedLanguageOfLength_iff_factors.mp ((Set.Finite.mem_toFinset _).mp hu)).1
      rw [isRightSpecial_iff_two_le_ncard] at hnot
      have : ¬ 2 ≤ (rightExtensions (dbonacciWord d hd) u).ncard := fun h2 ↦ hnot ⟨hfac, h2⟩; omega
    have hsum_le : ∑ u ∈ s, ((rightExtensions (dbonacciWord d hd) u).ncard - 1) ≤ d - 1 := by
      by_cases hex : ∃ u₀ ∈ s, IsRightSpecial (dbonacciWord d hd) u₀
      · obtain ⟨u₀, hu₀, hrs₀⟩ := hex
        rw [Finset.sum_eq_single_of_mem u₀ hu₀ fun u hu hne ↦ hnot_rs u hu fun hrs ↦
          hne (isRightSpecial_dbonacciWord_unique d hd
            ((InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength
              ((Set.Finite.mem_toFinset _).mp hu)).trans
              (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength
                ((Set.Finite.mem_toFinset _).mp hu₀)).symm) hrs hrs₀)]
        have hcard : (rightExtensions (dbonacciWord d hd) u₀).ncard ≤ d := by
          simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
            Set.ncard_le_ncard (Set.subset_univ (rightExtensions (dbonacciWord d hd) u₀))
              (Set.toFinite Set.univ)
        omega
      · push Not at hex
        rw [Finset.sum_eq_zero fun u hu ↦ hnot_rs u hu (hex u hu)]; exact Nat.zero_le _
    have : (d - 1) * (n + 1) + 1 = ((d - 1) * n + 1) + (d - 1) := by ring
    omega

end ComplexityUpperBound

end Papers.arxiv_2603_07816
