module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Aceto–Ésik–Ingólfsdóttir Identities and Non-Finite Axiomatizability

This module formalizes the cyclic Aceto–Ésik–Ingólfsdóttir terms `aeiPTerm n hn` and
`aeiVTerm n hn`, the identities `aeiEq n hn` (`n ≥ 3`) and their validity in `MaxPlusNat`, the
convex-hull extremality and `ℚ`-linear independence of the exponent vectors `wVec hn i`, closure of
the convex invariant `InConvex` under equational derivation steps valid in `MaxPlusNat`, and the
independence of the family `aeiEq n hn` over every finite subset of the equational theory of
`MaxPlusNat`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.cycSucc`, `Papers.arxiv_2609_25843.cycPred`,
  `Papers.arxiv_2609_25843.aeiPWord`, `Papers.arxiv_2609_25843.aeiPTerm`,
  `Papers.arxiv_2609_25843.aeiRestList`, `Papers.arxiv_2609_25843.aeiVSummand`,
  `Papers.arxiv_2609_25843.aeiVWord`, `Papers.arxiv_2609_25843.aeiVTerm`,
  `Papers.arxiv_2609_25843.aeiEq`.
- `Papers.arxiv_2609_25843.wVec`, `Papers.arxiv_2609_25843.wordSupport_aeiVTerm`,
  `Papers.arxiv_2609_25843.count_aeiPWord`, `Papers.arxiv_2609_25843.count_aeiVWord`,
  `Papers.arxiv_2609_25843.satisfies_aeiEq_maxPlusNat`.
- `Papers.arxiv_2609_25843.InConvex`, `Papers.arxiv_2609_25843.inConvex_aeiVWord`,
  `Papers.arxiv_2609_25843.inConvex_count_le_two_and_unique_two`,
  `Papers.arxiv_2609_25843.count_wrapList`,
  `Papers.arxiv_2609_25843.inConvex_of_wrapList_absorb`.
- `Papers.arxiv_2609_25843.not_forall_derives_aeiEq_of_finite_maxPlusNat`,
  `Papers.arxiv_2609_25843.not_forall_derives_commAiAxioms_aeiEq_of_finite_maxPlusNat`.

## Source correspondence

- Source file: `SY.tex`, Section 8 (,
  lines 747–760): `\eqref{aei-terms}` (`aeiPTerm`, `aeiVTerm`, `aeiEq`,
  `satisfies_aeiEq_maxPlusNat`) and `\eqref{AEI-independent}`
  (`not_forall_derives_aeiEq_of_finite_maxPlusNat`,
  `not_forall_derives_commAiAxioms_aeiEq_of_finite_maxPlusNat`).

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Cyclic Indices, AEI Terms, and Validity in `MaxPlusNat` -/

section AEITerms

/-- Cyclic successor `(i + 1) mod n` on `Fin n` for `n ≥ 3`. -/
def cycSucc {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `cycSucc`. -/
theorem cycSucc_def {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycSucc hn i = ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n` for `n ≥ 3`. -/
def cycPred {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `cycPred`. -/
theorem cycPred_def {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycPred hn i = ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl

private lemma cycSucc_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycSucc hn i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  dsimp [cycSucc]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.1 + 1 = n by omega, Nat.mod_self]

private lemma cycPred_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycPred hn i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  dsimp [cycPred]; split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycPred_cycSucc {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycPred hn (cycSucc hn i) = i := by
  apply Fin.ext; rw [cycPred_val, cycSucc_val]
  have := i.2
  by_cases h : i.1 + 1 < n <;> simp [h]; omega

private lemma cycSucc_cycPred {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycSucc hn (cycPred hn i) = i := by
  apply Fin.ext; rw [cycSucc_val, cycPred_val]
  have := i.2
  by_cases h : i.1 = 0
  · simp [h]; omega
  · simp [h]; split_ifs <;> omega

private lemma cycSucc_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycSucc hn i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cycSucc_val] at hv
  have := i.2; split_ifs at hv <;> omega

private lemma cycPred_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycPred hn i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cycPred_val] at hv
  have := i.2; split_ifs at hv <;> omega

private lemma cycPred_ne_cycSucc {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycPred hn i ≠ cycSucc hn i := by
  intro h; have hv := congrArg Fin.val h; rw [cycPred_val, cycSucc_val] at hv
  have := i.2; split_ifs at hv <;> omega

private def cycPredEquiv {n : ℕ} (hn : 3 ≤ n) : Fin n ≃ Fin n where
  toFun := cycPred hn
  invFun := cycSucc hn
  left_inv := cycSucc_cycPred hn
  right_inv := cycPred_cycSucc hn

/-- Nonempty semigroup word `x₀ ⋯ x_{n-1}` over `Fin n` for `n ≥ 3`. -/
def aeiPWord (n : ℕ) (hn : 3 ≤ n) : FreeSemigroup (Fin n) :=
  FreeSemigroup.ofList (List.finRange n)
    (List.length_pos_iff_ne_nil.mp (by rw [List.length_finRange]; omega))

/-- Definitional unfolding of `aeiPWord`. -/
theorem aeiPWord_def (n : ℕ) (hn : 3 ≤ n) :
    aeiPWord n hn = FreeSemigroup.ofList (List.finRange n)
      (List.length_pos_iff_ne_nil.mp (by rw [List.length_finRange]; omega)) := rfl

/-- Product term `x₀ ⋯ x_{n-1}` over `Fin n` for `n ≥ 3`. -/
def aeiPTerm (n : ℕ) (hn : 3 ≤ n) : addIdempSemiring.Term (Fin n) :=
  (aeiPWord n hn).toTerm

/-- Definitional unfolding of `aeiPTerm`. -/
theorem aeiPTerm_def (n : ℕ) (hn : 3 ≤ n) :
    aeiPTerm n hn = (aeiPWord n hn).toTerm := rfl

/-- Ordered list of indices in `Fin n` distinct from `i` and `cycSucc hn i` (`n ≥ 3`). -/
def aeiRestList (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j ↦ decide (j ≠ i ∧ j ≠ cycSucc hn i))

/-- Definitional unfolding of `aeiRestList`. -/
theorem aeiRestList_def (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    aeiRestList n hn i =
      (List.finRange n).filter (fun j ↦ decide (j ≠ i ∧ j ≠ cycSucc hn i)) := rfl

/-- For `n ≥ 3`, `aeiRestList n hn i` is nonempty because it contains `cycPred hn i`. -/
theorem aeiRestList_ne_nil (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    aeiRestList n hn i ≠ [] := by
  intro h
  have hmem : cycPred hn i ∈ aeiRestList n hn i := by
    simp [aeiRestList, cycPred_ne_self hn i, cycPred_ne_cycSucc hn i]
  rw [h] at hmem; exact List.not_mem_nil hmem

/-- The `i`-th summand `x_i^2 ∏_{j ∉ {i, (i + 1) mod n}} x_j` of `aeiVTerm n hn`. -/
def aeiVSummand (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : addIdempSemiring.Term (Fin n) :=
  AddIdempSemiring.mulTerm (powPosTerm (.var i) 2)
    (FreeSemigroup.ofList (aeiRestList n hn i) (aeiRestList_ne_nil n hn i)).toTerm

/-- Definitional unfolding of `aeiVSummand`. -/
theorem aeiVSummand_def (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    aeiVSummand n hn i =
      AddIdempSemiring.mulTerm (powPosTerm (.var i) 2)
        (FreeSemigroup.ofList (aeiRestList n hn i) (aeiRestList_ne_nil n hn i)).toTerm := rfl

/-- Nonempty semigroup word `x_i^2 ∏_{j ∉ {i, (i + 1) mod n}} x_j` over `Fin n` (`n ≥ 3`). -/
def aeiVWord (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : FreeSemigroup (Fin n) :=
  (FreeSemigroup.of i * FreeSemigroup.of i) *
    FreeSemigroup.ofList (aeiRestList n hn i) (aeiRestList_ne_nil n hn i)

/-- Definitional unfolding of `aeiVWord`. -/
theorem aeiVWord_def (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    aeiVWord n hn i =
      (FreeSemigroup.of i * FreeSemigroup.of i) *
        FreeSemigroup.ofList (aeiRestList n hn i) (aeiRestList_ne_nil n hn i) := rfl

/-- Cyclic sum term `∑_{i : Fin n} x_i^2 ∏_{j ∉ {i, (i + 1) mod n}} x_j` over `Fin n` (`n ≥ 3`). -/
def aeiVTerm (n : ℕ) (hn : 3 ≤ n) : addIdempSemiring.Term (Fin n) :=
  AddIdempSemiring.termListSum ((List.finRange n).map (aeiVSummand n hn))
    (List.length_pos_iff_ne_nil.mp (by rw [List.length_map, List.length_finRange]; omega))

/-- Definitional unfolding of `aeiVTerm`. -/
theorem aeiVTerm_def (n : ℕ) (hn : 3 ≤ n) :
    aeiVTerm n hn =
      AddIdempSemiring.termListSum ((List.finRange n).map (aeiVSummand n hn))
        (List.length_pos_iff_ne_nil.mp
          (by rw [List.length_map, List.length_finRange]; omega)) := rfl

/-- The `n`-variable Aceto–Ésik–Ingólfsdóttir identity `v_n ≈ v_n + p_n` (`n ≥ 3`). -/
def aeiEq (n : ℕ) (hn : 3 ≤ n) : addIdempSemiring.FinEquation :=
  ⟨n, aeiVTerm n hn, AddIdempSemiring.addTerm (aeiVTerm n hn) (aeiPTerm n hn)⟩

/-- Definitional equality for `aeiEq`. -/
theorem aeiEq_def (n : ℕ) (hn : 3 ≤ n) :
    aeiEq n hn =
      ⟨n, aeiVTerm n hn, AddIdempSemiring.addTerm (aeiVTerm n hn) (aeiPTerm n hn)⟩ := rfl

/-- Exponent profile of `aeiVWord n hn i`: `2` at `i`, `0` at `cycSucc hn i`, and `1` elsewhere. -/
def wVec {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ℕ :=
  if j = i then 2 else if j = cycSucc hn i then 0 else 1

/-- Definitional unfolding of `wVec`. -/
theorem wVec_def {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    wVec hn i j = if j = i then 2 else if j = cycSucc hn i then 0 else 1 := rfl

private lemma wordSupport_aeiVSummand (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (aeiVSummand n hn i).wordSupport = {aeiVWord n hn i} := by
  change (AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var i) (.var i))
    (FreeSemigroup.ofList (aeiRestList n hn i) (aeiRestList_ne_nil n hn i)).toTerm).wordSupport = _
  ext w; simp [aeiVWord, AddIdempSemiring.mem_mulFinset, eq_comm]

private lemma wordSupport_termListSum {α : Type*} [DecidableEq α]
    (l : List (addIdempSemiring.Term α)) (hl : l ≠ []) :
    (AddIdempSemiring.termListSum l hl).wordSupport = l.toFinset.biUnion Term.wordSupport := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [AddIdempSemiring.termListSum_cons_cons, Term.wordSupport_addTerm,
        ih (List.cons_ne_nil b s)]
      simp [List.toFinset_cons]

/-- Distributive word support of `aeiVTerm n hn` is the image of `aeiVWord n hn`. -/
theorem wordSupport_aeiVTerm (n : ℕ) (hn : 3 ≤ n) :
    (aeiVTerm n hn).wordSupport = Finset.univ.image (aeiVWord n hn) := by
  rw [aeiVTerm_def, wordSupport_termListSum]
  ext w
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, (Finset.mem_singleton.mp (wordSupport_aeiVSummand n hn a ▸
    ha)).symm⟩, fun ⟨a, h⟩ ↦ ⟨aeiVSummand n hn a, ⟨a, rfl⟩, by simp [wordSupport_aeiVSummand, h]⟩⟩

private lemma commWordSupport_aeiVTerm (n : ℕ) (hn : 3 ≤ n) :
    commWordSupport (aeiVTerm n hn) =
      Finset.univ.image (fun i ↦ wordToCommWord (aeiVWord n hn i)) := by
  rw [commWordSupport_def, wordSupport_aeiVTerm, Finset.image_image]; rfl

/-- Every variable in `Fin n` occurs with multiplicity `1` in `aeiPWord n hn`. -/
theorem count_aeiPWord (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    (wordToCommWord (aeiPWord n hn)).count j = 1 := by
  simp only [CommWord.count_def, wordToCommWord_def, aeiPWord, FreeSemigroup.toList_ofList,
    Multiset.coe_count]
  exact List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)

/-- Multiplicity of variable `j` in `aeiVWord n hn i` equals `wVec hn i j`. -/
theorem count_aeiVWord (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) :
    (wordToCommWord (aeiVWord n hn i)).count j = wVec hn i j := by
  have hlist : (aeiVWord n hn i).toList = i :: i :: aeiRestList n hn i := by
    simp [aeiVWord, List.cons_append]
  have hc : (wordToCommWord (aeiVWord n hn i)).count j =
      (i :: i :: aeiRestList n hn i).count j := by
    simp only [CommWord.count_def, wordToCommWord_def, Multiset.coe_count, hlist]
  rw [hc, List.count_cons, List.count_cons]
  have hnodup : (aeiRestList n hn i).Nodup := (List.nodup_finRange n).filter _
  have hne : i ≠ cycSucc hn i := (cycSucc_ne_self hn i).symm
  by_cases hji : j = i
  · subst hji
    have hnot : j ∉ aeiRestList n hn j := by simp [aeiRestList]
    simp [List.count_eq_zero_of_not_mem hnot, wVec]
  · by_cases hjs : j = cycSucc hn i
    · have hnot : j ∉ aeiRestList n hn i := by simp [aeiRestList, hjs]
      subst hjs; simp [hne.symm, hne, List.count_eq_zero_of_not_mem hnot, wVec]
    · have hmem : j ∈ aeiRestList n hn i := by simp [aeiRestList, List.mem_finRange, hji, hjs]
      simp [hji, Ne.symm hji, hjs, List.count_eq_one_of_mem hnodup hmem, wVec]

private lemma wVec_rat {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (wVec hn i j : ℚ) =
      1 + (if i = j then 1 else 0) - (if i = cycPred hn j then 1 else 0) := by
  have hne : j ≠ cycPred hn j := (cycPred_ne_self hn j).symm
  by_cases hij : i = j
  · subst hij; dsimp [wVec]; simp [hne]; norm_num
  · by_cases hip : i = cycPred hn j
    · subst hip
      have hs : cycSucc hn (cycPred hn j) = j := cycSucc_cycPred hn j
      dsimp [wVec]; simp [hne, hne.symm, hs]
    · have hs : j ≠ cycSucc hn i := fun h ↦ hip (by rw [h, cycPred_cycSucc])
      dsimp [wVec]; simp [hij, hip, Ne.symm hij, hs]

private lemma sum_mul_wVec {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℚ) (j : Fin n) :
    ∑ i : Fin n, c i * (wVec hn i j : ℚ) = (∑ i : Fin n, c i) + c j - c (cycPred hn j) := by
  simp_rw [wVec_rat hn]
  have hdist : ∀ i : Fin n,
      c i * (1 + (if i = j then (1 : ℚ) else 0) - (if i = cycPred hn j then (1 : ℚ) else 0)) =
        c i + (if i = j then c i else 0) - (if i = cycPred hn j then c i else 0) := fun i ↦ by
    split_ifs <;> ring
  simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp

private lemma val_eval_aeiPWord (n : ℕ) (hn : 3 ≤ n) (v : Fin n → MaxPlusNat) :
    ((wordToCommWord (aeiPWord n hn)).eval v).val = ∑ j : Fin n, (v j).val := by
  rw [MaxPlusNat.val_eval_commWord_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [count_aeiPWord, one_mul]

private lemma val_eval_aeiVWord_rat (n : ℕ) (hn : 3 ≤ n) (v : Fin n → MaxPlusNat) (i : Fin n) :
    (((wordToCommWord (aeiVWord n hn i)).eval v).val : ℚ) =
      (∑ j : Fin n, ((v j).val : ℚ)) + ((v i).val : ℚ) - ((v (cycSucc hn i)).val : ℚ) := by
  rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast
  have hw : ∀ j : Fin n,
      (((wordToCommWord (aeiVWord n hn i)).count j : ℚ) * ((v j).val : ℚ)) =
        ((v j).val : ℚ) + (if j = i then ((v j).val : ℚ) else 0) -
          (if j = cycSucc hn i then ((v j).val : ℚ) else 0) := fun j ↦ by
    rw [count_aeiVWord]; dsimp [wVec]
    have hne : i ≠ cycSucc hn i := (cycSucc_ne_self hn i).symm
    by_cases h1 : j = i
    · subst h1; simp [hne]; ring
    · by_cases h2 : j = cycSucc hn i
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hw, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp

/-- For every `n ≥ 3`, the max-plus semiring `MaxPlusNat` satisfies `aeiEq n hn`. -/
theorem satisfies_aeiEq_maxPlusNat (n : ℕ) (hn : 3 ≤ n) :
    SatisfiesEquation MaxPlusNat (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
  change SatisfiesEquation MaxPlusNat (aeiVTerm n hn)
    (AddIdempSemiring.addTerm (aeiVTerm n hn) (aeiPTerm n hn))
  intro v
  rw [AddIdempSemiring.realize_addTerm, eq_comm, add_comm,
    ← AddIdempSemiring.natLE_iff, MaxPlusNat.natLE_iff, aeiPTerm_def,
    FreeSemigroup.realize_toTerm, ← eval_wordToCommWord,
    realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
  have hmax : ∃ i : Fin n,
      ((wordToCommWord (aeiPWord n hn)).eval v).val ≤
        ((wordToCommWord (aeiVWord n hn i)).eval v).val := by
    by_contra hnone; push Not at hnone
    have hsum_lt : ∑ i : Fin n, (((wordToCommWord (aeiVWord n hn i)).eval v).val : ℚ) <
        ∑ _i : Fin n, (((wordToCommWord (aeiPWord n hn)).eval v).val : ℚ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ by
        exact_mod_cast hnone i
    simp_rw [val_eval_aeiVWord_rat n hn v, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      val_eval_aeiPWord n hn] at hsum_lt
    have hcyc : ∑ i : Fin n, ((v (cycSucc hn i)).val : ℚ) = ∑ i : Fin n, ((v i).val : ℚ) :=
      Equiv.sum_comp (cycPredEquiv hn).symm (fun i ↦ ((v i).val : ℚ))
    rw [hcyc] at hsum_lt; push_cast at hsum_lt; linarith
  obtain ⟨i, hi⟩ := hmax
  exact hi.trans <| Finset.le_sup' (fun w ↦ (w.eval v).val)
    (commWordSupport_aeiVTerm n hn ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))

end AEITerms

/-! ### Convex-Hull Extremality and Equational Independence -/

section ConvexExtremalityAndIndependence

/-- Predicate asserting that an exponent vector `γ : Fin n → ℕ` is coordinatewise bounded above by
a `ℚ`-convex combination of the vectors `wVec hn i` (`i : Fin n`). -/
def InConvex {n : ℕ} (hn : 3 ≤ n) (γ : Fin n → ℕ) : Prop :=
  ∃ lam : Fin n → ℚ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
    ∀ j, (γ j : ℚ) ≤ ∑ i, lam i * (wVec hn i j : ℚ)

/-- Definitional equality for `InConvex`. -/
theorem inConvex_def {n : ℕ} (hn : 3 ≤ n) (γ : Fin n → ℕ) :
    InConvex hn γ =
      (∃ lam : Fin n → ℚ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        ∀ j, (γ j : ℚ) ≤ ∑ i, lam i * (wVec hn i j : ℚ)) := rfl

/-- Equivalence characterization for `InConvex`. -/
@[simp, grind =] theorem inConvex_iff {n : ℕ} {hn : 3 ≤ n} {γ : Fin n → ℕ} :
    InConvex hn γ ↔
      ∃ lam : Fin n → ℚ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        ∀ j, (γ j : ℚ) ≤ ∑ i, lam i * (wVec hn i j : ℚ) := Iff.rfl

/-- Every summand word `aeiVWord n hn i` has exponent vector satisfying `InConvex hn`. -/
theorem inConvex_aeiVWord (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    InConvex hn (wordToCommWord (aeiVWord n hn i)).count :=
  ⟨fun k ↦ if k = i then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    by simp, fun j ↦ by simp [count_aeiVWord]⟩

private lemma sum_wVec {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ∑ j : Fin n, wVec hn i j = n := by
  have hrat : (∑ j : Fin n, (wVec hn i j : ℚ)) = (n : ℚ) := by
    have h1 : ∀ j : Fin n, (wVec hn i j : ℚ) =
        1 + (if j = i then 1 else 0) - (if j = cycSucc hn i then 1 else 0) := fun j ↦ by
      have hne : i ≠ cycSucc hn i := (cycSucc_ne_self hn i).symm
      dsimp [wVec]; by_cases h1 : j = i
      · subst h1; simp [hne]; norm_num
      · by_cases h2 : j = cycSucc hn i
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; simp
  exact_mod_cast hrat

private lemma inConvex_sum_le {n : ℕ} (hn : 3 ≤ n) {γ : Fin n → ℕ} (hγ : InConvex hn γ) :
    ∑ j : Fin n, γ j ≤ n := by
  rcases hγ with ⟨lam, _, hsum1, hle⟩
  have hrat : (∑ j : Fin n, (γ j : ℚ)) ≤ (n : ℚ) := by
    calc
      ∑ j : Fin n, (γ j : ℚ) ≤ ∑ j : Fin n, ∑ i : Fin n, lam i * (wVec hn i j : ℚ) :=
        Finset.sum_le_sum fun j _ ↦ hle j
      _ = ∑ i : Fin n, lam i * ∑ j : Fin n, (wVec hn i j : ℚ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, lam i * (n : ℚ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hs : (∑ j : Fin n, (wVec hn i j : ℚ)) = (n : ℚ) := by exact_mod_cast sum_wVec hn i
          rw [hs]
      _ = (n : ℚ) := by rw [← Finset.sum_mul, hsum1, one_mul]
  exact_mod_cast hrat

/-- Every exponent vector `γ` satisfying `InConvex hn γ` has all entries at most `2` and at most
one entry equal to `2`. -/
theorem inConvex_count_le_two_and_unique_two {n : ℕ} (hn : 3 ≤ n) {γ : Fin n → ℕ}
    (hγ : InConvex hn γ) :
    (∀ j, γ j ≤ 2) ∧ (∀ x y : Fin n, x ≠ y → ¬ (2 ≤ γ x ∧ 2 ≤ γ y)) := by
  rcases hγ with ⟨lam, h0, hsum1, hle⟩
  constructor
  · intro j
    have hj : (γ j : ℚ) ≤ 2 := by
      calc
        (γ j : ℚ) ≤ ∑ i : Fin n, lam i * (wVec hn i j : ℚ) := hle j
        _ ≤ ∑ i : Fin n, lam i * 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (h0 i)
          dsimp [wVec]; split_ifs <;> norm_num
        _ = 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
    exact_mod_cast hj
  · intro x y hxy ⟨hx, hy⟩
    have hsum_le : ∀ i : Fin n, (wVec hn i x : ℚ) + (wVec hn i y : ℚ) ≤ 3 := fun i ↦ by
      have hx2 : wVec hn i x ≤ 2 := by dsimp [wVec]; split_ifs <;> omega
      have hy2 : wVec hn i y ≤ 2 := by dsimp [wVec]; split_ifs <;> omega
      have hne : ¬ (wVec hn i x = 2 ∧ wVec hn i y = 2) := by
        rintro ⟨h1, h2⟩
        dsimp [wVec] at h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> simp_all
      have hs : wVec hn i x + wVec hn i y ≤ 3 := by omega
      exact_mod_cast hs
    have hrat : (4 : ℚ) ≤ (γ x : ℚ) + (γ y : ℚ) := by
      have hx' : (2 : ℚ) ≤ (γ x : ℚ) := by exact_mod_cast hx
      have hy' : (2 : ℚ) ≤ (γ y : ℚ) := by exact_mod_cast hy
      linarith
    have hle4 : (γ x : ℚ) + (γ y : ℚ) ≤ 3 := by
      calc
        (γ x : ℚ) + (γ y : ℚ) ≤
            (∑ i : Fin n, lam i * (wVec hn i x : ℚ)) +
              (∑ i : Fin n, lam i * (wVec hn i y : ℚ)) := add_le_add (hle x) (hle y)
        _ = ∑ i : Fin n, lam i * ((wVec hn i x : ℚ) + (wVec hn i y : ℚ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin n, lam i * 3 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsum_le i) (h0 i)
        _ = 3 := by rw [← Finset.sum_mul, hsum1, one_mul]
    linarith

private lemma inConvex_sum_eq_iff {n : ℕ} (hn : 3 ≤ n) {γ : Fin n → ℕ}
    (hγ : InConvex hn γ) (hsum : ∑ j : Fin n, γ j = n) :
    γ = (fun _ ↦ 1) ∨ ∃ k : Fin n, γ = wVec hn k := by
  rcases hγ with ⟨lam, h0, hsum1, hle⟩
  have heq : ∀ j : Fin n, (γ j : ℚ) = ∑ i : Fin n, lam i * (wVec hn i j : ℚ) := by
    have hsum_eq : ∑ j : Fin n, (∑ i : Fin n, lam i * (wVec hn i j : ℚ) - (γ j : ℚ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin n, ∑ i : Fin n, lam i * (wVec hn i j : ℚ) = (n : ℚ) := by
        calc
          ∑ j : Fin n, ∑ i : Fin n, lam i * (wVec hn i j : ℚ) =
              ∑ i : Fin n, lam i * ∑ j : Fin n, (wVec hn i j : ℚ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          _ = ∑ i : Fin n, lam i * (n : ℚ) := Finset.sum_congr rfl fun i _ ↦ by
            have hs : (∑ j : Fin n, (wVec hn i j : ℚ)) = (n : ℚ) := by exact_mod_cast sum_wVec hn i
            rw [hs]
          _ = (n : ℚ) := by rw [← Finset.sum_mul, hsum1, one_mul]
      have hs2 : ∑ j : Fin n, (γ j : ℚ) = (n : ℚ) := by exact_mod_cast hsum
      rw [hs1, hs2, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (∑ i : Fin n, lam i * (wVec hn i j : ℚ) - (γ j : ℚ)) := fun j _ ↦
      sub_nonneg.mpr (hle j)
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq j (Finset.mem_univ j)
    linarith
  have heq' : ∀ j : Fin n, (γ j : ℚ) = 1 + lam j - lam (cycPred hn j) := fun j ↦ by
    rw [heq j, sum_mul_wVec hn lam j, hsum1]
  by_cases hex : ∃ k : Fin n, lam k = 1
  · obtain ⟨k, hk⟩ := hex
    right; refine ⟨k, funext fun j ↦ ?_⟩
    have hlam0 : ∀ i : Fin n, i ≠ k → lam i = 0 := fun i hik ↦ by
      have hsub : ∑ i ∈ (Finset.univ.erase k : Finset (Fin n)), lam i = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k)
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ h0 a)).mp hsub i
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    have hq : (γ j : ℚ) = (wVec hn k j : ℚ) := by
      rw [heq j, Finset.sum_eq_single k]
      · rw [hk, one_mul]
      · intro i _ hik; rw [hlam0 i hik, zero_mul]
      · intro hk'; exact (hk' (Finset.mem_univ k)).elim
    exact_mod_cast hq
  · push Not at hex
    have hle1 : ∀ j : Fin n, lam j < 1 := fun j ↦ by
      have hlam_le1 : lam j ≤ 1 := by
        rw [← hsum1]
        exact Finset.single_le_sum (fun i _ ↦ h0 i) (Finset.mem_univ j)
      exact lt_of_le_of_ne hlam_le1 (hex j)
    have hγ1 : ∀ j : Fin n, γ j = 1 := fun j ↦ by
      have hj := heq' j
      have h1 : (0 : ℚ) < (γ j : ℚ) := by
        have hlo : (0 : ℚ) ≤ lam j := h0 j
        have hhi : lam (cycPred hn j) < 1 := hle1 _
        linarith
      have h2 : (γ j : ℚ) < 2 := by
        have hhi : lam j < 1 := hle1 j
        have hlo : (0 : ℚ) ≤ lam (cycPred hn j) := h0 _
        linarith
      have hnat1 : 0 < γ j := by exact_mod_cast h1
      have hnat2 : γ j < 2 := by exact_mod_cast h2
      omega
    left; exact funext hγ1

private lemma cycSucc_iterate_zero {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k < n) :
    ((cycSucc hn)^[k] ⟨0, by omega⟩).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', cycSucc_val, ih (by omega)]; simp [hk]

private lemma const_of_eq_cycPred {n : ℕ} (hn : 3 ≤ n) {R : Type*} (f : Fin n → R)
    (hf : ∀ j : Fin n, f j = f (cycPred hn j)) (j : Fin n) : f j = f ⟨0, by omega⟩ := by
  have hstep : ∀ k : ℕ, ∀ i : Fin n, f i = f ((cycSucc hn)^[k] i) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro i; rw [Function.iterate_succ_apply]
      have h2 := hf (cycSucc hn i); rw [cycPred_cycSucc] at h2
      exact h2.symm.trans (ih (cycSucc hn i))
  have hj : (cycSucc hn)^[j.1] ⟨0, by omega⟩ = j := Fin.ext (cycSucc_iterate_zero hn j.1 j.2)
  rw [← hj, ← hstep j.1 ⟨0, by omega⟩]

private lemma wVec_linearIndependent {n : ℕ} (hn : 3 ≤ n) :
    LinearIndependent ℚ (fun i j : Fin n ↦ (wVec hn i j : ℚ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hdiff : ∀ j : Fin n, (∑ i : Fin n, c i) + c j - c (cycPred hn j) = 0 := fun j ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      sum_mul_wVec hn c j] using congrFun hc j
  have hsum0 : ∑ i : Fin n, c i = 0 := by
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun j _ ↦ hdiff j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    have hcyc : ∑ j : Fin n, c (cycPred hn j) = ∑ j : Fin n, c j :=
      Equiv.sum_comp (cycPredEquiv hn) c
    rw [hcyc] at htot
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp (show (n : ℚ) * (∑ i : Fin n, c i) = 0 by linarith)).resolve_left hn0
  have hconst : ∀ j : Fin n, c j = c (cycPred hn j) := fun j ↦ by
    have hj := hdiff j; rw [hsum0, zero_add] at hj; linarith
  have hAllEq : ∀ j : Fin n, c j = c ⟨0, by omega⟩ := const_of_eq_cycPred hn c hconst
  have hc0 : c ⟨0, by omega⟩ = 0 := by
    have hs := hsum0
    have hrew : ∑ i : Fin n, c i = (n : ℚ) * c ⟨0, by omega⟩ :=
      (Finset.sum_congr rfl fun i _ ↦ hAllEq i).trans (by simp)
    rw [hrew] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro i; rw [hAllEq i, hc0]

private lemma one_inConvex_imp_forall_wVec {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n → ℕ))
    (hS : ∀ γ ∈ S, InConvex hn γ ∧ γ ≠ fun _ ↦ 1)
    (mu : (Fin n → ℕ) → ℚ) (hmu0 : ∀ γ ∈ S, 0 ≤ mu γ) (hmu1 : ∑ γ ∈ S, mu γ = 1)
    (hbd : ∀ j : Fin n, (1 : ℚ) ≤ ∑ γ ∈ S, mu γ * (γ j : ℚ)) :
    ∀ k : Fin n, wVec hn k ∈ S := by
  have hsum_le : ∀ γ ∈ S, ∑ j : Fin n, (γ j : ℚ) ≤ n := fun γ hγ ↦ by
    exact_mod_cast inConvex_sum_le hn (hS γ hγ).1
  have hsum_n : ∀ γ ∈ S, 0 < mu γ → ∑ j : Fin n, γ j = n := fun γ hγ hpos ↦ by
    by_contra hne
    have hlt : (∑ j : Fin n, (γ j : ℚ)) < (n : ℚ) :=
      lt_of_le_of_ne (hsum_le γ hγ) (by exact_mod_cast hne)
    have htot : (n : ℚ) < (n : ℚ) := by
      calc
        (n : ℚ) = ∑ j : Fin n, (1 : ℚ) := by simp
        _ ≤ ∑ j : Fin n, ∑ γ' ∈ S, mu γ' * (γ' j : ℚ) := Finset.sum_le_sum fun j _ ↦ hbd j
        _ = ∑ γ' ∈ S, mu γ' * ∑ j : Fin n, (γ' j : ℚ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ' _ ↦ ?_; rw [Finset.mul_sum]
        _ < ∑ γ' ∈ S, mu γ' * (n : ℚ) :=
          Finset.sum_lt_sum (fun γ' hγ' ↦ mul_le_mul_of_nonneg_left (hsum_le γ' hγ')
            (hmu0 γ' hγ')) ⟨γ, hγ, mul_lt_mul_of_pos_left hlt hpos⟩
        _ = (n : ℚ) := by rw [← Finset.sum_mul, hmu1, one_mul]
    exact lt_irrefl _ htot
  have hcoeff : ∀ γ ∈ S, 0 < mu γ → ∃ k : Fin n, γ = wVec hn k := fun γ hγ hpos ↦
    (inConvex_sum_eq_iff hn (hS γ hγ).1 (hsum_n γ hγ hpos)).resolve_left (hS γ hγ).2
  have heq_j : ∀ j : Fin n, ∑ γ ∈ S, mu γ * (γ j : ℚ) = 1 := fun j ↦ by
    by_contra hne
    have hgt : (1 : ℚ) < ∑ γ ∈ S, mu γ * (γ j : ℚ) := lt_of_le_of_ne (hbd j) (Ne.symm hne)
    have htot : (n : ℚ) < (n : ℚ) := by
      calc
        (n : ℚ) = (1 : ℚ) + ∑ j' ∈ (Finset.univ.erase j : Finset (Fin n)), (1 : ℚ) := by
          have := Finset.add_sum_erase Finset.univ (fun _ : Fin n ↦ (1 : ℚ)) (Finset.mem_univ j)
          linarith [show ∑ _i : Fin n, (1 : ℚ) = (n : ℚ) by simp]
        _ < (∑ γ ∈ S, mu γ * (γ j : ℚ)) +
            ∑ j' ∈ (Finset.univ.erase j : Finset (Fin n)), ∑ γ ∈ S, mu γ * (γ j' : ℚ) :=
          add_lt_add_of_lt_of_le hgt (Finset.sum_le_sum fun j' _ ↦ hbd j')
        _ = ∑ j' : Fin n, ∑ γ ∈ S, mu γ * (γ j' : ℚ) :=
          Finset.add_sum_erase Finset.univ (fun j' ↦ ∑ γ ∈ S, mu γ * (γ j' : ℚ))
            (Finset.mem_univ j)
        _ = ∑ γ ∈ S, mu γ * ∑ j' : Fin n, (γ j' : ℚ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.mul_sum]
        _ ≤ ∑ γ ∈ S, mu γ * (n : ℚ) :=
          Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left (hsum_le γ hγ) (hmu0 γ hγ)
        _ = (n : ℚ) := by rw [← Finset.sum_mul, hmu1, one_mul]
    exact lt_irrefl _ htot
  classical
  let c : Fin n → ℚ := fun k ↦ if wVec hn k ∈ S then mu (wVec hn k) else 0
  have hinj : Function.Injective (wVec hn) := fun k₁ k₂ h ↦ by
    have hk := congrFun h k₁; dsimp [wVec] at hk; by_contra hne; split_ifs at hk <;> omega
  have hbij : ∀ g : (Fin n → ℕ) → ℚ, (∀ γ ∈ S, mu γ = 0 → g γ = 0) →
      ∑ k : Fin n, (if wVec hn k ∈ S then g (wVec hn k) else 0) = ∑ γ ∈ S, g γ := fun g hg0 ↦ by
    rw [← Finset.sum_filter]
    have h1 : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k ↦ wVec hn k ∈ S),
        g (wVec hn k) = ∑ γ ∈ S.filter (fun γ ↦ ∃ k, wVec hn k = γ), g γ := by
      refine Finset.sum_bij (fun k _ ↦ wVec hn k) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, k, rfl⟩
      · intro _ _ _ _ h; exact hinj h
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγS, k, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hγS⟩, rfl⟩
      · intro _ _; rfl
    refine h1.trans (Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnf ↦ ?_)
    by_cases h0 : mu γ = 0
    · exact hg0 γ hγ h0
    · obtain ⟨k, rfl⟩ := hcoeff γ hγ (lt_of_le_of_ne (hmu0 γ hγ) (Ne.symm h0))
      exact (hnf (Finset.mem_filter.mpr ⟨hγ, k, rfl⟩)).elim
  have hc_sum1 : ∑ k : Fin n, c k = 1 :=
    (hbij mu fun _ _ h0 ↦ h0).trans hmu1
  have hsum_c : ∀ j : Fin n, ∑ k : Fin n, c k * (wVec hn k j : ℚ) = 1 := fun j ↦ by
    have hmul : ∑ k : Fin n, c k * (wVec hn k j : ℚ) =
        ∑ k : Fin n, if wVec hn k ∈ S then mu (wVec hn k) * (wVec hn k j : ℚ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; split_ifs <;> ring
    exact hmul.trans <| (hbij (fun γ ↦ mu γ * (γ j : ℚ))
      (fun _ _ h0 ↦ by rw [h0, zero_mul])).trans (heq_j j)
  have hconst_c : ∀ j : Fin n, c j = c (cycPred hn j) := fun j ↦ by
    have hj := hsum_c j; rw [sum_mul_wVec hn c j, hc_sum1] at hj; linarith
  have hAllEq : ∀ j : Fin n, c j = c ⟨0, by omega⟩ := const_of_eq_cycPred hn c hconst_c
  have hc_pos : ∀ k : Fin n, 0 < c k := fun k ↦ by
    have htot : (n : ℚ) * c ⟨0, by omega⟩ = 1 := by
      calc
        (n : ℚ) * c ⟨0, by omega⟩ = ∑ _i : Fin n, c ⟨0, by omega⟩ := by simp
        _ = ∑ i : Fin n, c i := Finset.sum_congr rfl fun i _ ↦ (hAllEq i).symm
        _ = 1 := hc_sum1
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : c k = 1 / (n : ℚ) := by rw [hAllEq k]; field_simp [hn0]; linarith
    rw [hval]; exact div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < n))
  intro k; by_contra hnot
  exact (hc_pos k).ne' (by simp [c, hnot])

/-- Variable multiplicity of `j` in a wrapped word `FreeSemigroup.wrapList l u r`. -/
theorem count_wrapList {n : ℕ} (l : List (Fin n)) (u : FreeSemigroup (Fin n))
    (r : List (Fin n)) (j : Fin n) :
    (wordToCommWord (FreeSemigroup.wrapList l u r)).count j =
      l.count j + (wordToCommWord u).count j + r.count j := by
  simp only [CommWord.count_def, wordToCommWord_def, FreeSemigroup.toList_wrapList,
    Multiset.coe_count, List.count_append]

private lemma val_lift_wrapList {n : ℕ} (v : Fin n → MaxPlusNat)
    (l r : List (Fin n)) (a : FreeSemigroup (Fin n)) :
    (FreeSemigroup.lift v (FreeSemigroup.wrapList l a r)).val =
      (FreeSemigroup.lift v a).val +
        (l.map (fun j ↦ (v j).val)).sum + (r.map (fun j ↦ (v j).val)).sum := by
  have hcnt := count_wrapList l a r
  have hl : (FreeSemigroup.lift v (FreeSemigroup.wrapList l a r)).val =
      ∑ j : Fin n, ((wordToCommWord (FreeSemigroup.wrapList l a r)).count j) * (v j).val := by
    rw [← eval_wordToCommWord, MaxPlusNat.val_eval_commWord_fintype]
  have ha : (FreeSemigroup.lift v a).val =
      ∑ j : Fin n, ((wordToCommWord a).count j) * (v j).val := by
    rw [← eval_wordToCommWord, MaxPlusNat.val_eval_commWord_fintype]
  have hlist : ∀ xs : List (Fin n), (xs.map (fun j ↦ (v j).val)).sum =
      ∑ j : Fin n, xs.count j * (v j).val := fun xs ↦ by
    induction xs with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp_rw [List.count_cons, add_mul, Finset.sum_add_distrib]
      have hx : ∑ j : Fin n, (if (x == j) = true then 1 else 0) * (v j).val = (v x).val := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro j _ hj; simp [beq_iff_eq, hj.symm]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hx]; omega
  rw [hl, ha, hlist l, hlist r]
  simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
  omega

private lemma multiset_split_card {α : Type*} (s : Multiset α) {a b : ℕ}
    (hcard : s.card = a + b) :
    ∃ s₁ s₂ : Multiset α, s = s₁ + s₂ ∧ s₁.card = a ∧ s₂.card = b := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = a + b at hcard
  refine ⟨↑(l.take a), ↑(l.drop a),
    ((congrArg (fun x : List α ↦ (x : Multiset α))
      (List.take_append_drop a l)).symm).trans (Multiset.coe_add (l.take a) (l.drop a)),
    by simp [List.length_take]; omega, by simp [List.length_drop]; omega⟩

private lemma exists_multiset_of_mem_realize_lang {m n : ℕ} (t : addIdempSemiring.Term (Fin m))
    (σ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n)) {w : FreeSemigroup (Fin n)}
    (hw : w ∈ (t.realize σ).1) :
    ∃ (q0 : FreeSemigroup (Fin m)) (M : Fin m → Multiset (FreeSemigroup (Fin n))),
      q0 ∈ t.wordSupport ∧
      (∀ b : Fin m, (M b).card = (wordToCommWord q0).count b) ∧
      (∀ b : Fin m, ∀ y ∈ M b, y ∈ (σ b).1) ∧
      (∀ j : Fin n, (wordToCommWord w).count j =
        ∑ b : Fin m, ((M b).map (fun y ↦ (wordToCommWord y).count j)).sum) := by
  classical
  induction t using AddIdempSemiring.term_ind generalizing w with
  | var a =>
    refine ⟨FreeSemigroup.of a, fun b ↦ if b = a then {w} else 0, by simp, ?_, ?_, ?_⟩
    · intro b; by_cases hb : b = a <;> [subst hb; skip] <;> simp [*, Ne.symm]
    · intro b y hy; by_cases hb : b = a
      · subst hb; simp only [↓reduceIte, Multiset.mem_singleton] at hy; exact hy ▸ hw
      · simp [hb] at hy
    · intro j; rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (hw : w ∈ (t₁.realize σ).1 ∪ (t₂.realize σ).1) with h1 | h2
    · obtain ⟨q0, M, hq, hcard, hmem, hcnt⟩ := ih₁ h1
      exact ⟨q0, M, Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_left _ hq,
        hcard, hmem, hcnt⟩
    · obtain ⟨q0, M, hq, hcard, hmem, hcnt⟩ := ih₂ h2
      exact ⟨q0, M, Term.wordSupport_addTerm t₁ t₂ ▸ Finset.mem_union_right _ hq,
        hcard, hmem, hcnt⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases AddIdempSemiring.mem_mulFinset.mp
        (hw : w ∈ AddIdempSemiring.mulFinset (t₁.realize σ).1 (t₂.realize σ).1) with
      ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨q₁, M₁, hq₁, hcard₁, hmem₁, hcnt₁⟩ := ih₁ hw₁
    obtain ⟨q₂, M₂, hq₂, hcard₂, hmem₂, hcnt₂⟩ := ih₂ hw₂
    refine ⟨q₁ * q₂, fun b ↦ M₁ b + M₂ b,
      Term.wordSupport_mulTerm t₁ t₂ ▸ AddIdempSemiring.mem_mulFinset.mpr ⟨q₁, hq₁, q₂, hq₂, rfl⟩,
      fun b ↦ by rw [Multiset.card_add, wordToCommWord_mul, CommWord.count_mul, hcard₁ b, hcard₂ b],
      fun b y hy ↦ (Multiset.mem_add.mp hy).elim (hmem₁ b y) (hmem₂ b y), fun j ↦ ?_⟩
    rw [wordToCommWord_mul, CommWord.count_mul, hcnt₁ j, hcnt₂ j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Multiset.map_add, Multiset.sum_add]

private lemma mem_realize_lang_of_multiset {m n : ℕ} (t : addIdempSemiring.Term (Fin m))
    (σ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n)) {q0 : FreeSemigroup (Fin m)}
    (hq : q0 ∈ t.wordSupport) (M : Fin m → Multiset (FreeSemigroup (Fin n)))
    (hcard : ∀ b : Fin m, (M b).card = (wordToCommWord q0).count b)
    (hmem : ∀ b : Fin m, ∀ y ∈ M b, y ∈ (σ b).1) :
    ∃ u ∈ (t.realize σ).1,
      ∀ j : Fin n, (wordToCommWord u).count j =
        ∑ b : Fin m, ((M b).map (fun y ↦ (wordToCommWord y).count j)).sum := by
  classical
  induction t using AddIdempSemiring.term_ind generalizing q0 M with
  | var a =>
    rw [Term.wordSupport_var, Finset.mem_singleton] at hq; subst hq
    obtain ⟨y, hy_eq⟩ := Multiset.card_eq_one.mp (by simpa using hcard a)
    have hy_sig : y ∈ (σ a).1 := hmem a y (hy_eq ▸ Multiset.mem_singleton_self y)
    have h0 : ∀ b : Fin m, b ≠ a → M b = 0 := fun b hba ↦
      Multiset.card_eq_zero.mp (by simpa [CommWord.count_of, hba.symm] using hcard b)
    refine ⟨y, hy_sig, fun j ↦ ?_⟩
    rw [Finset.sum_eq_single a]
    · rw [hy_eq]; simp
    · intro b _ hba; rw [h0 b hba]; simp
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (Term.wordSupport_addTerm t₁ t₂ ▸ hq) with h1 | h2
    · obtain ⟨u, hu, hcnt⟩ := ih₁ h1 M hcard hmem; exact ⟨u, Finset.mem_union_left _ hu, hcnt⟩
    · obtain ⟨u, hu, hcnt⟩ := ih₂ h2 M hcard hmem; exact ⟨u, Finset.mem_union_right _ hu, hcnt⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases AddIdempSemiring.mem_mulFinset.mp (Term.wordSupport_mulTerm t₁ t₂ ▸ hq) with
      ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    have hsplit : ∀ b : Fin m, ∃ M₁ M₂ : Multiset (FreeSemigroup (Fin n)),
        M b = M₁ + M₂ ∧ M₁.card = (wordToCommWord q₁).count b ∧
          M₂.card = (wordToCommWord q₂).count b := fun b ↦
      multiset_split_card (M b) (by simpa [wordToCommWord_mul] using hcard b)
    choose M₁ M₂ hM_eq hM₁ hM₂ using hsplit
    obtain ⟨u₁, hu₁, hcnt₁⟩ := ih₁ hq₁ M₁ hM₁ fun b y hy ↦
      hmem b y ((hM_eq b).symm ▸ Multiset.mem_add.mpr (Or.inl hy))
    obtain ⟨u₂, hu₂, hcnt₂⟩ := ih₂ hq₂ M₂ hM₂ fun b y hy ↦
      hmem b y ((hM_eq b).symm ▸ Multiset.mem_add.mpr (Or.inr hy))
    refine ⟨u₁ * u₂, AddIdempSemiring.mem_mulFinset.mpr ⟨u₁, hu₁, u₂, hu₂, rfl⟩, fun j ↦ ?_⟩
    rw [wordToCommWord_mul, CommWord.count_mul, hcnt₁ j, hcnt₂ j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hM_eq b, Multiset.map_add, Multiset.sum_add]

/-- Preservation of `InConvex hn` across a wrapped language-substitution step of any equation
`t₁ ≈ t₂` valid in `MaxPlusNat`. -/
theorem inConvex_of_wrapList_absorb {n m : ℕ} (hn : 3 ≤ n)
    {t₁ t₂ : addIdempSemiring.Term (Fin m)} (hsat : SatisfiesEquation MaxPlusNat t₁ t₂)
    (σ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n)) (l r : List (Fin n))
    (hprem : ∀ u ∈ (t₂.realize σ).1,
      InConvex hn (wordToCommWord (FreeSemigroup.wrapList l u r)).count)
    {w : FreeSemigroup (Fin n)} (hw : w ∈ (t₁.realize σ).1) :
    InConvex hn (wordToCommWord (FreeSemigroup.wrapList l w r)).count := by
  have hmax : SatisfiesEquation MaxPlusNat (aeiVTerm n hn)
      (AddIdempSemiring.addTerm (aeiVTerm n hn)
        (wordToCommWord (FreeSemigroup.wrapList l w r)).toTerm) := by
    intro v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff, MaxPlusNat.natLE_iff, eval_wordToCommWord]
    have hpre_le : ∀ u ∈ (t₂.realize σ).1,
        (FreeSemigroup.lift v (FreeSemigroup.wrapList l u r)).val ≤
          ((aeiVTerm n hn).realize v).val := fun u hu ↦ by
      rcases hprem u hu with ⟨lam, h0, h1, hle⟩
      have hcomm : ∀ b, 0 ≤ lam b → lam b * ((wordToCommWord (aeiVWord n hn b)).eval v).val ≤
          lam b * ((aeiVTerm n hn).realize v).val := fun b hb ↦ by
        have hle_b : ((wordToCommWord (aeiVWord n hn b)).eval v).val ≤
            ((aeiVTerm n hn).realize v).val := by
          rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
          exact Finset.le_sup' (fun z ↦ (z.eval v).val)
            (commWordSupport_aeiVTerm n hn ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle_b) hb
      have hrat : ((FreeSemigroup.lift v (FreeSemigroup.wrapList l u r)).val : ℚ) ≤
          (((aeiVTerm n hn).realize v).val : ℚ) := by
        rw [← eval_wordToCommWord, MaxPlusNat.val_eval_commWord_fintype]; push_cast
        calc
          ∑ j : Fin n, ((wordToCommWord (FreeSemigroup.wrapList l u r)).count j : ℚ) *
              ((v j).val : ℚ) ≤
              ∑ j : Fin n, (∑ i : Fin n, lam i * (wVec hn i j : ℚ)) * ((v j).val : ℚ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (Nat.cast_nonneg _)
          _ = ∑ i : Fin n, lam i *
              ∑ j : Fin n, (wVec hn i j : ℚ) * ((v j).val : ℚ) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          _ = ∑ i : Fin n, lam i * (((wordToCommWord (aeiVWord n hn i)).eval v).val : ℚ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast; simp_rw [count_aeiVWord n hn i]
          _ ≤ ∑ i : Fin n, lam i * (((aeiVTerm n hn).realize v).val : ℚ) :=
            Finset.sum_le_sum fun i _ ↦ hcomm i (h0 i)
          _ = (((aeiVTerm n hn).realize v).val : ℚ) := by rw [← Finset.sum_mul, h1, one_mul]
      exact_mod_cast hrat
    let v' : Fin m → MaxPlusNat :=
      fun b ↦ AddIdempSemiring.finsetSum (σ b).1 (σ b).2 (FreeSemigroup.lift v)
    have hw_le : (FreeSemigroup.lift v w).val ≤ (t₁.realize v').val := by
      have hle := AddIdempSemiring.natLE_finsetSum (t₁.realize σ).2 (FreeSemigroup.lift v) hw
      rw [← AddIdempSemiring.realize_finsetSum_lang] at hle
      exact MaxPlusNat.natLE_iff.mp hle
    have ht2_eq : (t₂.realize v').val =
        ((t₂.realize σ).1.sup' (t₂.realize σ).2 (fun u ↦ (FreeSemigroup.lift v u).val)) := by
      rw [AddIdempSemiring.realize_finsetSum_lang, MaxPlusNat.val_finsetSum]
    rw [hsat v', ht2_eq] at hw_le
    obtain ⟨u, hu, hu_le⟩ := Finset.exists_mem_eq_sup' (t₂.realize σ).2
      (fun u ↦ (FreeSemigroup.lift v u).val)
    have hle_u : (FreeSemigroup.lift v w).val ≤ (FreeSemigroup.lift v u).val := hw_le.trans hu_le.le
    calc
      (FreeSemigroup.lift v (FreeSemigroup.wrapList l w r)).val =
          (FreeSemigroup.lift v w).val + (l.map (fun j ↦ (v j).val)).sum +
            (r.map (fun j ↦ (v j).val)).sum := val_lift_wrapList v l r w
      _ ≤ (FreeSemigroup.lift v u).val + (l.map (fun j ↦ (v j).val)).sum +
            (r.map (fun j ↦ (v j).val)).sum := by omega
      _ = (FreeSemigroup.lift v (FreeSemigroup.wrapList l u r)).val :=
        (val_lift_wrapList v l r u).symm
      _ ≤ ((aeiVTerm n hn).realize v).val := hpre_le u hu
  obtain ⟨lam, h0, h1, hle⟩ := (satisfies_maxPlusNat_absorb_iff_convex (aeiVTerm n hn)
    (wordToCommWord (FreeSemigroup.wrapList l w r))).mp hmax
  have hinj : Function.Injective (fun i ↦ wordToCommWord (aeiVWord n hn i)) := fun i₁ i₂ h ↦ by
    have hc := congrFun (congrArg CommWord.count h) i₁
    rw [count_aeiVWord, count_aeiVWord] at hc
    dsimp [wVec] at hc; by_contra hne; split_ifs at hc <;> omega
  have hfilt : ∀ i : Fin n, ∑ z ∈ (commWordSupport (aeiVTerm n hn)).filter
      (fun z ↦ z = wordToCommWord (aeiVWord n hn i)), lam z =
      lam (wordToCommWord (aeiVWord n hn i)) := fun i ↦ by
    have hmem : wordToCommWord (aeiVWord n hn i) ∈ commWordSupport (aeiVTerm n hn) :=
      commWordSupport_aeiVTerm n hn ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.sum_eq_single (wordToCommWord (aeiVWord n hn i))]
    · intro z hz hne; exact (hne (Finset.mem_filter.mp hz).2).elim
    · intro hnf; exact (hnf (Finset.mem_filter.mpr ⟨hmem, rfl⟩)).elim
  refine ⟨fun i ↦ ∑ z ∈ (commWordSupport (aeiVTerm n hn)).filter
      (fun z ↦ z = wordToCommWord (aeiVWord n hn i)), lam z,
    fun i ↦ Finset.sum_nonneg fun z hz ↦ h0 z (Finset.filter_subset _ _ hz), ?_, fun j ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun i _ ↦ hfilt i, ← h1, commWordSupport_aeiVTerm,
      Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  · calc
      ((wordToCommWord (FreeSemigroup.wrapList l w r)).count j : ℚ) ≤
          ∑ z ∈ commWordSupport (aeiVTerm n hn), lam z * (z.count j : ℚ) := hle j
      _ = ∑ i : Fin n, lam (wordToCommWord (aeiVWord n hn i)) * (wVec hn i j : ℚ) := by
        rw [commWordSupport_aeiVTerm, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [count_aeiVWord]
      _ = ∑ i : Fin n, (∑ z ∈ (commWordSupport (aeiVTerm n hn)).filter
            (fun z ↦ z = wordToCommWord (aeiVWord n hn i)), lam z) * (wVec hn i j : ℚ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hfilt i]

private noncomputable def termOfFinsetWord {n : ℕ} (s : Finset (FreeSemigroup (Fin n)))
    (hs : s.Nonempty) : addIdempSemiring.Term (Fin n) :=
  AddIdempSemiring.termListSum ((s.toList).map FreeSemigroup.toTerm) (by
    simp only [ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]; exact hs.ne_empty)

private lemma wordSupport_termOfFinsetWord {n : ℕ} (s : Finset (FreeSemigroup (Fin n)))
    (hs : s.Nonempty) : (termOfFinsetWord s hs).wordSupport = s := by
  rw [termOfFinsetWord, wordSupport_termListSum]
  ext w
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
  refine ⟨?_, fun hw ↦ ⟨w.toTerm, ⟨w, hw, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
  rw [Term.wordSupport_toTerm, Finset.mem_singleton] at hw
  exact hw ▸ hu

private lemma commWordSupport_termOfFinsetWord {n : ℕ} (s : Finset (FreeSemigroup (Fin n)))
    (hs : s.Nonempty) :
    commWordSupport (termOfFinsetWord s hs) = s.image wordToCommWord := by
  rw [commWordSupport_def, wordSupport_termOfFinsetWord]

private lemma realize_termOfFinsetWord {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    {n : ℕ} (s : Finset (FreeSemigroup (Fin n))) (hs : s.Nonempty) (v : Fin n → S) :
    (termOfFinsetWord s hs).realize v = AddIdempSemiring.finsetSum s hs (FreeSemigroup.lift v) :=
  (AddIdempSemiring.realize_eq_finsetSum_wordSupport (termOfFinsetWord s hs) v).trans
    (AddIdempSemiring.finsetSum_congr _ _ (wordSupport_termOfFinsetWord s hs) fun _ _ ↦ rfl)

private lemma forall_wVec_mem_of_wrapList_absorb {n m : ℕ} (hn : 3 ≤ n)
    {t₁ t₂ : addIdempSemiring.Term (Fin m)} (hsat : SatisfiesEquation MaxPlusNat t₁ t₂)
    (σ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n)) (l r : List (Fin n))
    (hprem : ∀ u ∈ (t₂.realize σ).1,
      InConvex hn (wordToCommWord (FreeSemigroup.wrapList l u r)).count ∧
        (wordToCommWord (FreeSemigroup.wrapList l u r)).count ≠ fun _ ↦ 1)
    {w : FreeSemigroup (Fin n)} (hw : w ∈ (t₁.realize σ).1)
    (hw1 : (wordToCommWord (FreeSemigroup.wrapList l w r)).count = fun _ ↦ 1) :
    ∀ k : Fin n, wVec hn k ∈
      (t₂.realize σ).1.image (fun u ↦ (wordToCommWord (FreeSemigroup.wrapList l u r)).count) := by
  classical
  let sWrap : Finset (FreeSemigroup (Fin n)) :=
    (t₂.realize σ).1.image (fun u ↦ FreeSemigroup.wrapList l u r)
  have hsWrap : sWrap.Nonempty := (t₂.realize σ).2.image _
  let U : addIdempSemiring.Term (Fin n) := termOfFinsetWord sWrap hsWrap
  let q : CommWord (Fin n) := wordToCommWord (FreeSemigroup.wrapList l w r)
  have hU_sat : SatisfiesEquation MaxPlusNat U (AddIdempSemiring.addTerm U q.toTerm) := by
    intro v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff, MaxPlusNat.natLE_iff,
      realize_termOfFinsetWord sWrap hsWrap v, MaxPlusNat.val_finsetSum]
    let v' : Fin m → MaxPlusNat :=
      fun b ↦ AddIdempSemiring.finsetSum (σ b).1 (σ b).2 (FreeSemigroup.lift v)
    have hw_le : (FreeSemigroup.lift v w).val ≤ (t₁.realize v').val := by
      have hle := AddIdempSemiring.natLE_finsetSum (t₁.realize σ).2 (FreeSemigroup.lift v) hw
      rw [← AddIdempSemiring.realize_finsetSum_lang] at hle
      exact MaxPlusNat.natLE_iff.mp hle
    have ht2_eq : (t₂.realize v').val =
        ((t₂.realize σ).1.sup' (t₂.realize σ).2 (fun u ↦ (FreeSemigroup.lift v u).val)) := by
      rw [AddIdempSemiring.realize_finsetSum_lang, MaxPlusNat.val_finsetSum]
    rw [hsat v', ht2_eq] at hw_le
    obtain ⟨u, hu, hu_le⟩ := Finset.exists_mem_eq_sup' (t₂.realize σ).2
      (fun u ↦ (FreeSemigroup.lift v u).val)
    have hle_u : (FreeSemigroup.lift v w).val ≤ (FreeSemigroup.lift v u).val := hw_le.trans hu_le.le
    have hq_eq : (q.eval v).val = (FreeSemigroup.lift v (FreeSemigroup.wrapList l w r)).val := by
      rw [eval_wordToCommWord]
    have hu_mem : FreeSemigroup.wrapList l u r ∈ sWrap :=
      Finset.mem_image_of_mem (fun x ↦ FreeSemigroup.wrapList l x r) hu
    calc
      (q.eval v).val = (FreeSemigroup.lift v w).val +
          (l.map (fun j ↦ (v j).val)).sum + (r.map (fun j ↦ (v j).val)).sum := by
        rw [hq_eq, val_lift_wrapList]
      _ ≤ (FreeSemigroup.lift v u).val + (l.map (fun j ↦ (v j).val)).sum +
            (r.map (fun j ↦ (v j).val)).sum := by omega
      _ = (FreeSemigroup.lift v (FreeSemigroup.wrapList l u r)).val :=
        (val_lift_wrapList v l r u).symm
      _ ≤ sWrap.sup' hsWrap (fun x ↦ (FreeSemigroup.lift v x).val) :=
        Finset.le_sup' (fun x ↦ (FreeSemigroup.lift v x).val) hu_mem
  obtain ⟨lam, hlam0, hlam1, hlam_le⟩ := (satisfies_maxPlusNat_absorb_iff_convex U q).mp hU_sat
  let S : Finset (Fin n → ℕ) :=
    (t₂.realize σ).1.image (fun u ↦ (wordToCommWord (FreeSemigroup.wrapList l u r)).count)
  let mu : (Fin n → ℕ) → ℚ := fun γ ↦
    ∑ z ∈ (commWordSupport U).filter (fun z ↦ z.count = γ), lam z
  have hS : ∀ γ ∈ S, InConvex hn γ ∧ γ ≠ fun _ ↦ 1 := fun γ hγ ↦ by
    rcases Finset.mem_image.mp hγ with ⟨u, hu, rfl⟩; exact hprem u hu
  have hsupp_eq : commWordSupport U =
      (t₂.realize σ).1.image (fun u ↦ wordToCommWord (FreeSemigroup.wrapList l u r)) := by
    rw [commWordSupport_termOfFinsetWord sWrap hsWrap]; ext z; simp [sWrap]
  have hS_eq : S = (commWordSupport U).image CommWord.count := by
    rw [hsupp_eq, Finset.image_image]; rfl
  have hmu0 : ∀ γ ∈ S, 0 ≤ mu γ := fun γ _ ↦
    Finset.sum_nonneg fun z hz ↦ hlam0 z (Finset.filter_subset _ _ hz)
  have hmu1 : ∑ γ ∈ S, mu γ = 1 := by
    rw [hS_eq, ← hlam1]; dsimp only [mu]
    exact Finset.sum_fiberwise_of_maps_to (s := commWordSupport U)
      (t := (commWordSupport U).image CommWord.count) (g := CommWord.count)
      (fun z hz ↦ Finset.mem_image_of_mem _ hz) lam
  have hbd : ∀ j : Fin n, (1 : ℚ) ≤ ∑ γ ∈ S, mu γ * (γ j : ℚ) := fun j ↦ by
    have hq1 : (q.count j : ℚ) = 1 := by exact_mod_cast congrFun hw1 j
    calc
      (1 : ℚ) = (q.count j : ℚ) := hq1.symm
      _ ≤ ∑ z ∈ commWordSupport U, lam z * (z.count j : ℚ) := hlam_le j
      _ = ∑ γ ∈ S, ∑ z ∈ (commWordSupport U).filter (fun z ↦ z.count = γ),
            lam z * (z.count j : ℚ) := by
        rw [hS_eq]
        exact (Finset.sum_fiberwise_of_maps_to (s := commWordSupport U)
          (t := (commWordSupport U).image CommWord.count) (g := CommWord.count)
          (fun z hz ↦ Finset.mem_image_of_mem _ hz) (fun z ↦ lam z * (z.count j : ℚ))).symm
      _ = ∑ γ ∈ S, mu γ * (γ j : ℚ) := Finset.sum_congr rfl fun γ _ ↦
        (Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]).trans
          (Finset.sum_mul _ _ _).symm
  exact one_inConvex_imp_forall_wVec hn S hS mu hmu0 hmu1 hbd

private lemma one_le_count_head {n : ℕ} (w : FreeSemigroup (Fin n)) :
    1 ≤ (wordToCommWord w).count w.head := by
  simp only [CommWord.count_def, wordToCommWord_def, FreeSemigroup.toList_def, Multiset.coe_count,
    List.count_cons_self]
  omega

private lemma Kn_step_of_lt {n m : ℕ} (hn : 3 ≤ n) (hm : m < n)
    {t₁ t₂ : addIdempSemiring.Term (Fin m)} (hsat : SatisfiesEquation MaxPlusNat t₁ t₂)
    (σ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n)) (l r : List (Fin n))
    (hprem : ∀ u ∈ (t₂.realize σ).1,
      InConvex hn (wordToCommWord (FreeSemigroup.wrapList l u r)).count ∧
        (wordToCommWord (FreeSemigroup.wrapList l u r)).count ≠ fun _ ↦ 1)
    {w : FreeSemigroup (Fin n)} (hw : w ∈ (t₁.realize σ).1) :
    InConvex hn (wordToCommWord (FreeSemigroup.wrapList l w r)).count ∧
      (wordToCommWord (FreeSemigroup.wrapList l w r)).count ≠ fun _ ↦ 1 := by
  refine ⟨inConvex_of_wrapList_absorb hn hsat σ l r (fun u hu ↦ (hprem u hu).1) hw, fun h1 ↦ ?_⟩
  classical
  have hwVec : ∀ k : Fin n, wVec hn k ∈
      (t₂.realize σ).1.image (fun u ↦ (wordToCommWord (FreeSemigroup.wrapList l u r)).count) :=
    forall_wVec_mem_of_wrapList_absorb hn hsat σ l r hprem hw h1
  have hlr_nil : l = [] ∧ r = [] := by
    have hzero : ∀ j : Fin n, l.count j = 0 ∧ r.count j = 0 := fun j ↦ by
      rcases Finset.mem_image.mp (hwVec (cycPred hn j)) with ⟨u, _, hu⟩
      have hj := congrFun hu j; dsimp [wVec] at hj
      have hne : j ≠ cycPred hn j := (cycPred_ne_self hn j).symm
      have hs : cycSucc hn (cycPred hn j) = j := cycSucc_cycPred hn j
      simp only [hne, hs, ↓reduceIte] at hj; rw [count_wrapList] at hj; omega
    exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦
        (Nat.ne_of_gt (List.count_pos_iff.mpr hj)) (hzero j).1,
      List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦
        (Nat.ne_of_gt (List.count_pos_iff.mpr hj)) (hzero j).2⟩
  rcases hlr_nil with ⟨rfl, rfl⟩
  have hprem' : ∀ u ∈ (t₂.realize σ).1,
      InConvex hn (wordToCommWord u).count ∧ (wordToCommWord u).count ≠ fun _ ↦ 1 := by
    simpa [FreeSemigroup.wrapList_nil] using hprem
  have hw1 : (wordToCommWord w).count = fun _ ↦ 1 := by
    simpa [FreeSemigroup.wrapList_nil] using h1
  obtain ⟨q0, M, hq0, hM_card, hM_mem, hM_cnt⟩ := exists_multiset_of_mem_realize_lang t₁ σ hw
  let q := wordToCommWord q0
  have hq_mem : q ∈ commWordSupport t₁ :=
    commWordSupport_def t₁ ▸ Finset.mem_image_of_mem _ hq0
  have hz_bd : ∀ z ∈ commWordSupport t₂,
      (∀ b : Fin m, z.count b ≤ 2) ∧
        (∀ a b : Fin m, a ≠ b → ¬ (2 ≤ z.count a ∧ 2 ≤ z.count b)) := by
    intro z hz
    rcases Finset.mem_image.mp (commWordSupport_def t₂ ▸ hz) with ⟨z0, hz0, rfl⟩
    choose y hy using fun b : Fin m ↦ (σ b).2
    let Mz : Fin m → Multiset (FreeSemigroup (Fin n)) :=
      fun b ↦ Multiset.replicate ((wordToCommWord z0).count b) (y b)
    obtain ⟨u, hu, hu_cnt⟩ := mem_realize_lang_of_multiset t₂ σ hz0 Mz
      (fun b ↦ by simp [Mz]) (fun b x hx ↦ by
        simp only [Mz, Multiset.mem_replicate] at hx; exact hx.2 ▸ hy b)
    have hbd := inConvex_count_le_two_and_unique_two hn (hprem' u hu).1
    have hu_ge : ∀ (b : Fin m) (j : Fin n),
        (wordToCommWord z0).count b * (wordToCommWord (y b)).count j ≤
          (wordToCommWord u).count j := fun b j ↦ by
      rw [hu_cnt j]
      have hterm : ((Mz b).map (fun x ↦ (wordToCommWord x).count j)).sum =
          (wordToCommWord z0).count b * (wordToCommWord (y b)).count j := by simp [Mz]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun b' ↦ ((Mz b').map (fun x ↦ (wordToCommWord x).count j)).sum)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    constructor
    · intro b
      have hj := one_le_count_head (y b)
      have hle2 := hbd.1 (y b).head
      have hmul := hu_ge b (y b).head
      nlinarith
    · intro a b hab ⟨ha, hb⟩
      let ja : Fin n := (y a).head
      let jb : Fin n := (y b).head
      have hja : 1 ≤ (wordToCommWord (y a)).count ja := one_le_count_head (y a)
      have hjb : 1 ≤ (wordToCommWord (y b)).count jb := one_le_count_head (y b)
      by_cases hjab : ja = jb
      · have hsum2 : ((Mz a).map (fun x ↦ (wordToCommWord x).count ja)).sum +
            ((Mz b).map (fun x ↦ (wordToCommWord x).count ja)).sum ≤
            (wordToCommWord u).count ja := by
          rw [hu_cnt ja]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun b' ↦ ((Mz b').map (fun x ↦ (wordToCommWord x).count ja)).sum)
            (Finset.subset_univ ({a, b} : Finset _)) (fun _ _ _ ↦ Nat.zero_le _)
          rwa [Finset.sum_pair hab] at hle
        have ha_term : ((Mz a).map (fun x ↦ (wordToCommWord x).count ja)).sum =
            (wordToCommWord z0).count a * (wordToCommWord (y a)).count ja := by simp [Mz]
        have hb_term : ((Mz b).map (fun x ↦ (wordToCommWord x).count ja)).sum =
            (wordToCommWord z0).count b * (wordToCommWord (y b)).count ja := by simp [Mz]
        have hle2 := hbd.1 ja
        rw [← hjab] at hjb; nlinarith
      · exact hbd.2 ja jb hjab ⟨by nlinarith [hu_ge a ja], by nlinarith [hu_ge b jb]⟩
  have hq_abs : SatisfiesEquation MaxPlusNat t₂ (AddIdempSemiring.addTerm t₂ q.toTerm) := by
    intro v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, ← hsat v, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff, realize_eq_finsetSum_commWordSupport]
    exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty t₁) (CommWord.eval v) hq_mem
  obtain ⟨lam, hlam0, hlam1, hlam_le⟩ := (satisfies_maxPlusNat_absorb_iff_convex t₂ q).mp hq_abs
  by_cases hbig : ∃ b₀ : Fin m, 2 ≤ q.count b₀
  · obtain ⟨b₀, hb₀⟩ := hbig
    have hpos_z : ∀ z ∈ commWordSupport t₂, 0 < lam z → z.count b₀ = 2 := fun z hz hpos ↦ by
      by_contra hne
      have hle1 : (z.count b₀ : ℚ) ≤ 1 := by
        have h2 := (hz_bd z hz).1 b₀; exact_mod_cast (by omega : z.count b₀ ≤ 1)
      have hlt : (∑ z' ∈ commWordSupport t₂, lam z' * (z'.count b₀ : ℚ)) < 2 := by
        have hle2 : ∀ z' ∈ commWordSupport t₂, lam z' * (z'.count b₀ : ℚ) ≤ lam z' * 2 :=
          fun z' hz' ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast (hz_bd z' hz').1 b₀) (hlam0 z' hz')
        calc
          ∑ z' ∈ commWordSupport t₂, lam z' * (z'.count b₀ : ℚ) <
              ∑ z' ∈ commWordSupport t₂, lam z' * 2 :=
            Finset.sum_lt_sum hle2 ⟨z, hz, mul_lt_mul_of_pos_left (by linarith) hpos⟩
          _ = 2 := by rw [← Finset.sum_mul, hlam1, one_mul]
      have hq2 : (2 : ℚ) ≤ (q.count b₀ : ℚ) := by exact_mod_cast hb₀
      linarith [hlam_le b₀]
    have hpos_ex : ∃ z ∈ commWordSupport t₂, 0 < lam z := by
      by_contra hnone; push Not at hnone
      have hz0 : ∑ z ∈ commWordSupport t₂, lam z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ le_antisymm (hnone z hz) (hlam0 z hz)
      linarith
    obtain ⟨z, hz, hpos_z0⟩ := hpos_ex
    have hle_all : ∀ b : Fin m, q.count b ≤ z.count b := fun b ↦ by
      by_cases hbb : b = b₀
      · subst hbb
        have hz2 := hpos_z z hz hpos_z0
        have htot : (q.count b : ℚ) ≤ 2 := by
          calc
            (q.count b : ℚ) ≤ ∑ z' ∈ commWordSupport t₂, lam z' * (z'.count b : ℚ) := hlam_le b
            _ ≤ ∑ z' ∈ commWordSupport t₂, lam z' * 2 :=
              Finset.sum_le_sum fun z' hz' ↦ mul_le_mul_of_nonneg_left
                (by exact_mod_cast (hz_bd z' hz').1 b) (hlam0 z' hz')
            _ = 2 := by rw [← Finset.sum_mul, hlam1, one_mul]
        have hq2 : q.count b ≤ 2 := by exact_mod_cast htot
        omega
      · have hzb1 : ∀ z' ∈ commWordSupport t₂, 0 < lam z' → z'.count b ≤ 1 := fun z' hz' hp' ↦ by
          have hz2 := hpos_z z' hz' hp'
          by_contra hge2; exact (hz_bd z' hz').2 b b₀ hbb ⟨by omega, by omega⟩
        have hle1' : ∀ z' ∈ commWordSupport t₂, lam z' * (z'.count b : ℚ) ≤ lam z' * 1 :=
          fun z' hz' ↦ by
            by_cases hp' : 0 < lam z'
            · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hzb1 z' hz' hp') (hlam0 z' hz')
            · rw [le_antisymm (not_lt.mp hp') (hlam0 z' hz')]; simp
        have htot : (q.count b : ℚ) ≤ 1 := by
          calc
            (q.count b : ℚ) ≤ ∑ z' ∈ commWordSupport t₂, lam z' * (z'.count b : ℚ) := hlam_le b
            _ ≤ ∑ z' ∈ commWordSupport t₂, lam z' * 1 := Finset.sum_le_sum hle1'
            _ = 1 := by rw [← Finset.sum_mul, hlam1, one_mul]
        have hq1 : q.count b ≤ 1 := by exact_mod_cast htot
        by_cases hq0' : q.count b = 0
        · omega
        · have hq_eq1 : q.count b = 1 := by omega
          have hz_ge1 : z.count b ≥ 1 := by
            by_contra hz0'
            have hz_eq0 : z.count b = 0 := by omega
            have hstrict : lam z * (z.count b : ℚ) < lam z * 1 := by
              rw [hz_eq0]; simpa using hpos_z0
            have hlt : (∑ z' ∈ commWordSupport t₂, lam z' * (z'.count b : ℚ)) < 1 :=
              (Finset.sum_lt_sum hle1' ⟨z, hz, hstrict⟩).trans_eq
                (by rw [← Finset.sum_mul, hlam1, one_mul])
            have hq1q : (1 : ℚ) = (q.count b : ℚ) := by exact_mod_cast hq_eq1.symm
            linarith [hlam_le b]
          omega
    rcases Finset.mem_image.mp (commWordSupport_def t₂ ▸ hz) with ⟨z0, hz0, rfl⟩
    choose y hy using fun b : Fin m ↦ (σ b).2
    let M' : Fin m → Multiset (FreeSemigroup (Fin n)) :=
      fun b ↦ M b + Multiset.replicate ((wordToCommWord z0).count b - q.count b) (y b)
    obtain ⟨u, hu, hu_cnt⟩ := mem_realize_lang_of_multiset t₂ σ hz0 M'
      (fun b ↦ by
        rw [Multiset.card_add, Multiset.card_replicate, hM_card b]
        have hqb : (wordToCommWord q0).count b ≤ (wordToCommWord z0).count b := hle_all b
        dsimp only [q]; omega)
      (fun b x hx ↦ by
        rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact hM_mem b x hx1
        · simp only [Multiset.mem_replicate] at hx2; exact hx2.2 ▸ hy b)
    have hu_ge1 : ∀ j : Fin n, 1 ≤ (wordToCommWord u).count j := fun j ↦ by
      rw [← congrFun hw1 j, hM_cnt j, hu_cnt j]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [Multiset.map_add, Multiset.sum_add]; omega
    have hu_eq1 : (wordToCommWord u).count = fun _ ↦ 1 := by
      have hsum_le := inConvex_sum_le hn (hprem' u hu).1
      have hs1 : (∑ j : Fin n, (wordToCommWord u).count j) = n := by
        have hge : n ≤ ∑ j : Fin n, (wordToCommWord u).count j :=
          (by simp : n = ∑ _j : Fin n, 1).trans_le (Finset.sum_le_sum fun j _ ↦ hu_ge1 j)
        omega
      have hsum_eq : ∑ j : Fin n, ((wordToCommWord u).count j : ℚ) = ∑ _j : Fin n, (1 : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast hs1
      have hle_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (1 : ℚ) ≤ ((wordToCommWord u).count j : ℚ) := fun j _ ↦ by exact_mod_cast hu_ge1 j
      have hsub0 : ∑ j : Fin n, (((wordToCommWord u).count j : ℚ) - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      exact funext fun j ↦ by
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ sub_nonneg.mpr (hle_j i hi))).mp
          hsub0 j (Finset.mem_univ j)
        exact_mod_cast (by linarith : ((wordToCommWord u).count j : ℚ) = 1)
    exact (hprem' u hu).2 hu_eq1
  · push Not at hbig
    have hq_le1 : ∀ b : Fin m, q.count b ≤ 1 := fun b ↦ by have := hbig b; omega
    choose y_def hy_def using fun b : Fin m ↦ (σ b).2
    let y : Fin m → FreeSemigroup (Fin n) := fun b ↦
      if hb : (M b).card = 1 then Classical.choose (Multiset.card_eq_one.mp hb) else y_def b
    have hy_mem : ∀ b : Fin m, y b ∈ (σ b).1 := fun b ↦ by
      dsimp [y]; split_ifs with hb
      · let w1 := Classical.choose (Multiset.card_eq_one.mp hb)
        have hw1_eq : M b = {w1} := Classical.choose_spec (Multiset.card_eq_one.mp hb)
        exact hM_mem b w1 (by rw [hw1_eq]; exact Multiset.mem_singleton_self w1)
      · exact hy_def b
    have hM_sum : ∀ (b : Fin m) (j : Fin n),
        ((M b).map (fun x ↦ (wordToCommWord x).count j)).sum =
          q.count b * (wordToCommWord (y b)).count j := fun b j ↦ by
      have hcb : (M b).card = q.count b := hM_card b
      have hle := hq_le1 b
      by_cases hb1 : (M b).card = 1
      · have hqb : q.count b = 1 := hcb.symm.trans hb1
        have hMb : M b = {y b} := by
          dsimp [y]; simp only [hb1, ↓reduceDIte]
          exact Classical.choose_spec (Multiset.card_eq_one.mp hb1)
        rw [hMb, hqb]; simp
      · have hqb : q.count b = 0 := by omega
        have hMb : M b = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [hMb, hqb]; simp
    let σ₀ : Fin m → AddIdempSemiring.NonemptyFinLang (Fin n) :=
      fun b ↦ AddIdempSemiring.NonemptyFinLang.singleWord (y b)
    have hσ_sub : ∀ b : Fin m, (σ₀ b).1 ⊆ (σ b).1 := fun b x hx ↦ by
      rw [AddIdempSemiring.NonemptyFinLang.coe_singleWord, Finset.mem_singleton] at hx
      exact hx ▸ hy_mem b
    have hreal_sub : ∀ (t : addIdempSemiring.Term (Fin m)), (t.realize σ₀).1 ⊆ (t.realize σ).1 :=
      fun t ↦ by
        induction t using AddIdempSemiring.term_ind with
        | var a => exact hσ_sub a
        | add _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
        | mul _ _ ih₁ ih₂ =>
          intro x hx
          rcases AddIdempSemiring.mem_mulFinset.mp hx with ⟨a, ha, b, hb, rfl⟩
          exact AddIdempSemiring.mem_mulFinset.mpr ⟨a, ih₁ ha, b, ih₂ hb, rfl⟩
    let M₀ : Fin m → Multiset (FreeSemigroup (Fin n)) :=
      fun b ↦ Multiset.replicate (q.count b) (y b)
    obtain ⟨w₀, hw₀, hw₀_cnt⟩ := mem_realize_lang_of_multiset t₁ σ₀ hq0 M₀
      (fun b ↦ by simp [M₀, q])
      (fun b x hx ↦ by
        simp only [M₀, Multiset.mem_replicate] at hx
        rw [hx.2, AddIdempSemiring.NonemptyFinLang.coe_singleWord, Finset.mem_singleton])
    have hw₀_1 : (wordToCommWord (FreeSemigroup.wrapList [] w₀ [])).count = fun _ ↦ 1 := by
      ext j; rw [FreeSemigroup.wrapList_nil, hw₀_cnt j, ← congrFun hw1 j, hM_cnt j]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hM_sum b j]; simp [M₀]
    have hprem₀ : ∀ u ∈ (t₂.realize σ₀).1,
        InConvex hn (wordToCommWord (FreeSemigroup.wrapList [] u [])).count ∧
          (wordToCommWord (FreeSemigroup.wrapList [] u [])).count ≠ fun _ ↦ 1 := fun u hu ↦ by
      rw [FreeSemigroup.wrapList_nil]; exact hprem' u (hreal_sub t₂ hu)
    have hwVec₀ := forall_wVec_mem_of_wrapList_absorb hn hsat σ₀ [] [] hprem₀ hw₀ hw₀_1
    let vec : Fin m → (Fin n → ℚ) := fun b j ↦ ((wordToCommWord (y b)).count j : ℚ)
    let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range vec)
    have hV_dim : Module.finrank ℚ V ≤ m :=
      (finrank_range_le_card vec).trans_eq (Fintype.card_fin m)
    have h_real_in_V : ∀ (t : addIdempSemiring.Term (Fin m)) (u : FreeSemigroup (Fin n)),
        u ∈ (t.realize σ₀).1 → (fun j : Fin n ↦ ((wordToCommWord u).count j : ℚ)) ∈ V := by
      intro t u hu
      obtain ⟨z0, Mz, _, hMz_card, hMz_mem, hMz_cnt⟩ := exists_multiset_of_mem_realize_lang t σ₀ hu
      have hMz_sum : ∀ b : Fin m, ∀ j : Fin n,
          ((Mz b).map (fun x ↦ (wordToCommWord x).count j)).sum =
            (wordToCommWord z0).count b * (wordToCommWord (y b)).count j := fun b j ↦ by
        have hmap : (Mz b).map (fun x ↦ (wordToCommWord x).count j) =
            Multiset.replicate (Mz b).card ((wordToCommWord (y b)).count j) := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun c hc ↦ ?_⟩
          rcases Multiset.mem_map.mp hc with ⟨x, hx, rfl⟩
          have hmem := hMz_mem b x hx
          rw [AddIdempSemiring.NonemptyFinLang.coe_singleWord, Finset.mem_singleton] at hmem
          rw [hmem]
        rw [hmap, Multiset.sum_replicate, smul_eq_mul, hMz_card b]
      have hvec_eq : (fun j : Fin n ↦ ((wordToCommWord u).count j : ℚ)) =
          ∑ b : Fin m, ((wordToCommWord z0).count b : ℚ) • vec b := by
        ext j; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, vec]; rw [hMz_cnt j]
        exact_mod_cast Finset.sum_congr rfl fun b _ ↦ hMz_sum b j
      rw [hvec_eq]
      exact Submodule.sum_mem V fun b _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨b, rfl⟩)
    have hwVec_in_V : ∀ k : Fin n, (fun j : Fin n ↦ (wVec hn k j : ℚ)) ∈ V := fun k ↦ by
      rcases Finset.mem_image.mp (hwVec₀ k) with ⟨u, hu, hu_eq⟩
      rw [← funext fun j ↦ congrArg (Nat.cast (R := ℚ)) (congrFun hu_eq j)]
      simpa only [FreeSemigroup.wrapList_nil] using h_real_in_V t₂ u hu
    have hV_ge_n : n ≤ Module.finrank ℚ V := by
      let bV : Fin n → V := fun k ↦ ⟨fun j ↦ (wVec hn k j : ℚ), hwVec_in_V k⟩
      have hli : LinearIndependent ℚ bV := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp (wVec_linearIndependent hn) c
          (by simpa [bV] using congrArg (Subtype.val : V → (Fin n → ℚ)) hc)
      simpa using hli.fintype_card_le_finrank
    omega

/-- No finite subset of the equational theory of `MaxPlusNat` implies all identities `aeiEq n hn`
(`n ≥ 3`) over `AddIdempSemiring.aiAxioms`. -/
theorem not_forall_derives_aeiEq_of_finite_maxPlusNat
    (Sigma : Finset addIdempSemiring.FinEquation)
    (hSigma : ∀ e ∈ Sigma, SatisfiesEquation MaxPlusNat e.2.1 e.2.2) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      ¬ Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
          (Sigma : Set addIdempSemiring.FinEquation))
        (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
  let n : ℕ := max 3 ((Sigma.sup fun e ↦ e.1) + 1)
  have hn : 3 ≤ n := le_max_left _ _
  refine ⟨n, hn, fun hder ↦ ?_⟩
  rw [aeiEq_def, aeiPTerm_def] at hder
  have hder_swap : Derives
      ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        ((insert mulCommEq Sigma : Finset addIdempSemiring.FinEquation) :
          Set addIdempSemiring.FinEquation))
      (AddIdempSemiring.addTerm (aeiPWord n hn).toTerm (aeiVTerm n hn))
      (aeiVTerm n hn) := by
    have h2 : Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (Sigma : Set addIdempSemiring.FinEquation))
        (AddIdempSemiring.addTerm (aeiPWord n hn).toTerm (aeiVTerm n hn))
        (AddIdempSemiring.addTerm (aeiVTerm n hn) (aeiPWord n hn).toTerm) :=
      Derives.mono Set.subset_union_left (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq
        (by rw [Term.wordSupport_addTerm, Term.wordSupport_addTerm, Finset.union_comm]))
    exact (h2.trans hder.symm).mono
      (Set.union_subset_union_right _ (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  have hmem := (AddIdempSemiring.derives_absorb_iff
    ((insert mulCommEq Sigma : Finset addIdempSemiring.FinEquation) :
      Set addIdempSemiring.FinEquation) (aeiPWord n hn) (aeiVTerm n hn)).mp hder_swap
  let K : Set (FreeSemigroup (Fin n)) :=
    {u | InConvex hn (wordToCommWord u).count ∧ (wordToCommWord u).count ≠ fun _ ↦ 1}
  have hmc : SatisfiesEquation MaxPlusNat mulCommEq.2.1 mulCommEq.2.2 :=
    satisfies_commAiAxioms mulCommEq (by simp [commAiAxioms_def])
  have hsubK : AddIdempSemiring.wordAbsorbCl
      ((insert mulCommEq Sigma : Finset addIdempSemiring.FinEquation) :
        Set addIdempSemiring.FinEquation)
      ((aeiVTerm n hn).wordSupport : Set (FreeSemigroup (Fin n))) ⊆ K := by
    intro u hu
    induction hu with
    | base h =>
      rw [Finset.mem_coe, wordSupport_aeiVTerm, Finset.mem_image] at h
      rcases h with ⟨i, _, rfl⟩
      refine ⟨inConvex_aeiVWord n hn i, fun h1 ↦ ?_⟩
      have hj := congrFun h1 (cycSucc hn i)
      rw [count_aeiVWord] at hj; dsimp [wVec] at hj
      simp only [cycSucc_ne_self hn i, ↓reduceIte] at hj; omega
    | @step_left e he σ l r _ _ hw ih =>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heS
      · exact Kn_step_of_lt hn (by change 2 < n; omega) hmc σ l r ih hw
      · have hm : e.1 < n := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun x ↦ x.1) heS)) (le_max_right _ _)
        exact Kn_step_of_lt hn hm (hSigma e heS) σ l r ih hw
    | @step_right e he σ l r _ _ hw ih =>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heS
      · exact Kn_step_of_lt hn (by change 2 < n; omega) hmc.symm σ l r ih hw
      · have hm : e.1 < n := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun x ↦ x.1) heS)) (le_max_right _ _)
        exact Kn_step_of_lt hn hm (hSigma e heS).symm σ l r ih hw
  exact (hsubK hmem).2 (funext fun j ↦ count_aeiPWord n hn j)

/-- No finite subset of the equational theory of `MaxPlusNat` implies all identities `aeiEq n hn`
(`n ≥ 3`) over `commAiAxioms`. -/
theorem not_forall_derives_commAiAxioms_aeiEq_of_finite_maxPlusNat
    (Sigma : Finset addIdempSemiring.FinEquation)
    (hSigma : ∀ e ∈ Sigma, SatisfiesEquation MaxPlusNat e.2.1 e.2.2) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      ¬ Derives ((commAiAxioms : Set addIdempSemiring.FinEquation) ∪
          (Sigma : Set addIdempSemiring.FinEquation))
        (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
  have hSigma' : ∀ e ∈ insert mulCommEq Sigma, SatisfiesEquation MaxPlusNat e.2.1 e.2.2 := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heS
    · exact satisfies_commAiAxioms mulCommEq (by simp [commAiAxioms_def])
    · exact hSigma e heS
  obtain ⟨n, hn, hnot⟩ :=
    not_forall_derives_aeiEq_of_finite_maxPlusNat (insert mulCommEq Sigma) hSigma'
  refine ⟨n, hn, fun hder ↦ hnot (hder.mono ?_)⟩
  intro e he
  rcases he with heC | heS
  · rcases Finset.mem_insert.mp (by simpa [commAiAxioms_def] using Finset.mem_coe.mp heC) with
      rfl | heA
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · exact Or.inl (Finset.mem_coe.mpr heA)
  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp heS)))

end ConvexExtremalityAndIndependence

end Papers.arxiv_2609_25843
