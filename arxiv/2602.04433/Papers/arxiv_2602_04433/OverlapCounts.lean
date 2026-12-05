module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.HighLevelBound

import Papers.arxiv_2602_04433.Periodic4Interactions
import Papers.arxiv_2602_04433.SnsCounting
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Exact Vertex-Class and Overlap Counts

Exact enumeration formulas for `nonNegasymCount`, `uOutVertCount`, `uInVertCount`,
`parityVertCount`, `maxUUInter`, `maxUPInter`, `maxPUInter`, and `maxPPInter` used in the proof of
Theorem 3.11 of Mitchell and Wild (*New upper bounds for the
period of a negative orientable sequence*, `arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.nonNegasymCount_eq`: $N_k(n)$ from Lemma 2.3
* `Papers.arxiv_2602_04433.uOutVertCount_eq`,
  `Papers.arxiv_2602_04433.uInVertCount_eq_uOutVertCount`: exact cardinalities of `U_out` and
  `U_in` for `4 ≤ n`
* `Papers.arxiv_2602_04433.parityVertCount_two`,
  `Papers.arxiv_2602_04433.parityVertCount_of_odd_k`,
  `Papers.arxiv_2602_04433.parityVertCount_of_even_even`,
  `Papers.arxiv_2602_04433.parityVertCount_of_odd_even`: exact cardinalities of `P_out = P_in`
* `Papers.arxiv_2602_04433.maxUUInter_eq`: exact cardinality of `U_out ∩ U_in` for `5 ≤ n`
* `Papers.arxiv_2602_04433.maxUPInter_eq_maxPUInter`,
  `Papers.arxiv_2602_04433.maxPUInter_of_odd_k`,
  `Papers.arxiv_2602_04433.maxPUInter_of_even_even`,
  `Papers.arxiv_2602_04433.maxPUInter_of_odd_even`: exact cardinalities of `U_out ∩ P_in` and
  `P_out ∩ U_in`
* `Papers.arxiv_2602_04433.maxPPInter_of_odd_odd`,
  `Papers.arxiv_2602_04433.maxPPInter_of_odd_even`,
  `Papers.arxiv_2602_04433.maxPPInter_of_even`: exact cardinalities of `P_out ∩ P_in`

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`: Sections
  3.4–3.5 (cardinalities computed in the proof of `\label{theorem:new_NOS_bounds}`).

## Formalization notes

None for the vertex-class and overlap counts in this module; all parity cases used in the v3
proof of Theorem 3.11 (including `parityVertCount_of_odd_even`, `maxPUInter_of_odd_even`, and
`maxPPInter_of_odd_even` for odd `n` and even `k`) hold verbatim.
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section ExactCounts

/-- Exact value of `nonNegasymCount k n` for `2 ≤ n` (from Lemma 2.3). -/
theorem nonNegasymCount_eq {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    nonNegasymCount k n =
      if Even n then k ^ n - k ^ (n / 2)
      else if Odd k then k ^ n - k ^ ((n - 1) / 2) else k ^ n - 2 * k ^ ((n - 1) / 2) :=
  card_not_isNegasymmetric hn

/-- Exact value of `uOutVertCount k n` for `4 ≤ n`. -/
theorem uOutVertCount_eq {k n : ℕ} [NeZero k] (hn : 4 ≤ n) :
    uOutVertCount k n =
      if Even n then k ^ (n / 2) - k
      else if Odd k then k ^ ((n - 1) / 2) - 1
      else 2 * k ^ ((n - 1) / 2) - 4 := by
  rw [uOutVertCount_def]
  by_cases hne : Even n
  · have hn0 : n % 2 = 0 := Nat.even_iff.mp hne
    have hno : Odd (n - 1) := Nat.odd_iff.mpr (by obtain ⟨r, rfl⟩ := hne; omega)
    have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
        IsUnequalDegLeftVert k n v) =
        Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
          ¬ IsNegativelyAlternating v ∧ IsLeftSns v := by
      congr 1; ext v; simp [isUnequalDegLeftVert_def, hn0]
    rw [h1, card_not_isNegativelyAlternating_and_isLeftSns (by omega)]
    simp only [hne, Nat.not_even_iff_odd.mpr hno, ↓reduceIte,
      show (n - 1 + 1) / 2 = n / 2 by obtain ⟨r, rfl⟩ := hne; omega]
  · have hno : Odd n := Nat.not_even_iff_odd.mp hne
    have hn0 : n % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hno; omega
    have hne1 : Even (n - 1) := Nat.even_iff.mpr (by obtain ⟨r, rfl⟩ := hno; omega)
    by_cases hko : Odd k
    · have hk0 : k % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hko; omega
      have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
          IsUnequalDegLeftVert k n v) =
          Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
            ¬ IsUniform v ∧ IsLeftSns v := by
        congr 1; ext v; simp [isUnequalDegLeftVert_def, hn0, hk0]
      rw [h1, card_not_isUniform_and_isLeftSns (by omega)]
      simp only [hne, hne1, hko, ↓reduceIte]
    · have hke : Even k := Nat.not_odd_iff_even.mp hko
      have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
      have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
          IsUnequalDegLeftVert k n v) =
          Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
            ¬ IsUniform v ∧ ¬ IsAlternating v ∧ IsLeftSns v := by
        congr 1; ext v; simp [isUnequalDegLeftVert_def, hn0, hk0]
      rw [h1, card_not_isUniform_and_not_isAlternating_and_isLeftSns (by omega)]
      simp only [hne, hne1, hko, ↓reduceIte]

/-- Exact symmetry `uInVertCount k n = uOutVertCount k n`. -/
theorem uInVertCount_eq_uOutVertCount {k n : ℕ} [NeZero k] :
    uInVertCount k n = uOutVertCount k n :=
  card_filter_negRevTuple_swap _ _ fun v ↦
    (isUnequalDegLeftVert_negRevTuple_iff v).symm

/-- Exact symmetry `maxUPInter k n = maxPUInter k n`. -/
theorem maxUPInter_eq_maxPUInter {k n : ℕ} [NeZero k] :
    maxUPInter k n = maxPUInter k n :=
  card_filter_negRevTuple_swap _ _ fun u ↦ by
    simp only [isNegasymmetric_negRevTuple_iff, prefixVertex_negRevTuple, suffixVertex_negRevTuple,
      isUnequalDegRightVert_negRevTuple_iff, isParityVert_negRevTuple_iff]; tauto

/-- Exact value of `parityVertCount k 2`. -/
theorem parityVertCount_two {k : ℕ} [NeZero k] :
    parityVertCount k 2 = if Odd k then 0 else 2 := by
  rw [parityVertCount_def]
  by_cases hko : Odd k
  · have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
    have h0 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) 1 ↦ IsParityVert k 2 v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ hv
      rw [isParityVert_def, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h] at hv
      exact hv.2 (isUniform_one v)
    rw [h0, Finset.card_empty, ite_eq_left_iff.mpr fun h ↦ absurd hko h]
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    have hk1 : k % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hke; omega
    have hn1 : 2 % 2 ≠ 1 := by decide
    have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) 1 ↦ IsParityVert k 2 v) =
        Finset.univ.filter fun v : DeBruijnVertex (ZMod k) 1 ↦ IsNegasymmetric v := by
      congr 1; ext v
      simp only [isParityVert_def, hk1, hn1, ↓reduceIte]
      exact ⟨And.left, fun hn ↦ ⟨hn, isNegativelyAlternating_one v⟩⟩
    rw [h1, card_isNegasymmetric]; simp [hko, Nat.not_even_iff_odd.mpr (by decide : Odd 1)]

/-- Exact value of `parityVertCount k n` for `3 ≤ n` and `Odd k`. -/
theorem parityVertCount_of_odd_k {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hk : Odd k) :
    parityVertCount k n =
      if Odd n then k ^ ((n - 1) / 2) - 1 else k ^ ((n - 2) / 2) - 1 := by
  have hk1 : k % 2 = 1 := Nat.odd_iff.mp hk
  rw [parityVertCount_def]
  have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦ IsParityVert k n v) =
      Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
        IsNegasymmetric v ∧ ¬ IsUniform v := by
    congr 1; ext v; simp [isParityVert_def, hk1]
  rw [h1, card_isNegasymmetric_and_not_isUniform (by omega)]
  by_cases hno : Odd n
  · have he1 : Even (n - 1) := Nat.even_iff.mpr (by obtain ⟨r, rfl⟩ := hno; omega)
    simp [hno, he1, hk]
  · have hne : Even n := Nat.not_odd_iff_even.mp hno
    have ho1 : ¬ Even (n - 1) := by obtain ⟨r, rfl⟩ := hne; intro ⟨m, hm⟩; omega
    simp only [hno, ho1, hk, ↓reduceIte, show (n - 1 - 1) / 2 = (n - 2) / 2 by omega]

/-- Exact value of `parityVertCount k n` for `2 ≤ n`, `Even n`, and `Even k`. -/
theorem parityVertCount_of_even_even {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (hne : Even n)
    (hke : Even k) : parityVertCount k n = 2 := by
  have hk1 : k % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hke; omega
  have hn1 : n % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hne; omega
  have hno1 : ¬ Even (n - 1) := by obtain ⟨r, rfl⟩ := hne; intro ⟨m, hm⟩; omega
  have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
  rw [parityVertCount_def]
  have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦ IsParityVert k n v) =
      Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
        IsNegativelyAlternating v ∧ IsNegasymmetric v := by
    congr 1; ext v; simp only [isParityVert_def, hk1, hn1, ↓reduceIte, and_comm]
  rw [h1, card_isNegativelyAlternating_and_isNegasymmetric (by omega)]
  simp [hno1, hko]

private lemma isParityVert_odd_even_iff {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hno : Odd n)
    (hke : Even k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsParityVert k n v ↔ IsUniform v ∧ IsNegasymmetric v := by
  have hk1 : k % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hke; omega
  have hn1 : n % 2 = 1 := Nat.odd_iff.mp hno
  have he1 : Even (n - 1) := by obtain ⟨r, rfl⟩ := hno; exact ⟨r, by omega⟩
  rw [isParityVert_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
    ite_eq_left_iff.mpr fun h ↦ absurd hn1 h]
  constructor
  · rintro ⟨hneg, hu | ha, hmem⟩
    · exact ⟨hu, hneg⟩
    · have hna := isNegativelyAlternating_of_isAlternating_of_isNegasymmetric_of_even he1 ha hneg
      have h20 : (2 : ZMod k) * (v.val[0]'(by rw [v.length_val]; omega)) = 0 :=
        (two_mul_eq_zero_iff_zmod (NeZero.pos k) _).mpr
          ((hmem ⟨0, by omega⟩).imp id fun h ↦ ⟨hke, h⟩)
      exact absurd ((isUniform_of_isNegativelyAlternating_iff (by omega) hna).mpr h20)
        ha.not_isUniform
  · rintro ⟨hu, hneg⟩
    refine ⟨hneg, Or.inl hu, fun i ↦ ?_⟩
    have hz :=
      (isNegasymmetric_of_isUniform_iff_zero_or_half (NeZero.pos k) (by omega) hu).mp hneg
    rw [hu i.1 0 i.2 (by omega)]
    exact hz.imp id And.right

/-- Exact value of `parityVertCount k n` for `3 ≤ n`, `Odd n`, and `Even k`. -/
theorem parityVertCount_of_odd_even {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hno : Odd n)
    (hke : Even k) : parityVertCount k n = 2 := by
  have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
  rw [parityVertCount_def]
  have h1 : (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦ IsParityVert k n v) =
      Finset.univ.filter fun v : DeBruijnVertex (ZMod k) (n - 1) ↦
        IsUniform v ∧ IsNegasymmetric v := by
    congr 1; ext v; exact isParityVert_odd_even_iff hn hno hke v
  rw [h1, card_isUniform_and_isNegasymmetric (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h hko]

private lemma isUniform_prefix_of_isNegasymmetric_both {k n : ℕ} (hn : 3 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hnu : IsNegasymmetric u)
    (hp : IsNegasymmetric (prefixVertex u)) : IsUniform (prefixVertex u) := by
  rw [isUniform_iff_forall_succ]; intro i hi
  have h1 := isNegasymmetric_prefixVertex_iff_forall.mp hp i (by omega)
  have h2 := (isNegasymmetric_iff_forall_getElem.mp hnu) (i + 1) (by omega)
  rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)]
  have heq : u.val[n - 2 - i]'(by rw [u.length_val]; omega) =
      u.val[n - 1 - (i + 1)]'(by rw [u.length_val]; omega) := by congr 1; omega
  rw [heq] at h1; exact h2.trans h1.symm

private lemma isNegasymmetric_and_leftSns_rightSns_step2 {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hnu : IsNegasymmetric u)
    (hl : IsLeftSns (prefixVertex u)) (hr : IsRightSns (suffixVertex u)) :
    ∀ (i : ℕ) (hi : i + 2 < n),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[i + 2]'(by rw [u.length_val]; exact hi) := by
  intro i hi
  have hnu' := isNegasymmetric_iff_forall_getElem.mp hnu
  by_cases hi' : i + 2 < n - 1
  · have h1 := (isLeftSns_prefixVertex_iff_forall.mp hl).2 i (by omega)
    have h2 := hnu' (n - 3 - i) (by omega)
    have heq : u.val[n - 1 - (n - 3 - i)]'(by rw [u.length_val]; omega) =
        u.val[i + 2]'(by rw [u.length_val]; exact hi) := by congr 1; omega
    rw [heq] at h2; rw [h1, h2, neg_neg]
  · have h1 := (isRightSns_suffixVertex_iff_forall.mp hr).2 (i + 2) (by omega) hi
    have h2 := hnu' (n + 1 - (i + 2)) (by omega)
    have heq : u.val[n - 1 - (n + 1 - (i + 2))]'(by rw [u.length_val]; omega) =
        u.val[i]'(by rw [u.length_val]; omega) := by congr 1; omega
    rw [heq] at h2; rw [h1, h2, neg_neg]

private lemma parity_eq_of_step2 {α : Type*} {n : ℕ} (hn : 2 ≤ n) {u : DeBruijnVertex α n}
    (hstep : ∀ (i : ℕ) (hi : i + 2 < n),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[i + 2]'(by rw [u.length_val]; exact hi)) :
    ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) =
      if i % 2 = 0 then u.val[0]'(by rw [u.length_val]; omega)
      else u.val[1]'(by rw [u.length_val]; omega) := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi; match i with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      rw [← hstep j hi, ih j (by omega) (by omega), show j % 2 = (j + 2) % 2 by omega]

/-- Exact value of `maxUUInter k n` for `5 ≤ n`. -/
theorem maxUUInter_eq {k n : ℕ} [NeZero k] (hn : 5 ≤ n) :
    maxUUInter k n =
      if Even n then k * (k - 1) else if Odd k then k - 1 else 4 * k - 4 := by
  rw [maxUUInter_def]
  by_cases hne : Even n
  · have hn0 : n % 2 = 0 := Nat.even_iff.mp hne
    have h1 : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsNegasymmetric u ∧ IsUnequalDegLeftVert k n (prefixVertex u) ∧
          IsUnequalDegRightVert k n (suffixVertex u)) =
        Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          ¬ IsNegativelyAlternating (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
            ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnequalDegLeftVert_def,
        isUnequalDegRightVert_def, hn0, ↓reduceIte]
      refine ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp.1, hp.2, hs.1, hs.2⟩, fun ⟨hnp, hl, hns, hr⟩ ↦
        ⟨fun hnu ↦ ?_, ⟨hnp, hl⟩, ⟨hns, hr⟩⟩⟩
      have hp2 := parity_eq_of_step2 (by omega)
        (isNegasymmetric_and_leftSns_rightSns_step2 hn hnu hl hr)
      have h01 : u.val[1]'(by rw [u.length_val]; omega) =
          -(u.val[0]'(by rw [u.length_val]; omega)) := by
        have h := (isNegasymmetric_iff_forall_getElem.mp hnu) 0 (by omega)
        rw [hp2 (n - 1 - 0) (by omega)] at h
        obtain ⟨r, rfl⟩ := hne
        simp only [show (r + r - 1 - 0) % 2 ≠ 0 by omega, ↓reduceIte] at h
        rw [h, neg_neg]
      exact hnp fun i hi ↦ by
        rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega), hp2 (i + 1) (by omega),
          hp2 i (by omega)]
        split_ifs <;> first | (exfalso; omega) | exact h01 | rw [h01, neg_neg]
    rw [h1, card_filter_leftSns_prefix_nonNA_and_rightSns_suffix_nonNA_even hn hne,
      ite_eq_left_iff.mpr fun h ↦ absurd hne h]
  · have hno : Odd n := Nat.not_even_iff_odd.mp hne
    have hn0 : n % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hno; omega
    by_cases hko : Odd k
    · have hk0 : k % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hko; omega
      have h1 : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          ¬ IsNegasymmetric u ∧ IsUnequalDegLeftVert k n (prefixVertex u) ∧
            IsUnequalDegRightVert k n (suffixVertex u)) =
          Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
            ¬ IsUniform (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
              ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnequalDegLeftVert_def,
          isUnequalDegRightVert_def, hn0, hk0, ↓reduceIte]
        refine ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp.1, hp.2, hs.1, hs.2⟩, fun ⟨hnp, hl, hns, hr⟩ ↦
          ⟨fun hnu ↦ ?_, ⟨hnp, hl⟩, ⟨hns, hr⟩⟩⟩
        have hp2 := parity_eq_of_step2 (by omega)
          (isNegasymmetric_and_leftSns_rightSns_step2 hn hnu hl hr)
        have hzero : ∀ (i : ℕ) (hi : i < n),
            u.val[i]'(by rw [u.length_val]; exact hi) = 0 := fun i hi ↦ by
          apply eq_zero_of_neg_eq_self_of_odd hko
          have h := (isNegasymmetric_iff_forall_getElem.mp hnu) i hi
          have heq : u.val[n - 1 - i]'(by rw [u.length_val]; omega) =
              u.val[i]'(by rw [u.length_val]; exact hi) := by
            rw [hp2 i hi, hp2 (n - 1 - i) (by omega)]
            obtain ⟨r, rfl⟩ := hno
            have hm : (2 * r + 1 - 1 - i) % 2 = i % 2 := by omega
            simp only [hm]
          rw [heq] at h; exact h.symm
        exact hnp fun i j hi hj ↦ by
          rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj, hzero i (by omega),
            hzero j (by omega)]
      rw [h1, card_filter_leftSns_prefix_nonUniform_and_rightSns_suffix_nonUniform_odd hko hn hno]
      simp [hne, hko]
    · have hke : Even k := Nat.not_odd_iff_even.mp hko
      have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
      have h1 : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          ¬ IsNegasymmetric u ∧ IsUnequalDegLeftVert k n (prefixVertex u) ∧
            IsUnequalDegRightVert k n (suffixVertex u)) =
          Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
            ¬ IsUniform (prefixVertex u) ∧ ¬ IsAlternating (prefixVertex u) ∧
              IsLeftSns (prefixVertex u) ∧ ¬ IsUniform (suffixVertex u) ∧
              ¬ IsAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnequalDegLeftVert_def,
          isUnequalDegRightVert_def, hn0, hk0, ↓reduceIte]
        refine ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp.1, hp.2.1, hp.2.2, hs.1, hs.2.1, hs.2.2⟩,
          fun ⟨hnu, hna, hl, hnsu, hnsa, hr⟩ ↦ ⟨fun hneg ↦ ?_, ⟨hnu, hna, hl⟩, ⟨hnsu, hnsa, hr⟩⟩⟩
        have hp2 := parity_eq_of_step2 (by omega)
          (isNegasymmetric_and_leftSns_rightSns_step2 hn hneg hl hr)
        by_cases h01 : u.val[0]'(by rw [u.length_val]; omega) =
            u.val[1]'(by rw [u.length_val]; omega)
        · exact hnu fun i j hi hj ↦ by
            rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj, hp2 i (by omega),
              hp2 j (by omega)]
            split_ifs <;> first | rfl | exact h01 | exact h01.symm
        · exact hna ⟨by omega, _, _, h01, fun i hi ↦ by
            rw [prefixVertex_getElem u hi, hp2 i (by omega)]⟩
      rw [h1,
        card_filter_leftSns_prefix_nonUnifAlt_and_rightSns_suffix_nonUnifAlt_odd_even hke hn hno]
      simp [hne, hko]

/-- Exact value of `maxPUInter k n` for `5 ≤ n` and `Odd k`. -/
theorem maxPUInter_of_odd_k {k n : ℕ} [NeZero k] (hk : Odd k) (hn : 5 ≤ n) :
    maxPUInter k n = k - 1 := by
  have hk1 : k % 2 = 1 := Nat.odd_iff.mp hk
  rw [maxPUInter_def]
  by_cases hne : Even n
  · have hn0 : n % 2 = 0 := Nat.even_iff.mp hne
    have h1 : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsNegasymmetric u ∧ IsParityVert k n (prefixVertex u) ∧
          IsUnequalDegRightVert k n (suffixVertex u)) =
        Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
            ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isParityVert_def,
        isUnequalDegRightVert_def, hk1, hn0, ↓reduceIte]
      exact ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp.2, hp.1, hs.1, hs.2⟩, fun ⟨hnu, hp, hs1, hs2⟩ ↦
        ⟨fun hneg ↦ hnu (isUniform_prefix_of_isNegasymmetric_both (by omega) hneg hp),
          ⟨hp, hnu⟩, ⟨hs1, hs2⟩⟩⟩
    rw [h1, card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonNA hk hn]
  · have hn0 : n % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hne; omega
    have h1 : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsNegasymmetric u ∧ IsParityVert k n (prefixVertex u) ∧
          IsUnequalDegRightVert k n (suffixVertex u)) =
        Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
          ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
            ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isParityVert_def,
        isUnequalDegRightVert_def, hk1, hn0, ↓reduceIte]
      exact ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp.2, hp.1, hs.1, hs.2⟩, fun ⟨hnu, hp, hs1, hs2⟩ ↦
        ⟨fun hneg ↦ hnu (isUniform_prefix_of_isNegasymmetric_both (by omega) hneg hp),
          ⟨hp, hnu⟩, ⟨hs1, hs2⟩⟩⟩
    rw [h1, card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonUniform hk hn]

/-- For `5 ≤ n`, `Even n`, and `Even k`, `maxPUInter k n = 0`. -/
theorem maxPUInter_of_even_even {k n : ℕ} [NeZero k] (hn : 5 ≤ n) (hne : Even n)
    (hke : Even k) : maxPUInter k n = 0 := by
  have hk1 : k % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hke; omega
  have hn1 : n % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hne; omega
  have hn0 : n % 2 = 0 := Nat.even_iff.mp hne
  rw [maxPUInter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨_, hp, hs⟩
  rw [isParityVert_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn1] at hp
  rw [isUnequalDegRightVert_def, ite_eq_left_iff.mpr fun h ↦ absurd hn0 h] at hs
  have hmid := isNegasymmetric_prefixVertex_iff_forall.mp hp.1 0 (by omega)
  have heq0 : u.val[n - 2 - 0]'(by rw [u.length_val]; omega) =
      u.val[0]'(by rw [u.length_val]; omega) := by
    have hall := (isNegativelyAlternating_iff_even_odd (by omega)).mp hp.2 (n - 2) (by omega)
    rw [prefixVertex_getElem u (by omega), prefixVertex_getElem u (by omega)] at hall
    have hm : (n - 2) % 2 = 0 := by obtain ⟨r, rfl⟩ := hne; omega
    simpa [hm] using hall
  rw [heq0] at hmid
  have hconst : ∀ (i : ℕ) (hi : i < n - 1),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[0]'(by rw [u.length_val]; omega) := by
    intro i hi
    have hall := (isNegativelyAlternating_iff_even_odd (by omega)).mp hp.2 i hi
    rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)] at hall
    rw [hall]; split_ifs <;> [rfl; exact hmid.symm]
  have hlast : u.val[n - 1]'(by rw [u.length_val]; omega) =
      u.val[0]'(by rw [u.length_val]; omega) := by
    have hr := (isRightSns_suffixVertex_iff_forall.mp hs.2).2 (n - 1) (by omega) (by omega)
    have h2 : u.val[n + 1 - (n - 1)]'(by rw [u.length_val]; omega) =
        u.val[2]'(by rw [u.length_val]; omega) := by congr 1; omega
    rw [h2, hconst 2 (by omega), ← hmid] at hr; exact hr
  exact hs.1 fun i hi ↦ by
    rw [suffixVertex_getElem u hi, suffixVertex_getElem u (by omega), hconst (i + 1) (by omega)]
    by_cases hi' : i + 2 < n - 1
    · rw [hconst (i + 2) hi']; exact hmid
    · have heqn : i + 2 = n - 1 := by omega
      have hget : u.val[i + 2]'(by rw [u.length_val]; omega) =
          u.val[n - 1]'(by rw [u.length_val]; omega) := by congr 1
      rw [hget, hlast]; exact hmid

/-- For `5 ≤ n`, `Odd n`, and `Even k`, `maxPUInter k n = 0`. -/
theorem maxPUInter_of_odd_even {k n : ℕ} [NeZero k] (hn : 5 ≤ n) (hno : Odd n)
    (hke : Even k) : maxPUInter k n = 0 := by
  have hn0 : n % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hno; omega
  have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
  rw [maxPUInter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨_, hp, hs⟩
  obtain ⟨hu_pre, hn_pre⟩ := (isParityVert_odd_even_iff (by omega) hno hke _).mp hp
  rw [isUnequalDegRightVert_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
    ite_eq_left_iff.mpr fun h ↦ absurd hk0 h] at hs
  rcases hs with ⟨hnu_suf, _, hr_suf⟩
  have h20 : -(u.val[0]'(by rw [u.length_val]; omega)) =
      u.val[0]'(by rw [u.length_val]; omega) := by
    have hmul := (isNegasymmetric_of_isUniform_iff (by omega) hu_pre).mp hn_pre
    rw [prefixVertex_getElem u (by omega)] at hmul
    exact (eq_neg_iff_add_eq_zero.mpr (by rwa [← two_mul])).symm
  have hlast : u.val[n - 1]'(by rw [u.length_val]; omega) =
      u.val[0]'(by rw [u.length_val]; omega) := by
    have hr := (isRightSns_suffixVertex_iff_forall.mp hr_suf).2 (n - 1) (by omega) (by omega)
    have h2 : u.val[n + 1 - (n - 1)]'(by rw [u.length_val]; omega) =
        u.val[2]'(by rw [u.length_val]; omega) := by congr 1; omega
    have h20' : u.val[2]'(by rw [u.length_val]; omega) =
        u.val[0]'(by rw [u.length_val]; omega) := by
      have hp20 := hu_pre 2 0 (by omega) (by omega)
      rwa [prefixVertex_getElem u (by omega), prefixVertex_getElem u (by omega)] at hp20
    rw [h2, h20', h20] at hr
    exact hr
  have heq : ∀ (m : ℕ) (hm : m < n - 1),
      u.val[m + 1]'(by rw [u.length_val]; omega) = u.val[0]'(by rw [u.length_val]; omega) := by
    intro m hm
    by_cases hm' : m + 1 < n - 1
    · have hp' := hu_pre (m + 1) 0 hm' (by omega)
      rwa [prefixVertex_getElem u hm', prefixVertex_getElem u (by omega)] at hp'
    · have hmn : m + 1 = n - 1 := by omega
      have hg : u.val[m + 1]'(by rw [u.length_val]; omega) =
          u.val[n - 1]'(by rw [u.length_val]; omega) := by congr 1
      rw [hg, hlast]
  refine hnu_suf fun i j hi hj ↦ ?_
  rw [suffixVertex_getElem u hi, suffixVertex_getElem u hj, heq i hi, heq j hj]

/-- Exact value of `maxPPInter k n` for `3 ≤ n`, `Odd n`, and `Odd k`. -/
theorem maxPPInter_of_odd_odd {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hno : Odd n) (hko : Odd k) :
    maxPPInter k n = k - 1 := by
  have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
  rw [maxPPInter_def]
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsNegasymmetric u ∧ IsParityVert k n (prefixVertex u) ∧
        IsParityVert k n (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        IsNegativelyAlternating u ∧ u.val[0]'(by rw [u.length_val]; omega) ≠ 0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isParityVert_def, hk1, ↓reduceIte]
    constructor
    · rintro ⟨hnn, ⟨hp, hnu⟩, ⟨hs, _⟩⟩
      have hua := (isNegasymmetric_prefix_and_suffix_odd_iff hn hno).mp ⟨hp, hs⟩
      refine ⟨hua, fun h0 ↦ hnu fun i j hi hj ↦ ?_⟩
      have hall := (isNegativelyAlternating_iff_even_odd (by omega)).mp hua
      rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj, hall i (by omega),
        hall j (by omega), h0, neg_zero]; split_ifs <;> rfl
    · rintro ⟨hua, h0⟩
      obtain ⟨hp, hs⟩ := (isNegasymmetric_prefix_and_suffix_odd_iff hn hno).mpr hua
      have hall := (isNegativelyAlternating_iff_even_odd (by omega)).mp hua
      have hm : (n - 1) % 2 = 0 := by obtain ⟨r, rfl⟩ := hno; omega
      refine ⟨fun hneg ↦ ?_, ⟨hp, fun hu ↦ ?_⟩, ⟨hs, fun hu ↦ ?_⟩⟩
      · have hg := (isNegasymmetric_iff_forall_getElem.mp hneg) 0 (by omega)
        rw [hall (n - 1 - 0) (by omega), show (n - 1 - 0) % 2 = 0 by omega] at hg
        exact h0 (eq_zero_of_neg_eq_self_of_odd hko hg.symm)
      · have h10 := hu 1 0 (by omega) (by omega)
        rw [prefixVertex_getElem u (by omega), prefixVertex_getElem u (by omega),
          hua 0 (by omega)] at h10
        exact h0 (eq_zero_of_neg_eq_self_of_odd hko h10)
      · have h10 := hu 0 1 (by omega) (by omega)
        rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega),
          hua 1 (by omega)] at h10
        simp only [zero_add] at h10
        have h1z := eq_zero_of_neg_eq_self_of_odd hko h10.symm
        rw [hua 0 (by omega), neg_eq_zero] at h1z
        exact h0 h1z
  rw [heq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ IsNegativelyAlternating u)
    (p := fun u ↦ u.val[0]'(by rw [u.length_val]; omega) = 0)
  simp only [Finset.filter_filter] at hsplit
  have hzero : #{u : DeBruijnVertex (ZMod k) n |
      IsNegativelyAlternating u ∧ u.val[0]'(by rw [u.length_val]; omega) = 0} = 1 := by
    rw [Finset.card_eq_one]; refine ⟨mkPer n (fun _ ↦ 0), ?_⟩
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hua, h0⟩ ↦ (mkPer_eq_iff.mpr fun i hi ↦ ?_).symm, fun heq' ↦ ?_⟩
    · rw [(isNegativelyAlternating_iff_even_odd (by omega)).mp hua i hi, h0, neg_zero]
      split_ifs <;> rfl
    · subst heq'; refine ⟨fun i hi ↦ by
        simp [mkPer_getElem _ hi, mkPer_getElem _ (by omega : i < n)],
        by simp [mkPer_getElem _ (by omega : 0 < n)]⟩
  rw [card_isNegativelyAlternating (by omega), hzero] at hsplit
  change 1 + #{u : DeBruijnVertex (ZMod k) n | IsNegativelyAlternating u ∧
    u.val[0]'(by rw [u.length_val]; omega) ≠ 0} = k at hsplit
  omega

/-- For `3 ≤ n`, `Odd n`, and `Even k`, `maxPPInter k n = 0`. -/
theorem maxPPInter_of_odd_even {k n : ℕ} [NeZero k] (hn : 3 ≤ n) (hno : Odd n)
    (hke : Even k) : maxPPInter k n = 0 := by
  rw [maxPPInter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨hnn, hp, hs⟩
  obtain ⟨hu_pre, hn_pre⟩ := (isParityVert_odd_even_iff hn hno hke _).mp hp
  obtain ⟨hu_suf, _⟩ := (isParityVert_odd_even_iff hn hno hke _).mp hs
  have hu : IsUniform u := by
    rw [isUniform_iff_forall_succ]
    intro i hi
    by_cases hi' : i + 1 < n - 1
    · have hp' := hu_pre (i + 1) i hi' (by omega)
      rwa [prefixVertex_getElem u hi', prefixVertex_getElem u (by omega)] at hp'
    · have hi_pos : 0 < i := by omega
      have hs' := hu_suf i (i - 1) (by omega) (by omega)
      rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega)] at hs'
      simpa [show i - 1 + 1 = i by omega] using hs'
  have h20 : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; omega)) = 0 := by
    have hmul := (isNegasymmetric_of_isUniform_iff (by omega) hu_pre).mp hn_pre
    rwa [prefixVertex_getElem u (by omega)] at hmul
  exact hnn ((isNegasymmetric_of_isUniform_iff (by omega) hu).mpr h20)

/-- For `4 ≤ n` and `Even n`, `maxPPInter k n = 0`. -/
theorem maxPPInter_of_even {k n : ℕ} [NeZero k] (hn : 4 ≤ n) (hne : Even n) :
    maxPPInter k n = 0 := by
  rw [maxPPInter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨hnn, hp, hs⟩
  rw [isParityVert_def] at hp hs
  by_cases hk : k % 2 = 1
  · simp only [hk, ↓reduceIte] at hp hs
    have hko := Nat.odd_iff.mpr hk
    have hconst := eq_zero_or_half_of_isNegasymmetric_even (NeZero.pos k) (by omega) hne hp.1 hs.1
    exact hp.2 fun i j hi hj ↦ by
      rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj]
      have ci := (hconst i (by omega)).resolve_right fun ⟨he, _⟩ ↦
        Nat.not_even_iff_odd.mpr hko he
      have cj := (hconst j (by omega)).resolve_right fun ⟨he, _⟩ ↦
        Nat.not_even_iff_odd.mpr hko he
      rw [ci, cj]
  · have hn1 : n % 2 ≠ 1 := by obtain ⟨r, rfl⟩ := hne; omega
    simp only [hk, hn1, ↓reduceIte] at hp hs
    refine hnn (isNegasymmetric_of_isNegativelyAlternating_of_even hne fun i hi ↦ ?_)
    by_cases hi' : i + 1 < n - 1
    · have h := hp.2 i hi'; rwa [prefixVertex_getElem u hi', prefixVertex_getElem u (by omega)] at h
    · have hi'' : 0 < i := by omega
      have h := hs.2 (i - 1) (by omega)
      rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega)] at h
      simpa [show i - 1 + 1 = i by omega, show i - 1 + 1 + 1 = i + 1 by omega] using h

end ExactCounts

end Papers.arxiv_2602_04433
