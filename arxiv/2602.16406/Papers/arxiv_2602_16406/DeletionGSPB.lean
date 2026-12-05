module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16406.DeletionTailExt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Sphere-Packing Bound for Binary Deletion Codes

Formalization of Lemma 4.3, Theorem 4.4, Lemma 4.5, and the output-space partition remark from
Section 4.2 of *Bounds and Constructions of Codes for Ordered Composite DNA Sequences*
(`arXiv:2602.16406v1`):
1. Exact count $c(n; r; w)$ of length-$n$ binary sequences with $r$ runs and Hamming weight $w$
   (`Lemma 4.3`).
2. Non-asymptotic generalized sphere-packing bound for binary $(1, 0, \dots, 0)$-CDCCs
   (`Theorem 4.4`).
3. Exact output-space cardinality
   $|\mathcal{V}_{2,k,n}| = k(k+1)^{n-1} + (k-1)(k+1)^{n-2}(n-1)$ (`Lemma 4.5`) and the double-sum
   decomposition $\sum_{w,r} c(n-1; r; w) t(n, k; w) = |\mathcal{V}_{2,k,n}|$.

## Main declarations

* `binRunWeightCount`, `binRunWeightCount_def`, `card_binSeq_numRuns_hammingNorm_eq`:
  `Lemma 4.3` (`\label{lem_GSPB2}`).
* `mem_delOutputSpace_iff_mem_delTailExtensions`, `maxDelCodeCard_le_gspb`,
  `maxDelCodeCard_le_gspb'`: `Theorem 4.4` (`\label{thm_GSPBdel}`).
* `card_delOutputSpace_two`, `sum_binRunWeightCount_mul_delTailExtCount`:
  `Lemma 4.5` (`\label{lem_errorspace}`) and the output-space decomposition remark.

## Source correspondence

* `main.tex`, Section 4.2 (`\label{lem_GSPB2}`,
  `\label{thm_GSPBdel}`, `\label{lem_errorspace}`, lines 733–777 and 869–875).

## Formalization notes

* `Lemma 4.3` (`\label{lem_GSPB2}`, lines 733–752) omits the implicit `n ≥ 1` hypothesis and the
  explicit `0` branch outside its stated cases (`r = 0`, or `r ≥ 2` with `w = 0` or `w ≥ n`);
  for `n = 0`, the closed-form branch `r = 1 ∧ (w = 0 ∨ w = n)` evaluates to `1` at `w = 0`
  whereas the empty sequence has `0` runs.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Run-weight counts `c(n; r; w)` (Lemma 4.3) -/

section Lemma43

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma bin_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  rcases fin2_cases b with rfl | rfl
  · exact False.elim (h rfl)
  · rfl

private lemma length_expandRuns_eq_sum {α : Type*} (c : List α) (ρ : Fin c.length → ℕ) :
    (List.expandRuns c ρ).length = ∑ i : Fin c.length, ρ i := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [List.expandRuns_cons, List.length_append, List.length_replicate, ih]
    change _ + _ = ∑ i : Fin (c.length + 1), ρ i
    rw [Fin.sum_univ_succ]

/-- Formula `c(n; r; w)` (`Lemma 4.5`) counting binary sequences of length `n` with `r` runs and
Hamming weight `w`. -/
def binRunWeightCount (n r w : ℕ) : ℕ :=
  if r = 1 ∧ (w = 0 ∨ w = n) then 1
  else if 2 ≤ r ∧ 0 < w ∧ w < n then
    (w - 1).choose ((r + 1) / 2 - 1) * (n - w - 1).choose (r / 2 - 1) +
      (w - 1).choose (r / 2 - 1) * (n - w - 1).choose ((r + 1) / 2 - 1)
  else 0

theorem binRunWeightCount_def (n r w : ℕ) :
    binRunWeightCount n r w =
      if r = 1 ∧ (w = 0 ∨ w = n) then 1
      else if 2 ≤ r ∧ 0 < w ∧ w < n then
        (w - 1).choose ((r + 1) / 2 - 1) * (n - w - 1).choose (r / 2 - 1) +
          (w - 1).choose (r / 2 - 1) * (n - w - 1).choose ((r + 1) / 2 - 1)
      else 0 :=
  rfl

private def altBinWord (b : Fin 2) (r : ℕ) : List (Fin 2) :=
  List.ofFn fun i : Fin r ↦ if i.val % 2 = 0 then b else 1 - b

private lemma altBinWord_isChain (b : Fin 2) (r : ℕ) :
    (altBinWord b r).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [altBinWord, List.length_ofFn] at hi
  simp only [altBinWord, List.getElem_ofFn]
  split_ifs with h1 h2 h2
  · omega
  · fin_cases b <;> decide
  · fin_cases b <;> decide
  · omega

private lemma smirnov_fin2_eq_altBinWord {r : ℕ} (hr : 1 ≤ r)
    (c : List.SmirnovWordsOfLength (Fin 2) r) :
    c.1 = altBinWord (c.1[0]'(by rw [c.2.1]; exact hr)) r := by
  refine List.ext_getElem (by simp [c.2.1, altBinWord]) fun i hi1 hi2 ↦ ?_
  simp only [altBinWord, List.getElem_ofFn]
  suffices ∀ j (hj1 : j < c.1.length) (hj2 : j < r),
      c.1[j]'hj1 = if j % 2 = 0 then c.1[0]'(by rw [c.2.1]; exact hr)
        else (1 : Fin 2) - c.1[0]'(by rw [c.2.1]; exact hr) from
    this i hi1 (by simpa [altBinWord] using hi2)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hj2
    cases j with
    | zero => simp
    | succ k =>
      have hchain := List.isChain_iff_getElem.mp c.2.2 k hj1
      have hih := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hj1) (Nat.lt_of_succ_lt hj2)
      have hk1 : c.1[k + 1] ≠ c.1[k] := hchain.symm
      have h01 : ∀ x y : Fin 2, x ≠ y → x = 1 - y := by decide
      have hsub := h01 (c.1[k + 1]) (c.1[k]) hk1
      rw [hih] at hsub
      by_cases hmod : (k + 1) % 2 = 0
      · have hkmod : k % 2 ≠ 0 := by omega
        simp only [hmod, hkmod, ↓reduceIte] at hsub ⊢
        rcases fin2_cases (c.1[0]'(by rw [c.2.1]; exact hr)) with h0 | h0 <;>
          simpa [h0] using hsub
      · have hkmod : k % 2 = 0 := by omega
        simp only [hmod, hkmod, ↓reduceIte] at hsub ⊢
        exact hsub

private lemma card_fin_mod2_eq_zero (r : ℕ) :
    (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 0).card = (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (r + 1) ↦ i.val % 2 = 0).card =
        (if r % 2 = 0 then 1 else 0) +
          (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last, add_comm]
    rw [hsplit, ih]
    by_cases hr : r % 2 = 0 <;> simp [hr] <;> omega

private lemma card_fin_mod2_eq_one (r : ℕ) :
    (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1).card = r / 2 := by
  have hcomp : (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 0).card +
      (Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1).card = r := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (p := fun i ↦ i.val % 2 = 0)
    have heq : (Finset.univ.filter fun i : Fin r ↦ ¬(i.val % 2 = 0)) =
        Finset.univ.filter fun i : Fin r ↦ i.val % 2 = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← heq]
    simpa using h
  rw [card_fin_mod2_eq_zero] at hcomp
  omega

private lemma card_posRunBox_split_sum {r n w : ℕ} (hr : 2 ≤ r) (hw0 : 0 < w) (hwn : w < n)
    (b : Fin 2) :
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 n).filter fun u : Fin r → ℕ ↦
      (∑ i : Fin r with ((altBinWord b r)[i.1]'(by simp [altBinWord]) = 1), u i) = w ∧
        (∑ i : Fin r, u i) = n).card =
      if b = 1 then
        (w - 1).choose ((r + 1) / 2 - 1) * (n - w - 1).choose (r / 2 - 1)
      else
        (w - 1).choose (r / 2 - 1) * (n - w - 1).choose ((r + 1) / 2 - 1) := by
  classical
  let S₁ : Finset (Fin r) := Finset.univ.filter fun i ↦
    (altBinWord b r)[i.1]'(by simp [altBinWord]) = 1
  let S₀ : Finset (Fin r) := Finset.univ.filter fun i ↦
    (altBinWord b r)[i.1]'(by simp [altBinWord]) ≠ 1
  have hpart : S₁ ∪ S₀ = Finset.univ ∧ Disjoint S₁ S₀ := by
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1⟩
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hS1_eq : S₁ = Finset.univ.filter fun i : Fin r ↦ i.val % 2 = if b = 1 then 0 else 1 := by
    ext i
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, altBinWord, List.getElem_ofFn]
    rcases fin2_cases b with rfl | rfl <;> split_ifs <;> simp_all
  have hS0_eq : S₀ = Finset.univ.filter fun i : Fin r ↦ i.val % 2 = if b = 1 then 1 else 0 := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, altBinWord, List.getElem_ofFn]
    rcases fin2_cases b with rfl | rfl <;> split_ifs <;> simp_all
  have hm₁ : S₁.card = if b = 1 then (r + 1) / 2 else r / 2 := by
    rw [hS1_eq]
    rcases fin2_cases b with rfl | rfl
    · simpa using card_fin_mod2_eq_one r
    · simpa using card_fin_mod2_eq_zero r
  have hm₀ : S₀.card = if b = 1 then r / 2 else (r + 1) / 2 := by
    rw [hS0_eq]
    rcases fin2_cases b with rfl | rfl
    · simpa using card_fin_mod2_eq_zero r
    · simpa using card_fin_mod2_eq_one r
  let e₁ := S₁.orderIsoOfFin hm₁
  let e₀ := S₀.orderIsoOfFin hm₀
  let P₁ := Combinatorics.posCompositionsOfLength (if b = 1 then (r + 1) / 2 else r / 2) w
  let P₀ := Combinatorics.posCompositionsOfLength (if b = 1 then r / 2 else (r + 1) / 2) (n - w)
  have hP₁ : P₁.card = (w - 1).choose ((if b = 1 then (r + 1) / 2 else r / 2) - 1) := by
    refine Combinatorics.card_posCompositionsOfLength_of_one_le ?_ hw0
    split_ifs <;> omega
  have hP₀ : P₀.card = (n - w - 1).choose ((if b = 1 then r / 2 else (r + 1) / 2) - 1) := by
    refine Combinatorics.card_posCompositionsOfLength_of_one_le ?_ (by omega)
    split_ifs <;> omega
  have hprod : (P₁ ×ˢ P₀).card =
      if b = 1 then (w - 1).choose ((r + 1) / 2 - 1) * (n - w - 1).choose (r / 2 - 1)
      else (w - 1).choose (r / 2 - 1) * (n - w - 1).choose ((r + 1) / 2 - 1) := by
    rw [Finset.card_product, hP₁, hP₀]
    rcases fin2_cases b with rfl | rfl <;> simp
  rw [← hprod]
  refine Finset.card_bij
    (fun u _ ↦ (List.ofFn (fun j ↦ u (e₁ j).1), List.ofFn (fun j ↦ u (e₀ j).1))) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_box, hw1, hwn_sum⟩
    have hu_pos : ∀ i : Fin r, 1 ≤ u i := fun i ↦
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu_box i)).1
    have hsum_split : (∑ i ∈ S₁, u i) + (∑ i ∈ S₀, u i) = ∑ i : Fin r, u i := by
      rw [← Finset.sum_union hpart.2, hpart.1]
    have hsum0 : ∑ i ∈ S₀, u i = n - w := by
      change (∑ i ∈ S₁, u i) = w at hw1
      omega
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Combinatorics.mem_posCompositionsOfLength_iff]
      refine ⟨by simp, fun a ha ↦ ?_, ?_⟩
      · rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hu_pos _
      · rw [List.sum_ofFn]
        calc ∑ j, u (e₁ j).1 = ∑ t : S₁, u t.1 := Fintype.sum_equiv e₁.toEquiv _ _ fun _ ↦ rfl
          _ = ∑ t ∈ S₁, u t := Finset.sum_coe_sort S₁ _
          _ = w := hw1
    · rw [Combinatorics.mem_posCompositionsOfLength_iff]
      refine ⟨by simp, fun a ha ↦ ?_, ?_⟩
      · rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hu_pos _
      · rw [List.sum_ofFn]
        calc ∑ j, u (e₀ j).1 = ∑ t : S₀, u t.1 := Fintype.sum_equiv e₀.toEquiv _ _ fun _ ↦ rfl
          _ = ∑ t ∈ S₀, u t := Finset.sum_coe_sort S₀ _
          _ = n - w := hsum0
  · intro u₁ _ u₂ _ heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    funext i
    by_cases hi : i ∈ S₁
    · let j := e₁.symm ⟨i, hi⟩
      have hj : (e₁ j).1 = i := by simp [j]
      have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) hfst
      simpa [hj] using hget
    · have hi0 : i ∈ S₀ := by
        have huniv : i ∈ S₁ ∪ S₀ := hpart.1.symm ▸ Finset.mem_univ i
        exact (Finset.mem_union.mp huniv).resolve_left hi
      let j := e₀.symm ⟨i, hi0⟩
      have hj : (e₀ j).1 = i := by simp [j]
      have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) hsnd
      simpa [hj] using hget
  · rintro ⟨l₁, l₀⟩ hl
    rcases Finset.mem_product.mp hl with ⟨hl₁, hl₀⟩
    rw [Combinatorics.mem_posCompositionsOfLength_iff] at hl₁ hl₀
    let uFun : Fin r → ℕ := fun i ↦
      if hi : i ∈ S₁ then l₁[(e₁.symm ⟨i, hi⟩).1]'(hl₁.1.symm ▸ (e₁.symm ⟨i, hi⟩).isLt)
      else l₀[(e₀.symm ⟨i, (Finset.mem_union.mp (hpart.1.symm ▸ Finset.mem_univ i)).resolve_left
        hi⟩).1]'(hl₀.1.symm ▸ (e₀.symm ⟨i, _⟩).isLt)
    have huPos : ∀ i : Fin r, 1 ≤ uFun i := fun i ↦ by
      dsimp only [uFun]
      by_cases hi : i ∈ S₁
      · rw [dite_eq_left hi]; exact hl₁.2.1 _ (List.getElem_mem _)
      · rw [dite_eq_right hi]; exact hl₀.2.1 _ (List.getElem_mem _)
    have hsum1 : ∑ i ∈ S₁, uFun i = w := by
      calc ∑ i ∈ S₁, uFun i = ∑ t : S₁, uFun t.1 := (Finset.sum_coe_sort S₁ _).symm
        _ = ∑ j, uFun (e₁ j).1 := (Fintype.sum_equiv e₁.toEquiv _ _ fun _ ↦ rfl).symm
        _ = ∑ j : Fin (if b = 1 then (r + 1) / 2 else r / 2), l₁[j.1]'(hl₁.1.symm ▸ j.isLt) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem : (e₁ j).1 ∈ S₁ := (e₁ j).2
            simp [uFun, hmem]
        _ = l₁.sum := by
            rw [← List.sum_ofFn (f := fun j : Fin _ ↦ l₁[j.1]'(hl₁.1.symm ▸ j.isLt))]
            congr 1; refine List.ext_getElem (by simp [hl₁.1]) fun k _ _ ↦ by simp
        _ = w := hl₁.2.2
    have hsum0 : ∑ i ∈ S₀, uFun i = n - w := by
      calc ∑ i ∈ S₀, uFun i = ∑ t : S₀, uFun t.1 := (Finset.sum_coe_sort S₀ _).symm
        _ = ∑ j, uFun (e₀ j).1 := (Fintype.sum_equiv e₀.toEquiv _ _ fun _ ↦ rfl).symm
        _ = ∑ j : Fin (if b = 1 then r / 2 else (r + 1) / 2), l₀[j.1]'(hl₀.1.symm ▸ j.isLt) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem : (e₀ j).1 ∈ S₀ := (e₀ j).2
            have hnot : (e₀ j).1 ∉ S₁ := fun hm ↦ Finset.disjoint_left.mp hpart.2 hm hmem
            simp [uFun, hnot]
        _ = l₀.sum := by
            rw [← List.sum_ofFn (f := fun j : Fin _ ↦ l₀[j.1]'(hl₀.1.symm ▸ j.isLt))]
            congr 1; refine List.ext_getElem (by simp [hl₀.1]) fun k _ _ ↦ by simp
        _ = n - w := hl₀.2.2
    have hsum_all : ∑ i : Fin r, uFun i = n := by
      rw [← hpart.1, Finset.sum_union hpart.2, hsum1, hsum0]
      omega
    have huBox : uFun ∈ Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 n := by
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨huPos i, ?_⟩
      have hle : uFun i ≤ ∑ j : Fin r, uFun j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨uFun, Finset.mem_filter.mpr ⟨huBox, hsum1, hsum_all⟩, Prod.ext ?_ ?_⟩
    · refine List.ext_getElem (by simp [hl₁.1]) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_ofFn, uFun, (e₁ ⟨k, by simpa using hk1⟩).2, ↓reduceDIte]
      simp
    · refine List.ext_getElem (by simp [hl₀.1]) fun k hk1 hk2 ↦ ?_
      have hmem : (e₀ ⟨k, by simpa using hk1⟩).1 ∈ S₀ := (e₀ ⟨k, by simpa using hk1⟩).2
      have hnot : (e₀ ⟨k, by simpa using hk1⟩).1 ∉ S₁ :=
        fun hm ↦ Finset.disjoint_left.mp hpart.2 hm hmem
      simp only [List.getElem_ofFn, uFun, hnot, ↓reduceDIte]
      simp

private lemma count_one_ofFn_eq_hammingNorm {n : ℕ} (x : Fin n → Fin 2) :
    (List.ofFn x).count 1 = hammingNorm x := by
  have hof_cnt : (List.ofFn x).count 1 = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih fun i ↦ x i.succ]
      rcases fin2_cases (x 0) with h | h <;> simp [h, add_comm]
  rw [hof_cnt, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases fin2_cases (x i) with h | h <;> simp [h]

/-- Lemma 4.3 (`lem_GSPB2`): exact number of binary sequences of length `n ≥ 1` with `r` runs and
Hamming weight `w`. -/
theorem card_binSeq_numRuns_hammingNorm_eq {n : ℕ} (hn : 1 ≤ n) (r w : ℕ) :
    (Finset.univ.filter fun x : Fin n → Fin 2 ↦
      (List.ofFn x).numRuns = r ∧ hammingNorm x = w).card = binRunWeightCount n r w := by
  classical
  rw [binRunWeightCount_def]
  have hwt_le : ∀ x : Fin n → Fin 2, hammingNorm x ≤ n := fun x ↦ by
    simpa [hammingNorm] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)
  have hrun_pos : ∀ x : Fin n → Fin 2, 1 ≤ (List.ofFn x).numRuns := fun x ↦
    one_le_numRuns_ofFn hn x
  by_cases hr1 : r = 1
  · subst hr1
    by_cases hw : w = 0 ∨ w = n
    · simp only [hw, true_and, ↓reduceIte]
      rcases hw with rfl | hwn
      · have huniq : (Finset.univ.filter fun x : Fin n → Fin 2 ↦
            (List.ofFn x).numRuns = 1 ∧ hammingNorm x = 0) = {fun _ ↦ 0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h0⟩; exact hammingNorm_eq_zero.mp h0
          · rintro rfl
            refine ⟨?_, by simp [hammingNorm]⟩
            have hof : List.ofFn (fun _ : Fin n ↦ (0 : Fin 2)) = List.replicate n 0 := by simp
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            rw [hof, List.numRuns_def, List.collapse_replicate_succ, List.length_singleton]
        rw [huniq, Finset.card_singleton]
      · rw [hwn]
        have huniq : (Finset.univ.filter fun x : Fin n → Fin 2 ↦
            (List.ofFn x).numRuns = 1 ∧ hammingNorm x = n) = {fun _ ↦ 1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hn_eq⟩
            have hall : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa [hammingNorm] using hn_eq)
            funext i
            have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
              rw [hall]; exact Finset.mem_univ i
            exact bin_eq_one_of_ne_zero (Finset.mem_filter.mp hmem).2
          · rintro rfl
            refine ⟨?_, by simp [hammingNorm]⟩
            have hof : List.ofFn (fun _ : Fin n ↦ (1 : Fin 2)) = List.replicate n 1 := by simp
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            rw [hof, List.numRuns_def, List.collapse_replicate_succ, List.length_singleton]
        rw [huniq, Finset.card_singleton]
    · simp only [true_and, hw, ↓reduceIte]
      have hnot2 : ¬(2 ≤ 1 ∧ 0 < w ∧ w < n) := by omega
      simp only [hnot2, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hrx, hwx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hstep : ∀ k : Fin m, x k.castSucc = x k.succ := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨k, hk⟩
        have hlt : 1 < (List.ofFn x).numRuns := by
          rw [numRuns_ofFn_eq_one_add_card_adj_ne (Nat.succ_pos m)]
          have hpos : 0 < (Finset.univ.filter fun k : Fin m ↦
              x ⟨k.val, by omega⟩ ≠ x ⟨k.val + 1, by omega⟩).card :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          exact Nat.lt_add_of_pos_right hpos
        omega
      have hconst : ∀ t : ℕ, ∀ i : Fin (m + 1), i.val = t → x i = x 0 := by
        intro t
        induction t with
        | zero => intro i hi; exact congrArg x (Fin.ext hi)
        | succ t' ih =>
          intro i hi
          have ht'_lt : t' < m := by have := i.isLt; omega
          let j : Fin m := ⟨t', ht'_lt⟩
          have h1 := ih j.castSucc rfl
          have h2 := hstep j
          have hjeq : i = j.succ := Fin.ext hi
          rw [hjeq, ← h2, h1]
      rcases fin2_cases (x 0) with hz | ho
      · apply hw; left
        have hzero : x = fun _ ↦ 0 := funext fun i ↦ (hconst i.val i rfl).trans hz
        rw [← hwx, hzero]
        simp [hammingNorm]
      · apply hw; right
        have hone : x = fun _ ↦ 1 := funext fun i ↦ (hconst i.val i rfl).trans ho
        rw [← hwx, hone, hammingNorm]
        simp
  · by_cases hr2 : 2 ≤ r ∧ 0 < w ∧ w < n
    · have hne1 : ¬(r = 1 ∧ (w = 0 ∨ w = n)) := fun h ↦ hr1 h.1
      simp only [hne1, ↓reduceIte, hr2]
      rcases hr2 with ⟨hr2, hw0, hwn⟩
      have h1r : 1 ≤ r := by omega
      let f_box : Fin 2 → Finset (Fin r → ℕ) := fun b ↦
        (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 n).filter fun u ↦
          (∑ i : Fin r with ((altBinWord b r)[i.1]'(by simp [altBinWord]) = 1), u i) = w ∧
            (∑ i : Fin r, u i) = n
      have hbij :
          (Finset.univ.filter fun x : Fin n → Fin 2 ↦
            (List.ofFn x).numRuns = r ∧ hammingNorm x = w).card =
            ((Finset.univ : Finset (Fin 2)).sigma f_box).card := by
        refine Finset.card_bij
          (fun x hx ↦
            let hr_x : (List.ofFn x).collapse.length = r := (Finset.mem_filter.mp hx).2.1
            let p := List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x, hr_x⟩
            ⟨p.1.1[0]'(by rw [p.1.2.1]; exact h1r), p.2.1⟩) ?_ ?_ ?_
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hrx, hwx⟩
          dsimp only
          set p := List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x, hrx⟩
          set b := p.1.1[0]'(by rw [p.1.2.1]; exact h1r)
          have hsum_rl : (List.ofFn x).runLengths.sum = n := by
            rw [List.sum_runLengths, List.length_ofFn]
          have hof_rl : (List.ofFn x).runLengths = List.ofFn p.2.1 := by
            have hcol : (List.ofFn x).collapse.length = r := by simpa [List.numRuns_def] using hrx
            refine List.ext_getElem (by simp [p, List.runLengths_length, hcol]) fun i hi1 hi2 ↦ ?_
            simp [p, List.runSkeletonEquiv_apply_snd_apply]
          have hlen_sum : ∑ i : Fin r, p.2.1 i = n := by
            rw [← List.sum_ofFn, ← hof_rl, hsum_rl]
          have hbox_mem : p.2.1 ∈ Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 n := by
            refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨p.2.2 i, ?_⟩
            have hle := Finset.single_le_sum (f := p.2.1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
            omega
          refine Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hbox_mem, ?_, hlen_sum⟩⟩
          have hexp : List.ofFn x = List.expandRuns (altBinWord b r)
              (fun i : Fin (altBinWord b r).length ↦ p.2.1 (i.cast (by simp [altBinWord]))) := by
            have h1 := ((List.runSkeletonEquiv (Fin 2) r).symm_apply_apply ⟨List.ofFn x, hrx⟩)
            have hval := congrArg Subtype.val h1
            change ((List.runSkeletonEquiv (Fin 2) r).symm p).1 = List.ofFn x at hval
            rw [List.runSkeletonEquiv_symm_apply_val] at hval
            have hc : p.1.1 = altBinWord b r := smirnov_fin2_eq_altBinWord h1r p.1
            have hcast :
                List.expandRuns p.1.1 (fun i ↦ p.2.1 (i.cast p.1.2.1)) =
                  List.expandRuns (altBinWord b r)
                    (fun i : Fin (altBinWord b r).length ↦
                      p.2.1 (i.cast (by simp [altBinWord]))) := by
              clear hval
              generalize_proofs h_p h_a
              revert h_p
              rw [hc]
              intro h_p
              rfl
            exact hval.symm.trans hcast
          have hcnt : (List.ofFn x).count 1 = w := hwx ▸ count_one_ofFn_eq_hammingNorm x
          rw [hexp, List.count_expandRuns] at hcnt
          rw [← hcnt, Finset.sum_filter, Finset.sum_filter]
          refine Fintype.sum_equiv (finCongr (by simp [altBinWord])) _ _ fun i ↦ ?_
          dsimp
          rfl
        · intro x₁ hx₁ x₂ hx₂ heq
          have hr₁ : (List.ofFn x₁).collapse.length = r := (Finset.mem_filter.mp hx₁).2.1
          have hr₂ : (List.ofFn x₂).collapse.length = r := (Finset.mem_filter.mp hx₂).2.1
          have hb_eq :
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).1.1[0]'(by
                rw [(List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).1.2.1]; exact h1r) =
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).1.1[0]'(by
                rw [(List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).1.2.1]; exact h1r) :=
            congrArg Sigma.fst heq
          have hp2_val_eq :
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).2.1 =
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).2.1 :=
            eq_of_heq (Sigma.ext_iff.mp heq).2
          have hp2_eq :
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).2 =
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).2 :=
            Subtype.ext hp2_val_eq
          have hp1_eq :
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).1 =
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).1 := by
            apply Subtype.ext
            have hs1 := smirnov_fin2_eq_altBinWord h1r
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₁, hr₁⟩).1
            have hs2 := smirnov_fin2_eq_altBinWord h1r
              (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x₂, hr₂⟩).1
            exact hs1.trans ((congrArg (fun b ↦ altBinWord b r) hb_eq).trans hs2.symm)
          have hinj := (List.runSkeletonEquiv (Fin 2) r).injective (Prod.ext hp1_eq hp2_eq)
          exact List.ofFn_injective (congrArg Subtype.val hinj)
        · rintro ⟨b, uFun⟩ hbu
          rcases Finset.mem_sigma.mp hbu with ⟨_, hu⟩
          rcases Finset.mem_filter.mp hu with ⟨hu_box, hw_sum, hlen_sum⟩
          let u : Combinatorics.PosRunTuple r := ⟨uFun, fun i ↦
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu_box i)).1⟩
          let c : List.SmirnovWordsOfLength (Fin 2) r :=
            ⟨altBinWord b r, by simp [altBinWord], altBinWord_isChain b r⟩
          let l := ((List.runSkeletonEquiv (Fin 2) r).symm (c, u)).1
          have hl_len : l.length = n := by
            change ((List.runSkeletonEquiv (Fin 2) r).symm (c, u)).1.length = n
            rw [List.runSkeletonEquiv_symm_apply_val, length_expandRuns_eq_sum]
            exact (Fintype.sum_equiv (finCongr c.2.1) (fun i : Fin c.1.length ↦ uFun (i.cast c.2.1))
              uFun (fun _ ↦ rfl)).trans hlen_sum
          let x : Fin n → Fin 2 := fun i ↦ l[i.1]'(by omega)
          have hof_x : List.ofFn x = l :=
            List.ext_getElem (by simp [hl_len]) fun i _ _ ↦ by simp [x]
          have hnum : (List.ofFn x).numRuns = r := by
            rw [hof_x, List.numRuns_def]
            exact ((List.runSkeletonEquiv (Fin 2) r).symm (c, u)).2
          have hwt_x : hammingNorm x = w := by
            have hcnt : l.count 1 = w := by
              change ((List.runSkeletonEquiv (Fin 2) r).symm (c, u)).1.count 1 = w
              rw [List.runSkeletonEquiv_symm_apply_val, List.count_expandRuns, ← hw_sum,
                Finset.sum_filter, Finset.sum_filter]
              refine Fintype.sum_equiv (finCongr (by simp [c, altBinWord])) _ _ fun i ↦ ?_
              simp [c, u]
            rw [← count_one_ofFn_eq_hammingNorm x, hof_x, hcnt]
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnum, hwt_x⟩, ?_⟩
          have heqv : List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x, hnum⟩ = (c, u) := by
            have hsub : (⟨List.ofFn x, hnum⟩ : List.WordsWithRuns (Fin 2) r) =
                (List.runSkeletonEquiv (Fin 2) r).symm (c, u) := Subtype.ext hof_x
            rw [hsub, Equiv.apply_symm_apply]
          have hb_x : (List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x, hnum⟩).1.1[0]'(by
              rw [(List.runSkeletonEquiv (Fin 2) r ⟨List.ofFn x, hnum⟩).1.2.1]; exact h1r) = b := by
            simp [heqv, c, altBinWord]
          refine Sigma.ext hb_x (heq_of_eq ?_)
          exact congrArg (fun q ↦ q.2.1) heqv
      rw [hbij, Finset.card_sigma, Fin.sum_univ_two]
      have hf0 := card_posRunBox_split_sum hr2 hw0 hwn 0
      have hf1 := card_posRunBox_split_sum hr2 hw0 hwn 1
      change (f_box 0).card + (f_box 1).card = _
      rw [hf0, hf1]
      simp [add_comm]
    · have hne1 : ¬(r = 1 ∧ (w = 0 ∨ w = n)) := fun h ↦ hr1 h.1
      simp only [hne1, ↓reduceIte, hr2]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hrx, hwx⟩
      have hpos := hrun_pos x
      have hle := hwt_le x
      by_cases hw0 : w = 0
      · subst hw0
        have hx0 : x = 0 := hammingNorm_eq_zero.mp hwx
        have hx0' : x = fun _ ↦ 0 := hx0
        have hof : List.ofFn x = List.replicate n 0 := by simp [hx0']
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        rw [hof, List.numRuns_def, List.collapse_replicate_succ, List.length_singleton] at hrx
        omega
      · by_cases hwn : w = n
        · rw [hwn] at hwx
          have hall : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [hammingNorm] using hwx)
          have hx1 : x = fun _ ↦ 1 := funext fun i ↦ by
            have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
              rw [hall]; exact Finset.mem_univ i
            exact bin_eq_one_of_ne_zero (Finset.mem_filter.mp hmem).2
          have hof : List.ofFn x = List.replicate n 1 := by simp [hx1]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
          rw [hof, List.numRuns_def, List.collapse_replicate_succ, List.length_singleton] at hrx
          omega
        · omega

end Lemma43

/-! ### 2. Theorem 4.4 (Generalized sphere-packing bound) and Lemma 4.5 (`|V_{2,k,n}|`) -/

section Theorem44AndLemma45

/-- Characterization of `delOutputSpace q k n` in terms of `delTailExtensions`. -/
theorem mem_delOutputSpace_iff_mem_delTailExtensions {q k n : ℕ} (hk : 1 ≤ k)
    {v : (i : Fin k) → Fin (n - firstDelVec k i) → Fin q} :
    v ∈ delOutputSpace q k n ↔
      (delOutputEquiv hk v).2 ∈ delTailExtensions hk (delOutputEquiv hk v).1 := by
  rw [mem_delOutputSpace_iff, mem_delTailExtensions_iff]
  constructor
  · rintro ⟨s, hs⟩
    rw [mem_delTupleBall_iff] at hs
    refine ⟨s, ?_, fun i ↦ ?_⟩
    · obtain ⟨f, hf⟩ := hs ⟨0, hk⟩
      have hlen0 : n - 1 = n - firstDelVec k ⟨0, hk⟩ := by simp
      refine ⟨(Fin.castOrderIso hlen0).toOrderEmbedding.trans f, funext fun j ↦ ?_⟩
      rw [delOutputEquiv_apply_fst]
      exact congrFun hf (j.cast hlen0)
    · have his := hs ⟨i.val + 1, by omega⟩
      have hcast_len : n - firstDelVec k ⟨i.val + 1, by omega⟩ = n := by simp
      obtain ⟨f, hf⟩ := his
      let f' : Fin n ↪o Fin n := (Fin.castOrderIso hcast_len).toOrderEmbedding.trans f
      have hf' : (fun j : Fin n ↦ (delOutputEquiv hk v).2 i j) =
          seqRow s ⟨i.val + 1, by omega⟩ ∘ f' := by
        funext j
        rw [delOutputEquiv_apply_snd]
        exact congrFun hf (j.cast hcast_len.symm)
      exact (isSubseqOf_same_length_iff.mp ⟨f', hf'⟩).symm
  · rintro ⟨s, hs0, hstail⟩
    refine ⟨s, mem_delTupleBall_iff.mpr fun i ↦ ?_⟩
    by_cases hi : i.val = 0
    · have hieq : i = ⟨0, hk⟩ := Fin.ext hi
      subst hieq
      obtain ⟨f, hf⟩ := hs0
      have hlen0 : n - firstDelVec k ⟨0, hk⟩ = n - 1 := by simp
      refine ⟨(Fin.castOrderIso hlen0).toOrderEmbedding.trans f, funext fun j ↦ ?_⟩
      have hcon := congrFun hf (j.cast hlen0)
      rw [delOutputEquiv_apply_fst] at hcon
      exact hcon
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (k - 1), i = ⟨i'.val + 1, by omega⟩ :=
        ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have htail := hstail i'
      have hcast_len : n - firstDelVec k ⟨i'.val + 1, by omega⟩ = n := by simp
      refine ⟨(Fin.castOrderIso hcast_len).toOrderEmbedding, funext fun j ↦ ?_⟩
      have h1 := congrFun htail (j.cast hcast_len)
      rw [delOutputEquiv_apply_snd] at h1
      exact h1.symm

private lemma card_delOutputSpace_eq_sum_delTailExtensions {q k n : ℕ} (hk : 1 ≤ k) :
    (delOutputSpace q k n).card =
      ∑ y : Fin (n - 1) → Fin q, (delTailExtensions hk y).card := by
  classical
  have hbij : (delOutputSpace q k n).card =
      ((Finset.univ : Finset (Fin (n - 1) → Fin q)).sigma fun y ↦
        delTailExtensions hk y).card := by
    refine Finset.card_bij
      (fun v _ ↦ ⟨(delOutputEquiv hk v).1, (delOutputEquiv hk v).2⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        (mem_delOutputSpace_iff_mem_delTailExtensions hk).mp hv⟩
    · intro v₁ _ v₂ _ heq
      have hfst : (delOutputEquiv hk v₁).1 = (delOutputEquiv hk v₂).1 := congrArg Sigma.fst heq
      have hsnd : (delOutputEquiv hk v₁).2 = (delOutputEquiv hk v₂).2 :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      exact (delOutputEquiv hk).injective (Prod.ext hfst hsnd)
    · rintro ⟨y, tail⟩ hmem
      have htail := (Finset.mem_sigma.mp hmem).2
      have h_eq := (delOutputEquiv hk).apply_symm_apply (y, tail)
      have h1 : (delOutputEquiv hk ((delOutputEquiv hk).symm (y, tail))).1 = y :=
        congrArg Prod.fst h_eq
      have h2 : (delOutputEquiv hk ((delOutputEquiv hk).symm (y, tail))).2 = tail :=
        congrArg Prod.snd h_eq
      refine ⟨(delOutputEquiv hk).symm (y, tail), ?_, Sigma.ext h1 (heq_of_eq h2)⟩
      rw [mem_delOutputSpace_iff_mem_delTailExtensions hk, h1, h2]
      exact htail
  rw [hbij, Finset.card_sigma]

private lemma sum_binSeq_partition {m : ℕ} (hm : 1 ≤ m) {M : Type*} [AddCommMonoid M]
    (g : (Fin m → Fin 2) → M) (hval : ℕ → ℕ → M)
    (hg : ∀ y : Fin m → Fin 2, g y = hval (hammingNorm y) (List.ofFn y).numRuns) :
    (∑ y : Fin m → Fin 2, g y) =
      ∑ w ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 1 (2 * w + 1),
        binRunWeightCount m r w • hval w r := by
  classical
  let F (w r : ℕ) : Finset (Fin m → Fin 2) :=
    Finset.univ.filter fun y ↦ hammingNorm y = w ∧ (List.ofFn y).numRuns = r
  have hdisj_w : ((Finset.Icc 0 m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun w ↦ (Finset.Icc 1 (2 * w + 1)).biUnion (F w) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_biUnion.mp hy₁ with ⟨_, _, hfy₁⟩
    rcases Finset.mem_biUnion.mp hy₂ with ⟨_, _, hfy₂⟩
    exact hne ((Finset.mem_filter.mp hfy₁).2.1.symm.trans (Finset.mem_filter.mp hfy₂).2.1)
  have hdisj_r : ∀ w : ℕ, ((Finset.Icc 1 (2 * w + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (F w) := by
    intro w r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.2.symm.trans (Finset.mem_filter.mp hy₂).2.2)
  have huniv_eq : (Finset.univ : Finset (Fin m → Fin 2)) =
      (Finset.Icc 0 m).biUnion fun w ↦ (Finset.Icc 1 (2 * w + 1)).biUnion (F w) := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, F, Finset.mem_filter,
      true_and, true_iff]
    have hw_le : hammingNorm y ≤ m := by
      simpa [hammingNorm] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
        (fun i ↦ y i ≠ 0)
    exact ⟨hammingNorm y, ⟨Nat.zero_le _, hw_le⟩, (List.ofFn y).numRuns,
      ⟨one_le_numRuns_ofFn hm y, numRuns_ofFn_le_two_mul_hammingNorm_add_one hm y⟩, rfl, rfl⟩
  conv_lhs => rw [huniv_eq, Finset.sum_biUnion hdisj_w]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_biUnion (hdisj_r w)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : ∑ y ∈ F w r, g y = ∑ _y ∈ F w r, hval w r :=
    Finset.sum_congr rfl fun y hy ↦ by
      rcases (Finset.mem_filter.mp hy).2 with ⟨rfl, rfl⟩
      exact hg y
  rw [hterm, Finset.sum_const]
  have hfilt_eq : F w r = (Finset.univ.filter fun y : Fin m → Fin 2 ↦
      (List.ofFn y).numRuns = r ∧ hammingNorm y = w) := by
    ext y; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfilt_eq, card_binSeq_numRuns_hammingNorm_eq hm r w]

/-- Theorem 4.4 (`thm_GSPBdel`): non-asymptotic generalized sphere-packing bound for binary
`(1, 0, ..., 0)`-CDCCs (`1 ≤ k`). -/
theorem maxDelCodeCard_le_gspb {k n : ℕ} (hk : 1 ≤ k) :
    (maxDelCodeCard 2 k n (firstDelVec k) : ℝ) ≤
      ∑ w ∈ Finset.Icc 0 (n - 1), ∑ r ∈ Finset.Icc 1 (2 * w + 1),
        (binRunWeightCount (n - 1) r w : ℝ) * (delTailExtCount n k w : ℝ) / (r : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcard : maxDelCodeCard 2 k 0 (firstDelVec k) ≤ 1 := by
      refine maxDelCodeCard_le_of_forall fun C _ ↦ ?_
      have huniq : Fintype.card (OrderedSeq 2 k 0) = 1 := by simp
      exact (Finset.card_le_univ C).trans_eq huniq
    have hle1 : (maxDelCodeCard 2 k 0 (firstDelVec k) : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa [binRunWeightCount_def, delTailExtCount_def] using hle1
  by_cases hn1 : n = 1
  · subst hn1
    have hcard : maxDelCodeCard 2 k 1 (firstDelVec k) ≤ k := by
      refine maxDelCodeCard_le_of_forall fun C hC ↦ ?_
      let f : OrderedSeq 2 k 1 → OrderedLetter 2 (k - 1) := fun c ↦
        ⟨fun i ↦ (c 0).vec ⟨i.val + 1, by omega⟩, fun a b hab ↦
          (c 0).mono (Fin.le_def.mpr (by dsimp; exact Nat.add_le_add_right hab 1))⟩
      have hinj : Set.InjOn f C := by
        intro c₁ hc₁ c₂ hc₂ heq
        let y : (i : Fin k) → Fin (1 - firstDelVec k i) → Fin 2 := fun i j ↦
          if hi : i.val = 0 then (j.cast (by simp [hi])).elim0
          else (c₁ 0).vec i
        have hy1 : ∀ i : Fin k, IsSubseqOf (seqRow c₁ i) (y i) := fun i ↦ by
          by_cases hi : i.val = 0
          · refine ⟨⟨⟨fun j : Fin (1 - firstDelVec k i) ↦ (j.cast (by simp [hi])).elim0,
                fun {a} ↦ (a.cast (by simp [hi])).elim0⟩,
                fun {a} ↦ (a.cast (by simp [hi])).elim0⟩,
              funext fun j : Fin (1 - firstDelVec k i) ↦ (j.cast (by simp [hi])).elim0⟩
          · refine ⟨(Fin.castOrderIso (by simp [hi])).toOrderEmbedding, funext fun j ↦ ?_⟩
            have h0 : ((Fin.castOrderIso (by simp [hi])).toOrderEmbedding j) = (0 : Fin 1) :=
              Subsingleton.elim _ (0 : Fin 1)
            dsimp only [y, Function.comp_apply]
            rw [dite_eq_right hi, h0, seqRow_apply]
        have hy2 : ∀ i : Fin k, IsSubseqOf (seqRow c₂ i) (y i) := fun i ↦ by
          by_cases hi : i.val = 0
          · refine ⟨⟨⟨fun j : Fin (1 - firstDelVec k i) ↦ (j.cast (by simp [hi])).elim0,
                fun {a} ↦ (a.cast (by simp [hi])).elim0⟩,
                fun {a} ↦ (a.cast (by simp [hi])).elim0⟩,
              funext fun j : Fin (1 - firstDelVec k i) ↦ (j.cast (by simp [hi])).elim0⟩
          · refine ⟨(Fin.castOrderIso (by simp [hi])).toOrderEmbedding, funext fun j ↦ ?_⟩
            have h0 : ((Fin.castOrderIso (by simp [hi])).toOrderEmbedding j) = (0 : Fin 1) :=
              Subsingleton.elim _ (0 : Fin 1)
            have hvec := congrArg (fun σ : OrderedLetter 2 (k - 1) ↦
              σ.vec ⟨i.val - 1, by omega⟩) heq
            have hieq : (⟨(i.val - 1) + 1, by omega⟩ : Fin k) = i :=
              Fin.ext (by dsimp; omega)
            dsimp only [f] at hvec
            rw [hieq] at hvec
            dsimp only [y, Function.comp_apply]
            rw [dite_eq_right hi, h0, seqRow_apply, hvec]
        exact hC c₁ hc₁ c₂ hc₂ y hy1 hy2
      have hcard_le := Finset.card_le_card_of_injOn f (fun c _ ↦ Finset.mem_univ (f c)) hinj
      rw [Finset.card_univ, card_orderedLetter 2 (k - 1) (by decide), alphabetSize_two,
        Nat.sub_add_cancel hk] at hcard_le
      exact hcard_le
    have hlek : (maxDelCodeCard 2 k 1 (firstDelVec k) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
    simpa [binRunWeightCount_def, delTailExtCount_def] using hlek
  have hn2 : 2 ≤ n := by omega
  refine (maxDelCodeCard_two_le_sum_inv_numRuns hk hn2).trans_eq ?_
  have hbij :
      (∑ v ∈ delOutputSpace 2 k n, (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ)) =
        ∑ y : Fin (n - 1) → Fin 2,
          ((delTailExtensions hk y).card : ℝ) * ((1 : ℝ) / ((List.ofFn y).numRuns : ℝ)) := by
    have hsum_eq :
        (∑ v ∈ delOutputSpace 2 k n, (1 : ℝ) / ((List.ofFn (v ⟨0, hk⟩)).numRuns : ℝ)) =
          ∑ p ∈ (Finset.univ : Finset (Fin (n - 1) → Fin 2)).sigma
              (fun y ↦ delTailExtensions hk y),
            (1 : ℝ) / ((List.ofFn p.1).numRuns : ℝ) := by
      refine Finset.sum_bij
        (fun v _ ↦ ⟨(delOutputEquiv hk v).1, (delOutputEquiv hk v).2⟩) ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          (mem_delOutputSpace_iff_mem_delTailExtensions hk).mp hv⟩
      · intro v₁ _ v₂ _ heq
        have hfst : (delOutputEquiv hk v₁).1 = (delOutputEquiv hk v₂).1 := congrArg Sigma.fst heq
        have hsnd : (delOutputEquiv hk v₁).2 = (delOutputEquiv hk v₂).2 :=
          eq_of_heq (Sigma.ext_iff.mp heq).2
        exact (delOutputEquiv hk).injective (Prod.ext hfst hsnd)
      · rintro ⟨y, tail⟩ hmem
        have h_eq := (delOutputEquiv hk).apply_symm_apply (y, tail)
        have h1 : (delOutputEquiv hk ((delOutputEquiv hk).symm (y, tail))).1 = y :=
          congrArg Prod.fst h_eq
        have h2 : (delOutputEquiv hk ((delOutputEquiv hk).symm (y, tail))).2 = tail :=
          congrArg Prod.snd h_eq
        refine ⟨(delOutputEquiv hk).symm (y, tail), ?_, Sigma.ext h1 (heq_of_eq h2)⟩
        rw [mem_delOutputSpace_iff_mem_delTailExtensions hk, h1, h2]
        exact (Finset.mem_sigma.mp hmem).2
      · intro v _
        have hlist : List.ofFn (v ⟨0, hk⟩) = List.ofFn (delOutputEquiv hk v).1 := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_ofFn, List.getElem_ofFn]
          have hi1' : i < n - firstDelVec k ⟨0, hk⟩ := by simpa using hi1
          have hi2' : i < n - 1 := by simpa using hi2
          change v ⟨0, hk⟩ ⟨i, hi1'⟩ = (delOutputEquiv hk v).1 ⟨i, hi2'⟩
          rw [delOutputEquiv_apply_fst]
          rfl
        rw [hlist]
    rw [hsum_eq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hbij]
  have hpart := sum_binSeq_partition (M := ℝ) (by omega : 1 ≤ n - 1)
    (fun y ↦ ((delTailExtensions hk y).card : ℝ) * ((1 : ℝ) / ((List.ofFn y).numRuns : ℝ)))
    (fun w r ↦ (delTailExtCount n k w : ℝ) / (r : ℝ)) fun y ↦ by
      rw [card_delTailExtensions_eq hk (by omega) y, mul_one_div]
  rw [hpart]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

/-- Variant of Theorem 4.4 using `(fun i ↦ if i = 0 then 1 else 0)` under `[NeZero k]`. -/
theorem maxDelCodeCard_le_gspb' {k n : ℕ} [NeZero k] :
    (maxDelCodeCard 2 k n (fun i ↦ if i = 0 then 1 else 0) : ℝ) ≤
      ∑ w ∈ Finset.Icc 0 (n - 1), ∑ r ∈ Finset.Icc 1 (2 * w + 1),
        (binRunWeightCount (n - 1) r w : ℝ) * (delTailExtCount n k w : ℝ) / (r : ℝ) := by
  simpa [firstDelVec_eq_ite_zero k] using maxDelCodeCard_le_gspb (NeZero.pos k) (n := n)

private lemma card_fin2_hammingNorm (m w : ℕ) :
    (Finset.univ.filter fun y : Fin m → Fin 2 ↦ hammingNorm y = w).card = m.choose w := by
  classical
  have hbij : (Finset.univ.filter fun y : Fin m → Fin 2 ↦ hammingNorm y = w).card =
      ((Finset.univ : Finset (Fin m)).powersetCard w).card := by
    refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun i : Fin m ↦ y i ≠ 0) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ heq
      ext i
      have hi : i ∈ (Finset.univ.filter fun i : Fin m ↦ y₁ i ≠ 0) ↔
          i ∈ (Finset.univ.filter fun i : Fin m ↦ y₂ i ≠ 0) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases fin2_cases (y₁ i) with a | a <;> rcases fin2_cases (y₂ i) with b | b <;> simp_all
    · intro S hS
      let y : Fin m → Fin 2 := fun i ↦ if i ∈ S then 1 else 0
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0) = S := by
          ext i; simp [y]
        rw [hammingNorm, hfilt, (Finset.mem_powersetCard.mp hS).2]
      · ext i; simp [y]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Lemma 4.5 (`lem_errorspace`): exact cardinality of $\mathcal{V}_{2,k,n}$ for `1 ≤ k` and
`1 ≤ n`: $|\mathcal{V}_{2,k,n}| = k(k+1)^{n-1} + (k-1)(k+1)^{n-2}(n-1)$. -/
theorem card_delOutputSpace_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (delOutputSpace 2 k n).card =
      k * (k + 1) ^ (n - 1) + (k - 1) * (k + 1) ^ (n - 2) * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [card_delOutputSpace_eq_sum_delTailExtensions hk]
  have hsum_w :
      (∑ y : Fin (m + 1 - 1) → Fin 2, (delTailExtensions hk (n := m + 1) y).card) =
        ∑ w ∈ Finset.range (m + 1), m.choose w * delTailExtCount (m + 1) k w := by
    let F (w : ℕ) : Finset (Fin m → Fin 2) := Finset.univ.filter fun y ↦ hammingNorm y = w
    have huniv : (Finset.univ : Finset (Fin m → Fin 2)) =
        (Finset.range (m + 1)).biUnion F := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter,
        true_and, true_iff]
      have hle : hammingNorm y ≤ m := by
        simpa [hammingNorm] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
          (fun i ↦ y i ≠ 0)
      exact ⟨hammingNorm y, Nat.lt_succ_of_le hle, rfl⟩
    have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
      intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change (∑ y : Fin m → Fin 2, (delTailExtensions hk (n := m + 1) y).card) = _
    conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hterm : ∑ y ∈ F w, (delTailExtensions hk (n := m + 1) y).card =
        ∑ _y ∈ F w, delTailExtCount (m + 1) k w :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [← (Finset.mem_filter.mp hy).2]
        exact card_delTailExtensions_eq hk hn y
    rw [hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, card_fin2_hammingNorm]
  rw [hsum_w]
  simp only [delTailExtCount_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ w ∈ Finset.range (m + 1), m.choose w * k ^ (m + 1 - w)) = k * (k + 1) ^ m := by
    have hpow := add_pow 1 k m
    rw [add_comm 1 k] at hpow
    simp only [one_pow, one_mul, Nat.cast_id] at hpow
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwm : w ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    rw [show m + 1 - w = (m - w) + 1 by omega, pow_succ']
    ring
  have h2 : (∑ w ∈ Finset.range (m + 1),
      m.choose w * (w * (k - 1) * k ^ (m + 1 - w - 1))) =
      (k - 1) * (k + 1) ^ (m - 1) * m := by
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ']
      simp only [zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      have hpow := add_pow 1 k m'
      rw [add_comm 1 k] at hpow
      simp only [one_pow, one_mul, Nat.cast_id] at hpow
      calc ∑ x ∈ Finset.range (m' + 1),
            (m' + 1).choose (x + 1) * ((x + 1) * (k - 1) * k ^ (m' + 1 - (x + 1)))
          = ∑ x ∈ Finset.range (m' + 1),
              ((m' + 1) * m'.choose x) * (k - 1) * k ^ (m' - x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hmul : (m' + 1).choose (x + 1) * (x + 1) = (m' + 1) * m'.choose x := by
              rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
            calc (m' + 1).choose (x + 1) * ((x + 1) * (k - 1) * k ^ (m' + 1 - (x + 1)))
                = ((m' + 1).choose (x + 1) * (x + 1)) * (k - 1) * k ^ (m' - x) := by
                  rw [Nat.succ_sub_succ_eq_sub]; ring
              _ = ((m' + 1) * m'.choose x) * (k - 1) * k ^ (m' - x) := by rw [hmul]
        _ = (k - 1) * (∑ x ∈ Finset.range (m' + 1), k ^ (m' - x) * m'.choose x) * (m' + 1) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (k - 1) * (k + 1) ^ m' * (m' + 1) := by rw [← hpow]
  rw [h1, h2]
  simp

/-- Remark identity (`ll. 870`): $\sum_{w=0}^{n-1} \sum_{r=1}^{2w+1}
c(n-1; r; w) \cdot t(n, k; w) = |\mathcal{V}_{2,k,n}|$ for `1 ≤ k`, `2 ≤ n`. -/
theorem sum_binRunWeightCount_mul_delTailExtCount {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (∑ w ∈ Finset.Icc 0 (n - 1), ∑ r ∈ Finset.Icc 1 (2 * w + 1),
      binRunWeightCount (n - 1) r w * delTailExtCount n k w) = (delOutputSpace 2 k n).card := by
  rw [card_delOutputSpace_eq_sum_delTailExtensions hk]
  have hpart := sum_binSeq_partition (M := ℕ) (by omega : 1 ≤ n - 1)
    (fun y ↦ (delTailExtensions hk y).card)
    (fun w _ ↦ delTailExtCount n k w) fun y ↦ card_delTailExtensions_eq hk (by omega) y
  rw [hpart]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_eq_mul]

end Theorem44AndLemma45

end Papers.arxiv_2602_16406
