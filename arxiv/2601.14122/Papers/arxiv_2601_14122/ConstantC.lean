module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul,
   "$Q_p$-weighted zero-sum constants", arXiv:2601.14122, https://arxiv.org/abs/2601.14122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14122.ConstantE

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Determining `C_{Q_p, 1}`

This module formalizes Section 3 of Krishnendu Paul and Shameek Paul,
*"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`), determining the exact value of
`C_{Q_p, 1}` for every odd prime `p` (`6` if `p ≡ 1 (mod 4)`, and `9` if `p ≡ 3 (mod 4)`) under
standard Lean axioms.

## Main declarations

- **Two-zero / three-nonzero completion (`p ≡ 1 (mod 4)`, `p ≥ 7`) and `p = 5` counterexample**:
  `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_of_two_zeros_three_nonzero` and
  `not_isWeightedZeroSumSeq_quadResidues_five_counterexample`.
- **Distinct nonzero triple weight-sum avoidance (`p ≥ 11`)**:
  `exists_quadResidues_triple_sum_ne_zero`.
- **Minimum length and general lower bounds**:
  `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet`,
  `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet`,
  `six_le_constC_quadResidues_oneSet`, and `nine_le_constC_quadResidues_oneSet`.
- **Same-coset two-term cancellation (`p ≡ 1 (mod 4)`)**:
  `zero_mem_add_mul_quadResidues_of_sameQuadCoset`.
- **Exact evaluations of `C_{Q_p, 1}`**:
  `constC_quadResidues_oneSet_mod_four_eq_one_ne_five`, `constC_quadResidues_oneSet_five`,
  `constC_quadResidues_oneSet_mod_four_eq_three_ne_seven`, `constC_quadResidues_oneSet_seven`,
  and the unified theorem `constC_quadResidues_oneSet`.

## Source correspondence

Corresponds to `Q_p_weighted.tex`, Section 3 (lines 267–420):
- : `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_of_two_zeros_three_nonzero`.
- Remark (lines 280–282): `not_isWeightedZeroSumSeq_quadResidues_five_counterexample`.
- : `exists_quadResidues_triple_sum_ne_zero`.
- : `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet`,
  `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet`.
- : `six_le_constC_quadResidues_oneSet`, `nine_le_constC_quadResidues_oneSet`.
- : `zero_mem_add_mul_quadResidues_of_sameQuadCoset`.
- : `constC_quadResidues_oneSet_mod_four_eq_one_ne_five`.
- Unlabelled theorem (lines 353–377): `constC_quadResidues_oneSet_five`.
- : `constC_quadResidues_oneSet_mod_four_eq_three_ne_seven`.
- Unlabelled theorem (lines 407–419): `constC_quadResidues_oneSet_seven`.
- : `constC_quadResidues_oneSet`.

## Formalization Notes

In Case 1 of the proof of `C_{Q_5, 1} = 6` (lines 363–367), the text assumes that a length-6
sequence `S` in `ZMod 5` with no consecutive equal terms and at most three nonzero terms must equal
`(x_1, 0, x_2, 0, x_3, 0)` or `(0, x_1, 0, x_2, 0, x_3)`. The sequences `(0, x_1, 0, x_2, x_3, 0)`
and `(0, x_1, x_2, 0, x_3, 0)` (e.g., `(0, 1, 2, 0, 3, 0)`) also satisfy those conditions, but
the conclusion `C_{Q_5, 1} = 6` holds because both omitted patterns admit consecutive
`(Q_5, 1)`-weighted zero-sum subsequences by the same reduction to `(x_1, x_2, x_3)`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_14122

/-! ### 1. Auxiliary Helpers for Zero Extraction, Sublists, and Weight Combination -/

private lemma isWeightedZeroSumSeq_filter_ne_zero {n : ℕ} {A : Set (ZMod n)}
    {T : List (ZMod n)} (hT : IsWeightedZeroSumSeq A T)
    (hne : (T.filter (fun x ↦ decide (x ≠ 0))) ≠ []) :
    IsWeightedZeroSumSeq A (T.filter (fun x ↦ decide (x ≠ 0))) := by
  let p : ZMod n → Bool := fun x ↦ decide (x ≠ 0)
  let T₁ := T.filter p
  let T₂ := T.filter (fun x ↦ !p x)
  have hperm : T.Perm (T₁ ++ T₂) := by
    clear hT hne
    induction T with
    | nil => simp [T₁, T₂]
    | cons a tl ih =>
      by_cases ha : p a
      · simpa [T₁, T₂, ha] using ih.cons a
      · simpa [T₁, T₂, ha] using (ih.cons a).trans List.perm_middle.symm
  have h12 : IsWeightedZeroSumSeq A (T₁ ++ T₂) := (isWeightedZeroSumSeq_perm_iff hperm).mp hT
  rcases isWeightedZeroSumSeq_iff.mp h12 with ⟨_, a, ha, hsum⟩
  rw [isWeightedZeroSumSeq_iff]
  refine ⟨hne, fun i ↦ a (i.castAdd T₂.length |>.cast List.length_append.symm),
    fun _ ↦ ha _, ?_⟩
  have hsplit : ∑ k : Fin (T₁ ++ T₂).length, a k * (T₁ ++ T₂)[k] =
      (∑ i : Fin T₁.length,
        a ((Fin.castAdd T₂.length i).cast List.length_append.symm) * T₁[i]) +
      (∑ j : Fin T₂.length,
        a ((Fin.natAdd T₁.length j).cast List.length_append.symm) * T₂[j]) := by
    refine (Fintype.sum_equiv (finCongr List.length_append) _
      (fun k ↦ a (k.cast List.length_append.symm) * (T₁ ++ T₂)[k.1]) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getElem_append_right]
  have hzero : ∑ j : Fin T₂.length,
      a ((Fin.natAdd T₁.length j).cast List.length_append.symm) * T₂[j] = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : T₂[j] = 0 := by
        have hmem := (List.mem_filter.mp (List.getElem_mem j.2)).2
        simpa [p] using hmem
      rw [hj, mul_zero]
  rwa [hsplit, hzero, add_zero] at hsum

private lemma exists_infix_replicate_zero_of_three_mul {n k : ℕ} {S : List (ZMod n)}
    (hlen : S.length = 3 * k) (hnz : S.countP (fun x ↦ decide (x ≠ 0)) ≤ 2) :
    List.replicate k (0 : ZMod n) <:+: S := by
  let B₁ := S.take k
  let B₂ := (S.drop k).take k
  let B₃ := S.drop (2 * k)
  have hsplit : B₁ ++ B₂ ++ B₃ = S := by
    have h1 : B₁ ++ B₂ = S.take (2 * k) := by
      have ht : (S.take (2 * k)).take k = B₁ := by rw [List.take_take, Nat.min_eq_left (by omega)]
      have hd : (S.take (2 * k)).drop k = B₂ := by
        rw [List.drop_take, show 2 * k - k = k by omega]
      rw [← ht, ← hd, List.take_append_drop]
    rw [h1, show B₃ = S.drop (2 * k) from rfl, List.take_append_drop]
  have hlen1 : B₁.length = k := List.length_take_of_le (by omega)
  have hlen2 : B₂.length = k := by simp [B₂, List.length_take, List.length_drop]; omega
  have hlen3 : B₃.length = k := by simp [B₃, List.length_drop]; omega
  have hcnt : B₁.countP (fun x ↦ decide (x ≠ 0)) + B₂.countP (fun x ↦ decide (x ≠ 0)) +
      B₃.countP (fun x ↦ decide (x ≠ 0)) = S.countP (fun x ↦ decide (x ≠ 0)) := by
    have := congrArg (List.countP (fun x : ZMod n ↦ decide (x ≠ 0))) hsplit
    simpa [List.countP_append, add_assoc] using this
  have hzero_rep : ∀ B : List (ZMod n), B.length = k →
      List.countP (fun x ↦ decide (x ≠ 0)) B = 0 → B = List.replicate k 0 :=
    fun B hBl hBc ↦ by
      refine List.eq_replicate_iff.mpr ⟨hBl, fun x hx ↦ ?_⟩
      by_contra hx0
      have hpos : 0 < List.countP (fun y ↦ decide (y ≠ 0)) B :=
        List.countP_pos_iff.mpr ⟨x, hx, by simp [hx0]⟩
      omega
  rcases (by omega : B₁.countP (fun x ↦ decide (x ≠ 0)) = 0 ∨
      B₂.countP (fun x ↦ decide (x ≠ 0)) = 0 ∨
      B₃.countP (fun x ↦ decide (x ≠ 0)) = 0) with h | h | h
  · rw [← hzero_rep _ hlen1 h]; exact ⟨[], B₂ ++ B₃, by simpa using hsplit⟩
  · rw [← hzero_rep _ hlen2 h]; exact ⟨B₁, B₃, by simpa using hsplit⟩
  · rw [← hzero_rep _ hlen3 h]; exact ⟨B₁ ++ B₂, [], by simpa using hsplit⟩

private lemma perm_sublistOfIndices_append_compl {α : Type*} (T : List α)
    (J : Finset (Fin T.length)) :
    (sublistOfIndices T J ++ sublistOfIndices T Jᶜ).Perm T := by
  classical
  have hnodup : (J.sort (· ≤ ·) ++ Jᶜ.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨J.sort_nodup _, Jᶜ.sort_nodup _, fun i hi₁ j hi₂ h ↦ ?_⟩
    subst h
    simp only [Finset.mem_sort] at hi₁ hi₂
    exact Finset.mem_compl.mp hi₂ hi₁
  have hperm_fin : (J.sort (· ≤ ·) ++ Jᶜ.sort (· ≤ ·)).Perm (List.finRange T.length) := by
    refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange T.length)).mpr fun i ↦ ?_
    simp only [List.mem_append, Finset.mem_sort, Finset.mem_compl, List.mem_finRange, iff_true]
    exact em (i ∈ J)
  have hmap := hperm_fin.map T.get
  rw [List.map_append] at hmap
  have hfin : (List.finRange T.length).map T.get = T :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  change (sublistOfIndices T J ++ sublistOfIndices T Jᶜ).Perm
    ((List.finRange T.length).map T.get) at hmap
  rwa [hfin] at hmap

private lemma isDoublyWeightedZeroSumSeq_three_zeros_of_seven_le {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) ([0, 0, 0] : List (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h111 : 3 ≤ ([1, 1, 1] : List (ZMod p)).countP (fun x ↦ decide (x ≠ 0)) := by
    simp [one_ne_zero]
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 h111) with
    ⟨_, a, ha, ha_sum⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simp, a, ha, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : ([0, 0, 0] : List (ZMod p))[i.1]'(by simp) = 0 := by fin_cases i <;> rfl
      simp [hi]
  · have h0 : ∑ i : Fin 3, a i * ([1, 1, 1] : List (ZMod p))[i.1] = 0 := ha_sum
    have h1 : ∑ i : Fin 3, a i = 0 := by
      rw [Fin.sum_univ_three] at h0 ⊢
      simpa [add_assoc] using h0
    exact h1

private lemma card_filter_getElem_eq {α : Type*} [DecidableEq α] (S : List α) (y : α) :
    (Finset.univ.filter fun i : Fin S.length ↦ S[i] = y).card = S.count y := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    List.natCard_subtype_eq_countP (fun x : α ↦ x = y) S]
  simp only [List.count_eq_countP]
  congr 1

private lemma exists_zero_count_ge_two_of_card_lt {p : ℕ} (hp : p.Prime) {S : List (ZMod p)}
    (hm : ∀ y : ZMod p, S.count y ≤ S.count 0) (hlt : p < S.length) : 2 ≤ S.count 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin S.length) := by
    rw [ZMod.card, Fintype.card_fin]; exact hlt
  obtain ⟨u, v, huv, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin S.length ↦ S[i]) hcard
  have h2le : 2 ≤ S.count S[u] := by
    have hsub : ({u, v} : Finset (Fin S.length)) ⊆
        Finset.univ.filter fun i : Fin S.length ↦ S[i] = S[u] := by
      intro m hm'
      rcases Finset.mem_insert.mp hm' with rfl | hm''
      · simp
      · rw [Finset.mem_singleton.mp hm'']; simp [heq]
    have h1 : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] = S[u]).card := by
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    rw [card_filter_getElem_eq] at h1
    exact h1
  exact h2le.trans (hm S[u])

private lemma isDoublyWeightedZeroSumSeq_append_two_append_replicate_zero {p k : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 1 ≤ k) {T₁ T₂ : List (ZMod p)}
    {w₁ : Fin T₁.length → ZMod p} (hw₁ : ∀ i, w₁ i ∈ quadResidues p)
    (hs₁ : ∑ i, w₁ i * T₁[i] = 0)
    {w₂ : Fin T₂.length → ZMod p} (hw₂ : ∀ j, w₂ j ∈ quadResidues p)
    (hs₂ : ∑ j, w₂ j * T₂[j] = 0)
    (hnz : 3 ≤ ([∑ i, w₁ i, ∑ j, w₂ j] ++ List.replicate k (1 : ZMod p)).countP
      (fun x ↦ decide (x ≠ 0))) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p)
      (T₁ ++ (T₂ ++ List.replicate k 0)) := by
  have : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := ∑ i, w₁ i
  let b : ZMod p := ∑ j, w₂ j
  let L : List (ZMod p) := [a, b] ++ List.replicate k 1
  have hLlen : L.length = 2 + k := by simp [L]; omega
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 hnz) with
    ⟨_, d, hd, hds⟩
  let c₁ : ZMod p := d ⟨0, by rw [hLlen]; omega⟩
  let c₂ : ZMod p := d ⟨1, by rw [hLlen]; omega⟩
  let e : Fin k → ZMod p := fun r ↦ d ⟨2 + r.1, by rw [hLlen]; omega⟩
  have hc₁ : c₁ ∈ quadResidues p := hd _
  have hc₂ : c₂ ∈ quadResidues p := hd _
  have he : ∀ r, e r ∈ quadResidues p := fun r ↦ hd _
  have hds' : c₁ * a + c₂ * b + ∑ r : Fin k, e r = 0 := by
    have h1 := (Fintype.sum_equiv (finCongr hLlen) _
      (fun m ↦ d (m.cast hLlen.symm) * L[m.1]'(by rw [hLlen]; exact m.2)) fun _ ↦ rfl).symm.trans
      hds
    rw [Fin.sum_univ_add, Fin.sum_univ_two] at h1
    simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_natAdd] at h1
    have hleft :
        d ((Fin.castAdd k (0 : Fin 2)).cast hLlen.symm) * L[0]'(by rw [hLlen]; omega) +
        d ((Fin.castAdd k (1 : Fin 2)).cast hLlen.symm) * L[1]'(by rw [hLlen]; omega) =
        c₁ * a + c₂ * b := by
      have hL0 : L[0]'(by rw [hLlen]; omega) = a := rfl
      have hL1 : L[1]'(by rw [hLlen]; omega) = b := rfl
      rw [hL0, hL1]; rfl
    have hright : ∑ r : Fin k,
        d ((Fin.natAdd 2 r).cast hLlen.symm) * L[2 + r.1]'(by rw [hLlen]; omega) =
        ∑ r : Fin k, e r :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hr : L[2 + r.1]'(by rw [hLlen]; omega) = 1 := by
          simp only [L]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hr, mul_one]; rfl
    rw [hleft, hright] at h1
    exact h1
  let Z := List.replicate k (0 : ZMod p)
  let R := T₂ ++ Z
  have hRlen : R.length = T₂.length + k := by simp [R, Z]
  let wR : Fin R.length → ZMod p := fun m ↦
    if hm : m.1 < T₂.length then c₂ * w₂ ⟨m.1, hm⟩
    else e ⟨m.1 - T₂.length, by
      have hm2 : m.1 < T₂.length + k := by rw [← hRlen]; exact m.2
      omega⟩
  have hwR : ∀ m, wR m ∈ quadResidues p := fun m ↦ by
    dsimp only [wR]; split_ifs
    · exact mul_mem_quadResidues hc₂ (hw₂ _)
    · exact he _
  have hsR : ∑ m : Fin R.length, wR m * R[m] = 0 := by
    refine (Fintype.sum_equiv (finCongr hRlen) _
      (fun m ↦ wR (m.cast hRlen.symm) * R[m.1]'(by rw [hRlen]; exact m.2)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ j : Fin T₂.length,
        wR ((Fin.castAdd k j).cast hRlen.symm) * R[(Fin.castAdd k j).1]'(by rw [hRlen]; omega) =
        c₂ * ∑ j : Fin T₂.length, w₂ j * T₂[j] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget : R[(Fin.castAdd k j).1]'(by rw [hRlen]; omega) = T₂[j] :=
        List.getElem_append_left j.2
      have hw : wR ((Fin.castAdd k j).cast hRlen.symm) = c₂ * w₂ j := by
        dsimp only [wR]; rw [dite_eq_left (by simp [j.2])]; rfl
      rw [hw, hget, mul_assoc]
    have hr : ∑ r : Fin k,
        wR ((Fin.natAdd T₂.length r).cast hRlen.symm) *
          R[(Fin.natAdd T₂.length r).1]'(by rw [hRlen]; omega) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hget : R[T₂.length + r.1]'(by rw [hRlen]; omega) = 0 := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp [Z]
        change wR ((Fin.natAdd T₂.length r).cast hRlen.symm) *
          R[T₂.length + r.1]'(by rw [hRlen]; omega) = 0
        rw [hget, mul_zero]
    rw [hl, hr, hs₂, mul_zero, add_zero]
  have hsumR : ∑ m : Fin R.length, wR m = c₂ * b + ∑ r : Fin k, e r := by
    refine (Fintype.sum_equiv (finCongr hRlen) _
      (fun m ↦ wR (m.cast hRlen.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ j : Fin T₂.length, wR ((Fin.castAdd k j).cast hRlen.symm) = c₂ * b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [wR]; rw [dite_eq_left (by simp [j.2])]; rfl
    have hr : ∑ r : Fin k, wR ((Fin.natAdd T₂.length r).cast hRlen.symm) = ∑ r : Fin k, e r :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [wR]; rw [dite_eq_right (by simp)]; congr 1; ext; simp
    rw [hl, hr]
  let S := T₁ ++ R
  have hSlen : S.length = T₁.length + R.length := List.length_append
  let wS : Fin S.length → ZMod p := fun m ↦
    if hm : m.1 < T₁.length then c₁ * w₁ ⟨m.1, hm⟩
    else wR ⟨m.1 - T₁.length, by
      have hm2 : m.1 < T₁.length + R.length := by rw [← hSlen]; exact m.2
      omega⟩
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by rw [← List.length_pos_iff, hSlen, hRlen]; omega, wS, fun m ↦ ?_, ?_, ?_⟩
  · dsimp only [wS]; split_ifs
    · exact mul_mem_quadResidues hc₁ (hw₁ _)
    · exact hwR _
  · refine (Fintype.sum_equiv (finCongr hSlen) _
      (fun m ↦ wS (m.cast hSlen.symm) * S[m.1]'(by rw [hSlen]; exact m.2)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin T₁.length,
        wS ((Fin.castAdd R.length i).cast hSlen.symm) *
          S[(Fin.castAdd R.length i).1]'(by rw [hSlen]; omega) =
        c₁ * ∑ i : Fin T₁.length, w₁ i * T₁[i] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hget : S[(Fin.castAdd R.length i).1]'(by rw [hSlen]; omega) = T₁[i] :=
        List.getElem_append_left i.2
      have hw : wS ((Fin.castAdd R.length i).cast hSlen.symm) = c₁ * w₁ i := by
        dsimp only [wS]; rw [dite_eq_left (by simp [i.2])]; rfl
      rw [hw, hget, mul_assoc]
    have hr : ∑ j : Fin R.length,
        wS ((Fin.natAdd T₁.length j).cast hSlen.symm) *
          S[(Fin.natAdd T₁.length j).1]'(by rw [hSlen]; omega) =
        ∑ j : Fin R.length, wR j * R[j] := Finset.sum_congr rfl fun j _ ↦ by
      have hget : S[(Fin.natAdd T₁.length j).1]'(by rw [hSlen]; omega) = R[j] := by
        change S[T₁.length + j.1]'(by rw [hSlen]; omega) = R[j]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hw : wS ((Fin.natAdd T₁.length j).cast hSlen.symm) = wR j := by
        dsimp only [wS]; rw [dite_eq_right (by simp)]; congr 1; ext; simp
      rw [hw, hget]
    rw [hl, hr, hs₁, hsR, mul_zero, add_zero]
  · refine (Fintype.sum_equiv (finCongr hSlen) _
      (fun m ↦ wS (m.cast hSlen.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin T₁.length, wS ((Fin.castAdd R.length i).cast hSlen.symm) = c₁ * a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [wS]; rw [dite_eq_left (by simp [i.2])]; rfl
    have hr : ∑ j : Fin R.length, wS ((Fin.natAdd T₁.length j).cast hSlen.symm) =
        ∑ j : Fin R.length, wR j := Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [wS]; rw [dite_eq_right (by simp)]; congr 1; ext; simp
    rw [hl, hr, hsumR, ← add_assoc, hds']

/-! ### 2. Two-Zero / Three-Nonzero Lemma, Triple Avoidance, and Lower Bounds -/

/-- For a prime `p ≥ 7` with `p ≡ 1 (mod 4)`, every sequence in `ZMod p` having at least two
zeros and at least three nonzero terms is a `(Q_p, 1)`-weighted zero-sum sequence. -/
theorem isDoublyWeightedZeroSumSeq_quadResidues_oneSet_of_two_zeros_three_nonzero {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hp4 : p % 4 = 1) {S : List (ZMod p)} (h0 : 2 ≤ S.count 0)
    (hnz : 3 ≤ S.countP (fun x ↦ decide (x ≠ 0))) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) S := by
  obtain ⟨T, hperm, _, _, hTy⟩ := exists_perm_append_replicate_zero h0
  have hTnz : 3 ≤ T.countP (fun x ↦ decide (x ≠ 0)) := by
    have hcnt := hperm.countP_eq (fun x : ZMod p ↦ decide (x ≠ 0))
    rw [List.countP_append] at hcnt
    have hz : (List.replicate 2 (0 : ZMod p)).countP (fun x ↦ decide (x ≠ 0)) = 0 := by simp
    omega
  rcases isWeightedZeroSumSeq_iff.mp
      (isWeightedZeroSumSeq_quadResidues_of_three_nonzero hp hp7 hTnz) with
    ⟨hTne, c, hc, hsum⟩
  rw [isDoublyWeightedZeroSumSeq_perm_iff hperm]
  change IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) (T ++ [0, 0])
  by_cases hc0 : ∑ i : Fin T.length, c i = 0
  · have hT1 : IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) T :=
      isDoublyWeightedZeroSumSeq_oneSet_iff.mpr ⟨hTne, c, hc, hsum, hc0⟩
    have h00 : IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) ([0, 0] : List (ZMod p)) := by
      rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
      refine ⟨by simp, ![1, -1], fun i ↦ ?_, by simp, by simp⟩
      fin_cases i
      · exact one_mem_quadResidues p
      · exact neg_mem_quadResidues_of_mod_four_eq_one hp hp4 (one_mem_quadResidues p)
    exact hT1.append h00
  · exact isDoublyWeightedZeroSumSeq_append_two_zeros hp hp7 ⟨c, hc, hsum, hc0⟩

/-- Remark for `p = 5`: the sequence `[1, 1, 1, 0, 0]` in `ZMod 5` (having two zeros and three
nonzero terms) is neither `Q_5`-weighted zero-sum nor `(Q_5, 1)`-weighted zero-sum. -/
theorem not_isWeightedZeroSumSeq_quadResidues_five_counterexample :
    ¬ IsWeightedZeroSumSeq (quadResidues 5) ([1, 1, 1, 0, 0] : List (ZMod 5)) ∧
      ¬ IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5)
        ([1, 1, 1, 0, 0] : List (ZMod 5)) := by
  have h1 : ¬ IsWeightedZeroSumSeq (quadResidues 5) ([1, 1, 1, 0, 0] : List (ZMod 5)) := by
    rw [isWeightedZeroSumSeq_iff, quadResidues_five]
    rintro ⟨_, a, ha, hsum⟩
    have ha' : ∀ i : Fin 5, a i ∈ ({(1 : ZMod 5), -1} : Set (ZMod 5)) := ha
    have h0 : ∑ i : Fin 5, a i * ([1, 1, 1, 0, 0] : List (ZMod 5))[i.1] = 0 := hsum
    rw [Fin.sum_univ_five] at h0
    have hsum' : a 0 + a 1 + a 2 = 0 := by simpa [add_assoc] using h0
    have h0' := ha' 0; have h1' := ha' 1; have h2' := ha' 2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0' h1' h2'
    rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
      rw [h0', h1', h2'] at hsum' <;> revert hsum' <;> decide
  exact ⟨h1, fun h ↦ h1 h.isWeightedZeroSumSeq⟩

/-- For a prime `p ≥ 11`, any three distinct nonzero elements `x₁, x₂, x₃ : ZMod p` admit
weights `c₁, c₂, c₃ ∈ Q_p` with `c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = 0` and `c₁ + c₂ + c₃ ≠ 0`. -/
theorem exists_quadResidues_triple_sum_ne_zero {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x₁ x₂ x₃ : ZMod p} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ c₁ ∈ quadResidues p, ∃ c₂ ∈ quadResidues p, ∃ c₃ ∈ quadResidues p,
      c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = 0 ∧ c₁ + c₂ + c₃ ≠ 0 := by
  let T : List (ZMod p) := [x₁, x₂, x₃]
  have h01 : (0 : Fin T.length) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp [T] at this
  have h02 : (0 : Fin T.length) ≠ 2 := fun h ↦ by have := congrArg Fin.val h; simp [T] at this
  have h12i : (1 : Fin T.length) ≠ 2 := fun h ↦ by have := congrArg Fin.val h; simp [T] at this
  have hex : ∃ c : Fin T.length → ZMod p,
      (∀ m, c m ∈ quadResidues p) ∧ ∑ m, c m * T[m] = 0 ∧ ∑ m, c m ≠ 0 := by
    rcases exists_two_sameQuadCoset_of_three hp hx₁ hx₂ hx₃ with hcos | hcos | hcos
    · exact exists_quadResidues_sum_ne_zero_of_sameQuadCoset hp hp11
        h01 hcos h12 ⟨2, h02.symm, h12i.symm, hx₃⟩
    · exact exists_quadResidues_sum_ne_zero_of_sameQuadCoset hp hp11
        h02 hcos h13 ⟨1, h01.symm, h12i, hx₂⟩
    · exact exists_quadResidues_sum_ne_zero_of_sameQuadCoset hp hp11
        h12i hcos h23 ⟨0, h01, h02, hx₁⟩
  rcases hex with ⟨c, hc, hsum, hne⟩
  have hsum' : ∑ m : Fin 3, c m * T[m.1] = 0 := hsum
  have hne' : ∑ m : Fin 3, c m ≠ 0 := hne
  rw [Fin.sum_univ_three] at hsum' hne'
  refine ⟨c 0, hc 0, c 1, hc 1, c 2, hc 2, ?_, ?_⟩
  · simpa [T, add_assoc] using hsum'
  · simpa [add_assoc] using hne'

/-- Every `(Q_p, 1)`-weighted zero-sum sequence in `ZMod p` has length at least `2`. -/
theorem two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet {p : ℕ} (hp : p.Prime)
    {S : List (ZMod p)} (hS : IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) S) :
    2 ≤ S.length := by
  have : Fact p.Prime := ⟨hp⟩
  rcases isDoublyWeightedZeroSumSeq_oneSet_iff.mp hS with ⟨hne, a, ha, _, ha0⟩
  have hlen : S.length ≠ 0 := fun h ↦ hne (List.eq_nil_iff_length_eq_zero.mpr h)
  by_contra hlt
  have h1 : S.length = 1 := by omega
  have ha0' : ∑ i : Fin 1, a (i.cast h1.symm) = 0 :=
    (Fintype.sum_equiv (finCongr h1) _ _ fun _ ↦ rfl).symm.trans ha0
  rw [Fin.sum_univ_one] at ha0'
  exact ne_zero_of_mem_quadResidues (ha _) ha0'

/-- For a prime `p ≡ 3 (mod 4)`, every `(Q_p, 1)`-weighted zero-sum sequence in `ZMod p` has
length at least `3`. -/
theorem three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) {S : List (ZMod p)}
    (hS : IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) S) :
    3 ≤ S.length := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet hp hS
  rcases isDoublyWeightedZeroSumSeq_oneSet_iff.mp hS with ⟨_, a, ha, _, ha0⟩
  by_contra hlt
  have hlen : S.length = 2 := by omega
  have ha0' : ∑ i : Fin 2, a (i.cast hlen.symm) = 0 :=
    (Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl).symm.trans ha0
  rw [Fin.sum_univ_two] at ha0'
  let u₀ := a (Fin.cast hlen.symm 0)
  let u₁ := a (Fin.cast hlen.symm 1)
  have hu₀ : u₀ ∈ quadResidues p := ha _
  have hu₁ : u₁ ∈ quadResidues p := ha _
  have hu₀_ne : u₀ ≠ 0 := ne_zero_of_mem_quadResidues hu₀
  have hneg1 : (-1 : ZMod p) = u₁ * u₀⁻¹ := by
    have heq : u₁ = -u₀ := eq_neg_of_add_eq_zero_right ha0'
    rw [heq, neg_mul, mul_inv_cancel₀ hu₀_ne]
  have hmem : (-1 : ZMod p) ∈ quadResidues p :=
    hneg1 ▸ mul_mem_quadResidues hu₁ (inv_mem_quadResidues hp hu₀)
  have hp1 := (neg_one_mem_quadResidues_iff hp (by omega)).mp hmem
  omega

private lemma filter_ne_zero_ne_nil_of_no_zero_infix {p k : ℕ} {S T : List (ZMod p)}
    (hinf : T <:+: S) (hk : k ≤ T.length) (hno : ¬ List.replicate k (0 : ZMod p) <:+: S) :
    T.filter (fun z ↦ decide (z ≠ 0)) ≠ [] := by
  intro hnil
  have hTeq : T = List.replicate T.length 0 := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
    by_contra hz0
    have hmem : z ∈ T.filter (fun z ↦ decide (z ≠ 0)) :=
      List.mem_filter.mpr ⟨hz, decide_eq_true hz0⟩
    rw [hnil] at hmem
    exact (List.not_mem_nil hmem).elim
  have htake : T.take k = List.replicate k 0 := by
    rw [hTeq, List.take_replicate, Nat.min_eq_left hk]
  exact hno ((htake ▸ (List.take_prefix k T).isInfix).trans hinf)

/-- General lower bound `6 ≤ C_{Q_p, 1}` for every odd prime `p`. -/
theorem six_le_constC_quadResidues_oneSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    6 ≤ constC p (quadResidues p) (oneSet p) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  suffices 5 < constC p (quadResidues p) (oneSet p) by omega
  rw [lt_constC_iff hp1 (quadResidues_nonempty p) (oneSet_nonempty p)]
  obtain ⟨x, y, hx, hy, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
  let S : List (ZMod p) := [0, x, 0, y, 0]
  refine ⟨S, rfl, ?_⟩
  rintro ⟨T, hinf, hT⟩
  have hTlen := two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet hp hT
  let T' := T.filter (fun z ↦ decide (z ≠ 0))
  have hsubT : List.Sublist T' [x, y] := by
    have hSfilt : S.filter (fun z ↦ decide (z ≠ 0)) = [x, y] := by simp [S, hx, hy]
    exact hSfilt ▸ hinf.sublist.filter _
  have hno00 : ¬ List.replicate 2 (0 : ZMod p) <:+: S := by
    rintro ⟨L, R, h⟩
    have hl := congrArg List.length h
    rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
      simp [S, hx.symm, hy.symm] at h hl
    omega
  have hT'ne : T' ≠ [] := filter_ne_zero_ne_nil_of_no_zero_infix hinf hTlen hno00
  have hT'w := isWeightedZeroSumSeq_filter_ne_zero hT.isWeightedZeroSumSeq hT'ne
  exact hno ⟨T', hT'w.1, hsubT, hT'w.2⟩

/-- Lower bound `9 ≤ C_{Q_p, 1}` for every prime `p ≡ 3 (mod 4)`. -/
theorem nine_le_constC_quadResidues_oneSet {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    9 ≤ constC p (quadResidues p) (oneSet p) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : p ≠ 2 := by omega
  suffices 8 < constC p (quadResidues p) (oneSet p) by omega
  rw [lt_constC_iff hp1 (quadResidues_nonempty p) (oneSet_nonempty p)]
  obtain ⟨x, y, hx, hy, hno⟩ := exists_pair_not_hasWeightedZeroSumSubseq_quadResidues hp hp2
  let S : List (ZMod p) := [0, 0, x, 0, 0, y, 0, 0]
  refine ⟨S, rfl, ?_⟩
  rintro ⟨T, hinf, hT⟩
  have hTlen := three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet hp hp4 hT
  let T' := T.filter (fun z ↦ decide (z ≠ 0))
  have hsubT : List.Sublist T' [x, y] := by
    have hSfilt : S.filter (fun z ↦ decide (z ≠ 0)) = [x, y] := by simp [S, hx, hy]
    exact hSfilt ▸ hinf.sublist.filter _
  have hno000 : ¬ List.replicate 3 (0 : ZMod p) <:+: S := by
    rintro ⟨L, R, h⟩
    have hl := congrArg List.length h
    rcases L with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
      simp [S, hx.symm, hy.symm] at h hl
    omega
  have hT'ne : T' ≠ [] := filter_ne_zero_ne_nil_of_no_zero_infix hinf hTlen hno000
  have hT'w := isWeightedZeroSumSeq_filter_ne_zero hT.isWeightedZeroSumSeq hT'ne
  exact hno ⟨T', hT'w.1, hsubT, hT'w.2⟩

/-- For a prime `p ≡ 1 (mod 4)`, if `x` and `y` belong to the same `Q_p`-coset, then
`0 ∈ x * Q_p + y * Q_p`. -/
theorem zero_mem_add_mul_quadResidues_of_sameQuadCoset {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) {x y : ZMod p} (hcos : SameQuadCoset x y) :
    ∃ a ∈ quadResidues p, ∃ b ∈ quadResidues p, a * x + b * y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  rcases hcos with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨x⁻¹, inv_mem_quadResidues hp hx,
      -y⁻¹, neg_mem_quadResidues_of_mod_four_eq_one hp hp4 (inv_mem_quadResidues hp hy), ?_⟩
    rw [inv_mul_cancel₀ (ne_zero_of_mem_quadResidues hx), neg_mul,
      inv_mul_cancel₀ (ne_zero_of_mem_quadResidues hy), add_neg_cancel]
  · obtain ⟨c, hc⟩ := quadNonResidues_nonempty hp hp2
    have hc0 : c ≠ 0 := ne_zero_of_mem_quadNonResidues hc
    have hcx : c * x ∈ quadResidues p := mul_mem_quadResidues_of_quadNonResidues hp hp2 hc hx
    have hcy : c * y ∈ quadResidues p := mul_mem_quadResidues_of_quadNonResidues hp hp2 hc hy
    refine ⟨(c * x)⁻¹, inv_mem_quadResidues hp hcx,
      -(c * y)⁻¹, neg_mem_quadResidues_of_mod_four_eq_one hp hp4 (inv_mem_quadResidues hp hcy), ?_⟩
    have h0 : (c * x)⁻¹ * (c * x) + -(c * y)⁻¹ * (c * y) = 0 := by
      rw [inv_mul_cancel₀ (ne_zero_of_mem_quadResidues hcx), neg_mul,
        inv_mul_cancel₀ (ne_zero_of_mem_quadResidues hcy), add_neg_cancel]
    exact mul_left_cancel₀ hc0 (by linear_combination h0)

/-! ### 3. Exact Determination of `C_{Q_p, 1}` -/

private lemma isDoublyWeightedZeroSumSeq_two_zeros_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) :
    IsDoublyWeightedZeroSumSeq (quadResidues p) (oneSet p) ([0, 0] : List (ZMod p)) := by
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simp, ![1, -1], fun i ↦ ?_, by simp, by simp⟩
  fin_cases i
  · exact one_mem_quadResidues p
  · exact neg_mem_quadResidues_of_mod_four_eq_one hp hp4 (one_mem_quadResidues p)

private lemma getElem_ne_of_count_le_one {α : Type*} [DecidableEq α] {R : List α}
    (hcnt : ∀ y : α, R.count y ≤ 1) {i j : Fin R.length} (hij : i ≠ j) : R[i] ≠ R[j] := by
  intro heq
  have hsub : ({i, j} : Finset (Fin R.length)) ⊆
      Finset.univ.filter fun m : Fin R.length ↦ R[m] = R[i] := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp
    · rw [Finset.mem_singleton.mp hm']; simp [heq]
  have h1 : 2 ≤ (Finset.univ.filter fun m : Fin R.length ↦ R[m] = R[i]).card := by
    simpa [Finset.card_pair hij] using Finset.card_le_card hsub
  rw [card_filter_getElem_eq] at h1
  have := hcnt R[i]
  omega

private lemma exists_pair_sameQuadCoset_of_len_five {p : ℕ} (hp : p.Prime) {R : List (ZMod p)}
    (hlen : R.length = 5) (hno0 : ∀ y ∈ R, y ≠ 0) :
    ∃ i j : Fin R.length, i ≠ j ∧ SameQuadCoset R[i] R[j] := by
  let i₀ : Fin R.length := ⟨0, by omega⟩
  let i₁ : Fin R.length := ⟨1, by omega⟩
  let i₂ : Fin R.length := ⟨2, by omega⟩
  rcases exists_two_sameQuadCoset_of_three hp (hno0 _ (List.getElem_mem i₀.2))
      (hno0 _ (List.getElem_mem i₁.2)) (hno0 _ (List.getElem_mem i₂.2)) with h | h | h
  · exact ⟨i₀, i₁, by intro h; simp [i₀, i₁, Fin.ext_iff] at h, h⟩
  · exact ⟨i₀, i₂, by intro h; simp [i₀, i₂, Fin.ext_iff] at h, h⟩
  · exact ⟨i₁, i₂, by intro h; simp [i₁, i₂, Fin.ext_iff] at h, h⟩

/-- For every prime `p ≡ 1 (mod 4)` with `p ≠ 5`, `C_{Q_p, 1} = 6`. -/
theorem constC_quadResidues_oneSet_mod_four_eq_one_ne_five {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hp5 : p ≠ 5) : constC p (quadResidues p) (oneSet p) = 6 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
  have hp13 : 13 ≤ p := by have := hp.two_le; omega
  apply le_antisymm _ (six_le_constC_quadResidues_oneSet hp hp2)
  rw [constC_le_iff hp.one_lt.le (quadResidues_nonempty p) (oneSet_nonempty p)]
  refine ⟨by decide, fun S₀ hS₀len ↦ ?_⟩
  obtain ⟨x_sh, hx_sh⟩ := exists_translateSeq_zero_mode S₀
  rw [← hasDoublyWeightedConsecSubseq_translateSeq_iff x_sh]
  let S := translateSeq S₀ x_sh
  have hSlen : S.length = 6 := (length_translateSeq S₀ x_sh).trans hS₀len
  by_cases h20 : 2 ≤ S.count 0
  · by_cases hnz : 3 ≤ S.countP (fun x ↦ decide (x ≠ 0))
    · exact .of_isDoublyWeightedZeroSumSeq
        (isDoublyWeightedZeroSumSeq_quadResidues_oneSet_of_two_zeros_three_nonzero
          hp (by omega) hp4 h20 hnz)
    · have hinf : ([0, 0] : List (ZMod p)) <:+: S :=
        exists_infix_replicate_zero_of_three_mul (k := 2) hSlen (by omega)
      exact ⟨[0, 0], hinf, isDoublyWeightedZeroSumSeq_two_zeros_of_mod_four_eq_one hp hp4⟩
  · have hS_pos : 1 ≤ S.count 0 := by
      have h0mem : S[0]'(by omega) ∈ S := List.getElem_mem (by omega)
      exact (List.count_pos_iff.mpr h0mem).trans_le (hx_sh _)
    have hS_eq1 : S.count 0 = 1 := by omega
    obtain ⟨R, hpermS, hRlen, hR0, hRy⟩ := exists_perm_append_replicate_zero (k := 1) hS_eq1.ge
    have hR_no0 : ∀ y ∈ R, y ≠ 0 := fun y hy h0 ↦ by
      subst h0; exact (List.count_pos_iff.mpr hy).ne' (by omega : R.count 0 = 0)
    have hR_cnt : ∀ y : ZMod p, R.count y ≤ 1 := fun y ↦ by
      by_cases hy0 : y = 0
      · subst hy0; omega
      · rw [hRy y hy0]; exact (hx_sh y).trans hS_eq1.le
    obtain ⟨i, j, hij, hcos⟩ := exists_pair_sameQuadCoset_of_len_five hp (by omega) hR_no0
    let J : Finset (Fin R.length) := {i, j}
    let T₁ := sublistOfIndices R J
    let T₂ := sublistOfIndices R Jᶜ
    have hT₁len : T₁.length = 2 := (length_sublistOfIndices R J).trans (Finset.card_pair hij)
    have hT₂len : T₂.length = 3 := by
      rw [length_sublistOfIndices, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
      omega
    have hT₁sub : List.Sublist T₁ R := sublistOfIndices_sublist R J
    have hT₂sub : List.Sublist T₂ R := sublistOfIndices_sublist R Jᶜ
    have hT₁cnt : ∀ y : ZMod p, T₁.count y ≤ 1 := fun y ↦ (hT₁sub.count_le y).trans (hR_cnt y)
    have hT₂cnt : ∀ y : ZMod p, T₂.count y ≤ 1 := fun y ↦ (hT₂sub.count_le y).trans (hR_cnt y)
    have hT₁ne : T₁[0]'(by omega) ≠ T₁[1]'(by omega) :=
      getElem_ne_of_count_le_one hT₁cnt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    have hT₁mem : ∀ t : Fin T₁.length, T₁[t] = R[i] ∨ T₁[t] = R[j] := fun t ↦ by
      let m := J.orderEmbOfFin rfl (t.cast (length_sublistOfIndices R J))
      have hget : T₁[t] = R[m.1] := by
        simpa using getElem_sublistOfIndices R J (t.cast (length_sublistOfIndices R J))
      have hm : m ∈ J := Finset.orderEmbOfFin_mem J rfl _
      rw [hget]
      rcases Finset.mem_insert.mp hm with hm' | hm'
      · exact Or.inl (congrArg (fun idx : Fin R.length ↦ R[idx.1]) hm')
      · exact Or.inr (congrArg (fun idx : Fin R.length ↦ R[idx.1]) (Finset.mem_singleton.mp hm'))
    have hcos_T₁ : SameQuadCoset (T₁[0]'(by omega)) (T₁[1]'(by omega)) := by
      have h0' := hT₁mem ⟨0, by omega⟩
      have h1' := hT₁mem ⟨1, by omega⟩
      simp only [Fin.getElem_fin] at h0' h1'
      rcases h0' with h0 | h0 <;> rcases h1' with h1 | h1
      · exact absurd (h0.trans h1.symm) hT₁ne
      · rwa [h0, h1]
      · rw [h0, h1]; exact sameQuadCoset_symm hcos
      · exact absurd (h0.trans h1.symm) hT₁ne
    obtain ⟨b₁, hb₁, b₂, hb₂, hb_sum⟩ :=
      zero_mem_add_mul_quadResidues_of_sameQuadCoset hp hp4 hcos_T₁
    have hb_ne0 : b₁ + b₂ ≠ 0 := by
      intro h0
      have hb₂_eq : b₂ = -b₁ := eq_neg_of_add_eq_zero_right h0
      rw [hb₂_eq, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hb_sum
      exact hT₁ne (sub_eq_zero.mp
        ((mul_eq_zero.mp hb_sum).resolve_left (ne_zero_of_mem_quadResidues hb₁)))
    have hT₂no0 : ∀ y ∈ T₂, y ≠ 0 := fun y hy ↦ hR_no0 y (hT₂sub.subset hy)
    have hT₂01 : T₂[0]'(by omega) ≠ T₂[1]'(by omega) :=
      getElem_ne_of_count_le_one hT₂cnt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    have hT₂02 : T₂[0]'(by omega) ≠ T₂[2]'(by omega) :=
      getElem_ne_of_count_le_one hT₂cnt (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp)
    have hT₂12 : T₂[1]'(by omega) ≠ T₂[2]'(by omega) :=
      getElem_ne_of_count_le_one hT₂cnt (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp)
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ha_sum, ha_ne0⟩ :=
      exists_quadResidues_triple_sum_ne_zero hp (by omega)
        (hT₂no0 _ (List.getElem_mem (by omega)))
        (hT₂no0 _ (List.getElem_mem (by omega)))
        (hT₂no0 _ (List.getElem_mem (by omega)))
        hT₂01 hT₂02 hT₂12
    let w₁ : Fin T₁.length → ZMod p := fun t ↦ if t.1 = 0 then b₁ else b₂
    let w₂ : Fin T₂.length → ZMod p := fun t ↦ if t.1 = 0 then a₁ else if t.1 = 1 then a₂ else a₃
    have hw₁ : ∀ t, w₁ t ∈ quadResidues p := fun t ↦ by dsimp [w₁]; split_ifs <;> assumption
    have hw₂ : ∀ t, w₂ t ∈ quadResidues p := fun t ↦ by dsimp [w₂]; split_ifs <;> assumption
    have hs₁ : ∑ t : Fin T₁.length, w₁ t * T₁[t] = 0 :=
      (Fintype.sum_equiv (finCongr hT₁len) _
        (fun t ↦ w₁ (t.cast hT₁len.symm) * T₁[t.1]'(by rw [hT₁len]; exact t.2))
        fun _ ↦ rfl).trans (by rw [Fin.sum_univ_two]; simpa [w₁] using hb_sum)
    have hs₂ : ∑ t : Fin T₂.length, w₂ t * T₂[t] = 0 :=
      (Fintype.sum_equiv (finCongr hT₂len) _
        (fun t ↦ w₂ (t.cast hT₂len.symm) * T₂[t.1]'(by rw [hT₂len]; exact t.2))
        fun _ ↦ rfl).trans (by rw [Fin.sum_univ_three]; simpa [w₂, add_assoc] using ha_sum)
    have hsw₁ : ∑ t : Fin T₁.length, w₁ t = b₁ + b₂ :=
      (Fintype.sum_equiv (finCongr hT₁len) _
        (fun t ↦ w₁ (t.cast hT₁len.symm)) fun _ ↦ rfl).trans
        (by rw [Fin.sum_univ_two]; simp [w₁])
    have hsw₂ : ∑ t : Fin T₂.length, w₂ t = a₁ + a₂ + a₃ :=
      (Fintype.sum_equiv (finCongr hT₂len) _
        (fun t ↦ w₂ (t.cast hT₂len.symm)) fun _ ↦ rfl).trans
        (by rw [Fin.sum_univ_three]; simp [w₂, add_assoc])
    have hnz3 : 3 ≤ ([∑ t, w₁ t, ∑ t, w₂ t] ++ List.replicate 1 (1 : ZMod p)).countP
        (fun x ↦ decide (x ≠ 0)) := by
      rw [hsw₁, hsw₂]
      simp [hb_ne0, ha_ne0, one_ne_zero]
    have hdw := isDoublyWeightedZeroSumSeq_append_two_append_replicate_zero hp (by omega)
      (by decide : 1 ≤ 1) hw₁ hs₁ hw₂ hs₂ hnz3
    have hperm_all : S.Perm (T₁ ++ (T₂ ++ List.replicate 1 0)) := by
      refine hpermS.trans ?_
      rw [← List.append_assoc]
      exact (perm_sublistOfIndices_append_compl R J).symm.append .rfl
    exact .of_isDoublyWeightedZeroSumSeq ((isDoublyWeightedZeroSumSeq_perm_iff hperm_all).mpr hdw)

private lemma zmod5_one_ne_neg_one : (1 : ZMod 5) ≠ -1 := by decide

private lemma zmod5_ne_zero_mem {y : ZMod 5} (hy : y ≠ 0) :
    y ∈ ([1, 2, 3, 4] : List (ZMod 5)) := by
  fin_cases y
  · exact absurd rfl hy
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))

private lemma pair_zero_of_four_sum_zero_check :
    ([1, 2, 3, 4] : List (ZMod 5)).all (fun y₁ ↦
      ([1, 2, 3, 4] : List (ZMod 5)).all (fun y₂ ↦
        ([1, 2, 3, 4] : List (ZMod 5)).all (fun y₃ ↦
          let y₄ := -(y₁ + y₂ + y₃)
          decide (y₄ = 0 ∨ 2 < ([y₁, y₂, y₃, y₄] : List (ZMod 5)).count y₁ ∨
            2 < ([y₁, y₂, y₃, y₄] : List (ZMod 5)).count y₂ ∨
            2 < ([y₁, y₂, y₃, y₄] : List (ZMod 5)).count y₃ ∨
            y₁ + y₂ = 0 ∨ y₁ + y₃ = 0 ∨ y₁ + y₄ = 0)))) = true := by
  decide

private lemma pair_zero_of_four_sum_zero (y₁ y₂ y₃ : ZMod 5) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hy₃ : y₃ ≠ 0) (hy₄ : -(y₁ + y₂ + y₃) ≠ 0)
    (hcnt : ∀ z : ZMod 5, ([y₁, y₂, y₃, -(y₁ + y₂ + y₃)] : List (ZMod 5)).count z ≤ 2) :
    y₁ + y₂ = 0 ∨ y₁ + y₃ = 0 ∨ y₁ + -(y₁ + y₂ + y₃) = 0 := by
  have h := List.all_eq_true.mp pair_zero_of_four_sum_zero_check y₁ (zmod5_ne_zero_mem hy₁)
  have h := List.all_eq_true.mp h y₂ (zmod5_ne_zero_mem hy₂)
  have h := List.all_eq_true.mp h y₃ (zmod5_ne_zero_mem hy₃)
  simp only [decide_eq_true_eq] at h
  have h1 := hcnt y₁; have h2 := hcnt y₂; have h3 := hcnt y₃
  rcases h with h | h | h | h | h
  · exact absurd h hy₄
  · omega
  · omega
  · omega
  · exact h

private lemma exists_quadResidues_five_four_not_all_eq {y₁ y₂ y₃ y₄ : ZMod 5}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (hy₄ : y₄ ≠ 0)
    (hcnt : ∀ z : ZMod 5, ([y₁, y₂, y₃, y₄] : List (ZMod 5)).count z ≤ 2) :
    ∃ c₁ ∈ quadResidues 5, ∃ c₂ ∈ quadResidues 5, ∃ c₃ ∈ quadResidues 5,
      ∃ c₄ ∈ quadResidues 5, c₁ * y₁ + c₂ * y₂ + c₃ * y₃ + c₄ * y₄ = 0 ∧
        ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ c₃ = c₄) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q5 : Finset (ZMod 5) := {(1 : ZMod 5), -1}
  have hQ5_card : Q5.card = 2 := Finset.card_pair zmod5_one_ne_neg_one
  have hQ5_mem : ∀ c ∈ Q5, c ∈ quadResidues 5 := fun c hc ↦ by
    rw [quadResidues_five]; simpa [Q5] using hc
  let A : ZMod 5 → Finset (ZMod 5) := fun y ↦ Q5.image (· * y)
  have hA_card : ∀ y : ZMod 5, y ≠ 0 → (A y).card = 2 := fun y hy ↦ by
    rw [Finset.card_image_of_injective Q5 (mul_left_injective₀ hy), hQ5_card]
  have hA_ne : ∀ y : ZMod 5, (A y).Nonempty := fun y ↦
    ⟨1 * y, Finset.mem_image_of_mem _ (by simp [Q5])⟩
  have hcd12 : 3 ≤ (A y₁ + A y₂).card := by
    have h := ZMod.cauchy_davenport Nat.prime_five (hA_ne y₁) (hA_ne y₂)
    rw [hA_card y₁ hy₁, hA_card y₂ hy₂] at h; omega
  have hcd123 : 4 ≤ ((A y₁ + A y₂) + A y₃).card := by
    have h := ZMod.cauchy_davenport Nat.prime_five ((hA_ne y₁).add (hA_ne y₂)) (hA_ne y₃)
    rw [hA_card y₃ hy₃] at h; omega
  have hcd1234 : 5 ≤ ((A y₁ + A y₂ + A y₃) + A y₄).card := by
    have h := ZMod.cauchy_davenport Nat.prime_five
      (((hA_ne y₁).add (hA_ne y₂)).add (hA_ne y₃)) (hA_ne y₄)
    rw [hA_card y₄ hy₄] at h; omega
  have hle : (A y₁ + A y₂ + A y₃ + A y₄).card ≤ 5 := by
    simpa [ZMod.card] using Finset.card_le_univ (A y₁ + A y₂ + A y₃ + A y₄)
  have huniv : A y₁ + A y₂ + A y₃ + A y₄ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  have h0mem : (0 : ZMod 5) ∈ A y₁ + A y₂ + A y₃ + A y₄ := huniv ▸ Finset.mem_univ 0
  rcases Finset.mem_add.mp h0mem with ⟨s₁₂₃, hs₁₂₃, s₄, hs₄, hsum4⟩
  rcases Finset.mem_add.mp hs₁₂₃ with ⟨s₁₂, hs₁₂, s₃, hs₃, hsum3⟩
  rcases Finset.mem_add.mp hs₁₂ with ⟨s₁, hs₁, s₂, hs₂, hsum2⟩
  rcases Finset.mem_image.mp hs₁ with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨c₂, hc₂, rfl⟩
  rcases Finset.mem_image.mp hs₃ with ⟨c₃, hc₃, rfl⟩
  rcases Finset.mem_image.mp hs₄ with ⟨c₄, hc₄, rfl⟩
  by_cases hne : ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ c₃ = c₄)
  · exact ⟨c₁, hQ5_mem c₁ hc₁, c₂, hQ5_mem c₂ hc₂, c₃, hQ5_mem c₃ hc₃, c₄, hQ5_mem c₄ hc₄,
      by linear_combination hsum2 + hsum3 + hsum4, hne⟩
  · push Not at hne
    rcases hne with ⟨rfl, rfl, rfl⟩
    have hc1_ne : c₁ ≠ 0 := ne_zero_of_mem_quadResidues (hQ5_mem c₁ hc₁)
    have hsum0 : y₁ + y₂ + y₃ + y₄ = 0 := by
      have hmul : c₁ * (y₁ + y₂ + y₃ + y₄) = 0 := by linear_combination hsum2 + hsum3 + hsum4
      exact (mul_eq_zero.mp hmul).resolve_left hc1_ne
    have hy4_eq : y₄ = -(y₁ + y₂ + y₃) := by linear_combination hsum0
    have hpair : y₁ + y₂ = 0 ∨ y₁ + y₃ = 0 ∨ y₁ + y₄ = 0 := by
      have hy4_ne : -(y₁ + y₂ + y₃) ≠ 0 := hy4_eq ▸ hy₄
      rw [hy4_eq] at hcnt ⊢
      exact pair_zero_of_four_sum_zero y₁ y₂ y₃ hy₁ hy₂ hy₃ hy4_ne hcnt
    have h1Q : (1 : ZMod 5) ∈ quadResidues 5 := one_mem_quadResidues 5
    have hn1Q : (-1 : ZMod 5) ∈ quadResidues 5 :=
      neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) h1Q
    rcases hpair with hp12 | hp13 | hp14
    · refine ⟨1, h1Q, 1, h1Q, -1, hn1Q, -1, hn1Q, ?_,
        by simp [zmod5_one_ne_neg_one]⟩
      linear_combination 2 * hp12 - hsum0
    · refine ⟨1, h1Q, -1, hn1Q, 1, h1Q, -1, hn1Q, ?_,
        by simp [zmod5_one_ne_neg_one]⟩
      linear_combination 2 * hp13 - hsum0
    · refine ⟨1, h1Q, -1, hn1Q, -1, hn1Q, 1, h1Q, ?_,
        by simp [zmod5_one_ne_neg_one]⟩
      linear_combination 2 * hp14 - hsum0

private lemma isDoublyWeightedZeroSumSeq_quadResidues_five_of_four {T : List (ZMod 5)}
    (hTlen : T.length = 4) (hno0 : ∀ y ∈ T, y ≠ 0) (hcnt : ∀ z : ZMod 5, T.count z ≤ 2) :
    IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) (T ++ [0, 0]) := by
  rcases T with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, _ | _⟩⟩⟩⟩
  · cases hTlen
  · cases hTlen
  · cases hTlen
  · cases hTlen
  · obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hsum, hne⟩ :=
      exists_quadResidues_five_four_not_all_eq
        (hno0 y₁ (by simp)) (hno0 y₂ (by simp)) (hno0 y₃ (by simp)) (hno0 y₄ (by simp)) hcnt
    have hc1' : c₁ = 1 ∨ c₁ = -1 := by simpa [quadResidues_five] using hc₁
    have hc2' : c₂ = 1 ∨ c₂ = -1 := by simpa [quadResidues_five] using hc₂
    have hc3' : c₃ = 1 ∨ c₃ = -1 := by simpa [quadResidues_five] using hc₃
    have hc4' : c₄ = 1 ∨ c₄ = -1 := by simpa [quadResidues_five] using hc₄
    have hd : ∃ d₁ ∈ quadResidues 5, ∃ d₂ ∈ quadResidues 5,
        c₁ + c₂ + c₃ + c₄ + d₁ + d₂ = 0 := by
      have h1Q : (1 : ZMod 5) ∈ quadResidues 5 := one_mem_quadResidues 5
      have hn1Q : (-1 : ZMod 5) ∈ quadResidues 5 :=
        neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) h1Q
      rcases hc1' with rfl | rfl <;> rcases hc2' with rfl | rfl <;>
        rcases hc3' with rfl | rfl <;> rcases hc4' with rfl | rfl <;>
        first
        | exact (hne ⟨rfl, rfl, rfl⟩).elim
        | exact ⟨1, h1Q, -1, hn1Q, by decide⟩
        | exact ⟨1, h1Q, 1, h1Q, by decide⟩
        | exact ⟨-1, hn1Q, -1, hn1Q, by decide⟩
    rcases hd with ⟨d₁, hd₁, d₂, hd₂, hcd⟩
    rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
    refine ⟨by simp, ![c₁, c₂, c₃, c₄, d₁, d₂], fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> assumption
    · have h0 : ∑ i : Fin 6, ![c₁, c₂, c₃, c₄, d₁, d₂] i *
          ([y₁, y₂, y₃, y₄] ++ [0, 0] : List (ZMod 5))[i.1] = 0 := by
        rw [Fin.sum_univ_six]; simpa [add_assoc] using hsum
      exact h0
    · have h0 : ∑ i : Fin 6, ![c₁, c₂, c₃, c₄, d₁, d₂] i = 0 := by
        rw [Fin.sum_univ_six]; simpa [add_assoc] using hcd
      exact h0
  · simp at hTlen

private lemma isDoublyWeightedZeroSumSeq_quadResidues_five_pair_zeros {x₁ x₂ : ZMod 5}
    (hw : IsWeightedZeroSumSeq (quadResidues 5) [x₁, x₂]) :
    IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) ([x₁, x₂, 0, 0] : List (ZMod 5)) := by
  rcases isWeightedZeroSumSeq_iff.mp hw with ⟨_, a, ha, hsum⟩
  have h0 : ∑ i : Fin 2, a i * ([x₁, x₂] : List (ZMod 5))[i.1] = 0 := hsum
  rw [Fin.sum_univ_two] at h0
  have ha0 : a 0 ∈ quadResidues 5 := ha 0
  have ha1 : a 1 ∈ quadResidues 5 := ha 1
  have hna0 : -a 0 ∈ quadResidues 5 :=
    neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) ha0
  have hna1 : -a 1 ∈ quadResidues 5 :=
    neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) ha1
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simp, ![a 0, a 1, -a 0, -a 1], fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> assumption
  · have h1 : ∑ i : Fin 4, ![a 0, a 1, -a 0, -a 1] i *
        ([x₁, x₂, 0, 0] : List (ZMod 5))[i.1] = 0 := by
      rw [Fin.sum_univ_four]; simpa [add_assoc] using h0
    exact h1
  · have h1 : ∑ i : Fin 4, ![a 0, a 1, -a 0, -a 1] i = 0 := by
      rw [Fin.sum_univ_four]; simp
    exact h1

private lemma isDoublyWeightedZeroSumSeq_quadResidues_five_triple_zeros {x₁ x₂ x₃ : ZMod 5}
    (hw : IsWeightedZeroSumSeq (quadResidues 5) [x₁, x₂, x₃]) :
    IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5)
      ([x₁, x₂, x₃, 0, 0, 0] : List (ZMod 5)) := by
  rcases isWeightedZeroSumSeq_iff.mp hw with ⟨_, a, ha, hsum⟩
  have h0 : ∑ i : Fin 3, a i * ([x₁, x₂, x₃] : List (ZMod 5))[i.1] = 0 := hsum
  rw [Fin.sum_univ_three] at h0
  have ha0 : a 0 ∈ quadResidues 5 := ha 0
  have ha1 : a 1 ∈ quadResidues 5 := ha 1
  have ha2 : a 2 ∈ quadResidues 5 := ha 2
  have hna0 : -a 0 ∈ quadResidues 5 :=
    neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) ha0
  have hna1 : -a 1 ∈ quadResidues 5 :=
    neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) ha1
  have hna2 : -a 2 ∈ quadResidues 5 :=
    neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) ha2
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simp, ![a 0, a 1, a 2, -a 0, -a 1, -a 2], fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> assumption
  · have h1 : ∑ i : Fin 6, ![a 0, a 1, a 2, -a 0, -a 1, -a 2] i *
        ([x₁, x₂, x₃, 0, 0, 0] : List (ZMod 5))[i.1] = 0 := by
      rw [Fin.sum_univ_six]; simpa [add_assoc] using h0
    exact h1
  · have h1 : ∑ i : Fin 6, ![a 0, a 1, a 2, -a 0, -a 1, -a 2] i = 0 := by
      rw [Fin.sum_univ_six]; simp; ring
    exact h1

private lemma isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair (x : ZMod 5) :
    IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) ([x, x] : List (ZMod 5)) := by
  rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
  refine ⟨by simp, ![1, -1], fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact one_mem_quadResidues 5
    · exact neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide)
        (one_mem_quadResidues 5)
  · have h : ∑ i : Fin 2, ![1, -1] i * ([x, x] : List (ZMod 5))[i.1] = 0 := by
      rw [Fin.sum_univ_two]; simp
    exact h
  · have h : ∑ i : Fin 2, (![1, -1] : Fin 2 → ZMod 5) i = 0 := by
      rw [Fin.sum_univ_two]; simp
    exact h

private lemma hasWeightedConsecZeroSum_quadResidues_three_of_nonzero {u₁ u₂ u₃ : ZMod 5}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    IsWeightedZeroSumSeq (quadResidues 5) [u₁, u₂] ∨
      IsWeightedZeroSumSeq (quadResidues 5) [u₂, u₃] ∨
      IsWeightedZeroSumSeq (quadResidues 5) [u₁, u₂, u₃] := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hle : Module.weightedConsecZeroSum (ZMod 5) (ZMod 5) (quadResidues 5) ≤
      ([u₁, u₂, u₃] : List (ZMod 5)).length := by
    rw [← singleC_eq_weightedConsecZeroSum, singleC_quadResidues Nat.prime_five (by decide)]
    simp
  obtain ⟨T, hne, ⟨L, R, hLR⟩, hT⟩ :=
    Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le (quadResidues_nonempty 5) hle
  have hTw : IsWeightedZeroSumSeq (quadResidues 5) T := ⟨hne, hT⟩
  have hTlen_ge2 : 2 ≤ T.length := by
    by_contra hlt
    have hTlen1 : T.length = 1 := by have := List.length_pos_iff.mpr hne; omega
    rcases List.length_eq_one_iff.mp hTlen1 with ⟨z, rfl⟩
    rcases List.isWeightedZeroSum_singleton.mp hT with ⟨a, ha, ha0⟩
    have hz_eq : z = 0 :=
      (mul_eq_zero.mp (by simpa using ha0)).resolve_left (ne_zero_of_mem_quadResidues ha)
    have hz_mem : z ∈ ([u₁, u₂, u₃] : List (ZMod 5)) := by
      have hinf : ([z] : List (ZMod 5)) <:+: [u₁, u₂, u₃] := ⟨L, R, hLR⟩
      exact hinf.subset (by simp)
    rw [hz_eq] at hz_mem
    simp [hu₁.symm, hu₂.symm, hu₃.symm] at hz_mem
  have hsum_len : L.length + T.length + R.length = 3 := by
    have := congrArg List.length hLR
    simpa [add_assoc] using this
  rcases L with _ | ⟨a, _ | _⟩
  · simp only [List.length_nil, zero_add] at hsum_len
    rcases (by omega : T.length = 2 ∨ T.length = 3) with h2 | h3'
    · have hRlen : R.length = 1 := by omega
      rcases List.length_eq_one_iff.mp hRlen with ⟨r, rfl⟩
      rcases T with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
      · cases h2
      · cases h2
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hLR
        rcases hLR with ⟨rfl, rfl, _⟩
        exact Or.inl hTw
      · cases h2
    · have hRnil : R = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
      subst hRnil
      simp only [List.nil_append, List.append_nil] at hLR
      rw [hLR] at hTw
      exact Or.inr (Or.inr hTw)
  · simp only [List.length_cons, List.length_nil, zero_add] at hsum_len
    have hTlen2 : T.length = 2 := by omega
    have hRnil : R = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst hRnil
    rcases T with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
    · cases hTlen2
    · cases hTlen2
    · simp only [List.cons_append, List.append_nil, List.cons.injEq] at hLR
      rcases hLR with ⟨_, rfl, rfl⟩
      exact Or.inr (Or.inl hTw)
    · cases hTlen2
  · simp only [List.length_cons] at hsum_len; omega

private lemma hasDoublyWeightedConsecSubseq_five_of_patterns {S : List (ZMod 5)}
    (A B : List (ZMod 5)) {u₁ u₂ u₃ : ZMod 5} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (hA : A <:+: S) (hAp : A.Perm [u₁, u₂, 0, 0])
    (hB : B <:+: S) (hBp : B.Perm [u₂, u₃, 0, 0])
    (hS : S.Perm [u₁, u₂, u₃, 0, 0, 0]) :
    HasDoublyWeightedConsecSubseq (quadResidues 5) (oneSet 5) S := by
  rcases hasWeightedConsecZeroSum_quadResidues_three_of_nonzero hu₁ hu₂ hu₃ with hw | hw | hw
  · exact ⟨A, hA, (isDoublyWeightedZeroSumSeq_quadResidues_five_pair_zeros hw).perm hAp.symm⟩
  · exact ⟨B, hB, (isDoublyWeightedZeroSumSeq_quadResidues_five_pair_zeros hw).perm hBp.symm⟩
  · exact .of_isDoublyWeightedZeroSumSeq
      ((isDoublyWeightedZeroSumSeq_quadResidues_five_triple_zeros hw).perm hS.symm)

/-- Exact evaluation `C_{Q_5, 1} = 6`. -/
theorem constC_quadResidues_oneSet_five : constC 5 (quadResidues 5) (oneSet 5) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply le_antisymm _ (six_le_constC_quadResidues_oneSet Nat.prime_five (by decide))
  rw [constC_le_iff (by decide : 1 ≤ 5) (quadResidues_nonempty 5) (oneSet_nonempty 5)]
  refine ⟨by decide, fun S₀ hS₀len ↦ ?_⟩
  obtain ⟨x_sh, hx_sh⟩ := exists_translateSeq_zero_mode S₀
  rw [← hasDoublyWeightedConsecSubseq_translateSeq_iff x_sh]
  set S := translateSeq S₀ x_sh
  have hSlen : S.length = 6 := (length_translateSeq S₀ x_sh).trans hS₀len
  have hS_ge2 : 2 ≤ S.count 0 :=
    exists_zero_count_ge_two_of_card_lt Nat.prime_five hx_sh (by rw [hSlen]; decide)
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, hSeq⟩ :
      ∃ x₀ x₁ x₂ x₃ x₄ x₅, S = [x₀, x₁, x₂, x₃, x₄, x₅] := by
    rcases S with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | tl⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨x₀, x₁, x₂, x₃, x₄, x₅, rfl⟩ | simp at hSlen
  rw [hSeq] at hS_ge2 hx_sh ⊢
  by_cases hadj : x₀ = x₁ ∨ x₁ = x₂ ∨ x₂ = x₃ ∨ x₃ = x₄ ∨ x₄ = x₅
  · rcases hadj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[x₀, x₀], ⟨[], [x₂, x₃, x₄, x₅], rfl⟩,
        isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair x₀⟩
    · exact ⟨[x₁, x₁], ⟨[x₀], [x₃, x₄, x₅], rfl⟩,
        isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair x₁⟩
    · exact ⟨[x₂, x₂], ⟨[x₀, x₁], [x₄, x₅], rfl⟩,
        isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair x₂⟩
    · exact ⟨[x₃, x₃], ⟨[x₀, x₁, x₂], [x₅], rfl⟩,
        isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair x₃⟩
    · exact ⟨[x₄, x₄], ⟨[x₀, x₁, x₂, x₃], [], rfl⟩,
        isDoublyWeightedZeroSumSeq_quadResidues_five_eq_pair x₄⟩
  · push Not at hadj
    rcases hadj with ⟨h01, h12, h23, h34, h45⟩
    have hcnt0_eq : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (ZMod 5)).count 0 =
        (if x₀ = 0 then 1 else 0) + (if x₁ = 0 then 1 else 0) +
        ((if x₂ = 0 then 1 else 0) + (if x₃ = 0 then 1 else 0)) +
        ((if x₄ = 0 then 1 else 0) + (if x₅ = 0 then 1 else 0)) := by
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hp_le : ∀ a b : ZMod 5, a ≠ b →
        (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ 1 := fun a b hab ↦ by
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hab
      all_goals omega
    have hp01 := hp_le x₀ x₁ h01
    have hp23 := hp_le x₂ x₃ h23
    have hp45 := hp_le x₄ x₅ h45
    rcases (by omega : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (ZMod 5)).count 0 = 2 ∨
        ([x₀, x₁, x₂, x₃, x₄, x₅] : List (ZMod 5)).count 0 = 3) with h2 | h3
    · obtain ⟨T, hperm, hTlen, hT0, hTy⟩ :=
        exists_perm_append_replicate_zero (k := 2) (S := [x₀, x₁, x₂, x₃, x₄, x₅]) (by omega)
      have hT4 : T.length = 4 := by simpa using hTlen
      have hTno0 : ∀ y ∈ T, y ≠ 0 := fun y hy hy0 ↦ by
        subst hy0; exact (List.count_pos_iff.mpr hy).ne' (by omega : T.count 0 = 0)
      have hTcnt : ∀ z : ZMod 5, T.count z ≤ 2 := fun z ↦ by
        by_cases hz0 : z = 0
        · subst hz0; omega
        · rw [hTy z hz0]; exact (hx_sh z).trans h2.le
      have hw := isDoublyWeightedZeroSumSeq_quadResidues_five_of_four hT4 hTno0 hTcnt
      exact .of_isDoublyWeightedZeroSumSeq
        ((isDoublyWeightedZeroSumSeq_perm_iff hperm).mpr hw)
    · have he1 : (if x₀ = 0 then 1 else 0) + (if x₁ = 0 then 1 else 0) = 1 := by omega
      have he2 : (if x₂ = 0 then 1 else 0) + (if x₃ = 0 then 1 else 0) = 1 := by omega
      have he3 : (if x₄ = 0 then 1 else 0) + (if x₅ = 0 then 1 else 0) = 1 := by omega
      by_cases hx0 : x₀ = 0
      · subst hx0
        have hx1 : x₁ ≠ 0 := h01.symm
        by_cases hx2 : x₂ = 0
        · subst hx2
          have hx3 : x₃ ≠ 0 := h23.symm
          by_cases hx4 : x₄ = 0
          · subst hx4
            exact hasDoublyWeightedConsecSubseq_five_of_patterns [0, x₁, 0, x₃] [0, x₃, 0, x₅]
              hx1 hx3 h45.symm ⟨[], [0, x₅], rfl⟩
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
              ⟨[0, x₁], [], rfl⟩
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
          · have hx5 : x₅ = 0 := by by_contra h; simp [hx4, h] at he3
            subst hx5
            exact hasDoublyWeightedConsecSubseq_five_of_patterns [0, x₁, 0, x₃] [0, x₃, x₄, 0]
              hx1 hx3 hx4 ⟨[], [x₄, 0], rfl⟩
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
              ⟨[0, x₁], [], rfl⟩
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
              (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
        · have hx3 : x₃ = 0 := by by_contra h; simp [hx2, h] at he2
          subst hx3
          have hx5 : x₅ = 0 := by by_contra h; simp [h34.symm, h] at he3
          subst hx5
          exact hasDoublyWeightedConsecSubseq_five_of_patterns [0, x₁, x₂, 0] [x₂, 0, x₄, 0]
            hx1 hx2 h34.symm ⟨[], [x₄, 0], rfl⟩
            (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
            ⟨[0, x₁], [], rfl⟩
            (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
            (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
      · have hx1 : x₁ = 0 := by by_contra h; simp [hx0, h] at he1
        subst hx1
        have hx3 : x₃ = 0 := by by_contra h; simp [h12.symm, h] at he2
        subst hx3
        have hx5 : x₅ = 0 := by by_contra h; simp [h34.symm, h] at he3
        subst hx5
        exact hasDoublyWeightedConsecSubseq_five_of_patterns [x₀, 0, x₂, 0] [x₂, 0, x₄, 0]
          hx0 h12.symm h34.symm ⟨[], [x₄, 0], rfl⟩
          (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
          ⟨[x₀, 0], [], rfl⟩
          (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)
          (List.perm_iff_count.mpr fun z ↦ by simp [List.count_cons]; omega)

private lemma exists_perm_pair_nodup_of_len_six_count_le_two {p : ℕ} (hp : p.Prime)
    {R : List (ZMod p)} (hlen : R.length = 6) (hcnt : ∀ y : ZMod p, R.count y ≤ 2) :
    ∃ T₁ T₂ : List (ZMod p), R.Perm (T₁ ++ T₂) ∧ T₁.length = 3 ∧ T₂.length = 3 ∧
      T₁.Nodup ∧ T₂.Nodup := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let A₂ : Finset (ZMod p) := Finset.univ.filter fun x ↦ R.count x = 2
  let A₁ : Finset (ZMod p) := Finset.univ.filter fun x ↦ R.count x = 1
  have hdisj : Disjoint A₂ A₁ := Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by omega
  have hperm_all : (A₂.toList ++ A₂.toList ++ A₁.toList).Perm R := by
    rw [List.perm_iff_count]
    intro x
    have h2 : A₂.toList.count x = if R.count x = 2 then 1 else 0 := by
      rw [List.Nodup.count (Finset.nodup_toList A₂)]; simp [A₂]
    have h1 : A₁.toList.count x = if R.count x = 1 then 1 else 0 := by
      rw [List.Nodup.count (Finset.nodup_toList A₁)]; simp [A₁]
    simp only [List.count_append, h2, h1]
    have hxle := hcnt x
    split_ifs <;> omega
  have hcard_eq : 2 * A₂.card + A₁.card = 6 := by
    have hl := hperm_all.length_eq
    simp only [List.length_append, Finset.length_toList] at hl
    omega
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq (by omega : 3 - A₂.card ≤ A₁.card)
  let S₁ := A₂ ∪ B₁
  let S₂ := A₂ ∪ (A₁ \ B₁)
  have hd₁ : Disjoint A₂ B₁ := hdisj.mono_right hB₁sub
  have hd₂ : Disjoint A₂ (A₁ \ B₁) := hdisj.mono_right Finset.sdiff_subset
  refine ⟨S₁.toList, S₂.toList, ?_, ?_, ?_, Finset.nodup_toList S₁, Finset.nodup_toList S₂⟩
  · rw [List.perm_iff_count]
    intro x
    have hc1 : S₁.toList.count x = if x ∈ S₁ then 1 else 0 := by
      rw [List.Nodup.count (Finset.nodup_toList S₁)]; simp
    have hc2 : S₂.toList.count x = if x ∈ S₂ then 1 else 0 := by
      rw [List.Nodup.count (Finset.nodup_toList S₂)]; simp
    rw [List.count_append, hc1, hc2]
    have hxle := hcnt x
    by_cases hx2 : R.count x = 2
    · have hxA₂ : x ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2⟩
      have hs1 : x ∈ S₁ := Finset.mem_union_left B₁ hxA₂
      have hs2 : x ∈ S₂ := Finset.mem_union_left (A₁ \ B₁) hxA₂
      simp [hx2, hs1, hs2]
    · have hxnA₂ : x ∉ A₂ := fun h ↦ hx2 (Finset.mem_filter.mp h).2
      by_cases hx1 : R.count x = 1
      · have hxA₁ : x ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
        by_cases hxB₁ : x ∈ B₁
        · have hs1 : x ∈ S₁ := Finset.mem_union_right A₂ hxB₁
          have hs2 : x ∉ S₂ := fun h ↦ by
            rcases Finset.mem_union.mp h with h2 | h2
            · exact hxnA₂ h2
            · exact (Finset.mem_sdiff.mp h2).2 hxB₁
          simp [hx1, hs1, hs2]
        · have hs1 : x ∉ S₁ := fun h ↦ by
            rcases Finset.mem_union.mp h with h2 | h2
            · exact hxnA₂ h2
            · exact hxB₁ h2
          have hs2 : x ∈ S₂ := Finset.mem_union_right A₂ (Finset.mem_sdiff.mpr ⟨hxA₁, hxB₁⟩)
          simp [hx1, hs1, hs2]
      · have hx0 : R.count x = 0 := by omega
        have hxnA₁ : x ∉ A₁ := fun h ↦ hx1 (Finset.mem_filter.mp h).2
        have hxns1 : x ∉ S₁ := fun h ↦ by
          rcases Finset.mem_union.mp h with h2 | h2
          · exact hxnA₂ h2
          · exact hxnA₁ (hB₁sub h2)
        have hxns2 : x ∉ S₂ := fun h ↦ by
          rcases Finset.mem_union.mp h with h2 | h2
          · exact hxnA₂ h2
          · exact hxnA₁ (Finset.sdiff_subset h2)
        simp [hx0, hxns1, hxns2]
  · rw [Finset.length_toList, Finset.card_union_of_disjoint hd₁, hB₁card]; omega
  · rw [Finset.length_toList, Finset.card_union_of_disjoint hd₂,
      Finset.card_sdiff_of_subset hB₁sub, hB₁card]; omega

private lemma hasDoublyWeightedConsecSubseq_of_three_zeros {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {S : List (ZMod p)} (hSlen : S.length = 9) (h30 : 3 ≤ S.count 0) :
    HasDoublyWeightedConsecSubseq (quadResidues p) (oneSet p) S := by
  by_cases hnz : 3 ≤ S.countP (fun x ↦ decide (x ≠ 0))
  · obtain ⟨T, hperm, _, _, _⟩ := exists_perm_append_replicate_zero h30
    have hTnz : 3 ≤ T.countP (fun x ↦ decide (x ≠ 0)) := by
      have hcnt := hperm.countP_eq (fun x : ZMod p ↦ decide (x ≠ 0))
      rw [List.countP_append] at hcnt
      have hz : (List.replicate 3 (0 : ZMod p)).countP (fun x ↦ decide (x ≠ 0)) = 0 := by simp
      omega
    exact .of_isDoublyWeightedZeroSumSeq ((isDoublyWeightedZeroSumSeq_perm_iff hperm).mpr
      (isDoublyWeightedZeroSumSeq_append_three_zeros hp hp7 hTnz))
  · exact ⟨[0, 0, 0], exists_infix_replicate_zero_of_three_mul (k := 3) hSlen (by omega),
      isDoublyWeightedZeroSumSeq_three_zeros_of_seven_le hp hp7⟩

/-- For every prime `p ≡ 3 (mod 4)` with `p ≠ 7`, `C_{Q_p, 1} = 9`. -/
theorem constC_quadResidues_oneSet_mod_four_eq_three_ne_seven {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hp7 : p ≠ 7) : constC p (quadResidues p) (oneSet p) = 9 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp3 : p = 3
  · subst hp3
    rw [quadResidues_three, constC_three_oneSet_oneSet]
  · have hp9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
    have hp11 : 11 ≤ p := by have := hp.two_le; omega
    apply le_antisymm _ (nine_le_constC_quadResidues_oneSet hp hp4)
    rw [constC_le_iff hp.one_lt.le (quadResidues_nonempty p) (oneSet_nonempty p)]
    refine ⟨by decide, fun S₀ hS₀len ↦ ?_⟩
    obtain ⟨x_sh, hx_sh⟩ := exists_translateSeq_zero_mode S₀
    rw [← hasDoublyWeightedConsecSubseq_translateSeq_iff x_sh]
    set S := translateSeq S₀ x_sh
    have hSlen : S.length = 9 := (length_translateSeq S₀ x_sh).trans hS₀len
    by_cases h30 : 3 ≤ S.count 0
    · exact hasDoublyWeightedConsecSubseq_of_three_zeros hp (by omega) hSlen h30
    · have hS_le2 : S.count 0 ≤ 2 := by omega
      have hS_pos : 1 ≤ S.count 0 := by
        have h0mem : S[0]'(by omega) ∈ S := List.getElem_mem (by omega)
        exact (List.count_pos_iff.mpr h0mem).trans_le (hx_sh _)
      have hex_sub : ∃ (k : ℕ) (T : List (ZMod p)),
          (k = 1 ∨ k = 2) ∧ T <:+: S ∧ T.length = 6 + k ∧ T.count 0 = k := by
        by_cases h1 : S.count 0 = 1
        · by_cases h7c : (S.take 7).count 0 = 1
          · exact ⟨1, S.take 7, Or.inl rfl, (List.take_prefix 7 S).isInfix,
              List.length_take_of_le (by omega), h7c⟩
          · have hsum7 : (S.take 7).count 0 + (S.drop 7).count 0 = S.count 0 := by
              rw [← List.count_append, List.take_append_drop]
            have htake2 : (S.take 2).count 0 = 0 := by
              have hsub2 : List.Sublist (S.take 2) (S.take 7) := by
                have heq : (S.take 7).take 2 = S.take 2 := by
                  rw [List.take_take, Nat.min_eq_left (by decide)]
                rw [← heq]; exact List.take_sublist 2 (S.take 7)
              have hle := hsub2.count_le (0 : ZMod p)
              omega
            have hdrop2 : (S.drop 2).count 0 = 1 := by
              have hsum2 : (S.take 2).count 0 + (S.drop 2).count 0 = S.count 0 := by
                rw [← List.count_append, List.take_append_drop]
              omega
            exact ⟨1, S.drop 2, Or.inl rfl, (List.drop_suffix 2 S).isInfix,
              by simp [hSlen], hdrop2⟩
        · have h2 : S.count 0 = 2 := by omega
          by_cases h0z : S[0]'(by omega) ≠ 0
          · have htake1 : S.take 1 = [S[0]'(by omega)] :=
              List.ext_getElem (by simp [hSlen]) fun i hi _ ↦ by
                have hi0 : i = 0 := by simp [hSlen] at hi; omega
                subst hi0; simp
            have hc1 : (S.take 1).count 0 = 0 := by simp [htake1, h0z]
            have hdrop1 : (S.drop 1).count 0 = 2 := by
              have hsum1 : (S.take 1).count 0 + (S.drop 1).count 0 = S.count 0 := by
                rw [← List.count_append, List.take_append_drop]
              omega
            exact ⟨2, S.drop 1, Or.inr rfl, (List.drop_suffix 1 S).isInfix,
              by simp [hSlen], hdrop1⟩
          · by_cases h8z : S[8]'(by omega) ≠ 0
            · have hdrop8 : S.drop 8 = [S[8]'(by omega)] :=
                List.ext_getElem (by simp [hSlen]) fun i hi _ ↦ by
                  have hi0 : i = 0 := by simp [hSlen] at hi; omega
                  subst hi0; simp
              have hc8 : (S.drop 8).count 0 = 0 := by simp [hdrop8, h8z]
              have htake8 : (S.take 8).count 0 = 2 := by
                have hsum8 : (S.take 8).count 0 + (S.drop 8).count 0 = S.count 0 := by
                  rw [← List.count_append, List.take_append_drop]
                omega
              exact ⟨2, S.take 8, Or.inr rfl, (List.take_prefix 8 S).isInfix,
                List.length_take_of_le (by omega), htake8⟩
            · push Not at h0z h8z
              have htake7_ge : 1 ≤ (S.take 7).count 0 := by
                have hmem : (0 : ZMod p) ∈ S.take 7 := by
                  rw [← h0z, ← (List.getElem_take :
                    (S.take 7)[0]'(by simp [List.length_take, hSlen]) = S[0]'(by omega))]
                  exact List.getElem_mem _
                exact List.count_pos_iff.mpr hmem
              have hdrop7_ge : 1 ≤ (S.drop 7).count 0 := by
                have hmem : (0 : ZMod p) ∈ S.drop 7 := by
                  rw [← h8z, ← (List.getElem_drop :
                    (S.drop 7)[1]'(by simp [List.length_drop, hSlen]) = S[8]'(by omega))]
                  exact List.getElem_mem _
                exact List.count_pos_iff.mpr hmem
              have hsum7 : (S.take 7).count 0 + (S.drop 7).count 0 = S.count 0 := by
                rw [← List.count_append, List.take_append_drop]
              exact ⟨1, S.take 7, Or.inl rfl, (List.take_prefix 7 S).isInfix,
                List.length_take_of_le (by omega), by omega⟩
      rcases hex_sub with ⟨k, T, hk, hTinf, hTlen, hT0⟩
      obtain ⟨R, hpermT, hRlen, hR0, hRy⟩ := exists_perm_append_replicate_zero hT0.ge
      have hR6 : R.length = 6 := by omega
      have hRno0 : ∀ y ∈ R, y ≠ 0 := fun y hy hy0 ↦ by
        subst hy0; exact (List.count_pos_iff.mpr hy).ne' (by omega : R.count 0 = 0)
      have hRcnt : ∀ y : ZMod p, R.count y ≤ 2 := fun y ↦ by
        by_cases hy0 : y = 0
        · subst hy0; omega
        · rw [hRy y hy0]
          exact (hTinf.sublist.count_le y).trans ((hx_sh y).trans hS_le2)
      obtain ⟨T₁, T₂, hpermR, hT₁len, hT₂len, hT₁nodup, hT₂nodup⟩ :=
        exists_perm_pair_nodup_of_len_six_count_le_two hp hR6 hRcnt
      have hT₁no0 : ∀ y ∈ T₁, y ≠ 0 := fun y hy ↦
        hRno0 y (hpermR.symm.subset (List.mem_append_left T₂ hy))
      have hT₂no0 : ∀ y ∈ T₂, y ≠ 0 := fun y hy ↦
        hRno0 y (hpermR.symm.subset (List.mem_append_right T₁ hy))
      obtain ⟨x₁, x₂, x₃, rfl⟩ : ∃ x₁ x₂ x₃, T₁ = [x₁, x₂, x₃] := by
        rcases T₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩ <;>
          first | exact ⟨x₁, x₂, x₃, rfl⟩ | cases hT₁len
      obtain ⟨y₁, y₂, y₃, rfl⟩ : ∃ y₁ y₂ y₃, T₂ = [y₁, y₂, y₃] := by
        rcases T₂ with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩ <;>
          first | exact ⟨y₁, y₂, y₃, rfl⟩ | cases hT₂len
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hT₁nodup hT₂nodup
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ha_sum, ha_ne0⟩ :=
        exists_quadResidues_triple_sum_ne_zero hp hp11
          (hT₁no0 x₁ (by simp)) (hT₁no0 x₂ (by simp)) (hT₁no0 x₃ (by simp))
          hT₁nodup.1.1 hT₁nodup.1.2 hT₁nodup.2.1
      obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hb_sum, hb_ne0⟩ :=
        exists_quadResidues_triple_sum_ne_zero hp hp11
          (hT₂no0 y₁ (by simp)) (hT₂no0 y₂ (by simp)) (hT₂no0 y₃ (by simp))
          hT₂nodup.1.1 hT₂nodup.1.2 hT₂nodup.2.1
      let L₁ : List (ZMod p) := [x₁, x₂, x₃]
      let L₂ : List (ZMod p) := [y₁, y₂, y₃]
      let w₁ : Fin L₁.length → ZMod p := ![a₁, a₂, a₃]
      let w₂ : Fin L₂.length → ZMod p := ![b₁, b₂, b₃]
      have hw₁ : ∀ i : Fin L₁.length, w₁ i ∈ quadResidues p := fun i ↦ by
        fin_cases i <;> assumption
      have hw₂ : ∀ j : Fin L₂.length, w₂ j ∈ quadResidues p := fun j ↦ by
        fin_cases j <;> assumption
      have hs₁ : ∑ i : Fin L₁.length, w₁ i * L₁[i] = 0 := by
        have h : ∑ i : Fin 3, w₁ i * L₁[i.1] = 0 := by
          rw [Fin.sum_univ_three]; simpa [w₁, L₁, add_assoc] using ha_sum
        exact h
      have hs₂ : ∑ j : Fin L₂.length, w₂ j * L₂[j] = 0 := by
        have h : ∑ j : Fin 3, w₂ j * L₂[j.1] = 0 := by
          rw [Fin.sum_univ_three]; simpa [w₂, L₂, add_assoc] using hb_sum
        exact h
      have hsw₁ : ∑ i : Fin L₁.length, w₁ i = a₁ + a₂ + a₃ := by
        have h : ∑ i : Fin 3, w₁ i = a₁ + a₂ + a₃ := by
          rw [Fin.sum_univ_three]; simp [w₁, add_assoc]
        exact h
      have hsw₂ : ∑ j : Fin L₂.length, w₂ j = b₁ + b₂ + b₃ := by
        have h : ∑ j : Fin 3, w₂ j = b₁ + b₂ + b₃ := by
          rw [Fin.sum_univ_three]; simp [w₂, add_assoc]
        exact h
      have hnz3 : 3 ≤ ([∑ i, w₁ i, ∑ j, w₂ j] ++ List.replicate k (1 : ZMod p)).countP
          (fun x ↦ decide (x ≠ 0)) := by
        rw [hsw₁, hsw₂, List.countP_append]
        have h12 : ([a₁ + a₂ + a₃, b₁ + b₂ + b₃] : List (ZMod p)).countP
            (fun x ↦ decide (x ≠ 0)) = 2 := by simp [ha_ne0, hb_ne0]
        have hk1 : (List.replicate k (1 : ZMod p)).countP (fun x ↦ decide (x ≠ 0)) = k := by
          rw [List.countP_replicate]
          split_ifs with h
          · rfl
          · simp at h
        omega
      have hdw := isDoublyWeightedZeroSumSeq_append_two_append_replicate_zero hp (by omega)
        (by omega : 1 ≤ k) hw₁ hs₁ hw₂ hs₂ hnz3
      have hperm_T : T.Perm (L₁ ++ (L₂ ++ List.replicate k 0)) := by
        refine hpermT.trans ?_
        rw [← List.append_assoc]
        exact hpermR.append .rfl
      exact ⟨T, hTinf, (isDoublyWeightedZeroSumSeq_perm_iff hperm_T).mpr hdw⟩

/-- Exact evaluation `C_{Q_7, 1} = 9`. -/
theorem constC_quadResidues_oneSet_seven : constC 7 (quadResidues 7) (oneSet 7) = 9 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply le_antisymm _ (nine_le_constC_quadResidues_oneSet Nat.prime_seven (by decide))
  rw [constC_le_iff (by decide : 1 ≤ 7) (quadResidues_nonempty 7) (oneSet_nonempty 7)]
  refine ⟨by decide, fun S₀ hS₀len ↦ ?_⟩
  obtain ⟨x_sh, hx_sh⟩ := exists_translateSeq_zero_mode S₀
  rw [← hasDoublyWeightedConsecSubseq_translateSeq_iff x_sh]
  set S := translateSeq S₀ x_sh
  have hSlen : S.length = 9 := (length_translateSeq S₀ x_sh).trans hS₀len
  have hS_ge2 : 2 ≤ S.count 0 :=
    exists_zero_count_ge_two_of_card_lt Nat.prime_seven hx_sh (by rw [hSlen]; decide)
  by_cases h30 : 3 ≤ S.count 0
  · exact hasDoublyWeightedConsecSubseq_of_three_zeros Nat.prime_seven (by decide) hSlen h30
  · have h2 : S.count 0 = 2 := by omega
    obtain ⟨T, hpermS, hTlen, hT0, hTy⟩ := exists_perm_append_replicate_zero (k := 2) h2.ge
    have hT7 : T.length = 7 := by omega
    have hTno0 : ∀ y ∈ T, y ≠ 0 := fun y hy hy0 ↦ by
      subst hy0; exact (List.count_pos_iff.mpr hy).ne' (by omega : T.count 0 = 0)
    have hTcnt : ∀ y : ZMod 7, T.count y ≤ 2 := fun y ↦ by
      by_cases hy0 : y = 0
      · subst hy0; omega
      · rw [hTy y hy0]; exact (hx_sh y).trans h2.le
    obtain ⟨J, hJcard, _⟩ := exists_four_sameQuadCoset_of_seven Nat.prime_seven (by omega) hTno0
    let T₁ := sublistOfIndices T J
    let T₂ := sublistOfIndices T Jᶜ
    have hT₁len : T₁.length = 4 := (length_sublistOfIndices T J).trans hJcard
    have hT₂len : T₂.length = 3 := by
      rw [length_sublistOfIndices, Finset.card_compl, Fintype.card_fin, hJcard]; omega
    have hT₁sub : List.Sublist T₁ T := sublistOfIndices_sublist T J
    have hT₂sub : List.Sublist T₂ T := sublistOfIndices_sublist T Jᶜ
    have hT₁no0 : ∀ y ∈ T₁, y ≠ 0 := fun y hy ↦ hTno0 y (hT₁sub.subset hy)
    have hT₂no0 : ∀ y ∈ T₂, y ≠ 0 := fun y hy ↦ hTno0 y (hT₂sub.subset hy)
    have hT₁cnt : ∀ y : ZMod 7, T₁.count y ≤ 2 := fun y ↦ (hT₁sub.count_le y).trans (hTcnt y)
    have hT₁_pair : ∃ i j : Fin T₁.length, i ≠ j ∧ T₁[i] ≠ T₁[j] := by
      by_contra hall
      push Not at hall
      let i₀ : Fin T₁.length := ⟨0, by omega⟩
      have hsub : (Finset.univ : Finset (Fin T₁.length)) ⊆
          Finset.univ.filter fun i : Fin T₁.length ↦ T₁[i] = T₁[i₀] := by
        intro i _
        by_cases hii₀ : i = i₀
        · subst hii₀; simp
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i i₀ hii₀⟩
      have h1 : 4 ≤ (Finset.univ.filter fun i : Fin T₁.length ↦ T₁[i] = T₁[i₀]).card := by
        simpa [hT₁len] using Finset.card_le_card hsub
      rw [card_filter_getElem_eq] at h1
      have := hT₁cnt T₁[i₀]
      omega
    rcases hT₁_pair with ⟨i, j, hij, hne_ij⟩
    have hcos_ij : SameQuadCoset T₁[i] T₁[j] := by
      have hmem_cos : ∀ t : Fin T₁.length, T₁[t] = T[(J.orderEmbOfFin rfl (t.cast
          (length_sublistOfIndices T J))).1] := fun t ↦ by
        simpa using getElem_sublistOfIndices T J (t.cast (length_sublistOfIndices T J))
      rcases ‹(∀ m ∈ J, T[m] ∈ quadResidues 7) ∨ (∀ m ∈ J, T[m] ∈ quadNonResidues 7)› with
          hQ | hN
      · exact sameQuadCoset_of_mem_quadResidues
          (hmem_cos i ▸ hQ _ (Finset.orderEmbOfFin_mem J rfl _))
          (hmem_cos j ▸ hQ _ (Finset.orderEmbOfFin_mem J rfl _))
      · exact sameQuadCoset_of_mem_quadNonResidues
          (hmem_cos i ▸ hN _ (Finset.orderEmbOfFin_mem J rfl _))
          (hmem_cos j ▸ hN _ (Finset.orderEmbOfFin_mem J rfl _))
    have hcompl_card : (({i, j} : Finset (Fin T₁.length))ᶜ).card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij, hT₁len]
    rcases Finset.card_eq_two.mp hcompl_card with ⟨k₁, k₂, hk12, hk_eq⟩
    have hk1c : k₁ ∈ ({i, j} : Finset (Fin T₁.length))ᶜ := by rw [hk_eq]; simp
    have hk2c : k₂ ∈ ({i, j} : Finset (Fin T₁.length))ᶜ := by rw [hk_eq]; simp
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk1c hk2c
    obtain ⟨w₁, hw₁, hs₁, hsw₁⟩ :=
      exists_quadResidues_seven_sum_ne_zero_of_sameQuadCoset hij hcos_ij hne_ij
        ⟨k₁, k₂, hk12, hk1c.1, hk1c.2, hk2c.1, hk2c.2,
          hT₁no0 _ (List.getElem_mem k₁.2), hT₁no0 _ (List.getElem_mem k₂.2)⟩
    have hT₂nz : 3 ≤ T₂.countP (fun x ↦ decide (x ≠ 0)) := by
      have hall : ∀ y ∈ T₂, decide (y ≠ 0) = true := fun y hy ↦ decide_eq_true (hT₂no0 y hy)
      rw [List.countP_eq_length.mpr hall, hT₂len]
    rcases isWeightedZeroSumSeq_iff.mp
        (isWeightedZeroSumSeq_quadResidues_of_three_nonzero Nat.prime_seven (by decide) hT₂nz) with
      ⟨_, w₂, hw₂, hs₂⟩
    have hnz3 : 3 ≤ ([∑ m, w₁ m, ∑ m, w₂ m] ++ List.replicate 2 (1 : ZMod 7)).countP
        (fun x ↦ decide (x ≠ 0)) := by
      rw [List.countP_append]
      have h1 : (List.replicate 2 (1 : ZMod 7)).countP (fun x ↦ decide (x ≠ 0)) = 2 := by
        simp [one_ne_zero]
      have h0 : 1 ≤ ([∑ m, w₁ m, ∑ m, w₂ m] : List (ZMod 7)).countP
          (fun x ↦ decide (x ≠ 0)) := by
        rw [List.countP_cons, List.countP_cons, List.countP_nil]
        simp [hsw₁]
      omega
    have hdw := isDoublyWeightedZeroSumSeq_append_two_append_replicate_zero Nat.prime_seven
      (by decide) (by decide : 1 ≤ 2) hw₁ hs₁ (fun j ↦ hw₂ j)
      (by simpa using hs₂) hnz3
    have hperm_all : S.Perm (T₁ ++ (T₂ ++ List.replicate 2 0)) := by
      refine hpermS.trans ?_
      rw [← List.append_assoc]
      exact (perm_sublistOfIndices_append_compl T J).symm.append .rfl
    exact .of_isDoublyWeightedZeroSumSeq ((isDoublyWeightedZeroSumSeq_perm_iff hperm_all).mpr hdw)

/-- Exact formula for `C_{Q_p, 1}` for every odd prime `p`: `6` if `p ≡ 1 (mod 4)`, and `9` if
`p ≡ 3 (mod 4)`. -/
theorem constC_quadResidues_oneSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    constC p (quadResidues p) (oneSet p) = if p % 4 = 1 then 6 else 9 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  split_ifs with hp4
  · by_cases hp5 : p = 5
    · subst hp5; exact constC_quadResidues_oneSet_five
    · exact constC_quadResidues_oneSet_mod_four_eq_one_ne_five hp hp4 hp5
  · have hp3 : p % 4 = 3 := by omega
    by_cases hp7 : p = 7
    · subst hp7; exact constC_quadResidues_oneSet_seven
    · exact constC_quadResidues_oneSet_mod_four_eq_three_ne_seven hp hp3 hp7

end Papers.arxiv_2601_14122

end
