module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Dragutinović, "An identity relating
   $n$-nacci numbers, partitions, and products of binomial coefficients", arXiv:2601.17401,
   https://arxiv.org/abs/2601.17401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17401.PartitionOrdersBase

/-!
# Comparing Partial Orders on Partitions

This module establishes the general order-comparison results in Section 4.1 of Dušan Dragutinović,
*An identity relating $n$-nacci numbers, partitions, and products of binomial coefficients*
(`arXiv:2601.17401`), re-exporting `PartitionOrdersBase`. Small-`g` coincidence, examples, Hasse
diagrams, the Section 1/4 summary proposition, and source-errata witnesses live in
`Papers.arxiv_2601_17401.PartitionExamples`.

## Main declarations

* `Papers.arxiv_2601_17401.finalTypeLe_of_mergeTwoParts` and
  `Papers.arxiv_2601_17401.finalTypeLe_of_partialPartitionLe`: grouping parts respects `≤_{ft}`,
  hence `PartialPartitionLe δ δ' → FinalTypeLe δ δ'`.
* `Papers.arxiv_2601_17401.not_finalTypeLe_of_card_parts_eq`: distinct partitions with equal
  numbers of parts are incomparable under `FinalTypeLe`.
* `Papers.arxiv_2601_17401.card_parts_le_and_rightDominanceLe_of_finalTypeLe`: `FinalTypeLe δ δ'`
  implies `δ.parts.card ≤ δ'.parts.card` and `RightDominanceLe δ δ'`.
* `Papers.arxiv_2601_17401.not_finalTypeLe_succ_and_bounds_of_finalTypeLe` and
  `Papers.arxiv_2601_17401.finalTypeLe_iff_partialPartitionLe_of_last_eq_one`: comparison when
  lengths differ by `1`, showing equivalence of `≤_{ft}` and `≤_{pp}` when `δ'_{n+1} = 1`.

## Source correspondence

* Lemma `lem:grouping` (`finalTypeLe_of_mergeTwoParts`), Proposition `prop:pp_implies_ft`
  (`finalTypeLe_of_partialPartitionLe`), Lemma `lem:sameparts` (`not_finalTypeLe_of_card_parts_eq`).
* Proposition `prop:ft_do` (`card_parts_le_and_rightDominanceLe_of_finalTypeLe`), Proposition
  `prop:comparingdeltas` (`not_finalTypeLe_succ_and_bounds_of_finalTypeLe`), and Corollary
  `cor:lastdeltaisone` (`finalTypeLe_iff_partialPartitionLe_of_last_eq_one`).

## Formalization Notes

* In `prop:ft_do`, the prose states `δ' ≤_{do} δ` immediately before writing the explicit
  inequality defining `δ ≤_{do} δ'` (`∑_{i=m-k}^m δ'_i ≤ ∑_{i=n-k}^n δ_i`); the latter matches
  the rest of the paper (`rem:do`, `prop:last`, `prop*`), whereas the reversed `δ' ≤_{do} δ`
  fails at `g = 3` (`exists_finalTypeLe_not_reverse_rightDominanceLe` in `PartitionExamples`).
* The proof of `cor:lastdeltaisone` asserts that the suffix bounds and `δₙ = δ'ₙ + 1` force
  `δᵢ ≤ δ'ᵢ` for `1 ≤ i < n`, which fails without invoking `≤_{ft}`
  (`exists_bounds_last_succ_not_part_le` in `PartitionExamples`); the corollary remains true.
-/

public section

open scoped Finset List

namespace Papers.arxiv_2601_17401

/-! ### Grouping parts preserves `≤_{ft}` -/

section GroupingImpliesFinalType

private def insertGe (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertGe x ys

private theorem insertGe_perm (x : ℕ) : ∀ l : List ℕ, (insertGe x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertGe]; split_ifs
    · exact List.Perm.refl _
    · exact ((insertGe_perm x ys).cons y).trans (List.Perm.swap x y ys)

private theorem insertGe_length (x : ℕ) (l : List ℕ) : (insertGe x l).length = l.length + 1 := by
  simpa using (insertGe_perm x l).length_eq

private theorem insertGe_pairwise (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (insertGe x l).Pairwise (· ≥ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hl => by
    have hy := List.pairwise_cons.mp hl
    simp only [insertGe]; split_ifs with hle
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hle
        · exact (hy.1 z hzs).trans hle, hl⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, insertGe_pairwise x hy.2⟩
      rcases List.mem_cons.mp ((insertGe_perm x ys).mem_iff.mp hz) with rfl | hzs
      · omega
      · exact hy.1 z hzs

private theorem take_sum_le_take_succ :
    ∀ (l : List ℕ) (k : ℕ), (l.take k).sum ≤ (l.take (k + 1)).sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | y :: ys, k + 1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (take_sum_le_take_succ ys k) y

private theorem add_take_sum_le_insertGe (x : ℕ) :
    ∀ (l : List ℕ) (k : ℕ), x + (l.take k).sum ≤ ((insertGe x l).take (k + 1)).sum
  | [], _ => by simp [insertGe]
  | y :: ys, 0 => by
    simp only [insertGe]; split_ifs
    · simp
    · simp; omega
  | y :: ys, k + 1 => by
    simp only [insertGe]; split_ifs
    · simp [List.sum_cons]
    · have ih := add_take_sum_le_insertGe x ys k
      simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem take_insertGe_le (x : ℕ) :
    ∀ (l : List ℕ) (k : ℕ), ((insertGe x l).take k).sum ≤ (l.take k).sum + x
  | [], k => by cases k <;> simp [insertGe]
  | _ :: _, 0 => by simp
  | y :: ys, k + 1 => by
    simp only [insertGe]; split_ifs
    · have := take_sum_le_take_succ (y :: ys) k
      rw [List.take_succ_cons, List.sum_cons]; omega
    · have ih := take_insertGe_le x ys k; simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem take_insertGe_double_le {a b : ℕ} (hba : b ≤ a) :
    ∀ {l : List ℕ}, (∀ z ∈ l, z ≤ a + b) → ∀ k : ℕ,
      ((insertGe a (insertGe b l)).take (k + 1)).sum ≤ (l.take k).sum + (a + b)
  | [], _, k => by rcases k with _ | _ <;> simp [insertGe, hba]
  | w :: ws, hw, k => by
    have hws : ∀ z ∈ ws, z ≤ a + b := fun z hz ↦ hw z (by simp [hz])
    have hw_le : w ≤ a + b := hw w (by simp)
    rcases le_or_gt w b with hwb | hbw
    · have heq : insertGe a (insertGe b (w :: ws)) = a :: b :: w :: ws := by
        simp [insertGe, hwb, hba]
      rw [heq]; cases k with
      | zero => simp
      | succ m =>
        have := take_sum_le_take_succ (w :: ws) m
        rw [List.take_succ_cons, List.sum_cons, List.take_succ_cons, List.sum_cons]; omega
    · rcases le_or_gt w a with hwa | haw
      · have heq : insertGe a (insertGe b (w :: ws)) = a :: w :: insertGe b ws := by
          simp [insertGe, Nat.not_le.mpr hbw, hwa]
        rw [heq]; cases k with
        | zero => simp
        | succ m =>
          have h1 := take_insertGe_le b ws m
          simp only [List.take_succ_cons, List.sum_cons]; omega
      · have heq : insertGe a (insertGe b (w :: ws)) = w :: insertGe a (insertGe b ws) := by
          simp [insertGe, Nat.not_le.mpr hbw, Nat.not_le.mpr haw]
        rw [heq]; cases k with
        | zero => simp [hw_le]
        | succ m =>
          have ih := take_insertGe_double_le hba hws m
          simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem insertGe_getElem_or_take (x : ℕ) :
    ∀ (l : List ℕ) (n : ℕ) (hn : n < l.length),
      (insertGe x l)[n]'(by rw [insertGe_length]; omega) = l[n]'hn ∨
      ((insertGe x l).take (n + 1)).sum = (l.take n).sum + x
  | [], _, hn => by simp at hn
  | y :: ys, n, hn => by
    simp only [insertGe]; split_ifs
    · right; simp [List.sum_cons]; omega
    · cases n with
      | zero => left; rfl
      | succ m =>
        rcases insertGe_getElem_or_take x ys m (Nat.lt_of_succ_lt_succ hn) with h | h
        · left; simpa using h
        · right; simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem insertGe_double_getElem_or_take {a b : ℕ} (hba : b ≤ a) :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → ∀ (n : ℕ) (hn : n < l.length),
      ((insertGe a (insertGe b l)).take (n + 2)).sum = (l.take n).sum + (a + b) ∨
      (insertGe a (insertGe b l))[n + 1]'(by
        rw [insertGe_length, insertGe_length]; omega) ≤ l[n]'hn
  | [], _, _, hn => by simp at hn
  | w :: ws, hl, n, hn => by
    have hws := List.pairwise_cons.mp hl
    rcases le_or_gt w b with hwb | hbw
    · left; have heq : insertGe a (insertGe b (w :: ws)) = a :: b :: w :: ws := by
        simp [insertGe, hwb, hba]
      rw [heq]; simp only [List.take_succ_cons, List.sum_cons]; omega
    · rcases le_or_gt w a with hwa | haw
      · have heq : insertGe a (insertGe b (w :: ws)) = a :: w :: insertGe b ws := by
          simp [insertGe, Nat.not_le.mpr hbw, hwa]
        cases n with
        | zero => right; simp [heq]
        | succ m =>
          rcases insertGe_getElem_or_take b ws m (Nat.lt_of_succ_lt_succ hn) with h | h
          · right; simp only [heq, List.getElem_cons_succ]; exact h.le
          · left; simp only [heq, List.take_succ_cons, List.sum_cons]; omega
      · have heq : insertGe a (insertGe b (w :: ws)) = w :: insertGe a (insertGe b ws) := by
          simp [insertGe, Nat.not_le.mpr hbw, Nat.not_le.mpr haw]
        cases n with
        | zero =>
          right; simp only [heq, List.getElem_cons_succ, List.getElem_cons_zero]
          have hmem : (insertGe a (insertGe b ws))[0]'(by
            rw [insertGe_length, insertGe_length]; omega) ∈
              insertGe a (insertGe b ws) := List.getElem_mem _
          rcases List.mem_cons.mp ((insertGe_perm a _).mem_iff.mp hmem) with ha | hmem'
          · rw [ha]; exact haw.le
          · rcases List.mem_cons.mp ((insertGe_perm b ws).mem_iff.mp hmem') with hb | hmem''
            · rw [hb]; exact hba.trans haw.le
            · exact hws.1 _ hmem''
        | succ m =>
          rcases insertGe_double_getElem_or_take hba hws.2 m (Nat.lt_of_succ_lt_succ hn) with h | h
          · left; simp only [heq, List.take_succ_cons, List.sum_cons]; omega
          · right; simpa [heq] using h

private theorem mergeTwoParts_take_bounds {a b : ℕ} (hba : b ≤ a) :
    ∀ {R : List ℕ}, R.Pairwise (· ≥ ·) → ∀ (k : ℕ),
      (((insertGe (a + b) R).take k).sum ≤ ((insertGe a (insertGe b R)).take (k + 1)).sum) ∧
      (((insertGe a (insertGe b R)).take k).sum ≤ ((insertGe (a + b) R).take k).sum) ∧
      (∀ (hk : k < (insertGe (a + b) R).length),
        ((insertGe (a + b) R).take k).sum < ((insertGe a (insertGe b R)).take (k + 1)).sum →
          (insertGe a (insertGe b R))[k]'(by
            simp only [insertGe_length] at hk ⊢; omega) ≤
            (insertGe (a + b) R)[k]'hk)
  | [], _, k => by
    refine ⟨?_, ?_, fun hk _ ↦ ?_⟩
    · rcases k with _ | _
      · simp
      · simp [insertGe, hba]
    · rcases k with _ | _ | _
      · simp
      · simp [insertGe, hba]
      · simp [insertGe, hba]
    · simp [insertGe] at hk; obtain rfl : k = 0 := by omega
      simp [insertGe, hba]
  | c :: Rs, hR, k => by
    have hRs := List.pairwise_cons.mp hR
    rcases lt_or_ge (a + b) c with hcab | hle
    · have h1 : insertGe (a + b) (c :: Rs) = c :: insertGe (a + b) Rs := by
        simp [insertGe, Nat.not_le.mpr hcab]
      have h2 : insertGe a (insertGe b (c :: Rs)) = c :: insertGe a (insertGe b Rs) := by
        simp [insertGe, show ¬ (c ≤ b) by omega, show ¬ (c ≤ a) by omega]
      cases k with
      | zero => simp [h1, h2]
      | succ m =>
        have ih := mergeTwoParts_take_bounds hba hRs.2 m
        simp only [h1, h2, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ,
          List.length_cons]
        exact ⟨by omega, by omega, fun hm hltm ↦ ih.2.2 (Nat.lt_of_succ_lt_succ hm) (by omega)⟩
    · have h1 : insertGe (a + b) (c :: Rs) = (a + b) :: c :: Rs := by simp [insertGe, hle]
      have h_all : ∀ z ∈ c :: Rs, z ≤ a + b := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hle
        · exact (hRs.1 z hzs).trans hle
      refine ⟨?_, ?_, fun hk hltm ↦ ?_⟩
      · cases k with
        | zero => simp [h1]
        | succ m =>
          simp only [h1, List.take_succ_cons, List.sum_cons]
          rcases le_or_gt c b with hcb | hbc
          · have h2 : insertGe a (insertGe b (c :: Rs)) = a :: b :: c :: Rs := by
              simp [insertGe, hcb, hba]
            simp only [h2, List.take_succ_cons, List.sum_cons]; omega
          · rcases le_or_gt c a with hca | hac
            · have h2 : insertGe a (insertGe b (c :: Rs)) = a :: c :: insertGe b Rs := by
                simp [insertGe, Nat.not_le.mpr hbc, hca]
              simp only [h2, List.take_succ_cons, List.sum_cons]
              cases m with
              | zero => simp; omega
              | succ n =>
                have hadd := add_take_sum_le_insertGe b Rs n
                simp only [List.take_succ_cons, List.sum_cons]; omega
            · have h2 : insertGe a (insertGe b (c :: Rs)) = c :: insertGe a (insertGe b Rs) := by
                simp [insertGe, Nat.not_le.mpr hbc, Nat.not_le.mpr hac]
              simp only [h2, List.take_succ_cons, List.sum_cons]
              cases m with
              | zero =>
                have hadd := add_take_sum_le_insertGe a (insertGe b Rs) 0
                simp only [List.take_zero, List.sum_nil, Nat.add_zero] at hadd ⊢; omega
              | succ n =>
                have hadd := add_take_sum_le_insertGe (a + b) Rs n
                have ih := (mergeTwoParts_take_bounds hba hRs.2 (n + 1)).1
                simp only [List.take_succ_cons, List.sum_cons]; omega
      · cases k with
        | zero => simp
        | succ m =>
          have hdb := take_insertGe_double_le hba h_all m
          simp only [h1, List.take_succ_cons, List.sum_cons]; omega
      · cases k with
        | zero =>
          simp only [h1, List.getElem_cons_zero]
          have hmem : (insertGe a (insertGe b (c :: Rs)))[0]'(by
            rw [insertGe_length, insertGe_length]; omega) ∈
              insertGe a (insertGe b (c :: Rs)) := List.getElem_mem _
          rcases List.mem_cons.mp ((insertGe_perm a _).mem_iff.mp hmem) with ha | hmem'
          · rw [ha]; omega
          · rcases List.mem_cons.mp ((insertGe_perm b _).mem_iff.mp hmem') with hb | hmem''
            · rw [hb]; omega
            · exact h_all _ hmem''
        | succ m =>
          simp only [h1, List.length_cons] at hk hltm ⊢
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hltm ⊢
          rw [show m + 1 + 1 = m + 2 by omega] at hltm
          rcases insertGe_double_getElem_or_take hba hR m (Nat.lt_of_succ_lt_succ hk) with h | h
          · omega
          · exact h

private theorem maxFinalType_le_drop_add {g : ℕ} (δ : g.Partition) {k : ℕ}
    (hk : k < (sortedParts δ).length) (i : ℕ) :
    maxFinalType δ i ≤ ((sortedParts δ).drop (k + 1)).sum + (i - ((sortedParts δ).drop k).sum) := by
  set T := ((sortedParts δ).drop k).sum
  rcases le_or_gt i T with hi | hi
  · rw [Nat.sub_eq_zero_of_le hi, Nat.add_zero]
    exact ((maxFinalType δ).mono hi).trans_eq (maxFinalType_drop_sum δ hk)
  · have hadd := (maxFinalType δ).apply_add_le T (i - T)
    rw [Nat.add_sub_of_le hi.le, maxFinalType_drop_sum δ hk] at hadd; exact hadd

/-- Grouping two parts of `δ` decreases `δ` in `FinalTypeLe`. -/
theorem finalTypeLe_of_mergeTwoParts {g : ℕ} {δ δ' : g.Partition}
    {r : Multiset ℕ} {a b : ℕ} (hδ : δ.parts = a ::ₘ b ::ₘ r)
    (hδ' : δ'.parts = (a + b) ::ₘ r) : FinalTypeLe δ' δ := by
  wlog hba : b ≤ a generalizing a b
  · exact this (by rw [Multiset.cons_swap]; exact hδ) (by rw [Nat.add_comm]; exact hδ')
      (Nat.le_of_not_ge hba)
  rw [finalTypeLe_iff_maxFinalType_le, le_maxFinalType_iff]
  set R := r.sort (· ≥ ·); have hR : R.Pairwise (· ≥ ·) := Multiset.pairwise_sort r (· ≥ ·)
  have hL : sortedParts δ = insertGe a (insertGe b R) := by
    rw [sortedParts_def, hδ, ← Multiset.sort_eq r (· ≥ ·)]
    have hp : insertGe a (insertGe b R) ~ a :: b :: R :=
      (insertGe_perm a _).trans (.cons a (insertGe_perm b R))
    change ((a :: b :: R : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [← Multiset.coe_eq_coe.mpr hp, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (insertGe_pairwise a (insertGe_pairwise b hR))
  have hL' : sortedParts δ' = insertGe (a + b) R := by
    rw [sortedParts_def, hδ', ← Multiset.sort_eq r (· ≥ ·)]
    change (((a + b) :: R : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [← Multiset.coe_eq_coe.mpr (insertGe_perm (a + b) R), Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (insertGe_pairwise (a + b) hR)
  have hlen_eq : (sortedParts δ).length = (sortedParts δ').length + 1 := by
    rw [hL, hL', insertGe_length, insertGe_length, insertGe_length]
  intro ⟨j, hj⟩; dsimp only
  have hdrop_take : ∀ (ξ : g.Partition) m,
      ((sortedParts ξ).drop m).sum = g - ((sortedParts ξ).take m).sum :=
    fun ξ m ↦ drop_sum_eq_sub_take_sum ξ m
  have htake_le : ∀ (ξ : g.Partition) m, ((sortedParts ξ).take m).sum ≤ g := fun ξ m ↦ by
    simpa [sortedParts_sum ξ] using
      (List.take_sublist m (sortedParts ξ)).sum_le_sum (fun _ _ ↦ Nat.zero_le _)
  have hstep : ∀ (ξ : g.Partition) m (hm : m < (sortedParts ξ).length),
      ((sortedParts ξ).drop m).sum = (sortedParts ξ)[m]'hm + ((sortedParts ξ).drop (m + 1)).sum :=
    fun ξ m hm ↦ by rw [List.drop_eq_getElem_cons hm, List.sum_cons]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have h0 : 0 < (sortedParts δ').length := by rw [hL', insertGe_length]; omega
    have hbd := (mergeTwoParts_take_bounds hba hR 0).2.2 (by rw [← hL']; exact h0)
    have hne_lt :
        ((insertGe (a + b) R).take 0).sum < ((insertGe a (insertGe b R)).take 1).sum := by
      simp only [List.take_zero, List.sum_nil]
      have hpos0 : 0 < (sortedParts δ)[0]'hj := sortedParts_pos δ (List.getElem_mem hj)
      rcases hcons : insertGe a (insertGe b R) with _ | ⟨x, xs⟩
      · rw [hL, hcons] at hj; simp at hj
      · have hs : sortedParts δ = x :: xs := hL.trans hcons
        simp only [hs, List.getElem_cons_zero] at hpos0; simpa using hpos0
    have hget := hbd hne_lt; simp only [← hL, ← hL'] at hget
    have hd0 := maxFinalType_drop_sum δ' h0
    rw [List.drop_zero, sortedParts_sum δ'] at hd0
    rw [List.drop_zero, sortedParts_sum δ]
    have h0L := hstep δ 0 hj; have h0L' := hstep δ' 0 h0
    simp only [Nat.zero_add, List.drop_zero, sortedParts_sum] at h0L h0L'
    calc maxFinalType δ' g = ((sortedParts δ').drop 1).sum := hd0
      _ ≤ ((sortedParts δ).drop 1).sum := by omega
  · have hprev : j - 1 < (sortedParts δ').length := by omega
    have hb_prev := mergeTwoParts_take_bounds hba hR (j - 1)
    have hA : ((sortedParts δ).drop j).sum ≤ ((sortedParts δ').drop (j - 1)).sum := by
      rw [hdrop_take δ j, hdrop_take δ' (j - 1)]
      have h1 := hb_prev.1; rw [← hL, ← hL', Nat.sub_add_cancel hjpos] at h1
      have := htake_le δ j; have := htake_le δ' (j - 1); omega
    by_cases hlt_succ : ((sortedParts δ').drop j).sum ≤ ((sortedParts δ).drop (j + 1)).sum
    · calc maxFinalType δ' ((sortedParts δ).drop j).sum
          ≤ maxFinalType δ' ((sortedParts δ').drop (j - 1)).sum := (maxFinalType δ').mono hA
        _ = ((sortedParts δ').drop j).sum := by
            simpa [Nat.sub_add_cancel hjpos] using maxFinalType_drop_sum δ' hprev
        _ ≤ ((sortedParts δ).drop (j + 1)).sum := hlt_succ
    · have hj_lt' : j < (sortedParts δ').length := by
        by_contra hge
        have h0 : ((sortedParts δ').drop j).sum = 0 := by
          rw [List.drop_of_length_le (Nat.le_of_not_lt hge), List.sum_nil]
        omega
      have hb_cur := mergeTwoParts_take_bounds hba hR j
      have hB : ((sortedParts δ').drop j).sum ≤ ((sortedParts δ).drop j).sum := by
        rw [hdrop_take δ j, hdrop_take δ' j]
        have h2 := hb_cur.2.1; rw [← hL, ← hL'] at h2
        have := htake_le δ j; have := htake_le δ' j; omega
      have hlt_take :
          ((insertGe (a + b) R).take j).sum < ((insertGe a (insertGe b R)).take (j + 1)).sum := by
        rw [← hL, ← hL']
        have h1 := htake_le δ (j + 1); have h2 := htake_le δ' j
        rw [hdrop_take δ' j, hdrop_take δ (j + 1)] at hlt_succ; omega
      have hget := hb_cur.2.2 (by rw [← hL']; exact hj_lt') hlt_take
      simp only [← hL, ← hL'] at hget
      have hle := maxFinalType_le_drop_add δ' hj_lt' ((sortedParts δ).drop j).sum
      have hsL := hstep δ j hj; have hsL' := hstep δ' j hj_lt'
      rw [hsL, hsL'] at hB hle; rw [hsL]
      omega

/-- Grouping parts preserves `FinalTypeLe`: `δ ≤_{pp} δ' → δ ≤_{ft} δ'`. -/
theorem finalTypeLe_of_partialPartitionLe {g : ℕ} {δ δ' : g.Partition}
    (h : PartialPartitionLe δ δ') : FinalTypeLe δ δ' := by
  rw [partialPartitionLe_def] at h
  rcases h with ⟨G, hpos, hj, hs⟩
  suffices key : ∀ n (δ' : g.Partition) (G : Multiset (Multiset ℕ)),
      δ'.parts.card = n → (∀ m ∈ G, m ≠ 0) → G.join = δ'.parts → G.map Multiset.sum = δ.parts →
      FinalTypeLe δ δ' from key δ'.parts.card δ' G rfl hpos hj hs
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro δ' G _ hGpos hGjoin hGsum
    by_cases hsing : ∀ m ∈ G, m.card ≤ 1
    · have hjoin_eq : G.join = G.map Multiset.sum := by
        clear hGjoin hGsum; induction G using Multiset.induction with
        | empty => simp
        | cons m G ihG =>
          obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp
            (le_antisymm (hsing m (by simp)) (Multiset.card_pos.mpr (hGpos m (by simp))))
          simp [ihG (fun x hx ↦ hGpos x (by simp [hx])) (fun x hx ↦ hsing x (by simp [hx]))]
      have heq : δ = δ' := Nat.Partition.ext (hGsum.symm.trans (hjoin_eq.symm.trans hGjoin))
      subst heq; exact finalTypeLe_refl _
    · push Not at hsing; rcases hsing with ⟨m, hmG, hmcard⟩
      obtain ⟨G₀, hG₀⟩ : ∃ G₀, G = m ::ₘ G₀ := ⟨G.erase m, (Multiset.cons_erase hmG).symm⟩
      obtain ⟨a, ha⟩ :=
        Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < m.card))
      obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = a ::ₘ m₁ := ⟨m.erase a, (Multiset.cons_erase ha).symm⟩
      have hm₁_pos : 0 < m₁.card := by have := congrArg Multiset.card hm₁; simp at this; omega
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hm₁_pos)
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₁ = b ::ₘ m₀ := ⟨m₁.erase b, (Multiset.cons_erase hb).symm⟩
      have hm_eq : m = a ::ₘ b ::ₘ m₀ := by rw [hm₁, hm₀]
      let r := m₀ + G₀.join
      have hδ'_eq : δ'.parts = a ::ₘ b ::ₘ r := by
        rw [← hGjoin, hG₀, Multiset.join_cons, hm_eq]; simp [r, Multiset.cons_add]
      let δ'' : g.Partition :=
        { parts := (a + b) ::ₘ r
          parts_pos hx := by
            rcases Multiset.mem_cons.mp hx with rfl | hx
            · have ha_pos := δ'.parts_pos (hδ'_eq ▸ Multiset.mem_cons_self _ _)
              have hb_pos := δ'.parts_pos
                (hδ'_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              omega
            · exact δ'.parts_pos (hδ'_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
          parts_sum := by have := δ'.parts_sum; rw [hδ'_eq] at this; simp at this ⊢; omega }
      have hcard_lt : δ''.parts.card < n := by
        have h1 : δ'.parts.card = r.card + 2 := by rw [hδ'_eq]; simp
        have h2 : δ''.parts.card = r.card + 1 := by simp [δ'']
        omega
      let G' := ((a + b) ::ₘ m₀) ::ₘ G₀
      have hG'pos : ∀ x ∈ G', x ≠ 0 := fun x hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact Multiset.cons_ne_zero
        · exact hGpos x (hG₀ ▸ Multiset.mem_cons_of_mem hx)
      exact finalTypeLe_trans
        (ih δ''.parts.card hcard_lt δ'' G' rfl hG'pos (by simp [G', δ'', r, Multiset.cons_add])
          (by rw [← hGsum, hG₀]; simp [G', hm_eq, add_assoc]))
        (finalTypeLe_of_mergeTwoParts hδ'_eq rfl)

end GroupingImpliesFinalType

/-! ### Incomparability, dominance implications, and adjacent-length criteria -/

section ObstructionsAndCriteria

/-- Distinct partitions of `g` with the same number of parts are incomparable under
`FinalTypeLe`. -/
theorem not_finalTypeLe_of_card_parts_eq {g : ℕ} {δ δ' : g.Partition}
    (hne : δ ≠ δ') (hcard : δ.parts.card = δ'.parts.card) :
    ¬ FinalTypeLe δ δ' ∧ ¬ FinalTypeLe δ' δ := by
  have hlen : (sortedParts δ).length = (sortedParts δ').length := by
    rw [sortedParts_length, sortedParts_length, hcard]
  suffices key : ∀ {a b : g.Partition}, a ≠ b → (sortedParts a).length = (sortedParts b).length →
      ¬ FinalTypeLe a b from ⟨key hne hlen, key hne.symm hlen.symm⟩
  intro a b hab hlenab hft
  rw [finalTypeLe_iff_maxFinalType_le] at hft
  have hneL : sortedParts a ≠ sortedParts b := fun h ↦
    hab (Nat.Partition.sort_parts_injective (by simpa [sortedParts_def] using h))
  have hex : ∃ i : Fin (sortedParts a).length,
      (sortedParts a)[i.val] ≠ (sortedParts b)[i.val]'(hlenab ▸ i.isLt) := by
    by_contra hall; push Not at hall
    exact hneL (List.ext_getElem hlenab fun i hi _ ↦ hall ⟨i, hi⟩)
  let Sdiff := Finset.univ.filter fun i : Fin (sortedParts a).length ↦
    (sortedParts a)[i.val] ≠ (sortedParts b)[i.val]'(hlenab ▸ i.isLt)
  have hSdiff : Sdiff.Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := Sdiff.min' hSdiff
  have hk_ne : (sortedParts a)[k.val] ≠ (sortedParts b)[k.val]'(hlenab ▸ k.isLt) :=
    (Finset.mem_filter.mp (Finset.min'_mem Sdiff hSdiff)).2
  have hk_min : ∀ i < k.val, ∀ (hi : i < (sortedParts a).length),
      (sortedParts a)[i] = (sortedParts b)[i]'(hlenab ▸ hi) := by
    intro i hik hi; by_contra hne_i
    have hmem : (⟨i, hi⟩ : Fin (sortedParts a).length) ∈ Sdiff :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
    have := Sdiff.min'_le ⟨i, hi⟩ hmem; exact Nat.not_le_of_lt hik this
  have htake_eq : (sortedParts a).take k.val = (sortedParts b).take k.val :=
    List.ext_getElem
      (by rw [List.length_take, List.length_take]; exact congrArg (min k.val) hlenab)
      fun i hi1 hi2 ↦ by
        simp only [List.length_take, Nat.lt_min] at hi1
        simp only [List.getElem_take]
        exact hk_min i hi1.1 (hi1.1.trans k.isLt)
  have hdrop_eq : ((sortedParts a).drop k.val).sum = ((sortedParts b).drop k.val).sum := by
    rw [drop_sum_eq_sub_take_sum a, drop_sum_eq_sub_take_sum b, htake_eq]
  have hstep_a : ((sortedParts a).drop k.val).sum =
      (sortedParts a)[k.val] + ((sortedParts a).drop (k.val + 1)).sum := by
    rw [List.drop_eq_getElem_cons k.isLt, List.sum_cons]
  have hstep_b : ((sortedParts b).drop k.val).sum =
      (sortedParts b)[k.val]'(hlenab ▸ k.isLt) + ((sortedParts b).drop (k.val + 1)).sum := by
    rw [List.drop_eq_getElem_cons (hlenab ▸ k.isLt), List.sum_cons]
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have h1 : maxFinalType a ((sortedParts a).drop k.val).sum ≤
        maxFinalType b ((sortedParts a).drop k.val).sum := hft _
    rw [maxFinalType_drop_sum a k.isLt, hdrop_eq, maxFinalType_drop_sum b (hlenab ▸ k.isLt)] at h1
    omega
  · have hlt_succ : ((sortedParts a).drop (k.val + 1)).sum <
        ((sortedParts b).drop (k.val + 1)).sum := by omega
    have hk1 : k.val + 1 < (sortedParts a).length := by
      by_contra hge
      have ha0 : ((sortedParts a).drop (k.val + 1)).sum = 0 := by
        rw [List.drop_of_length_le (Nat.le_of_not_lt hge), List.sum_nil]
      have hb0 : ((sortedParts b).drop (k.val + 1)).sum = 0 := by
        rw [List.drop_of_length_le (by omega), List.sum_nil]
      omega
    let Sdrop := Finset.univ.filter fun j : Fin (sortedParts a).length ↦
      ((sortedParts a).drop j.val).sum < ((sortedParts b).drop j.val).sum
    have hSdrop : Sdrop.Nonempty := ⟨⟨k.val + 1, hk1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt_succ⟩⟩
    let j₀ := Sdrop.max' hSdrop
    have hj₀_len : j₀.val < (sortedParts a).length := j₀.isLt
    have hj₀_lt : ((sortedParts a).drop j₀.val).sum < ((sortedParts b).drop j₀.val).sum :=
      (Finset.mem_filter.mp (Finset.max'_mem Sdrop hSdrop)).2
    have hj₀_ge : k.val + 1 ≤ j₀.val := Sdrop.le_max' ⟨k.val + 1, hk1⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt_succ⟩)
    have hj₀_succ : ((sortedParts b).drop (j₀.val + 1)).sum ≤
        ((sortedParts a).drop (j₀.val + 1)).sum := by
      by_cases hj1 : j₀.val + 1 < (sortedParts a).length
      · by_contra hgt1; push Not at hgt1
        have hmem : (⟨j₀.val + 1, hj1⟩ : Fin (sortedParts a).length) ∈ Sdrop :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt1⟩
        have := Sdrop.le_max' ⟨j₀.val + 1, hj1⟩ hmem; change j₀.val + 1 ≤ j₀.val at this; omega
      · rw [List.drop_of_length_le (Nat.le_of_not_lt hj1),
          List.drop_of_length_le (by omega : (sortedParts b).length ≤ j₀.val + 1), List.sum_nil]
    have hpos_prev : 1 ≤ (sortedParts a)[j₀.val - 1]'(by omega) :=
      sortedParts_pos a (List.getElem_mem (by omega))
    have hpos_cur : 1 ≤ (sortedParts a)[j₀.val] := sortedParts_pos a (List.getElem_mem j₀.isLt)
    have hstep1 := maxFinalType_drop_sum_add a (j := j₀.val) (t := 1) (by omega) j₀.isLt hpos_prev
    rw [Nat.min_eq_left hpos_cur] at hstep1
    have hle1 : ((sortedParts a).drop (j₀.val + 1)).sum + 1 ≤
        maxFinalType b (((sortedParts a).drop j₀.val).sum + 1) := by
      rw [← hstep1]; exact hft _
    have h2 : maxFinalType b (((sortedParts a).drop j₀.val).sum + 1) ≤
        ((sortedParts b).drop (j₀.val + 1)).sum := by
      calc maxFinalType b (((sortedParts a).drop j₀.val).sum + 1)
          ≤ maxFinalType b ((sortedParts b).drop j₀.val).sum := (maxFinalType b).mono hj₀_lt
        _ = ((sortedParts b).drop (j₀.val + 1)).sum :=
            maxFinalType_drop_sum b (hlenab ▸ j₀.isLt)
    omega

/-- `FinalTypeLe` implies length inequality and `RightDominanceLe`: if `δ ≤_{ft} δ'`, then
`δ.parts.card ≤ δ'.parts.card` and `δ ≤_{do} δ'`. -/
theorem card_parts_le_and_rightDominanceLe_of_finalTypeLe {g : ℕ} {δ δ' : g.Partition}
    (h : FinalTypeLe δ δ') : δ.parts.card ≤ δ'.parts.card ∧ RightDominanceLe δ δ' := by
  rw [finalTypeLe_iff_maxFinalType_le] at h
  set n := (sortedParts δ).length; set m := (sortedParts δ').length
  have hclaim : ∀ s ≤ min n m,
      ((sortedParts δ').drop (m - s)).sum ≤ ((sortedParts δ).drop (n - s)).sum := by
    intro s; induction s with
    | zero => intro _; simp only [n, m, Nat.sub_zero, List.drop_length, List.sum_nil, le_rfl]
    | succ s ih =>
      intro hs
      have ih' := ih (Nat.le_of_succ_le hs)
      rcases eq_or_lt_of_le (hs.trans (Nat.min_le_left n m)) with hsn | hsn
      · rw [hsn, Nat.sub_self, List.drop_zero, sortedParts_sum δ]
        have hle := sortedParts_drop_sum_antitone δ' (Nat.zero_le (m - n))
        dsimp only at hle; rw [List.drop_zero, sortedParts_sum δ'] at hle; exact hle
      · by_contra hlt; push Not at hlt
        have hpos_prev : 1 ≤ (sortedParts δ)[n - (s + 1) - 1]'(by omega) :=
          sortedParts_pos δ (List.getElem_mem (by omega))
        have hpos_cur : 1 ≤ (sortedParts δ)[n - (s + 1)]'(by omega) :=
          sortedParts_pos δ (List.getElem_mem (by omega))
        have hstep := maxFinalType_drop_sum_add δ (j := n - (s + 1)) (t := 1)
          (by omega) (by omega) hpos_prev
        rw [Nat.min_eq_left hpos_cur, show n - (s + 1) + 1 = n - s by omega] at hstep
        have h1 : ((sortedParts δ).drop (n - s)).sum + 1 ≤
            maxFinalType δ' (((sortedParts δ).drop (n - (s + 1))).sum + 1) := by
          rw [← hstep]; exact h _
        have h2 : maxFinalType δ' (((sortedParts δ).drop (n - (s + 1))).sum + 1) ≤
            ((sortedParts δ').drop (m - s)).sum := by
          calc maxFinalType δ' (((sortedParts δ).drop (n - (s + 1))).sum + 1)
              ≤ maxFinalType δ' ((sortedParts δ').drop (m - (s + 1))).sum :=
                (maxFinalType δ').mono hlt
            _ = ((sortedParts δ').drop (m - s)).sum := by
                have hd := maxFinalType_drop_sum δ' (j := m - (s + 1)) (by omega)
                rwa [show m - (s + 1) + 1 = m - s by omega] at hd
        omega
  have hnm : n ≤ m := by
    by_contra hgt; push Not at hgt
    have hm_le := hclaim m (by omega)
    rw [Nat.sub_self, List.drop_zero, sortedParts_sum δ'] at hm_le
    have hg1 : 1 ≤ g := by
      have hcard := δ.card_parts_le
      rw [← sortedParts_length δ] at hcard
      exact (by omega : 1 ≤ n).trans hcard
    have hlt_g : ((sortedParts δ).drop (n - m)).sum < g :=
      sortedParts_drop_sum_lt hg1 δ (by omega)
    omega
  refine ⟨by rw [← sortedParts_length δ, ← sortedParts_length δ']; exact hnm, ?_⟩
  rw [rightDominanceLe_def]; intro s
  rcases le_or_gt s n with hsn | hns
  · exact hclaim s (by omega)
  · rw [show (sortedParts δ).length - s = 0 by omega, List.drop_zero, sortedParts_sum δ]
    have hle := sortedParts_drop_sum_antitone δ' (Nat.zero_le ((sortedParts δ').length - s))
    dsimp only at hle; rw [List.drop_zero, sortedParts_sum δ'] at hle; exact hle

/-- Comparison when `δ'` has one more part than `δ` (`m = n + 1`) and distinct largest parts
(`δ₁ ≠ δ'₁`): `δ' ≰_{ft} δ`, while `δ ≤_{ft} δ'` implies `δ'₁ < δ₁` and the interleaved suffix
bounds (holding without requiring distinct smallest parts). -/
theorem not_finalTypeLe_succ_and_bounds_of_finalTypeLe {g : ℕ} (hg : 1 ≤ g)
    {δ δ' : g.Partition} (hlen : (sortedParts δ').length = (sortedParts δ).length + 1)
    (hhead : (sortedParts δ)[0]'(sortedParts_length_pos hg δ) ≠
      (sortedParts δ')[0]'(sortedParts_length_pos hg δ')) :
    ¬ FinalTypeLe δ' δ ∧
      (FinalTypeLe δ δ' →
        (sortedParts δ')[0]'(sortedParts_length_pos hg δ') <
          (sortedParts δ)[0]'(sortedParts_length_pos hg δ) ∧
        ∀ j < (sortedParts δ).length,
          ((sortedParts δ').drop (j + 1)).sum ≤ ((sortedParts δ).drop j).sum ∧
          ((sortedParts δ).drop j).sum ≤ ((sortedParts δ').drop j).sum) := by
  refine ⟨fun hrev ↦ ?_, fun hft ↦ ?_⟩
  · have hcard := (card_parts_le_and_rightDominanceLe_of_finalTypeLe hrev).1
    rw [← sortedParts_length δ, ← sortedParts_length δ'] at hcard; omega
  · have hdom := (card_parts_le_and_rightDominanceLe_of_finalTypeLe hft).2
    rw [rightDominanceLe_def] at hdom
    rw [finalTypeLe_iff_maxFinalType_le] at hft
    have hhd : (sortedParts δ')[0]'(sortedParts_length_pos hg δ') <
        (sortedParts δ)[0]'(sortedParts_length_pos hg δ) := by
      have hg_le : maxFinalType δ g ≤ maxFinalType δ' g := hft g
      rw [maxFinalType_at_g hg δ, maxFinalType_at_g hg δ'] at hg_le
      have h1 : (sortedParts δ)[0]'(sortedParts_length_pos hg δ) ≤ g :=
        (List.le_sum_of_mem (List.getElem_mem _)).trans (sortedParts_sum δ).le
      have h2 : (sortedParts δ')[0]'(sortedParts_length_pos hg δ') ≤ g :=
        (List.le_sum_of_mem (List.getElem_mem _)).trans (sortedParts_sum δ').le
      omega
    have hright : ∀ j < (sortedParts δ).length,
        ((sortedParts δ).drop j).sum ≤ ((sortedParts δ').drop j).sum := by
      intro j hj; induction j with
      | zero => simp [sortedParts_sum]
      | succ j ih =>
        have hstep1 : maxFinalType δ ((sortedParts δ).drop j).sum ≤
            maxFinalType δ' ((sortedParts δ).drop j).sum := hft _
        rw [maxFinalType_drop_sum δ (by omega)] at hstep1
        have hstep2 : maxFinalType δ' ((sortedParts δ).drop j).sum ≤
            ((sortedParts δ').drop (j + 1)).sum := by
          calc maxFinalType δ' ((sortedParts δ).drop j).sum
              ≤ maxFinalType δ' ((sortedParts δ').drop j).sum :=
                (maxFinalType δ').mono (ih (Nat.lt_of_succ_lt hj))
            _ = ((sortedParts δ').drop (j + 1)).sum := maxFinalType_drop_sum δ' (by omega)
        exact hstep1.trans hstep2
    refine ⟨hhd, fun j hj ↦ ⟨?_, hright j hj⟩⟩
    have hds := hdom ((sortedParts δ).length - j)
    rw [show (sortedParts δ').length - ((sortedParts δ).length - j) = j + 1 by omega,
      show (sortedParts δ).length - ((sortedParts δ).length - j) = j by omega] at hds
    exact hds

/-- When `δ'` has one more part than `δ` (`m = n + 1`), `δ₁ ≠ δ'₁`, and `δ_n ≠ δ'_{n+1} = 1`,
the final-type order and partial-partition order coincide: `δ ≤_{ft} δ' ↔ δ ≤_{pp} δ'`. -/
theorem finalTypeLe_iff_partialPartitionLe_of_last_eq_one {g : ℕ} (hg : 1 ≤ g)
    {δ δ' : g.Partition} (hlen : (sortedParts δ').length = (sortedParts δ).length + 1)
    (hhead : (sortedParts δ)[0]'(sortedParts_length_pos hg δ) ≠
      (sortedParts δ')[0]'(sortedParts_length_pos hg δ'))
    (hlast : (sortedParts δ).getLast (sortedParts_ne_nil hg δ) ≠
      (sortedParts δ').getLast (sortedParts_ne_nil hg δ'))
    (hone : (sortedParts δ').getLast (sortedParts_ne_nil hg δ') = 1) :
    FinalTypeLe δ δ' ↔ PartialPartitionLe δ δ' := by
  refine ⟨fun hft ↦ ?_, finalTypeLe_of_partialPartitionLe⟩
  have hbd := (not_finalTypeLe_succ_and_bounds_of_finalTypeLe hg hlen hhead).2 hft
  rw [finalTypeLe_iff_maxFinalType_le] at hft
  set n := (sortedParts δ).length
  have hn_pos : 0 < n := sortedParts_length_pos hg δ
  have hL'_n : (sortedParts δ')[n]'(by omega) = 1 := by
    have := hone; rw [List.getLast_eq_getElem] at this
    simpa [n, hlen] using this
  have hL_last : 2 ≤ (sortedParts δ)[n - 1]'(by omega) := by
    have h1 := sortedParts_pos δ (List.getLast_mem (sortedParts_ne_nil hg δ))
    rw [List.getLast_eq_getElem] at hlast h1
    change 0 < (sortedParts δ)[n - 1]'(by omega) at h1
    rw [hone] at hlast; change (sortedParts δ)[n - 1]'(by omega) ≠ 1 at hlast; omega
  let T : ℕ → ℕ := fun k ↦ ((sortedParts δ).drop k).sum
  let T' : ℕ → ℕ := fun k ↦ ((sortedParts δ').drop k).sum
  have hT_le : ∀ k ≤ n, T k ≤ T' k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hkn
    · simp only [T, n, List.drop_length, List.sum_nil, Nat.zero_le]
    · exact (hbd.2 k hkn).2
  have hTn : T n = 0 ∧ T' n = 1 := by
    refine ⟨by simp only [T, n, List.drop_length, List.sum_nil], ?_⟩
    simp only [T']
    rw [List.drop_eq_getElem_cons (by omega : n < (sortedParts δ').length), List.sum_cons,
      List.drop_of_length_le (by omega), List.sum_nil, hL'_n, add_zero]
  have hT0 : T 0 = T' 0 := by simp [T, T', sortedParts_sum]
  have hstep_eq : ∀ k, 1 ≤ k → k ≤ n → T k = T' k → T (k - 1) = T' (k - 1) := by
    intro k hk1 hkn heq
    rcases eq_or_lt_of_le hk1 with h1 | hk2
    · subst h1; simpa using hT0
    · have hle := hT_le (k - 1) (by omega)
      by_contra hne
      have hlt : T (k - 1) + 1 ≤ T' (k - 1) := by omega
      have hpos_p : 1 ≤ (sortedParts δ)[k - 1 - 1]'(by omega) :=
        sortedParts_pos δ (List.getElem_mem (by omega))
      have hpos_c : 1 ≤ (sortedParts δ)[k - 1]'(by omega) :=
        sortedParts_pos δ (List.getElem_mem (by omega))
      have hstep := maxFinalType_drop_sum_add δ (j := k - 1) (t := 1)
        (by omega) (by omega) hpos_p
      rw [Nat.min_eq_left hpos_c, show k - 1 + 1 = k by omega] at hstep
      have h1 : T k + 1 ≤ maxFinalType δ' (T (k - 1) + 1) := by
        change ((sortedParts δ).drop k).sum + 1 ≤ _
        rw [← hstep]; exact hft _
      have h2 : maxFinalType δ' (T (k - 1) + 1) ≤ T' k := by
        calc maxFinalType δ' (T (k - 1) + 1)
            ≤ maxFinalType δ' (T' (k - 1)) := (maxFinalType δ').mono hlt
          _ = T' k := by
              have hd := maxFinalType_drop_sum δ' (j := k - 1) (by omega)
              rwa [show k - 1 + 1 = k by omega] at hd
      omega
  have key : ∀ r ≤ n,
      (T (n - r) = T' (n - r) ∨ T (n - r) + 1 = T' (n - r)) ∧
      (T (n - r) = T' (n - r) → ∀ j ≤ n - r, T j = T' j) := by
    intro r; induction r with
    | zero => intro _; simp only [Nat.sub_zero]; exact ⟨Or.inr (by omega), fun h _ _ ↦ by omega⟩
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      set k := n - r; set k' := n - (r + 1)
      have hk_eq : k' + 1 = k := by omega
      have hsub : T k' = T' k' → ∀ j ≤ k', T j = T' j := fun h j hj ↦ by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
        clear hj
        induction d generalizing j with
        | zero =>
          obtain rfl : j = k' := by omega
          exact h
        | succ d ihd =>
          have h1 : T (j + 1) = T' (j + 1) := ihd (j + 1) (by omega)
          exact hstep_eq (j + 1) (by omega) (by omega) h1
      refine ⟨?_, hsub⟩
      rcases ih'.1 with heq | heq1
      · left; rw [← hk_eq] at heq; exact hstep_eq (k' + 1) (by omega) (by omega) heq
      · rcases Nat.eq_zero_or_pos k' with hk0 | hkpos
        · left; simpa [hk0] using hT0
        · have hle := hT_le k' (by omega)
          by_contra hnot
          have hlt2 : T k' + 2 ≤ T' k' := by omega
          have h2p : 2 ≤ (sortedParts δ)[k' - 1]'(by omega) := by
            have hpw := List.pairwise_iff_getElem.mp (sortedParts_pairwise δ)
            exact hL_last.trans (hpw (k' - 1) (n - 1) (by omega) (by omega) (by omega))
          have h2c : 2 ≤ (sortedParts δ)[k']'(by omega) := by
            rcases eq_or_lt_of_le (by omega : k' ≤ n - 1) with hkeq | hklt
            · simp only [hkeq]; exact hL_last
            · have hpw := List.pairwise_iff_getElem.mp (sortedParts_pairwise δ)
              exact hL_last.trans (hpw k' (n - 1) (by omega) (by omega) hklt)
          have hstep := maxFinalType_drop_sum_add δ (j := k') (t := 2) hkpos (by omega) h2p
          rw [Nat.min_eq_left h2c, hk_eq] at hstep
          have h1 : T k + 2 ≤ maxFinalType δ' (T k' + 2) := by
            change ((sortedParts δ).drop k).sum + 2 ≤ _
            rw [← hstep]; exact hft _
          have h2 : maxFinalType δ' (T k' + 2) ≤ T' k := by
            calc maxFinalType δ' (T k' + 2)
                ≤ maxFinalType δ' (T' k') := (maxFinalType δ').mono hlt2
              _ = T' k := by
                  have hd := maxFinalType_drop_sum δ' (j := k') (by omega)
                  rwa [hk_eq] at hd
          omega
  have h_dich : ∀ k ≤ n, (T k = T' k ∨ T k + 1 = T' k) ∧ (T k = T' k → ∀ j ≤ k, T j = T' j) :=
    fun k hk ↦ by simpa [show n - (n - k) = k by omega] using key (n - k) (Nat.sub_le n k)
  let Seq := Finset.univ.filter fun j : Fin n ↦ T j.val = T' j.val
  have hSeq_ne : Seq.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩
  let j₀ := Seq.max' hSeq_ne
  have hj₀_eq : T j₀.val = T' j₀.val := (Finset.mem_filter.mp (Finset.max'_mem Seq hSeq_ne)).2
  have hbelow : ∀ i ≤ j₀.val, T i = T' i := (h_dich j₀.val j₀.isLt.le).2 hj₀_eq
  have habove : ∀ i, j₀.val < i → i ≤ n → T i + 1 = T' i := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi2 with rfl | hin
    · omega
    · rcases (h_dich i hi2).1 with heq | heq1
      · have hle := Seq.le_max' ⟨i, hin⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        change i ≤ j₀.val at hle; omega
      · exact heq1
  rw [partialPartitionLe_iff_exists_fiber]
  let f : Fin (sortedParts δ').length → Fin n :=
    fun k ↦ if hk : k.val < n then ⟨k.val, hk⟩ else j₀
  refine ⟨f, fun i ↦ ?_⟩
  have hstepL : ∀ m (hm : m < n), (sortedParts δ)[m]'hm = T m - T (m + 1) := fun m hm ↦ by
    have hs : T m = (sortedParts δ)[m]'hm + T (m + 1) := by
      simp only [T]; rw [List.drop_eq_getElem_cons hm, List.sum_cons]
    omega
  have hstepL' : ∀ m (hm : m < (sortedParts δ').length),
      (sortedParts δ')[m]'hm = T' m - T' (m + 1) := fun m hm ↦ by
    have hs : T' m = (sortedParts δ')[m]'hm + T' (m + 1) := by
      simp only [T']; rw [List.drop_eq_getElem_cons hm, List.sum_cons]
    omega
  change (sortedParts δ)[i.val] =
    ∑ k ∈ Finset.univ.filter (f · = i), (sortedParts δ')[k.val]
  by_cases hij : i = j₀
  · subst hij
    have hfilt : Finset.univ.filter (f · = j₀) =
        ({⟨j₀.val, by omega⟩, ⟨n, by omega⟩} : Finset (Fin (sortedParts δ').length)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, f]
      split_ifs with hkn
      · exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun h ↦ by omega)⟩
      · have hkn_eq : k.val = n := by omega
        exact ⟨fun _ ↦ Or.inr hkn_eq, fun _ ↦ rfl⟩
    have hne_pair : (⟨j₀.val, by omega⟩ : Fin (sortedParts δ').length) ≠ ⟨n, by omega⟩ := by
      simp [Fin.ext_iff, j₀.isLt.ne]
    rw [hfilt, Finset.sum_pair hne_pair, hL'_n, hstepL j₀.val j₀.isLt,
      hstepL' j₀.val (by omega)]
    have h1 := hbelow j₀.val le_rfl
    have h2 := habove (j₀.val + 1) (Nat.lt_succ_self _) j₀.isLt
    have hT_dom : T' (j₀.val + 1) ≤ T j₀.val := (hbd.2 j₀.val j₀.isLt).1
    omega
  · have hfilt : Finset.univ.filter (f · = i) =
        ({⟨i.val, by omega⟩} : Finset (Fin (sortedParts δ').length)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, f]
      split_ifs with hkn
      · exact ⟨fun h ↦ h, fun h ↦ h⟩
      · exact ⟨fun h ↦ absurd (Fin.ext h.symm) hij, fun h ↦ by omega⟩
    rw [hfilt, Finset.sum_singleton, hstepL i.val i.isLt, hstepL' i.val (by omega)]
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · rw [hbelow i.val hlt.le, hbelow (i.val + 1) hlt]
    · have h1 := habove i.val hgt i.isLt.le
      have h2 := habove (i.val + 1) (by omega) i.isLt
      have hge1 : T (i.val + 1) ≤ T i.val := sortedParts_drop_sum_antitone δ (Nat.le_succ _)
      omega

end ObstructionsAndCriteria

end Papers.arxiv_2601_17401
