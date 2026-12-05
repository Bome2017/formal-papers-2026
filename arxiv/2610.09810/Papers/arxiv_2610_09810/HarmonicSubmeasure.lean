module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Papers.arxiv_2610_09810.Submeasure

import Mathlib.Analysis.PSeries

/-!
# Counterexamples to Submeasure Realizability of Combinatorial Spaces

This module formalizes Counterexamples 5a and 5b to Theorem 5 (`th:cominatorial:submeasure`) of
Jacek Gulgowski and Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*
(`arXiv:2610.09810v1`, `combinatorial_paper.tex`, Section 2.4).

## Main declarations

* **Counterexample 5a**: `exists_coveringFamily_submeasureExtNorm_gt_combExtNorm`,
  witnessing a hereditary compact covering family `ℱ` and sequence `x` with `combExtNorm ℱ x = 3`
  and `(7 : ℝ≥0∞) / 2 ≤ submeasureExtNorm (combSubmeasure ℱ) x`.
* **Counterexample 5b**: `harmonicCover`,
  `half_count_mem_dominatedMeasures_harmonicCover`,
  `harmonicCounterSeq`, `memCombExh_harmonicCounterSeq`,
  `not_summable_harmonicCounterSeq`,
  `not_memSubmeasureFin_combSubmeasure_harmonicCover`, and
  `exists_not_iff_memCombExh_memSubmeasureExh_of_isNonPathological`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 2.4
  (lines 270–281, Theorem 5).

## Formalization Notes

* Theorem 5 (`th:cominatorial:submeasure`) claims `EXH(ℱ) = EXH(ϕ)` for `ϕ = combSubmeasure ℱ`;
  in fact `submeasureExtNorm (combSubmeasure ℱ)` can strictly exceed `combExtNorm ℱ` on positive
  vectors (`exists_coveringFamily_submeasureExtNorm_gt_combExtNorm`), and for `harmonicCover` no
  non-pathological l.s.c. submeasure `ϕ` satisfies `EXH(harmonicCover) = EXH(ϕ)`
  (`exists_not_iff_memCombExh_memSubmeasureExh_of_isNonPathological`).
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_09810

section Counterexamples

private theorem closure_charSeq_subset_zeroOnePi_aux (S : Set (Set ℕ)) :
    closure (charSeq '' S) ⊆ Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ) :=
  (isClosed_set_pi fun _ _ ↦ (Set.finite_singleton (1 : ℝ) |>.insert 0).isClosed)
    |>.closure_subset_iff.2 (Set.image_subset_iff.2 fun F _ n _ ↦ by
      by_cases hn : n ∈ F <;> simp [hn])

private theorem exists_mem_pair_of_mem_closure_charSeq_aux {S : Set (Set ℕ)} {f : ℕ → ℝ}
    (hf : f ∈ closure (charSeq '' S)) {a b : ℕ} (ha : (1 : ℝ) / 2 < f a)
    (hb : (1 : ℝ) / 2 < f b) : ∃ G ∈ S, a ∈ G ∧ b ∈ G := by
  have hU : IsOpen ({g : ℕ → ℝ | (1 : ℝ) / 2 < g a} ∩ {g : ℕ → ℝ | (1 : ℝ) / 2 < g b}) :=
    (isOpen_Ioi.preimage (continuous_apply a)).inter (isOpen_Ioi.preimage (continuous_apply b))
  obtain ⟨_, hgU, G, hG, rfl⟩ := mem_closure_iff.1 hf _ hU ⟨ha, hb⟩
  have hmem {k : ℕ} (hk : (1 : ℝ) / 2 < charSeq G k) : k ∈ G := by
    by_contra hnk; rw [charSeq_apply_notMem hnk] at hk; norm_num at hk
  exact ⟨G, hG, hmem hgU.1, hmem hgU.2⟩

private theorem coe_nnnorm_finset_sum_aux {x : ℕ → ℝ} (F : Finset ℕ) :
    (↑(∑ k ∈ F, ‖x k‖₊) : ℝ≥0∞) = ∑ k ∈ F, ‖x k‖ₑ := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih,
      show (↑‖x a‖₊ : ℝ≥0∞) = ‖x a‖ₑ from rfl]

/-! #### Counterexample 5a: `submeasureExtNorm (combSubmeasure ℱ)` can exceed `combExtNorm ℱ` -/

private def counter5aCover : CoveringFamily where
  carrier := {F : Set ℕ | F ⊆ ({0, 1} : Set ℕ) ∨ F ⊆ ({0, 2} : Set ℕ) ∨
    F ⊆ ({0, 3} : Set ℕ) ∨ F ⊆ ({1, 2, 3} : Set ℕ) ∨ ∃ k ≥ 4, F = ({k} : Set ℕ)}
  finite_mem' := by
    rintro F (h | h | h | h | ⟨k, _, rfl⟩)
    · exact ((Set.finite_singleton 1).insert 0).subset h
    · exact ((Set.finite_singleton 2).insert 0).subset h
    · exact ((Set.finite_singleton 3).insert 0).subset h
    · exact (((Set.finite_singleton 3).insert 2).insert 1).subset h
    · exact Set.finite_singleton k
  sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ by
    rcases k with _ | _ | _ | _ | k
    · exact ⟨{0, 1}, Or.inl Set.Subset.rfl, Set.mem_insert 0 _⟩
    · exact ⟨{0, 1}, Or.inl Set.Subset.rfl, Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩
    · exact ⟨{0, 2}, Or.inr (Or.inl Set.Subset.rfl), Set.mem_insert_of_mem 0 (Set.mem_singleton 2)⟩
    · exact ⟨{0, 3}, Or.inr (Or.inr (Or.inl Set.Subset.rfl)),
        Set.mem_insert_of_mem 0 (Set.mem_singleton 3)⟩
    · exact ⟨{k + 4}, Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 4, by omega, rfl⟩))), Set.mem_singleton _⟩

@[simp]
private theorem mem_counter5aCover_iff {F : Set ℕ} :
    F ∈ counter5aCover ↔ F ⊆ ({0, 1} : Set ℕ) ∨ F ⊆ ({0, 2} : Set ℕ) ∨
      F ⊆ ({0, 3} : Set ℕ) ∨ F ⊆ ({1, 2, 3} : Set ℕ) ∨ ∃ k ≥ 4, F = ({k} : Set ℕ) := Iff.rfl

private theorem isHereditary_counter5aCover : IsHereditary counter5aCover := by
  rw [isHereditary_def]
  intro F hF G hGF
  rcases mem_counter5aCover_iff.1 hF with h | h | h | h | ⟨k, hk, rfl⟩
  · exact mem_counter5aCover_iff.2 (Or.inl (hGF.trans h))
  · exact mem_counter5aCover_iff.2 (Or.inr (Or.inl (hGF.trans h)))
  · exact mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inl (hGF.trans h))))
  · exact mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl (hGF.trans h)))))
  · rcases Set.subset_singleton_iff_eq.1 hGF with rfl | rfl
    · exact mem_counter5aCover_iff.2 (Or.inl (Set.empty_subset _))
    · exact mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))))

private theorem isCompactFamily_counter5aCover : IsCompactFamily counter5aCover := by
  rw [isCompactFamily_iff_closure_charSeq_finite_of_isHereditary isHereditary_counter5aCover]
  intro f hf
  have hf01 := closure_charSeq_subset_zeroOnePi_aux (counter5aCover : Set (Set ℕ)) hf
  let F : Set ℕ := {n | f n = 1}
  have hFeq : f = charSeq F := by
    ext n; rcases hf01 n trivial with h0 | h1
    · rw [h0, charSeq_apply_notMem (by simp [F, h0])]
    · simp only [Set.mem_singleton_iff] at h1; rw [h1, charSeq_apply_mem (by simp [F, h1])]
  have hsubF : F ⊆ {0, 1, 2, 3} ∨ ∃ k ≥ 4, F ⊆ {k} := by
    by_cases hex : ∃ k ≥ 4, k ∈ F
    · obtain ⟨k, hk4, hkF⟩ := hex
      refine Or.inr ⟨k, hk4, fun j hjF ↦ Set.mem_singleton_iff.2 ?_⟩
      by_contra hjk
      have hfk1 : f k = 1 := hkF
      have hfj1 : f j = 1 := hjF
      obtain ⟨G, hG, hkG, hjG⟩ := exists_mem_pair_of_mem_closure_charSeq_aux hf
        (by rw [hfk1]; norm_num) (by rw [hfj1]; norm_num)
      rcases mem_counter5aCover_iff.1 hG with h | h | h | h | ⟨m, _, rfl⟩
      · have := h hkG; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
      · have := h hkG; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
      · have := h hkG; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
      · have := h hkG; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
      · simp only [Set.mem_singleton_iff] at hkG hjG; exact hjk (hjG.trans hkG.symm)
    · push Not at hex
      refine Or.inl fun j hjF ↦ ?_
      have hjlt : j < 4 := by by_contra hge; exact hex j (not_lt.1 hge) hjF
      rcases j with _ | _ | _ | _ | j
      · simp
      · simp
      · simp
      · simp
      · omega
  refine ⟨F, ?_, hFeq⟩
  rcases hsubF with h | ⟨k, _, h⟩
  · exact ((((Set.finite_singleton 3).insert 2).insert 1).insert 0).subset h
  · exact (Set.finite_singleton k).subset h

/-- **Counterexample 5a**: There exists a hereditary compact covering family `ℱ` and a sequence `x`
with `combExtNorm ℱ x = 3` and `(7 : ℝ≥0∞) / 2 ≤ submeasureExtNorm (combSubmeasure ℱ) x`,
showing `submeasureExtNorm (combSubmeasure ℱ) x ≠ combExtNorm ℱ x`. -/
theorem exists_coveringFamily_submeasureExtNorm_gt_combExtNorm :
    ∃ (ℱ : CoveringFamily) (x : ℕ → ℝ),
      IsHereditary ℱ ∧ IsCompactFamily ℱ ∧ combExtNorm ℱ x = 3 ∧
      (7 : ℝ≥0∞) / 2 ≤ submeasureExtNorm (combSubmeasure ℱ) x ∧
      submeasureExtNorm (combSubmeasure ℱ) x ≠ combExtNorm ℱ x := by
  let x : ℕ → ℝ := fun | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1 | _ + 4 => 0
  have hx0 : ‖x 0‖ₑ = 2 := by rw [Real.eNorm_eq_ofReal_abs]; norm_num [x]
  have hx1 : ‖x 1‖ₑ = 1 := by simp [x]
  have hx2 : ‖x 2‖ₑ = 1 := by simp [x]
  have hx3 : ‖x 3‖ₑ = 1 := by simp [x]
  have hcomb : combExtNorm counter5aCover x = 3 := by
    refine le_antisymm (combExtNorm_le_iff.2 fun F ↦ ?_) ?_
    · have hle_set {s : Finset ℕ} (hs : F.1 ⊆ (s : Set ℕ)) :
          ∑ k ∈ (counter5aCover.finite_of_mem F.2).toFinset, ‖x k‖ₑ ≤ ∑ k ∈ s, ‖x k‖ₑ :=
        Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_coe.1 <| hs <|
          (counter5aCover.finite_of_mem F.2).mem_toFinset.1 hk
      rcases mem_counter5aCover_iff.1 F.2 with h | h | h | h | ⟨k, hk, hFk⟩
      · exact (hle_set (s := {0, 1}) (by simpa using h)).trans (by
          rw [Finset.sum_pair (by decide), hx0, hx1]; norm_num)
      · exact (hle_set (s := {0, 2}) (by simpa using h)).trans (by
          rw [Finset.sum_pair (by decide), hx0, hx2]; norm_num)
      · exact (hle_set (s := {0, 3}) (by simpa using h)).trans (by
          rw [Finset.sum_pair (by decide), hx0, hx3]; norm_num)
      · exact (hle_set (s := {1, 2, 3}) (by simpa using h)).trans (by
          rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [hx1, hx2, hx3])
      · have hsub : (counter5aCover.finite_of_mem F.2).toFinset = {k} := by
          ext j; rw [Set.Finite.mem_toFinset, hFk]; simp
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [hsub, Finset.sum_singleton]; simp [x]
    · have h123 : (({1, 2, 3} : Finset ℕ) : Set ℕ) ∈ counter5aCover :=
        mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
      have heq : (3 : ℝ≥0∞) = ∑ k ∈ ({1, 2, 3} : Finset ℕ), ‖x k‖ₑ := by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [hx1, hx2, hx3]
      exact heq ▸ finset_sum_le_combExtNorm counter5aCover h123 x
  have hsubm : (7 : ℝ≥0∞) / 2 ≤ submeasureExtNorm (combSubmeasure counter5aCover) x := by
    let μ : MeasureTheory.Measure ℕ := MeasureTheory.Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • (MeasureTheory.Measure.dirac 1 + MeasureTheory.Measure.dirac 2 +
        MeasureTheory.Measure.dirac 3)
    have hmem_le {F : Set ℕ} (hF : F ∈ counter5aCover) (C : Set ℕ) :
        ((C ∩ F).encard : ℝ≥0∞) ≤ combSubmeasure counter5aCover C := by
      rw [combSubmeasure_def]
      exact le_iSup (fun G : counter5aCover ↦ ((C ∩ G.1).encard : ℝ≥0∞)) ⟨F, hF⟩
    have hμ_mem : μ ∈ dominatedMeasures (combSubmeasure counter5aCover) := by
      rw [mem_dominatedMeasures_iff]
      intro C
      classical
      have hd (k : ℕ) : MeasureTheory.Measure.dirac k C = if k ∈ C then 1 else 0 := by
        rw [MeasureTheory.Measure.dirac_apply' k .of_discrete]
        by_cases hk : k ∈ C <;> simp [hk]
      let S : Finset ℕ := ({1, 2, 3} : Finset ℕ).filter (· ∈ C)
      have hScard_le : S.card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by decide)
      have hμC : μ C = (if 0 ∈ C then (1 : ℝ≥0∞) else 0) + (1 / 2 : ℝ≥0∞) * (S.card : ℝ≥0∞) := by
        have hSsum : ((S.card : ℝ≥0∞)) =
            (if 1 ∈ C then 1 else 0) + (if 2 ∈ C then 1 else 0) + (if 3 ∈ C then 1 else 0) := by
          have : S.card = ∑ i ∈ ({1, 2, 3} : Finset ℕ), if i ∈ C then 1 else 0 := by simp [S]
          rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          push_cast; simp [add_assoc]
        simp only [μ, add_apply, smul_apply, smul_eq_mul, hd, hSsum, add_assoc]
      rw [hμC]
      have h0_mem (i : ℕ) (hi : i ∈ ({1, 2, 3} : Finset ℕ)) :
          ({0, i} : Set ℕ) ∈ counter5aCover := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact mem_counter5aCover_iff.2 (Or.inl Set.Subset.rfl)
        · exact mem_counter5aCover_iff.2 (Or.inr (Or.inl Set.Subset.rfl))
        · exact mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inl Set.Subset.rfl)))
      have h123 : ({1, 2, 3} : Set ℕ) ∈ counter5aCover :=
        mem_counter5aCover_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl Set.Subset.rfl))))
      have hS_in : (S : Set ℕ) ∈ counter5aCover :=
        (isHereditary_def _).1 isHereditary_counter5aCover h123 fun i hi ↦ by
          have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
          simpa using hi'
      have hS_sub : (S : Set ℕ) ⊆ C ∩ (S : Set ℕ) :=
        Set.subset_inter (fun i hi ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2) Set.Subset.rfl
      have hS_enc : (S.card : ℝ≥0∞) = ((S : Set ℕ).encard : ℝ≥0∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      have hS_le : (S.card : ℝ≥0∞) ≤ combSubmeasure counter5aCover C :=
        hS_enc.le.trans ((ENat.toENNReal_mono (Set.encard_le_encard hS_sub)).trans
          (hmem_le hS_in C))
      by_cases hc0 : 0 ∈ C
      · rw [ite_eq_left hc0]
        have hScases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
        rcases hScases with h0 | h1 | h2 | h3
        · rw [h0, Nat.cast_zero, mul_zero, add_zero]
          have hsub : ({0} : Set ℕ) ⊆ C ∩ {0, 1} :=
            Set.singleton_subset_iff.2 ⟨hc0, Set.mem_insert 0 _⟩
          exact (by simp : (1 : ℝ≥0∞) ≤ (({0} : Set ℕ).encard : ℝ≥0∞)).trans
            ((ENat.toENNReal_mono (Set.encard_le_encard hsub)).trans
              (hmem_le (h0_mem 1 (by decide)) C))
        · obtain ⟨i, hiS⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
          have hi123 := (Finset.mem_filter.1 hiS).1
          have hiC := (Finset.mem_filter.1 hiS).2
          have hi0 : 0 ≠ i := by intro h; subst h; simp at hi123
          have hpair : (2 : ℝ≥0∞) ≤ combSubmeasure counter5aCover C := by
            have hsub : ({0, i} : Set ℕ) ⊆ C ∩ {0, i} :=
              Set.subset_inter (Set.pair_subset hc0 hiC) Set.Subset.rfl
            calc (2 : ℝ≥0∞) = (({0, i} : Set ℕ).encard : ℝ≥0∞) := by
                  rw [Set.encard_pair hi0]; norm_num
              _ ≤ ((C ∩ {0, i}).encard : ℝ≥0∞) := ENat.toENNReal_mono (Set.encard_le_encard hsub)
              _ ≤ combSubmeasure counter5aCover C := hmem_le (h0_mem i hi123) C
          rw [h1, Nat.cast_one, mul_one]
          have hhalf1 : (1 / 2 : ℝ≥0∞) ≤ 1 := by
            rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
          have hle2 : (1 : ℝ≥0∞) + 1 / 2 ≤ 2 := by
            simpa [add_comm] using (add_le_add_right hhalf1 1).trans_eq (by norm_num)
          exact hle2.trans hpair
        · obtain ⟨i, hiS⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
          have hi123 := (Finset.mem_filter.1 hiS).1
          have hiC := (Finset.mem_filter.1 hiS).2
          have hi0 : 0 ≠ i := by intro h; subst h; simp at hi123
          have hpair : (2 : ℝ≥0∞) ≤ combSubmeasure counter5aCover C := by
            have hsub : ({0, i} : Set ℕ) ⊆ C ∩ {0, i} :=
              Set.subset_inter (Set.pair_subset hc0 hiC) Set.Subset.rfl
            calc (2 : ℝ≥0∞) = (({0, i} : Set ℕ).encard : ℝ≥0∞) := by
                  rw [Set.encard_pair hi0]; norm_num
              _ ≤ ((C ∩ {0, i}).encard : ℝ≥0∞) := ENat.toENNReal_mono (Set.encard_le_encard hsub)
              _ ≤ combSubmeasure counter5aCover C := hmem_le (h0_mem i hi123) C
          rw [h2, Nat.cast_ofNat, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          exact (by norm_num : (1 : ℝ≥0∞) + 1 ≤ 2).trans hpair
        · rw [h3] at hS_le ⊢
          have hle3 : (1 : ℝ≥0∞) + (1 / 2) * (3 : ℕ) ≤ (3 : ℕ) := by
            rw [Nat.cast_ofNat, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, mul_add, one_div,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, ← add_assoc]
            norm_num
            exact add_le_add_right (ENNReal.inv_le_one.2 (by norm_num)) 2 |>.trans (by norm_num)
          exact hle3.trans hS_le
      · rw [ite_eq_right hc0, zero_add]
        calc (1 / 2 : ℝ≥0∞) * (S.card : ℝ≥0∞) ≤ 1 * (S.card : ℝ≥0∞) :=
              mul_le_mul_left (by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)) _
          _ = (S.card : ℝ≥0∞) := one_mul _
          _ ≤ combSubmeasure counter5aCover C := hS_le
    have hsum : (7 : ℝ≥0∞) / 2 ≤ ∑' n : ℕ, μ {n} * ‖x n‖ₑ := by
      have hd_eq (a b : ℕ) : MeasureTheory.Measure.dirac a {b} = if a = b then 1 else 0 := by
        rw [MeasureTheory.Measure.dirac_apply' a .of_discrete]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
      have hμ0 : μ {0} = 1 := by simp [μ, hd_eq]
      have hμ1 : μ {1} = 1 / 2 := by simp [μ, hd_eq]
      have hμ2 : μ {2} = 1 / 2 := by simp [μ, hd_eq]
      have hμ3 : μ {3} = 1 / 2 := by simp [μ, hd_eq]
      have hle : ∑ n ∈ ({0, 1, 2, 3} : Finset ℕ), μ {n} * ‖x n‖ₑ ≤ ∑' n : ℕ, μ {n} * ‖x n‖ₑ :=
        sum_le_tsum _
      have hval : ∑ n ∈ ({0, 1, 2, 3} : Finset ℕ), μ {n} * ‖x n‖ₑ = (7 : ℝ≥0∞) / 2 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide), hμ0, hμ1, hμ2, hμ3]
        simp only [hx0, hx1, hx2, hx3, one_mul, mul_one]
        rw [show (7 : ℝ≥0∞) / 2 = 2 + (1 / 2 + 1 / 2) + 1 / 2 by
          have h2 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
          rw [h2]
          calc (7 : ℝ≥0∞) / 2 = (6 + 1) * (2 : ℝ≥0∞)⁻¹ := by norm_num [div_eq_mul_inv]
            _ = (3 * 2) * (2 : ℝ≥0∞)⁻¹ + 1 / 2 := by rw [add_mul, one_div]; norm_num
            _ = 3 * (2 * (2 : ℝ≥0∞)⁻¹) + 1 / 2 := by rw [mul_assoc]
            _ = 2 + 1 + 1 / 2 := by
                rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]; norm_num]
        ac_rfl
      exact hval ▸ hle
    exact hsum.trans (tsum_le_submeasureExtNorm hμ_mem x)
  refine ⟨counter5aCover, x, isHereditary_counter5aCover, isCompactFamily_counter5aCover,
    hcomb, hsubm, fun heq ↦ ?_⟩
  rw [heq, hcomb] at hsubm
  have hlt : (3 : ℝ≥0∞) < (7 : ℝ≥0∞) / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact hlt.not_ge hsubm

/-! #### Counterexample 5b: `harmonicCover` and failure of `EXH(ℱ) = EXH(ϕ)` for all `ϕ` -/

/-- The harmonic covering family `{F : Set ℕ | F.Finite ∧ ∑ k ∈ F, 1 / (k + 1) ≤ 1}`. -/
noncomputable def harmonicCover : CoveringFamily where
  carrier := {F : Set ℕ | ∃ S : Finset ℕ, F = (S : Set ℕ) ∧
    ∑ k ∈ S, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1}
  finite_mem' := by rintro _ ⟨S, rfl, _⟩; exact S.finite_toSet
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦
    ⟨({n} : Finset ℕ), ⟨{n}, rfl, by
      rw [Finset.sum_singleton]
      exact div_le_one_of_le₀ (by linarith) (by positivity)⟩, by simp⟩

@[simp]
theorem mem_harmonicCover_iff_finset {S : Finset ℕ} :
    (S : Set ℕ) ∈ harmonicCover ↔ ∑ k ∈ S, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
  change (∃ T : Finset ℕ, (S : Set ℕ) = (T : Set ℕ) ∧ _) ↔ _
  simp

theorem mem_harmonicCover_iff' {F : Set ℕ} :
    F ∈ harmonicCover ↔ ∃ hF : F.Finite, ∑ k ∈ hF.toFinset, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
  constructor
  · intro hF
    obtain ⟨S, rfl, hS⟩ := show ∃ S : Finset ℕ, F = S ∧ _ from hF
    exact ⟨S.finite_toSet, by simpa using hS⟩
  · rintro ⟨hF, hsum⟩
    exact ⟨hF.toFinset, hF.coe_toFinset.symm, hsum⟩

/-- `harmonicCover` is hereditary. -/
theorem isHereditary_harmonicCover : IsHereditary harmonicCover := by
  rw [isHereditary_def]
  intro F hF G hGF
  obtain ⟨hFfin, hFsum⟩ := mem_harmonicCover_iff'.1 hF
  have hGfin : G.Finite := hFfin.subset hGF
  refine mem_harmonicCover_iff'.2 ⟨hGfin, ?_⟩
  have hsub : hGfin.toFinset ⊆ hFfin.toFinset := fun k hk ↦
    hFfin.mem_toFinset.2 (hGF (hGfin.mem_toFinset.1 hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hFsum

private theorem odd_harmonic_window_le_five_sixths (q : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Icc (q + 1) (2 * q + 1), (1 : ℝ) / (j : ℝ) ≤ 5 / 6 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
    rw [hset, Finset.sum_pair (by decide)]
    norm_num
  | succ q hq ih =>
    have hsplit1 : Finset.Icc (q + 1) (2 * q + 1) =
        insert (q + 1) (Finset.Icc (q + 2) (2 * q + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : q + 1 ∉ Finset.Icc (q + 2) (2 * q + 1) := by simp
    have hsum1 := Finset.sum_insert hnot1 (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))
    rw [← hsplit1] at hsum1
    have hsplit2 : Finset.Icc (q + 2) (2 * (q + 1) + 1) =
        insert (2 * q + 2) (insert (2 * q + 3) (Finset.Icc (q + 2) (2 * q + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : 2 * q + 2 ∉ insert (2 * q + 3) (Finset.Icc (q + 2) (2 * q + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot3 : 2 * q + 3 ∉ Finset.Icc (q + 2) (2 * q + 1) := by simp
    have hdiff : (1 : ℝ) / ((2 * q + 2 : ℕ) : ℝ) + (1 : ℝ) / ((2 * q + 3 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      push_cast
      have hpos1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < 2 * (q : ℝ) + 2 := by positivity
      have hpos3 : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
      rw [div_add_div _ _ hpos2.ne' hpos3.ne', div_le_div_iff₀ (mul_pos hpos2 hpos3) hpos1]
      nlinarith
    rw [hsplit2, Finset.sum_insert hnot2, Finset.sum_insert hnot3]
    linarith

private theorem fin_orderEmb_ge_val {r : ℕ} (e : Fin r ↪o ℕ) (i : Fin r) : i.1 ≤ e i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin r) < ⟨k + 1, hk⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hk)).trans_lt (e.strictMono hlt))

private theorem half_card_le_combSubmeasure_harmonicCover (S : Finset ℕ) :
    (1 / 2 : ℝ≥0∞) * (S.card : ℝ≥0∞) ≤ combSubmeasure harmonicCover (S : Set ℕ) := by
  classical
  let r : ℕ := S.card
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [r] at hr0; simp [hr0]
  rcases eq_or_ne r 1 with hr1 | hr1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hr1
    have ha_mem : (({a} : Finset ℕ) : Set ℕ) ∈ harmonicCover := mem_harmonicCover_iff_finset.2 <| by
      rw [Finset.sum_singleton]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [combSubmeasure_def]
    have hle := le_iSup
      (fun F : harmonicCover ↦ (((({a} : Finset ℕ) : Set ℕ) ∩ F.1).encard : ℝ≥0∞))
      ⟨(({a} : Finset ℕ) : Set ℕ), ha_mem⟩
    simp only [Finset.coe_singleton, Set.inter_self, Set.encard_singleton, ENat.toENNReal_one,
      Finset.card_singleton, Nat.cast_one, mul_one] at hle ⊢
    exact (by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num) : (1 / 2 : ℝ≥0∞) ≤ 1).trans hle
  · let e : Fin r ↪o ℕ := S.orderEmbOfFin rfl
    have he_ge (i : Fin r) : i.1 ≤ e i := fin_orderEmb_ge_val e i
    rcases Nat.even_or_odd' r with ⟨q, hq_eq | hq_eq⟩
    · have hq1 : 1 ≤ q := by omega
      let T : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ q ≤ i.1
      let F : Finset ℕ := T.map e.toEmbedding
      have hT_card : T.card = q := by
        have hbij : T.card = (Finset.Ico q r).card :=
          Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hi).2, i.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.1 hk).2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ico.1 hk).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]; omega
      have hF_sub : F ⊆ S := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx; exact S.orderEmbOfFin_mem rfl i
      have hF_mem : (F : Set ℕ) ∈ harmonicCover := by
        rw [mem_harmonicCover_iff_finset, Finset.sum_map]
        calc ∑ i ∈ T, (1 : ℝ) / ((e i : ℝ) + 1)
            ≤ ∑ _i ∈ T, (1 : ℝ) / ((q : ℝ) + 1) := by
              refine Finset.sum_le_sum fun i hi ↦ one_div_le_one_div_of_le (by positivity) ?_
              have hqi : q ≤ e i := (Finset.mem_filter.1 hi).2.trans (he_ge i)
              exact_mod_cast Nat.add_le_add_right hqi 1
          _ = (q : ℝ) / ((q : ℝ) + 1) := by
              rw [Finset.sum_const, hT_card, nsmul_eq_mul, mul_one_div]
          _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hinter : (S : Set ℕ) ∩ (F : Set ℕ) = (F : Set ℕ) :=
        Set.inter_eq_right.2 (Finset.coe_subset.2 hF_sub)
      rw [combSubmeasure_def]
      have hle := le_iSup (fun G : harmonicCover ↦ (((S : Set ℕ) ∩ G.1).encard : ℝ≥0∞)) ⟨F, hF_mem⟩
      rw [hinter, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_map,
        hT_card] at hle
      have hval : (1 / 2 : ℝ≥0∞) * (S.card : ℝ≥0∞) = (q : ℝ≥0∞) := by
        change (1 / 2 : ℝ≥0∞) * (r : ℝ≥0∞) = (q : ℝ≥0∞)
        rw [hq_eq, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      exact hval.le.trans hle
    · have hq1 : 1 ≤ q := by omega
      let T : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ q ≤ i.1
      let F : Finset ℕ := T.map e.toEmbedding
      have hT_card : T.card = q + 1 := by
        have hbij : T.card = (Finset.Ico q r).card :=
          Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hi).2, i.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.1 hk).2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ico.1 hk).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]; omega
      have hF_sub : F ⊆ S := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx; exact S.orderEmbOfFin_mem rfl i
      have hF_mem : (F : Set ℕ) ∈ harmonicCover := by
        rw [mem_harmonicCover_iff_finset, Finset.sum_map]
        have hbij_sum : ∑ i ∈ T, (1 : ℝ) / ((i.1 : ℝ) + 1) =
            ∑ j ∈ Finset.Icc (q + 1) (2 * q + 1), (1 : ℝ) / (j : ℝ) := by
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i hi ↦ Finset.mem_Icc.2 ⟨Nat.add_le_add_right (Finset.mem_filter.1 hi).2 1,
              by have := i.2; omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Nat.succ_injective h))
            (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.1 hj; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                dsimp; have := Finset.mem_Icc.1 hj; omega⟩,
              by dsimp; have := Finset.mem_Icc.1 hj; omega⟩)
            fun i _ ↦ by push_cast; rfl
        calc ∑ i ∈ T, (1 : ℝ) / ((e i : ℝ) + 1)
            ≤ ∑ i ∈ T, (1 : ℝ) / ((i.1 : ℝ) + 1) :=
              Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right (he_ge i) 1)
          _ = ∑ j ∈ Finset.Icc (q + 1) (2 * q + 1), (1 : ℝ) / (j : ℝ) := hbij_sum
          _ ≤ 5 / 6 := odd_harmonic_window_le_five_sixths q hq1
          _ ≤ 1 := by norm_num
      have hinter : (S : Set ℕ) ∩ (F : Set ℕ) = (F : Set ℕ) :=
        Set.inter_eq_right.2 (Finset.coe_subset.2 hF_sub)
      rw [combSubmeasure_def]
      have hle := le_iSup (fun G : harmonicCover ↦ (((S : Set ℕ) ∩ G.1).encard : ℝ≥0∞)) ⟨F, hF_mem⟩
      rw [hinter, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_map,
        hT_card] at hle
      have hval : (1 / 2 : ℝ≥0∞) * (S.card : ℝ≥0∞) ≤ ((q + 1 : ℕ) : ℝ≥0∞) := by
        change (1 / 2 : ℝ≥0∞) * (r : ℝ≥0∞) ≤ ((q + 1 : ℕ) : ℝ≥0∞)
        have hr_le : (r : ℝ≥0∞) ≤ ((2 * (q + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
        calc (1 / 2 : ℝ≥0∞) * (r : ℝ≥0∞)
            ≤ (1 / 2 : ℝ≥0∞) * ((2 * (q + 1) : ℕ) : ℝ≥0∞) := mul_le_mul_right hr_le _
          _ = ((q + 1 : ℕ) : ℝ≥0∞) := by
              rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, one_div,
                ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      exact hval.trans hle

/-- Half the counting measure belongs to `dominatedMeasures (combSubmeasure harmonicCover)`. -/
theorem half_count_mem_dominatedMeasures_harmonicCover :
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.count ∈
      dominatedMeasures (combSubmeasure harmonicCover) := by
  rw [mem_dominatedMeasures_iff]
  intro C
  by_cases hC : C.Finite
  · rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_apply_finite C hC]
    simpa [Set.Finite.coe_toFinset] using half_card_le_combSubmeasure_harmonicCover hC.toFinset
  · change C.Infinite at hC
    have hcomb_mono :=
      ((isSubmeasure_def _).1
        ((isLSCSubmeasure_def _).1
          ((isNonPathological_def _).1 (isNonPathological_combSubmeasure harmonicCover)).1).1).2.2.1
    have htop : combSubmeasure harmonicCover C = ⊤ := by
      refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun m ↦ ?_)
      obtain ⟨S, hSC, hScard⟩ := hC.exists_subset_card_eq (2 * m)
      have h1 := half_card_le_combSubmeasure_harmonicCover S
      rw [hScard, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h1
      exact h1.trans (hcomb_mono hSC)
    rw [htop]; exact le_top

/-- The dyadic rational counterexample sequence `z n = 1 / (k * 2 ^ k)` for
`2 ^ k - 1 ≤ n ≤ 2 ^ (k + 1) - 2` (`k = Nat.log 2 (n + 1) ≥ 1`, `z 0 = 0`). -/
noncomputable def harmonicCounterSeq (n : ℕ) : ℝ :=
  let k := Nat.log 2 (n + 1)
  if k = 0 then 0 else 1 / ((k : ℝ) * (2 : ℝ) ^ k)

theorem harmonicCounterSeq_def (n : ℕ) :
    harmonicCounterSeq n =
      if Nat.log 2 (n + 1) = 0 then 0
      else 1 / ((Nat.log 2 (n + 1) : ℝ) * (2 : ℝ) ^ Nat.log 2 (n + 1)) := by
  rfl

private theorem harmonicCounterSeq_nonneg (n : ℕ) : 0 ≤ harmonicCounterSeq n := by
  rw [harmonicCounterSeq_def]
  split_ifs
  · exact le_rfl
  · positivity

private theorem harmonicCounterSeq_on_dyadic_block {k n : ℕ} (hk : 1 ≤ k)
    (hlo : 2 ^ k ≤ n + 1) (hhi : n + 1 < 2 ^ (k + 1)) :
    harmonicCounterSeq n = 1 / ((k : ℝ) * (2 : ℝ) ^ k) := by
  have hlog : Nat.log 2 (n + 1) = k :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).2 ⟨hlo, hhi⟩
  have hk0 : ¬ k = 0 := by omega
  rw [harmonicCounterSeq_def, hlog, ite_eq_right hk0]

private theorem harmonicCounterSeq_le_two_div_succ (n : ℕ) :
    harmonicCounterSeq n ≤ (2 / ((n : ℝ) + 1)) * (1 / ((Nat.log 2 (n + 1) : ℝ))) := by
  rcases eq_or_ne (Nat.log 2 (n + 1)) 0 with h0 | h0
  · rw [harmonicCounterSeq_def, ite_eq_left h0, h0]
    simp
  · set k := Nat.log 2 (n + 1) with hk_def
    have hhi : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have hhi_real : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhi.le
    rw [harmonicCounterSeq_def, ← hk_def, ite_eq_right h0]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_mul_div_comm, mul_one,
      div_le_div_iff₀ (mul_pos hk_pos hpow_pos) (mul_pos hn_pos hk_pos)]
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    nlinarith

/-- `harmonicCounterSeq` belongs to `EXH(harmonicCover)`. -/
theorem memCombExh_harmonicCounterSeq : MemCombExh harmonicCover harmonicCounterSeq := by
  have htail_bd (K n : ℕ) (hn : 2 ^ (K + 1) ≤ n) :
      combExtNorm harmonicCover ((Set.Ici (n + 1)).indicator harmonicCounterSeq) ≤
        ENNReal.ofReal (2 / ((K + 1 : ℕ) : ℝ)) := by
    refine combExtNorm_le_iff.2 fun F ↦ ?_
    obtain ⟨hFfin, hFsum⟩ := mem_harmonicCover_iff'.1 F.2
    have htoF : (harmonicCover.finite_of_mem F.2).toFinset = hFfin.toFinset := by ext j; simp
    rw [htoF]
    have hterm (m : ℕ) : ‖(Set.Ici (n + 1)).indicator harmonicCounterSeq m‖ₑ ≤
        ENNReal.ofReal ((2 / ((K + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) := by
      classical
      by_cases hm : n + 1 ≤ m
      · rw [Set.indicator_of_mem hm, Real.eNorm_eq_ofReal (harmonicCounterSeq_nonneg m)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_ge : K + 1 ≤ Nat.log 2 (m + 1) :=
          Nat.le_log_of_pow_le (by norm_num) (by omega)
        have h1 : 1 / ((Nat.log 2 (m + 1) : ℝ)) ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 hlog_ge)
        calc harmonicCounterSeq m
            ≤ (2 / ((m : ℝ) + 1)) * (1 / ((Nat.log 2 (m + 1) : ℝ))) :=
              harmonicCounterSeq_le_two_div_succ m
          _ ≤ (2 / ((m : ℝ) + 1)) * (1 / ((K + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 / ((K + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1)) := by ring
      · rw [Set.indicator_of_notMem hm, eNorm_zero]; exact zero_le
    calc ∑ m ∈ hFfin.toFinset, ‖(Set.Ici (n + 1)).indicator harmonicCounterSeq m‖ₑ
        ≤ ∑ m ∈ hFfin.toFinset,
            ENNReal.ofReal ((2 / ((K + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ENNReal.ofReal (∑ m ∈ hFfin.toFinset,
            (2 / ((K + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ = ENNReal.ofReal ((2 / ((K + 1 : ℕ) : ℝ)) *
            ∑ m ∈ hFfin.toFinset, (1 : ℝ) / ((m : ℝ) + 1)) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 / ((K + 1 : ℕ) : ℝ)) * 1) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hFsum (by positivity))
      _ = ENNReal.ofReal (2 / ((K + 1 : ℕ) : ℝ)) := by rw [mul_one]
  rw [memCombExh_def, ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨2, fun n hn ↦ (htail_bd 0 n (by simpa using hn)).trans le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε.toReal)
    refine ⟨2 ^ (K + 1), fun n hn ↦ (htail_bd K n hn).trans ?_⟩
    have hlt_eps : 2 / ((K + 1 : ℕ) : ℝ) ≤ ε.toReal := by
      have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hKpos]
      have hK' : 2 < (K : ℝ) * ε.toReal := (div_lt_iff₀ hε_pos).1 hK
      push_cast; nlinarith
    exact (ENNReal.ofReal_le_ofReal hlt_eps).trans_eq (ENNReal.ofReal_toReal hε_top)

/-- `harmonicCounterSeq` is not summable (`∑_n z_n = ∞`). -/
theorem not_summable_harmonicCounterSeq : ¬ Summable harmonicCounterSeq := by
  intro hsum
  have hblock (k : ℕ) (hk : 1 ≤ k) :
      (1 : ℝ) / (k : ℝ) =
        ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), harmonicCounterSeq n := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow' : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hconst : ∀ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        harmonicCounterSeq n = 1 / ((k : ℝ) * (2 : ℝ) ^ k) := fun n hn ↦ by
      have hn' := Finset.mem_Ico.1 hn
      exact harmonicCounterSeq_on_dyadic_block hk (by omega) (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    have h2ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    have hkne : (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity)
      (c := ∑' n, harmonicCounterSeq n) fun K ↦ ?_
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1)) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.disjoint_left.2 fun n hn1 hn2 ↦ ?_
        have h1 := (Finset.mem_Ico.1 hn1).2
        have h2 := (Finset.mem_Ico.1 hn2).1
        have hp : 2 ^ (i + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp1 : 1 ≤ 2 ^ (i + 2) := Nat.one_le_pow _ 2 (by decide)
        omega
      · refine Finset.disjoint_left.2 fun n hn1 hn2 ↦ ?_
        have h1 := (Finset.mem_Ico.1 hn1).1
        have h2 := (Finset.mem_Ico.1 hn2).2
        have hp : 2 ^ (j + 2) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp1 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ 2 (by decide)
        omega
    calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)
        = ∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1), harmonicCounterSeq n :=
          Finset.sum_congr rfl fun k _ ↦ by
            simpa [Nat.cast_add, Nat.cast_one] using hblock (k + 1) (by omega)
      _ = ∑ n ∈ (Finset.range K).biUnion (fun k ↦ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1)),
            harmonicCounterSeq n := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' n, harmonicCounterSeq n :=
          hsum.sum_le_tsum _ (fun n _ ↦ harmonicCounterSeq_nonneg n)
  have hharm' : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm
  exact Real.not_summable_one_div_natCast hharm'

private theorem tsum_enorm_harmonicCounterSeq_eq_top :
    (∑' n : ℕ, ‖harmonicCounterSeq n‖ₑ) = ⊤ := by
  by_contra hne
  have hnn : Summable (fun n : ℕ ↦ ‖harmonicCounterSeq n‖₊) := by
    refine NNReal.summable_of_sum_range_le (c := (∑' n : ℕ, ‖harmonicCounterSeq n‖ₑ).toNNReal)
      fun N ↦ ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne, coe_nnnorm_finset_sum_aux]
    exact sum_le_tsum (Finset.range N) (f := fun n : ℕ ↦ ‖harmonicCounterSeq n‖ₑ)
  have hreal : Summable harmonicCounterSeq :=
    (NNReal.summable_coe.2 hnn).congr fun n ↦ by
      rw [coe_nnNorm, Real.norm_of_nonneg (harmonicCounterSeq_nonneg n)]
  exact not_summable_harmonicCounterSeq hreal

/-- `harmonicCounterSeq` does not belong to `FIN(combSubmeasure harmonicCover)`. -/
theorem not_memSubmeasureFin_combSubmeasure_harmonicCover :
    ¬ MemSubmeasureFin (combSubmeasure harmonicCover) harmonicCounterSeq := by
  rw [memSubmeasureFin_def, not_lt, top_le_iff]
  have hle := tsum_le_submeasureExtNorm half_count_mem_dominatedMeasures_harmonicCover
    harmonicCounterSeq
  have htsum : (∑' n : ℕ,
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.count) {n} * ‖harmonicCounterSeq n‖ₑ) = ⊤ := by
    have hsing (n : ℕ) :
        ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.count) ({n} : Set ℕ) = 1 / 2 := by
      rw [smul_apply, MeasureTheory.Measure.count_singleton, smul_eq_mul, mul_one]
    simp_rw [hsing, ENNReal.tsum_mul_left, tsum_enorm_harmonicCounterSeq_eq_top]
    exact ENNReal.mul_top (by norm_num)
  exact top_unique (htsum ▸ hle)

private theorem ennreal_tsum_le_sum_range_add_tsum_add (f : ℕ → ℝ≥0∞) (N₀ : ℕ) :
    (∑' n : ℕ, f n) ≤ (∑ i ∈ Finset.range N₀, f i) + ∑' k : ℕ, f (k + N₀) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  calc ∑ n ∈ Finset.range M, f n
      ≤ ∑ n ∈ Finset.range (N₀ + M), f n :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left M N₀))
    _ = (∑ i ∈ Finset.range N₀, f i) + ∑ k ∈ Finset.range M, f (k + N₀) := by
        rw [Finset.sum_range_add]
        exact congrArg ((∑ i ∈ Finset.range N₀, f i) + ·)
          (Finset.sum_congr rfl fun k _ ↦ congrArg f (Nat.add_comm N₀ k))
    _ ≤ (∑ i ∈ Finset.range N₀, f i) + ∑' k : ℕ, f (k + N₀) :=
        add_le_add_right (sum_le_tsum (Finset.range M)) _

private theorem ennreal_tsum_add_le_tsum (f : ℕ → ℝ≥0∞) (N₀ : ℕ) :
    (∑' k : ℕ, f (k + N₀)) ≤ ∑' n : ℕ, f n := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ k + N₀, add_left_injective N₀⟩
  have heq : ∑ k ∈ Finset.range M, f (emb k) = ∑ n ∈ (Finset.range M).map emb, f n :=
    (Finset.sum_map (Finset.range M) emb f).symm
  exact heq ▸ sum_le_tsum _

/-- **Counterexample 5b (universal failure across all non-pathological l.s.c. submeasures)**:
for **every** non-pathological l.s.c. submeasure `ϕ` on `ℕ`, there exists a sequence `x : ℕ → ℝ`
such that `¬ (MemCombExh harmonicCover x ↔ MemSubmeasureExh ϕ x)`. -/
theorem exists_not_iff_memCombExh_memSubmeasureExh_of_isNonPathological
    {ϕ : Set ℕ → ℝ≥0∞} (hϕ : IsNonPathological ϕ) :
    ∃ x : ℕ → ℝ, ¬ (MemCombExh harmonicCover x ↔ MemSubmeasureExh ϕ x) := by
  have hϕ_lsc : IsLSCSubmeasure ϕ := ((isNonPathological_def ϕ).1 hϕ).1
  have hϕ_sub : IsSubmeasure ϕ := ((isLSCSubmeasure_def ϕ).1 hϕ_lsc).1
  have hϕ_tend : ∀ C : Set ℕ, Tendsto (fun n : ℕ ↦ ϕ (C ∩ Set.Iic n)) atTop (𝓝 (ϕ C)) :=
    ((isLSCSubmeasure_def ϕ).1 hϕ_lsc).2
  have hϕ_mono : ∀ ⦃C D : Set ℕ⦄, C ⊆ D → ϕ C ≤ ϕ D := ((isSubmeasure_def ϕ).1 hϕ_sub).2.2.1
  by_cases hdom : ∃ N₀ : ℕ, ∃ c : ℝ≥0∞, c ≠ 0 ∧
      ∀ F : Set ℕ, F ⊆ Set.Ici N₀ → F.Finite → c * (F.encard : ℝ≥0∞) ≤ ϕ F
  · obtain ⟨N₀, c, hc0, hcdom⟩ := hdom
    let c₀ : ℝ≥0∞ := min c 1
    have hc₀0 : c₀ ≠ 0 := by
      intro h0
      rcases min_eq_iff.1 h0 with ⟨rfl, _⟩ | ⟨h1, _⟩
      · exact hc0 rfl
      · exact one_ne_zero h1
    let μ₀ : MeasureTheory.Measure ℕ := c₀ • MeasureTheory.Measure.count.restrict (Set.Ici N₀)
    have hμ₀_dom : μ₀ ∈ dominatedMeasures ϕ := by
      rw [mem_dominatedMeasures_iff]
      intro C
      have hμ₀_apply : μ₀ C = c₀ * MeasureTheory.Measure.count (C ∩ Set.Ici N₀) := by
        rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.restrict_apply .of_discrete]
      rw [hμ₀_apply]
      by_cases hC : (C ∩ Set.Ici N₀).Finite
      · rw [MeasureTheory.Measure.count_apply .of_discrete]
        exact ((mul_le_mul_left (min_le_left c 1) _).trans
          (hcdom (C ∩ Set.Ici N₀) Set.inter_subset_right hC)).trans
          (hϕ_mono Set.inter_subset_left)
      · have hmono : Monotone (fun n : ℕ ↦ c₀ * (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞)) :=
          fun a b hab ↦ mul_le_mul_right
            (ENat.toENNReal_mono (Set.encard_le_encard
              (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 hab)))) _
        have hle_n (n : ℕ) :
            c₀ * (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞) ≤ ϕ (C ∩ Set.Iic n) :=
          ((mul_le_mul_left (min_le_left c 1) _).trans
            (hcdom _ (Set.inter_subset_left.trans Set.inter_subset_right)
              ((Set.finite_Iic n).subset Set.inter_subset_right))).trans
            (hϕ_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))
        have hsup_top : (⨆ n : ℕ, c₀ * (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞)) = ⊤ := by
          rw [← ENNReal.mul_iSup]
          have hiSup_C : (⨆ n : ℕ, (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞)) = ⊤ := by
            change (C ∩ Set.Ici N₀).Infinite at hC
            refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun m ↦ ?_)
            obtain ⟨S, hSC, hScard⟩ := hC.exists_subset_card_eq m
            let N : ℕ := S.sup id
            have hSsub : (S : Set ℕ) ⊆ (C ∩ Set.Ici N₀) ∩ Set.Iic N := fun k hk ↦
              ⟨hSC hk, Finset.le_sup (f := id) (Finset.mem_coe.1 hk)⟩
            calc (m : ℝ≥0∞) = ((S : Set ℕ).encard : ℝ≥0∞) := by simp [← hScard]
              _ ≤ (((C ∩ Set.Ici N₀) ∩ Set.Iic N).encard : ℝ≥0∞) :=
                  ENat.toENNReal_mono (Set.encard_le_encard hSsub)
              _ ≤ ⨆ n : ℕ, (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞) :=
                  le_iSup (fun n : ℕ ↦ (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞)) N
          rw [hiSup_C, ENNReal.mul_top hc₀0]
        have htL : Tendsto (fun n : ℕ ↦ c₀ * (((C ∩ Set.Ici N₀) ∩ Set.Iic n).encard : ℝ≥0∞))
            atTop (𝓝 ⊤) := hsup_top ▸ tendsto_atTop_iSup hmono
        have htop_le : (⊤ : ℝ≥0∞) ≤ ϕ C :=
          le_of_tendsto_of_tendsto htL (hϕ_tend C) (Eventually.of_forall hle_n)
        rw [top_unique htop_le]; exact le_top
    refine ⟨harmonicCounterSeq, fun hiff ↦ ?_⟩
    have hexh : MemSubmeasureExh ϕ harmonicCounterSeq := hiff.1 memCombExh_harmonicCounterSeq
    have hfin : submeasureExtNorm ϕ harmonicCounterSeq < ⊤ :=
      (memSubmeasureFin_def ϕ harmonicCounterSeq).1 (hexh.memSubmeasureFin hϕ_sub)
    have hle := tsum_le_submeasureExtNorm hμ₀_dom harmonicCounterSeq
    have htsum_tail : (∑' k : ℕ, ‖harmonicCounterSeq (k + N₀)‖ₑ) = ⊤ := by
      have hfull : (⊤ : ℝ≥0∞) ≤ (∑ i ∈ Finset.range N₀, ‖harmonicCounterSeq i‖ₑ) +
          ∑' k : ℕ, ‖harmonicCounterSeq (k + N₀)‖ₑ :=
        tsum_enorm_harmonicCounterSeq_eq_top ▸
          ennreal_tsum_le_sum_range_add_tsum_add (fun n ↦ ‖harmonicCounterSeq n‖ₑ) N₀
      have hpref_ne : (∑ i ∈ Finset.range N₀, ‖harmonicCounterSeq i‖ₑ) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top
      rcases ENNReal.add_eq_top.1 (top_unique hfull) with h1 | h2
      · exact (hpref_ne h1).elim
      · exact h2
    have htsum : (∑' n : ℕ, μ₀ {n} * ‖harmonicCounterSeq n‖ₑ) = ⊤ := by
      refine top_unique ?_
      have hsing (k : ℕ) : μ₀ {k + N₀} = c₀ := by
        rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.restrict_apply .of_discrete]
        have hmem : ({k + N₀} ∩ Set.Ici N₀ : Set ℕ) = {k + N₀} := by simp
        rw [hmem, MeasureTheory.Measure.count_singleton, mul_one]
      have htail : (∑' k : ℕ, μ₀ {k + N₀} * ‖harmonicCounterSeq (k + N₀)‖ₑ) = ⊤ := by
        simp_rw [hsing, ENNReal.tsum_mul_left, htsum_tail]
        exact ENNReal.mul_top hc₀0
      exact htail ▸ ennreal_tsum_add_le_tsum (fun n ↦ μ₀ {n} * ‖harmonicCounterSeq n‖ₑ) N₀
    exact (htsum ▸ hle).not_gt hfin
  · push Not at hdom
    have hex_step (M k : ℕ) :
        ∃ F : Finset ℕ, (∀ n ∈ F, M ≤ n) ∧ F.Nonempty ∧
          ϕ (F : Set ℕ) < (1 / (2 : ℝ≥0∞) ^ (k + 1)) * (F.card : ℝ≥0∞) := by
      have hc0 : (1 / (2 : ℝ≥0∞) ^ (k + 1)) ≠ 0 := by
        rw [one_div]; exact ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by norm_num))
      obtain ⟨A, hAM, hAfin, hAlt⟩ := hdom M (1 / (2 : ℝ≥0∞) ^ (k + 1)) hc0
      have hAne : A.Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, ((isSubmeasure_def ϕ).1 hϕ_sub).1] at hAlt
        simp at hAlt
      let S := hAfin.toFinset
      have hSA : (S : Set ℕ) = A := hAfin.coe_toFinset
      refine ⟨S, fun n hn ↦ hAM (hAfin.mem_toFinset.1 hn),
        hAfin.toFinset_nonempty.2 hAne, ?_⟩
      have henc : (A.encard : ℝ≥0∞) = (S.card : ℝ≥0∞) := by
        rw [← hSA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rwa [hSA, ← henc]
    choose fF hfF_ge hfF_ne hfF_lt using fun (p : ℕ × ℕ) ↦ hex_step p.1 p.2
    let stepBound : ℕ → ℕ → ℕ := fun k prev ↦
      max (prev + 1) ((fF (prev, k)).max' (hfF_ne (prev, k)) + 1)
    let Mseq : ℕ → ℕ := fun k ↦ Nat.recOn k (2 : ℕ) stepBound
    let Fseq : ℕ → Finset ℕ := fun k ↦ fF (Mseq k, k)
    have hF_bounds (k : ℕ) :
        (∀ n ∈ Fseq k, Mseq k ≤ n ∧ n < Mseq (k + 1)) := fun n hn ↦
      ⟨hfF_ge (Mseq k, k) n hn,
        lt_of_lt_of_le (Nat.lt_succ_of_le ((Fseq k).le_max' n hn)) (le_max_right _ _)⟩
    have hM_strict : StrictMono Mseq :=
      strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hF_disj {i j : ℕ} (hij : i ≠ j) : Disjoint (Fseq i) (Fseq j) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.disjoint_left.2 fun n hni hnj ↦ ?_
        have h1 := (hF_bounds i n hni).2
        have h2 := (hF_bounds j n hnj).1
        have h3 : Mseq (i + 1) ≤ Mseq j := hM_strict.monotone (Nat.succ_le_of_lt hlt)
        omega
      · refine Finset.disjoint_left.2 fun n hni hnj ↦ ?_
        have h1 := (hF_bounds i n hni).1
        have h2 := (hF_bounds j n hnj).2
        have h3 : Mseq (j + 1) ≤ Mseq i := hM_strict.monotone (Nat.succ_le_of_lt hgt)
        omega
    let x : ℕ → ℝ := fun n ↦
      ∑ k ∈ Finset.range (n + 1), if n ∈ Fseq k then 1 / ((Fseq k).card : ℝ) else 0
    have hx_eval {k n : ℕ} (hn : n ∈ Fseq k) : x n = 1 / ((Fseq k).card : ℝ) := by
      have hkn : k < n + 1 := by
        have h1 : k ≤ Mseq k := hM_strict.id_le k
        have h2 : Mseq k ≤ n := (hF_bounds k n hn).1
        omega
      dsimp [x]
      rw [Finset.sum_eq_single k]
      · simp [hn]
      · intro j _ hjk
        have hnot : n ∉ Fseq j := Finset.disjoint_left.1 (hF_disj hjk.symm) hn
        simp [hnot]
      · intro hkmem; exact (hkmem (Finset.mem_range.2 hkn)).elim
    have hx_zero {n : ℕ} (hn : ∀ k, n ∉ Fseq k) : x n = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hn k]
    refine ⟨x, fun hiff ↦ ?_⟩
    have hsubm_exh : MemSubmeasureExh ϕ x := by
      have htail_le (K n : ℕ) (hn : Mseq K ≤ n + 1) :
          submeasureExtNorm ϕ ((Set.Ici (n + 1)).indicator x) ≤
            ∑' j : ℕ, (1 / (2 : ℝ≥0∞)) ^ (j + K + 1) := by
        refine submeasureExtNorm_le_iff.2 fun μ hμ ↦ ?_
        have hpoint (m : ℕ) :
            μ {m} * ‖(Set.Ici (n + 1)).indicator x m‖ₑ ≤
              ∑' j : ℕ, if m ∈ Fseq (j + K) then
                μ {m} * ENNReal.ofReal (1 / ((Fseq (j + K)).card : ℝ)) else 0 := by
          classical
          by_cases hm : n + 1 ≤ m
          · rw [Set.indicator_of_mem hm]
            by_cases hexk : ∃ k, m ∈ Fseq k
            · obtain ⟨k, hmk⟩ := hexk
              have hkK : K ≤ k := by
                by_contra hlt
                have h1 : m < Mseq (k + 1) := (hF_bounds k m hmk).2
                have h2 : Mseq (k + 1) ≤ Mseq K :=
                  hM_strict.monotone (Nat.succ_le_of_lt (not_le.1 hlt))
                omega
              let j₀ : ℕ := k - K
              have hj₀ : j₀ + K = k := Nat.sub_add_cancel hkK
              rw [hx_eval hmk, Real.eNorm_eq_ofReal (by positivity)]
              let g : ℕ → ℝ≥0∞ := fun j ↦
                if m ∈ Fseq (j + K) then
                  μ {m} * ENNReal.ofReal (1 / ((Fseq (j + K)).card : ℝ)) else 0
              have hg0 : μ {m} * ENNReal.ofReal (1 / ((Fseq k).card : ℝ)) = g j₀ := by
                dsimp [g]; rw [hj₀, ite_eq_left hmk]
              exact hg0.le.trans (le_tsum g j₀)
            · push Not at hexk
              rw [hx_zero hexk, eNorm_zero, mul_zero]; exact zero_le
          · rw [Set.indicator_of_notMem hm, eNorm_zero, mul_zero]; exact zero_le
        calc ∑' m : ℕ, μ {m} * ‖(Set.Ici (n + 1)).indicator x m‖ₑ
            ≤ ∑' m : ℕ, ∑' j : ℕ, (if m ∈ Fseq (j + K) then
                μ {m} * ENNReal.ofReal (1 / ((Fseq (j + K)).card : ℝ)) else 0) :=
              tsum_le_tsum hpoint
          _ = ∑' j : ℕ, ∑' m : ℕ, (if m ∈ Fseq (j + K) then
                μ {m} * ENNReal.ofReal (1 / ((Fseq (j + K)).card : ℝ)) else 0) :=
              tsum_comm
          _ ≤ ∑' j : ℕ, (1 / (2 : ℝ≥0∞)) ^ (j + K + 1) := by
              refine tsum_le_tsum fun j ↦ ?_
              let F := Fseq (j + K)
              classical
              have htsum_F : (∑' m : ℕ, if m ∈ F then
                  μ {m} * ENNReal.ofReal (1 / (F.card : ℝ)) else 0) =
                  μ (F : Set ℕ) * ENNReal.ofReal (1 / (F.card : ℝ)) := by
                rw [tsum_eq_sum (s := F)]
                · calc ∑ m ∈ F, (if m ∈ F then μ {m} * ENNReal.ofReal (1 / (F.card : ℝ)) else 0)
                      = ∑ m ∈ F, μ {m} * ENNReal.ofReal (1 / (F.card : ℝ)) :=
                        Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm
                    _ = (∑ m ∈ F, μ {m}) * ENNReal.ofReal (1 / (F.card : ℝ)) :=
                        (Finset.sum_mul _ _ _).symm
                    _ = μ (F : Set ℕ) * ENNReal.ofReal (1 / (F.card : ℝ)) := by
                        rw [MeasureTheory.sum_measure_singleton]
                · intro m hm; exact ite_eq_right hm
              have hcard_pos : 0 < F.card := Finset.card_pos.2 (hfF_ne (Mseq (j + K), j + K))
              have hcard_ne0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hcard_pos.ne'
              have hcard_netop : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
              have hofReal : ENNReal.ofReal (1 / (F.card : ℝ)) = (F.card : ℝ≥0∞)⁻¹ := by
                rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hcard_pos),
                  ENNReal.ofReal_natCast]
              rw [htsum_F, hofReal]
              calc μ (F : Set ℕ) * (F.card : ℝ≥0∞)⁻¹
                  ≤ ϕ (F : Set ℕ) * (F.card : ℝ≥0∞)⁻¹ :=
                    mul_le_mul_left ((mem_dominatedMeasures_iff.1 hμ) _) _
                _ ≤ ((1 / (2 : ℝ≥0∞) ^ (j + K + 1)) * (F.card : ℝ≥0∞)) * (F.card : ℝ≥0∞)⁻¹ :=
                    mul_le_mul_left (hfF_lt (Mseq (j + K), j + K)).le _
                _ = 1 / (2 : ℝ≥0∞) ^ (j + K + 1) := by
                    rw [mul_assoc, ENNReal.mul_inv_cancel hcard_ne0 hcard_netop, mul_one]
                _ = (1 / (2 : ℝ≥0∞)) ^ (j + K + 1) := by rw [one_div, ENNReal.inv_pow, one_div]
      have hgeom_ne_top : (∑' m : ℕ, (1 / (2 : ℝ≥0∞)) ^ m) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 from
          ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm]
        norm_num
      have ht_geom : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, (1 / (2 : ℝ≥0∞)) ^ (j + (K + 1)))
          atTop (𝓝 0) :=
        (ENNReal.tendsto_sum_nat_add _ hgeom_ne_top).comp (tendsto_add_atTop_nat 1)
      rw [memSubmeasureExh_def, ENNReal.tendsto_atTop_zero]
      intro ε hε
      obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.1 ht_geom) ε hε
      refine ⟨Mseq K, fun n hn ↦ ?_⟩
      exact (htail_le K n (by omega)).trans (by simpa [Nat.add_assoc] using hK K le_rfl)
    have hnot_comb : ¬ MemCombExh harmonicCover x := by
      intro hcomb
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ((memCombExh_def _ _).1 hcomb))
        (1 / 4) (by norm_num)
      let K : ℕ := N + 1
      let F : Finset ℕ := Fseq K
      have hFK_ge : ∀ n ∈ F, N + 1 ≤ n := fun n hn ↦
        (hM_strict.id_le K).trans ((hF_bounds K n hn).1)
      have hcard_pos : 0 < F.card := Finset.card_pos.2 (hfF_ne (Mseq K, K))
      have hcard_ne0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hcard_pos.ne'
      have hcard_netop : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
      have hofReal : ENNReal.ofReal (1 / (F.card : ℝ)) = (F.card : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hcard_pos), ENNReal.ofReal_natCast]
      have hhalf_le : (1 / 2 : ℝ≥0∞) ≤
          combExtNorm harmonicCover ((Set.Ici (N + 1)).indicator x) := by
        have hsubm_le : (1 / 2 : ℝ≥0∞) * (F.card : ℝ≥0∞) ≤
            combSubmeasure harmonicCover (F : Set ℕ) :=
          half_card_le_combSubmeasure_harmonicCover F
        have h1 : (1 / 2 : ℝ≥0∞) ≤
            combSubmeasure harmonicCover (F : Set ℕ) * (F.card : ℝ≥0∞)⁻¹ := by
          calc (1 / 2 : ℝ≥0∞)
              = ((1 / 2 : ℝ≥0∞) * (F.card : ℝ≥0∞)) * (F.card : ℝ≥0∞)⁻¹ := by
                rw [mul_assoc, ENNReal.mul_inv_cancel hcard_ne0 hcard_netop, mul_one]
            _ ≤ combSubmeasure harmonicCover (F : Set ℕ) * (F.card : ℝ≥0∞)⁻¹ :=
                mul_le_mul_left hsubm_le _
        refine h1.trans ?_
        rw [combSubmeasure_def, ENNReal.iSup_mul]
        refine iSup_le fun G ↦ ?_
        let s : Finset ℕ := (harmonicCover.finite_of_mem G.2).toFinset
        classical
        have hcf : (s.filter (· ∈ F) : Set ℕ) = (F : Set ℕ) ∩ G.1 := by
          ext m; simp [s, Set.Finite.mem_toFinset, and_comm]
        have henc : (((F : Set ℕ) ∩ G.1).encard : ℝ≥0∞) = ((s.filter (· ∈ F)).card : ℝ≥0∞) := by
          rw [← hcf, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        rw [henc, ← hofReal]
        calc ((s.filter (· ∈ F)).card : ℝ≥0∞) * ENNReal.ofReal (1 / (F.card : ℝ))
            = ∑ m ∈ s.filter (· ∈ F), ENNReal.ofReal (1 / (F.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ s, ‖(Set.Ici (N + 1)).indicator x m‖ₑ := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun m _ ↦ ?_
              by_cases hmF : m ∈ F
              · rw [ite_eq_left hmF, Set.indicator_of_mem (hFK_ge m hmF), hx_eval (k := K) hmF,
                  Real.eNorm_eq_ofReal (by positivity)]
              · rw [ite_eq_right hmF]; exact zero_le
          _ ≤ combExtNorm harmonicCover ((Set.Ici (N + 1)).indicator x) :=
              sum_le_combExtNorm harmonicCover G.2 _
      have hle_quarter : combExtNorm harmonicCover ((Set.Ici (N + 1)).indicator x) ≤ 1 / 4 :=
        hN N le_rfl
      have hbad : (1 / 2 : ℝ≥0∞) ≤ 1 / 4 := hhalf_le.trans hle_quarter
      have hlt : (1 / 4 : ℝ≥0∞) < 1 / 2 := by
        rw [one_div, one_div, ENNReal.inv_lt_inv]
        norm_num
      exact hlt.not_ge hbad
    exact hnot_comb (hiff.2 hsubm_exh)

end Counterexamples

end Papers.arxiv_2610_09810

