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

public import Papers.arxiv_2610_09810.Directedness

import Mathlib.Data.Nat.Log

/-!
# Non-Directed `(0, 1 / 9)`-Class Decimal Covering Families

This module formalizes Examples 3 and 4 at the end of Section 6 (lines 857–870) of
Jacek Gulgowski and Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*
(`arXiv:2610.09810v1`, `combinatorial_paper.tex`): the decimal
blocks `decBlock` partitioning `ℕ`, the non-directed `(0, 1 / 9)`-directed covering family
`decCover` (`\mathcal{D}ec`) whose combinatorial norm is equivalent to `ℓ¹`, and the lacunary
non-directed `(0, 1 / 9)`-directed covering family `dedCover` (`\mathcal{D}ed`) whose combinatorial
norm is not equivalent to `ℓ¹` (witnessed by `dedSpreadSeq`).

## Main declarations

* **Decimal blocks (§6, Exs. 3–4)**: `decBlock`, `card_decBlock`, `disjoint_decBlock`,
  `mem_decBlock_exists`.
* **Dense secondary decimal family (`\mathcal{D}ec`, §6, Ex. 3)**: `decCover`, `mem_decCover_iff`,
  `not_directed_decCover`, `inDirectednessClass_decCover`, `isEquinormed_sub_decCover`,
  `one_ninth_tsum_le_combExtNorm_decCover`, `one_ninth_norm_le_l1ToCombFinCLM_decCover`.
* **Lacunary secondary decimal family (`\mathcal{D}ed`, §6, Ex. 4)**: `dedCover`,
  `mem_dedCover_iff`, `dedCover_subset_decCover`, `not_directed_dedCover`,
  `inDirectednessClass_dedCover`, `isEquinormed_sub_dedCover`, `dedSpreadSeq`,
  `tsum_norm_dedSpreadSeq`, `combNorm_dedCover_dedSpreadSeq`, `not_l1_norm_equiv_dedCover`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 6:
  lines 857–862 (Example 3: `decBlock`, `decCover`, `not_directed_decCover`,
  `inDirectednessClass_decCover`, `isEquinormed_sub_decCover`,
  `one_ninth_tsum_le_combExtNorm_decCover`, `one_ninth_norm_le_l1ToCombFinCLM_decCover`);
  lines 863–870 (Example 4: `dedCover`, `not_directed_dedCover`, `inDirectednessClass_dedCover`,
  `isEquinormed_sub_dedCover`, `dedSpreadSeq`, `tsum_norm_dedSpreadSeq`,
  `combNorm_dedCover_dedSpreadSeq`, `not_l1_norm_equiv_dedCover`).

## Formalization Notes

* Line 867 (`arXiv:2610.09810v1`) writes `\mathcal{D}ec` for `\mathcal{D}ed` in the concluding
  sentence after computing `‖x(c)‖_{\mathcal{D}ed} = 1 / c` (`not_l1_norm_equiv_dedCover`).
-/

public section

open Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2610_09810

private lemma coversByWeight_one_singleton {C : Finset ℕ} (hC : C.Nonempty) :
    CoversByWeight 1 C {C} :=
  coversByWeight_iff.2 ⟨by rintro _ rfl; exact ⟨Finset.Subset.rfl, hC⟩,
    fun x ↦ ⟨C, Set.mem_singleton C, by simp⟩⟩

private lemma toFinset_coe_eq (ℱ : CoveringFamily) {P : Finset ℕ} (hP : (P : Set ℕ) ∈ ℱ) :
    (ℱ.finite_of_mem hP).toFinset = P := by ext k; simp

private lemma memCombFin_of_support_subset_finset (ℱ : CoveringFamily) (S : Finset ℕ)
    {f : ℕ → ℝ} (hf : ∀ n, n ∉ S → f n = 0) : MemCombFin ℱ f := by
  rw [memCombFin_def]; refine (combExtNorm_le_tsum ℱ f).trans_lt ?_
  rw [tsum_eq_sum (s := S) fun n hn ↦ by simp [hf n hn]]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top

private lemma sum_abs_indicator_inter (S U : Finset ℕ) (x : ℕ → ℝ) :
    ∑ k ∈ U, |(S : Set ℕ).indicator x k| = ∑ k ∈ U ∩ S, |x k| := by
  rw [← Finset.sum_subset Finset.inter_subset_left]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_inter.1 hk).2]
  · exact fun k hkU hi ↦ by simp [show k ∉ S from fun h ↦ hi (Finset.mem_inter.2 ⟨hkU, h⟩)]

private lemma le_combFinSeminorm_of_mem (ℱ : CoveringFamily) (ℬ : CombFinSubfamily ℱ)
    {F : Finset ℕ} (hF : F ∈ ℬ.1) (x : CombFin ℱ) :
    ∑ k ∈ F, |x k| ≤ combFinSeminorm ℱ ℬ x := by
  rw [combFinSeminorm_apply]
  exact (by simp [Real.norm_eq_abs] : ∑ k ∈ F, |x k| =
    ((∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ)).trans_le
    (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) hF))

private lemma finset_sum_abs_le_norm (ℱ : CoveringFamily) {F : Finset ℕ} (hF : (F : Set ℕ) ∈ ℱ)
    (x : CombFin ℱ) : ∑ k ∈ F, |x k| ≤ ‖x‖ :=
  let ℬ : CombFinSubfamily ℱ := ⟨{F}, fun _ hG ↦ Finset.mem_singleton.1 hG ▸ hF⟩
  (le_combFinSeminorm_of_mem ℱ ℬ (Finset.mem_singleton_self F) x).trans
    (combFinSeminorm_le_norm ℱ ℬ x)

private lemma norm_le_of_forall_finset_sum_le (ℱ : CoveringFamily) {x : CombFin ℱ} {M : ℝ}
    (hM : 0 ≤ M) (hsum : ∀ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k| ≤ M) :
    ‖x‖ ≤ M := by
  rw [CombFin.norm_def, combNorm_def]
  have hle : combExtNorm ℱ x ≤ ENNReal.ofReal M := combExtNorm_le_iff.2 fun F ↦ by
    have h1 := ENNReal.ofReal_le_ofReal (hsum F)
    rwa [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
      Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]] at h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

/-! ### Non-directed `(0, 1 / 9)`-class decimal covering families (`decCover` and `dedCover`) -/

section DecimalExamples

/-- Decimal block `decBlock i`: `[0, 10)` of cardinality `10` for `i ≤ 1` (modeling `D_1 = [1, 10]`
under `0`-based indexing) and `[10^(i - 1), 10^i)` of cardinality `9 * 10^(i - 1)` for `i ≥ 2`
(modeling `D_i = [10^(i - 1) + 1, 10^i]`). -/
def decBlock (i : ℕ) : Finset ℕ :=
  if i ≤ 1 then Finset.range 10 else Finset.Ico (10 ^ (i - 1)) (10 ^ i)

/-- Cardinality of `decBlock i`: `10` when `i ≤ 1` and `9 * 10 ^ (i - 1)` when `2 ≤ i`. -/
theorem card_decBlock (i : ℕ) :
    (decBlock i).card = if i ≤ 1 then 10 else 9 * 10 ^ (i - 1) := by
  by_cases hi : i ≤ 1
  · simp [decBlock, hi]
  · have hpow : 10 ^ i = 10 * 10 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    simp only [decBlock, hi, ↓reduceIte, Nat.card_Ico, hpow]; omega

private lemma ten_pow_le_card_decBlock (i : ℕ) : 10 ^ (i - 1) ≤ (decBlock i).card := by
  rw [card_decBlock]; split_ifs with hi
  · rw [show i - 1 = 0 by omega]; norm_num
  · omega

private lemma lt_ten_pow_of_mem_decBlock {i n : ℕ} (hi : 1 ≤ i) (hn : n ∈ decBlock i) :
    n < 10 ^ i := by
  by_cases hi1 : i ≤ 1
  · rw [show i = 1 by omega] at hn ⊢; simpa [decBlock] using hn
  · exact (Finset.mem_Ico.1 (by simpa [decBlock, hi1] using hn)).2

private lemma ten_pow_le_of_mem_decBlock {i n : ℕ} (hi2 : 2 ≤ i) (hn : n ∈ decBlock i) :
    10 ^ (i - 1) ≤ n :=
  (Finset.mem_Ico.1 (by simpa [decBlock, show ¬ i ≤ 1 by omega] using hn)).1

/-- Distinct decimal blocks `decBlock i` and `decBlock j` (`1 ≤ i`, `1 ≤ j`, `i ≠ j`) are
disjoint. -/
theorem disjoint_decBlock {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (decBlock i) (decBlock j) := by
  have hlt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : Disjoint (decBlock a) (decBlock b) :=
    Finset.disjoint_left.2 fun n hna hnb ↦ by
      have := lt_ten_pow_of_mem_decBlock ha hna; have := ten_pow_le_of_mem_decBlock (by omega) hnb
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 10) (by omega : a ≤ b - 1); omega
  rcases lt_or_gt_of_ne hij with h | h <;> [exact hlt hi h; exact (hlt hj h).symm]

/-- The decimal blocks `(decBlock i)_{i ≥ 1}` partition `ℕ`. -/
theorem mem_decBlock_exists (n : ℕ) : ∃! i : ℕ, 1 ≤ i ∧ n ∈ decBlock i := by
  by_cases hn10 : n < 10
  · refine ⟨1, ⟨le_rfl, by simp [decBlock, hn10]⟩, fun j ⟨hj1, hnj⟩ ↦ ?_⟩
    by_contra hj_ne
    exact Finset.disjoint_left.1 (disjoint_decBlock le_rfl hj1 (Ne.symm hj_ne))
      (by simp [decBlock, hn10]) hnj
  · have hn_ge : 10 ≤ n := not_lt.1 hn10
    let i := Nat.log 10 n + 1
    have hlog_ge : 1 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn_ge)
    have hmem : n ∈ decBlock i := by
      simp only [decBlock, show ¬ i ≤ 1 by omega, ↓reduceIte, Finset.mem_Ico]
      exact ⟨by simpa [i] using Nat.pow_log_le_self 10 (by omega : n ≠ 0),
        by simpa [i] using Nat.lt_pow_succ_log_self (by omega : 1 < 10) n⟩
    refine ⟨i, ⟨by omega, hmem⟩, fun j ⟨hj1, hnj⟩ ↦ ?_⟩
    by_contra hj_ne
    exact Finset.disjoint_left.1 (disjoint_decBlock (by omega) hj1 (Ne.symm hj_ne)) hmem hnj

private lemma exists_one_ninth_subset_decBlock {j : ℕ} (hj2 : 2 ≤ j) (w : ℕ → ℝ) :
    ∃ S : Finset ℕ, S ⊆ decBlock j ∧ S.card = 10 ^ (j - 1) ∧
      (1 / 9 : ℝ) * (∑ n ∈ decBlock j, w n) ≤ ∑ n ∈ S, w n := by
  classical
  let k := 10 ^ (j - 1); let P := (decBlock j).powersetCard k
  have hk_le : k ≤ (decBlock j).card := ten_pow_le_card_decBlock j
  have hk_pos : 0 < k := by positivity
  have hP_ne : P.Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hk_le)
  have hdouble : ∑ S ∈ P, ∑ n ∈ S, w n =
      (((decBlock j).card - 1).choose (k - 1) : ℝ) * ∑ n ∈ decBlock j, w n := by
    have h1 : ∑ S ∈ P, ∑ n ∈ S, w n = ∑ n ∈ decBlock j, ∑ S ∈ P with n ∈ S, w n := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S hS ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.mem_powersetCard.1 hS).1]
    rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hnD ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]; congr 1
    exact_mod_cast (Finset.card_bij (fun S _ ↦ Finset.erase S n)
      (fun S hS ↦ Finset.mem_powersetCard.2
        ⟨Finset.erase_subset_erase n (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).1,
         by rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hS).2,
           (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2]⟩)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.1 hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.1 hS₂).2, heq])
      (fun T hT ↦ by
        obtain ⟨hTD, hTc⟩ := Finset.mem_powersetCard.1 hT
        have hnT : n ∉ T := fun h ↦ Finset.notMem_erase n (decBlock j) (hTD h)
        refine ⟨insert n T, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
          ⟨Finset.insert_subset hnD (hTD.trans (Finset.erase_subset n _)), ?_⟩,
          Finset.mem_insert_self n T⟩, Finset.erase_insert hnT⟩
        rw [Finset.card_insert_of_notMem hnT, hTc]; exact Nat.sub_add_cancel hk_pos)).trans
      (by rw [Finset.card_powersetCard, Finset.card_erase_of_mem hnD])
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P (fun S ↦ ∑ n ∈ S, w n) hP_ne
  obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.1 hSP; refine ⟨S, hSD, hScard, ?_⟩
  have havg : ∑ T ∈ P, ∑ n ∈ T, w n ≤ (P.card : ℝ) * ∑ n ∈ S, w n :=
    (Finset.sum_le_sum fun T hT ↦ hSmax T hT).trans_eq (by simp [nsmul_eq_mul])
  have hchoose_r : ((decBlock j).card : ℝ) * (((decBlock j).card - 1).choose (k - 1) : ℝ) =
      (P.card : ℝ) * (k : ℝ) := by
    exact_mod_cast (by
      rw [Finset.card_powersetCard]
      have h := Nat.add_one_mul_choose_eq ((decBlock j).card - 1) (k - 1)
      rwa [Nat.sub_add_cancel (hk_pos.trans_le hk_le), Nat.sub_add_cancel hk_pos] at h)
  have hmul : (P.card : ℝ) * ((k : ℝ) * ∑ n ∈ decBlock j, w n) ≤
      (P.card : ℝ) * (((decBlock j).card : ℝ) * ∑ n ∈ S, w n) := calc
    _ = ((decBlock j).card : ℝ) * ∑ T ∈ P, ∑ n ∈ T, w n := by
        rw [hdouble, ← mul_assoc, ← hchoose_r, mul_assoc]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) (decBlock j).card]
  have hineq := le_of_mul_le_mul_left hmul (Nat.cast_pos.2 (Finset.card_pos.2 hP_ne))
  have hcard : (decBlock j).card = 9 * k := by rw [card_decBlock, ite_eq_right (by omega)]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at hineq
  linarith [le_of_mul_le_mul_left (by linarith : (k : ℝ) * ∑ n ∈ decBlock j, w n ≤
    (k : ℝ) * (9 * ∑ n ∈ S, w n)) (Nat.cast_pos.2 hk_pos)]

/-! #### Dense secondary decimal family `decCover` (`\mathcal{D}ec`) -/

/-- Covering family `\mathcal{D}ec` of finite sets formed by taking one principal decimal block
`decBlock i` (`1 ≤ i`) together with `10 ^ (j - 1)`-element subsets of finitely many secondary
blocks `decBlock j` with `2 * i ≤ j`. -/
def decCover : CoveringFamily where
  carrier := {F : Set ℕ | ∃ (i : ℕ) (_ : 1 ≤ i) (J : Finset ℕ) (_ : ∀ j ∈ J, 2 * i ≤ j)
    (S : ℕ → Finset ℕ), (∀ j ∈ J, S j ⊆ decBlock j ∧ (S j).card = 10 ^ (j - 1)) ∧
    F = ((decBlock i ∪ J.biUnion S : Finset ℕ) : Set ℕ)}
  finite_mem' := by rintro _ ⟨_, -, _, -, _, -, rfl⟩; exact Finset.finite_toSet _
  sUnion_eq_univ' := by
    refine Set.eq_univ_of_forall fun n ↦ ?_
    obtain ⟨i, ⟨hi, hni⟩, -⟩ := mem_decBlock_exists n
    exact ⟨(decBlock i : Set ℕ), ⟨i, hi, ∅, by simp, fun _ ↦ ∅, by simp, by simp⟩,
      Finset.mem_coe.2 hni⟩

/-- Membership characterization for `decCover`. -/
@[simp]
theorem mem_decCover_iff {F : Set ℕ} :
    F ∈ decCover ↔ ∃ (i : ℕ) (_ : 1 ≤ i) (J : Finset ℕ) (_ : ∀ j ∈ J, 2 * i ≤ j)
      (S : ℕ → Finset ℕ), (∀ j ∈ J, S j ⊆ decBlock j ∧ (S j).card = 10 ^ (j - 1)) ∧
      F = ((decBlock i ∪ J.biUnion S : Finset ℕ) : Set ℕ) :=
  Iff.rfl

private lemma decBlock_mem_decCover {i : ℕ} (hi : 1 ≤ i) : (decBlock i : Set ℕ) ∈ decCover :=
  mem_decCover_iff.2 ⟨i, hi, ∅, by simp, fun _ ↦ ∅, by simp, by simp⟩

private lemma not_decCover_superset_one_two {C : Set ℕ} (hC : C ∈ decCover)
    (h1 : (decBlock 1 : Set ℕ) ⊆ C) (h2 : (decBlock 2 : Set ℕ) ⊆ C) : False := by
  classical
  obtain ⟨i, hi, J, hJ, S, hS, rfl⟩ := mem_decCover_iff.1 hC
  let m : ℕ := if i = 1 then 2 else 1
  have hm_ne : m ≠ i := by dsimp [m]; split_ifs <;> omega
  have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hsub' : decBlock m ⊆ if m ∈ J then S m else ∅ := fun n hnm ↦ by
    have hm_sub : n ∈ decBlock i ∪ J.biUnion S := Finset.mem_coe.1 <| by
      dsimp [m] at hnm; split_ifs at hnm <;>
        [exact h2 (Finset.mem_coe.2 hnm); exact h1 (Finset.mem_coe.2 hnm)]
    rcases Finset.mem_union.1 hm_sub with hni | hnJ
    · exact (Finset.disjoint_left.1 (disjoint_decBlock hi hm1 hm_ne.symm) hni hnm).elim
    · obtain ⟨j, hjJ, hnj⟩ := Finset.mem_biUnion.1 hnJ
      have hjm : j = m := by
        by_contra hne; exact Finset.disjoint_left.1
          (disjoint_decBlock (by have := hJ j hjJ; omega) hm1 hne) ((hS j hjJ).1 hnj) hnm
      subst hjm; simp [hjJ, hnj]
  have hle : (decBlock m).card ≤ 10 ^ (m - 1) := by
    by_cases hmJ : m ∈ J
    · simpa [hmJ] using (Finset.card_le_card hsub').trans_eq (by simp [hmJ, (hS m hmJ).2])
    · simp [Finset.subset_empty.1 (by simpa [hmJ] using hsub')]
  dsimp [m] at hle; split_ifs at hle <;> simp [card_decBlock] at hle

/-- `decCover` is not directed: `decBlock 1` and `decBlock 2` belong to `decCover`, yet no member
of `decCover` contains their union. -/
theorem not_directed_decCover :
    ¬ ∀ ⦃D : Set ℕ⦄, D ∈ decCover → ∀ ⦃B : Set ℕ⦄, B ∈ decCover →
      ∃ C ∈ decCover, D ∪ B ⊆ C := fun hdir ↦
  let ⟨_, hC, hsub⟩ :=
    hdir (decBlock_mem_decCover le_rfl) (decBlock_mem_decCover (by omega : 1 ≤ 2))
  not_decCover_superset_one_two hC (Set.subset_union_left.trans hsub)
    (Set.subset_union_right.trans hsub)

private lemma coversByWeight_one_ninth_tail {B : Finset ℕ} (hBne : B.Nonempty) {iB : ℕ}
    (hiB2 : 2 ≤ iB) :
    CoversByWeight (1 / 9) B {E : Finset ℕ | E.Nonempty ∧ ∃ T : Finset ℕ,
      T ⊆ decBlock iB ∧ T.card = 10 ^ (iB - 1) ∧ E = (B \ decBlock iB) ∪ (B ∩ T)} := by
  classical
  refine coversByWeight_iff.2 ⟨fun E ⟨hEne, _, _, _, hE⟩ ↦
    ⟨hE ▸ Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left, hEne⟩, fun x ↦ ?_⟩
  let w : ℕ → ℝ := fun n ↦ |(B : Set ℕ).indicator x n|
  obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_wt⟩ := exists_one_ninth_subset_decBlock hiB2 w
  have hw_inter (U : Finset ℕ) : ∑ n ∈ U, w n = ∑ n ∈ B ∩ U, |x n| := by
    simpa [w, Finset.inter_comm] using sum_abs_indicator_inter B U x
  by_cases hBiB : (B ∩ decBlock iB).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hBiB; obtain ⟨hb₀B, hb₀D⟩ := Finset.mem_inter.1 hb₀
    by_cases hE₀_ne : ((B \ decBlock iB) ∪ (B ∩ T₀)).Nonempty
    · refine ⟨(B \ decBlock iB) ∪ (B ∩ T₀), ⟨hE₀_ne, T₀, hT₀_sub, hT₀_card, rfl⟩, ?_⟩
      rw [hw_inter, hw_inter] at hT₀_wt
      have hB_split : ∑ n ∈ B, |x n| =
          (∑ n ∈ B \ decBlock iB, |x n|) + ∑ n ∈ B ∩ decBlock iB, |x n| := by
        conv_lhs => rw [← Finset.sdiff_union_inter B (decBlock iB)]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter B (decBlock iB))
      have hE_split : ∑ n ∈ (B \ decBlock iB) ∪ (B ∩ T₀), |x n| =
          (∑ n ∈ B \ decBlock iB, |x n|) + ∑ n ∈ B ∩ T₀, |x n| :=
        Finset.sum_union (Finset.disjoint_left.2 fun n hn1 hn2 ↦
          (Finset.mem_sdiff.1 hn1).2 (hT₀_sub (Finset.mem_inter.1 hn2).2))
      linarith [Finset.sum_nonneg (s := B \ decBlock iB) fun n _ ↦ abs_nonneg (x n)]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hE₀_ne
      have hwT0 : ∑ n ∈ T₀, w n = 0 := by rw [hw_inter, hE₀_ne.2, Finset.sum_empty]
      have hB_w : ∑ n ∈ B, w n = ∑ n ∈ B, |x n| := Finset.sum_congr rfl fun n hn ↦ by simp [w, hn]
      have hle_w : ∑ n ∈ B, w n ≤ ∑ n ∈ decBlock iB, w n := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_eq_empty_iff_subset.1 hE₀_ne.1) fun _ _ _ ↦ abs_nonneg _
      have hrem : 10 ^ (iB - 1) - 1 ≤ ((decBlock iB).erase b₀).card := by
        rw [Finset.card_erase_of_mem hb₀D]; have := ten_pow_le_card_decBlock iB; omega
      obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hrem
      let T₁ := insert b₀ U; let E₁ := (B \ decBlock iB) ∪ (B ∩ T₁)
      refine ⟨E₁, ⟨⟨b₀, Finset.mem_union_right _ (Finset.mem_inter.2
          ⟨hb₀B, Finset.mem_insert_self _ _⟩)⟩, T₁,
          Finset.insert_subset hb₀D (hU_sub.trans (Finset.erase_subset _ _)),
          by rw [Finset.card_insert_of_notMem fun h ↦ Finset.notMem_erase b₀ _ (hU_sub h),
            hU_card]; have := Nat.one_le_pow (iB - 1) 10 (by omega); omega, rfl⟩, ?_⟩
      linarith [Finset.sum_nonneg (s := E₁) fun n _ ↦ abs_nonneg (x n)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hBiB
    have hsd : B \ decBlock iB = B :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hBiB)
    have hBT : B ∩ T₀ = ∅ :=
      Finset.subset_empty.1 ((Finset.inter_subset_inter_left hT₀_sub).trans_eq hBiB)
    refine ⟨(B \ decBlock iB) ∪ (B ∩ T₀),
      ⟨by rw [hsd, hBT, Finset.union_empty]; exact hBne, T₀, hT₀_sub, hT₀_card, rfl⟩, ?_⟩
    rw [hsd, hBT, Finset.union_empty]
    linarith [Finset.sum_nonneg (s := B) fun n _ ↦ abs_nonneg (x n)]

private lemma block_gt_of_mem_decBlock_tail {k m n : ℕ} (hm : 1 ≤ m) (hn : n ∈ decBlock m)
    (hnN : 10 ^ k + 1 ≤ n) : k + 1 ≤ m := by
  by_contra! hmk
  have := lt_ten_pow_of_mem_decBlock hm hn
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 10) (by omega : m ≤ k); omega

private lemma decCover_union_tail {iD : ℕ} (hiD : 1 ≤ iD) {JD : Finset ℕ}
    (hJD : ∀ j ∈ JD, 2 * iD ≤ j) {SD : ℕ → Finset ℕ}
    (hSD : ∀ j ∈ JD, SD j ⊆ decBlock j ∧ (SD j).card = 10 ^ (j - 1))
    {k : ℕ} (hk : 2 * iD ≤ k) (hkD : ∀ j ∈ JD, j ≤ k)
    {J' : Finset ℕ} (hJ' : ∀ j ∈ J', k + 1 ≤ j) {S' : ℕ → Finset ℕ}
    (hS' : ∀ j ∈ J', S' j ⊆ decBlock j ∧ (S' j).card = 10 ^ (j - 1)) :
    ∃ C ∈ decCover,
      (((decBlock iD ∪ JD.biUnion SD) ∪ J'.biUnion S' : Finset ℕ) : Set ℕ) ⊆ C := by
  classical
  let S_C (j : ℕ) : Finset ℕ := if j ∈ JD then SD j else S' j
  refine ⟨((decBlock iD ∪ (JD ∪ J').biUnion S_C : Finset ℕ) : Set ℕ),
    mem_decCover_iff.2 ⟨iD, hiD, JD ∪ J', fun j hj ↦ (Finset.mem_union.1 hj).elim (hJD j)
      fun h ↦ by have := hJ' j h; omega, S_C, fun j hj ↦ by
      by_cases hjD : j ∈ JD
      · simp [S_C, hjD, hSD j hjD]
      · rcases Finset.mem_union.1 hj with h | h
        · exact (hjD h).elim
        · simp [S_C, hjD, hS' j h], rfl⟩,
    Finset.coe_subset.2 (Finset.union_subset (Finset.union_subset Finset.subset_union_left
      fun _ h ↦ let ⟨j, hjD, hnj⟩ := Finset.mem_biUnion.1 h; Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_union_left _ hjD, by simp [S_C, hjD, hnj]⟩))
      fun _ h ↦ let ⟨j, hj', hnj⟩ := Finset.mem_biUnion.1 h
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_union_right _ hj', by
          have hnot : j ∉ JD := fun hD ↦ by have := hkD j hD; have := hJ' j hj'; omega
          simp [S_C, hnot, hnj]⟩))⟩

/-- `decCover` belongs to the `(0, 1 / 9)`-class of directedness. -/
theorem inDirectednessClass_decCover : InDirectednessClass 0 (1 / 9) decCover := by
  classical
  rw [inDirectednessClass_def]; intro D hD hDne
  obtain ⟨iD, hiD, JD, hJD, SD, hSD, rfl⟩ := mem_decCover_iff.1 hD
  let Dfin := decBlock iD ∪ JD.biUnion SD
  have hDfin_eq : (decCover.finite_of_mem hD).toFinset = Dfin := toFinset_coe_eq decCover hD
  have hDfin_ne : Dfin.Nonempty := hDfin_eq ▸ (Set.Finite.toFinset_nonempty _).2 hDne
  let k : ℕ := max (2 * iD) (JD.sup id)
  refine ⟨10 ^ k, fun B hB ↦ ?_⟩
  obtain ⟨hBne, F, hF, rfl⟩ := mem_tailFamily_iff.1 hB
  obtain ⟨iB, hiB, JB, hJB, SB, hSB, hFeq⟩ := mem_decCover_iff.1 hF
  let Ffin := decBlock iB ∪ JB.biUnion SB
  have hFfin_eq : (decCover.finite_of_mem hF).toFinset = Ffin := by ext n; simp [hFeq, Ffin]
  rw [hFfin_eq] at hBne ⊢
  let B₀ := Ffin.filter (10 ^ k + 1 ≤ ·); let JB' := JB.filter (k + 1 ≤ ·)
  have hkD : ∀ j ∈ JD, j ≤ k := fun j hj ↦ (Finset.le_sup (f := id) hj).trans (le_max_right _ _)
  change ∃ ℰD ℰB, CoversByWeight (1 - 0) _ ℰD ∧ CoversByWeight (1 / 9) B₀ ℰB ∧ _
  by_cases hiB_gt : k + 1 ≤ iB
  · refine ⟨{Dfin}, _, by rw [hDfin_eq, sub_zero]; exact coversByWeight_one_singleton hDfin_ne,
      coversByWeight_one_ninth_tail (iB := iB) hBne (by omega), ?_⟩
    rintro D' hD' B' ⟨-, T, hT_sub, hT_card, rfl⟩; rw [Set.mem_singleton_iff.1 hD']
    let S' (j : ℕ) : Finset ℕ := if j = iB then T else SB j
    obtain ⟨C, hC, hCsub⟩ := decCover_union_tail hiD hJD hSD (le_max_left _ _) hkD
      (J' := insert iB JB')
      (fun j hj ↦ (Finset.mem_insert.1 hj).elim (· ▸ hiB_gt) fun h ↦ (Finset.mem_filter.1 h).2)
      (S' := S') fun j hj ↦ by
        by_cases hjiB : j = iB
        · subst hjiB; simp [S', hT_sub, hT_card]
        · exact (Finset.mem_insert.1 hj).elim (fun h ↦ (hjiB h).elim)
            fun h ↦ by simp [S', hjiB, hSB j (Finset.mem_filter.1 h).1]
    refine ⟨C, hC, (Finset.coe_subset.2 (Finset.union_subset Finset.subset_union_left ?_)).trans
      hCsub⟩
    refine Finset.subset_union_right.trans' (Finset.union_subset (fun n hn ↦ ?_) fun n hn ↦
      Finset.mem_biUnion.2 ⟨iB, Finset.mem_insert_self _ _,
        by simp [S', (Finset.mem_inter.1 hn).2]⟩)
    obtain ⟨hnF, hnN⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 hn).1
    rcases Finset.mem_union.1 hnF with h | h
    · exact ((Finset.mem_sdiff.1 hn).2 h).elim
    · obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.1 h
      have hjk := block_gt_of_mem_decBlock_tail (by have := hJB j hjB; omega)
        ((hSB j hjB).1 hnj) hnN
      have hj_ne : j ≠ iB := by have := hJB j hjB; omega
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hjB, hjk⟩),
        by simpa only [S', hj_ne, ↓reduceIte]⟩
  · refine ⟨{Dfin}, {B₀}, by rw [hDfin_eq, sub_zero]; exact coversByWeight_one_singleton hDfin_ne,
      (coversByWeight_one_singleton hBne).anti_alpha (by norm_num), fun D' hD' B' hB' ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hD', Set.mem_singleton_iff.1 hB']
    obtain ⟨C, hC, hCsub⟩ := decCover_union_tail hiD hJD hSD (le_max_left _ _) hkD
      (J' := JB') (fun j hj ↦ (Finset.mem_filter.1 hj).2)
      (S' := SB) fun j hj ↦ hSB j (Finset.mem_filter.1 hj).1
    refine ⟨C, hC, (Finset.coe_subset.2 (Finset.union_subset Finset.subset_union_left
      fun n hnB₀ ↦ Finset.mem_union_right _ ?_)).trans hCsub⟩
    obtain ⟨hnF, hnN⟩ := Finset.mem_filter.1 hnB₀
    rcases Finset.mem_union.1 hnF with hniB | hnJB
    · exact (hiB_gt (block_gt_of_mem_decBlock_tail hiB hniB hnN)).elim
    · obtain ⟨j, hjB, hnj⟩ := Finset.mem_biUnion.1 hnJB
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨hjB, block_gt_of_mem_decBlock_tail
        (by have := hJB j hjB; omega) ((hSB j hjB).1 hnj) hnN⟩, hnj⟩

/-- Every equinormed subset `A ⊆ CombFin decCover` has an equinormed difference set `A - A`. -/
theorem isEquinormed_sub_decCover {A : Set (CombFin decCover)}
    (hA : Seminorm.IsEquinormed (combFinSeminorm decCover) A) :
    Seminorm.IsEquinormed (combFinSeminorm decCover) (A - A) :=
  isEquinormed_sub_of_inDirectednessClass_zero_pos (by norm_num) inDirectednessClass_decCover hA

private lemma ofReal_one_ninth : ENNReal.ofReal (1 / 9 : ℝ) = (1 / 9 : ℝ≥0∞) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Extended norm equivalence of `decCover` with `ℓ¹`: `(1 / 9) * ∑' n, ‖x n‖ₑ ≤ combExtNorm
decCover x` for every sequence `x : ℕ → ℝ`. -/
theorem one_ninth_tsum_le_combExtNorm_decCover (x : ℕ → ℝ) :
    (1 / 9 : ℝ≥0∞) * (∑' n : ℕ, ‖x n‖ₑ) ≤ combExtNorm decCover x := by
  classical
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]; refine iSup_le fun M ↦ ?_
  let K : ℕ := max 2 M; let J : Finset ℕ := Finset.Icc 2 K
  have hrange_sub : Finset.range M ⊆ (Finset.Icc 1 K).biUnion decBlock := fun n hn ↦ by
    obtain ⟨j, ⟨hj1, hnj⟩, -⟩ := mem_decBlock_exists n
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, ?_⟩, hnj⟩
    by_cases hj2 : 2 ≤ j
    · have := Nat.lt_pow_self (by omega : 1 < 10) (n := j - 1)
      have := ten_pow_le_of_mem_decBlock hj2 hnj; have := Finset.mem_range.1 hn; omega
    · omega
  choose S hS_sub hS_card hS_wt using fun j : {j : ℕ // 2 ≤ j} ↦
    exists_one_ninth_subset_decBlock j.2 (fun n ↦ |x n|)
  let S_fn (j : ℕ) : Finset ℕ := if hj : 2 ≤ j then S ⟨j, hj⟩ else ∅
  have hS_spec : ∀ j ∈ J, S_fn j ⊆ decBlock j ∧ (S_fn j).card = 10 ^ (j - 1) := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1; simp [S_fn, hj2, hS_sub, hS_card]
  let Ffin : Finset ℕ := decBlock 1 ∪ J.biUnion S_fn
  have hF_mem : (Ffin : Set ℕ) ∈ decCover := mem_decCover_iff.2
    ⟨1, le_rfl, J, fun j hj ↦ by have := (Finset.mem_Icc.1 hj).1; omega, S_fn, hS_spec, rfl⟩
  have hdisj : Disjoint (decBlock 1) (J.biUnion S_fn) ∧ (J : Set ℕ).PairwiseDisjoint S_fn :=
    ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦ (disjoint_decBlock le_rfl
       (by have := (Finset.mem_Icc.1 hj).1; omega)
       (by have := (Finset.mem_Icc.1 hj).1; omega)).mono_right (hS_spec j hj).1,
     fun j₁ hj₁ j₂ hj₂ hne ↦ (disjoint_decBlock (by have := (Finset.mem_Icc.1 hj₁).1; omega)
       (by have := (Finset.mem_Icc.1 hj₂).1; omega) hne).mono (hS_spec j₁ hj₁).1
       (hS_spec j₂ hj₂).1⟩
  have hreal_bound : (1 / 9 : ℝ) * (∑ n ∈ Finset.range M, |x n|) ≤ ∑ n ∈ Ffin, |x n| := by
    have h1 : ∑ n ∈ Finset.range M, |x n| ≤
        (∑ n ∈ decBlock 1, |x n|) + ∑ j ∈ J, ∑ n ∈ decBlock j, |x n| := calc
      _ ≤ ∑ n ∈ (Finset.Icc 1 K).biUnion decBlock, |x n| :=
        Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun _ _ _ ↦ abs_nonneg _
      _ = ∑ j ∈ Finset.Icc 1 K, ∑ n ∈ decBlock j, |x n| := Finset.sum_biUnion fun j₁ hj₁ j₂ hj₂ ↦
        disjoint_decBlock (Finset.mem_Icc.1 hj₁).1 (Finset.mem_Icc.1 hj₂).1
      _ = _ := by
        rw [show Finset.Icc 1 K = insert 1 J from by ext j; simp [J]; omega,
          Finset.sum_insert (by simp [J])]
    have h2 : (1 / 9 : ℝ) * ∑ j ∈ J, ∑ n ∈ decBlock j, |x n| ≤ ∑ j ∈ J, ∑ n ∈ S_fn j, |x n| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
      simpa only [S_fn, hj2, ↓reduceDIte] using hS_wt ⟨j, hj2⟩
    rw [Finset.sum_union hdisj.1, Finset.sum_biUnion hdisj.2]
    linarith [Finset.sum_nonneg (s := decBlock 1) fun n _ ↦ abs_nonneg (x n)]
  have hof := ENNReal.ofReal_le_ofReal hreal_bound
  rw [ENNReal.ofReal_mul (by positivity), ofReal_one_ninth,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] at hof
  simp_rw [← Real.norm_eq_abs, ofReal_norm] at hof
  exact hof.trans (finset_sum_le_combExtNorm decCover hF_mem x)

private lemma lp_tsum_enorm_eq_ofReal (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    (∑' n : ℕ, ‖(x : ℕ → ℝ) n‖ₑ) = ENNReal.ofReal ‖x‖ := by
  have hsum : Summable fun n : ℕ ↦ ‖(x : ℕ → ℝ) n‖ := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  exact tsum_congr fun n ↦ (ofReal_norm ((x : ℕ → ℝ) n)).symm

/-- Norm equivalence of `CombFin decCover` with `ℓ¹`: for every `x : lp (fun _ : ℕ ↦ ℝ) 1`,
`(1 / 9) * ‖x‖ ≤ ‖l1ToCombFinCLM decCover x‖ ≤ ‖x‖`. -/
theorem one_ninth_norm_le_l1ToCombFinCLM_decCover (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    (1 / 9 : ℝ) * ‖x‖ ≤ ‖l1ToCombFinCLM decCover x‖ ∧ ‖l1ToCombFinCLM decCover x‖ ≤ ‖x‖ := by
  have hcoe : (l1ToCombFinCLM decCover x : ℕ → ℝ) = (x : ℕ → ℝ) :=
    funext (l1ToCombFinCLM_apply decCover x)
  have hlt : combExtNorm decCover (x : ℕ → ℝ) < ⊤ :=
    hcoe ▸ (memCombFin_def _ _).1 (l1ToCombFinCLM decCover x).memCombFin'
  refine ⟨?_, ?_⟩
  · have hle := one_ninth_tsum_le_combExtNorm_decCover (x : ℕ → ℝ)
    rw [lp_tsum_enorm_eq_ofReal x, ← ofReal_one_ninth, ← ENNReal.ofReal_mul (by positivity)] at hle
    rw [CombFin.norm_def, combNorm_def, hcoe]
    exact (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (norm_nonneg x))).symm.trans_le
      (ENNReal.toReal_mono hlt.ne hle)
  · rw [CombFin.norm_def, combNorm_def, hcoe, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg x),
      ENNReal.ofReal_toReal hlt.ne]
    exact (combExtNorm_le_tsum decCover (x : ℕ → ℝ)).trans_eq (lp_tsum_enorm_eq_ofReal x)

/-! #### Lacunary secondary decimal family `dedCover` (`\mathcal{D}ed`) and separation from `ℓ¹` -/

/-- Covering family `\mathcal{D}ed` of finite sets indexed by a strictly lacunary decimal chain
`chain : Fin (m + 1) → ℕ` satisfying `1 ≤ chain 0` and `2 * chain r ≤ chain (r + 1)`, taking the
entire principal block `decBlock (chain 0)` and `10 ^ (chain r - 1)`-element subsets on each
secondary block `decBlock (chain r)` (`r > 0`). -/
def dedCover : CoveringFamily where
  carrier := {F : Set ℕ | ∃ (m : ℕ) (chain : Fin (m + 1) → ℕ) (S : Fin (m + 1) → Finset ℕ),
    1 ≤ chain 0 ∧ (∀ r : Fin m, 2 * chain r.castSucc ≤ chain r.succ) ∧
    S 0 = decBlock (chain 0) ∧
    (∀ r : Fin m, S r.succ ⊆ decBlock (chain r.succ) ∧ (S r.succ).card = 10 ^ (chain r.succ - 1)) ∧
    F = ((Finset.univ.biUnion S : Finset ℕ) : Set ℕ)}
  finite_mem' := by rintro _ ⟨_, _, _, -, -, -, -, rfl⟩; exact Finset.finite_toSet _
  sUnion_eq_univ' := by
    refine Set.eq_univ_of_forall fun n ↦ ?_
    obtain ⟨i, ⟨hi, hni⟩, -⟩ := mem_decBlock_exists n
    exact ⟨(decBlock i : Set ℕ), ⟨0, fun _ ↦ i, fun _ ↦ decBlock i, hi, Fin.elim0, rfl,
      Fin.elim0, by simp⟩, Finset.mem_coe.2 hni⟩

/-- Membership characterization for `dedCover`. -/
@[simp]
theorem mem_dedCover_iff {F : Set ℕ} :
    F ∈ dedCover ↔ ∃ (m : ℕ) (chain : Fin (m + 1) → ℕ) (S : Fin (m + 1) → Finset ℕ),
      1 ≤ chain 0 ∧ (∀ r : Fin m, 2 * chain r.castSucc ≤ chain r.succ) ∧
      S 0 = decBlock (chain 0) ∧
      (∀ r : Fin m,
        S r.succ ⊆ decBlock (chain r.succ) ∧ (S r.succ).card = 10 ^ (chain r.succ - 1)) ∧
      F = ((Finset.univ.biUnion S : Finset ℕ) : Set ℕ) :=
  Iff.rfl

private lemma chain_strictMono_and_pos {m : ℕ} {chain : Fin (m + 1) → ℕ}
    (h0 : 1 ≤ chain 0) (hstep : ∀ r : Fin m, 2 * chain r.castSucc ≤ chain r.succ) :
    StrictMono chain ∧ ∀ r : Fin (m + 1), 1 ≤ chain r := by
  have hpos : ∀ k : ℕ, (hk : k < m + 1) → 1 ≤ chain ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk; have := ih (by omega); have h2 := hstep ⟨k, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2; omega
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun r ↦ ?_, fun r ↦ hpos r.1 r.2⟩
  have hr := hpos r.1 (by omega); have hs := hstep r
  rw [show (⟨r.1, by omega⟩ : Fin (m + 1)) = r.castSucc from Fin.ext rfl] at hr
  change chain r.castSucc < chain r.succ; omega

/-- Every member of `dedCover` belongs to `decCover`. -/
theorem dedCover_subset_decCover : (dedCover : Set (Set ℕ)) ⊆ decCover := by
  classical
  rintro _ ⟨m, chain, S, h0, hstep, hS0, hSsucc, rfl⟩
  obtain ⟨hmono, -⟩ := chain_strictMono_and_pos h0 hstep
  let J : Finset ℕ := (Finset.univ : Finset (Fin m)).image fun r ↦ chain r.succ
  let S_fn (j : ℕ) : Finset ℕ := if hj : ∃ r : Fin m, chain r.succ = j then S hj.choose.succ else ∅
  have hpick (r : Fin m) : S_fn (chain r.succ) = S r.succ := by
    have hex : ∃ r' : Fin m, chain r'.succ = chain r.succ := ⟨r, rfl⟩
    simp only [S_fn, hex, ↓reduceDIte, Fin.succ_injective _ (hmono.injective hex.choose_spec)]
  refine mem_decCover_iff.2 ⟨chain 0, h0, J, fun j hj ↦ by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hj
      have := hmono.monotone (Fin.zero_le r.castSucc); have := hstep r; omega,
    S_fn, fun j hj ↦ by obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hj; rw [hpick r]; exact hSsucc r,
    ?_⟩
  congr 1; ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  refine ⟨fun ⟨r, hnr⟩ ↦ ?_, fun h ↦ h.elim (fun hn0 ↦ ⟨0, hS0.symm ▸ hn0⟩) fun ⟨j, hj, hnj⟩ ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact Or.inl (hS0 ▸ hnr)
    · exact Or.inr ⟨chain r'.succ, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        by rwa [hpick r']⟩
  · obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 hj; exact ⟨r'.succ, by rwa [hpick r'] at hnj⟩

private lemma decBlock_mem_dedCover {i : ℕ} (hi : 1 ≤ i) : (decBlock i : Set ℕ) ∈ dedCover :=
  mem_dedCover_iff.2 ⟨0, fun _ ↦ i, fun _ ↦ decBlock i, hi, Fin.elim0, rfl, Fin.elim0, by simp⟩

/-- `dedCover` is not directed: `decBlock 1` and `decBlock 2` belong to `dedCover`, yet no member
of `dedCover` contains their union. -/
theorem not_directed_dedCover :
    ¬ ∀ ⦃D : Set ℕ⦄, D ∈ dedCover → ∀ ⦃B : Set ℕ⦄, B ∈ dedCover →
      ∃ C ∈ dedCover, D ∪ B ⊆ C := fun hdir ↦
  let ⟨_, hC, hsub⟩ :=
    hdir (decBlock_mem_dedCover le_rfl) (decBlock_mem_dedCover (by omega : 1 ≤ 2))
  not_decCover_superset_one_two (dedCover_subset_decCover hC) (Set.subset_union_left.trans hsub)
    (Set.subset_union_right.trans hsub)

private lemma dedCover_concat_tail {mD : ℕ} {chD : Fin (mD + 1) → ℕ} {SD : Fin (mD + 1) → Finset ℕ}
    (h0D : 1 ≤ chD 0) (hstepD : ∀ r : Fin mD, 2 * chD r.castSucc ≤ chD r.succ)
    (hSD0 : SD 0 = decBlock (chD 0))
    (hSDsucc : ∀ r : Fin mD,
      SD r.succ ⊆ decBlock (chD r.succ) ∧ (SD r.succ).card = 10 ^ (chD r.succ - 1))
    {L : ℕ} (chT : Fin (L + 1) → ℕ) (ST : Fin (L + 1) → Finset ℕ)
    (hlink : 2 * chD (Fin.last mD) ≤ chT 0) (hstepT : ∀ r : Fin L, 2 * chT r.castSucc ≤ chT r.succ)
    (hST : ∀ r : Fin (L + 1), ST r ⊆ decBlock (chT r) ∧ (ST r).card = 10 ^ (chT r - 1)) :
    ∃ C ∈ dedCover, ((Finset.univ.biUnion SD ∪ Finset.univ.biUnion ST : Finset ℕ) : Set ℕ) ⊆ C := by
  let chC (r : Fin (mD + 1 + L + 1)) : ℕ :=
    if h : r.1 ≤ mD then chD ⟨r.1, by omega⟩ else chT ⟨r.1 - (mD + 1), by omega⟩
  let SC (r : Fin (mD + 1 + L + 1)) : Finset ℕ :=
    if h : r.1 ≤ mD then SD ⟨r.1, by omega⟩ else ST ⟨r.1 - (mD + 1), by omega⟩
  refine ⟨(Finset.univ.biUnion SC : Set ℕ), mem_dedCover_iff.2 ⟨mD + 1 + L, chC, SC,
    by simp [chC, h0D], fun r ↦ ?_, by simp [SC, chC, hSD0], fun r ↦ ?_, rfl⟩,
    Finset.coe_subset.2 (Finset.union_subset (fun n hn ↦ ?_) (fun n hn ↦ ?_))⟩
  · simp only [chC, Fin.val_castSucc, Fin.val_succ]
    by_cases hr1 : r.1 < mD
    · simp only [show r.1 ≤ mD by omega, show r.1 + 1 ≤ mD by omega, ↓reduceDIte]
      exact hstepD ⟨r.1, hr1⟩
    · by_cases hr2 : r.1 = mD
      · simp only [show r.1 ≤ mD by omega, show ¬ r.1 + 1 ≤ mD by omega, ↓reduceDIte]
        rw [show (⟨r.1, by omega⟩ : Fin (mD + 1)) = Fin.last mD from Fin.ext hr2,
          show (⟨r.1 + 1 - (mD + 1), by omega⟩ : Fin (L + 1)) = 0 from Fin.ext (by dsimp; omega)]
        exact hlink
      · simp only [show ¬ r.1 ≤ mD by omega, show ¬ r.1 + 1 ≤ mD by omega, ↓reduceDIte]
        rw [show (⟨r.1 + 1 - (mD + 1), by omega⟩ : Fin (L + 1)) =
          (⟨r.1 - (mD + 1), by omega⟩ : Fin L).succ from Fin.ext (by dsimp; omega)]
        exact hstepT ⟨r.1 - (mD + 1), by omega⟩
  · simp only [SC, chC, Fin.val_succ]; split_ifs with hr1
    · exact hSDsucc ⟨r.1, by omega⟩
    · exact hST ⟨r.1 + 1 - (mD + 1), by omega⟩
  · obtain ⟨r, -, hnr⟩ := Finset.mem_biUnion.1 hn
    exact Finset.mem_biUnion.2 ⟨⟨r.1, by omega⟩, Finset.mem_univ _,
      by simp [SC, Nat.lt_succ_iff.1 r.2, hnr]⟩
  · obtain ⟨r, -, hnr⟩ := Finset.mem_biUnion.1 hn
    refine Finset.mem_biUnion.2 ⟨⟨mD + 1 + r.1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only [SC]; rw [dite_eq_right (by omega : ¬ mD + 1 + r.1 ≤ mD)]
    simpa [show (⟨mD + 1 + r.1 - (mD + 1), by omega⟩ : Fin (L + 1)) = r from
      Fin.ext (by dsimp; omega)] using hnr

/-- `dedCover` belongs to the `(0, 1 / 9)`-class of directedness. -/
theorem inDirectednessClass_dedCover : InDirectednessClass 0 (1 / 9) dedCover := by
  classical
  rw [inDirectednessClass_def]; intro D hD hDne
  obtain ⟨mD, chD, SD, h0D, hstepD, hSD0, hSDsucc, rfl⟩ := mem_dedCover_iff.1 hD
  let Dfin := Finset.univ.biUnion SD
  have hDfin_eq : (dedCover.finite_of_mem hD).toFinset = Dfin := toFinset_coe_eq dedCover hD
  have hDfin_ne : Dfin.Nonempty := hDfin_eq ▸ (Set.Finite.toFinset_nonempty _).2 hDne
  let k : ℕ := 2 * chD (Fin.last mD)
  refine ⟨10 ^ k, fun B hB ↦ ?_⟩
  obtain ⟨hBne, F, hF, rfl⟩ := mem_tailFamily_iff.1 hB
  obtain ⟨mB, chB, SB, h0B, hstepB, hSB0, hSBsucc, hFeq⟩ := mem_dedCover_iff.1 hF
  obtain ⟨-, hposB⟩ := chain_strictMono_and_pos h0B hstepB
  let Ffin := Finset.univ.biUnion SB
  have hFfin_eq : (dedCover.finite_of_mem hF).toFinset = Ffin := by ext n; simp [hFeq, Ffin]
  rw [hFfin_eq] at hBne ⊢; let B₀ := Ffin.filter (10 ^ k + 1 ≤ ·)
  change ∃ ℰD ℰB, CoversByWeight (1 - 0) _ ℰD ∧ CoversByWeight (1 / 9) B₀ ℰB ∧ _
  have hSB_sub (r : Fin (mB + 1)) : SB r ⊆ decBlock (chB r) := by
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact hSB0.le
    · exact (hSBsucc r').1
  have hblock_gt_k {r : Fin (mB + 1)} {n : ℕ} (hnr : n ∈ SB r) (hnN : 10 ^ k + 1 ≤ n) :
      k + 1 ≤ chB r :=
    block_gt_of_mem_decBlock_tail (hposB r) (hSB_sub r hnr) hnN
  by_cases h0_gt : k + 1 ≤ chB 0
  · refine ⟨{Dfin}, _, by rw [hDfin_eq, sub_zero]; exact coversByWeight_one_singleton hDfin_ne,
      coversByWeight_one_ninth_tail (iB := chB 0) hBne
        (by have := (chain_strictMono_and_pos h0D hstepD).2 (Fin.last mD); omega), ?_⟩
    rintro D' hD' B' ⟨-, T, hT_sub, hT_card, rfl⟩; rw [Set.mem_singleton_iff.1 hD']
    let ST (r : Fin (mB + 1)) : Finset ℕ := if r = 0 then T else SB r
    obtain ⟨C, hC, hCsub⟩ := dedCover_concat_tail h0D hstepD hSD0 hSDsucc chB ST (by omega) hstepB
      fun r ↦ by rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;>
        simp [ST, Fin.succ_ne_zero, hT_sub, hT_card, hSBsucc]
    refine ⟨C, hC, (Finset.coe_subset.2 (Finset.union_subset Finset.subset_union_left
      (Finset.union_subset ?_ fun n hn ↦ Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨0, Finset.mem_univ _, by simp [ST, (Finset.mem_inter.1 hn).2]⟩)))).trans hCsub⟩
    intro n hn; obtain ⟨hnB₀, hn0⟩ := Finset.mem_sdiff.1 hn
    obtain ⟨r, -, hnr⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hnB₀).1
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact (hn0 (hSB0 ▸ hnr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨r'.succ, Finset.mem_univ _, by simp [ST, Fin.succ_ne_zero r', hnr]⟩)
  · obtain ⟨b, hbB₀⟩ := hBne
    obtain ⟨rb, -, hbrb⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hbB₀).1
    let S_idx := Finset.univ.filter fun r : Fin (mB + 1) ↦ k + 1 ≤ chB r
    have hS_idx_ne : S_idx.Nonempty := ⟨rb, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hblock_gt_k hbrb (Finset.mem_filter.1 hbB₀).2⟩⟩
    let r₀ : Fin (mB + 1) := S_idx.min' hS_idx_ne
    have hr₀_ge : k + 1 ≤ chB r₀ := (Finset.mem_filter.1 (Finset.min'_mem S_idx hS_idx_ne)).2
    have hr₀_ne : r₀ ≠ 0 := fun h ↦ h0_gt (h ▸ hr₀_ge)
    refine ⟨{Dfin}, {B₀}, by rw [hDfin_eq, sub_zero]; exact coversByWeight_one_singleton hDfin_ne,
      (coversByWeight_one_singleton ⟨b, hbB₀⟩).anti_alpha (by norm_num), fun D' hD' B' hB' ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hD', Set.mem_singleton_iff.1 hB']
    obtain ⟨C, hC, hCsub⟩ := dedCover_concat_tail h0D hstepD hSD0 hSDsucc
      (fun j : Fin (mB - r₀.1 + 1) ↦ chB ⟨r₀.1 + j.1, by omega⟩)
      (fun j : Fin (mB - r₀.1 + 1) ↦ SB ⟨r₀.1 + j.1, by omega⟩)
      (by have : chB ⟨r₀.1 + (0 : Fin (mB - r₀.1 + 1)).1, by omega⟩ = chB r₀ :=
            congrArg chB (Fin.ext (Nat.add_zero r₀.1))
          omega)
      (fun j ↦ by
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [show (⟨r₀.1 + (j.1 + 1), by omega⟩ : Fin (mB + 1)) =
          (⟨r₀.1 + j.1, by omega⟩ : Fin mB).succ from Fin.ext (by dsimp; omega)]
        exact hstepB ⟨r₀.1 + j.1, by omega⟩)
      fun j ↦ by
        have := Nat.add_pos_left (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr₀_ne)) j.1
        simp only [show (⟨r₀.1 + j.1, by omega⟩ : Fin (mB + 1)) =
          (⟨r₀.1 + j.1 - 1, by omega⟩ : Fin mB).succ from Fin.ext (by dsimp; omega)]
        exact hSBsucc _
    refine ⟨C, hC, (Finset.coe_subset.2 (Finset.union_subset Finset.subset_union_left
      fun n hn ↦ ?_)).trans hCsub⟩
    obtain ⟨hnF, hnN⟩ := Finset.mem_filter.1 hn; obtain ⟨r, -, hnr⟩ := Finset.mem_biUnion.1 hnF
    have hr_ge : r₀ ≤ r := by
      by_contra! hr_lt; exact absurd (Finset.min'_le S_idx r (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hblock_gt_k hnr hnN⟩)) (not_le.2 hr_lt)
    refine Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨⟨r.1 - r₀.1, by omega⟩, Finset.mem_univ _, ?_⟩)
    simpa [show (⟨r₀.1 + (⟨r.1 - r₀.1, by omega⟩ : Fin (mB - r₀.1 + 1)).1, by omega⟩ :
      Fin (mB + 1)) = r from Fin.ext (by dsimp; omega)] using hnr

/-- Every equinormed subset `A ⊆ CombFin dedCover` has an equinormed difference set `A - A`. -/
theorem isEquinormed_sub_dedCover {A : Set (CombFin dedCover)}
    (hA : Seminorm.IsEquinormed (combFinSeminorm dedCover) A) :
    Seminorm.IsEquinormed (combFinSeminorm dedCover) (A - A) :=
  isEquinormed_sub_of_inDirectednessClass_zero_pos (by norm_num) inDirectednessClass_dedCover hA

/-- Sequence `dedSpreadSeq c` (`c ≥ 1`) assigning `1 / ((c : ℝ) * (decBlock j).card)` to every
coordinate in `decBlock j` for `c ≤ j < 2 * c` and `0` elsewhere. -/
noncomputable def dedSpreadSeq (c : ℕ) (n : ℕ) : ℝ := by
  classical
  exact if ∃ j : ℕ, c ≤ j ∧ j < 2 * c ∧ n ∈ decBlock j then
    1 / ((c : ℝ) * ((decBlock (mem_decBlock_exists n).choose).card : ℝ))
  else 0

private lemma dedSpreadSeq_support (c : ℕ) :
    ∀ n ∉ (Finset.Ico c (2 * c)).biUnion decBlock, dedSpreadSeq c n = 0 := fun _ hn ↦ by
  classical dsimp only [dedSpreadSeq]
  exact ite_eq_right fun ⟨j, hj1, hj2, hnj⟩ ↦
    hn (Finset.mem_biUnion.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hj2⟩, hnj⟩)

private lemma sum_decBlock_dedSpreadSeq {c j : ℕ} (hc : 1 ≤ c) (hj1 : 1 ≤ j) :
    ∑ n ∈ decBlock j, |dedSpreadSeq c n| = if c ≤ j ∧ j < 2 * c then 1 / (c : ℝ) else 0 := by
  classical
  have hcard_pos : (0 : ℝ) < ((decBlock j).card : ℝ) := by
    have := ten_pow_le_card_decBlock j; have := Nat.one_le_pow (j - 1) 10 (by omega)
    exact Nat.cast_pos.2 (by omega)
  by_cases hj : c ≤ j ∧ j < 2 * c
  · rw [ite_eq_left hj]
    have hcongr : ∑ n ∈ decBlock j, |dedSpreadSeq c n| =
        ∑ _n ∈ decBlock j, (1 / ((c : ℝ) * ((decBlock j).card : ℝ))) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have huniq : (mem_decBlock_exists n).choose = j :=
          ((mem_decBlock_exists n).choose_spec.2 j ⟨hj1, hn⟩).symm
        dsimp only [dedSpreadSeq]
        rw [ite_eq_left ⟨j, hj.1, hj.2, hn⟩, huniq, abs_of_nonneg (by positivity)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 (by omega)
    field_simp [hcpos.ne', hcard_pos.ne']
  · rw [ite_eq_right hj]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hno : ¬ ∃ j' : ℕ, c ≤ j' ∧ j' < 2 * c ∧ n ∈ decBlock j' := fun ⟨j', hj'1, hj'2, hnj'⟩ ↦ by
      have heq := (mem_decBlock_exists n).unique ⟨by omega, hnj'⟩ ⟨hj1, hn⟩
      exact hj ⟨heq ▸ hj'1, heq ▸ hj'2⟩
    dsimp only [dedSpreadSeq]; rw [ite_eq_right hno, abs_zero]

/-- For every `1 ≤ c`, the `ℓ¹`-sum of `dedSpreadSeq c` equals `1`. -/
theorem tsum_norm_dedSpreadSeq {c : ℕ} (hc : 1 ≤ c) : ∑' n : ℕ, ‖dedSpreadSeq c n‖ = 1 := by
  classical
  rw [tsum_eq_sum (s := (Finset.Ico c (2 * c)).biUnion decBlock)
    fun n hn ↦ by simp [dedSpreadSeq_support c n hn]]
  simp_rw [Real.norm_eq_abs]
  rw [Finset.sum_biUnion fun j₁ hj₁ j₂ hj₂ ↦ disjoint_decBlock
    (by have := (Finset.mem_Ico.1 hj₁).1; omega) (by have := (Finset.mem_Ico.1 hj₂).1; omega),
    Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      rw [sum_decBlock_dedSpreadSeq hc (by omega), ite_eq_left ⟨hj1, hj2⟩],
    Finset.sum_const, Nat.card_Ico, show 2 * c - c = c by omega, nsmul_eq_mul]
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 (by omega); field_simp [hcpos.ne']

/-- For every `1 ≤ c`, `combNorm dedCover (dedSpreadSeq c) = 1 / c`. -/
theorem combNorm_dedCover_dedSpreadSeq {c : ℕ} (hc : 1 ≤ c) :
    combNorm dedCover (dedSpreadSeq c) = 1 / (c : ℝ) := by
  classical
  let x : CombFin dedCover := ⟨dedSpreadSeq c,
    memCombFin_of_support_subset_finset dedCover _ (dedSpreadSeq_support c)⟩
  refine le_antisymm ?_ ?_
  · change ‖x‖ ≤ 1 / (c : ℝ)
    refine norm_le_of_forall_finset_sum_le dedCover (by positivity) fun F ↦ ?_
    obtain ⟨m, chain, S, h0, hstep, hS0, hSsucc, hFeq⟩ := mem_dedCover_iff.1 F.2
    obtain ⟨hmono, hpos⟩ := chain_strictMono_and_pos h0 hstep
    have hSsub (r : Fin (m + 1)) : S r ⊆ decBlock (chain r) := by
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact hS0.le
      · exact (hSsucc r').1
    rw [show (dedCover.finite_of_mem F.2).toFinset = Finset.univ.biUnion S from by
      ext n; simp [hFeq], Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦
        (disjoint_decBlock (hpos r₁) (hpos r₂) (hmono.injective.ne hne)).mono (hSsub r₁) (hSsub r₂)]
    have hzero_of (r : Fin (m + 1)) (hnot : ¬ (c ≤ chain r ∧ chain r < 2 * c)) :
        ∑ n ∈ S r, |x n| = 0 := Finset.sum_eq_zero fun n hn ↦ by
      have hno : ¬ ∃ j : ℕ, c ≤ j ∧ j < 2 * c ∧ n ∈ decBlock j := fun ⟨j, hj1, hj2, hnj⟩ ↦ by
        have heq := (mem_decBlock_exists n).unique ⟨by omega, hnj⟩ ⟨hpos r, hSsub r hn⟩
        exact hnot ⟨heq ▸ hj1, heq ▸ hj2⟩
      change |dedSpreadSeq c n| = 0; dsimp only [dedSpreadSeq]; rw [ite_eq_right hno, abs_zero]
    by_cases hhit : ∃ r : Fin (m + 1), c ≤ chain r ∧ chain r < 2 * c
    · let R_idx := Finset.univ.filter fun r : Fin (m + 1) ↦ c ≤ chain r ∧ chain r < 2 * c
      have hR_idx_ne : R_idx.Nonempty :=
        ⟨hhit.choose, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhit.choose_spec⟩⟩
      let r₀ := R_idx.min' hR_idx_ne
      have hr₀_spec : c ≤ chain r₀ ∧ chain r₀ < 2 * c :=
        (Finset.mem_filter.1 (Finset.min'_mem R_idx hR_idx_ne)).2
      rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ hzero_of r fun ⟨h1, h2⟩ ↦ by
          have hlt := lt_of_le_of_ne
            (Finset.min'_le R_idx r (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)) hne.symm
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · exact absurd hlt (Fin.not_lt_zero _)
          · have hlt' : r₀ ≤ r'.castSucc := Fin.le_def.2 (Nat.lt_succ_iff.1 hlt)
            have := hmono.monotone hlt'; have := hstep r'; omega)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hSsub r₀) fun _ _ _ ↦ abs_nonneg _).trans_eq
        (by change ∑ n ∈ decBlock (chain r₀), |dedSpreadSeq c n| = 1 / (c : ℝ)
            rw [sum_decBlock_dedSpreadSeq hc (hpos r₀), ite_eq_left hr₀_spec])
    · simp_rw [fun r ↦ hzero_of r fun hr ↦ hhit ⟨r, hr⟩]; simp
  · have hsum : ∑ n ∈ decBlock c, |x n| = 1 / (c : ℝ) := by
      change ∑ n ∈ decBlock c, |dedSpreadSeq c n| = 1 / (c : ℝ)
      rw [sum_decBlock_dedSpreadSeq hc hc, ite_eq_left ⟨le_rfl, by omega⟩]
    exact hsum ▸ finset_sum_abs_le_norm dedCover (decBlock_mem_dedCover hc) x

/-- `CombFin dedCover` is not norm-equivalent to `ℓ¹`: for every constant `κ > 0`, there exists
`x ∈ ℓ¹` such that `‖l1ToCombFinCLM dedCover x‖ < κ * ‖x‖`. -/
theorem not_l1_norm_equiv_dedCover :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, κ * ‖x‖ ≤ ‖l1ToCombFinCLM dedCover x‖ := by
  rintro ⟨κ, hκ, hbound⟩; obtain ⟨c, hc_gt⟩ := exists_nat_gt (1 / κ)
  have hc1 : 1 ≤ c := by
    by_contra hc0; have hc_eq : c = 0 := by omega
    rw [hc_eq] at hc_gt; linarith [one_div_pos.2 hκ]
  let xLp : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨dedSpreadSeq c, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).2 <| by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using summable_of_ne_finset_zero
        (s := (Finset.Ico c (2 * c)).biUnion decBlock) fun n hn ↦ by
          simp [dedSpreadSeq_support c n hn]⟩
  have hnorm_xLp : ‖xLp‖ = 1 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] using
      tsum_norm_dedSpreadSeq hc1
  have h1' := hbound xLp
  rw [hnorm_xLp, mul_one, CombFin.norm_def,
    show ⇑(l1ToCombFinCLM dedCover xLp) = dedSpreadSeq c from
      funext (l1ToCombFinCLM_apply dedCover xLp), combNorm_dedCover_dedSpreadSeq hc1] at h1'
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 (by omega)
  have hlt : 1 / (c : ℝ) < κ := (div_lt_iff₀ hc_pos).2 (by nlinarith [(div_lt_iff₀ hκ).1 hc_gt])
  linarith

end DecimalExamples

end Papers.arxiv_2610_09810
