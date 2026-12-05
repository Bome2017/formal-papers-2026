module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chun Zhang, Siu-Ming Tam, Luis
   Sanguiao-Sande, Wesley Yung, Anders Holmberg, "On design-unbiased algorithmic Machine
   Learning", arXiv:2606.28795 (v1), https://arxiv.org/abs/2606.28795v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28795.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SRS-SRS Designs, Sample-Mean Unbiasedness, and kNN Toy Example

This module formalizes simple random sampling without replacement (`srsSrsPQDesign`),
out-of-sample `p`-unbiasedness of the sample mean (`srs_sampleMean_isPUnbiased`), and the exact
finite-population bias calculations of Example 2 and Appendix B in Zhang, Tam, Sanguiao-Sande,
Yung, and Holmberg (`arXiv:2606.28795v1`).

## Main declarations

- `Papers.arxiv_2606_28795.srsSampleProb`, `Papers.arxiv_2606_28795.srsSubsampleProb`,
  `Papers.arxiv_2606_28795.srsSrsPQDesign`: Two-stage SRS-SRS `pq`-sampling design.
- `Papers.arxiv_2606_28795.popMean`, `Papers.arxiv_2606_28795.predPopMeanEst`,
  `Papers.arxiv_2606_28795.outOfSampleMean`: Population mean and out-of-sample mean estimators.
- `Papers.arxiv_2606_28795.srs_sampleMean_isPUnbiased`,
  `Papers.arxiv_2606_28795.srsSrs_sampleMean_isPUnbiased`: `p`-unbiasedness of the sample mean
  under SRSWOR (`designUnbiasML.tex:253`).
- `Papers.arxiv_2606_28795.toyX`, `Papers.arxiv_2606_28795.toyY`,
  `Papers.arxiv_2606_28795.toyKNN1`, `Papers.arxiv_2606_28795.tieBrokenKNN1`,
  `Papers.arxiv_2606_28795.toyKNN1_eq_tieBrokenKNN1`: Example 2 population and 1NN predictor.
- `Papers.arxiv_2606_28795.toyExample_bias_sampleKNN`,
  `Papers.arxiv_2606_28795.toyExample_bias_srbKNN`,
  `Papers.arxiv_2606_28795.toyExample_bias_residTunedSRBKNN`,
  `Papers.arxiv_2606_28795.toyExample_bias_residTunedSRBKNN_equal_split`,
  `Papers.arxiv_2606_28795.toyExample_bias_oobTunedSRBKNN`: Exact biases of the four kNN-based
  predictors in Example 2 and Appendix B.

## Source correspondence

- `designUnbiasML.tex` (`arXiv:2606.28795v1`), Section 3.1 (lines
  222–264) and Appendix B (lines 640–707).

## Formalization Notes

- In Example 2 (lines 258–260), the leading factor `(N - 1)⁻¹` should be `N⁻¹` and the equal-split
  residual-tuned bias is `(2 - N) / (2 N (N - 1))`, matching Appendix B (lines 644–682). See
  `Papers/arxiv_2606_28795/ErrataExamples.lean` and `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2606_28795

/-! ### 1. Simple random sampling without replacement (SRS-SRS) -/

/-- First-stage SRSWOR sampling probability `p(s)` of size `n` on `U`. -/
@[expose] noncomputable def srsSampleProb (U : Type*) [Fintype U] (n : ℕ)
    (s : Finset U) : ℝ :=
  if #s = n then (1 : ℝ) / ((Fintype.card U).choose n : ℝ) else 0

/-- Definitional unfolding of `srsSampleProb`. -/
theorem srsSampleProb_def (U : Type*) [Fintype U] (n : ℕ) (s : Finset U) :
    srsSampleProb U n s = if #s = n then (1 : ℝ) / ((Fintype.card U).choose n : ℝ) else 0 := rfl

/-- Second-stage SRSWOR conditional probability `q(s₁ | s)` of size `n₁` from `s`. -/
@[expose] noncomputable def srsSubsampleProb (U : Type*) [DecidableEq U] (n₁ : ℕ)
    (s s₁ : Finset U) : ℝ :=
  if s₁ ⊆ s ∧ #s₁ = n₁ then (1 : ℝ) / ((#s).choose n₁ : ℝ) else 0

/-- Definitional unfolding of `srsSubsampleProb`. -/
theorem srsSubsampleProb_def (U : Type*) [DecidableEq U] (n₁ : ℕ) (s s₁ : Finset U) :
    srsSubsampleProb U n₁ s s₁ =
      if s₁ ⊆ s ∧ #s₁ = n₁ then (1 : ℝ) / ((#s).choose n₁ : ℝ) else 0 := rfl

private lemma nat_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma nat_mul_choose_sub_one_eq {N n : ℕ} (hN : 1 ≤ N) :
    N * (N - 1).choose n = (N - n) * N.choose n := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) n
  rw [Nat.sub_add_cancel hN] at h1
  have h2 := Nat.choose_succ_right_eq N n
  linarith

private lemma choose_ratio_one {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 1).choose (n - 1) : ℝ)) = (n : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have hcast : (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) = (n : ℝ) * (N.choose n : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hn] at h
      linarith : N * (N - 1).choose (n - 1) = n * N.choose n)
  field_simp [hN_ne, hch_ne]; linarith

private lemma choose_ratio_compl {N n : ℕ} (hN : 1 ≤ N) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 1).choose n : ℝ)) = ((N - n : ℕ) : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have hcast : (N : ℝ) * ((N - 1).choose n : ℝ) = ((N - n : ℕ) : ℝ) * (N.choose n : ℝ) := by
    exact_mod_cast nat_mul_choose_sub_one_eq (n := n) hN
  field_simp [hN_ne, hch_ne]; linarith

private lemma choose_ratio_two_mem {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 2).choose (n - 2) : ℝ)) =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
  have h2 := Nat.add_one_mul_choose_eq (N - 2) (n - 2)
  have hs1 : N - 2 + 1 = N - 1 := by omega
  have hs2 : n - 2 + 1 = n - 1 := by omega
  rw [hs1, hs2] at h2
  have hnat : N * (N - 1) * (N - 2).choose (n - 2) = n * (n - 1) * N.choose n := by nlinarith
  have hcast : ((N * (N - 1) * (N - 2).choose (n - 2) : ℕ) : ℝ) =
      ((n * (n - 1) * N.choose n : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hch_ne]; linarith

private lemma choose_ratio_two_mixed {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 2).choose (n - 1) : ℝ)) =
      (((N - n : ℕ) : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hn] at h1
  have h2 := nat_mul_choose_sub_one_eq (N := N - 1) (n := n - 1) (by omega)
  have hs0 : N - 1 - 1 = N - 2 := by omega
  have hs1 : N - 1 - (n - 1) = N - n := by omega
  rw [hs0, hs1] at h2
  have hnat : N * (N - 1) * (N - 2).choose (n - 1) = (N - n) * n * N.choose n := by nlinarith
  have hcast : ((N * (N - 1) * (N - 2).choose (n - 1) : ℕ) : ℝ) =
      (((N - n) * n * N.choose n : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
  field_simp [hN_ne, nat_sub_one_ne_zero hN, hch_ne]; linarith

private lemma sum_srsSampleProb_mul {U : Type*} [Fintype U]
    (n : ℕ) (g : Finset U → ℝ) :
    ∑ s : Finset U, srsSampleProb U n s * g s =
      ((Fintype.card U).choose n : ℝ)⁻¹ *
        ∑ s ∈ (Finset.univ : Finset U).powersetCard n, g s := by
  classical
  have hrew : ∀ s : Finset U, srsSampleProb U n s * g s =
      if s ∈ (Finset.univ : Finset U).powersetCard n then
        ((Fintype.card U).choose n : ℝ)⁻¹ * g s
      else 0 := fun s ↦ by
    simp only [srsSampleProb_def, mem_powersetCard, subset_univ, true_and, one_div]
    split_ifs <;> simp
  simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

private lemma sum_srsSubsampleProb_mul {U : Type*} [DecidableEq U]
    (n₁ : ℕ) (s : Finset U) (h : Finset U → ℝ) :
    ∑ s₁ ∈ s.powerset, srsSubsampleProb U n₁ s s₁ * h s₁ =
      ((#s).choose n₁ : ℝ)⁻¹ * ∑ s₁ ∈ s.powersetCard n₁, h s₁ := by
  have hrew : ∀ s₁ ∈ s.powerset, srsSubsampleProb U n₁ s s₁ * h s₁ =
      if s₁ ∈ s.powersetCard n₁ then ((#s).choose n₁ : ℝ)⁻¹ * h s₁ else 0 := fun s₁ hs₁ ↦ by
    simp only [srsSubsampleProb_def, mem_powersetCard, Finset.mem_powerset.mp hs₁, true_and,
      one_div]
    split_ifs <;> simp
  have hinter : s.powerset ∩ s.powersetCard n₁ = s.powersetCard n₁ := by
    ext x; simp only [mem_inter, mem_powerset, mem_powersetCard, and_iff_right_iff_imp]; exact (·.1)
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite_mem, hinter, Finset.mul_sum]

private lemma card_powersetCard_filter_mem {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn1 : 1 ≤ n) (i : U) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s)) =
      (Fintype.card U - 1).choose (n - 1) := by
  have hf : ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s) =
      ((Finset.univ : Finset U).powersetCard n).filter ({i} ⊆ ·) := by
    ext s; simp [Finset.singleton_subset_iff]
  rw [hf, Finset.card_filter_powersetCard_subset {i} Finset.univ n (Finset.subset_univ _)
    (by simpa using hn1), Finset.card_singleton, Finset.card_univ]

private lemma card_powersetCard_filter_not_mem {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (i : U) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∉ s)) =
      (Fintype.card U - 1).choose n := by
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset U).powersetCard n) (p := fun s ↦ i ∈ s)
  rw [card_powersetCard_filter_mem hn1 i, Finset.card_powersetCard, Finset.card_univ] at hs
  have h := Nat.choose_succ_succ (Fintype.card U - 1) (n - 1)
  simp only [Nat.succ_eq_add_one] at h
  rw [Nat.sub_add_cancel (hn1.trans hnN), Nat.sub_add_cancel hn1] at h; omega

private lemma card_powersetCard_filter_mem_mem {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn2 : 2 ≤ n) {i j : U} (hij : i ≠ j) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s ∧ j ∈ s)) =
      (Fintype.card U - 2).choose (n - 2) := by
  have hf : ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s ∧ j ∈ s) =
      ((Finset.univ : Finset U).powersetCard n).filter ({i, j} ⊆ ·) := by
    ext s; simp [Finset.insert_subset_iff]
  have hpair : #{i, j} ≤ n := by rw [Finset.card_pair hij]; exact hn2
  rw [hf, Finset.card_filter_powersetCard_subset {i, j} Finset.univ n (Finset.subset_univ _) hpair,
    Finset.card_pair hij, Finset.card_univ]

private lemma card_powersetCard_filter_mem_not_mem {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s ∧ j ∉ s)) =
      (Fintype.card U - 2).choose (n - 1) := by
  by_cases hn2 : 2 ≤ n
  · have hs := Finset.card_filter_add_card_filter_not
      (s := ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s)) (p := fun s ↦ j ∈ s)
    have h1 : (((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s)).filter
        (fun s ↦ j ∈ s) =
        ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s ∧ j ∈ s) := by
      ext s; simp [and_assoc]
    have h2 : (((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s)).filter
        (fun s ↦ j ∉ s) =
        ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s ∧ j ∉ s) := by
      ext s; simp [and_assoc]
    rw [h1, h2, card_powersetCard_filter_mem_mem hn2 hij, card_powersetCard_filter_mem hn1 i] at hs
    have h := Nat.choose_succ_succ (Fintype.card U - 2) (n - 2)
    simp only [Nat.succ_eq_add_one] at h
    have hs1 : Fintype.card U - 2 + 1 = Fintype.card U - 1 := by omega
    have hs2 : n - 2 + 1 = n - 1 := by omega
    rw [hs1, hs2] at h; omega
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hf : ((Finset.univ : Finset U).powersetCard 1).filter (fun s ↦ i ∈ s ∧ j ∉ s) = {{i}} := by
      ext s; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
      refine ⟨fun ⟨hc, hi, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.card_singleton i,
        Finset.mem_singleton_self i, by simp [hij.symm]⟩⟩
      rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩; simp only [mem_singleton] at hi; subst hi; rfl
    rw [hf, Finset.card_singleton]; simp

/-- The two-stage SRS-SRS `pq`-sampling design with first-stage sample size `n` and second-stage
training-set size `n₁` (`1 ≤ n₁ < n < Fintype.card U`). -/
@[expose] noncomputable def srsSrsPQDesign (U : Type*) [Fintype U] [DecidableEq U]
    (n n₁ : ℕ) (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) : PQDesign U where
  p := srsSampleProb U n
  q := srsSubsampleProb U n₁
  p_nonneg s := by rw [srsSampleProb_def]; split_ifs <;> positivity
  sum_p_eq_one := by
    have h1 := sum_srsSampleProb_mul (U := U) n (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul] at h1
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hnN.le).ne')]
  q_nonneg s s₁ := by rw [srsSubsampleProb_def]; split_ifs <;> positivity
  q_eq_zero_of_not_subset s s₁ hnot := by simp [srsSubsampleProb_def, hnot]
  sum_q_eq_one s hp := by
    have hcard : #s = n := by by_contra hne; simp [srsSampleProb_def, hne] at hp
    have h1 := sum_srsSubsampleProb_mul n₁ s (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard] at h1
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]
  pi_pos i := by
    have h1 := sum_srsSampleProb_mul n (fun s ↦ if i ∈ s then (1 : ℝ) else 0)
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
    rw [h1, Finset.sum_const, card_powersetCard_filter_mem (by omega) i, nsmul_eq_mul, mul_one,
      choose_ratio_one (by omega) hnN.le]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  pi_lt_one i := by
    have h1 := sum_srsSampleProb_mul n (fun s ↦ if i ∈ s then (1 : ℝ) else 0)
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
    rw [h1, Finset.sum_const, card_powersetCard_filter_mem (by omega) i, nsmul_eq_mul, mul_one,
      choose_ratio_one (by omega) hnN.le,
      div_lt_one (by exact_mod_cast (by omega : 0 < Fintype.card U))]
    exact_mod_cast hnN
  probOOB_pos i := by
    have hcard_compl : n ≤ #(Finset.univ.erase i) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    obtain ⟨s', hs'sub, hs'card⟩ := Finset.exists_subset_card_eq hcard_compl
    obtain ⟨s₀, hs₀sub, hs₀card⟩ := Finset.exists_subset_card_eq (by omega : n - 1 ≤ #s')
    have hi_not_s₀ : i ∉ s₀ := fun h ↦ (Finset.mem_erase.mp (hs'sub (hs₀sub h))).1 rfl
    let s := insert i s₀
    have hcard_s : #s = n := by rw [Finset.card_insert_of_notMem hi_not_s₀, hs₀card]; omega
    obtain ⟨t₁, ht₁sub, ht₁card⟩ := Finset.exists_subset_card_eq (by omega : n₁ ≤ #s₀)
    have ht₁_sub_s : t₁ ⊆ s := ht₁sub.trans (Finset.subset_insert i s₀)
    have hi_oob : i ∈ s \ t₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i s₀, fun h ↦ hi_not_s₀ (ht₁sub h)⟩
    have hpos : 0 < srsSubsampleProb U n₁ s t₁ * srsSampleProb U n s := by
      simp only [srsSubsampleProb_def, srsSampleProb_def, ht₁_sub_s, ht₁card, and_self, ↓reduceIte,
        hcard_s]
      have h1 : 0 < n.choose n₁ := Nat.choose_pos (by omega)
      have h2 : 0 < (Fintype.card U).choose n := Nat.choose_pos hnN.le
      positivity
    refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun u₁ _ ↦ ?_)
      ⟨s, Finset.mem_univ s, Finset.sum_pos' (fun u₁ _ ↦ ?_)
        ⟨t₁, Finset.mem_powerset.mpr ht₁_sub_s, by simp [hi_oob, hpos]⟩⟩ <;>
      · split_ifs
        · refine mul_nonneg ?_ ?_ <;>
            (simp only [srsSubsampleProb_def, srsSampleProb_def]; split_ifs <;> positivity)
        · exact le_rfl

/-- `p`-component of `srsSrsPQDesign`. -/
@[simp]
theorem srsSrsPQDesign_p (U : Type*) [Fintype U] [DecidableEq U]
    (n n₁ : ℕ) (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) :
    (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN).p = srsSampleProb U n := rfl

/-- `q`-component of `srsSrsPQDesign`. -/
@[simp]
theorem srsSrsPQDesign_q (U : Type*) [Fintype U] [DecidableEq U]
    (n n₁ : ℕ) (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) :
    (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN).q = srsSubsampleProb U n₁ := rfl

/-! ### 2. Population mean and sample-mean `p`-unbiasedness (`designUnbiasML.tex:232–254`) -/

/-- Population mean `P = N⁻¹ ∑_{i ∈ U} y_i` (`designUnbiasML.tex:233`). -/
@[expose] noncomputable def popMean {U : Type*} [Fintype U] (y : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i : U, y i

/-- Definitional unfolding of `popMean`. -/
theorem popMean_def {U : Type*} [Fintype U] (y : U → ℝ) :
    popMean y = (1 / (Fintype.card U : ℝ)) * ∑ i : U, y i := rfl

/-- Generic prediction estimator of the population mean (`designUnbiasML.tex:233`),
`P̂ = N⁻¹ (∑_{i ∈ s} y_i + ∑_{i ∉ s} μ̂_i(s))`. -/
@[expose] noncomputable def predPopMeanEst {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (muHat : U → Finset U → ℝ) (s : Finset U) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * (∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, muHat i s)

/-- Definitional unfolding of `predPopMeanEst`. -/
theorem predPopMeanEst_def {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (muHat : U → Finset U → ℝ) (s : Finset U) :
    predPopMeanEst y muHat s =
      (1 / (Fintype.card U : ℝ)) * (∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, muHat i s) := rfl

/-- Out-of-sample mean `Ȳ_R = (N - #s)⁻¹ ∑_{i ∉ s} y_i`. -/
@[expose] noncomputable def outOfSampleMean {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (s : Finset U) : ℝ :=
  (1 / ((Fintype.card U - #s : ℕ) : ℝ)) * ∑ i ∈ Finset.univ \ s, y i

/-- Definitional unfolding of `outOfSampleMean`. -/
theorem outOfSampleMean_def {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (s : Finset U) :
    outOfSampleMean y s =
      (1 / ((Fintype.card U - #s : ℕ) : ℝ)) * ∑ i ∈ Finset.univ \ s, y i := rfl

/-- Estimation error `P̂ - P` equals `N⁻¹` times the out-of-sample prediction error. -/
theorem predPopMeanEst_sub_popMean {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (muHat : U → Finset U → ℝ) (s : Finset U) :
    predPopMeanEst y muHat s - popMean y =
      (1 / (Fintype.card U : ℝ)) *
        (∑ i ∈ Finset.univ \ s, muHat i s - ∑ i ∈ Finset.univ \ s, y i) := by
  have hsplit : ∑ i : U, y i = ∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, y i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
  rw [predPopMeanEst_def, popMean_def, hsplit]; ring

private lemma srs_expect_sampleTotal {U : Type*} [Fintype U]
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (y : U → ℝ) :
    ((Fintype.card U).choose n : ℝ)⁻¹ *
        ∑ s ∈ (Finset.univ : Finset U).powersetCard n, ∑ i ∈ s, y i =
      ((n : ℝ) / (Fintype.card U : ℝ)) * ∑ i : U, y i := by
  classical
  have h1 : ∑ s ∈ (Finset.univ : Finset U).powersetCard n, ∑ i ∈ s, y i =
      ∑ s ∈ (Finset.univ : Finset U).powersetCard n, ∑ i : U, if i ∈ s then y i else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ i : U, ∑ s ∈ (Finset.univ : Finset U).powersetCard n, (if i ∈ s then y i else 0) =
      ((Fintype.card U - 1).choose (n - 1) : ℝ) * y i := fun i ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_filter_mem hn1 i, nsmul_eq_mul]
  simp_rw [h2, ← Finset.mul_sum, ← mul_assoc, choose_ratio_one hn1 hnN]

/-- Under SRSWOR of size `n` (`0 < n < Fintype.card U`), the sample mean `sampleMean y s` is
`p`-unbiased for the out-of-sample mean `outOfSampleMean y s` (`designUnbiasML.tex:253`). -/
theorem srs_sampleMean_isPUnbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn0 : 0 < n) (hnN : n < Fintype.card U) (y : U → ℝ) :
    ∑ s : Finset U, srsSampleProb U n s * (sampleMean y s - outOfSampleMean y s) = 0 := by
  rw [sum_srsSampleProb_mul]
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : ((Fintype.card U - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((Fintype.card U).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hnN.le).ne'
  have hrew : ∑ s ∈ (Finset.univ : Finset U).powersetCard n,
      (sampleMean y s - outOfSampleMean y s) =
      (1 / (n : ℝ) + 1 / ((Fintype.card U - n : ℕ) : ℝ)) *
        (∑ s ∈ (Finset.univ : Finset U).powersetCard n, ∑ i ∈ s, y i) -
      (((Fintype.card U).choose n : ℝ) / ((Fintype.card U - n : ℕ) : ℝ)) * ∑ i : U, y i := by
    have hterm : ∀ s ∈ (Finset.univ : Finset U).powersetCard n,
        sampleMean y s - outOfSampleMean y s =
          (1 / (n : ℝ) + 1 / ((Fintype.card U - n : ℕ) : ℝ)) * (∑ i ∈ s, y i) -
            (1 / ((Fintype.card U - n : ℕ) : ℝ)) * ∑ i : U, y i := fun s hs ↦ by
      rw [sampleMean_def, outOfSampleMean_def, (Finset.mem_powersetCard.mp hs).2,
        Finset.sum_sdiff_eq_sub (Finset.subset_univ s)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hrew, mul_sub, ← mul_assoc, mul_comm ((Fintype.card U).choose n : ℝ)⁻¹ _, mul_assoc,
    srs_expect_sampleTotal (by omega) hnN.le y]
  field_simp [hN_ne, hn_ne, hNn_ne, hch_ne]; rw [Nat.cast_sub hnN.le]; ring

/-- Under the SRS-SRS `pq`-design, predicting every out-of-sample unit by `sampleMean y s` is
`p`-unbiased (`IsPUnbiased`). -/
theorem srsSrs_sampleMean_isPUnbiased {U X : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (x : U → X) (y : U → ℝ) :
    IsPUnbiased (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN) x y (fun _ s ↦ sampleMean y s) := by
  rw [isPUnbiased_def, PQDesign.expectP_def, PQDesign.expectP_def, srsSrsPQDesign_p]
  have hsub : ∑ s : Finset U, srsSampleProb U n s *
      (∑ i ∈ Finset.univ \ s, sampleMean y s - ∑ i ∈ Finset.univ \ s, y i) = 0 := by
    have hrew : ∀ s : Finset U, srsSampleProb U n s *
        (∑ i ∈ Finset.univ \ s, sampleMean y s - ∑ i ∈ Finset.univ \ s, y i) =
        ((Fintype.card U - n : ℕ) : ℝ) *
          (srsSampleProb U n s * (sampleMean y s - outOfSampleMean y s)) := fun s ↦ by
      rw [srsSampleProb_def]; split_ifs with hcard
      · have hcompl : #(Finset.univ \ s) = Fintype.card U - n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hcard]
        have hNn_ne : ((Fintype.card U - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Finset.sum_const, hcompl, nsmul_eq_mul, outOfSampleMean_def, hcard]; field_simp [hNn_ne]
      · simp
    simp_rw [hrew, ← Finset.mul_sum, srs_sampleMean_isPUnbiased (by omega) hnN y, mul_zero]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsub; linarith

/-! ### 3. Example 2 and Appendix B -/

/-- Covariate `x_i` in Example 2 (`designUnbiasML.tex:256`): `x_i = 1` for `i < 2`, `0`
otherwise (0-indexed on `Fin N`). -/
@[expose] def toyX {N : ℕ} (i : Fin N) : ℝ :=
  if i.val < 2 then 1 else 0

/-- Definitional unfolding of `toyX`. -/
theorem toyX_def {N : ℕ} (i : Fin N) :
    toyX i = if i.val < 2 then 1 else 0 := rfl

/-- Outcome `y_i` in Example 2 (`designUnbiasML.tex:256`): `y_0 = 1` and `y_i = 0` for `i ≠ 0`
(0-indexed on `Fin N`). -/
@[expose] def toyY {N : ℕ} (i : Fin N) : ℝ :=
  if i.val = 0 then 1 else 0

/-- Definitional unfolding of `toyY`. -/
theorem toyY_def {N : ℕ} (i : Fin N) :
    toyY i = if i.val = 0 then 1 else 0 := rfl

/-- Closed-form 1-nearest-neighbor predictor `η(x₀, s)` for Example 2 (`designUnbiasML.tex:256`,
lines 642–658). -/
@[expose] noncomputable def toyKNN1 {N : ℕ} (x₀ : ℝ) (s : Finset (Fin N)) : ℝ :=
  if x₀ = 1 then (if hN : 0 < N then (if (⟨0, hN⟩ : Fin N) ∈ s then 1 else 0) else 0) else 0

/-- Definitional unfolding of `toyKNN1`. -/
theorem toyKNN1_def {N : ℕ} (x₀ : ℝ) (s : Finset (Fin N)) :
    toyKNN1 x₀ s =
      if x₀ = 1 then (if hN : 0 < N then (if (⟨0, hN⟩ : Fin N) ∈ s then 1 else 0) else 0)
      else 0 := rfl

/-- General 1-nearest-neighbor predictor on a nonempty donor set `s : Finset (Fin N)` (breaking
distance ties by smallest unit index). -/
noncomputable def tieBrokenKNN1 {N : ℕ} (x : Fin N → ℝ) (y : Fin N → ℝ) (x₀ : ℝ)
    (s : Finset (Fin N)) : ℝ :=
  if hs : (s.filter (fun j ↦ ∀ u ∈ s, |x j - x₀| ≤ |x u - x₀|)).Nonempty then
    y ((s.filter (fun j ↦ ∀ u ∈ s, |x j - x₀| ≤ |x u - x₀|)).min' hs)
  else 0

/-- Whenever `#s ≥ 3`, `toyKNN1 (toyX i) s` equals the exact 1-nearest-neighbor predictor
`tieBrokenKNN1 toyX toyY (toyX i) s` (`designUnbiasML.tex:642, 651`). -/
theorem toyKNN1_eq_tieBrokenKNN1 {N : ℕ} {s : Finset (Fin N)} (hs3 : 3 ≤ #s) (i : Fin N) :
    toyKNN1 (toyX i) s = tieBrokenKNN1 toyX toyY (toyX i) s := by
  have hN3 : 3 ≤ N := le_trans hs3 (by simpa using Finset.card_le_univ s)
  have hN0 : 0 < N := by omega
  let u0 : Fin N := ⟨0, hN0⟩
  let u1 : Fin N := ⟨1, by omega⟩
  have hex_ge2 : ∃ j ∈ s, 2 ≤ j.val := by
    by_contra hall
    push Not at hall
    have hsub : s ⊆ {u0, u1} := by
      intro j hj
      have hj2 := hall j hj
      simp only [mem_insert, mem_singleton, Fin.ext_iff, u0, u1]
      omega
    have hle := Finset.card_le_card hsub
    have hpair : #({u0, u1} : Finset (Fin N)) ≤ 2 := Finset.card_le_two
    omega
  rcases hex_ge2 with ⟨j₀, hj₀s, hj₀_val⟩
  have hj₀_x : toyX j₀ = 0 := by simp [toyX_def]; omega
  let nnSet := s.filter (fun j ↦ ∀ u ∈ s, |toyX j - toyX i| ≤ |toyX u - toyX i|)
  have hnn_ne : nnSet.Nonempty := by
    obtain ⟨m, hm_mem, hm_min⟩ :=
      Finset.exists_min_image s (fun j ↦ |toyX j - toyX i|) ⟨j₀, hj₀s⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hm_min⟩⟩
  rw [tieBrokenKNN1]
  split_ifs with hne
  swap
  · exact False.elim (hne hnn_ne)
  obtain ⟨m, hm_def⟩ : ∃ m, nnSet.min' hnn_ne = m := ⟨_, rfl⟩
  have hrhs : ({j ∈ s | ∀ u ∈ s, |toyX j - toyX i| ≤ |toyX u - toyX i|}.min' hne) = m := hm_def
  rw [hrhs]
  have hm_mem : m ∈ nnSet := hm_def ▸ Finset.min'_mem nnSet hnn_ne
  rcases Finset.mem_filter.mp hm_mem with ⟨hm_s, hm_min⟩
  by_cases hi : i.val < 2
  · have hxi : toyX i = 1 := by simp [toyX_def, hi]
    simp only [toyKNN1_def, hxi, ↓reduceIte]
    by_cases hN_pos : 0 < N
    · simp only [hN_pos, ↓reduceDIte]
      by_cases h0s : u0 ∈ s
      · have h0_nn : u0 ∈ nnSet := by
          refine Finset.mem_filter.mpr ⟨h0s, fun u _ ↦ ?_⟩
          simp [toyX_def, hi, u0]
        have hmin_le : m ≤ u0 := hm_def ▸ Finset.min'_le nnSet u0 h0_nn
        have hmin_eq : m = u0 := le_antisymm hmin_le (Fin.le_def.mpr (Nat.zero_le _))
        have h0s' : (⟨0, hN_pos⟩ : Fin N) ∈ s := h0s
        simp [h0s', hmin_eq, toyY_def, u0]
      · have hmin_ne0 : m ≠ u0 := fun h ↦ h0s (h ▸ hm_s)
        have hval_ne0 : m.val ≠ 0 := fun hv ↦ hmin_ne0 (Fin.ext hv)
        have h0s' : (⟨0, hN_pos⟩ : Fin N) ∉ s := h0s
        simp [h0s', toyY_def, hval_ne0]
    · exact False.elim (hN_pos hN0)
  · have hxi : toyX i = 0 := by simp [toyX_def, hi]
    simp only [toyKNN1_def, hxi, zero_ne_one, ↓reduceIte]
    have hdist0 := hm_min j₀ hj₀s
    rw [hxi, hj₀_x] at hdist0
    simp only [sub_self, abs_zero] at hdist0
    have hxm0 : toyX m = 0 := sub_eq_zero.mp (abs_nonpos_iff.mp hdist0)
    have hm_ge2 : ¬ m.val < 2 := by
      intro hlt
      simp [toyX_def, hlt] at hxm0
    simp only [toyY_def]
    split_ifs with h0
    · omega
    · rfl

private lemma toy_sum_outOfSampleY {N : ℕ} (hN : 2 ≤ N) (s : Finset (Fin N)) :
    ∑ i ∈ Finset.univ \ s, toyY i = if (⟨0, by omega⟩ : Fin N) ∉ s then 1 else 0 := by
  let u0 : Fin N := ⟨0, by omega⟩
  have hrew : ∑ i ∈ Finset.univ \ s, toyY i =
      ∑ i ∈ Finset.univ \ s, if i = u0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [toyY_def, Fin.ext_iff, u0]
  rw [hrew, Finset.sum_ite_eq']; simp [u0]

private lemma toy_sum_inSampleY {N : ℕ} (hN : 2 ≤ N) (s : Finset (Fin N)) :
    ∑ i ∈ s, toyY i = if (⟨0, by omega⟩ : Fin N) ∈ s then 1 else 0 := by
  let u0 : Fin N := ⟨0, by omega⟩
  have hrew : ∑ i ∈ s, toyY i = ∑ i ∈ s, if i = u0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [toyY_def, Fin.ext_iff, u0]
  rw [hrew, Finset.sum_ite_eq']

private lemma toy_sum_pred_eq_filter {N : ℕ} (hN : 2 ≤ N) (D s : Finset (Fin N)) :
    ∑ i ∈ D, toyKNN1 (toyX i) s =
      (if (⟨0, by omega⟩ : Fin N) ∈ s then
        ((if (⟨0, by omega⟩ : Fin N) ∈ D then (1 : ℝ) else 0) +
          (if (⟨1, by omega⟩ : Fin N) ∈ D then (1 : ℝ) else 0))
      else 0) := by
  have hN0 : 0 < N := by omega
  let u0 : Fin N := ⟨0, hN0⟩
  let u1 : Fin N := ⟨1, by omega⟩
  have hu : u0 ≠ u1 := by simp [Fin.ext_iff, u0, u1]
  have hterm : ∀ i : Fin N, toyKNN1 (toyX i) s =
      if u0 ∈ s then ((if i = u0 then (1 : ℝ) else 0) + (if i = u1 then (1 : ℝ) else 0))
      else 0 := fun i ↦ by
    simp only [toyKNN1_def, toyX_def]
    by_cases h0s : u0 ∈ s
    · have h0s' : (⟨0, hN0⟩ : Fin N) ∈ s := h0s
      simp only [h0s, ↓reduceIte]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, hN0, ↓reduceDIte, h0s']
        by_cases hi0 : i = u0
        · subst hi0; simp [hu]
        · have hi1 : i = u1 := by simp only [Fin.ext_iff, u0, u1] at hi0 ⊢; omega
          subst hi1; simp [hu.symm]
      · simp only [hi, ↓reduceIte, zero_ne_one]
        have hi0 : i ≠ u0 := fun h ↦ by simp [h, u0] at hi
        have hi1 : i ≠ u1 := fun h ↦ by simp [h, u1] at hi
        simp [hi0, hi1]
    · have h0s' : (⟨0, hN0⟩ : Fin N) ∉ s := h0s
      simp only [h0s, ↓reduceIte]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, hN0, ↓reduceDIte, h0s']
      · simp [hi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  by_cases h0s : u0 ∈ s
  · simp [h0s, Finset.sum_add_distrib, Finset.sum_ite_eq', u0, u1]
  · simp [h0s, u0]

/-- Appendix B (`designUnbiasML.tex:644`): exact case breakdown of `Ŷ_R(s) - Y_R` for sample-1NN
in Example 2. -/
theorem toy_sampleKNN_outError_cases {N : ℕ} (hN : 2 ≤ N) (s : Finset (Fin N)) :
    (∑ i ∈ Finset.univ \ s, toyKNN1 (toyX i) s) - ∑ i ∈ Finset.univ \ s, toyY i =
      if (⟨0, by omega⟩ : Fin N) ∉ s then -1
      else if (⟨1, by omega⟩ : Fin N) ∈ s then 0
      else 1 := by
  rw [toy_sum_pred_eq_filter hN (Finset.univ \ s) s, toy_sum_outOfSampleY hN s]
  by_cases h0 : (⟨0, by omega⟩ : Fin N) ∈ s <;>
    by_cases h1 : (⟨1, by omega⟩ : Fin N) ∈ s <;> simp [h0, h1]

/-- Appendix B (`designUnbiasML.tex:653`): exact case breakdown of `Ŷ_R(s₁) - Y_R` in Example 2. -/
theorem toy_srbKNN_outError_cases {N : ℕ} (hN : 2 ≤ N) {s s₁ : Finset (Fin N)} (hs₁ : s₁ ⊆ s) :
    (∑ i ∈ Finset.univ \ s, toyKNN1 (toyX i) s₁) - ∑ i ∈ Finset.univ \ s, toyY i =
      if (⟨0, by omega⟩ : Fin N) ∉ s then -1
      else if (⟨1, by omega⟩ : Fin N) ∈ s then 0
      else if (⟨0, by omega⟩ : Fin N) ∈ s₁ then 1
      else 0 := by
  rw [toy_sum_pred_eq_filter hN (Finset.univ \ s) s₁, toy_sum_outOfSampleY hN s]
  by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
  · have h0_not_compl : (⟨0, by omega⟩ : Fin N) ∉ Finset.univ \ s := by simp [h0s]
    by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s <;>
      by_cases h0s₁ : (⟨0, by omega⟩ : Fin N) ∈ s₁ <;> simp [h0s, h1s, h0s₁, h0_not_compl]
  · have h0s₁ : (⟨0, by omega⟩ : Fin N) ∉ s₁ := fun h ↦ h0s (hs₁ h)
    simp [h0s, h0s₁]

/-- Appendix B (`designUnbiasML.tex:663`): exact case breakdown of the in-sample residual
adjustment `c_η(s₁) = n⁻¹ ∑_{i ∈ s} η(x_i, s₁) - ȳ_s`. -/
theorem toy_residShift_s1_cases {N n : ℕ} (hN : 2 ≤ N) {s s₁ : Finset (Fin N)}
    (hs₁ : s₁ ⊆ s) (hcard : #s = n) :
    sampleMean (fun i ↦ toyKNN1 (toyX i) s₁) s - sampleMean toyY s =
      if (⟨0, by omega⟩ : Fin N) ∉ s then 0
      else if (⟨1, by omega⟩ : Fin N) ∈ s then
        (if (⟨0, by omega⟩ : Fin N) ∈ s₁ then 1 / (n : ℝ) else -1 / (n : ℝ))
      else
        (if (⟨0, by omega⟩ : Fin N) ∈ s₁ then 0 else -1 / (n : ℝ)) := by
  rw [sampleMean_def, sampleMean_def, toy_sum_pred_eq_filter hN s s₁, toy_sum_inSampleY hN s, hcard]
  by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
  · by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s <;>
      by_cases h0s₁ : (⟨0, by omega⟩ : Fin N) ∈ s₁ <;> simp [h0s, h1s, h0s₁] <;> ring
  · have h0s₁ : (⟨0, by omega⟩ : Fin N) ∉ s₁ := fun h ↦ h0s (hs₁ h)
    simp [h0s, h0s₁]

/-- Appendix B (`designUnbiasML.tex:686`): exact case breakdown of the out-of-bag adjustment
`τ_η(s₁) = n₂⁻¹ ∑_{i ∈ s₂} (η(x_i, s₁) - y_i)`. -/
theorem toy_oobShift_s1_cases {N n₂ : ℕ} (hN : 2 ≤ N) {s s₁ : Finset (Fin N)}
    (hs₁ : s₁ ⊆ s) (hcard₂ : #(s \ s₁) = n₂) :
    sampleMean (fun i ↦ toyKNN1 (toyX i) s₁ - toyY i) (s \ s₁) =
      if (⟨0, by omega⟩ : Fin N) ∉ s then 0
      else if (⟨1, by omega⟩ : Fin N) ∈ s then
        (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ)
         else if (⟨1, by omega⟩ : Fin N) ∈ s \ s₁ then 1 / (n₂ : ℝ)
         else 0)
      else
        (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ) else 0) := by
  rw [sampleMean_def, Finset.sum_sub_distrib, toy_sum_pred_eq_filter hN (s \ s₁) s₁,
    toy_sum_inSampleY hN (s \ s₁), hcard₂]
  by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
  · by_cases h0s₁ : (⟨0, by omega⟩ : Fin N) ∈ s₁
    · have h0_not_s₂ : (⟨0, by omega⟩ : Fin N) ∉ s \ s₁ := by simp [h0s₁]
      by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s <;>
        by_cases h1s₁ : (⟨1, by omega⟩ : Fin N) ∈ s₁ <;> simp [h0s, h0s₁, h0_not_s₂, h1s, h1s₁]
    · have h0_s₂ : (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ := Finset.mem_sdiff.mpr ⟨h0s, h0s₁⟩
      by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s <;> simp [h0s, h0s₁, h0_s₂, h1s] <;> ring
  · have h0s₁ : (⟨0, by omega⟩ : Fin N) ∉ s₁ := fun h ↦ h0s (hs₁ h)
    have h0_not_s₂ : (⟨0, by omega⟩ : Fin N) ∉ s \ s₁ := by simp [h0s]
    simp [h0s, h0s₁, h0_not_s₂]

private lemma sum_sub_powersetCard_eq_subtype {U : Type*}
    (s : Finset U) (n₁ : ℕ) (f : Finset U → ℝ) :
    ∑ s₁ ∈ s.powersetCard n₁, f s₁ =
      ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
        f (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let emb : {x : U // x ∈ s} ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have huniv : (Finset.univ : Finset {x : U // x ∈ s}).map emb = s := by ext x; simp [emb]
  have hp : s.powersetCard n₁ =
      ((Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁).map
        (Finset.mapEmbedding emb).toEmbedding := by
    conv_lhs => rw [← huniv]
    rw [Finset.powersetCard_map]
  rw [hp, Finset.sum_map]; rfl

private lemma mem_map_subtype_iff {U : Type*} {s : Finset U}
    (t : Finset {x : U // x ∈ s}) {a : U} (ha : a ∈ s) :
    a ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨a, ha⟩ : {x : U // x ∈ s}) ∈ t := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨x, _, hxt, hxa⟩ ↦ by subst hxa; exact hxt, fun h ↦ ⟨a, ha, h, rfl⟩⟩

private lemma expect_s1_one_elem {U : Type*} [DecidableEq U]
    {s : Finset U} {n n₁ : ℕ} (hcard : #s = n) (hn₁ : 1 ≤ n₁) (hn₁n : n₁ ≤ n)
    {a : U} (ha : a ∈ s) (w₁ w₀ : ℝ) :
    ((n.choose n₁ : ℝ)⁻¹ *
        ∑ s₁ ∈ s.powersetCard n₁, if a ∈ s₁ then w₁ else w₀) =
      ((n₁ : ℝ) / (n : ℝ)) * w₁ + (((n - n₁ : ℕ) : ℝ) / (n : ℝ)) * w₀ := by
  have hcard_sub : Fintype.card {x : U // x ∈ s} = n := by simp [hcard]
  let a' : {x : U // x ∈ s} := ⟨a, ha⟩
  rw [sum_sub_powersetCard_eq_subtype]
  have hrew : ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
      (if a ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ then w₁ else w₀) =
      ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
        (if a' ∈ t then w₁ else w₀) :=
    Finset.sum_congr rfl fun t _ ↦ by simp only [mem_map_subtype_iff t ha, a']
  rw [hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    card_powersetCard_filter_mem (by omega) a',
    card_powersetCard_filter_not_mem (by omega) (by omega) a',
    hcard_sub, nsmul_eq_mul, nsmul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
    choose_ratio_one hn₁ hn₁n, choose_ratio_compl (by omega) hn₁n]

private lemma expect_s1_two_elem {U : Type*} [DecidableEq U]
    {s : Finset U} {n n₁ : ℕ} (hcard : #s = n) (hn₁ : 2 ≤ n₁) (hn₁n : n₁ ≤ n)
    {a b : U} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (w₁₀ w₀₁ : ℝ) :
    ((n.choose n₁ : ℝ)⁻¹ *
        ∑ s₁ ∈ s.powersetCard n₁,
          if a ∈ s₁ ∧ b ∉ s₁ then w₁₀ else if a ∉ s₁ ∧ b ∈ s₁ then w₀₁ else 0) =
      (((n₁ : ℝ) * ((n - n₁ : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) * (w₁₀ + w₀₁) := by
  have hcard_sub : Fintype.card {x : U // x ∈ s} = n := by simp [hcard]
  let a' : {x : U // x ∈ s} := ⟨a, ha⟩
  let b' : {x : U // x ∈ s} := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
  rw [sum_sub_powersetCard_eq_subtype]
  have hrew : ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
      (if a ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
          b ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ then w₁₀
       else if a ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
          b ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ then w₀₁ else 0) =
      ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
        ((if a' ∈ t ∧ b' ∉ t then w₁₀ else 0) + (if b' ∈ t ∧ a' ∉ t then w₀₁ else 0)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [mem_map_subtype_iff t ha, mem_map_subtype_iff t hb, a', b']
    by_cases h1 : (⟨a, ha⟩ : {x : U // x ∈ s}) ∈ t <;>
      by_cases h2 : (⟨b, hb⟩ : {x : U // x ∈ s}) ∈ t <;> simp [h1, h2]
  rw [hrew, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const,
    card_powersetCard_filter_mem_not_mem (by omega) (by omega) hab',
    card_powersetCard_filter_mem_not_mem (by omega) (by omega) hab'.symm,
    hcard_sub, nsmul_eq_mul, nsmul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
    choose_ratio_two_mixed (by omega) (by omega) hn₁n]; ring

private lemma srs_oob_helpers {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    {s : Finset U} (hcard : #s = n) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    (∀ k ∈ s, d.condInclusionOOBGivenS k s = ((n - n₁ : ℕ) : ℝ) / (n : ℝ)) ∧
    (∀ k ∈ s, ∀ f : Finset U → ℝ, d.condExpectQGivenOOB s k f =
      ((n : ℝ) / ((n - n₁ : ℕ) : ℝ)) * (n.choose n₁ : ℝ)⁻¹ *
        ∑ s₁ ∈ s.powersetCard n₁, (if k ∈ s \ s₁ then f s₁ else 0)) ∧
    (∀ y : U → ℝ, ∑ s₁ ∈ s.powersetCard n₁, ∑ i ∈ s \ s₁, y i =
      ((n - 1).choose n₁ : ℝ) * ∑ i ∈ s, y i) := by
  intro d
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcond : ∀ k ∈ s, d.condInclusionOOBGivenS k s = ((n - n₁ : ℕ) : ℝ) / (n : ℝ) := fun k hk ↦ by
    dsimp only [d]; rw [PQDesign.condInclusionOOBGivenS_def, srsSrsPQDesign_q]
    have hmul : ∑ s₁ ∈ s.powerset, (if k ∈ s \ s₁ then srsSubsampleProb U n₁ s s₁ else 0) =
        ∑ s₁ ∈ s.powerset, srsSubsampleProb U n₁ s s₁ * (if k ∈ s \ s₁ then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hmul, sum_srsSubsampleProb_mul,
      Finset.sum_congr rfl (fun s₁ _ ↦
        show (if k ∈ s \ s₁ then (1 : ℝ) else 0) = if k ∈ s₁ then 0 else 1 from by
          by_cases hk1 : k ∈ s₁ <;> simp [hk, hk1]),
      hcard, expect_s1_one_elem hcard (by omega) (by omega) hk 0 1]; ring
  refine ⟨hcond, fun k hk f ↦ ?_, fun y ↦ ?_⟩
  · have hpos : d.condInclusionOOBGivenS k s ≠ 0 := by rw [hcond k hk]; positivity
    dsimp only [d]
    rw [PQDesign.condExpectQGivenOOB_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h)),
      hcond k hk, srsSrsPQDesign_q]
    have hmul : ∑ s₁ ∈ s.powerset,
        (if k ∈ s \ s₁ then srsSubsampleProb U n₁ s s₁ * f s₁ else 0) =
        ∑ s₁ ∈ s.powerset, srsSubsampleProb U n₁ s s₁ * (if k ∈ s \ s₁ then f s₁ else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hmul, sum_srsSubsampleProb_mul, hcard]; field_simp [hn_ne, hn₂_ne, hch_ne]
  · have h1 : ∀ s₁ ∈ s.powersetCard n₁, ∑ i ∈ s \ s₁, y i =
        ∑ i ∈ s, (if i ∈ s₁ then (0 : ℝ) else y i) := fun s₁ _ ↦ by
      have hite : ∀ i ∈ s, (if i ∈ s₁ then (0 : ℝ) else y i) =
          (if i ∉ s₁ then y i else 0) := fun i _ ↦ by by_cases hi : i ∈ s₁ <;> simp [hi]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sdiff_eq_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ i ∈ s, ∑ s₁ ∈ s.powersetCard n₁, (if i ∈ s₁ then (0 : ℝ) else y i) =
        ((n - 1).choose n₁ : ℝ) * y i := fun i hi ↦ by
      have h3 := expect_s1_one_elem hcard (by omega) hn₁n.le hi (0 : ℝ) (y i)
      rw [← choose_ratio_compl (by omega) hn₁n.le, mul_zero, zero_add, mul_assoc] at h3
      exact mul_left_cancel₀ (inv_ne_zero hch_ne) h3
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]

/-- Appendix B (`designUnbiasML.tex:673`): exact case breakdown of the SRB residual-tuning shift
`c̄_η(s)` in Example 2. -/
theorem toy_residShift_s_cases {N n n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hn₂ : n₂ = n - n₁)
    {s : Finset (Fin N)} (hcard : #s = n) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    (1 / (#s : ℝ)) * (∑ k ∈ s, srbPredictor d toyKNN1 (toyX k) s) - sampleMean toyY s =
      if (⟨0, by omega⟩ : Fin N) ∉ s then 0
      else if (⟨1, by omega⟩ : Fin N) ∈ s then ((n₁ : ℝ) - (n₂ : ℝ)) / (n : ℝ) ^ 2
      else -(n₂ : ℝ) / (n : ℝ) ^ 2 := by
  intro d
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hlin : (1 / (#s : ℝ)) * (∑ k ∈ s, srbPredictor d toyKNN1 (toyX k) s) - sampleMean toyY s =
      d.condExpectQGivenS s (fun s₁ ↦
        sampleMean (fun i ↦ toyKNN1 (toyX i) s₁) s - sampleMean toyY s) := by
    dsimp only [d]
    simp only [srbPredictor_def, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q,
      sum_srsSubsampleProb_mul, sampleMean_def, hcard]
    have hswap : ∑ k ∈ s, ∑ s₁ ∈ s.powersetCard n₁, toyKNN1 (toyX k) s₁ =
        ∑ s₁ ∈ s.powersetCard n₁, ∑ k ∈ s, toyKNN1 (toyX k) s₁ := Finset.sum_comm
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hswap, Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]; field_simp [hch_ne]
  rw [hlin, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, sum_srsSubsampleProb_mul, hcard,
    Finset.sum_congr rfl fun s₁ hs₁ ↦
      toy_residShift_s1_cases (by omega) (Finset.mem_powersetCard.mp hs₁).1 hcard]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
  · by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s
    · simp only [h0s, h1s, not_true_eq_false, ↓reduceIte]
      rw [expect_s1_one_elem hcard (by omega) (by omega) h0s (1 / (n : ℝ)) (-1 / (n : ℝ)), ← hn₂]
      field_simp [hn_ne]; rw [hn₂, Nat.cast_sub hn₁n.le]; ring
    · simp only [h0s, h1s, not_true_eq_false, ↓reduceIte]
      rw [expect_s1_one_elem hcard (by omega) (by omega) h0s 0 (-1 / (n : ℝ)), ← hn₂]
      field_simp [hn_ne]; ring
  · simp [h0s]

/-- Appendix B (`designUnbiasML.tex:697`): exact case breakdown of the SRB OOB-tuning shift
`τ̄_η(s)` in Example 2. -/
theorem toy_oobShift_s_cases {N n n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hn₂ : n₂ = n - n₁)
    {s : Finset (Fin N)} (hcard : #s = n) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    (1 / (#s : ℝ)) *
        (∑ k ∈ s, d.condExpectQGivenOOB s k (fun s₁ ↦ toyKNN1 (toyX k) s₁)) -
      sampleMean toyY s =
      if (⟨0, by omega⟩ : Fin N) ∉ s then 0
      else if (⟨1, by omega⟩ : Fin N) ∈ s then
        -((n₂ : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
      else -1 / (n : ℝ) := by
  intro d
  obtain ⟨_, hoob, hconst_y⟩ := srs_oob_helpers (by omega) hn₁n (by simpa using hnN) hcard
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hlin : (1 / (#s : ℝ)) *
        (∑ k ∈ s, d.condExpectQGivenOOB s k (fun s₁ ↦ toyKNN1 (toyX k) s₁)) -
      sampleMean toyY s =
      d.condExpectQGivenS s (fun s₁ ↦
        sampleMean (fun i ↦ toyKNN1 (toyX i) s₁ - toyY i) (s \ s₁)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hoob k hk _, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ s₁ ∈ s.powersetCard n₁,
        ∑ k ∈ s, (if k ∈ s \ s₁ then toyKNN1 (toyX k) s₁ else 0) =
          ∑ k ∈ s \ s₁, toyKNN1 (toyX k) s₁ := fun s₁ _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [mem_filter, mem_sdiff]; tauto
    rw [Finset.sum_congr rfl hinner]
    dsimp only [d]
    rw [PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, sum_srsSubsampleProb_mul, hcard]
    have hterm2 : ∀ s₁ ∈ s.powersetCard n₁,
        sampleMean (fun i ↦ toyKNN1 (toyX i) s₁ - toyY i) (s \ s₁) =
          (1 / (n₂ : ℝ)) * (∑ k ∈ s \ s₁, toyKNN1 (toyX k) s₁) -
            (1 / (n₂ : ℝ)) * (∑ i ∈ s \ s₁, toyY i) := fun s₁ hs₁ ↦ by
      have hc2 : #(s \ s₁) = n₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs₁).1, hcard,
          (Finset.mem_powersetCard.mp hs₁).2, hn₂]
      rw [sampleMean_def, hc2, Finset.sum_sub_distrib]; ring
    rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hconst_y, sampleMean_def, hcard, ← hn₂]
    have hchooseR : (n : ℝ) * ((n - 1).choose n₁ : ℝ) = (n₂ : ℝ) * (n.choose n₁ : ℝ) := by
      have h1 : (n : ℝ) * ((n - 1).choose n₁ : ℝ) = ((n - n₁ : ℕ) : ℝ) * (n.choose n₁ : ℝ) := by
        exact_mod_cast nat_mul_choose_sub_one_eq (n := n₁) (by omega)
      rwa [← hn₂] at h1
    field_simp [hn_ne, hn₂_ne, hch_ne]
    rw [← hchooseR]; ring
  rw [hlin, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, sum_srsSubsampleProb_mul, hcard]
  have hrew : ∑ s₁ ∈ s.powersetCard n₁,
      sampleMean (fun i ↦ toyKNN1 (toyX i) s₁ - toyY i) (s \ s₁) =
      ∑ s₁ ∈ s.powersetCard n₁,
        (if (⟨0, by omega⟩ : Fin N) ∉ s then 0
         else if (⟨1, by omega⟩ : Fin N) ∈ s then
           (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ)
            else if (⟨1, by omega⟩ : Fin N) ∈ s \ s₁ then 1 / (n₂ : ℝ) else 0)
         else (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ) else 0)) :=
    Finset.sum_congr rfl fun s₁ hs₁ ↦ by
      have hc2 : #(s \ s₁) = n₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs₁).1, hcard,
          (Finset.mem_powersetCard.mp hs₁).2, hn₂]
      exact toy_oobShift_s1_cases (by omega) (Finset.mem_powersetCard.mp hs₁).1 hc2
  rw [hrew]
  by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
  · by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s
    · simp only [h0s, h1s, not_true_eq_false, ↓reduceIte]
      have hu : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hite : ∀ s₁ ∈ s.powersetCard n₁,
          (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ)
           else if (⟨1, by omega⟩ : Fin N) ∈ s \ s₁ then 1 / (n₂ : ℝ) else 0) =
          (if (⟨0, by omega⟩ : Fin N) ∈ s₁ then 0 else -1 / (n₂ : ℝ)) +
            (if (⟨0, by omega⟩ : Fin N) ∈ s₁ ∧ (⟨1, by omega⟩ : Fin N) ∉ s₁ then 1 / (n₂ : ℝ)
             else if (⟨0, by omega⟩ : Fin N) ∉ s₁ ∧ (⟨1, by omega⟩ : Fin N) ∈ s₁ then 0
             else 0) := fun s₁ _ ↦ by
        by_cases ha : (⟨0, by omega⟩ : Fin N) ∈ s₁ <;>
          by_cases hb : (⟨1, by omega⟩ : Fin N) ∈ s₁ <;> simp [h0s, h1s, ha, hb]
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, mul_add,
        expect_s1_one_elem hcard (by omega) (by omega) h0s 0 (-1 / (n₂ : ℝ)),
        expect_s1_two_elem hcard (by omega) (by omega) h0s h1s hu (1 / (n₂ : ℝ)) 0, ← hn₂]
      field_simp [hn_ne, nat_sub_one_ne_zero (by omega : 2 ≤ n), hn₂_ne]
      rw [hn₂, Nat.cast_sub hn₁n.le]; ring
    · simp only [h0s, h1s, not_true_eq_false, ↓reduceIte]
      have hite : ∀ s₁ ∈ s.powersetCard n₁,
          (if (⟨0, by omega⟩ : Fin N) ∈ s \ s₁ then -1 / (n₂ : ℝ) else 0) =
          (if (⟨0, by omega⟩ : Fin N) ∈ s₁ then 0 else -1 / (n₂ : ℝ)) := fun s₁ _ ↦ by
        by_cases ha : (⟨0, by omega⟩ : Fin N) ∈ s₁ <;> simp [h0s, ha]
      rw [Finset.sum_congr rfl hite,
        expect_s1_one_elem hcard (by omega) (by omega) h0s 0 (-1 / (n₂ : ℝ)), ← hn₂]
      field_simp [hn_ne, hn₂_ne]; ring
  · simp [h0s]

private lemma srs_expect_u0_u1_cases {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N)
    {u0 u1 : Fin N} (hu : u0 ≠ u1) (v0 v1 v2 : ℝ) :
    ((N.choose n : ℝ)⁻¹ *
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (if u0 ∉ s then v0 else if u1 ∈ s then v1 else v2)) =
      (((N - n : ℕ) : ℝ) / (N : ℝ)) * v0 +
        (((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * v1 +
        ((((N - n : ℕ) : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * v2 := by
  have hsplit : ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (if u0 ∉ s then v0 else if u1 ∈ s then v1 else v2) =
      (((N - 1).choose n : ℝ) * v0) +
        (((N - 2).choose (n - 2) : ℝ) * v1 + ((N - 2).choose (n - 1) : ℝ) * v2) := by
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const]
    have h11 : (((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun s ↦ ¬ u0 ∉ s)).filter
        (fun s ↦ u1 ∈ s) = ((Finset.univ : Finset (Fin N)).powersetCard n).filter
          (fun s ↦ u0 ∈ s ∧ u1 ∈ s) := by ext s; simp [and_assoc]
    have h10 : (((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun s ↦ ¬ u0 ∉ s)).filter
        (fun s ↦ u1 ∉ s) = ((Finset.univ : Finset (Fin N)).powersetCard n).filter
          (fun s ↦ u0 ∈ s ∧ u1 ∉ s) := by ext s; simp [and_assoc]
    rw [h11, h10, card_powersetCard_filter_not_mem (by omega) (by simpa using hnN.le) u0,
      card_powersetCard_filter_mem_mem hn2 hu,
      card_powersetCard_filter_mem_not_mem (by omega) (by simpa using hnN.le) hu]
    simp [nsmul_eq_mul]
  rw [hsplit, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    choose_ratio_compl (by omega) hnN.le, choose_ratio_two_mem hn2 hnN.le,
    choose_ratio_two_mixed (by omega) (by omega) hnN.le]; ring

private lemma toy_srs_expectP_u0_u1_cases {N n n₁ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N)
    (g : Finset (Fin N) → ℝ) (v0 v1 v2 : ℝ)
    (hg : ∀ s : Finset (Fin N), #s = n →
      g s = if (⟨0, by omega⟩ : Fin N) ∉ s then v0
            else if (⟨1, by omega⟩ : Fin N) ∈ s then v1 else v2) :
    (srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)).expectP g =
      (((N - n : ℕ) : ℝ) / (N : ℝ)) * v0 +
        (((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * v1 +
        ((((N - n : ℕ) : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * v2 := by
  rw [PQDesign.expectP_def, srsSrsPQDesign_p, sum_srsSampleProb_mul, Fintype.card_fin,
    Finset.sum_congr rfl fun s hs ↦ hg s (Finset.mem_powersetCard.mp hs).2,
    srs_expect_u0_u1_cases (by omega) hnN (by simp [Fin.ext_iff]) v0 v1 v2]

/-- Example 2 & Appendix B (`designUnbiasML.tex:258, 644–649`): exact prediction bias of
sample-1NN for `Ȳ_R` under SRS-SRS (`n₁ ≥ 3`, `n < N`). -/
theorem toyExample_bias_sampleKNN {N n n₁ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦ outOfSampleMean (fun i ↦ toyKNN1 (toyX i) s) s - outOfSampleMean toyY s) =
      (1 / (N : ℝ)) * ((n : ℝ) / ((N : ℝ) - 1) - 1) := by
  intro d
  rw [toy_srs_expectP_u0_u1_cases hn₁ hn₁n hnN _ (-1 / ((N - n : ℕ) : ℝ)) 0 (1 / ((N - n : ℕ) : ℝ))]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNn_ne : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hNn_ne]; ring
  · intro s hcard
    rw [outOfSampleMean_def, outOfSampleMean_def, Fintype.card_fin, hcard, ← mul_sub,
      toy_sampleKNN_outError_cases (by omega) s]; split_ifs <;> ring

/-- Sample-1NN in Example 2 has nonzero bias whenever `n ≠ N - 1` (`designUnbiasML.tex:649`). -/
theorem toyExample_bias_sampleKNN_ne_zero {N n n₁ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hne : n ≠ N - 1) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦ outOfSampleMean (fun i ↦ toyKNN1 (toyX i) s) s - outOfSampleMean toyY s) ≠
      0 := by
  intro d; rw [toyExample_bias_sampleKNN hn₁ hn₁n hnN]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : (n : ℝ) ≠ (N : ℝ) - 1 := fun h ↦ by
    have : n + 1 = N := by exact_mod_cast (by linarith : (n : ℝ) + 1 = (N : ℝ))
    omega
  intro hzero; rcases mul_eq_zero.mp hzero with h | h
  · exact one_div_ne_zero hN_ne h
  · exact hnum ((div_eq_one_iff_eq (nat_sub_one_ne_zero (by omega : 2 ≤ N))).mp (sub_eq_zero.mp h))

/-- Example 2 & Appendix B (`designUnbiasML.tex:259, 653–659`): exact prediction bias of
SRB-1NN for `Ȳ_R` under SRS-SRS (`n₁ ≥ 3`, `n < N`). -/
theorem toyExample_bias_srbKNN {N n n₁ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s) s - outOfSampleMean toyY s) =
      (1 / (N : ℝ)) * ((n₁ : ℝ) / ((N : ℝ) - 1) - 1) := by
  intro d
  rw [toy_srs_expectP_u0_u1_cases hn₁ hn₁n hnN _
    (-1 / ((N - n : ℕ) : ℝ)) 0 (((n₁ : ℝ) / (n : ℝ)) / ((N - n : ℕ) : ℝ))]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNn_ne : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hNn_ne, hn_ne]; ring
  · intro s hcard
    have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hq : outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s) s -
        outOfSampleMean toyY s =
        (1 / ((N - n : ℕ) : ℝ)) *
          d.condExpectQGivenS s (fun s₁ ↦
            (∑ i ∈ Finset.univ \ s, toyKNN1 (toyX i) s₁) - ∑ i ∈ Finset.univ \ s, toyY i) := by
      rw [outOfSampleMean_def, outOfSampleMean_def, Fintype.card_fin, hcard, ← mul_sub]; congr 1
      dsimp only [d]
      simp only [srbPredictor_def, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q,
        sum_srsSubsampleProb_mul, hcard]
      have hswap : ∑ i ∈ Finset.univ \ s, ∑ s₁ ∈ s.powersetCard n₁, toyKNN1 (toyX i) s₁ =
          ∑ s₁ ∈ s.powersetCard n₁, ∑ i ∈ Finset.univ \ s, toyKNN1 (toyX i) s₁ := Finset.sum_comm
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hswap, Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
      field_simp [hch_ne]
    rw [hq, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, sum_srsSubsampleProb_mul, hcard,
      Finset.sum_congr rfl fun s₁ hs₁ ↦
        toy_srbKNN_outError_cases (by omega) (Finset.mem_powersetCard.mp hs₁).1]
    by_cases h0s : (⟨0, by omega⟩ : Fin N) ∈ s
    · by_cases h1s : (⟨1, by omega⟩ : Fin N) ∈ s
      · simp [h0s, h1s]
      · simp only [h0s, h1s, not_true_eq_false, ↓reduceIte]
        rw [expect_s1_one_elem hcard (by omega) (by omega) h0s 1 0]; ring
    · simp only [h0s, not_false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_powersetCard,
        hcard, nsmul_eq_mul]; field_simp [hch_ne]

private lemma toy_outOfSampleMean_shift_decomp {N n n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (shift : Finset (Fin N) → ℝ) :
    let d := srsSrsPQDesign (Fin N) n n₁ hn₁ hn₁n (by simpa using hnN)
    d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s - shift s) s -
          outOfSampleMean toyY s) =
      d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s) s - outOfSampleMean toyY s) -
      d.expectP shift := by
  intro d
  rw [PQDesign.expectP_def, PQDesign.expectP_def, PQDesign.expectP_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [srsSrsPQDesign_p, srsSampleProb_def]
  split_ifs with hcard
  · have hcompl : #(Finset.univ \ s) = N - n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin, hcard]
    have hNn_ne : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [outOfSampleMean_def, Fintype.card_fin, hcard, Finset.sum_sub_distrib,
      Finset.sum_const, hcompl, nsmul_eq_mul]; field_simp [hNn_ne]; ring
  · simp

/-- Example 2 & Appendix B (`designUnbiasML.tex:260, 673–682`): exact prediction bias of
residual-tuned SRB-1NN for `Ȳ_R` under SRS-SRS (`n₁ ≥ 3`, `n < N`, `n₂ = n - n₁`). -/
theorem toyExample_bias_residTunedSRBKNN {N n n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hn₂ : n₂ = n - n₁) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ residTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
          outOfSampleMean toyY s) =
      (1 / (N : ℝ)) * ((n₁ : ℝ) / ((N : ℝ) - 1) - 1) -
        (((n₁ : ℝ) - (n₂ : ℝ)) * ((n : ℝ) - 1) - (n₂ : ℝ) * ((N : ℝ) - (n : ℝ))) /
          ((N : ℝ) * ((N : ℝ) - 1) * (n : ℝ)) := by
  intro d
  have hfun : (fun s ↦
      outOfSampleMean (fun i ↦ residTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
        outOfSampleMean toyY s) =
      (fun s ↦
        outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s -
          ((1 / (#s : ℝ)) * (∑ k ∈ s, srbPredictor d toyKNN1 (toyX k) s) - sampleMean toyY s)) s -
          outOfSampleMean toyY s) := by ext s; simp [residTunedSRBPredictor_def]
  rw [hfun, toy_outOfSampleMean_shift_decomp (by omega) hn₁n hnN,
    toyExample_bias_srbKNN hn₁ hn₁n hnN,
    toy_srs_expectP_u0_u1_cases hn₁ hn₁n hnN _ 0
      (((n₁ : ℝ) - (n₂ : ℝ)) / (n : ℝ) ^ 2) (-(n₂ : ℝ) / (n : ℝ) ^ 2)
      (fun s hc ↦ toy_residShift_s_cases hn₁ hn₁n hnN hn₂ hc)]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hn_ne]; rw [Nat.cast_sub hnN.le]; ring

/-- Equal-split (`n₁ = n₂`, `n = 2 * n₁`) specialization of `toyExample_bias_residTunedSRBKNN`
(`designUnbiasML.tex:260, 673–682`), showing residual tuning does not eliminate bias. -/
theorem toyExample_bias_residTunedSRBKNN_equal_split {N n n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hn₂ : n₂ = n - n₁) (heq : n₁ = n₂) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ residTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
          outOfSampleMean toyY s) =
      (2 - (N : ℝ)) / (2 * (N : ℝ) * ((N : ℝ) - 1)) := by
  intro d; rw [toyExample_bias_residTunedSRBKNN hn₁ hn₁n hnN hn₂]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_eq : (n : ℝ) = 2 * (n₁ : ℝ) := by exact_mod_cast (by omega : n = 2 * n₁)
  have hn₂_eq : (n₂ : ℝ) = (n₁ : ℝ) := by exact_mod_cast heq.symm
  rw [hn₂_eq, hn_eq]; field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hn_ne]; ring

/-- Example 2 & Appendix B (`designUnbiasML.tex:256, 697–706`): OOB-tuned SRB-1NN is exactly
`p`-unbiased for `Ȳ_R` under SRS-SRS (`n₁ ≥ 3`, `n < N`). -/
theorem toyExample_bias_oobTunedSRBKNN {N n n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < N) (hn₂ : n₂ = n - n₁) :
    let d := srsSrsPQDesign (Fin N) n n₁ (by omega) hn₁n (by simpa using hnN)
    d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ srsOOBTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
          outOfSampleMean toyY s) = 0 := by
  intro d
  have hfun : (fun s ↦
      outOfSampleMean (fun i ↦ srsOOBTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
        outOfSampleMean toyY s) =
      (fun s ↦
        outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s -
          ((1 / (#s : ℝ)) *
              (∑ k ∈ s, d.condExpectQGivenOOB s k (fun s₁ ↦ toyKNN1 (toyX k) s₁)) -
            sampleMean toyY s)) s -
          outOfSampleMean toyY s) := by ext s; simp [srsOOBTunedSRBPredictor_def]
  rw [hfun, toy_outOfSampleMean_shift_decomp (by omega) hn₁n hnN,
    toyExample_bias_srbKNN hn₁ hn₁n hnN,
    toy_srs_expectP_u0_u1_cases hn₁ hn₁n hnN _ 0
      (-((n₂ : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) (-1 / (n : ℝ))
      (fun s hc ↦ toy_oobShift_s_cases hn₁ hn₁n hnN hn₂ hc)]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne, nat_sub_one_ne_zero (by omega : 2 ≤ N), hn_ne,
    nat_sub_one_ne_zero (by omega : 2 ≤ n)]
  rw [Nat.cast_sub hnN.le, hn₂, Nat.cast_sub hn₁n.le]; ring

end Papers.arxiv_2606_28795
