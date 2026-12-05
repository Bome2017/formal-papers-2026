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

public import Papers.arxiv_2606_28795.ToyExample
import PaperLib.Statistics.SurveySampling.BlockDesign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Design-Based Bias, MSE, and Monte Carlo SRB Inference

This module formalizes Appendices C and D (`\label{app:inference}` and `\label{app:MC}`) of Zhang,
Tam, Sanguiao-Sande, Yung, and Holmberg (`arXiv:2606.28795v1`), establishing:

1. Conditionally and unconditionally design-unbiased estimators of bias and mean squared error
   for SRB-kNN (`\eqref{biasSRBkNN}`, `\eqref{mseSRBkNN}`), residual-tuned SRB-kNN
   (`\eqref{biasResidTuned}`, `\eqref{mseResidTuned}`), and OOB-tuned SRB-kNN
   (`\eqref{mseOOBTuned}`) under SRS-SRS designs (`Appendix C`).
2. Unbiased Monte Carlo estimation of `q`-variance and of the MSE of Monte Carlo SRB predictors
   across `T ≥ 2` independent training-test splits (`Appendix D`).

## Main declarations

- `Papers.arxiv_2606_28795.srbBiasEst_eq`,
  `Papers.arxiv_2606_28795.srbCondBiasEst_unbiased`,
  `Papers.arxiv_2606_28795.residTunedCondBiasEst_unbiased`: Bias inference for SRB-kNN and
  residual-tuned SRB-kNN.
- `Papers.arxiv_2606_28795.htVarOutOfSampleError_eq`: Corrected Horvitz-Thompson variance
  identity for `B(s₁)`.
- `Papers.arxiv_2606_28795.srbCondMSEEst_unbiased`,
  `Papers.arxiv_2606_28795.srbMSEEst_unbiased`,
  `Papers.arxiv_2606_28795.residTunedCondMSEEst_unbiased`,
  `Papers.arxiv_2606_28795.residTunedMSEEst_unbiased`,
  `Papers.arxiv_2606_28795.oobTunedCondMSEEst_unbiased`,
  `Papers.arxiv_2606_28795.oobTunedMSEEst_unbiased`: Conditional and unconditional MSE
  unbiasedness for SRB-kNN, residual-tuned SRB-kNN, and OOB-tuned SRB-kNN.
- `Papers.arxiv_2606_28795.mcVarQEst_unbiased`,
  `Papers.arxiv_2606_28795.mcSRBMSEEst_unbiased`: Unbiased Monte Carlo `q`-variance and
  Monte Carlo SRB MSE estimators.

## Source correspondence

- `designUnbiasML.tex` (`arXiv:2606.28795v1`), Appendix C (lines
  709–805) and Appendix D (lines 807–829).

## Formalization Notes

- In Appendix C (line 756), the Horvitz-Thompson variance estimator for `B(s₁)` requires a
  leading `N⁻²` factor (`htVarOutOfSampleError_eq`).
- In Appendix D (line 819), the outer summation must enclose the squared deviations
  (`mcVarQEst_unbiased`).
- See `Papers/arxiv_2606_28795/ErrataExamples.lean` and `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2606_28795

/-! ### Private Combinatorial and Summation Helpers -/

private lemma nat_sub_one_ne_zero' {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma nat_mul_choose_sub_one_eq' {N n : ℕ} (hN : 1 ≤ N) :
    N * (N - 1).choose n = (N - n) * N.choose n := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) n
  rw [Nat.sub_add_cancel hN] at h1
  have h2 := Nat.choose_succ_right_eq N n
  linarith

private lemma choose_ratio_one' {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 1).choose (n - 1) : ℝ)) = (n : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have hcast : (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) = (n : ℝ) * (N.choose n : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hn] at h
      linarith : N * (N - 1).choose (n - 1) = n * N.choose n)
  field_simp [hN_ne, hch_ne]; linarith

private lemma choose_ratio_compl' {N n : ℕ} (hN : 1 ≤ N) (hnN : n ≤ N) :
    ((N.choose n : ℝ)⁻¹ * ((N - 1).choose n : ℝ)) = ((N - n : ℕ) : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have hcast : (N : ℝ) * ((N - 1).choose n : ℝ) = ((N - n : ℕ) : ℝ) * (N.choose n : ℝ) := by
    exact_mod_cast nat_mul_choose_sub_one_eq' (n := n) hN
  field_simp [hN_ne, hch_ne]; linarith

private lemma sum_srsSampleProb_mul' {U : Type*} [Fintype U]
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

private lemma sum_srsSubsampleProb_mul' {U : Type*} [DecidableEq U]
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

private lemma card_powersetCard_filter_mem' {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn1 : 1 ≤ n) (i : U) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s)) =
      (Fintype.card U - 1).choose (n - 1) := by
  have hf : ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∈ s) =
      ((Finset.univ : Finset U).powersetCard n).filter ({i} ⊆ ·) := by
    ext s; simp [Finset.singleton_subset_iff]
  rw [hf, Finset.card_filter_powersetCard_subset {i} Finset.univ n (Finset.subset_univ _)
    (by simpa using hn1), Finset.card_singleton, Finset.card_univ]

private lemma card_powersetCard_filter_not_mem' {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (i : U) :
    #(((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ i ∉ s)) =
      (Fintype.card U - 1).choose n := by
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset U).powersetCard n) (p := fun s ↦ i ∈ s)
  rw [card_powersetCard_filter_mem' hn1 i, Finset.card_powersetCard, Finset.card_univ] at hs
  have h := Nat.choose_succ_succ (Fintype.card U - 1) (n - 1)
  simp only [Nat.succ_eq_add_one] at h
  rw [Nat.sub_add_cancel (hn1.trans hnN), Nat.sub_add_cancel hn1] at h; omega

private lemma sum_sub_powersetCard_eq_subtype' {U : Type*}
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

private lemma mem_map_subtype_iff' {U : Type*} {s : Finset U}
    (t : Finset {x : U // x ∈ s}) {a : U} (ha : a ∈ s) :
    a ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨a, ha⟩ : {x : U // x ∈ s}) ∈ t := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨x, _, hxt, hxa⟩ ↦ by subst hxa; exact hxt, fun h ↦ ⟨a, ha, h, rfl⟩⟩

private lemma expect_s1_one_elem' {U : Type*} [DecidableEq U]
    {s : Finset U} {n n₁ : ℕ} (hcard : #s = n) (hn₁ : 1 ≤ n₁) (hn₁n : n₁ ≤ n)
    {a : U} (ha : a ∈ s) (w₁ w₀ : ℝ) :
    ((n.choose n₁ : ℝ)⁻¹ *
        ∑ s₁ ∈ s.powersetCard n₁, if a ∈ s₁ then w₁ else w₀) =
      ((n₁ : ℝ) / (n : ℝ)) * w₁ + (((n - n₁ : ℕ) : ℝ) / (n : ℝ)) * w₀ := by
  have hcard_sub : Fintype.card {x : U // x ∈ s} = n := by simp [hcard]
  let a' : {x : U // x ∈ s} := ⟨a, ha⟩
  rw [sum_sub_powersetCard_eq_subtype']
  have hrew : ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
      (if a ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩ then w₁ else w₀) =
      ∑ t ∈ (Finset.univ : Finset {x : U // x ∈ s}).powersetCard n₁,
        (if a' ∈ t then w₁ else w₀) :=
    Finset.sum_congr rfl fun t _ ↦ by simp only [mem_map_subtype_iff' t ha, a']
  rw [hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    card_powersetCard_filter_mem' (by omega) a',
    card_powersetCard_filter_not_mem' (by omega) (by omega) a',
    hcard_sub, nsmul_eq_mul, nsmul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
    choose_ratio_one' hn₁ hn₁n, choose_ratio_compl' (by omega) hn₁n]

private lemma srs_expect_sampleTotal' {U : Type*} [Fintype U]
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
    rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_filter_mem' hn1 i, nsmul_eq_mul]
  simp_rw [h2, ← Finset.mul_sum, ← mul_assoc, choose_ratio_one' hn1 hnN]

private lemma srs_oob_helpers' {U : Type*} [Fintype U] [DecidableEq U]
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
    rw [hmul, sum_srsSubsampleProb_mul',
      Finset.sum_congr rfl (fun s₁ _ ↦
        show (if k ∈ s \ s₁ then (1 : ℝ) else 0) = if k ∈ s₁ then 0 else 1 from by
          by_cases hk1 : k ∈ s₁ <;> simp [hk, hk1]),
      hcard, expect_s1_one_elem' hcard (by omega) (by omega) hk 0 1]; ring
  refine ⟨hcond, fun k hk f ↦ ?_, fun y ↦ ?_⟩
  · have hpos : d.condInclusionOOBGivenS k s ≠ 0 := by rw [hcond k hk]; positivity
    dsimp only [d]
    rw [PQDesign.condExpectQGivenOOB_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h)),
      hcond k hk, srsSrsPQDesign_q]
    have hmul : ∑ s₁ ∈ s.powerset,
        (if k ∈ s \ s₁ then srsSubsampleProb U n₁ s s₁ * f s₁ else 0) =
        ∑ s₁ ∈ s.powerset, srsSubsampleProb U n₁ s s₁ * (if k ∈ s \ s₁ then f s₁ else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hmul, sum_srsSubsampleProb_mul', hcard]; field_simp [hn_ne, hn₂_ne, hch_ne]
  · have h1 : ∀ s₁ ∈ s.powersetCard n₁, ∑ i ∈ s \ s₁, y i =
        ∑ i ∈ s, (if i ∈ s₁ then (0 : ℝ) else y i) := fun s₁ _ ↦ by
      have hite : ∀ i ∈ s, (if i ∈ s₁ then (0 : ℝ) else y i) =
          (if i ∉ s₁ then y i else 0) := fun i _ ↦ by by_cases hi : i ∈ s₁ <;> simp [hi]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sdiff_eq_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ i ∈ s, ∑ s₁ ∈ s.powersetCard n₁, (if i ∈ s₁ then (0 : ℝ) else y i) =
        ((n - 1).choose n₁ : ℝ) * y i := fun i hi ↦ by
      have h3 := expect_s1_one_elem' hcard (by omega) hn₁n.le hi (0 : ℝ) (y i)
      rw [← choose_ratio_compl' (by omega) hn₁n.le, mul_zero, zero_add, mul_assoc] at h3
      exact mul_left_cancel₀ (inv_ne_zero hch_ne) h3
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]

/-! ### 1. Design-based bias and MSE inference (`\label{app:inference}`, lines 709–805) -/

/-- Unit prediction error `e_i(s₁) = η(x_i, s₁) - y_i` (`designUnbiasML.tex:715`). -/
@[expose] def predError {U : Type*} (y : U → ℝ) (eta : U → Finset U → ℝ)
    (s₁ : Finset U) (i : U) : ℝ :=
  eta i s₁ - y i

/-- Conditional prediction error `B(s₁) = N⁻¹ ∑_{i ∉ s} e_i(s₁)` (`designUnbiasML.tex:715`). -/
@[expose] noncomputable def srbErrorB {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i ∈ Finset.univ \ s, predError y eta s₁ i

/-- Conditional bias predictor `B̂(s₁) = ((N - #s) / (N * #(s \ s₁))) ∑_{i ∈ s₂} e_i(s₁)`
(`designUnbiasML.tex:719`). -/
@[expose] noncomputable def srbBiasEstB {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (((Fintype.card U - #s : ℕ) : ℝ) / ((Fintype.card U : ℝ) * (#(s \ s₁) : ℝ))) *
    ∑ i ∈ s \ s₁, predError y eta s₁ i

/-- Conditional prediction error `B_c(s₁)` of residual-tuned SRB (`designUnbiasML.tex:730`). -/
@[expose] noncomputable def residTunedErrorB {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  srbErrorB y eta s s₁ +
    (((Fintype.card U - #s : ℕ) : ℝ) / (Fintype.card U : ℝ)) * (1 / (#s : ℝ)) *
      ∑ i ∈ s, (y i - eta i s₁)

/-- Conditional bias predictor `B̂_c(s₁) = n₁ (1/n - 1/N) (ē_{s₂}(s₁) - ē_{s₁}(s₁))`
(`designUnbiasML.tex:739`). -/
@[expose] noncomputable def residTunedBiasEstB {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (#s₁ : ℝ) * (1 / (#s : ℝ) - 1 / (Fintype.card U : ℝ)) *
    (sampleMean (predError y eta s₁) (s \ s₁) - sampleMean (predError y eta s₁) s₁)

/-- Conditional prediction error `B_τ(s₁)` of OOB-tuned SRB (`designUnbiasML.tex:787`). -/
@[expose] noncomputable def oobTunedErrorB {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  srbErrorB y eta s s₁ -
    (((Fintype.card U - #s : ℕ) : ℝ) / (Fintype.card U : ℝ)) *
      sampleMean (predError y eta s₁) (s \ s₁)

/-- Conditional variance estimator `v₂ = V̂_s(ē_{s₂}(s₁) | s₁)` (`designUnbiasML.tex:755`). -/
@[expose] noncomputable def v2 {U : Type*}
    (N n₁ n₂ : ℕ) (s₂ : Finset U) (e : U → ℝ) : ℝ :=
  (1 / (n₂ : ℝ) - 1 / ((N - n₁ : ℕ) : ℝ)) * (1 / ((n₂ - 1 : ℕ) : ℝ)) *
    ∑ i ∈ s₂, (e i - sampleMean e s₂) ^ 2

/-- First-order conditional inclusion probability `π_{2i} = n₂ / (N - n₁)`
(`designUnbiasML.tex:717, 758`). -/
@[expose] noncomputable def oobIncl1 (N n₁ n₂ : ℕ) : ℝ :=
  (n₂ : ℝ) / ((N - n₁ : ℕ) : ℝ)

/-- Second-order conditional inclusion probability `π_{2ij}` (`designUnbiasML.tex:758`). -/
@[expose] noncomputable def oobIncl2 {U : Type*} [DecidableEq U]
    (N n₁ n₂ : ℕ) (i j : U) : ℝ :=
  if i = j then (n₂ : ℝ) / ((N - n₁ : ℕ) : ℝ)
  else ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) / (((N - n₁ : ℕ) : ℝ) * (((N - n₁ : ℕ) : ℝ) - 1))

/-- Conditional MSE estimator `mse(s₁)` of SRB-kNN (`designUnbiasML.tex:749`). -/
@[expose] noncomputable def srbCondMSEEst {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (srbBiasEstB y eta s s₁) ^ 2 -
    (1 - (#s : ℝ) / (Fintype.card U : ℝ)) ^ 2 *
      v2 (Fintype.card U) (#s₁) (#(s \ s₁)) (s \ s₁) (predError y eta s₁) +
    ((#(s \ s₁) : ℝ) / (Fintype.card U : ℝ)) ^ 2 *
      v2 (Fintype.card U) (#s₁) (#(s \ s₁)) (s \ s₁) (predError y eta s₁)

/-- Conditional MSE estimator `mse_c(s₁)` of residual-tuned SRB-kNN (`designUnbiasML.tex:766`). -/
@[expose] noncomputable def residTunedCondMSEEst {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (residTunedBiasEstB y eta s s₁) ^ 2 -
    (#s₁ : ℝ) ^ 2 * (1 / (#s : ℝ) - 1 / (Fintype.card U : ℝ)) ^ 2 *
      v2 (Fintype.card U) (#s₁) (#(s \ s₁)) (s \ s₁) (predError y eta s₁) +
    ((#(s \ s₁) : ℝ) / (#s : ℝ)) ^ 2 *
      v2 (Fintype.card U) (#s₁) (#(s \ s₁)) (s \ s₁) (predError y eta s₁)

/-- Conditional MSE estimator `mse_τ(s₁)` of OOB-tuned SRB-kNN (`designUnbiasML.tex:799`). -/
@[expose] noncomputable def oobTunedCondMSEEst {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) (s s₁ : Finset U) : ℝ :=
  (1 - (#s₁ : ℝ) / (Fintype.card U : ℝ)) ^ 2 *
    v2 (Fintype.card U) (#s₁) (#(s \ s₁)) (s \ s₁) (predError y eta s₁)

/-- Conditional expectation `E_s[h(s) | s₁]` given the training set `s₁`. -/
@[expose] noncomputable def condExpectPGivenS₁ {U : Type*} [Fintype U] [DecidableEq U]
    (d : PQDesign U) (s₁ : Finset U) (h : Finset U → ℝ) : ℝ :=
  (d.marginalF s₁)⁻¹ * ∑ s : Finset U, d.jointProb s₁ s * h s

/-- Conditional variance `V_q[g(s₁) | s]` given the sample `s`. -/
@[expose] noncomputable def condVarQGivenS {U : Type*} [Fintype U] [DecidableEq U]
    (d : PQDesign U) (s : Finset U) (g : Finset U → ℝ) : ℝ :=
  d.condExpectQGivenS s (fun s₁ ↦ (g s₁ - d.condExpectQGivenS s g) ^ 2)

private lemma card_mul_sampleMean {U : Type*} (y : U → ℝ) (s : Finset U) :
    (#s : ℝ) * sampleMean y s = ∑ i ∈ s, y i := by
  rw [sampleMean_def]; by_cases h : #s = 0
  · simp [Finset.card_eq_zero.mp h]
  · simp [h]

private lemma card_compl_mul_sampleMean {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (s : Finset U) :
    ((Fintype.card U - #s : ℕ) : ℝ) * sampleMean y (Finset.univ \ s) =
      ∑ i ∈ Finset.univ \ s, y i := by
  have hc : #(Finset.univ \ s) = Fintype.card U - #s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
  rw [← hc, card_mul_sampleMean]

/-- Algebraic identity (`designUnbiasML.tex:732–733`) expressing `B_c(s₁)` via subsample means. -/
theorem residTunedErrorB_eq_means {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s s₁ : Finset U} (hs₁ : s₁ ⊆ s) :
    residTunedErrorB y eta s s₁ =
      (((Fintype.card U - #s : ℕ) : ℝ) / (Fintype.card U : ℝ)) *
        sampleMean (predError y eta s₁) (Finset.univ \ s) -
      (1 / (#s : ℝ) - 1 / (Fintype.card U : ℝ)) *
        ((#s₁ : ℝ) * sampleMean (predError y eta s₁) s₁ +
          (#(s \ s₁) : ℝ) * sampleMean (predError y eta s₁) (s \ s₁)) := by
  have hsplit : ∑ i ∈ s, (y i - eta i s₁) =
      -(∑ i ∈ s₁, predError y eta s₁ i + ∑ i ∈ s \ s₁, predError y eta s₁ i) := by
    rw [← Finset.sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hs₁,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [predError]
  rw [div_mul_eq_mul_div, card_compl_mul_sampleMean, card_mul_sampleMean, card_mul_sampleMean]
  by_cases hs : #s = 0
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    have hs₁0 : s₁ = ∅ := Finset.subset_empty.mp (hs0 ▸ hs₁)
    subst hs0 hs₁0
    by_cases hU : Fintype.card U = 0
    · simp [hU, residTunedErrorB, srbErrorB,
        Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hU)]
    · simp [residTunedErrorB, srbErrorB, div_eq_inv_mul]
  · have hU_ne : (Fintype.card U : ℝ) ≠ 0 := by
      have : 0 < Fintype.card U := lt_of_lt_of_le (Nat.pos_of_ne_zero hs) (Finset.card_le_univ s)
      exact Nat.cast_ne_zero.mpr this.ne'
    have hs_ne : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    simp only [residTunedErrorB, srbErrorB, hsplit, Nat.cast_sub (Finset.card_le_univ s)]
    field_simp [hU_ne, hs_ne]; ring

/-- Algebraic identity (`designUnbiasML.tex:737–739`) for `B̂_c(s₁)`. -/
theorem residTunedBiasEstB_eq {U : Type*} [Fintype U] [DecidableEq U]
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s s₁ : Finset U} (hs₁ : s₁ ⊆ s) :
    residTunedBiasEstB y eta s s₁ =
      (1 - (#s : ℝ) / (Fintype.card U : ℝ)) * sampleMean (predError y eta s₁) (s \ s₁) -
      (1 / (#s : ℝ) - 1 / (Fintype.card U : ℝ)) *
        ((#s₁ : ℝ) * sampleMean (predError y eta s₁) s₁ +
          (#(s \ s₁) : ℝ) * sampleMean (predError y eta s₁) (s \ s₁)) := by
  have hcard_sum : (#(s \ s₁) : ℝ) + (#s₁ : ℝ) = (#s : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hs₁
  by_cases hs : #s = 0
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    have hs₁0 : s₁ = ∅ := Finset.subset_empty.mp (hs0 ▸ hs₁)
    subst hs0 hs₁0; simp [residTunedBiasEstB, sampleMean_def]
  · have hU_ne : (Fintype.card U : ℝ) ≠ 0 := by
      have : 0 < Fintype.card U := lt_of_lt_of_le (Nat.pos_of_ne_zero hs) (Finset.card_le_univ s)
      exact Nat.cast_ne_zero.mpr this.ne'
    have hs_ne : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    simp only [residTunedBiasEstB]; field_simp [hU_ne, hs_ne]; rw [← hcard_sum]; ring

/-- Identity (`designUnbiasML.tex:724–725`, `\eqref{biasSRBkNN}`): `E_q[B̂(s₁) | s]` equals the
out-of-bag residual average `((N - n) / (N n)) ∑_{i ∈ s} (η̇(x_i, s) - y_i)`. -/
theorem srbBiasEst_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s : Finset U} (hcard : #s = n) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.condExpectQGivenS s (fun s₁ ↦ srbBiasEstB y eta s s₁) =
      (((Fintype.card U - n : ℕ) : ℝ) / ((Fintype.card U : ℝ) * (n : ℝ))) *
        ∑ i ∈ s, (d.condExpectQGivenOOB s i (fun s₁ ↦ eta i s₁) - y i) := by
  intro d; dsimp only [d]
  obtain ⟨_, hoob, hconst_y⟩ := srs_oob_helpers' hn₁ hn₁n hnN hcard
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, sum_srsSubsampleProb_mul', hcard,
    Finset.sum_congr rfl fun i hi ↦ congrArg (· - y i) (hoob i hi (fun s₁ ↦ eta i s₁)),
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ s₁ ∈ s.powersetCard n₁,
      ∑ i ∈ s, (if i ∈ s \ s₁ then eta i s₁ else 0) = ∑ i ∈ s \ s₁, eta i s₁ := fun s₁ _ ↦ by
    rw [← Finset.sum_filter]; congr 1; ext i; simp only [mem_filter, mem_sdiff]; tauto
  have hrew_lhs : ∑ s₁ ∈ s.powersetCard n₁, srbBiasEstB y eta s s₁ =
      (((Fintype.card U - n : ℕ) : ℝ) / ((Fintype.card U : ℝ) * ((n - n₁ : ℕ) : ℝ))) *
        (∑ s₁ ∈ s.powersetCard n₁, ∑ i ∈ s \ s₁, eta i s₁ -
          ∑ s₁ ∈ s.powersetCard n₁, ∑ i ∈ s \ s₁, y i) := by
    have h1 : ∀ s₁ ∈ s.powersetCard n₁, srbBiasEstB y eta s s₁ =
        (((Fintype.card U - n : ℕ) : ℝ) / ((Fintype.card U : ℝ) * ((n - n₁ : ℕ) : ℝ))) *
          ((∑ i ∈ s \ s₁, eta i s₁) - ∑ i ∈ s \ s₁, y i) := fun s₁ hs₁ ↦ by
      have hc2 : #(s \ s₁) = n - n₁ := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs₁).1, hcard,
          (Finset.mem_powersetCard.mp hs₁).2]
      simp only [srbBiasEstB, predError, hcard, hc2, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcr := choose_ratio_compl' (by omega : 1 ≤ n) hn₁n.le
  field_simp [hn_ne, hch_ne] at hcr
  rw [Finset.sum_congr rfl hinner, hrew_lhs, hconst_y]
  field_simp [hN_ne, hn_ne, hn₂_ne, hch_ne]
  linear_combination -(∑ i ∈ s, y i) * (((Fintype.card U - n : ℕ) : ℝ) * hcr)

/-- Full Horvitz-Thompson variance identity (`designUnbiasML.tex:756` with `N⁻²` and
`(π₂ᵢ π₂ⱼ)⁻¹` Horvitz-Thompson weights, whereas `N⁻²` alone yields `(n₂ / N)² v₂`):
`(1 / N²) ∑_{i, j ∈ s₂} (1 / (π₂ᵢ π₂ⱼ)) (1 - π₂ᵢ π₂ⱼ / π₂ᵢⱼ) e_i e_j = ((N - n₁) / N)² v₂`. -/
theorem htVarOutOfSampleError_eq {U : Type*} [DecidableEq U]
    {N n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (hn₂N : n₂ < N - n₁)
    {s₂ : Finset U} (hcard : #s₂ = n₂) (e : U → ℝ) :
    (1 / (N : ℝ) ^ 2) *
        ∑ i ∈ s₂, ∑ j ∈ s₂,
          (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
            (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i j) * e i * e j =
      (((N - n₁ : ℕ) : ℝ) / (N : ℝ)) ^ 2 * v2 N n₁ n₂ s₂ e := by
  have hM : 3 ≤ N - n₁ := by omega
  have hM_ne : ((N - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1_ne : ((N - n₁ : ℕ) : ℝ) - 1 ≠ 0 := nat_sub_one_ne_zero' (by omega : 2 ≤ N - n₁)
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂1_ne : (n₂ : ℝ) - 1 ≠ 0 := nat_sub_one_ne_zero' hn₂
  let cDiag := (((N - n₁ : ℕ) : ℝ) * (((N - n₁ : ℕ) : ℝ) - (n₂ : ℝ))) / ((n₂ : ℝ) ^ 2)
  let cOff := -(((N - n₁ : ℕ) : ℝ) * (((N - n₁ : ℕ) : ℝ) - (n₂ : ℝ))) /
    ((n₂ : ℝ) ^ 2 * ((n₂ : ℝ) - 1))
  have hdiag : ∀ i : U,
      (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
        (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i i) = cDiag := fun i ↦ by
    dsimp [cDiag]; simp only [oobIncl2, ↓reduceIte, oobIncl1]; field_simp [hM_ne, hn₂_ne]
  have hoff : ∀ i j : U, i ≠ j →
      (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
        (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i j) =
      cOff := fun i j hij ↦ by
    dsimp [cOff]; simp only [oobIncl2, hij, ↓reduceIte, oobIncl1]
    field_simp [hM_ne, hM1_ne, hn₂_ne, hn₂1_ne]; ring
  have hinner : ∀ i ∈ s₂,
      ∑ j ∈ s₂,
        (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
          (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i j) * e i * e j =
      cDiag * e i ^ 2 + cOff * (e i * (∑ j ∈ s₂, e j) - e i ^ 2) := fun i hi ↦ by
    rw [← Finset.add_sum_erase s₂ _ hi, hdiag]
    have hrest : ∑ j ∈ s₂.erase i,
        (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
          (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i j) * e i * e j =
        cOff * (e i * ∑ j ∈ s₂.erase i, e j) := by
      have hterm : ∀ j ∈ s₂.erase i,
          (1 / (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂)) *
            (1 - (oobIncl1 N n₁ n₂ * oobIncl1 N n₁ n₂) / oobIncl2 N n₁ n₂ i j) * e i * e j =
          cOff * (e i * e j) := fun j hj ↦ by rw [hoff i j (Finset.ne_of_mem_erase hj).symm]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrest, Finset.sum_erase_eq_sub hi]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_sub : ∑ i ∈ s₂, (e i * (∑ j ∈ s₂, e j) - e i ^ 2) =
      (∑ i ∈ s₂, e i) ^ 2 - ∑ i ∈ s₂, e i ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hv2_expand : ∑ i ∈ s₂, (e i - sampleMean e s₂) ^ 2 =
      (∑ i ∈ s₂, e i ^ 2) - (1 / (n₂ : ℝ)) * (∑ i ∈ s₂, e i) ^ 2 := by
    have hterm : ∀ i ∈ s₂, (e i - sampleMean e s₂) ^ 2 =
        e i ^ 2 - 2 * sampleMean e s₂ * e i + sampleMean e s₂ ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul, sampleMean_def, hcard]
    field_simp [hn₂_ne]; ring
  rw [hsum_sub, v2, hv2_expand, Nat.cast_sub (by omega : 1 ≤ n₂), Nat.cast_one]
  dsimp [cDiag, cOff]
  by_cases hN0 : N = 0
  · simp [hN0]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hN_ne, hM_ne, hn₂_ne, hn₂1_ne]; ring

private lemma sdiff_union_props {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁n : n₁ ≤ n) {s₁ s₂ : Finset U} (hs₁ : #s₁ = n₁)
    (hs₂ : s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁)) (e : U → ℝ) :
    #(s₁ ∪ s₂) = n ∧ (s₁ ∪ s₂) \ s₁ = s₂ ∧ #s₂ = n - n₁ ∧
      #(Finset.univ \ (s₁ ∪ s₂)) = Fintype.card U - n ∧
      ∑ i ∈ Finset.univ \ (s₁ ∪ s₂), e i = (∑ i ∈ Finset.univ \ s₁, e i) - ∑ i ∈ s₂, e i := by
  rcases Finset.mem_powersetCard.mp hs₂ with ⟨hs₂_sub, hs₂c⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp (hs₂_sub hx2)).2 hx1
  have hsc : #(s₁ ∪ s₂) = n := by rw [Finset.card_union_of_disjoint hdisj, hs₁, hs₂c]; omega
  have hcompl_s : Finset.univ \ (s₁ ∪ s₂) = (Finset.univ \ s₁) \ s₂ := by ext x; simp
  refine ⟨hsc, Finset.union_sdiff_cancel_left hdisj, hs₂c, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsc]
  · rw [hcompl_s, Finset.sum_sdiff_eq_sub hs₂_sub]

private lemma srsSrs_condExpectPGivenS₁_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    {s₁ : Finset U} (hs₁ : #s₁ = n₁) (h : Finset U → ℝ) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ h =
      (((Fintype.card U - n₁).choose (n - n₁) : ℝ)⁻¹) *
        ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁), h (s₁ ∪ s₂) := by
  intro d
  have hsum_eq : ∀ g : Finset U → ℝ,
      ∑ s : Finset U, d.jointProb s₁ s * g s =
        (((Fintype.card U).choose n : ℝ)⁻¹ * (n.choose n₁ : ℝ)⁻¹) *
          ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁), g (s₁ ∪ s₂) := fun g ↦ by
    have hsplit : ∑ s : Finset U, d.jointProb s₁ s * g s =
        ∑ s ∈ Finset.univ.filter (fun s ↦ s₁ ⊆ s ∧ #s = n),
          (((Fintype.card U).choose n : ℝ)⁻¹ * (n.choose n₁ : ℝ)⁻¹) * g s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [d]; simp only [PQDesign.jointProb_def, srsSrsPQDesign_p, srsSrsPQDesign_q,
        srsSampleProb_def, srsSubsampleProb_def]
      by_cases h1 : #s = n <;> by_cases h2 : s₁ ⊆ s <;> simp [h1, h2, hs₁, mul_comm]
    rw [hsplit, ← Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun s _ ↦ s \ s₁) ?_ ?_ ?_ ?_
    · intro s hs; rcases Finset.mem_filter.mp hs with ⟨_, hs₁s, hsc⟩
      simp only [mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hs₁s, hsc, hs₁]
    · intro a ha b hb hab
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp ha).2.1,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hb).2.1, hab]
    · intro s₂ hs₂
      obtain ⟨hsc, hsdiff, _, _, _⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ (fun _ ↦ 0)
      exact ⟨s₁ ∪ s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left, hsc⟩,
        hsdiff⟩
    · intro s hs; rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hs).2.1]
  have hmarg : d.marginalF s₁ =
      (((Fintype.card U).choose n : ℝ)⁻¹ * (n.choose n₁ : ℝ)⁻¹) *
        ((Fintype.card U - n₁).choose (n - n₁) : ℝ) := by
    rw [PQDesign.marginalF_def]; have h1 := hsum_eq (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_sdiff_of_subset
      (Finset.subset_univ s₁), Finset.card_univ, hs₁, nsmul_eq_mul] at h1; linarith
  have ha_ne : ((Fintype.card U).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hnN.le).ne'
  have hb_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn₁n.le).ne'
  have hch2_ne : ((Fintype.card U - n₁).choose (n - n₁) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [condExpectPGivenS₁, hmarg, hsum_eq h]; field_simp [ha_ne, hb_ne, hch2_ne]

private lemma srsCompl_expect_mean_and_v2 {U : Type*} [Fintype U] [DecidableEq U]
    {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (hn₂M : n₂ ≤ Fintype.card U - n₁)
    {s₁ : Finset U} (hs₁ : #s₁ = n₁) (e : U → ℝ) :
    let M := Fintype.card U - n₁
    (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂, sampleMean e s₂ =
      sampleMean e (Finset.univ \ s₁)) ∧
    (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        v2 (Fintype.card U) n₁ n₂ s₂ e =
      ((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2) := by
  intro M
  have hcompl_card : #(Finset.univ \ s₁) = M := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  let V := ↥(Finset.univ \ s₁)
  have hV_card : Fintype.card V = M := by rw [Fintype.card_coe, hcompl_card]
  let f : V → ℝ := fun v ↦ e v.1
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (M.choose n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn₂M).ne'
  have hmean : ((M.choose n₂ : ℝ)⁻¹) *
      ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂, sampleMean e s₂ =
      sampleMean e (Finset.univ \ s₁) := by
    rw [sum_sub_powersetCard_eq_subtype' (Finset.univ \ s₁)]
    have hterm : ∀ T ∈ (Finset.univ : Finset V).powersetCard n₂,
        sampleMean e (T.map ⟨Subtype.val, Subtype.val_injective⟩) =
          (1 / (n₂ : ℝ)) * ∑ v ∈ T, f v := fun T hT ↦ by
      rw [sampleMean_def, Finset.card_map, (Finset.mem_powersetCard.mp hT).2, Finset.sum_map]; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (1 / (n₂ : ℝ)),
      mul_assoc]
    have htot := srs_expect_sampleTotal' (U := V) (n := n₂) (by omega) (by omega) f
    rw [hV_card] at htot; rw [htot, sampleMean_def, hcompl_card]
    have hsumV : ∑ v : V, f v = ∑ i ∈ Finset.univ \ s₁, e i := by
      rw [← Finset.sum_attach (Finset.univ \ s₁) e]; rfl
    rw [hsumV]; field_simp [hn₂_ne, hM_ne]
  refine ⟨hmean, ?_⟩
  have hM2_ne : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_ne
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hblock : ProbabilityTheory.uniformSubsetMeasure V n₂ =
      ProbabilityTheory.uniformBlockMeasure ((Finset.univ : Finset V).powersetCard n₂) := by
    rw [ProbabilityTheory.uniformSubsetMeasure_def, ProbabilityTheory.uniformBlockMeasure_def]
  have hne_b : ((Finset.univ : Finset V).powersetCard n₂).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [hV_card] using hn₂M)
  have hcard_b : #((Finset.univ : Finset V).powersetCard n₂) = M.choose n₂ := by
    rw [Finset.card_powersetCard, Finset.card_univ, hV_card]
  have hvar_sub :
      (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2) =
      (((M : ℝ) - (n₂ : ℝ)) / ((n₂ : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) - 1))) *
        ((M : ℝ) * ∑ v : V, f v ^ 2 - (∑ v : V, f v) ^ 2) := by
    have hmb := ProbabilityTheory.variance_subsetSampleMean_uniformSubsetMeasure
      (U := V) (n := n₂) hV2 (by omega) (by omega) f
    have hint_mean : ∫ T, ProbabilityTheory.subsetSampleMean id f T ∂
        (ProbabilityTheory.uniformSubsetMeasure V n₂) = sampleMean e (Finset.univ \ s₁) := by
      rw [hblock, ProbabilityTheory.integral_uniformBlockMeasure hne_b, hcard_b]
      have ht : ∑ T ∈ (Finset.univ : Finset V).powersetCard n₂,
          ProbabilityTheory.subsetSampleMean id f T =
          ∑ T ∈ (Finset.univ : Finset V).powersetCard n₂,
            sampleMean e (T.map ⟨Subtype.val, Subtype.val_injective⟩) :=
        Finset.sum_congr rfl fun T hT ↦ by
          simp only [ProbabilityTheory.subsetSampleMean_apply, id_eq, sampleMean_def,
            Finset.card_map, (Finset.mem_powersetCard.mp hT).2, Finset.sum_map, one_div]; rfl
      rw [ht, ← sum_sub_powersetCard_eq_subtype' (Finset.univ \ s₁)]; exact hmean
    have hint_sq : ∫ T, (ProbabilityTheory.subsetSampleMean id f ^ 2) T ∂
        (ProbabilityTheory.uniformSubsetMeasure V n₂) =
        ((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂, sampleMean e s₂ ^ 2 := by
      rw [hblock, ProbabilityTheory.integral_uniformBlockMeasure hne_b, hcard_b,
        sum_sub_powersetCard_eq_subtype' (Finset.univ \ s₁)]
      congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
      simp only [Pi.pow_apply, ProbabilityTheory.subsetSampleMean_apply, id_eq, sampleMean_def,
        Finset.card_map, (Finset.mem_powersetCard.mp hT).2, Finset.sum_map, one_div]; rfl
    have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.uniformSubsetMeasure V n₂) :=
      ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure (by omega)
    have hmem : MeasureTheory.MemLp (ProbabilityTheory.subsetSampleMean id f) 2
        (ProbabilityTheory.uniformSubsetMeasure V n₂) :=
      MeasureTheory.MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
        (∑ T : Finset V, ‖ProbabilityTheory.subsetSampleMean id f T‖)
        (Filter.Eventually.of_forall fun T ↦
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ T))
    rw [ProbabilityTheory.variance_eq_sub hmem, hint_mean, hint_sq, hV_card] at hmb
    have hexp : ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2 =
        (∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂, sampleMean e s₂ ^ 2) -
          (M.choose n₂ : ℝ) * sampleMean e (Finset.univ \ s₁) ^ 2 := by
      have h1 : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
          (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2 =
            sampleMean e s₂ ^ 2 - 2 * sampleMean e (Finset.univ \ s₁) * sampleMean e s₂ +
              sampleMean e (Finset.univ \ s₁) ^ 2 := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard, hcompl_card, nsmul_eq_mul]
      have hsm : ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂, sampleMean e s₂ =
          (M.choose n₂ : ℝ) * sampleMean e (Finset.univ \ s₁) := by
        have := congrArg ((M.choose n₂ : ℝ) * ·) hmean; field_simp [hch_ne] at this; exact this
      rw [hsm]; ring
    rw [hexp, mul_sub]; field_simp [hch_ne] at hmb ⊢; linarith
  have hv2_ht :
      (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        v2 (Fintype.card U) n₁ n₂ s₂ e) =
      (((M : ℝ) - (n₂ : ℝ)) / ((n₂ : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) - 1))) *
        ((M : ℝ) * ∑ v : V, f v ^ 2 - (∑ v : V, f v) ^ 2) := by
    have hht := ProbabilityTheory.integral_uniformSampleVarHT_uniformSubsetMeasure
      (U := V) (q := n₂) hn₂ (by omega) f
    rw [hV_card, hblock, ProbabilityTheory.integral_uniformBlockMeasure hne_b, hcard_b,
      ← hblock] at hht
    have hht_v2 : ∑ T ∈ (Finset.univ : Finset V).powersetCard n₂,
        ProbabilityTheory.uniformSampleVarHT M n₂ T f =
        (M : ℝ) ^ 2 * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
          v2 (Fintype.card U) n₁ n₂ s₂ e := by
      rw [sum_sub_powersetCard_eq_subtype' (Finset.univ \ s₁), Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTc : #T = n₂ := (Finset.mem_powersetCard.mp hT).2
      rw [ProbabilityTheory.uniformSampleVarHT_def, v2, Finset.sum_map]
      have hsum_eq : ∑ ℓ ∈ T, (((M : ℝ) / (n₂ : ℝ)) * f ℓ -
          (((M : ℝ) / (n₂ : ℝ)) * ∑ j ∈ T, f j) / (n₂ : ℝ)) ^ 2 =
          ((M : ℝ) / (n₂ : ℝ)) ^ 2 *
            ∑ ℓ ∈ T, (f ℓ - sampleMean e (T.map ⟨Subtype.val, Subtype.val_injective⟩)) ^ 2 := by
        symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [sampleMean_def, Finset.card_map, hTc, Finset.sum_map]; dsimp [f]; ring
      rw [hsum_eq]; dsimp [M, f]
      have hM_ne' : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := hM_ne
      rw [Nat.cast_sub (by omega : 1 ≤ n₂), Nat.cast_one]
      field_simp [hM_ne', hn₂_ne, nat_sub_one_ne_zero' hn₂]; ring
    have hpi : ∀ i : V, ProbabilityTheory.inclusionProb
        (ProbabilityTheory.uniformSubsetMeasure V n₂) id i = (n₂ : ℝ) / (M : ℝ) := fun i ↦ by
      rw [ProbabilityTheory.inclusionProb_uniformSubsetMeasure (by omega) (by omega), hV_card]
    have hfun : ProbabilityTheory.horvitzThompsonEst
        (ProbabilityTheory.uniformSubsetMeasure V n₂) id f =
        fun T ↦ ((M : ℝ) / (n₂ : ℝ)) * ProbabilityTheory.sampleTotal id f T := by
      ext T; rw [ProbabilityTheory.horvitzThompsonEst_eq_inv_mul_sampleTotal hpi]
      field_simp [hM_ne, hn₂_ne]
    rw [hht_v2, hfun, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_sampleTotal_uniformSubsetMeasure
        (U := V) hV2 (by omega) (by omega), hV_card] at hht
    have hdiv := congrArg (((M : ℝ) ^ 2)⁻¹ * ·) hht
    field_simp [hM2_ne, hM_ne, nat_sub_one_ne_zero' (by omega : 2 ≤ M), hn₂_ne] at hdiv ⊢
    linarith
  rw [hv2_ht, hvar_sub]

/-- Conditional unbiasedness of `B̂(s₁)` for `B(s₁)` given `s₁` (`designUnbiasML.tex:720`). -/
theorem srbCondBiasEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s₁ : Finset U} (hs₁ : #s₁ = n₁) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ (fun s ↦ srbBiasEstB y eta s s₁ - srbErrorB y eta s s₁) = 0 := by
  intro d; dsimp only [d]; rw [srsSrs_condExpectPGivenS₁_eq hn₁ hn₁n hnN hs₁]
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((Fintype.card U - n₁).choose (n - n₁) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcompl_card : #(Finset.univ \ s₁) = Fintype.card U - n₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  have hterm : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁),
      srbBiasEstB y eta (s₁ ∪ s₂) s₁ - srbErrorB y eta (s₁ ∪ s₂) s₁ =
        (((Fintype.card U - n₁ : ℕ) : ℝ) / (Fintype.card U : ℝ)) *
          (sampleMean (predError y eta s₁) s₂ -
            sampleMean (predError y eta s₁) (Finset.univ \ s₁)) := fun s₂ hs₂ ↦ by
    obtain ⟨hsc, hsdiff, hs₂c, _, hsum_split⟩ :=
      sdiff_union_props hn₁n.le hs₁ hs₂ (predError y eta s₁)
    have hM_cast : ((Fintype.card U - n₁ : ℕ) : ℝ) =
        ((Fintype.card U - n : ℕ) : ℝ) + ((n - n₁ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Fintype.card U - n₁ = (Fintype.card U - n) + (n - n₁))
    simp only [srbBiasEstB, srbErrorB, hsc, hsdiff, hs₂c, hsum_split, sampleMean_def, hcompl_card]
    field_simp [hN_ne, hn₂_ne, hM_ne]; rw [hM_cast]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_powersetCard, hcompl_card, nsmul_eq_mul, mul_sub, mul_sub,
    show ((Fintype.card U - n₁).choose (n - n₁) : ℝ)⁻¹ *
        ((((Fintype.card U - n₁ : ℕ) : ℝ) / (Fintype.card U : ℝ)) *
          ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁), sampleMean (predError y eta s₁) s₂) =
      (((Fintype.card U - n₁ : ℕ) : ℝ) / (Fintype.card U : ℝ)) *
        (((Fintype.card U - n₁).choose (n - n₁) : ℝ)⁻¹ *
          ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁),
            sampleMean (predError y eta s₁) s₂) by ring,
    (srsCompl_expect_mean_and_v2 hn₂ (by omega) hs₁ (predError y eta s₁)).1]
  field_simp [hch_ne]; ring

/-- Conditional unbiasedness of `B̂_c(s₁)` for `B_c(s₁)` given `s₁` (`\eqref{biasResidTuned}`). -/
theorem residTunedCondBiasEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s₁ : Finset U} (hs₁ : #s₁ = n₁) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ (fun s ↦ residTunedBiasEstB y eta s s₁ - residTunedErrorB y eta s s₁) =
      0 := by
  intro d; dsimp only [d]; rw [srsSrs_condExpectPGivenS₁_eq hn₁ hn₁n hnN hs₁]
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hdiff : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁),
      residTunedBiasEstB y eta (s₁ ∪ s₂) s₁ - residTunedErrorB y eta (s₁ ∪ s₂) s₁ =
        srbBiasEstB y eta (s₁ ∪ s₂) s₁ - srbErrorB y eta (s₁ ∪ s₂) s₁ := fun s₂ hs₂ ↦ by
    obtain ⟨hsc, hsdiff, hs₂c, hcompl_sc, _⟩ :=
      sdiff_union_props hn₁n.le hs₁ hs₂ (predError y eta s₁)
    rw [residTunedBiasEstB_eq y eta Finset.subset_union_left,
      residTunedErrorB_eq_means y eta Finset.subset_union_left]
    simp only [srbBiasEstB, srbErrorB, sampleMean_def, hsc, hsdiff, hs₂c, hcompl_sc,
      Nat.cast_sub hnN.le]
    field_simp [hU_ne, hn₂_ne, hNn_ne]; ring
  rw [Finset.sum_congr rfl hdiff,
    ← srsSrs_condExpectPGivenS₁_eq hn₁ hn₁n hnN hs₁
      (h := fun s ↦ srbBiasEstB y eta s s₁ - srbErrorB y eta s s₁)]
  exact srbCondBiasEst_unbiased hn₁ hn₁n hnN hn₂ y eta hs₁

private lemma srsCompl_mse_master {U : Type*} [Fintype U] [DecidableEq U]
    {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (hn₂M : n₂ ≤ Fintype.card U - n₁)
    {s₁ : Finset U} (hs₁ : #s₁ = n₁) (e : U → ℝ) (B0 c β : ℝ) :
    let M := Fintype.card U - n₁
    (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        ((B0 + c * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) ^ 2 -
          c ^ 2 * v2 (Fintype.card U) n₁ n₂ s₂ e + β ^ 2 * v2 (Fintype.card U) n₁ n₂ s₂ e)) =
      (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (B0 - β * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) ^ 2) := by
  intro M
  have hcompl_card : #(Finset.univ \ s₁) = M := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  have hch_ne : (M.choose n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn₂M).ne'
  obtain ⟨hmean, hv2⟩ := srsCompl_expect_mean_and_v2 hn₂ hn₂M hs₁ e
  have hzero : ((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
      (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, hcompl_card,
      nsmul_eq_mul, mul_sub, hmean]; field_simp [hch_ne]; ring
  have hexp_sq : ∀ k : ℝ, ((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
      (B0 + k * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) ^ 2 =
      B0 ^ 2 + k ^ 2 * (((M.choose n₂ : ℝ)⁻¹) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2) := fun k ↦ by
    have h1 : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (B0 + k * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) ^ 2 =
          B0 ^ 2 + 2 * B0 * k * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) +
            k ^ 2 * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_powersetCard, hcompl_card, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, mul_add, mul_add,
      show (M.choose n₂ : ℝ)⁻¹ * (2 * B0 * k * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) =
        2 * B0 * k * ((M.choose n₂ : ℝ)⁻¹ * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
          (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) by ring, hzero,
      show (M.choose n₂ : ℝ)⁻¹ * (k ^ 2 * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2) =
        k ^ 2 * ((M.choose n₂ : ℝ)⁻¹ * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
          (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁)) ^ 2) by ring]
    field_simp [hch_ne]; ring
  rw [Finset.sum_congr rfl (fun _ _ ↦ show
      (B0 + c * (sampleMean e _ - sampleMean e (Finset.univ \ s₁))) ^ 2 -
        c ^ 2 * v2 (Fintype.card U) n₁ n₂ _ e + β ^ 2 * v2 (Fintype.card U) n₁ n₂ _ e =
      (B0 + c * (sampleMean e _ - sampleMean e (Finset.univ \ s₁))) ^ 2 +
        (β ^ 2 - c ^ 2) * v2 (Fintype.card U) n₁ n₂ _ e by ring),
    Finset.sum_congr rfl (fun _ _ ↦ show
      (B0 - β * (sampleMean e _ - sampleMean e (Finset.univ \ s₁))) ^ 2 =
      (B0 + (-β) * (sampleMean e _ - sampleMean e (Finset.univ \ s₁))) ^ 2 by ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
    show (M.choose n₂ : ℝ)⁻¹ * ((β ^ 2 - c ^ 2) * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
      v2 (Fintype.card U) n₁ n₂ s₂ e) =
      (β ^ 2 - c ^ 2) * ((M.choose n₂ : ℝ)⁻¹ * ∑ s₂ ∈ (Finset.univ \ s₁).powersetCard n₂,
        v2 (Fintype.card U) n₁ n₂ s₂ e) by ring,
    hexp_sq c, hexp_sq (-β), hv2]; ring

private lemma srsSrs_condMSE_eq_master {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    {s₁ : Finset U} (hs₁ : #s₁ = n₁) (e : U → ℝ) (B0 c β : ℝ)
    (est err : Finset U → ℝ)
    (hest : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁),
      est (s₁ ∪ s₂) =
        (B0 + c * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) ^ 2 -
          c ^ 2 * v2 (Fintype.card U) n₁ (n - n₁) s₂ e +
          β ^ 2 * v2 (Fintype.card U) n₁ (n - n₁) s₂ e)
    (herr : ∀ s₂ ∈ (Finset.univ \ s₁).powersetCard (n - n₁),
      err (s₁ ∪ s₂) = B0 - β * (sampleMean e s₂ - sampleMean e (Finset.univ \ s₁))) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ est = condExpectPGivenS₁ d s₁ (fun s ↦ (err s) ^ 2) := by
  intro d; dsimp only [d]
  rw [srsSrs_condExpectPGivenS₁_eq hn₁ hn₁n hnN hs₁,
    srsSrs_condExpectPGivenS₁_eq hn₁ hn₁n hnN hs₁,
    Finset.sum_congr rfl hest,
    Finset.sum_congr rfl fun s₂ hs₂ ↦ congrArg (· ^ 2) (herr s₂ hs₂)]
  exact srsCompl_mse_master hn₂ (by omega) hs₁ e B0 c β

/-- Conditional unbiasedness of `mse(s₁)` for `B(s₁)²` given `s₁` (`designUnbiasML.tex:749`). -/
theorem srbCondMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s₁ : Finset U} (hs₁ : #s₁ = n₁) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ (fun s ↦ srbCondMSEEst y eta s s₁) =
      condExpectPGivenS₁ d s₁ (fun s ↦ (srbErrorB y eta s s₁) ^ 2) := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne' : (n : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (n : ℝ) := by exact_mod_cast hn₁n
    linarith
  have hM_ne : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne' : (Fintype.card U : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast (hn₁n.trans hnN)
    linarith
  have hcompl_card : #(Finset.univ \ s₁) = Fintype.card U - n₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  let e := predError y eta s₁
  let c := 1 - (n : ℝ) / (Fintype.card U : ℝ)
  let β := ((n - n₁ : ℕ) : ℝ) / (Fintype.card U : ℝ)
  let B0 := c * sampleMean e (Finset.univ \ s₁)
  refine srsSrs_condMSE_eq_master hn₁ hn₁n hnN hn₂ hs₁ e B0 c β _ _ (fun s₂ hs₂ ↦ ?_)
    (fun s₂ hs₂ ↦ ?_)
  · obtain ⟨hsc, hsdiff, hs₂c, _, _⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    simp only [srbCondMSEEst, srbBiasEstB, hsc, hsdiff, hs₁, hs₂c, sampleMean_def, B0, c, β, e]
    rw [Nat.cast_sub hnN.le]; field_simp [hN_ne, hn₂_ne]; ring
  · obtain ⟨_, _, hs₂c, _, hsum_split⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    simp only [srbErrorB, sampleMean_def, hsum_split, hcompl_card, hs₂c, B0, c, β, e]
    rw [Nat.cast_sub (by omega : n₁ ≤ Fintype.card U), Nat.cast_sub hn₁n.le]
    field_simp [hN_ne, hn₂_ne, hn₂_ne', hM_ne, hM_ne']; ring

private lemma srsSrs_uncondMSE_of_cond {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (y : U → ℝ) (etaCond : Finset U → U → Finset U → ℝ) (etaBar : U → Finset U → ℝ)
    (condMSE : Finset U → Finset U → ℝ) (condErr : Finset U → Finset U → ℝ)
    (hbar_eq : ∀ s : Finset U, #s = n →
      (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenS s
          (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s) =
        predPopMeanEst y etaBar s)
    (herr_sq : ∀ s s₁ : Finset U, s₁ ⊆ s → #s = n → #s₁ = n₁ →
      (predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s - popMean y) ^ 2 = (condErr s s₁) ^ 2)
    (hcond : ∀ s₁ : Finset U, #s₁ = n₁ →
      condExpectPGivenS₁ (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN) s₁ (fun s ↦ condMSE s s₁) =
        condExpectPGivenS₁ (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN) s₁ (fun s ↦ (condErr s s₁) ^ 2)) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.expectP (fun s ↦
        d.condExpectQGivenS s (fun s₁ ↦ condMSE s s₁) -
          condVarQGivenS d s (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s)) =
      d.expectP (fun s ↦ (predPopMeanEst y etaBar s - popMean y) ^ 2) := by
  intro d
  have hvar_id : ∀ s : Finset U, d.p s ≠ 0 →
      d.condExpectQGivenS s
          (fun s₁ ↦ (predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s - popMean y) ^ 2) -
        condVarQGivenS d s (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s) =
      (predPopMeanEst y etaBar s - popMean y) ^ 2 := by
    intro s hps
    have hcard : #s = n := by
      by_contra hne; dsimp only [d] at hps; simp [srsSrsPQDesign_p, srsSampleProb_def, hne] at hps
    have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hq_mean := hbar_eq s hcard
    let μ := d.condExpectQGivenS s (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s)
    dsimp only [condVarQGivenS]; dsimp only [d]
    rw [PQDesign.condExpectQGivenS_def, PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q,
      ← Finset.sum_sub_distrib]
    have hrew : ∑ s₁ ∈ s.powerset,
        (srsSubsampleProb U n₁ s s₁ *
            (predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s - popMean y) ^ 2 -
          srsSubsampleProb U n₁ s s₁ *
            (predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s - μ) ^ 2) =
        ((#s).choose n₁ : ℝ)⁻¹ * ∑ s₁ ∈ s.powersetCard n₁,
          (2 * (μ - popMean y) * predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s -
            (μ ^ 2 - popMean y ^ 2)) := by
      rw [Finset.sum_congr rfl (fun _ _ ↦ show
          srsSubsampleProb U n₁ s _ *
              (predPopMeanEst y (fun i _ ↦ etaCond s i _) s - popMean y) ^ 2 -
            srsSubsampleProb U n₁ s _ * (predPopMeanEst y (fun i _ ↦ etaCond s i _) s - μ) ^ 2 =
          srsSubsampleProb U n₁ s _ *
            (2 * (μ - popMean y) * predPopMeanEst y (fun i _ ↦ etaCond s i _) s -
              (μ ^ 2 - popMean y ^ 2)) by ring), sum_srsSubsampleProb_mul']
    rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard,
      hcard, nsmul_eq_mul, mul_sub]
    have hμ_def : ((n.choose n₁ : ℝ)⁻¹) *
        ∑ s₁ ∈ s.powersetCard n₁, predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s = μ := by
      dsimp only [μ, d]; rw [PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q,
        sum_srsSubsampleProb_mul', hcard]
    rw [show (n.choose n₁ : ℝ)⁻¹ * (2 * (μ - popMean y) *
        ∑ s₁ ∈ s.powersetCard n₁, predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s) =
        2 * (μ - popMean y) * ((n.choose n₁ : ℝ)⁻¹ *
          ∑ s₁ ∈ s.powersetCard n₁, predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s) by ring,
      hμ_def, show (n.choose n₁ : ℝ)⁻¹ * ((n.choose n₁ : ℝ) * (μ ^ 2 - popMean y ^ 2)) =
        μ ^ 2 - popMean y ^ 2 by field_simp [hch_ne]]
    dsimp only [μ] at hq_mean ⊢; rw [hq_mean]; ring
  have htot : ∀ g : Finset U → Finset U → ℝ,
      d.expectP (fun s ↦ d.condExpectQGivenS s (fun s₁ ↦ g s s₁)) =
        ∑ s₁ ∈ (Finset.univ : Finset U).powersetCard n₁,
          d.marginalF s₁ * condExpectPGivenS₁ d s₁ (fun s ↦ g s s₁) := by
    intro g; rw [PQDesign.expectP_def]
    have h1 : ∀ s : Finset U,
        d.p s * d.condExpectQGivenS s (fun s₁ ↦ g s s₁) =
          ∑ s₁ ∈ (Finset.univ : Finset U).powersetCard n₁, d.jointProb s₁ s * g s s₁ := by
      intro s; rw [PQDesign.condExpectQGivenS_def, Finset.mul_sum]
      have h1a : ∑ s₁ ∈ s.powerset, d.p s * (d.q s s₁ * g s s₁) =
          ∑ s₁ : Finset U, if s₁ ⊆ s then d.jointProb s₁ s * g s s₁ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun s₁ _ ↦ s₁) (fun s₁ hs₁ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_powerset.mp hs₁⟩) (fun _ _ _ _ h ↦ h)
          (fun s₁ hs₁ ↦ ⟨s₁, Finset.mem_powerset.mpr (Finset.mem_filter.mp hs₁).2, rfl⟩)
          (fun s₁ _ ↦ by rw [PQDesign.jointProb_def]; ring)
      have h1b : ∑ s₁ ∈ (Finset.univ : Finset U).powersetCard n₁, d.jointProb s₁ s * g s s₁ =
          ∑ s₁ : Finset U, if #s₁ = n₁ then d.jointProb s₁ s * g s s₁ else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext s₁; simp [mem_powersetCard]
      rw [h1a, h1b]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      dsimp only [d]; simp only [PQDesign.jointProb_def, srsSrsPQDesign_q, srsSubsampleProb_def]
      by_cases hsub : s₁ ⊆ s <;> by_cases hc : #s₁ = n₁ <;> simp [hsub, hc]
    rw [Finset.sum_congr rfl fun s _ ↦ h1 s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    have hmarg_pos : 0 < d.marginalF s₁ := by
      have hs₁c : #s₁ = n₁ := (Finset.mem_powersetCard.mp hs₁).2
      have hcard_compl : n - n₁ ≤ #(Finset.univ \ s₁) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁c]; omega
      obtain ⟨s₂, hs₂_sub, hs₂c⟩ := Finset.exists_subset_card_eq hcard_compl
      obtain ⟨hsc, _, _, _, _⟩ := sdiff_union_props hn₁n.le hs₁c
        (Finset.mem_powersetCard.mpr ⟨hs₂_sub, hs₂c⟩) (fun _ ↦ 0)
      rw [PQDesign.marginalF_def]
      refine Finset.sum_pos' (fun s _ ↦ d.jointProb_nonneg s₁ s) ⟨s₁ ∪ s₂, Finset.mem_univ _, ?_⟩
      dsimp only [d]; simp only [PQDesign.jointProb_def, srsSrsPQDesign_p, srsSrsPQDesign_q,
        srsSampleProb_def, srsSubsampleProb_def, hsc, Finset.subset_union_left, hs₁c,
        and_self, ↓reduceIte]
      have h1 : 0 < (Fintype.card U).choose n := Nat.choose_pos hnN.le
      have h2 : 0 < n.choose n₁ := Nat.choose_pos hn₁n.le
      positivity
    rw [condExpectPGivenS₁, ← mul_assoc, mul_inv_cancel₀ hmarg_pos.ne', one_mul]
  have hmse_eq : d.expectP (fun s ↦ d.condExpectQGivenS s (fun s₁ ↦ condMSE s s₁)) =
      d.expectP (fun s ↦ d.condExpectQGivenS s (fun s₁ ↦ (condErr s s₁) ^ 2)) := by
    rw [htot, htot]; exact Finset.sum_congr rfl fun s₁ hs₁ ↦
      congrArg (d.marginalF s₁ * ·) (hcond s₁ (Finset.mem_powersetCard.mp hs₁).2)
  simp only [PQDesign.expectP_def, mul_sub, Finset.sum_sub_distrib] at hmse_eq ⊢
  rw [hmse_eq, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : d.p s = 0
  · simp [hps]
  · have hcard : #s = n := by
      by_contra hne; dsimp only [d] at hps; simp [srsSrsPQDesign_p, srsSampleProb_def, hne] at hps
    rw [← mul_sub]; congr 1
    have hcongr : d.condExpectQGivenS s (fun s₁ ↦ (condErr s s₁) ^ 2) =
        d.condExpectQGivenS s
          (fun s₁ ↦ (predPopMeanEst y (fun i _ ↦ etaCond s i s₁) s - popMean y) ^ 2) := by
      dsimp only [d]; simp only [PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q,
        sum_srsSubsampleProb_mul', hcard]
      congr 1; refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
      rcases Finset.mem_powersetCard.mp hs₁ with ⟨hs₁s, hs₁c⟩
      exact (herr_sq s s₁ hs₁s hcard hs₁c).symm
    rw [hcongr, hvar_id s hps]

private lemma srsSrs_condExpect_predPopMeanEst {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s : Finset U} (hcard : #s = n) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.condExpectQGivenS s (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ eta i s₁) s) =
      predPopMeanEst y (srbPredictor d eta) s := by
  intro d
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  dsimp only [d]; simp only [predPopMeanEst_def, srbPredictor_def,
    PQDesign.condExpectQGivenS_def, srsSrsPQDesign_q, mul_add]
  rw [Finset.sum_add_distrib, sum_srsSubsampleProb_mul',
    Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_srsSubsampleProb_mul', hcard]; field_simp [hch_ne]

/-- Unconditional design-unbiasedness of `overline{mse}` (`\eqref{mseSRBkNN}`,
`designUnbiasML.tex:760`) for `E_p[(P̂_SRB(s) - P)²]`. -/
theorem srbMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.expectP (fun s ↦
        d.condExpectQGivenS s (fun s₁ ↦ srbCondMSEEst y eta s s₁) -
          condVarQGivenS d s (fun s₁ ↦ predPopMeanEst y (fun i _ ↦ eta i s₁) s)) =
      d.expectP (fun s ↦ (predPopMeanEst y (srbPredictor d eta) s - popMean y) ^ 2) :=
  srsSrs_uncondMSE_of_cond hn₁ hn₁n hnN y (fun _ ↦ eta) (srbPredictor _ eta)
    (srbCondMSEEst y eta) (srbErrorB y eta)
    (fun _ hc ↦ srsSrs_condExpect_predPopMeanEst hn₁ hn₁n hnN y eta hc)
    (fun s s₁ _ _ _ ↦ by
      rw [predPopMeanEst_sub_popMean]; simp only [srbErrorB, predError, Finset.sum_sub_distrib])
    (fun _ hs₁ ↦ srbCondMSEEst_unbiased hn₁ hn₁n hnN hn₂ y eta hs₁)

/-- Conditional unbiasedness of `mse_c(s₁)` for `B_c(s₁)²` given `s₁` (`\eqref{mseResidTuned}`,
`designUnbiasML.tex:766`). -/
theorem residTunedCondMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s₁ : Finset U} (hs₁ : #s₁ = n₁) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ (fun s ↦ residTunedCondMSEEst y eta s s₁) =
      condExpectPGivenS₁ d s₁ (fun s ↦ (residTunedErrorB y eta s s₁) ^ 2) := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne' : (n : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (n : ℝ) := by exact_mod_cast hn₁n
    linarith
  have hM_ne : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn_ne : (Fintype.card U : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hnN
    linarith
  have hM1_ne : (Fintype.card U : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast (hn₁n.trans hnN)
    linarith
  have hcompl_card : #(Finset.univ \ s₁) = Fintype.card U - n₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  let e := predError y eta s₁
  let c := (n₁ : ℝ) * (1 / (n : ℝ) - 1 / (Fintype.card U : ℝ))
  let β := ((n - n₁ : ℕ) : ℝ) / (n : ℝ)
  let B0 := c * (sampleMean e (Finset.univ \ s₁) - sampleMean e s₁)
  refine srsSrs_condMSE_eq_master hn₁ hn₁n hnN hn₂ hs₁ e B0 c β _ _ (fun s₂ hs₂ ↦ ?_)
    (fun s₂ hs₂ ↦ ?_)
  · obtain ⟨hsc, hsdiff, hs₂c, _, _⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    simp only [residTunedCondMSEEst, residTunedBiasEstB, hsc, hsdiff, hs₁, hs₂c, B0, c, β, e]; ring
  · obtain ⟨hsc, hsdiff, hs₂c, hcompl_sc, hsum_split⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    rw [residTunedErrorB_eq_means y eta Finset.subset_union_left]
    simp only [hsc, hsdiff, hs₁, hs₂c, sampleMean_def, hsum_split, hcompl_card, hcompl_sc,
      B0, c, β, e]
    rw [Nat.cast_sub (by omega : n₁ ≤ Fintype.card U), Nat.cast_sub hn₁n.le, Nat.cast_sub hnN.le]
    field_simp [hN_ne, hn_ne, hn₂_ne, hn₂_ne', hM_ne, hNn_ne, hM1_ne]; ring

/-- Unconditional design-unbiasedness of `overline{mse}_c` (`\eqref{mseResidTuned}`,
`designUnbiasML.tex:781`) for the MSE of the residual-tuned SRB predictor. -/
theorem residTunedMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.expectP (fun s ↦
        d.condExpectQGivenS s (fun s₁ ↦ residTunedCondMSEEst y eta s s₁) -
          condVarQGivenS d s (fun s₁ ↦ predPopMeanEst y
            (fun i _ ↦ eta i s₁ - ((1 / (#s : ℝ)) * ∑ k ∈ s, eta k s₁ - sampleMean y s)) s)) =
      d.expectP (fun s ↦
        (predPopMeanEst y (fun i s' ↦
          srbPredictor d eta i s' -
            ((1 / (#s' : ℝ)) * ∑ k ∈ s', srbPredictor d eta k s' - sampleMean y s')) s -
          popMean y) ^ 2) := by
  intro d
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  refine srsSrs_uncondMSE_of_cond hn₁ hn₁n hnN y _ _
    (residTunedCondMSEEst y eta) (residTunedErrorB y eta)
    (fun s hc ↦ ?_) (fun s s₁ _ hc _ ↦ ?_)
    (fun _ hs₁ ↦ residTunedCondMSEEst_unbiased hn₁ hn₁n hnN hn₂ y eta hs₁)
  · dsimp only [d]
    simp only [predPopMeanEst_def, srbPredictor_def, PQDesign.condExpectQGivenS_def,
      srsSrsPQDesign_q, sum_srsSubsampleProb_mul', hc]
    have h1 : ∀ s₁ ∈ s.powersetCard n₁,
        ((1 / (Fintype.card U : ℝ)) *
          (∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s,
            (eta i s₁ - ((1 / (n : ℝ)) * ∑ k ∈ s, eta k s₁ - sampleMean y s)))) =
        (1 / (Fintype.card U : ℝ)) * (∑ i ∈ s, y i) +
          (1 / (Fintype.card U : ℝ)) * (∑ i ∈ Finset.univ \ s, eta i s₁) -
          (1 / (Fintype.card U : ℝ)) * (#(Finset.univ \ s) : ℝ) *
            ((1 / (n : ℝ)) * ∑ k ∈ s, eta k s₁) +
          (1 / (Fintype.card U : ℝ)) * (#(Finset.univ \ s) : ℝ) * sampleMean y s := fun s₁ _ ↦ by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_powersetCard, hc, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := s.powersetCard n₁)]
    field_simp [hch_ne]; ring
  · have hcompl : #(Finset.univ \ s) = Fintype.card U - n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hc]
    rw [predPopMeanEst_sub_popMean]; congr 1
    simp only [residTunedErrorB, srbErrorB, predError, sampleMean_def, Finset.sum_sub_distrib,
      Finset.sum_const, hcompl, hc, nsmul_eq_mul]; ring

/-- Conditional unbiasedness of `mse_τ(s₁)` for `B_τ(s₁)²` given `s₁` (`\eqref{mseOOBTuned}`,
`designUnbiasML.tex:799`). -/
theorem oobTunedCondMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) {s₁ : Finset U} (hs₁ : #s₁ = n₁) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    condExpectPGivenS₁ d s₁ (fun s ↦ oobTunedCondMSEEst y eta s s₁) =
      condExpectPGivenS₁ d s₁ (fun s ↦ (oobTunedErrorB y eta s s₁) ^ 2) := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne' : (n : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (n : ℝ) := by exact_mod_cast hn₁n
    linarith
  have hM_ne : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne' : (Fintype.card U : ℝ) - (n₁ : ℝ) ≠ 0 := by
    have : (n₁ : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast (hn₁n.trans hnN)
    linarith
  have hcompl_card : #(Finset.univ \ s₁) = Fintype.card U - n₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s₁), Finset.card_univ, hs₁]
  let e := predError y eta s₁
  let β := 1 - (n₁ : ℝ) / (Fintype.card U : ℝ)
  refine srsSrs_condMSE_eq_master hn₁ hn₁n hnN hn₂ hs₁ e 0 0 β _ _ (fun s₂ hs₂ ↦ ?_)
    (fun s₂ hs₂ ↦ ?_)
  · obtain ⟨_, hsdiff, hs₂c, _, _⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    simp only [oobTunedCondMSEEst, hsdiff, hs₁, hs₂c, β, e]; ring
  · obtain ⟨hsc, hsdiff, hs₂c, _, hsum_split⟩ := sdiff_union_props hn₁n.le hs₁ hs₂ e
    simp only [oobTunedErrorB, srbErrorB, sampleMean_def, hsc, hsdiff, hs₂c, hsum_split,
      hcompl_card, β, e]
    rw [Nat.cast_sub (by omega : n₁ ≤ Fintype.card U), Nat.cast_sub hn₁n.le, Nat.cast_sub hnN.le]
    field_simp [hN_ne, hn₂_ne, hn₂_ne', hM_ne, hM_ne']; ring

/-- Unconditional design-unbiasedness of `overline{mse}_τ` (`\eqref{mseOOBTuned}`,
`designUnbiasML.tex:803`) for the MSE of the OOB-tuned SRB predictor. -/
theorem oobTunedMSEEst_unbiased {U : Type*} [Fintype U] [DecidableEq U]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (hn₂ : 2 ≤ n - n₁)
    (y : U → ℝ) (eta : U → Finset U → ℝ) :
    let d := srsSrsPQDesign U n n₁ hn₁ hn₁n hnN
    d.expectP (fun s ↦
        d.condExpectQGivenS s (fun s₁ ↦ oobTunedCondMSEEst y eta s s₁) -
          condVarQGivenS d s (fun s₁ ↦ predPopMeanEst y
            (fun i _ ↦ eta i s₁ - sampleMean (predError y eta s₁) (s \ s₁)) s)) =
      d.expectP (fun s ↦
        (predPopMeanEst y (fun i s' ↦
          srbPredictor d eta i s' -
            ((1 / (#s' : ℝ)) * ∑ k ∈ s', d.condExpectQGivenOOB s' k (fun s₁ ↦ eta k s₁) -
              sampleMean y s')) s -
          popMean y) ^ 2) := by
  intro d
  let hoob := fun s hc ↦ (srs_oob_helpers' hn₁ hn₁n hnN (s := s) hc).2.1
  let hconst_y := fun s hc ↦ (srs_oob_helpers' hn₁ hn₁n hnN (s := s) hc).2.2
  have hch_ne : (n.choose n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine srsSrs_uncondMSE_of_cond hn₁ hn₁n hnN y _ _
    (oobTunedCondMSEEst y eta) (oobTunedErrorB y eta)
    (fun s hc ↦ ?_) (fun s s₁ _ hc _ ↦ ?_)
    (fun _ hs₁ ↦ oobTunedCondMSEEst_unbiased hn₁ hn₁n hnN hn₂ y eta hs₁)
  · dsimp only [d]
    simp only [predPopMeanEst_def, srbPredictor_def, PQDesign.condExpectQGivenS_def,
      srsSrsPQDesign_q, sum_srsSubsampleProb_mul', hc]
    have hshift : ((n.choose n₁ : ℝ)⁻¹) *
        ∑ s₁ ∈ s.powersetCard n₁, sampleMean (predError y eta s₁) (s \ s₁) =
        (1 / (n : ℝ)) * ∑ k ∈ s,
          (srsSrsPQDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenOOB s k (fun s₁ ↦ eta k s₁) -
        sampleMean y s := by
      rw [Finset.sum_congr rfl fun k hk ↦ hoob s hc k hk (fun s₁ ↦ eta k s₁),
        ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ s₁ ∈ s.powersetCard n₁,
          ∑ k ∈ s, (if k ∈ s \ s₁ then eta k s₁ else 0) = ∑ k ∈ s \ s₁, eta k s₁ := fun s₁ _ ↦ by
        rw [← Finset.sum_filter]; congr 1; ext k; simp only [mem_filter, mem_sdiff]; tauto
      have hterm2 : ∀ s₁ ∈ s.powersetCard n₁,
          sampleMean (predError y eta s₁) (s \ s₁) =
            (1 / ((n - n₁ : ℕ) : ℝ)) * (∑ k ∈ s \ s₁, eta k s₁) -
              (1 / ((n - n₁ : ℕ) : ℝ)) * (∑ i ∈ s \ s₁, y i) := fun s₁ hs₁ ↦ by
        have hc2 : #(s \ s₁) = n - n₁ := by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs₁).1, hc,
            (Finset.mem_powersetCard.mp hs₁).2]
        rw [sampleMean_def, hc2]; simp only [predError, Finset.sum_sub_distrib]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hconst_y s hc y, sampleMean_def, hc]
      have hchooseR :
          (n : ℝ) * ((n - 1).choose n₁ : ℝ) = ((n - n₁ : ℕ) : ℝ) * (n.choose n₁ : ℝ) := by
        exact_mod_cast nat_mul_choose_sub_one_eq' (n := n₁) (by omega)
      field_simp [hn_ne, hn₂_ne, hch_ne]
      rw [sub_mul, show (↑((n - 1).choose n₁) * ∑ i ∈ s, y i) * ↑n =
        (∑ i ∈ s, y i) * (↑n * ↑((n - 1).choose n₁)) by ring, hchooseR]; ring
    have h1 : ∀ s₁ ∈ s.powersetCard n₁,
        ((1 / (Fintype.card U : ℝ)) *
          (∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s,
            (eta i s₁ - sampleMean (predError y eta s₁) (s \ s₁)))) =
        (1 / (Fintype.card U : ℝ)) * (∑ i ∈ s, y i) +
          (1 / (Fintype.card U : ℝ)) * (∑ i ∈ Finset.univ \ s, eta i s₁) -
          (1 / (Fintype.card U : ℝ)) * (#(Finset.univ \ s) : ℝ) *
            sampleMean (predError y eta s₁) (s \ s₁) := fun s₁ _ ↦ by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_powersetCard, hc, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 : (n.choose n₁ : ℝ)⁻¹ *
        ((1 / (Fintype.card U : ℝ)) * (#(Finset.univ \ s) : ℝ) *
          ∑ s₁ ∈ s.powersetCard n₁, sampleMean (predError y eta s₁) (s \ s₁)) =
        (1 / (Fintype.card U : ℝ)) * (#(Finset.univ \ s) : ℝ) *
          ((n.choose n₁ : ℝ)⁻¹ *
            ∑ s₁ ∈ s.powersetCard n₁, sampleMean (predError y eta s₁) (s \ s₁)) := by ring
    rw [mul_sub, h3, hshift]
    field_simp [hch_ne]; ring
  · have hcompl : #(Finset.univ \ s) = Fintype.card U - n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hc]
    rw [predPopMeanEst_sub_popMean]; congr 1
    simp only [oobTunedErrorB, srbErrorB, predError, Finset.sum_sub_distrib, Finset.sum_const,
      hcompl, hc, nsmul_eq_mul]; ring

/-! ### 2. Monte Carlo SRB variance and MSE estimation (`\label{app:MC}`, lines 807–829) -/

/-- Corrected Monte Carlo sample variance `(T - 1)⁻¹ ∑_{t=1}^T (X_t - X̄)²`
(`designUnbiasML.tex:819`). -/
@[expose] noncomputable def mcSampleVar {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  (1 / ((T - 1 : ℕ) : ℝ)) * ∑ t : Fin T, (x t - (1 / (T : ℝ)) * ∑ r : Fin T, x r) ^ 2

/-- Unbiased Monte Carlo SRB MSE estimator `T⁻¹ ∑_{t=1}^T (mse(s₁^{(t)}) - (P̂(s₁^{(t)}) - P̂_MC)²)`
(`designUnbiasML.tex:825`). -/
@[expose] noncomputable def mcSRBMSEEst {T : ℕ} (m : Fin T → ℝ) (p : Fin T → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (m t - (p t - (1 / (T : ℝ)) * ∑ r : Fin T, p r) ^ 2)

private lemma sum_sq_eq_diag_add_offdiag {T : ℕ} (z : Fin T → ℝ) :
    (∑ t : Fin T, z t) ^ 2 =
      (∑ t : Fin T, z t ^ 2) + ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁, z t₁ * z t₂ := by
  rw [sq, Finset.sum_mul (Finset.univ : Finset (Fin T)) z (∑ t : Fin T, z t),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun t₁ _ ↦ ?_
  simp only [Finset.mul_sum, pow_two]
  exact (@Finset.add_sum_erase (Fin T) ℝ _ _
    (Finset.univ : Finset (Fin T)) (fun t₂ ↦ z t₁ * z t₂) t₁ (Finset.mem_univ t₁)).symm

private lemma iid_expect_coord {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) {T : ℕ} (t : Fin T) (f : α → ℝ) :
    ∑ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * f (ω t) = ∑ a : α, w a * f a := by
  classical
  have hrew : ∀ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * f (ω t) =
      ∏ r : Fin T, if r = t then w (ω r) * f (ω r) else w (ω r) := fun ω ↦ by
    have h1 := (Finset.mul_prod_erase (Finset.univ : Finset (Fin T)) (fun r ↦ w (ω r))
      (Finset.mem_univ t)).symm
    have h2 := (Finset.mul_prod_erase (Finset.univ : Finset (Fin T))
      (fun r ↦ if r = t then w (ω r) * f (ω r) else w (ω r)) (Finset.mem_univ t)).symm
    have her : ∏ r ∈ Finset.univ.erase t, (if r = t then w (ω r) * f (ω r) else w (ω r)) =
        ∏ r ∈ Finset.univ.erase t, w (ω r) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
    rw [h1, h2, her]; simp only [↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun ω _ ↦ hrew ω,
    ← Fintype.prod_sum (fun r a ↦ if r = t then w a * f a else w a), Finset.prod_eq_single t]
  · simp
  · intro r _ hrt; simp [hrt, hw]
  · intro h; exact False.elim (h (Finset.mem_univ t))

private lemma iid_expect_two_coords {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) {T : ℕ} {t₁ t₂ : Fin T} (hne : t₁ ≠ t₂)
    (f₁ f₂ : α → ℝ) :
    ∑ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * (f₁ (ω t₁) * f₂ (ω t₂)) =
      (∑ a : α, w a * f₁ a) * (∑ a : α, w a * f₂ a) := by
  classical
  have hrew : ∀ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * (f₁ (ω t₁) * f₂ (ω t₂)) =
      ∏ r : Fin T,
        if r = t₁ then w (ω r) * f₁ (ω r) else if r = t₂ then w (ω r) * f₂ (ω r) else w (ω r) := by
    intro ω
    have h1 := (Finset.mul_prod_erase Finset.univ (fun r ↦ w (ω r)) (Finset.mem_univ t₁)).symm
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase t₁) (fun r ↦ w (ω r))
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)).symm
    have hprod : ∏ r : Fin T,
        (if r = t₁ then w (ω r) * f₁ (ω r) else if r = t₂ then w (ω r) * f₂ (ω r) else w (ω r)) =
        (w (ω t₁) * f₁ (ω t₁)) * ((w (ω t₂) * f₂ (ω t₂)) *
          ∏ r ∈ (Finset.univ.erase t₁).erase t₂, w (ω r)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
      simp only [↓reduceIte, hne.symm]; congr 2
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr2 := (Finset.mem_erase.mp hr).1
      have hr1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hr1, hr2]
    rw [hprod, h1, h2]; ring
  rw [Finset.sum_congr rfl fun ω _ ↦ hrew ω,
    ← Fintype.prod_sum
      (fun r a ↦ if r = t₁ then w a * f₁ a else if r = t₂ then w a * f₂ a else w a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
  simp only [↓reduceIte, hne.symm]
  have hrest : ∏ r ∈ (Finset.univ.erase t₁).erase t₂,
      ∑ a : α, (if r = t₁ then w a * f₁ a else if r = t₂ then w a * f₂ a else w a) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hr2 := (Finset.mem_erase.mp hr).1
    have hr1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [hr1, hr2, hw]
  rw [hrest, mul_one]

/-- Unbiasedness of the Monte Carlo sample variance `mcSampleVar` for `σ_q²` across `T ≥ 2`
i.i.d. draws (`designUnbiasML.tex:819`). -/
theorem mcVarQEst_unbiased {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) {T : ℕ} (hT : 2 ≤ T) (g : α → ℝ) :
    ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) * mcSampleVar (fun t ↦ g (ω t)) =
      ∑ a : α, w a * (g a - ∑ b : α, w b * g b) ^ 2 := by
  let μ := ∑ b : α, w b * g b
  let σ2 := ∑ a : α, w a * (g a - μ) ^ 2
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_ne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hcent_zero : ∑ a : α, w a * (g a - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw]; dsimp [μ]; ring
  have hdet : ∀ x : Fin T → ℝ,
      mcSampleVar x = (1 / ((T - 1 : ℕ) : ℝ)) *
        ((1 - 1 / (T : ℝ)) * ∑ t : Fin T, (x t - μ) ^ 2 -
          (1 / (T : ℝ)) * ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
            (x t₁ - μ) * (x t₂ - μ)) := fun x ↦ by
    let xbar := (1 / (T : ℝ)) * ∑ r : Fin T, x r
    have hsum_c : ∑ t : Fin T, (x t - μ) = (T : ℝ) * (xbar - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp [xbar]; field_simp [hT_ne]
    have h1 : ∑ t : Fin T, (x t - xbar) ^ 2 =
        (∑ t : Fin T, (x t - μ) ^ 2) - (T : ℝ) * (xbar - μ) ^ 2 := by
      have ht : ∀ t : Fin T, (x t - xbar) ^ 2 =
          (x t - μ) ^ 2 - 2 * (xbar - μ) * (x t - μ) + (xbar - μ) ^ 2 := fun _ ↦ by ring
      rw [Finset.sum_congr rfl fun t _ ↦ ht t, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hsum_c]; ring
    have h2 := congrArg (· ^ 2) hsum_c
    rw [sum_sq_eq_diag_add_offdiag] at h2
    rw [mcSampleVar, h1]; field_simp [hT_ne] at h2 ⊢; linarith
  rw [Finset.sum_congr rfl fun ω _ ↦
    show (∏ t : Fin T, w (ω t)) * mcSampleVar (fun t ↦ g (ω t)) =
      ((∏ t : Fin T, w (ω t)) * ((1 / ((T - 1 : ℕ) : ℝ)) *
        ((1 - 1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ) ^ 2))) -
      ((∏ t : Fin T, w (ω t)) * ((1 / ((T - 1 : ℕ) : ℝ)) *
        ((1 / (T : ℝ)) * ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
          (g (ω t₁) - μ) * (g (ω t₂) - μ)))) from by
      rw [hdet (fun t ↦ g (ω t))]; ring,
    Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdiag_e : ∑ t : Fin T, ∑ ω : Fin T → α,
      (∏ r : Fin T, w (ω r)) *
        ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 - 1 / (T : ℝ)) * (g (ω t) - μ) ^ 2)) =
      (T : ℝ) * ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 - 1 / (T : ℝ)) * σ2)) := by
    have ht : ∀ t : Fin T, ∑ ω : Fin T → α,
        (∏ r : Fin T, w (ω r)) *
          ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 - 1 / (T : ℝ)) * (g (ω t) - μ) ^ 2)) =
        (1 / ((T - 1 : ℕ) : ℝ)) * ((1 - 1 / (T : ℝ)) * σ2) := fun t ↦ by
      rw [Finset.sum_congr rfl (fun ω _ ↦ show (∏ r : Fin T, w (ω r)) *
          ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 - 1 / (T : ℝ)) * (g (ω t) - μ) ^ 2)) =
          ((1 / ((T - 1 : ℕ) : ℝ)) * (1 - 1 / (T : ℝ))) *
          ((∏ r : Fin T, w (ω r)) * (g (ω t) - μ) ^ 2) by ring), ← Finset.mul_sum,
        iid_expect_coord w hw t (fun a ↦ (g a - μ) ^ 2)]; dsimp [σ2]; ring
    rw [Finset.sum_congr rfl fun t _ ↦ ht t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hoff_e : ∑ ω : Fin T → α, ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
      (∏ r : Fin T, w (ω r)) *
        ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 / (T : ℝ)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ)))) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
    rw [Finset.sum_congr rfl (fun ω _ ↦ show (∏ r : Fin T, w (ω r)) *
        ((1 / ((T - 1 : ℕ) : ℝ)) * ((1 / (T : ℝ)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ)))) =
        ((1 / ((T - 1 : ℕ) : ℝ)) * (1 / (T : ℝ))) *
        ((∏ r : Fin T, w (ω r)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ))) by ring), ← Finset.mul_sum,
      iid_expect_two_coords w hw (Finset.ne_of_mem_erase ht₂).symm
        (fun a ↦ g a - μ) (fun a ↦ g a - μ),
      hcent_zero, zero_mul, mul_zero]
  rw [hdiag_e, hoff_e, sub_zero]; field_simp [hT_ne, hT1_ne]; rw [hT1_cast]

/-- Unbiasedness of the Monte Carlo SRB MSE estimator `mcSRBMSEEst` (`designUnbiasML.tex:825`)
for the conditional MSE of the `T`-replicate Monte Carlo predictor `P̂_MC`. -/
theorem mcSRBMSEEst_unbiased {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) {T : ℕ} (hT : 2 ≤ T)
    (m g : α → ℝ) (θ : ℝ)
    (hm : ∑ a : α, w a * m a = ∑ a : α, w a * (g a - θ) ^ 2) :
    ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) *
        mcSRBMSEEst (fun t ↦ m (ω t)) (fun t ↦ g (ω t)) =
      ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) *
        ((1 / (T : ℝ)) * ∑ t : Fin T, g (ω t) - θ) ^ 2 := by
  let μ := ∑ b : α, w b * g b
  let σ2 := ∑ a : α, w a * (g a - μ) ^ 2
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_ne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hcent_zero : ∑ a : α, w a * (g a - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw]; dsimp [μ]; ring
  have hbias_var : ∑ a : α, w a * (g a - θ) ^ 2 = σ2 + (μ - θ) ^ 2 := by
    have h1 : ∀ a : α, w a * (g a - θ) ^ 2 =
        w a * (g a - μ) ^ 2 + 2 * (μ - θ) * (w a * (g a - μ)) + (μ - θ) ^ 2 * w a := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcent_zero, hw]; dsimp [σ2]; ring
  have hdecomp : ∀ ω : Fin T → α,
      mcSRBMSEEst (fun t ↦ m (ω t)) (fun t ↦ g (ω t)) =
        ((1 / (T : ℝ)) * ∑ t : Fin T, m (ω t)) -
          (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * mcSampleVar (fun t ↦ g (ω t)) := fun ω ↦ by
    rw [mcSRBMSEEst, mcSampleVar, Finset.sum_sub_distrib, mul_sub]; congr 1
    field_simp [hT_ne, hT1_ne]
  have hm_e : ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, m (ω t)) =
      σ2 + (μ - θ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun ω _ ↦ show (∏ t : Fin T, w (ω t)) *
          ((1 / (T : ℝ)) * ∑ t : Fin T, m (ω t)) =
        (1 / (T : ℝ)) * ∑ t : Fin T, (∏ r : Fin T, w (ω r)) * m (ω t) by
          rw [← mul_assoc, mul_comm _ (1 / (T : ℝ)), mul_assoc, Finset.mul_sum]),
      ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun t _ ↦ by rw [iid_expect_coord w hw t m, hm, hbias_var]),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hT_ne]
  have hrhs_e : ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) *
      ((1 / (T : ℝ)) * ∑ t : Fin T, g (ω t) - θ) ^ 2 = σ2 / (T : ℝ) + (μ - θ) ^ 2 := by
    have h1 : ∀ ω : Fin T → α,
        (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, g (ω t) - θ) ^ 2 =
        (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ)) ^ 2 +
          2 * (μ - θ) * ((1 / (T : ℝ)) * ∑ t : Fin T, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ)) +
          (μ - θ) ^ 2 * (∏ t : Fin T, w (ω t)) := fun ω ↦ by
      have hs : (1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ) =
          (1 / (T : ℝ)) * (∑ t : Fin T, g (ω t)) - μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hT_ne]
      rw [hs]; simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hT_ne]; ring
    rw [Finset.sum_congr rfl fun ω _ ↦ h1 ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      ← Fintype.prod_sum (fun _ a ↦ w a)]
    have hprod1 : ∏ t : Fin T, ∑ a : α, w a = 1 := Finset.prod_eq_one fun _ _ ↦ hw
    have hcross0 : ∑ t : Fin T, ∑ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [iid_expect_coord w hw t (fun a ↦ g a - μ), hcent_zero]
    have hvar_e : ∑ ω : Fin T → α,
        (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ)) ^ 2 =
        σ2 / (T : ℝ) := by
      have hsq : ∀ ω : Fin T → α,
          (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ)) ^ 2 =
          (1 / (T : ℝ) ^ 2) * ((∑ t : Fin T, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ) ^ 2) +
            ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
              (∏ r : Fin T, w (ω r)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ))) := fun ω ↦ by
        have hd0 := sum_sq_eq_diag_add_offdiag (fun t : Fin T ↦ g (ω t) - μ)
        have hd1 : (∏ t : Fin T, w (ω t)) * (∑ t : Fin T, (g (ω t) - μ)) ^ 2 =
            (∑ t : Fin T, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ) ^ 2) +
            ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
              (∏ r : Fin T, w (ω r)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ)) := by
          rw [hd0, mul_add, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
            (Finset.sum_congr rfl fun _ _ ↦ ?_)
          rw [Finset.mul_sum]
        calc (∏ t : Fin T, w (ω t)) * ((1 / (T : ℝ)) * ∑ t : Fin T, (g (ω t) - μ)) ^ 2
            = (1 / (T : ℝ) ^ 2) * ((∏ t : Fin T, w (ω t)) * (∑ t : Fin T, (g (ω t) - μ)) ^ 2) := by
                ring
          _ = (1 / (T : ℝ) ^ 2) * ((∑ t : Fin T, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ) ^ 2) +
                ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
                  (∏ r : Fin T, w (ω r)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ))) := by rw [hd1]
      rw [Finset.sum_congr rfl fun ω _ ↦ hsq ω, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_comm]
      have hd : ∑ t : Fin T, ∑ ω : Fin T → α, (∏ r : Fin T, w (ω r)) * (g (ω t) - μ) ^ 2 =
          (T : ℝ) * σ2 := by
        rw [Finset.sum_congr rfl (fun t _ ↦ iid_expect_coord w hw t (fun a ↦ (g a - μ) ^ 2)),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ho : ∑ ω : Fin T → α, ∑ t₁ : Fin T, ∑ t₂ ∈ Finset.univ.erase t₁,
          (∏ r : Fin T, w (ω r)) * ((g (ω t₁) - μ) * (g (ω t₂) - μ)) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
        rw [iid_expect_two_coords w hw (Finset.ne_of_mem_erase ht₂).symm
          (fun a ↦ g a - μ) (fun a ↦ g a - μ), hcent_zero, zero_mul]
      rw [hd, ho, add_zero]; field_simp [hT_ne]
    rw [hvar_e, hcross0, hprod1]; ring
  rw [Finset.sum_congr rfl fun ω _ ↦ congrArg ((∏ t : Fin T, w (ω t)) * ·) (hdecomp ω)]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, hm_e,
    show ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) *
        ((((T - 1 : ℕ) : ℝ) / (T : ℝ)) * mcSampleVar (fun t ↦ g (ω t))) =
        (((T - 1 : ℕ) : ℝ) / (T : ℝ)) *
          ∑ ω : Fin T → α, (∏ t : Fin T, w (ω t)) * mcSampleVar (fun t ↦ g (ω t)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mcVarQEst_unbiased w hw hT g, hrhs_e]; field_simp [hT_ne]; rw [hT1_cast]; dsimp [σ2, μ]; ring

end Papers.arxiv_2606_28795
