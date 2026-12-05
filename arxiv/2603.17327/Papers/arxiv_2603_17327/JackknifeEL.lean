module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17327.EmpiricalLikelihood
public import PaperLib.Statistics.Resampling.Jackknife

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Chebyshev

/-!
# Jackknife Empirical Likelihood Asymptotics for Degree-2 U-Statistics

This module formalizes Jing--Yuan--Zhou's (2009) jackknife empirical likelihood (JEL) asymptotics
for symmetric degree-$2$ $U$-statistics, proving that the delete-one jackknife pseudo-values
$\widehat{V}_k = n U_n - (n - 1) U_{n-1, k}$ satisfy $n^{-1} \sum_{k=1}^n \widehat{V}_k = U_n$
identically for $n \ge 3$ and that the empirical likelihood ratio evaluated on
$(\widehat{V}_1, \dots, \widehat{V}_n)$ converges in distribution to $\chi^2_1$.

## Main declarations

- `uStat2PseudoValues`, `uStat2PseudoValues_succ`: delete-one jackknife pseudo-values for a
  degree-$2$ $U$-statistic.
- `avg_uStat2PseudoValues_eq_empiricalUStat`: exact identity
  $n^{-1} \sum_{k=1}^n \widehat{V}_k = U_n$ for $n \ge 3$.
- `tendstoInDistribution_jelLogRatio_uStat2_chiSquared`: Jing--Yuan--Zhou (2009) $\chi^2_1$
  Wilks theorem for bounded, symmetric, centered, non-degenerate degree-$2$ $U$-statistics.

## Source correspondence

Corresponds to the jackknife empirical likelihood arguments in
`Final_04_March.tex`, Sections 2.3 and 3.3 (Jing, Yuan, and Zhou
2009).
-/

@[expose] public section

namespace Papers.arxiv_2603_17327

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

section JackknifeUStat2

/-- The $k$-th delete-one jackknife pseudo-value
$\widehat{V}_k = n U_n - (n - 1) U_{n-1, k}$ for a degree-$2$ $U$-statistic (`0` for $n = 0$). -/
noncomputable def uStat2PseudoValues {α : Type*} (h : (Fin 2 → α) → ℝ) :
    ∀ {n : ℕ}, (Fin n → α) → Fin n → ℝ
  | 0, _, k => Fin.elim0 k
  | _ + 1, x, k => jackknifePseudoValue (empiricalUStat 2 h) (empiricalUStat 2 h) x k

/-- Unfolding lemma for `uStat2PseudoValues` at sample size `m + 1`. -/
lemma uStat2PseudoValues_succ {α : Type*} (h : (Fin 2 → α) → ℝ) {m : ℕ}
    (x : Fin (m + 1) → α) (k : Fin (m + 1)) :
    uStat2PseudoValues h x k =
      ((m + 1 : ℕ) : ℝ) * empiricalUStat 2 h x -
        (m : ℝ) * empiricalUStat 2 h (k.removeNth x) := by
  simp only [uStat2PseudoValues, jackknifePseudoValue_def, jackknifeReplicate_def, smul_eq_mul]

private lemma sum_jackknifeReplicate_empiricalUStat2 {α : Type*} (h : (Fin 2 → α) → ℝ)
    {m : ℕ} (x : Fin (m + 3) → α) :
    ∑ k : Fin (m + 3), empiricalUStat 2 h (k.removeNth x) =
      ((m + 3 : ℕ) : ℝ) * empiricalUStat 2 h x := by
  simp only [empiricalUStat_def, ← Finset.mul_sum]
  have hsum_swap : ∑ k : Fin (m + 3), ∑ e : Fin 2 ↪o Fin (m + 2), h ((k.removeNth x) ∘ e) =
      ((m + 1 : ℕ) : ℝ) * ∑ e₀ : Fin 2 ↪o Fin (m + 3), h (x ∘ e₀) := by
    have hbi : ∀ k : Fin (m + 3),
        ∑ e : Fin 2 ↪o Fin (m + 2), h ((k.removeNth x) ∘ e) =
          ∑ e₀ ∈ Finset.univ.filter (fun e₀ : Fin 2 ↪o Fin (m + 3) ↦ k ∉ Set.range e₀),
            h (x ∘ e₀) := by
      intro k
      refine Finset.sum_nbij (fun e ↦ e.trans (Fin.succAboveOrderEmb k))
        (fun e _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rintro ⟨i, hi⟩
          exact Fin.succAbove_ne k (e i) hi⟩))
        (fun e₁ _ e₂ _ hEq ↦ DFunLike.ext _ _ fun i ↦
          Fin.succAbove_right_injective (DFunLike.congr_fun hEq i))
        (fun e₀ he₀ ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_coe, Finset.mem_filter, Set.mem_range, not_exists] at he₀
      have hex : ∀ i : Fin 2, ∃ j : Fin (m + 2), k.succAbove j = e₀ i := by
        intro i
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (he₀.2 i)
        exact ⟨j, hj⟩
      choose g hg using hex
      refine ⟨⟨⟨g, fun i j hij ↦ e₀.injective (by rw [← hg i, ← hg j, hij])⟩,
        fun {i j} ↦ ?_⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        DFunLike.ext _ _ fun i ↦ hg i⟩
      change g i ≤ g j ↔ i ≤ j
      rw [← Fin.succAbove_le_succAbove_iff (p := k), hg i, hg j]
      exact e₀.le_iff_le
    simp_rw [hbi, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hcard_not (e₀ : Fin 2 ↪o Fin (m + 3)) :
        (Finset.univ.filter fun k : Fin (m + 3) ↦ k ∉ Set.range e₀).card = m + 1 := by
      have hcomp : (Finset.univ.filter fun k : Fin (m + 3) ↦ k ∉ Set.range e₀) =
          Finset.univ \ Finset.univ.image e₀ := by
        ext k; simp
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ e₀.injective, Finset.card_univ, Fintype.card_fin]
      omega
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcard_not e₀, nsmul_eq_mul]
  rw [hsum_swap]
  have hc1 : (((m + 2).choose 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((m + 3).choose 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hchoose : ((m + 3).choose 2 : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((m + 3 : ℕ) : ℝ) * ((m + 2).choose 2 : ℝ) := by
    have : (m + 3).choose 2 * (m + 1) = (m + 3) * (m + 2).choose 2 := by
      apply Nat.eq_of_mul_eq_mul_right zero_lt_two
      simp only [Nat.choose_two_right]
      have hd1 : 2 ∣ (m + 3) * (m + 3 - 1) := (Nat.even_mul_pred_self (m + 3)).two_dvd
      have hd2 : 2 ∣ (m + 2) * (m + 2 - 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hs1 : m + 3 - 1 = m + 2 := by omega
      have hs2 : m + 2 - 1 = m + 1 := by omega
      calc (m + 3) * (m + 3 - 1) / 2 * (m + 1) * 2
            = ((m + 3) * (m + 3 - 1) / 2 * 2) * (m + 1) := by ring
        _ = (m + 3) * (m + 3 - 1) * (m + 1) := by rw [Nat.div_mul_cancel hd1]
        _ = (m + 3) * ((m + 2) * (m + 2 - 1)) := by rw [hs1, hs2]; ring
        _ = (m + 3) * ((m + 2) * (m + 2 - 1) / 2 * 2) := by rw [Nat.div_mul_cancel hd2]
        _ = (m + 3) * ((m + 2) * (m + 2 - 1) / 2) * 2 := by ring
    exact_mod_cast this
  field_simp [hc1, hc2]
  linear_combination hchoose * (∑ e₀ : Fin 2 ↪o Fin (m + 3), h (x ∘ e₀))

/-- **Exact pseudo-value average identity**: for $n \ge 3$, the arithmetic mean of the jackknife
pseudo-values $\widehat{V}_1, \dots, \widehat{V}_n$ recovers the degree-$2$ $U$-statistic
$U_n$ identically: $n^{-1} \sum_{k=1}^n \widehat{V}_k = U_n$. -/
theorem avg_uStat2PseudoValues_eq_empiricalUStat {α : Type*} (h : (Fin 2 → α) → ℝ)
    {m : ℕ} (x : Fin (m + 3) → α) :
    (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), uStat2PseudoValues h x k =
      empiricalUStat 2 h x := by
  have h1 := avg_jackknifePseudoValue_eq_jackknifeBiasCorrected
    (empiricalUStat 2 h) (empiricalUStat 2 h) x
  have hmean : jackknifeMean (empiricalUStat 2 h) x = empiricalUStat 2 h x := by
    rw [jackknifeMean_def, smul_eq_mul]
    simp only [jackknifeReplicate_apply, sum_jackknifeReplicate_empiricalUStat2]
    have hpos : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  rw [smul_eq_mul, jackknifeBiasCorrected_def, hmean, smul_eq_mul, smul_eq_mul] at h1
  simp only [uStat2PseudoValues] at h1 ⊢
  push_cast at h1 ⊢
  rw [add_assoc] at h1
  norm_num at h1
  linarith

private lemma uStat2PseudoValue_decomp {α : Type*} {h : (Fin 2 → α) → ℝ}
    (hh : IsSymmetricKernel h) {m : ℕ} (x : Fin (m + 3) → α) (k : Fin (m + 3)) :
    uStat2PseudoValues h x k =
      (2 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase k, h ![x k, x j] -
        (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc2 : (((m + 2).choose 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
    have : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
      simp only [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 2)).two_dvd
    have hcast : (((m + 2).choose 2 : ℕ) : ℝ) * 2 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hc3 : (((m + 3).choose 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) / 2 := by
    have : (m + 3).choose 2 * 2 = (m + 3) * (m + 2) := by
      simp only [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 3)).two_dvd
    have hcast : (((m + 3).choose 2 : ℕ) : ℝ) * 2 = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hsplit : ∑ e₀ : Fin 2 ↪o Fin (m + 3), h (x ∘ e₀) =
      (∑ e : Fin 2 ↪o Fin (m + 2), h ((k.removeNth x) ∘ e)) +
        ∑ j ∈ Finset.univ.erase k, h ![x k, x j] := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e₀ : Fin 2 ↪o Fin (m + 3) ↦ k ∉ Set.range e₀)]
    congr 1
    · refine (Finset.sum_nbij (fun e : Fin 2 ↪o Fin (m + 2) ↦ e.trans (Fin.succAboveOrderEmb k))
        (fun e _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rintro ⟨i, hi⟩; exact Fin.succAbove_ne k (e i) hi⟩))
        (fun e₁ _ e₂ _ hEq ↦ DFunLike.ext _ _ fun i ↦
          Fin.succAbove_right_injective (DFunLike.congr_fun hEq i))
        (fun e₀ he₀ ↦ ?_) (fun _ _ ↦ rfl)).symm
      rw [Finset.mem_coe, Finset.mem_filter, Set.mem_range, not_exists] at he₀
      choose g hg using fun i : Fin 2 ↦ Fin.exists_succAbove_eq (he₀.2 i)
      refine ⟨⟨⟨g, fun i j hij ↦ e₀.injective (by rw [← hg i, ← hg j, hij])⟩, fun {i j} ↦ ?_⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), DFunLike.ext _ _ fun i ↦ hg i⟩
      change g i ≤ g j ↔ i ≤ j
      rw [← Fin.succAbove_le_succAbove_iff (p := k), hg i, hg j]
      exact e₀.map_rel_iff
    · refine Finset.sum_nbij
        (fun e₀ : Fin 2 ↪o Fin (m + 3) ↦ if e₀ 0 = k then e₀ 1 else e₀ 0)
        (fun e₀ he₀ ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun j hj ↦ ?_) (fun e₀ he₀ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Set.mem_range] at he₀
        obtain ⟨i, hi⟩ := he₀
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hi
          simp only [hi, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
          rw [← hi]
          exact e₀.injective.ne (by decide)
        · simp only [Fin.mk_one, Fin.isValue] at hi
          have hne : e₀ 0 ≠ k := by rw [← hi]; exact e₀.injective.ne (by decide)
          simp [hne, Finset.mem_erase]
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
          Set.mem_range] at he₁ he₂
        obtain ⟨i₁, hi₁⟩ := he₁
        obtain ⟨i₂, hi₂⟩ := he₂
        dsimp only at hEq
        have heq_set : Set.range e₁ = Set.range e₂ := by
          ext y
          simp only [Set.mem_range]
          have hpair (e : Fin 2 ↪o Fin (m + 3)) (i : Fin 2) (hi : e i = k) :
              (∃ a : Fin 2, e a = y) ↔ y = k ∨ y = (if e 0 = k then e 1 else e 0) := by
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue] at hi
              simp [hi]
              tauto
            · simp only [Fin.mk_one, Fin.isValue] at hi
              have h0 : e 0 ≠ k := by rw [← hi]; exact e.injective.ne (by decide)
              simp [hi, h0]
              tauto
          rw [hpair e₁ i₁ hi₁, hpair e₂ i₂ hi₂, hEq]
        refine DFunLike.ext _ _ fun a ↦ ?_
        obtain ⟨b, hb⟩ : ∃ b : Fin 2, e₂ b = e₁ a := by
          rw [← Set.mem_range, ← heq_set]; exact ⟨a, rfl⟩
        obtain ⟨c, hc⟩ : ∃ c : Fin 2, e₁ c = e₂ a := by
          rw [← Set.mem_range, heq_set]; exact ⟨a, rfl⟩
        fin_cases a
        · exact le_antisymm
            (hc ▸ e₁.monotone (show (0 : Fin 2) ≤ c from Fin.zero_le c))
            (hb ▸ e₂.monotone (show (0 : Fin 2) ≤ b from Fin.zero_le b))
        · exact le_antisymm
            (hb ▸ e₂.monotone (show b ≤ (1 : Fin 2) from Fin.le_last b))
            (hc ▸ e₁.monotone (show c ≤ (1 : Fin 2) from Fin.le_last c))
      · simp only [Finset.mem_coe, Finset.mem_erase] at hj
        rcases lt_or_gt_of_ne hj.1 with hjk | hkj
        · refine ⟨OrderEmbedding.ofStrictMono ![j, k] (fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all),
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_not.mpr ⟨1, rfl⟩⟩), ?_⟩
          change (if ![j, k] 0 = k then ![j, k] 1 else ![j, k] 0) = j
          simp [hj.1]
        · refine ⟨OrderEmbedding.ofStrictMono ![k, j] (fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all),
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_not.mpr ⟨0, rfl⟩⟩), ?_⟩
          change (if ![k, j] 0 = k then ![k, j] 1 else ![k, j] 0) = j
          simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Set.mem_range] at he₀
        obtain ⟨i, hi⟩ := he₀
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hi
          simp only [hi, ↓reduceIte]
          congr 1; funext a; fin_cases a <;> simp [hi]
        · simp only [Fin.mk_one, Fin.isValue] at hi
          have h0 : e₀ 0 ≠ k := by rw [← hi]; exact e₀.injective.ne (by decide)
          simp only [h0, ↓reduceIte]
          have hsym := hh (Equiv.swap 0 1) (x ∘ e₀)
          rw [← hsym]
          congr 1; funext a; fin_cases a <;> simp [hi]
  rw [uStat2PseudoValues_succ]
  simp only [empiricalUStat_def]
  rw [hc2, hc3, hsplit]
  field_simp [hm1, hm2, hm3]
  push_cast
  ring

private lemma abs_uStat2PseudoValues_le {α : Type*} {h : (Fin 2 → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    {m : ℕ} (x : Fin (m + 3) → α) (k : Fin (m + 3)) :
    |uStat2PseudoValues h x k| ≤ 7 * M := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [uStat2PseudoValue_decomp hh_sym x k]
  have h1 : |(2 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase k, h ![x k, x j]| ≤ 4 * M := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hsum_le : |∑ j ∈ Finset.univ.erase k, h ![x k, x j]| ≤ ((m + 2 : ℕ) : ℝ) * M := by
      calc |∑ j ∈ Finset.univ.erase k, h ![x k, x j]|
            ≤ ∑ j ∈ Finset.univ.erase k, |h ![x k, x j]| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.univ.erase k, M := Finset.sum_le_sum fun _ _ ↦ hM _
        _ = ((m + 2 : ℕ) : ℝ) * M := by
              simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), nsmul_eq_mul]
    calc (2 / ((m + 1 : ℕ) : ℝ)) * |∑ j ∈ Finset.univ.erase k, h ![x k, x j]|
          ≤ (2 / ((m + 1 : ℕ) : ℝ)) * (((m + 2 : ℕ) : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 4 * M := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
            push_cast; nlinarith
  have h2 : |(((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x| ≤ 3 * M := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hu_le : |empiricalUStat 2 h x| ≤ M := by
      rw [empiricalUStat_def, abs_mul, abs_of_nonneg (by positivity)]
      calc (((m + 3).choose 2 : ℕ) : ℝ)⁻¹ * |∑ e : Fin 2 ↪o Fin (m + 3), h (x ∘ e)|
            ≤ (((m + 3).choose 2 : ℕ) : ℝ)⁻¹ *
                ∑ e : Fin 2 ↪o Fin (m + 3), |h (x ∘ e)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (((m + 3).choose 2 : ℕ) : ℝ)⁻¹ *
                ∑ _ : Fin 2 ↪o Fin (m + 3), M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hM _) (by positivity)
        _ = M := by
              rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
                ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ m + 3)).ne'),
                one_mul]
    calc (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * |empiricalUStat 2 h x|
          ≤ (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * M :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ ≤ 3 * M := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
            push_cast; nlinarith
  linarith [abs_sub ((2 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase k, h ![x k, x j])
    ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x)]

private lemma integral_uStat2Proj1_pair_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (hmean : uStatMean μ h = 0)
    (a : α) :
    ∫ b, h ![a, b] ∂μ = uStatProj1 μ h a := by
  have hh_int : Integrable h (Measure.pi fun _ : Fin 2 ↦ μ) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable M (ae_of_all _ hM)
  rw [uStatProj1_eq_integral_finCons μ h a, hmean, sub_zero]
  have hcons_eq : (fun u : Fin 1 → α ↦ h (Fin.cons a u)) =
      (fun b : α ↦ h ![a, b]) ∘ (MeasurableEquiv.funUnique (Fin 1) α) := by
    funext u; congr 1; funext i; fin_cases i <;> rfl
  rw [hcons_eq]
  dsimp only [Function.comp_def]
  exact ((measurePreserving_funUnique μ (Fin 1)).integral_comp'
    (g := fun b : α ↦ h ![a, b])).symm

private lemma integral_sq_sum_pair_sub_proj1_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0) {m : ℕ} (k : Fin (m + 3)) :
    ∫ x : Fin (m + 3) → α,
      (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - uStatProj1 μ h (x k))) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 3) ↦ μ) ≤ ((m + 2 : ℕ) : ℝ) * (9 * M ^ 2) := by
  let πn := Measure.pi fun _ : Fin (m + 3) ↦ μ
  let g := uStatProj1 μ h
  have hpair_meas : Measurable (fun p : α × α ↦ h ![p.1, p.2]) :=
    hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd)
  have hg_meas : Measurable g := by
    have heq : g = fun a ↦ ∫ b, h ![a, b] ∂μ :=
      funext fun a ↦ (integral_uStat2Proj1_pair_eq μ hh_meas hM hmean a).symm
    rw [heq]
    exact hpair_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hg_bdd : ∀ a, |g a| ≤ 2 * M := by
    intro a
    dsimp [g]
    rw [← integral_uStat2Proj1_pair_eq μ hh_meas hM hmean a]
    calc |∫ b, h ![a, b] ∂μ| = ‖∫ b, h ![a, b] ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ b, ‖h ![a, b]‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, M ∂μ := integral_mono
            (Integrable.of_bound
              ((hpair_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
              M (ae_of_all _ fun _ ↦ by simpa using hM _))
            (integrable_const (μ := μ) M) (fun b ↦ by simpa using hM _)
      _ = M := by simp
      _ ≤ 2 * M := by linarith
  let f (j : Fin (m + 3)) (x : Fin (m + 3) → α) : ℝ := h ![x k, x j] - g (x k)
  have hf_meas (j : Fin (m + 3)) : Measurable (f j) :=
    (hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_pi_apply k
      · exact measurable_pi_apply j)).sub (hg_meas.comp (measurable_pi_apply k))
  have hf_bdd (j : Fin (m + 3)) (x : Fin (m + 3) → α) : |f j x| ≤ 3 * M := by
    dsimp [f]
    calc |h ![x k, x j] - g (x k)| ≤ |h ![x k, x j]| + |g (x k)| := abs_sub _ _
      _ ≤ M + 2 * M := add_le_add (hM _) (hg_bdd _)
      _ = 3 * M := by ring
  have hprod_int (j₁ j₂ : Fin (m + 3)) : Integrable (fun x ↦ f j₁ x * f j₂ x) πn :=
    Integrable.of_bound ((hf_meas j₁).mul (hf_meas j₂)).aestronglyMeasurable ((3 * M) ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |f j₁ x| * |f j₂ x| ≤ (3 * M) * (3 * M) := by
              gcongr
              · exact hf_bdd j₁ x
              · exact hf_bdd j₂ x
          _ = (3 * M) ^ 2 := by ring)
  have hsq_expand (x : Fin (m + 3) → α) : (∑ j ∈ Finset.univ.erase k, f j x) ^ 2 =
      ∑ j₁ ∈ Finset.univ.erase k, ∑ j₂ ∈ Finset.univ.erase k, f j₁ x * f j₂ x := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
  have hsq_int : ∫ x, (∑ j ∈ Finset.univ.erase k, f j x) ^ 2 ∂πn =
      ∫ x, ∑ j₁ ∈ Finset.univ.erase k, ∑ j₂ ∈ Finset.univ.erase k, f j₁ x * f j₂ x ∂πn := by
    congr 1; ext x; exact hsq_expand x
  rw [hsq_int]
  rw [integral_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ hprod_int j₁ j₂]
  simp_rw [integral_finsetSum _ fun j₂ _ ↦ hprod_int _ j₂]
  have hoff_zero : ∀ j₁ ∈ Finset.univ.erase k, ∀ j₂ ∈ Finset.univ.erase k,
      j₁ ≠ j₂ → ∫ x, f j₁ x * f j₂ x ∂πn = 0 := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hkj₂ : j₂ ≠ k := (Finset.mem_erase.mp hj₂).1
    let emb := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 3) ↦ α) j₂
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 3) ↦ μ) j₂
    dsimp only [πn]
    have hrew : (∫ x, f j₁ x * f j₂ x ∂Measure.pi fun _ : Fin (m + 3) ↦ μ) =
        ∫ x, f j₁ (emb.symm (emb x)) * f j₂ (emb.symm (emb x))
          ∂Measure.pi fun _ : Fin (m + 3) ↦ μ := by
      congr 1; ext x; simp
    rw [hrew, hmp.integral_comp' (g := fun p : α × (Fin (m + 2) → α) ↦
      f j₁ (emb.symm p) * f j₂ (emb.symm p))]
    have h_inner : ∀ y : Fin (m + 2) → α,
        ∫ b : α, f j₁ (emb.symm (b, y)) * f j₂ (emb.symm (b, y)) ∂μ = 0 := by
      intro y
      obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hkj₂.symm
      obtain ⟨j₁₀, hj₁₀⟩ := Fin.exists_succAbove_eq hne
      have hk_val (b : α) : emb.symm (b, y) k = y k₀ := by
        dsimp [emb]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, ← hk₀]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 2 + 1) ↦ α) j₂ b y k₀
      have hj₁_val (b : α) : emb.symm (b, y) j₁ = y j₁₀ := by
        dsimp [emb]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, ← hj₁₀]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 2 + 1) ↦ α) j₂ b y j₁₀
      have hj₂_val (b : α) : emb.symm (b, y) j₂ = b := by
        dsimp [emb]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 2 + 1) ↦ α) j₂ b y
      have hfactor (b : α) : f j₁ (emb.symm (b, y)) * f j₂ (emb.symm (b, y)) =
          (h ![y k₀, y j₁₀] - g (y k₀)) * (h ![y k₀, b] - g (y k₀)) := by
        dsimp [f]; rw [hk_val, hj₁_val, hj₂_val]
      simp_rw [hfactor]
      rw [integral_const_mul]
      have h_b0 : ∫ b : α, (h ![y k₀, b] - g (y k₀)) ∂μ = 0 := by
        have hint_b : Integrable (fun b : α ↦ h ![y k₀, b]) μ :=
          Integrable.of_bound
            ((hpair_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M
            (ae_of_all _ fun _ ↦ by simpa using hM _)
        rw [integral_sub hint_b (integrable_const _),
          integral_uStat2Proj1_pair_eq μ hh_meas hM hmean,
          integral_const, probReal_univ, one_smul, sub_self]
      rw [h_b0, mul_zero]
    have hint_emb : Integrable (fun p : α × (Fin (m + 2) → α) ↦
        f j₁ (emb.symm p) * f j₂ (emb.symm p)) (μ.prod (Measure.pi fun _ : Fin (m + 2) ↦ μ)) :=
      MemLp.integrable le_rfl
        ((memLp_one_iff_integrable.mpr (hprod_int j₁ j₂)).comp_measurePreserving hmp.symm)
    rw [integral_prod_symm _ hint_emb]
    simp [h_inner]
  calc ∑ j₁ ∈ Finset.univ.erase k, ∑ j₂ ∈ Finset.univ.erase k, ∫ x, f j₁ x * f j₂ x ∂πn
        = ∑ j₁ ∈ Finset.univ.erase k, ∫ x, f j₁ x * f j₁ x ∂πn := by
            refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
            rw [Finset.sum_eq_single j₁ (fun j₂ hj₂ hne ↦ hoff_zero j₁ hj₁ j₂ hj₂ hne.symm)
              (fun hnot ↦ absurd hj₁ hnot)]
      _ ≤ ∑ _ ∈ Finset.univ.erase k, (9 * M ^ 2) := by
            refine Finset.sum_le_sum fun j₁ _ ↦ ?_
            calc ∫ x, f j₁ x * f j₁ x ∂πn ≤ ∫ _, (9 * M ^ 2) ∂πn :=
                  integral_mono (hprod_int j₁ j₁) (integrable_const _) fun x ↦ by
                    have h1 := hf_bdd j₁ x
                    have h2 : |f j₁ x| ^ 2 ≤ (3 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                    nlinarith [sq_abs (f j₁ x)]
              _ = 9 * M ^ 2 := by simp
      _ = ((m + 2 : ℕ) : ℝ) * (9 * M ^ 2) := by
            simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), nsmul_eq_mul]

private lemma integral_empiricalUStat_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0) (m : ℕ) :
    ∫ x : Fin (m + 3) → α, (empiricalUStat 2 h x) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 3) ↦ μ) ≤ 4 * M ^ 2 / ((m + 3 : ℕ) : ℝ) := by
  let πn := Measure.pi fun _ : Fin (m + 3) ↦ μ
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun y ↦ abs_le.mp (hM y)) hh_meas.aestronglyMeasurable 2
  have hv := variance_empiricalUStat_le (hd := (by decide : 1 ≤ 2))
    (hdn := (by omega : 2 ≤ m + 3))
    measurable_pi_apply (iIndepFun_pi (μ := fun _ : Fin (m + 3) ↦ μ)
      (X := fun _ (a : α) ↦ a) (fun _ ↦ aemeasurable_id))
    hh_meas (fun e ↦ hh2.comp_measurePreserving
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m + 3) ↦ μ)
        e.toEmbedding))
    (V := M ^ 2) fun e ↦ by
      have hmp := TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (m + 3) ↦ μ) e.toEmbedding
      have heq_mean :
          ∫ x : Fin (m + 3) → α, h (fun i ↦ x (e.toEmbedding i))
            ∂(Measure.pi fun _ : Fin (m + 3) ↦ μ) = 0 :=
        ((integral_map hmp.measurable.aemeasurable hh_meas.aestronglyMeasurable).symm).trans
          (by rw [hmp.map_eq]; exact hmean)
      change Var[h ∘ (fun (x : Fin (m + 3) → α) i ↦ x (e.toEmbedding i)); _] ≤ _
      rw [variance_eq_sub (hh2.comp_measurePreserving hmp)]
      simp only [Function.comp_apply, Pi.pow_apply]
      rw [heq_mean, zero_pow two_ne_zero, sub_zero]
      calc ∫ x : Fin (m + 3) → α, (h (fun i ↦ x (e i))) ^ 2 ∂πn
            ≤ ∫ _, M ^ 2 ∂πn := integral_mono
                ((hh2.comp_measurePreserving hmp).integrable_sq) (integrable_const _)
                fun x ↦ by
                  have := pow_le_pow_left₀ (abs_nonneg _) (hM (fun i ↦ x (e i))) 2
                  rwa [sq_abs] at this
          _ = M ^ 2 := by simp
  have hu_mean : ∫ x : Fin (m + 3) → α, empiricalUStat 2 h x ∂πn = 0 := by
    rw [integral_empiricalUStat_eq (d := 2)
      (hdn := (by omega : 2 ≤ m + 3)) fun e ↦
      MemLp.integrable one_le_two (hh2.comp_measurePreserving
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m + 3) ↦ μ)
          e.toEmbedding))]
    have hterm (e : Fin 2 ↪o Fin (m + 3)) :
        ∫ x : Fin (m + 3) → α, h (fun i ↦ x (e.toEmbedding i)) ∂πn = 0 := by
      have hmp := TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (m + 3) ↦ μ) e.toEmbedding
      dsimp only [πn]
      exact ((integral_map hmp.measurable.aemeasurable hh_meas.aestronglyMeasurable).symm).trans
        (by rw [hmp.map_eq]; exact hmean)
    have hterm' (e : Fin 2 ↪o Fin (m + 3)) :
        ∫ x : Fin (m + 3) → α, h (fun i ↦ x (e i)) ∂πn = 0 := hterm e
    simp only [hterm']
    exact fun _ ↦ trivial
  rw [variance_eq_sub (memLp_empiricalUStat fun e ↦ hh2.comp_measurePreserving
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m + 3) ↦ μ)
      e.toEmbedding)),
    hu_mean, zero_pow two_ne_zero, sub_zero] at hv
  exact hv.trans_eq (by norm_num; ring)

private lemma integral_uStat2PseudoValue_sub_two_proj1_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0) {m : ℕ} (k : Fin (m + 3)) :
    ∫ x : Fin (m + 3) → α,
      (uStat2PseudoValues h x k - 2 * uStatProj1 μ h (x k)) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 3) ↦ μ) ≤ 312 * M ^ 2 / ((m + 1 : ℕ) : ℝ) := by
  let πn := Measure.pi fun _ : Fin (m + 3) ↦ μ
  let g := uStatProj1 μ h
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun y ↦ abs_le.mp (hM y)) hh_meas.aestronglyMeasurable 2
  have hg_mem2 : MemLp g 2 μ := memLp_two_uStatProj1 μ hh2
  have hg_bdd : ∀ a, |g a| ≤ 2 * M := by
    intro a
    dsimp [g]
    rw [uStatProj1_def, hmean, sub_zero]
    calc |∫ y, h (Function.update y 0 a) ∂(Measure.pi fun _ : Fin 2 ↦ μ)|
          = ‖∫ y, h (Function.update y 0 a) ∂(Measure.pi fun _ : Fin 2 ↦ μ)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖h (Function.update y 0 a)‖ ∂(Measure.pi fun _ : Fin 2 ↦ μ) :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _, M ∂(Measure.pi fun _ : Fin 2 ↦ μ) :=
            integral_mono
              (Integrable.of_bound
                ((hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
                  fin_cases i
                  · simp
                  · simpa using measurable_pi_apply (1 : Fin 2))).norm.aestronglyMeasurable)
                M (ae_of_all _ fun y ↦ by simpa using hM _))
              (integrable_const M) (fun y ↦ by simp [hM _])
      _ = M := by simp
      _ ≤ 2 * M := by linarith
  have hid (x : Fin (m + 3) → α) :
      uStat2PseudoValues h x k - 2 * g (x k) =
        (2 / ((m + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))) -
          (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x +
          (2 / ((m + 1 : ℕ) : ℝ)) * g (x k) := by
    rw [uStat2PseudoValue_decomp hh_sym x k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hs : m + 3 - 1 = m + 2 := by omega
    rw [hs]
    field_simp [hm1_pos.ne']
    push_cast
    ring
  have hsq_le (x : Fin (m + 3) → α) :
      (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2 ≤
        3 * (((2 / ((m + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k)))) ^ 2 +
          ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x) ^ 2 +
          ((2 / ((m + 1 : ℕ) : ℝ)) * g (x k)) ^ 2) := by
    rw [hid x]
    nlinarith [sq_nonneg ((2 / ((m + 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))) +
      (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x),
      sq_nonneg ((2 / ((m + 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))) -
      (2 / ((m + 1 : ℕ) : ℝ)) * g (x k)),
      sq_nonneg ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x +
      (2 / ((m + 1 : ℕ) : ℝ)) * g (x k))]
  have hmeas_k : AEMeasurable (fun x : Fin (m + 3) → α ↦
      uStat2PseudoValues h x k - 2 * g (x k)) πn := by
    simp only [uStat2PseudoValues_succ]
    exact (((measurable_empiricalUStat hh_meas fun i ↦ measurable_pi_apply i).const_mul _).sub
      ((measurable_empiricalUStat hh_meas fun i ↦
        measurable_pi_apply (k.succAbove i)).const_mul _)).aemeasurable.sub
      ((hg_mem2.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_eval _ k)).aemeasurable.const_mul 2)
  have hmem_diff : MemLp (fun x : Fin (m + 3) → α ↦
      uStat2PseudoValues h x k - 2 * g (x k)) 2 πn := by
    refine memLp_of_bounded (a := -(11 * M)) (b := 11 * M) (ae_of_all _ fun x ↦ ?_)
      hmeas_k.aestronglyMeasurable 2
    have h1 := abs_uStat2PseudoValues_le hh_sym hM_pos hM x k
    have h2 := hg_bdd (x k)
    refine abs_le.mp ?_
    calc |uStat2PseudoValues h x k - 2 * g (x k)|
          ≤ |uStat2PseudoValues h x k| + |2 * g (x k)| := abs_sub _ _
      _ ≤ 7 * M + 4 * M := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ = 11 * M := by ring
  have hint1 : Integrable (fun x : Fin (m + 3) → α ↦
      ((2 / ((m + 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k)))) ^ 2) πn := by
    refine (memLp_of_bounded (a := -(2 * ((m + 2 : ℕ) : ℝ) * (3 * M)))
      (b := 2 * ((m + 2 : ℕ) : ℝ) * (3 * M)) (ae_of_all _ fun x ↦ ?_) ?_ 2).integrable_sq
    · have hb : |(2 / ((m + 1 : ℕ) : ℝ)) *
          (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k)))| ≤
          2 * ((m + 2 : ℕ) : ℝ) * (3 * M) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hdiv_le : 2 / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hm1_pos]; push_cast; linarith
        have hs : |∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))| ≤
            ((m + 2 : ℕ) : ℝ) * (3 * M) := by
          calc |∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))|
                ≤ ∑ j ∈ Finset.univ.erase k, |h ![x k, x j] - g (x k)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.univ.erase k, (3 * M) :=
                  Finset.sum_le_sum fun j _ ↦ by
                    calc |h ![x k, x j] - g (x k)| ≤ |h ![x k, x j]| + |g (x k)| :=
                          abs_sub _ _
                      _ ≤ M + 2 * M := add_le_add (hM _) (hg_bdd _)
                      _ = 3 * M := by ring
            _ = ((m + 2 : ℕ) : ℝ) * (3 * M) := by
                  simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                    nsmul_eq_mul]
        calc (2 / ((m + 1 : ℕ) : ℝ)) *
                |∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))|
              ≤ 2 * (((m + 2 : ℕ) : ℝ) * (3 * M)) :=
                mul_le_mul hdiv_le hs (abs_nonneg _) (by positivity)
          _ = 2 * ((m + 2 : ℕ) : ℝ) * (3 * M) := by ring
      exact abs_le.mp hb
    · refine ((Finset.aemeasurable_fun_sum (Finset.univ.erase k) fun j _ ↦ ?_).const_mul
        _).aestronglyMeasurable
      exact (hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_pi_apply k
        · exact measurable_pi_apply j)).aemeasurable.sub
        (hg_mem2.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_eval _ k)).aemeasurable
  have hint2 : Integrable (fun x : Fin (m + 3) → α ↦
      ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x) ^ 2) πn := by
    simp_rw [mul_pow]
    exact ((memLp_empiricalUStat fun e ↦ hh2.comp_measurePreserving
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m + 3) ↦ μ)
        e.toEmbedding)).integrable_sq).const_mul _
  have hint3 : Integrable (fun x : Fin (m + 3) → α ↦
      ((2 / ((m + 1 : ℕ) : ℝ)) * g (x k)) ^ 2) πn := by
    simp_rw [mul_pow]
    exact ((hg_mem2.comp_measurePreserving
      (measurePreserving_eval _ k)).integrable_sq).const_mul _
  have hvar_u : ∫ x : Fin (m + 3) → α, (empiricalUStat 2 h x) ^ 2 ∂πn ≤
      4 * M ^ 2 / ((m + 3 : ℕ) : ℝ) :=
    integral_empiricalUStat_sq_le μ hh_meas hM hmean m
  calc ∫ x, (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2 ∂πn
        ≤ ∫ x, 3 * (((2 / ((m + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k)))) ^ 2 +
          ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x) ^ 2 +
          ((2 / ((m + 1 : ℕ) : ℝ)) * g (x k)) ^ 2) ∂πn :=
          integral_mono hmem_diff.integrable_sq
            (((hint1.add hint2).add hint3).const_mul 3) hsq_le
    _ = 3 * ((2 / ((m + 1 : ℕ) : ℝ)) ^ 2 *
            ∫ x, (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k))) ^ 2 ∂πn +
          (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 *
            ∫ x, (empiricalUStat 2 h x) ^ 2 ∂πn +
          (2 / ((m + 1 : ℕ) : ℝ)) ^ 2 * ∫ x, (g (x k)) ^ 2 ∂πn) := by
          rw [integral_const_mul,
            integral_add (f := fun x ↦
              ((2 / ((m + 1 : ℕ) : ℝ)) *
                (∑ j ∈ Finset.univ.erase k, (h ![x k, x j] - g (x k)))) ^ 2 +
              ((((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * empiricalUStat 2 h x) ^ 2)
              (hint1.add hint2) hint3,
            integral_add hint1 hint2]
          simp_rw [mul_pow, integral_const_mul]
    _ ≤ 3 * ((2 / ((m + 1 : ℕ) : ℝ)) ^ 2 * (((m + 2 : ℕ) : ℝ) * (9 * M ^ 2)) +
          (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * (4 * M ^ 2 / ((m + 3 : ℕ) : ℝ)) +
          (2 / ((m + 1 : ℕ) : ℝ)) ^ 2 * (4 * M ^ 2)) := by
          have hg_sq_le : ∫ x : Fin (m + 3) → α, (g (x k)) ^ 2 ∂πn ≤ 4 * M ^ 2 := by
            calc ∫ x : Fin (m + 3) → α, (g (x k)) ^ 2 ∂πn
                  ≤ ∫ _, (4 * M ^ 2) ∂πn :=
                    integral_mono ((hg_mem2.comp_measurePreserving
                      (measurePreserving_eval _ k)).integrable_sq) (integrable_const _)
                      fun x ↦ by
                        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hg_bdd (x k)) 2
                        nlinarith [sq_abs (g (x k))]
              _ = 4 * M ^ 2 := by simp
          have h1_le := integral_sq_sum_pair_sub_proj1_le μ hh_meas hM_pos hM hmean k
          gcongr
    _ ≤ 312 * M ^ 2 / ((m + 1 : ℕ) : ℝ) := by
          have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hm3_le : ((m + 3 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hsq_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hm1_pos
          rw [div_pow, div_pow]
          refine (le_div_iff₀ hm1_pos).mpr ?_
          have h_alg :
              (3 * ((2 ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * (9 * M ^ 2)) +
                (((m + 3 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) *
                  (4 * M ^ 2 / ((m + 3 : ℕ) : ℝ)) +
                (2 ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * (4 * M ^ 2))) * ((m + 1 : ℕ) : ℝ) =
              3 * (36 * ((m + 2 : ℕ) : ℝ) + 4 * ((m + 3 : ℕ) : ℝ) + 16) *
                (M ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hm1_pos.ne', hm3_pos.ne']
            ring
          rw [h_alg]
          have hnum : 3 * (36 * ((m + 2 : ℕ) : ℝ) + 4 * ((m + 3 : ℕ) : ℝ) + 16) ≤
              312 * ((m + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hdiv1 : ((m + 1 : ℕ) : ℝ) * (M ^ 2 / ((m + 1 : ℕ) : ℝ)) = M ^ 2 := by
            field_simp [hm1_pos.ne']
          nlinarith [sq_nonneg M]

private lemma prob_jelAvgSq_sub_ge_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0)
    (hg_bdd : ∀ a, |uStatProj1 μ h a| ≤ 2 * M)
    (hW_meas : ∀ n k, AEMeasurable (fun x : Fin n → α ↦ uStat2PseudoValues h x k)
      (Measure.pi fun _ : Fin n ↦ μ))
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 3) ↦ μ).real
      {x | ε / 2 ≤ |(((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (uStat2PseudoValues h x k) ^ 2 -
        (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (2 * uStatProj1 μ h (x k)) ^ 2|} ≤
      (936 * M ^ 2 / (ε / (22 * M)) ^ 2) * (((m + 3 : ℕ) : ℝ)⁻¹) := by
  let πn := Measure.pi fun _ : Fin (m + 3) ↦ μ
  let g := uStatProj1 μ h
  let δ0 := ε / (22 * M)
  have hδ0_pos : 0 < δ0 := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun y ↦ abs_le.mp (hM y)) hh_meas.aestronglyMeasurable 2
  have hg_mem2 : MemLp g 2 μ := memLp_two_uStatProj1 μ hh2
  have hsub_ev :
      {x : Fin (m + 3) → α | ε / 2 ≤
        |(((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (uStat2PseudoValues h x k) ^ 2 -
          (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (2 * g (x k)) ^ 2|} ⊆
      {x : Fin (m + 3) → α | δ0 ^ 2 ≤
        (((m + 3 : ℕ) : ℝ)⁻¹) *
          ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hdiff_le :
        |(((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (uStat2PseudoValues h x k) ^ 2 -
          (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (2 * g (x k)) ^ 2| ≤
        (11 * M) * (((m + 3 : ℕ) : ℝ)⁻¹) *
          ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)| := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hm3_pos)]
      calc (((m + 3 : ℕ) : ℝ)⁻¹) *
              |∑ k : Fin (m + 3), ((uStat2PseudoValues h x k) ^ 2 - (2 * g (x k)) ^ 2)|
            ≤ (((m + 3 : ℕ) : ℝ)⁻¹) *
                ∑ k : Fin (m + 3), |(uStat2PseudoValues h x k) ^ 2 - (2 * g (x k)) ^ 2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (((m + 3 : ℕ) : ℝ)⁻¹) *
                ∑ k : Fin (m + 3), (11 * M) * |uStat2PseudoValues h x k - 2 * g (x k)| := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
              have hsq : (uStat2PseudoValues h x k) ^ 2 - (2 * g (x k)) ^ 2 =
                  (uStat2PseudoValues h x k - 2 * g (x k)) *
                    (uStat2PseudoValues h x k + 2 * g (x k)) := by ring
              rw [hsq, abs_mul, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have h1 := abs_uStat2PseudoValues_le hh_sym hM_pos hM x k
              have h2 := hg_bdd (x k)
              calc |uStat2PseudoValues h x k + 2 * g (x k)|
                    ≤ |uStat2PseudoValues h x k| + |2 * g (x k)| := abs_add_le _ _
                _ ≤ 7 * M + 4 * M := by
                      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
                _ = 11 * M := by ring
        _ = (11 * M) * (((m + 3 : ℕ) : ℝ)⁻¹) *
              ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)| := by
              rw [← Finset.mul_sum]; ring
    have hcs : ((((m + 3 : ℕ) : ℝ)⁻¹) *
          ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)|) ^ 2 ≤
        (((m + 3 : ℕ) : ℝ)⁻¹) *
          ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (m + 3))))
        (f := fun k : Fin (m + 3) ↦ |uStat2PseudoValues h x k - 2 * g (x k)|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
      rw [mul_pow, inv_pow]
      calc ((((m + 3 : ℕ) : ℝ) ^ 2)⁻¹) *
              (∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)|) ^ 2
            ≤ ((((m + 3 : ℕ) : ℝ) ^ 2)⁻¹) *
                (((m + 3 : ℕ) : ℝ) *
                  ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2) := by
              gcongr
        _ = (((m + 3 : ℕ) : ℝ)⁻¹) *
              ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2 := by
              field_simp [hm3_pos.ne']
    have hδ_mul : δ0 * (11 * M) = ε / 2 := by dsimp [δ0]; field_simp [hM_pos.ne']; ring
    have h_est : δ0 ≤ (((m + 3 : ℕ) : ℝ)⁻¹) *
        ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)| := by
      have hpos11 : 0 < 11 * M := by positivity
      have hcomm : (11 * M) * (((m + 3 : ℕ) : ℝ)⁻¹) *
            ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)| =
          ((((m + 3 : ℕ) : ℝ)⁻¹) *
            ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)|) * (11 * M) := by ring
      have hmul_le : δ0 * (11 * M) ≤
          ((((m + 3 : ℕ) : ℝ)⁻¹) *
            ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)|) * (11 * M) := by
        linarith
      exact le_of_mul_le_mul_right hmul_le hpos11
    have h_sq_est : δ0 ^ 2 ≤ ((((m + 3 : ℕ) : ℝ)⁻¹) *
        ∑ k : Fin (m + 3), |uStat2PseudoValues h x k - 2 * g (x k)|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_est 2
    exact h_sq_est.trans hcs
  have hint_k (k : Fin (m + 3)) :
      Integrable (fun x : Fin (m + 3) → α ↦ (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2) πn := by
    have hmeas_k : AEMeasurable (fun x : Fin (m + 3) → α ↦
        uStat2PseudoValues h x k - 2 * g (x k)) πn :=
      (hW_meas (m + 3) k).sub
        ((hg_mem2.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_eval _ k)).aemeasurable.const_mul 2)
    refine (memLp_of_bounded (a := -(11 * M)) (b := 11 * M) (ae_of_all _ fun x ↦ ?_)
      hmeas_k.aestronglyMeasurable 2).integrable_sq
    have h1 := abs_uStat2PseudoValues_le hh_sym hM_pos hM x k
    have h2 := hg_bdd (x k)
    refine abs_le.mp ?_
    calc |uStat2PseudoValues h x k - 2 * g (x k)|
          ≤ |uStat2PseudoValues h x k| + |2 * g (x k)| := abs_sub _ _
      _ ≤ 7 * M + 4 * M := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ = 11 * M := by ring
  have hint_avg : Integrable (fun x : Fin (m + 3) → α ↦
      (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2)
      πn :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _
  have h_int_bound : ∫ x : Fin (m + 3) → α,
      (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2
        ∂πn ≤ 312 * M ^ 2 / ((m + 1 : ℕ) : ℝ) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_k k]
    calc (((m + 3 : ℕ) : ℝ)⁻¹) * ∑ k : Fin (m + 3),
              ∫ x, (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2 ∂πn
            ≤ (((m + 3 : ℕ) : ℝ)⁻¹) *
                ∑ _ : Fin (m + 3), (312 * M ^ 2 / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
                integral_uStat2PseudoValue_sub_two_proj1_sq_le μ hh_meas hh_sym hM_pos hM hmean k)
                (by positivity)
        _ = 312 * M ^ 2 / ((m + 1 : ℕ) : ℝ) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm1_pos.ne', hm3_pos.ne']
  have hmarkov : πn.real {x | δ0 ^ 2 ≤ (((m + 3 : ℕ) : ℝ)⁻¹) *
        ∑ k : Fin (m + 3), (uStat2PseudoValues h x k - 2 * g (x k)) ^ 2} ≤
      (312 * M ^ 2 / ((m + 1 : ℕ) : ℝ)) / δ0 ^ 2 := by
    rw [le_div_iff₀' (sq_pos_of_pos hδ0_pos)]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hint_avg (δ0 ^ 2)).trans h_int_bound
  have hrate : (312 * M ^ 2 / ((m + 1 : ℕ) : ℝ)) / δ0 ^ 2 ≤
      (936 * M ^ 2 / δ0 ^ 2) * (((m + 3 : ℕ) : ℝ)⁻¹) := by
    have hm3_le : ((m + 3 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmd_nn : 0 ≤ M ^ 2 * δ0 ^ 2 := by positivity
    rw [div_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ((measureReal_mono hsub_ev).trans hmarkov).trans hrate

private lemma tendsto_prob_jelAvgSq_sub_ge {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0)
    (hW_meas : ∀ n k, AEMeasurable (fun x : Fin n → α ↦ uStat2PseudoValues h x k)
      (Measure.pi fun _ : Fin n ↦ μ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {x | ε ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 -
        (2 * √Var[uStatProj1 μ h; μ]) ^ 2|}) atTop (𝓝 0) := by
  let g := uStatProj1 μ h
  let τ := 2 * √Var[uStatProj1 μ h; μ]
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun y ↦ abs_le.mp (hM y)) hh_meas.aestronglyMeasurable 2
  have hg_mem2 : MemLp g 2 μ := memLp_two_uStatProj1 μ hh2
  have hg_bdd : ∀ a, |g a| ≤ 2 * M := by
    intro a
    dsimp [g]
    rw [uStatProj1_def, hmean, sub_zero]
    calc |∫ y, h (Function.update y 0 a) ∂(Measure.pi fun _ : Fin 2 ↦ μ)|
          = ‖∫ y, h (Function.update y 0 a) ∂(Measure.pi fun _ : Fin 2 ↦ μ)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖h (Function.update y 0 a)‖ ∂(Measure.pi fun _ : Fin 2 ↦ μ) :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _, M ∂(Measure.pi fun _ : Fin 2 ↦ μ) :=
            integral_mono
              (Integrable.of_bound
                ((hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
                  fin_cases i
                  · simp
                  · simpa using measurable_pi_apply (1 : Fin 2))).norm.aestronglyMeasurable)
                M (ae_of_all _ fun y ↦ by simp [hM _]))
              (integrable_const M) (fun y ↦ by simp [hM _])
      _ = M := by simp
      _ ≤ 2 * M := by linarith
  have hτ_sq : τ ^ 2 = ∫ a, (2 * g a) ^ 2 ∂μ := by
    dsimp [τ]
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), variance_uStatProj1_eq_integral_sq μ hh2]
    simp_rw [mul_pow, integral_const_mul]
    ring
  rw [Metric.tendsto_nhds]
  intro η hη
  have hg4_mem : MemLp (fun a ↦ (2 * g a) ^ 2) 2 μ :=
    memLp_of_bounded (a := 0) (b := (4 * M) ^ 2)
      (ae_of_all _ fun a ↦ ⟨sq_nonneg _, by
        have h2g : |2 * g a| ≤ 4 * M := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hg_bdd a]
        have hsq : |2 * g a| ^ 2 ≤ (4 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2g 2
        rwa [sq_abs] at hsq⟩)
      ((hg_mem2.aestronglyMeasurable.const_mul 2).pow 2) 2
  have hwlln : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 - τ ^ 2|} < η / 2 := by
    let V0 := Var[fun a ↦ (2 * g a) ^ 2; μ]
    have hV0_nn : 0 ≤ V0 := variance_nonneg _ _
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_const_nhds (x := V0 / (ε / 2) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) |>.eventually
          (gt_mem_nhds (by rw [mul_zero]; positivity : V0 / (ε / 2) ^ 2 * 0 < η / 2))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let πn := Measure.pi fun _ : Fin n ↦ μ
    have hvar_sum : Var[fun x : Fin n → α ↦ ∑ k : Fin n, (2 * g (x k)) ^ 2; πn] =
        (n : ℝ) * V0 := by
      have hfun : (fun x : Fin n → α ↦ ∑ k : Fin n, (2 * g (x k)) ^ 2) =
          ∑ k : Fin n, fun x : Fin n → α ↦ (2 * g (x k)) ^ 2 := by ext x; simp
      rw [hfun, variance_sum_pi (fun _ : Fin n ↦ hg4_mem), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hmean_sum :
        ∫ x : Fin n → α, ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 ∂πn = τ ^ 2 := by
      dsimp only [πn]
      rw [integral_const_mul,
        integral_finsetSum (f := fun k (a : Fin n → α) ↦ (2 * g (a k)) ^ 2) Finset.univ
          fun k _ ↦ MemLp.integrable one_le_two
            (hg4_mem.comp_measurePreserving (measurePreserving_eval _ k))]
      have heval (k : Fin n) :
          ∫ x : Fin n → α, (2 * g (x k)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) = τ ^ 2 := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) k
        have h1 : ∫ x : Fin n → α, (2 * g (x k)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) =
            ∫ a : α, (2 * g a) ^ 2
              ∂(Measure.pi fun _ : Fin n ↦ μ).map (Function.eval k) :=
          (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact (hg_mem2.aestronglyMeasurable.const_mul 2).pow 2)).symm
        rw [h1, hmp.map_eq, ← hτ_sq]
      simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hcheb_enn := ProbabilityTheory.meas_ge_le_variance_div_sq
      (X := fun x : Fin n → α ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2)
      ((memLp_finsetSum Finset.univ fun k _ ↦
        hg4_mem.comp_measurePreserving (measurePreserving_eval _ k)).const_mul ((n : ℝ)⁻¹))
      (half_pos hε)
    have hcheb : πn.real {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 - τ ^ 2|} ≤
        Var[fun x : Fin n → α ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2; πn] /
          (ε / 2) ^ 2 := by
      rw [← hmean_sum]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    rw [variance_const_mul, hvar_sum] at hcheb
    have hlim_eq : (((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * V0)) / (ε / 2) ^ 2 =
        (V0 / (ε / 2) ^ 2) * (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [hlim_eq] at hcheb
    exact hcheb.trans_lt hlt
  let δ0 := ε / (22 * M)
  have hδ0_pos : 0 < δ0 := by positivity
  have hl2_close : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 -
          ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2|} < η / 2 := by
    filter_upwards [eventually_ge_atTop 3,
      (tendsto_const_nhds (x := 936 * M ^ 2 / δ0 ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) |>.eventually
          (gt_mem_nhds (by rw [mul_zero]; positivity : 936 * M ^ 2 / δ0 ^ 2 * 0 < η / 2))] with
      n hn hlt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact (prob_jelAvgSq_sub_ge_le μ hh_meas hh_sym hM_pos hM hmean hg_bdd hW_meas hε m).trans_lt
      hlt
  filter_upwards [hwlln, hl2_close] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hunion :
      {x : Fin n → α | ε ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 - τ ^ 2|} ⊆
      {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 -
        ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2|} ∪
      {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 - τ ^ 2|} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra! hnot
    linarith [abs_sub_le
      (((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2)
      (((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2) (τ ^ 2)]
  calc (Measure.pi fun _ : Fin n ↦ μ).real
          {x | ε ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 - τ ^ 2|}
        ≤ (Measure.pi fun _ : Fin n ↦ μ).real
            ({x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 -
              ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2|} ∪
             {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 - τ ^ 2|}) :=
          measureReal_mono hunion
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
            {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (uStat2PseudoValues h x k) ^ 2 -
              ((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2|} +
          (Measure.pi fun _ : Fin n ↦ μ).real
            {x | ε / 2 ≤ |((n : ℝ)⁻¹) * ∑ k : Fin n, (2 * g (x k)) ^ 2 - τ ^ 2|} :=
          measureReal_union_le _ _
    _ < η := by linarith

/-- **Jing--Yuan--Zhou (2009) JEL Wilks' Theorem** for symmetric bounded degree-$2$
$U$-statistics: if $h : (\mathrm{Fin}\,2 \to \alpha) \to \mathbb{R}$ is measurable, symmetric,
bounded, centered ($\mathbb{E}[h] = 0$), and non-degenerate
($\sigma_g^2 = \mathrm{Var}(\mathbb{E}[h(X_1, X_2) \mid X_1]) > 0$), then the jackknife empirical
log-likelihood ratio converges in distribution to $\chi^2_1$. -/
theorem tendstoInDistribution_jelLogRatio_uStat2_chiSquared
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y, |h y| ≤ M)
    (hmean : uStatMean μ h = 0)
    (hvar_pos : 0 < Var[uStatProj1 μ h; μ]) :
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ elLogRatio (uStat2PseudoValues h x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let σg := √Var[uStatProj1 μ h; μ]
  have hσg_pos : 0 < σg := Real.sqrt_pos.mpr hvar_pos
  let τ := 2 * σg
  have hτ_pos : 0 < τ := by positivity
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun y ↦ abs_le.mp (hM y)) hh_meas.aestronglyMeasurable 2
  have hgauss : IsProbabilityMeasure (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
  have hclt_u : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ √(n : ℝ) * empiricalUStat 2 h x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) := by
    have h0 := tendstoInDistribution_orderedUStatistic (r := 1) μ hh_sym hh2
    simp_rw [← empiricalUStat_eq_orderedUStatistic hh_sym, hmean, sub_zero] at h0
    convert h0 using 2
    congr 1
    apply Subtype.ext
    dsimp [τ, σg]
    rw [mul_pow, Real.sq_sqrt hvar_pos.le]
    push_cast
    ring
  have hW_meas (n : ℕ) (k : Fin n) :
      AEMeasurable (fun x : Fin n → α ↦ uStat2PseudoValues h x k)
        (Measure.pi fun _ : Fin n ↦ μ) := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      simp only [uStat2PseudoValues_succ]
      refine ((measurable_empiricalUStat hh_meas fun i ↦ measurable_pi_apply i).const_mul _).sub
        (((measurable_empiricalUStat hh_meas fun i ↦
          measurable_pi_apply (k.succAbove i)).const_mul _)) |>.aemeasurable
  refine tendstoInDistribution_elLogRatio_chiSquared hW_meas hτ_pos ?_
    (fun ε hε ↦ tendsto_prob_jelAvgSq_sub_ge μ hh_meas hh_sym hM_pos hM hmean hW_meas hε) ?_
  · refine ⟨fun n ↦ (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        hW_meas n k).const_mul _ |>.const_mul _, hclt_u.aemeasurable_limit, ?_⟩
    refine hclt_u.tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact Subtype.ext (Measure.map_congr (ae_of_all _ fun x ↦ by
      simp only [avg_uStat2PseudoValues_eq_empiricalUStat]))
  · intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_ge_atTop 3,
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hε).eventually_gt_atTop (7 * M)] with n hn h7M
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hemp_empty : {x : Fin (m + 3) → α | ∃ k : Fin (m + 3),
        ε * √((m + 3 : ℕ) : ℝ) ≤ |uStat2PseudoValues h x k|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro k
      exact (abs_uStat2PseudoValues_le hh_sym hM_pos hM x k).trans_lt h7M
    rw [hemp_empty]
    simpa using hη

end JackknifeUStat2

end Papers.arxiv_2603_17327
