module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.Defs
public import PaperLib.Statistics.TimeSeries.RhoMixingVariance

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Peligrad's Dyadic Exponential Variance Bounds (`arXiv:2609.04638`, Lemma 2.1)

This module proves Lemma 2.1 (`\label{lem:1:peligrad:1987}`, Lemma 1 of Peligrad 1987) of
Muneya Matsui, *"Can we further improve the central limit theorem for stationary $\rho$-mixing
sequences $?$"*, `arXiv:2609.04638` (`v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section PeligradLemma1

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs_nn (ha_nn.trans ha_le)

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abel_sum_antitone_le {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (_hc_nn : ∀ i : ℕ, 0 ≤ c i)
    (hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, c i ≤ C * ((m : ℝ) + 1)) (M : ℕ) :
    ∀ {a : ℕ → ℝ}, Antitone a → (∀ i : ℕ, 0 ≤ a i) →
      ∑ i ∈ Finset.Icc 1 M, c i * a i ≤ C * (a 1 + ∑ i ∈ Finset.Icc 1 M, a i) := by
  induction M with
  | zero =>
    intro a _ ha_nn
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, add_zero]
    exact mul_nonneg hC (ha_nn 1)
  | succ m ihm =>
    intro a ha_anti ha_nn
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm_notMem : m + 1 ∉ Finset.Icc 1 m := by simp
    let a' : ℕ → ℝ := fun i ↦ max (a i - a (m + 1)) 0
    have ha'_anti : Antitone a' := fun i j hij ↦
      max_le_max_right 0 (sub_le_sub_right (ha_anti hij) _)
    have ha'_nn : ∀ i : ℕ, 0 ≤ a' i := fun _ ↦ le_max_right _ _
    have ha'_eq : ∀ i ∈ Finset.Icc 1 m, a' i = a i - a (m + 1) := by
      intro i hi
      have hle : i ≤ m + 1 := by simp only [Finset.mem_Icc] at hi; omega
      exact max_eq_left (sub_nonneg.mpr (ha_anti hle))
    have hih := ihm ha'_anti ha'_nn
    have hsum_split : ∑ i ∈ Finset.Icc 1 (m + 1), c i * a i =
        ∑ i ∈ Finset.Icc 1 m, c i * a' i +
          (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) := by
      rw [hIcc_succ, Finset.sum_insert hm_notMem, Finset.sum_insert hm_notMem, add_mul]
      have hcongr : ∑ i ∈ Finset.Icc 1 m, c i * a' i =
          ∑ i ∈ Finset.Icc 1 m, c i * (a i - a (m + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ha'_eq i hi]
      rw [hcongr]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hsum_a' : ∑ i ∈ Finset.Icc 1 m, a' i =
        (∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1) := by
      have hcongr : ∑ i ∈ Finset.Icc 1 m, a' i =
          ∑ i ∈ Finset.Icc 1 m, (a i - a (m + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ ha'_eq i hi
      rw [hcongr]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
        nsmul_eq_mul]
    have ha'1 : a' 1 = a 1 - a (m + 1) := max_eq_left (sub_nonneg.mpr (ha_anti (by omega)))
    have hsum_a_succ : ∑ i ∈ Finset.Icc 1 (m + 1), a i =
        a (m + 1) + ∑ i ∈ Finset.Icc 1 m, a i := by
      rw [hIcc_succ, Finset.sum_insert hm_notMem]
    have hcum_m1 : (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) ≤
        (C * (((m + 1 : ℕ) : ℝ) + 1)) * a (m + 1) :=
      mul_le_mul_of_nonneg_right (hc_cum (m + 1) (by omega)) (ha_nn (m + 1))
    rw [hsum_split, hsum_a_succ]
    rw [ha'1, hsum_a'] at hih
    push_cast at hcum_m1
    linarith [show C * (a 1 - a (m + 1) + ((∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1))) +
      C * ((m : ℝ) + 1 + 1) * a (m + 1) =
      C * (a 1 + (a (m + 1) + ∑ i ∈ Finset.Icc 1 m, a i)) by ring]

private lemma abel_dyadic_rho_sum_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {ε₁ : ℝ} (_hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    {k₁ r : ℕ} (hk₁ : 1 ≤ intPart ((1 - ε₁) * (k₁ : ℝ))) (hr : k₁ ≤ r) :
    ∑ j ∈ Finset.Icc k₁ (r - 1), rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (j : ℝ))) ≤
      (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
        rhoCoeff X μ (2 ^ i)) := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0] at hk₁
    simp [intPart_def] at hk₁
  let f : ℕ → ℕ := fun j ↦ intPart ((1 - ε₁) * (j : ℝ))
  let M : ℕ := intPart ((1 - ε₁) * (r : ℝ))
  have hf_maps : ∀ j ∈ Finset.Icc k₁ (r - 1), f j ∈ Finset.Icc 1 M := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    refine ⟨?_, ?_⟩
    · exact hk₁.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.1) h1m₁.le))
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) h1m₁.le)
  have hfib : ∑ j ∈ Finset.Icc k₁ (r - 1), rhoCoeff X μ (2 ^ f j) =
      ∑ i ∈ Finset.Icc 1 M,
        (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j = i).card : ℝ) * rhoCoeff X μ (2 ^ i) := by
    rw [← Finset.sum_fiberwise_of_maps_to hf_maps fun j ↦ rhoCoeff X μ (2 ^ f j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∑ j ∈ (Finset.Icc k₁ (r - 1)).filter (fun j ↦ f j = i),
        rhoCoeff X μ (2 ^ f j) =
        ∑ _j ∈ (Finset.Icc k₁ (r - 1)).filter (fun j ↦ f j = i), rhoCoeff X μ (2 ^ i) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  let c : ℕ → ℝ := fun i ↦ (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j = i).card : ℝ)
  have hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, c i ≤ (1 / (1 - ε₁)) * ((m : ℝ) + 1) := by
    intro m hm
    have hcard_eq : ∑ i ∈ Finset.Icc 1 m,
        ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j = i).card =
        ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨i, hi, hj, rfl⟩; exact ⟨hj, hi⟩
        · rintro ⟨hj, hi⟩; exact ⟨f j, hi, hj, rfl⟩
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne <| by
          simp only [Finset.mem_filter] at hj₁ hj₂; exact hj₁.2.symm.trans hj₂.2
    have hsub : ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m) ⊆
        Finset.Icc 1 (Nat.floor (((m : ℝ) + 1) / (1 - ε₁))) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀' h1m₁]
      have hfl : (1 - ε₁) * (j : ℝ) < (f j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfj : (f j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj.2.2
      linarith
    have hcard_le : ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card ≤
        Nat.floor (((m : ℝ) + 1) / (1 - ε₁)) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcast : ∑ i ∈ Finset.Icc 1 m, c i =
        (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card : ℝ) := by
      dsimp only [c]; exact_mod_cast hcard_eq
    rw [hcast]
    calc
      (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card : ℝ)
          ≤ (Nat.floor (((m : ℝ) + 1) / (1 - ε₁)) : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ ((m : ℝ) + 1) / (1 - ε₁) := Nat.floor_le (by positivity)
      _ = (1 / (1 - ε₁)) * ((m : ℝ) + 1) := by ring
  have ha_anti : Antitone (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) := fun i j hij ↦
    rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hij)
  have habel := abel_sum_antitone_le (by positivity : (0 : ℝ) ≤ 1 / (1 - ε₁))
    (fun i ↦ Nat.cast_nonneg _) hc_cum M ha_anti (fun i ↦ rhoCoeff_nonneg X μ (2 ^ i))
  rw [hfib]
  have hrho1 : rhoCoeff X μ (2 ^ 1) ≤ 1 := rhoCoeff_le_one X μ (2 ^ 1)
  calc
    ∑ i ∈ Finset.Icc 1 M, c i * rhoCoeff X μ (2 ^ i)
        ≤ (1 / (1 - ε₁)) * (rhoCoeff X μ (2 ^ 1) +
            ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i)) := habel
    _ ≤ (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i)) := by gcongr

private lemma peligrad_lemma1_upper {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂1 : ε₂ < 1) :
    ∃ c₁ C_up : ℝ, 0 < c₁ ∧ 0 < C_up ∧
      (∀ j : ℕ, sigma X μ (2 ^ j) ≤ C_up * (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (2 * (1 - ε₁))) * sigma X μ 1) ∧
      ∀ n : ℕ, 1 ≤ n → sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  let A : ℕ → ℝ := fun j ↦
    Real.exp ((1 / 2) * ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))))
  have hA_mono : Monotone A := by
    intro j₁ j₂ hj
    dsimp only [A]
    have hsum : ∑ m ∈ Finset.range j₁, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
        ∑ m ∈ Finset.range j₂, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ intPart ((1 - ε₁) * (i : ℝ)))
    gcongr
  have hA_ge1 : ∀ j : ℕ, 1 ≤ A j := fun j ↦ by
    dsimp only [A]; rw [Real.one_le_exp_iff]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ intPart ((1 - ε₁) * (i : ℝ))))
  let k₀ : ℕ := ⌈1 / (1 - ε₁)⌉₊
  have hk₀_fl : 1 ≤ intPart ((1 - ε₁) * (k₀ : ℝ)) := by
    rw [intPart_def]
    rw [Nat.le_floor_iff (by positivity)]
    have hceil : 1 / (1 - ε₁) ≤ (k₀ : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_left hceil h1m₁.le
    rw [mul_div_cancel₀ _ h1m₁.ne'] at hmul
    exact_mod_cast hmul
  let C_abel : ℝ := Real.exp ((1 / 2) * ((k₀ : ℝ) + 1 / (1 - ε₁)))
  have hC_abel_pos : 0 < C_abel := Real.exp_pos _
  have hA_bound : ∀ j : ℕ, A j ≤ C_abel *
      Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (2 * (1 - ε₁))) := by
    intro j
    dsimp only [A, C_abel]
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsum_le : ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
        (k₀ : ℝ) + 1 / (1 - ε₁) +
          (1 / (1 - ε₁)) * ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
            rhoCoeff X μ (2 ^ i) := by
      by_cases hjk : j ≤ k₀
      · have hsum_j : ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
            (k₀ : ℝ) := by
          calc
            ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))
                ≤ ∑ _m ∈ Finset.range j, (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ ↦
                    rhoCoeff_le_one X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))
            _ = (j : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            _ ≤ (k₀ : ℝ) := Nat.cast_le.mpr hjk
        have hnonneg : 0 ≤ 1 / (1 - ε₁) +
            (1 / (1 - ε₁)) * ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
              rhoCoeff X μ (2 ^ i) := by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ)))) ↦
            rhoCoeff_nonneg X μ (2 ^ i)
          positivity
        linarith
      · have hk₀_lt : k₀ < j := Nat.lt_of_not_ge hjk
        have hrange_eq : Finset.range j = Finset.range k₀ ∪ Finset.Icc k₀ (j - 1) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range k₀) (Finset.Icc k₀ (j - 1)) :=
          Finset.disjoint_left.mpr fun m h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
        rw [hrange_eq, Finset.sum_union hdisj]
        have hhead : ∑ m ∈ Finset.range k₀, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
            (k₀ : ℝ) := by
          calc
            ∑ m ∈ Finset.range k₀, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))
                ≤ ∑ _m ∈ Finset.range k₀, (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ ↦
                    rhoCoeff_le_one X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))
            _ = (k₀ : ℝ) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have htail := abel_dyadic_rho_sum_le X μ hε₁0 (hε₁₂.trans hε₂1) hk₀_fl hk₀_lt.le
        linarith [show (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
          rhoCoeff X μ (2 ^ i)) = 1 / (1 - ε₁) + (1 / (1 - ε₁)) *
          ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i) by ring]
    linarith [show (1 / 2) * ((k₀ : ℝ) + 1 / (1 - ε₁)) +
      (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (2 * (1 - ε₁)) =
      (1 / 2) * ((k₀ : ℝ) + 1 / (1 - ε₁) +
        (1 / (1 - ε₁)) * ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
          rhoCoeff X μ (2 ^ i)) by field_simp [h1m₁.ne']]
  let B : ℕ → ℝ := fun j ↦
    ∏ m ∈ Finset.range j, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)))
  have hB_ge1 : ∀ j : ℕ, 1 ≤ B j := fun j ↦
    finset_one_le_prod (Finset.range j) fun m _ ↦ by
      have : 0 ≤ 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)) := by positivity
      linarith
  have hB_mono : Monotone B := by
    intro j₁ j₂ hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [← Nat.add_assoc, show B (j₁ + d + 1) =
        ∏ m ∈ Finset.range (j₁ + d + 1), (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) from rfl,
        Finset.prod_range_succ]
      have hge1 : 1 ≤ 1 + 2 * (2 : ℝ) ^ (-(((j₁ + d : ℕ) : ℝ) * ε₁ / 2)) := by
        have : 0 ≤ 2 * (2 : ℝ) ^ (-(((j₁ + d : ℕ) : ℝ) * ε₁ / 2)) := by positivity
        linarith
      have hnn : 0 ≤ B j₁ := (hB_ge1 j₁).trans' zero_le_one
      exact (ihd (Nat.le_add_right j₁ d)).trans
        (le_mul_of_one_le_right (hnn.trans (ihd (Nat.le_add_right j₁ d))) hge1)
  have hq_lt1 : (2 : ℝ) ^ (-(ε₁ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_up0 : ℝ := Real.exp (2 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))))
  have hC_up0_pos : 0 < C_up0 := Real.exp_pos _
  have hB_le_C : ∀ j : ℕ, B j ≤ C_up0 := by
    intro j
    have h1mq : 0 < 1 - (2 : ℝ) ^ (-(ε₁ / 2)) := by linarith
    have hprod_le : B j ≤ Real.exp (∑ m ∈ Finset.range j, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) := by
      dsimp only [B]
      calc
        ∏ m ∈ Finset.range j, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)))
            ≤ ∏ m ∈ Finset.range j, Real.exp (2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) :=
              finset_prod_le_prod (Finset.range j) (fun m _ ↦ by positivity)
                (fun m _ ↦ (Real.add_one_le_exp _).trans_eq' (add_comm _ _))
        _ = Real.exp (∑ m ∈ Finset.range j, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) :=
              (Real.exp_sum _ _).symm
    have hgeom : ∑ m ∈ Finset.range j, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)) ≤
        2 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))) := by
      have hrew : ∀ m : ℕ, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)) =
          2 * ((2 : ℝ) ^ (-(ε₁ / 2))) ^ m := by
        intro m
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have hsum_le : ∑ m ∈ Finset.range j, ((2 : ℝ) ^ (-(ε₁ / 2))) ^ m ≤
          1 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))) := by
        rw [geom_sum_eq hq_lt1.ne]
        have hnum : ((2 : ℝ) ^ (-(ε₁ / 2))) ^ j - 1 ≤ 0 := by
          have : ((2 : ℝ) ^ (-(ε₁ / 2))) ^ j ≤ 1 := pow_le_one₀ (by positivity) hq_lt1.le
          linarith
        have hrew_neg : (((2 : ℝ) ^ (-(ε₁ / 2))) ^ j - 1) / ((2 : ℝ) ^ (-(ε₁ / 2)) - 1) =
            (1 - ((2 : ℝ) ^ (-(ε₁ / 2))) ^ j) / (1 - (2 : ℝ) ^ (-(ε₁ / 2))) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hrew_neg]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ε₁ / 2))) j]) h1mq.le
      calc
        2 * ∑ m ∈ Finset.range j, ((2 : ℝ) ^ (-(ε₁ / 2))) ^ m
            ≤ 2 * (1 / (1 - (2 : ℝ) ^ (-(ε₁ / 2)))) := by gcongr
        _ = 2 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))) := by ring
    exact hprod_le.trans (Real.exp_le_exp.mpr hgeom)
  have hdyad_up : ∀ j : ℕ,
      sigma X μ (2 ^ j) ≤ B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma X μ 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      cases j with
      | zero =>
        simp [A, B]
      | succ j =>
        let pj : ℕ := intPart ((1 - ε₁) * (j : ℝ))
        have hpj_le : pj ≤ j := by
          rw [← Nat.cast_le (α := ℝ)]
          exact (Nat.floor_le (by positivity)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
        have hpj_lt : pj < j + 1 := Nat.lt_succ_of_le hpj_le
        have hstep := sigma_two_mul_step hX (2 ^ j) (2 ^ pj)
        rw [← pow_succ'] at hstep
        have h1_le : Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) ≤
            Real.exp (rhoCoeff X μ (2 ^ pj) / 2) := by
          calc
            Real.sqrt (1 + rhoCoeff X μ (2 ^ pj))
                ≤ Real.sqrt (Real.exp (rhoCoeff X μ (2 ^ pj))) :=
                  Real.sqrt_le_sqrt ((Real.add_one_le_exp _).trans_eq' (add_comm _ _))
            _ = Real.exp (rhoCoeff X μ (2 ^ pj) / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
        have hsqrt2 : Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) =
            Real.sqrt 2 * Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) :=
          Real.sqrt_mul (by norm_num) _
        have hpow2 : Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) =
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        have hexp_A : Real.exp (rhoCoeff X μ (2 ^ pj) / 2) * A j = A (j + 1) := by
          dsimp only [A, pj]
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1; ring
        have hterm1 : Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) *
            (B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma X μ 1) ≤
            B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 := by
          have h1 : Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) * A j ≤ A (j + 1) :=
            (mul_le_mul_of_nonneg_right h1_le (le_trans zero_le_one (hA_ge1 j))).trans_eq hexp_A
          have hnn_B : 0 ≤ B j := (hB_ge1 j).trans' zero_le_one
          have hnn_s : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
          calc
            Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) *
                (B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma X μ 1)
                = (Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2)) *
                    (Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) * A j) *
                    (B j * sigma X μ 1) := by rw [hsqrt2]; ring
            _ ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * (B j * sigma X μ 1) := by
                  rw [hpow2]; gcongr
            _ = B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 := by ring
        have hterm2 : 2 * sigma X μ (2 ^ pj) ≤
            (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
              (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 := by
          have hih_pj := ihj pj hpj_lt
          have hB_pj : B pj ≤ B j := hB_mono hpj_le
          have hA_pj : A pj ≤ A (j + 1) := hA_mono (hpj_le.trans (Nat.le_succ j))
          have hpj_r : (pj : ℝ) ≤ (1 - ε₁) * (j : ℝ) := Nat.floor_le (by positivity)
          have hpow_pj : (2 : ℝ) ^ ((pj : ℝ) / 2) ≤
              (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2)) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; linarith
          have hnn_B : 0 ≤ B j := (hB_ge1 j).trans' zero_le_one
          have hnn_A : 0 ≤ A (j + 1) := (hA_ge1 (j + 1)).trans' zero_le_one
          have hnn_s : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
          calc
            2 * sigma X μ (2 ^ pj)
                ≤ 2 * (B pj * (2 : ℝ) ^ ((pj : ℝ) / 2) * A pj * sigma X μ 1) := by gcongr
            _ ≤ 2 * (B j * ((2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2)) *
                  (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2)) * A (j + 1) * sigma X μ 1) := by
                  gcongr
            _ = (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
                  (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 := by ring
        have hB_succ : B (j + 1) = B j * (1 + 2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) := by
          dsimp only [B]; rw [Finset.prod_range_succ]
        have hih_j := ihj j (Nat.lt_succ_self j)
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) := Real.sqrt_nonneg _
        calc
          sigma X μ (2 ^ (j + 1))
              ≤ Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) * sigma X μ (2 ^ j) +
                  2 * sigma X μ (2 ^ pj) := hstep
          _ ≤ Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) *
                (B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma X μ 1) +
                2 * sigma X μ (2 ^ pj) := by gcongr
          _ ≤ B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 +
                (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
                  (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 :=
                add_le_add hterm1 hterm2
          _ = B (j + 1) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma X μ 1 := by
                rw [hB_succ]; ring
  let C_up : ℝ := C_up0 * C_abel
  have hC_up_pos : 0 < C_up := mul_pos hC_up0_pos hC_abel_pos
  let C_bin : ℝ := Real.sqrt 2 / (Real.sqrt 2 - 1)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hC_bin_pos : 0 < C_bin := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  let c₁ : ℝ := (C_bin * C_up) ^ 2
  have hc₁_pos : 0 < c₁ := sq_pos_of_pos (mul_pos hC_bin_pos hC_up_pos)
  let E : ℕ → ℝ := fun j ↦
    Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
      (2 * (1 - ε₁)))
  have hE_mono : Monotone E := by
    intro j₁ j₂ hj
    dsimp only [E]
    have hfl : intPart ((1 - ε₁) * (j₁ : ℝ)) ≤ intPart ((1 - ε₁) * (j₂ : ℝ)) :=
      Nat.floor_mono (by gcongr)
    have hsum : ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j₁ : ℝ))), rhoCoeff X μ (2 ^ i) ≤
        ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j₂ : ℝ))), rhoCoeff X μ (2 ^ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
        fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    gcongr
  have hE_ge1 : ∀ j : ℕ, 1 ≤ E j := fun j ↦ by
    dsimp only [E]; rw [Real.one_le_exp_iff]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ i)) (by positivity)
  have hdyad_bound : ∀ j : ℕ, sigma X μ (2 ^ j) ≤
      C_up * (2 : ℝ) ^ ((j : ℝ) / 2) * E j * sigma X μ 1 := by
    intro j
    have hd := hdyad_up j
    have hB := hB_le_C j
    have hA := hA_bound j
    have hnn_A : 0 ≤ A j := le_trans zero_le_one (hA_ge1 j)
    have hnn_s : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
    have hnn_p : 0 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by positivity
    dsimp only [C_up, E]
    calc
      sigma X μ (2 ^ j)
          ≤ B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma X μ 1 := hd
      _ ≤ C_up0 * (2 : ℝ) ^ ((j : ℝ) / 2) * (C_abel *
            Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
              (2 * (1 - ε₁)))) * sigma X μ 1 := by gcongr
      _ = (C_up0 * C_abel) * (2 : ℝ) ^ ((j : ℝ) / 2) *
            Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
              (2 * (1 - ε₁))) * sigma X μ 1 := by ring
  have hupper : ∀ n : ℕ, 1 ≤ n → sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n := by
    intro n hn
    set r : ℕ := intPart (log2 (n : ℝ))
    have hn_lt : n < 2 ^ (r + 1) := lt_two_pow_intPart_log2_succ hn
    have h2r_le : (2 : ℝ) ^ (r : ℝ) ≤ (n : ℝ) := by
      have h2r_nat : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_pow_intPart_log2_le hn
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using h2r_nat
    have hEr_le : E r ^ 2 ≤ Real.exp
        ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₁)) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hr_le_log : (r : ℝ) ≤ log2 (n : ℝ) :=
        Nat.floor_le (log2_nonneg (Nat.one_le_cast.mpr hn))
      have hfl_le : intPart ((1 - ε₁) * (r : ℝ)) ≤ intPart ((1 - ε₁) * log2 (n : ℝ)) :=
        Nat.floor_mono (by gcongr)
      have hsum_le : ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i) ≤
          ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_le)
          fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
      have h1 : (2 : ℝ) * ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (2 * (1 - ε₁))) =
          (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
            (1 - ε₁) := by field_simp [h1m₁.ne']
      push_cast; rw [h1]
      exact div_le_div_of_nonneg_right hsum_le h1m₁.le
    have hsum_dyad : sigma X μ n ≤ C_bin * C_up * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma X μ 1 := by
      have hbin := sigma_le_sum_dyadic hX r n hn_lt
      have hterm_le : ∀ j ∈ Finset.range (r + 1),
          sigma X μ (2 ^ j) ≤ C_up * E r * sigma X μ 1 * (Real.sqrt 2) ^ j := by
        intro j hj
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := hdyad_bound j
        have hE_le := hE_mono hj_le
        have hpow_eq : (2 : ℝ) ^ ((j : ℝ) / 2) = (Real.sqrt 2) ^ j := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hnn_s : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
        have hnn_p : 0 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by positivity
        calc
          sigma X μ (2 ^ j)
              ≤ C_up * (2 : ℝ) ^ ((j : ℝ) / 2) * E j * sigma X μ 1 := hd
          _ ≤ C_up * (2 : ℝ) ^ ((j : ℝ) / 2) * E r * sigma X μ 1 := by gcongr
          _ = C_up * E r * sigma X μ 1 * (Real.sqrt 2) ^ j := by rw [hpow_eq]; ring
      have hgeom_sqrt : ∑ j ∈ Finset.range (r + 1), (Real.sqrt 2) ^ j ≤
          C_bin * (2 : ℝ) ^ ((r : ℝ) / 2) := by
        rw [geom_sum_eq hsqrt2_gt1.ne']
        have hden_pos : 0 < Real.sqrt 2 - 1 := by linarith
        have hpow_r1 : (Real.sqrt 2) ^ (r + 1) = Real.sqrt 2 * (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 2; ring
        rw [div_le_iff₀ hden_pos]
        dsimp only [C_bin]
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne', hpow_r1]
        linarith
      calc
        sigma X μ n
            ≤ ∑ j ∈ Finset.range (r + 1), sigma X μ (2 ^ j) := hbin
        _ ≤ ∑ j ∈ Finset.range (r + 1), (C_up * E r * sigma X μ 1 * (Real.sqrt 2) ^ j) :=
              Finset.sum_le_sum hterm_le
        _ = (C_up * E r * sigma X μ 1) * ∑ j ∈ Finset.range (r + 1), (Real.sqrt 2) ^ j := by
              rw [← Finset.mul_sum]
        _ ≤ (C_up * E r * sigma X μ 1) * (C_bin * (2 : ℝ) ^ ((r : ℝ) / 2)) := by
              have := sigma_nonneg X μ 1; gcongr
        _ = C_bin * C_up * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma X μ 1 := by ring
    have hsq_bound : sigma X μ n ^ 2 ≤ c₁ * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 * sigma X μ 1 ^ 2 := by
      have hnn_rhs : 0 ≤ C_bin * C_up * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma X μ 1 := by
        have := sigma_nonneg X μ 1; positivity
      have h2r_sq : ((2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (r : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      calc
        sigma X μ n ^ 2
            ≤ (C_bin * C_up * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma X μ 1) ^ 2 :=
              pow_le_pow_left₀ (sigma_nonneg X μ n) hsum_dyad 2
        _ = (C_bin * C_up) ^ 2 * ((2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 * E r ^ 2 * sigma X μ 1 ^ 2 := by
              ring
        _ = c₁ * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 * sigma X μ 1 ^ 2 := by
              dsimp only [c₁]; rw [h2r_sq]
    rw [overlineH_def]
    rw [hX.expect_sq_eq_sq_sigma_one]
    have hnn_s1 : 0 ≤ sigma X μ 1 ^ 2 := sq_nonneg _
    have hnn_Er : 0 ≤ E r ^ 2 := sq_nonneg _
    calc
      sigma X μ n ^ 2
          ≤ c₁ * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 * sigma X μ 1 ^ 2 := hsq_bound
      _ ≤ c₁ * (n : ℝ) * Real.exp
            ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
              (1 - ε₁)) * sigma X μ 1 ^ 2 := by gcongr
      _ = (n : ℝ) * (c₁ * sigma X μ 1 ^ 2 * Real.exp
            ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
              (1 - ε₁))) := by ring
  exact ⟨c₁, C_up, hc₁_pos, hC_up_pos, hdyad_bound, hupper⟩

private lemma peligrad_dyadic_M_lower {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {ε₁ β' : ℝ}
    (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    {C_up : ℝ} (hC_up_pos : 0 < C_up)
    (hdyad_up : ∀ j : ℕ, sigma X μ (2 ^ j) ≤
      C_up * (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (2 * (1 - ε₁))) * sigma X μ 1)
    (hexp_x₀ : ∀ x : ℝ, 0 ≤ x → x ≤ β' → Real.exp (-x / (1 - β')) ≤ 1 - x) :
    ∃ k₁ k₂ : ℕ, 1 ≤ intPart ((1 - ε₁) * (k₁ : ℝ)) ∧ k₁ ≤ k₂ ∧
      (∀ j : ℕ, k₁ ≤ j → rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (j : ℝ))) ≤ β') ∧
      ∃ c_M : ℝ, 0 < c_M ∧ ∀ r : ℕ, k₂ ≤ r →
        c_M ≤ (2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r) *
          ∏ j ∈ Finset.Icc k₁ (r - 1),
            (1 - rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (j : ℝ)))) ^ (-(1 / 2 : ℝ)) := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1mβ' : 0 < 1 - β' := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℕ → ℝ := fun j ↦
    Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
      (2 * (1 - ε₁)))
  obtain ⟨K_rho, hK_rho⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (min β' (1 / 2)) (lt_min hβ'0 (by norm_num)))
  obtain ⟨K_small, hK_small⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2
      (min (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) (2 * (1 - β') * ((ε₁ / 8) * Real.log 2)))
      (lt_min (by positivity) (by positivity)))
  let B_K : ℝ := max (max (K_rho : ℝ) (K_small : ℝ)) 2
  let k₁ : ℕ := Nat.ceil (B_K / (1 - ε₁)) + Nat.ceil (1 / (1 - ε₁)) + 2
  let p : ℕ → ℕ := fun k ↦ 2 ^ intPart ((1 - ε₁) * (k : ℝ))
  have hfl_ge_BK : ∀ k : ℕ, k₁ ≤ k → B_K ≤ (intPart ((1 - ε₁) * (k : ℝ)) : ℝ) := by
    intro k hk
    have hceil1 := Nat.le_ceil (B_K / (1 - ε₁))
    have hceil2 := Nat.le_ceil (1 / (1 - ε₁))
    have hk_cast : (Nat.ceil (B_K / (1 - ε₁)) : ℝ) + (Nat.ceil (1 / (1 - ε₁)) : ℝ) ≤ (k : ℝ) := by
      have : Nat.ceil (B_K / (1 - ε₁)) + Nat.ceil (1 / (1 - ε₁)) ≤ k := by
        dsimp only [k₁] at hk; omega
      exact_mod_cast this
    have hk_r : B_K / (1 - ε₁) + 1 / (1 - ε₁) ≤ (k : ℝ) := by linarith
    have hmul : B_K + 1 ≤ (1 - ε₁) * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk_r h1m₁.le
      rw [mul_add, mul_div_cancel₀ _ h1m₁.ne', mul_div_cancel₀ _ h1m₁.ne'] at h1
      exact h1
    have hfl : (1 - ε₁) * (k : ℝ) < (intPart ((1 - ε₁) * (k : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hk₁_fl : 1 ≤ intPart ((1 - ε₁) * (k₁ : ℝ)) := by
    have h2 : (2 : ℝ) ≤ (intPart ((1 - ε₁) * (k₁ : ℝ)) : ℝ) :=
      (le_max_right _ _).trans (hfl_ge_BK k₁ le_rfl)
    exact_mod_cast (show (1 : ℝ) ≤ (intPart ((1 - ε₁) * (k₁ : ℝ)) : ℝ) by linarith)
  have hpk_ge_K : ∀ k : ℕ, k₁ ≤ k → K_rho ≤ p k ∧ K_small ≤ p k := by
    intro k hk
    have h1 := hfl_ge_BK k hk
    have hKr : K_rho ≤ intPart ((1 - ε₁) * (k : ℝ)) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans h1
    have hKs : K_small ≤ intPart ((1 - ε₁) * (k : ℝ)) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans h1
    exact ⟨hKr.trans Nat.lt_two_pow_self.le, hKs.trans Nat.lt_two_pow_self.le⟩
  have hrho_pk : ∀ k : ℕ, k₁ ≤ k → rhoCoeff X μ (p k) ≤ min β' (1 / 2) := fun k hk ↦
    (hK_rho (p k) (hpk_ge_K k hk).1).le
  have hrho_pk_small : ∀ k : ℕ, k₁ ≤ k →
      rhoCoeff X μ (p k) ≤ 2 * (1 - β') * ((ε₁ / 8) * Real.log 2) := fun k hk ↦
    ((hK_small (p k) (hpk_ge_K k hk).2).le).trans (min_le_right _ _)
  let C_A : ℝ := Real.exp ((K_small : ℝ) / (2 * (1 - ε₁)))
  have hC_A_pos : 0 < C_A := Real.exp_pos _
  have hA_rpow : ∀ k : ℕ, A k ≤ C_A * (2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ)) := by
    intro k
    dsimp only [A, C_A]
    have h2_eq : C_A * (2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ)) =
        Real.exp ((K_small : ℝ) / (2 * (1 - ε₁)) + ((ε₁ / 4) * Real.log 2) * (k : ℝ)) := by
      dsimp only [C_A]
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 1; ring
    rw [h2_eq, Real.exp_le_exp]
    let m : ℕ := intPart ((1 - ε₁) * (k : ℝ))
    have hm_le_k : m ≤ k := by
      rw [← Nat.cast_le (α := ℝ)]
      exact (Nat.floor_le (by positivity)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hsub_all : Finset.Icc 1 m ⊆ Finset.Icc 1 K_small ∪ Finset.Icc (K_small + 1) m := by
      intro i hi; simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Icc 1 K_small) (Finset.Icc (K_small + 1) m) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have h1 : ∑ i ∈ Finset.Icc 1 m, rhoCoeff X μ (2 ^ i) ≤
        ∑ i ∈ Finset.Icc 1 K_small ∪ Finset.Icc (K_small + 1) m, rhoCoeff X μ (2 ^ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    rw [Finset.sum_union hdisj] at h1
    have hhead : ∑ i ∈ Finset.Icc 1 K_small, rhoCoeff X μ (2 ^ i) ≤ (K_small : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ rhoCoeff_le_one X μ (2 ^ i)).trans_eq (by simp)
    have htail : ∑ i ∈ Finset.Icc (K_small + 1) m, rhoCoeff X μ (2 ^ i) ≤
        (m : ℝ) * (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) := by
      have hterm : ∀ i ∈ Finset.Icc (K_small + 1) m,
          rhoCoeff X μ (2 ^ i) ≤ 2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2) := by
        intro i hi
        have hi_ge : K_small ≤ 2 ^ i := by
          have : K_small ≤ i := by simp only [Finset.mem_Icc] at hi; omega
          exact this.trans Nat.lt_two_pow_self.le
        exact ((hK_small (2 ^ i) hi_ge).le).trans (min_le_left _ _)
      have hcard : ((Finset.Icc (K_small + 1) m).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show (Finset.Icc (K_small + 1) m).card ≤ m by rw [Nat.card_Icc]; omega)
      calc
        ∑ i ∈ Finset.Icc (K_small + 1) m, rhoCoeff X μ (2 ^ i)
            ≤ ∑ _i ∈ Finset.Icc (K_small + 1) m,
                (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (K_small + 1) m).card : ℝ) *
              (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) := by simp
        _ ≤ (m : ℝ) * (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) := by gcongr
    have hsum_split : ∑ i ∈ Finset.Icc 1 m, rhoCoeff X μ (2 ^ i) ≤
        (K_small : ℝ) + (m : ℝ) * (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2)) := by linarith
    have hm_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le_k
    have hmul_mk : (m : ℝ) * ((ε₁ / 4) * Real.log 2) ≤ ((ε₁ / 4) * Real.log 2) * (k : ℝ) := by
      rw [mul_comm ((ε₁ / 4) * Real.log 2) (k : ℝ)]
      exact mul_le_mul_of_nonneg_right hm_r (by positivity)
    calc
      (∑ i ∈ Finset.Icc 1 m, rhoCoeff X μ (2 ^ i)) / (2 * (1 - ε₁))
          ≤ ((K_small : ℝ) + (m : ℝ) * (2 * (1 - ε₁) * ((ε₁ / 4) * Real.log 2))) /
              (2 * (1 - ε₁)) := div_le_div_of_nonneg_right hsum_split (by positivity)
      _ = (K_small : ℝ) / (2 * (1 - ε₁)) + (m : ℝ) * ((ε₁ / 4) * Real.log 2) := by
            field_simp [h1m₁.ne']
      _ ≤ (K_small : ℝ) / (2 * (1 - ε₁)) + ((ε₁ / 4) * Real.log 2) * (k : ℝ) :=
            add_le_add_right hmul_mk _
  have hinv_half_le_exp : ∀ x : ℝ, 0 ≤ x → x ≤ β' →
      (1 - x) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (x / (2 * (1 - β'))) := by
    intro x hx0 hxβ
    have h1 := hexp_x₀ x hx0 hxβ
    have h1_pos : 0 < Real.exp (-x / (1 - β')) := Real.exp_pos _
    have h2 : (1 - x) ^ (-(1 / 2 : ℝ)) ≤ (Real.exp (-x / (1 - β'))) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1_pos h1 (by norm_num)
    refine h2.trans_eq ?_
    rw [← Real.exp_mul]
    congr 1; field_simp [h1mβ'.ne]
  let P : ℕ → ℝ := fun k ↦
    ∏ j ∈ Finset.Icc k₁ (k - 1), (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ))
  have hP_ge1 : ∀ k : ℕ, 1 ≤ P k := by
    intro k
    dsimp only [P]
    refine finset_one_le_prod (Finset.Icc k₁ (k - 1)) fun j hj ↦ ?_
    have hj_ge : k₁ ≤ j := (Finset.mem_Icc.mp hj).1
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (by linarith [(hrho_pk j hj_ge).trans (min_le_left _ _), hβ'1])
      (by linarith [rhoCoeff_nonneg X μ (p j)]) (by norm_num)
  have hP_le_rpow : ∀ k : ℕ, P k ≤ (2 : ℝ) ^ ((ε₁ / 8) * (k : ℝ)) := by
    intro k
    dsimp only [P]
    have hterm : ∀ j ∈ Finset.Icc k₁ (k - 1),
        (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (ε₁ / 8) := by
      intro j hj
      have hj_ge : k₁ ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := hinv_half_le_exp (rhoCoeff X μ (p j)) (rhoCoeff_nonneg X μ (p j))
        ((hrho_pk j hj_ge).trans (min_le_left _ _))
      have h2 : rhoCoeff X μ (p j) / (2 * (1 - β')) ≤ (ε₁ / 8) * Real.log 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hrho_pk_small j hj_ge]
      calc
        (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ))
            ≤ Real.exp (rhoCoeff X μ (p j) / (2 * (1 - β'))) := h1
        _ ≤ Real.exp ((ε₁ / 8) * Real.log 2) := Real.exp_le_exp.mpr h2
        _ = (2 : ℝ) ^ (ε₁ / 8) := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hcard : ((Finset.Icc k₁ (k - 1)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show (Finset.Icc k₁ (k - 1)).card ≤ k by rw [Nat.card_Icc]; omega)
    calc
      ∏ j ∈ Finset.Icc k₁ (k - 1), (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ))
          ≤ ∏ _j ∈ Finset.Icc k₁ (k - 1), (2 : ℝ) ^ (ε₁ / 8) :=
              finset_prod_le_prod (Finset.Icc k₁ (k - 1))
                (fun j _ ↦ Real.rpow_nonneg (by linarith [rhoCoeff_le_one X μ (p j)]) _) hterm
      _ = ((2 : ℝ) ^ (ε₁ / 8)) ^ (Finset.Icc k₁ (k - 1)).card := by simp
      _ = (2 : ℝ) ^ ((ε₁ / 8) * ((Finset.Icc k₁ (k - 1)).card : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((ε₁ / 8) * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hcard (by positivity))
  let M : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-((k : ℝ) / 2)) * sigma X μ (2 ^ k) * P k
  let C_tail : ℝ := 2 * C_up * C_A * sigma X μ 1
  have hC_tail_nn : 0 ≤ C_tail := by
    have := sigma_nonneg X μ 1; dsimp only [C_tail]; positivity
  have hM_step : ∀ k : ℕ, k₁ ≤ k →
      M k ≤ M (k + 1) + C_tail * (2 : ℝ) ^ (-((k : ℝ) * ε₁ / 8)) := by
    intro k hk
    have hrho_lt : rhoCoeff X μ (p k) < 1 :=
      (hrho_pk k hk).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    have h1m_pk : 0 < 1 - rhoCoeff X μ (p k) := by linarith
    have hs := sigma_le_two_mul_step hX (m := 2 ^ k) hrho_lt
    rw [← pow_succ'] at hs
    have hIcc_succ : Finset.Icc k₁ k = insert k (Finset.Icc k₁ (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_notMem : k ∉ Finset.Icc k₁ (k - 1) := by simp; omega
    have hP_succ : P (k + 1) = (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) * P k := by
      dsimp only [P]
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1, hIcc_succ, Finset.prod_insert hk_notMem]
    have hpow_step : (2 : ℝ) ^ (-((k : ℝ) / 2)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have h1m_rpow_le :
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have h1m_ge : (1 / 2 : ℝ) ≤ 1 - rhoCoeff X μ (p k) := by
        linarith [(hrho_pk k hk).trans (min_le_right _ _)]
      have h1 : (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1m_ge (by norm_num)
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = 1 := h2
    have hpk_up : sigma X μ (p k) ≤
        C_up * (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) * A k * sigma X μ 1 := by
      have hd := hdyad_up (intPart ((1 - ε₁) * (k : ℝ)))
      have hfl_le_k : intPart ((1 - ε₁) * (k : ℝ)) ≤ k := by
        rw [← Nat.cast_le (α := ℝ)]
        exact (Nat.floor_le (by positivity)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hfl2_le : intPart ((1 - ε₁) * ((intPart ((1 - ε₁) * (k : ℝ)) : ℕ) : ℝ)) ≤
          intPart ((1 - ε₁) * (k : ℝ)) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfl_le_k) h1m₁.le)
      have hA : A (intPart ((1 - ε₁) * (k : ℝ))) ≤ A k := by
        dsimp only [A]
        rw [Real.exp_le_exp]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl2_le)
          fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
      have hfl_r : (intPart ((1 - ε₁) * (k : ℝ)) : ℝ) ≤ (1 - ε₁) * (k : ℝ) :=
        Nat.floor_le (by positivity)
      have hpow_le : (2 : ℝ) ^ ((intPart ((1 - ε₁) * (k : ℝ)) : ℝ) / 2) ≤
          (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hnn_s1 : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
      have hnn_A : 0 ≤ A (intPart ((1 - ε₁) * (k : ℝ))) := Real.exp_pos _ |>.le
      have hnn_p : 0 ≤ (2 : ℝ) ^ ((intPart ((1 - ε₁) * (k : ℝ)) : ℝ) / 2) := by positivity
      calc
        sigma X μ (p k)
            ≤ C_up * (2 : ℝ) ^ ((intPart ((1 - ε₁) * (k : ℝ)) : ℝ) / 2) *
                A (intPart ((1 - ε₁) * (k : ℝ))) * sigma X μ 1 := hd
        _ ≤ C_up * (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) * A k * sigma X μ 1 := by gcongr
    have hrem_le : (2 : ℝ) ^ (-((k : ℝ) / 2)) *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
          (2 * sigma X μ (p k))) * P k ≤
        C_tail * (2 : ℝ) ^ (-((k : ℝ) * ε₁ / 8)) := by
      have hpow_combine : (2 : ℝ) ^ (-((k : ℝ) / 2)) *
          ((2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) *
            ((2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ)) * (2 : ℝ) ^ ((ε₁ / 8) * (k : ℝ)))) =
          (2 : ℝ) ^ (-((k : ℝ) * ε₁ / 8)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hnn_s1 : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
      have hnn_pk : 0 ≤ sigma X μ (p k) := sigma_nonneg X μ (p k)
      have hnn_pow : 0 ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) := by positivity
      have hnn_P : 0 ≤ P k := le_trans zero_le_one (hP_ge1 k)
      have hA := hA_rpow k
      have hP := hP_le_rpow k
      have hnn_2p : 0 ≤ (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) := by positivity
      have hnn_2e : 0 ≤ (2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ)) := by positivity
      calc
        (2 : ℝ) ^ (-((k : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
              (2 * sigma X μ (p k))) * P k
            ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) * (1 * (2 * sigma X μ (p k))) * P k := by gcongr
        _ = (2 : ℝ) ^ (-((k : ℝ) / 2)) * (2 * sigma X μ (p k)) * P k := by ring
        _ ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) *
              (2 * (C_up * (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) * A k * sigma X μ 1)) * P k := by
              gcongr
        _ ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) *
              (2 * (C_up * (2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) *
                (C_A * (2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ))) * sigma X μ 1)) *
              (2 : ℝ) ^ ((ε₁ / 8) * (k : ℝ)) := by gcongr
        _ = (2 * C_up * C_A * sigma X μ 1) *
              ((2 : ℝ) ^ (-((k : ℝ) / 2)) *
                ((2 : ℝ) ^ ((1 - ε₁) * (k : ℝ) / 2) *
                  ((2 : ℝ) ^ ((ε₁ / 4) * (k : ℝ)) * (2 : ℝ) ^ ((ε₁ / 8) * (k : ℝ))))) := by ring
        _ = C_tail * (2 : ℝ) ^ (-((k : ℝ) * ε₁ / 8)) := by dsimp only [C_tail]; rw [hpow_combine]
    have hmain_eq : (2 : ℝ) ^ (-((k : ℝ) / 2)) *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
          sigma X μ (2 ^ (k + 1))) * P k = M (k + 1) := by
      dsimp only [M]
      rw [hP_succ]
      calc
        (2 : ℝ) ^ (-((k : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
              sigma X μ (2 ^ (k + 1))) * P k
            = ((2 : ℝ) ^ (-((k : ℝ) / 2)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
                sigma X μ (2 ^ (k + 1)) *
                ((1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) * P k) := by ring
        _ = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) * sigma X μ (2 ^ (k + 1)) *
              ((1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) * P k) := by rw [hpow_step]
    have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) * P k :=
      mul_nonneg (by positivity) (le_trans zero_le_one (hP_ge1 k))
    calc
      M k = sigma X μ (2 ^ k) * ((2 : ℝ) ^ (-((k : ℝ) / 2)) * P k) := by dsimp only [M]; ring
      _ ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
            (sigma X μ (2 ^ (k + 1)) + 2 * sigma X μ (p k))) *
            ((2 : ℝ) ^ (-((k : ℝ) / 2)) * P k) := mul_le_mul_of_nonneg_right hs hcoeff_nn
      _ = (2 : ℝ) ^ (-((k : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
              sigma X μ (2 ^ (k + 1))) * P k +
          (2 : ℝ) ^ (-((k : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ (p k)) ^ (-(1 / 2 : ℝ)) *
              (2 * sigma X μ (p k))) * P k := by ring
      _ ≤ M (k + 1) + C_tail * (2 : ℝ) ^ (-((k : ℝ) * ε₁ / 8)) := by rw [hmain_eq]; linarith
  let r₀ : ℝ := (2 : ℝ) ^ (-(ε₁ / 8))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₀_lt1 : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr₀_pos : 0 < 1 - r₀ := by linarith
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (hX.sigma_pos (Nat.one_le_pow k 2 (by norm_num)))) (lt_of_lt_of_le zero_lt_one (hP_ge1 k))
  let δ₀ : ℝ := min (ε₁ / 16) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hδ₀_lt1 : δ₀ < 1 := hδ₀_le.trans_lt (by norm_num)
  have h2_negδ₀ : (2 : ℝ) ^ (-δ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (1 - (2 : ℝ) ^ (-δ₀)) (by linarith))
  have hrho_p₀ : rhoCoeff X μ p₀ ≤ 1 - (2 : ℝ) ^ (-δ₀) := (hp₀ p₀ le_rfl).le
  have hrho_p₀_lt1 : rhoCoeff X μ p₀ < 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ₀)]
  let Q₀ : ℝ := (2 : ℝ) ^ ((1 - δ₀) / 2)
  let Q₀' : ℝ := (2 : ℝ) ^ ((1 - 2 * δ₀) / 2)
  have hQ₀'_gt1 : 1 < Q₀' := Real.one_lt_rpow (by norm_num) (by linarith)
  have hQ₀_sub_pos : 0 < Q₀ - Q₀' := by
    have : Q₀' < Q₀ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  have hstep₀ : ∀ m : ℕ, Q₀ * sigma X μ m - 2 * sigma X μ p₀ ≤ sigma X μ (2 * m) := by
    intro m
    have h1 := sigma_le_two_mul_step hX (m := m) hrho_p₀_lt1
    have h1m_ge : (2 : ℝ) ^ (-δ₀) ≤ 1 - rhoCoeff X μ p₀ := by linarith
    have hcoeff : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ)) ≤ Q₀⁻¹ := by
      have hpow_le : (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ (-δ₀)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) h1m_ge (by norm_num)
      calc
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-δ₀)) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (δ₀ / 2) := by
              rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ = Q₀⁻¹ := by
              dsimp only [Q₀]
              rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
    have hnn : 0 ≤ sigma X μ (2 * m) + 2 * sigma X μ p₀ := by
      linarith [sigma_nonneg X μ (2 * m), sigma_nonneg X μ p₀]
    have h2 : sigma X μ m ≤ Q₀⁻¹ * (sigma X μ (2 * m) + 2 * sigma X μ p₀) :=
      h1.trans (mul_le_mul_of_nonneg_right hcoeff hnn)
    have hQ₀_pos : 0 < Q₀ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ hQ₀_pos] at h2
    linarith [mul_comm (sigma X μ m) Q₀]
  let B_const : ℝ := (2 * sigma X μ p₀) / (Q₀ - Q₀') + 1
  have hB_const_pos : 0 < B_const := by
    have := sigma_nonneg X μ p₀; dsimp only [B_const]; positivity
  obtain ⟨N_big, hN_big⟩ := eventually_atTop.mp (tendsto_atTop.mp hX.sigma_tendsto_atTop B_const)
  let k₀_c : ℕ := max k₁ (Nat.clog 2 (max N_big 1))
  have hk₁_le_k₀c : k₁ ≤ k₀_c := le_max_left _ _
  have h2k₀_ge : N_big ≤ 2 ^ k₀_c :=
    (le_max_left N_big 1).trans ((Nat.le_pow_clog (by norm_num) _).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
  have hcoarse_dyad : ∀ d : ℕ, B_const * Q₀' ^ d ≤ sigma X μ (2 ^ (k₀_c + d)) := by
    intro d
    induction d with
    | zero => simpa using hN_big (2 ^ k₀_c) h2k₀_ge
    | succ d ihd =>
      have hs := hstep₀ (2 ^ (k₀_c + d))
      have hpow_eq : 2 * 2 ^ (k₀_c + d) = 2 ^ (k₀_c + (d + 1)) := by
        rw [← Nat.add_assoc, pow_succ']
      rw [hpow_eq] at hs
      have h2p₀_le : 2 * sigma X μ p₀ ≤ (Q₀ - Q₀') * B_const := by
        dsimp only [B_const]; rw [mul_add, mul_div_cancel₀ _ hQ₀_sub_pos.ne']; linarith
      have hQ₀'_pow_ge1 : 1 ≤ Q₀' ^ d := one_le_pow₀ hQ₀'_gt1.le
      have h2p₀_le' : 2 * sigma X μ p₀ ≤ (Q₀ - Q₀') * (B_const * Q₀' ^ d) := by
        nlinarith [mul_pos hQ₀_sub_pos hB_const_pos]
      have hQ₀_pos : 0 < Q₀ := by linarith
      calc
        B_const * Q₀' ^ (d + 1)
            = Q₀ * (B_const * Q₀' ^ d) - (Q₀ - Q₀') * (B_const * Q₀' ^ d) := by rw [pow_succ']; ring
        _ ≤ Q₀ * sigma X μ (2 ^ (k₀_c + d)) - 2 * sigma X μ p₀ := by gcongr
        _ ≤ sigma X μ (2 ^ (k₀_c + (d + 1))) := hs
  let c_M0 : ℝ := B_const * (2 : ℝ) ^ (-((k₀_c : ℝ) / 2))
  have hc_M0_pos : 0 < c_M0 := by dsimp only [c_M0]; positivity
  let r_ratio : ℝ := (2 : ℝ) ^ (-(ε₁ / 8 - δ₀))
  have hr_ratio_lt1 : r_ratio < 1 := by
    have : δ₀ ≤ ε₁ / 16 := min_le_left _ _
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨k_off, hk_off⟩ := exists_pow_lt_of_lt_one
    (div_pos (by linarith : 0 < c_M0 / 2) (by positivity : 0 < C_tail / (1 - r₀) + 1)) hr_ratio_lt1
  let k₂ : ℕ := k₀_c + k_off
  have hk₀c_le_k₂ : k₀_c ≤ k₂ := Nat.le_add_right k₀_c k_off
  have hk₁_le_k₂ : k₁ ≤ k₂ := hk₁_le_k₀c.trans hk₀c_le_k₂
  have hk₂_dom : (C_tail / (1 - r₀)) * r₀ ^ k₂ ≤ M k₂ / 2 := by
    have hs := hcoarse_dyad k_off
    have hQ_pow : (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * Q₀' ^ k_off =
        (2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k_off : ℝ))) := by
      dsimp only [Q₀', k₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hkoff_le : (k_off : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.le_add_left k_off k₀_c
    have hpow_d : (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) ≤ (2 : ℝ) ^ (-(δ₀ * (k_off : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hM_k₂ : c_M0 * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) ≤ M k₂ := by
      dsimp only [M, c_M0]
      have h1 : (2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) ≤
          (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * Q₀' ^ k_off := by rw [hQ_pow]; gcongr
      have h2 : B_const * ((2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ)))) ≤
          (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * (B_const * Q₀' ^ k_off) := by
        calc
          B_const * ((2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))))
              ≤ B_const * ((2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * Q₀' ^ k_off) := by gcongr
          _ = (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * (B_const * Q₀' ^ k_off) := by ring
      have hnn_lhs : 0 ≤ (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * sigma X μ (2 ^ k₂) :=
        mul_nonneg (by positivity) (sigma_nonneg X μ (2 ^ k₂))
      calc
        B_const * (2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ)))
            = B_const * ((2 : ℝ) ^ (-((k₀_c : ℝ) / 2)) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ)))) := by ring
        _ ≤ (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * (B_const * Q₀' ^ k_off) := h2
        _ ≤ (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * sigma X μ (2 ^ k₂) := by gcongr
        _ = (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * sigma X μ (2 ^ k₂) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (-((k₂ : ℝ) / 2)) * sigma X μ (2 ^ k₂) * P k₂ := by
              have := hP_ge1 k₂; gcongr
    have hpow_rel : r₀ ^ k₂ = r_ratio ^ k₂ * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) := by
      dsimp only [r₀, r_ratio]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hr_pow_le : r_ratio ^ k₂ ≤ r_ratio ^ k_off :=
      pow_le_pow_of_le_one (Real.rpow_pos_of_pos (by norm_num) _).le hr_ratio_lt1.le
        (Nat.le_add_left k_off k₀_c)
    have h1 : (C_tail / (1 - r₀)) * r_ratio ^ k₂ ≤ c_M0 / 2 := by
      have h3 : (C_tail / (1 - r₀) + 1) * r_ratio ^ k_off ≤ c_M0 / 2 :=
        ((lt_div_iff₀' (by positivity : 0 < C_tail / (1 - r₀) + 1)).mp hk_off).le
      have : 0 ≤ C_tail / (1 - r₀) := div_nonneg hC_tail_nn h1mr₀_pos.le
      have : 0 ≤ r_ratio ^ k₂ := pow_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le _
      nlinarith
    rw [hpow_rel]
    calc
      (C_tail / (1 - r₀)) * (r_ratio ^ k₂ * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))))
          = ((C_tail / (1 - r₀)) * r_ratio ^ k₂) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) := by ring
      _ ≤ (c_M0 / 2) * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ))) := by gcongr
      _ = (c_M0 * (2 : ℝ) ^ (-(δ₀ * (k₂ : ℝ)))) / 2 := by ring
      _ ≤ M k₂ / 2 := div_le_div_of_nonneg_right hM_k₂ (by norm_num)
  refine ⟨k₁, k₂, hk₁_fl, hk₁_le_k₂, fun j hj ↦ (hrho_pk j hj).trans (min_le_left _ _),
    M k₂ / 2, div_pos (hM_pos k₂) (by norm_num), fun r hr ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  have htele : M k₂ ≤ M (k₂ + d) + C_tail * ∑ m ∈ Finset.range d, r₀ ^ (k₂ + m) := by
    induction d with
    | zero => simp
    | succ d ihd =>
      have hs := hM_step (k₂ + d) (hk₁_le_k₂.trans (Nat.le_add_right k₂ d))
      have hpow_eq : (2 : ℝ) ^ (-(((k₂ + d : ℕ) : ℝ) * ε₁ / 8)) = r₀ ^ (k₂ + d) := by
        dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hpow_eq] at hs
      rw [← Nat.add_assoc, Finset.sum_range_succ, mul_add]
      have ih1 := ihd (Nat.le_add_right k₂ d)
      linarith
  have hsum_le : ∑ m ∈ Finset.range d, r₀ ^ (k₂ + m) ≤ r₀ ^ k₂ / (1 - r₀) := by
    have hfac : ∀ m : ℕ, r₀ ^ (k₂ + m) = r₀ ^ k₂ * r₀ ^ m := fun m ↦ pow_add r₀ k₂ m
    simp_rw [hfac, ← Finset.mul_sum]
    rw [geom_sum_eq hr₀_lt1.ne]
    have h1 : (r₀ ^ d - 1) / (r₀ - 1) ≤ 1 / (1 - r₀) := by
      have hrew : (r₀ ^ d - 1) / (r₀ - 1) = (1 - r₀ ^ d) / (1 - r₀) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr₀_pos.le d]) h1mr₀_pos.le
    calc
      r₀ ^ k₂ * ((r₀ ^ d - 1) / (r₀ - 1)) ≤ r₀ ^ k₂ * (1 / (1 - r₀)) := by gcongr
      _ = r₀ ^ k₂ / (1 - r₀) := by ring
  have h2 : C_tail * ∑ m ∈ Finset.range d, r₀ ^ (k₂ + m) ≤ (C_tail / (1 - r₀)) * r₀ ^ k₂ := by
    calc
      C_tail * ∑ m ∈ Finset.range d, r₀ ^ (k₂ + m)
          ≤ C_tail * (r₀ ^ k₂ / (1 - r₀)) := by gcongr
      _ = (C_tail / (1 - r₀)) * r₀ ^ k₂ := by ring
  dsimp only [M, P] at htele
  linarith

private lemma peligrad_lemma1_dyadic_lower {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂1 : ε₂ < 1) :
    ∃ c_dyad : ℝ, 0 < c_dyad ∧ ∃ k₂ : ℕ, ∀ r : ℕ, k₂ ≤ r →
      c_dyad * (2 : ℝ) ^ (r : ℝ) *
        Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) ≤ sigma X μ (2 ^ r) ^ 2 := by
  obtain ⟨_, C_up, _, hC_up_pos, hdyad_up, _⟩ := peligrad_lemma1_upper hX hε₁0 hε₁₂ hε₂1
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  let β' : ℝ := (ε₂ - ε₁) / (1 - ε₁)
  have hβ'0 : 0 < β' := div_pos (by linarith) h1m₁
  have h1mβ' : 1 - β' = (1 - ε₂) / (1 - ε₁) := by dsimp only [β']; field_simp [h1m₁.ne']; ring
  have h1mβ'_pos : 0 < 1 - β' := by rw [h1mβ']; exact div_pos h1m₂ h1m₁
  have hβ'1 : β' < 1 := by linarith
  have hexp_x₀ : ∀ x : ℝ, 0 ≤ x → x ≤ β' → Real.exp (-x / (1 - β')) ≤ 1 - x := by
    intro x hx0 hxβ
    have hx_lt1 : x < 1 := hxβ.trans_lt hβ'1
    have hinv_le : (1 - x)⁻¹ ≤ 1 + x / (1 - β') := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hmul_le : x * (1 - β') ≤ x * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0
      have hdiv_ge : x ≤ (x / (1 - β')) * (1 - x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mβ'_pos]
        exact hmul_le
      linarith [show (1 + x / (1 - β')) * (1 - x) = (1 - x) + (x / (1 - β')) * (1 - x) by ring]
    have hexp_pos : (1 - x)⁻¹ ≤ Real.exp (x / (1 - β')) :=
      hinv_le.trans ((Real.add_one_le_exp _).trans_eq' (add_comm _ _))
    rw [neg_div, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by linarith) hexp_pos
  obtain ⟨k₁, k₂, hk₁_fl, hk₁_le_k₂, hrho_le_β', c_M, hc_M_pos, hM_lo⟩ :=
    peligrad_dyadic_M_lower hX hε₁0 (hε₁₂.trans hε₂1) hβ'0 hβ'1 hC_up_pos hdyad_up hexp_x₀
  let c_dyad : ℝ := c_M ^ 2 * Real.exp (-(1 / (1 - ε₂)))
  refine ⟨c_dyad, by positivity, k₂, fun r hr ↦ ?_⟩
  have hM := hM_lo r hr
  let p : ℕ → ℕ := fun j ↦ 2 ^ intPart ((1 - ε₁) * (j : ℝ))
  let P_r : ℝ := ∏ j ∈ Finset.Icc k₁ (r - 1), (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ))
  have hP_pos : 0 < P_r := Finset.prod_pos fun j hj ↦
    Real.rpow_pos_of_pos (by linarith [hrho_le_β' j (Finset.mem_Icc.mp hj).1, hβ'1]) _
  have hP_le_exp : P_r ≤ Real.exp ((1 / (2 * (1 - ε₂))) *
      (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i))) := by
    have hterm : ∀ j ∈ Finset.Icc k₁ (r - 1),
        (1 - rhoCoeff X μ (p j)) ^ (-(1 / 2 : ℝ)) ≤
          Real.exp (rhoCoeff X μ (p j) / (2 * (1 - β'))) := by
      intro j hj
      have hj_ge : k₁ ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := hexp_x₀ (rhoCoeff X μ (p j)) (rhoCoeff_nonneg X μ (p j)) (hrho_le_β' j hj_ge)
      have h2 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      refine h2.trans_eq ?_
      rw [← Real.exp_mul]; congr 1; field_simp [h1mβ'_pos.ne']
    have habel := abel_dyadic_rho_sum_le X μ hε₁0 (hε₁₂.trans hε₂1) hk₁_fl (hk₁_le_k₂.trans hr)
    have hcoeff_eq : (1 / (2 * (1 - β'))) * (1 / (1 - ε₁)) = 1 / (2 * (1 - ε₂)) := by
      rw [h1mβ']; field_simp [h1m₁.ne', h1m₂.ne']
    calc
      P_r ≤ ∏ j ∈ Finset.Icc k₁ (r - 1), Real.exp (rhoCoeff X μ (p j) / (2 * (1 - β'))) :=
            finset_prod_le_prod (Finset.Icc k₁ (r - 1))
              (fun j _ ↦ Real.rpow_nonneg (by linarith [rhoCoeff_le_one X μ (p j)]) _) hterm
      _ = Real.exp ((∑ j ∈ Finset.Icc k₁ (r - 1), rhoCoeff X μ (p j)) / (2 * (1 - β'))) := by
            rw [← Real.exp_sum, Finset.sum_div]
      _ ≤ Real.exp ((1 / (2 * (1 - β'))) *
            ((1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
              rhoCoeff X μ (2 ^ i)))) := by
            rw [Real.exp_le_exp, one_div, div_eq_inv_mul]
            dsimp only [p]
            exact mul_le_mul_of_nonneg_left habel (by positivity)
      _ = Real.exp ((1 / (2 * (1 - ε₂))) *
            (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
              rhoCoeff X μ (2 ^ i))) := by
            rw [← mul_assoc, hcoeff_eq]
  have h1 : c_M ≤ ((2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r)) * P_r := hM
  have h2 : c_M ^ 2 ≤ ((2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r)) ^ 2 * P_r ^ 2 := by
    have hsq := pow_le_pow_left₀ hc_M_pos.le h1 2
    linarith [show (((2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r)) * P_r) ^ 2 =
      ((2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r)) ^ 2 * P_r ^ 2 by ring]
  have hP_sq : P_r ^ 2 ≤ Real.exp (1 / (1 - ε₂)) *
      Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (1 - ε₂)) := by
    have hsq := pow_le_pow_left₀ hP_pos.le hP_le_exp 2
    refine hsq.trans_eq ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [h1m₂.ne']; ring
  have hpow_sq : ((2 : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 = (2 : ℝ) ^ (-(r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h3 : c_M ^ 2 ≤ (2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2 *
      (Real.exp (1 / (1 - ε₂)) *
        Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) := by
    calc
      c_M ^ 2 ≤ ((2 : ℝ) ^ (-((r : ℝ) / 2)) * sigma X μ (2 ^ r)) ^ 2 * P_r ^ 2 := h2
      _ = ((2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2) * P_r ^ 2 := by rw [← hpow_sq]; ring
      _ ≤ ((2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2) *
            (Real.exp (1 / (1 - ε₂)) *
              Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
                rhoCoeff X μ (2 ^ i)) / (1 - ε₂))) := by gcongr
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (r : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hexp_neg_pos : 0 < Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
      rhoCoeff X μ (2 ^ i)) / (1 - ε₂))) := Real.exp_pos _
  have hcancel1 : (2 : ℝ) ^ (r : ℝ) * ((2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2) =
      sigma X μ (2 ^ r) ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  have hcancel2 : (Real.exp (1 / (1 - ε₂)) *
      Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (1 - ε₂))) *
      (Real.exp (-(1 / (1 - ε₂))) *
        Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂)))) = 1 := by
    rw [Real.exp_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
  dsimp only [c_dyad]
  calc
    c_M ^ 2 * Real.exp (-(1 / (1 - ε₂))) * (2 : ℝ) ^ (r : ℝ) *
        Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂)))
        = ((2 : ℝ) ^ (r : ℝ) *
            (Real.exp (-(1 / (1 - ε₂))) *
              Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
                rhoCoeff X μ (2 ^ i)) / (1 - ε₂))))) * c_M ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ (r : ℝ) *
          (Real.exp (-(1 / (1 - ε₂))) *
            Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
              rhoCoeff X μ (2 ^ i)) / (1 - ε₂))))) *
          ((2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2 *
            (Real.exp (1 / (1 - ε₂)) *
              Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
                rhoCoeff X μ (2 ^ i)) / (1 - ε₂)))) := by gcongr
    _ = ((2 : ℝ) ^ (r : ℝ) * ((2 : ℝ) ^ (-(r : ℝ)) * sigma X μ (2 ^ r) ^ 2)) *
          ((Real.exp (1 / (1 - ε₂)) *
              Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
                rhoCoeff X μ (2 ^ i)) / (1 - ε₂))) *
            (Real.exp (-(1 / (1 - ε₂))) *
              Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
                rhoCoeff X μ (2 ^ i)) / (1 - ε₂))))) := by ring
    _ = sigma X μ (2 ^ r) ^ 2 := by rw [hcancel1, hcancel2, mul_one]

/-- Peligrad (1987, Lemma 1; `\label{lem:1:peligrad:1987}` in `arXiv:2609.04638`):
Under `IbragimovCondition X μ`, for every $0 < \varepsilon_1 < \varepsilon_2 < 1$, there exist
constants $\overline{c}_1, \overline{c}_2 > 0$ (depending only on the process law and
$\varepsilon_1, \varepsilon_2$) such that for all $n \ge 1$,
$\sigma_n^2 \le \overline{c}_1 n \mathbb{E}[X_0^2]
  \exp\bigl(\sum_{i=1}^{[(1-\varepsilon_1)\log_2 n]} \rho(2^i)/(1-\varepsilon_1)\bigr)
  = n \overline{h}(n)$ and
$\sigma_n^2 \ge \overline{c}_2 n
  \exp\bigl(-\sum_{i=1}^{[(1-\varepsilon_1)\log_2 n]} \rho(2^i)/(1-\varepsilon_2)\bigr)
  = n \underline{h}(n)$. -/
theorem peligrad_lemma1 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂1 : ε₂ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n ∧
        (n : ℝ) * underlineH X μ c₂ ε₁ ε₂ n ≤ sigma X μ n ^ 2 := by
  obtain ⟨c₁, _, hc₁_pos, _, _, hupper⟩ := peligrad_lemma1_upper hX hε₁0 hε₁₂ hε₂1
  obtain ⟨c_dyad, hc_dyad_pos, k₂, hdyad_lo⟩ :=
    peligrad_lemma1_dyadic_lower hX hε₁0 hε₁₂ hε₂1
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  obtain ⟨N_mono, hN_mono⟩ := ibragimov_variance_almost_mono hX.measurable hX.stationary
    hX.memLp_two hX.isRhoMixing hX.variance_tendsto_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  let N_cut : ℕ := max (2 * N_mono + 2) (2 ^ (k₂ + 1))
  have hN_cut_pos : 1 ≤ N_cut := by dsimp only [N_cut]; omega
  let c_fin : ℝ := (Finset.Icc 1 N_cut).inf' ⟨1, Finset.left_mem_Icc.mpr hN_cut_pos⟩
    fun j ↦ sigma X μ j ^ 2 / (j : ℝ)
  have hc_fin_pos : 0 < c_fin := by
    rw [Finset.lt_inf'_iff ⟨1, Finset.left_mem_Icc.mpr hN_cut_pos⟩]
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact div_pos (sq_pos_of_pos (hX.sigma_pos hj1)) (Nat.cast_pos.mpr hj1)
  let c₂ : ℝ := min (c_dyad / 4) c_fin
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) hc_fin_pos
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n hn ↦ ⟨hupper n hn, ?_⟩⟩
  by_cases hn_le : n ≤ N_cut
  · have hexp_le1 : Real.exp
        (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i) :=
        Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
      have : 0 ≤ (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (1 - ε₂) := div_nonneg hsum_nn h1m₂.le
      linarith
    have hmem : n ∈ Finset.Icc 1 N_cut := Finset.mem_Icc.mpr ⟨hn, hn_le⟩
    have hinf := Finset.inf'_le (fun j ↦ sigma X μ j ^ 2 / (j : ℝ)) hmem
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) * c₂ ≤ sigma X μ n ^ 2 := by
      have hc₂_le : c₂ ≤ sigma X μ n ^ 2 / (n : ℝ) := (min_le_right _ _).trans hinf
      rw [le_div_iff₀ hn_pos] at hc₂_le
      linarith [mul_comm c₂ (n : ℝ)]
    rw [underlineH_def]
    calc
      (n : ℝ) * (c₂ * Real.exp
          (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
            (1 - ε₂))))
          ≤ (n : ℝ) * (c₂ * 1) := by gcongr
      _ = (n : ℝ) * c₂ := by ring
      _ ≤ sigma X μ n ^ 2 := h1
  · rw [not_le] at hn_le
    set r : ℕ := intPart (log2 (n : ℝ))
    have h2r_le_n : 2 ^ r ≤ n := two_pow_intPart_log2_le hn
    have hn_lt_2r1 : n < 2 ^ (r + 1) := lt_two_pow_intPart_log2_succ hn
    have hr_ge_k₂ : k₂ ≤ r := by
      by_contra hlt
      rw [not_le] at hlt
      have hr1_le : r + 1 ≤ k₂ + 1 := by omega
      have h1 : n < 2 ^ (k₂ + 1) := hn_lt_2r1.trans_le (Nat.pow_le_pow_right (by norm_num) hr1_le)
      dsimp only [N_cut] at hn_le
      omega
    have h2r_ge_N : N_mono ≤ 2 ^ r := by
      have : 2 * N_mono + 2 < 2 * 2 ^ r := by
        have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        dsimp only [N_cut] at hn_le
        omega
      omega
    have hmono := hN_mono (2 ^ r) n h2r_ge_N h2r_le_n
    rw [← sq_sigma, ← sq_sigma] at hmono
    have hdyad := hdyad_lo r hr_ge_k₂
    have hn_le_2r : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (r : ℝ) := by
      have h1 : (n : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt_2r1.le
      simpa only [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        using h1
    have hfl_r_le_n : intPart ((1 - ε₁) * (r : ℝ)) ≤ intPart ((1 - ε₁) * log2 (n : ℝ)) := by
      have hr_le_log : (r : ℝ) ≤ log2 (n : ℝ) :=
        Nat.floor_le (log2_nonneg (Nat.one_le_cast.mpr hn))
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left hr_le_log (by linarith))
    have hexp_mono : Real.exp
        (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) ≤
        Real.exp (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) := by
      rw [Real.exp_le_exp]
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ h1m₂.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_r_le_n)
        fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    have h1 : (n : ℝ) * (c₂ * Real.exp
        (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂)))) ≤ sigma X μ n ^ 2 := by
      calc
        (n : ℝ) * (c₂ * Real.exp
            (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
              (1 - ε₂))))
            ≤ (2 * (2 : ℝ) ^ (r : ℝ)) * ((c_dyad / 4) * Real.exp
                (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
                  (1 - ε₂)))) := by
              have : c₂ ≤ c_dyad / 4 := min_le_left _ _
              gcongr
        _ = (1 / 2 : ℝ) * (c_dyad * (2 : ℝ) ^ (r : ℝ) * Real.exp
              (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
                (1 - ε₂)))) := by ring
        _ ≤ (1 / 2 : ℝ) * sigma X μ (2 ^ r) ^ 2 := by gcongr
        _ ≤ sigma X μ n ^ 2 := by linarith
    exact h1

end PeligradLemma1

end Papers.arxiv_2609_04638
