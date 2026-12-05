/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.GeneralBound

/-!
# Surprise Probability Corollary (Section 4.1, Appendix A.1)

This module establishes the bounded-differences estimate (`lemma_bdd_surprise`,
`lemma:bdd_lemma_surprise`) and the mean-squared error upper bound
(`corollary_surprise_probability`, `corollary:surprise_probability`) for the leave-a-window-out
surprise probability estimator `surpriseEstimator`, together with shared window-partition helper
lemmas used by the other concrete functional corollaries.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

section WindowCorollaryHelpers

lemma mod_class_deletedWindow_subset_retainedSet {n τ : ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (hmod : j₁.1 % τ = j₂.1 % τ) :
    deletedWindow n τ j₁ ⊆ retainedSet n τ j₂ := by
  intro k hk
  rw [mem_deletedWindow] at hk
  rw [mem_retainedSet]
  have hlt_or_gt : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 :=
    lt_or_gt_of_ne fun h ↦ hne (Fin.ext h)
  rcases hlt_or_gt with h12 | h21
  · left
    have hdiv : τ ∣ j₂.1 - j₁.1 := (Nat.modEq_iff_dvd' h12.le).mp hmod
    have hdiff : τ ≤ j₂.1 - j₁.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h12) hdiv
    omega
  · right
    have hdiv : τ ∣ j₁.1 - j₂.1 := (Nat.modEq_iff_dvd' h21.le).mp hmod.symm
    have hdiff : τ ≤ j₁.1 - j₂.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h21) hdiv
    omega

lemma avg_sum_mod_classes {n τ : ℕ} (hτ : 0 < τ) (hn : 0 < n)
    {c : ℝ} (g : Fin n → ℝ)
    (hclass : ∀ u : Fin τ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % τ = u.1), g j ≤ c) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, g j ≤ c * (τ : ℝ) / n := by
  have hsum_part : ∑ j : Fin n, g j =
      ∑ u : Fin τ, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % τ = u.1), g j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single ⟨j.1 % τ, Nat.mod_lt _ hτ⟩]
    · simp
    · intro u _ hu; rw [ite_eq_right]; exact fun h ↦ hu (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have htot : ∑ j : Fin n, g j ≤ c * (τ : ℝ) := by
    rw [hsum_part]
    calc ∑ u : Fin τ, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % τ = u.1), g j
        ≤ ∑ _u : Fin τ, c := Finset.sum_le_sum fun u _ ↦ hclass u
      _ = c * (τ : ℝ) := by simp [mul_comm]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ j : Fin n, g j
      ≤ (n : ℝ)⁻¹ * (c * (τ : ℝ)) := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hnpos.le)
    _ = c * (τ : ℝ) / n := by ring

lemma boundedDiff_update_sum_le {α : Type*} {n : ℕ} (loc : Fin n → (Fin n → α) → ℝ)
    (x : Fin n → α) (k : Fin n) (a b : α) {M : ℝ}
    (hcard : ((Finset.univ.filter fun j : Fin n ↦
      loc j (Function.update x k a) ≠ loc j (Function.update x k b)).card : ℝ) ≤ M)
    (hloc : ∀ j, |loc j (Function.update x k a) - loc j (Function.update x k b)| ≤ 1) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, loc j (Function.update x k a) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, loc j (Function.update x k b)| ≤ M / n := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  let S := Finset.univ.filter fun j : Fin n ↦
    loc j (Function.update x k a) ≠ loc j (Function.update x k b)
  calc (n : ℝ)⁻¹ * |∑ j : Fin n, (loc j (Function.update x k a) - loc j (Function.update x k b))|
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
          |loc j (Function.update x k a) - loc j (Function.update x k b)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnpos.le)
    _ = (n : ℝ)⁻¹ * ∑ j ∈ S, |loc j (Function.update x k a) - loc j (Function.update x k b)| := by
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin n ↦ loc j (Function.update x k a) ≠ loc j (Function.update x k b))]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
            ¬ (loc j (Function.update x k a) ≠ loc j (Function.update x k b))),
            |loc j (Function.update x k a) - loc j (Function.update x k b)| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have heq := not_not.mp (Finset.mem_filter.mp hj).2
          simp [heq]
        rw [hzero, add_zero]
    _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ S, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hloc j) (inv_nonneg.mpr hnpos.le)
    _ = (n : ℝ)⁻¹ * (S.card : ℝ) := by simp
    _ ≤ (n : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hnpos.le)
    _ = M / n := by ring

lemma sub_lt_of_lt_retained {n τ : ℕ} {i j : Fin n} (hij : i.1 < j.1) :
    i ∈ retainedSet n τ j :=
  mem_retainedSet.mpr (Or.inl hij)

end WindowCorollaryHelpers

/-! ### Surprise Probability (Section 4.1, Corollary 1) -/

section SurpriseCorollary

private lemma measurable_surpriseFunctional_empirical {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (m : ℕ) :
    Measurable (fun p : α × (Fin m → α) ↦
      surpriseFunctional p.1 (empiricalCountingMeasure p.2)) := by
  let S : Set (α × (Fin m → α)) := {p | ∀ i : Fin m, p.2 i ≠ p.1}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin m, {p : α × (Fin m → α) | p.2 i = p.1}ᶜ by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun
        ((measurable_pi_apply i).comp (measurable_snd (α := α) (β := Fin m → α)))
        measurable_fst).compl
  have hfn : (fun p : α × (Fin m → α) ↦
      surpriseFunctional p.1 (empiricalCountingMeasure p.2)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p ∈ S
    · have h0 : (empiricalCountingMeasure p.2 : Measure α) {p.1} = 0 :=
        (empiricalCountingMeasure_singleton_eq_zero_iff p.2 p.1).mpr hp
      rw [surpriseFunctional_def, ite_eq_left h0, Set.indicator_of_mem hp]
    · have hne : (empiricalCountingMeasure p.2 : Measure α) {p.1} ≠ 0 := by
        rwa [ne_eq, empiricalCountingMeasure_singleton_eq_zero_iff]
      rw [surpriseFunctional_def, ite_eq_right hne, Set.indicator_of_notMem hp]
  rw [hfn]
  exact measurable_const.indicator hS

private lemma hasDeletionStabilityAt_surprise {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableEq α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k)) (hτ1 : 1 ≤ τ) (hn : 0 < n) :
    HasDeletionStabilityAt μ X surpriseFunctional n τ ((τ : ℝ) / n) := by
  classical
  rw [hasDeletionStabilityAt_iff]
  refine ⟨by positivity, ?_⟩
  let A_all : Set Ω := {ω | ∀ m : Fin n, X m.1 ω ≠ X n ω}
  have hA_all_meas : MeasurableSet A_all := by
    rw [show A_all = ⋂ m : Fin n, {ω | X m.1 ω = X n ω}ᶜ by ext; simp [A_all]]
    exact MeasurableSet.iInter fun m ↦ (measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)).compl
  let A_ret : Fin n → Set Ω := fun i ↦ {ω | ∀ m ∈ retainedSet n τ i, X m.1 ω ≠ X n ω}
  have hA_ret_meas : ∀ i, MeasurableSet (A_ret i) := fun i ↦ by
    rw [show A_ret i = ⋂ m ∈ retainedSet n τ i, {ω | X m.1 ω = X n ω}ᶜ by ext; simp [A_ret]]
    exact MeasurableSet.biInter (retainedSet n τ i).countable_toSet fun m _ ↦
      (measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)).compl
  let E : Fin n → Set Ω := fun i ↦
    A_ret i ∩ {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ by
    have hD : MeasurableSet {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω} := by
      rw [show {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω} =
          ⋃ m ∈ deletedWindow n τ i, {ω | X m.1 ω = X n ω} by ext; simp]
      exact MeasurableSet.biUnion (deletedWindow n τ i).countable_toSet fun m _ ↦
        measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)
    exact (hA_ret_meas i).inter hD
  have hterm : ∀ i : Fin n,
      |∫ ω, surpriseFunctional (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, surpriseFunctional (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ| ≤
        ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    intro i
    have hL : ∫ ω, surpriseFunctional (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ =
        μ.real A_all := by
      have heq : (fun ω ↦ surpriseFunctional (X n ω)
          (empiricalCountingMeasure (trajPrefix X n ω))) = A_all.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        have hiff : (empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} = 0 ↔
            ω ∈ A_all := by
          rw [empiricalCountingMeasure_singleton_eq_zero_iff]
          simp only [trajPrefix_apply, A_all, Set.mem_ofPred_eq]
        by_cases hω : ω ∈ A_all
        · rw [surpriseFunctional_def, ite_eq_left (hiff.mpr hω), Set.indicator_of_mem hω]
        · rw [surpriseFunctional_def, ite_eq_right (mt hiff.mp hω), Set.indicator_of_notMem hω]
      rw [heq, integral_indicator hA_all_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hR : ∫ ω, surpriseFunctional (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ =
        μ.real (A_ret i) := by
      have heq : (fun ω ↦ surpriseFunctional (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω))) =
          (A_ret i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hω : ω ∈ A_ret i
        · have h0 : (empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure α) {X n ω} = 0 :=
            (empiricalCountingMeasure_singleton_eq_zero_iff _ _).mpr (Subtype.forall.mpr hω)
          rw [surpriseFunctional_def, ite_eq_left h0, Set.indicator_of_mem hω]
        · have hne : (empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure α) {X n ω} ≠ 0 := by
            rwa [ne_eq, empiricalCountingMeasure_singleton_eq_zero_iff, Subtype.forall]
          rw [surpriseFunctional_def, ite_eq_right hne, Set.indicator_of_notMem hω]
      rw [heq, integral_indicator (hA_ret_meas i), setIntegral_const, smul_eq_mul, mul_one]
    have hsub : A_all ⊆ A_ret i := fun ω hω m _ ↦ hω m
    have hdiff_sub : A_ret i \ A_all ⊆ E i := by
      rintro ω ⟨hret, hnot⟩
      refine ⟨hret, ?_⟩
      simp only [A_all, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hnot
      obtain ⟨m, hm⟩ := hnot
      refine ⟨m, ?_, hm⟩
      by_contra hnotD
      have hm_ret : m ∈ retainedSet n τ i := by
        rw [mem_retainedSet]
        rw [mem_deletedWindow] at hnotD
        omega
      exact hret m hm_ret hm
    rw [hL, hR]
    have hle_real : μ.real A_all ≤ μ.real (A_ret i) := measureReal_mono hsub
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_real),
      ← measureReal_sdiff hsub hA_all_meas (measure_ne_top μ _),
      integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_mono hdiff_sub
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        |∫ ω, surpriseFunctional (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, surpriseFunctional (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ ≤ 1 * (τ : ℝ) / n := by
        refine avg_sum_mod_classes (Nat.succ_le_iff.mp hτ1) hn _ fun u ↦ ?_
        let C := Finset.univ.filter fun j : Fin n ↦ j.1 % τ = u.1
        rw [← integral_finsetSum C fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas j)]
        calc ∫ ω, ∑ j ∈ C, (E j).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
            ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
              refine integral_mono
                (integrable_finsetSum C fun j _ ↦
                  (integrable_const (1 : ℝ)).indicator (hE_meas j))
                (integrable_const (1 : ℝ)) fun ω ↦ ?_
              by_cases hex : ∃ j₀ ∈ C, ω ∈ E j₀
              · obtain ⟨j₀, hj₀, hω₀⟩ := hex
                rw [Finset.sum_eq_single j₀]
                · exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω
                · intro j hj hne
                  have hnot : ω ∉ E j := by
                    intro hωj
                    have hD : deletedWindow n τ j ⊆ retainedSet n τ j₀ :=
                      mod_class_deletedWindow_subset_retainedSet hne
                        ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hj₀).2.symm)
                    obtain ⟨m, hmD, hmeq⟩ := hωj.2
                    exact hω₀.1 m (hD hmD) hmeq
                  simp [Set.indicator_of_notMem hnot]
                · intro habs; exact absurd hj₀ habs
              · push Not at hex
                calc ∑ j ∈ C, (E j).indicator (fun _ ↦ (1 : ℝ)) ω
                    = ∑ _j ∈ C, (0 : ℝ) :=
                      Finset.sum_congr rfl fun j hj ↦
                        Set.indicator_of_notMem (hex j hj) (fun _ ↦ 1)
                  _ = 0 := Finset.sum_const_zero
                  _ ≤ 1 := zero_le_one
          _ = 1 := by simp
    _ = (τ : ℝ) / n := by ring

/-- Lemma 1 (`lemma:bdd_lemma_surprise`): uniform `3 / n` bounded differences of the
leave-a-window-out surprise probability estimator `surpriseEstimator`. -/
lemma lemma_bdd_surprise {α : Type*} (n τ : ℕ) (x : Fin n → α) (k : Fin n) (a b : α) :
    |surpriseEstimator n τ (Function.update x k a) -
      surpriseEstimator n τ (Function.update x k b)| ≤ 3 / (n : ℝ) := by
  classical
  let xa := Function.update x k a
  let xb := Function.update x k b
  let S := Finset.univ.filter fun j : Fin n ↦
    surpriseLocalEstimator n τ j xa ≠ surpriseLocalEstimator n τ j xb
  let A := S.filter fun j : Fin n ↦ j ≠ k ∧ x j = a
  let B := S.filter fun j : Fin n ↦ j ≠ k ∧ x j = b
  have hS_sub : S ⊆ insert k (A ∪ B) := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_union]
    by_cases hjk : j = k
    · exact Or.inl hjk
    · right
      have hne_val : x j = a ∨ x j = b := by
        by_contra hnot
        push Not at hnot
        have hloc : surpriseLocalEstimator n τ j xa = surpriseLocalEstimator n τ j xb := by
          rw [surpriseLocalEstimator_def, surpriseLocalEstimator_def]
          have hiff : (∀ m ∈ retainedSet n τ j, xa m ≠ xa j) ↔
              (∀ m ∈ retainedSet n τ j, xb m ≠ xb j) := by
            have hja : xa j = x j := Function.update_of_ne hjk a x
            have hjb : xb j = x j := Function.update_of_ne hjk b x
            constructor
            · intro h m hm
              rw [hjb]
              by_cases hmk : m = k
              · subst hmk; rw [show xb m = b from Function.update_self m b x]; exact Ne.symm hnot.2
              · have hm1 := h m hm
                rw [show xa m = x m from Function.update_of_ne hmk a x, hja] at hm1
                rwa [show xb m = x m from Function.update_of_ne hmk b x]
            · intro h m hm
              rw [hja]
              by_cases hmk : m = k
              · subst hmk; rw [show xa m = a from Function.update_self m a x]; exact Ne.symm hnot.1
              · have hm1 := h m hm
                rw [show xb m = x m from Function.update_of_ne hmk b x, hjb] at hm1
                rwa [show xa m = x m from Function.update_of_ne hmk a x]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        exact (Finset.mem_filter.mp hj).2 hloc
      rcases hne_val with ha | hb
      · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hjk, ha⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hj, hjk, hb⟩)
  have hcard_one : ∀ (c : α) (T : Finset (Fin n)),
      T ⊆ S.filter (fun j : Fin n ↦ j ≠ k ∧ x j = c) → T.card ≤ 1 := by
    intro c T hT
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h12 | h21
    · have h1 := Finset.mem_filter.mp (hT hj₁)
      have h2 := Finset.mem_filter.mp (hT hj₂)
      have hmem : j₁ ∈ retainedSet n τ j₂ := sub_lt_of_lt_retained h12
      have ha0 : surpriseLocalEstimator n τ j₂ xa = 0 := by
        rw [surpriseLocalEstimator_def, ite_eq_right]
        intro h
        exact h j₁ hmem (by
          rw [show xa j₁ = x j₁ from Function.update_of_ne h1.2.1 a x,
            show xa j₂ = x j₂ from Function.update_of_ne h2.2.1 a x, h1.2.2, h2.2.2])
      have hb0 : surpriseLocalEstimator n τ j₂ xb = 0 := by
        rw [surpriseLocalEstimator_def, ite_eq_right]
        intro h
        exact h j₁ hmem (by
          rw [show xb j₁ = x j₁ from Function.update_of_ne h1.2.1 b x,
            show xb j₂ = x j₂ from Function.update_of_ne h2.2.1 b x, h1.2.2, h2.2.2])
      exact (Finset.mem_filter.mp h2.1).2 (ha0.trans hb0.symm)
    · have h1 := Finset.mem_filter.mp (hT hj₁)
      have h2 := Finset.mem_filter.mp (hT hj₂)
      have hmem : j₂ ∈ retainedSet n τ j₁ := sub_lt_of_lt_retained h21
      have ha0 : surpriseLocalEstimator n τ j₁ xa = 0 := by
        rw [surpriseLocalEstimator_def, ite_eq_right]
        intro h
        exact h j₂ hmem (by
          rw [show xa j₂ = x j₂ from Function.update_of_ne h2.2.1 a x,
            show xa j₁ = x j₁ from Function.update_of_ne h1.2.1 a x, h2.2.2, h1.2.2])
      have hb0 : surpriseLocalEstimator n τ j₁ xb = 0 := by
        rw [surpriseLocalEstimator_def, ite_eq_right]
        intro h
        exact h j₂ hmem (by
          rw [show xb j₂ = x j₂ from Function.update_of_ne h2.2.1 b x,
            show xb j₁ = x j₁ from Function.update_of_ne h1.2.1 b x, h2.2.2, h1.2.2])
      exact (Finset.mem_filter.mp h1.1).2 (ha0.trans hb0.symm)
  have hA : A.card ≤ 1 := hcard_one a A Subset.rfl
  have hB : B.card ≤ 1 := hcard_one b B Subset.rfl
  have hS_le : S.card ≤ 3 := by
    calc S.card
        ≤ (insert k (A ∪ B)).card := Finset.card_le_card hS_sub
      _ ≤ (A ∪ B).card + 1 := Finset.card_insert_le _ _
      _ ≤ A.card + B.card + 1 := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 1 + 1 + 1 := by omega
  have hloc_bd : ∀ j, |surpriseLocalEstimator n τ j xa - surpriseLocalEstimator n τ j xb| ≤ 1 :=
    fun j ↦ by
      rw [surpriseLocalEstimator_def, surpriseLocalEstimator_def]
      split_ifs <;> norm_num
  simpa only [surpriseEstimator_def] using
    boundedDiff_update_sum_le (surpriseLocalEstimator n τ) x k a b
      (by exact_mod_cast hS_le) hloc_bd

/-- Corollary 1 (`corollary:surprise_probability`): MSE upper bound for the leave-a-window-out
surprise probability estimator `surpriseEstimator`. -/
theorem corollary_surprise_probability
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s) :
    estimatorMSE μ (fun ω ↦ surpriseEstimator n τ (trajPrefix X n ω)) (surpriseProb μ X n) ≤
      64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 +
        4 * ((τ : ℝ) / n) ^ 2 + 18 * γ ^ 2 * (s : ℝ) / n := by
  have hn0 : 0 < n := by omega
  have hbd : HasBoundedDifferences (lwoEstimator n τ (surpriseFunctional (α := α)))
      (fun _ ↦ (3 : ℝ) / n) := by
    rw [hasBoundedDifferences_iff]
    intro k x x' hxx'
    have hx1 : x = Function.update x k (x k) := (Function.update_eq_self k x).symm
    have hx2 : x' = Function.update x k (x' k) := funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, hxx' j hj]
    rw [hx1, hx2, lwoEstimator_surpriseFunctional_eq, lwoEstimator_surpriseFunctional_eq]
    exact lemma_bdd_surprise n τ x k (x k) (x' k)
  have hmain := theorem_mse_bound_of_bound_at hstat hX hτ1 hτn
    measurable_surpriseFunctional_empirical zero_le_one abs_surpriseFunctional_le_one
    hmart (hasDeletionStabilityAt_surprise hX hτ1 hn0) hbd
  rw [nextTokenEstimand_surpriseFunctional_eq hX] at hmain
  have hest : (fun ω ↦ lwoEstimator n τ surpriseFunctional (trajPrefix X n ω)) =
      fun ω ↦ surpriseEstimator n τ (trajPrefix X n ω) := by
    ext ω; exact lwoEstimator_surpriseFunctional_eq n τ (trajPrefix X n ω)
  rw [hest] at hmain
  have hsplit :
      2 * (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + (τ : ℝ) / n) ^ 2 ≤
        64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 + 4 * ((τ : ℝ) / n) ^ 2 := by
    nlinarith [sq_nonneg (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) - (τ : ℝ) / n)]
  linarith [show 2 * γ ^ 2 * (3 : ℝ) ^ 2 * (s : ℝ) / n = 18 * γ ^ 2 * (s : ℝ) / n by ring]

end SurpriseCorollary

end Papers.arxiv_2609_19529
