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

public import Papers.arxiv_2609_19529.SurpriseCorollary

/-!
# Nearest-Neighbor Tail Probability Corollary (Section 4.3, Appendix A.4)

This module establishes the bounded-differences estimate (`lemma_bdd_ns`, `lemma:bdd_lemma_ns`)
and the mean-squared error upper bound (`corollary_nearest_surprise`,
`corollary:nearest_surprise`) for the leave-a-window-out nearest-neighbor tail probability
estimator `nearestSurpriseEstimator`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

section NearestSurpriseCorollary

private lemma measurable_nearestSurpriseFunctional_empirical (δ : ℝ) (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦
      nearestSurpriseFunctional δ p.1 (empiricalCountingMeasure p.2)) := by
  let S : Set (ℝ × (Fin m → ℝ)) := {p | ∀ i : Fin m, δ < |p.1 - p.2 i|}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin m, {p : ℝ × (Fin m → ℝ) | δ < |p.1 - p.2 i|} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        (measurable_fst.sub
          ((measurable_pi_apply i).comp (measurable_snd (α := ℝ) (β := Fin m → ℝ)))))
  have hfn : (fun p : ℝ × (Fin m → ℝ) ↦
      nearestSurpriseFunctional δ p.1 (empiricalCountingMeasure p.2)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p ∈ S
    · have h0 : (empiricalCountingMeasure p.2 : Measure ℝ) (Metric.closedBall p.1 δ) = 0 := by
        rw [empiricalCountingMeasure_apply p.2 measurableSet_closedBall, Finset.sum_eq_zero_iff]
        intro i _
        have hnot : p.2 i ∉ Metric.closedBall p.1 δ := by
          simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using hp i
        simp [Set.indicator_of_notMem hnot]
      rw [nearestSurpriseFunctional_def, ite_eq_left h0, Set.indicator_of_mem hp]
    · have hne : (empiricalCountingMeasure p.2 : Measure ℝ) (Metric.closedBall p.1 δ) ≠ 0 := by
        intro h0
        apply hp
        rw [empiricalCountingMeasure_apply p.2 measurableSet_closedBall,
          Finset.sum_eq_zero_iff] at h0
        intro i
        by_contra hle
        have hmem : p.2 i ∈ Metric.closedBall p.1 δ := by
          simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using not_lt.mp hle
        simpa [Set.indicator_of_mem hmem] using h0 i (Finset.mem_univ i)
      rw [nearestSurpriseFunctional_def, ite_eq_right hne, Set.indicator_of_notMem hp]
  rw [hfn]
  exact measurable_const.indicator hS

private lemma hasDeletionStabilityAt_nearestSurprise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k)) (hτ1 : 1 ≤ τ) (hn : 0 < n)
    (δ : ℝ) :
    HasDeletionStabilityAt μ X (nearestSurpriseFunctional δ) n τ ((τ : ℝ) / n) := by
  let A_all : Set Ω := {ω | ∀ m : Fin n, δ < |X n ω - X m.1 ω|}
  have hA_all_meas : MeasurableSet A_all := by
    rw [show A_all = ⋂ m : Fin n, {ω | δ < |X n ω - X m.1 ω|} by ext; simp [A_all]]
    exact MeasurableSet.iInter fun m ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hX n le_rfl).sub (hX m.1 m.isLt.le)))
  let A_ret : Fin n → Set Ω := fun i ↦ {ω | ∀ m ∈ retainedSet n τ i, δ < |X n ω - X m.1 ω|}
  have hA_ret_meas : ∀ i, MeasurableSet (A_ret i) := fun i ↦ by
    rw [show A_ret i = ⋂ m ∈ retainedSet n τ i, {ω | δ < |X n ω - X m.1 ω|} by ext; simp [A_ret]]
    exact MeasurableSet.biInter (retainedSet n τ i).countable_toSet fun m _ ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hX n le_rfl).sub (hX m.1 m.isLt.le)))
  let E : Fin n → Set Ω := fun i ↦
    A_ret i ∩ {ω | ∃ m ∈ deletedWindow n τ i, |X n ω - X m.1 ω| ≤ δ}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ by
    have hD : MeasurableSet {ω | ∃ m ∈ deletedWindow n τ i, |X n ω - X m.1 ω| ≤ δ} := by
      rw [show {ω | ∃ m ∈ deletedWindow n τ i, |X n ω - X m.1 ω| ≤ δ} =
          ⋃ m ∈ deletedWindow n τ i, {ω | |X n ω - X m.1 ω| ≤ δ} by ext; simp]
      exact MeasurableSet.biUnion (deletedWindow n τ i).countable_toSet fun m _ ↦
        measurableSet_le (continuous_abs.measurable.comp ((hX n le_rfl).sub (hX m.1 m.isLt.le)))
          measurable_const
    exact (hA_ret_meas i).inter hD
  have hterm : ∀ i : Fin n,
      |∫ ω, nearestSurpriseFunctional δ (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, nearestSurpriseFunctional δ (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ| ≤
        ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    intro i
    have hL : ∫ ω, nearestSurpriseFunctional δ (X n ω)
          (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ = μ.real A_all := by
      have heq : (fun ω ↦ nearestSurpriseFunctional δ (X n ω)
          (empiricalCountingMeasure (trajPrefix X n ω))) = A_all.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hω : ω ∈ A_all
        · have h0 : (empiricalCountingMeasure (trajPrefix X n ω) : Measure ℝ)
              (Metric.closedBall (X n ω) δ) = 0 := by
            rw [empiricalCountingMeasure_apply _ measurableSet_closedBall, Finset.sum_eq_zero_iff]
            intro m _
            have hnot : X m.1 ω ∉ Metric.closedBall (X n ω) δ := by
              simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using hω m
            simp [Set.indicator_of_notMem hnot]
          rw [nearestSurpriseFunctional_def, ite_eq_left h0, Set.indicator_of_mem hω]
        · have hne : (empiricalCountingMeasure (trajPrefix X n ω) : Measure ℝ)
              (Metric.closedBall (X n ω) δ) ≠ 0 := by
            intro h0
            apply hω
            rw [empiricalCountingMeasure_apply _ measurableSet_closedBall,
              Finset.sum_eq_zero_iff] at h0
            intro m
            by_contra hle
            have hmem : X m.1 ω ∈ Metric.closedBall (X n ω) δ := by
              simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using not_lt.mp hle
            simpa [Set.indicator_of_mem hmem] using h0 m (Finset.mem_univ m)
          rw [nearestSurpriseFunctional_def, ite_eq_right hne, Set.indicator_of_notMem hω]
      rw [heq, integral_indicator hA_all_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hR : ∫ ω, nearestSurpriseFunctional δ (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ =
        μ.real (A_ret i) := by
      have heq : (fun ω ↦ nearestSurpriseFunctional δ (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω))) =
          (A_ret i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hω : ω ∈ A_ret i
        · have h0 : (empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure ℝ)
              (Metric.closedBall (X n ω) δ) = 0 := by
            rw [empiricalCountingMeasure_apply _ measurableSet_closedBall, Finset.sum_eq_zero_iff]
            intro m _
            have hnot : X m.1.1 ω ∉ Metric.closedBall (X n ω) δ := by
              simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using hω m.1 m.2
            simp [Set.indicator_of_notMem hnot]
          rw [nearestSurpriseFunctional_def, ite_eq_left h0, Set.indicator_of_mem hω]
        · have hne : (empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure ℝ)
              (Metric.closedBall (X n ω) δ) ≠ 0 := by
            intro h0
            apply hω
            rw [empiricalCountingMeasure_apply _ measurableSet_closedBall,
              Finset.sum_eq_zero_iff] at h0
            intro m hm
            by_contra hle
            have hmem : X m.1 ω ∈ Metric.closedBall (X n ω) δ := by
              simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using not_lt.mp hle
            simpa [Set.indicator_of_mem hmem] using h0 ⟨m, hm⟩ (Finset.mem_univ _)
          rw [nearestSurpriseFunctional_def, ite_eq_right hne, Set.indicator_of_notMem hω]
      rw [heq, integral_indicator (hA_ret_meas i), setIntegral_const, smul_eq_mul, mul_one]
    have hsub : A_all ⊆ A_ret i := fun ω hω m _ ↦ hω m
    have hdiff_sub : A_ret i \ A_all ⊆ E i := by
      rintro ω ⟨hret, hnot⟩
      refine ⟨hret, ?_⟩
      simp only [A_all, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨m, hm⟩ := hnot
      refine ⟨m, ?_, hm⟩
      by_contra hnotD
      have hm_ret : m ∈ retainedSet n τ i := by
        rw [mem_retainedSet]; rw [mem_deletedWindow] at hnotD; omega
      linarith [hret m hm_ret]
    rw [hL, hR]
    have hle_real : μ.real A_all ≤ μ.real (A_ret i) := measureReal_mono hsub
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_real),
      ← measureReal_sdiff hsub hA_all_meas (measure_ne_top μ _),
      integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_mono hdiff_sub
  rw [hasDeletionStabilityAt_iff]
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        |∫ ω, nearestSurpriseFunctional δ (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, nearestSurpriseFunctional δ (X n ω)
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
                    obtain ⟨m, hmD, hle⟩ := hωj.2
                    linarith [hω₀.1 m (hD hmD)]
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

/-- Lemma 3 (`lemma:bdd_lemma_ns`): uniform `5 / n` bounded differences of the leave-a-window-out
nearest-neighbor tail probability estimator `nearestSurpriseEstimator`. -/
lemma lemma_bdd_ns (n τ : ℕ) (δ : ℝ) (x : Fin n → ℝ) (k : Fin n) (a b : ℝ) :
    |nearestSurpriseEstimator n τ δ (Function.update x k a) -
      nearestSurpriseEstimator n τ δ (Function.update x k b)| ≤ 5 / (n : ℝ) := by
  classical
  let xa := Function.update x k a
  let xb := Function.update x k b
  let S := Finset.univ.filter fun j : Fin n ↦
    nearestSurpriseLocalEstimator n τ δ j xa ≠ nearestSurpriseLocalEstimator n τ δ j xb
  let Ta := S.filter fun j : Fin n ↦
    j ≠ k ∧ (∀ m ∈ (retainedSet n τ j).erase k, δ < |x j - x m|) ∧ |x j - a| ≤ δ
  let Tb := S.filter fun j : Fin n ↦
    j ≠ k ∧ (∀ m ∈ (retainedSet n τ j).erase k, δ < |x j - x m|) ∧ |x j - b| ≤ δ
  have hS_sub : S ⊆ insert k (Ta ∪ Tb) := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_union]
    by_cases hjk : j = k
    · exact Or.inl hjk
    · right
      have hmin : ∀ m ∈ (retainedSet n τ j).erase k, δ < |x j - x m| := by
        by_contra hnot
        push Not at hnot
        obtain ⟨m, hm, hle⟩ := hnot
        have hm_ne : m ≠ k := (Finset.mem_erase.mp hm).1
        have hm_ret : m ∈ retainedSet n τ j := (Finset.mem_erase.mp hm).2
        have ha0 : nearestSurpriseLocalEstimator n τ δ j xa = 0 := by
          rw [nearestSurpriseLocalEstimator_def, ite_eq_right]
          intro h
          have hm1 := h m hm_ret
          rw [show xa j = x j from Function.update_of_ne hjk a x,
            show xa m = x m from Function.update_of_ne hm_ne a x] at hm1
          linarith
        have hb0 : nearestSurpriseLocalEstimator n τ δ j xb = 0 := by
          rw [nearestSurpriseLocalEstimator_def, ite_eq_right]
          intro h
          have hm1 := h m hm_ret
          rw [show xb j = x j from Function.update_of_ne hjk b x,
            show xb m = x m from Function.update_of_ne hm_ne b x] at hm1
          linarith
        exact (Finset.mem_filter.mp hj).2 (ha0.trans hb0.symm)
      by_cases hkr : k ∈ retainedSet n τ j
      · have hne : |x j - a| ≤ δ ∨ |x j - b| ≤ δ := by
          by_contra hgt
          push Not at hgt
          have hloc : nearestSurpriseLocalEstimator n τ δ j xa =
              nearestSurpriseLocalEstimator n τ δ j xb := by
            have ha1 : nearestSurpriseLocalEstimator n τ δ j xa = 1 := by
              rw [nearestSurpriseLocalEstimator_def, ite_eq_left]
              intro m hm
              rw [show xa j = x j from Function.update_of_ne hjk a x]
              by_cases hmk : m = k
              · subst hmk; rw [show xa m = a from Function.update_self m a x]; exact hgt.1
              · rw [show xa m = x m from Function.update_of_ne hmk a x]
                exact hmin m (Finset.mem_erase.mpr ⟨hmk, hm⟩)
            have hb1 : nearestSurpriseLocalEstimator n τ δ j xb = 1 := by
              rw [nearestSurpriseLocalEstimator_def, ite_eq_left]
              intro m hm
              rw [show xb j = x j from Function.update_of_ne hjk b x]
              by_cases hmk : m = k
              · subst hmk; rw [show xb m = b from Function.update_self m b x]; exact hgt.2
              · rw [show xb m = x m from Function.update_of_ne hmk b x]
                exact hmin m (Finset.mem_erase.mpr ⟨hmk, hm⟩)
            exact ha1.trans hb1.symm
          exact (Finset.mem_filter.mp hj).2 hloc
        rcases hne with ha | hb
        · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hjk, hmin, ha⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hj, hjk, hmin, hb⟩)
      · exfalso
        have hloc : nearestSurpriseLocalEstimator n τ δ j xa =
            nearestSurpriseLocalEstimator n τ δ j xb := by
          rw [nearestSurpriseLocalEstimator_def, nearestSurpriseLocalEstimator_def]
          have hiff : (∀ m ∈ retainedSet n τ j, δ < |xa j - xa m|) ↔
              (∀ m ∈ retainedSet n τ j, δ < |xb j - xb m|) := by
            constructor
            · intro h m hm
              have hmk : m ≠ k := fun hmeq ↦ hkr (hmeq ▸ hm)
              have hm1 := h m hm
              rwa [show xa j = x j from Function.update_of_ne hjk a x,
                show xa m = x m from Function.update_of_ne hmk a x,
                ← show xb j = x j from Function.update_of_ne hjk b x,
                ← show xb m = x m from Function.update_of_ne hmk b x] at hm1
            · intro h m hm
              have hmk : m ≠ k := fun hmeq ↦ hkr (hmeq ▸ hm)
              have hm1 := h m hm
              rwa [show xb j = x j from Function.update_of_ne hjk b x,
                show xb m = x m from Function.update_of_ne hmk b x,
                ← show xa j = x j from Function.update_of_ne hjk a x,
                ← show xa m = x m from Function.update_of_ne hmk a x] at hm1
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        exact (Finset.mem_filter.mp hj).2 hloc
  have hcard_two : ∀ (c : ℝ) (T : Finset (Fin n)),
      (∀ j ∈ T, j ≠ k ∧ (∀ m ∈ (retainedSet n τ j).erase k, δ < |x j - x m|) ∧
        |x j - c| ≤ δ) → T.card ≤ 2 := by
    intro c T hT
    have hsep : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ → δ < |x j₁ - x j₂| := by
      intro j₁ hj₁ j₂ hj₂ hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h12 | h21
      · rw [abs_sub_comm]
        exact (hT j₂ hj₂).2.1 j₁
          (Finset.mem_erase.mpr ⟨(hT j₁ hj₁).1, sub_lt_of_lt_retained h12⟩)
      · exact (hT j₁ hj₁).2.1 j₂
          (Finset.mem_erase.mpr ⟨(hT j₂ hj₂).1, sub_lt_of_lt_retained h21⟩)
    let Tleft := T.filter fun j : Fin n ↦ x j ≤ c
    let Tright := T.filter fun j : Fin n ↦ c < x j
    have hTleft : Tleft.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      by_contra hne
      have h1 := Finset.mem_filter.mp hj₁
      have h2 := Finset.mem_filter.mp hj₂
      have hbd1 := (hT j₁ h1.1).2.2
      have hbd2 := (hT j₂ h2.1).2.2
      have hdist := hsep j₁ h1.1 j₂ h2.1 hne
      have : |x j₁ - x j₂| ≤ δ := by
        rw [abs_le]
        exact ⟨by linarith [abs_le.mp hbd1, abs_le.mp hbd2],
          by linarith [abs_le.mp hbd1, abs_le.mp hbd2]⟩
      linarith
    have hTright : Tright.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      by_contra hne
      have h1 := Finset.mem_filter.mp hj₁
      have h2 := Finset.mem_filter.mp hj₂
      have hbd1 := (hT j₁ h1.1).2.2
      have hbd2 := (hT j₂ h2.1).2.2
      have hdist := hsep j₁ h1.1 j₂ h2.1 hne
      have : |x j₁ - x j₂| ≤ δ := by
        rw [abs_le]
        exact ⟨by linarith [abs_le.mp hbd1, abs_le.mp hbd2],
          by linarith [abs_le.mp hbd1, abs_le.mp hbd2]⟩
      linarith
    have hunion : T = Tleft ∪ Tright := by
      ext j
      simp only [Tleft, Tright, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ (le_or_gt (x j) c).elim (fun hle ↦ Or.inl ⟨h, hle⟩)
        (fun hgt ↦ Or.inr ⟨h, hgt⟩), fun h ↦ h.elim And.left And.left⟩
    calc T.card
        = (Tleft ∪ Tright).card := congrArg Finset.card hunion
      _ ≤ Tleft.card + Tright.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hTleft hTright
      _ = 2 := by norm_num
  have hTa : Ta.card ≤ 2 := hcard_two a Ta fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hTb : Tb.card ≤ 2 := hcard_two b Tb fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hS_le : S.card ≤ 5 := by
    calc S.card
        ≤ (insert k (Ta ∪ Tb)).card := Finset.card_le_card hS_sub
      _ ≤ (Ta ∪ Tb).card + 1 := Finset.card_insert_le _ _
      _ ≤ Ta.card + Tb.card + 1 := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 2 + 2 + 1 := by omega
  have hloc_bd : ∀ j,
      |nearestSurpriseLocalEstimator n τ δ j xa - nearestSurpriseLocalEstimator n τ δ j xb| ≤ 1 :=
    fun j ↦ by
      rw [nearestSurpriseLocalEstimator_def, nearestSurpriseLocalEstimator_def]
      split_ifs <;> norm_num
  simpa only [nearestSurpriseEstimator_def] using
    boundedDiff_update_sum_le (fun j y ↦ nearestSurpriseLocalEstimator n τ δ j y) x k a b
      (by exact_mod_cast hS_le) hloc_bd

/-- Corollary 3 (`corollary:nearest_surprise`): MSE upper bound for the leave-a-window-out
nearest-neighbor tail probability estimator `nearestSurpriseEstimator`. -/
theorem corollary_nearest_surprise
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s)
    (δ : ℝ) :
    estimatorMSE μ (fun ω ↦ nearestSurpriseEstimator n τ δ (trajPrefix X n ω))
        (nearestSurpriseProb μ X n δ) ≤
      64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 +
        4 * ((τ : ℝ) / n) ^ 2 + 50 * γ ^ 2 * (s : ℝ) / n := by
  have hn0 : 0 < n := by omega
  have hbd : HasBoundedDifferences (lwoEstimator n τ (nearestSurpriseFunctional δ))
      (fun _ ↦ (5 : ℝ) / n) := by
    rw [hasBoundedDifferences_iff]
    intro k x x' hxx'
    have hx1 : x = Function.update x k (x k) := (Function.update_eq_self k x).symm
    have hx2 : x' = Function.update x k (x' k) := funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, hxx' j hj]
    rw [hx1, hx2, lwoEstimator_nearestSurpriseFunctional_eq,
      lwoEstimator_nearestSurpriseFunctional_eq]
    exact lemma_bdd_ns n τ δ x k (x k) (x' k)
  have hmain := theorem_mse_bound_of_bound_at hstat hX hτ1 hτn
    (measurable_nearestSurpriseFunctional_empirical δ) zero_le_one
    (abs_nearestSurpriseFunctional_le_one δ) hmart
    (hasDeletionStabilityAt_nearestSurprise hX hτ1 hn0 δ) hbd
  rw [nextTokenEstimand_nearestSurpriseFunctional_eq hX δ] at hmain
  have hest : (fun ω ↦ lwoEstimator n τ (nearestSurpriseFunctional δ) (trajPrefix X n ω)) =
      fun ω ↦ nearestSurpriseEstimator n τ δ (trajPrefix X n ω) := by
    ext ω; exact lwoEstimator_nearestSurpriseFunctional_eq n τ δ (trajPrefix X n ω)
  rw [hest] at hmain
  have hsplit :
      2 * (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + (τ : ℝ) / n) ^ 2 ≤
        64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 + 4 * ((τ : ℝ) / n) ^ 2 := by
    nlinarith [sq_nonneg (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) - (τ : ℝ) / n)]
  linarith [show 2 * γ ^ 2 * (5 : ℝ) ^ 2 * (s : ℝ) / n = 50 * γ ^ 2 * (s : ℝ) / n by ring]

end NearestSurpriseCorollary

end Papers.arxiv_2609_19529
