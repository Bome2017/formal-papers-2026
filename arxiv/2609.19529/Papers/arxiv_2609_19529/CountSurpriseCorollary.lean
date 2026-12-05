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
# Count Surprise Probability Corollary (Section 4.2, Appendix A.3)

This module establishes the bounded-differences estimate (`lemma_bdd_count_surprise`,
`lemma:bdd_lemma_surprise_n`) and the mean-squared error upper bound
(`corollary_count_surprise_probability`, `corollary:count_surprise_probability`) for the
leave-a-window-out count-surprise probability estimator `countSurpriseEstimator`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

section CountSurpriseCorollary

private lemma measurable_countSurpriseFunctional_empirical {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ζ m : ℕ) :
    Measurable (fun p : α × (Fin m → α) ↦
      countSurpriseFunctional ζ p.1 (empiricalCountingMeasure p.2)) := by
  classical
  let N (p : α × (Fin m → α)) : ℕ := Set.ncard {i : Fin m | p.2 i = p.1}
  let S : Set (α × (Fin m → α)) := {p | N p ≤ ζ}
  have hmN (r : ℕ) : MeasurableSet {p : α × (Fin m → α) | N p = r} := by
    have heq : {p : α × (Fin m → α) | N p = r} =
        ⋃ (A : Finset (Fin m)) (_ : A.card = r),
          (⋂ i ∈ A, {p : α × (Fin m → α) | p.2 i = p.1}) ∩
          (⋂ i ∈ Aᶜ, {p : α × (Fin m → α) | p.2 i ≠ p.1}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_compl, exists_prop]
      constructor
      · intro hr
        let T := Finset.univ.filter fun i : Fin m ↦ p.2 i = p.1
        have hcard : T.card = r := by
          rw [← hr]; dsimp only [N]
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext i; simp [T]
        refine ⟨T, hcard, ?_, ?_⟩
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i hi; simpa [T, Finset.mem_filter] using hi
      · rintro ⟨A, rfl, hmem, hnmem⟩
        dsimp only [N]; rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by by_contra hi; exact hnmem i hi h, fun h ↦ hmem i h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
      (MeasurableSet.biInter A.countable_toSet fun i _ ↦
        measurableSet_eq_fun
          ((measurable_pi_apply i).comp (measurable_snd (α := α) (β := Fin m → α)))
          measurable_fst).inter
      (MeasurableSet.biInter Aᶜ.countable_toSet fun i _ ↦
        (measurableSet_eq_fun
          ((measurable_pi_apply i).comp (measurable_snd (α := α) (β := Fin m → α)))
          measurable_fst).compl)
  have hS : MeasurableSet S := by
    rw [show S = ⋃ r ∈ Finset.range (ζ + 1), {p : α × (Fin m → α) | N p = r} by
      ext p; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        exists_eq_right']; exact Nat.lt_succ_iff.symm]
    exact MeasurableSet.biUnion (Finset.range (ζ + 1)).countable_toSet fun r _ ↦ hmN r
  have hfn : (fun p : α × (Fin m → α) ↦
      countSurpriseFunctional ζ p.1 (empiricalCountingMeasure p.2)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p ∈ S
    · have hle : (empiricalCountingMeasure p.2 : Measure α) {p.1} ≤ (ζ : ℝ≥0∞) :=
        (empiricalCountingMeasure_singleton_le_iff p.2 p.1 ζ).mpr hp
      rw [countSurpriseFunctional_def, ite_eq_left hle, Set.indicator_of_mem hp]
    · have hgt : ¬ ((empiricalCountingMeasure p.2 : Measure α) {p.1} ≤ (ζ : ℝ≥0∞)) := by
        rwa [empiricalCountingMeasure_singleton_le_iff]
      rw [countSurpriseFunctional_def, ite_eq_right hgt, Set.indicator_of_notMem hp]
  rw [hfn]
  exact measurable_const.indicator hS

private lemma hasDeletionStabilityAt_countSurprise {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableEq α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} {n τ ζ : ℕ} (hX : ∀ k ≤ n, Measurable (X k)) (hτ1 : 1 ≤ τ) (hn : 0 < n) :
    HasDeletionStabilityAt μ X (countSurpriseFunctional ζ) n τ
      (((ζ + 1 : ℕ) : ℝ) * τ / n) := by
  classical
  rw [hasDeletionStabilityAt_iff]
  refine ⟨by positivity, ?_⟩
  let N_all (ω : Ω) : ℕ := Set.ncard {m : Fin n | X m.1 ω = X n ω}
  let N_ret (i : Fin n) (ω : Ω) : ℕ :=
    Set.ncard {m : retainedSet n τ i | X m.1 ω = X n ω}
  let A_all : Set Ω := {ω | N_all ω ≤ ζ}
  have hA_all_meas : MeasurableSet A_all := by
    have hm (r : ℕ) : MeasurableSet {ω | N_all ω = r} := by
      have heq : {ω | N_all ω = r} =
          ⋃ (A : Finset (Fin n)) (_ : A.card = r),
            (⋂ m ∈ A, {ω | X m.1 ω = X n ω}) ∩ (⋂ m ∈ Aᶜ, {ω | X m.1 ω ≠ X n ω}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_compl, exists_prop]
        constructor
        · intro hr
          let T := Finset.univ.filter fun m : Fin n ↦ X m.1 ω = X n ω
          have hcard : T.card = r := by
            rw [← hr]; dsimp only [N_all]
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            congr 1; ext m; simp [T]
          refine ⟨T, hcard, ?_, ?_⟩
          · intro m hm; exact (Finset.mem_filter.mp hm).2
          · intro m hm; simpa [T, Finset.mem_filter] using hm
        · rintro ⟨A, rfl, hmem, hnmem⟩
          dsimp only [N_all]; rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ by by_contra hm; exact hnmem m hm h, fun h ↦ hmem m h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
        (MeasurableSet.biInter A.countable_toSet fun m _ ↦
          measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)).inter
        (MeasurableSet.biInter Aᶜ.countable_toSet fun m _ ↦
          (measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)).compl)
    rw [show A_all = ⋃ r ∈ Finset.range (ζ + 1), {ω | N_all ω = r} by
      ext ω; simp only [A_all, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        exists_eq_right']; exact Nat.lt_succ_iff.symm]
    exact MeasurableSet.biUnion (Finset.range (ζ + 1)).countable_toSet fun r _ ↦ hm r
  let A_ret : Fin n → Set Ω := fun i ↦ {ω | N_ret i ω ≤ ζ}
  have hA_ret_meas : ∀ i, MeasurableSet (A_ret i) := fun i ↦ by
    have hm (r : ℕ) : MeasurableSet {ω | N_ret i ω = r} := by
      have heq : {ω | N_ret i ω = r} =
          ⋃ (A : Finset (retainedSet n τ i)) (_ : A.card = r),
            (⋂ m ∈ A, {ω | X m.1.1 ω = X n ω}) ∩ (⋂ m ∈ Aᶜ, {ω | X m.1.1 ω ≠ X n ω}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_compl, exists_prop]
        constructor
        · intro hr
          let T := Finset.univ.filter fun m : retainedSet n τ i ↦ X m.1.1 ω = X n ω
          have hcard : T.card = r := by
            rw [← hr]; dsimp only [N_ret]
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            congr 1; ext m; simp [T]
          refine ⟨T, hcard, ?_, ?_⟩
          · intro m hm; exact (Finset.mem_filter.mp hm).2
          · intro m hm; simpa [T, Finset.mem_filter] using hm
        · rintro ⟨A, rfl, hmem, hnmem⟩
          dsimp only [N_ret]; rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ by by_contra hm; exact hnmem m hm h, fun h ↦ hmem m h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
        (MeasurableSet.biInter A.countable_toSet fun m _ ↦
          measurableSet_eq_fun (hX m.1.1 m.1.isLt.le) (hX n le_rfl)).inter
        (MeasurableSet.biInter Aᶜ.countable_toSet fun m _ ↦
          (measurableSet_eq_fun (hX m.1.1 m.1.isLt.le) (hX n le_rfl)).compl)
    rw [show A_ret i = ⋃ r ∈ Finset.range (ζ + 1), {ω | N_ret i ω = r} by
      ext ω; simp only [A_ret, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        exists_eq_right']; exact Nat.lt_succ_iff.symm]
    exact MeasurableSet.biUnion (Finset.range (ζ + 1)).countable_toSet fun r _ ↦ hm r
  let E : Fin n → Set Ω := fun i ↦
    A_ret i ∩ {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ by
    have hD : MeasurableSet {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω} := by
      rw [show {ω | ∃ m ∈ deletedWindow n τ i, X m.1 ω = X n ω} =
          ⋃ m ∈ deletedWindow n τ i, {ω | X m.1 ω = X n ω} by ext; simp]
      exact MeasurableSet.biUnion (deletedWindow n τ i).countable_toSet fun m _ ↦
        measurableSet_eq_fun (hX m.1 m.isLt.le) (hX n le_rfl)
    exact (hA_ret_meas i).inter hD
  have hN_le : ∀ i ω, N_ret i ω ≤ N_all ω := fun i ω ↦ by
    dsimp only [N_ret, N_all]
    exact Set.ncard_le_ncard_of_injOn (fun m ↦ m.1) (fun _ h ↦ h) (fun _ _ _ _ h ↦ Subtype.ext h)
      (Set.toFinite _)
  have hterm : ∀ i : Fin n,
      |∫ ω, countSurpriseFunctional ζ (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, countSurpriseFunctional ζ (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ| ≤
        ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    intro i
    have hL : ∫ ω, countSurpriseFunctional ζ (X n ω)
          (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ = μ.real A_all := by
      have heq : (fun ω ↦ countSurpriseFunctional ζ (X n ω)
          (empiricalCountingMeasure (trajPrefix X n ω))) = A_all.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        have hiff : (empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} ≤
            (ζ : ℝ≥0∞) ↔ ω ∈ A_all := by
          rw [empiricalCountingMeasure_singleton_le_iff]
          simp only [trajPrefix_apply, A_all, Set.mem_ofPred_eq, N_all]
        by_cases hω : ω ∈ A_all
        · rw [countSurpriseFunctional_def, ite_eq_left (hiff.mpr hω), Set.indicator_of_mem hω]
        · rw [countSurpriseFunctional_def, ite_eq_right (mt hiff.mp hω),
            Set.indicator_of_notMem hω]
      rw [heq, integral_indicator hA_all_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hR : ∫ ω, countSurpriseFunctional ζ (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ =
        μ.real (A_ret i) := by
      have heq : (fun ω ↦ countSurpriseFunctional ζ (X n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω))) =
          (A_ret i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hω : ω ∈ A_ret i
        · have hle : (empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure α) {X n ω} ≤ (ζ : ℝ≥0∞) :=
            (empiricalCountingMeasure_singleton_le_iff _ _ _).mpr hω
          rw [countSurpriseFunctional_def, ite_eq_left hle, Set.indicator_of_mem hω]
        · have hgt : ¬ ((empiricalCountingMeasure
              (fun k : retainedSet n τ i ↦ X k.1 ω) : Measure α) {X n ω} ≤ (ζ : ℝ≥0∞)) := by
            rwa [empiricalCountingMeasure_singleton_le_iff]
          rw [countSurpriseFunctional_def, ite_eq_right hgt, Set.indicator_of_notMem hω]
      rw [heq, integral_indicator (hA_ret_meas i), setIntegral_const, smul_eq_mul, mul_one]
    have hsub : A_all ⊆ A_ret i := fun ω hω ↦ (hN_le i ω).trans hω
    have hdiff_sub : A_ret i \ A_all ⊆ E i := by
      rintro ω ⟨hret, hnot⟩
      refine ⟨hret, ?_⟩
      have hlt : N_ret i ω < N_all ω := by
        have h1 : ζ < N_all ω := Nat.lt_of_not_le hnot
        have h2 : N_ret i ω ≤ ζ := hret
        omega
      by_contra hnone
      have hge : N_all ω ≤ N_ret i ω := by
        have hsub_all : {m : Fin n | X m.1 ω = X n ω} ⊆
            {m : Fin n | m ∈ retainedSet n τ i ∧ X m.1 ω = X n ω} := by
          intro m hm
          refine ⟨?_, hm⟩
          by_contra hnotR
          have hmW : m ∈ deletedWindow n τ i := by
            rw [mem_deletedWindow]; rw [mem_retainedSet] at hnotR; omega
          exact hnone ⟨m, hmW, hm⟩
        have hnc : Set.ncard {m : Fin n | m ∈ retainedSet n τ i ∧ X m.1 ω = X n ω} = N_ret i ω :=
          Set.ncard_congr (fun m hm ↦ ⟨m, hm.1⟩) (fun _ hm ↦ hm.2)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun m hm ↦ ⟨m.1, ⟨m.2, hm⟩, rfl⟩)
        rw [← hnc]
        exact Set.ncard_le_ncard hsub_all (Set.toFinite _)
      omega
    rw [hL, hR]
    have hle_real : μ.real A_all ≤ μ.real (A_ret i) := measureReal_mono hsub
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_real),
      ← measureReal_sdiff hsub hA_all_meas (measure_ne_top μ _),
      integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_mono hdiff_sub
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        |∫ ω, countSurpriseFunctional ζ (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, countSurpriseFunctional ζ (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ ≤ ((ζ + 1 : ℕ) : ℝ) * (τ : ℝ) / n := by
        refine avg_sum_mod_classes (Nat.succ_le_iff.mp hτ1) hn _ fun u ↦ ?_
        let C := Finset.univ.filter fun j : Fin n ↦ j.1 % τ = u.1
        rw [← integral_finsetSum C fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas j)]
        calc ∫ ω, ∑ j ∈ C, (E j).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
            ≤ ∫ _ : Ω, ((ζ + 1 : ℕ) : ℝ) ∂μ := by
              refine integral_mono
                (integrable_finsetSum C fun j _ ↦
                  (integrable_const (1 : ℝ)).indicator (hE_meas j))
                (integrable_const _) fun ω ↦ ?_
              let S := C.filter fun j : Fin n ↦ ω ∈ E j
              have hsum_eq : ∑ j ∈ C, (E j).indicator (fun _ ↦ (1 : ℝ)) ω = (S.card : ℝ) := by
                rw [← Finset.sum_filter_add_sum_filter_not C (fun j : Fin n ↦ ω ∈ E j)]
                have h1 : ∑ j ∈ C.filter (fun j : Fin n ↦ ω ∈ E j),
                    (E j).indicator (fun _ ↦ (1 : ℝ)) ω = (S.card : ℝ) := by
                  calc ∑ j ∈ S, (E j).indicator (fun _ ↦ (1 : ℝ)) ω
                      = ∑ _j ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦
                          Set.indicator_of_mem (Finset.mem_filter.mp hj).2 _
                    _ = (S.card : ℝ) := by simp
                have h2 : ∑ j ∈ C.filter (fun j : Fin n ↦ ¬ (ω ∈ E j)),
                    (E j).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
                  refine Finset.sum_eq_zero fun j hj ↦ ?_
                  exact Set.indicator_of_notMem (Finset.mem_filter.mp hj).2 _
                rw [h1, h2, add_zero]
              rw [hsum_eq]
              norm_cast
              by_cases hS : S.Nonempty
              · obtain ⟨j₀, hj₀⟩ := hS
                have hω₀ : ω ∈ E j₀ := (Finset.mem_filter.mp hj₀).2
                have hpick : ∀ j ∈ S.erase j₀, ∃ m ∈ deletedWindow n τ j, X m.1 ω = X n ω :=
                  fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.2
                let witness (j : Fin n) : Fin n :=
                  if h : j ∈ S.erase j₀ then (hpick j h).choose else j₀
                have hwinj : Set.InjOn witness (S.erase j₀) := by
                  intro j₁ hj₁ j₂ hj₂ heq
                  by_contra hne
                  have hj₁' : j₁ ∈ S.erase j₀ := hj₁
                  have hj₂' : j₂ ∈ S.erase j₀ := hj₂
                  dsimp only [witness] at heq
                  rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
                  have hD : deletedWindow n τ j₁ ⊆ retainedSet n τ j₂ :=
                    mod_class_deletedWindow_subset_retainedSet hne
                      ((Finset.mem_filter.mp (Finset.mem_filter.mp
                        (Finset.mem_of_mem_erase hj₁')).1).2.trans
                        (Finset.mem_filter.mp (Finset.mem_filter.mp
                        (Finset.mem_of_mem_erase hj₂')).1).2.symm)
                  have hm1 : (hpick j₁ hj₁').choose ∈ deletedWindow n τ j₁ :=
                    (hpick j₁ hj₁').choose_spec.1
                  have hm2 : (hpick j₂ hj₂').choose ∈ deletedWindow n τ j₂ :=
                    (hpick j₂ hj₂').choose_spec.1
                  have hret := hD (heq ▸ hm1)
                  rw [mem_retainedSet] at hret; rw [mem_deletedWindow] at hm2; omega
                let retSet : Set (Fin n) := {m : Fin n | m ∈ retainedSet n τ j₀ ∧ X m.1 ω = X n ω}
                have himg : witness '' (S.erase j₀ : Set (Fin n)) ⊆ retSet := by
                  rintro m ⟨j, hj, rfl⟩
                  have hj' : j ∈ S.erase j₀ := hj
                  dsimp only [witness]
                  rw [dite_eq_left hj']
                  refine ⟨mod_class_deletedWindow_subset_retainedSet
                    (Finset.ne_of_mem_erase hj')
                    ((Finset.mem_filter.mp (Finset.mem_filter.mp
                      (Finset.mem_of_mem_erase hj')).1).2.trans
                      (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2.symm)
                    (hpick j hj').choose_spec.1, (hpick j hj').choose_spec.2⟩
                have hcard_ret : retSet.ncard ≤ ζ := by
                  have hce : retSet.ncard = N_ret j₀ ω :=
                    Set.ncard_congr (fun m hm ↦ ⟨m, hm.1⟩)
                      (fun _ hm ↦ hm.2)
                      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                      (fun m hm ↦ ⟨m.1, ⟨m.2, hm⟩, rfl⟩)
                  rw [hce]; exact hω₀.1
                have hsub_le : (S.erase j₀).card ≤ ζ := by
                  have hcard_eq : (S.erase j₀).card =
                      (witness '' (S.erase j₀ : Set (Fin n))).ncard := by
                    rw [← Set.ncard_coe_finset (S.erase j₀)]
                    exact Set.ncard_congr (fun j _ ↦ witness j)
                      (fun j hj ↦ Set.mem_image_of_mem witness hj)
                      (fun _ _ ha hb h ↦ hwinj ha hb h)
                      (fun _ hy ↦ by rcases hy with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
                  rw [hcard_eq]
                  exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans hcard_ret
                have hscard : S.card = (S.erase j₀).card + 1 :=
                  (Finset.card_erase_add_one hj₀).symm
                omega
              · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
                omega
          _ = ((ζ + 1 : ℕ) : ℝ) := by simp
    _ = ((ζ + 1 : ℕ) : ℝ) * τ / n := by ring

/-- Lemma 2 (`lemma:bdd_lemma_surprise_n`): uniform `(2 * ζ + 5) / n` bounded differences of the
leave-a-window-out count-surprise probability estimator `countSurpriseEstimator`. -/
lemma lemma_bdd_count_surprise {α : Type*} (n τ ζ : ℕ) (x : Fin n → α) (k : Fin n) (a b : α) :
    |countSurpriseEstimator n τ ζ (Function.update x k a) -
      countSurpriseEstimator n τ ζ (Function.update x k b)| ≤ (2 * (ζ : ℝ) + 5) / n := by
  classical
  let xa := Function.update x k a
  let xb := Function.update x k b
  let S := Finset.univ.filter fun j : Fin n ↦
    countSurpriseLocalEstimator n τ ζ j xa ≠ countSurpriseLocalEstimator n τ ζ j xb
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
        have hloc : countSurpriseLocalEstimator n τ ζ j xa =
            countSurpriseLocalEstimator n τ ζ j xb := by
          rw [countSurpriseLocalEstimator_def, countSurpriseLocalEstimator_def]
          have hja : xa j = x j := Function.update_of_ne hjk a x
          have hjb : xb j = x j := Function.update_of_ne hjk b x
          have hset : {m : Fin n | m ∈ retainedSet n τ j ∧ xa m = xa j} =
              {m : Fin n | m ∈ retainedSet n τ j ∧ xb m = xb j} := by
            ext m
            simp only [Set.mem_ofPred_eq, hja, hjb]
            by_cases hmk : m = k
            · subst hmk
              rw [show xa m = a from Function.update_self m a x,
                show xb m = b from Function.update_self m b x]
              simp [Ne.symm hnot.1, Ne.symm hnot.2]
            · rw [show xa m = x m from Function.update_of_ne hmk a x,
                show xb m = x m from Function.update_of_ne hmk b x]
          rw [hset]
        exact (Finset.mem_filter.mp hj).2 hloc
      rcases hne_val with ha | hb
      · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hjk, ha⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hj, hjk, hb⟩)
  have hcard_le : ∀ (c : α) (T : Finset (Fin n)),
      T ⊆ S.filter (fun j : Fin n ↦ j ≠ k ∧ x j = c) → T.card ≤ ζ + 2 := by
    intro c T hT
    by_contra hgt
    push Not at hgt
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    let jmax := T.max' hT_ne
    have hjmax_mem : jmax ∈ T := Finset.max'_mem T hT_ne
    have hjmax_prop := Finset.mem_filter.mp (hT hjmax_mem)
    have hsub_a : (T.erase jmax : Set (Fin n)) ⊆
        {m : Fin n | m ∈ retainedSet n τ jmax ∧ xa m = xa jmax} := by
      intro m hm
      have hm_er : m ∈ T.erase jmax := hm
      have hmT : m ∈ T := Finset.mem_of_mem_erase hm_er
      have hm_ne : m ≠ jmax := Finset.ne_of_mem_erase hm_er
      have hm_lt : m < jmax := lt_of_le_of_ne (Finset.le_max' T m hmT) hm_ne
      have hm_prop := Finset.mem_filter.mp (hT hmT)
      refine ⟨sub_lt_of_lt_retained (Fin.lt_def.mp hm_lt), ?_⟩
      rw [show xa m = x m from Function.update_of_ne hm_prop.2.1 a x,
        show xa jmax = x jmax from Function.update_of_ne hjmax_prop.2.1 a x,
        hm_prop.2.2, hjmax_prop.2.2]
    have hsub_b : (T.erase jmax : Set (Fin n)) ⊆
        {m : Fin n | m ∈ retainedSet n τ jmax ∧ xb m = xb jmax} := by
      intro m hm
      have hm_er : m ∈ T.erase jmax := hm
      have hmT : m ∈ T := Finset.mem_of_mem_erase hm_er
      have hm_ne : m ≠ jmax := Finset.ne_of_mem_erase hm_er
      have hm_lt : m < jmax := lt_of_le_of_ne (Finset.le_max' T m hmT) hm_ne
      have hm_prop := Finset.mem_filter.mp (hT hmT)
      refine ⟨sub_lt_of_lt_retained (Fin.lt_def.mp hm_lt), ?_⟩
      rw [show xb m = x m from Function.update_of_ne hm_prop.2.1 b x,
        show xb jmax = x jmax from Function.update_of_ne hjmax_prop.2.1 b x,
        hm_prop.2.2, hjmax_prop.2.2]
    have hcard_er : ζ + 1 ≤ (T.erase jmax).card := by
      have := Finset.card_erase_add_one hjmax_mem
      omega
    have hna : ζ < Set.ncard {m : Fin n | m ∈ retainedSet n τ jmax ∧ xa m = xa jmax} := by
      have h1 : (T.erase jmax).card ≤
          Set.ncard {m : Fin n | m ∈ retainedSet n τ jmax ∧ xa m = xa jmax} := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_a (Set.toFinite _)
      omega
    have hnb : ζ < Set.ncard {m : Fin n | m ∈ retainedSet n τ jmax ∧ xb m = xb jmax} := by
      have h1 : (T.erase jmax).card ≤
          Set.ncard {m : Fin n | m ∈ retainedSet n τ jmax ∧ xb m = xb jmax} := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_b (Set.toFinite _)
      omega
    have ha0 : countSurpriseLocalEstimator n τ ζ jmax xa = 0 := by
      rw [countSurpriseLocalEstimator_def, ite_eq_right (not_le.mpr hna)]
    have hb0 : countSurpriseLocalEstimator n τ ζ jmax xb = 0 := by
      rw [countSurpriseLocalEstimator_def, ite_eq_right (not_le.mpr hnb)]
    exact (Finset.mem_filter.mp hjmax_prop.1).2 (ha0.trans hb0.symm)
  have hA : A.card ≤ ζ + 2 := hcard_le a A Subset.rfl
  have hB : B.card ≤ ζ + 2 := hcard_le b B Subset.rfl
  have hS_le : S.card ≤ 2 * ζ + 5 := by
    calc S.card
        ≤ (insert k (A ∪ B)).card := Finset.card_le_card hS_sub
      _ ≤ (A ∪ B).card + 1 := Finset.card_insert_le _ _
      _ ≤ A.card + B.card + 1 := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ (ζ + 2) + (ζ + 2) + 1 := by omega
      _ = 2 * ζ + 5 := by omega
  have hloc_bd : ∀ j,
      |countSurpriseLocalEstimator n τ ζ j xa - countSurpriseLocalEstimator n τ ζ j xb| ≤ 1 :=
    fun j ↦ by
      rw [countSurpriseLocalEstimator_def, countSurpriseLocalEstimator_def]
      split_ifs <;> norm_num
  simpa only [countSurpriseEstimator_def] using
    boundedDiff_update_sum_le (fun j y ↦ countSurpriseLocalEstimator n τ ζ j y) x k a b
      (by exact_mod_cast hS_le) hloc_bd

/-- Corollary 2 (`corollary:count_surprise_probability`): MSE upper bound for the
leave-a-window-out count-surprise probability estimator `countSurpriseEstimator`. -/
theorem corollary_count_surprise_probability
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ ζ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s) :
    estimatorMSE μ (fun ω ↦ countSurpriseEstimator n τ ζ (trajPrefix X n ω))
        (countSurpriseProb μ X n ζ) ≤
      64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 +
        4 * (((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 +
        2 * (2 * (ζ : ℝ) + 5) ^ 2 * γ ^ 2 * (s : ℝ) / n := by
  have hn0 : 0 < n := by omega
  have hbd : HasBoundedDifferences (lwoEstimator n τ (countSurpriseFunctional (α := α) ζ))
      (fun _ ↦ (2 * (ζ : ℝ) + 5) / n) := by
    rw [hasBoundedDifferences_iff]
    intro k x x' hxx'
    have hx1 : x = Function.update x k (x k) := (Function.update_eq_self k x).symm
    have hx2 : x' = Function.update x k (x' k) := funext fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, hxx' j hj]
    rw [hx1, hx2, lwoEstimator_countSurpriseFunctional_eq, lwoEstimator_countSurpriseFunctional_eq]
    exact lemma_bdd_count_surprise n τ ζ x k (x k) (x' k)
  have hmain := theorem_mse_bound_of_bound_at hstat hX hτ1 hτn
    (measurable_countSurpriseFunctional_empirical ζ) zero_le_one
    (abs_countSurpriseFunctional_le_one ζ) hmart
    (hasDeletionStabilityAt_countSurprise hX hτ1 hn0) hbd
  rw [nextTokenEstimand_countSurpriseFunctional_eq hX ζ] at hmain
  have hest : (fun ω ↦ lwoEstimator n τ (countSurpriseFunctional ζ) (trajPrefix X n ω)) =
      fun ω ↦ countSurpriseEstimator n τ ζ (trajPrefix X n ω) := by
    ext ω; exact lwoEstimator_countSurpriseFunctional_eq n τ ζ (trajPrefix X n ω)
  rw [hest] at hmain
  have hsplit :
      2 * (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + ((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 ≤
        64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 +
          4 * (((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 := by
    nlinarith [sq_nonneg
      (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) - ((ζ + 1 : ℕ) : ℝ) * τ / n)]
  have hrhs : 2 * (4 * 1 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) +
        ((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 +
      2 * γ ^ 2 * (2 * (ζ : ℝ) + 5) ^ 2 * (s : ℝ) / n ≤
      64 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) ^ 2 +
        4 * (((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 +
        2 * (2 * (ζ : ℝ) + 5) ^ 2 * γ ^ 2 * (s : ℝ) / n := by
    have h1 : 2 * (4 * 1 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) +
          ((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 =
        2 * (4 * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) +
          ((ζ + 1 : ℕ) : ℝ) * τ / n) ^ 2 := by ring
    have h2 : 2 * γ ^ 2 * (2 * (ζ : ℝ) + 5) ^ 2 * (s : ℝ) / n =
        2 * (2 * (ζ : ℝ) + 5) ^ 2 * γ ^ 2 * (s : ℝ) / n := by ring
    linarith
  exact hmain.trans hrhs

end CountSurpriseCorollary

end Papers.arxiv_2609_19529
