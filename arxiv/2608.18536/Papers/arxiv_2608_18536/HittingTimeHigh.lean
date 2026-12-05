module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.HittingTimeNarrow

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Logarithmic Hitting Time to Near-$3n/4$ and Weight-Chain Mixing (Proposition 3.2 & Theorem 3.4)

This module completes the analysis of the weight Markov chain $P$ in Section 3 of Emile Anand,
Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford
Circuits with Random Matchings* (`arXiv:2608.18536v1`):

* `Papers.arxiv_2608_18536.weightChainHittingTail_nearStationary_le`: Proposition 3.2, proving
  $\Pr_{w_0}[T_{\mathrm{hit}}([(3/4 - \delta)n, (3/4 + \delta)n]) > c \log n] \le
  (3^{w_0} \binom{n}{w_0})^{-1} n^{-m} + e^{-\beta n}$ for all $1 \le w_0 \le n$.
* `Papers.arxiv_2608_18536.weightChain_main_bounds`,
  `Papers.arxiv_2608_18536.weightChainStepProb_le_of_log_le`,
  `weightChainLeProb_le_of_log_le`: Theorem 3.4, combining Lemma 3.3 and Proposition 3.2 to bound
  $P^t(w, \ell)$ and $P^t(w, \le d)$ for $t \ge c \log n$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 3.3, Proposition 3.2 (`\label{prop:hitting-time}`, lines 1040–1085).
  - Section 2.3 / Section 3, Theorem 3.4 (`\label{thm:markov-chain-main}`, lines 542–550 & 745–755).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Markov-Property Bounds on Zero Avoidance, Downcrossings, and High-Weight Blocks -/

private lemma weightChainPathLaw_eval_zero_eq_zero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w₀ : Fin (n + 1)} (hw₀ : 1 ≤ w₀.1) :
    ∀ k : ℕ, (weightChainPathLaw hn hK w₀) {ω | (ω k).1 = 0} = 0
  | 0 => by
    have hpre : {ω : ℕ → Fin (n + 1) | (ω 0).1 = 0} ⊆ (fun ω ↦ ω 0) ⁻¹' {w₀}ᶜ := by
      intro ω hω h0
      change (ω 0).1 = 0 at hω
      dsimp only at h0
      have hval := congrArg Fin.val h0
      omega
    have hnull : (weightChainPathLaw hn hK w₀) ((fun ω ↦ ω 0) ⁻¹' {w₀}ᶜ) = 0 := by
      change (markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)) _ = 0
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton w₀).compl,
        markovChainLaw_map_eval_zero]
      simp
    exact measure_mono_null hpre hnull
  | k + 1 => by
    let P := weightChainPathLaw hn hK w₀
    let κ := weightChainMarkovKernel hn hK
    have ih := weightChainPathLaw_eval_zero_eq_zero hn hK hw₀ k
    let B : Set (ℕ → Fin (n + 1)) := {ω | 1 ≤ (ω k).1}
    let C : Set (Fin (n + 1)) := {u | u.1 = 0}
    have hsub : {ω : ℕ → Fin (n + 1) | (ω (k + 1)).1 = 0} ⊆
        {ω | (ω k).1 = 0} ∪ (B ∩ (fun ω ↦ ω (k + 1)) ⁻¹' C) := by
      intro ω hω
      by_cases hk : (ω k).1 = 0
      · exact Or.inl hk
      · exact Or.inr ⟨Nat.pos_of_ne_zero hk, hω⟩
    have hB : MeasurableSet[Filtration.piLE k] B :=
      (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin (n + 1)) k)
        (Set.toFinite {u : Fin (n + 1) | 1 ≤ u.1}).measurableSet
    have hC : MeasurableSet C := (Set.toFinite _).measurableSet
    have hzero_step : P (B ∩ (fun ω ↦ ω (k + 1)) ⁻¹' C) = 0 := by
      change markovChainLaw (Measure.dirac w₀) κ (B ∩ (fun ω ↦ ω (k + 1)) ⁻¹' C) = 0
      rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac w₀) κ k hB hC]
      have hvan : ∀ ω ∈ B, κ (ω k) C = 0 := fun ω hω ↦ by
        have hC_eq : C = {(0 : Fin (n + 1))} := by
          ext u
          simp only [C, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
        rw [hC_eq, weightChainMarkovKernel_apply_singleton]
        change ENNReal.ofReal (weightChainKernel n K (ω k).1 0) = 0
        rw [weightChainKernel_zero_right hn hK hω, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun (Filtration.le _ k _ hB) hvan, lintegral_zero]
    have hle : P {ω : ℕ → Fin (n + 1) | (ω (k + 1)).1 = 0} ≤
        P {ω | (ω k).1 = 0} + P (B ∩ (fun ω ↦ ω (k + 1)) ⁻¹' C) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [ih, hzero_step, add_zero] at hle
    exact le_antisymm hle bot_le

private lemma weightChainPathLaw_exists_zero_le_eq_zero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w₀ : Fin (n + 1)} (hw₀ : 1 ≤ w₀.1) (T : ℕ) :
    (weightChainPathLaw hn hK w₀) {ω | ∃ k ≤ T, (ω k).1 = 0} = 0 := by
  have hsub : {ω : ℕ → Fin (n + 1) | ∃ k ≤ T, (ω k).1 = 0} =
      ⋃ k ∈ Finset.range (T + 1), {ω | (ω k).1 = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Nat.lt_succ_iff]
  rw [hsub]
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
  exact le_of_eq (Finset.sum_eq_zero fun k _ ↦ weightChainPathLaw_eval_zero_eq_zero hn hK hw₀ k)

private def isDowncross (n t : ℕ) (ω : ℕ → Fin (n + 1)) : Prop :=
  ω t ∈ highWeightSet n ∧ ω (t + 1) ∉ highWeightSet n

private instance instDecidableIsDowncross (n t : ℕ) (ω : ℕ → Fin (n + 1)) :
    Decidable (isDowncross n t ω) :=
  decidable_of_iff (n ≤ 2 * (ω t).1 ∧ ¬ n ≤ 2 * (ω (t + 1)).1)
    (by simp [isDowncross, mem_highWeightSet])

private lemma weightChainPathLaw_downcross_set_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {q_down : ℝ}
    (hq_down : ∀ w ∈ highWeightSet n,
      (weightChainMarkovKernel hn hK w).real {ℓ | 2 * ℓ.1 < n} ≤ q_down) :
    ∀ m : ℕ, ∀ I : Finset ℕ, I.card = m →
      (weightChainPathLaw hn hK w₀) {ω | ∀ t ∈ I, isDowncross n t ω} ≤
        (ENNReal.ofReal q_down) ^ m
  | 0, I, hcard => by
    rw [Finset.card_eq_zero.mp hcard, pow_zero]
    change (markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)) _ ≤ 1
    exact prob_le_one
  | m + 1, I, hcard => by
    let P := weightChainPathLaw hn hK w₀
    let κ := weightChainMarkovKernel hn hK
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let t₀ : ℕ := I.max' hne
    let I' : Finset ℕ := I.erase t₀
    have hcard' : I'.card = m := by
      have h := Finset.card_erase_add_one (Finset.max'_mem I hne)
      dsimp [I', t₀] at h ⊢; omega
    have ih := weightChainPathLaw_downcross_set_le hn hK w₀ hq_down m I' hcard'
    let B : Set (ℕ → Fin (n + 1)) :=
      {ω | (∀ t ∈ I', isDowncross n t ω) ∧ ω t₀ ∈ highWeightSet n}
    let C : Set (Fin (n + 1)) := (highWeightSet n)ᶜ
    have hC_eq : C = {ℓ : Fin (n + 1) | 2 * ℓ.1 < n} := by
      ext ℓ; simp [C, mem_highWeightSet]
    have hsplit : {ω : ℕ → Fin (n + 1) | ∀ t ∈ I, isDowncross n t ω} =
        B ∩ (fun ω ↦ ω (t₀ + 1)) ⁻¹' C := by
      ext ω
      simp only [B, C, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro H
        refine ⟨⟨fun t ht ↦ H t (Finset.mem_of_mem_erase ht), (H t₀ (Finset.max'_mem I hne)).1⟩,
          (H t₀ (Finset.max'_mem I hne)).2⟩
      · rintro ⟨⟨hI', ht₀⟩, ht₀1⟩ t ht
        by_cases hteq : t = t₀
        · subst hteq; exact ⟨ht₀, ht₀1⟩
        · exact hI' t (Finset.mem_erase.mpr ⟨hteq, ht⟩)
    have hB_meas : MeasurableSet[Filtration.piLE t₀] B := by
      have hcoord : ∀ j ≤ t₀, Measurable[Filtration.piLE t₀] (fun ω : ℕ → Fin (n + 1) ↦ ω j) :=
        fun j hj ↦
          (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin (n + 1)) j).mono
            ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ Fin (n + 1))).mono hj) le_rfl
      have hI'_meas : MeasurableSet[Filtration.piLE t₀]
          (⋂ t ∈ I', ({ω : ℕ → Fin (n + 1) | ω t ∈ highWeightSet n} ∩
            {ω | ω (t + 1) ∉ highWeightSet n})) := by
        refine MeasurableSet.biInter (Finset.countable_toSet I') fun t ht ↦ ?_
        have ht_lt : t < t₀ := Finset.lt_max'_of_mem_erase_max' I hne ht
        have h1 : MeasurableSet[Filtration.piLE t₀]
            {ω : ℕ → Fin (n + 1) | ω t ∈ highWeightSet n} :=
          (Set.toFinite (highWeightSet n)).measurableSet.preimage (hcoord t ht_lt.le)
        have h2 : MeasurableSet[Filtration.piLE t₀]
            {ω : ℕ → Fin (n + 1) | ω (t + 1) ∉ highWeightSet n} :=
          (Set.toFinite (highWeightSet n)ᶜ).measurableSet.preimage (hcoord (t + 1) ht_lt)
        exact h1.inter h2
      have ht₀_meas : MeasurableSet[Filtration.piLE t₀]
          {ω : ℕ → Fin (n + 1) | ω t₀ ∈ highWeightSet n} :=
        (Set.toFinite (highWeightSet n)).measurableSet.preimage (hcoord t₀ le_rfl)
      have hBeq : B =
          (⋂ t ∈ I', ({ω : ℕ → Fin (n + 1) | ω t ∈ highWeightSet n} ∩
            {ω | ω (t + 1) ∉ highWeightSet n})) ∩
          {ω : ℕ → Fin (n + 1) | ω t₀ ∈ highWeightSet n} := by
        ext ω; simp [B, isDowncross]
      rw [hBeq]
      exact hI'_meas.inter ht₀_meas
    have hC_meas : MeasurableSet C := (Set.toFinite _).measurableSet
    rw [hsplit]
    change markovChainLaw (Measure.dirac w₀) κ (B ∩ (fun ω ↦ ω (t₀ + 1)) ⁻¹' C) ≤ _
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac w₀) κ t₀ hB_meas hC_meas]
    have hkern_le : ∀ ω ∈ B, κ (ω t₀) C ≤ ENNReal.ofReal q_down := fun ω hω ↦ by
      have hreal : (κ (ω t₀) C).toReal ≤ q_down := by
        rw [hC_eq]; simpa only [Measure.real_def] using hq_down (ω t₀) hω.2
      have hne_top : κ (ω t₀) C ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hreal
    calc
      ∫⁻ ω in B, κ (ω t₀) C ∂markovChainLaw (Measure.dirac w₀) κ
          ≤ ∫⁻ _ in B, ENNReal.ofReal q_down ∂markovChainLaw (Measure.dirac w₀) κ :=
          setLIntegral_mono_ae' (Filtration.le _ t₀ _ hB_meas)
            (ae_of_all _ fun ω hω ↦ hkern_le ω hω)
      _ = ENNReal.ofReal q_down * P B := by rw [setLIntegral_const]; dsimp [P]; rfl
      _ ≤ ENNReal.ofReal q_down * P {ω | ∀ t ∈ I', isDowncross n t ω} :=
          mul_le_mul_of_nonneg_left (measure_mono fun _ hω ↦ hω.1) bot_le
      _ ≤ ENNReal.ofReal q_down * (ENNReal.ofReal q_down) ^ m :=
          mul_le_mul_of_nonneg_left ih bot_le
      _ = (ENNReal.ofReal q_down) ^ (m + 1) := (pow_succ' _ _).symm

private def highMissRun (n : ℕ) (δ : ℝ) (t_start N_step L : ℕ) : Set (ℕ → Fin (n + 1)) :=
  {ω | ∀ s : ℕ, t_start ≤ s → s ≤ t_start + L * N_step →
    ω s ∈ highWeightSet n ∧ ω s ∉ nearStationarySet n δ}

private lemma weightChainPathLaw_highMissRun_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) {δ q_block : ℝ} (t_start N_step : ℕ)
    (hq_block : ∀ u ∈ highWeightSet n,
      weightChainHittingTailProb hn hK u (nearStationarySet n δ) N_step ≤ q_block) :
    ∀ L : ℕ,
      (weightChainPathLaw hn hK w₀) (highMissRun n δ t_start N_step L) ≤
        (ENNReal.ofReal q_block) ^ L
  | 0 => by
    rw [pow_zero]
    change (markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)) _ ≤ 1
    exact prob_le_one
  | L + 1 => by
    let P := weightChainPathLaw hn hK w₀
    let κ := weightChainMarkovKernel hn hK
    have ih := weightChainPathLaw_highMissRun_le hn hK w₀ t_start N_step hq_block L
    let m₀ : ℕ := t_start + L * N_step
    let B : Set (ℕ → Fin (n + 1)) := highMissRun n δ t_start N_step L
    let A : Set (Fin (m₀ + 1) → Fin (n + 1)) :=
      {v | ∀ j : Fin (m₀ + 1), t_start ≤ j.1 →
        v j ∈ highWeightSet n ∧ v j ∉ nearStationarySet n δ}
    have hB_pre : B = (fun (ω : ℕ → Fin (n + 1)) (i : Fin (m₀ + 1)) ↦ ω i.1) ⁻¹' A := by
      ext ω
      simp only [B, highMissRun, A, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun H j hj ↦ H j.1 hj (Nat.lt_succ_iff.mp j.2),
        fun H s hs1 hs2 ↦ H ⟨s, Nat.lt_succ_of_le hs2⟩ hs1⟩
    let E_fail : Set (ℕ → Fin (n + 1)) :=
      {y | (N_step : WithTop ℕ) <
        MeasureTheory.hittingAfter (fun k (y : ℕ → Fin (n + 1)) ↦ y k)
          (nearStationarySet n δ) 0 y}
    have hE_fail_pre : E_fail =
        (fun (y : ℕ → Fin (n + 1)) (i : Fin (N_step + 1)) ↦ y i.1) ⁻¹'
          {v : Fin (N_step + 1) → Fin (n + 1) |
            ∀ i : Fin (N_step + 1), v i ∉ nearStationarySet n δ} := by
      ext y
      simp only [E_fail, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h i
        exact MeasureTheory.notMem_of_lt_hittingAfter
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.2)) h) (Nat.zero_le _)
      · intro h
        by_contra hle
        rw [not_lt] at hle
        have hne : MeasureTheory.hittingAfter (fun k (y : ℕ → Fin (n + 1)) ↦ y k)
            (nearStationarySet n δ) 0 y ≠ ⊤ := fun htop ↦ by
          rw [htop] at hle
          exact not_le.mpr (WithTop.coe_lt_top N_step) hle
        have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
        obtain ⟨s, hs_eq⟩ := WithTop.ne_top_iff_exists.mp hne
        have hst : s ≤ N_step := by rw [← hs_eq] at hle; exact WithTop.coe_le_coe.mp hle
        rw [← hs_eq] at hmem
        exact h ⟨s, Nat.lt_succ_of_le hst⟩ hmem
    have hE_meas : MeasurableSet E_fail := by
      rw [hE_fail_pre]
      exact (Set.toFinite _).measurableSet.preimage
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    have hsub : highMissRun n δ t_start N_step (L + 1) ⊆
        B ∩ ((shift (Fin (n + 1)))^[m₀] ⁻¹' E_fail) := by
      intro ω hω
      refine ⟨fun s hs1 hs2 ↦ hω s hs1 (hs2.trans (by
        change m₀ ≤ t_start + (L + 1) * N_step; dsimp [m₀]; nlinarith)), ?_⟩
      rw [Set.mem_preimage, hE_fail_pre, Set.mem_preimage, Set.mem_ofPred_eq]
      intro i
      dsimp only
      rw [shift_iterate_apply]
      have h1 : t_start ≤ m₀ + i.1 := by dsimp [m₀]; omega
      have h2 : m₀ + i.1 ≤ t_start + (L + 1) * N_step := by
        have hi : i.1 ≤ N_step := Nat.lt_succ_iff.mp i.2
        dsimp [m₀]; nlinarith
      simpa [Nat.add_comm] using (hω (m₀ + i.1) h1 h2).2
    have hA_meas : MeasurableSet A := (Set.toFinite _).measurableSet
    have hP_eq : P = markovChainLaw (Measure.dirac w₀) κ := rfl
    have hshift_eq :
        P (B ∩ ((shift (Fin (n + 1)))^[m₀] ⁻¹' E_fail)) =
          ((P.restrict B).map (shift (Fin (n + 1)))^[m₀]) E_fail := by
      rw [Measure.map_apply (measurable_shift_iterate m₀) hE_meas,
        Measure.restrict_apply (hE_meas.preimage (measurable_shift_iterate m₀)), Set.inter_comm]
    have hlaw_shift :
        (P.restrict B).map (shift (Fin (n + 1)))^[m₀] =
          markovChainLaw ((P.restrict B).map (fun x ↦ x m₀)) κ := by
      rw [hP_eq, hB_pre]
      exact Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac w₀) κ m₀ hA_meas
    let ν' : Measure (Fin (n + 1)) := (P.restrict B).map (fun x ↦ x m₀)
    have hν'_bind : markovChainLaw ν' κ E_fail =
        ∑ u : Fin (n + 1), κ.markovChainKernel u E_fail * ν' {u} := by
      rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE_meas (Kernel.aemeasurable _),
        lintegral_fintype]
    have hν'_zero : ∀ u : Fin (n + 1), u ∉ highWeightSet n → ν' {u} = 0 := fun u hu ↦ by
      dsimp [ν']
      rw [Measure.map_apply (measurable_pi_apply m₀) (measurableSet_singleton u),
        Measure.restrict_apply ((measurableSet_singleton u).preimage (measurable_pi_apply m₀))]
      have hempty : (fun x : ℕ → Fin (n + 1) ↦ x m₀) ⁻¹' {u} ∩ B = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hxm hxB
        apply hu
        rw [← hxm]
        exact (hxB m₀ (by dsimp [m₀]; omega) le_rfl).1
      rw [hempty, measure_empty]
    have hterm_le (u : Fin (n + 1)) :
        κ.markovChainKernel u E_fail * ν' {u} ≤ ENNReal.ofReal q_block * ν' {u} := by
      by_cases hu : u ∈ highWeightSet n
      · refine mul_le_mul_of_nonneg_right ?_ bot_le
        have hreal : (κ.markovChainKernel u E_fail).toReal ≤ q_block := by
          rw [Kernel.markovChainKernel_apply]
          exact hq_block u hu
        have hne_top : κ.markovChainKernel u E_fail ≠ ⊤ := measure_ne_top _ _
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hreal
      · rw [hν'_zero u hu, mul_zero, mul_zero]
    have hν'_univ : ∑ u : Fin (n + 1), ν' {u} = P B := by
      have huniv := Measure.tsum_indicator_apply_singleton ν' Set.univ MeasurableSet.univ
      simp only [Set.indicator_univ, tsum_fintype] at huniv
      rw [huniv]
      dsimp [ν']
      rw [Measure.map_apply (measurable_pi_apply m₀) MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    calc
      P (highMissRun n δ t_start N_step (L + 1))
          ≤ P (B ∩ ((shift (Fin (n + 1)))^[m₀] ⁻¹' E_fail)) := measure_mono hsub
      _ = ∑ u : Fin (n + 1), κ.markovChainKernel u E_fail * ν' {u} := by
          rw [hshift_eq, hlaw_shift, hν'_bind]
      _ ≤ ∑ u : Fin (n + 1), ENNReal.ofReal q_block * ν' {u} :=
          Finset.sum_le_sum fun u _ ↦ hterm_le u
      _ = ENNReal.ofReal q_block * P B := by rw [← Finset.mul_sum, hν'_univ]
      _ ≤ ENNReal.ofReal q_block * (ENNReal.ofReal q_block) ^ L :=
          mul_le_mul_of_nonneg_left ih bot_le
      _ = (ENNReal.ofReal q_block) ^ (L + 1) := (pow_succ' _ _).symm

/-! ### 2. Pigeonhole Block Decomposition and Proposition 3.2 -/

private lemma pigeonhole_no_downcross_block {n : ℕ} {δ : ℝ} (d M L₀ N_step T : ℕ)
    (hLN : L₀ * N_step ≤ M) (hT : (d + 1) * (2 * M + 2) ≤ T)
    (ω : ℕ → Fin (n + 1)) (_hpos : ∀ k ≤ T, 1 ≤ (ω k).1)
    (hD : ((Finset.range T).filter fun t ↦ isDowncross n t ω).card ≤ d)
    (hmiss : ∀ k ≤ T, ω k ∉ nearStationarySet n δ) :
    (∃ i : Fin (d + 1),
        let t₀ := i.1 * (2 * M + 2)
        ((t₀ + M : ℕ) : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
            (highWeightSet n) t₀ ω) ∨
      (∃ i : Fin (d + 1), ω ∈ highMissRun n δ (i.1 * (2 * M + 2) + M) N_step L₀) := by
  let S_down : Finset ℕ := (Finset.range T).filter fun t ↦ isDowncross n t ω
  let blk (i : Fin (d + 1)) : Finset ℕ :=
    Finset.Ico (i.1 * (2 * M + 2)) ((i.1 + 1) * (2 * M + 2))
  have hblk_exists : ∃ i : Fin (d + 1), ∀ t ∈ blk i, ¬ isDowncross n t ω := by
    by_contra hall
    push Not at hall
    choose f hf_blk hf_dc using hall
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 := Finset.mem_Ico.mp (hf_blk i₁)
      have h2 := Finset.mem_Ico.mp (hf_blk i₂)
      rw [heq] at h1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmul : (i₁.1 + 1) * (2 * M + 2) ≤ i₂.1 * (2 * M + 2) :=
          Nat.mul_le_mul_right _ hlt
        omega
      · have hmul : (i₂.1 + 1) * (2 * M + 2) ≤ i₁.1 * (2 * M + 2) :=
          Nat.mul_le_mul_right _ hgt
        omega
    have hsub_S : Finset.univ.image f ⊆ S_down := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      have hbi := Finset.mem_Ico.mp (hf_blk i)
      have hltT : f i < T := lt_of_lt_of_le hbi.2
        ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.2)).trans hT)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltT, hf_dc i⟩
    have hcard_le := (Finset.card_le_card hsub_S).trans hD
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  obtain ⟨i, hi_nodc⟩ := hblk_exists
  let t₀ : ℕ := i.1 * (2 * M + 2)
  have ht₀_end : t₀ + 2 * M + 2 ≤ T := by
    have : (i.1 + 1) * (2 * M + 2) ≤ (d + 1) * (2 * M + 2) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.2)
    have heq : (i.1 + 1) * (2 * M + 2) = t₀ + 2 * M + 2 := by dsimp [t₀]; ring
    omega
  by_cases hmid : ω (t₀ + M) ∈ highWeightSet n
  · right; refine ⟨i, fun s hs1 hs2 ↦ ?_⟩
    have hs_leT : s ≤ T := by omega
    refine ⟨?_, hmiss s hs_leT⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs1
    have hu_le : u ≤ L₀ * N_step := by omega
    clear hs1 hs2 hs_leT
    induction u with
    | zero => simpa using hmid
    | succ u ih =>
      have hprev := ih (Nat.le_of_succ_le hu_le)
      have hmem_blk : (t₀ + M) + u ∈ blk i := by
        rw [Finset.mem_Ico]; refine ⟨by omega, ?_⟩
        have heq : (i.1 + 1) * (2 * M + 2) = t₀ + 2 * M + 2 := by dsimp [t₀]; ring
        omega
      have hnodc := hi_nodc ((t₀ + M) + u) hmem_blk
      by_contra hnot
      exact hnodc ⟨hprev, hnot⟩
  · left; refine ⟨i, ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have hne : MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
        (highWeightSet n) t₀ ω ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact not_le.mpr (WithTop.coe_lt_top (t₀ + M)) hle
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    have hge := MeasureTheory.le_hittingAfter
      (u := fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) (s := highWeightSet n) (n := t₀) ω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hk] at hle hmem hge
    have hk_ge : t₀ ≤ k := WithTop.coe_le_coe.mp hge
    have hk_le : k ≤ t₀ + M := WithTop.coe_le_coe.mp hle
    have hkeep : ∀ u : ℕ, k + u ≤ t₀ + M → ω (k + u) ∈ highWeightSet n := fun u ↦ by
      induction u with
      | zero => intro _; exact hmem
      | succ u ih =>
        intro hu_le
        have hprev := ih (by omega)
        have hmem_blk : k + u ∈ blk i := by
          rw [Finset.mem_Ico]; refine ⟨by omega, ?_⟩
          have heq : (i.1 + 1) * (2 * M + 2) = t₀ + 2 * M + 2 := by dsimp [t₀]; ring
          omega
        by_contra hnot
        exact hi_nodc (k + u) hmem_blk ⟨hprev, hnot⟩
    have hreach := hkeep (t₀ + M - k) (by omega)
    rw [Nat.add_sub_cancel' hk_le] at hreach
    exact hmid hreach

private lemma log_linear_le_mul_n {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * Real.log (n : ℝ) + 1 ≤ r * (n : ℝ) := by
  let K : ℝ := (C + 1) / r
  have hK : 0 < K := div_pos (by linarith) hr
  refine ⟨max 3 (Nat.ceil (2 * K * max 0 (Real.log (2 * K))) + 1), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnr : (0 : ℝ) < n := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnr]
    exact Real.exp_one_lt_d9.le.trans
      ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans (by exact_mod_cast hn3))
  have hdiv_pos : 0 < (n : ℝ) / (2 * K) := by positivity
  have hlog_sub := Real.log_le_sub_one_of_pos hdiv_pos
  have hlog_split : Real.log (n : ℝ) = Real.log ((n : ℝ) / (2 * K)) + Real.log (2 * K) := by
    rw [← Real.log_mul hdiv_pos.ne' (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hN2 : 2 * K * max 0 (Real.log (2 * K)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right 3 _).trans hn))
  have hmax : Real.log (2 * K) ≤ max 0 (Real.log (2 * K)) := le_max_right _ _
  have h1 : K * Real.log (n : ℝ) ≤ (n : ℝ) / 2 + K * Real.log (2 * K) - K := by
    have hstep := mul_le_mul_of_nonneg_left (by linarith : Real.log (n : ℝ) ≤
      (n : ℝ) / (2 * K) - 1 + Real.log (2 * K)) hK.le
    have heq : K * ((n : ℝ) / (2 * K) - 1 + Real.log (2 * K)) =
        (n : ℝ) / 2 + K * Real.log (2 * K) - K := by
      field_simp [hK.ne']; ring
    linarith
  have h2 : K * Real.log (2 * K) ≤ (n : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * K)
    linarith only [hm, hN2]
  have hK_log_le_n : K * Real.log (n : ℝ) ≤ (n : ℝ) := by linarith
  have hC1_le : (C + 1) * Real.log (n : ℝ) ≤ r * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hK_log_le_n hr.le
    have heq : r * (K * Real.log (n : ℝ)) = (C + 1) * Real.log (n : ℝ) := by
      dsimp [K]; field_simp [hr.ne']
    linarith
  have hadd1 : C * Real.log (n : ℝ) + 1 ≤ (C + 1) * Real.log (n : ℝ) := by linarith
  exact hadd1.trans hC1_le

/-- **Proposition 3.2 (Logarithmic hitting time to near-$3n/4$,
lines 1040–1085)**: for any reversible two-bit kernel $K$ and any $\delta, m, \beta > 0$, there
exist $c > 0$ and $N \in \mathbb{N}$ depending only on $\delta, m, \beta, K$ such that for all
even $n \ge N$ and every $1 \le w_0 \le n$,
$\Pr_{w_0}[T_{\mathrm{hit}}([(3/4 - \delta)n, (3/4 + \delta)n]) > c \log n] \le
(3^{w_0} \binom{n}{w_0})^{-1} n^{-m} + e^{-\beta n}$. -/
theorem weightChainHittingTail_nearStationary_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {δ m β : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hβ : 0 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ (w₀ : Fin (n + 1)), 1 ≤ w₀.1 →
        weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ) (Nat.ceil (c * Real.log n)) ≤
          ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-m) + Real.exp (-β * (n : ℝ)) := by
  classical
  let p11 : ℝ := K (true, true) (true, true)
  let σ : ℝ := max p11 (1 - p11)
  have hσ_lt1 : σ < 1 := max_lt hK.p11_lt_one (sub_lt_self 1 hK.p11_pos)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  let d : ℕ := Nat.ceil (1024 * (β + 1) / (1 - σ) ^ 2)
  have hd_rate : β + 1 ≤ ((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 / 1024 := by
    have hc : 1024 * (β + 1) / (1 - σ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (1024 * (β + 1) / (1 - σ) ^ 2)]
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (1 - σ))
    have heq : 1024 * (β + 1) / (1 - σ) ^ 2 * (1 - σ) ^ 2 = 1024 * (β + 1) := by
      field_simp [h1mσ_pos.ne']
    linarith
  obtain ⟨N_down, hN_down⟩ := weightChainMarkovKernel_downcross_le hK
  obtain ⟨c_low, hc_low, N_low, hN_low⟩ :=
    weightChainHittingTail_highWeight_le hK (show 0 < m + 2 by linarith)
  obtain ⟨N_step, hN_step_pos, N_narrow, hN_narrow⟩ :=
    weightChainHittingTail_nearStationary_highWeight_le hK hδ
  let r_blk : ℝ := (1 - σ) ^ 2 * δ ^ 2 / 128
  have hr_blk_pos : 0 < r_blk := by positivity
  let L₀ : ℕ := Nat.ceil ((β + 2) / r_blk) + 1
  have hL₀_rate : β + 2 ≤ (L₀ : ℝ) * r_blk := by
    have hc : (β + 2) / r_blk ≤ (L₀ : ℝ) := by
      dsimp [L₀]; push_cast; linarith [Nat.le_ceil ((β + 2) / r_blk)]
    exact (div_le_iff₀ hr_blk_pos).mp hc
  let c : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * (c_low + (L₀ * N_step : ℝ) + 2)
  have hc_pos : 0 < c := by positivity
  let r_exp : ℝ := (1 - σ) ^ 2 / 1024
  have hr_exp_pos : 0 < r_exp := by positivity
  obtain ⟨N_choose, hN_choose⟩ := log_linear_le_mul_n hc_pos hr_exp_pos
  let N_const : ℕ :=
    max 3 (max (d + 1) (Nat.ceil (Real.log (((d + 1 : ℕ) : ℝ) *
      (2 * (N_step : ℝ)) ^ L₀)) + 1))
  let N_tot : ℕ := max (max N_down N_low) (max N_narrow (max N_choose N_const))
  refine ⟨c, hc_pos, N_tot, fun {n} hn hnN w₀ hw₀ ↦ ?_⟩
  have hn_down : N_down ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hn_low : N_low ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hn_narrow : N_narrow ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hn_choose : N_choose ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
  have hn_const : N_const ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_const
  have hn_d1 : d + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_const
  have hn_blk_const :
      ((d + 1 : ℕ) : ℝ) * (2 * (N_step : ℝ)) ^ L₀ ≤ Real.exp (n : ℝ) := by
    have hlog_le : Real.log (((d + 1 : ℕ) : ℝ) * (2 * (N_step : ℝ)) ^ L₀) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (Nat.le_add_right _ 1).trans
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_const)))
    have hpos : 0 < ((d + 1 : ℕ) : ℝ) * (2 * (N_step : ℝ)) ^ L₀ := by positivity
    exact (Real.log_le_iff_le_exp hpos).mp hlog_le
  have hnr : (0 : ℝ) < n := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnr]
    exact Real.exp_one_lt_d9.le.trans
      ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans (by exact_mod_cast hn3))
  let T : ℕ := Nat.ceil (c * Real.log n)
  let M : ℕ := Nat.ceil ((c_low + (L₀ * N_step : ℝ)) * Real.log n)
  have hM_low : c_low * Real.log n ≤ (M : ℝ) := by
    have h1 : c_low * Real.log n ≤ (c_low + (L₀ * N_step : ℝ)) * Real.log n := by
      have : 0 ≤ (L₀ * N_step : ℝ) * Real.log n := by positivity
      linarith
    exact h1.trans (Nat.le_ceil _)
  have hLN_le_M : L₀ * N_step ≤ M := by
    have h1 : ((L₀ * N_step : ℕ) : ℝ) ≤ (c_low + (L₀ * N_step : ℝ)) * Real.log n := by
      have hmul : (L₀ * N_step : ℝ) ≤ (L₀ * N_step : ℝ) * Real.log n :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have hnonneg : 0 ≤ c_low * Real.log n := by positivity
      rw [Nat.cast_mul]; linarith
    dsimp only [M]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hT_ge_blk : (d + 1) * (2 * M + 2) ≤ T := by
    have hM_lt : (M : ℝ) < (c_low + (L₀ * N_step : ℝ)) * Real.log n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hreal : (((d + 1) * (2 * M + 2) : ℕ) : ℝ) ≤ c * Real.log n := by
      have hcast : (((d + 1) * (2 * M + 2) : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (2 * (M : ℝ) + 2) := by
        push_cast; ring
      rw [hcast]
      have h1 : 2 * (M : ℝ) + 2 < 2 * (c_low + (L₀ * N_step : ℝ)) * Real.log n + 4 := by linarith
      have h2 : 2 * (c_low + (L₀ * N_step : ℝ)) * Real.log n + 4 ≤
          (2 * (c_low + (L₀ * N_step : ℝ)) + 4) * Real.log n := by linarith
      have h3 : ((d + 1 : ℕ) : ℝ) * (2 * (M : ℝ) + 2) ≤
          ((d + 1 : ℕ) : ℝ) * ((2 * (c_low + (L₀ * N_step : ℝ)) + 4) * Real.log n) :=
        mul_le_mul_of_nonneg_left (h1.le.trans h2) (by positivity)
      exact h3.trans_eq (by dsimp [c]; ring)
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  let P := weightChainPathLaw hn hK w₀
  let E_hit : Set (ℕ → Fin (n + 1)) :=
    {ω | (T : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
        (nearStationarySet n δ) 0 ω}
  let E_zero : Set (ℕ → Fin (n + 1)) := {ω | ∃ k ≤ T, (ω k).1 = 0}
  let E_dc : Set (ℕ → Fin (n + 1)) :=
    {ω | d < ((Finset.range T).filter fun t ↦ isDowncross n t ω).card}
  let E_low (i : Fin (d + 1)) : Set (ℕ → Fin (n + 1)) :=
    {ω | ((i.1 * (2 * M + 2) + M : ℕ) : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
        (highWeightSet n) (i.1 * (2 * M + 2)) ω}
  let E_hi (i : Fin (d + 1)) : Set (ℕ → Fin (n + 1)) :=
    highMissRun n δ (i.1 * (2 * M + 2) + M) N_step L₀
  have hcover : E_hit ⊆ E_zero ∪ E_dc ∪
      ((⋃ i : Fin (d + 1), E_low i) ∪ (⋃ i : Fin (d + 1), E_hi i)) := by
    intro ω hω_hit
    by_cases hz : ω ∈ E_zero
    · exact Or.inl (Or.inl hz)
    · by_cases hdc : ω ∈ E_dc
      · exact Or.inl (Or.inr hdc)
      · right
        simp only [E_zero, Set.mem_ofPred_eq, not_exists, not_and] at hz
        have hpos : ∀ k ≤ T, 1 ≤ (ω k).1 := fun k hk ↦ Nat.pos_of_ne_zero fun h0 ↦
          hz k hk h0
        have hD : ((Finset.range T).filter fun t ↦ isDowncross n t ω).card ≤ d := by
          simpa [E_dc] using hdc
        have hmiss : ∀ k ≤ T, ω k ∉ nearStationarySet n δ := fun k hk ↦
          MeasureTheory.notMem_of_lt_hittingAfter
            (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hk) hω_hit) (Nat.zero_le _)
        rcases pigeonhole_no_downcross_block d M L₀ N_step T hLN_le_M hT_ge_blk ω
            hpos hD hmiss with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hP_zero : P.real E_zero = 0 := by
    rw [Measure.real_def, weightChainPathLaw_exists_zero_le_eq_zero hn hK hw₀ T,
      ENNReal.toReal_zero]
  have hP_dc : P.real E_dc ≤ Real.exp (-(β + 1) * (n : ℝ)) := by
    let q_down : ℝ := Real.exp (-((1 - σ) ^ 2 * (n : ℝ) / 512))
    have hq_down_nn : 0 ≤ q_down := by positivity
    have hdc_sub : E_dc ⊆ ⋃ I ∈ (Finset.range T).powersetCard (d + 1),
        {ω : ℕ → Fin (n + 1) | ∀ t ∈ I, isDowncross n t ω} := by
      intro ω hω
      change d < ((Finset.range T).filter fun t ↦ isDowncross n t ω).card at hω
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hω)
      exact Set.mem_biUnion
        (Finset.mem_powersetCard.mpr ⟨hI_sub.trans (Finset.filter_subset _ _), hI_card⟩)
        fun t ht ↦ (Finset.mem_filter.mp (hI_sub ht)).2
    have hmeas_dc : P E_dc ≤
        ((T.choose (d + 1) : ℕ) : ENNReal) * (ENNReal.ofReal q_down) ^ (d + 1) := by
      calc
        P E_dc ≤ P (⋃ I ∈ (Finset.range T).powersetCard (d + 1),
            {ω : ℕ → Fin (n + 1) | ∀ t ∈ I, isDowncross n t ω}) := measure_mono hdc_sub
        _ ≤ ∑ I ∈ (Finset.range T).powersetCard (d + 1),
              P {ω : ℕ → Fin (n + 1) | ∀ t ∈ I, isDowncross n t ω} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _I ∈ (Finset.range T).powersetCard (d + 1), (ENNReal.ofReal q_down) ^ (d + 1) :=
            Finset.sum_le_sum fun I hI ↦ weightChainPathLaw_downcross_set_le hn hK w₀
              (fun w hw ↦ hN_down hn hn_down w ((mem_highWeightSet n w).mp hw)) (d + 1) I
              (Finset.mem_powersetCard.mp hI).2
        _ = ((T.choose (d + 1) : ℕ) : ENNReal) * (ENNReal.ofReal q_down) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    have hreal_eq : ((T.choose (d + 1) : ℕ) : ENNReal) * (ENNReal.ofReal q_down) ^ (d + 1) =
        ENNReal.ofReal ((T.choose (d + 1) : ℝ) * q_down ^ (d + 1)) := by
      rw [← ENNReal.ofReal_pow hq_down_nn, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle_real := ENNReal.toReal_mono (hreal_eq ▸ ENNReal.ofReal_ne_top) hmeas_dc
    rw [hreal_eq, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at hle_real
    have hch_le : (T.choose (d + 1) : ℝ) ≤ (T : ℝ) ^ (d + 1) := by
      exact_mod_cast Nat.choose_le_pow T (d + 1)
    have hT_exp : (T : ℝ) ≤ Real.exp (r_exp * (n : ℝ)) := by
      have h1 : (T : ℝ) ≤ c * Real.log (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (show 0 ≤ c * Real.log n by positivity)).le
      exact h1.trans ((hN_choose n hn_choose).trans
        (by linarith [Real.add_one_le_exp (r_exp * (n : ℝ))]))
    have hpow_exp : (T : ℝ) ^ (d + 1) ≤ Real.exp (((d + 1 : ℕ) : ℝ) * r_exp * (n : ℝ)) := by
      calc
        (T : ℝ) ^ (d + 1) ≤ (Real.exp (r_exp * (n : ℝ))) ^ (d + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hT_exp (d + 1)
        _ = Real.exp (((d + 1 : ℕ) : ℝ) * r_exp * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hq_pow : q_down ^ (d + 1) =
        Real.exp (-(((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 * (n : ℝ) / 512)) := by
      dsimp [q_down]; rw [← Real.exp_nat_mul]; congr 1; ring
    refine hle_real.trans ?_
    calc
      (T.choose (d + 1) : ℝ) * q_down ^ (d + 1)
          ≤ (T : ℝ) ^ (d + 1) * q_down ^ (d + 1) :=
            mul_le_mul_of_nonneg_right hch_le (by positivity)
      _ ≤ Real.exp (((d + 1 : ℕ) : ℝ) * r_exp * (n : ℝ)) *
            Real.exp (-(((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 * (n : ℝ) / 512)) :=
            mul_le_mul hpow_exp hq_pow.le (by positivity) (by positivity)
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * r_exp * (n : ℝ) -
            ((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 * (n : ℝ) / 512) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ Real.exp (-(β + 1) * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hhalf : ((d + 1 : ℕ) : ℝ) * r_exp * (n : ℝ) -
              ((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 * (n : ℝ) / 512 =
              -(((d + 1 : ℕ) : ℝ) * (1 - σ) ^ 2 / 1024) * (n : ℝ) := by
            dsimp [r_exp]; ring
          rw [hhalf]
          have hmul := mul_le_mul_of_nonneg_right hd_rate hnr.le
          linarith only [hmul]
  have hP_low : P.real (⋃ i : Fin (d + 1), E_low i) ≤
      ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-m) := by
    have hle_sum : P.real (⋃ i : Fin (d + 1), E_low i) ≤ ∑ i : Fin (d + 1), P.real (E_low i) :=
      measureReal_iUnion_fintype_le _
    have heach (i : Fin (d + 1)) : P.real (E_low i) ≤
        ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2)) :=
      hN_low hn hn_low w₀ (i.1 * (2 * M + 2)) M hw₀ hM_low
    have hsum : ∑ i : Fin (d + 1), P.real (E_low i) ≤
        ((d + 1 : ℕ) : ℝ) *
          (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2))) := by
      refine (Finset.sum_le_sum fun i _ ↦ heach i).trans_eq ?_
      simp [nsmul_eq_mul]
    refine hle_sum.trans (hsum.trans ?_)
    have hdn_le : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_d1
    have hc_nn : 0 ≤ ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ := by positivity
    have hpow_le : (n : ℝ) * (n : ℝ) ^ (-(m + 2)) ≤ (n : ℝ) ^ (-m) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnr]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc
      ((d + 1 : ℕ) : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2)))
          ≤ (n : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2))) :=
            mul_le_mul_of_nonneg_right hdn_le (by positivity)
      _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * ((n : ℝ) * (n : ℝ) ^ (-(m + 2))) := by ring
      _ ≤ ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-m) :=
            mul_le_mul_of_nonneg_left hpow_le hc_nn
  have hP_hi : P.real (⋃ i : Fin (d + 1), E_hi i) ≤ Real.exp (-(β + 1) * (n : ℝ)) := by
    let q_blk : ℝ := 2 * (N_step : ℝ) * Real.exp (-r_blk * (n : ℝ))
    have hq_blk_nn : 0 ≤ q_blk := by positivity
    have hq_bound : ∀ u ∈ highWeightSet n,
        weightChainHittingTailProb hn hK u (nearStationarySet n δ) N_step ≤ q_blk :=
      fun u hu ↦ (hN_narrow hn hn_narrow u hu).trans_eq (by
        dsimp [q_blk, r_blk, σ, p11]; ring_nf)
    have hsum_le : P.real (⋃ i : Fin (d + 1), E_hi i) ≤
        ((d + 1 : ℕ) : ℝ) * q_blk ^ L₀ := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have heach (i : Fin (d + 1)) : P.real (E_hi i) ≤ q_blk ^ L₀ := by
        have hmeas := weightChainPathLaw_highMissRun_le hn hK w₀ (i.1 * (2 * M + 2) + M)
          N_step hq_bound L₀
        rw [← ENNReal.ofReal_pow hq_blk_nn] at hmeas
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
        rw [ENNReal.toReal_ofReal (pow_nonneg hq_blk_nn _), ← Measure.real_def] at htoReal
        exact htoReal
      refine (Finset.sum_le_sum fun i _ ↦ heach i).trans_eq ?_
      simp [nsmul_eq_mul]
    have hpow_blk : q_blk ^ L₀ =
        (2 * (N_step : ℝ)) ^ L₀ * Real.exp (-((L₀ : ℝ) * r_blk) * (n : ℝ)) := by
      dsimp [q_blk]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1; ring_nf
    refine hsum_le.trans ?_
    rw [hpow_blk, ← mul_assoc]
    calc
      ((d + 1 : ℕ) : ℝ) * (2 * (N_step : ℝ)) ^ L₀ * Real.exp (-((L₀ : ℝ) * r_blk) * (n : ℝ))
          ≤ Real.exp (n : ℝ) * Real.exp (-(β + 2) * (n : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hL₀_rate hnr.le
            exact mul_le_mul hn_blk_const (Real.exp_le_exp.mpr (by linarith only [hmul]))
              (by positivity) (by positivity)
      _ = Real.exp (-(β + 1) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have htwo_exp : 2 * Real.exp (-(β + 1) * (n : ℝ)) ≤ Real.exp (-β * (n : ℝ)) := by
    have hlog2_le : Real.log 2 ≤ (n : ℝ) := by
      have : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        exact (by norm_num : (2 : ℝ) = 1 + 1).trans_le
          (Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)).le
      exact this.trans (by exact_mod_cast (by omega : 1 ≤ n))
    have h2n : (2 : ℝ) ≤ Real.exp (n : ℝ) := (Real.log_le_iff_le_exp (by norm_num)).mp hlog2_le
    calc
      2 * Real.exp (-(β + 1) * (n : ℝ))
          ≤ Real.exp (n : ℝ) * Real.exp (-(β + 1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = Real.exp (-β * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [weightChainHittingTailProb_def]
  change P.real E_hit ≤ _
  have : IsFiniteMeasure P := by dsimp [P]; infer_instance
  have h1 := measureReal_mono hcover (measure_ne_top P _)
  have h2 := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hP_zero.le hP_dc))
    ((measureReal_union_le _ _).trans (add_le_add hP_low hP_hi)))
  linarith only [h1, h2, hP_zero, hP_dc, hP_low, hP_hi, htwo_exp]

/-! ### 3. Theorem 3.4: Mixing / Tail Bounds for the Weight Markov Chain -/

/-- **Theorem 3.4 (Weight Markov chain bounds,
lines 542–550 & 745–755)**: combining Lemma 3.3 (`StationaryTail`) and Proposition 3.2
(`weightChainHittingTail_nearStationary_le`) yields uniform upper bounds on both $P^t(w, \ell)$ and
$P^t(w, \le d)$ for $t \ge c \log n$. -/
theorem weightChain_main_bounds
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m β δ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ}, Even n → N ≤ n →
      ∀ {t : ℕ}, c * Real.log n ≤ (t : ℝ) →
        (∀ {w ℓ : ℕ}, 1 ≤ w → w ≤ n → 1 ≤ ℓ → ℓ ≤ n →
          weightChainStepProb n K t w ℓ ≤
            (4 : ℝ) ^ (δ * (n : ℝ)) *
                ((3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) / ((4 : ℝ) ^ n - 1)) +
              ((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-m) +
              Real.exp (-β * (n : ℝ))) ∧
        (∀ {w d : ℕ}, 1 ≤ w → w ≤ n → 1 ≤ d → 2 * d ≤ n →
          weightChainLeProb n K t w d ≤
            (4 : ℝ) ^ (δ * (n : ℝ)) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
                (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) +
              ((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-m) +
              Real.exp (-β * (n : ℝ))) := by
  let δ' : ℝ := min δ (1 / 32)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := weightChainStepProb_le_stat_add_hittingTail hδ'0 hδ'1
  obtain ⟨N₂, hN₂⟩ := weightChainLeProb_le_entropy_add_hittingTail hδ'0 hδ'1
  obtain ⟨c, hc, N₃, hN₃⟩ := weightChainHittingTail_nearStationary_le hK (δ := δ') hδ'0 hm hβ
  refine ⟨c, hc, max 2 (max N₁ (max N₂ N₃)), fun {n} hn hnN {t} ht ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnN
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
  have hnN₃ : N₃ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
  have h4n_pos : 0 < (4 : ℝ) ^ n - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpow4_le : (4 : ℝ) ^ (δ' * (n : ℝ)) ≤ (4 : ℝ) ^ (δ * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg _))
  have hceil_le : Nat.ceil (c * Real.log n) ≤ t := Nat.ceil_le.mpr ht
  constructor
  · intro w ℓ hw1 hwn hℓ1 hℓn
    let w₀ : Fin (n + 1) := ⟨w, Nat.lt_succ_of_le hwn⟩
    have hstep := hN₁ n hnN₁ hn hK t w₀ ℓ hℓ1 hℓn
    have hstat_eq : weightStatDist n ℓ =
        (3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) / ((4 : ℝ) ^ n - 1) := by
      rw [weightStatDist_def]
      simp only [hℓ1, hℓn, and_self, ↓reduceIte]
    have hmono : weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ') t ≤
        weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ')
          (Nat.ceil (c * Real.log n)) := by
      have hm0 := weightChainHittingTailFromProb_mono hn hK w₀ (nearStationarySet n δ') 0 hceil_le
      rwa [weightChainHittingTailFromProb_zero, weightChainHittingTailFromProb_zero] at hm0
    have htail := hmono.trans (hN₃ hn hnN₃ w₀ hw1)
    have hpow_stat : (4 : ℝ) ^ (δ' * (n : ℝ)) * weightStatDist n ℓ ≤
        (4 : ℝ) ^ (δ * (n : ℝ)) * ((3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) / ((4 : ℝ) ^ n - 1)) := by
      rw [hstat_eq]
      exact mul_le_mul_of_nonneg_right hpow4_le (by positivity)
    linarith
  · intro w d hw1 hwn hd1 hd2
    let w₀ : Fin (n + 1) := ⟨w, Nat.lt_succ_of_le hwn⟩
    have hle := hN₂ n hnN₂ hn hK t w₀ d hd1 hd2
    have hmono : weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ') t ≤
        weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ')
          (Nat.ceil (c * Real.log n)) := by
      have hm0 := weightChainHittingTailFromProb_mono hn hK w₀ (nearStationarySet n δ') 0 hceil_le
      rwa [weightChainHittingTailFromProb_zero, weightChainHittingTailFromProb_zero] at hm0
    have htail := hmono.trans (hN₃ hn hnN₃ w₀ hw1)
    have hpow_ent :
        (4 : ℝ) ^ (δ' * (n : ℝ)) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) ≤
          (4 : ℝ) ^ (δ * (n : ℝ)) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right hpow4_le h4n_pos.le
    linarith

/-- **Theorem 3.4 (Pointwise bound)**:
for $t \ge c \log n$ and $1 \le w, \ell \le n$,
$P^t(w, \ell) \le 4^{\delta n} \frac{3^\ell \binom{n}{\ell}}{4^n - 1} +
(3^w \binom{n}{w})^{-1} n^{-m} + e^{-\beta n}$. -/
theorem weightChainStepProb_le_of_log_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m β δ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ}, Even n → N ≤ n →
      ∀ {t : ℕ}, c * Real.log n ≤ (t : ℝ) →
        ∀ {w ℓ : ℕ}, 1 ≤ w → w ≤ n → 1 ≤ ℓ → ℓ ≤ n →
          weightChainStepProb n K t w ℓ ≤
            (4 : ℝ) ^ (δ * (n : ℝ)) *
                ((3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) / ((4 : ℝ) ^ n - 1)) +
              ((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-m) +
              Real.exp (-β * (n : ℝ)) := by
  obtain ⟨c, hc, N, hmain⟩ := weightChain_main_bounds hK hm hβ hδ
  exact ⟨c, hc, N, fun {_} hn hnN {_} ht ↦ (hmain hn hnN ht).1⟩

/-- **Theorem 3.4 (Cumulative low-weight bound)**:
for $t \ge c \log n$, $1 \le w \le n$, and $1 \le d \le n / 2$,
$P^t(w, \le d) \le \frac{4^{\delta n}}{4^n - 1} 3^d 2^{n H_2(d / n)} +
(3^w \binom{n}{w})^{-1} n^{-m} + e^{-\beta n}$. -/
theorem weightChainLeProb_le_of_log_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m β δ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ}, Even n → N ≤ n →
      ∀ {t : ℕ}, c * Real.log n ≤ (t : ℝ) →
        ∀ {w d : ℕ}, 1 ≤ w → w ≤ n → 1 ≤ d → 2 * d ≤ n →
          weightChainLeProb n K t w d ≤
            (4 : ℝ) ^ (δ * (n : ℝ)) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
                (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) +
              ((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-m) +
              Real.exp (-β * (n : ℝ)) := by
  obtain ⟨c, hc, N, hmain⟩ := weightChain_main_bounds hK hm hβ hδ
  exact ⟨c, hc, N, fun {_} hn hnN {_} ht ↦ (hmain hn hnN ht).2⟩

end Papers.arxiv_2608_18536
