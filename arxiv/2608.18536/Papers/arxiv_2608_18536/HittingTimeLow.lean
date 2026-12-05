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

public import Papers.arxiv_2608_18536.EscapeTime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Logarithmic Hitting Time to High Weight from Below (Proposition 3.1)

This module proves Proposition 3.1 (`\label{prop:hitting-from-below}`, lines 914–965) from
Section 3.2 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer
Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.highWeightSet`: high-weight target $[n / 2, n]$.
* `Papers.arxiv_2608_18536.weightChainHittingTailFromProb`: shifted hitting-time tail
  $\Pr_{w_0}[T_{\mathrm{hit}}^{\ge t}(S) > T]$.
* `Papers.arxiv_2608_18536.weightChainHittingTailFromProb_eq_sum`: Markov-property reduction from
  arbitrary time $t$ to $t = 0$.
* `Papers.arxiv_2608_18536.weightChainHittingTail_highWeight_le`: Proposition 3.1, proving
  $\Pr_{w_0}[T_{\mathrm{hit}}^{\ge t}(w_0, [n / 2, n]) > c \log n] \le
  (3^{w_0} \binom{n}{w_0})^{-1} n^{-m}$ for all $t \ge 0$ and $1 \le w_0 \le n$.

## Source correspondence

* `arxiv_ver.tex`, Section 3.2 (lines 914–965).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Shifted Hitting-Time Tail and Markov-Shift Decomposition -/

/-- High-weight target set $[n / 2, n]$ inside `Fin (n + 1)` (`arxiv_ver.tex`, line 839). -/
def highWeightSet (n : ℕ) : Set (Fin (n + 1)) := {u | n ≤ 2 * u.1}

/-- Definitional unfolding of `highWeightSet`. -/
lemma highWeightSet_def (n : ℕ) : highWeightSet n = {u | n ≤ 2 * u.1} := rfl

/-- Membership characterization for `highWeightSet`. -/
@[simp, grind =] lemma mem_highWeightSet (n : ℕ) (u : Fin (n + 1)) :
    u ∈ highWeightSet n ↔ n ≤ 2 * u.1 := Iff.rfl

/-- Shifted hitting-time tail probability $\Pr_{w_0}[T_{\mathrm{hit}}^{\ge t}(S) > T]$ for the
weight Markov chain started at `w₀`. -/
noncomputable def weightChainHittingTailFromProb {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t T : ℕ) : ℝ :=
  (weightChainPathLaw hn hK w₀).real
    {ω | ((t + T : ℕ) : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S t ω}

/-- Definitional unfolding of `weightChainHittingTailFromProb`. -/
lemma weightChainHittingTailFromProb_def {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t T : ℕ) :
    weightChainHittingTailFromProb hn hK w₀ S t T =
      (weightChainPathLaw hn hK w₀).real
        {ω | ((t + T : ℕ) : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S t ω} := rfl

private lemma hittingAfter_from_gt_iff {α : Type*} (S : Set α) (ω : ℕ → α) (t T : ℕ) :
    ((t + T : ℕ) : WithTop ℕ) <
        MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S t ω ↔
      ∀ k : ℕ, t ≤ k → k ≤ t + T → ω k ∉ S := by
  constructor
  · intro h k hk1 hk2
    exact MeasureTheory.notMem_of_lt_hittingAfter
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hk2) h) hk1
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hne : MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S t ω ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact not_le.mpr (WithTop.coe_lt_top (t + T)) hle
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    have hk_ge := MeasureTheory.le_hittingAfter (u := fun k (ω : ℕ → α) ↦ ω k) (s := S) (n := t) ω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hk] at hk_ge hle hmem
    have hk_ge' : t ≤ k := WithTop.coe_le_coe.mp hk_ge
    have hk_le' : k ≤ t + T := WithTop.coe_le_coe.mp hle
    exact h k hk_ge' hk_le' hmem

/-- At $t = 0$, `weightChainHittingTailFromProb` reduces to `weightChainHittingTailProb`. -/
lemma weightChainHittingTailFromProb_zero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (T : ℕ) :
    weightChainHittingTailFromProb hn hK w₀ S 0 T =
      weightChainHittingTailProb hn hK w₀ S T := by
  simp [weightChainHittingTailFromProb_def, weightChainHittingTailProb_def]

/-- Monotonicity of `weightChainHittingTailFromProb` in the horizon `T`. -/
lemma weightChainHittingTailFromProb_mono {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t : ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    weightChainHittingTailFromProb hn hK w₀ S t T₂ ≤
      weightChainHittingTailFromProb hn hK w₀ S t T₁ := by
  rw [weightChainHittingTailFromProb_def, weightChainHittingTailFromProb_def,
    weightChainPathLaw_def]
  exact measureReal_mono
    (fun ω hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.add_le_add_left hT t)) hω)
    (measure_ne_top _ _)

/-- Nonnegativity of `weightChainHittingTailFromProb`. -/
lemma weightChainHittingTailFromProb_nonneg {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t T : ℕ) :
    0 ≤ weightChainHittingTailFromProb hn hK w₀ S t T := by
  rw [weightChainHittingTailFromProb_def]; exact ENNReal.toReal_nonneg

/-- Markov-shift identity decomposing `weightChainHittingTailFromProb` at time $t$ into $t$-step
probabilities weighted by $t = 0$ hitting tails. -/
theorem weightChainHittingTailFromProb_eq_sum {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t T : ℕ) :
    weightChainHittingTailFromProb hn hK w₀ S t T =
      ∑ u : Fin (n + 1),
        weightChainStepProb n K t w₀.1 u.1 * weightChainHittingTailProb hn hK u S T := by
  rw [weightChainHittingTailFromProb_def, Measure.real_def]
  let κ := weightChainMarkovKernel hn hK
  let E₀ : Set (ℕ → Fin (n + 1)) :=
    {y | (T : WithTop ℕ) < MeasureTheory.hittingAfter (fun k (y : ℕ → Fin (n + 1)) ↦ y k) S 0 y}
  have hE₀_pre : E₀ =
      (fun (y : ℕ → Fin (n + 1)) (i : Fin (T + 1)) ↦ y i.1) ⁻¹'
        {v : Fin (T + 1) → Fin (n + 1) | ∀ i : Fin (T + 1), v i ∉ S} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₀]
    rw [← Nat.zero_add T, hittingAfter_from_gt_iff, zero_add]
    exact ⟨fun h i ↦ h i.1 (Nat.zero_le _) (Nat.lt_succ_iff.mp i.2),
      fun h k _ hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  have hE₀_meas : MeasurableSet E₀ := by
    rw [hE₀_pre]
    exact (Set.toFinite _).measurableSet.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hshift_pre : (shift (Fin (n + 1)))^[t] ⁻¹' E₀ =
      {ω : ℕ → Fin (n + 1) |
        ((t + T : ℕ) : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S t ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₀]
    rw [← Nat.zero_add T, hittingAfter_from_gt_iff, hittingAfter_from_gt_iff, zero_add]
    refine ⟨fun h k hk1 hk2 ↦ ?_, fun h j _ hj ↦ ?_⟩
    · have hk' : (shift (Fin (n + 1)))^[t] ω (k - t) ∉ S := h (k - t) (Nat.zero_le _) (by omega)
      simpa [shift_iterate_apply, Nat.sub_add_cancel hk1] using hk'
    · simpa [shift_iterate_apply] using h (j + t) (by omega) (by omega)
  have hP_eq : weightChainPathLaw hn hK w₀ = markovChainLaw (Measure.dirac w₀) κ := rfl
  rw [hP_eq, ← hshift_pre, ← Measure.map_apply (measurable_shift_iterate t) hE₀_meas,
    Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE₀_meas (Kernel.aemeasurable _), lintegral_fintype]
  have hterm (u : Fin (n + 1)) :
      κ.markovChainKernel u E₀ * ((κ ^ t) ∘ₘ Measure.dirac w₀) {u} =
        ENNReal.ofReal (weightChainStepProb n K t w₀.1 u.1 *
          weightChainHittingTailProb hn hK u S T) := by
    have hν : ((κ ^ t) ∘ₘ Measure.dirac w₀) {u} =
        ENNReal.ofReal (weightChainStepProb n K t w₀.1 u.1) := by
      rw [Measure.bind_apply (measurableSet_singleton u) (Kernel.aemeasurable _),
        lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton u)),
        weightChainMarkovKernel_pow_apply_singleton]
    have hk_eq : κ.markovChainKernel u E₀ = markovChainLaw (Measure.dirac u) κ E₀ := by
      rw [Kernel.markovChainKernel_apply]
    have hlt_top : markovChainLaw (Measure.dirac u) κ E₀ ≠ ⊤ := measure_ne_top _ E₀
    rw [hν, hk_eq, ← ENNReal.ofReal_toReal hlt_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
    rfl
  simp_rw [hterm]
  have hnonneg : ∀ u : Fin (n + 1),
      0 ≤ weightChainStepProb n K t w₀.1 u.1 * weightChainHittingTailProb hn hK u S T :=
    fun u ↦ mul_nonneg (weightChainStepProb_nonneg hK t w₀.1 u.1)
      (by rw [weightChainHittingTailProb_def]; exact ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hnonneg u),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦ hnonneg u)]

/-! ### 2. Finite-Prefix Path Sums, Reversal Symmetry, and Interval Confinement -/

private noncomputable def prefixKernelProd (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (L : ℕ) (v : Fin (L + 1) → Fin (n + 1)) : ℝ :=
  ∏ i : Fin L, weightChainKernel n K (v i.castSucc).1 (v i.succ).1

private lemma prefixKernelProd_nonneg {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {L : ℕ} (v : Fin (L + 1) → Fin (n + 1)) :
    0 ≤ prefixKernelProd n K L v :=
  Finset.prod_nonneg fun _ _ ↦ weightChainKernel_nonneg hK _ _

private lemma weightChainHittingTailProb_eq_sum_prefix {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (P : Fin (n + 1) → Prop) [DecidablePred P] (L : ℕ) :
    weightChainHittingTailProb hn hK w₀ {u | P u} L =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (L + 1) → Fin (n + 1) ↦
          v 0 = w₀ ∧ ∀ i : Fin (L + 1), ¬ P (v i)),
        prefixKernelProd n K L v := by
  let μ := weightChainPathLaw hn hK w₀
  let pref : (ℕ → Fin (n + 1)) → Fin (L + 1) → Fin (n + 1) := fun ω i ↦ ω i.1
  let F : Finset (Fin (L + 1) → Fin (n + 1)) :=
    Finset.univ.filter fun v : Fin (L + 1) → Fin (n + 1) ↦ ∀ i : Fin (L + 1), ¬ P (v i)
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hpre : {ω : ℕ → Fin (n + 1) |
      (L : WithTop ℕ) <
        MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) {u | P u} 0 ω} =
      pref ⁻¹' (F : Set (Fin (L + 1) → Fin (n + 1))) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, F, pref]
    rw [← Nat.zero_add L, hittingAfter_from_gt_iff, zero_add]
    exact ⟨fun h i ↦ h i.1 (Nat.zero_le _) (Nat.lt_succ_iff.mp i.2),
      fun h k _ hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [weightChainHittingTailProb_def, Measure.real_def, hpre,
    ← Measure.map_apply hpref_meas (Finset.countable_toSet F).measurableSet]
  have ht := Measure.tsum_indicator_apply_singleton (μ.map pref) (F : Set _)
    (Finset.countable_toSet F).measurableSet
  rw [tsum_fintype] at ht
  rw [← ht]
  simp_rw [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter (p := fun v ↦ v ∈ F)]
  have hfilt : Finset.univ.filter (fun v : Fin (L + 1) → Fin (n + 1) ↦ v ∈ F) = F := by
    ext v; simp
  rw [hfilt]
  have hmass (v : Fin (L + 1) → Fin (n + 1)) :
      (μ.map pref) {v} =
        ENNReal.ofReal ((if v 0 = w₀ then 1 else 0) * prefixKernelProd n K L v) := by
    change ((markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)).map pref) {v} = _
    rw [markovChainLaw_map_prefix_apply_singleton,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp_rw [weightChainMarkovKernel_apply_singleton]
    have h0 : ({v 0} : Set (Fin (n + 1))).indicator 1 w₀ =
        ENNReal.ofReal (if v 0 = w₀ then 1 else 0) := by
      by_cases h : v 0 = w₀ <;> simp [h]
    rw [h0, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ weightChainKernel_nonneg hK _ _,
      ← ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
    rfl
  simp_rw [hmass]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (prefixKernelProd_nonneg hK v),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (prefixKernelProd_nonneg hK v))]
  have hif (v : Fin (L + 1) → Fin (n + 1)) :
      (if v 0 = w₀ then (1 : ℝ) else 0) * prefixKernelProd n K L v =
        if v 0 = w₀ then prefixKernelProd n K L v else 0 := by
    split_ifs <;> simp
  simp_rw [hif, ← Finset.sum_filter (s := F) (p := fun v ↦ v 0 = w₀)]
  have hfilter_eq : F.filter (fun v : Fin (L + 1) → Fin (n + 1) ↦ v 0 = w₀) =
      Finset.univ.filter (fun v : Fin (L + 1) → Fin (n + 1) ↦
        v 0 = w₀ ∧ ∀ i : Fin (L + 1), ¬ P (v i)) := by
    ext v; simp [F, and_comm]
  rw [hfilter_eq]

private lemma one_le_of_prefixKernelProd_ne_zero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {L : ℕ} {v : Fin (L + 1) → Fin (n + 1)} (hv0 : 1 ≤ (v 0).1)
    (hprod : prefixKernelProd n K L v ≠ 0) :
    ∀ i : Fin (L + 1), 1 ≤ (v i).1 := by
  have hnat : ∀ k : ℕ, (hk : k < L + 1) → 1 ≤ (v ⟨k, hk⟩).1 := fun k ↦ by
    induction k with
    | zero => intro _; exact hv0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      by_contra h0
      have hz : (v ⟨k + 1, hk⟩).1 = 0 := by omega
      apply hprod
      rw [prefixKernelProd]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, by omega⟩ : Fin L)) ?_
      change weightChainKernel n K (v ⟨k, by omega⟩).1 (v ⟨k + 1, hk⟩).1 = 0
      rw [hz, weightChainKernel_zero_right hn hK hprev]
  exact fun i ↦ hnat i.1 i.2

private lemma prefixKernelProd_revPrefix {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    ∀ (L : ℕ) (v : Fin (L + 1) → Fin (n + 1)),
      weightStatDist n (v 0).1 * prefixKernelProd n K L v =
        weightStatDist n (v (Fin.last L)).1 *
          prefixKernelProd n K L (Kernel.revPrefix L v)
  | 0, v => by simp [prefixKernelProd, Kernel.revPrefix_apply, Fin.last_zero]
  | L + 1, v => by
    have hv0 : Fin.init v 0 = v 0 := rfl
    have hprod_init :
        (∏ i : Fin L, weightChainKernel n K (v i.castSucc.castSucc).1
          (v i.castSucc.succ).1) = prefixKernelProd n K L (Fin.init v) := rfl
    have hlast_init : Fin.init v (Fin.last L) = v (Fin.last L).castSucc := rfl
    have hsucc_last : (Fin.last L).succ = Fin.last (L + 1) := Fin.succ_last L
    rw [prefixKernelProd, Fin.prod_univ_castSucc, ← mul_assoc, hprod_init, ← hv0,
      prefixKernelProd_revPrefix hn hK L (Fin.init v), hlast_init, hsucc_last, mul_right_comm,
      weightStatDist_mul_weightChainKernel_comm hn hK (v (Fin.last L).castSucc).1
        (v (Fin.last (L + 1))).1,
      mul_assoc]
    congr 1
    conv_rhs => rw [prefixKernelProd, Fin.prod_univ_succ]
    conv_lhs => rw [prefixKernelProd]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
    · simp only [Kernel.revPrefix_apply, Fin.castSucc_zero, Fin.rev_zero]
      have hs0 : (0 : Fin (L + 1)).succ.rev = (Fin.last L).castSucc := by
        ext; simp [Fin.rev]
      rw [hs0]
    · simp only [Kernel.revPrefix_apply, Fin.init]
      have hc : i.succ.castSucc.rev = i.castSucc.rev.castSucc := by
        ext; simp [Fin.rev]
      have hs : i.succ.succ.rev = i.succ.rev.castSucc := by
        ext; simp [Fin.rev]
      rw [hc, hs]

private lemma sum_prefix_drop_one {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (p₀ : Fin (n + 1) → ℝ) (L : ℕ) (P : (Fin (L + 1) → Fin (n + 1)) → Prop)
    [DecidablePred P] :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (L + 2) → Fin (n + 1) ↦
        P fun i : Fin (L + 1) ↦ v i.castSucc),
      p₀ (v 0) * prefixKernelProd n K (L + 1) v) =
    ∑ v ∈ Finset.univ.filter P, p₀ (v 0) * prefixKernelProd n K L v := by
  let snoc : (Fin (L + 1) → Fin (n + 1)) → Fin (n + 1) → (Fin (L + 2) → Fin (n + 1)) :=
    fun v₀ y ↦ Fin.snoc (α := fun _ ↦ Fin (n + 1)) v₀ y
  let e : (Fin (L + 1) → Fin (n + 1)) × Fin (n + 1) ≃ (Fin (L + 2) → Fin (n + 1)) :=
    { toFun := fun p ↦ snoc p.1 p.2
      invFun := fun v ↦ (Fin.init v, v (Fin.last (L + 1)))
      left_inv := fun p ↦ Prod.ext
        (funext fun i ↦ by simp [snoc, Fin.init]) (by simp [snoc])
      right_inv := Fin.snoc_init_self }
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner (v₀ : Fin (L + 1) → Fin (n + 1)) :
      (∑ y : Fin (n + 1),
        if P fun i : Fin (L + 1) ↦ e (v₀, y) i.castSucc then
          p₀ (e (v₀, y) 0) * prefixKernelProd n K (L + 1) (e (v₀, y))
        else 0) =
      if P v₀ then p₀ (v₀ 0) * prefixKernelProd n K L v₀ else 0 := by
    have hP (y : Fin (n + 1)) : (fun i : Fin (L + 1) ↦ e (v₀, y) i.castSucc) = v₀ :=
      funext fun i ↦ by simp [e, snoc]
    have h0 (y : Fin (n + 1)) : e (v₀, y) 0 = v₀ 0 := by
      change snoc v₀ y (0 : Fin (L + 1)).castSucc = _; simp [snoc]
    have hpr (y : Fin (n + 1)) :
        prefixKernelProd n K (L + 1) (e (v₀, y)) =
          prefixKernelProd n K L v₀ * weightChainKernel n K (v₀ (Fin.last L)).1 y.1 := by
      rw [prefixKernelProd, Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
      · simp only [e, Equiv.coe_fn_mk, snoc, Fin.succ_castSucc, Fin.snoc_castSucc]
      · simp only [e, Equiv.coe_fn_mk, snoc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    have hrew (y : Fin (n + 1)) :
        (if P fun i : Fin (L + 1) ↦ e (v₀, y) i.castSucc then
          p₀ (e (v₀, y) 0) * prefixKernelProd n K (L + 1) (e (v₀, y))
        else 0) =
        (if P v₀ then p₀ (v₀ 0) * prefixKernelProd n K L v₀ else 0) *
          weightChainKernel n K (v₀ (Fin.last L)).1 y.1 := by
      rw [hP, h0, hpr]; split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hrow : ∑ y : Fin (n + 1), weightChainKernel n K (v₀ (Fin.last L)).1 y.1 = 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_weightChainKernel hn hK (Nat.lt_succ_iff.mp (v₀ (Fin.last L)).2)
    rw [hrow, mul_one]
  simp_rw [hinner, ← Finset.sum_filter]

private lemma sum_prefix_tail_drop {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (p₀ : Fin (n + 1) → ℝ) :
    ∀ (d M : ℕ) (P : (Fin (M + 1) → Fin (n + 1)) → Prop) [DecidablePred P],
      (∑ v ∈ Finset.univ.filter (fun v : Fin (M + d + 1) → Fin (n + 1) ↦
          P fun i : Fin (M + 1) ↦ v ⟨i.1, by omega⟩),
        p₀ (v 0) * prefixKernelProd n K (M + d) v) =
      ∑ v ∈ Finset.univ.filter P, p₀ (v 0) * prefixKernelProd n K M v
  | 0, M, P, _ => Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  | d + 1, M, P, _ => by
    let P' : (Fin (M + d + 1) → Fin (n + 1)) → Prop :=
      fun w ↦ P fun i : Fin (M + 1) ↦ w ⟨i.1, by omega⟩
    have h1 := sum_prefix_drop_one hn hK p₀ (M + d) P'
    have hcast :
        (∑ v ∈ Finset.univ.filter (fun v : Fin (M + (d + 1) + 1) → Fin (n + 1) ↦
            P fun i : Fin (M + 1) ↦ v ⟨i.1, by omega⟩),
          p₀ (v 0) * prefixKernelProd n K (M + (d + 1)) v) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (M + d + 2) → Fin (n + 1) ↦
            P' fun i : Fin (M + d + 1) ↦ v i.castSucc),
          p₀ (v 0) * prefixKernelProd n K ((M + d) + 1) v :=
      Finset.sum_congr (by ext v; simp [P']) fun _ _ ↦ rfl
    rw [hcast, h1]
    exact sum_prefix_tail_drop hn hK p₀ d M P

private lemma sum_prefix_to_state {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (p₀ : Fin (n + 1) → ℝ) :
    ∀ (r : ℕ) (z : Fin (n + 1)),
      (∑ v ∈ Finset.univ.filter (fun v : Fin (r + 1) → Fin (n + 1) ↦ v (Fin.last r) = z),
        p₀ (v 0) * prefixKernelProd n K r v) =
      ∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 z.1
  | 0, z => by
    let v₀ : Fin 1 → Fin (n + 1) := fun _ ↦ z
    rw [Finset.sum_eq_single v₀]
    · simp only [prefixKernelProd, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        weightChainStepProb_zero]
      rw [Finset.sum_eq_single z]
      · simp [v₀]
      · intro x _ hx
        have hne : x.1 ≠ z.1 := fun h ↦ hx (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ z)).elim
    · intro v hv hne
      exfalso; apply hne; funext i
      fin_cases i; exact (Finset.mem_filter.mp hv).2
    · intro h; exfalso; apply h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  | r + 1, z => by
    let snoc : (Fin (r + 1) → Fin (n + 1)) → Fin (n + 1) → (Fin (r + 2) → Fin (n + 1)) :=
      fun v₀ y ↦ Fin.snoc (α := fun _ ↦ Fin (n + 1)) v₀ y
    let e : (Fin (r + 1) → Fin (n + 1)) × Fin (n + 1) ≃ (Fin (r + 2) → Fin (n + 1)) :=
      { toFun := fun p ↦ snoc p.1 p.2
        invFun := fun v ↦ (Fin.init v, v (Fin.last (r + 1)))
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by simp [snoc, Fin.init]) (by simp [snoc])
        right_inv := Fin.snoc_init_self }
    rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hcol (v₀ : Fin (r + 1) → Fin (n + 1)) :
        (∑ y : Fin (n + 1),
          if e (v₀, y) (Fin.last (r + 1)) = z then
            p₀ (e (v₀, y) 0) * prefixKernelProd n K (r + 1) (e (v₀, y))
          else 0) =
          p₀ (v₀ 0) * prefixKernelProd n K r v₀ *
            weightChainKernel n K (v₀ (Fin.last r)).1 z.1 := by
      rw [Finset.sum_eq_single z]
      · have h0 : e (v₀, z) 0 = v₀ 0 := by
          change snoc v₀ z (0 : Fin (r + 1)).castSucc = _; simp [snoc]
        have hpr : prefixKernelProd n K (r + 1) (e (v₀, z)) =
            prefixKernelProd n K r v₀ * weightChainKernel n K (v₀ (Fin.last r)).1 z.1 := by
          rw [prefixKernelProd, Fin.prod_univ_castSucc]
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
          · simp only [e, Equiv.coe_fn_mk, snoc, Fin.succ_castSucc, Fin.snoc_castSucc]
          · simp only [e, Equiv.coe_fn_mk, snoc, Fin.succ_last, Fin.snoc_castSucc,
              Fin.snoc_last]
        have hlast_z : e (v₀, z) (Fin.last (r + 1)) = z := by
          dsimp [e, snoc]; rw [Fin.snoc_last]
        simp only [hlast_z, ↓reduceIte, h0, hpr, mul_assoc]
      · intro y _ hy
        have hlast_y : e (v₀, y) (Fin.last (r + 1)) = y := by
          dsimp [e, snoc]; rw [Fin.snoc_last]
        simp [hlast_y, hy]
      · intro h; exact (h (Finset.mem_univ z)).elim
    simp_rw [hcol]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (r + 1) → Fin (n + 1)))
      (fun v₀ ↦ v₀ (Fin.last r))]
    have hstep (w : Fin (n + 1)) :
        (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (r + 1) → Fin (n + 1) ↦
            v₀ (Fin.last r) = w),
          p₀ (v₀ 0) * prefixKernelProd n K r v₀ * weightChainKernel n K (v₀ (Fin.last r)).1 z.1) =
          (∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 w.1) *
            weightChainKernel n K w.1 z.1 := by
      have hcon :
          (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (r + 1) → Fin (n + 1) ↦
              v₀ (Fin.last r) = w),
            p₀ (v₀ 0) * prefixKernelProd n K r v₀ *
              weightChainKernel n K (v₀ (Fin.last r)).1 z.1) =
          (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (r + 1) → Fin (n + 1) ↦
              v₀ (Fin.last r) = w),
            p₀ (v₀ 0) * prefixKernelProd n K r v₀) * weightChainKernel n K w.1 z.1 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v₀ hv₀ ↦ by rw [(Finset.mem_filter.mp hv₀).2]
      rw [hcon, sum_prefix_to_state p₀ r w]
    simp_rw [hstep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range
      (fun w ↦ weightChainStepProb n K r x.1 w * weightChainKernel n K w z.1),
      ← weightChainStepProb_succ]

private lemma sum_prefix_interval_confined_aux {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (p₀ : Fin (n + 1) → ℝ)
    (r a : ℕ) (ha : a ≤ n) :
    ∀ (h : ℕ) (z : Fin (n + 1)),
      (∑ v ∈ Finset.univ.filter (fun v : Fin (r + h + 1) → Fin (n + 1) ↦
          (v ⟨r, by omega⟩).1 = a ∧
          (∀ j : Fin (h + 1), a ≤ (v ⟨r + j.1, by omega⟩).1 ∧
            2 * (v ⟨r + j.1, by omega⟩).1 < n) ∧
          v (Fin.last (r + h)) = z),
        p₀ (v 0) * prefixKernelProd n K (r + h) v) =
      (∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 a) *
        confinedWeightProb n K a h a z.1
  | 0, z => by
    by_cases hcond : a = z.1 ∧ a ≤ z.1 ∧ 2 * z.1 < n
    · have ha_eq : z = ⟨a, Nat.lt_succ_of_le ha⟩ := Fin.ext hcond.1.symm
      subst ha_eq
      simp only [Nat.add_zero, confinedWeightProb_zero, le_rfl, hcond.2.2, and_self, ↓reduceIte,
        mul_one]
      rw [← sum_prefix_to_state p₀ r ⟨a, Nat.lt_succ_of_le ha⟩]
      refine Finset.sum_congr (by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hlast⟩; exact hlast
        · intro hlast
          refine ⟨by simpa [Fin.last] using congrArg Fin.val hlast, fun j ↦ ?_, hlast⟩
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          rw [hj0]
          have h0eq : (⟨r + (0 : Fin 1).1, by omega⟩ : Fin (r + 1)) = Fin.last r := rfl
          rw [h0eq, hlast]
          exact hcond.2)
        fun _ _ ↦ rfl
    · rw [confinedWeightProb_zero]
      have hfalse : ¬ (a ≤ a ∧ 2 * a < n ∧ a = z.1) := fun h ↦
        hcond ⟨h.2.2, h.2.2 ▸ h.1, h.2.2 ▸ h.2.1⟩
      simp only [hfalse, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exfalso; apply hcond
      obtain ⟨hvr, h0, hlast⟩ := (Finset.mem_filter.mp hv).2
      have hv0 := h0 0
      have hlast_eq : (v ⟨r, by omega⟩).1 = z.1 := by simpa [Fin.last] using congrArg Fin.val hlast
      exact ⟨hvr.symm.trans hlast_eq, hlast_eq ▸ hv0.1, hlast_eq ▸ hv0.2⟩
  | h + 1, z => by
    by_cases hz : a ≤ z.1 ∧ 2 * z.1 < n
    · simp only [confinedWeightProb_succ, hz, and_self, ↓reduceIte]
      let snoc :
          (Fin (r + h + 1) → Fin (n + 1)) → Fin (n + 1) → (Fin (r + h + 2) → Fin (n + 1)) :=
        fun v₀ y ↦ Fin.snoc (α := fun _ ↦ Fin (n + 1)) v₀ y
      have hlast_eq : (Fin.last (r + (h + 1)) : Fin (r + h + 2)) = Fin.last (r + h + 1) := rfl
      let e : (Fin (r + h + 1) → Fin (n + 1)) × Fin (n + 1) ≃
          (Fin (r + (h + 1) + 1) → Fin (n + 1)) :=
        { toFun := fun p ↦ snoc p.1 p.2
          invFun := fun v ↦ (Fin.init v, v (Fin.last (r + (h + 1))))
          left_inv := fun p ↦ Prod.ext
            (funext fun i ↦ by simp [snoc, Fin.init])
            (by dsimp [snoc]; rw [hlast_eq, Fin.snoc_last])
          right_inv := Fin.snoc_init_self }
      rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hcol (v₀ : Fin (r + h + 1) → Fin (n + 1)) :
          (∑ y : Fin (n + 1),
            if (e (v₀, y) ⟨r, by omega⟩).1 = a ∧
                (∀ j : Fin (h + 2), a ≤ (e (v₀, y) ⟨r + j.1, by omega⟩).1 ∧
                  2 * (e (v₀, y) ⟨r + j.1, by omega⟩).1 < n) ∧
                e (v₀, y) (Fin.last (r + (h + 1))) = z then
              p₀ (e (v₀, y) 0) * prefixKernelProd n K (r + (h + 1)) (e (v₀, y))
            else 0) =
            if (v₀ ⟨r, by omega⟩).1 = a ∧
                (∀ j : Fin (h + 1), a ≤ (v₀ ⟨r + j.1, by omega⟩).1 ∧
                  2 * (v₀ ⟨r + j.1, by omega⟩).1 < n) then
              p₀ (v₀ 0) * prefixKernelProd n K (r + h) v₀ *
                weightChainKernel n K (v₀ (Fin.last (r + h))).1 z.1
            else 0 := by
        rw [Finset.sum_eq_single z]
        · have hvr : (snoc v₀ z ⟨r, by omega⟩).1 = (v₀ ⟨r, by omega⟩).1 := by
            dsimp only [snoc]
            rw [show (⟨r, by omega⟩ : Fin (r + h + 2)) =
              (⟨r, by omega⟩ : Fin (r + h + 1)).castSucc from rfl, Fin.snoc_castSucc]
          have hall : (∀ j : Fin (h + 2),
                a ≤ (snoc v₀ z ⟨r + j.1, by omega⟩).1 ∧
                  2 * (snoc v₀ z ⟨r + j.1, by omega⟩).1 < n) ↔
              ∀ j : Fin (h + 1),
                a ≤ (v₀ ⟨r + j.1, by omega⟩).1 ∧ 2 * (v₀ ⟨r + j.1, by omega⟩).1 < n := by
            constructor
            · intro H j
              have Hj := H j.castSucc
              have hs_j : snoc v₀ z ⟨r + j.castSucc.1, by omega⟩ = v₀ ⟨r + j.1, by omega⟩ := by
                dsimp only [snoc]
                rw [show (⟨r + j.castSucc.1, by omega⟩ : Fin (r + h + 2)) =
                  (⟨r + j.1, by omega⟩ : Fin (r + h + 1)).castSucc from rfl, Fin.snoc_castSucc]
              rwa [hs_j] at Hj
            · intro H j
              refine Fin.lastCases ?_ (fun j' ↦ ?_) j
              · have hslast : snoc v₀ z ⟨r + (Fin.last (h + 1)).1, by omega⟩ = z := by
                  dsimp only [snoc]
                  rw [show (⟨r + (Fin.last (h + 1)).1, by omega⟩ : Fin (r + h + 2)) =
                    Fin.last (r + h + 1) from by ext; simp [Fin.last]; omega, Fin.snoc_last]
                rw [hslast]; exact hz
              · have hs_j : snoc v₀ z ⟨r + j'.castSucc.1, by omega⟩ = v₀ ⟨r + j'.1, by omega⟩ := by
                  dsimp only [snoc]
                  rw [show (⟨r + j'.castSucc.1, by omega⟩ : Fin (r + h + 2)) =
                    (⟨r + j'.1, by omega⟩ : Fin (r + h + 1)).castSucc from rfl, Fin.snoc_castSucc]
                rw [hs_j]; exact H j'
          have h0 : snoc v₀ z 0 = v₀ 0 := by
            dsimp only [snoc]
            rw [show (0 : Fin (r + h + 2)) = (0 : Fin (r + h + 1)).castSucc from rfl,
              Fin.snoc_castSucc]
          have hpr : prefixKernelProd n K (r + (h + 1)) (snoc v₀ z) =
              prefixKernelProd n K (r + h) v₀ *
                weightChainKernel n K (v₀ (Fin.last (r + h))).1 z.1 := by
            rw [prefixKernelProd]
            change (∏ i : Fin ((r + h) + 1),
                weightChainKernel n K (snoc v₀ z i.castSucc).1 (snoc v₀ z i.succ).1) = _
            rw [Fin.prod_univ_castSucc]
            refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
            · dsimp only [snoc]
              rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            · dsimp only [snoc]
              rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
          have he_eq : e (v₀, z) = snoc v₀ z := rfl
          have he_last_z : snoc v₀ z (Fin.last (r + (h + 1))) = z := by
            dsimp [snoc]; rw [hlast_eq, Fin.snoc_last]
          simp only [he_eq, hvr, hall, h0, hpr, he_last_z, and_true, mul_assoc]
        · intro y _ hy
          have he_last_y : e (v₀, y) (Fin.last (r + (h + 1))) = y := by
            dsimp [e, snoc]; rw [hlast_eq, Fin.snoc_last]
          simp [he_last_y, hy]
        · intro hnot; exact (hnot (Finset.mem_univ z)).elim
      simp_rw [hcol]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (r + h + 1) → Fin (n + 1)))
        (fun v₀ ↦ v₀ (Fin.last (r + h)))]
      have hfib (w : Fin (n + 1)) :
          (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (r + h + 1) → Fin (n + 1) ↦
              v₀ (Fin.last (r + h)) = w),
            if (v₀ ⟨r, by omega⟩).1 = a ∧
                ∀ j : Fin (h + 1), a ≤ (v₀ ⟨r + j.1, by omega⟩).1 ∧
                  2 * (v₀ ⟨r + j.1, by omega⟩).1 < n then
              p₀ (v₀ 0) * prefixKernelProd n K (r + h) v₀ *
                weightChainKernel n K (v₀ (Fin.last (r + h))).1 z.1
            else 0) =
            ((∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 a) *
              confinedWeightProb n K a h a w.1) * weightChainKernel n K w.1 z.1 := by
        rw [← sum_prefix_interval_confined_aux p₀ r a ha h w, Finset.sum_mul, Finset.sum_filter,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        by_cases hlast : v₀ (Fin.last (r + h)) = w <;>
          by_cases hgood : (v₀ ⟨r, by omega⟩).1 = a ∧
            ∀ j : Fin (h + 1), a ≤ (v₀ ⟨r + j.1, by omega⟩).1 ∧
              2 * (v₀ ⟨r + j.1, by omega⟩).1 < n
        · simp [hlast, hgood]
        · simp [hlast, hgood]
        · simp [hlast]
        · simp [hlast]
      simp_rw [hfib, mul_assoc, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun w ↦ confinedWeightProb n K a h a w * weightChainKernel n K w z.1)]
    · simp only [confinedWeightProb_succ, hz, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exfalso; apply hz
      have hlast := (Finset.mem_filter.mp hv).2.2.1 ⟨h + 1, by omega⟩
      have hlast_eq : v ⟨r + (h + 1), by omega⟩ = z := by
        simpa [Fin.last] using (Finset.mem_filter.mp hv).2.2.2
      rwa [hlast_eq] at hlast

private lemma sum_prefix_interval_confined {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (p₀ : Fin (n + 1) → ℝ) {r h L a : ℕ} (hrL : r + h ≤ L) (ha : a ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (L + 1) → Fin (n + 1) ↦
        (v ⟨r, by omega⟩).1 = a ∧
        ∀ j : Fin (h + 1), a ≤ (v ⟨r + j.1, by omega⟩).1 ∧
          2 * (v ⟨r + j.1, by omega⟩).1 < n),
      p₀ (v 0) * prefixKernelProd n K L v) =
      (∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 a) *
        ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrL
  let P : (Fin (r + h + 1) → Fin (n + 1)) → Prop := fun v ↦
    (v ⟨r, by omega⟩).1 = a ∧
      ∀ j : Fin (h + 1), a ≤ (v ⟨r + j.1, by omega⟩).1 ∧
        2 * (v ⟨r + j.1, by omega⟩).1 < n
  have hdrop := sum_prefix_tail_drop hn hK p₀ d (r + h) P
  have heq_len :
      (∑ v ∈ Finset.univ.filter (fun v : Fin ((r + h) + d + 1) → Fin (n + 1) ↦
          (v ⟨r, by omega⟩).1 = a ∧
          ∀ j : Fin (h + 1), a ≤ (v ⟨r + j.1, by omega⟩).1 ∧
            2 * (v ⟨r + j.1, by omega⟩).1 < n),
        p₀ (v 0) * prefixKernelProd n K ((r + h) + d) v) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin ((r + h) + d + 1) → Fin (n + 1) ↦
          P fun i : Fin (r + h + 1) ↦ v ⟨i.1, by omega⟩),
        p₀ (v 0) * prefixKernelProd n K ((r + h) + d) v := rfl
  rw [heq_len, hdrop]
  rw [← Finset.sum_fiberwise (Finset.univ.filter P) (fun v ↦ v (Fin.last (r + h)))]
  have hfib (z : Fin (n + 1)) :
      (∑ v ∈ (Finset.univ.filter P).filter (fun v ↦ v (Fin.last (r + h)) = z),
        p₀ (v 0) * prefixKernelProd n K (r + h) v) =
        (∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K r x.1 a) *
          confinedWeightProb n K a h a z.1 := by
    have hfilt : (Finset.univ.filter P).filter (fun v ↦ v (Fin.last (r + h)) = z) =
        Finset.univ.filter (fun v : Fin (r + h + 1) → Fin (n + 1) ↦
          (v ⟨r, by omega⟩).1 = a ∧
          (∀ j : Fin (h + 1), a ≤ (v ⟨r + j.1, by omega⟩).1 ∧
            2 * (v ⟨r + j.1, by omega⟩).1 < n) ∧
          v (Fin.last (r + h)) = z) := by
      ext v; simp [P, and_assoc]
    rw [hfilt, sum_prefix_interval_confined_aux p₀ r a ha h z]
  simp_rw [hfib, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]

/-! ### 3. Main Theorem: Proposition 3.1 -/

private lemma weightChainStepProb_sum_range {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) : ∀ w ≤ n, ∑ ℓ ∈ Finset.range (n + 1), weightChainStepProb n K t w ℓ = 1 := by
  induction t with
  | zero =>
    intro w hw
    simp [weightChainStepProb_zero, Finset.mem_range.mpr (Nat.lt_succ_of_le hw)]
  | succ t ih =>
    intro w hw
    simp_rw [weightChainStepProb_succ]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ Finset.range (n + 1),
        (∑ ℓ ∈ Finset.range (n + 1), weightChainStepProb n K t w u * weightChainKernel n K u ℓ) =
          weightChainStepProb n K t w u := fun u hu ↦ by
      rw [← Finset.mul_sum,
        sum_weightChainKernel hn hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)), mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact ih w hw

private lemma weightChainStepProb_le_one {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) {w ℓ : ℕ} (hw : w ≤ n) (hℓ : ℓ ≤ n) :
    weightChainStepProb n K t w ℓ ≤ 1 := by
  rw [← weightChainStepProb_sum_range hn hK t w hw]
  exact Finset.single_le_sum (fun u _ ↦ weightChainStepProb_nonneg hK t w u)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ))

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma prop_hitting_from_below_zero {n : ℕ} (hn : Even n) (hn8 : 8 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m : ℝ} (hm : 0 < m) {h : ℕ}
    (h2h : 2 * h + 1 ≤ n)
    (hesc : ∀ a : ℕ, 1 ≤ a → 2 * a < n →
      ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u ≤
        (n : ℝ) ^ (-(m + 5) * (a : ℝ)))
    (w₀ : Fin (n + 1)) (hw₀ : 1 ≤ w₀.1) :
    weightChainHittingTailProb hn hK w₀ (highWeightSet n) (2 * h) ≤
      ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)) := by
  have hw₀_le : w₀.1 ≤ n := Nat.lt_succ_iff.mp w₀.2
  have hpi_w₀_pos : 0 < weightStatDist n w₀.1 := by
    rw [weightStatDist_def]
    simp only [hw₀, hw₀_le, and_self, ↓reduceIte]
    have h4n : 0 < (4 : ℝ) ^ n - 1 := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hch : (0 : ℝ) < (n.choose w₀.1 : ℝ) := by exact_mod_cast Nat.choose_pos hw₀_le
    positivity
  have hpi_ratio (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
      weightStatDist n a / weightStatDist n w₀.1 =
        ((3 : ℝ) ^ a * (n.choose a : ℝ)) / ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ)) := by
    rw [weightStatDist_def, weightStatDist_def]
    simp only [ha1, han, hw₀, hw₀_le, and_self, ↓reduceIte]
    have h4n : (4 : ℝ) ^ n - 1 ≠ 0 := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    field_simp [h4n]
  have hS_eq : highWeightSet n = {u : Fin (n + 1) | n ≤ 2 * u.1} := rfl
  rw [hS_eq, weightChainHittingTailProb_eq_sum_prefix hn hK w₀ (fun u : Fin (n + 1) ↦ n ≤ 2 * u.1)
    (2 * h)]
  by_cases hw_hi : n ≤ 2 * w₀.1
  · have hzero :
        (∑ v ∈ Finset.univ.filter (fun v : Fin (2 * h + 1) → Fin (n + 1) ↦
            v 0 = w₀ ∧ ∀ i : Fin (2 * h + 1), ¬ n ≤ 2 * (v i).1),
          prefixKernelProd n K (2 * h) v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exfalso
      obtain ⟨hv0, hnot⟩ := (Finset.mem_filter.mp hv).2
      have hmem := hnot 0
      rw [hv0] at hmem
      exact hmem hw_hi
    rw [hzero]
    have hch : (0 : ℝ) ≤ (n.choose w₀.1 : ℝ) := by positivity
    positivity
  · rw [not_le] at hw_hi
    let F_all : Finset (Fin (2 * h + 1) → Fin (n + 1)) :=
      Finset.univ.filter fun v : Fin (2 * h + 1) → Fin (n + 1) ↦
        v 0 = w₀ ∧ ∀ i : Fin (2 * h + 1), ¬ n ≤ 2 * (v i).1
    let F_good : Finset (Fin (2 * h + 1) → Fin (n + 1)) :=
      Finset.univ.filter fun v : Fin (2 * h + 1) → Fin (n + 1) ↦
        v 0 = w₀ ∧ ∀ i : Fin (2 * h + 1), 1 ≤ (v i).1 ∧ 2 * (v i).1 < n
    have hF_sub : F_good ⊆ F_all := by
      intro v hv
      dsimp [F_good] at hv
      dsimp [F_all]
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, hv.2.1, fun i ↦ not_le.mpr (hv.2.2 i).2⟩
    have hF_zero : ∀ v ∈ F_all, v ∉ F_good → prefixKernelProd n K (2 * h) v = 0 := by
      intro v hv hnot
      dsimp [F_all] at hv
      dsimp [F_good] at hnot
      rw [Finset.mem_filter] at hv hnot
      by_contra hne
      have h1 := one_le_of_prefixKernelProd_ne_zero hn hK (hv.2.1 ▸ hw₀) hne
      apply hnot
      refine ⟨Finset.mem_univ _, hv.2.1, fun i ↦ ⟨h1 i, not_le.mp (hv.2.2 i)⟩⟩
    have hF_eq : ∑ v ∈ F_all, prefixKernelProd n K (2 * h) v =
        ∑ v ∈ F_good, prefixKernelProd n K (2 * h) v :=
      (Finset.sum_subset hF_sub hF_zero).symm
    let B (a : ℕ) (s : Fin (2 * h + 1)) : Finset (Fin (2 * h + 1) → Fin (n + 1)) :=
      Finset.univ.filter fun v : Fin (2 * h + 1) → Fin (n + 1) ↦
        v 0 = w₀ ∧ (v s).1 = a ∧ ∀ i : Fin (2 * h + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n
    have hcover : F_good ⊆
        (Finset.Icc 1 (n / 2 - 1)).biUnion fun a ↦
          (Finset.univ : Finset (Fin (2 * h + 1))).biUnion (B a) := by
      intro v hv
      dsimp [F_good] at hv
      rw [Finset.mem_filter] at hv
      obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image
        (Finset.univ : Finset (Fin (2 * h + 1))) (fun i ↦ (v i).1) ⟨0, Finset.mem_univ 0⟩
      have hs_good := hv.2.2 s
      have ha_mem : (v s).1 ∈ Finset.Icc 1 (n / 2 - 1) := by
        rw [Finset.mem_Icc]
        obtain ⟨k, hk⟩ := hn
        omega
      refine Finset.mem_biUnion.mpr ⟨(v s).1, ha_mem, Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1, rfl, fun i ↦
          ⟨hs_min i (Finset.mem_univ _), (hv.2.2 i).2⟩⟩⟩⟩
    have hB_bound (a : ℕ) (ha : a ∈ Finset.Icc 1 (n / 2 - 1)) (s : Fin (2 * h + 1)) :
        ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v ≤
          (weightStatDist n a / weightStatDist n w₀.1) *
            ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u := by
      rw [Finset.mem_Icc] at ha
      have h2a : 2 * a < n := by obtain ⟨k, hk⟩ := hn; omega
      have han : a ≤ n := by omega
      by_cases hs : s.1 ≤ h
      · let p₀ : Fin (n + 1) → ℝ := fun x ↦ if x = w₀ then 1 else 0
        let F_int := Finset.univ.filter fun v : Fin (2 * h + 1) → Fin (n + 1) ↦
          (v ⟨s.1, by omega⟩).1 = a ∧
          ∀ j : Fin (h + 1), a ≤ (v ⟨s.1 + j.1, by omega⟩).1 ∧
            2 * (v ⟨s.1 + j.1, by omega⟩).1 < n
        have hB_sub : B a s ⊆ F_int := by
          intro v hv
          dsimp [B] at hv
          dsimp [F_int]
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, hv.2.2.1, fun j ↦ hv.2.2.2 ⟨s.1 + j.1, by omega⟩⟩
        have hsum_eq1 :
            ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v =
              ∑ v ∈ B a s, p₀ (v 0) * prefixKernelProd n K (2 * h) v := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv0 := (Finset.mem_filter.mp hv).2.1
          simp [p₀, hv0]
        have hsum_le1 :
            ∑ v ∈ B a s, p₀ (v 0) * prefixKernelProd n K (2 * h) v ≤
              ∑ v ∈ F_int, p₀ (v 0) * prefixKernelProd n K (2 * h) v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun v _ _ ↦ ?_
          refine mul_nonneg ?_ (prefixKernelProd_nonneg hK v)
          dsimp [p₀]; split_ifs <;> norm_num
        have hconf := sum_prefix_interval_confined hn hK p₀ (r := s.1) (h := h) (L := 2 * h)
          (a := a) (by omega) han
        have hp₀_sum :
            (∑ x : Fin (n + 1), p₀ x * weightChainStepProb n K s.1 x.1 a) =
              weightChainStepProb n K s.1 w₀.1 a := by
          rw [Finset.sum_eq_single w₀]
          · simp [p₀]
          · intro x _ hx; simp [p₀, hx]
          · intro hnot; exact (hnot (Finset.mem_univ w₀)).elim
        have hdb := weightStatDist_mul_weightChainStepProb_comm hn hK s.1 w₀.1 a
        have hstep_le : weightChainStepProb n K s.1 a w₀.1 ≤ 1 :=
          weightChainStepProb_le_one hn hK s.1 han hw₀_le
        have hpi_a_nonneg : 0 ≤ weightStatDist n a := weightStatDist_nonneg n a
        have hprob_le :
            weightChainStepProb n K s.1 w₀.1 a ≤ weightStatDist n a / weightStatDist n w₀.1 := by
          rw [le_div_iff₀ hpi_w₀_pos, mul_comm, hdb]
          exact mul_le_of_le_one_right hpi_a_nonneg hstep_le
        have hsum_conf_nonneg :
            0 ≤ ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u :=
          Finset.sum_nonneg fun u _ ↦ confinedWeightProb_nonneg hK a h a u
        calc
          ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v
              = ∑ v ∈ B a s, p₀ (v 0) * prefixKernelProd n K (2 * h) v := hsum_eq1
          _ ≤ ∑ v ∈ F_int, p₀ (v 0) * prefixKernelProd n K (2 * h) v := hsum_le1
          _ = weightChainStepProb n K s.1 w₀.1 a *
                ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u := by
              rw [hconf, hp₀_sum]
          _ ≤ (weightStatDist n a / weightStatDist n w₀.1) *
                ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u :=
              mul_le_mul_of_nonneg_right hprob_le hsum_conf_nonneg
      · rw [not_le] at hs
        let r : ℕ := 2 * h - s.1
        have hr_le : r + h ≤ 2 * h := by dsimp [r]; omega
        let revEquiv : (Fin (2 * h + 1) → Fin (n + 1)) ≃ (Fin (2 * h + 1) → Fin (n + 1)) :=
          { toFun := Kernel.revPrefix (2 * h)
            invFun := Kernel.revPrefix (2 * h)
            left_inv := Kernel.revPrefix_revPrefix (2 * h)
            right_inv := Kernel.revPrefix_revPrefix (2 * h) }
        let F_int := Finset.univ.filter fun w : Fin (2 * h + 1) → Fin (n + 1) ↦
          (w ⟨r, by omega⟩).1 = a ∧
          ∀ j : Fin (h + 1), a ≤ (w ⟨r + j.1, by omega⟩).1 ∧
            2 * (w ⟨r + j.1, by omega⟩).1 < n
        have himg_sub : (B a s).map revEquiv.toEmbedding ⊆ F_int := by
          intro w hw
          rw [Finset.mem_map] at hw
          rcases hw with ⟨v, hv, hvw⟩
          have hrev_eq : Kernel.revPrefix (2 * h) v = w := hvw
          dsimp [B] at hv
          dsimp [F_int]
          rw [Finset.mem_filter] at hv ⊢
          have hrev_r : (⟨r, by omega⟩ : Fin (2 * h + 1)).rev = s := by
            ext; simp only [Fin.val_rev, r]; omega
          have hwr : (w ⟨r, by omega⟩).1 = a := by
            have h1 := congrArg Fin.val (congrFun hrev_eq ⟨r, by omega⟩)
            rw [Kernel.revPrefix_apply, hrev_r] at h1
            rw [← h1]
            exact hv.2.2.1
          refine ⟨Finset.mem_univ _, hwr, fun j ↦ ?_⟩
          have hj_idx : (⟨r + j.1, by omega⟩ : Fin (2 * h + 1)).rev = ⟨s.1 - j.1, by omega⟩ := by
            ext; simp only [Fin.val_rev, r]; omega
          have h1 := congrArg Fin.val (congrFun hrev_eq ⟨r + j.1, by omega⟩)
          rw [Kernel.revPrefix_apply, hj_idx] at h1
          rw [← h1]
          exact hv.2.2.2 ⟨s.1 - j.1, by omega⟩
        have hmul_lhs :
            weightStatDist n w₀.1 * ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v =
              ∑ v ∈ B a s, weightStatDist n (v (Fin.last (2 * h))).1 *
                prefixKernelProd n K (2 * h) (Kernel.revPrefix (2 * h) v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [← (Finset.mem_filter.mp hv).2.1]
          exact prefixKernelProd_revPrefix hn hK (2 * h) v
        have hrev_last (v : Fin (2 * h + 1) → Fin (n + 1)) :
            v (Fin.last (2 * h)) = Kernel.revPrefix (2 * h) v 0 := by
          rw [Kernel.revPrefix_apply]
          congr 1
        have hsum_map :
            ∑ v ∈ B a s, weightStatDist n (v (Fin.last (2 * h))).1 *
                prefixKernelProd n K (2 * h) (Kernel.revPrefix (2 * h) v) =
              ∑ w ∈ (B a s).map revEquiv.toEmbedding,
                weightStatDist n (w 0).1 * prefixKernelProd n K (2 * h) w := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hrev_last v]
          rfl
        have hsum_le2 :
            ∑ w ∈ (B a s).map revEquiv.toEmbedding,
                weightStatDist n (w 0).1 * prefixKernelProd n K (2 * h) w ≤
              ∑ w ∈ F_int, weightStatDist n (w 0).1 * prefixKernelProd n K (2 * h) w :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun w _ _ ↦
            mul_nonneg (weightStatDist_nonneg n (w 0).1) (prefixKernelProd_nonneg hK w)
        have hconf := sum_prefix_interval_confined hn hK
          (fun x : Fin (n + 1) ↦ weightStatDist n x.1) (r := r) (h := h) (L := 2 * h)
          (a := a) hr_le han
        have hstat_sum :
            (∑ x : Fin (n + 1), weightStatDist n x.1 * weightChainStepProb n K r x.1 a) =
              weightStatDist n a := by
          rw [Fin.sum_univ_eq_sum_range
            (fun x ↦ weightStatDist n x * weightChainStepProb n K r x a)]
          have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hrange, Finset.sum_insert (by simp), weightStatDist_zero, zero_mul, zero_add]
          exact sum_weightStatDist_mul_weightChainStepProb hn hK r a
        have hmul_le :
            weightStatDist n w₀.1 * ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v ≤
              weightStatDist n a *
                ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u := by
          calc
            weightStatDist n w₀.1 * ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v
                = ∑ w ∈ (B a s).map revEquiv.toEmbedding,
                    weightStatDist n (w 0).1 * prefixKernelProd n K (2 * h) w :=
                  hmul_lhs.trans hsum_map
            _ ≤ ∑ w ∈ F_int, weightStatDist n (w 0).1 * prefixKernelProd n K (2 * h) w :=
                hsum_le2
            _ = weightStatDist n a *
                  ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u := by
                rw [hconf, hstat_sum]
        rw [div_mul_eq_mul_div, le_div_iff₀' hpi_w₀_pos]
        exact hmul_le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnr : (0 : ℝ) < n := by positivity
    have hterm_a (a : ℕ) (ha : a ∈ Finset.Icc 1 (n / 2 - 1)) :
        ∑ s : Fin (2 * h + 1), ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v ≤
          ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2)) := by
      have ha' := Finset.mem_Icc.mp ha
      have ha1 : 1 ≤ a := ha'.1
      have h2a : 2 * a < n := by obtain ⟨k, hk⟩ := hn; omega
      have han : a ≤ n := by omega
      have hesc_a := hesc a ha1 h2a
      have hpi_nonneg : 0 ≤ weightStatDist n a / weightStatDist n w₀.1 :=
        div_nonneg (weightStatDist_nonneg n a) hpi_w₀_pos.le
      have h3n_le : (3 : ℝ) ^ a * (n.choose a : ℝ) ≤ (n : ℝ) ^ (2 * a) := by
        have h3n : (3 : ℝ) ^ a ≤ (n : ℝ) ^ a :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)) a
        have hchn : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow n a
        calc
          (3 : ℝ) ^ a * (n.choose a : ℝ) ≤ (n : ℝ) ^ a * (n : ℝ) ^ a :=
            mul_le_mul h3n hchn (by positivity) (by positivity)
          _ = (n : ℝ) ^ (2 * a) := by rw [← pow_add, two_mul]
      have hpow_le :
          (n : ℝ) ^ (2 * a) * (n : ℝ) ^ (-(m + 5) * (a : ℝ)) ≤ (n : ℝ) ^ (-(m + 3)) := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * a), ← Real.rpow_add hnr]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have har : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have h2a_r : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
        rw [h2a_r]
        nlinarith
      have hch_w₀_nonneg : 0 ≤ ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ := by positivity
      have hs_each (s : Fin (2 * h + 1)) :
          ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v ≤
            ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 3)) := by
        refine (hB_bound a ha s).trans ?_
        refine (mul_le_mul_of_nonneg_left hesc_a hpi_nonneg).trans ?_
        have hrew :
            (weightStatDist n a / weightStatDist n w₀.1) * (n : ℝ) ^ (-(m + 5) * (a : ℝ)) =
              ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
                ((3 : ℝ) ^ a * (n.choose a : ℝ) * (n : ℝ) ^ (-(m + 5) * (a : ℝ))) := by
          rw [hpi_ratio a ha1 han]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hch_w₀_nonneg
        exact (mul_le_mul_of_nonneg_right h3n_le (Real.rpow_nonneg hnr.le _)).trans hpow_le
      have hs_sum :
          ∑ s : Fin (2 * h + 1), ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v ≤
            (2 * h + 1 : ℕ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
              (n : ℝ) ^ (-(m + 3))) := by
        refine (Finset.sum_le_sum fun s _ ↦ hs_each s).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine hs_sum.trans ?_
      have h2hr : ((2 * h + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2h
      have hmul_n :
          ((2 * h + 1 : ℕ) : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
              (n : ℝ) ^ (-(m + 3))) ≤
            ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * ((n : ℝ) * (n : ℝ) ^ (-(m + 3))) := by
        calc
          ((2 * h + 1 : ℕ) : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
                (n : ℝ) ^ (-(m + 3)))
              ≤ (n : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
                  (n : ℝ) ^ (-(m + 3))) :=
                mul_le_mul_of_nonneg_right h2hr
                  (mul_nonneg hch_w₀_nonneg (Real.rpow_nonneg hnr.le _))
          _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ *
                ((n : ℝ) * (n : ℝ) ^ (-(m + 3))) := by ring
      refine hmul_n.trans_eq ?_
      congr 1
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnr]
      congr 1
      ring
    have hsum_good :
        ∑ v ∈ F_good, prefixKernelProd n K (2 * h) v ≤
          ∑ a ∈ Finset.Icc 1 (n / 2 - 1), ∑ s : Fin (2 * h + 1),
            ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v := by
      calc
        ∑ v ∈ F_good, prefixKernelProd n K (2 * h) v
            ≤ ∑ v ∈ (Finset.Icc 1 (n / 2 - 1)).biUnion (fun a ↦
                (Finset.univ : Finset (Fin (2 * h + 1))).biUnion (B a)),
                prefixKernelProd n K (2 * h) v :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover fun v _ _ ↦ prefixKernelProd_nonneg hK v
        _ ≤ ∑ a ∈ Finset.Icc 1 (n / 2 - 1),
              ∑ v ∈ (Finset.univ : Finset (Fin (2 * h + 1))).biUnion (B a),
                prefixKernelProd n K (2 * h) v :=
            sum_biUnion_le_sum (Finset.Icc 1 (n / 2 - 1))
              (fun a ↦ (Finset.univ : Finset (Fin (2 * h + 1))).biUnion (B a))
              (fun v ↦ prefixKernelProd_nonneg hK v)
        _ ≤ ∑ a ∈ Finset.Icc 1 (n / 2 - 1), ∑ s : Fin (2 * h + 1),
              ∑ v ∈ B a s, prefixKernelProd n K (2 * h) v :=
            Finset.sum_le_sum fun a _ ↦
              sum_biUnion_le_sum Finset.univ (B a) (fun v ↦ prefixKernelProd_nonneg hK v)
    rw [hF_eq]
    refine hsum_good.trans ((Finset.sum_le_sum hterm_a).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard_le : ((n / 2 - 1 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : n / 2 - 1 + 1 - 1 ≤ n)
    have hch_w₀_nonneg : 0 ≤ ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ := by positivity
    calc
      ((n / 2 - 1 + 1 - 1 : ℕ) : ℝ) *
            (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2)))
          ≤ (n : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2))) :=
            mul_le_mul_of_nonneg_right hcard_le
              (mul_nonneg hch_w₀_nonneg (Real.rpow_nonneg hnr.le _))
      _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * ((n : ℝ) * (n : ℝ) ^ (-(m + 2))) := by ring
      _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)) := by
            congr 1
            nth_rw 1 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hnr]
            congr 1
            ring

/-- **Proposition 3.1 (Logarithmic hitting time to high weight,
lines 914–965)**: for any reversible two-bit kernel $K$ and any $m > 0$, there exist constants
$c > 0$ and $N \in \mathbb{N}$ depending only on $m$ and $K$ such that for every even $n \ge N$,
every start time $t \ge 0$, every $1 \le w_0 \le n$, and every $T \ge c \log n$,
$\Pr_{w_0}[T_{\mathrm{hit}}^{\ge t}([n / 2, n]) > T] \le (3^{w_0} \binom{n}{w_0})^{-1} n^{-m}$. -/
theorem weightChainHittingTail_highWeight_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m : ℝ} (hm : 0 < m) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ (w₀ : Fin (n + 1)) (t T : ℕ),
        1 ≤ w₀.1 → c * Real.log n ≤ (T : ℝ) →
        weightChainHittingTailFromProb hn hK w₀ (highWeightSet n) t T ≤
          ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-m) := by
  obtain ⟨c₀, hc₀, hesc⟩ := weightChainHittingTail_escape_le hK (by linarith : 0 < m + 5)
  let c : ℝ := 2 * c₀ + 2
  have hc : 0 < c := by dsimp [c]; linarith
  let N : ℕ := max 8 (Nat.ceil (2 * c * max 0 (Real.log (2 * c))) + 1)
  refine ⟨c, hc, N, fun {n} hn hnN w₀ t T hw₀ hT ↦ ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hnN
  have hnr : (0 : ℝ) < n := by positivity
  have hlog8 : 2 < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hexp : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hlogn_gt2 : 2 < Real.log n := hlog8.trans_le (Real.log_le_log (by norm_num)
    (by exact_mod_cast hn8))
  let h : ℕ := Nat.ceil (c₀ * Real.log n)
  have hh_ge : c₀ * Real.log n ≤ (h : ℝ) := Nat.le_ceil _
  have hh_lt : (h : ℝ) < c₀ * Real.log n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc₀.le (by linarith))
  have h2h_le_c : ((2 * h + 1 : ℕ) : ℝ) ≤ c * Real.log n := by
    dsimp [c]
    push_cast
    nlinarith
  have hc_log_le_n : c * Real.log n ≤ (n : ℝ) := by
    have hdiv_pos : 0 < (n : ℝ) / (2 * c) := by positivity
    have hlog_sub := Real.log_le_sub_one_of_pos hdiv_pos
    have hlog_split : Real.log (n : ℝ) = Real.log ((n : ℝ) / (2 * c)) + Real.log (2 * c) := by
      rw [← Real.log_mul hdiv_pos.ne' (by positivity), div_mul_cancel₀ _ (by positivity)]
    have hN2 : 2 * c * max 0 (Real.log (2 * c)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right 8 _).trans hnN))
    have hstep1 : c * Real.log (n : ℝ) ≤ c * ((n : ℝ) / (2 * c) - 1 + Real.log (2 * c)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have hstep2 : c * ((n : ℝ) / (2 * c) - 1 + Real.log (2 * c)) =
        (n : ℝ) / 2 + c * Real.log (2 * c) - c := by
      field_simp [hc.ne']; ring
    have hstep3 : c * Real.log (2 * c) ≤ (n : ℝ) / 2 := by
      have hmax : Real.log (2 * c) ≤ max 0 (Real.log (2 * c)) := le_max_right _ _
      nlinarith
    linarith
  have h2h_le_n : 2 * h + 1 ≤ n := by exact_mod_cast h2h_le_c.trans hc_log_le_n
  have h2h_le_T : 2 * h ≤ T := by
    exact_mod_cast (show ((2 * h : ℕ) : ℝ) ≤ (T : ℝ) by
      have h1 : ((2 * h : ℕ) : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (2 * h)
      exact h1.trans (h2h_le_c.trans hT))
  have hesc_h : ∀ a : ℕ, 1 ≤ a → 2 * a < n →
      ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a h a u ≤
        (n : ℝ) ^ (-(m + 5) * (a : ℝ)) := fun a ha1 h2a ↦ by
    let aFin : Fin (n + 1) := ⟨a, by omega⟩
    rw [← weightChainHittingTail_escape_eq_sum_confined hn hK aFin a h]
    exact hesc hn aFin aFin h ha1 le_rfl h2a hh_ge
  rw [weightChainHittingTailFromProb_eq_sum]
  have hw₀_le : w₀.1 ≤ n := Nat.lt_succ_iff.mp w₀.2
  have hpi_w₀_pos : 0 < weightStatDist n w₀.1 := by
    rw [weightStatDist_def]
    simp only [hw₀, hw₀_le, and_self, ↓reduceIte]
    have h4n : 0 < (4 : ℝ) ^ n - 1 := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hch : (0 : ℝ) < (n.choose w₀.1 : ℝ) := by exact_mod_cast Nat.choose_pos hw₀_le
    positivity
  have hsplit :
      (∑ u : Fin (n + 1),
          weightChainStepProb n K t w₀.1 u.1 *
            weightChainHittingTailProb hn hK u (highWeightSet n) T) =
        ∑ u ∈ Finset.univ.erase (0 : Fin (n + 1)),
          weightChainStepProb n K t w₀.1 u.1 *
            weightChainHittingTailProb hn hK u (highWeightSet n) T := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp [weightChainStepProb_zero_right hn hK t hw₀]
  have hterm (u : Fin (n + 1)) (hu : u ∈ Finset.univ.erase (0 : Fin (n + 1))) :
      weightChainStepProb n K t w₀.1 u.1 *
          weightChainHittingTailProb hn hK u (highWeightSet n) T ≤
        ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)) := by
    have hu1 : 1 ≤ u.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h0)
    have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have htail :
        weightChainHittingTailProb hn hK u (highWeightSet n) T ≤
          ((3 : ℝ) ^ u.1 * (n.choose u.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)) := by
      have hmono := weightChainHittingTailFromProb_mono hn hK u (highWeightSet n) 0 h2h_le_T
      rw [weightChainHittingTailFromProb_zero, weightChainHittingTailFromProb_zero] at hmono
      exact hmono.trans (prop_hitting_from_below_zero hn hn8 hK hm h2h_le_n hesc_h u hu1)
    have hstep_le_pi :
        weightChainStepProb n K t w₀.1 u.1 ≤ weightStatDist n u.1 / weightStatDist n w₀.1 := by
      rw [le_div_iff₀ hpi_w₀_pos, mul_comm, weightStatDist_mul_weightChainStepProb_comm hn hK t]
      exact mul_le_of_le_one_right (weightStatDist_nonneg n u.1)
        (weightChainStepProb_le_one hn hK t hu_le hw₀_le)
    have hratio : weightStatDist n u.1 / weightStatDist n w₀.1 =
        ((3 : ℝ) ^ u.1 * (n.choose u.1 : ℝ)) / ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ)) := by
      rw [weightStatDist_def, weightStatDist_def]
      simp only [hu1, hu_le, hw₀, hw₀_le, and_self, ↓reduceIte]
      have h4n : (4 : ℝ) ^ n - 1 ≠ 0 := by
        have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      field_simp [h4n]
    have htail_nonneg : 0 ≤ weightChainHittingTailProb hn hK u (highWeightSet n) T := by
      rw [weightChainHittingTailProb_def]; exact ENNReal.toReal_nonneg
    have hchu : (n.choose u.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hu_le).ne'
    have hcw : (n.choose w₀.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hw₀_le).ne'
    calc
      weightChainStepProb n K t w₀.1 u.1 *
            weightChainHittingTailProb hn hK u (highWeightSet n) T
          ≤ (weightStatDist n u.1 / weightStatDist n w₀.1) *
              (((3 : ℝ) ^ u.1 * (n.choose u.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1))) :=
            mul_le_mul hstep_le_pi htail htail_nonneg
              (div_nonneg (weightStatDist_nonneg n u.1) hpi_w₀_pos.le)
      _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)) := by
            rw [hratio]; field_simp [hchu, hcw]
  rw [hsplit]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  have hnr_pos : (0 : ℝ) < n := by positivity
  calc
    (n : ℝ) * (((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 1)))
        = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * ((n : ℝ) * (n : ℝ) ^ (-(m + 1))) := by ring
    _ = ((3 : ℝ) ^ w₀.1 * (n.choose w₀.1 : ℝ))⁻¹ * (n : ℝ) ^ (-m) := by
          congr 1
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hnr_pos]
          congr 1
          ring

end Papers.arxiv_2608_18536
