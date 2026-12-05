module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.Entropy.Fano
public import CslibFrontier.Probability.MinEntropy

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic and Concentration Preliminaries (Appendices A & B)

This module formalizes the information-theoretic identities, Markov bounds, permutation entropy
lower bound, Fano's inequality wrapper (`Fact 16.0.1`), entropy-to-min-entropy decomposition
(`Lemma 17` and `Lemma 18`), and the method of averaged bounded differences (`Theorem 19 / 25`,
including its specialization to uniform random injections without replacement via transposition
coupling).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Permutation Entropy (`Appendix A`) -/

/-- `(n : ℝ) ^ n / Real.exp n ≤ (Nat.factorial n : ℝ)`. -/
theorem pow_div_exp_le_factorial (n : ℕ) :
    (n : ℝ) ^ n / Real.exp n ≤ (Nat.factorial n : ℝ) := by
  have h : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hfac : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hexp : (0 : ℝ) < Real.exp n := Real.exp_pos _
  rw [div_le_iff₀ hexp]
  calc (n : ℝ) ^ n
      = ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) * (Nat.factorial n : ℝ) := by
          field_simp [hfac.ne']
    _ ≤ Real.exp n * (Nat.factorial n : ℝ) :=
          mul_le_mul_of_nonneg_right h hfac.le
    _ = (Nat.factorial n : ℝ) * Real.exp n := mul_comm _ _

/-- Base-2 logarithm of `n!` satisfies `log₂ (n!) ≥ n log₂ n - n log₂ e`. -/
theorem logb_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n - (n : ℝ) * Real.logb 2 (Real.exp 1) ≤
      Real.logb 2 (Nat.factorial n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp_pos : (0 : ℝ) < Real.exp n := Real.exp_pos _
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n / Real.exp n := div_pos (pow_pos hn_pos n) hexp_pos
  have hexp_eq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos
    (pow_div_exp_le_factorial n)
  rw [Real.logb_div (pow_pos hn_pos n).ne' hexp_pos.ne', Real.logb_pow,
    hexp_eq, Real.logb_pow] at hle
  exact hle

/-- Entropy of a uniformly random permutation on `Fin n` is `log₂ (n!) ≥ n log₂ n - O(n)`. -/
theorem entropy_uniform_perm_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n - (n : ℝ) * Real.logb 2 (Real.exp 1) ≤
      entropy (PMF.uniformOfFintype (Equiv.Perm (Fin n))) := by
  rw [entropy_uniform, Fintype.card_perm, Fintype.card_fin]
  exact logb_factorial_ge n hn

/-! ### Markov Inequalities on Finite PMFs -/

private theorem pmf_mem_support_iff_toReal_ne_zero {β : Type*} (p : PMF β) (x : β) :
    x ∈ p.support ↔ (p x).toReal ≠ 0 := by
  rw [PMF.mem_support_iff, not_iff_not, ENNReal.toReal_eq_zero_iff]
  simp [PMF.apply_ne_top]

/-- Markov's inequality for nonnegative real scores on a finite PMF. -/
theorem pmf_markov_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (hf : ∀ x ∈ p.support, 0 ≤ f x) {A c : ℝ} (hc : 0 < c)
    (hsum : ∑ x, (p x).toReal * f x ≤ A) :
    (p.toOuterMeasure {x | c ≤ f x}).toReal ≤ A / c := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, le_div_iff₀ hc, Finset.sum_mul]
  refine (Finset.sum_le_sum fun x _ => ?_).trans hsum
  by_cases hx : x ∈ p.support
  · by_cases hcx : c ≤ f x
    · simp only [Set.mem_ofPred_eq, hcx, ite_true, mul_one]
      exact mul_le_mul_of_nonneg_left hcx ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hcx, ite_false, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (hf x hx)
  · simp [(p.apply_eq_zero_iff x).mpr hx]

/-- Reverse Markov inequality for scores bounded above by `M`: if `𝔼[f] ≥ M - δ`, then
`Pr[M - c ≤ f] ≥ 1 - δ / c`. -/
theorem pmf_markov_above_ge {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {M δ c : ℝ}
    (hM : ∀ x ∈ p.support, f x ≤ M) (hc : 0 < c)
    (hsum : M - δ ≤ ∑ x, (p x).toReal * f x) :
    1 - δ / c ≤ (p.toOuterMeasure {x | M - c ≤ f x}).toReal := by
  classical
  have hnonneg : ∀ x ∈ p.support, 0 ≤ M - f x := fun x hx => sub_nonneg.mpr (hM x hx)
  have hmean : ∑ x, (p x).toReal * (M - f x) ≤ δ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    linarith
  have hm := pmf_markov_le p (fun x => M - f x) hnonneg hc hmean
  have hcompl := toOuterMeasure_toReal_add_compl p {x : α | c ≤ M - f x}
  have hsub : {x : α | c ≤ M - f x}ᶜ ⊆ {x : α | M - c ≤ f x} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    simp only [Set.mem_ofPred_eq]
    linarith
  have hmono := toOuterMeasure_toReal_mono p hsub
  linarith

/-! ### Conditional Entropy Chain Rule, Subadditivity, and Event Conditioning (`Appendix A`) -/

/-- Conditioning on an additional message drops conditional entropy at most by `log₂ |Msg|`. -/
theorem conditionalEntropy_add_obs_ge {Ω Obs Msg Tgt : Type*} [Finite Obs]
    [Fintype Msg] [Finite Tgt] (p : PMF Ω) (obs : Ω → Obs) (msg : Ω → Msg) (tgt : Ω → Tgt) :
    conditionalEntropy (p.map fun ω => (obs ω, tgt ω)) - Real.logb 2 (Fintype.card Msg) ≤
      conditionalEntropy (p.map fun ω => ((obs ω, msg ω), tgt ω)) := by
  have hchain := conditionalEntropy_le_add_conditionalEntropy p obs msg tgt
  have hmsg : conditionalEntropy (p.map fun ω => (obs ω, msg ω)) ≤
      Real.logb 2 (Fintype.card Msg) := conditionalEntropy_le_log_card _
  linarith

/-- Conditional coordinate subadditivity: `H(X₁,…,Xₙ | Y) ≤ ∑ᵢ H(Xᵢ | Y)`. -/
theorem conditionalEntropy_map_le_sum_eval {Ω Obs ι : Type*} {α : ι → Type*}
    [Finite Ω] [Finite Obs] [Fintype ι] [∀ i, Finite (α i)]
    (p : PMF Ω) (obs : Ω → Obs) (X : Ω → ∀ i, α i) :
    conditionalEntropy (p.map fun ω => (obs ω, X ω)) ≤
      ∑ i, conditionalEntropy (p.map fun ω => (obs ω, X ω i)) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite Obs
  let : ∀ j, Fintype (α j) := fun j => Fintype.ofFinite (α j)
  set joint := p.map fun ω => (obs ω, X ω)
  have hfst : ∀ i, (p.map fun ω => (obs ω, X ω i)).map Prod.fst = joint.map Prod.fst := by
    intro i; simp [joint, PMF.map_comp, Function.comp_def]
  have hcond_eq : ∀ y ∈ (joint.map Prod.fst).support, ∀ i,
      (conditionalSnd joint y).map (fun x => x i) =
        conditionalSnd (p.map fun ω => (obs ω, X ω i)) y := by
    intro y hy i
    ext a
    rw [PMF.map_apply, conditionalSnd_apply _ y (by simpa [hfst i] using hy)]
    have hmap_joint : (p.map fun ω => (obs ω, X ω i)) (y, a) =
        ∑' x : ∀ j, α j, if a = x i then joint (y, x) else 0 := by
      simp only [joint, PMF.map_apply]
      calc _ = ∑' ω : Ω, ∑' x : (∀ j, α j),
              if a = x i then (if (y, x) = (obs ω, X ω) then p ω else 0) else 0 := by
            refine tsum_congr fun ω => ?_
            by_cases h1 : y = obs ω <;> by_cases h2 : a = X ω i
            · rw [ite_eq_left (by simp [h1, h2]), tsum_eq_single (X ω)]
              · simp [h1, h2]
              · intro x hx
                by_cases hax : a = x i <;> simp [hax, Prod.mk.injEq, hx]
            · rw [ite_eq_right (by simp [h2]), tsum_eq_zero_iff.mpr]
              intro x
              by_cases hx : x = X ω
              · subst hx; simp [h2]
              · by_cases hax : a = x i <;> simp [hax, Prod.mk.injEq, hx]
            · rw [ite_eq_right (by simp [h1]), tsum_eq_zero_iff.mpr]
              intro x; by_cases hax : a = x i <;> simp [hax, h1]
            · rw [ite_eq_right (by simp [h1]), tsum_eq_zero_iff.mpr]
              intro x; by_cases hax : a = x i <;> simp [hax, h1]
        _ = ∑' x : (∀ j, α j), ∑' ω : Ω,
              if a = x i then (if (y, x) = (obs ω, X ω) then p ω else 0) else 0 := tsum_comm
        _ = _ := by
            refine tsum_congr fun x => ?_
            by_cases hx : a = x i <;> simp [hx]
    rw [hfst i, hmap_joint, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hx : a = x i
    · simp [hx, conditionalSnd_apply joint y hy, div_eq_mul_inv]
    · simp [hx]
  rw [conditionalEntropy_eq_sum]
  calc ∑ y, ((joint.map Prod.fst) y).toReal * entropy (conditionalSnd joint y)
      ≤ ∑ y, ((joint.map Prod.fst) y).toReal *
          ∑ i, entropy ((conditionalSnd joint y).map fun x => x i) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (entropy_le_sum_entropy_map_eval _) ENNReal.toReal_nonneg
    _ = ∑ i, ∑ y, ((joint.map Prod.fst) y).toReal *
          entropy ((conditionalSnd joint y).map fun x => x i) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ i, conditionalEntropy (p.map fun ω => (obs ω, X ω i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conditionalEntropy_eq_sum, hfst i]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ (joint.map Prod.fst).support
        · rw [hcond_eq y hy i]
        · have hz : ((joint.map Prod.fst) y).toReal = 0 := by
            rw [(PMF.apply_eq_zero_iff _ _).mpr hy, ENNReal.toReal_zero]
          simp only [hz, zero_mul]

/-- Conditioning `H[X | obs]` on an event `E` determined by `obs` (`E = obs ⁻¹' P`):
`Pr[E] * H_{p|E}[X | obs] ≥ H_p[X | obs] - Pr[Eᶜ] * log₂ |α|`. -/
theorem conditionalEntropy_filter_event_ge {Ω Obs α : Type*} [Finite Ω] [Finite Obs]
    [Fintype α] (p : PMF Ω) (obs : Ω → Obs) (tgt : Ω → α)
    (P : Obs → Prop)
    (hE : ∃ ω ∈ {ω | P (obs ω)}, ω ∈ p.support) :
    conditionalEntropy (p.map fun ω => (obs ω, tgt ω)) -
        (p.toOuterMeasure {ω | ¬ P (obs ω)}).toReal * Real.logb 2 (Fintype.card α) ≤
      (p.toOuterMeasure {ω | P (obs ω)}).toReal *
        conditionalEntropy ((p.filter {ω | P (obs ω)} hE).map fun ω => (obs ω, tgt ω)) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite Obs
  set E : Set Ω := {ω | P (obs ω)}
  set pE := p.filter E hE
  set joint := p.map fun ω => (obs ω, tgt ω)
  set jointE := pE.map fun ω => (obs ω, tgt ω)
  have hpE_pos : 0 < (p.toOuterMeasure E).toReal :=
    (toOuterMeasure_toReal_pos_iff p E).mpr hE
  have hpE_ne0 : p.toOuterMeasure E ≠ 0 := by
    intro hz; simp [hz] at hpE_pos
  have hjE_marg : ∀ y : Obs, P y →
      ((jointE.map Prod.fst) y).toReal =
        ((joint.map Prod.fst) y).toReal / (p.toOuterMeasure E).toReal := by
    intro y hy
    simp only [jointE, joint, PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top),
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : y = obs ω
    · have hEω : ω ∈ E := by simpa [E, ← h1] using hy
      rw [ite_eq_left h1, ite_eq_left h1, filter_apply_toReal, ite_eq_left hEω]
    · simp [h1]
  have hcond_eq : ∀ y : Obs, P y → y ∈ (joint.map Prod.fst).support →
      conditionalSnd jointE y = conditionalSnd joint y := by
    intro y hy hys
    have hyEs : y ∈ (jointE.map Prod.fst).support := by
      rw [pmf_mem_support_iff_toReal_ne_zero, hjE_marg y hy]
      exact div_ne_zero ((pmf_mem_support_iff_toReal_ne_zero _ _).mp hys) hpE_pos.ne'
    refine conditionalSnd_eq_of_scaled_slices jointE joint y y
      (p.toOuterMeasure E) 1 hyEs hpE_ne0 (toOuterMeasure_ne_top p E) fun z => ?_
    simp only [one_mul, jointE, joint, PMF.map_apply]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω => ?_
    by_cases h : (y, z) = (obs ω, tgt ω)
    · have hEω : ω ∈ E := by
        have h1 : y = obs ω := (Prod.mk.inj h).1
        simpa [E, ← h1] using hy
      simp only [h, ite_true, pE, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
      rw [Set.indicator_of_mem hEω, mul_left_comm,
        ENNReal.mul_inv_cancel hpE_ne0 (toOuterMeasure_ne_top p E), mul_one]
    · simp [h]
  have hsum_all : conditionalEntropy joint =
      (∑ y : Obs, if P y then ((joint.map Prod.fst) y).toReal *
        entropy (conditionalSnd joint y) else 0) +
      (∑ y : Obs, if ¬ P y then ((joint.map Prod.fst) y).toReal *
        entropy (conditionalSnd joint y) else 0) := by
    rw [conditionalEntropy_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by by_cases hy : P y <;> simp [hy]
  have hterm1 : (p.toOuterMeasure E).toReal * conditionalEntropy jointE =
      ∑ y : Obs, if P y then ((joint.map Prod.fst) y).toReal *
        entropy (conditionalSnd joint y) else 0 := by
    rw [conditionalEntropy_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : P y
    · simp only [hy, ite_true]
      by_cases hys : y ∈ (joint.map Prod.fst).support
      · rw [hjE_marg y hy, hcond_eq y hy hys]
        field_simp [hpE_pos.ne']
      · have hz : ((joint.map Prod.fst) y).toReal = 0 := by
          rw [(PMF.apply_eq_zero_iff _ _).mpr hys, ENNReal.toReal_zero]
        have hzE : ((jointE.map Prod.fst) y).toReal = 0 := by
          rw [hjE_marg y hy, hz, zero_div]
        simp only [hz, hzE, zero_mul, mul_zero]
    · simp only [hy, ite_false]
      have hzE : ((jointE.map Prod.fst) y).toReal = 0 := by
        simp only [jointE, PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun _ _ => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h : y = obs ω
        · have hnE : ω ∉ E := by simpa [E, ← h] using hy
          rw [ite_eq_left h, filter_apply_toReal, ite_eq_right hnE]
        · simp [h]
      simp only [hzE, zero_mul, mul_zero]
  have hterm2 : (∑ y : Obs, if ¬ P y then ((joint.map Prod.fst) y).toReal *
        entropy (conditionalSnd joint y) else 0) ≤
      (p.toOuterMeasure {ω | ¬ P (obs ω)}).toReal * Real.logb 2 (Fintype.card α) := by
    have hprob : (∑ y : Obs, if ¬ P y then ((joint.map Prod.fst) y).toReal else 0) =
        (p.toOuterMeasure {ω | ¬ P (obs ω)}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      have hfst' : joint.map Prod.fst = p.map obs := by
        simp [joint, PMF.map_comp, Function.comp_def]
      calc (∑ y : Obs, if ¬ P y then ((joint.map Prod.fst) y).toReal else 0)
          = ∑ y : Obs, ((p.map obs) y).toReal * if ¬ P y then (1 : ℝ) else 0 := by
            rw [hfst']; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ a : Ω, (p a).toReal * if a ∈ {ω | ¬ P (obs ω)} then (1 : ℝ) else 0 := by
            rw [sum_map_mul]; rfl
    rw [← hprob, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : P y
    · simp [hy]
    · simp only [hy, not_false_eq_true, ite_true]
      exact mul_le_mul_of_nonneg_left (entropy_le_log_card _) ENNReal.toReal_nonneg
  linarith

/-! ### Fact 16.0.1: Fano's Inequality -/

/-- **Fact 16.0.1** (Fano's Inequality): `H(X | Y) ≤ h₂(Pₑ) + Pₑ log₂ (|α| - 1)`. -/
theorem fano_inequality_fact16 {Ω α β : Type*} [Finite β] [Fintype α]
    (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    conditionalEntropy (ν.map fun ω => (Y ω, X ω)) ≤
      Real.binEntropy (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal / Real.log 2 +
        (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal * Real.logb 2 (Fintype.card α - 1) :=
  conditionalEntropy_map_le_binEntropy_add_mul_logb ν X Y g

/-- Weak Fano inequality: `H(X | Y) ≤ 1 + Pₑ log₂ |α|`. -/
theorem fano_inequality_weak {Ω α β : Type*} [Finite β] [Fintype α]
    (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    conditionalEntropy (ν.map fun ω => (Y ω, X ω)) ≤
      1 + (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal * Real.logb 2 (Fintype.card α) := by
  simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using
    conditionalEntropy_le_one_add_mul_logb (ν.map fun ω => (Y ω, X ω)) g

/-! ### Lemmas 17 and 18: Entropy-to-Min-Entropy Decomposition -/

/-- Auxiliary heavy-element tail bound for `Lemma 17` and `Lemma 18`: if `H(μ) ≥ log₂ |α| - A`
(`A ≥ 0`), then outcomes with probability exceeding `2^{(A+1)/δ} / |α|` have total mass `≤ δ`. -/
theorem heavy_mass_le_of_entropy_ge {α : Type*} [Fintype α] (μ : PMF α)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hH : Real.logb 2 (Fintype.card α) - A ≤ entropy μ) :
    let θ := (2 : ℝ) ^ ((A + 1) / δ) / Fintype.card α
    (μ.toOuterMeasure {i : α | θ < (μ i).toReal}).toReal ≤ δ := by
  classical
  let n : ℕ := Fintype.card α
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨μ.support_nonempty.choose⟩
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  let θ : ℝ := (2 : ℝ) ^ ((A + 1) / δ) / n
  let B : Set α := {i : α | θ < (μ i).toReal}
  by_contra hgt
  dsimp only at hgt
  push Not at hgt
  have hBpos : 0 < (μ.toOuterMeasure B).toReal := hδ0.trans hgt
  have hB_sup : ∃ i ∈ B, i ∈ μ.support := (toOuterMeasure_toReal_pos_iff μ B).mp hBpos
  have hB_le1 : (μ.toOuterMeasure B).toReal ≤ 1 := toOuterMeasure_toReal_le_one μ B
  let pB := (μ.toOuterMeasure B).toReal
  let ind : α → Bool := fun i => decide (i ∈ B)
  let joint : PMF (Bool × α) := μ.map fun i => (ind i, i)
  have hH_le_chain : entropy μ ≤ 1 + conditionalEntropy joint := by
    have heq : entropy joint = entropy μ :=
      entropy_map_of_injective μ (fun _ _ h => (Prod.mk.inj h).2)
    have hmarg : entropy (joint.map Prod.fst) ≤ 1 := by
      simpa using entropy_le_log_card (joint.map Prod.fst)
    rw [conditionalEntropy, heq]; linarith
  have hmarg_true : ((joint.map Prod.fst) true).toReal = pB := by
    simp only [pB, toOuterMeasure_toReal_eq_sum_ite]
    simp only [joint, PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [ind, hi, eq_comm]
  have hmarg_false : ((joint.map Prod.fst) false).toReal = 1 - pB := by
    have h1 := sum_toReal (joint.map Prod.fst)
    rw [Fintype.sum_bool, hmarg_true] at h1; linarith
  have hts : true ∈ (joint.map Prod.fst).support := by
    rw [pmf_mem_support_iff_toReal_ne_zero, hmarg_true]
    exact hBpos.ne'
  have hent_true : entropy (conditionalSnd joint true) <
      Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB := by
    rw [entropy_eq_sum_surprisal]
    have hsum1 : ∑ i : α, (conditionalSnd joint true i).toReal = 1 :=
      sum_toReal (conditionalSnd joint true)
    have hcond_eq : ∀ i : α, i ∈ B →
        (conditionalSnd joint true i).toReal = (μ i).toReal / pB := by
      intro i hi
      have hj_true : joint (true, i) = μ i := by
        simp only [joint, PMF.map_apply]
        rw [tsum_eq_single i]
        · simp [ind, hi]
        · intro ω hω; simp [Prod.mk.injEq, Ne.symm hω]
      rw [conditionalSnd_apply joint true hts, ENNReal.toReal_div, hmarg_true, hj_true]
    have hlt_all : ∀ i : α, i ∈ B →
        (conditionalSnd joint true i).toReal * surprisal (conditionalSnd joint true) i <
          (conditionalSnd joint true i).toReal *
            (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) := by
      intro i hi
      have hpos_i : 0 < (μ i).toReal := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ θ) hi
      have hpos_cond : 0 < (conditionalSnd joint true i).toReal := by
        rw [hcond_eq i hi]; exact div_pos hpos_i hBpos
      refine mul_lt_mul_of_pos_left ?_ hpos_cond
      rw [surprisal, hcond_eq i hi, Real.logb_div hpos_i.ne' hBpos.ne', neg_sub]
      have hθ : (A + 1) / δ - Real.logb 2 n = Real.logb 2 θ := by
        rw [Real.logb_div (by positivity) hn_real.ne',
          Real.logb_rpow (by norm_num) (by norm_num)]
      have hlog_gt : (A + 1) / δ - Real.logb 2 n < Real.logb 2 (μ i).toReal := by
        rw [hθ]; exact Real.logb_lt_logb (by norm_num) (by positivity) hi
      linarith
    have hle_all : ∀ i : α,
        (conditionalSnd joint true i).toReal * surprisal (conditionalSnd joint true) i ≤
          (conditionalSnd joint true i).toReal *
            (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) := by
      intro i
      by_cases hi : i ∈ B
      · exact (hlt_all i hi).le
      · have hj0 : joint (true, i) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
          intro ω
          by_cases hω : ω = i
          · subst hω; simp [ind, hi]
          · simp [Prod.mk.injEq, Ne.symm hω]
        have hzero : (conditionalSnd joint true i).toReal = 0 := by
          rw [conditionalSnd_apply joint true hts, hj0, ENNReal.zero_div, ENNReal.toReal_zero]
        simp [hzero]
    obtain ⟨i₀, hi₀B, _⟩ := hB_sup
    have hlt_sum : ∑ i : α, (conditionalSnd joint true i).toReal *
          surprisal (conditionalSnd joint true) i <
        ∑ i : α, (conditionalSnd joint true i).toReal *
          (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) :=
      Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ _, hlt_all i₀ hi₀B⟩
    rwa [← Finset.sum_mul, hsum1, one_mul] at hlt_sum
  have hent_false : entropy (conditionalSnd joint false) ≤ Real.logb 2 n :=
    entropy_le_log_card _
  have hcond_bound : conditionalEntropy joint <
      pB * (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) + (1 - pB) * Real.logb 2 n := by
    rw [conditionalEntropy_eq_sum, Fintype.sum_bool, hmarg_true, hmarg_false]
    have h1 := mul_lt_mul_of_pos_left hent_true hBpos
    have h2 := mul_le_mul_of_nonneg_left hent_false (sub_nonneg.mpr hB_le1)
    linarith
  have hlog_pB : pB * Real.logb 2 pB ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hBpos.le
      (Real.logb_nonpos (by norm_num) hBpos.le hB_le1)
  have hA1 : A + 1 < pB * ((A + 1) / δ) := by
    have hdiv_pos : 0 < (A + 1) / δ := div_pos (by linarith) hδ0
    calc A + 1 = δ * ((A + 1) / δ) := by field_simp [hδ0.ne']
      _ < pB * ((A + 1) / δ) := mul_lt_mul_of_pos_right hgt hdiv_pos
  have hcontra : entropy μ < Real.logb 2 n - A := by
    calc entropy μ ≤ 1 + conditionalEntropy joint := hH_le_chain
      _ < 1 + (pB * (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) +
          (1 - pB) * Real.logb 2 n) := by linarith
      _ = Real.logb 2 n + 1 - pB * ((A + 1) / δ) + pB * Real.logb 2 pB := by ring
      _ < Real.logb 2 n - A := by linarith
  linarith

/-- **Lemma 17** & **Lemma 18**: If `μ : PMF α` has `H[μ] ≥ log₂ |α| - A` (`A ≥ 0`), then for any
`δ ∈ (0, 1)`, `μ` decomposes as `μ = δ' μ₁ + (1 - δ') μ₂` with `δ' ≤ δ`, `dist μ μ₂ ≤ δ`, and
`H_∞(μ₂) ≥ log₂ |α| - (A + 1) / δ + log₂ (1 - δ)` (which is `≥ log₂ |α| - (A + 1)/δ - 1` when
`δ ≤ 1 / 2`). -/
theorem lemma17_18_entropy_to_minEntropy {α : Type*} [Fintype α] (μ : PMF α)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hH : Real.logb 2 (Fintype.card α) - A ≤ entropy μ) :
    ∃ μ₂ : PMF α,
      dist μ μ₂ ≤ δ ∧
        Real.logb 2 (Fintype.card α) - (A + 1) / δ + Real.logb 2 (1 - δ) ≤ minEntropy μ₂ := by
  let k : ℝ := Real.logb 2 (Fintype.card α) - (A + 1) / δ
  have hn_pos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨μ.support_nonempty.choose⟩
  have hθ : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ ((A + 1) / δ) / Fintype.card α := by
    rw [show -k = (A + 1) / δ - Real.logb 2 (Fintype.card α) by simp only [k]; ring,
      Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hn_pos]
  have hheavy : (μ.toOuterMeasure {a | (2 : ℝ) ^ (-k) < (μ a).toReal}).toReal ≤ δ := by
    rw [hθ]; exact heavy_mass_le_of_entropy_ge μ hA hδ0 hδ1 hH
  have hsrc := isSource_of_heavy_le μ (δ := ⟨δ, hδ0.le⟩) hδ1 hheavy
  rcases hsrc with ⟨μ₂, hmin, hclose⟩
  exact ⟨μ₂, hclose, hmin⟩

/-- Pointwise form of **Lemma 17**: in the decomposition `μ = δ' μ₁ + (1 - δ') μ₂` with
`δ' ≤ δ`, every outcome satisfies `(1 - δ) * (μ₂ a).toReal ≤ (μ a).toReal`, in addition to
`dist μ μ₂ ≤ δ` and `H_∞(μ₂) ≥ log₂ |α| - (A + 1) / δ + log₂ (1 - δ)`. -/
theorem lemma17_pointwise_of_entropy_ge {α : Type*} [Fintype α] (μ : PMF α)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hH : Real.logb 2 (Fintype.card α) - A ≤ entropy μ) :
    ∃ μ₂ : PMF α,
      (∀ a : α, (1 - δ) * (μ₂ a).toReal ≤ (μ a).toReal) ∧
      dist μ μ₂ ≤ δ ∧
      Real.logb 2 (Fintype.card α) - (A + 1) / δ + Real.logb 2 (1 - δ) ≤ minEntropy μ₂ := by
  let k : ℝ := Real.logb 2 (Fintype.card α) - (A + 1) / δ
  have hn_pos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨μ.support_nonempty.choose⟩
  have hθ : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ ((A + 1) / δ) / Fintype.card α := by
    rw [show -k = (A + 1) / δ - Real.logb 2 (Fintype.card α) by simp only [k]; ring,
      Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hn_pos]
  have hheavy : (μ.toOuterMeasure {a | (2 : ℝ) ^ (-k) < (μ a).toReal}).toReal ≤ δ := by
    rw [hθ]; exact heavy_mass_le_of_entropy_ge μ hA hδ0 hδ1 hH
  let light : Set α := {a | (μ a).toReal ≤ (2 : ℝ) ^ (-k)}
  have hpartition : (μ.toOuterMeasure light).toReal +
      (μ.toOuterMeasure {a | (2 : ℝ) ^ (-k) < (μ a).toReal}).toReal = 1 := by
    simpa only [light, Set.compl_ofPred, not_le] using toOuterMeasure_toReal_add_compl μ light
  have hlight : 1 - δ ≤ (μ.toOuterMeasure light).toReal := by linarith
  have hlight_pos : 0 < (μ.toOuterMeasure light).toReal := by linarith
  have hevent := (toOuterMeasure_toReal_pos_iff μ light).mp hlight_pos
  let μ₂ : PMF α := μ.filter light hevent
  refine ⟨μ₂, fun a => ?_, ?_, (le_minEntropy_iff _).mpr fun a => ?_⟩
  · simp only [μ₂, filter_apply_toReal]
    split_ifs with ha
    · calc (1 - δ) * ((μ a).toReal / (μ.toOuterMeasure light).toReal)
          ≤ (μ.toOuterMeasure light).toReal * ((μ a).toReal / (μ.toOuterMeasure light).toReal) :=
            mul_le_mul_of_nonneg_right hlight (div_nonneg ENNReal.toReal_nonneg hlight_pos.le)
        _ = (μ a).toReal := by field_simp [hlight_pos.ne']
    · simp
  · rw [dist_filter]
    simpa only [light, Set.compl_ofPred, not_le] using hheavy
  · simp only [μ₂, filter_apply_toReal]
    split_ifs with ha
    · have hpow : (2 : ℝ) ^ (-(k + Real.logb 2 (1 - δ))) = (2 : ℝ) ^ (-k) / (1 - δ) := by
        rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two (Real.logb 2 (1 - δ)),
          Real.rpow_logb two_pos (by norm_num) (by linarith), ← div_eq_mul_inv]
      rw [hpow]
      exact div_le_div₀ (by positivity) ha (by linarith) hlight
    · positivity

/-! ### Theorem 19 / Theorem 25: Method of Averaged Bounded Differences -/

/-- Backward conditional expectation `E[f | h]` along a finite-horizon sequential `PMF` process. -/
noncomputable def seqCondExp {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) :
    ∀ k : ℕ, (Fin k → α) → ℝ
  | k =>
      if k < n then
        fun h => ∑ a : α, ((step k h) a).toReal * seqCondExp step n f (k + 1) (Fin.snoc h a)
      else
        fun h => if hkeq : k = n then f (hkeq ▸ h) else 0
termination_by k => n - k

theorem seqCondExp_self {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (h : Fin n → α) :
    seqCondExp step n f n h = f h := by
  rw [seqCondExp]; simp

theorem seqCondExp_lt {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ)
    {k : ℕ} (hk : k < n) (h : Fin k → α) :
    seqCondExp step n f k h =
      ∑' a : α, ((step k h) a).toReal * seqCondExp step n f (k + 1) (Fin.snoc h a) := by
  conv_lhs => rw [seqCondExp]
  simp only [hk, ite_true, tsum_fintype]

private theorem seqCondExp_zero_eq_mean {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) :
    seqCondExp step n f 0 Fin.elim0 =
      ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
  have hstep : ∀ k ≤ n,
      ∑ h : Fin k → α, ((seqProcess step k) h).toReal * seqCondExp step n f k h =
        ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
    intro k hk
    have hdiff : ∀ d, k + d = n →
        ∑ h : Fin k → α, ((seqProcess step k) h).toReal * seqCondExp step n f k h =
          ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
      intro d
      induction d generalizing k with
      | zero =>
          intro hkn; simp only [add_zero] at hkn; subst hkn
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [seqCondExp_self]
      | succ d ih =>
          intro hkn
          have hklt : k < n := by omega
          rw [← ih (k + 1) (by omega) (by omega)]
          have hC : ∃ C, ∀ h : Fin (k + 1) → α, |seqCondExp step n f (k + 1) h| ≤ C := by
            obtain ⟨h₀, _⟩ := (seqProcess step (k + 1)).support_nonempty
            let fabs := fun h : Fin (k + 1) → α => |seqCondExp step n f (k + 1) h|
            exact ⟨Finset.univ.sup' ⟨h₀, Finset.mem_univ _⟩ fabs,
              fun h => Finset.le_sup' fabs (Finset.mem_univ h)⟩
          obtain ⟨C, hC⟩ := hC
          have hts := tsum_toReal_seqProcess_step step k (seqCondExp step n f (k + 1)) hC
          simp only [tsum_fintype] at hts
          rw [hts]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [seqCondExp_lt step n f hklt h, tsum_fintype]
    exact hdiff (n - k) (by omega)
  have h0 := hstep 0 (Nat.zero_le n)
  have h0' : ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal * seqCondExp step n f 0 h =
      seqCondExp step n f 0 Fin.elim0 := by
    rw [Fintype.sum_eq_single Fin.elim0 (fun h hh => absurd (Subsingleton.elim h Fin.elim0) hh)]
    simp [seqProcess]
  exact h0'.symm.trans h0

private theorem seqCondExp_range_bound {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k) :
    ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∃ a b : ℝ, b - a ≤ c k ∧
        ∀ x ∈ (step k h).support, seqCondExp step n f (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
  classical
  intro k hk h hh
  obtain ⟨x₀, hx₀⟩ := (step k h).support_nonempty
  let S : Finset α := Finset.univ.filter (· ∈ (step k h).support)
  have hSne : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨xa, hxaS, hxa⟩ := Finset.exists_mem_eq_inf' hSne
    fun x => seqCondExp step n f (k + 1) (Fin.snoc h x)
  obtain ⟨xb, hxbS, hxb⟩ := Finset.exists_mem_eq_sup' hSne
    fun x => seqCondExp step n f (k + 1) (Fin.snoc h x)
  have hxa' : xa ∈ (step k h).support := (Finset.mem_filter.mp hxaS).2
  have hxb' : xb ∈ (step k h).support := (Finset.mem_filter.mp hxbS).2
  refine ⟨seqCondExp step n f (k + 1) (Fin.snoc h xa),
      seqCondExp step n f (k + 1) (Fin.snoc h xb), ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans (hdiff k hk h hh xb hxb' xa hxa')
  · rw [← hxa]
    exact Finset.inf'_le (fun y => seqCondExp step n f (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · rw [← hxb]
    exact Finset.le_sup' (fun y => seqCondExp step n f (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- **Theorem 19 / Theorem 25** (The method of averaged bounded differences): if at every step
`k < n` and supported prefix `h`, changing `x_k` between any `a, a' ∈ (step k h).support` shifts
`𝔼[f | h, x_k = ·]` by at most `c k`, then `Pr[|f - 𝔼[f]| ≥ t] ≤ 2 exp (-2 t² / ∑ c_k²)`. -/
theorem averaged_bounded_differences {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | t ≤ |f h - ∑ y, ((seqProcess step n) y).toReal * f y|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  classical
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) = X k h :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).symm
  have htail := seqProcess_abs_sub_ge_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | t ≤ |f h - ∑ y, ((seqProcess step n) y).toReal * f y|} =
      {h : Fin n → α | t ≤ |X n h - X 0 Fin.elim0|} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- One-sided lower tail of the method of averaged bounded differences:
`Pr[f ≤ 𝔼[f] - t] ≤ exp (-2 t² / ∑ c_k²)`. -/
theorem averaged_bounded_differences_le_mean_sub {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | f h ≤ (∑ y, ((seqProcess step n) y).toReal * f y) - t}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      X k h ≤ ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).le
  have htail := seqProcess_le_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | f h ≤ (∑ y, ((seqProcess step n) y).toReal * f y) - t} =
      {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - t} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- One-sided upper tail of the method of averaged bounded differences:
`Pr[𝔼[f] + t ≤ f] ≤ exp (-2 t² / ∑ c_k²)`. -/
theorem averaged_bounded_differences_ge_mean_add {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | (∑ y, ((seqProcess step n) y).toReal * f y) + t ≤ f h}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) ≤ X k h :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).ge
  have htail := seqProcess_ge_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | (∑ y, ((seqProcess step n) y).toReal * f y) + t ≤ f h} =
      {h : Fin n → α | X 0 Fin.elim0 + t ≤ X n h} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- McDiarmid's upper-tail bounded-differences inequality for functions on uniform random bit
vectors `Fin n → Bool`. -/
theorem mcdiarmid_uniform_bool (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ (χ : Fin n → Bool) (k : Fin n) (a a' : Bool),
      |f (Function.update χ k a) - f (Function.update χ k a')| ≤ c k.1)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Fin n → Bool)
    (U.toOuterMeasure {χ | (∑ y, (U y).toReal * f y) + t ≤ f χ}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  dsimp only
  let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
  have hseq_eq : seqProcess step n = PMF.uniformOfFintype (Fin n → Bool) := by
    ext χ
    rw [seqProcess_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hprod : (∏ t : Fin n, step t.1 (fun j : Fin t.1 =>
          χ (Fin.castLT j (lt_trans j.isLt t.isLt))) (χ t)) =
        ∏ _t : Fin n, ((2 : ℝ≥0∞)⁻¹) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [step, PMF.uniformOfFintype_apply, Fintype.card_bool]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    norm_cast
  have hdiff_d : ∀ d m, m + d = n → ∀ (i₀ : Fin m) (h₁ h₂ : Fin m → Bool),
      (∀ j : Fin m, j ≠ i₀ → h₁ j = h₂ j) →
      |seqCondExp step n f m h₁ - seqCondExp step n f m h₂| ≤ c i₀.1 := by
    intro d
    induction d with
    | zero =>
        intro m hm i₀ h₁ h₂ hne
        simp only [add_zero] at hm
        subst hm
        rw [seqCondExp_self, seqCondExp_self]
        have hupd : h₂ = Function.update h₁ i₀ (h₂ i₀) := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj, hne j hj]
        have hupd1 : h₁ = Function.update h₁ i₀ (h₁ i₀) := (Function.update_eq_self i₀ h₁).symm
        have hle := hdiff h₁ i₀ (h₁ i₀) (h₂ i₀)
        rwa [← hupd1, ← hupd] at hle
    | succ d ih =>
        intro m hm i₀ h₁ h₂ hne
        have hmlt : m < n := by omega
        rw [seqCondExp_lt step n f hmlt h₁, seqCondExp_lt step n f hmlt h₂, tsum_fintype,
          tsum_fintype, ← Finset.sum_sub_distrib]
        have hstep_prob : ∀ a : Bool, ((PMF.uniformOfFintype Bool) a).toReal = (1 / 2 : ℝ) := by
          intro a; simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
        calc |∑ a : Bool, (((step m h₁) a).toReal * seqCondExp step n f (m + 1) (Fin.snoc h₁ a) -
                ((step m h₂) a).toReal * seqCondExp step n f (m + 1) (Fin.snoc h₂ a))|
            ≤ ∑ a : Bool, |(1 / 2 : ℝ) * (seqCondExp step n f (m + 1) (Fin.snoc h₁ a) -
                seqCondExp step n f (m + 1) (Fin.snoc h₂ a))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun a _ => ?_
              change |((PMF.uniformOfFintype Bool) a).toReal * _ -
                ((PMF.uniformOfFintype Bool) a).toReal * _| = _
              rw [hstep_prob a, mul_sub]
          _ ≤ ∑ _a : Bool, (1 / 2 : ℝ) * c i₀.1 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine ih (m + 1) (by omega) i₀.castSucc (Fin.snoc h₁ a) (Fin.snoc h₂ a) ?_
              intro j
              refine Fin.lastCases (fun _ => by simp [Fin.snoc_last]) (fun j' hj => ?_) j
              have hj' : j' ≠ i₀ := fun h => hj (congrArg Fin.castSucc h)
              simp [Fin.snoc_castSucc, hne j' hj']
          _ = c i₀.1 := by simp
  have hdiff_seq : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k := by
    intro k hk h _ a _ a' _
    refine hdiff_d (n - (k + 1)) (k + 1) (by omega) (Fin.last k)
      (Fin.snoc h a) (Fin.snoc h a') ?_
    intro j
    exact Fin.lastCases (fun h' => absurd rfl h') (fun j' _ => by simp [Fin.snoc_castSucc]) j
  have hmain := averaged_bounded_differences_ge_mean_add step n f c hdiff_seq ht
  rwa [hseq_eq] at hmain

end Papers.lipics_itcs_2026_110
