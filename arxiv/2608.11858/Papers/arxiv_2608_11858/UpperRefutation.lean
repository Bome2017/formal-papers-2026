module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_11858.UpperRefutationHelpers

/-!
# Refutation of the Literal Constant-Probability Upper Bound (`Theorem 2` / `\label{thm:upper}`)

Proves that the literal statement of Theorem 2 (`\label{thm:upper}`, lines 187–196 of `main.tex`)
in `arXiv:2608.11858` cannot hold simultaneously for all `1 ≤ ℓ ≤ n / 16` and all defective sets
`I ⊆ Fin n` with `|I| ≥ ℓ`, even for an arbitrary positive constant success probability `p₀ > 0`.

## Main results

- `Papers.arxiv_2608_11858.not_theorem_upper_literal`: refutation of the literal `thm:upper`
  statement under standard Lean axioms.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

universe u

/-- **Refutation of literal Theorem 2 (`thm:upper`, lines 187–196 of `main.tex`)**:
there are NO absolute constants `C₀ > 0` and `p₀ > 0` such that for every `1 ≤ ℓ ≤ n / 16` there
exists a randomized non-adaptive group testing algorithm succeeding with probability at least `p₀`
on every defective set `I ⊆ Fin n` with `|I| ≥ ℓ` using at most `C₀ * ℓ * (log₂(n / ℓ)) ^ 2`
tests. -/
theorem not_theorem_upper_literal :
    ¬ ∃ (C₀ p₀ : ℝ), 0 < C₀ ∧ 0 < p₀ ∧
      ∀ (n ℓ : ℕ), 1 ≤ ℓ → 16 * ℓ ≤ n →
        ∃ (q : ℕ) (Seed : Type u) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C₀ * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ∧
          alg.SucceedsWithProb ℓ p₀ := by
  classical
  rintro ⟨C₀, p₀, hC₀pos, hp₀pos, hclaim⟩
  obtain ⟨Kfib, hKfib_def⟩ : ∃ K : ℕ, K = Nat.ceil (2 / p₀) + 2 := ⟨_, rfl⟩
  have hKfib_pos : 1 ≤ Kfib := by omega
  have hKfib_bound : 1 / ((Kfib : ℝ) + 1) < p₀ / 2 := by
    have hceil : 2 / p₀ ≤ (Nat.ceil (2 / p₀) : ℝ) := Nat.le_ceil _
    have hKgt : 2 / p₀ < (Kfib : ℝ) + 1 := by
      rw [hKfib_def]; push_cast; linarith only [hceil]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hp₀pos).mp hKgt
    linarith only [this]
  obtain ⟨Cnat, hCnat_def⟩ : ∃ c : ℕ, c = Nat.ceil C₀ + 1 := ⟨_, rfl⟩
  have hCnat_pos : 1 ≤ Cnat := by omega
  have hC₀_lt : C₀ < (Cnat : ℝ) := by
    rw [hCnat_def]; push_cast; linarith only [Nat.le_ceil C₀]
  obtain ⟨Bparam, hBparam_def⟩ : ∃ b : ℕ, b = 32 * Cnat + Kfib + 100 := ⟨_, rfl⟩
  obtain ⟨r, hr4, hr_exp, hr_q⟩ := exists_r_large Bparam
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = 2 ^ r := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 ^ (m ^ 2) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℕ, ℓ = 2 ^ (m ^ 2 - r) := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 8 * m ^ 3 := ⟨_, rfl⟩
  have hm16 : 16 ≤ m := by
    rw [hm_def]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr4
  have hr_lt_m : r < m := hm_def ▸ Nat.lt_two_pow_self
  have hr_le_m2 : r ≤ m ^ 2 := by nlinarith only [hr_lt_m, hm16]
  have hmℓ_eq : m * ℓ = n := by
    rw [hm_def, hℓ_def, hn_def, ← pow_add, Nat.add_sub_of_le hr_le_m2]
  have hℓ1 : 1 ≤ ℓ := hℓ_def ▸ Nat.one_le_two_pow
  have h16ℓ : 16 * ℓ ≤ n := by
    rw [← hmℓ_eq]
    exact Nat.mul_le_mul_right ℓ hm16
  have hℓ_lt_n : ℓ < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hKpos : 1 ≤ K := by
    have hm2 : 1 ≤ m ^ 2 := by nlinarith only [hm16]
    have hm3 : 1 ≤ m ^ 3 := by nlinarith only [hm16, hm2]
    omega
  have hm2_eq : m ^ 2 = 2 ^ (2 * r) := by
    rw [hm_def, ← pow_mul, mul_comm]
  have hm_lt_n : m < n := by
    rw [hn_def]
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ 2 ^ (m ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hm16])
    exact lt_of_lt_of_le h1 h2
  have hKfib_le_m : Kfib + 100 ≤ m := by
    have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr4]
    have hB : Kfib + 100 ≤ Bparam := by omega
    have h1 : Bparam ≤ 4 * Bparam * r ^ 2 := by nlinarith only [hr1]
    have h2 : 4 * Bparam * r ^ 2 ≤ m := hm_def ▸ hr_q
    omega
  obtain ⟨q, Seed, alg, hq_bound, hsucc⟩ := hclaim n ℓ hℓ1 h16ℓ
  -- Compute log₂(n / ℓ) = r exactly and deduce q ≤ Cnat * ℓ * r ^ 2 and 4 * q ≤ n.
  have hndivℓ : (n : ℝ) / (ℓ : ℝ) = (2 : ℝ) ^ r := by
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [div_eq_iff hℓpos.ne']
    have hmul : (n : ℝ) = (m : ℝ) * (ℓ : ℝ) := by exact_mod_cast hmℓ_eq.symm
    rw [hmul, hm_def]; push_cast; ring
  have hlog_eq : Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) = (r : ℝ) := by
    rw [hndivℓ, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog_eq] at hq_bound
  have hq_le_Cnat : (q : ℝ) ≤ (Cnat : ℝ) * (ℓ : ℝ) * (r : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * (r : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hC₀_lt.le hnn
    linarith only [hq_bound, h1]
  have hq_nat : q ≤ Cnat * ℓ * r ^ 2 := by exact_mod_cast hq_le_Cnat
  have hq_le_n4 : 4 * q ≤ n := by
    have h1 : 4 * Cnat * r ^ 2 ≤ m := by
      have hCB : Cnat ≤ Bparam := by omega
      have h2 : 4 * Bparam * r ^ 2 ≤ m := hm_def ▸ hr_q
      nlinarith only [hCB, h2]
    calc 4 * q ≤ 4 * (Cnat * ℓ * r ^ 2) := Nat.mul_le_mul_left 4 hq_nat
      _ = (4 * Cnat * r ^ 2) * ℓ := by ring
      _ ≤ m * ℓ := Nat.mul_le_mul_right ℓ h1
      _ = n := hmℓ_eq
  -- Step 1: Yao's principle gives a deterministic `(Q, L)` succeeding with prob ≥ `p₀`
  -- on `uniformSubset`.
  let algF := alg.toDetAlg
  have hsuccF : algF.SucceedsWithProb ℓ p₀ := hsucc.toDetAlg
  let μI := uniformSubset n ℓ hℓ_lt_n.le
  have hexists_det :
      ∃ s : DetAlg n q,
        p₀ ≤ (μI.toOuterMeasure {I | algF.output s (algF.answerVector I s) = I}).toReal := by
    by_contra hnone
    push Not at hnone
    have havg_lt :
        (∑ s : DetAlg n q, (algF.seedDist s).toReal *
            (μI.toOuterMeasure {I | algF.output s (algF.answerVector I s) = I}).toReal) < p₀ := by
      have hsupp_ne : ∃ s : DetAlg n q, 0 < (algF.seedDist s).toReal := by
        by_contra hall0
        push Not at hall0
        have hzero : ∑ s : DetAlg n q, (algF.seedDist s).toReal = 0 :=
          Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall0 s) ENNReal.toReal_nonneg
        linarith only [hzero, sum_toReal algF.seedDist]
      obtain ⟨s₁, hs₁⟩ := hsupp_ne
      have hstrict :
          (∑ s : DetAlg n q, (algF.seedDist s).toReal *
              (μI.toOuterMeasure {I | algF.output s (algF.answerVector I s) = I}).toReal) <
            ∑ s : DetAlg n q, (algF.seedDist s).toReal * p₀ := by
        refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hnone s).le
          ENNReal.toReal_nonneg) ⟨s₁, Finset.mem_univ s₁,
            mul_lt_mul_of_pos_left (hnone s₁) hs₁⟩
      rw [← Finset.sum_mul, sum_toReal algF.seedDist, one_mul] at hstrict
      exact hstrict
    have havg_ge :
        p₀ ≤ ∑ s : DetAlg n q, (algF.seedDist s).toReal *
            (μI.toOuterMeasure {I | algF.output s (algF.answerVector I s) = I}).toReal := by
      have hswap :
          (∑ s : DetAlg n q, (algF.seedDist s).toReal *
              (μI.toOuterMeasure {I | algF.output s (algF.answerVector I s) = I}).toReal) =
            ∑ I : Finset (Fin n), (μI I).toReal *
              (algF.seedDist.toOuterMeasure
                {s | algF.output s (algF.answerVector I s) = I}).toReal := by
        simp_rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Set.mem_ofPred_eq]; ring
      rw [hswap]
      have hle : ∑ I : Finset (Fin n), (μI I).toReal * p₀ ≤
          ∑ I : Finset (Fin n), (μI I).toReal *
            (algF.seedDist.toOuterMeasure
              {s | algF.output s (algF.answerVector I s) = I}).toReal := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        by_cases hI : I ∈ μI.support
        · have hcard : I.card = ℓ := (mem_support_uniformSubset_iff hℓ_lt_n.le I).mp hI
          have hsp : p₀ ≤ algF.successProb ℓ I :=
            (algF.succeedsWithProb_iff ℓ p₀).mp hsuccF I (by omega)
          rw [algF.successProb_eq_toOuterMeasure] at hsp
          have heq_ev : {s | algF.succeeds ℓ I s} =
              {s | algF.output s (algF.answerVector I s) = I} := by
            ext s
            simp only [Set.mem_ofPred_eq, algF.succeeds_iff]
            constructor
            · rintro ⟨hc, hsub⟩; exact Finset.eq_of_subset_of_card_le hsub (by omega)
            · intro h; rw [h]; exact ⟨hcard, Finset.Subset.refl I⟩
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rwa [heq_ev] at hsp
        · have hzero : μI I = 0 := (PMF.apply_eq_zero_iff μI I).mpr hI
          simp [hzero]
      rw [← Finset.sum_mul, sum_toReal μI, one_mul] at hle
      exact hle
    linarith only [havg_lt, havg_ge]
  obtain ⟨s₀, hs₀⟩ := hexists_det
  let Q : Fin q → Finset (Fin n) := algF.tests s₀
  let L : (Fin q → Bool) → Finset (Fin n) := algF.output s₀
  let A : Finset (Fin n) → Finset (Fin n) := fun I ↦
    I.filter fun x ↦ ∀ t : Fin q, x ∈ Q t → ¬ Disjoint (Q t \ {x}) I
  let Z : Finset (Fin n) → Finset (Fin n) := fun I ↦
    (Finset.univ \ I).filter fun y ↦ ∀ t : Fin q, y ∈ Q t → ¬ Disjoint (Q t) I
  have hfiber := det_success_le_fiber_bound hℓ_lt_n.le Q L Kfib
  have hdet_le : p₀ ≤ 1 / ((Kfib : ℝ) + 1) +
      (μI.toOuterMeasure {I | (A I).card = 0 ∨ (Z I).card < Kfib}).toReal := by
    have hrew : (μI.toOuterMeasure {I | algF.output s₀ (algF.answerVector I s₀) = I}).toReal =
        (μI.toOuterMeasure {I | L (fun t ↦ testResult I (Q t)) = I}).toReal := by
      congr 2; ext I
      simp only [Set.mem_ofPred_eq, L, Q]
      have : algF.answerVector I s₀ = fun t ↦ testResult I (algF.tests s₀ t) := by
        funext t; exact algF.answerVector_apply I s₀ t
      rw [this]
    rw [hrew] at hs₀
    exact hs₀.trans hfiber
  -- Step 2: Move to i.i.d. Bernoulli(p) with p = ℓ / n = 1 / m.
  have hp_mem : ((ℓ : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hℓ_pos.le hn_pos.le,
      (div_le_one hn_pos).mpr (by exact_mod_cast hℓ_lt_n.le)⟩
  let p : unitInterval := ⟨(ℓ : ℝ) / (n : ℝ), hp_mem⟩
  have hp_eq_m : (p : ℝ) = (m : ℝ)⁻¹ := by
    change (ℓ : ℝ) / (n : ℝ) = (m : ℝ)⁻¹
    rw [div_eq_iff hn_pos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hm_pos.ne']
    exact_mod_cast hmℓ_eq.symm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by rw [hp_eq_m]; positivity
  have hp_lt1 : (p : ℝ) < 1 := by
    rw [hp_eq_m]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
  have hp_le_1sub : (p : ℝ) ≤ 1 - (p : ℝ) := by
    rw [hp_eq_m]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hinv : (m : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm2
    linarith only [hinv]
  have hcond := uniformSubset_prob_le_mul_bernDist hℓ1 hℓ_lt_n p rfl
    (fun I ↦ (A I).card = 0 ∨ (Z I).card < Kfib)
  -- Step 3: Split tests by threshold K = 8 * m ^ 3.
  let Tsmall : Finset (Fin q) := Finset.univ.filter fun t ↦ (Q t).card < K
  let Tlarge : Finset (Fin q) := Finset.univ.filter fun t ↦ K ≤ (Q t).card
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  -- Step 3a: Large tests fail with probability ≤ 1 / n ^ 5.
  let Elarge : (Fin n → Bool) → Prop := fun v ↦
    ∀ t ∈ Tlarge, ∀ x ∈ Q t, ¬ Disjoint (Q t \ {x}) (vecToSet v)
  have hprob_not_Elarge :
      ((bernDist n p).toOuterMeasure {v | ¬ Elarge v}).toReal ≤ ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
    have hbad_pair : ∀ t ∈ Tlarge, ∀ x ∈ Q t,
        ((bernDist n p).toOuterMeasure
          {v | Disjoint (Q t \ {x}) (vecToSet v)}).toReal ≤ ((n : ℝ) ^ (7 : ℕ))⁻¹ := by
      intro t ht x hx
      have hcard_ge : 7 * m ^ 3 ≤ (Q t \ {x}).card := by
        have htK : K ≤ (Q t).card := (Finset.mem_filter.mp ht).2
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]
        have hm2 : 1 ≤ m ^ 2 := by nlinarith only [hm16]
        have hm3 : 1 ≤ m ^ 3 := by nlinarith only [hm16, hm2]
        omega
      have hev : {v : Fin n → Bool | Disjoint (Q t \ {x}) (vecToSet v)} =
          {v : Fin n → Bool | ∀ i ∈ Q t \ {x}, v i = false} := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.disjoint_left, mem_vecToSet]
        constructor
        · intro h i hi; cases hv : v i with
          | false => rfl
          | true => exact (h hi hv).elim
        · intro h i hi hv; rw [h i hi] at hv; exact Bool.noConfusion hv
      rw [hev, bernDist_prob_disjoint]
      have h1p_le : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(p : ℝ))]
      have h1p_nn : 0 ≤ 1 - (p : ℝ) := by linarith only [hp_lt1]
      calc (1 - (p : ℝ)) ^ (Q t \ {x}).card
          ≤ (Real.exp (-(p : ℝ))) ^ (Q t \ {x}).card := pow_le_pow_left₀ h1p_nn h1p_le _
        _ = Real.exp (-(((Q t \ {x}).card : ℝ) * (p : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-((7 * m ^ 2 : ℕ) : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hgeR : ((7 * m ^ 3 : ℕ) : ℝ) ≤ ((Q t \ {x}).card : ℝ) :=
              Nat.cast_le.mpr hcard_ge
            rw [hp_eq_m]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have hsimp : ((7 * m ^ 3 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ((7 * m ^ 2 : ℕ) : ℝ) := by
              push_cast; field_simp [hm_pos.ne']
            have hmul := mul_le_mul_of_nonneg_right hgeR (inv_nonneg.mpr hm_pos.le)
            linarith only [hsimp, hmul]
        _ ≤ ((2 : ℝ)⁻¹) ^ (7 * m ^ 2) := by
            rw [Real.exp_neg, ← mul_one ((7 * m ^ 2 : ℕ) : ℝ), Real.exp_nat_mul, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) (7 * m ^ 2)
        _ = ((n : ℝ) ^ (7 : ℕ))⁻¹ := by
            rw [inv_pow]
            congr 1
            rw [hn_def]
            push_cast
            rw [← pow_mul]
            congr 1; ring
    have hunion :
        ((bernDist n p).toOuterMeasure {v | ¬ Elarge v}).toReal ≤
          ∑ t ∈ Tlarge, ∑ x ∈ Q t,
            ((bernDist n p).toOuterMeasure {v | Disjoint (Q t \ {x}) (vecToSet v)}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      have hpoint : ∀ v : Fin n → Bool,
          (bernDist n p v).toReal * (if v ∈ {v | ¬ Elarge v} then (1 : ℝ) else 0) ≤
            ∑ t ∈ Tlarge, ∑ x ∈ Q t, (bernDist n p v).toReal *
              if Disjoint (Q t \ {x}) (vecToSet v) then (1 : ℝ) else 0 := by
        intro v
        by_cases hE : Elarge v
        · simp only [Set.mem_ofPred_eq, hE, not_true_eq_false, ite_false, mul_zero]
          refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ ?_
          split_ifs <;> positivity
        · simp only [Set.mem_ofPred_eq, hE, not_false_eq_true, ite_true, mul_one]
          have hex : ∃ t ∈ Tlarge, ∃ x ∈ Q t, Disjoint (Q t \ {x}) (vecToSet v) := by
            dsimp only [Elarge] at hE
            push Not at hE
            exact hE
          obtain ⟨t₀, ht₀, x₀, hx₀, hdisj₀⟩ := hex
          have h1 : (bernDist n p v).toReal ≤
              ∑ x ∈ Q t₀, (bernDist n p v).toReal *
                if Disjoint (Q t₀ \ {x}) (vecToSet v) then (1 : ℝ) else 0 := by
            have hle := Finset.single_le_sum
              (f := fun x ↦ (bernDist n p v).toReal *
                if Disjoint (Q t₀ \ {x}) (vecToSet v) then (1 : ℝ) else 0)
              (fun x _ ↦ by split_ifs <;> positivity) hx₀
            simpa [hdisj₀] using hle
          have h2 := Finset.single_le_sum
            (f := fun t ↦ ∑ x ∈ Q t, (bernDist n p v).toReal *
              if Disjoint (Q t \ {x}) (vecToSet v) then (1 : ℝ) else 0)
            (fun t _ ↦ Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity) ht₀
          exact h1.trans h2
      calc ∑ v : Fin n → Bool,
              (bernDist n p v).toReal * (if v ∈ {v | ¬ Elarge v} then (1 : ℝ) else 0)
          ≤ ∑ v : Fin n → Bool, ∑ t ∈ Tlarge, ∑ x ∈ Q t,
              (bernDist n p v).toReal *
                (if Disjoint (Q t \ {x}) (vecToSet v) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun v _ ↦ hpoint v
        _ = ∑ t ∈ Tlarge, ∑ v : Fin n → Bool, ∑ x ∈ Q t,
              (bernDist n p v).toReal *
                (if Disjoint (Q t \ {x}) (vecToSet v) then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ t ∈ Tlarge, ∑ x ∈ Q t, ∑ v : Fin n → Bool,
              (bernDist n p v).toReal *
                (if Disjoint (Q t \ {x}) (vecToSet v) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
        _ = ∑ t ∈ Tlarge, ∑ x ∈ Q t,
              ((bernDist n p).toOuterMeasure {v | Disjoint (Q t \ {x}) (vecToSet v)}).toReal := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
    have hsum_le :
        (∑ t ∈ Tlarge, ∑ x ∈ Q t,
            ((bernDist n p).toOuterMeasure {v | Disjoint (Q t \ {x}) (vecToSet v)}).toReal) ≤
          ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
      calc ∑ t ∈ Tlarge, ∑ x ∈ Q t,
              ((bernDist n p).toOuterMeasure {v | Disjoint (Q t \ {x}) (vecToSet v)}).toReal
          ≤ ∑ t ∈ Tlarge, ∑ _x ∈ Q t, ((n : ℝ) ^ (7 : ℕ))⁻¹ :=
            Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun x hx ↦ hbad_pair t ht x hx
        _ = ∑ t ∈ Tlarge, ((Q t).card : ℝ) * ((n : ℝ) ^ (7 : ℕ))⁻¹ := by simp
        _ ≤ ∑ _t ∈ Tlarge, (n : ℝ) * ((n : ℝ) ^ (7 : ℕ))⁻¹ := by
            refine Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Q t).card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (Q t)
            exact_mod_cast hle
        _ = (Tlarge.card : ℝ) * ((n : ℝ) * ((n : ℝ) ^ (7 : ℕ))⁻¹) := by simp
        _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) ^ (7 : ℕ))⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hT : Tlarge.card ≤ q := by
              simpa [Fintype.card_fin] using Finset.card_le_univ Tlarge
            exact_mod_cast (by omega : Tlarge.card ≤ n)
        _ = ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
            field_simp [hn_pos.ne']
    exact hunion.trans hsum_le
  -- Step 3b: Prune high small-degree vertices and restricted singletons.
  let deg : Fin n → ℕ := fun z ↦ (Tsmall.filter fun t ↦ z ∈ Q t).card
  have hsum_deg : ∑ z : Fin n, deg z ≤ q * K := by
    have hswap : ∑ z : Fin n, deg z = ∑ t ∈ Tsmall, (Q t).card := by
      simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun z : Fin n ↦ z ∈ Q t) = Q t := by ext z; simp
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hswap]
    calc ∑ t ∈ Tsmall, (Q t).card
        ≤ ∑ _t ∈ Tsmall, K := Finset.sum_le_sum fun t ht ↦ (Finset.mem_filter.mp ht).2.le
      _ = Tsmall.card * K := by simp
      _ ≤ q * K := Nat.mul_le_mul_right K (by
          simpa [Fintype.card_fin] using Finset.card_le_univ Tsmall)
  let H : Finset (Fin n) := Finset.univ.filter fun z ↦ 25 * K < deg z
  have hH_card : 100 * H.card ≤ n := by
    have h1 : (25 * K) * H.card ≤ q * K := by
      calc (25 * K) * H.card = ∑ _z ∈ H, (25 * K) := by simp [mul_comm]
        _ ≤ ∑ z ∈ H, deg z := Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2.le
        _ ≤ ∑ z : Fin n, deg z :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ q * K := hsum_deg
    have h2 : 25 * H.card ≤ q := by
      have : (25 * H.card) * K ≤ q * K := by nlinarith only [h1]
      exact Nat.le_of_mul_le_mul_right this hKpos
    omega
  let V : Finset (Fin n) := Finset.univ \ H
  let Q' : Fin q → Finset (Fin n) := fun t ↦ Q t ∩ V
  let U' : Finset (Fin n) := V.filter fun x ↦ ∀ t ∈ Tsmall, Q' t ≠ {x}
  have hU'_card : n ≤ 2 * U'.card := by
    let T1 : Finset (Fin q) := Tsmall.filter fun t ↦ (Q' t).card = 1
    have hsub : V \ U' ⊆ T1.biUnion Q' := by
      intro x hx
      have hxV := (Finset.mem_sdiff.mp hx).1
      have hxnotU := (Finset.mem_sdiff.mp hx).2
      have hex : ∃ t ∈ Tsmall, Q' t = {x} := by
        by_contra hall
        push Not at hall
        exact hxnotU (Finset.mem_filter.mpr ⟨hxV, hall⟩)
      obtain ⟨t, ht, hQt⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, ?_⟩
      · rw [hQt, Finset.card_singleton]
      · rw [hQt]; exact Finset.mem_singleton_self x
    have hrem : (V \ U').card ≤ q := by
      calc (V \ U').card ≤ (T1.biUnion Q').card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ T1, (Q' t).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ T1, 1 := Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        _ = T1.card := by simp
        _ ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ T1
    have hU'_sub_V : U' ⊆ V := Finset.filter_subset _ _
    have hV_card : V.card = n - H.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hdiff : (V \ U').card = V.card - U'.card := Finset.card_sdiff_of_subset hU'_sub_V
    have hU'_le_V : U'.card ≤ V.card := Finset.card_le_card hU'_sub_V
    omega
  -- Step 3c: FKG lower bound on small-test disguise events and Markov pruning.
  let Tx : Fin n → Finset (Fin q) := fun x ↦ Tsmall.filter fun t ↦ x ∈ Q' t
  let D' : Fin n → (Fin n → Bool) → Prop := fun x v ↦
    ∀ t ∈ Tx x, ∃ y ∈ Q' t \ {x}, v y = true
  let w : Fin n → ℝ := fun x ↦
    ∑ t ∈ Tx x, Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1)))
  have hcard_Q'_ge2 : ∀ x ∈ U', ∀ t ∈ Tx x, 2 ≤ (Q' t).card := by
    intro x hx t ht
    have hxQt : x ∈ Q' t := (Finset.mem_filter.mp ht).2
    have hne : Q' t ≠ {x} := (Finset.mem_filter.mp hx).2 t (Finset.mem_filter.mp ht).1
    have h1 : 1 ≤ (Q' t).card := Finset.one_le_card.mpr ⟨x, hxQt⟩
    by_contra hlt
    have hcard1 : (Q' t).card = 1 := by omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxQt)
    exact hne (hxy ▸ hy)
  have hw_nonneg : ∀ x ∈ U', 0 ≤ w x := by
    intro x hx
    refine Finset.sum_nonneg fun t ht ↦ Real.log_nonneg ?_
    have hk2 := hcard_Q'_ge2 x hx t ht
    have h1p_pos : 0 < 1 - (p : ℝ) := by linarith only [hp_lt1]
    have h1p_lt1 : 1 - (p : ℝ) < 1 := by linarith only [hp_pos]
    have hpow_lt1 : (1 - (p : ℝ)) ^ ((Q' t).card - 1) < 1 :=
      pow_lt_one₀ h1p_pos.le h1p_lt1 (by omega)
    have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ ((Q' t).card - 1) := by positivity
    rw [one_le_div (by linarith only [hpow_lt1])]
    linarith only [hpow_nn]
  have hFKG_x :
      ∀ x ∈ U', Real.exp (-w x) ≤ ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
    intro x hx
    have hmono : ∀ t ∈ Tx x, ∀ v₁ v₂ : Fin n → Bool,
        (∀ i, v₁ i = true → v₂ i = true) →
        (∃ y ∈ Q' t \ {x}, v₁ y = true) → (∃ y ∈ Q' t \ {x}, v₂ y = true) := by
      intro _ _ v₁ v₂ hvw ⟨y, hy, hv₁⟩
      exact ⟨y, hy, hvw y hv₁⟩
    have hfkg := harris_fkg_finset p (Tx x) (fun t v ↦ ∃ y ∈ Q' t \ {x}, v y = true) hmono
    have hterm : ∀ t ∈ Tx x,
        Real.exp (-Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1)))) =
          ((bernDist n p).toOuterMeasure {v | ∃ y ∈ Q' t \ {x}, v y = true}).toReal := by
      intro t ht
      have hk2 := hcard_Q'_ge2 x hx t ht
      have hxQt : x ∈ Q' t := (Finset.mem_filter.mp ht).2
      have h1p_pos : 0 < 1 - (p : ℝ) := by linarith only [hp_lt1]
      have h1p_lt1 : 1 - (p : ℝ) < 1 := by linarith only [hp_pos]
      have hpow_lt1 : (1 - (p : ℝ)) ^ ((Q' t).card - 1) < 1 :=
        pow_lt_one₀ h1p_pos.le h1p_lt1 (by omega)
      have hdenom_pos : 0 < 1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1) := by linarith only [hpow_lt1]
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      have hcompl := toOuterMeasure_toReal_add_compl (bernDist n p)
        {v | ∃ y ∈ Q' t \ {x}, v y = true}
      have hset : ({v : Fin n → Bool | ∃ y ∈ Q' t \ {x}, v y = true})ᶜ =
          {v : Fin n → Bool | ∀ y ∈ Q' t \ {x}, v y = false} := by
        ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
        constructor
        · intro h y hy; cases hv : v y with
          | false => rfl
          | true => exact (h y hy hv).elim
        · intro h y hy hv; rw [h y hy] at hv; exact Bool.noConfusion hv
      rw [hset, bernDist_prob_disjoint,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxQt),
        Finset.card_singleton] at hcompl
      linarith only [hcompl]
    have hexp_prod : Real.exp (-w x) =
        ∏ t ∈ Tx x, ((bernDist n p).toOuterMeasure {v | ∃ y ∈ Q' t \ {x}, v y = true}).toReal := by
      dsimp only [w]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl hterm
    rw [hexp_prod]
    exact hfkg
  have hsum_w : ∑ x ∈ U', w x ≤ 2 * (Cnat : ℝ) * (n : ℝ) * (r : ℝ) ^ 2 := by
    have hswap : ∑ x ∈ U', w x =
        ∑ t ∈ Tsmall, ((U' ∩ Q' t).card : ℝ) *
          Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1))) := by
      simp only [w, Tx, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : U'.filter (fun x ↦ x ∈ Q' t) = U' ∩ Q' t := by ext x; simp
      rw [hfilt]
    rw [hswap]
    have hterm_le : ∀ t ∈ Tsmall,
        ((U' ∩ Q' t).card : ℝ) * Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1))) ≤
          2 * (m : ℝ) := by
      intro t ht
      by_cases hne : (U' ∩ Q' t).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hxU' := (Finset.mem_inter.mp hx).1
        have hxQt := (Finset.mem_inter.mp hx).2
        have hk2 : 2 ≤ (Q' t).card := hcard_Q'_ge2 x hxU' t (Finset.mem_filter.mpr ⟨ht, hxQt⟩)
        have h1p_pos : 0 < 1 - (p : ℝ) := by linarith only [hp_lt1]
        have h1p_lt1 : 1 - (p : ℝ) < 1 := by linarith only [hp_pos]
        have hpow_lt1 : (1 - (p : ℝ)) ^ ((Q' t).card - 1) < 1 :=
          pow_lt_one₀ h1p_pos.le h1p_lt1 (by omega)
        have hlog_nn : 0 ≤ Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1))) := by
          refine Real.log_nonneg ?_
          rw [one_le_div (by linarith only [hpow_lt1])]
          linarith only [pow_nonneg h1p_pos.le ((Q' t).card - 1)]
        have hcard_le : ((U' ∩ Q' t).card : ℝ) ≤ ((Q' t).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        have hcost := mul_log_inv_one_sub_pow_le hk2 hp_pos hp_lt1
        have h2p : 2 / (p : ℝ) = 2 * (m : ℝ) := by rw [hp_eq_m, div_inv_eq_mul]
        rw [h2p] at hcost
        exact (mul_le_mul_of_nonneg_right hcard_le hlog_nn).trans hcost
      · have h0 : (U' ∩ Q' t).card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hne)
        rw [h0, Nat.cast_zero, zero_mul]
        positivity
    have hTsmall_le : (Tsmall.card : ℝ) ≤ (q : ℝ) := by
      have : Tsmall.card ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ Tsmall
      exact_mod_cast this
    calc ∑ t ∈ Tsmall, ((U' ∩ Q' t).card : ℝ) *
            Real.log (1 / (1 - (1 - (p : ℝ)) ^ ((Q' t).card - 1)))
        ≤ ∑ _t ∈ Tsmall, 2 * (m : ℝ) := Finset.sum_le_sum hterm_le
      _ = (Tsmall.card : ℝ) * (2 * (m : ℝ)) := by simp
      _ ≤ (q : ℝ) * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_right hTsmall_le (by positivity)
      _ ≤ ((Cnat : ℝ) * (ℓ : ℝ) * (r : ℝ) ^ 2) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_le_Cnat (by positivity)
      _ = 2 * (Cnat : ℝ) * ((m : ℝ) * (ℓ : ℝ)) * (r : ℝ) ^ 2 := by ring
      _ = 2 * (Cnat : ℝ) * (n : ℝ) * (r : ℝ) ^ 2 := by
          have hmℓR : (m : ℝ) * (ℓ : ℝ) = (n : ℝ) := by exact_mod_cast hmℓ_eq
          rw [hmℓR]
  let U'₁ : Finset (Fin n) := U'.filter fun x ↦ w x ≤ 8 * (Cnat : ℝ) * (r : ℝ) ^ 2
  have hU'₁_card : n ≤ 4 * U'₁.card := by
    have hbad_card : 4 * (U' \ U'₁).card ≤ n := by
      have hpos : (0 : ℝ) < 8 * (Cnat : ℝ) * (r : ℝ) ^ 2 := by positivity
      have hsum_bad :
          (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) * ((U' \ U'₁).card : ℝ) ≤
            2 * (Cnat : ℝ) * (n : ℝ) * (r : ℝ) ^ 2 := by
        calc (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) * ((U' \ U'₁).card : ℝ)
            = ∑ _x ∈ U' \ U'₁, (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) := by simp [mul_comm]
          _ ≤ ∑ x ∈ U' \ U'₁, w x := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxU := (Finset.mem_sdiff.mp hx).1
              have hxNot := (Finset.mem_sdiff.mp hx).2
              have hgt : ¬ w x ≤ 8 * (Cnat : ℝ) * (r : ℝ) ^ 2 := fun hle ↦
                hxNot (Finset.mem_filter.mpr ⟨hxU, hle⟩)
              linarith only [lt_of_not_ge hgt]
          _ ≤ ∑ x ∈ U', w x := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun x hx _ ↦ hw_nonneg x hx
          _ ≤ 2 * (Cnat : ℝ) * (n : ℝ) * (r : ℝ) ^ 2 := hsum_w
      have hR : (4 : ℝ) * ((U' \ U'₁).card : ℝ) ≤ (n : ℝ) := by
        have hfac : (2 * (Cnat : ℝ) * (r : ℝ) ^ 2) * (4 * ((U' \ U'₁).card : ℝ)) ≤
            (2 * (Cnat : ℝ) * (r : ℝ) ^ 2) * (n : ℝ) := by linarith only [hsum_bad]
        exact le_of_mul_le_mul_left hfac (by positivity)
      exact_mod_cast hR
    have hsub : U'₁ ⊆ U' := Finset.filter_subset _ _
    have hdiff : (U' \ U'₁).card = U'.card - U'₁.card := Finset.card_sdiff_of_subset hsub
    have hle : U'₁.card ≤ U'.card := Finset.card_le_card hsub
    omega
  let ρ : ℝ := Real.exp (-(8 * (Cnat : ℝ) * (r : ℝ) ^ 2))
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hD'_ge_ρ : ∀ x ∈ U'₁, ρ ≤ ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
    intro x hx
    have hxU' := (Finset.mem_filter.mp hx).1
    have hwx := (Finset.mem_filter.mp hx).2
    have h1 : ρ ≤ Real.exp (-w x) := Real.exp_le_exp.mpr (by linarith only [hwx])
    exact h1.trans (hFKG_x x hxU')
  -- Step 3d: 2-hop neighborhoods and greedy pairwise-disjoint subset S ⊆ U'₁.
  let N : Fin n → Finset (Fin n) := fun x ↦ insert x ((Tx x).biUnion Q')
  have hN_sub_V : ∀ x ∈ V, N x ⊆ V := by
    intro x hxV z hz
    simp only [N, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | ⟨t, _, hzt⟩
    · exact hxV
    · exact (Finset.mem_inter.mp hzt).2
  have hN_card_le : ∀ x ∈ V, (N x).card ≤ 26 * K ^ 2 := by
    intro x hxV
    have hxnotH : x ∉ H := (Finset.mem_sdiff.mp hxV).2
    have hdegx : deg x ≤ 25 * K := by
      by_contra hgt
      exact hxnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
    have hTx_le : (Tx x).card ≤ 25 * K := by
      have hsub : Tx x ⊆ Tsmall.filter fun t ↦ x ∈ Q t := fun t ht ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
          (Finset.mem_inter.mp (Finset.mem_filter.mp ht).2).1⟩
      exact (Finset.card_le_card hsub).trans hdegx
    have hbi : ((Tx x).biUnion Q').card ≤ 25 * K ^ 2 := by
      calc ((Tx x).biUnion Q').card
          ≤ ∑ t ∈ Tx x, (Q' t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Tx x, K := Finset.sum_le_sum fun t ht ↦
            (Finset.card_le_card Finset.inter_subset_left).trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.le
        _ = (Tx x).card * K := by simp
        _ ≤ (25 * K) * K := Nat.mul_le_mul_right K hTx_le
        _ = 25 * K ^ 2 := by ring
    calc (N x).card ≤ ((Tx x).biUnion Q').card + 1 := Finset.card_insert_le _ _
      _ ≤ 25 * K ^ 2 + 1 := Nat.add_le_add_right hbi 1
      _ ≤ 26 * K ^ 2 := by nlinarith only [hKpos]
  have hconflict_le : ∀ x ∈ U'₁,
      (U'₁.filter fun y ↦ ¬ Disjoint (N x) (N y)).card ≤ 676 * K ^ 4 := by
    intro x hx
    have hxV : x ∈ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hsub : (U'₁.filter fun y ↦ ¬ Disjoint (N x) (N y)) ⊆ (N x).biUnion N := by
      intro y hy
      have hy_not := (Finset.mem_filter.mp hy).2
      obtain ⟨z, hzNx, hzNy⟩ := Finset.not_disjoint_iff.mp hy_not
      refine Finset.mem_biUnion.mpr ⟨z, hzNx, ?_⟩
      simp only [N, Finset.mem_insert, Finset.mem_biUnion] at hzNy ⊢
      rcases hzNy with rfl | ⟨t, ht, hzt⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨t, ?_, (Finset.mem_filter.mp ht).2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hzt⟩
    calc (U'₁.filter fun y ↦ ¬ Disjoint (N x) (N y)).card
        ≤ ((N x).biUnion N).card := Finset.card_le_card hsub
      _ ≤ ∑ z ∈ N x, (N z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ N x, 26 * K ^ 2 :=
          Finset.sum_le_sum fun z hz ↦ hN_card_le z (hN_sub_V x hxV hz)
      _ = (N x).card * (26 * K ^ 2) := by simp
      _ ≤ (26 * K ^ 2) * (26 * K ^ 2) := Nat.mul_le_mul_right _ (hN_card_le x hxV)
      _ = 676 * K ^ 4 := by ring
  have h676_pos : 1 ≤ 676 * K ^ 4 := by
    have hK2 : 1 ≤ K ^ 2 := by nlinarith only [hKpos]
    have hK4 : 1 ≤ K ^ 4 := by nlinarith only [hK2]
    nlinarith only [hK4]
  obtain ⟨S, hS_sub, hS_disj, hS_card⟩ :=
    exists_pairwiseDisjoint_subset N (676 * K ^ 4) h676_pos U'₁.card U'₁
      le_rfl hconflict_le
  have hS_lower : n ≤ 2704 * K ^ 4 * S.card := by
    have : 4 * U'₁.card ≤ 4 * (676 * K ^ 4 * S.card) := Nat.mul_le_mul_left 4 hS_card
    linarith only [hU'₁_card, this]
  -- Step 3e: Independence across S and disjoint blocks of size M = S.card / Kfib.
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = S.card / Kfib := ⟨_, rfl⟩
  have hM_mul_le : Kfib * M ≤ S.card := hM_def ▸ Nat.mul_div_le S.card Kfib
  have hM_le_S : M ≤ S.card := by
    calc M = 1 * M := (one_mul M).symm
      _ ≤ Kfib * M := Nat.mul_le_mul_right M hKfib_pos
      _ ≤ S.card := hM_mul_le
  have hM_p_ρ : (5 * m ^ 2 : ℝ) ≤ (M : ℝ) * ((p : ℝ) * ρ) := by
    -- Show 2 * Kfib * (2704 * K^4) * (5 * m^2) * m * exp(8 * Cnat * r^2) ≤ n.
    have hexp_pow : Real.exp (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) ≤ (2 : ℝ) ^ (16 * Cnat * r ^ 2) := by
      have he4 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := by
        have h := Real.exp_one_lt_d9
        norm_num at h ⊢
        linarith only [h]
      have hrew : (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) = ((8 * Cnat * r ^ 2 : ℕ) : ℝ) * 1 := by
        push_cast; ring
      rw [hrew, Real.exp_nat_mul]
      calc (Real.exp 1) ^ (8 * Cnat * r ^ 2)
          ≤ ((2 : ℝ) ^ (2 : ℕ)) ^ (8 * Cnat * r ^ 2) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he4 _
        _ = (2 : ℝ) ^ (16 * Cnat * r ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hcoeff_pow :
        2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m ≤ 2 ^ (30 + 16 * r) := by
      have h2704 : 2 * 2704 * 8 ^ 4 * 5 ≤ 2 ^ 30 := by norm_num
      have hK4 : K ^ 4 = 8 ^ 4 * m ^ 12 := by rw [hK_def]; ring
      have hKfib_m : Kfib ≤ m := by omega
      have h1 : 2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m ≤
          (2 * 2704 * 8 ^ 4 * 5) * m ^ 16 := by
        rw [hK4]
        have hrew1 : 2 * Kfib * (2704 * (8 ^ 4 * m ^ 12)) * (5 * m ^ 2) * m =
            (2 * 2704 * 8 ^ 4 * 5) * (Kfib * m ^ 15) := by ring
        have hrew2 : (2 * 2704 * 8 ^ 4 * 5) * m ^ 16 =
            (2 * 2704 * 8 ^ 4 * 5) * (m * m ^ 15) := by ring
        rw [hrew1, hrew2]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKfib_m)
      have hm16_pow : m ^ 16 = 2 ^ (16 * r) := by rw [hm_def, ← pow_mul]; ring_nf
      calc 2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m
          ≤ (2 * 2704 * 8 ^ 4 * 5) * m ^ 16 := h1
        _ ≤ 2 ^ 30 * 2 ^ (16 * r) := by
            rw [hm16_pow]; exact Nat.mul_le_mul_right _ h2704
        _ = 2 ^ (30 + 16 * r) := (pow_add 2 30 (16 * r)).symm
    have hexp_sum : 30 + 16 * r + 16 * Cnat * r ^ 2 ≤ m ^ 2 := by
      have hr2 : 16 ≤ r ^ 2 := by nlinarith only [hr4]
      have h1 : 30 + 16 * r + 16 * Cnat * r ^ 2 ≤ Bparam * (r + 1) ^ 2 + 100 := by
        have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
        have hBC : 32 * Cnat + 100 ≤ Bparam := by omega
        nlinarith only [hBC, hr4, this]
      rw [hm2_eq]
      exact h1.trans hr_exp
    have hprod_le_n :
        (2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4) * (5 * (m : ℝ) ^ 2) * (m : ℝ) *
            Real.exp (8 * (Cnat : ℝ) * (r : ℝ) ^ 2) ≤ (n : ℝ) := by
      have hcoeffR :
          (2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4) * (5 * (m : ℝ) ^ 2) * (m : ℝ) ≤
            (2 : ℝ) ^ (30 + 16 * r) := by
        exact_mod_cast hcoeff_pow
      calc (2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4) * (5 * (m : ℝ) ^ 2) * (m : ℝ) *
              Real.exp (8 * (Cnat : ℝ) * (r : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (30 + 16 * r) * (2 : ℝ) ^ (16 * Cnat * r ^ 2) :=
            mul_le_mul hcoeffR hexp_pow (Real.exp_pos _).le (by positivity)
        _ = (2 : ℝ) ^ (30 + 16 * r + 16 * Cnat * r ^ 2) := (pow_add (2 : ℝ) _ _).symm
        _ ≤ (2 : ℝ) ^ (m ^ 2) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp_sum
        _ = (n : ℝ) := by rw [hn_def]; push_cast; rfl
    -- Deduce 2 * Kfib ≤ S.card, hence S.card ≤ 2 * Kfib * M.
    have h2Kfib_le_S : 2 * Kfib ≤ S.card := by
      have h1 : 2 * Kfib * (2704 * K ^ 4) ≤ n := by
        have h2 : 2 * Kfib * (2704 * K ^ 4) ≤
            2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m := by
          have hm2 : 1 ≤ m ^ 2 := by nlinarith only [hm16]
          have hm3 : 1 ≤ 5 * m ^ 2 * m := by nlinarith only [hm16, hm2]
          have hrew : 2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m =
              (2 * Kfib * (2704 * K ^ 4)) * (5 * m ^ 2 * m) := by ring
          rw [hrew]
          exact Nat.le_mul_of_pos_right _ (by omega)
        have h3 : 2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m ≤ n := by
          calc 2 * Kfib * (2704 * K ^ 4) * (5 * m ^ 2) * m
              ≤ 2 ^ (30 + 16 * r) := hcoeff_pow
            _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = n := hn_def.symm
        exact h2.trans h3
      have hpos : 0 < 2704 * K ^ 4 := by positivity
      have h2 : (2 * Kfib) * (2704 * K ^ 4) ≤ S.card * (2704 * K ^ 4) := by
        linarith only [h1, hS_lower]
      exact Nat.le_of_mul_le_mul_right h2 hpos
    have hS_le_2KfibM : S.card ≤ 2 * Kfib * M := by
      have hdiv : S.card < Kfib * (M + 1) := by
        rw [hM_def, mul_add, mul_one, mul_comm Kfib]
        exact Nat.lt_div_mul_add (by omega)
      have hM1 : 1 ≤ M := by
        rw [hM_def]
        exact Nat.div_pos (by omega) hKfib_pos
      nlinarith only [hdiv, hM1, hKfib_pos]
    have hS_R : (n : ℝ) ≤ (2704 * (K : ℝ) ^ 4) * ((2 : ℝ) * (Kfib : ℝ) * (M : ℝ)) := by
      have hnat : n ≤ 2704 * K ^ 4 * (2 * Kfib * M) :=
        hS_lower.trans (Nat.mul_le_mul_left _ hS_le_2KfibM)
      exact_mod_cast hnat
    have hfinal :
        (5 * (m : ℝ) ^ 2) * ((m : ℝ) * Real.exp (8 * (Cnat : ℝ) * (r : ℝ) ^ 2)) ≤ (M : ℝ) := by
      have hpos_fac : (0 : ℝ) < (2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4) := by positivity
      have hmul :
          ((2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4)) *
              ((5 * (m : ℝ) ^ 2) * ((m : ℝ) * Real.exp (8 * (Cnat : ℝ) * (r : ℝ) ^ 2))) ≤
            ((2 : ℝ) * (Kfib : ℝ) * (2704 * (K : ℝ) ^ 4)) * (M : ℝ) := by
        linarith only [hprod_le_n, hS_R]
      exact le_of_mul_le_mul_left hmul hpos_fac
    rw [hp_eq_m]
    dsimp only [ρ]
    rw [Real.exp_neg, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hfinal
  let A' : Fin n → (Fin n → Bool) → Prop := fun x v ↦ v x = true ∧ D' x v
  let Z' : Fin n → (Fin n → Bool) → Prop := fun x v ↦ v x = false ∧ D' x v
  have hD'_loc : ∀ x : Fin n, ∀ v₁ v₂ : Fin n → Bool,
      (∀ i ∈ N x \ {x}, v₁ i = v₂ i) → (D' x v₁ ↔ D' x v₂) := by
    intro x v₁ v₂ hvw
    refine forall₂_congr fun t ht ↦ exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
    have hyN : y ∈ N x \ {x} := by
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hy).2⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t, ht, (Finset.mem_sdiff.mp hy).1⟩)
    rw [hvw y hyN]
  have hA'_loc : ∀ x ∈ S, ∀ v₁ v₂ : Fin n → Bool,
      (∀ i ∈ N x, v₁ i = v₂ i) → (A' x v₁ ↔ A' x v₂) := by
    intro x _ v₁ v₂ hvw
    refine and_congr ?_ (hD'_loc x v₁ v₂ fun i hi ↦ hvw i (Finset.mem_sdiff.mp hi).1)
    rw [hvw x (Finset.mem_insert_self x _)]
  have hZ'_loc : ∀ x ∈ S, ∀ v₁ v₂ : Fin n → Bool,
      (∀ i ∈ N x, v₁ i = v₂ i) → (Z' x v₁ ↔ Z' x v₂) := by
    intro x _ v₁ v₂ hvw
    refine and_congr ?_ (hD'_loc x v₁ v₂ fun i hi ↦ hvw i (Finset.mem_sdiff.mp hi).1)
    rw [hvw x (Finset.mem_insert_self x _)]
  have hA'_prob : ∀ x ∈ S, (p : ℝ) * ρ ≤ ((bernDist n p).toOuterMeasure {v | A' x v}).toReal := by
    intro x hx
    have hdisj : Disjoint ({x} : Finset (Fin n)) (N x \ {x}) := Finset.disjoint_sdiff
    have hfact := bernDist_sum_mul_of_disjoint p {x} (N x \ {x}) hdisj
      (fun v ↦ if v x = true then (1 : ℝ) else 0)
      (fun v ↦ if D' x v then (1 : ℝ) else 0)
      (fun v₁ v₂ hvw ↦ by rw [hvw x (Finset.mem_singleton_self x)])
      (fun v₁ v₂ hvw ↦ by simp [hD'_loc x v₁ v₂ hvw])
    have heq : ((bernDist n p).toOuterMeasure {v | A' x v}).toReal =
        (p : ℝ) * ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
      have h1 : ((bernDist n p).toOuterMeasure {v | A' x v}).toReal =
          ∑ v : Fin n → Bool, (bernDist n p v).toReal *
            ((if v x = true then (1 : ℝ) else 0) * (if D' x v then (1 : ℝ) else 0)) := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1; by_cases h1 : v x = true <;> by_cases h2 : D' x v <;> simp [A', h1, h2]
      have h2 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if v x = true then (1 : ℝ) else 0) = (p : ℝ) := by
        rw [← bernDist_prob_single_true p x, toOuterMeasure_toReal_eq_sum_ite]; rfl
      have h3 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if D' x v then (1 : ℝ) else 0) =
          ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
      rw [h1, hfact, h2, h3]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hD'_ge_ρ x (hS_sub hx)) hp_pos.le
  have hZ'_prob : ∀ x ∈ S, (p : ℝ) * ρ ≤ ((bernDist n p).toOuterMeasure {v | Z' x v}).toReal := by
    intro x hx
    have hdisj : Disjoint ({x} : Finset (Fin n)) (N x \ {x}) := Finset.disjoint_sdiff
    have hfact := bernDist_sum_mul_of_disjoint p {x} (N x \ {x}) hdisj
      (fun v ↦ if v x = false then (1 : ℝ) else 0)
      (fun v ↦ if D' x v then (1 : ℝ) else 0)
      (fun v₁ v₂ hvw ↦ by rw [hvw x (Finset.mem_singleton_self x)])
      (fun v₁ v₂ hvw ↦ by simp [hD'_loc x v₁ v₂ hvw])
    have heq : ((bernDist n p).toOuterMeasure {v | Z' x v}).toReal =
        (1 - (p : ℝ)) * ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
      have h1 : ((bernDist n p).toOuterMeasure {v | Z' x v}).toReal =
          ∑ v : Fin n → Bool, (bernDist n p v).toReal *
            ((if v x = false then (1 : ℝ) else 0) * (if D' x v then (1 : ℝ) else 0)) := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1; by_cases h1 : v x = false <;> by_cases h2 : D' x v <;> simp [Z', h1, h2]
      have h2 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if v x = false then (1 : ℝ) else 0) = 1 - (p : ℝ) := by
        rw [← bernDist_prob_single_false p x, toOuterMeasure_toReal_eq_sum_ite]; rfl
      have h3 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if D' x v then (1 : ℝ) else 0) =
          ((bernDist n p).toOuterMeasure {v | D' x v}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
      rw [h1, hfact, h2, h3]
    rw [heq]
    calc (p : ℝ) * ρ ≤ (1 - (p : ℝ)) * ρ := mul_le_mul_of_nonneg_right hp_le_1sub hρ_pos.le
      _ ≤ (1 - (p : ℝ)) * ((bernDist n p).toOuterMeasure {v | D' x v}).toReal :=
          mul_le_mul_of_nonneg_left (hD'_ge_ρ x (hS_sub hx)) (by linarith only [hp_lt1])
  -- Helper: for any subset B ⊆ S with M ≤ B.card, Pr[∀ x ∈ B, ¬ P x] ≤ n ^ (-5).
  have hprod_tail : ∀ (B : Finset (Fin n)) (P : Fin n → (Fin n → Bool) → Prop)
      [∀ x, DecidablePred (P x)],
      B ⊆ S → M ≤ B.card →
      (∀ x ∈ B, ∀ v₁ v₂, (∀ i ∈ N x, v₁ i = v₂ i) → (P x v₁ ↔ P x v₂)) →
      (∀ x ∈ B, (p : ℝ) * ρ ≤ ((bernDist n p).toOuterMeasure {v | P x v}).toReal) →
      ((bernDist n p).toOuterMeasure {v | ∀ x ∈ B, ¬ P x v}).toReal ≤ ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
    intro B P _ hBsub hBM hBloc hBprob
    rw [bernDist_prob_forall_not_of_disjoint p B N P (hS_disj.subset hBsub) hBloc]
    have hterm_le : ∀ x ∈ B,
        1 - ((bernDist n p).toOuterMeasure {v | P x v}).toReal ≤ Real.exp (-((p : ℝ) * ρ)) := by
      intro x hx
      have h1 := hBprob x hx
      have h2 := Real.add_one_le_exp (-((p : ℝ) * ρ))
      linarith only [h1, h2]
    have hterm_nn : ∀ x ∈ B, 0 ≤ 1 - ((bernDist n p).toOuterMeasure {v | P x v}).toReal := by
      intro x _
      have hle1 : ((bernDist n p).toOuterMeasure {v | P x v}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using toOuterMeasure_le_one (bernDist n p) {v | P x v})
      linarith only [hle1]
    calc ∏ x ∈ B, (1 - ((bernDist n p).toOuterMeasure {v | P x v}).toReal)
        ≤ ∏ _x ∈ B, Real.exp (-((p : ℝ) * ρ)) := Finset.prod_le_prod₀ hterm_nn hterm_le
      _ = (Real.exp (-((p : ℝ) * ρ))) ^ B.card := by simp
      _ = Real.exp (-((B.card : ℝ) * ((p : ℝ) * ρ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((5 * m ^ 2 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hBM_R : (M : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hBM
          have hmul := mul_le_mul_of_nonneg_right hBM_R (mul_nonneg hp_pos.le hρ_pos.le)
          push_cast
          linarith only [hM_p_ρ, hmul]
      _ ≤ ((2 : ℝ)⁻¹) ^ (5 * m ^ 2) := by
          rw [Real.exp_neg, ← mul_one ((5 * m ^ 2 : ℕ) : ℝ), Real.exp_nat_mul, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) (5 * m ^ 2)
      _ = ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
          rw [inv_pow]
          congr 1
          rw [hn_def]
          push_cast
          rw [← pow_mul]
          congr 1; ring
  have hprob_no_A' :
      ((bernDist n p).toOuterMeasure {v | ∀ x ∈ S, ¬ A' x v}).toReal ≤ ((n : ℝ) ^ (5 : ℕ))⁻¹ :=
    hprod_tail S A' (Finset.Subset.refl S) hM_le_S hA'_loc hA'_prob
  obtain ⟨blk, hblk_prop, hblk_disj⟩ := exists_disjoint_blocks Kfib M S hM_mul_le
  have hprob_no_Z' : ∀ j : Fin Kfib,
      ((bernDist n p).toOuterMeasure {v | ∀ y ∈ blk j, ¬ Z' y v}).toReal ≤
        ((n : ℝ) ^ (5 : ℕ))⁻¹ := fun j ↦
    hprod_tail (blk j) Z' (hblk_prop j).1 (hblk_prop j).2.ge
      (fun x hx ↦ hZ'_loc x ((hblk_prop j).1 hx)) (fun x hx ↦ hZ'_prob x ((hblk_prop j).1 hx))
  -- Step 3f: Combine Elarge, A', and Z' blocks to bound Pr_bern[|A| = 0 ∨ |Z| < Kfib].
  have hbern_bad_le :
      ((bernDist n p).toOuterMeasure
        {v | (A (vecToSet v)).card = 0 ∨ (Z (vecToSet v)).card < Kfib}).toReal ≤
        ((Kfib : ℝ) + 2) * ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
    have hpoint : ∀ v : Fin n → Bool,
        ((A (vecToSet v)).card = 0 ∨ (Z (vecToSet v)).card < Kfib) →
        (¬ Elarge v) ∨ (∀ x ∈ S, ¬ A' x v) ∨ (∃ j : Fin Kfib, ∀ y ∈ blk j, ¬ Z' y v) := by
      intro v hbad
      by_contra hgood
      push Not at hgood
      obtain ⟨hEl, ⟨x₀, hx₀S, hA'₀⟩, hZall⟩ := hgood
      have hx₀V : x₀ ∈ V :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub hx₀S)).1).1
      have hx₀_in_A : x₀ ∈ A (vecToSet v) := by
        refine Finset.mem_filter.mpr ⟨(mem_vecToSet v x₀).mpr hA'₀.1, fun t hxt ↦ ?_⟩
        by_cases htL : K ≤ (Q t).card
        · exact hEl t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htL⟩) x₀ hxt
        · have htS : t ∈ Tsmall := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
          have htTx : t ∈ Tx x₀ :=
            Finset.mem_filter.mpr ⟨htS, Finset.mem_inter.mpr ⟨hxt, hx₀V⟩⟩
          obtain ⟨y, hy, hvy⟩ := hA'₀.2 t htTx
          refine Finset.not_disjoint_iff.mpr ⟨y, ?_, (mem_vecToSet v y).mpr hvy⟩
          exact Finset.mem_sdiff.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).1, (Finset.mem_sdiff.mp hy).2⟩
      have hA_ne0 : (A (vecToSet v)).card ≠ 0 :=
        (Finset.card_pos.mpr ⟨x₀, hx₀_in_A⟩).ne'
      choose ypick hypick_blk hypick_Z' using hZall
      have hinj : Function.Injective ypick := by
        intro j₁ j₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_disj j₁ j₂ hne) (hypick_blk j₁)
          (heq ▸ hypick_blk j₂)
      have him_sub : Finset.univ.image ypick ⊆ Z (vecToSet v) := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hyS : ypick j ∈ S := (hblk_prop j).1 (hypick_blk j)
        have hyV : ypick j ∈ V :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub hyS)).1).1
        have hynot : ypick j ∉ vecToSet v := by
          rw [mem_vecToSet, (hypick_Z' j).1]; exact Bool.noConfusion
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hynot⟩, fun t hyt ↦ ?_⟩
        by_cases htL : K ≤ (Q t).card
        · obtain ⟨w, hw, hwv⟩ := Finset.not_disjoint_iff.mp
            (hEl t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htL⟩) (ypick j) hyt)
          exact Finset.not_disjoint_iff.mpr ⟨w, (Finset.mem_sdiff.mp hw).1, hwv⟩
        · have htS : t ∈ Tsmall := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
          have htTx : t ∈ Tx (ypick j) :=
            Finset.mem_filter.mpr ⟨htS, Finset.mem_inter.mpr ⟨hyt, hyV⟩⟩
          obtain ⟨w, hw, hvw⟩ := (hypick_Z' j).2 t htTx
          exact Finset.not_disjoint_iff.mpr
            ⟨w, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).1, (mem_vecToSet v w).mpr hvw⟩
      have hZ_ge : Kfib ≤ (Z (vecToSet v)).card := by
        calc Kfib = (Finset.univ.image ypick).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (Z (vecToSet v)).card := Finset.card_le_card him_sub
      rcases hbad with hA0 | hZlt
      · exact hA_ne0 hA0
      · omega
    have hunion :
        ((bernDist n p).toOuterMeasure
          {v | (A (vecToSet v)).card = 0 ∨ (Z (vecToSet v)).card < Kfib}).toReal ≤
          ((bernDist n p).toOuterMeasure {v | ¬ Elarge v}).toReal +
          ((bernDist n p).toOuterMeasure {v | ∀ x ∈ S, ¬ A' x v}).toReal +
          ∑ j : Fin Kfib,
            ((bernDist n p).toOuterMeasure {v | ∀ y ∈ blk j, ¬ Z' y v}).toReal := by
      simp_rw [toOuterMeasure_toReal_eq_sum_ite]
      have hcomm :
          (∑ j : Fin Kfib, ∑ v : Fin n → Bool, (bernDist n p v).toReal *
              if v ∈ {v | ∀ y ∈ blk j, ¬ Z' y v} then (1 : ℝ) else 0) =
            ∑ v : Fin n → Bool, ∑ j : Fin Kfib, (bernDist n p v).toReal *
              if v ∈ {v | ∀ y ∈ blk j, ¬ Z' y v} then (1 : ℝ) else 0 :=
        Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      have hnn1 : 0 ≤ (bernDist n p v).toReal *
          if ¬ Elarge v then (1 : ℝ) else 0 := by split_ifs <;> positivity
      have hnn2 : 0 ≤ (bernDist n p v).toReal *
          if ∀ x ∈ S, ¬ A' x v then (1 : ℝ) else 0 := by split_ifs <;> positivity
      have hnn3 : 0 ≤ ∑ j : Fin Kfib, (bernDist n p v).toReal *
          if ∀ y ∈ blk j, ¬ Z' y v then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
      by_cases hbad : (A (vecToSet v)).card = 0 ∨ (Z (vecToSet v)).card < Kfib
      · simp only [hbad, ite_true, mul_one]
        rcases hpoint v hbad with h1 | h2 | ⟨j₀, hj₀⟩
        · have h1eq : (bernDist n p v).toReal *
              (if ¬ Elarge v then (1 : ℝ) else 0) = (bernDist n p v).toReal := by
            split_ifs; ring
          linarith only [h1eq, hnn2, hnn3]
        · have h2eq : (bernDist n p v).toReal *
              (if ∀ x ∈ S, ¬ A' x v then (1 : ℝ) else 0) = (bernDist n p v).toReal := by
            split_ifs; ring
          linarith only [h2eq, hnn1, hnn3]
        · have h3le : (bernDist n p v).toReal ≤
              ∑ j : Fin Kfib, (bernDist n p v).toReal *
                if ∀ y ∈ blk j, ¬ Z' y v then (1 : ℝ) else 0 := by
            have hle := Finset.single_le_sum
              (f := fun j : Fin Kfib ↦ (bernDist n p v).toReal *
                if ∀ y ∈ blk j, ¬ Z' y v then (1 : ℝ) else 0)
              (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
            have hterm : (bernDist n p v).toReal *
                (if ∀ y ∈ blk j₀, ¬ Z' y v then (1 : ℝ) else 0) = (bernDist n p v).toReal := by
              split_ifs; ring
            linarith only [hle, hterm]
          linarith only [h3le, hnn1, hnn2]
      · simp only [hbad, ite_false, mul_zero]
        linarith only [hnn1, hnn2, hnn3]
    have hsumZ :
        (∑ j : Fin Kfib,
            ((bernDist n p).toOuterMeasure {v | ∀ y ∈ blk j, ¬ Z' y v}).toReal) ≤
          (Kfib : ℝ) * ((n : ℝ) ^ (5 : ℕ))⁻¹ := by
      calc ∑ j : Fin Kfib,
              ((bernDist n p).toOuterMeasure {v | ∀ y ∈ blk j, ¬ Z' y v}).toReal
          ≤ ∑ _j : Fin Kfib, ((n : ℝ) ^ (5 : ℕ))⁻¹ :=
            Finset.sum_le_sum fun j _ ↦ hprob_no_Z' j
        _ = (Kfib : ℝ) * ((n : ℝ) ^ (5 : ℕ))⁻¹ := by simp
    linarith only [hunion, hprob_not_Elarge, hprob_no_A', hsumZ]
  -- Step 4: Transfer to uniformSubset and reach contradiction.
  have hunif_bad_le :
      (μI.toOuterMeasure {I | (A I).card = 0 ∨ (Z I).card < Kfib}).toReal ≤
        1 / ((Kfib : ℝ) + 1) := by
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn_pos]
    have hKfib_nn : (0 : ℝ) ≤ (Kfib : ℝ) := Nat.cast_nonneg Kfib
    have hK1_pos : (0 : ℝ) < (Kfib : ℝ) + 1 := by linarith only [hKfib_nn]
    have h1 : (μI.toOuterMeasure {I | (A I).card = 0 ∨ (Z I).card < Kfib}).toReal ≤
        ((n : ℝ) + 1) * (((Kfib : ℝ) + 2) * ((n : ℝ) ^ (5 : ℕ))⁻¹) :=
      hcond.trans (mul_le_mul_of_nonneg_left hbern_bad_le hn1_nn)
    have h2 : ((n : ℝ) + 1) * (((Kfib : ℝ) + 2) * ((n : ℝ) ^ (5 : ℕ))⁻¹) ≤
        1 / ((Kfib : ℝ) + 1) := by
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith only [this]
      have hK2 : (Kfib : ℝ) + 2 ≤ (n : ℝ) := by
        have : Kfib + 2 ≤ n := by omega
        exact_mod_cast this
      have hK1 : (Kfib : ℝ) + 1 ≤ (n : ℝ) := by
        have : Kfib + 1 ≤ n := by omega
        exact_mod_cast this
      have h2n : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        have : 2 ≤ n ^ 2 := by nlinarith only [hm16, hm_lt_n]
        exact_mod_cast this
      rw [le_div_iff₀ hK1_pos]
      have hmul :
          ((n : ℝ) + 1) * ((Kfib : ℝ) + 2) * ((Kfib : ℝ) + 1) ≤ (n : ℝ) ^ (5 : ℕ) := by
        have hstep1 : ((n : ℝ) + 1) * ((Kfib : ℝ) + 2) ≤ (2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul hn1 hK2 (by linarith only [hKfib_nn]) (by linarith only [hn_pos])
        have hstep2 : ((n : ℝ) + 1) * ((Kfib : ℝ) + 2) * ((Kfib : ℝ) + 1) ≤
            (2 * (n : ℝ) * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul hstep1 hK1 hK1_pos.le
            (mul_nonneg (by linarith only [hn_pos]) hn_pos.le)
        have hstep3 : (2 * (n : ℝ) * (n : ℝ)) * (n : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
          have : (n : ℝ) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) * ((n : ℝ) * (n : ℝ) * (n : ℝ)) := by ring
          rw [this]
          have hrew : (2 * (n : ℝ) * (n : ℝ)) * (n : ℝ) =
              2 * ((n : ℝ) * (n : ℝ) * (n : ℝ)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right h2n
            (mul_nonneg (mul_nonneg hn_pos.le hn_pos.le) hn_pos.le)
        linarith only [hstep2, hstep3]
      have hn5_pos : (0 : ℝ) < (n : ℝ) ^ (5 : ℕ) := pow_pos hn_pos 5
      calc ((n : ℝ) + 1) * (((Kfib : ℝ) + 2) * ((n : ℝ) ^ (5 : ℕ))⁻¹) * ((Kfib : ℝ) + 1)
          = (((n : ℝ) + 1) * ((Kfib : ℝ) + 2) * ((Kfib : ℝ) + 1)) / (n : ℝ) ^ (5 : ℕ) := by
              ring
        _ ≤ (n : ℝ) ^ (5 : ℕ) / (n : ℝ) ^ (5 : ℕ) :=
              div_le_div_of_nonneg_right hmul hn5_pos.le
        _ = 1 := div_self hn5_pos.ne'
    exact h1.trans h2
  linarith only [hdet_le, hunif_bad_le, hKfib_bound]

end Papers.arxiv_2608_11858
