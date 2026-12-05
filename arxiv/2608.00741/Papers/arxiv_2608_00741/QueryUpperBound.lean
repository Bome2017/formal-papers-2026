module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.QFME

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-Access Upper Bound for Testing Similar Means (Algorithm 2, Theorem 3.2)

This module formalizes Algorithm 2 (`QTSM`) and **Theorem 3.2** (`thm: upper bound of Oracle A`,
`query_access_upper_bound`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"*
(`arXiv:2608.00741`), unconditionally under standard Lean axioms, achieving `Õ(1 / ε)` queries
to `O_A` and `O_A†`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Algorithm 2 (`QTSM`) and Theorem 3.2 (`thm: upper bound of Oracle A`) -/

/-- Finite union bound for `PMF.toOuterMeasure`. -/
private theorem pmf_toOuterMeasure_union_le {α : Type*} [Finite α] (μ : PMF α)
    {S A B : Set α} (hinc : S ⊆ A ∪ B) :
    (μ.toOuterMeasure S).toReal ≤ (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  cases nonempty_fintype α
  classical
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hinc).trans ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B
  · simp only [Set.mem_union, h1, h2, or_self, ite_true]
    linarith [ENNReal.toReal_nonneg (a := μ z)]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Dyadic bucketing lemma: if a bounded nonnegative cost vector on `{i : Fin m | P i}` has sum
exceeding `(ε / 4) * m` and `16 / ε ≤ 2^r` (`1 ≤ r`), then some dyadic bucket
`((ε/8) * 2^q, (ε/8) * 2^(q+1)]` (`q : Fin r`) contains at least `m / (r * 2^(q + 1))` indices. -/
private theorem dyadic_bucket_find {m r : ℕ} (hr_pos : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε)
    (h2r_ge : 16 / ε ≤ (2 : ℝ) ^ r) (P : Fin m → Prop) [DecidablePred P] (cost : Fin m → ℝ)
    (hcbdd : ∀ i, P i → 0 ≤ cost i ∧ cost i ≤ 2)
    (hgt : (ε / 4) * (m : ℝ) < ∑ i ∈ Finset.univ.filter P, cost i) :
    ∃ (q : Fin r) (Bq : Finset (Fin m)),
      (∀ i ∈ Bq, P i ∧ (ε / 8) * (2 : ℝ) ^ q.1 < cost i ∧
        cost i ≤ (ε / 8) * (2 : ℝ) ^ (q.1 + 1)) ∧
      (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤ (Bq.card : ℝ) := by
  classical
  let β_prev (q : Fin r) : ℝ := (ε / 8) * (2 : ℝ) ^ q.1
  let β_next (q : Fin r) : ℝ := (ε / 8) * (2 : ℝ) ^ (q.1 + 1)
  let big : Finset (Fin m) := Finset.univ.filter fun i ↦ P i ∧ ε / 8 < cost i
  have hbig_sum : (ε / 8) * (m : ℝ) < ∑ i ∈ big, cost i := by
    have hsplit : ∑ i ∈ Finset.univ.filter P, cost i =
        (∑ i ∈ big, cost i) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ P i ∧ ¬ (ε / 8 < cost i)), cost i) := by
      rw [← Finset.sum_union]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, big]; tauto
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, big] at h1 h2; exact h2.2.2 h1.2.2
    have hsmall : ∑ i ∈ Finset.univ.filter (fun i ↦ P i ∧ ¬ (ε / 8 < cost i)), cost i ≤
        (ε / 8) * (m : ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i ↦ P i ∧ ¬ (ε / 8 < cost i)), cost i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ P i ∧ ¬ (ε / 8 < cost i)), (ε / 8) :=
            Finset.sum_le_sum fun i hi ↦ not_lt.mp (Finset.mem_filter.mp hi).2.2
        _ = ((Finset.univ.filter (fun i ↦ P i ∧ ¬ (ε / 8 < cost i))).card : ℝ) * (ε / 8) := by
            simp
        _ ≤ (m : ℝ) * (ε / 8) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.filter (fun i : Fin m ↦ P i ∧ ¬ (ε / 8 < cost i))).card ≤
                m := by
              simpa [Fintype.card_fin] using
                Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ P i ∧ ¬ (ε / 8 < cost i))
            exact_mod_cast hle
        _ = (ε / 8) * (m : ℝ) := by ring
    linarith
  let Bq (q : Fin r) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ P i ∧ β_prev q < cost i ∧ cost i ≤ β_next q
  have hcover : ∑ i ∈ big, cost i ≤ ∑ q : Fin r, ∑ i ∈ Bq q, cost i := by
    have hmem_ex : ∀ i ∈ big, ∃ q : Fin r, i ∈ Bq q := by
      intro i hi
      have hPi : P i := (Finset.mem_filter.mp hi).2.1
      have hlo : ε / 8 < cost i := (Finset.mem_filter.mp hi).2.2
      have hhi : cost i ≤ 2 := (hcbdd i hPi).2
      have hex_top : ∃ q : Fin r, cost i ≤ β_next q := by
        refine ⟨⟨r - 1, by omega⟩, ?_⟩
        dsimp [β_next]
        have h1 : r - 1 + 1 = r := by omega
        rw [h1]
        have h2 : (2 : ℝ) ≤ (ε / 8) * (2 : ℝ) ^ r := by
          have := (div_le_iff₀ hε0).mp h2r_ge; linarith
        linarith
      let Qset : Finset (Fin r) := Finset.univ.filter fun q ↦ cost i ≤ β_next q
      have hQne : Qset.Nonempty := by
        rcases hex_top with ⟨q, hq⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
      let q0 := Qset.min' hQne
      refine ⟨q0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi, ?_,
        (Finset.mem_filter.mp (Finset.min'_mem Qset hQne)).2⟩⟩
      by_cases hq0 : q0.1 = 0
      · dsimp [β_prev]; rw [hq0, pow_zero, mul_one]; exact hlo
      · let qprev : Fin r := ⟨q0.1 - 1, by omega⟩
        have hlt : qprev < q0 := by change q0.1 - 1 < q0.1; omega
        have hnot : ¬ (cost i ≤ β_next qprev) := fun hle ↦
          not_le.mpr hlt (Finset.min'_le Qset qprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hle⟩))
        have hprev_eq : β_next qprev = β_prev q0 := by
          dsimp [β_next, β_prev, qprev]; congr 2; omega
        rw [← hprev_eq]; exact not_le.mp hnot
    calc ∑ i ∈ big, cost i
        ≤ ∑ i ∈ big, ∑ q : Fin r, if i ∈ Bq q then cost i else 0 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases hmem_ex i hi with ⟨q0, hq0⟩
          have hnn : 0 ≤ cost i := (hcbdd i (Finset.mem_filter.mp hi).2.1).1
          calc cost i = if i ∈ Bq q0 then cost i else 0 := by simp [hq0]
            _ ≤ ∑ q : Fin r, if i ∈ Bq q then cost i else 0 :=
                Finset.single_le_sum (f := fun q : Fin r ↦ if i ∈ Bq q then cost i else 0)
                  (fun q _ ↦ by split_ifs <;> [exact hnn; exact le_rfl]) (Finset.mem_univ q0)
      _ = ∑ q : Fin r, ∑ i ∈ big, if i ∈ Bq q then cost i else 0 := Finset.sum_comm
      _ ≤ ∑ q : Fin r, ∑ i ∈ Bq q, cost i := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            fun i hi _ ↦ (hcbdd i (Finset.mem_filter.mp hi).2.1).1
  have hex_q : ∃ q : Fin r, (ε / 8) * (m : ℝ) / (r : ℝ) ≤ ∑ i ∈ Bq q, cost i := by
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ q : Fin r, ∑ i ∈ Bq q, cost i <
        ∑ _q : Fin r, ((ε / 8) * (m : ℝ) / (r : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun q _ ↦ hall q
    have hr_eq : ∑ _q : Fin r, ((ε / 8) * (m : ℝ) / (r : ℝ)) = (ε / 8) * (m : ℝ) := by
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  rcases hex_q with ⟨q, hq_sum⟩
  refine ⟨q, Bq q, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
  have hsum_le : ∑ i ∈ Bq q, cost i ≤ ((Bq q).card : ℝ) * β_next q := by
    calc ∑ i ∈ Bq q, cost i ≤ ∑ _i ∈ Bq q, β_next q :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.2.2
      _ = ((Bq q).card : ℝ) * β_next q := by simp
  have hge : (ε / 8) * (m : ℝ) / (r : ℝ) ≤
      ((Bq q).card : ℝ) * ((ε / 8) * (2 : ℝ) ^ (q.1 + 1)) := hq_sum.trans hsum_le
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q.1 + 1) := by positivity
  rw [div_le_iff₀ (mul_pos hrpos h2pos)]
  have hmul := mul_le_mul_of_nonneg_left hge hrpos.le
  rw [mul_div_cancel₀ _ hrpos.ne'] at hmul
  have hε8 : (0 : ℝ) < ε / 8 := by positivity
  nlinarith

/-- **Theorem 3.2 (Algorithm 2, `QTSM`, `thm: upper bound of Oracle A`)** of `arXiv:2608.00741`:
for any `m ≥ 1`, `n : ℕ`, `γ ∈ (0, 1)`, and `ε ∈ (0, 1)`, there exists a quantum query-access
tester (`IsQuantumQueryTester γ ε g₀ C acc`) using `Õ(1 / ε)` queries to `O_A` and `O_A†`,
specifically at most `10^21 * (log(1 / ε) + 1) ^ 3 / ε` queries. -/
theorem query_access_upper_bound {m n : ℕ} (hm : 1 ≤ m) {G : Type} [Fintype G] [DecidableEq G]
    (g₀ : G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
      (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)),
      (C.queries : ℝ) ≤ 3000000000000000000000 * (Real.log (1 / ε) + 1) ^ 3 / ε ∧
      IsQuantumQueryTester γ ε g₀ C acc := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let s₀ : Fin m × Fin (n + 1) × G := (⟨0, by omega⟩, 0, g₀)
  have : Nonempty (Fin m × Fin (n + 1) × G) := ⟨s₀⟩
  -- Number of dyadic buckets `r = ⌈log₂(16 / ε)⌉` (`1 ≤ r`, `2^r ≥ 16 / ε`, `2^r ≤ 34 / ε`)
  let r : ℕ := Nat.clog 2 (Nat.ceil (16 / ε))
  have hr_pos : 1 ≤ r := by
    have hgt : 1 < Nat.ceil (16 / ε) := by
      have : (1 : ℝ) < 16 / ε := by rw [lt_div_iff₀ hε0]; linarith
      exact Nat.one_lt_cast.mp (this.trans_le (Nat.le_ceil _))
    exact Nat.clog_pos (by norm_num) hgt
  have h2r_ge : 16 / ε ≤ (2 : ℝ) ^ r := by
    have h1 : Nat.ceil (16 / ε) ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
    have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have h2r_le : (2 : ℝ) ^ r ≤ 34 / ε := by
    have h1 : 2 ^ r < 2 * Nat.ceil (16 / ε) := by
      have hprev : 2 ^ (r - 1) < Nat.ceil (16 / ε) := by
        by_contra hle; push Not at hle
        have hclog : r ≤ r - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
        omega
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
      omega
    have h2 : (Nat.ceil (16 / ε) : ℝ) < 16 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    have h1r : (2 : ℝ) ^ r < 2 * (Nat.ceil (16 / ε) : ℝ) := by exact_mod_cast h1
    have h34 : 2 * (16 / ε) + 2 * (1 / ε) = 34 / ε := by ring
    linarith
  have hr_le_log : (r : ℝ) ≤ 10 * (Real.log (1 / ε) + 1) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hinv hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    have h2r_lt : (2 : ℝ) ^ r ≤ 34 / ε := h2r_le
    have hlog_pow : (r : ℝ) * Real.log 2 ≤ Real.log (34 / ε) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2r_lt
    have hlog34 : Real.log (34 / ε) ≤ Real.log (1 / ε) + 4 := by
      rw [show 34 / ε = 34 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h34 : Real.log 34 < 4 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h2 : (2.7 : ℝ) * 2.7 < Real.exp 1 * Real.exp 1 := by nlinarith
        rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
    nlinarith
  -- Bucket parameters for `q : Fin r` (representing 1-indexed bucket `q.1 + 1`):
  -- `β_prev q = (ε / 8) * 2 ^ q.1`, `β_next q = (ε / 8) * 2 ^ (q.1 + 1)`,
  -- `β_call q = min (β_prev q) (1 / 2) ∈ (0, 1/2]`, `tq q = 3 * r * 2 ^ (q.1 + 1)`.
  let β_prev (q : Fin r) : ℝ := (ε / 8) * (2 : ℝ) ^ q.1
  let β_next (q : Fin r) : ℝ := (ε / 8) * (2 : ℝ) ^ (q.1 + 1)
  let β_call (q : Fin r) : ℝ := min (β_prev q) (1 / 2)
  let tq (q : Fin r) : ℕ := 3 * r * 2 ^ (q.1 + 1)
  let δq (q : Fin r) : ℝ := 1 / (6 * (r : ℝ) * (tq q : ℝ))
  have hβ_call_pos : ∀ q : Fin r, 0 < β_call q := fun q ↦ lt_min (by dsimp [β_prev]; positivity)
    (by norm_num)
  have hβ_call_lt1 : ∀ q : Fin r, β_call q < 1 := fun q ↦
    (min_le_right _ _).trans_lt (by norm_num)
  have htq_pos : ∀ q : Fin r, 1 ≤ tq q := fun q ↦ by
    have : 1 ≤ 2 ^ (q.1 + 1) := Nat.one_le_two_pow
    dsimp [tq]; nlinarith
  have hδq_pos : ∀ q : Fin r, 0 < δq q := fun q ↦ by
    have : (1 : ℝ) ≤ tq q := Nat.one_le_cast.mpr (htq_pos q)
    have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
    dsimp [δq]; positivity
  have hδq_lt1 : ∀ q : Fin r, δq q < 1 := fun q ↦ by
    have : (1 : ℝ) ≤ tq q := Nat.one_le_cast.mpr (htq_pos q)
    have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
    dsimp [δq]; rw [div_lt_one (by positivity)]; nlinarith
  -- Single-sample task circuit for bucket `q`: draw `i ~ Uniform(Fin m)`, run `l1QFME(i, β_call q,
  -- δq q)`
  let T_call (q : Fin r) : ℕ :=
    Nat.ceil (6000000000000000 * (Real.log (1 / δq q) + 1) / β_call q)
  have htask_ex : ∀ q : Fin r,
      ∃ (Wt : Type) (_ : Fintype Wt)
        (Ct : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) Wt)
        (outTask : (Fin m × Fin (n + 1) × G) × OracleMode × Wt → Fin m × ℝ × ℝ),
        Ct.queries = T_call q ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          ((Ct.outputDist O_A).toOuterMeasure
            {z | let v := outTask z
              ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
                lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))}).toReal ≤
            δq q) ∧
        (∀ (O_A : _) (S : Finset (Fin m)),
          ((Ct.outputDist O_A).toOuterMeasure {z | (outTask z).1 ∈ S}).toReal =
            (S.card : ℝ) / (m : ℝ)) := by
    intro q
    let C_idx : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) (Fin m) :=
      QuantumOracleCircuit.ofPMF s₀ (uniformOfFintype (Fin m))
    have hqfme_ex : ∀ x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × Fin m,
        ∃ (Wf : Type) (_ : Fintype Wf)
          (Cf : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) Wf)
          (outEF : (Fin m × Fin (n + 1) × G) × OracleMode × Wf → ℝ × ℝ),
          Cf.queries ≤ T_call q ∧
          ∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
            ((Cf.outputDist O_A).toOuterMeasure
              {z | ¬ (distMean (𝒟 x₁.2.2) ≤ (outEF z).1 ∧
                (outEF z).1 ≤ upperExtremalMean (𝒟 x₁.2.2) (β_call q) ∧
                lowerExtremalMean (𝒟 x₁.2.2) (β_call q) ≤ (outEF z).2 ∧
                (outEF z).2 ≤ distMean (𝒟 x₁.2.2))}).toReal ≤ δq q := by
      intro x₁
      obtain ⟨Wf, hFf, _, Cf, outEF, hqf, hprobf⟩ :=
        l1_quantum_feasible_mean_estimation (n := n) g₀ x₁.2.2
          (hβ_call_pos q) (hβ_call_lt1 q) (hδq_pos q) (hδq_lt1 q)
      exact ⟨Wf, hFf, Cf, outEF, Nat.cast_le.mp (hqf.trans (Nat.le_ceil _)), hprobf⟩
    choose Wfam hFfam Cfam efFam hqfam hprobfam using hqfme_ex
    let _ : ∀ x₁, Fintype (Wfam x₁) := hFfam
    obtain ⟨Wt, hFt, Ct, outseq, hqt, houtseq⟩ :=
      QuantumOracleCircuit.exists_seq_var C_idx (T_call q) Wfam Cfam hqfam
    let outTask : (Fin m × Fin (n + 1) × G) × OracleMode × Wt → Fin m × ℝ × ℝ := fun z ↦
      let p := outseq z
      (p.1.2.2, efFam p.1 p.2)
    refine ⟨Wt, hFt, Ct, outTask,
      by rw [hqt, show C_idx.queries = 0 from QuantumOracleCircuit.queries_ofPMF _ _, zero_add],
      fun 𝒟 O_A hOA ↦ ?_, fun O_A S ↦ ?_⟩
    · let Bad (w : Σ x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × Fin m,
          (Fin m × Fin (n + 1) × G) × OracleMode × Wfam x₁) : Prop :=
        ¬ (distMean (𝒟 w.1.2.2) ≤ (efFam w.1 w.2).1 ∧
          (efFam w.1 w.2).1 ≤ upperExtremalMean (𝒟 w.1.2.2) (β_call q) ∧
          lowerExtremalMean (𝒟 w.1.2.2) (β_call q) ≤ (efFam w.1 w.2).2 ∧
          (efFam w.1 w.2).2 ≤ distMean (𝒟 w.1.2.2))
      have hpush : ((Ct.outputDist O_A).toOuterMeasure
          {z | let v := outTask z
            ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
              lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))}).toReal =
          (((Ct.outputDist O_A).map outseq).toOuterMeasure {w | Bad w}).toReal := by
        rw [pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush, houtseq O_A]
      have h0 : ((C_idx.outputDist O_A).toOuterMeasure {x₁ | ¬ True}).toReal ≤ 0 := by simp
      have hcomb := pmf_sigmaBind_bad_le (C_idx.outputDist O_A) (fun x₁ ↦ (Cfam x₁).outputDist O_A)
        (fun _ ↦ True) Bad (hδq_pos q).le h0 fun x₁ _ ↦ hprobfam x₁ 𝒟 O_A hOA
      linarith
    · have hpush : ((Ct.outputDist O_A).toOuterMeasure {z | (outTask z).1 ∈ S}).toReal =
          (((Ct.outputDist O_A).map outseq).toOuterMeasure {w | w.1.2.2 ∈ S}).toReal := by
        rw [pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush, houtseq O_A, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_sigma]
      simp_rw [Set.mem_ofPred_eq, pmf_sigmaBind_apply_toReal]
      have hinner : ∀ x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × Fin m,
          ∑ x₂ : (Fin m × Fin (n + 1) × G) × OracleMode × Wfam x₁,
            (if x₁.2.2 ∈ S then
              (C_idx.outputDist O_A x₁).toReal * ((Cfam x₁).outputDist O_A x₂).toReal
             else 0) =
          if x₁.2.2 ∈ S then (C_idx.outputDist O_A x₁).toReal else 0 := fun x₁ ↦ by
        by_cases h : x₁.2.2 ∈ S
        · simp only [h, ite_true, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
        · simp [h]
      simp_rw [hinner]
      have hofpmf : ∀ x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × Fin m,
          (C_idx.outputDist O_A x₁).toReal =
            if x₁.1 = s₀ ∧ x₁.2.1 = OracleMode.id then (1 / (m : ℝ)) else 0 := fun ⟨s, m', i⟩ ↦ by
        rw [QuantumOracleCircuit.outputDist_ofPMF_apply]
        by_cases h : s = s₀ ∧ m' = OracleMode.id
        · rcases h with ⟨rfl, rfl⟩
          simp [uniformOfFintype_apply, one_div]
        · simp [h]
      simp_rw [hofpmf]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
        · simp only [true_and, ite_true]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hflt : (Finset.univ.filter fun i : Fin m ↦ i ∈ S) = S := by ext i; simp
          rw [hflt]; ring
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
  choose Wtfam hFtfam Ctfam outTaskFam hqtfam hfailtfam hmargtfam using htask_ex
  let _ : ∀ q, Fintype (Wtfam q) := hFtfam
  -- Bucket circuit `q`: replicate `Ctfam q` `tq q` times, returning `(min e, max f)`!
  have hbucket_ex : ∀ q : Fin r,
      ∃ (Wb : Type) (_ : Fintype Wb)
        (Cb : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) Wb)
        (outB : (Fin m × Fin (n + 1) × G) × OracleMode × Wb → ℝ × ℝ),
        Cb.queries = tq q * T_call q ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          HasSimilarMeans γ 𝒟 →
          ∀ a b : ℝ, a ≤ b → b - a ≤ γ * (n : ℝ) → (∀ i, distMean (𝒟 i) ∈ Set.Icc a b) →
          ((Cb.outputDist O_A).toOuterMeasure
            {z | ¬ (a ≤ (outB z).1 ∧ (outB z).2 ≤ b)}).toReal ≤ 1 / (6 * (r : ℝ))) ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          ∀ (x : ℝ) (L : Finset (Fin m)),
            (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤ (L.card : ℝ) →
            (∀ i ∈ L, upperExtremalMean (𝒟 i) (β_call q) < x) →
            ((Cb.outputDist O_A).toOuterMeasure {z | ¬ ((outB z).1 < x)}).toReal ≤
              1 / (6 * (r : ℝ)) + 1 / 12) ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          ∀ (y : ℝ) (Rset : Finset (Fin m)),
            (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤ (Rset.card : ℝ) →
            (∀ i ∈ Rset, y < lowerExtremalMean (𝒟 i) (β_call q)) →
            ((Cb.outputDist O_A).toOuterMeasure {z | ¬ (y < (outB z).2)}).toReal ≤
              1 / (6 * (r : ℝ)) + 1 / 12) := by
    intro q
    have : Nonempty (Wtfam q) := ⟨(Classical.choice (Ctfam q).nonempty_state).2.2⟩
    obtain ⟨Wb, hFb, Cb, outb, hqb, houtb⟩ :=
      QuantumOracleCircuit.exists_replicate (Ctfam q) (tq q)
    let _ : Fintype Wb := hFb
    have htq_ne : (Finset.univ : Finset (Fin (tq q))).Nonempty :=
      ⟨⟨0, by have := htq_pos q; omega⟩, Finset.mem_univ _⟩
    let minE (z : (Fin m × Fin (n + 1) × G) × OracleMode × Wb) : ℝ :=
      (Finset.univ.image fun h : Fin (tq q) ↦ (outTaskFam q (outb z h)).2.1).min'
        (htq_ne.image _)
    let maxF (z : (Fin m × Fin (n + 1) × G) × OracleMode × Wb) : ℝ :=
      (Finset.univ.image fun h : Fin (tq q) ↦ (outTaskFam q (outb z h)).2.2).max'
        (htq_ne.image _)
    let outB (z : (Fin m × Fin (n + 1) × G) × OracleMode × Wb) : ℝ × ℝ := (minE z, maxF z)
    -- Helper: union bound that all `tq q` calls to `l1QFME` succeed has failure `≤ 1 / (6 * r)`
    have hall_ok : ∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
        IsQuantumQueryAccess 𝒟 g₀ O_A →
        ((Cb.outputDist O_A).toOuterMeasure
          {z | ∃ h : Fin (tq q),
            let v := outTaskFam q (outb z h)
            ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
              lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))}).toReal ≤
          1 / (6 * (r : ℝ)) := by
      intro 𝒟 O_A hOA
      let badOne (y : (Fin m × Fin (n + 1) × G) × OracleMode × Wtfam q) : Prop :=
        let v := outTaskFam q y
        ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
          lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))
      have hpush : ((Cb.outputDist O_A).toOuterMeasure
          {z | ∃ h : Fin (tq q), badOne (outb z h)}).toReal =
          ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
            {f | ∃ h : Fin (tq q), badOne (f h)}).toReal := by
        rw [← houtb O_A, pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush]
      -- Finite union bound over `h : Fin (tq q)` using marginal `piFin_map_eval`
      have hsum_le : ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
            {f | ∃ h : Fin (tq q), badOne (f h)}).toReal ≤
          ∑ h : Fin (tq q),
            ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
              {f | badOne (f h)}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun f _ ↦ ?_
        by_cases hex : ∃ h : Fin (tq q), badOne (f h)
        · rcases hex with ⟨h₀, hh₀⟩
          have hmem : f ∈ {f | ∃ h : Fin (tq q), badOne (f h)} := ⟨h₀, hh₀⟩
          simp only [hmem, ite_true]
          refine le_trans ?_ (Finset.single_le_sum
            (fun h _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ h₀))
          simp [hh₀]
        · have hnmem : f ∉ {f | ∃ h : Fin (tq q), badOne (f h)} := hex
          simp only [hnmem, ite_false]
          exact Finset.sum_nonneg fun h _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hmarg : ∀ h : Fin (tq q),
          ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
            {f | badOne (f h)}).toReal ≤ δq q := fun h ↦ by
        have heval : (Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).map
            (fun f ↦ f h) = (Ctfam q).outputDist O_A := by
          rw [← Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.piFin_map_eval]
        have h1 : ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
            {f | badOne (f h)}).toReal =
            (((Ctfam q).outputDist O_A).toOuterMeasure {y | badOne y}).toReal := by
          conv_rhs => rw [← heval]
          rw [pmf_map_toOuterMeasure_toReal]; rfl
        rw [h1]; exact hfailtfam q 𝒟 O_A hOA
      have htot := hsum_le.trans (Finset.sum_le_sum fun h _ ↦ hmarg h)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
      have hsimp : (tq q : ℝ) * δq q = 1 / (6 * (r : ℝ)) := by
        have htpos : (0 : ℝ) < tq q := Nat.cast_pos.mpr (by have := htq_pos q; omega)
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        dsimp [δq]; field_simp
      linarith
    -- Helper: probability that none of the `tq q` draws hits a set `S` of size `≥ m / (r *
    -- 2^(q+1))`
    have hmiss_set : ∀ (O_A : _) (S : Finset (Fin m)),
        (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤ (S.card : ℝ) →
        ((Cb.outputDist O_A).toOuterMeasure
          {z | ∀ h : Fin (tq q), (outTaskFam q (outb z h)).1 ∉ S}).toReal ≤ 1 / 12 := by
      intro O_A S hS
      have hpush : ((Cb.outputDist O_A).toOuterMeasure
          {z | ∀ h : Fin (tq q), (outTaskFam q (outb z h)).1 ∉ S}).toReal =
          ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
            {f | ∀ h : Fin (tq q), (outTaskFam q (f h)).1 ∉ S}).toReal := by
        rw [← houtb O_A, pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush]
      have hiid_prod : ((Cslib.Probability.PMF.iid ((Ctfam q).outputDist O_A) (tq q)).toOuterMeasure
          {f | ∀ h : Fin (tq q), (outTaskFam q (f h)).1 ∉ S}).toReal =
          (((Ctfam q).outputDist O_A).toOuterMeasure
            {y | (outTaskFam q y).1 ∉ S}).toReal ^ tq q := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hsum_prod : ∀ g : ((Fin m × Fin (n + 1) × G) × OracleMode × Wtfam q) → ℝ,
            (∑ y, g y) ^ tq q =
            ∑ f : Fin (tq q) → ((Fin m × Fin (n + 1) × G) × OracleMode × Wtfam q),
              ∏ h : Fin (tq q), g (f h) := fun g ↦ by
          have hcard : (Finset.univ : Finset (Fin (tq q))).card = tq q := by simp
          conv_lhs => rw [← hcard, ← Finset.prod_const, Fintype.prod_sum]
        rw [hsum_prod]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hall : ∀ h : Fin (tq q), (outTaskFam q (f h)).1 ∉ S
        · have hmem : f ∈ {f | ∀ h : Fin (tq q), (outTaskFam q (f h)).1 ∉ S} := hall
          simp only [hmem, ite_true, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun h _ ↦ by simp [hall h]
        · have hnmem : f ∉ {f | ∀ h : Fin (tq q), (outTaskFam q (f h)).1 ∉ S} := hall
          simp only [hnmem, ite_false]
          push Not at hall
          rcases hall with ⟨h₀, hh₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ h₀) (by simp [hh₀])
      rw [hiid_prod]
      have hmiss1 : (((Ctfam q).outputDist O_A).toOuterMeasure
          {y | (outTaskFam q y).1 ∉ S}).toReal ≤
          1 - 1 / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) := by
        have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          ((Ctfam q).outputDist O_A) {y | (outTaskFam q y).1 ∈ S}
        have hset : {y | (outTaskFam q y).1 ∉ S} = ({y | (outTaskFam q y).1 ∈ S})ᶜ := rfl
        rw [hset, hmargtfam q O_A S] at *
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hratio : 1 / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤ (S.card : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos, one_div_mul_eq_div]; exact hS
        linarith
      have hpow_le : (1 - 1 / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1))) ^ tq q ≤ 1 / 12 := by
        have h1 : (1 - 1 / ((r : ℝ) * (2 : ℝ) ^ (q.1 + 1))) ^ tq q ≤ Real.exp (-3) :=
          Real.one_sub_pow_le_exp
            (div_le_one_of_le₀ (by
              have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
              have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (q.1 + 1) := one_le_pow₀ (by norm_num)
              nlinarith) (by positivity))
            (by
              have hteq : (tq q : ℝ) = 3 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1) := by
                dsimp [tq]; push_cast; rfl
              rw [hteq]
              have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q.1 + 1) := by positivity
              field_simp; rfl)
        have he3 : Real.exp (-3) ≤ 1 / 12 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num), inv_div, div_one]
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        exact h1.trans he3
      exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hmiss1 _).trans hpow_le
    refine ⟨Wb, hFb, Cb, outB, by rw [hqb, hqtfam q], fun 𝒟 O_A hOA _ a b _ _ hmem ↦ ?_,
      fun 𝒟 O_A hOA x L hLcard hLlt ↦ ?_, fun 𝒟 O_A hOA y Rset hRcard hRgt ↦ ?_⟩
    · refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (Cb.outputDist O_A) ?_).trans
        (hall_ok 𝒟 O_A hOA)
      intro z hz
      by_contra hno
      simp only [Set.mem_ofPred_eq, not_exists, Classical.not_not] at hno
      apply hz
      dsimp only [outB, minE, maxF]
      constructor
      · refine Finset.le_min' _ _ _ fun r hr ↦ ?_
        rcases Finset.mem_image.mp hr with ⟨h, _, rfl⟩
        exact (hmem (outTaskFam q (outb z h)).1).1.trans (hno h).1
      · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
        rcases Finset.mem_image.mp hr with ⟨h, _, rfl⟩
        exact (hno h).2.2.2.trans (hmem (outTaskFam q (outb z h)).1).2
    · -- NO instance left bucket: fail only if all miss `L` OR some `l1QFME` fails
      have hunion := pmf_toOuterMeasure_union_le (Cb.outputDist O_A) (S := {z | ¬ (minE z < x)})
        (A := {z | ∃ h : Fin (tq q),
          let v := outTaskFam q (outb z h)
          ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
            lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))})
        (B := {z | ∀ h : Fin (tq q), (outTaskFam q (outb z h)).1 ∉ L})
        (by
          intro z hz; by_contra hAB
          simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_forall,
            Classical.not_not] at hAB
          rcases hAB with ⟨h1, ⟨h₀, hh₀⟩⟩
          exact hz ((Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ h₀))).trans_lt
            ((h1 h₀).2.1.trans_lt (hLlt _ hh₀))))
      linarith [hunion, hall_ok 𝒟 O_A hOA, hmiss_set O_A L hLcard]
    · -- NO instance right bucket
      have hunion := pmf_toOuterMeasure_union_le (Cb.outputDist O_A) (S := {z | ¬ (y < maxF z)})
        (A := {z | ∃ h : Fin (tq q),
          let v := outTaskFam q (outb z h)
          ¬ (distMean (𝒟 v.1) ≤ v.2.1 ∧ v.2.1 ≤ upperExtremalMean (𝒟 v.1) (β_call q) ∧
            lowerExtremalMean (𝒟 v.1) (β_call q) ≤ v.2.2 ∧ v.2.2 ≤ distMean (𝒟 v.1))})
        (B := {z | ∀ h : Fin (tq q), (outTaskFam q (outb z h)).1 ∉ Rset})
        (by
          intro z hz; by_contra hAB
          simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_forall,
            Classical.not_not] at hAB
          rcases hAB with ⟨h1, ⟨h₀, hh₀⟩⟩
          have hle_max : (outTaskFam q (outb z h₀)).2.2 ≤ maxF z :=
            Finset.le_max' (Finset.univ.image fun h : Fin (tq q) ↦ (outTaskFam q (outb z h)).2.2) _
              (Finset.mem_image_of_mem (fun h : Fin (tq q) ↦ (outTaskFam q (outb z h)).2.2)
                (Finset.mem_univ h₀))
          exact hz ((hRgt _ hh₀).trans_le ((h1 h₀).2.2.1.trans hle_max)))
      linarith [hunion, hall_ok 𝒟 O_A hOA, hmiss_set O_A Rset hRcard]
  choose Wbfam hFbfam Cbfam outBfam hqbfam hyesbfam hnoLbfam hnoRbfam using hbucket_ex
  let _ : ∀ q, Fintype (Wbfam q) := hFbfam
  -- Compose all `r` buckets sequentially via induction on `k ≤ r`, tracking `(min x̂, max ŷ)`!
  have hcomp : ∀ k : ℕ, k ≤ r →
      ∃ (Wk : Type) (_ : Fintype Wk)
        (Ck : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) Wk)
        (outK : (Fin m × Fin (n + 1) × G) × OracleMode × Wk → ℝ × ℝ),
        Ck.queries = (∑ q : Fin r, if q.1 < k then tq q * T_call q else 0) ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          HasSimilarMeans γ 𝒟 →
          ∀ a b : ℝ, a ≤ b → b - a ≤ γ * (n : ℝ) → (∀ i, distMean (𝒟 i) ∈ Set.Icc a b) →
          ((Ck.outputDist O_A).toOuterMeasure
            {z | ¬ (a ≤ (outK z).1 ∧ (outK z).2 ≤ b)}).toReal ≤ (k : ℝ) / (6 * (r : ℝ))) ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          ∀ (qL : Fin r) (_ : qL.1 < k) (x : ℝ) (L : Finset (Fin m)),
            (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (qL.1 + 1)) ≤ (L.card : ℝ) →
            (∀ i ∈ L, upperExtremalMean (𝒟 i) (β_call qL) < x) →
            ((Ck.outputDist O_A).toOuterMeasure {z | ¬ ((outK z).1 < x)}).toReal ≤
              1 / (6 * (r : ℝ)) + 1 / 12) ∧
        (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _), IsQuantumQueryAccess 𝒟 g₀ O_A →
          ∀ (qR : Fin r) (_ : qR.1 < k) (y : ℝ) (Rset : Finset (Fin m)),
            (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (qR.1 + 1)) ≤ (Rset.card : ℝ) →
            (∀ i ∈ Rset, y < lowerExtremalMean (𝒟 i) (β_call qR)) →
            ((Ck.outputDist O_A).toOuterMeasure {z | ¬ (y < (outK z).2)}).toReal ≤
              1 / (6 * (r : ℝ)) + 1 / 12) := by
    intro k
    induction k with
    | zero =>
      intro _
      -- Base `k = 0`: `(x̂, ŷ) = (n, 0)` (for any `[a, b]` containing a mean `μ ∈ [0, n]`, `a ≤ n`
      -- and `0 ≤ b`!)
      refine ⟨Unit, inferInstance, QuantumOracleCircuit.ofPMF s₀ (PMF.pure ()), fun _ ↦ ((n : ℝ),
        0),
        by rw [QuantumOracleCircuit.queries_ofPMF]; simp, fun 𝒟 O_A _ _ a b _ _ hmem ↦ ?_,
        fun _ _ _ qL hqL _ _ _ _ ↦ absurd hqL (Nat.not_lt_zero _),
        fun _ _ _ qR hqR _ _ _ _ ↦ absurd hqR (Nat.not_lt_zero _)⟩
      have h0 : distMean (𝒟 ⟨0, by omega⟩) ∈ Set.Icc a b := hmem ⟨0, by omega⟩
      have ha_le : a ≤ n := h0.1.trans (distMean_le _)
      have h0_le : 0 ≤ b := (distMean_nonneg _).trans h0.2
      have hemp : {z : (Fin m × Fin (n + 1) × G) × OracleMode × Unit | ¬ (a ≤ (n : ℝ) ∧
        0 ≤ b)} = ∅ := by
        ext z; simp [ha_le, h0_le]
      rw [hemp]; simp
    | succ k ih =>
      intro hk
      obtain ⟨Wk, hFk, Ck, outK, hqk, hyesk, hnoLk, hnoRk⟩ := ih (by omega)
      let _ : Fintype Wk := hFk
      let qk : Fin r := ⟨k, by omega⟩
      obtain ⟨W', hF', C', out', hq', hout'⟩ :=
        QuantumOracleCircuit.exists_seq_var Ck (Cbfam qk).queries
          (fun _ ↦ Wbfam qk) (fun _ ↦ Cbfam qk) (fun _ ↦ le_rfl)
      let outNew : (Fin m × Fin (n + 1) × G) × OracleMode × W' → ℝ × ℝ := fun z ↦
        (min (outK (out' z).1).1 (outBfam qk (out' z).2).1,
         max (outK (out' z).1).2 (outBfam qk (out' z).2).2)
      have hq_eq : C'.queries = ∑ q : Fin r, if q.1 < k + 1 then tq q * T_call q else 0 := by
        rw [hq', hqk, hqbfam qk]
        have hsplit : ∀ q : Fin r,
            (if q.1 < k + 1 then tq q * T_call q else 0) =
            (if q.1 < k then tq q * T_call q else 0) +
              (if q = qk then tq qk * T_call qk else 0) := fun q ↦ by
          by_cases h1 : q.1 < k
          · have hne : q ≠ qk := fun h ↦ by have := congrArg Fin.val h; dsimp [qk] at this; omega
            have hlt : q.1 < k + 1 := by omega
            simp [h1, hne, hlt]
          · by_cases h2 : q = qk
            · subst h2; simp [qk]
            · have hnot : ¬ (q.1 < k + 1) := by
                intro hc; apply h2; exact Fin.ext (by dsimp [qk]; omega)
              simp [h1, h2, hnot]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single qk]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨W', hF', C', outNew, hq_eq, fun 𝒟 O_A hOA hsim a b hab hlen hmem ↦ ?_,
        fun 𝒟 O_A hOA qL hqL x L hLcard hLlt ↦ ?_,
        fun 𝒟 O_A hOA qR hqR y Rset hRcard hRgt ↦ ?_⟩
      · -- YES case induction step
        let Good₁ (x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × Wk) : Prop :=
          a ≤ (outK x₁).1 ∧ (outK x₁).2 ≤ b
        let Bad (w : Σ _ : (Fin m × Fin (n + 1) × G) × OracleMode × Wk,
            (Fin m × Fin (n + 1) × G) × OracleMode × Wbfam qk) : Prop :=
          ¬ (a ≤ min (outK w.1).1 (outBfam qk w.2).1 ∧
            max (outK w.1).2 (outBfam qk w.2).2 ≤ b)
        have hpush : ((C'.outputDist O_A).toOuterMeasure
            {z | ¬ (a ≤ (outNew z).1 ∧ (outNew z).2 ≤ b)}).toReal =
            (((C'.outputDist O_A).map out').toOuterMeasure {w | Bad w}).toReal := by
          rw [pmf_map_toOuterMeasure_toReal]; rfl
        rw [hpush, hout' O_A]
        have hcomb := pmf_sigmaBind_bad_le (Ck.outputDist O_A) (fun _ ↦ (Cbfam qk).outputDist O_A)
          Good₁ Bad (by positivity : (0 : ℝ) ≤ 1 / (6 * (r : ℝ)))
          (hyesk 𝒟 O_A hOA hsim a b hab hlen hmem) fun x₁ hg1 ↦ by
            refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono
              ((Cbfam qk).outputDist O_A) ?_).trans
              (hyesbfam qk 𝒟 O_A hOA hsim a b hab hlen hmem)
            intro x₂ hx₂ hgood2
            exact hx₂ ⟨le_min hg1.1 hgood2.1, max_le hg1.2 hgood2.2⟩
        have hrhs : (k : ℝ) / (6 * (r : ℝ)) + 1 / (6 * (r : ℝ)) =
          ((k + 1 : ℕ) : ℝ) / (6 * (r : ℝ)) := by
          push_cast; ring
        linarith
      · -- NO case left bucket: either `qL.1 < k` (in `Ck`) or `qL = qk` (in `Cbfam qk`)
        let Bad (w : Σ _ : (Fin m × Fin (n + 1) × G) × OracleMode × Wk,
            (Fin m × Fin (n + 1) × G) × OracleMode × Wbfam qk) : Prop :=
          ¬ (min (outK w.1).1 (outBfam qk w.2).1 < x)
        have hpush : ((C'.outputDist O_A).toOuterMeasure {z | ¬ ((outNew z).1 < x)}).toReal =
            (((C'.outputDist O_A).map out').toOuterMeasure {w | Bad w}).toReal := by
          rw [pmf_map_toOuterMeasure_toReal]; rfl
        rw [hpush, hout' O_A]
        by_cases hlt : qL.1 < k
        · have hcomb := pmf_sigmaBind_bad_le (Ck.outputDist O_A) (fun _ ↦ (Cbfam qk).outputDist O_A)
            (fun x₁ ↦ (outK x₁).1 < x) Bad le_rfl (hnoLk 𝒟 O_A hOA qL hlt x L hLcard hLlt)
            fun x₁ hg1 ↦ by
              have hemp : {x₂ : (Fin m × Fin (n + 1) × G) × OracleMode × Wbfam qk |
                  Bad ⟨x₁, x₂⟩} = ∅ := by
                ext x₂; simp [Bad, min_lt_iff, hg1]
              rw [hemp]; simp
          linarith
        · have heq : qk = qL := Fin.ext (by dsimp [qk]; omega)
          have hLcard' : (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (qk.1 + 1)) ≤ (L.card : ℝ) := by
            rw [heq]; exact hLcard
          have hLlt' : ∀ i ∈ L, upperExtremalMean (𝒟 i) (β_call qk) < x := by
            rw [heq]; exact hLlt
          have h0 : ((Ck.outputDist O_A).toOuterMeasure {x₁ | ¬ True}).toReal ≤ 0 := by simp
          have hcomb := pmf_sigmaBind_bad_le (Ck.outputDist O_A) (fun _ ↦ (Cbfam qk).outputDist O_A)
            (fun _ ↦ True) Bad (by positivity : (0 : ℝ) ≤ 1 / (6 * (r : ℝ)) + 1 / 12) h0
            fun x₁ _ ↦ by
              refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono
                ((Cbfam qk).outputDist O_A) ?_).trans
                (hnoLbfam qk 𝒟 O_A hOA x L hLcard' hLlt')
              intro x₂ hx₂ hgood2
              exact hx₂ (lt_of_le_of_lt (min_le_right _ _) hgood2)
          linarith
      · -- NO case right bucket
        let Bad (w : Σ _ : (Fin m × Fin (n + 1) × G) × OracleMode × Wk,
            (Fin m × Fin (n + 1) × G) × OracleMode × Wbfam qk) : Prop :=
          ¬ (y < max (outK w.1).2 (outBfam qk w.2).2)
        have hpush : ((C'.outputDist O_A).toOuterMeasure {z | ¬ (y < (outNew z).2)}).toReal =
            (((C'.outputDist O_A).map out').toOuterMeasure {w | Bad w}).toReal := by
          rw [pmf_map_toOuterMeasure_toReal]; rfl
        rw [hpush, hout' O_A]
        by_cases hlt : qR.1 < k
        · have hcomb := pmf_sigmaBind_bad_le (Ck.outputDist O_A) (fun _ ↦ (Cbfam qk).outputDist O_A)
            (fun x₁ ↦ y < (outK x₁).2) Bad le_rfl (hnoRk 𝒟 O_A hOA qR hlt y Rset hRcard hRgt)
            fun x₁ hg1 ↦ by
              have hemp : {x₂ : (Fin m × Fin (n + 1) × G) × OracleMode × Wbfam qk |
                  Bad ⟨x₁, x₂⟩} = ∅ := by
                ext x₂; simp [Bad, lt_max_iff, hg1]
              rw [hemp]; simp
          linarith
        · have heq : qk = qR := Fin.ext (by dsimp [qk]; omega)
          have hRcard' : (m : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (qk.1 + 1)) ≤ (Rset.card : ℝ) := by
            rw [heq]; exact hRcard
          have hRgt' : ∀ i ∈ Rset, y < lowerExtremalMean (𝒟 i) (β_call qk) := by
            rw [heq]; exact hRgt
          have h0 : ((Ck.outputDist O_A).toOuterMeasure {x₁ | ¬ True}).toReal ≤ 0 := by simp
          have hcomb := pmf_sigmaBind_bad_le (Ck.outputDist O_A) (fun _ ↦ (Cbfam qk).outputDist O_A)
            (fun _ ↦ True) Bad (by positivity : (0 : ℝ) ≤ 1 / (6 * (r : ℝ)) + 1 / 12) h0
            fun x₁ _ ↦ by
              refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono
                ((Cbfam qk).outputDist O_A) ?_).trans
                (hnoRbfam qk 𝒟 O_A hOA y Rset hRcard' hRgt')
              intro x₂ hx₂ hgood2
              exact hx₂ (lt_of_lt_of_le hgood2 (le_max_right _ _))
          linarith
  obtain ⟨Wtot, hFtot, Ctot, outTot, hqtot, hyestot, hnoLtot, hnoRtot⟩ := hcomp r le_rfl
  let _ : Fintype Wtot := hFtot
  let acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × Wtot) :=
    Finset.univ.filter fun z ↦ (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ)
  -- Query complexity bound `≤ 3 * 10^21 * (log(1 / ε) + 1) ^ 3 / ε`
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  have hq_ub : (Ctot.queries : ℝ) ≤ 3000000000000000000000 * (Real.log (1 / ε) + 1) ^ 3 / ε := by
    rw [hqtot]
    have hterm : ∀ q : Fin r,
        ((if q.1 < r then tq q * T_call q else 0 : ℕ) : ℝ) ≤
          300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε := by
      intro q
      simp only [q.2, ite_true, Nat.cast_mul]
      -- Bound `log(1 / δq q) + 1 ≤ 20 * (log(1 / ε) + 1)`
      have hlogδ : Real.log (1 / δq q) + 1 ≤ 20 * (Real.log (1 / ε) + 1) := by
        have h1 : 1 / δq q = 6 * (r : ℝ) * (tq q : ℝ) := by
          dsimp [δq]; rw [one_div_one_div]
        have h2 : 6 * (r : ℝ) * (tq q : ℝ) ≤ 18 * (r : ℝ) ^ 2 * (68 / ε) := by
          have htq_eq : (tq q : ℝ) = 3 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1) := by
            dsimp [tq]; push_cast; rfl
          have h2q : (2 : ℝ) ^ (q.1 + 1) ≤ (2 : ℝ) ^ r :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [htq_eq]
          have hmul : 6 * (r : ℝ) * (3 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1)) ≤
              6 * (r : ℝ) * (3 * (r : ℝ) * (34 / ε)) := by
            have h1' : (2 : ℝ) ^ (q.1 + 1) ≤ 34 / ε := h2q.trans h2r_le
            gcongr
          linarith [show 6 * (r : ℝ) * (3 * (r : ℝ) * (34 / ε)) = 18 * (r : ℝ) ^ 2 * (34 / ε) by
            ring, show 18 * (r : ℝ) ^ 2 * (34 / ε) ≤ 18 * (r : ℝ) ^ 2 * (68 / ε) by
            have : (0 : ℝ) ≤ (r : ℝ) ^ 2 / ε := by positivity
            have hr1 : 18 * (r : ℝ) ^ 2 * (68 / ε) - 18 * (r : ℝ) ^ 2 * (34 / ε) =
                612 * ((r : ℝ) ^ 2 / ε) := by ring
            linarith]
        have h3 : 18 * (r : ℝ) ^ 2 * (68 / ε) ≤ (1 / ε) ^ 4 * 122400000 := by
          have hr_pow : (r : ℝ) ≤ 10 * (1 / ε) := by
            have hle : Real.log (1 / ε) + 1 ≤ 1 / ε := by
              have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ε by positivity)
              linarith
            linarith
          have h1ε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
          have hr2 : (r : ℝ) ^ 2 ≤ 100 * (1 / ε) ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_pow 2
            linarith [show (10 * (1 / ε)) ^ 2 = 100 * (1 / ε) ^ 2 by ring]
          have h1ε3 : (1 / ε) ^ 3 ≤ (1 / ε) ^ 4 := by
            rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / ε by positivity) 3]
          calc 18 * (r : ℝ) ^ 2 * (68 / ε)
              ≤ 18 * (100 * (1 / ε) ^ 2) * (68 * (1 / ε)) := by
                have heq : 68 / ε = 68 * (1 / ε) := by ring
                rw [heq]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by norm_num))
                  (by positivity)
            _ = 122400 * (1 / ε) ^ 3 := by ring
            _ ≤ 122400000 * (1 / ε) ^ 4 := by
                have hnn : (0 : ℝ) ≤ (1 / ε) ^ 3 := by positivity
                nlinarith
            _ = (1 / ε) ^ 4 * 122400000 := by ring
        have hlog_le : Real.log (1 / δq q) ≤ Real.log ((1 / ε) ^ 4 * 122400000) := by
          rw [h1]
          exact Real.log_le_log (by
            have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
            have : (1 : ℝ) ≤ tq q := Nat.one_le_cast.mpr (htq_pos q)
            positivity) (h2.trans h3)
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlog_le
        push_cast at hlog_le
        have hlogC : Real.log 122400000 < 19 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have h27 : (2.7 : ℝ) ^ (19 : ℕ) < Real.exp 19 := by
            calc (2.7 : ℝ) ^ (19 : ℕ) < (Real.exp 1) ^ (19 : ℕ) :=
                  pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
              _ = Real.exp 19 := by rw [← Real.exp_nat_mul]; norm_num
          have hnum : (122400000 : ℝ) < (2.7 : ℝ) ^ (19 : ℕ) := by norm_num
          linarith
        linarith
      -- Bound `(tq q : ℝ) / β_call q ≤ 204 * r / ε`
      have hratio : (tq q : ℝ) / β_call q ≤ 204 * (r : ℝ) / ε := by
        have htq_eq : (tq q : ℝ) = 3 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1) := by
          dsimp [tq]; push_cast; rfl
        dsimp [β_call]
        rcases le_total (β_prev q) (1 / 2) with h | h
        · rw [min_eq_left h, htq_eq]
          dsimp [β_prev]
          rw [pow_succ]
          have h2q : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
          have hsimp : 3 * (r : ℝ) * ((2 : ℝ) ^ q.1 * 2) / (ε / 8 * (2 : ℝ) ^ q.1) =
              48 * (r : ℝ) / ε := by field_simp; ring
          rw [hsimp]
          exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hε0.le
        · rw [min_eq_right h, htq_eq]
          have h2q : (2 : ℝ) ^ (q.1 + 1) ≤ 34 / ε :=
            (pow_le_pow_right₀ (by norm_num) (by omega : q.1 + 1 ≤ r)).trans h2r_le
          have hdiv : 3 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1) / (1 / 2) =
              6 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1) := by ring
          rw [hdiv]
          calc 6 * (r : ℝ) * (2 : ℝ) ^ (q.1 + 1)
              ≤ 6 * (r : ℝ) * (34 / ε) := mul_le_mul_of_nonneg_left h2q (by positivity)
            _ = 204 * (r : ℝ) / ε := by ring
      have hT_ub : (T_call q : ℝ) ≤ 120000000000000001 * (Real.log (1 / ε) + 1) / β_call q := by
        have h1 : (T_call q : ℝ) <
            6000000000000000 * (Real.log (1 / δq q) + 1) / β_call q + 1 :=
          Nat.ceil_lt_add_one (by
            have : (1 : ℝ) ≤ 1 / δq q := (one_le_div (hδq_pos q)).mpr (hδq_lt1 q).le
            have := Real.log_nonneg this
            have := hβ_call_pos q
            positivity)
        have h2 : 1 ≤ (Real.log (1 / ε) + 1) / β_call q := by
          rw [le_div_iff₀ (hβ_call_pos q)]
          linarith [hβ_call_lt1 q]
        have h3 : 6000000000000000 * (Real.log (1 / δq q) + 1) / β_call q ≤
            120000000000000000 * (Real.log (1 / ε) + 1) / β_call q := by
          rw [div_le_div_iff_of_pos_right (hβ_call_pos q)]
          linarith
        have h120 : 120000000000000000 * (Real.log (1 / ε) + 1) / β_call q +
            (Real.log (1 / ε) + 1) / β_call q =
            120000000000000001 * (Real.log (1 / ε) + 1) / β_call q := by ring
        linarith
      calc (tq q : ℝ) * (T_call q : ℝ)
          ≤ (tq q : ℝ) * (120000000000000001 * (Real.log (1 / ε) + 1) / β_call q) :=
            mul_le_mul_of_nonneg_left hT_ub (Nat.cast_nonneg _)
        _ = 120000000000000001 * (Real.log (1 / ε) + 1) * ((tq q : ℝ) / β_call q) := by ring
        _ ≤ 120000000000000001 * (Real.log (1 / ε) + 1) * (204 * (r : ℝ) / ε) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ 120000000000000001 * (Real.log (1 / ε) + 1) *
              (204 * (10 * (Real.log (1 / ε) + 1)) / ε) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hε0.le
        _ = 244800000000000002040 * (Real.log (1 / ε) + 1) ^ 2 / ε := by ring
        _ ≤ 300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε := by
            have hnn : 0 ≤ (Real.log (1 / ε) + 1) ^ 2 / ε := by positivity
            have hdiff : 300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε -
                244800000000000002040 * (Real.log (1 / ε) + 1) ^ 2 / ε =
                55199999999999997960 * ((Real.log (1 / ε) + 1) ^ 2 / ε) := by ring
            linarith
    rw [Nat.cast_sum]
    calc ∑ q : Fin r, ((if q.1 < r then tq q * T_call q else 0 : ℕ) : ℝ)
        ≤ ∑ _q : Fin r, (300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε) :=
          Finset.sum_le_sum fun q _ ↦ hterm q
      _ = (r : ℝ) * (300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε) := by
          simp
      _ ≤ (10 * (Real.log (1 / ε) + 1)) *
            (300000000000000000000 * (Real.log (1 / ε) + 1) ^ 2 / ε) :=
          mul_le_mul_of_nonneg_right hr_le_log (by positivity)
      _ = 3000000000000000000000 * (Real.log (1 / ε) + 1) ^ 3 / ε := by ring
  -- Helper: `Ctot.acceptProb acc O_A = ((Ctot.outputDist O_A).toOuterMeasure {z | ...}).toReal`
  have hacc_eq : ∀ O_A, Ctot.acceptProb acc O_A =
      ((Ctot.outputDist O_A).toOuterMeasure
        {z | (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ)}).toReal := fun O_A ↦ by
    rw [QuantumOracleCircuit.acceptProb_eq_sum, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    dsimp only [acc]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmass : ‖(Ctot.run O_A).ofLp z‖ ^ 2 = (Ctot.outputDist O_A z).toReal := by
      rw [QuantumOracleCircuit.outputDist_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    by_cases h : (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ) <;>
      simp only [Set.mem_ofPred_eq, h, ite_true, ite_false, hmass]
  -- Verify `IsQuantumQueryTester γ ε g₀ Ctot acc`
  refine ⟨Wtot, hFtot, Classical.decEq Wtot, Ctot, acc, hq_ub, isQuantumQueryTester_iff.mpr ⟨?_,
    ?_⟩⟩
  · -- YES case: `HasSimilarMeans γ 𝒟` → `acceptProb ≥ 5 / 6 ≥ 2 / 3`
    intro 𝒟 O_A hOA hsim
    rcases hasSimilarMeans_iff.mp hsim with ⟨a, b, hab, hlen, hmem⟩
    have hfail := hyestot 𝒟 O_A hOA hsim a b hab hlen hmem
    have hrr : (r : ℝ) / (6 * (r : ℝ)) = 1 / 6 := by
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      field_simp
    rw [hrr] at hfail
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (Ctot.outputDist O_A)
      {z | (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ)}
    have hmono : ((Ctot.outputDist O_A).toOuterMeasure
        ({z | (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ)})ᶜ).toReal ≤
        ((Ctot.outputDist O_A).toOuterMeasure
          {z | ¬ (a ≤ (outTot z).1 ∧ (outTot z).2 ≤ b)}).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun z hz hgood ↦
        hz (show (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ) by linarith [hgood.1, hgood.2])
    rw [hacc_eq O_A]; linarith
  · -- NO case: `IsFarFromSimilarMeans γ ε 𝒟` → `acceptProb ≤ 1 / 3`
    intro 𝒟 O_A hOA hfar
    obtain ⟨x, y, hx0, hyn, hyx, hRsum, hLsum⟩ :=
      exists_interval_far_from_similar_means (by omega : 0 < m) hγ0.le hγ1.le hε0 hfar
    have hγn_nn : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0.le (Nat.cast_nonneg n)
    have hxn : x ≤ n := by linarith
    have hy0 : 0 ≤ y := by linarith
    obtain ⟨qL, Lset, hLmem, hLcard⟩ := dyadic_bucket_find hr_pos hε0 h2r_ge
      (fun i ↦ distMean (𝒟 i) < x) (fun i ↦ minL1ToMean (𝒟 i) x)
      (fun i _ ↦ ⟨minL1ToMean_nonneg (𝒟 i) x, minL1ToMean_le_two (𝒟 i) hx0 hxn⟩) hLsum
    obtain ⟨qR, Rset, hRmem, hRcard⟩ := dyadic_bucket_find hr_pos hε0 h2r_ge
      (fun i ↦ y < distMean (𝒟 i)) (fun i ↦ minL1ToMean (𝒟 i) y)
      (fun i _ ↦ ⟨minL1ToMean_nonneg (𝒟 i) y, minL1ToMean_le_two (𝒟 i) hy0 hyn⟩) hRsum
    have hLlt : ∀ i ∈ Lset, upperExtremalMean (𝒟 i) (β_call qL) < x := fun i hi ↦ by
      have hmem := hLmem i hi
      exact upperExtremalMean_lt_of_lt_minL1ToMean (hβ_call_pos qL).le hmem.1 hxn
        ((min_le_left _ _).trans_lt hmem.2.1)
    have hRgt : ∀ i ∈ Rset, y < lowerExtremalMean (𝒟 i) (β_call qR) := fun i hi ↦ by
      have hmem := hRmem i hi
      exact lt_lowerExtremalMean_of_lt_minL1ToMean (hβ_call_pos qR).le hy0 hmem.1
        ((min_le_left _ _).trans_lt hmem.2.1)
    have hfailL := hnoLtot 𝒟 O_A hOA qL qL.2 x Lset hLcard hLlt
    have hfailR := hnoRtot 𝒟 O_A hOA qR qR.2 y Rset hRcard hRgt
    -- Since `r ≥ 4`? Wait: `16 / ε > 16`, so `r = clog 2 ⌈16 / ε⌉ ≥ 5`, hence `2 / (6 r) ≤ 1 / 15 <
    -- 1 / 6`!
    have hr_ge4 : 4 ≤ r := by
      have h16 : 16 < Nat.ceil (16 / ε) := by
        have : (16 : ℝ) < 16 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
        exact Nat.cast_lt.mp (this.trans_le (Nat.le_ceil _))
      have hle : 2 ^ 4 ≤ Nat.ceil (16 / ε) := by omega
      have h4 : 4 ≤ Nat.clog 2 (Nat.ceil (16 / ε)) := by
        by_contra hlt; push Not at hlt
        have hlt' : Nat.clog 2 (Nat.ceil (16 / ε)) ≤ 3 := by omega
        have hpow : Nat.ceil (16 / ε) ≤ 2 ^ 3 :=
          (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hlt')
        omega
      exact h4
    have h6r : 1 / (6 * (r : ℝ)) + 1 / (6 * (r : ℝ)) ≤ 1 / 12 := by
      have hr4 : (4 : ℝ) ≤ r := Nat.cast_le.mpr hr_ge4
      rw [show 1 / (6 * (r : ℝ)) + 1 / (6 * (r : ℝ)) = 1 / (3 * (r : ℝ)) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hunion := pmf_toOuterMeasure_union_le (Ctot.outputDist O_A)
      (S := {z | (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ)})
      (A := {z | ¬ ((outTot z).1 < x)}) (B := {z | ¬ (y < (outTot z).2)})
      (by
        intro z hz; by_contra hAB
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Classical.not_not] at hAB
        have hz' : (outTot z).2 - (outTot z).1 ≤ γ * (n : ℝ) := hz
        linarith [hz', hAB.1, hAB.2, hyx])
    rw [hacc_eq O_A]
    linarith

end Papers.arxiv_2608_00741
