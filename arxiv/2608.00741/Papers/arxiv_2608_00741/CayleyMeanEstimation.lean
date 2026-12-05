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

public import Papers.arxiv_2608_00741.CayleyOperator
public import Papers.arxiv_2608_00741.CircuitCombinators

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Cayley-Phase Quantum Mean Estimation

This module builds the iterative Cayley-phase estimator (`cayley_iterative_mean_estimation`) on
top of `CayleyOperator` and `CircuitCombinators`: starting from a coarse mean estimate `m₀` and
variance scale `s > 0` with `|m₀ - 𝔼[X]| ≤ 2 s` and `σ(X) ≤ 2 s`, `K` adaptive halving rounds
produce `est` satisfying `|est - 𝔼[X]| ≤ 2 s / 2^K` with failure probability `≤ 1 / 16` in at
most `65000000 * 2^K` oracle queries.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF

/-- Elementary geometric series bound for the iterative Cayley query schedule. -/
private theorem sum_cayley_schedule_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (K - k + 6) * 2 ^ k ≤ 16 * 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range K, (K + 1 - k + 6) * 2 ^ k =
        ∑ k ∈ Finset.range K, (K - k + 6) * 2 ^ k + ∑ k ∈ Finset.range K, 2 ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.mp hk
      have : K + 1 - k + 6 = (K - k + 6) + 1 := by omega
      rw [this, add_mul, one_mul]
    have hgeom : ∑ k ∈ Finset.range K, 2 ^ k ≤ 2 ^ K := by
      clear ih hsplit
      induction K with
      | zero => simp
      | succ K ihK => rw [Finset.sum_range_succ, pow_succ]; omega
    have hlast : (K + 1 - K + 6) * 2 ^ K = 7 * 2 ^ K := by
      have : K + 1 - K + 6 = 7 := by omega
      rw [this]
    rw [hsplit, hlast, pow_succ]
    omega

/-- **Iterative Cayley-phase quantum mean estimator**: given an initial estimate `m₀ : ℝ`, a scale
`s > 0`, and number of halving rounds `K : ℕ`, there exists a circuit making at most
`65000000 * 2 ^ K` queries to `O_Ω` whose output `m_K` satisfies
`|m_K - 𝔼[X]| ≤ 2 * s / 2 ^ K` with failure probability at most `1 / 16` whenever
`|m₀ - 𝔼[X]| ≤ 2 * s` and `σ(X) ≤ 2 * s`. -/
theorem cayley_iterative_mean_estimation {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (X : Ω → ℝ)
    (m₀ s : ℝ) (hs : 0 < s) (K : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (est : (Ω × G) × OracleMode × W → ℝ),
      C.queries ≤ 65000000 * 2 ^ K ∧
      ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        |m₀ - rvMean p X| ≤ 2 * s →
        rvStd p X ≤ 2 * s →
        ((C.outputDist U).toOuterMeasure
          {x | ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ K ≤ est x ∧
            est x ≤ rvMean p X + 2 * s / (2 : ℝ) ^ K)}).toReal ≤
          (1 / 16 : ℝ) - (1 / 16 : ℝ) / (2 : ℝ) ^ K := by
  classical
  have : Nonempty (Ω × G) := ⟨init⟩
  suffices hrec : ∀ (K : ℕ) (B : ℕ), K ≤ B →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (C : QuantumOracleCircuit (Ω × G) W) (est : (Ω × G) × OracleMode × W → ℝ),
        C.queries = 4032000 * ∑ k ∈ Finset.range K, (B - k + 6) * 2 ^ k ∧
        ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
          IsPurifiedOracle p init U →
          |m₀ - rvMean p X| ≤ 2 * s →
          rvStd p X ≤ 2 * s →
          ((C.outputDist U).toOuterMeasure
            {x | ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ K ≤ est x ∧
              est x ≤ rvMean p X + 2 * s / (2 : ℝ) ^ K)}).toReal ≤
            ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (B - k + 6) by
    obtain ⟨W, hF, hD, C, est, hq, hprob⟩ := hrec K K le_rfl
    refine ⟨W, hF, hD, C, est, ?_, fun p U hU hm0 hσ ↦ ?_⟩
    · rw [hq]
      calc 4032000 * ∑ k ∈ Finset.range K, (K - k + 6) * 2 ^ k
          ≤ 4032000 * (16 * 2 ^ K) := Nat.mul_le_mul_left _ (sum_cayley_schedule_le K)
        _ = (4032000 * 16) * 2 ^ K := by ring
        _ ≤ 65000000 * 2 ^ K := Nat.mul_le_mul_right _ (by norm_num)
    · refine (hprob p U hU hm0 hσ).trans ?_
      have hind : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - k + 6) =
          (1 / 64 : ℝ) * (1 - 1 / (2 : ℝ) ^ n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ]
          have hshift : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n + 1 - k + 6) =
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - k + 6) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k < n := Finset.mem_range.mp hk
            rw [show n + 1 - k + 6 = (n - k + 6) + 1 by omega, pow_succ']
          rw [hshift, ihn, show n + 1 - n + 6 = 7 by omega, pow_succ]
          ring
      rw [hind K]
      have hpos : 0 ≤ 1 - 1 / (2 : ℝ) ^ K := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have h2 : 1 / (2 : ℝ) ^ K ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      have hfac : (1 / 16 : ℝ) - (1 / 16 : ℝ) / (2 : ℝ) ^ K =
          (1 / 16 : ℝ) * (1 - 1 / (2 : ℝ) ^ K) := by ring
      linarith
  intro K B hKB
  induction K with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance,
      QuantumOracleCircuit.ofPMF init (PMF.pure ()), fun _ ↦ m₀,
      by rw [QuantumOracleCircuit.queries_ofPMF]; simp, fun p U _ hm0 _ ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one]
    have hgood : rvMean p X - 2 * s ≤ m₀ ∧ m₀ ≤ rvMean p X + 2 * s := by
      have := abs_le.mp hm0; exact ⟨by linarith, by linarith⟩
    have hempty : {x : (Ω × G) × OracleMode × Unit |
        ¬ (rvMean p X - 2 * s ≤ m₀ ∧ m₀ ≤ rvMean p X + 2 * s)} = ∅ := by
      ext x; simp [hgood]
    rw [hempty]; simp
  | succ K ih =>
    obtain ⟨W₁, hF₁, hD₁, C₁, est₁, hq₁, hprob₁⟩ := ih (by omega)
    let _ : Fintype W₁ := hF₁
    let _ : DecidableEq W₁ := hD₁
    let M : ℕ := 28000 * 2 ^ K
    have hM1000 : 1000 ≤ M := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      dsimp only [M]; omega
    have hM2 : 2 ≤ M := by omega
    let r : ℕ := 36 * (B - K + 6)
    have hr : 1 ≤ r := by dsimp only [r]; omega
    let α : ℝ := 2000 * s
    have hα : 0 < α := by positivity
    have hstage_exist : ∀ x₁ : (Ω × G) × OracleMode × W₁,
        ∃ (W₂ : Type) (_ : Fintype W₂) (C₂ : QuantumOracleCircuit (Ω × G) W₂)
          (est₂ : (Ω × G) × OracleMode × W₂ → ℝ),
          C₂.queries = 2 * r * (2 * (M - 1) + 1) ∧
          ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
            IsPurifiedOracle p init U →
            |est₁ x₁ - rvMean p X| ≤ 2 * s / (2 : ℝ) ^ K →
            rvStd p X ≤ 2 * s →
            ((C₂.outputDist U).toOuterMeasure
              {x₂ | ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ (K + 1) ≤ est₂ x₂ ∧
                est₂ x₂ ≤ rvMean p X + 2 * s / (2 : ℝ) ^ (K + 1))}).toReal ≤
              (1 / 2 : ℝ) ^ (B - K + 6) := by
      intro x₁
      let m := est₁ x₁
      let z : Ω → ℝ := fun ω ↦ (X ω - m) / α
      have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
      obtain ⟨W₂, hF₂, _, C₂, est_z, hq₂, _, hboost⟩ :=
        median_boost_circuit (cayleyQPECircuit init z M hM2)
          (fun y ↦ cayleyEstimate M y.2.2) hr
      refine ⟨W₂, hF₂, C₂, fun x₂ ↦ m + α * est_z x₂, by rw [hq₂, cayleyQPECircuit_queries],
        fun p U hU hm hσ ↦ ?_⟩
      have hμz : rvMean p z = (rvMean p X - m) / α := by
        simp only [z, rvMean_div_const, rvMean_sub_const]
      have hσz : rvStd p z = rvStd p X / α := by
        simp only [z, rvStd_div_const _ _ hα, rvStd_sub_const]
      have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hμz_abs : |rvMean p z| ≤ 1 / (1000 * (2 : ℝ) ^ K) := by
        rw [hμz, abs_div, abs_of_pos hα, abs_sub_comm]
        rw [div_le_div_iff₀ hα (by positivity)]
        have hmul : |m - rvMean p X| * (1000 * (2 : ℝ) ^ K) ≤
            (2 * s / (2 : ℝ) ^ K) * (1000 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
        have hsimp : (2 * s / (2 : ℝ) ^ K) * (1000 * (2 : ℝ) ^ K) = α := by
          simp only [α]; field_simp; ring
        linarith
      have hμz_1000 : |rvMean p z| ≤ 1 / 1000 :=
        hμz_abs.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      have hσz_1000 : rvStd p z ≤ 1 / 1000 := by
        rw [hσz, div_le_div_iff₀ hα (by norm_num)]
        simp only [α]; linarith
      have hMμσ : 2 * (M : ℝ) * |rvMean p z| * rvStd p z ≤ 3 / 50 := by
        have hMc : (M : ℝ) = 28000 * (2 : ℝ) ^ K := by simp only [M]; push_cast; rfl
        rw [hMc]
        have h1 : 2 * (28000 * (2 : ℝ) ^ K) * |rvMean p z| ≤ 56 := by
          have hmul := mul_le_mul_of_nonneg_left hμz_abs
            (show (0 : ℝ) ≤ 2 * (28000 * (2 : ℝ) ^ K) by positivity)
          have hsimp : 2 * (28000 * (2 : ℝ) ^ K) * (1 / (1000 * (2 : ℝ) ^ K)) = 56 := by
            field_simp; ring
          linarith
        nlinarith [rvStd_nonneg p z]
      have hfail1 := cayleyQPECircuit_fail_le hU z M hM1000 hμz_1000 hσz_1000 hMμσ
      have hfail_boost := hboost U (rvMean p z - 2 * Real.pi / M) (rvMean p z + 2 * Real.pi / M)
        (5 / 12) (by norm_num) hfail1
      have hprob_pow : (4 * (5 / 12 : ℝ) * (1 - 5 / 12)) ^ r ≤ (1 / 2 : ℝ) ^ (B - K + 6) := by
        have h35 : 4 * (5 / 12 : ℝ) * (1 - 5 / 12) = 1 - 1 / 36 := by norm_num
        rw [h35]
        have hexp : (1 - 1 / 36 : ℝ) ^ r ≤ Real.exp (-((B - K + 6 : ℕ) : ℝ)) :=
          Real.one_sub_pow_le_exp (by norm_num) (by simp only [r]; push_cast; ring_nf; rfl)
        exact hexp.trans (Real.exp_le_half_pow (B - K + 6) le_rfl)
      have hsub_err : α * (2 * Real.pi / M) ≤ 2 * s / (2 : ℝ) ^ (K + 1) := by
        have hMc : (M : ℝ) = 28000 * (2 : ℝ) ^ K := by simp only [M]; push_cast; rfl
        rw [hMc, pow_succ]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        simp only [α]
        rw [show 2000 * s * (2 * Real.pi / (28000 * (2 : ℝ) ^ K)) =
            (Real.pi / 7) * (s / (2 : ℝ) ^ K) by field_simp; ring]
        rw [show 2 * s / ((2 : ℝ) ^ K * 2) = s / (2 : ℝ) ^ K by field_simp]
        have hsK : 0 ≤ s / (2 : ℝ) ^ K := by positivity
        nlinarith
      have hmono : ((C₂.outputDist U).toOuterMeasure
          {x₂ | ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ (K + 1) ≤ m + α * est_z x₂ ∧
            m + α * est_z x₂ ≤ rvMean p X + 2 * s / (2 : ℝ) ^ (K + 1))}).toReal ≤
          ((C₂.outputDist U).toOuterMeasure
            {x₂ | ¬ (rvMean p z - 2 * Real.pi / M ≤ est_z x₂ ∧
              est_z x₂ ≤ rvMean p z + 2 * Real.pi / M)}).toReal := by
        apply Cslib.Probability.PMF.toOuterMeasure_toReal_mono
        intro x₂ hx₂ hgood_z
        apply hx₂
        have h1 : α * (rvMean p z - 2 * Real.pi / M) ≤ α * est_z x₂ :=
          mul_le_mul_of_nonneg_left hgood_z.1 hα.le
        have h2 : α * est_z x₂ ≤ α * (rvMean p z + 2 * Real.pi / M) :=
          mul_le_mul_of_nonneg_left hgood_z.2 hα.le
        have hαμ : α * rvMean p z = rvMean p X - m := by
          rw [hμz, mul_div_cancel₀ _ hα.ne']
        rw [mul_sub, hαμ] at h1
        rw [mul_add, hαμ] at h2
        exact ⟨by linarith, by linarith⟩
      exact hmono.trans (hfail_boost.trans hprob_pow)
    choose W₂fam hF₂fam C₂fam est₂fam hq₂fam hprob₂fam using hstage_exist
    let _ : ∀ x₁, Fintype (W₂fam x₁) := hF₂fam
    let T₂_pad : ℕ := 2 * r * (2 * M)
    have hT₂_le : ∀ x₁, (C₂fam x₁).queries ≤ T₂_pad := fun x₁ ↦ by
      rw [hq₂fam x₁]; dsimp only [T₂_pad]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨Wseq, hFseq, Cseq, outseq, hqseq, houtseq⟩ :=
      QuantumOracleCircuit.exists_seq_var C₁ T₂_pad W₂fam C₂fam hT₂_le
    let est_seq : (Ω × G) × OracleMode × Wseq → ℝ := fun z ↦ est₂fam (outseq z).1 (outseq z).2
    have hq_exact : Cseq.queries =
        4032000 * ∑ k ∈ Finset.range (K + 1), (B - k + 6) * 2 ^ k := by
      rw [hqseq, hq₁, Finset.sum_range_succ, mul_add]
      congr 1
      dsimp only [T₂_pad, r, M]
      ring
    refine ⟨Wseq, hFseq, Classical.decEq Wseq, Cseq, est_seq, hq_exact, fun p U hU hm0 hσ ↦ ?_⟩
    let Bad (q : Σ x₁ : (Ω × G) × OracleMode × W₁, (Ω × G) × OracleMode × W₂fam x₁) : Prop :=
      ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ (K + 1) ≤ est₂fam q.1 q.2 ∧
        est₂fam q.1 q.2 ≤ rvMean p X + 2 * s / (2 : ℝ) ^ (K + 1))
    let Good₁ (x₁ : (Ω × G) × OracleMode × W₁) : Prop :=
      rvMean p X - 2 * s / (2 : ℝ) ^ K ≤ est₁ x₁ ∧ est₁ x₁ ≤ rvMean p X + 2 * s / (2 : ℝ) ^ K
    have hpush : ((Cseq.outputDist U).toOuterMeasure
        {z | ¬ (rvMean p X - 2 * s / (2 : ℝ) ^ (K + 1) ≤ est_seq z ∧
          est_seq z ≤ rvMean p X + 2 * s / (2 : ℝ) ^ (K + 1))}).toReal =
        (((Cseq.outputDist U).map outseq).toOuterMeasure {q | Bad q}).toReal := by
      rw [pmf_map_toOuterMeasure_toReal]; rfl
    rw [hpush, houtseq U, Finset.sum_range_succ]
    exact pmf_sigmaBind_bad_le (C₁.outputDist U) (fun x₁ ↦ (C₂fam x₁).outputDist U)
      Good₁ Bad (by positivity) (hprob₁ p U hU hm0 hσ) fun x₁ hg ↦ by
        have hm1 : |est₁ x₁ - rvMean p X| ≤ 2 * s / (2 : ℝ) ^ K := by
          rw [abs_le]; exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
        exact hprob₂fam x₁ p U hU hm1 hσ

end Papers.arxiv_2608_00741
