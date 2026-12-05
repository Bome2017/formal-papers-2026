module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_11806.SubRoot

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Critical-Radius Eigenvalue Decay Rates (`arXiv:2605.11806`)

Non-asymptotic two-sided critical-radius bounds from Remark 7 (`rem_var`) for kernels with
polynomial eigenvalue decay $\mu_j \asymp (j + 1)^{-2\beta}$ ($\beta > 1/2$) and exponential
eigenvalue decay $\mu_j \asymp \exp(-\gamma (j + 1))$ ($\gamma > 0$).

## Main declarations

* `criticalRadius_polynomial_rate`: $\delta_n \asymp n^{-2\beta/(2\beta+1)}$ for polynomial spectra.
* `criticalRadius_exponential_rate`: $\delta_n \asymp (\log n)/n$ for exponential spectra.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Topology
open scoped BigOperators

section EigenvalueDecayRates

private lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-p)) := by
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 := (summable_nat_add_iff 1 (f := fun j : ℕ ↦ ((j : ℝ) ^ p)⁻¹)).mpr h1
  refine h2.congr fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma sum_tail_rpow_le_integral {p : ℝ} (hp : 1 < p) (K : ℕ) (hK : 0 < K) :
    ∑' k : ℕ, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤ ((p - 1)⁻¹) * (K : ℝ) ^ (1 - p) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K : ℕ) + 1 : ℝ) ^ (-p)) := by
    have hbase := summable_nat_add_one_rpow_neg hp
    exact ((summable_nat_add_iff K).mpr hbase).congr fun k ↦ by
      simp [add_comm, add_assoc]
  have hint_pos : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) MeasureTheory.volume a b := fun {a b} ha hab ↦
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
      have ht_pos : 0 < t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact ht_pos.ne')).intervalIntegrable
  have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) =
      ∫ t in (K : ℝ)..((M + K : ℕ) : ℝ), t ^ (-p) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals]
      · congr 2; ring
      · exact hint_pos (Nat.cast_pos.mpr hK) (by exact_mod_cast Nat.le_add_left K m)
      · exact hint_pos (Nat.cast_pos.mpr (by omega : 0 < m + K)) (by norm_cast; omega)
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have hs_le : ∑ k ∈ s, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∑ k ∈ Finset.range N, ((k + K : ℕ) + 1 : ℝ) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ ↦ by positivity
  refine hs_le.trans ?_
  have hstep : ∀ k : ℕ, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) := fun k ↦ by
    have ha : (0 : ℝ) < (k + K : ℕ) := Nat.cast_pos.mpr (by omega)
    have hab : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hmono : ∀ t ∈ Set.Icc ((k + K : ℕ) : ℝ) ((k + K + 1 : ℕ) : ℝ),
        ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤ t ^ (-p) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hle : t ≤ ((k + K : ℕ) + 1 : ℝ) := by exact_mod_cast ht.2
      exact Real.rpow_le_rpow_of_nonpos ht_pos hle (by linarith)
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) MeasureTheory.volume
        ((k + K : ℕ) : ℝ) ((k + K + 1 : ℕ) : ℝ) := hint_pos ha hab
    calc ((k + K : ℕ) + 1 : ℝ) ^ (-p)
        = ((((k + K + 1 : ℕ) : ℝ) - ((k + K : ℕ) : ℝ))) * ((k + K : ℕ) + 1 : ℝ) ^ (-p) := by
            push_cast; ring
      _ = ∫ _ in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), ((k + K : ℕ) + 1 : ℝ) ^ (-p) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const hint hmono
  have hsum_int : ∑ k ∈ Finset.range N, ((k + K : ℕ) + 1 : ℝ) ^ (-p) ≤
      ∑ k ∈ Finset.range N, ∫ t in ((k + K : ℕ) : ℝ)..((k + K + 1 : ℕ) : ℝ), t ^ (-p) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  rw [htele N] at hsum_int
  have hne : -p ≠ -1 := by linarith
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((N + K : ℕ) : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hNK : (K : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K N
    rw [Set.uIcc_of_le hNK, Set.mem_Icc]
    intro h
    linarith
  have hint_eval := integral_rpow (a := (K : ℝ)) (b := ((N + K : ℕ) : ℝ)) (r := -p)
    (Or.inr ⟨hne, h0_notMem⟩)
  rw [hint_eval] at hsum_int
  have hNK_pos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + K)
  have heval_le : (((N + K : ℕ) : ℝ) ^ (-p + 1) - (K : ℝ) ^ (-p + 1)) / (-p + 1) ≤
      (p - 1)⁻¹ * (K : ℝ) ^ (1 - p) := by
    have hpow_eq : ∀ t : ℝ, t ^ (-p + 1) = t ^ (1 - p) := fun t ↦ by congr 1; ring
    have hp1 : (-p + 1 : ℝ) = -(p - 1) := by ring
    rw [hpow_eq, hpow_eq, hp1, div_neg, ← neg_div, neg_sub, sub_div, inv_mul_eq_div]
    have hnn : 0 ≤ ((N + K : ℕ) : ℝ) ^ (1 - p) / (p - 1) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  exact hsum_int.trans heval_le

/-- **Remark 7 (`rem_var`) — Polynomial eigenvalue decay**: if
`c₁ (j + 1)^(-2β) ≤ μ_j ≤ c₂ (j + 1)^(-2β)` with `β > 1 / 2`, then there exist `C₁, C₂ > 0`
(depending only on `β, c₁, c₂`) such that for every `n ≥ 1`,
`C₁ * n ^ (-(2β / (2β + 1))) ≤ δ_n ≤ C₂ * n ^ (-(2β / (2β + 1)))`. -/
theorem criticalRadius_polynomial_rate {β c₁ c₂ : ℝ} (hβ : 1 / 2 < β) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ) (hn : 0 < n) (μ : ℕ → ℝ) (hμ_nn : ∀ j, 0 ≤ μ j)
        (_ : ∀ j : ℕ, c₁ * ((j : ℝ) + 1) ^ (-2 * β) ≤ μ j ∧
          μ j ≤ c₂ * ((j : ℝ) + 1) ^ (-2 * β)),
        ∃ (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0),
          C₁ * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) ≤ criticalRadius hn hμ_nn hμ_sum hμ_pos ∧
            criticalRadius hn hμ_nn hμ_sum hμ_pos ≤ C₂ * (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := by
  let p : ℝ := 2 * β
  have hp : 1 < p := by dsimp [p]; linarith
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  let α : ℝ := p / (p + 1)
  let q : ℝ := 1 / (p + 1)
  let C₁ : ℝ := min c₁ (1 / 2)
  let C₂ : ℝ := max 3 (c₂ / (p - 1) + 3)
  have hC₁ : 0 < C₁ := lt_min hc₁ (by norm_num)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁, hC₂, fun n hn μ hμ_nn hμ_bd ↦ ?_⟩
  have hsum_2β : Summable (fun j : ℕ ↦ c₂ * ((j : ℝ) + 1) ^ (-2 * β)) :=
    ((summable_nat_add_one_rpow_neg hp).mul_left c₂).congr fun j ↦ by simp only [p, neg_mul]
  have hμ_sum : Summable μ :=
    Summable.of_nonneg_of_le hμ_nn (fun j ↦ (hμ_bd j).2) hsum_2β
  have hμ_pos : 0 < μ 0 := by
    have h0 := (hμ_bd 0).1
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact lt_of_lt_of_le hc₁ h0
  refine ⟨hμ_sum, hμ_pos, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let δ : ℝ := C₁ * (n : ℝ) ^ (-α)
    have hδ_pos : 0 < δ := mul_pos hC₁ (Real.rpow_pos_of_pos hn_pos _)
    refine (le_criticalRadius_iff hn hμ_nn hμ_sum hμ_pos hδ_pos).mpr ?_
    let K : ℕ := Nat.floor ((n : ℝ) ^ q)
    have hnq_ge_one : 1 ≤ (n : ℝ) ^ q :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hK_pos : 0 < K := Nat.floor_pos.mpr hnq_ge_one
    have hK_le : (K : ℝ) ≤ (n : ℝ) ^ q := Nat.floor_le (by positivity)
    have hK_ge : (n : ℝ) ^ q / 2 ≤ (K : ℝ) := by
      have hlt : (n : ℝ) ^ q < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      linarith
    have hmin_eq : ∀ j ∈ Finset.range K, min δ (μ j) = δ := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      apply min_eq_left
      have hj1 : ((j : ℝ) + 1) ≤ (n : ℝ) ^ q := by
        have h1 : (j + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
        exact h1.trans hK_le
      have hpow : (n : ℝ) ^ (-α) ≤ ((j : ℝ) + 1) ^ (-p) := by
        have hinv : ((j : ℝ) + 1) ^ (-p) ≥ ((n : ℝ) ^ q) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hj1 (by linarith)
        rw [← Real.rpow_mul hn_pos.le] at hinv
        have hqp : q * (-p) = -α := by dsimp [q, α]; ring
        rwa [hqp] at hinv
      calc δ = C₁ * (n : ℝ) ^ (-α) := rfl
        _ ≤ c₁ * ((j : ℝ) + 1) ^ (-p) :=
            mul_le_mul (min_le_left _ _) hpow (by positivity) hc₁.le
        _ ≤ μ j := by simpa only [p, neg_mul] using (hμ_bd j).1
    have hR_sq : δ ^ 2 ≤ kernelComplexity n μ δ ^ 2 := by
      rw [kernelComplexity_sq hμ_nn hδ_pos.le]
      have hsum_range : ∑ j ∈ Finset.range K, min δ (μ j) ≤ ∑' j : ℕ, min δ (μ j) :=
        (summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le).sum_le_tsum (Finset.range K)
          fun j _ ↦ le_min hδ_pos.le (hμ_nn j)
      have hsum_val : ∑ j ∈ Finset.range K, min δ (μ j) = (K : ℝ) * δ := by
        rw [Finset.sum_congr rfl hmin_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_val] at hsum_range
      have hC1_le : C₁ ≤ 1 / 2 := min_le_right _ _
      have hexp : (n : ℝ)⁻¹ * ((n : ℝ) ^ q / 2) * δ = (C₁ / 2) * (n : ℝ) ^ (-2 * α) := by
        have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ q * (n : ℝ) ^ (-α) = (n : ℝ) ^ (-2 * α) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1
          dsimp [q, α]
          field_simp
          ring
        calc (n : ℝ)⁻¹ * ((n : ℝ) ^ q / 2) * (C₁ * (n : ℝ) ^ (-α))
            = (C₁ / 2) * ((n : ℝ)⁻¹ * (n : ℝ) ^ q * (n : ℝ) ^ (-α)) := by ring
          _ = (C₁ / 2) * (n : ℝ) ^ (-2 * α) := by rw [h1]
      have hδ_sq : δ ^ 2 = C₁ ^ 2 * (n : ℝ) ^ (-2 * α) := by
        have hn_pow : ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (-2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; push_cast; ring
        dsimp [δ]
        rw [mul_pow, hn_pow]
      have hC_sq : C₁ ^ 2 ≤ C₁ / 2 := by nlinarith
      calc δ ^ 2 = C₁ ^ 2 * (n : ℝ) ^ (-2 * α) := hδ_sq
        _ ≤ (C₁ / 2) * (n : ℝ) ^ (-2 * α) := mul_le_mul_of_nonneg_right hC_sq (by positivity)
        _ = (n : ℝ)⁻¹ * ((n : ℝ) ^ q / 2) * δ := hexp.symm
        _ ≤ (n : ℝ)⁻¹ * ((K : ℝ) * δ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hδ_pos.le)
              (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, min δ (μ j) :=
            mul_le_mul_of_nonneg_left hsum_range (inv_nonneg.mpr hn_pos.le)
    exact nonneg_le_nonneg_of_sq_le_sq (kernelComplexity_nonneg _ _ _)
      (by simpa only [sq] using hR_sq)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let δ : ℝ := C₂ * (n : ℝ) ^ (-α)
    have hδ_pos : 0 < δ := mul_pos hC₂ (Real.rpow_pos_of_pos hn_pos _)
    refine (criticalRadius_le_iff hn hμ_nn hμ_sum hμ_pos hδ_pos).mpr ?_
    let K : ℕ := Nat.floor ((n : ℝ) ^ q) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hnq_le_K : (n : ℝ) ^ q ≤ (K : ℝ) := by
      push_cast [K]; exact (Nat.lt_floor_add_one ((n : ℝ) ^ q)).le
    have hK_le : (K : ℝ) ≤ 2 * (n : ℝ) ^ q := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ q := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
      have hfl : (Nat.floor ((n : ℝ) ^ q) : ℝ) ≤ (n : ℝ) ^ q := Nat.floor_le (by positivity)
      push_cast [K]
      linarith
    have hsplit : ∑' j : ℕ, min δ (μ j) =
        (∑ j ∈ Finset.range K, min δ (μ j)) + ∑' k : ℕ, min δ (μ (k + K)) :=
      ((summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le).sum_add_tsum_nat_add K).symm
    have hhead : ∑ j ∈ Finset.range K, min δ (μ j) ≤ (K : ℝ) * δ := by
      calc ∑ j ∈ Finset.range K, min δ (μ j)
          ≤ ∑ _j ∈ Finset.range K, δ := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (K : ℝ) * δ := by simp [nsmul_eq_mul]
    have htail : ∑' k : ℕ, min δ (μ (k + K)) ≤ c₂ * ((p - 1)⁻¹) * (n : ℝ) ^ (q * (1 - p)) := by
      have hsum_shift : Summable (fun k : ℕ ↦ min δ (μ (k + K))) :=
        (summable_nat_add_iff K).mpr (summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le)
      have hsum_bd : Summable (fun k : ℕ ↦ c₂ * ((k + K : ℕ) + 1 : ℝ) ^ (-p)) :=
        ((summable_nat_add_iff K).mpr (summable_nat_add_one_rpow_neg hp)).mul_left c₂ |>.congr
          fun k ↦ by simp [add_comm]
      have htsum1 : ∑' k : ℕ, min δ (μ (k + K)) ≤
          ∑' k : ℕ, c₂ * ((k + K : ℕ) + 1 : ℝ) ^ (-p) :=
        hsum_shift.tsum_le_tsum (fun k ↦ (min_le_right _ _).trans (by
          simpa [p, Nat.cast_add, add_assoc] using (hμ_bd (k + K)).2)) hsum_bd
      rw [tsum_mul_left] at htsum1
      have hpow_le : (K : ℝ) ^ (1 - p) ≤ (n : ℝ) ^ (q * (1 - p)) := by
        rw [Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnq_le_K (by linarith)
      calc ∑' k : ℕ, min δ (μ (k + K))
          ≤ c₂ * ∑' k : ℕ, ((k + K : ℕ) + 1 : ℝ) ^ (-p) := htsum1
        _ ≤ c₂ * ((p - 1)⁻¹ * (K : ℝ) ^ (1 - p)) :=
            mul_le_mul_of_nonneg_left (sum_tail_rpow_le_integral hp K hK_pos) hc₂_pos.le
        _ ≤ c₂ * ((p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (by linarith))) hc₂_pos.le
        _ = c₂ * (p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p)) := by ring
    have hR_sq : kernelComplexity n μ δ ^ 2 ≤ δ ^ 2 := by
      rw [kernelComplexity_sq hμ_nn hδ_pos.le, hsplit]
      have hexp1 : (n : ℝ)⁻¹ * ((2 * (n : ℝ) ^ q) * δ) = 2 * C₂ * (n : ℝ) ^ (-2 * α) := by
        have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ q * (n : ℝ) ^ (-α) = (n : ℝ) ^ (-2 * α) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; dsimp [q, α]; field_simp; ring
        calc (n : ℝ)⁻¹ * ((2 * (n : ℝ) ^ q) * (C₂ * (n : ℝ) ^ (-α)))
            = 2 * C₂ * ((n : ℝ)⁻¹ * (n : ℝ) ^ q * (n : ℝ) ^ (-α)) := by ring
          _ = 2 * C₂ * (n : ℝ) ^ (-2 * α) := by rw [h1]
      have hexp2 : (n : ℝ)⁻¹ * (c₂ * (p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p))) =
          (c₂ / (p - 1)) * (n : ℝ) ^ (-2 * α) := by
        have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ (q * (1 - p)) = (n : ℝ) ^ (-2 * α) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          congr 1; dsimp [q, α]; field_simp; ring
        calc (n : ℝ)⁻¹ * (c₂ * (p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p)))
            = (c₂ / (p - 1)) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (q * (1 - p))) := by ring
          _ = (c₂ / (p - 1)) * (n : ℝ) ^ (-2 * α) := by rw [h1]
      have hδ_sq : δ ^ 2 = C₂ ^ 2 * (n : ℝ) ^ (-2 * α) := by
        have hn_pow : ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (-2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; push_cast; ring
        dsimp [δ]; rw [mul_pow, hn_pow]
      have hC_bd : 2 * C₂ + c₂ / (p - 1) ≤ C₂ ^ 2 := by
        have hC2_ge3 : 3 ≤ C₂ := le_max_left _ _
        have hC2_ge : c₂ / (p - 1) + 3 ≤ C₂ := le_max_right _ _
        nlinarith
      calc (n : ℝ)⁻¹ * ((∑ j ∈ Finset.range K, min δ (μ j)) + ∑' k : ℕ, min δ (μ (k + K)))
          ≤ (n : ℝ)⁻¹ * ((K : ℝ) * δ + c₂ * (p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p))) :=
            mul_le_mul_of_nonneg_left (add_le_add hhead htail) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ((2 * (n : ℝ) ^ q * δ) + c₂ * (p - 1)⁻¹ * (n : ℝ) ^ (q * (1 - p))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right hK_le hδ_pos.le) le_rfl)
              (inv_nonneg.mpr hn_pos.le)
        _ = (2 * C₂ + c₂ / (p - 1)) * (n : ℝ) ^ (-2 * α) := by
            rw [mul_add, hexp1, hexp2]; ring
        _ ≤ C₂ ^ 2 * (n : ℝ) ^ (-2 * α) := mul_le_mul_of_nonneg_right hC_bd (by positivity)
        _ = δ ^ 2 := hδ_sq.symm
    exact nonneg_le_nonneg_of_sq_le_sq hδ_pos.le (by simpa only [sq] using hR_sq)

/-- **Remark 7 (`rem_var`) — Exponential eigenvalue decay**: if
`c₁ exp(-γ (j + 1)) ≤ μ_j ≤ c₂ exp(-γ (j + 1))` with `γ > 0`, then there exist `C₁, C₂ > 0`
(depending only on `γ, c₁, c₂`) such that for every `n ≥ 2`,
`C₁ * (Real.log n / n) ≤ δ_n ≤ C₂ * (Real.log n / n)`. -/
theorem criticalRadius_exponential_rate {γ c₁ c₂ : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ℕ → ℝ) (hμ_nn : ∀ j, 0 ≤ μ j)
        (_ : ∀ j : ℕ, c₁ * Real.exp (-γ * ((j : ℝ) + 1)) ≤ μ j ∧
          μ j ≤ c₂ * Real.exp (-γ * ((j : ℝ) + 1))),
        ∃ (hμ_sum : Summable μ) (hμ_pos : 0 < μ 0),
          C₁ * (Real.log n / n) ≤ criticalRadius (by omega : 0 < n) hμ_nn hμ_sum hμ_pos ∧
            criticalRadius (by omega : 0 < n) hμ_nn hμ_sum hμ_pos ≤ C₂ * (Real.log n / n) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  let r : ℝ := Real.exp (-γ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let a : ℝ := (2 * γ)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (by linarith)
  let log2 : ℝ := Real.log 2
  have hlog2_pos : 0 < log2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := min (c₁ * r) (min (a / 2) (1 / a⁻¹))
  have hC₁ : 0 < C₁ := lt_min (mul_pos hc₁ hr_pos) (lt_min (half_pos ha_pos) (by positivity))
  let B : ℝ := γ⁻¹ + log2⁻¹
  let C₂ : ℝ := max (2 * B + 1) (Real.sqrt (c₂ / ((1 - r) * log2 ^ 2)) + B + 1)
  have hC₂ : 0 < C₂ := by
    have : 0 < 2 * B + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁, hC₂, fun n hn2 μ hμ_nn hμ_bd ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hgeo_eq : ∀ j : ℕ, Real.exp (-γ * ((j : ℝ) + 1)) = r * r ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hμ_sum : Summable μ := by
    refine Summable.of_nonneg_of_le hμ_nn (fun j ↦ (hμ_bd j).2) ?_
    simpa only [hgeo_eq] using
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r).mul_left c₂
  have hμ_pos : 0 < μ 0 := by
    have h0 := (hμ_bd 0).1
    rw [hgeo_eq 0, pow_zero, mul_one] at h0
    exact lt_of_lt_of_le (mul_pos hc₁ hr_pos) h0
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogn_ge : log2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  have hn_Rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hn_Rpos) zero_lt_two)
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [← Real.log_rpow (Real.sqrt_pos.mpr hn_Rpos), show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast, Real.sq_sqrt hn_Rpos.le]
    have h3 : Real.log (Real.sqrt (n : ℝ)) = Real.log 2 + Real.log (Real.sqrt (n : ℝ) / 2) := by
      rw [← Real.log_mul (by norm_num) (div_pos (Real.sqrt_pos.mpr hn_Rpos) zero_lt_two).ne']
      ring_nf
    linarith
  refine ⟨hμ_sum, hμ_pos, ?_, ?_⟩
  · let δ : ℝ := C₁ * (Real.log (n : ℝ) / (n : ℝ))
    have hδ_pos : 0 < δ := mul_pos hC₁ (div_pos hlogn_pos hn_Rpos)
    refine (le_criticalRadius_iff hn_pos hμ_nn hμ_sum hμ_pos hδ_pos).mpr ?_
    have hC1_le1 : C₁ ≤ c₁ * r := min_le_left _ _
    have hC1_le2 : C₁ ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hC1_le3 : C₁ ≤ 1 / a⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hR_sq : δ ^ 2 ≤ kernelComplexity n μ δ ^ 2 := by
      rw [kernelComplexity_sq hμ_nn hδ_pos.le]
      by_cases hsmall : a * Real.log (n : ℝ) < 1
      · have hδ_le_μ0 : δ ≤ μ 0 := by
          have hrat : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_Rpos]
            exact (Real.log_le_sub_one_of_pos hn_Rpos).trans (by linarith)
          calc δ = C₁ * (Real.log (n : ℝ) / (n : ℝ)) := rfl
            _ ≤ (c₁ * r) * 1 := mul_le_mul hC1_le1 hrat (by positivity) (by positivity)
            _ = c₁ * Real.exp (-γ * ((0 : ℕ) + 1)) := by rw [mul_one, hgeo_eq 0, pow_zero, mul_one]
            _ ≤ μ 0 := (hμ_bd 0).1
        have hterm0 : δ ≤ ∑' j : ℕ, min δ (μ j) := by
          have hle := (summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le).le_tsum 0
            fun j _ ↦ le_min hδ_pos.le (hμ_nn j)
          rwa [min_eq_left hδ_le_μ0] at hle
        have hC_log : C₁ * Real.log (n : ℝ) ≤ 1 := by
          have hln : Real.log (n : ℝ) ≤ a⁻¹ := by nlinarith [mul_inv_cancel₀ ha_pos.ne']
          calc C₁ * Real.log (n : ℝ) ≤ (1 / a⁻¹) * a⁻¹ :=
                mul_le_mul hC1_le3 hln hlogn_pos.le (by positivity)
            _ = 1 := by field_simp [ha_pos.ne']
        calc δ ^ 2 = (C₁ * Real.log (n : ℝ)) * (δ / (n : ℝ)) := by dsimp [δ]; ring
          _ ≤ 1 * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_right hC_log (by positivity)
          _ = (n : ℝ)⁻¹ * δ := by ring
          _ ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, min δ (μ j) :=
              mul_le_mul_of_nonneg_left hterm0 (inv_nonneg.mpr hn_Rpos.le)
      · rw [not_lt] at hsmall
        let K : ℕ := Nat.floor (a * Real.log (n : ℝ))
        have hK_ge : (a / 2) * Real.log (n : ℝ) ≤ (K : ℝ) := by
          have hlt : a * Real.log (n : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hsmall
          linarith
        have hK_le : (K : ℝ) ≤ a * Real.log (n : ℝ) := Nat.floor_le (by linarith)
        have hmin_eq : ∀ j ∈ Finset.range K, min δ (μ j) = δ := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          apply min_eq_left
          have hj_le : ((j : ℝ) + 1) ≤ a * Real.log (n : ℝ) + 1 := by
            have : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hj
            linarith
          have hexp_ge : Real.exp (-γ * ((j : ℝ) + 1)) ≥ r * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have harg : -γ * ((j : ℝ) + 1) ≥ -γ - (1 / 2 : ℝ) * Real.log (n : ℝ) := by
              have hga : γ * a = 1 / 2 := by dsimp [a]; field_simp
              nlinarith
            have he := Real.exp_le_exp.mpr harg
            rw [Real.rpow_neg hn_Rpos.le, Real.rpow_def_of_pos hn_Rpos, ← Real.exp_neg]
            calc r * Real.exp (-(Real.log (n : ℝ) * (1 / 2)))
                = Real.exp (-γ) * Real.exp (-(Real.log (n : ℝ) * (1 / 2))) := rfl
              _ = Real.exp (-γ - (1 / 2) * Real.log (n : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-γ * ((j : ℝ) + 1)) := he
          have hrat_le : Real.log (n : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hsr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_Rpos
            rw [Real.rpow_neg hn_Rpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
              div_le_div_iff₀ hn_Rpos hsr_pos, one_mul]
            calc Real.log (n : ℝ) * Real.sqrt (n : ℝ)
                ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hlog_le_sqrt hsr_pos.le
              _ = (n : ℝ) := Real.mul_self_sqrt hn_Rpos.le
          calc δ = C₁ * (Real.log (n : ℝ) / (n : ℝ)) := rfl
            _ ≤ (c₁ * r) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul hC1_le1 hrat_le (by positivity) (by positivity)
            _ ≤ c₁ * Real.exp (-γ * ((j : ℝ) + 1)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hexp_ge hc₁.le
            _ ≤ μ j := (hμ_bd j).1
        have hsum_range : (K : ℝ) * δ ≤ ∑' j : ℕ, min δ (μ j) := by
          have h := (summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le).sum_le_tsum (Finset.range K)
            fun j _ ↦ le_min hδ_pos.le (hμ_nn j)
          rw [Finset.sum_congr rfl hmin_eq, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul] at h
          exact h
        calc δ ^ 2 = C₁ * (Real.log (n : ℝ) / (n : ℝ)) * δ := by rw [sq]
          _ ≤ (a / 2) * (Real.log (n : ℝ) / (n : ℝ)) * δ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC1_le2 (by positivity)) hδ_pos.le
          _ = (n : ℝ)⁻¹ * (((a / 2) * Real.log (n : ℝ)) * δ) := by ring
          _ ≤ (n : ℝ)⁻¹ * ((K : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hδ_pos.le)
                (inv_nonneg.mpr hn_Rpos.le)
          _ ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, min δ (μ j) :=
              mul_le_mul_of_nonneg_left hsum_range (inv_nonneg.mpr hn_Rpos.le)
    exact nonneg_le_nonneg_of_sq_le_sq (kernelComplexity_nonneg _ _ _)
      (by simpa only [sq] using hR_sq)
  · let δ : ℝ := C₂ * (Real.log (n : ℝ) / (n : ℝ))
    have hδ_pos : 0 < δ := mul_pos hC₂ (div_pos hlogn_pos hn_Rpos)
    refine (criticalRadius_le_iff hn_pos hμ_nn hμ_sum hμ_pos hδ_pos).mpr ?_
    let K : ℕ := Nat.floor (γ⁻¹ * Real.log (n : ℝ)) + 1
    have hK_ge : γ⁻¹ * Real.log (n : ℝ) ≤ (K : ℝ) := by
      push_cast [K]; exact (Nat.lt_floor_add_one (γ⁻¹ * Real.log (n : ℝ))).le
    have hK_le : (K : ℝ) ≤ B * Real.log (n : ℝ) := by
      have hfl : (Nat.floor (γ⁻¹ * Real.log (n : ℝ)) : ℝ) ≤ γ⁻¹ * Real.log (n : ℝ) :=
        Nat.floor_le (by positivity)
      have h1 : 1 ≤ log2⁻¹ * Real.log (n : ℝ) := by
        calc 1 = log2⁻¹ * log2 := (inv_mul_cancel₀ hlog2_pos.ne').symm
          _ ≤ log2⁻¹ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlogn_ge (by positivity)
      push_cast [K]
      dsimp [B]
      linarith
    have hsplit : ∑' j : ℕ, min δ (μ j) =
        (∑ j ∈ Finset.range K, min δ (μ j)) + ∑' k : ℕ, min δ (μ (k + K)) :=
      ((summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le).sum_add_tsum_nat_add K).symm
    have hhead : ∑ j ∈ Finset.range K, min δ (μ j) ≤ (K : ℝ) * δ := by
      calc ∑ j ∈ Finset.range K, min δ (μ j)
          ≤ ∑ _j ∈ Finset.range K, δ := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (K : ℝ) * δ := by simp [nsmul_eq_mul]
    have htail : ∑' k : ℕ, min δ (μ (k + K)) ≤ (c₂ / (1 - r)) * (n : ℝ)⁻¹ := by
      have hsum_shift : Summable (fun k : ℕ ↦ min δ (μ (k + K))) :=
        (summable_nat_add_iff K).mpr (summable_min_eigenvalue hμ_nn hμ_sum hδ_pos.le)
      have hsum_bd : Summable (fun k : ℕ ↦ (c₂ * (n : ℝ)⁻¹) * r ^ k) :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
      have hle_k : ∀ k : ℕ, min δ (μ (k + K)) ≤ (c₂ * (n : ℝ)⁻¹) * r ^ k := fun k ↦ by
        refine (min_le_right _ _).trans ((hμ_bd (k + K)).2.trans ?_)
        have harg : -γ * (((k + K : ℕ) : ℝ) + 1) ≤ -Real.log (n : ℝ) - γ * (k : ℝ) := by
          have h1 : γ * (K : ℝ) ≥ Real.log (n : ℝ) := by
            calc Real.log (n : ℝ) = γ * (γ⁻¹ * Real.log (n : ℝ)) := by field_simp [hγ.ne']
              _ ≤ γ * (K : ℝ) := mul_le_mul_of_nonneg_left hK_ge hγ.le
          push_cast
          linarith
        have hexp : Real.exp (-γ * (((k + K : ℕ) : ℝ) + 1)) ≤ (n : ℝ)⁻¹ * r ^ k := by
          calc Real.exp (-γ * (((k + K : ℕ) : ℝ) + 1))
              ≤ Real.exp (-Real.log (n : ℝ) - γ * (k : ℝ)) := Real.exp_le_exp.mpr harg
            _ = Real.exp (-Real.log (n : ℝ)) * Real.exp ((k : ℝ) * (-γ)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ = (n : ℝ)⁻¹ * r ^ k := by
                rw [Real.exp_neg, Real.exp_log hn_Rpos, Real.exp_nat_mul]
        calc c₂ * Real.exp (-γ * ((↑(k + K) : ℝ) + 1))
            ≤ c₂ * ((n : ℝ)⁻¹ * r ^ k) := mul_le_mul_of_nonneg_left hexp hc₂_pos.le
          _ = (c₂ * (n : ℝ)⁻¹) * r ^ k := by ring
      calc ∑' k : ℕ, min δ (μ (k + K))
          ≤ ∑' k : ℕ, (c₂ * (n : ℝ)⁻¹) * r ^ k := hsum_shift.tsum_le_tsum hle_k hsum_bd
        _ = (c₂ * (n : ℝ)⁻¹) * ∑' k : ℕ, r ^ k := tsum_mul_left
        _ = (c₂ * (n : ℝ)⁻¹) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr_pos.le hr_lt]
        _ = (c₂ / (1 - r)) * (n : ℝ)⁻¹ := by ring
    have hR_sq : kernelComplexity n μ δ ^ 2 ≤ δ ^ 2 := by
      rw [kernelComplexity_sq hμ_nn hδ_pos.le, hsplit]
      have h1 : (n : ℝ)⁻¹ * ((B * Real.log (n : ℝ)) * δ) =
          (B * C₂) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        dsimp [δ]; ring
      have h2 : (n : ℝ)⁻¹ * ((c₂ / (1 - r)) * (n : ℝ)⁻¹) ≤
          (c₂ / ((1 - r) * log2 ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        have hlog2_le : log2 ^ 2 ≤ Real.log (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ hlog2_pos.le hlogn_ge 2
        calc (n : ℝ)⁻¹ * ((c₂ / (1 - r)) * (n : ℝ)⁻¹)
            = (c₂ / ((1 - r) * log2 ^ 2)) * (log2 / (n : ℝ)) ^ 2 := by
              field_simp [hlog2_pos.ne', hn_Rpos.ne', h1r_pos.ne']
          _ ≤ (c₂ / ((1 - r) * log2 ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_pow, div_pow]
              exact div_le_div_of_nonneg_right hlog2_le (sq_nonneg _)
      have hC_bd : B * C₂ + c₂ / ((1 - r) * log2 ^ 2) ≤ C₂ ^ 2 := by
        have hC2_1 : 2 * B + 1 ≤ C₂ := le_max_left _ _
        have hC2_2 : Real.sqrt (c₂ / ((1 - r) * log2 ^ 2)) + B + 1 ≤ C₂ := le_max_right _ _
        have hsq_eq : Real.sqrt (c₂ / ((1 - r) * log2 ^ 2)) ^ 2 = c₂ / ((1 - r) * log2 ^ 2) :=
          Real.sq_sqrt (by positivity)
        have hle_s : c₂ / ((1 - r) * log2 ^ 2) ≤ (C₂ - B) ^ 2 := by
          have : Real.sqrt (c₂ / ((1 - r) * log2 ^ 2)) ≤ C₂ - B := by linarith
          calc c₂ / ((1 - r) * log2 ^ 2) = Real.sqrt (c₂ / ((1 - r) * log2 ^ 2)) ^ 2 :=
                hsq_eq.symm
            _ ≤ (C₂ - B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
        nlinarith [sq_nonneg B, show 0 ≤ C₂ - B by linarith]
      have hδ_sq : δ ^ 2 = C₂ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        dsimp [δ]; ring
      calc (n : ℝ)⁻¹ * ((∑ j ∈ Finset.range K, min δ (μ j)) + ∑' k : ℕ, min δ (μ (k + K)))
          ≤ (n : ℝ)⁻¹ * ((K : ℝ) * δ + (c₂ / (1 - r)) * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add hhead htail) (inv_nonneg.mpr hn_Rpos.le)
        _ ≤ (n : ℝ)⁻¹ * ((B * Real.log (n : ℝ) * δ) + (c₂ / (1 - r)) * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right hK_le hδ_pos.le) le_rfl)
              (inv_nonneg.mpr hn_Rpos.le)
        _ = (n : ℝ)⁻¹ * (B * Real.log (n : ℝ) * δ) + (n : ℝ)⁻¹ * ((c₂ / (1 - r)) * (n : ℝ)⁻¹) :=
            mul_add _ _ _
        _ ≤ (B * C₂ + c₂ / ((1 - r) * log2 ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
            rw [h1]; linarith [h2]
        _ ≤ C₂ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_bd (sq_nonneg _)
        _ = δ ^ 2 := hδ_sq.symm
    exact nonneg_le_nonneg_of_sq_le_sq hδ_pos.le (by simpa only [sq] using hR_sq)

end EigenvalueDecayRates

end Papers.arxiv_2605_11806
