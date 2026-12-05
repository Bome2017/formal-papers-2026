module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06068.Defs
public import Papers.arxiv_2606_06068.PowerUpper

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_06068.Estimations
import Papers.arxiv_2606_06068.PowerExpSum
import Papers.arxiv_2606_06068.Recursion
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Lower Bounds and Asymptotic Formula for Partitions into $d$-th Powers

This module completes the formalization of Theorem `\label{thm:powers}` from Sections 1, 3, and 4
of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function*
(`arXiv:2606.06068v1`):
$$
\log p_d(n) \sim c_d \cdot n^{1/(d+1)} \qquad (n \to \infty)
$$
for every real $d > 0$, combining the inductive upper bounds from `PowerUpper` with the matching
inductive lower bound and specializing at $d = 1$ to Erdős's asymptotic
$\log p(n) \sim \pi \sqrt{2n/3}$.

## Main declarations

- `Papers.arxiv_2606_06068.exists_le_powerPartitionCount`: the matching inductive lower bound
  $K^{-1} \exp\bigl((1 - \varepsilon) c_d n^{1/(d+1)}\bigr) \le p_d(n)$ for all real $d > 0$.
- `Papers.arxiv_2606_06068.log_powerPartitionCount_isEquivalent`: the full asymptotic equivalence
  $\log p_d(n) \sim c_d \, n^{1/(d+1)}$ as $n \to \infty$.
- `Papers.arxiv_2606_06068.log_partitionCount_isEquivalent`: Erdős's asymptotic
  $\log p(n) \sim \pi \sqrt{2n / 3}$ as $n \to \infty$.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 1 (`\label{eqErdos}`, lines
  164–166; `\label{thm:powers}`, lines 183–188):
  `Papers.arxiv_2606_06068.exists_le_powerPartitionCount`,
  `Papers.arxiv_2606_06068.log_powerPartitionCount_isEquivalent`,
  `Papers.arxiv_2606_06068.log_partitionCount_isEquivalent`.

## Formalization Notes

None (see `PowerUpper` for the Section 4 source-errata counterexamples).
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

/-! ### Lower Bound for General Real Powers $d > 0$ -/

private lemma power_lower_tail_bound {d ε' η_gap c_tail C_tail β πExp : ℝ}
    (hd : 0 < d) (hε' : 0 < ε') (hα_pos : 0 < 1 - ε')
    (hπExp : πExp * d = d / (d + 1) + β)
    (hc_tail_def : c_tail = (1 - ε') * powerPartitionConst d / (2 * (d + 1)) * (2 : ℝ) ^ (-d))
    (hC_tail_def : C_tail = 2 ^ (1 + 1 / d) /
        ((1 - ε') ^ (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) +
      4 * (d + 1) / (Real.exp 1 * (1 - ε') * powerPartitionConst d))
    {n M P : ℕ} (hn1 : 1 ≤ n) (hMn : (M : ℝ) ≤ (n : ℝ))
    (hP_half : (n : ℝ) ^ πExp / 2 ≤ (P : ℝ))
    (htail_dec : C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β) ≤ η_gap / 2) :
    (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
        Real.exp (-((1 - ε') * powerPartitionConst d * (k : ℝ) /
          ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) ≤
      (η_gap / 2) * (n : ℝ) := by
  let α : ℝ := 1 - ε'
  let c : ℝ := powerPartitionConst d
  let δ : ℕ → ℝ := fun k ↦ α * c * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
  have hc_pos : 0 < c := powerPartitionConst_pos hd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδ1_pos : 0 < δ 1 := by dsimp [δ]; positivity
  have h_Pd : (2 : ℝ) ^ (-d) * (n : ℝ) ^ (d / (d + 1) + β) ≤ (P : ℝ) ^ d := by
    have h1 : ((n : ℝ) ^ πExp / 2) ^ d ≤ (P : ℝ) ^ d :=
      Real.rpow_le_rpow (by positivity) hP_half hd.le
    refine le_trans (le_of_eq ?_) h1
    rw [div_eq_mul_inv ((n : ℝ) ^ πExp) 2, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul hn_pos.le,
      hπExp, mul_comm]
  have hexp_P : Real.exp (-(δ 1 / 2) * (P : ℝ) ^ d) ≤ Real.exp (-c_tail * (n : ℝ) ^ β) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c_tail * (n : ℝ) ^ β =
        (δ 1 / 2) * ((2 : ℝ) ^ (-d) * (n : ℝ) ^ (d / (d + 1) + β)) := by
      rw [hc_tail_def]
      dsimp only [δ, c, α]
      rw [Nat.cast_one, mul_one]
      have hsplit : (n : ℝ) ^ (d / (d + 1) + β) = (n : ℝ) ^ (d / (d + 1)) * (n : ℝ) ^ β :=
        Real.rpow_add hn_pos _ _
      have hnr_ne : (n : ℝ) ^ (d / (d + 1)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hd1 : d + 1 ≠ 0 := by linarith
      rw [hsplit]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h_Pd (half_pos hδ1_pos).le
    linarith only [h1, h2]
  have h_tsum_bound :
      (∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ 1 / 2) * (m : ℝ) ^ d)) ≤ C_tail * (n : ℝ) := by
    have hbase := tsum_power_exp_le hd (half_pos hδ1_pos)
    have hδ12_eq : δ 1 / 2 = (α / 2) * c * (1 : ℕ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
      dsimp [δ]; rw [Nat.cast_one]; ring
    rw [hδ12_eq, power_delta_term_eq hd (half_pos hα_pos) hn1 one_pos] at hbase
    have h2_eq : 2 / (Real.exp 1 * ((α / 2) * c * (1 : ℕ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1))))) =
        (4 * (d + 1) / (Real.exp 1 * α * c)) * (n : ℝ) ^ (d / (d + 1)) := by
      rw [Nat.cast_one, mul_one]
      have hd1 : d + 1 ≠ 0 := by linarith
      have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hα_pos.ne', hc_pos.ne']
      ring
    rw [h2_eq] at hbase
    simp only [Nat.cast_one, Real.one_rpow, div_one, mul_one] at hbase
    set ζ : ℝ := (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re
    set p : ℝ := 1 + 1 / d
    have h1_le : (n : ℝ) / ((α / 2) ^ p * ζ) = (2 ^ p / (α ^ p * ζ)) * (n : ℝ) := by
      dsimp only [α]
      rw [Real.div_rpow hα_pos.le (by norm_num)]
      have h2_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hζ_ne : ζ ≠ 0 := (zeta_one_add_inv_pos hd).ne'
      have hα_ne : (1 - ε') ^ p ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      field_simp
    have hnr_le : (n : ℝ) ^ (d / (d + 1)) ≤ (n : ℝ) := by
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hd_le1 : d / (d + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      exact (Real.rpow_le_rpow_of_exponent_le hn_ge1 hd_le1).trans_eq (Real.rpow_one _)
    have h2_le : (4 * (d + 1) / (Real.exp 1 * α * c)) * (n : ℝ) ^ (d / (d + 1)) ≤
        (4 * (d + 1) / (Real.exp 1 * α * c)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnr_le (by positivity)
    change ∑' m : ℕ, (m : ℝ) ^ d *
        Real.exp (-(α / 2 * c / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (m : ℝ) ^ d) ≤
      (n : ℝ) / ((α / 2) ^ p * ζ) +
        (4 * (d + 1) / (Real.exp 1 * α * c)) * (n : ℝ) ^ (d / (d + 1)) at hbase
    rw [h1_le] at hbase
    have h_lhs_eq : δ 1 / 2 = α / 2 * c / ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
      rw [hδ12_eq]; simp only [Nat.cast_one, mul_one]
    rw [h_lhs_eq]
    refine hbase.trans ((add_le_add le_rfl h2_le).trans_eq ?_)
    rw [hC_tail_def]
    dsimp only [α, c, p, ζ]
    ring
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
          Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) ≤
        C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hδk_ge : δ 1 ≤ δ k := by
      dsimp [δ]
      gcongr
      exact_mod_cast hk.1
    have hs := (summable_power_exp hd (half_pos hδ1_pos)).comp_injective
      (add_left_injective (P + 1))
    have h_term : ∀ j : ℕ,
        ((j + (P + 1) : ℕ) : ℝ) ^ d * Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d) ≤
          Real.exp (-(δ 1 / 2) * (P : ℝ) ^ d) *
            (((j + (P + 1) : ℕ) : ℝ) ^ d *
              Real.exp (-(δ 1 / 2) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) := by
      intro j
      have hPd_le : (P : ℝ) ^ d ≤ ((j + (P + 1) : ℕ) : ℝ) ^ d :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : P ≤ j + (P + 1))) hd.le
      have hexp_le : Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d) ≤
          Real.exp (-(δ 1 / 2) * (P : ℝ) ^ d) *
            Real.exp (-(δ 1 / 2) * ((j + (P + 1) : ℕ) : ℝ) ^ d) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_right hδk_ge
          (Real.rpow_nonneg (Nat.cast_nonneg (j + (P + 1))) d)
        have h2 := mul_le_mul_of_nonneg_left hPd_le (half_pos hδ1_pos).le
        linarith only [h1, h2]
      exact (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (by ring)
    have hsum_le :
        (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
            Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) ≤
          Real.exp (-(δ 1 / 2) * (P : ℝ) ^ d) *
            ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
              Real.exp (-(δ 1 / 2) * ((j + (P + 1) : ℕ) : ℝ) ^ d) := by
      have hs_lhs := (summable_power_exp hd (lt_of_lt_of_le hδ1_pos hδk_ge)).comp_injective
        (add_left_injective (P + 1))
      exact (hs_lhs.tsum_le_tsum h_term (hs.mul_left _)).trans_eq (tsum_mul_left)
    have hsplit := (summable_power_exp hd (half_pos hδ1_pos)).sum_add_tsum_nat_add (P + 1)
    have htail_le :
        (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
            Real.exp (-(δ 1 / 2) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) ≤
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ 1 / 2) * (m : ℝ) ^ d) := by
      have hfin_nn : 0 ≤ ∑ m ∈ Finset.range (P + 1),
          (m : ℝ) ^ d * Real.exp (-(δ 1 / 2) * (m : ℝ) ^ d) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.exp_pos _).le
      linarith only [hsplit, hfin_nn]
    have h1 := hsum_le.trans (mul_le_mul hexp_P (htail_le.trans h_tsum_bound)
      (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
      (Real.exp_pos _).le)
    exact h1.trans_eq (by ring)
  have hC_tail_nn : 0 ≤ C_tail := by
    rw [hC_tail_def]
    have hζ := (zeta_one_add_inv_pos hd).le
    have hc := hc_pos.le
    positivity
  calc (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
          Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d))
      ≤ ∑ _k ∈ Finset.Icc 1 M, C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β) :=
        Finset.sum_le_sum h_per_k
    _ = (M : ℝ) * (C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β)) := by
        refine mul_le_mul_of_nonneg_right hMn ?_
        exact mul_nonneg (mul_nonneg hC_tail_nn hn_pos.le) (Real.exp_pos _).le
    _ = (C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β)) * (n : ℝ) := by ring
    _ ≤ (η_gap / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right htail_dec hn_pos.le

private noncomputable def powerLowerTerm (d ε' : ℝ) (n k m : ℕ) : ℝ :=
  (Nat.floor ((m : ℝ) ^ d) : ℝ) *
    Real.exp (-((1 - ε') * powerPartitionConst d * (k : ℝ) /
      ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) *
    Real.exp (-((1 - ε') * powerPartitionConst d * (2 * d / (d + 1) ^ 2) *
      (n : ℝ) ^ (1 / (d + 1) - 2) * (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2)))

private noncomputable def powerLowerStepSum (d ε' : ℝ) (n M P : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 P, powerLowerTerm d ε' n k m

private lemma power_lower_step_at {d ε' κ η_gap θ δ₀ πExp μ β C_tay c_tail C_tail : ℝ}
    {m₀ n : ℕ} (hd : 0 < d) (hε'0 : 0 < ε') (hα_pos : 0 < 1 - ε')
    (hκ_eq : κ = (1 - ε') ^ (-(1 + 1 / d))) (hη_pos : 0 < η_gap)
    (hθ_pos : 0 < θ) (h1θ_pos : 0 < 1 - θ) (hθ_pow : 1 + 2 * η_gap ≤ (1 - θ) ^ 4 * κ)
    (hδ₀ : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (1 - θ) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) ≤
        ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d))
    (hm₀_pos : 1 ≤ m₀)
    (hm₀_fl : ∀ m : ℕ, m₀ ≤ m → (1 - θ) * (m : ℝ) ^ d ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ))
    (hπd_eq : πExp * d = d / (d + 1) + β) (hμ_le1 : μ ≤ 1)
    (h_prod_exp_lt : d / (d + 1) + β + μ - 1 ≤ -(5 / (8 * (d + 1))))
    (h_delta_exp_lt : μ - d / (d + 1) ≤ -(7 * d / (8 * (d + 1))))
    (h_tay_exp_lt : 1 / (d + 1) - 2 + 2 * (d / (d + 1) + β) + 2 * μ ≤ -(1 / (4 * (d + 1))))
    (hC_tay_eq : C_tay = (1 - ε') * powerPartitionConst d * (2 * d / (d + 1) ^ 2))
    (hc_tail_eq : c_tail = (1 - ε') * powerPartitionConst d / (2 * (d + 1)) * (2 : ℝ) ^ (-d))
    (hC_tail_eq : C_tail = 2 ^ (1 + 1 / d) /
        ((1 - ε') ^ (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) +
      4 * (d + 1) / (Real.exp 1 * (1 - ε') * powerPartitionConst d))
    (hn100 : 100 ≤ n) (hP_ge : max 2 (m₀ : ℝ) ≤ (n : ℝ) ^ πExp) (hM_ge : 2 ≤ (n : ℝ) ^ μ)
    (hprod_le : (n : ℝ) ^ (-(5 / (8 * (d + 1)))) ≤ 1 / 2)
    (hδ_lt : ((1 - ε') * powerPartitionConst d / (d + 1)) *
      (n : ℝ) ^ (-(7 * d / (8 * (d + 1)))) < δ₀)
    (htay_bd : C_tay * (n : ℝ) ^ (-(1 / (4 * (d + 1)))) ≤ θ)
    (hzeta_bd : (1 - θ) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re ≤
      ∑ k ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ μ)), (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d))
    (hsmall_bd : (m₀ : ℝ) ^ (d + 1) * (n : ℝ) ^ (μ - 1) ≤ η_gap / 2)
    (htail_dec : C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β) ≤ η_gap / 2) :
    let M : ℕ := Nat.floor ((n : ℝ) ^ μ)
    let P : ℕ := Nat.floor ((n : ℝ) ^ πExp)
    1 ≤ M ∧ 1 ≤ P ∧ (P : ℝ) ^ d * (M : ℝ) ≤ (n : ℝ) / 2 ∧
      (n : ℝ) ≤ powerLowerStepSum d ε' n M P := by
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  have hζ_pos : 0 < (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := zeta_one_add_inv_pos hd
  have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let M : ℕ := Nat.floor ((n : ℝ) ^ μ)
  let P : ℕ := Nat.floor ((n : ℝ) ^ πExp)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hM_ge])
  have hPm₀ : m₀ ≤ P := Nat.le_floor ((le_max_right _ _).trans hP_ge)
  have hP1 : 1 ≤ P := hm₀_pos.trans hPm₀
  have hP_le : (P : ℝ) ≤ (n : ℝ) ^ πExp := Nat.floor_le (by positivity)
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ μ := Nat.floor_le (by positivity)
  have hPd_le : (P : ℝ) ^ d ≤ (n : ℝ) ^ (d / (d + 1) + β) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hP_le hd.le
    rwa [← Real.rpow_mul hn_pos.le, hπd_eq] at h1
  have hPM_half : (P : ℝ) ^ d * (M : ℝ) ≤ (n : ℝ) / 2 := by
    calc (P : ℝ) ^ d * (M : ℝ) ≤ (n : ℝ) ^ (d / (d + 1) + β) * (n : ℝ) ^ μ :=
          mul_le_mul hPd_le hM_le (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (d / (d + 1) + β + μ - 1) * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          conv_rhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (-(5 / (8 * (d + 1)))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 h_prod_exp_lt) hn_pos.le
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hprod_le hn_pos.le
      _ = (n : ℝ) / 2 := by ring
  have hMn : (M : ℝ) ≤ (n : ℝ) :=
    hM_le.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 hμ_le1).trans_eq (Real.rpow_one _))
  have hP_half : (n : ℝ) ^ πExp / 2 ≤ (P : ℝ) := by
    have h1 := (Nat.lt_floor_add_one ((n : ℝ) ^ πExp)).le
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ πExp := (le_max_left _ _).trans hP_ge
    linarith only [h1, h2]
  let δ : ℕ → ℝ := fun k ↦
    (1 - ε') * powerPartitionConst d * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
  have hδ_max : ∀ k ∈ Finset.Icc 1 M, δ k < δ₀ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    calc δ k ≤ (1 - ε') * powerPartitionConst d * (n : ℝ) ^ μ /
          ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
          dsimp [δ]; gcongr; exact (Nat.cast_le.mpr hk.2).trans hM_le
      _ = ((1 - ε') * powerPartitionConst d / (d + 1)) * (n : ℝ) ^ (μ - d / (d + 1)) := by
          rw [Real.rpow_sub hn_pos]
          have hnr : (n : ℝ) ^ (d / (d + 1)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have hd1 : d + 1 ≠ 0 := by linarith only [hd]
          field_simp
      _ ≤ ((1 - ε') * powerPartitionConst d / (d + 1)) *
            (n : ℝ) ^ (-(7 * d / (8 * (d + 1)))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 h_delta_exp_lt) (by positivity)
      _ < δ₀ := hδ_lt
  have h_tay_factor : ∀ k ∈ Finset.Icc 1 M, ∀ m ∈ Finset.Icc 1 P,
      1 - θ ≤ Real.exp (-(C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
        (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2))) := by
    intro k hk m hm
    rw [Finset.mem_Icc] at hk hm
    have h1 : (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2) ≤ ((P : ℝ) ^ d * (M : ℝ)) ^ 2 := by
      have hfl_le : (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (m : ℝ) ^ d := Nat.floor_le (by positivity)
      have hm_le : (m : ℝ) ^ d ≤ (P : ℝ) ^ d :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.2) hd.le
      have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
      push_cast
      have hprod := mul_le_mul (hfl_le.trans hm_le) hk_le (Nat.cast_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hprod 2
    have hC_tay_nn : 0 ≤ C_tay := by rw [hC_tay_eq]; positivity
    have h2 : C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
        (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2) ≤ θ := by
      calc C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) * (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2)
          ≤ C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) * ((P : ℝ) ^ d * (M : ℝ)) ^ 2 := by gcongr
        _ ≤ C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
              ((n : ℝ) ^ (d / (d + 1) + β) * (n : ℝ) ^ μ) ^ 2 := by gcongr
        _ = C_tay * (n : ℝ) ^ (1 / (d + 1) - 2 + 2 * (d / (d + 1) + β) + 2 * μ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (d / (d + 1) + β)) 2,
              ← Real.rpow_natCast ((n : ℝ) ^ μ) 2, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, ← Real.rpow_add hn_pos, mul_assoc,
              ← Real.rpow_add hn_pos]
            congr 2; ring
        _ ≤ C_tay * (n : ℝ) ^ (-(1 / (4 * (d + 1)))) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 h_tay_exp_lt) hC_tay_nn
        _ ≤ θ := htay_bd
    have hexp := Real.add_one_le_exp (-(C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
      (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2)))
    linarith only [h2, hexp]
  have h_term_ge : ∀ k ∈ Finset.Icc 1 M, ∀ m ∈ Finset.Icc m₀ P,
      (1 - θ) ^ 2 * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤
        (Nat.floor ((m : ℝ) ^ d) : ℝ) * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) *
          Real.exp (-(C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
            (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2))) := by
    intro k hk m hm
    rw [Finset.mem_Icc] at hk hm
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hδk_nn : 0 ≤ δ k := by dsimp [δ]; positivity
    have h1 := hm₀_fl m hm.1
    have h2 : Real.exp (-(δ k) * (m : ℝ) ^ d) ≤
        Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hfl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) d)
      linarith only [mul_le_mul_of_nonneg_left hfl hδk_nn]
    have h3 := h_tay_factor k (Finset.mem_Icc.mpr hk) m
      (Finset.mem_Icc.mpr ⟨hm₀_pos.trans hm.1, hm.2⟩)
    have h_mul := mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) h3
      h1θ_pos.le (by positivity)
    exact h_mul.trans_eq' (by ring)
  have h_sub_P :
      (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc m₀ P,
          (1 - θ) ^ 2 * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d))) ≤
        ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 P,
          (Nat.floor ((m : ℝ) ^ d) : ℝ) * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) *
            Real.exp (-(C_tay * (n : ℝ) ^ (1 / (d + 1) - 2) *
              (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsub : Finset.Icc m₀ P ⊆ Finset.Icc 1 P := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm ⊢; exact ⟨hm₀_pos.trans hm.1, hm.2⟩
    exact (Finset.sum_le_sum (h_term_ge k hk)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
  have h_split_m : ∀ k ∈ Finset.Icc 1 M,
      (∑ m ∈ Finset.Icc m₀ P, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) =
        (∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
          (∑ m ∈ Finset.Ico 1 m₀, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
          (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
            Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hδk : 0 < δ k := by dsimp [δ]; positivity
    have hts := (summable_power_exp hd hδk).sum_add_tsum_nat_add (P + 1)
    have hr : ∑ m ∈ Finset.range (P + 1), (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) =
        (∑ m ∈ Finset.Ico 1 m₀, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) +
          ∑ m ∈ Finset.Icc m₀ P, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ P + 1),
        Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
        Real.zero_rpow hd.ne', zero_mul, zero_add]
      have hIcc : Finset.Icc m₀ P = Finset.Ico m₀ (P + 1) := by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc]
      exact (Finset.sum_Ico_consecutive _ hm₀_pos (by omega : m₀ ≤ P + 1)).symm
    linarith only [hts, hr]
  have h_main_ge :
      (1 + 2 * η_gap) * (n : ℝ) ≤
        (1 - θ) ^ 2 * ∑ k ∈ Finset.Icc 1 M,
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) := by
    set ζ : ℝ := (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re
    have h_per_k : ∀ k ∈ Finset.Icc 1 M,
        (1 - θ) * κ * ((n : ℝ) / ζ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) ≤
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have hδk : 0 < δ k := by dsimp [δ]; positivity
      have hbase := hδ₀ (δ k) hδk (hδ_max k (Finset.mem_Icc.mpr hk))
      rw [mul_div_assoc, power_delta_term_eq hd hα_pos (by omega) hk.1] at hbase
      set p : ℝ := 1 + 1 / d
      have hbase' :
          (1 - θ) * ((n : ℝ) / ((1 - ε') ^ p * ζ) * ((1 : ℝ) / (k : ℝ) ^ p)) ≤
            ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) := hbase
      refine hbase'.trans_eq' ?_
      rw [hκ_eq, Real.rpow_neg hα_pos.le, one_div]
      have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
      have hα_ne : (1 - ε') ^ p ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      have hk_ne : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      field_simp
    calc (1 + 2 * η_gap) * (n : ℝ)
        ≤ (1 - θ) ^ 4 * κ * (n : ℝ) := mul_le_mul_of_nonneg_right hθ_pow hn_pos.le
      _ = (1 - θ) ^ 2 * ((1 - θ) * κ * ((n : ℝ) / ζ) * ((1 - θ) * ζ)) := by
          have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
          field_simp
      _ ≤ (1 - θ) ^ 2 * ((1 - θ) * κ * ((n : ℝ) / ζ) *
            ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) := by
          gcongr
      _ = (1 - θ) ^ 2 * ∑ k ∈ Finset.Icc 1 M,
            (1 - θ) * κ * ((n : ℝ) / ζ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 - θ) ^ 2 * ∑ k ∈ Finset.Icc 1 M,
            ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_per_k) (sq_nonneg _)
  have h_small_m_le :
      (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Ico 1 m₀,
          (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤ (η_gap / 2) * (n : ℝ) := by
    have h_inner : ∀ k ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Ico 1 m₀, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤
          (m₀ : ℝ) ^ (d + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have h1 : ∀ m ∈ Finset.Ico 1 m₀,
          (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) ≤ (m₀ : ℝ) ^ d := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hmd : (m : ℝ) ^ d ≤ (m₀ : ℝ) ^ d :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.2.le) hd.le
        have hexp : Real.exp (-(δ k) * (m : ℝ) ^ d) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hδk_nn : 0 ≤ δ k := by dsimp [δ]; positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδk_nn)
            (Real.rpow_nonneg (Nat.cast_nonneg m) d)
        exact (mul_le_mul hmd hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
      calc (∑ m ∈ Finset.Ico 1 m₀, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d))
          ≤ ∑ _m ∈ Finset.Ico 1 m₀, (m₀ : ℝ) ^ d := Finset.sum_le_sum h1
        _ = ((m₀ - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ d := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (m₀ : ℝ) * (m₀ : ℝ) ^ d := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m₀ 1) (by positivity)
        _ = (m₀ : ℝ) ^ (d + 1) := by
            have hm₀_real : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
            conv_rhs => rw [add_comm, Real.rpow_add hm₀_real, Real.rpow_one]
    calc (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Ico 1 m₀,
            (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d))
        ≤ ∑ _k ∈ Finset.Icc 1 M, (m₀ : ℝ) ^ (d + 1) := Finset.sum_le_sum h_inner
      _ = (M : ℝ) * (m₀ : ℝ) ^ (d + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ μ * (m₀ : ℝ) ^ (d + 1) := mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = ((m₀ : ℝ) ^ (d + 1) * (n : ℝ) ^ (μ - 1)) * (n : ℝ) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
          field_simp [hn_pos.ne']
      _ ≤ (η_gap / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hsmall_bd hn_pos.le
  have h_tail_le := power_lower_tail_bound (M := M) (P := P) hd hε'0 hα_pos hπd_eq
    hc_tail_eq hC_tail_eq (by omega) hMn hP_half htail_dec
  have h1θ_sq_le1 : (1 - θ) ^ 2 ≤ 1 := by
    have : 1 - θ ≤ 1 := by linarith only [hθ_pos]
    exact pow_le_one₀ h1θ_pos.le this
  have h_lhs_rew :
      (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc m₀ P,
          (1 - θ) ^ 2 * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d))) =
        (1 - θ) ^ 2 * (∑ k ∈ Finset.Icc 1 M,
            ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
          (1 - θ) ^ 2 * (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Ico 1 m₀,
            (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
          (1 - θ) ^ 2 * (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
            Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) := by
    have h1 : ∀ k ∈ Finset.Icc 1 M,
        (∑ m ∈ Finset.Icc m₀ P,
            (1 - θ) ^ 2 * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d))) =
          (1 - θ) ^ 2 * ((∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
            (∑ m ∈ Finset.Ico 1 m₀, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) -
            (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
              Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d))) := by
      intro k hk
      rw [← Finset.mul_sum, h_split_m k hk]
    rw [Finset.sum_congr rfl h1]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h_err1_le :
      (1 - θ) ^ 2 * (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Ico 1 m₀,
          (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤ (η_gap / 2) * (n : ℝ) :=
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      positivity) h1θ_sq_le1).trans h_small_m_le
  have h_err2_le :
      (1 - θ) ^ 2 * (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) ^ d *
          Real.exp (-(δ k) * ((j + (P + 1) : ℕ) : ℝ) ^ d)) ≤ (η_gap / 2) * (n : ℝ) :=
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
      h1θ_sq_le1).trans h_tail_le
  refine ⟨hM1, hP1, hPM_half, ?_⟩
  have h_ge_n : (n : ℝ) ≤ (1 + 2 * η_gap) * (n : ℝ) - (η_gap / 2) * (n : ℝ) -
      (η_gap / 2) * (n : ℝ) := by
    have hnn : 0 ≤ η_gap * (n : ℝ) := mul_nonneg hη_pos.le hn_pos.le
    linarith only [hnn]
  have h_comb :
      (n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc m₀ P,
          (1 - θ) ^ 2 * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) := by
    rw [h_lhs_rew]
    linarith only [h_ge_n, h_main_ge, h_err1_le, h_err2_le]
  dsimp only [powerLowerStepSum, powerLowerTerm]
  rw [hC_tay_eq] at h_sub_P
  exact h_comb.trans h_sub_P

private lemma power_lower_step_bound {d ε' : ℝ} (hd : 0 < d) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) :
    ∃ n₀ : ℕ, 100 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let M : ℕ := Nat.floor ((n : ℝ) ^ (min d 1 / (8 * (d + 1))))
      let P : ℕ := Nat.floor ((n : ℝ) ^ ((d + 1 / 4) / (d * (d + 1))))
      1 ≤ M ∧ 1 ≤ P ∧ (P : ℝ) ^ d * (M : ℝ) ≤ (n : ℝ) / 2 ∧
        (n : ℝ) ≤ powerLowerStepSum d ε' n M P := by
  let c : ℝ := powerPartitionConst d
  let α : ℝ := 1 - ε'
  have hc_pos : 0 < c := powerPartitionConst_pos hd
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have hα_pow_lt1 : α ^ (1 + 1 / d) < 1 := Real.rpow_lt_one hα_pos.le hα_lt1 (by positivity)
  let κ : ℝ := α ^ (-(1 + 1 / d))
  have hκ_gt1 : 1 < κ := by
    dsimp only [κ]
    rw [Real.rpow_neg hα_pos.le, ← one_div]
    exact one_lt_one_div (Real.rpow_pos_of_pos hα_pos _) hα_pow_lt1
  let η_gap : ℝ := (κ - 1) / 4
  have hη_pos : 0 < η_gap := by dsimp [η_gap]; linarith
  have h1_2eta_lt : 1 + 2 * η_gap < κ := by dsimp [η_gap]; linarith
  have hθ_tend : Tendsto (fun t : ℝ ↦ (1 - t) ^ 4 * κ) (𝓝 0) (𝓝 κ) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 - id t) ^ 4 * κ) (𝓝 0) (𝓝 ((1 - 0) ^ 4 * κ)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow 4).mul_const κ
    simpa only [id_eq, sub_zero, one_pow, one_mul] using h0
  obtain ⟨θ, hθ_pos, hθ_lt_half, hθ_pow⟩ :
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 1 + 2 * η_gap ≤ (1 - θ) ^ 4 * κ := by
    have h_ev : ∀ᶠ θ : ℝ in 𝓝[>] 0,
        1 + 2 * η_gap ≤ (1 - θ) ^ 4 * κ ∧ θ ∈ Ioi (0 : ℝ) ∧ θ ∈ Iio (1 / 2 : ℝ) :=
      ((hθ_tend.mono_left nhdsWithin_le_nhds).eventually (Ici_mem_nhds h1_2eta_lt)).and
        (eventually_mem_nhdsWithin.and
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
    obtain ⟨θ, h1, h2, h3⟩ := h_ev.exists
    exact ⟨θ, mem_Ioi.mp h2, mem_Iio.mp h3, h1⟩
  have h1θ_pos : 0 < 1 - θ := by linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_le_tsum_power_exp hd hθ_pos
  let m₀ : ℕ := Nat.ceil ((1 / θ) ^ (1 / d)) + 1
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_fl : ∀ m : ℕ, m₀ ≤ m → (1 - θ) * (m : ℝ) ^ d ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ) := by
    intro m hm
    have hm_ge : (1 / θ) ^ (1 / d) ≤ (m : ℝ) := by
      have h1 : (1 / θ) ^ (1 / d) ≤ (Nat.ceil ((1 / θ) ^ (1 / d)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((1 / θ) ^ (1 / d)) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : _ ≤ m)
      exact h1.trans h2
    have hmd_ge : 1 / θ ≤ (m : ℝ) ^ d := by
      have h1 := Real.rpow_le_rpow (by positivity) hm_ge hd.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one] at h1
      exact h1
    have h1_le : 1 ≤ θ * (m : ℝ) ^ d := (div_le_iff₀' hθ_pos).mp hmd_ge
    have hfl := (Nat.lt_floor_add_one ((m : ℝ) ^ d)).le
    linarith only [h1_le, hfl]
  let πExp : ℝ := (d + 1 / 4) / (d * (d + 1))
  let μ : ℝ := min d 1 / (8 * (d + 1))
  let β : ℝ := 1 / (4 * (d + 1))
  have hπExp_pos : 0 < πExp := by positivity
  have hμ_pos : 0 < μ := by positivity
  have hβ_pos : 0 < β := by positivity
  have hπd_eq : πExp * d = d / (d + 1) + β := by
    dsimp [πExp, β]; field_simp [hd.ne', (by linarith : d + 1 ≠ 0)]
  have hμ_le1 : μ ≤ 1 := by
    dsimp [μ]
    exact div_le_one_of_le₀ (by linarith only [hd, min_le_right d 1]) (by positivity)
  have h_prod_exp_lt : d / (d + 1) + β + μ - 1 ≤ -(5 / (8 * (d + 1))) := by
    have hμ_le : μ ≤ 1 / (8 * (d + 1)) := by
      dsimp [μ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have h_eq : d / (d + 1) + β + 1 / (8 * (d + 1)) - 1 = -(5 / (8 * (d + 1))) := by
      dsimp [β]; field_simp [(by linarith : d + 1 ≠ 0)]; ring
    linarith only [hμ_le, h_eq]
  have h_delta_exp_lt : μ - d / (d + 1) ≤ -(7 * d / (8 * (d + 1))) := by
    have hμ_le : μ ≤ d / (8 * (d + 1)) := by
      dsimp [μ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have h_eq : d / (8 * (d + 1)) - d / (d + 1) = -(7 * d / (8 * (d + 1))) := by
      field_simp [(by linarith : d + 1 ≠ 0)]; ring
    linarith only [hμ_le, h_eq]
  have h_tay_exp_lt : 1 / (d + 1) - 2 + 2 * (d / (d + 1) + β) + 2 * μ ≤ -(1 / (4 * (d + 1))) := by
    have hμ_le : μ ≤ 1 / (8 * (d + 1)) := by
      dsimp [μ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have h_eq : 1 / (d + 1) - 2 + 2 * (d / (d + 1) + β) + 2 * (1 / (8 * (d + 1))) =
        -(1 / (4 * (d + 1))) := by
      dsimp [β]; field_simp [(by linarith : d + 1 ≠ 0)]; ring
    linarith only [hμ_le, h_eq]
  have h_rpow_P : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ πExp) atTop atTop :=
    (tendsto_rpow_atTop hπExp_pos).comp tendsto_natCast_atTop_atTop
  have h_rpow_M : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ μ) atTop atTop :=
    (tendsto_rpow_atTop hμ_pos).comp tendsto_natCast_atTop_atTop
  have h_M_atTop : Tendsto (fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ μ)) atTop atTop :=
    tendsto_nat_floor_atTop.comp h_rpow_M
  have h_prod_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / (8 * (d + 1))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h_delta_lim :
      Tendsto (fun n : ℕ ↦
        (α * c / (d + 1)) * (n : ℝ) ^ (-(7 * d / (8 * (d + 1))))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 7 * d / (8 * (d + 1)))).comp
      tendsto_natCast_atTop_atTop).const_mul (α * c / (d + 1))
    simpa only [mul_zero, Function.comp_apply] using h0
  let C_tay : ℝ := α * c * (2 * d / (d + 1) ^ 2)
  have h_tay_lim :
      Tendsto (fun n : ℕ ↦ C_tay * (n : ℝ) ^ (-(1 / (4 * (d + 1))))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (4 * (d + 1)))).comp
      tendsto_natCast_atTop_atTop).const_mul C_tay
    simpa only [mul_zero, Function.comp_apply] using h0
  have hζ_pos : 0 < (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := zeta_one_add_inv_pos hd
  have h_zeta_tend :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) atTop
        (𝓝 (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) := by
    have hs := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re
      (by linarith [one_div_pos.mpr hd] : 1 < 1 + 1 / d)
    have hs' : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ (1 + 1 / d))
        (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
      refine hs.congr_fun fun j ↦ ?_
      rw [Real.rpow_neg (by positivity), one_div]; push_cast; rfl
    refine hs'.tendsto_sum_nat.congr fun N ↦ ?_
    refine Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      fun _ _ ↦ by rfl
  have h_small_m_lim :
      Tendsto (fun n : ℕ ↦ (m₀ : ℝ) ^ (d + 1) * (n : ℝ) ^ (μ - 1)) atTop (𝓝 0) := by
    have h_neg : 0 < 1 - μ := by
      have : μ ≤ 1 / (8 * (d + 1)) := by
        dsimp [μ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      linarith [show 1 / (8 * (d + 1)) ≤ 1 / 8 by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)]
    have h0 := ((tendsto_rpow_neg_atTop h_neg).comp tendsto_natCast_atTop_atTop).const_mul
      ((m₀ : ℝ) ^ (d + 1))
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [show μ - 1 = -(1 - μ) by ring]
  let c_tail : ℝ := α * c / (2 * (d + 1)) * (2 : ℝ) ^ (-d)
  let C_tail : ℝ := 2 ^ (1 + 1 / d) /
      (α ^ (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) +
    4 * (d + 1) / (Real.exp 1 * α * c)
  have hc_tail_pos : 0 < c_tail := by dsimp [c_tail]; positivity
  have h_tail_lim :
      Tendsto (fun n : ℕ ↦ C_tail * (n : ℝ) * Real.exp (-c_tail * (n : ℝ) ^ β)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_rpow (a := 1) hβ_pos hc_tail_pos).const_mul C_tail
    simpa only [mul_zero, Real.rpow_one, mul_assoc] using h0
  have h_ev : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧
      (let M : ℕ := Nat.floor ((n : ℝ) ^ μ)
       let P : ℕ := Nat.floor ((n : ℝ) ^ πExp)
       1 ≤ M ∧ 1 ≤ P ∧ (P : ℝ) ^ d * (M : ℝ) ≤ (n : ℝ) / 2 ∧
         (n : ℝ) ≤ powerLowerStepSum d ε' n M P) := by
    filter_upwards [eventually_ge_atTop 100, h_rpow_P.eventually_ge_atTop (max 2 (m₀ : ℝ)),
      h_rpow_M.eventually_ge_atTop 2,
      h_prod_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h_delta_lim.eventually (Iio_mem_nhds hδ₀_pos),
      h_tay_lim.eventually (Iic_mem_nhds hθ_pos),
      (h_zeta_tend.comp h_M_atTop).eventually
        (Ici_mem_nhds (by linarith [mul_pos hθ_pos hζ_pos] :
          (1 - θ) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re <
            (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re)),
      h_small_m_lim.eventually (Iic_mem_nhds (by positivity : 0 < η_gap / 2)),
      h_tail_lim.eventually (Iic_mem_nhds (by positivity : 0 < η_gap / 2))]
      with n hn100 hP_ge hM_ge hprod_le hδ_lt htay_bd hzeta_bd hsmall_bd htail_dec
    dsimp only [Function.comp_apply] at hzeta_bd
    exact ⟨hn100, power_lower_step_at hd hε'0 hα_pos rfl hη_pos hθ_pos h1θ_pos hθ_pow hδ₀
      hm₀_pos hm₀_fl hπd_eq hμ_le1 h_prod_exp_lt h_delta_exp_lt h_tay_exp_lt rfl rfl rfl
      hn100 hP_ge hM_ge (mem_Iic.mp hprod_le) (mem_Iio.mp hδ_lt) (mem_Iic.mp htay_bd)
      (mem_Ici.mp hzeta_bd) (mem_Iic.mp hsmall_bd) (mem_Iic.mp htail_dec)⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  exact ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ (hn₀ n hn).2⟩

/-- **Inductive lower bound for general power partitions** (Theorem `\label{thm:powers}`, lower
half): for every real $d > 0$ and $\varepsilon > 0$, there exists $K > 0$ such that for all
$n \in \mathbb{N}$, $K^{-1} \exp\bigl((1 - \varepsilon) c_d n^{1/(d+1)}\bigr) \le p_d(n)$. -/
theorem exists_le_powerPartitionCount {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (1 / K) * Real.exp ((1 - ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤
        (powerPartitionCount d hd n : ℝ) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have h1e'_nn : 0 ≤ 1 - ε' := by linarith only [hε'1]
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  obtain ⟨n₀, _, hstep⟩ := power_lower_step_bound hd hε'0 hε'1
  let K : ℝ := Real.exp ((1 - ε') * powerPartitionConst d * (n₀ : ℝ) ^ (1 / (d + 1)))
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  have h_le_eps' :
      (1 / K) * Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤
        (powerPartitionCount d hd n : ℝ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn_lt : n ≤ n₀
      · have hpp : (1 : ℝ) ≤ (powerPartitionCount d hd n : ℝ) := by
          exact_mod_cast one_le_powerPartitionCount d hd n
        have hexp_le :
            Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤ K := by
          refine Real.exp_le_exp.mpr ?_
          have hn_real : (n : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn_lt
          have hpow : (n : ℝ) ^ (1 / (d + 1)) ≤ (n₀ : ℝ) ^ (1 / (d + 1)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (mul_nonneg h1e'_nn hc_pos.le)
        calc (1 / K) * Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)))
            ≤ (1 / K) * K := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 1 := one_div_mul_cancel hK_pos.ne'
          _ ≤ (powerPartitionCount d hd n : ℝ) := hpp
      · push Not at hn_lt
        have hn_pos : 0 < n := by omega
        have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        obtain ⟨hM1, hP1, hPM_half, hsum_ge⟩ := hstep n hn_lt.le
        let M : ℕ := Nat.floor ((n : ℝ) ^ (min d 1 / (8 * (d + 1))))
        let P : ℕ := Nat.floor ((n : ℝ) ^ ((d + 1 / 4) / (d * (d + 1))))
        have hrec : (n : ℝ) * (powerPartitionCount d hd n : ℝ) =
            ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
              (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                  (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ) := by
          exact_mod_cast powerPartitionCount_recursion hd n
        have hP_le_rec : P ≤ Nat.floor ((n + 1 : ℝ) ^ (1 / d)) := by
          refine Nat.le_floor ?_
          have hPd_lt : ((P : ℝ) ^ d) < (n + 1 : ℝ) := by
            have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
            have h1 : (P : ℝ) ^ d ≤ (P : ℝ) ^ d * (M : ℝ) :=
              le_mul_of_one_le_right (by positivity) hM1_r
            linarith only [h1, hPM_half, hn_real_pos]
          calc (P : ℝ) = ((P : ℝ) ^ d) ^ (1 / d) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd.ne', Real.rpow_one]
            _ ≤ (n + 1 : ℝ) ^ (1 / d) := Real.rpow_le_rpow (by positivity) hPd_lt.le (by positivity)
        have hsub_sum :
            (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 P,
                (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                  (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ)) ≤
              (n : ℝ) * (powerPartitionCount d hd n : ℝ) := by
          rw [Finset.sum_comm, hrec]
          have h_inner :
              (∑ m ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 M,
                  (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                    (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ)) ≤
                ∑ m ∈ Finset.Icc 1 P, (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                  ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                    (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            intro k hk
            rw [Finset.mem_Icc] at hm hk ⊢
            have hfl_pos : 0 < Nat.floor ((m : ℝ) ^ d) :=
              Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hm.1) hd.le)
            refine ⟨hk.1, (Nat.le_div_iff_mul_le hfl_pos).mpr ?_⟩
            have hfl_le : (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (P : ℝ) ^ d := by
              exact (Nat.floor_le (by positivity)).trans
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.2) hd.le)
            have hmk_le : (k : ℝ) * (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (n : ℝ) / 2 := by
              calc (k : ℝ) * (Nat.floor ((m : ℝ) ^ d) : ℝ)
                  ≤ (M : ℝ) * (P : ℝ) ^ d := mul_le_mul (by exact_mod_cast hk.2) hfl_le
                    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                _ = (P : ℝ) ^ d * (M : ℝ) := mul_comm _ _
                _ ≤ (n : ℝ) / 2 := hPM_half
            exact_mod_cast show (k : ℝ) * (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (n : ℝ) by
              linarith only [hmk_le, hn_real_pos]
          refine h_inner.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans hP_le_rec⟩
          · intro m _ _
            exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        have h_ih_lower :
            ((1 / K) * Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)))) *
                powerLowerStepSum d ε' n M P ≤
              ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 P,
                (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                  (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ) := by
          dsimp only [powerLowerStepSum]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hk hm
          have hfl_pos : 0 < Nat.floor ((m : ℝ) ^ d) :=
            Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hm.1) hd.le)
          have hmk_pos : 0 < Nat.floor ((m : ℝ) ^ d) * k := Nat.mul_pos hfl_pos hk.1
          have hmk_real_le : ((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            push_cast
            have hfl_le : (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (P : ℝ) ^ d :=
              (Nat.floor_le (by positivity)).trans
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.2) hd.le)
            calc (Nat.floor ((m : ℝ) ^ d) : ℝ) * (k : ℝ)
                ≤ (P : ℝ) ^ d * (M : ℝ) := mul_le_mul hfl_le (by exact_mod_cast hk.2)
                  (Nat.cast_nonneg _) (by positivity)
              _ ≤ (n : ℝ) / 2 := hPM_half
          have hmk_le : Nat.floor ((m : ℝ) ^ d) * k ≤ n := by
            have h1 : ((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ≤ (n : ℝ) := by
              linarith only [hmk_real_le, hn_real_pos]
            exact_mod_cast h1
          have h_ih := ih (n - Nat.floor ((m : ℝ) ^ d) * k) (Nat.sub_lt hn_pos hmk_pos)
          have htay := rpow_one_div_add_one_sub_taylor hd hn_real_pos
            (Nat.cast_nonneg _) hmk_real_le
          have hexp_ge :
              Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) *
                  (Real.exp (-((1 - ε') * powerPartitionConst d * (k : ℝ) /
                    ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) *
                  Real.exp (-((1 - ε') * powerPartitionConst d * (2 * d / (d + 1) ^ 2) *
                    (n : ℝ) ^ (1 / (d + 1) - 2) *
                    (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2)))) ≤
                Real.exp ((1 - ε') * powerPartitionConst d *
                  ((n - Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ (1 / (d + 1))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [Nat.cast_sub hmk_le]
            have hmul := mul_le_mul_of_nonneg_left htay (mul_nonneg h1e'_nn hc_pos.le)
            refine hmul.trans_eq' ?_
            push_cast
            ring
          calc ((1 / K) * Real.exp ((1 - ε') * powerPartitionConst d *
                  (n : ℝ) ^ (1 / (d + 1)))) * powerLowerTerm d ε' n k m
              = (Nat.floor ((m : ℝ) ^ d) : ℝ) * ((1 / K) *
                  (Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) *
                    (Real.exp (-((1 - ε') * powerPartitionConst d * (k : ℝ) /
                      ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) *
                    Real.exp (-((1 - ε') * powerPartitionConst d * (2 * d / (d + 1) ^ 2) *
                      (n : ℝ) ^ (1 / (d + 1) - 2) *
                      (((Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ 2)))))) := by
                  dsimp only [powerLowerTerm]; ring
            _ ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ) * ((1 / K) *
                  Real.exp ((1 - ε') * powerPartitionConst d *
                    ((n - Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ (1 / (d + 1)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
                  (Nat.cast_nonneg _)
            _ ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                  (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ) :=
                mul_le_mul_of_nonneg_left h_ih (Nat.cast_nonneg _)
        have h_mul_n :
            (n : ℝ) *
                ((1 / K) * Real.exp ((1 - ε') * powerPartitionConst d *
                  (n : ℝ) ^ (1 / (d + 1)))) ≤
              (n : ℝ) * (powerPartitionCount d hd n : ℝ) := by
          have hm1 : (n : ℝ) *
                ((1 / K) * Real.exp ((1 - ε') * powerPartitionConst d *
                  (n : ℝ) ^ (1 / (d + 1)))) ≤
              ((1 / K) * Real.exp ((1 - ε') * powerPartitionConst d *
                  (n : ℝ) ^ (1 / (d + 1)))) * powerLowerStepSum d ε' n M P :=
            (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans_eq' (mul_comm _ _)
          exact (hm1.trans h_ih_lower).trans hsub_sum
        exact le_of_mul_le_mul_left h_mul_n hn_real_pos
  have hexp_eps :
      Real.exp ((1 - ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤
        Real.exp ((1 - ε') * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)) :=
      mul_nonneg hc_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    nlinarith only [hnn, hε'_le]
  exact (mul_le_mul_of_nonneg_left hexp_eps (by positivity)).trans h_le_eps'

/-! ### Main Asymptotic Equivalences -/

/-- **Power partition asymptotic**: for every real $d > 0$,
$\log p_d(n) \sim c_d \, n^{1/(d+1)}$ as $n \to \infty$, where
$c_d = (d + 1)\bigl(\frac{1}{d}\,\Gamma(1 + 1/d)\,\zeta(1 + 1/d)\bigr)^{d/(d+1)}$. -/
theorem log_powerPartitionCount_isEquivalent {d : ℝ} (hd : 0 < d) :
    (fun n : ℕ ↦ Real.log (powerPartitionCount d hd n)) ~[atTop]
      fun n : ℕ ↦ powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)) := by
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  have hne : ∀ᶠ n : ℕ in atTop, powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)).ne'
  rw [isEquivalent_iff_tendsto_one hne, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_powerPartitionCount_le_exp hd hδ
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_le_powerPartitionCount hd hδ
  have h_pow_tend : Tendsto (fun n : ℕ ↦ powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)))
      atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : 0 < 1 / (d + 1))).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
  have h_err₁ := (tendsto_const_nhds (x := |Real.log K₁|)).div_atTop h_pow_tend
  have h_err₂ := (tendsto_const_nhds (x := |Real.log K₂|)).div_atTop h_pow_tend
  filter_upwards [eventually_ge_atTop 1, h_err₁.eventually (Iio_mem_nhds hδ),
    h_err₂.eventually (Iio_mem_nhds hδ)] with n hn hsm₁ hsm₂
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1)) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
  have hpp_pos : (0 : ℝ) < (powerPartitionCount d hd n : ℝ) := by
    exact_mod_cast one_le_powerPartitionCount d hd n
  have hup := Real.log_le_log hpp_pos (hK₁ n)
  rw [Real.log_mul hK₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hup
  have hlo := Real.log_le_log (by positivity) (hK₂ n)
  rw [Real.log_mul (one_div_pos.mpr hK₂_pos).ne' (Real.exp_pos _).ne', one_div,
    Real.log_inv, Real.log_exp] at hlo
  have hdiv_up : Real.log (powerPartitionCount d hd n) /
        (powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤
      (1 + δ) + |Real.log K₁| / (powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) := by
    rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
    linarith only [hup, le_abs_self (Real.log K₁)]
  have hdiv_lo : (1 - δ) - |Real.log K₂| / (powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) ≤
      Real.log (powerPartitionCount d hd n) /
        (powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) := by
    rw [le_div_iff₀ hden_pos, sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    linarith only [hlo, le_abs_self (Real.log K₂)]
  rw [Real.dist_eq, abs_lt]
  dsimp only [Pi.div_apply]
  constructor <;>
    linarith only [hdiv_up, hdiv_lo, mem_Iio.mp hsm₁, mem_Iio.mp hsm₂, show δ = ε / 2 from rfl]

/-- **Erdős's partition asymptotic**:
$\log p(n) \sim \pi \sqrt{2n / 3}$ as $n \to \infty$, obtained by specializing
`log_powerPartitionCount_isEquivalent` to $d = 1$. -/
theorem log_partitionCount_isEquivalent :
    (fun n : ℕ ↦ Real.log (partitionCount n)) ~[atTop]
      fun n : ℕ ↦ Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
  have h1 := log_powerPartitionCount_isEquivalent zero_lt_one
  have h_lhs : (fun n : ℕ ↦ Real.log (powerPartitionCount 1 zero_lt_one n)) =
      fun n : ℕ ↦ Real.log (partitionCount n) := by
    ext n
    rw [powerPartitionCount_one_eq_partitionCount]
  have h_rhs : (fun n : ℕ ↦ powerPartitionConst 1 * (n : ℝ) ^ (1 / ((1 : ℝ) + 1))) =
      fun n : ℕ ↦ Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    ext n
    rw [powerPartitionConst_one, show (1 : ℝ) / ((1 : ℝ) + 1) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    ring_nf
  rwa [h_lhs, h_rhs] at h1


end Papers.arxiv_2606_06068
