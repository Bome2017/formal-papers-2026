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

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_06068.Estimations
import Papers.arxiv_2606_06068.Recursion
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Asymptotic Formula for the Plane Partition Function

This module formalizes Theorem `\label{thm:plane_partitions}` from Section 2 of Asaf Cohen Antonir
and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`):
$$
\log \mathrm{PL}(n) \sim \left(\frac{27\,\zeta(3)}{4}\right)^{1/3} n^{2/3}
\qquad (n \to \infty).
$$

## Main declarations

- `Papers.arxiv_2606_06068.tsum_sq_mul_exp_neg`,
  `Papers.arxiv_2606_06068.tsum_sq_mul_exp_neg_le`: the exponential series identity and bound
  $\sum_{m=0}^\infty m^2 e^{-\delta m} = \frac{e^{-\delta}(e^{-\delta}+1)}{(1-e^{-\delta})^3}
  \le \frac{2}{\delta^3}$.
- `Papers.arxiv_2606_06068.planePartitionCount_le_exp`: the direct inductive upper bound
  $\mathrm{PL}(n) \le \exp\bigl((27\zeta(3)/4)^{1/3} n^{2/3}\bigr)$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2606_06068.exists_le_planePartitionCount`: the inductive lower bound
  $K^{-1} \exp\bigl((1 - \varepsilon)(27\zeta(3)/4)^{1/3} n^{2/3}\bigr) \le \mathrm{PL}(n)$ for
  all $\varepsilon > 0$ and $n \in \mathbb{N}$.
- `Papers.arxiv_2606_06068.log_planePartitionCount_isEquivalent`: the full asymptotic equivalence
  $\log \mathrm{PL}(n) \sim \mathrm{planePartitionConst} \cdot n^{2/3}$ as $n \to \infty$.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 1–2, Equation
  (`\label{eq:exp_sum_powers_0}`, line 252) and Theorem (`\label{thm:plane_partitions}`, lines
  215–220 & 249–270): `Papers.arxiv_2606_06068.tsum_sq_mul_exp_neg`,
  `Papers.arxiv_2606_06068.tsum_sq_mul_exp_neg_le`,
  `Papers.arxiv_2606_06068.planePartitionCount_le_exp`,
  `Papers.arxiv_2606_06068.exists_le_planePartitionCount`,
  `Papers.arxiv_2606_06068.log_planePartitionCount_isEquivalent`.

## Formalization Notes

None.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

private lemma zeta_three_re_pos : 0 < (riemannZeta 3).re := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3] at hsum
  have h1 : 1 ≤ (riemannZeta 3).re := by
    simpa using le_hasSum hsum 0 fun j _ ↦ by positivity
  linarith

private lemma sum_Icc_one_div_cube_le_zeta_three (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 3 ≤ (riemannZeta 3).re := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3] at hsum
  have hsum' : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) (riemannZeta 3).re := by
    refine hsum.congr_fun fun j ↦ ?_
    have hpow : (((j : ℝ) + 1) ^ (-(3 : ℝ))) = 1 / ((j + 1 : ℕ) : ℝ) ^ 3 := by
      rw [Real.rpow_neg (by positivity), one_div]
      push_cast
      norm_cast
    exact hpow.symm
  have hrange := sum_le_hasSum (Finset.range N)
    (fun j _ ↦ by positivity) hsum'
  have hbij : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 3 =
      ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show (k : ℝ) = ((k - 1 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : k = k - 1 + 1)]
  rw [hbij]
  exact hrange

private lemma planePartitionConst_cube :
    planePartitionConst ^ 3 = 27 * (riemannZeta 3).re / 4 := by
  rw [planePartitionConst_def, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity [zeta_three_re_pos])]
  norm_num

/-- **Quadratic exponential series identity** (`\label{eq:exp_sum_powers_0}`, first part):
for every $\delta > 0$,
$\sum_{m=0}^\infty m^2 e^{-\delta m} = \frac{e^{-\delta}(e^{-\delta}+1)}{(1-e^{-\delta})^3}$
(where the $m = 0$ summand vanishes). -/
theorem tsum_sq_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-δ * m) =
      Real.exp (-δ) * (Real.exp (-δ) + 1) / (1 - Real.exp (-δ)) ^ 3 := by
  have hrew : (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.exp (-δ * m)) =
      fun m : ℕ ↦ (m : ℝ) ^ 2 * (Real.exp (-δ)) ^ m := by
    ext m
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hrew]
  exact tsum_nat_sq_mul_pow (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))

/-- **Quadratic exponential series upper bound** (`\label{eq:exp_sum_powers_0}`, second part):
for every $\delta > 0$, $\sum_{m=0}^\infty m^2 e^{-\delta m} \le 2 / \delta^3$. -/
theorem tsum_sq_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) :
    ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-δ * m) ≤ 2 / δ ^ 3 := by
  rw [tsum_sq_mul_exp_neg hδ]
  exact exp_neg_mul_add_one_div_cubed_le hδ

/-- **Direct inductive upper bound for plane partitions** (Section 2, lines 257–270):
for every $n \in \mathbb{N}$, $\mathrm{PL}(n) \le \exp\bigl((27\zeta(3)/4)^{1/3} n^{2/3}\bigr)$. -/
theorem planePartitionCount_le_exp (n : ℕ) :
    (planePartitionCount n : ℝ) ≤ Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hc_pos : 0 < planePartitionConst := planePartitionConst_pos
    have hrec : ((n : ℝ) * planePartitionCount n) =
        ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
          (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) := by
      exact_mod_cast planePartitionCount_recursion hn
    have h_ih_sum :
        (∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
            (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ)) ≤
          Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
            ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
              (t : ℝ) ^ 2 *
                Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                  (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at ht hk
      have htk_pos : 0 < t * k := Nat.mul_pos ht.1 hk.1
      have htk_le : t * k ≤ n := (Nat.mul_le_mul_left t hk.2).trans (Nat.mul_div_le n t)
      have hsub_lt : n - t * k < n := Nat.sub_lt hn htk_pos
      have h_ih := ih (n - t * k) hsub_lt
      have htang := rpow_sub_le_tangent (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hn_pos
        (by positivity : (0 : ℝ) ≤ (t * k : ℕ)) (by exact_mod_cast htk_le)
      have hcast_sub : ((n - t * k : ℕ) : ℝ) = (n : ℝ) - ((t * k : ℕ) : ℝ) := by
        rw [Nat.cast_sub htk_le]
      have hpow_neg : (n : ℝ) ^ ((2 / 3 : ℝ) - 1) = ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
      have hexp_le :
          Real.exp (planePartitionConst * ((n - t * k : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ≤
            Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
              Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hcast_sub]
        have hmul := mul_le_mul_of_nonneg_left htang hc_pos.le
        rw [hpow_neg] at hmul
        refine hmul.trans_eq ?_
        push_cast
        ring
      calc (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ)
          ≤ (t : ℝ) ^ 2 * Real.exp (planePartitionConst * ((n - t * k : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_ih (sq_nonneg _)
        _ ≤ (t : ℝ) ^ 2 * (Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
              Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        _ = Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
              ((t : ℝ) ^ 2 * Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) := by ring
    have h_swap_le :
        (∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
            (t : ℝ) ^ 2 *
              Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) ≤
          ∑ k ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 n,
            (t : ℝ) ^ 2 *
              Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) := by
      have h1 :
          (∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
              (t : ℝ) ^ 2 *
                Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                  (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) ≤
            ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
              (t : ℝ) ^ 2 *
                Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                  (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) := by
        refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1, hk.2.trans (Nat.div_le_self n t)⟩
        · intro k _ _
          exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      exact h1.trans_eq Finset.sum_comm
    have h_inner_le : ∀ k ∈ Finset.Icc 1 n,
        (∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2 *
            Real.exp (-(2 * planePartitionConst * (k : ℝ) /
              (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) ≤
          2 / (2 * planePartitionConst * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let δ : ℝ := 2 * planePartitionConst * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))
      have hδ : 0 < δ := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
        have hnr : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        positivity
      have hs := summable_nat_pow_mul_pow 2 (Real.exp_pos (-δ)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
      have hsum_fin : (∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2 * Real.exp (-δ * t)) ≤
          ∑' t : ℕ, (t : ℝ) ^ 2 * (Real.exp (-δ)) ^ t := by
        have hrew : (∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2 * Real.exp (-δ * t)) =
            ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2 * (Real.exp (-δ)) ^ t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Real.exp_nat_mul]
          congr 2
          ring
        rw [hrew]
        exact hs.sum_le_tsum (Finset.Icc 1 n) fun m _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
      rw [tsum_nat_sq_mul_pow (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))]
        at hsum_fin
      exact hsum_fin.trans (exp_neg_mul_add_one_div_cubed_le hδ)
    have h_outer_le :
        (∑ k ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 n,
            (t : ℝ) ^ 2 *
              Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ))) ≤ n := by
      calc (∑ k ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 n,
              (t : ℝ) ^ 2 *
                Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                  (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)))
          ≤ ∑ k ∈ Finset.Icc 1 n,
              2 / (2 * planePartitionConst * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 :=
            Finset.sum_le_sum h_inner_le
        _ = (27 * (n : ℝ) / (4 * planePartitionConst ^ 3)) *
              ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 3 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hr3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
              norm_num
            have hne_c : planePartitionConst ≠ 0 := hc_pos.ne'
            have hne_nr : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            have hne_k : (k : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
            calc 2 / (2 * planePartitionConst * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3
                = 27 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 /
                    (4 * planePartitionConst ^ 3 * (k : ℝ) ^ 3) := by
                  field_simp
                  ring
              _ = 27 * (n : ℝ) / (4 * planePartitionConst ^ 3 * (k : ℝ) ^ 3) := by rw [hr3]
              _ = (27 * (n : ℝ) / (4 * planePartitionConst ^ 3)) * ((1 : ℝ) / (k : ℝ) ^ 3) := by
                  ring
        _ ≤ (27 * (n : ℝ) / (4 * planePartitionConst ^ 3)) * (riemannZeta 3).re :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_div_cube_le_zeta_three n) (by positivity)
        _ = n := by
            rw [planePartitionConst_cube]
            have hzeta : (riemannZeta 3).re ≠ 0 := zeta_three_re_pos.ne'
            field_simp
    have hfinal : (n : ℝ) * (planePartitionCount n : ℝ) ≤
        (n : ℝ) * Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      calc (n : ℝ) * (planePartitionCount n : ℝ)
          ≤ Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
              ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
                (t : ℝ) ^ 2 *
                  Real.exp (-(2 * planePartitionConst * (k : ℝ) /
                    (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) :=
            hrec.symm ▸ h_ih_sum
        _ ≤ Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (h_swap_le.trans h_outer_le) (Real.exp_pos _).le
        _ = (n : ℝ) * Real.exp (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    exact le_of_mul_le_mul_left hfinal hn_pos

private lemma plane_lower_t_sum_per_k {ε δ : ℝ} (hε1 : ε ≤ 1 / 5)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hδ_eps : δ ≤ ε / 6) (T : ℕ) :
    2 * (1 - ε / 4) / δ ^ 3 -
        ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ * ((T + 1 : ℕ) : ℝ)) / (1 - Real.exp (-δ)) ^ 3 ≤
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 * Real.exp (-δ * (t : ℝ)) := by
  have hexp_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)
  have hexp_nn : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hts := tsum_nat_sq_mul_pow hexp_nn hexp_lt1
  have hs := summable_nat_pow_mul_pow 2 hexp_nn hexp_lt1
  have hsplit_t := hs.sum_add_tsum_nat_add (T + 1)
  have hfin_eq : ∑ t ∈ Finset.range (T + 1), (t : ℝ) ^ 2 * (Real.exp (-δ)) ^ t =
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 * Real.exp (-δ * (t : ℝ)) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_pos T)]
    have hIco : Finset.Ico 1 T.succ = Finset.Icc 1 T := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, hIco]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have htail_eq :
      (∑' j : ℕ, ((j + (T + 1) : ℕ) : ℝ) ^ 2 * (Real.exp (-δ)) ^ (j + (T + 1))) ≤
        (((T + 1 : ℕ) : ℝ) + 2) ^ 2 * (Real.exp (-δ)) ^ (T + 1) /
          (1 - Real.exp (-δ)) ^ 3 :=
    tsum_Ici_sq_mul_pow_le (T + 1) hexp_nn hexp_lt1
  have htail_rew :
      (((T + 1 : ℕ) : ℝ) + 2) ^ 2 * (Real.exp (-δ)) ^ (T + 1) / (1 - Real.exp (-δ)) ^ 3 =
        ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ * ((T + 1 : ℕ) : ℝ)) /
          (1 - Real.exp (-δ)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have hT3 : (((T + 1 : ℕ) : ℝ) + 2) = ((T + 3 : ℕ) : ℝ) := by push_cast; ring
    have harg : (-δ * ((T + 1 : ℕ) : ℝ)) = ((T + 1 : ℕ) : ℝ) * (-δ) := by ring
    rw [hT3, harg]
  have hnum_ge : 2 * (1 - ε / 4) ≤ Real.exp (-δ) * (Real.exp (-δ) + 1) := by
    have hlin : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h1d_nn : 0 ≤ 1 - δ := by linarith only [hδ_half]
    have hmul := mul_le_mul hlin (by linarith only [hlin] : 2 - δ ≤ Real.exp (-δ) + 1)
      (by linarith only [hδ_half]) hexp_nn
    have hε0 : 0 < ε := by linarith only [hδ0, hδ_eps]
    have hquad : 2 * (1 - ε / 4) ≤ (1 - δ) * (2 - δ) := by
      nlinarith only [sq_nonneg δ, hδ0, hδ_eps, hε0, hε1]
    exact hquad.trans hmul
  have hden_le : (1 - Real.exp (-δ)) ^ 3 ≤ δ ^ 3 := by
    have hsub : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    have h1e_nn : 0 ≤ 1 - Real.exp (-δ) := by linarith only [hexp_lt1]
    exact pow_le_pow_left₀ h1e_nn hsub 3
  have hts_ge : 2 * (1 - ε / 4) / δ ^ 3 ≤ ∑' t : ℕ, (t : ℝ) ^ 2 * (Real.exp (-δ)) ^ t := by
    rw [hts]
    have h1 : 2 * (1 - ε / 4) / δ ^ 3 ≤ 2 * (1 - ε / 4) / (1 - Real.exp (-δ)) ^ 3 :=
      div_le_div_of_nonneg_left (by linarith only [hε1]) (pow_pos (sub_pos.mpr hexp_lt1) 3) hden_le
    have h2 : 2 * (1 - ε / 4) / (1 - Real.exp (-δ)) ^ 3 ≤
        Real.exp (-δ) * (Real.exp (-δ) + 1) / (1 - Real.exp (-δ)) ^ 3 :=
      div_le_div_of_nonneg_right hnum_ge (pow_nonneg (sub_nonneg.mpr hexp_lt1.le) 3)
    exact h1.trans h2
  linarith only [hsplit_t, hfin_eq, htail_eq, htail_rew, hts_ge]

private lemma plane_lower_taylor_per_k {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 4 * Real.exp (-δ * (t : ℝ)) ≤ 24 / (δ / 2) ^ 5 := by
  have hexp_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)
  have hexp_nn : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hs := summable_nat_pow_mul_pow 4 hexp_nn hexp_lt1
  have hfin_le : (∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 4 * Real.exp (-δ * (t : ℝ))) ≤
      ∑' t : ℕ, (t : ℝ) ^ 4 * (Real.exp (-δ)) ^ t := by
    have hrew : (∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 4 * Real.exp (-δ * (t : ℝ))) =
        ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 4 * (Real.exp (-δ)) ^ t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hrew]
    exact hs.sum_le_tsum (Finset.Icc 1 T) fun m _ ↦
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg hexp_nn m)
  have hts := tsum_nat_pow_four_mul_pow_le hexp_nn hexp_lt1
  have h1e_ge : δ / 2 ≤ 1 - Real.exp (-δ) := by
    have hgt := one_sub_exp_neg_gt_sub_sq hδ0 (hδ_half.trans_lt (by norm_num))
    have hsq : δ ^ 2 ≤ δ / 2 := by nlinarith only [hδ0, hδ_half]
    linarith only [hgt, hsq]
  have hpow5 : 24 * Real.exp (-δ) / (1 - Real.exp (-δ)) ^ 5 ≤ 24 / (δ / 2) ^ 5 := by
    have hnum : 24 * Real.exp (-δ) ≤ 24 := by linarith only [hexp_lt1]
    have hden_pos : 0 < (δ / 2) ^ 5 := pow_pos (half_pos hδ0) 5
    have hden_le : (δ / 2) ^ 5 ≤ (1 - Real.exp (-δ)) ^ 5 :=
      pow_le_pow_left₀ (half_pos hδ0).le h1e_ge 5
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg (sub_nonneg.mpr hexp_lt1.le) 5)).trans
      (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
  exact hfin_le.trans (hts.trans hpow5)

private lemma plane_lower_step_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 5) :
    ∃ n₀ : ℕ, 100 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let M : ℕ := Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))
      let T : ℕ := Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ))
      2 ≤ M ∧ 2 ≤ T ∧ (M : ℝ) * (T : ℝ) ≤ (n : ℝ) / 2 ∧
        (n : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
            (t : ℝ) ^ 2 *
              Real.exp (-((1 - ε) * 2 * planePartitionConst * (k : ℝ) /
                (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
              Real.exp (-((1 - ε) * planePartitionConst *
                (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2)) := by
  let c : ℝ := planePartitionConst
  have hc_pos : 0 < c := planePartitionConst_pos
  have hzeta_pos : 0 < (riemannZeta 3).re := zeta_three_re_pos
  have hc_cube : c ^ 3 = 27 * (riemannZeta 3).re / 4 := planePartitionConst_cube
  have h1e_pos : 0 < 1 - ε := by linarith only [hε1]
  -- 1. Large-n thresholds via asymptotic limits
  have h_rpow16 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have h_rpow12 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have h_rpow_m16 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have h_rpow_m23 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have h_rpow_m13 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have h_tail_t_lim :
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 : ℝ) *
          Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
    have hlo : (fun x : ℝ ↦ x ^ (18 : ℝ)) =o[atTop] fun x : ℝ ↦
        Real.exp (((1 - ε) * c / 3) * x) :=
      isLittleO_rpow_exp_pos_mul_atTop 18 (div_pos (mul_pos h1e_pos hc_pos) (by norm_num))
    have ht0 : Tendsto (fun x : ℝ ↦ x ^ (18 : ℝ) * Real.exp (-((1 - ε) * c / 3) * x))
        atTop (𝓝 0) := by
      refine hlo.tendsto_div_nhds_zero.congr' ?_
      filter_upwards with x
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    refine (ht0.comp h_rpow16).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hn0]
    norm_num
  have h_delta_small : ∀ᶠ n : ℕ in atTop,
      2 * c * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 3 ≤ min (1 / 2) (ε / 6) := by
    have hlim := h_rpow_m16.const_mul (2 * c / 3)
    rw [mul_zero] at hlim
    have h_pos : (0 : ℝ) < min (1 / 2) (ε / 6) := lt_min (by norm_num) (by positivity)
    filter_upwards [hlim.eventually (Iic_mem_nhds h_pos)] with n hn
    exact (mem_Iic.mp hn).trans_eq' (by ring)
  have h_zeta_tail : ∀ᶠ n : ℕ in atTop,
      ((riemannZeta 3).re - ∑ k ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))),
          (1 : ℝ) / (k : ℝ) ^ 3) ≤ (ε / 4) * (riemannZeta 3).re := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        ((Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ)) : ℝ)) ^ (-2 : ℝ) / 2 ≤
          (ε / 4) * (riemannZeta 3).re := by
      have h_sub : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 6 : ℝ) - 1 ≥ (n : ℝ) ^ (1 / 6 : ℝ) / 2 := by
        filter_upwards [h_rpow16.eventually_ge_atTop 2] with n hn2
        linarith
      have h_pow_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 6 : ℝ) / 2) ^ (-2 : ℝ) / 2)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ (x / 2) ^ (-2 : ℝ) / 2) atTop (𝓝 0) := by
          have hdiv : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
            tendsto_id.atTop_div_const two_pos
          simpa using ((tendsto_rpow_neg_atTop two_pos).comp hdiv).div_const 2
        exact h0.comp h_rpow16
      filter_upwards [h_rpow16.eventually_ge_atTop 2, h_sub,
        h_pow_tend.eventually (Iic_mem_nhds (by positivity : 0 < (ε / 4) * (riemannZeta 3).re))]
        with n hn2 hsub hsm
      have hm_pos : 0 < (n : ℝ) ^ (1 / 6 : ℝ) / 2 := by linarith
      have hm_le : (n : ℝ) ^ (1 / 6 : ℝ) / 2 ≤ (Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ)) : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 6 : ℝ))
        linarith
      have h_anti : ((Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ)) : ℝ)) ^ (-2 : ℝ) / 2 ≤
          ((n : ℝ) ^ (1 / 6 : ℝ) / 2) ^ (-2 : ℝ) / 2 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by norm_num))
          two_pos.le
      exact h_anti.trans hsm
    filter_upwards [h_rpow16.eventually_ge_atTop 2, h1] with n hn2 hbd
    let M : ℕ := Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))
    have hM2 : 2 ≤ M := Nat.le_floor hn2
    have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
    have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
    rw [h3] at hsum
    have hsum' : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) (riemannZeta 3).re := by
      refine hsum.congr_fun fun j ↦ ?_
      rw [Real.rpow_neg (by positivity), one_div]
      push_cast
      norm_cast
    have hsplit := hsum'.summable.sum_add_tsum_nat_add M
    rw [hsum'.tsum_eq] at hsplit
    have h_fin_eq : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 3 =
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 := by
      refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro j _; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [show (k : ℝ) = ((k - 1 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : k = k - 1 + 1)]
    have h_tail_eq :
        ∑' k : ℕ, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 3 =
          ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 3 :=
      tsum_congr fun k ↦ by rw [show k + M + 1 = k + (M + 1) by omega]
    have h_tail_rpow :
        ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 3 ≤ (M : ℝ) ^ (-2 : ℝ) / 2 := by
      have hr := tsum_Ici_inv_rpow_le (by norm_num : (1 : ℝ) < 3) (M + 1) (by omega)
      have hl : (fun k : ℕ ↦ (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 3) =
          fun k : ℕ ↦ (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ (3 : ℝ) := by
        ext k; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hl]
      refine hr.trans_eq ?_
      have hcast : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
      rw [hcast]
      norm_num
    linarith only [hbd, hsplit, h_fin_eq, h_tail_eq, h_tail_rpow]
  let C_tail : ℝ := 9 * (3 / ((1 - ε) * c)) ^ 3
  have h_tail_t_small : ∀ᶠ n : ℕ in atTop,
      C_tail * (n : ℝ) ^ (3 : ℝ) *
          Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ (ε / 4) * (n : ℝ) := by
    have hlim := h_tail_t_lim.const_mul C_tail
    rw [mul_zero] at hlim
    have h1 := hlim.eventually (Iic_mem_nhds (by positivity : 0 < ε / 4))
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    have hnn : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    have hle := mul_le_mul_of_nonneg_right (mem_Iic.mp hn) (by positivity : 0 ≤ (n : ℝ))
    calc C_tail * (n : ℝ) ^ (3 : ℝ) *
            Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ))
        ≤ (C_tail * ((n : ℝ) ^ (3 : ℝ) *
            Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)))) * (n : ℝ) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) hnn
      _ ≤ (ε / 4) * (n : ℝ) := hle
  let C_taylor : ℝ := 768 * ((1 - ε) * c * (4 / 9 : ℝ)) *
    (3 / (2 * (1 - ε) * c)) ^ 5 * (riemannZeta 3).re
  have h_taylor_small : ∀ᶠ n : ℕ in atTop,
      C_taylor * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have hlim := h_rpow_m23.const_mul C_taylor
    rw [mul_zero] at hlim
    have h1 := hlim.eventually (Iic_mem_nhds (by positivity : 0 < ε / 4))
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_rhs => rw [show (1 / 3 : ℝ) = -(2 / 3 : ℝ) + 1 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one]
    calc C_taylor * (n : ℝ) ^ (1 / 3 : ℝ)
        = C_taylor * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) := by rw [hpow]
      _ = (C_taylor * (n : ℝ) ^ (-(2 / 3 : ℝ))) * (n : ℝ) := by ring
      _ ≤ (ε / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right (mem_Iic.mp hn) hn_pos.le
  have h_ev : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧ 2 ≤ Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ)) ∧
        2 ≤ Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) ∧
        ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 2) ∧
        (2 * c * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 3 ≤ min (1 / 2) (ε / 6)) ∧
        ((riemannZeta 3).re - ∑ k ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))),
            (1 : ℝ) / (k : ℝ) ^ 3 ≤ (ε / 4) * (riemannZeta 3).re) ∧
        (C_tail * (n : ℝ) ^ (3 : ℝ) *
            Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ (ε / 4) * (n : ℝ)) ∧
        (C_taylor * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (ε / 4) * (n : ℝ)) ∧
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) ∧
        ((n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (1 / 2 : ℝ)) := by
    have h_mt_le : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 2 := by
      filter_upwards [h_rpow_m13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hmul : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
          (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
            = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          _ = (n : ℝ) ^ (-(1 / 3 : ℝ) + 1) := by congr 1; norm_num
          _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
      rw [hmul]
      exact (mul_le_mul_of_nonneg_right (mem_Iic.mp hn) hn_pos.le).trans_eq (by ring)
    have h_T_half : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) := by
      filter_upwards [h_rpow12.eventually_ge_atTop 2] with n hn2
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 2 : ℝ))
      linarith
    have hM2_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ)) :=
      (h_rpow16.eventually_ge_atTop 2).mono fun _ h ↦ Nat.le_floor h
    have hT2_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ)) :=
      (h_rpow12.eventually_ge_atTop 2).mono fun _ h ↦ Nat.le_floor h
    have hm13_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (1 / 2 : ℝ) :=
      h_rpow_m13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact (eventually_ge_atTop 100).and (hM2_ev.and (hT2_ev.and (h_mt_le.and
      (h_delta_small.and (h_zeta_tail.and (h_tail_t_small.and (h_taylor_small.and
        (h_T_half.and hm13_ev))))))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  refine ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ ?_⟩
  obtain ⟨hn100, hM2, hT2, hMT_half, hdelta_bd, hzeta_bd, htail_t_bd, htaylor_bd, hT_half, _⟩ :=
    hn₀ n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let M : ℕ := Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))
  let T : ℕ := Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ))
  have hMT_le_half : (M : ℝ) * (T : ℝ) ≤ (n : ℝ) / 2 := by
    have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hT_le : (T : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    exact (mul_le_mul hM_le hT_le (Nat.cast_nonneg T) (Real.rpow_nonneg hn_pos.le _)).trans
      hMT_half
  refine ⟨hM2, hT2, hMT_le_half, ?_⟩
  let δ : ℕ → ℝ := fun k ↦ (1 - ε) * 2 * c * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))
  let C_e : ℝ := (1 - ε) * c * (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))
  have hC_e_nn : 0 ≤ C_e := by
    dsimp [C_e]; positivity [h1e_pos]
  -- Lower bound `exp (-C_e * t^2 * k^2) ≥ 1 - C_e * t^2 * k^2`
  have hexp_taylor :
      (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
          (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) * (1 - C_e * ((t : ℝ) * (k : ℝ)) ^ 2)) ≤
        ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
          (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) *
            Real.exp (-C_e * ((t : ℝ) * (k : ℝ)) ^ 2) := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have h1 := Real.add_one_le_exp (-C_e * ((t : ℝ) * (k : ℝ)) ^ 2)
    linarith only [h1]
  have hsplit_sum :
      (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
          (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) * (1 - C_e * ((t : ℝ) * (k : ℝ)) ^ 2)) =
        (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ))) -
          (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
            C_e * (k : ℝ) ^ 2 * ((t : ℝ) ^ 4 * Real.exp (-δ k * (t : ℝ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  -- Bound the δ(k) values for k ∈ Icc 1 M
  have hδ_bounds : ∀ k ∈ Finset.Icc 1 M, 0 < δ k ∧ δ k ≤ min (1 / 2) (ε / 6) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    refine ⟨by dsimp [δ]; positivity [h1e_pos], ?_⟩
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
      (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    have hdiv_rpow : (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_sub hn_pos]
      congr 1
      norm_num
    calc δ k = (1 - ε) * (2 * c * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
          dsimp [δ]; ring
      _ ≤ 1 * (2 * c * (n : ℝ) ^ (1 / 6 : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
          refine mul_le_mul (by linarith only [hε0]) ?_ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_n (by positivity))
            (by positivity)
      _ = 2 * c * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 3 := by
          rw [one_mul, ← hdiv_rpow]
          ring
      _ ≤ min (1 / 2) (ε / 6) := hdelta_bd
  -- Bound main sum minus t-tail for each k
  have h1e4_pos : 0 < 1 - ε / 4 := by linarith only [hε1]
  have h_main_ge :
      (1 + ε) * (n : ℝ) - (ε / 4) * (n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) := by
    have h_per_k : ∀ k ∈ Finset.Icc 1 M,
        2 * (1 - ε / 4) / (δ k) ^ 3 -
            ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) /
              (1 - Real.exp (-δ k)) ^ 3 ≤
          ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) := by
      intro k hk
      obtain ⟨hδ0, hδ_min⟩ := hδ_bounds k hk
      exact plane_lower_t_sum_per_k hε1 hδ0 (hδ_min.trans (min_le_left _ _))
        (hδ_min.trans (min_le_right _ _)) T
    have hsum_per_k := Finset.sum_le_sum h_per_k
    rw [Finset.sum_sub_distrib] at hsum_per_k
    -- Main sum over k ∈ Icc 1 M is ≥ (1 + ε) * n
    have h_main_sum : (1 + ε) * (n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 M, 2 * (1 - ε / 4) / (δ k) ^ 3 := by
      have h_eq : (∑ k ∈ Finset.Icc 1 M, 2 * (1 - ε / 4) / (δ k) ^ 3) =
          ((1 - ε / 4) / (1 - ε) ^ 3) * (27 * (n : ℝ) / (4 * c ^ 3)) *
            ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne_c : c ≠ 0 := hc_pos.ne'
        have hne_e : 1 - ε ≠ 0 := h1e_pos.ne'
        have hne_k : (k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
        have hnr3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
          norm_num
        dsimp [δ]
        have hne_nr : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        calc 2 * (1 - ε / 4) / ((1 - ε) * 2 * c * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3
            = ((1 - ε / 4) / (1 - ε) ^ 3) * (27 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / (4 * c ^ 3)) *
                ((1 : ℝ) / (k : ℝ) ^ 3) := by
              field_simp
              ring
          _ = ((1 - ε / 4) / (1 - ε) ^ 3) * (27 * (n : ℝ) / (4 * c ^ 3)) *
                ((1 : ℝ) / (k : ℝ) ^ 3) := by rw [hnr3]
      have h_zeta_ge : (1 - ε / 4) * (riemannZeta 3).re ≤
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 3 := by linarith only [hzeta_bd]
      have h_coeff : (1 + ε) ≤ (1 - ε / 4) ^ 2 / (1 - ε) ^ 3 := by
        rw [le_div_iff₀ (pow_pos h1e_pos 3)]
        nlinarith only [sq_nonneg ε, hε0, hε1]
      rw [h_eq]
      calc (1 + ε) * (n : ℝ)
          ≤ ((1 - ε / 4) ^ 2 / (1 - ε) ^ 3) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h_coeff hn_pos.le
        _ = ((1 - ε / 4) / (1 - ε) ^ 3) * (27 * (n : ℝ) / (4 * c ^ 3)) *
              ((1 - ε / 4) * (riemannZeta 3).re) := by
            rw [hc_cube]
            have hne_zeta : (riemannZeta 3).re ≠ 0 := hzeta_pos.ne'
            field_simp
        _ ≤ ((1 - ε / 4) / (1 - ε) ^ 3) * (27 * (n : ℝ) / (4 * c ^ 3)) *
              ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h_zeta_ge (by positivity [h1e_pos, h1e4_pos])
    -- Bound t-tail sum over k ∈ Icc 1 M by (ε / 4) * n
    have h_tail_sum :
        (∑ k ∈ Finset.Icc 1 M,
            ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) /
              (1 - Real.exp (-δ k)) ^ 3) ≤ (ε / 4) * (n : ℝ) := by
      have h1M : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      obtain ⟨hδ1_pos, hδ1_min⟩ := hδ_bounds 1 h1M
      have hδ1_half : δ 1 ≤ 1 / 2 := hδ1_min.trans (min_le_left _ _)
      have h1e_ge : δ 1 / 2 ≤ 1 - Real.exp (-δ 1) := by
        have hgt := one_sub_exp_neg_gt_sub_sq hδ1_pos (hδ1_half.trans_lt (by norm_num))
        have hsq : (δ 1) ^ 2 ≤ (δ 1) / 2 := by nlinarith only [hδ1_pos, hδ1_half]
        linarith only [hgt, hsq]
      have h_each : ∀ k ∈ Finset.Icc 1 M,
          ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) /
              (1 - Real.exp (-δ k)) ^ 3 ≤
            ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) / (δ 1 / 2) ^ 3 := by
        intro k hk
        obtain ⟨hδk_pos, _⟩ := hδ_bounds k hk
        rw [Finset.mem_Icc] at hk
        have hδ1k : δ 1 ≤ δ k := by
          dsimp [δ]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hk.1) (by positivity [h1e_pos]))
            (by positivity)
        have hexp_le : Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) ≤
            Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_right (neg_le_neg hδ1k) (Nat.cast_nonneg _)
        have hden_ge : δ 1 / 2 ≤ 1 - Real.exp (-δ k) := by
          have hexp_k_le : Real.exp (-δ k) ≤ Real.exp (-δ 1) :=
            Real.exp_le_exp.mpr (neg_le_neg hδ1k)
          linarith only [h1e_ge, hexp_k_le]
        have hnum_le :
            ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) ≤
              ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        have hden_le : (δ 1 / 2) ^ 3 ≤ (1 - Real.exp (-δ k)) ^ 3 :=
          pow_le_pow_left₀ (half_pos hδ1_pos).le hden_ge 3
        have hsub_nn : 0 ≤ (1 - Real.exp (-δ k)) ^ 3 :=
          pow_nonneg (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδk_pos)).le) 3
        exact (div_le_div_of_nonneg_right hnum_le hsub_nn).trans
          (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            (pow_pos (half_pos hδ1_pos) 3) hden_le)
      have hsum_le :
          (∑ k ∈ Finset.Icc 1 M,
              ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) /
                (1 - Real.exp (-δ k)) ^ 3) ≤
            (M : ℝ) * (((T + 3 : ℕ) : ℝ) ^ 2 *
              Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) / (δ 1 / 2) ^ 3) := by
        have h1 := Finset.sum_le_sum h_each
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        exact h1
      have hM_le : (M : ℝ) ≤ (n : ℝ) := by
        have hM_le1 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        exact hM_le1.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans_eq
          (Real.rpow_one (n : ℝ)))
      have hT3_le : ((T + 3 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hT_le : (T : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
        have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
          linarith only [this, hT_le]
        push_cast
        linarith only [hT_le, h2_le]
      have h_pow_comb : (M : ℝ) * ((T + 3 : ℕ) : ℝ) ^ 2 / (δ 1 / 2) ^ 3 ≤
          C_tail * (n : ℝ) ^ (3 : ℝ) := by
        have hT3_sq : ((T + 3 : ℕ) : ℝ) ^ 2 ≤ 9 * (n : ℝ) := by
          calc ((T + 3 : ℕ) : ℝ) ^ 2 ≤ (3 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hT3_le 2
            _ = 9 * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = 9 * (n : ℝ) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
                norm_num
        have hδ1_eq : (δ 1 / 2)⁻¹ = (3 / ((1 - ε) * c)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
          dsimp [δ]
          rw [Nat.cast_one, mul_one]
          have hne_c : c ≠ 0 := hc_pos.ne'
          have hne_e : 1 - ε ≠ 0 := h1e_pos.ne'
          have hne_nr : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp
        have hnr3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
          norm_num
        have h_den_inv : ((δ 1 / 2) ^ 3)⁻¹ = (3 / ((1 - ε) * c)) ^ 3 * (n : ℝ) := by
          rw [← inv_pow, hδ1_eq, mul_pow, hnr3]
        rw [div_eq_mul_inv, h_den_inv]
        calc (M : ℝ) * ((T + 3 : ℕ) : ℝ) ^ 2 * ((3 / ((1 - ε) * c)) ^ 3 * (n : ℝ))
            ≤ (n : ℝ) * (9 * (n : ℝ)) * ((3 / ((1 - ε) * c)) ^ 3 * (n : ℝ)) := by
              gcongr
          _ = C_tail * (n : ℝ) ^ (3 : ℝ) := by
              dsimp [C_tail]
              have hcube : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by
                norm_cast
                ring
              rw [hcube]
              ring
      have hexp_t_le :
          Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) ≤
            Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hT1_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
          push_cast
          linarith only [hT_half]
        have hmul_rpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) =
            (n : ℝ) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          norm_num
        have hδ1_T : ((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ δ 1 * ((T + 1 : ℕ) : ℝ) := by
          have h1 : δ 1 = ((1 - ε) * 2 * c / 3) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
            dsimp [δ]
            rw [Nat.cast_one, mul_one, Real.rpow_neg hn_pos.le]
            ring
          rw [h1]
          calc (((1 - ε) * 2 * c / 3) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * ((T + 1 : ℕ) : ℝ)
              ≥ (((1 - ε) * 2 * c / 3) * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
                  ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hT1_ge (by positivity [h1e_pos])
            _ = ((1 - ε) * c / 3) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = ((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ) := by rw [hmul_rpow]
        linarith only [hδ1_T]
      have h_mul_part : (M : ℝ) * (((T + 3 : ℕ) : ℝ) ^ 2 *
            Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) / (δ 1 / 2) ^ 3) =
          ((M : ℝ) * ((T + 3 : ℕ) : ℝ) ^ 2 / (δ 1 / 2) ^ 3) *
            Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) := by ring
      calc (∑ k ∈ Finset.Icc 1 M,
              ((T + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-δ k * ((T + 1 : ℕ) : ℝ)) /
                (1 - Real.exp (-δ k)) ^ 3)
          ≤ (M : ℝ) * ((T + 3 : ℕ) : ℝ) ^ 2 / (δ 1 / 2) ^ 3 *
              Real.exp (-δ 1 * ((T + 1 : ℕ) : ℝ)) := hsum_le.trans_eq h_mul_part
        _ ≤ (C_tail * (n : ℝ) ^ (3 : ℝ)) *
              Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)) :=
            mul_le_mul h_pow_comb hexp_t_le (Real.exp_pos _).le (by positivity [h1e_pos])
        _ = C_tail * (n : ℝ) ^ (3 : ℝ) *
              Real.exp (-((1 - ε) * c / 3) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
        _ ≤ (ε / 4) * (n : ℝ) := htail_t_bd
    linarith only [hsum_per_k, h_main_sum, h_tail_sum]
  -- Bound the Taylor error sum by (ε / 4) * n
  have h_taylor_sum :
      (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
          C_e * (k : ℝ) ^ 2 * ((t : ℝ) ^ 4 * Real.exp (-δ k * (t : ℝ)))) ≤ (ε / 4) * (n : ℝ) := by
    have h_per_k : ∀ k ∈ Finset.Icc 1 M,
        (∑ t ∈ Finset.Icc 1 T, C_e * (k : ℝ) ^ 2 * ((t : ℝ) ^ 4 * Real.exp (-δ k * (t : ℝ)))) ≤
          C_e * (k : ℝ) ^ 2 * (24 / (δ k / 2) ^ 5) := by
      intro k hk
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_e_nn (sq_nonneg _))
      obtain ⟨hδ0, hδ_min⟩ := hδ_bounds k hk
      exact plane_lower_taylor_per_k hδ0 (hδ_min.trans (min_le_left _ _)) T
    calc (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
            C_e * (k : ℝ) ^ 2 * ((t : ℝ) ^ 4 * Real.exp (-δ k * (t : ℝ))))
        ≤ ∑ k ∈ Finset.Icc 1 M, C_e * (k : ℝ) ^ 2 * (24 / (δ k / 2) ^ 5) :=
          Finset.sum_le_sum h_per_k
      _ = 768 * ((1 - ε) * c * (4 / 9 : ℝ)) * (3 / (2 * (1 - ε) * c)) ^ 5 * (n : ℝ) ^ (1 / 3 : ℝ) *
            ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk.1)
          have hne_c : c ≠ 0 := hc_pos.ne'
          have hne_e : 1 - ε ≠ 0 := h1e_pos.ne'
          have hne_nr : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have hr_comb : (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 5 =
              (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
            congr 1
            norm_num
          dsimp [C_e, δ]
          calc (1 - ε) * c * (4 / 9) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * (k : ℝ) ^ 2 *
                  (24 / (((1 - ε) * 2 * c * (k : ℝ) / (3 * (n : ℝ) ^ (1 / 3 : ℝ))) / 2) ^ 5)
              = 768 * ((1 - ε) * c * (4 / 9 : ℝ)) * (3 / (2 * (1 - ε) * c)) ^ 5 *
                  ((n : ℝ) ^ (-(4 / 3 : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 5) *
                  ((1 : ℝ) / (k : ℝ) ^ 3) := by
                field_simp
                ring
            _ = 768 * ((1 - ε) * c * (4 / 9 : ℝ)) * (3 / (2 * (1 - ε) * c)) ^ 5 *
                  (n : ℝ) ^ (1 / 3 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 3) := by rw [hr_comb]
      _ ≤ 768 * ((1 - ε) * c * (4 / 9 : ℝ)) * (3 / (2 * (1 - ε) * c)) ^ 5 * (n : ℝ) ^ (1 / 3 : ℝ) *
            (riemannZeta 3).re :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_cube_le_zeta_three M) (by positivity [h1e_pos])
      _ = C_taylor * (n : ℝ) ^ (1 / 3 : ℝ) := by dsimp [C_taylor]; ring
      _ ≤ (ε / 4) * (n : ℝ) := htaylor_bd
  have hcomb : (n : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
        (t : ℝ) ^ 2 * Real.exp (-δ k * (t : ℝ)) * (1 - C_e * ((t : ℝ) * (k : ℝ)) ^ 2) := by
    rw [hsplit_sum]
    have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε0.le hn_pos.le
    linarith only [h_main_ge, h_taylor_sum, hεn]
  refine (hcomb.trans hexp_taylor).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [δ, C_e, c]
  simp only [neg_mul]

/-- **Inductive lower bound for plane partitions** (Theorem `\label{thm:plane_partitions}`, lower
half): for every $\varepsilon > 0$, there exists $K > 0$ such that for all $n \in \mathbb{N}$,
$K^{-1} \exp\bigl((1 - \varepsilon)(27\zeta(3)/4)^{1/3} n^{2/3}\bigr) \le \mathrm{PL}(n)$. -/
theorem exists_le_planePartitionCount {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (1 / K) * Real.exp ((1 - ε) * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        (planePartitionCount n : ℝ) := by
  let ε' : ℝ := min ε (1 / 5)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 5 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have h1e'_nn : 0 ≤ 1 - ε' := by linarith only [hε'1]
  obtain ⟨n₀, hn₀100, hstep⟩ := plane_lower_step_bound hε'0 hε'1
  let K : ℝ := Real.exp ((1 - ε') * planePartitionConst * (n₀ : ℝ) ^ (2 / 3 : ℝ))
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  have h_le_eps' :
      (1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        (planePartitionCount n : ℝ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn_lt : n ≤ n₀
      · have hpl : (1 : ℝ) ≤ (planePartitionCount n : ℝ) := by
          exact_mod_cast one_le_planePartitionCount n
        have hexp_le :
            Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ K := by
          refine Real.exp_le_exp.mpr ?_
          have hn_real : (n : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn_lt
          have hpow : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n₀ : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real (by norm_num)
          exact mul_le_mul_of_nonneg_left hpow
            (mul_nonneg h1e'_nn planePartitionConst_pos.le)
        calc (1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))
            ≤ (1 / K) * K := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 1 := one_div_mul_cancel hK_pos.ne'
          _ ≤ (planePartitionCount n : ℝ) := hpl
      · push Not at hn_lt
        have hn_pos : 0 < n := by omega
        have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        obtain ⟨hM2, hT2, hMT_half, hsum_ge⟩ := hstep n hn_lt.le
        let M : ℕ := Nat.floor ((n : ℝ) ^ (1 / 6 : ℝ))
        let T : ℕ := Nat.floor ((n : ℝ) ^ (1 / 2 : ℝ))
        have hrec : (n : ℝ) * (planePartitionCount n : ℝ) =
            ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
              (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) := by
          exact_mod_cast planePartitionCount_recursion hn_pos
        have hsub_sum' :
            (∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
                (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ)) ≤
              (n : ℝ) * (planePartitionCount n : ℝ) := by
          rw [Finset.sum_comm, hrec]
          have hT_le_n : T ≤ n := by
            have h1 : (T : ℝ) ≤ (n : ℝ) := by
              have hfl := Nat.floor_le (Real.rpow_nonneg hn_real_pos.le (1 / 2 : ℝ))
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
              exact hfl.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans_eq
                (Real.rpow_one (n : ℝ)))
            exact_mod_cast h1
          have h_outer :
              (∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 M,
                  (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ)) ≤
                ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 (n / t),
                  (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) := by
            refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at ht hk ⊢
              refine ⟨hk.1, (Nat.le_div_iff_mul_le ht.1).mpr ?_⟩
              have htk : (t : ℝ) * (k : ℝ) ≤ (n : ℝ) / 2 := by
                calc (t : ℝ) * (k : ℝ) ≤ (T : ℝ) * (M : ℝ) := by gcongr; exacts [ht.2, hk.2]
                  _ = (M : ℝ) * (T : ℝ) := mul_comm _ _
                  _ ≤ (n : ℝ) / 2 := hMT_half
              have hle_n : (t * k : ℕ) ≤ n := by
                exact_mod_cast
                  show (t : ℝ) * (k : ℝ) ≤ (n : ℝ) by linarith only [htk, hn_real_pos]
              rwa [Nat.mul_comm]
            · intro k _ _
              exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
          refine h_outer.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
          · intro t ht; rw [Finset.mem_Icc] at ht ⊢; exact ⟨ht.1, ht.2.trans hT_le_n⟩
          · intro t _ _
            exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have h_ih_lower :
            ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) *
                ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
                  (t : ℝ) ^ 2 *
                    Real.exp (-((1 - ε') * 2 * planePartitionConst * (k : ℝ) /
                      (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
                    Real.exp (-((1 - ε') * planePartitionConst *
                      (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2)) ≤
              ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
                (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_Icc] at hk ht
          have htk_pos : 0 < t * k := Nat.mul_pos ht.1 hk.1
          have htk_real_le : ((t * k : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            push_cast
            calc (t : ℝ) * (k : ℝ) ≤ (T : ℝ) * (M : ℝ) := by gcongr; exacts [ht.2, hk.2]
              _ = (M : ℝ) * (T : ℝ) := mul_comm _ _
              _ ≤ (n : ℝ) / 2 := hMT_half
          have htk_le : t * k ≤ n := by
            have h1 : (t : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
              rw [← Nat.cast_mul]
              linarith only [htk_real_le, hn_real_pos]
            exact_mod_cast h1
          have h_ih := ih (n - t * k) (Nat.sub_lt hn_pos htk_pos)
          have htay := rpow_sub_ge_taylor (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hn_real_pos
            (by positivity : (0 : ℝ) ≤ (t * k : ℕ)) htk_real_le
          have hcast_sub : ((n - t * k : ℕ) : ℝ) = (n : ℝ) - ((t * k : ℕ) : ℝ) :=
            Nat.cast_sub htk_le
          have hpow1 : (n : ℝ) ^ ((2 / 3 : ℝ) - 1) = ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hn_real_pos.le]
          have hpow2 : (n : ℝ) ^ ((2 / 3 : ℝ) - 2) = (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
            congr 1; norm_num
          have hcoeff_tay : 2 * (2 / 3 : ℝ) * (1 - 2 / 3 : ℝ) = 4 / 9 := by norm_num
          have hexp_ge :
              Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
                  (Real.exp (-((1 - ε') * 2 * planePartitionConst * (k : ℝ) /
                    (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
                  Real.exp (-((1 - ε') * planePartitionConst *
                    (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2))) ≤
                Real.exp ((1 - ε') * planePartitionConst *
                  ((n - t * k : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [hcast_sub]
            have hmul := mul_le_mul_of_nonneg_left htay
              (mul_nonneg h1e'_nn planePartitionConst_pos.le)
            rw [hpow1, hpow2, hcoeff_tay] at hmul
            refine hmul.trans_eq' ?_
            push_cast
            ring
          calc ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) *
                  ((t : ℝ) ^ 2 *
                    Real.exp (-((1 - ε') * 2 * planePartitionConst * (k : ℝ) /
                      (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
                    Real.exp (-((1 - ε') * planePartitionConst *
                      (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2)))
              = (t : ℝ) ^ 2 * ((1 / K) *
                  (Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) *
                    (Real.exp (-((1 - ε') * 2 * planePartitionConst * (k : ℝ) /
                      (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
                    Real.exp (-((1 - ε') * planePartitionConst * (4 / 9 : ℝ) *
                      (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2))))) := by
                ring
            _ ≤ (t : ℝ) ^ 2 * ((1 / K) *
                  Real.exp ((1 - ε') * planePartitionConst *
                    ((n - t * k : ℕ) : ℝ) ^ (2 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
                  (sq_nonneg _)
            _ ≤ (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) :=
                mul_le_mul_of_nonneg_left h_ih (sq_nonneg _)
        have h_mul_n :
            (n : ℝ) *
                ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) ≤
              (n : ℝ) * (planePartitionCount n : ℝ) := by
          calc (n : ℝ) *
                  ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)))
              = ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) *
                  (n : ℝ) := by ring
            _ ≤ ((1 / K) * Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) *
                  ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
                    (t : ℝ) ^ 2 *
                      Real.exp (-((1 - ε') * 2 * planePartitionConst * (k : ℝ) /
                        (3 * (n : ℝ) ^ (1 / 3 : ℝ))) * (t : ℝ)) *
                      Real.exp (-((1 - ε') * planePartitionConst *
                        (4 / 9 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) * ((t : ℝ) * (k : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum_ge (by positivity)
            _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 T,
                  (t : ℝ) ^ 2 * (planePartitionCount (n - t * k) : ℝ) := h_ih_lower
            _ ≤ (n : ℝ) * (planePartitionCount n : ℝ) := hsub_sum'
        exact le_of_mul_le_mul_left h_mul_n hn_real_pos
  have hexp_eps :
      Real.exp ((1 - ε) * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        Real.exp ((1 - ε') * planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ) :=
      mul_nonneg planePartitionConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    nlinarith only [hnn, hε'_le]
  exact (mul_le_mul_of_nonneg_left hexp_eps (by positivity)).trans h_le_eps'

/-- **Plane partition asymptotic**:
$\log \mathrm{PL}(n) \sim \left(\frac{27\,\zeta(3)}{4}\right)^{1/3} n^{2/3}$ as $n \to \infty$. -/
theorem log_planePartitionCount_isEquivalent :
    (fun n : ℕ ↦ Real.log (planePartitionCount n)) ~[atTop]
      fun n : ℕ ↦ planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hc_pos : 0 < planePartitionConst := planePartitionConst_pos
  have hne : ∀ᶠ n : ℕ in atTop, planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)).ne'
  rw [isEquivalent_iff_tendsto_one hne, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K, hK_pos, hK⟩ := exists_le_planePartitionCount hδ
  have h_pow_tend :
      Tendsto (fun n : ℕ ↦ planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
  have h_logK_tend : Tendsto (fun n : ℕ ↦ |Real.log K| /
      (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_pow_tend
  filter_upwards [eventually_ge_atTop 1,
    h_logK_tend.eventually (Iio_mem_nhds hδ)] with n hn hsmall
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
  have hpl_pos : (0 : ℝ) < (planePartitionCount n : ℝ) := by
    exact_mod_cast one_le_planePartitionCount n
  have hup := Real.log_le_log hpl_pos (planePartitionCount_le_exp n)
  rw [Real.log_exp] at hup
  have hlo := Real.log_le_log (by positivity) (hK n)
  rw [Real.log_mul (one_div_pos.mpr hK_pos).ne' (Real.exp_pos _).ne', one_div,
    Real.log_inv, Real.log_exp] at hlo
  have hdiv_up : Real.log (planePartitionCount n) / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
      1 := (div_le_one hden_pos).mpr hup
  have hdiv_lo : (1 - δ) - |Real.log K| / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
      Real.log (planePartitionCount n) / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have hrew1 : (-Real.log K + (1 - δ) * (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) /
        (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) =
        (1 - δ) - Real.log K / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      field_simp [hden_pos.ne']
      ring
    have hle_abs : Real.log K ≤ |Real.log K| := le_abs_self _
    have h2 : (1 - δ) - |Real.log K| / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) ≤
        (1 - δ) - Real.log K / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      gcongr
    have h3 : (-Real.log K + (1 - δ) * (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) ≤
        Real.log (planePartitionCount n) := by
      linarith only [hlo]
    calc (1 - δ) - |Real.log K| / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))
        ≤ (1 - δ) - Real.log K / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := h2
      _ = (-Real.log K + (1 - δ) * (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ))) /
            (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) := hrew1.symm
      _ ≤ Real.log (planePartitionCount n) / (planePartitionConst * (n : ℝ) ^ (2 / 3 : ℝ)) :=
          div_le_div_of_nonneg_right h3 hden_pos.le
  rw [Real.dist_eq, abs_lt]
  have hsm' := mem_Iio.mp hsmall
  have hδ_eq : δ = ε / 2 := rfl
  dsimp only [Pi.div_apply]
  constructor <;> linarith only [hdiv_up, hdiv_lo, hsm', hδ_eq]

end Papers.arxiv_2606_06068
