module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_21645.Defs
public import Papers.arxiv_2609_21645.FixedPointTransform
public import Papers.arxiv_2609_21645.JacobiTrudiLaplace
public import Papers.arxiv_2609_21645.JtCoeffRatioBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# An Optimization Bound for Character Ratios on Odd-Fixed-Point Partitions

Formalizes Subsection 3.2 (*An Optimization Bound*) of *Even-Intersecting Families of
Permutations* (`arXiv:2609.21645`): normalization `weightSumZ` ($Z_a$), `oddPartitionProb`
($\pi_a$), expectation `dualNegExpectation` ($q_\lambda$), dual averaging
(`le_max_dualNegExpectation`), lower bound $Z_a \ge \frac{1}{4} e^{\sqrt{n} - 1}$
(`weightSumZ_ge_quarter_exp_scaleY`), first-row cutoff `firstRowLen_lt_of_dualNegExpectation_pos`,
and dual optimization bounds `dual_opt_bound_even` and `dual_opt_bound_little_o`.

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):
* Eqs. `eq:z_upper_exprssn`, `eq:Fourier-coefficient` (L1018--1064):
  `weightSumZ`, `oddPartitionProb`, `dualNegExpectation`, `le_max_dualNegExpectation`.
* Claim `claim:Z_a Lower Bound` (L1066--1080): `weightSumZ_ge_quarter_exp_scaleY`.
* Claim `claim:bound on lambda_1` (L1083--1152): `firstRowLen_lt_of_dualNegExpectation_pos`.
* Theorem `thm:z_upper_bound` (L995--1016, L1155--1160):
  `dual_opt_bound_even`, `dual_opt_bound_little_o`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti
open scoped Nat

/-! ### Part 1: Normalization, Expectation Formula, and Dual Averaging -/

section Averaging

/-- Normalization constant `Z_a = ∑_{ρ ∈ 𝒪_n} (√n)^{m_1(ρ)} / z_ρ` for `a = √n`. -/
noncomputable def weightSumZ (n : ℕ) : ℝ :=
  ∑ ρ ∈ oddFixedPartitions n, (Real.sqrt n) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ)

/-- Definitional unfolding of `weightSumZ`. -/
theorem weightSumZ_def (n : ℕ) : weightSumZ n =
    ∑ ρ ∈ oddFixedPartitions n, (Real.sqrt n) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ) := (rfl)

/-- Probability distribution `π_a(ρ) = (√n)^{m_1(ρ)} / (z_ρ Z_a)` on `𝒪_n`. -/
noncomputable def oddPartitionProb (n : ℕ) (ρ : n.Partition) : ℝ :=
  (Real.sqrt n) ^ partMultiplicity ρ 1 / ((zPart ρ : ℝ) * weightSumZ n)

/-- Definitional unfolding of `oddPartitionProb`. -/
theorem oddPartitionProb_def (n : ℕ) (ρ : n.Partition) : oddPartitionProb n ρ =
    (Real.sqrt n) ^ partMultiplicity ρ 1 / ((zPart ρ : ℝ) * weightSumZ n) := (rfl)

/-- Negated expectation `q_λ = - E_{π_a}[χ^λ / f^λ] = (Φ_λ(-√n) - Φ_λ(√n)) / (2 Z_a f^λ)`. -/
noncomputable def dualNegExpectation (n : ℕ) (lam : n.Partition) : ℝ :=
  (fixedPointTransform lam (-Real.sqrt n) - fixedPointTransform lam (Real.sqrt n)) /
    (2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ))

/-- Definitional unfolding of `dualNegExpectation`. -/
theorem dualNegExpectation_def (n : ℕ) (lam : n.Partition) : dualNegExpectation n lam =
    (fixedPointTransform lam (-Real.sqrt n) - fixedPointTransform lam (Real.sqrt n)) /
      (2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := (rfl)

/-- Antisymmetric combination over `𝒪_n`:
`2 * ∑_{ρ ∈ 𝒪_n} (a^{m_1(ρ)} / z_ρ) χ^λ(ρ) = Φ_λ(a) - Φ_λ(-a)`. -/
theorem sum_oddFixedPartitions_fixedPoint_mul_char {n : ℕ} (lam : n.Partition) (a : ℝ) :
    2 * ∑ ρ ∈ oddFixedPartitions n,
        a ^ partMultiplicity ρ 1 / (zPart ρ : ℝ) * (spechtCharValue lam ρ : ℝ) =
      fixedPointTransform lam a - fixedPointTransform lam (-a) := by
  classical
  rw [fixedPointTransform_def, fixedPointTransform_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ oddFixedPartitions n)]
  have hfilter : Finset.univ.filter (fun ρ : n.Partition ↦ ρ ∈ oddFixedPartitions n) =
      oddFixedPartitions n := by ext ρ; simp
  have heven : ∑ ρ ∈ Finset.univ.filter (fun ρ : n.Partition ↦ ρ ∉ oddFixedPartitions n),
      (a ^ partMultiplicity ρ 1 / (zPart ρ : ℝ) * (spechtCharValue lam ρ : ℝ) -
        (-a) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ) * (spechtCharValue lam ρ : ℝ)) = 0 :=
    Finset.sum_eq_zero fun ρ hρ ↦ by
      have hev := Nat.not_odd_iff_even.mp
        (mem_oddFixedPartitions_iff.not.mp (Finset.mem_filter.mp hρ).2)
      rw [hev.neg_pow, sub_self]
  rw [hfilter, heven, add_zero]
  exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [(mem_oddFixedPartitions_iff.mp hρ).neg_pow]; ring

/-- `2 * Z_a = Φ_{(n)}(√n) - Φ_{(n)}(-√n)`. -/
theorem weightSumZ_eq_fixedPointTransform_diff (n : ℕ) :
    2 * weightSumZ n =
      fixedPointTransform (Nat.Partition.indiscrete n) (Real.sqrt n) -
        fixedPointTransform (Nat.Partition.indiscrete n) (-Real.sqrt n) := by
  rw [weightSumZ_def, ← sum_oddFixedPartitions_fixedPoint_mul_char (Nat.Partition.indiscrete n)]
  congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [spechtCharValue_indiscrete, Int.cast_one, mul_one]

/-- `2 * Z_a = E_n(Y) - E_n(-X)`. -/
theorem weightSumZ_eq_truncExp_diff (n : ℕ) :
    2 * weightSumZ n = truncExp (n : ℤ) (scaleY n) - truncExp (n : ℤ) (-scaleX n) := by
  rw [weightSumZ_eq_fixedPointTransform_diff, fixedPointTransform_indiscrete_apply,
    fixedPointTransform_indiscrete_apply, scaleY_def, scaleX_def]
  congr 2; ring

/-- Nonnegativity of `weightSumZ`. -/
theorem weightSumZ_nonneg (n : ℕ) : 0 ≤ weightSumZ n :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Nat.cast_nonneg _)

/-- Positivity of `weightSumZ` for `3 ≤ n`. -/
theorem weightSumZ_pos {n : ℕ} (hn : 3 ≤ n) : 0 < weightSumZ n := by
  obtain ⟨ρ₀, hρ₀⟩ := oddFixedPartitions_nonempty_of_three_le hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hterm : 0 < (Real.sqrt n) ^ partMultiplicity ρ₀ 1 / (zPart ρ₀ : ℝ) :=
    div_pos (pow_pos hsqrt _) (Nat.cast_pos.mpr (zPart_pos ρ₀))
  refine hterm.trans_le ?_; rw [weightSumZ_def]
  exact Finset.single_le_sum (f := fun ρ : n.Partition ↦
    (Real.sqrt n) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ))
    (fun _ _ ↦ div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Nat.cast_nonneg _)) hρ₀

/-- Nonnegativity of `oddPartitionProb`. -/
theorem oddPartitionProb_nonneg (n : ℕ) (ρ : n.Partition) : 0 ≤ oddPartitionProb n ρ := by
  rw [oddPartitionProb_def]
  exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) (weightSumZ_nonneg n))

/-- The weights `oddPartitionProb n ρ` sum to `1` over `𝒪_n` for `3 ≤ n`. -/
theorem sum_oddPartitionProb_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ∑ ρ ∈ oddFixedPartitions n, oddPartitionProb n ρ = 1 := by
  have hZ : weightSumZ n ≠ 0 := (weightSumZ_pos hn).ne'
  calc ∑ ρ ∈ oddFixedPartitions n, oddPartitionProb n ρ
      = (∑ ρ ∈ oddFixedPartitions n,
          (Real.sqrt n) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ)) / weightSumZ n := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ρ _ ↦ by rw [oddPartitionProb_def, div_div, mul_comm]
    _ = weightSumZ n / weightSumZ n := by rw [weightSumZ_def]
    _ = 1 := div_self hZ

/-- Character expectation identity (`eq:Fourier-coefficient`):
`- E_{π_a}[χ^λ / f^λ] = q_λ`. -/
theorem sum_oddPartitionProb_mul_charRatio {n : ℕ} (hn : 3 ≤ n) (lam : n.Partition) :
    -∑ ρ ∈ oddFixedPartitions n, oddPartitionProb n ρ *
        ((spechtCharValue lam ρ : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) =
      dualNegExpectation n lam := by
  have hZ : 0 < weightSumZ n := weightSumZ_pos hn
  have hf : (0 : ℝ) < (standardCount (YoungDiagram.ofPartition lam) : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos _)
  rw [dualNegExpectation_def, eq_div_iff (by positivity)]
  have h2 := sum_oddFixedPartitions_fixedPoint_mul_char lam (Real.sqrt n)
  have hsum : (-∑ ρ ∈ oddFixedPartitions n, oddPartitionProb n ρ *
        ((spechtCharValue lam ρ : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ))) *
      (2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ)) =
      -(2 * ∑ ρ ∈ oddFixedPartitions n, (Real.sqrt n) ^ partMultiplicity ρ 1 /
        (zPart ρ : ℝ) * (spechtCharValue lam ρ : ℝ)) := by
    rw [neg_mul, Finset.sum_mul, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hz : (zPart ρ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (zPart_pos ρ)).ne'
    rw [oddPartitionProb_def]; field_simp [hz, hZ.ne', hf.ne']
  linarith

/-- Dual averaging bound (`eq:z_upper_exprssn`): if `z` is bounded above by the negated
`x`-weighted character ratio for every `ρ ∈ 𝒪_n`, then `z ≤ q_λ` for some `λ ≠ (n)`. -/
theorem le_max_dualNegExpectation {n : ℕ} (hn : 3 ≤ n) {x : n.Partition → ℝ} {z : ℝ}
    (hx_nn : ∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam)
    (hx_sum : (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1)
    (hz : ∀ rho ∈ oddFixedPartitions n,
      z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
        x lam * (spechtCharValue lam rho : ℝ) /
          (standardCount (YoungDiagram.ofPartition lam) : ℝ)) :
    ∃ lam : n.Partition, lam ≠ Nat.Partition.indiscrete n ∧ z ≤ dualNegExpectation n lam := by
  let S : Finset n.Partition := Finset.univ.filter (· ≠ Nat.Partition.indiscrete n)
  have havg : z ≤ ∑ lam ∈ S, x lam * dualNegExpectation n lam := calc
    z = ∑ rho ∈ oddFixedPartitions n, oddPartitionProb n rho * z := by
          rw [← Finset.sum_mul, sum_oddPartitionProb_eq_one hn, one_mul]
    _ ≤ ∑ rho ∈ oddFixedPartitions n, oddPartitionProb n rho *
          (-∑ lam ∈ S, x lam * (spechtCharValue lam rho : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ)) :=
        Finset.sum_le_sum fun rho hrho ↦
          mul_le_mul_of_nonneg_left (hz rho hrho) (oddPartitionProb_nonneg n rho)
    _ = ∑ lam ∈ S, x lam * (-∑ rho ∈ oddFixedPartitions n, oddPartitionProb n rho *
          ((spechtCharValue lam rho : ℝ) /
            (standardCount (YoungDiagram.ofPartition lam) : ℝ))) := by
        simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
        rw [Finset.sum_comm (s := oddFixedPartitions n) (t := S)]; congr 1
        refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun rho _ ↦ ?_; ring
    _ = ∑ lam ∈ S, x lam * dualNegExpectation n lam :=
        Finset.sum_congr rfl fun lam _ ↦ by rw [sum_oddPartitionProb_mul_charRatio hn lam]
  by_contra hnone; push Not at hnone
  have hlt : ∀ lam ∈ S, dualNegExpectation n lam < z :=
    fun lam hlam ↦ hnone lam (Finset.mem_filter.mp hlam).2
  have hpos_ex : ∃ lam₀ ∈ S, 0 < x lam₀ := by
    by_contra hno; push Not at hno
    exact one_ne_zero (hx_sum.symm.trans (Finset.sum_eq_zero fun lam hlam ↦
      le_antisymm (hno lam hlam) (hx_nn lam (Finset.mem_filter.mp hlam).2)))
  obtain ⟨lam₀, hlam₀, hx0_pos⟩ := hpos_ex
  have hsum_lt := Finset.sum_lt_sum (fun lam hlam ↦ mul_le_mul_of_nonneg_left (hlt lam hlam).le
      (hx_nn lam (Finset.mem_filter.mp hlam).2))
    ⟨lam₀, hlam₀, mul_lt_mul_of_pos_left (hlt lam₀ hlam₀) hx0_pos⟩
  rw [← Finset.sum_mul, hx_sum, one_mul] at hsum_lt; linarith

end Averaging

/-! ### Part 2: Lower Bound on `Z_a` (`claim:Z_a Lower Bound`) -/

section WeightSumLowerBound

private theorem four_mul_scaleX_le_self {n : ℕ} (hn : 24 ≤ n) : 4 * scaleX n ≤ (n : ℝ) := by
  have hnR : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : Real.sqrt n ≤ ((n : ℝ) - 4) / 4 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [scaleX_def]; linarith

/-- Lower bound `Z_a ≥ (1/4) e^{a - 1}` for all sufficiently large `n` (`claim:Z_a Lower Bound`).
-/
theorem weightSumZ_ge_quarter_exp_scaleY :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, (1 / 4 : ℝ) * Real.exp (scaleY n) ≤ weightSumZ n := by
  obtain ⟨N, hN⟩ := truncExp_scaleY_and_neg_scaleX_tendsto_one (1 / 4) (by norm_num)
  refine ⟨max 24 N, by omega, fun n hn ↦ ?_⟩
  obtain ⟨hY_err, hX_err⟩ := hN n ((le_max_right 24 N).trans hn) n
    (four_mul_scaleX_le_self ((le_max_left 24 N).trans hn))
  have hY_lo : (3 / 4 : ℝ) * Real.exp (scaleY n) ≤ truncExp (n : ℤ) (scaleY n) :=
    ((lt_div_iff₀ (Real.exp_pos _)).mp (by linarith [(abs_sub_lt_iff.mp hY_err).2])).le
  have hX_hi : truncExp (n : ℤ) (-scaleX n) ≤ (5 / 4 : ℝ) * Real.exp (-scaleX n) :=
    ((div_lt_iff₀ (Real.exp_pos _)).mp (by linarith [(abs_sub_lt_iff.mp hX_err).1])).le
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
    exact_mod_cast (by have := (le_max_left 24 N).trans hn; omega : 16 ≤ n)
  have hexp5 : (5 : ℝ) ≤ Real.exp (scaleX n) * Real.exp (scaleY n) := by
    rw [← Real.exp_add]
    exact (by linarith : (5 : ℝ) ≤ 4 + 1).trans ((Real.add_one_le_exp (4 : ℝ)).trans
      (Real.exp_le_exp.mpr (by rw [scaleX_def, scaleY_def]; linarith)))
  have hexp_cmp : (5 / 4 : ℝ) * Real.exp (-scaleX n) ≤ (1 / 4 : ℝ) * Real.exp (scaleY n) := by
    have h1 := mul_le_mul_of_nonneg_right hexp5 (Real.exp_pos (-scaleX n)).le
    rw [mul_assoc, mul_comm (Real.exp (scaleY n)), ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul] at h1; linarith
  linarith [weightSumZ_eq_truncExp_diff n]

end WeightSumLowerBound

/-! ### Part 3: Bound on the First Row Length (`claim:bound on lambda_1`) -/

section FirstRowBound

private theorem geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K M : ℕ) :
    ∑ h ∈ Finset.Icc K M, r ^ h ≤ r ^ K / (1 - r) := by
  by_cases hKM : M < K
  · rw [Finset.Icc_eq_empty (not_le.mpr hKM), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 K) (sub_pos.mpr hr1).le
  · have hIcc : ∑ h ∈ Finset.Icc K M, r ^ h = r ^ K * ∑ j ∈ Finset.range (M + 1 - K), r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun h _ ↦ h - K)
        (fun h hh ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
        (fun h₁ hh₁ h₂ hh₂ _ ↦ by
          have := (Finset.mem_Icc.mp hh₁).1; have := (Finset.mem_Icc.mp hh₂).1; omega)
        (fun j hj ↦ ⟨K + j, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        fun h hh ↦ by rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hh).1]
    have hgeom : ∑ j ∈ Finset.range (M + 1 - K), r ^ j ≤ 1 / (1 - r) := by
      have h := mul_geom_sum r (M + 1 - K); have hrp : 0 ≤ r ^ (M + 1 - K) := pow_nonneg hr0 _
      rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]; linarith
    rw [hIcc, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 K)

private theorem four_mul_sqrt_le_rpow_three_quarters {n : ℕ} (hn : 256 ≤ n) :
    4 * Real.sqrt n ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h256 : (256 : ℝ) ^ ((1 : ℝ) / 4) = 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hq : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := calc
    (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := h256.symm
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn)
      (by norm_num)
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 4 = (1 : ℝ) / 4 + 1 / 2 by norm_num, Real.rpow_add hn_pos]
  exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hn_pos.le _)

private theorem scaleX_le_two_sqrt {n : ℕ} (hn : 256 ≤ n) : scaleX n ≤ 2 * Real.sqrt n := by
  have : 16 ≤ Real.sqrt n := by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; norm_cast
  rw [scaleX_def]; linarith

private theorem truncExp_nonneg_of_nonneg {m : ℤ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ truncExp m t := by
  by_cases hm : 0 ≤ m
  · rw [truncExp_of_nonneg hm]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · rw [truncExp_of_neg (not_le.mp hm)]

private theorem abs_signed_mul_pow_mul {s : ℕ} {c t r : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    |(-1 : ℝ) ^ s * c * t * r| = c * t * |r| := by
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc, abs_of_nonneg ht]

private theorem exp_two_scaleX_mul_half_pow_le {n K : ℕ} (hn : 256 ≤ n)
    (hK : 8 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (K : ℝ)) :
    4 * Real.exp (2 * scaleX n) * (1 / 2 : ℝ) ^ K ≤ 1 / 16 := by
  have h4a := four_mul_sqrt_le_rpow_three_quarters hn
  have h2X_le : 2 * scaleX n ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have := scaleX_le_two_sqrt hn; linarith
  have hK_log2 : 4 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (K : ℝ) * Real.log 2 :=
    (by linarith : 4 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (K : ℝ) * (1 / 2 : ℝ)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg K))
  have hn34_ge : (64 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have : 16 ≤ Real.sqrt n := by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; norm_cast
    linarith
  have hhalf : (1 / 2 : ℝ) ^ K = Real.exp (-(K : ℝ) * Real.log 2) := by
    have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h12, ← Real.exp_nat_mul]; congr 1; ring
  have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
    have h64 : (64 : ℝ) ≤ Real.exp (6 : ℝ) := by
      rw [show (6 : ℝ) = (6 : ℕ) by norm_num, ← Real.exp_one_pow 6]
      exact (by norm_num : (64 : ℝ) = (2 : ℝ) ^ 6).trans_le
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6)
    rw [Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos 6) (by norm_num)).mpr h64
  rw [hhalf, mul_assoc, ← Real.exp_add]
  calc 4 * Real.exp (2 * scaleX n + -(K : ℝ) * Real.log 2) ≤ 4 * Real.exp (-6 : ℝ) := by
        gcongr; linarith
    _ ≤ 1 / 16 := by linarith

private theorem sum_S1_jtCoeff_mul_pow_le {n : ℕ} (hn : 256 ≤ n) (lam : n.Partition)
    (hge : 16 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (firstRowLen lam : ℝ)) {t : ℝ} (ht0 : 0 ≤ t)
    (htX : t ≤ scaleX n) :
    ∑ i ∈ (Finset.univ.erase ⟨0, rowCount_pos (by omega) lam⟩).filter
        (fun i ↦ 2 * jtDelta lam i ≤ firstRowLen lam),
      (jtCoeff lam i / jtCoeff lam ⟨0, rowCount_pos (by omega) lam⟩) * t ^ (jtDelta lam i) ≤
      1 / 15 := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let ℓ := firstRowLen lam; let i₀ : Fin (rowCount lam) := ⟨0, rowCount_pos hn_pos lam⟩
  let c₀ := jtCoeff lam i₀
  let S₁ := (Finset.univ.erase i₀).filter (fun i ↦ 2 * jtDelta lam i ≤ ℓ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hge
  have h8nt : 8 * (n : ℝ) * t / (ℓ : ℝ) ^ 2 ≤ 1 / 16 := by
    have hrpow_sq : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) * Real.sqrt n := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hnR_pos.le,
        show (3 : ℝ) / 4 * (2 : ℕ) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hnR_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hℓ_sq : 256 * ((n : ℝ) * Real.sqrt n) ≤ (ℓ : ℝ) ^ 2 :=
      (by rw [← hrpow_sq]; ring : 256 * ((n : ℝ) * Real.sqrt n) =
        (16 * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) hge 2)
    have : 8 * (n : ℝ) * t ≤ 16 * ((n : ℝ) * Real.sqrt n) := by
      have := scaleX_le_two_sqrt hn; nlinarith
    rw [div_le_iff₀ (pow_pos hℓ_pos 2)]; linarith
  calc ∑ i ∈ S₁, (jtCoeff lam i / c₀) * t ^ (jtDelta lam i)
      ≤ ∑ i ∈ S₁, (1 / 16 : ℝ) ^ (jtDelta lam i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_ge : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero
          fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h0)
        have hδ_half : (jtDelta lam i : ℝ) ≤ (ℓ : ℝ) / 2 := by
          have : (2 * jtDelta lam i : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
          linarith
        have hratio := jtCoeff_div_zero_le_of_jtDelta_le_half hn_pos lam i hi_ge
          (jtDelta_pos_of_pos hi_ge) hδ_half
        calc (jtCoeff lam i / c₀) * t ^ (jtDelta lam i)
            ≤ (8 * (n : ℝ) / (ℓ : ℝ) ^ 2) ^ (jtDelta lam i) * t ^ (jtDelta lam i) := by gcongr
          _ = (8 * (n : ℝ) * t / (ℓ : ℝ) ^ 2) ^ (jtDelta lam i) := by rw [← mul_pow]; ring_nf
          _ ≤ (1 / 16 : ℝ) ^ (jtDelta lam i) := pow_le_pow_left₀ (by positivity) h8nt _
    _ = ∑ h ∈ S₁.image (jtDelta lam), (1 / 16 : ℝ) ^ h :=
        (Finset.sum_image (fun a _ b _ hab ↦ (strictMono_jtDelta lam).injective hab)).symm
    _ ≤ ∑ h ∈ Finset.Icc 1 (ℓ / 2), (1 / 16 : ℝ) ^ h :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
          have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero
            fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h0)
          have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Icc.mpr ⟨jtDelta_pos_of_pos hi_pos, by omega⟩)
          fun _ _ _ ↦ by positivity
    _ ≤ (1 / 16 : ℝ) ^ 1 / (1 - 1 / 16 : ℝ) := geom_sum_Icc_le (by norm_num) (by norm_num) 1 _
    _ = 1 / 15 := by norm_num

private theorem sum_S2_jtCoeff_mul_scaleX_le {n : ℕ} (hn : 256 ≤ n) (lam : n.Partition)
    (hge : 16 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (firstRowLen lam : ℝ)) :
    ∑ i ∈ (Finset.univ.erase ⟨0, rowCount_pos (by omega) lam⟩).filter
        (fun i ↦ ¬ 2 * jtDelta lam i ≤ firstRowLen lam),
      (jtCoeff lam i / jtCoeff lam ⟨0, rowCount_pos (by omega) lam⟩) *
        (scaleX n) ^ (jtDelta lam i) ≤
      2 * (1 / 2 : ℝ) ^ (firstRowLen lam / 2 + 1) := by
  have hn_pos : 0 < n := by omega
  have hX_nn : 0 ≤ scaleX n := by rw [scaleX_def]; positivity
  let ℓ := firstRowLen lam; let i₀ : Fin (rowCount lam) := ⟨0, rowCount_pos hn_pos lam⟩
  let c₀ := jtCoeff lam i₀
  let S₂ := (Finset.univ.erase i₀).filter (fun i ↦ ¬ 2 * jtDelta lam i ≤ ℓ)
  let K := ℓ / 2 + 1; let M := jtBeta lam i₀
  calc ∑ i ∈ S₂, (jtCoeff lam i / c₀) * (scaleX n) ^ (jtDelta lam i)
      ≤ ∑ i ∈ S₂, (2 * scaleX n) ^ (jtDelta lam i) / ((jtDelta lam i).factorial : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_ge : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero
          fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (Fin.ext h0)
        have hratio := jtCoeff_div_zero_le_two_pow_div_factorial hn_pos lam i hi_ge
        calc (jtCoeff lam i / c₀) * (scaleX n) ^ (jtDelta lam i)
            ≤ ((2 : ℝ) ^ (jtDelta lam i) / ((jtDelta lam i).factorial : ℝ)) *
                (scaleX n) ^ (jtDelta lam i) := by gcongr
          _ = (2 * scaleX n) ^ (jtDelta lam i) / ((jtDelta lam i).factorial : ℝ) := by
              rw [mul_pow, div_mul_eq_mul_div]
    _ = ∑ h ∈ S₂.image (jtDelta lam), (2 * scaleX n) ^ h / (h.factorial : ℝ) :=
        (Finset.sum_image (f := fun h : ℕ ↦ (2 * scaleX n) ^ h / (h.factorial : ℝ))
          fun a _ b _ hab ↦ (strictMono_jtDelta lam).injective hab).symm
    _ ≤ ∑ h ∈ Finset.Icc K M, (2 * scaleX n) ^ h / (h.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh; have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Icc.mpr
            ⟨by dsimp only [K]; omega, by rw [jtDelta_def]; exact Nat.sub_le _ _⟩)
          fun _ _ _ ↦ by positivity
    _ ≤ ∑ h ∈ Finset.Icc K M, (1 / 2 : ℝ) ^ h := by
        refine Finset.sum_le_sum fun h hh ↦ ?_
        have hK_le : K ≤ h := (Finset.mem_Icc.mp hh).1
        have h_pos : 0 < h := by dsimp only [K] at hK_le; omega
        have hℓ_K : (ℓ : ℝ) / 2 ≤ (K : ℝ) := by
          have : (ℓ : ℝ) ≤ 2 * (K : ℝ) := by
            exact_mod_cast (by dsimp only [K]; omega : ℓ ≤ 2 * K)
          linarith
        have hh_ge : (K : ℝ) ≤ (h : ℝ) := by exact_mod_cast hK_le
        have h32a : 32 * Real.sqrt n ≤ (h : ℝ) := by
          linarith [four_mul_sqrt_le_rpow_three_quarters hn]
        have hratio : Real.exp 1 * (2 * scaleX n) / (h : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr h_pos)]
          have := scaleX_le_two_sqrt hn; have := Real.exp_one_lt_three
          nlinarith [Real.exp_pos 1]
        exact (pow_div_factorial_le_exp_mul_div_pow (by positivity) h_pos).trans
          (pow_le_pow_left₀ (by positivity) hratio h)
    _ ≤ (1 / 2 : ℝ) ^ K / (1 - 1 / 2 : ℝ) := geom_sum_Icc_le (by norm_num) (by norm_num) K M
    _ = 2 * (1 / 2 : ℝ) ^ K := by ring

/-- First-row cutoff (`claim:bound on lambda_1`): there exist `C₀ > 0` and `n₁ ≥ 3` such that
`0 < q_λ` implies `λ_1 < C₀ n^{3/4}` for all `n ≥ n₁`. -/
theorem firstRowLen_lt_of_dualNegExpectation_pos :
    ∃ (C₀ : ℝ) (n₁ : ℕ), 0 < C₀ ∧ 3 ≤ n₁ ∧
      ∀ n ≥ n₁, ∀ lam : n.Partition,
        0 < dualNegExpectation n lam → (firstRowLen lam : ℝ) < C₀ * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  obtain ⟨N, hN⟩ := truncExp_scaleY_and_neg_scaleX_tendsto_one (1 / 4) (by norm_num)
  refine ⟨16, max 256 N, by norm_num, by omega, fun n hn lam hq ↦ ?_⟩
  by_contra hge; push Not at hge
  have hn256 : 256 ≤ n := (le_max_left 256 N).trans hn
  have hnN : N ≤ n := (le_max_right 256 N).trans hn
  have hn_pos : 0 < n := by omega
  let ℓ := firstRowLen lam; let d := tailSum lam; let a := Real.sqrt n
  let X := scaleX n; let Y := scaleY n
  let i₀ : Fin (rowCount lam) := ⟨0, rowCount_pos hn_pos lam⟩; let c₀ := jtCoeff lam i₀
  have hc₀ : 0 < c₀ := jtCoeff_pos hn_pos lam i₀
  have ha16 : 16 ≤ a := by
    dsimp only [a]; rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; norm_cast
  have hY_pos : 0 < Y := by dsimp only [Y]; rw [scaleY_def]; linarith
  have hX_pos : 0 < X := by dsimp only [X]; rw [scaleX_def]; positivity
  have hXY_le : Y ≤ X := by dsimp only [X, Y]; rw [scaleX_def, scaleY_def]; linarith
  have h4X_le : 4 * X ≤ (ℓ : ℝ) / 2 := by
    have := scaleX_le_two_sqrt hn256; have := four_mul_sqrt_le_rpow_three_quarters hn256; linarith
  have h4a_le_unif : ∀ m : ℕ, (ℓ : ℝ) / 2 ≤ (m : ℝ) →
      (3 / 4 : ℝ) * Real.exp Y ≤ truncExp (m : ℤ) Y ∧
      (3 / 4 : ℝ) * Real.exp (-X) ≤ truncExp (m : ℤ) (-X) ∧
      truncExp (m : ℤ) (-X) ≤ (5 / 4 : ℝ) * Real.exp (-X) := fun m hm ↦ by
    obtain ⟨hYe, hXe⟩ := hN n hnN m (h4X_le.trans hm)
    exact ⟨((lt_div_iff₀ (Real.exp_pos Y)).mp (by linarith [(abs_sub_lt_iff.mp hYe).2])).le,
      ((lt_div_iff₀ (Real.exp_pos (-X))).mp (by linarith [(abs_sub_lt_iff.mp hXe).2])).le,
      ((div_lt_iff₀ (Real.exp_pos (-X))).mp (by linarith [(abs_sub_lt_iff.mp hXe).1])).le⟩
  obtain ⟨hEℓY_lo, hEℓX_lo, hEℓX_hi⟩ :=
    h4a_le_unif ℓ (by linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity])
  have hEℓY_pos : 0 < truncExp (ℓ : ℤ) Y := lt_of_lt_of_le (by positivity) hEℓY_lo
  have hEℓX_pos : 0 < truncExp (ℓ : ℤ) (-X) := lt_of_lt_of_le (by positivity) hEℓX_lo
  let T_pos : ℝ := ∑ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ (i : ℕ) * (jtCoeff lam i / c₀) *
    Y ^ (jtDelta lam i) * (truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) Y / truncExp (ℓ : ℤ) Y)
  let T_neg : ℝ := ∑ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ ((i : ℕ) + jtDelta lam i) *
    (jtCoeff lam i / c₀) * X ^ (jtDelta lam i) *
    (truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) (-X) / truncExp (ℓ : ℤ) (-X))
  have hΦ_pos : fixedPointTransform lam a = c₀ * Y ^ d * truncExp (ℓ : ℤ) Y * (1 + T_pos) := by
    rw [show a = 1 + Y from by dsimp only [a, Y]; rw [scaleY_def]; ring,
      fixedPointTransform_eq_sum_jtCoeff hn_pos lam Y,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi0 : (-1 : ℝ) ^ (i₀ : ℕ) * jtCoeff lam i₀ * Y ^ (d + jtDelta lam i₀) *
        truncExp ((ℓ : ℤ) - (jtDelta lam i₀ : ℤ)) Y = c₀ * Y ^ d * truncExp (ℓ : ℤ) Y := by
      simp [i₀, c₀, d, ℓ]
    rw [hi0, mul_add, mul_one]; congr 1; dsimp only [T_pos]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add Y d (jtDelta lam i)]; field_simp [hc₀.ne', hEℓY_pos.ne']; ring
  have hΦ_neg : fixedPointTransform lam (-a) =
      (-1 : ℝ) ^ d * c₀ * X ^ d * truncExp (ℓ : ℤ) (-X) * (1 + T_neg) := by
    rw [show -a = 1 + (-X) from by dsimp only [a, X]; rw [scaleX_def]; ring,
      fixedPointTransform_eq_sum_jtCoeff hn_pos lam (-X),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hδ0 : jtDelta lam i₀ = 0 := jtDelta_zero lam (rowCount_pos hn_pos lam)
    have hneg : (-X) ^ (d + jtDelta lam i₀) = (-1 : ℝ) ^ d * X ^ d := by
      rw [hδ0, Nat.add_zero, neg_eq_neg_one_mul X, mul_pow]
    have hi0 : (-1 : ℝ) ^ (i₀ : ℕ) * jtCoeff lam i₀ * (-X) ^ (d + jtDelta lam i₀) *
        truncExp ((ℓ : ℤ) - (jtDelta lam i₀ : ℤ)) (-X) =
        (-1 : ℝ) ^ d * c₀ * X ^ d * truncExp (ℓ : ℤ) (-X) := by
      rw [hneg, hδ0, Nat.cast_zero, sub_zero, show (i₀ : ℕ) = 0 from rfl, pow_zero, one_mul]
      dsimp only [c₀]; ring
    rw [hi0, mul_add, mul_one]; congr 1; dsimp only [T_neg]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (-X) ^ (d + jtDelta lam i) = (-1 : ℝ) ^ (d + jtDelta lam i) * X ^ (d + jtDelta lam i)
        by rw [neg_eq_neg_one_mul X, mul_pow],
      pow_add (-1 : ℝ) d (jtDelta lam i), pow_add (-1 : ℝ) (i : ℕ) (jtDelta lam i),
      pow_add X d (jtDelta lam i)]
    field_simp [hc₀.ne', hEℓX_pos.ne']; ring
  let S₁ := (Finset.univ.erase i₀).filter (fun i ↦ 2 * jtDelta lam i ≤ ℓ)
  let S₂ := (Finset.univ.erase i₀).filter (fun i ↦ ¬ 2 * jtDelta lam i ≤ ℓ)
  let K := ℓ / 2 + 1
  have hK_ge8 : 8 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (K : ℝ) := by
    have : (ℓ : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by dsimp only [K]; omega : ℓ ≤ 2 * K)
    linarith
  have h4exp_half := exp_two_scaleX_mul_half_pow_le hn256 hK_ge8
  have hS1_Y := sum_S1_jtCoeff_mul_pow_le hn256 lam hge hY_pos.le hXY_le
  have hS1_X := sum_S1_jtCoeff_mul_pow_le hn256 lam hge hX_pos.le le_rfl
  have hS2_X := sum_S2_jtCoeff_mul_scaleX_le hn256 lam hge
  have hT_pos_abs : |T_pos| ≤ 1 / 4 := by
    let g := fun i : Fin (rowCount lam) ↦ (-1 : ℝ) ^ (i : ℕ) * (jtCoeff lam i / c₀) *
      Y ^ (jtDelta lam i) * (truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) Y / truncExp (ℓ : ℤ) Y)
    have hbd : ∀ i, |g i| ≤ (jtCoeff lam i / c₀) * Y ^ (jtDelta lam i) := fun i ↦ by
      have hc_nn := div_nonneg (jtCoeff_pos hn_pos lam i).le hc₀.le
      have hE : |truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) Y / truncExp (ℓ : ℤ) Y| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (truncExp_nonneg_of_nonneg hY_pos.le) hEℓY_pos.le),
          div_le_one hEℓY_pos]; exact truncExp_mono_of_nonneg hY_pos.le (by omega)
      dsimp only [g]; rw [abs_signed_mul_pow_mul hc_nn (pow_nonneg hY_pos.le _)]
      exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (mul_one _)
    have hS1 : ∑ i ∈ S₁, |g i| ≤ 1 / 15 := (Finset.sum_le_sum fun i _ ↦ hbd i).trans hS1_Y
    have hS2 : ∑ i ∈ S₂, |g i| ≤ 1 / 16 := by
      have h1 : ∑ i ∈ S₂, |g i| ≤ ∑ i ∈ S₂, (jtCoeff lam i / c₀) * X ^ (jtDelta lam i) :=
        Finset.sum_le_sum fun i _ ↦ (hbd i).trans (by
          have hc_nn := div_nonneg (jtCoeff_pos hn_pos lam i).le hc₀.le; gcongr)
      have h2 : 2 * (1 / 2 : ℝ) ^ K ≤ 4 * Real.exp (2 * X) * (1 / 2 : ℝ) ^ K := by
        have := Real.one_le_exp (by positivity : 0 ≤ 2 * X)
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
      exact h1.trans (hS2_X.trans (h2.trans h4exp_half))
    calc |T_pos| ≤ ∑ i ∈ Finset.univ.erase i₀, |g i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S₁, |g i| + ∑ i ∈ S₂, |g i| :=
          (Finset.sum_filter_add_sum_filter_not _ (fun i ↦ 2 * jtDelta lam i ≤ ℓ) _).symm
      _ ≤ 1 / 4 := by linarith
  have hT_neg_abs : |T_neg| ≤ 1 / 4 := by
    let g := fun i : Fin (rowCount lam) ↦ (-1 : ℝ) ^ ((i : ℕ) + jtDelta lam i) *
      (jtCoeff lam i / c₀) * X ^ (jtDelta lam i) *
      (truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) (-X) / truncExp (ℓ : ℤ) (-X))
    have hS1 : ∑ i ∈ S₁, |g i| ≤ 2 / 15 := by
      calc ∑ i ∈ S₁, |g i| ≤ 2 * ∑ i ∈ S₁, (jtCoeff lam i / c₀) * X ^ (jtDelta lam i) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
            have hδℓ : jtDelta lam i ≤ ℓ := by have := (Finset.mem_filter.mp hi).2; omega
            have hm_half : (ℓ : ℝ) / 2 ≤ ((ℓ - jtDelta lam i : ℕ) : ℝ) := by
              have : (ℓ : ℝ) ≤ 2 * ((ℓ - jtDelta lam i : ℕ) : ℝ) := by
                have := (Finset.mem_filter.mp hi).2
                exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ - jtDelta lam i))
              linarith
            obtain ⟨_, hδ_lo, hδ_hi⟩ := h4a_le_unif (ℓ - jtDelta lam i) hm_half
            have hE : |truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) (-X) /
                truncExp (ℓ : ℤ) (-X)| ≤ 2 := by
              rw [show (ℓ : ℤ) - (jtDelta lam i : ℤ) = ((ℓ - jtDelta lam i : ℕ) : ℤ) from
                  (Nat.cast_sub hδℓ).symm,
                abs_of_nonneg (div_nonneg (le_trans (by positivity) hδ_lo) hEℓX_pos.le),
                div_le_iff₀ hEℓX_pos]; linarith
            have hc_nn := div_nonneg (jtCoeff_pos hn_pos lam i).le hc₀.le
            dsimp only [g]; rw [abs_signed_mul_pow_mul hc_nn (pow_nonneg hX_pos.le _), mul_comm 2]
            exact mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ 2 / 15 := by linarith
    have hS2 : ∑ i ∈ S₂, |g i| ≤ 1 / 16 := by
      calc ∑ i ∈ S₂, |g i| ≤ 2 * Real.exp (2 * X) *
            ∑ i ∈ S₂, (jtCoeff lam i / c₀) * X ^ (jtDelta lam i) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
            have hc_nn := div_nonneg (jtCoeff_pos hn_pos lam i).le hc₀.le
            have hE : |truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) (-X) /
                truncExp (ℓ : ℤ) (-X)| ≤ 2 * Real.exp (2 * X) := by
              rw [abs_div, abs_of_pos hEℓX_pos, div_le_iff₀ hEℓX_pos]
              have : 0 ≤ Real.exp (2 * X) * Real.exp (-X) := by positivity
              calc |truncExp ((ℓ : ℤ) - (jtDelta lam i : ℤ)) (-X)|
                  ≤ Real.exp X := abs_truncExp_neg_le_exp _ hX_pos.le
                _ = Real.exp (2 * X) * Real.exp (-X) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ 2 * Real.exp (2 * X) * ((3 / 4 : ℝ) * Real.exp (-X)) := by linarith
                _ ≤ 2 * Real.exp (2 * X) * truncExp (ℓ : ℤ) (-X) := by gcongr
            dsimp only [g]; rw [abs_signed_mul_pow_mul hc_nn (pow_nonneg hX_pos.le _),
              mul_comm (2 * Real.exp (2 * X))]
            exact mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ 4 * Real.exp (2 * X) * (1 / 2 : ℝ) ^ K := by
            have : 0 ≤ Real.exp (2 * X) := by positivity
            nlinarith [hS2_X]
        _ ≤ 1 / 16 := h4exp_half
    calc |T_neg| ≤ ∑ i ∈ Finset.univ.erase i₀, |g i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S₁, |g i| + ∑ i ∈ S₂, |g i| :=
          (Finset.sum_filter_add_sum_filter_not _ (fun i ↦ 2 * jtDelta lam i ≤ ℓ) _).symm
      _ ≤ 1 / 4 := by linarith
  have h1T_pos : 3 / 4 ≤ 1 + T_pos := by linarith [(abs_le.mp hT_pos_abs).1]
  have h1T_neg_lo : 3 / 4 ≤ 1 + T_neg := by linarith [(abs_le.mp hT_neg_abs).1]
  have h1T_neg_hi : 1 + T_neg ≤ 5 / 4 := by linarith [(abs_le.mp hT_neg_abs).2]
  have hΦ_diff : fixedPointTransform lam (-a) < fixedPointTransform lam a := by
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · rw [hΦ_pos, hΦ_neg, hd_even.neg_one_pow, one_mul]
      have hneg_le : c₀ * X ^ d * truncExp (ℓ : ℤ) (-X) * (1 + T_neg) ≤
          c₀ * ((25 / 16 : ℝ) * X ^ d * Real.exp (-X)) :=
        (by gcongr : c₀ * X ^ d * truncExp (ℓ : ℤ) (-X) * (1 + T_neg) ≤
          c₀ * X ^ d * ((5 / 4 : ℝ) * Real.exp (-X)) * (5 / 4 : ℝ)).trans_eq (by ring)
      have hpos_ge : c₀ * ((9 / 16 : ℝ) * Y ^ d * Real.exp Y) ≤
          c₀ * Y ^ d * truncExp (ℓ : ℤ) Y * (1 + T_pos) :=
        (by ring : c₀ * ((9 / 16 : ℝ) * Y ^ d * Real.exp Y) =
          c₀ * Y ^ d * ((3 / 4 : ℝ) * Real.exp Y) * (3 / 4 : ℝ)).trans_le (by gcongr)
      have hratio_lt : (25 / 16 : ℝ) * X ^ d * Real.exp (-X) <
          (9 / 16 : ℝ) * Y ^ d * Real.exp Y := by
        have hXY_pos : 0 < X / Y := div_pos hX_pos hY_pos
        have ha1_ne : Real.sqrt n - 1 ≠ 0 := by dsimp only [a] at ha16; linarith
        have hlogXY : Real.log (X / Y) ≤ 2 / (a - 1) := by
          refine (Real.log_le_sub_one_of_pos hXY_pos).trans_eq ?_
          dsimp only [a, X, Y]; rw [scaleX_def, scaleY_def]; field_simp [ha1_ne]; ring
        have hd_real : (d : ℝ) = a ^ 2 - (ℓ : ℝ) := by
          have hdR : (d : ℝ) + (ℓ : ℝ) = (n : ℝ) := by
            exact_mod_cast (by rw [add_comm]; exact firstRowLen_add_tailSum lam : d + ℓ = n)
          have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n); linarith
        have hexp_arg : (d : ℝ) * Real.log (X / Y) - 2 * a ≤ -2 := by
          have hd_nn : 0 ≤ a ^ 2 - (ℓ : ℝ) := hd_real ▸ Nat.cast_nonneg d
          have h1 : (d : ℝ) * Real.log (X / Y) - 2 * a ≤
              (a ^ 2 - (ℓ : ℝ)) * (2 / (a - 1)) - 2 * a := by rw [hd_real]; gcongr
          have h2 : (a ^ 2 - (ℓ : ℝ)) * (2 / (a - 1)) - 2 * a = 2 * (a - (ℓ : ℝ)) / (a - 1) := by
            dsimp only [a]; field_simp [ha1_ne]; ring
          have hℓ_64a : 64 * a ≤ (ℓ : ℝ) := by
            have := four_mul_sqrt_le_rpow_three_quarters hn256; linarith [hge]
          have hdiv : 2 * (a - (ℓ : ℝ)) / (a - 1) ≤ -2 := by
            rw [div_le_iff₀ (by linarith [ha16] : 0 < a - 1)]; linarith [ha16]
          exact h1.trans (h2.trans_le hdiv)
        have h4lt : (4 : ℝ) < Real.exp (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.exp_one_pow 2]
          exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_lt
            (by gcongr; exact Real.exp_one_gt_two)
        have hpow_exp : (X / Y) ^ d = Real.exp ((d : ℝ) * Real.log (X / Y)) := by
          rw [← Real.rpow_natCast (X / Y) d, Real.rpow_def_of_pos hXY_pos, mul_comm]
        have hmul_lt : (25 / 9 : ℝ) * ((X / Y) ^ d * Real.exp (-X - Y)) < 1 := by
          rw [hpow_exp, ← Real.exp_add, show -X - Y = -(2 * a) from by
            dsimp only [X, Y]; rw [scaleX_def, scaleY_def]; ring, ← sub_eq_add_neg]
          calc (25 / 9 : ℝ) * Real.exp ((d : ℝ) * Real.log (X / Y) - 2 * a)
              ≤ (25 / 9 : ℝ) * Real.exp (-2 : ℝ) := by gcongr
            _ < (25 / 9 : ℝ) * (1 / 4 : ℝ) := by rw [Real.exp_neg, one_div]; gcongr
            _ < 1 := by norm_num
        have heq_rat : (25 / 16 : ℝ) * X ^ d * Real.exp (-X) /
            ((9 / 16 : ℝ) * Y ^ d * Real.exp Y) =
            (25 / 9 : ℝ) * ((X / Y) ^ d * Real.exp (-X - Y)) := by
          rw [div_pow, Real.exp_sub, Real.exp_neg]; field_simp [hY_pos.ne', (Real.exp_pos Y).ne']
        rwa [← div_lt_one (by positivity : 0 < (9 / 16 : ℝ) * Y ^ d * Real.exp Y), heq_rat]
      exact hneg_le.trans_lt ((mul_lt_mul_of_pos_left hratio_lt hc₀).trans_le hpos_ge)
    · rw [hΦ_pos, hΦ_neg, hd_odd.neg_one_pow]
      have : 0 < c₀ * Y ^ d * truncExp (ℓ : ℤ) Y * (1 + T_pos) := by positivity
      have : 0 < c₀ * X ^ d * truncExp (ℓ : ℤ) (-X) * (1 + T_neg) := by positivity
      linarith
  have hZ_pos : 0 < weightSumZ n := weightSumZ_pos (by omega)
  have hf_pos : (0 : ℝ) < (standardCount (YoungDiagram.ofPartition lam) : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos _)
  have hq_nonpos : dualNegExpectation n lam ≤ 0 := by
    rw [dualNegExpectation_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hΦ_diff.le) (by positivity)
  linarith

end FirstRowBound

/-! ### Part 4: Main Optimization Bound (`thm:z_upper_bound`) -/

section MainTheorem

private theorem factorial_add_div_factorial_le (d ℓ : ℕ) :
    ((d + ℓ).factorial : ℝ) / (d.factorial : ℝ) ≤ ((d + ℓ : ℕ) : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => rw [Nat.add_zero, pow_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
  | succ ℓ ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ', mul_div_assoc]
    exact mul_le_mul le_rfl (ih.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by omega : d + ℓ ≤ d + ℓ + 1)) ℓ)) (by positivity) (by positivity)

private theorem fixedPointTransform_neg_sqrt_le {n : ℕ} (lam : n.Partition) :
    fixedPointTransform lam (-Real.sqrt n) ≤
      (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
        ((scaleX n) ^ (tailSum lam) / ((tailSum lam).factorial : ℝ) * Real.exp (scaleX n)) := by
  let d := tailSum lam
  have hX_nn : 0 ≤ scaleX n := by rw [scaleX_def]; positivity
  rw [show -Real.sqrt n = 1 + (-scaleX n) from by rw [scaleX_def]; ring,
    fixedPointTransform_one_add,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ d ≤ j)]
  have hlo_zero : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ d ≤ j),
      (-scaleX n) ^ j / (j.factorial : ℝ) * phiSeriesCoeff lam j = 0 := Finset.sum_eq_zero
    fun j hj ↦ by rw [phiSeriesCoeff_eq_zero_of_lt_tailSum lam
      (not_le.mp (Finset.mem_filter.mp hj).2), mul_zero]
  rw [hlo_zero, add_zero]
  have hd_le : d ≤ n := by have := firstRowLen_add_tailSum lam; omega
  have hbij : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ d ≤ j),
        (scaleX n) ^ (j - d) / ((j - d).factorial : ℝ) =
      ∑ r ∈ Finset.range (n - d + 1), (scaleX n) ^ r / (r.factorial : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j - d)
      (fun j hj ↦ Finset.mem_range.mpr
        (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega)
      (fun r hr ↦ ⟨d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hr; omega), by omega⟩, by omega⟩)
      fun _ _ ↦ rfl
  calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ d ≤ j),
        (-scaleX n) ^ j / (j.factorial : ℝ) * phiSeriesCoeff lam j
      ≤ (standardCount (YoungDiagram.ofPartition lam) : ℝ) * ((scaleX n) ^ d / (d.factorial : ℝ)) *
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ d ≤ j),
            (scaleX n) ^ (j - d) / ((j - d).factorial : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hdj : d ≤ j := (Finset.mem_filter.mp hj).2
        have h1 : (-scaleX n) ^ j ≤ (scaleX n) ^ j :=
          (le_abs_self _).trans_eq (by rw [abs_pow, abs_neg, abs_of_nonneg hX_nn])
        have h2 : phiSeriesCoeff lam j ≤
            (j.choose d : ℝ) * (standardCount (YoungDiagram.ofPartition lam) : ℝ) :=
          (phiSeriesCoeff_le_choose_mul_standardCount_tailPartition lam hdj).trans
            (by gcongr; exact_mod_cast standardCount_tailPartition_le lam)
        have h3 := mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg j.factorial)) h2
          (phiSeriesCoeff_nonneg lam j) (by positivity)
        have hfac : (j.factorial : ℝ) = (j.choose d : ℝ) * (d.factorial : ℝ) *
            ((j - d).factorial : ℝ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hdj).symm
        have hch : (j.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdj).ne'
        have hd0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hjd : ((j - d).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - d))
        refine h3.trans_eq ?_
        rw [show (scaleX n) ^ j = (scaleX n) ^ d * (scaleX n) ^ (j - d) from by
          rw [← pow_add, Nat.add_sub_cancel' hdj], hfac]; field_simp [hch, hd0, hjd]
    _ ≤ (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
          ((scaleX n) ^ d / (d.factorial : ℝ) * Real.exp (scaleX n)) := by
        rw [← mul_assoc, hbij]; gcongr; exact Real.sum_le_exp_of_nonneg hX_nn _

private theorem dualNegExpectation_le_of_pos :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 5 ≤ n₀ ∧
      ∀ {n : ℕ}, Even n → n₀ ≤ n → ∀ lam : n.Partition, 0 < dualNegExpectation n lam →
        dualNegExpectation n lam ≤
          Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) /
            (((n - 1)‼ : ℕ) : ℝ) := by
  obtain ⟨n₀, _, hn₀⟩ := weightSumZ_ge_quarter_exp_scaleY
  obtain ⟨C₀, n₁, hC₀, _, hn₁⟩ := firstRowLen_lt_of_dualNegExpectation_pos
  refine ⟨C₀ + 2, max 5 (max n₀ n₁), by linarith, le_max_left _ _, fun {n} heven hn lam hq ↦ ?_⟩
  have hn5 : 5 ≤ n := (le_max_left 5 _).trans hn
  have hnn₀ : n₀ ≤ n := (le_max_left n₀ n₁).trans ((le_max_right 5 _).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_right n₀ n₁).trans ((le_max_right 5 _).trans hn)
  rcases heven with ⟨m, hm_eq⟩
  have hn_eq : n = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  let ℓ := firstRowLen lam; let d := tailSum lam
  have hℓ_lt : (ℓ : ℝ) < C₀ * (n : ℝ) ^ ((3 : ℝ) / 4) := hn₁ n hnn₁ lam hq
  have hZ_lo := hn₀ n hnn₀
  have hΦ_neg_le := fixedPointTransform_neg_sqrt_le lam
  have hΦ_pos_nn : 0 ≤ fixedPointTransform lam (Real.sqrt n) :=
    fixedPointTransform_nonneg_of_one_le lam
      (by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_cast; omega)
  have hf_pos : (0 : ℝ) < (standardCount (YoungDiagram.ofPartition lam) : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos _)
  have hZ_pos := weightSumZ_pos (by omega : 3 ≤ n)
  have hX_nn : 0 ≤ scaleX n := by rw [scaleX_def]; positivity
  have hq_step1 : dualNegExpectation n lam ≤
      2 * Real.exp 2 * ((scaleX n) ^ d / (d.factorial : ℝ)) := by
    rw [dualNegExpectation_def]
    have hden_ge : (1 / 2 : ℝ) * Real.exp (scaleY n) *
        (standardCount (YoungDiagram.ofPartition lam) : ℝ) ≤
        2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hf_pos.le
    have hnum_nn : 0 ≤ (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
        ((scaleX n) ^ d / (d.factorial : ℝ) * Real.exp (scaleX n)) := by positivity
    calc (fixedPointTransform lam (-Real.sqrt n) - fixedPointTransform lam (Real.sqrt n)) /
            (2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ))
        ≤ ((standardCount (YoungDiagram.ofPartition lam) : ℝ) *
            ((scaleX n) ^ d / (d.factorial : ℝ) * Real.exp (scaleX n))) /
            (2 * weightSumZ n * (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := by
            gcongr; linarith
      _ ≤ ((standardCount (YoungDiagram.ofPartition lam) : ℝ) *
            ((scaleX n) ^ d / (d.factorial : ℝ) * Real.exp (scaleX n))) /
            ((1 / 2 : ℝ) * Real.exp (scaleY n) *
              (standardCount (YoungDiagram.ofPartition lam) : ℝ)) := by gcongr
      _ = 2 * Real.exp 2 * ((scaleX n) ^ d / (d.factorial : ℝ)) := by
          have heq : Real.exp (scaleX n) / Real.exp (scaleY n) = Real.exp 2 := by
            rw [← Real.exp_sub, scaleX_def, scaleY_def]; congr 1; ring
          rw [← heq]; field_simp [hf_pos.ne', (Real.exp_pos (scaleY n)).ne']
  have hexp3 : 2 * Real.exp 2 ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; gcongr; exact Real.exp_one_gt_two.le
  have hXd_le : (scaleX n) ^ d ≤ (n : ℝ) ^ m * Real.exp (Real.sqrt n) := by
    have hX1 : 1 ≤ scaleX n := by rw [scaleX_def]; linarith [Real.sqrt_nonneg n]
    have hd_le : d ≤ n := by have := firstRowLen_add_tailSum lam; omega
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hpow_n : (Real.sqrt n) ^ n = (n : ℝ) ^ m := calc
      (Real.sqrt n) ^ n = (Real.sqrt n) ^ (2 * m) := congrArg ((Real.sqrt n) ^ ·) hn_eq
      _ = ((Real.sqrt n) ^ 2) ^ m := pow_mul _ 2 m
      _ = (n : ℝ) ^ m := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hexp_1 : (1 + 1 / Real.sqrt n) ^ n ≤ Real.exp (Real.sqrt n) := by
      have h1 : 1 + 1 / Real.sqrt n ≤ Real.exp (1 / Real.sqrt n) := by
        linarith [Real.add_one_le_exp (1 / Real.sqrt n)]
      have hmul : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by
        rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans_eq (by rw [← Real.exp_nat_mul, hmul])
    calc (scaleX n) ^ d ≤ (scaleX n) ^ n := pow_le_pow_right₀ hX1 hd_le
      _ = (Real.sqrt n) ^ n * (1 + 1 / Real.sqrt n) ^ n := by
          rw [show scaleX n = Real.sqrt n * (1 + 1 / Real.sqrt n) from by
            rw [scaleX_def]; field_simp [hsqrt_pos.ne'], mul_pow]
      _ ≤ (n : ℝ) ^ m * Real.exp (Real.sqrt n) := by rw [hpow_n]; gcongr
  have hm_fac : 1 / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      Real.exp ((n : ℝ) / 2) / (n : ℝ) ^ m := by
    have h1 := pow_div_factorial_le_exp_mul_div_pow (x := (1 : ℝ)) zero_le_one hm_pos
    rw [one_pow, mul_one] at h1
    have hdiv : 1 / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ (Real.exp 1 / (2 * (m : ℝ))) ^ m := calc
      1 / ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
          (1 / (2 : ℝ) ^ m) * (1 / (m.factorial : ℝ)) := by ring
      _ ≤ (1 / (2 : ℝ) ^ m) * (Real.exp 1 / (m : ℝ)) ^ m := by gcongr
      _ = (Real.exp 1 / (2 * (m : ℝ))) ^ m := by rw [div_pow, div_pow, mul_pow]; ring
    have hcast : 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
    have hexp_m : (Real.exp 1) ^ m = Real.exp ((n : ℝ) / 2) := by
      rw [Real.exp_one_pow, ← hcast]; congr 1; ring
    rwa [div_pow, hexp_m, hcast] at hdiv
  have hfac_ratio : (n.factorial : ℝ) / (d.factorial : ℝ) ≤
      Real.exp (C₀ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) := by
    have hdl : d + ℓ = n := by rw [add_comm]; exact firstRowLen_add_tailSum lam
    have hpow_le : (n.factorial : ℝ) / (d.factorial : ℝ) ≤ Real.exp ((ℓ : ℝ) * Real.log (n : ℝ)) :=
      calc (n.factorial : ℝ) / (d.factorial : ℝ) ≤ (n : ℝ) ^ ℓ := by
            rw [← hdl]; exact factorial_add_div_factorial_le d ℓ
        _ = Real.exp ((ℓ : ℝ) * Real.log (n : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            conv_lhs => rw [← Real.exp_log hn_pos]; rw [← Real.exp_nat_mul]
    exact hpow_le.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hℓ_lt.le (Real.log_natCast_nonneg n)))
  have hinv_d : 1 / (d.factorial : ℝ) = ((n.factorial : ℝ) / (d.factorial : ℝ)) *
      (1 / ((2 : ℝ) ^ m * (m.factorial : ℝ))) / (((n - 1)‼ : ℕ) : ℝ) := by
    have hnfac : (n.factorial : ℝ) = (((n - 1)‼ : ℕ) : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) := by
      rw [hn_eq]; exact Nat.cast_factorial_two_mul m
    have hne1 : (((n - 1)‼ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hne2 : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
    have hne3 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hne1, hne2, hne3]; rw [hnfac]; ring
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (by linarith [Real.log_two_gt_d9] : (1 : ℝ) ≤
    2 * Real.log 2).trans (Real.log_four_eq.symm.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n) : (4 : ℝ) ≤ n)))
  have hrpow34_ge3 : (3 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h81 : (3 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) :=
      (by norm_num : (3 : ℝ) ^ (4 : ℝ) ≤ (5 : ℝ) ^ (3 : ℝ)).trans (by gcongr; exact_mod_cast hn5)
    calc (3 : ℝ) = ((3 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((n : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h81 (by norm_num)
      _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hsqrt_le_34 : Real.sqrt n ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h3_sqrt_abs : 3 + Real.sqrt n ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ) :=
    (by linarith : 3 + Real.sqrt n ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 4)).trans
      (le_mul_of_one_le_right (by positivity) hlog_ge1)
  have hnm_ne : ((n : ℝ) ^ m) ≠ 0 := by positivity
  calc dualNegExpectation n lam
      ≤ 2 * Real.exp 2 * ((scaleX n) ^ d / (d.factorial : ℝ)) := hq_step1
    _ ≤ Real.exp 3 * ((scaleX n) ^ d * (1 / (d.factorial : ℝ))) := by
        rw [mul_one_div]; exact mul_le_mul_of_nonneg_right hexp3 (by positivity)
    _ = Real.exp 3 * ((scaleX n) ^ d * (((n.factorial : ℝ) / (d.factorial : ℝ)) *
          (1 / ((2 : ℝ) ^ m * (m.factorial : ℝ))))) / (((n - 1)‼ : ℕ) : ℝ) := by rw [hinv_d]; ring
    _ ≤ Real.exp 3 * (((n : ℝ) ^ m * Real.exp (Real.sqrt n)) *
          (Real.exp (C₀ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (Real.exp ((n : ℝ) / 2) / (n : ℝ) ^ m))) / (((n - 1)‼ : ℕ) : ℝ) := by gcongr
    _ = Real.exp ((n : ℝ) / 2 +
          (3 + Real.sqrt n + C₀ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ))) /
          (((n - 1)‼ : ℕ) : ℝ) := by
        congr 1; field_simp [hnm_ne]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((n : ℝ) / 2 + (C₀ + 2) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) /
          (((n - 1)‼ : ℕ) : ℝ) := by gcongr; linarith

/-- **Dual optimization bound** (`thm:z_upper_bound`, explicit `C n^{3/4} log n` form):
for all sufficiently large even `n`, every feasible dual objective `z` satisfies
`z ≤ exp(n/2 + C n^{3/4} log n) / (n - 1)!!`. -/
theorem dual_opt_bound_even :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ {n : ℕ}, Even n → n₀ ≤ n →
        ∀ (x : n.Partition → ℝ) (z : ℝ),
          (∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam) →
          (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1 →
          (∀ rho ∈ oddFixedPartitions n,
            z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
              x lam * (spechtCharValue lam rho : ℝ) /
                (standardCount (YoungDiagram.ofPartition lam) : ℝ)) →
          z ≤ Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) /
            (((n - 1)‼ : ℕ) : ℝ) := by
  obtain ⟨C, n₀, hC_pos, hn₀5, hpos⟩ := dualNegExpectation_le_of_pos
  refine ⟨C, n₀, hC_pos, fun {n} heven hn x z hx_nn hx_sum hz ↦ ?_⟩
  obtain ⟨lam, _, hlam⟩ := le_max_dualNegExpectation (by omega : 3 ≤ n) hx_nn hx_sum hz
  rcases lt_or_ge 0 (dualNegExpectation n lam) with hq_pos | hq_nonpos
  · exact hlam.trans (hpos heven hn lam hq_pos)
  · exact (hlam.trans hq_nonpos).trans (by positivity)

/-- **Dual optimization bound** (`thm:z_upper_bound`, `e^{n/2 + o(n)} / (n - 1)!!` form):
for every `ε > 0`, for all sufficiently large even `n`, every feasible dual objective `z`
satisfies `z ≤ exp(n/2 + ε n) / (n - 1)!!`. -/
theorem dual_opt_bound_little_o :
    ∀ ε > 0, ∃ n₀ : ℕ,
      ∀ {n : ℕ}, Even n → n₀ ≤ n →
        ∀ (x : n.Partition → ℝ) (z : ℝ),
          (∀ lam, lam ≠ Nat.Partition.indiscrete n → 0 ≤ x lam) →
          (∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n), x lam) = 1 →
          (∀ rho ∈ oddFixedPartitions n,
            z ≤ -∑ lam ∈ Finset.univ.filter (· ≠ Nat.Partition.indiscrete n),
              x lam * (spechtCharValue lam rho : ℝ) /
                (standardCount (YoungDiagram.ofPartition lam) : ℝ)) →
          z ≤ Real.exp ((n : ℝ) / 2 + ε * (n : ℝ)) / (((n - 1)‼ : ℕ) : ℝ) := by
  intro ε hε; obtain ⟨C, n₁, hC_pos, hbound⟩ := dual_opt_bound_even
  obtain ⟨M, hM⟩ := exists_nat_ge ((8 * C / ε) ^ 8)
  refine ⟨max n₁ (max 1 M), fun {n} heven hn x z hx_nn hx_sum hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := (le_max_left 1 M).trans ((le_max_right _ _).trans hn); positivity
  have hbase := hbound heven ((le_max_left _ _).trans hn) x z hx_nn hx_sum hz
  have hlog_le : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have := Real.log_rpow hn_pos ((1 : ℝ) / 8)
    linarith [Real.log_le_self (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 8)).le]
  have h8C_le : 8 * C ≤ ε * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : (8 * C / ε) ^ 8 ≤ (n : ℝ) :=
      hM.trans (by exact_mod_cast (le_max_right 1 M).trans ((le_max_right _ _).trans hn))
    have h2 : ((8 * C / ε) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) (by simpa using h1) (by norm_num)
    rw [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
    rw [mul_comm ε _]; exact (div_le_iff₀ hε).mp h2
  have hexp_le : C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ) ≤ ε * (n : ℝ) := by
    have hadd : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8) = (n : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)
        ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4) * (8 * (n : ℝ) ^ ((1 : ℝ) / 8)) := by gcongr
      _ = (8 * C) * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [← hadd]; ring
      _ ≤ (ε * (n : ℝ) ^ ((1 : ℝ) / 8)) * (n : ℝ) ^ ((7 : ℝ) / 8) := by gcongr
      _ = ε * (n : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num,
            Real.rpow_one]
  exact hbase.trans (by gcongr)

end MainTheorem

end Papers.arxiv_2609_21645
