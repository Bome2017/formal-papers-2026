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

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2609_21645.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import PaperLib.RepresentationTheory.Symmetric.OuterInduction
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Truncated Exponential Asymptotics, Cycle-Index Expansion, and Horizontal-Strip Bounds

This module formalizes the analytic and symmetric-function preliminaries for the fixed-point
transform $\Phi_\lambda(t)$ in *Even-Intersecting Families of Permutations* (`arXiv:2609.21645`):

1. Uniform asymptotic approximations for the truncated exponential polynomial $E_m(Y)$ and
   $E_m(-X)$ when $X = \sqrt{n} + 1$, $Y = \sqrt{n} - 1$, and $m \ge 4X$, together with the
   global bound $|E_m(-x)| \le e^x$ for $x \ge 0$.
2. The truncated cycle-index identity in `PowerSeries A`, the weighted power-sum identity
   $\sum_{\rho \vdash m} z_\rho^{-1} p_\rho = h_m$, and the series expansion
   $\Phi_\lambda(1 + t) = \sum_{j=0}^n \frac{t^j}{j!} A_{\lambda,j}$ with $E_n(t)$ for
   $\lambda = (n)$.
3. The horizontal-strip expansion $A_{\lambda,j} = \sum_{\nu \vdash j,\; \lambda/\nu\text{ horiz.}}
   f^\nu$ (`phiSeriesCoeff_eq_sum_interlacedBy`), vanishing for $j < d$, upper bound
   $A_{\lambda,j} \le \binom{j}{d} f^{\overline{\lambda}}$ for $j \ge d$, and equality for
   $d \le j \le \ell$.

## Main declarations

* `Papers.arxiv_2609_21645.abs_truncExp_le_exp_abs`,
  `Papers.arxiv_2609_21645.abs_truncExp_neg_le_exp`,
  `Papers.arxiv_2609_21645.exp_sub_truncExp_le`,
  `Papers.arxiv_2609_21645.abs_truncExp_neg_sub_exp_le`,
  `Papers.arxiv_2609_21645.truncExp_scaleY_and_neg_scaleX_tendsto_one`.
* `Papers.arxiv_2609_21645.trunc_cycleIndex_eq`,
  `Papers.arxiv_2609_21645.sum_inv_zPart_smul_stablePsumPart`,
  `Papers.arxiv_2609_21645.fixedPointTransform_one_add`,
  `Papers.arxiv_2609_21645.phiSeriesCoeff_indiscrete`,
  `Papers.arxiv_2609_21645.fixedPointTransform_indiscrete`.
* `Papers.arxiv_2609_21645.phiSeriesCoeff_eq_sum_interlacedBy`,
  `Papers.arxiv_2609_21645.phiSeriesCoeff_eq_zero_of_lt_tailSum`,
  `Papers.arxiv_2609_21645.phiSeriesCoeff_le_choose_mul_standardCount_tailPartition`,
  `Papers.arxiv_2609_21645.phiSeriesCoeff_eq_choose_mul_standardCount_tailPartition`,
  `Papers.arxiv_2609_21645.standardCount_tailPartition_le`,
  `Papers.arxiv_2609_21645.fixedPointTransform_nonneg_of_one_le`.

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):

* Eq. `eq:cycle-index` (L600--610): `trunc_cycleIndex_eq`, `sum_inv_zPart_smul_stablePsumPart`.
* Uniform truncated exponential lemma (L628--665):
  `abs_truncExp_scaleY_div_exp_sub_one_le`, `abs_truncExp_neg_scaleX_div_exp_sub_one_le`,
  `truncExp_scaleY_and_neg_scaleX_tendsto_one`.
* Lemma `lem:Phi_lambda_series_expansion` (L684--743): `fixedPointTransform_one_add`.
* Lemma `lem:A_lambda_j bound` (L749--783):
  `phiSeriesCoeff_eq_sum_interlacedBy`, `phiSeriesCoeff_eq_zero_of_lt_tailSum`,
  `phiSeriesCoeff_le_choose_mul_standardCount_tailPartition`,
  `phiSeriesCoeff_eq_choose_mul_standardCount_tailPartition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti

/-! ### Section 3.1a: Uniform Asymptotics for Truncated Exponentials -/

section TruncExpAsymptotics

private theorem sum_alternating_even (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * f i =
      ∑ i ∈ Finset.range k, (f (2 * i) - f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [heven, hodd]
    ring

private theorem sum_alternating_odd (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * f i =
      f 0 - ∑ i ∈ Finset.range k, (f (2 * i + 1) - f (2 * i + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    have heven : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by simp [pow_add, pow_mul]
    rw [hodd, heven]
    ring

private theorem abs_tsum_alternating_le {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_anti : ∀ n, f (n + 1) ≤ f n) (hf_sum : Summable fun n ↦ (-1 : ℝ) ^ n * f n) :
    |∑' n : ℕ, (-1 : ℝ) ^ n * f n| ≤ f 0 := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * f n
  have hS_even : ∀ k : ℕ, 0 ≤ S (2 * k) := fun k ↦ by
    dsimp only [S]
    rw [sum_alternating_even]
    exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hf_anti (2 * i))
  have hS_odd : ∀ k : ℕ, S (2 * k + 1) ≤ f 0 := fun k ↦ by
    dsimp only [S]
    rw [sum_alternating_odd]
    have hs : 0 ≤ ∑ i ∈ Finset.range k, (f (2 * i + 1) - f (2 * i + 2)) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hf_anti (2 * i + 1))
    linarith
  have hS_mem : ∀ N : ℕ, S N ∈ Set.Icc (0 : ℝ) (f 0) := fun N ↦ by
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have hstep : S (2 * k + 1) = S (2 * k) + f (2 * k) := by
        simpa [S, pow_mul] using Finset.sum_range_succ (fun n ↦ (-1 : ℝ) ^ n * f n) (2 * k)
      exact ⟨hS_even k, by linarith [hS_odd k, hf_nn (2 * k)]⟩
    · have hstep : S (2 * k + 1) = S (2 * k) + f (2 * k) := by
        simpa [S, pow_mul] using Finset.sum_range_succ (fun n ↦ (-1 : ℝ) ^ n * f n) (2 * k)
      exact ⟨by linarith [hS_even k, hf_nn (2 * k)], hS_odd k⟩
  have hmem := isClosed_Icc.mem_of_tendsto hf_sum.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hS_mem)
  exact abs_le.mpr ⟨by linarith [hmem.1, hf_nn 0], hmem.2⟩

private theorem expTail_real_eq (m : ℕ) (t : ℝ) :
    NormedSpace.expTail (m + 1) t = Real.exp t - truncExp (m : ℤ) t := by
  rw [NormedSpace.expTail_eq_sub_sum ℝ (m + 1) t, Real.exp_eq_exp_ℝ, truncExp_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

/-- For every `m : ℤ` and `t : ℝ`, `|truncExp m t| ≤ Real.exp |t|`. -/
theorem abs_truncExp_le_exp_abs (m : ℤ) (t : ℝ) : |truncExp m t| ≤ Real.exp |t| := by
  by_cases hm : 0 ≤ m
  · rw [truncExp_of_nonneg hm]
    calc |∑ j ∈ Finset.range (m.toNat + 1), t ^ j / (j.factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range (m.toNat + 1), |t ^ j / (j.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (m.toNat + 1), |t| ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, abs_pow, Nat.abs_cast]
      _ ≤ Real.exp |t| := Real.sum_le_exp_of_nonneg (abs_nonneg t) (m.toNat + 1)
  · rw [truncExp_of_neg (not_le.mp hm), abs_zero]
    exact (Real.exp_pos |t|).le

/-- For every `m : ℤ` and `x ≥ 0`, `|truncExp m (-x)| ≤ Real.exp x`. -/
theorem abs_truncExp_neg_le_exp (m : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    |truncExp m (-x)| ≤ Real.exp x := by
  simpa [abs_neg, abs_of_nonneg hx] using abs_truncExp_le_exp_abs m (-x)

/-- For `t ≥ 0` and `m : ℕ`, `truncExp m t ≤ Real.exp t`. -/
theorem zero_le_exp_sub_truncExp {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    0 ≤ Real.exp t - truncExp (m : ℤ) t := by
  rw [truncExp_natCast, sub_nonneg]
  exact Real.sum_le_exp_of_nonneg ht (m + 1)

/-- For `t ≥ 0` and `m : ℕ`, `Real.exp t - truncExp m t ≤ Real.exp t * (t^(m+1) / (m+1)!)`. -/
theorem exp_sub_truncExp_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.exp t - truncExp (m : ℤ) t ≤
      Real.exp t * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  rw [← expTail_real_eq m t, NormedSpace.expTail_eq_tsum_of_algebra ℝ (m + 1) t]
  simp_rw [smul_eq_mul, inv_mul_eq_div]
  exact Real.tsum_pow_div_factorial_ge_le ht (m + 1)

/-- Alternating series remainder estimate for `truncExp m (-x)`: when `0 ≤ x ≤ m + 1`,
`|truncExp m (-x) - Real.exp (-x)| ≤ x^(m+1) / (m+1)!`. -/
theorem abs_truncExp_neg_sub_exp_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hxm : x ≤ (m : ℝ) + 1) :
    |truncExp (m : ℤ) (-x) - Real.exp (-x)| ≤
      x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ x ^ (j + (m + 1)) / ((j + (m + 1)).factorial : ℝ)
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  have ha_anti : ∀ j, a (j + 1) ≤ a j := fun j ↦ by
    have hstep : a (j + 1) = a j * (x / ((j + (m + 1) + 1 : ℕ) : ℝ)) := by
      dsimp only [a]
      rw [show j + 1 + (m + 1) = (j + (m + 1)) + 1 by omega, pow_succ, Nat.factorial_succ,
        Nat.cast_mul]
      ring
    have hle : x / ((j + (m + 1) + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hcast : (m : ℝ) + 1 ≤ ((j + (m + 1) + 1 : ℕ) : ℝ) := by
        have hnat : m + 1 ≤ j + (m + 1) + 1 := by omega
        exact_mod_cast hnat
      linarith
    calc a (j + 1)
        = a j * (x / ((j + (m + 1) + 1 : ℕ) : ℝ)) := hstep
      _ ≤ a j * 1 := mul_le_mul_of_nonneg_left hle (ha_nn j)
      _ = a j := mul_one _
  have hsum : Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * a j := by
    refine (Real.summable_pow_div_factorial_add x (m + 1)).of_norm_bounded fun j ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (ha_nn j)]
  have hexp : Real.exp (-x) - truncExp (m : ℤ) (-x) =
      (-1 : ℝ) ^ (m + 1) * ∑' j : ℕ, (-1 : ℝ) ^ j * a j := by
    rw [← expTail_real_eq m (-x), NormedSpace.expTail_eq_tsum_of_algebra ℝ (m + 1) (-x),
      ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hidx : j + (m + 1) = m + 1 + j := Nat.add_comm j (m + 1)
    dsimp only [a]
    rw [hidx, smul_eq_mul, neg_eq_neg_one_mul x, mul_pow, pow_add]
    ring
  rw [abs_sub_comm, hexp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa [a] using abs_tsum_alternating_le ha_nn ha_anti hsum

/-- Stirling-type polynomial factorial bound `x^k / k! ≤ (e * x / k)^k` for `x ≥ 0` and `k ≥ 1`. -/
theorem pow_div_factorial_le_exp_mul_div_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    x ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * x / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    calc (k : ℝ) ^ k / (k.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) :=
          Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg hk_pos.le j) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
      _ ≤ Real.exp (k : ℝ) := Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc x ^ k / (k.factorial : ℝ)
      = (x / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]
        field_simp [hk_pos.ne']
    _ ≤ (x / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
        gcongr
        exact hterm.trans_eq hexp_k
    _ = (Real.exp 1 * x / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        ring_nf

private theorem rpow_exp_div_four_le {X : ℝ} {k : ℕ} (hk : 4 * X ≤ (k : ℝ)) :
    (Real.exp 1 / 4) ^ k ≤ (Real.exp 1 / 4) ^ (4 * X) := by
  have hbase_pos : 0 < Real.exp 1 / 4 := by positivity
  have hbase_le : Real.exp 1 / 4 ≤ 1 := by
    have := Real.exp_one_lt_three
    linarith
  rw [← Real.rpow_natCast (Real.exp 1 / 4) k]
  exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hk

/-- Uniform relative error bound for `truncExp m (scaleY n)` when `n ≥ 1` and `m ≥ 4 * scaleX n`.
-/
theorem abs_truncExp_scaleY_div_exp_sub_one_le {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    (hm : 4 * scaleX n ≤ (m : ℝ)) :
    |truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) - 1| ≤
      (Real.exp 1 / 4) ^ (4 * scaleX n) := by
  have hY_nn : 0 ≤ scaleY n := by
    rw [scaleY_def, sub_nonneg]
    exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have hYX : scaleY n ≤ scaleX n := by
    rw [scaleY_def, scaleX_def]
    linarith
  have hk_ge : 4 * scaleX n ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hexp_pos : 0 < Real.exp (scaleY n) := Real.exp_pos _
  have hlo : 0 ≤ Real.exp (scaleY n) - truncExp (m : ℤ) (scaleY n) :=
    zero_le_exp_sub_truncExp hY_nn m
  have hhi : Real.exp (scaleY n) - truncExp (m : ℤ) (scaleY n) ≤
      Real.exp (scaleY n) * ((scaleY n) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) :=
    exp_sub_truncExp_le hY_nn m
  have hrel_nn : 0 ≤ 1 - truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) := by
    rw [sub_nonneg, div_le_one hexp_pos]
    linarith
  have hrel_le : 1 - truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) ≤
      (scaleY n) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
    have := div_le_div_of_nonneg_right hhi hexp_pos.le
    rw [sub_div, div_self hexp_pos.ne', mul_div_cancel_left₀ _ hexp_pos.ne'] at this
    exact this
  have habs : |truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) - 1| ≤
      (scaleY n) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg hrel_nn]
    exact hrel_le
  have hratio : Real.exp 1 * scaleY n / ((m + 1 : ℕ) : ℝ) ≤ Real.exp 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.exp_pos 1]
  calc |truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) - 1|
      ≤ (scaleY n) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := habs
    _ ≤ (Real.exp 1 * scaleY n / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) :=
        pow_div_factorial_le_exp_mul_div_pow hY_nn (Nat.succ_pos m)
    _ ≤ (Real.exp 1 / 4) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) hratio (m + 1)
    _ ≤ (Real.exp 1 / 4) ^ (4 * scaleX n) :=
        rpow_exp_div_four_le hk_ge

/-- Uniform relative error bound for `truncExp m (-scaleX n)` when `m ≥ 4 * scaleX n`. -/
theorem abs_truncExp_neg_scaleX_div_exp_sub_one_le (n : ℕ) {m : ℕ}
    (hm : 4 * scaleX n ≤ (m : ℝ)) :
    |truncExp (m : ℤ) (-scaleX n) / Real.exp (-scaleX n) - 1| ≤
      Real.exp (scaleX n) * (Real.exp 1 / 4) ^ (4 * scaleX n) := by
  have hX_nn : 0 ≤ scaleX n := by
    rw [scaleX_def]
    positivity
  have hXm : scaleX n ≤ (m : ℝ) + 1 := by linarith
  have hk_ge : 4 * scaleX n ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hexp_pos : 0 < Real.exp (-scaleX n) := Real.exp_pos _
  have hdiv : |truncExp (m : ℤ) (-scaleX n) / Real.exp (-scaleX n) - 1| =
      Real.exp (scaleX n) * |truncExp (m : ℤ) (-scaleX n) - Real.exp (-scaleX n)| := by
    rw [← div_self hexp_pos.ne', ← sub_div, abs_div, abs_of_pos hexp_pos, Real.exp_neg,
      div_inv_eq_mul, mul_comm]
  have hratio : Real.exp 1 * scaleX n / ((m + 1 : ℕ) : ℝ) ≤ Real.exp 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.exp_pos 1]
  rw [hdiv]
  gcongr
  calc |truncExp (m : ℤ) (-scaleX n) - Real.exp (-scaleX n)|
      ≤ (scaleX n) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) :=
        abs_truncExp_neg_sub_exp_le hX_nn hXm
    _ ≤ (Real.exp 1 * scaleX n / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) :=
        pow_div_factorial_le_exp_mul_div_pow hX_nn (Nat.succ_pos m)
    _ ≤ (Real.exp 1 / 4) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) hratio (m + 1)
    _ ≤ (Real.exp 1 / 4) ^ (4 * scaleX n) :=
        rpow_exp_div_four_le hk_ge

/-- Uniform asymptotic approximation `E_m(Y) = e^Y (1 + o(1))` and `E_m(-X) = e^{-X} (1 + o(1))`
for all integers `m ≥ 4 X` as `n → ∞`. -/
theorem truncExp_scaleY_and_neg_scaleX_tendsto_one :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 4 * scaleX n ≤ (m : ℝ) →
      |truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) - 1| < ε ∧
      |truncExp (m : ℤ) (-scaleX n) / Real.exp (-scaleX n) - 1| < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (243 / 256 : ℝ) < 1)
  refine ⟨max 1 (M ^ 2), fun n hn m hm ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 (M ^ 2)).trans hn
  have hMn : (M : ℝ) ≤ scaleX n := by
    have hsq : M ^ 2 ≤ n := (le_max_right 1 (M ^ 2)).trans hn
    have hsqrt : (M : ℝ) ≤ Real.sqrt n := by
      have := Real.sqrt_le_sqrt (by exact_mod_cast hsq : ((M : ℝ) ^ 2) ≤ (n : ℝ))
      rwa [Real.sqrt_sq (Nat.cast_nonneg M)] at this
    rw [scaleX_def]
    linarith
  have hbase_lt : Real.exp 1 * (Real.exp 1 / 4) ^ (4 : ℝ) ≤ 243 / 256 := by
    have he := Real.exp_one_lt_three
    have hep : 0 < Real.exp 1 := Real.exp_pos 1
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc Real.exp 1 * (Real.exp 1 / 4) ^ 4
        ≤ 3 * (3 / 4 : ℝ) ^ 4 := by gcongr
      _ = 243 / 256 := by norm_num
  have hX_pos : 0 < scaleX n := by rw [scaleX_def]; positivity
  have hexp_eq : Real.exp (scaleX n) * (Real.exp 1 / 4) ^ (4 * scaleX n) =
      (Real.exp 1 * (Real.exp 1 / 4) ^ (4 : ℝ)) ^ scaleX n := by
    have h1 : Real.exp (scaleX n) = (Real.exp 1) ^ scaleX n := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    have h2 : (Real.exp 1 / 4) ^ (4 * scaleX n) =
        ((Real.exp 1 / 4) ^ (4 : ℝ)) ^ scaleX n := by
      rw [← Real.rpow_mul (by positivity), mul_comm 4 (scaleX n)]
    rw [h1, h2, ← Real.mul_rpow (Real.exp_pos 1).le (by positivity)]
  have hbound : Real.exp (scaleX n) * (Real.exp 1 / 4) ^ (4 * scaleX n) < ε := by
    rw [hexp_eq]
    calc (Real.exp 1 * (Real.exp 1 / 4) ^ (4 : ℝ)) ^ scaleX n
        ≤ (243 / 256 : ℝ) ^ scaleX n :=
          Real.rpow_le_rpow (by positivity) hbase_lt hX_pos.le
      _ ≤ (243 / 256 : ℝ) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hMn
      _ = (243 / 256 : ℝ) ^ M := Real.rpow_natCast _ M
      _ < ε := hM
  have hexpX_ge : 1 ≤ Real.exp (scaleX n) := Real.one_le_exp hX_pos.le
  refine ⟨?_, ?_⟩
  · calc |truncExp (m : ℤ) (scaleY n) / Real.exp (scaleY n) - 1|
        ≤ (Real.exp 1 / 4) ^ (4 * scaleX n) :=
          abs_truncExp_scaleY_div_exp_sub_one_le hn1 hm
      _ ≤ Real.exp (scaleX n) * (Real.exp 1 / 4) ^ (4 * scaleX n) :=
          le_mul_of_one_le_left (by positivity) hexpX_ge
      _ < ε := hbound
  · exact (abs_truncExp_neg_scaleX_div_exp_sub_one_le n hm).trans_lt hbound

end TruncExpAsymptotics

/-! ### Section 3.1b: Cycle-Index Identity and Fixed-Point Transform Expansion -/

section CycleIndex

private theorem sum_toFinset_mul_count {n : ℕ} (ρ : n.Partition) :
    ∑ k ∈ ρ.parts.toFinset, k * ρ.parts.count k = n := by
  have h := Finset.sum_multiset_map_count ρ.parts (fun k ↦ k)
  simpa only [smul_eq_mul, mul_comm, Multiset.map_id', ρ.parts_sum] using h.symm

private theorem prod_toFinset_pow_count {A : Type*} [CommMonoid A] {n : ℕ} (ρ : n.Partition)
    (t : ℕ → A) :
    ∏ k ∈ ρ.parts.toFinset, t k ^ ρ.parts.count k = (ρ.parts.map t).prod := by
  simpa using (Finset.prod_multiset_map_count ρ.parts t).symm

private theorem coeff_pow_rescale_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (c : ℕ) :
    PowerSeries.coeff c (PowerSeries.rescale a (PowerSeries.exp A)) =
      a ^ c * algebraMap ℚ A (1 / (c.factorial : ℚ)) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

private def partitionOfWeighted {N m : ℕ} (deg : ℕ → ℕ+)
    (hdeg : ∀ k ∈ Finset.Icc 1 N, (deg k : ℕ) = k)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Finset.Icc 1 N).weightedFinsuppAntidiag deg m) : m.Partition where
  parts := ∑ k ∈ l.support, Multiset.replicate (l k) k
  parts_pos {x} hx := by
    rw [Multiset.mem_sum] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    rw [Multiset.mem_replicate] at hxk
    have hks := (Finset.mem_weightedFinsuppAntidiag.mp hl).1 hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hks).1
    omega
  parts_sum := by
    have hsupp := (Finset.mem_weightedFinsuppAntidiag.mp hl).1
    have hsum := (Finset.mem_weightedFinsuppAntidiag.mp hl).2
    rw [Multiset.sum_sum]
    simp_rw [Multiset.sum_replicate, smul_eq_mul]
    calc ∑ x ∈ l.support, l x * x
        = ∑ x ∈ l.support, (deg x : ℕ) * l x :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hdeg k (hsupp hk), mul_comm]
      _ = ∑ c ∈ Finset.Icc 1 N, (deg c : ℕ) * l c :=
          Finset.sum_subset hsupp fun k _ hks ↦ by
            rw [Finsupp.notMem_support_iff.mp hks, mul_zero]
      _ = m := hsum

private theorem count_partitionOfWeighted {N m : ℕ} (deg : ℕ → ℕ+)
    (hdeg : ∀ k ∈ Finset.Icc 1 N, (deg k : ℕ) = k)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Finset.Icc 1 N).weightedFinsuppAntidiag deg m) (k : ℕ) :
    (partitionOfWeighted deg hdeg l hl).parts.count k = l k := by
  classical
  simp only [partitionOfWeighted, Multiset.count_sum', Multiset.count_replicate]
  by_cases hk : k ∈ l.support
  · rw [Finset.sum_eq_single k (fun i _ hi ↦ ite_eq_right hi) (fun h ↦ absurd hk h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right (c := i = k) (fun h ↦ hk (h ▸ hi)),
      Finsupp.notMem_support_iff.mp hk]

/-- **Truncated cycle-index identity**: for any `N : ℕ`, `t : ℕ → A`, and `m ≤ N`, the `[u^m]`
coefficient of `∏_{k=1}^N exp(t_k u^k / k)` equals `∑_{ρ ⊢ m} z_ρ⁻¹ * ∏_{k ∈ ρ} t_k`. -/
theorem trunc_cycleIndex_eq {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ) (t : ℕ → A)
    {m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m
        (∏ k ∈ (Finset.Icc 1 N).attach,
          PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
            (PowerSeries.rescale (algebraMap ℚ A (k.1 : ℚ)⁻¹ * t k.1) (PowerSeries.exp A))) =
      ∑ ρ : m.Partition, algebraMap ℚ A (zPart ρ : ℚ)⁻¹ * (ρ.parts.map t).prod := by
  classical
  let s : Finset ℕ := Finset.Icc 1 N
  let deg : ℕ → ℕ+ := fun k ↦ ⟨max k 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right k 1)⟩
  have hdeg : ∀ k ∈ s, (deg k : ℕ) = k := fun k hk ↦ max_eq_left (Finset.mem_Icc.mp hk).1
  let F : ℕ → PowerSeries A := fun k ↦
    PowerSeries.rescale (algebraMap ℚ A (k : ℚ)⁻¹ * t k) (PowerSeries.exp A)
  have hprod_eq :
      (∏ k ∈ s.attach, PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
        (PowerSeries.rescale (algebraMap ℚ A (k.1 : ℚ)⁻¹ * t k.1) (PowerSeries.exp A))) =
      ∏ k ∈ s, PowerSeries.expand (deg k) (deg k).ne_zero (F k) := by
    rw [← Finset.prod_attach s (fun k ↦ PowerSeries.expand (deg k) (deg k).ne_zero (F k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (deg k.1 : ℕ) = k.1 := hdeg k.1 k.2
    simp only [deg, hk, F]
  rw [hprod_eq, PowerSeries.coeff_prod_expand]
  refine Finset.sum_bij (fun (l : ℕ →₀ ℕ) hl ↦ partitionOfWeighted deg hdeg l hl)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro l₁ hl₁ l₂ hl₂ hEq
    ext k
    rw [← count_partitionOfWeighted deg hdeg l₁ hl₁ k,
      ← count_partitionOfWeighted deg hdeg l₂ hl₂ k, hEq]
  · intro ρ _
    let l : ℕ →₀ ℕ := Finsupp.onFinset ρ.parts.toFinset (fun k ↦ ρ.parts.count k) fun k hk ↦ by
      simpa using hk
    have hl_mem : l ∈ s.weightedFinsuppAntidiag deg m := by
      rw [Finset.mem_weightedFinsuppAntidiag]
      have hsub : ρ.parts.toFinset ⊆ s := fun k hk ↦ by
        have hkρ := Multiset.mem_toFinset.mp hk
        exact Finset.mem_Icc.mpr ⟨ρ.parts_pos hkρ,
          (ρ.parts_sum ▸ Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hkρ).trans hm⟩
      refine ⟨Finsupp.support_onFinset_subset.trans hsub, ?_⟩
      calc ∑ c ∈ s, (deg c : ℕ) * l c
          = ∑ c ∈ s, c * l c :=
            Finset.sum_congr rfl fun c hc ↦ by rw [hdeg c hc]
        _ = ∑ c ∈ ρ.parts.toFinset, c * ρ.parts.count c :=
            (Finset.sum_subset hsub fun c _ hc ↦ by
              simp [l, Multiset.mem_toFinset.not.mp hc]).symm
        _ = m := sum_toFinset_mul_count ρ
    refine ⟨l, hl_mem, Nat.Partition.ext ?_⟩
    ext k
    rw [count_partitionOfWeighted deg hdeg l hl_mem k]
    simp [l]
  · intro l hl
    set ρ := partitionOfWeighted deg hdeg l hl
    have hcnt : ∀ k, ρ.parts.count k = l k := count_partitionOfWeighted deg hdeg l hl
    have hsub : ρ.parts.toFinset ⊆ s := fun k hk ↦ by
      have hmem : k ∈ l.support := by
        by_contra hnot
        have h0 : ρ.parts.count k = 0 := by rw [hcnt]; exact Finsupp.notMem_support_iff.mp hnot
        exact Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hk) h0
      exact (Finset.mem_weightedFinsuppAntidiag.mp hl).1 hmem
    have hz : (zPart ρ : ℚ)⁻¹ = ∏ k ∈ s, ((k ^ l k * (l k).factorial : ℕ) : ℚ)⁻¹ := by
      rw [zPart_eq_prod_of_subset ρ hsub, Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hcnt k]
    have hprod_t : (ρ.parts.map t).prod = ∏ k ∈ s, (t k) ^ (l k) := by
      rw [← prod_toFinset_pow_count ρ t]
      refine (Finset.prod_subset hsub fun k _ hkn ↦ ?_).trans (Finset.prod_congr rfl fun k _ ↦ ?_)
      · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hkn), pow_zero]
      · rw [hcnt k]
    rw [hz, hprod_t, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [coeff_pow_rescale_exp, mul_pow, mul_right_comm, ← map_pow, ← map_mul]
    congr 2
    push_cast
    ring

/-- **Power-sum to complete homogeneous identity**: for every `m : ℕ` and commutative
`ℚ`-algebra `R`, `∑_{ρ ⊢ m} z_ρ⁻¹ • p_ρ = h_m` in `Λ_R^m`. -/
theorem sum_inv_zPart_smul_stablePsumPart (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    ∑ ρ : m.Partition, ((zPart ρ : ℚ)⁻¹) • stablePsumPartBases R ρ = stableHsymm R m := by
  have h1 : ∑ ρ : m.Partition, ((zPart ρ : ℚ)⁻¹) • stablePsumPartBases R ρ =
      ∑ μ : m.Partition,
        (∑ ρ : m.Partition,
          (symmetricCharacterTable m μ ρ *
            symmetricCharacterTable m (Nat.Partition.indiscrete m) ρ : ℚ) / zPart ρ) •
          stableSchur R μ := by
    simp_rw [stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur, Finset.smul_sum]
    have hcast : ∀ (ρ μ : m.Partition),
        ((zPart ρ : ℚ)⁻¹) • (spechtCharValue μ ρ • stableSchur R μ) =
          (((symmetricCharacterTable m μ ρ *
            symmetricCharacterTable m (Nat.Partition.indiscrete m) ρ : ℚ) / zPart ρ)) •
            stableSchur R μ := fun ρ μ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ (spechtCharValue μ ρ), smul_smul,
        symmetricCharacterTable_apply, symmetricCharacterTable_indiscrete, Int.cast_one, mul_one,
        div_eq_inv_mul]
    simp_rw [hcast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_smul]
  have horth : ∀ μ : m.Partition,
      (∑ ρ : m.Partition,
        (symmetricCharacterTable m μ ρ *
          symmetricCharacterTable m (Nat.Partition.indiscrete m) ρ : ℚ) / zPart ρ) =
        if μ = Nat.Partition.indiscrete m then 1 else 0 := fun μ ↦ by
    simpa using sum_symmetricCharacterTable_mul_div_zPart μ (Nat.Partition.indiscrete m)
  simp_rw [horth] at h1
  rw [h1, Finset.sum_eq_single (Nat.Partition.indiscrete m)
      (fun μ _ hμ ↦ by rw [ite_eq_right hμ, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left rfl, one_smul]
  exact stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (by simp)

private noncomputable def pSymGen (k : ℕ) : TauCeti.SymmetricFunction ℝ :=
  if hk : k ≠ 0 then DirectSum.of _ k (stablePsum ℝ hk) else 0

private theorem multiset_prod_one_add (t : ℝ) (M : Multiset ℕ) (hM : ∀ x ∈ M, x ≠ 0) :
    (M.map (fun k : ℕ ↦ if k = 1 then (1 + t) • pSymGen 1 else pSymGen k)).prod =
      (1 + t) ^ (M.count 1) •
        (Multiset.pmap (fun k hk ↦ DirectSum.of _ k (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)))
          M (fun x hx ↦ Nat.pos_of_ne_zero (hM x hx))).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a p ih =>
    have hpa : ∀ x ∈ p, x ≠ 0 := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    have ha0 : a ≠ 0 := hM a (Multiset.mem_cons_self a p)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.pmap_cons, Multiset.prod_cons,
      Multiset.count_cons, ih hpa]
    by_cases ha1 : a = 1
    · subst ha1
      rw [ite_eq_left rfl, ite_eq_left rfl, pow_add, pow_one, mul_comm ((1 + t) ^ _),
        smul_mul_smul_comm]
      congr 2
    · rw [ite_eq_right ha1, ite_eq_right (Ne.symm ha1), add_zero, mul_smul_comm]
      congr 2
      simp [pSymGen, ha0]

private theorem psumPart_prod_one_add {n : ℕ} (t : ℝ) (ρ : n.Partition) :
    (ρ.parts.map (fun k : ℕ ↦ if k = 1 then (1 + t) • pSymGen 1 else pSymGen k)).prod =
      (1 + t) ^ (partMultiplicity ρ 1) • DirectSum.of _ n (stablePsumPartBases ℝ ρ) := by
  rw [partMultiplicity_eq_count, SymmetricFunction.of_stablePsumPart_bases ℝ ρ]
  exact multiset_prod_one_add t ρ.parts fun x hx ↦ (ρ.parts_pos hx).ne'

private theorem psumPart_prod_id {n : ℕ} (ρ : n.Partition) :
    (ρ.parts.map pSymGen).prod = DirectSum.of _ n (stablePsumPartBases ℝ ρ) := by
  have h := multiset_prod_one_add 0 ρ.parts fun x hx ↦ (ρ.parts_pos hx).ne'
  simp only [add_zero, one_pow, one_smul] at h
  rw [← SymmetricFunction.of_stablePsumPart_bases ℝ ρ] at h
  refine Eq.trans ?_ h
  congr 1
  exact Multiset.map_congr rfl fun k _ ↦ by split_ifs with hk <;> simp [hk]

private theorem cycleIndex_one_add_symm {n : ℕ} (hn1 : 1 ≤ n) (t : ℝ) :
    ∑ ρ : n.Partition,
        ((1 + t) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ)) •
          DirectSum.of _ n (stablePsumPartBases ℝ ρ) =
      ∑ j ∈ Finset.range (n + 1),
        (t ^ j / (j.factorial : ℝ)) •
          ((DirectSum.of _ 1 (stablePsum ℝ one_ne_zero) : TauCeti.SymmetricFunction ℝ) ^ j *
            DirectSum.of _ (n - j) (stableHsymm ℝ (n - j))) := by
  let _ : Algebra ℚ (TauCeti.SymmetricFunction ℝ) :=
    Algebra.compHom (TauCeti.SymmetricFunction ℝ) (algebraMap ℚ ℝ)
  let s : ℕ → TauCeti.SymmetricFunction ℝ :=
    fun k ↦ if k = 1 then (1 + t) • pSymGen 1 else pSymGen k
  let term : (ℕ → TauCeti.SymmetricFunction ℝ) → ℕ → PowerSeries (TauCeti.SymmetricFunction ℝ) :=
    fun g k ↦ PowerSeries.expand (max k 1) (by omega)
      (PowerSeries.rescale (algebraMap ℚ (TauCeti.SymmetricFunction ℝ) (k : ℚ)⁻¹ * g k)
        (PowerSeries.exp (TauCeti.SymmetricFunction ℝ)))
  have hterm_eq : ∀ (g : ℕ → TauCeti.SymmetricFunction ℝ),
      (∏ k ∈ (Finset.Icc 1 n).attach,
        PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
          (PowerSeries.rescale
            (algebraMap ℚ (TauCeti.SymmetricFunction ℝ) (k.1 : ℚ)⁻¹ * g k.1)
            (PowerSeries.exp (TauCeti.SymmetricFunction ℝ)))) =
      ∏ k ∈ Finset.Icc 1 n, term g k := by
    intro g
    rw [← Finset.prod_attach (Finset.Icc 1 n) (term g)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
    have hmax : max k.1 1 = k.1 := max_eq_left hk1
    simp only [term, hmax]
  have hsplit : ∏ k ∈ Finset.Icc 1 n, term s k =
      PowerSeries.rescale (t • pSymGen 1) (PowerSeries.exp (TauCeti.SymmetricFunction ℝ)) *
        ∏ k ∈ Finset.Icc 1 n, term pSymGen k := by
    have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
    rw [← Finset.mul_prod_erase (Finset.Icc 1 n) (term s) h1mem,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) (term pSymGen) h1mem]
    have hs1 : term s 1 =
        PowerSeries.rescale (t • pSymGen 1) (PowerSeries.exp (TauCeti.SymmetricFunction ℝ)) *
          term pSymGen 1 := by
      simp only [term, max_self, PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one,
        inv_one, map_one, one_mul, s, ↓reduceIte]
      rw [show (1 + t) • pSymGen 1 = t • pSymGen 1 + pSymGen 1 by
        rw [add_smul, one_smul, add_comm]]
      exact (PowerSeries.exp_mul_exp_eq_exp_add (t • pSymGen 1) (pSymGen 1)).symm
    have hrest : ∏ k ∈ (Finset.Icc 1 n).erase 1, term s k =
        ∏ k ∈ (Finset.Icc 1 n).erase 1, term pSymGen k := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      dsimp only [term, s]
      rw [ite_eq_right hne1]
    rw [hs1, hrest, mul_assoc]
  have halg_rat : ∀ q : ℚ,
      algebraMap ℚ (TauCeti.SymmetricFunction ℝ) q =
        (q : ℝ) • (1 : TauCeti.SymmetricFunction ℝ) := fun q ↦ by
    change algebraMap ℝ (TauCeti.SymmetricFunction ℝ) (algebraMap ℚ ℝ q) = _
    rw [Algebra.algebraMap_eq_smul_one, eq_ratCast]
  have hcoeff_eq := congrArg (PowerSeries.coeff n) hsplit
  have hlhs : PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, term s k) =
      ∑ ρ : n.Partition,
        ((1 + t) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ)) •
          DirectSum.of _ n (stablePsumPartBases ℝ ρ) := by
    rw [← hterm_eq s, trunc_cycleIndex_eq n s le_rfl]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [halg_rat, smul_mul_assoc, one_mul, psumPart_prod_one_add, smul_smul,
      Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_comm]
  have hrhs : PowerSeries.coeff n
        (PowerSeries.rescale (t • pSymGen 1) (PowerSeries.exp (TauCeti.SymmetricFunction ℝ)) *
          ∏ k ∈ Finset.Icc 1 n, term pSymGen k) =
      ∑ j ∈ Finset.range (n + 1),
        (t ^ j / (j.factorial : ℝ)) •
          ((DirectSum.of _ 1 (stablePsum ℝ one_ne_zero) : TauCeti.SymmetricFunction ℝ) ^ j *
            DirectSum.of _ (n - j) (stableHsymm ℝ (n - j))) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc1 : PowerSeries.coeff j
          (PowerSeries.rescale (t • pSymGen 1)
            (PowerSeries.exp (TauCeti.SymmetricFunction ℝ))) =
        (t ^ j / (j.factorial : ℝ)) •
          (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero) : TauCeti.SymmetricFunction ℝ) ^ j := by
      rw [coeff_pow_rescale_exp, halg_rat, smul_pow, smul_mul_smul_comm, mul_one]
      congr 2
      push_cast; ring
    have hc2 : PowerSeries.coeff (n - j) (∏ k ∈ Finset.Icc 1 n, term pSymGen k) =
        DirectSum.of _ (n - j) (stableHsymm ℝ (n - j)) := by
      rw [← hterm_eq pSymGen, trunc_cycleIndex_eq n pSymGen (Nat.sub_le n j)]
      have hsum_eq : ∑ ρ : (n - j).Partition,
          algebraMap ℚ (TauCeti.SymmetricFunction ℝ) (zPart ρ : ℚ)⁻¹ *
            (ρ.parts.map pSymGen).prod =
          DirectSum.of _ (n - j)
            (∑ ρ : (n - j).Partition, ((zPart ρ : ℚ)⁻¹) • stablePsumPartBases ℝ ρ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [halg_rat, smul_mul_assoc, one_mul, psumPart_prod_id, Rat.cast_smul_eq_qsmul ℝ,
          DirectSum.of_smul]
      rw [hsum_eq, sum_inv_zPart_smul_stablePsumPart ℝ (n - j)]
    rw [hc1, hc2, smul_mul_assoc]
  rwa [hlhs, hrhs] at hcoeff_eq

/-- **Series expansion of the fixed-point transform** (`lem:Phi_lambda_series_expansion`):
for every partition `μ ⊢ n` and `t : ℝ`,
`Φ_μ(1 + t) = ∑_{j=0}^n (t^j / j!) A_{μ,j}`. -/
theorem fixedPointTransform_one_add {n : ℕ} (μ : n.Partition) (t : ℝ) :
    fixedPointTransform μ (1 + t) =
      ∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ) * phiSeriesCoeff μ j := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hμ : μ = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    subst hμ
    rw [fixedPointTransform_def, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Fintype.sum_subsingleton _ (Nat.Partition.indiscrete 0)]
    have hp0 : partMultiplicity (Nat.Partition.indiscrete 0) 1 = 0 := by
      simp [partMultiplicity_eq_count]
    have hz0 : zPart (Nat.Partition.indiscrete 0) = 1 := by
      simp [zPart_def]
    have hχ0 : spechtCharValue (Nat.Partition.indiscrete 0) (Nat.Partition.indiscrete 0) = 1 :=
      spechtCharValue_indiscrete 0 _
    rw [hp0, hz0, hχ0, pow_zero, Nat.cast_one, div_one, Int.cast_one, mul_one,
      phiSeriesCoeff_def, Nat.sub_zero, pow_zero, one_mul, stableHsymm_zero,
      show stableSymmetricOne ℝ = stableSchur ℝ (Nat.Partition.indiscrete 0) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      TauCeti.SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur, ite_eq_left rfl]
  · have hinner := congrArg
      (fun x ↦ TauCeti.SymmetricFunction.hallInner ℝ x (DirectSum.of _ n (stableSchur ℝ μ)))
      (cycleIndex_one_add_symm (Nat.pos_of_ne_zero hn0) t)
    rw [map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply] at hinner
    have hlhs : fixedPointTransform μ (1 + t) =
        ∑ ρ : n.Partition, TauCeti.SymmetricFunction.hallInner ℝ
          (((1 + t) ^ partMultiplicity ρ 1 / (zPart ρ : ℝ)) •
            DirectSum.of _ n (stablePsumPartBases ℝ ρ))
          (DirectSum.of _ n (stableSchur ℝ μ)) := by
      rw [fixedPointTransform_def]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        TauCeti.SymmetricFunction.hallInner_of_same,
        stableHallInner_stablePsumPart_stableSchur]
    rw [hlhs, hinner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, phiSeriesCoeff_def]

end CycleIndex

/-! ### Section 3.1c: Horizontal-Strip Formula and Bounds for `A_{λ,j}` -/

section HorizontalStrip

private theorem partitionEquivConjClasses_symm_mk_one (n : ℕ) :
    (partitionEquivConjClasses n).symm (ConjClasses.mk (1 : Equiv.Perm (Fin n))) =
      TauCeti.Nat.Partition.ones n := by
  refine Nat.Partition.ext ?_
  rw [parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition,
    Equiv.Perm.cycleType_one, Equiv.Perm.support_one, Finset.card_empty, Fintype.card_fin,
    Nat.sub_zero, zero_add, TauCeti.Nat.Partition.ones_parts]

/-- Evaluating the Specht character on the identity partition `(1^n)` gives `f^μ`. -/
theorem spechtCharValue_ones_right {n : ℕ} (μ : n.Partition) :
    spechtCharValue μ (TauCeti.Nat.Partition.ones n) =
      (standardCount (YoungDiagram.ofPartition μ) : ℤ) := by
  rw [← partitionEquivConjClasses_symm_mk_one, ← spechtChar_eq_value, spechtChar_one,
    finrank_spechtModule]

private theorem of_stablePsum_one_pow (R : Type*) [CommRing R] (j : ℕ) :
    (DirectSum.of _ 1 (stablePsum R one_ne_zero) : TauCeti.SymmetricFunction R) ^ j =
      DirectSum.of _ j (stablePsumPartBases R (TauCeti.Nat.Partition.ones j)) := by
  rw [SymmetricFunction.of_stablePsumPart_bases R (TauCeti.Nat.Partition.ones j)]
  have hcongr : Multiset.pmap
      (fun k hk ↦ (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
        TauCeti.SymmetricFunction R))
      (TauCeti.Nat.Partition.ones j).parts
      (fun _ hk ↦ (TauCeti.Nat.Partition.ones j).parts_pos hk) =
    (TauCeti.Nat.Partition.ones j).parts.map
      (fun _ ↦ (DirectSum.of _ 1 (stablePsum R one_ne_zero) :
        TauCeti.SymmetricFunction R)) := by
    rw [← Multiset.pmap_eq_map (fun k : ℕ ↦ 0 < k) _ _
      (fun _ hk ↦ (TauCeti.Nat.Partition.ones j).parts_pos hk)]
    refine Multiset.pmap_congr (TauCeti.Nat.Partition.ones j).parts fun k hkmem hk _ ↦ ?_
    rw [TauCeti.Nat.Partition.ones_parts] at hkmem
    obtain rfl := Multiset.eq_of_mem_replicate hkmem
    rfl
  rw [hcongr, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate, Multiset.prod_replicate]

/-- **Horizontal-strip expansion** (`lem:A_lambda_j bound`):
`A_{λ,j} = ∑_{ν ⊢ j, λ/ν horiz.} f^ν` for every `j : ℕ`. -/
theorem phiSeriesCoeff_eq_sum_interlacedBy {n : ℕ} (μ : n.Partition) (j : ℕ) :
    phiSeriesCoeff μ j =
      ∑ ν ∈ Finset.univ.filter (fun ν : j.Partition ↦
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)),
        (standardCount (YoungDiagram.ofPartition ν) : ℝ) := by
  by_cases hj : n < j
  · rw [phiSeriesCoeff_eq_zero_of_lt μ hj]
    symm
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hint := (Finset.mem_filter.mp hν).2
    have hle : (YoungDiagram.ofPartition ν).card ≤ (YoungDiagram.ofPartition μ).card :=
      Finset.card_le_card hint.le
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hle
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
    rw [phiSeriesCoeff_def, Nat.add_sub_cancel_left, of_stablePsum_one_pow,
      stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur,
      map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ (spechtCharValue ν (TauCeti.Nat.Partition.ones j)),
      DirectSum.of_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
      spechtCharValue_ones_right, Int.cast_natCast, smul_eq_mul,
      mul_comm (DirectSum.of _ j _), TauCeti.SymmetricFunction.hallInner_of_right,
      stableHallInner_stableSchur_right,
      stableSchurBasis_repr_of_stableHsymm_mul_of_stableSchur]
    split_ifs <;> ring

/-- Nonnegativity of the series coefficients `A_{μ,j}`. -/
theorem phiSeriesCoeff_nonneg {n : ℕ} (μ : n.Partition) (j : ℕ) : 0 ≤ phiSeriesCoeff μ j := by
  rw [phiSeriesCoeff_eq_sum_interlacedBy]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem rowLen_indiscrete (n i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen i =
      if i = 0 then n else 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Nat.Partition.indiscrete_parts hn0, Multiset.sort_singleton]
    cases i <;> rfl

/-- For `j ≤ n`, `phiSeriesCoeff (indiscrete n) j = 1`. -/
theorem phiSeriesCoeff_indiscrete {n j : ℕ} (hj : j ≤ n) :
    phiSeriesCoeff (Nat.Partition.indiscrete n) j = 1 := by
  rw [phiSeriesCoeff_eq_sum_interlacedBy]
  have hinter : ∀ ν : j.Partition,
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).InterlacedBy
        (YoungDiagram.ofPartition ν) ↔ ν = Nat.Partition.indiscrete j := by
    refine fun ν ↦ ⟨fun hint ↦ ?_, ?_⟩
    · refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
      have h0 : ∀ k, 0 < k → (YoungDiagram.ofPartition ν).rowLen k = 0 := fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have h1 := (YoungDiagram.interlacedBy_iff.mp hint k'.succ).2
        rw [rowLen_indiscrete, ite_eq_right (Nat.succ_ne_zero k')] at h1
        exact Nat.eq_zero_of_le_zero h1
      rcases eq_or_ne i 0 with rfl | hi0
      · have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ j + 1 := by
          rw [YoungDiagram.colLen_zero_ofPartition]
          exact ν.card_parts_le.trans (Nat.le_succ j)
        have hsum := (YoungDiagram.ofPartition ν).card_eq_sum_range_rowLen (N := j + 1) hcol
        rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ',
          Finset.sum_eq_zero (fun k _ ↦ h0 (k + 1) (Nat.succ_pos k)), zero_add] at hsum
        rw [← hsum, rowLen_indiscrete]
        simp
      · rw [h0 i (Nat.pos_of_ne_zero hi0), rowLen_indiscrete, ite_eq_right hi0]
    · rintro rfl
      rw [YoungDiagram.interlacedBy_iff]
      intro i
      rw [rowLen_indiscrete, rowLen_indiscrete, rowLen_indiscrete]
      cases i with
      | zero => simp [hj]
      | succ k => simp
  rw [Finset.sum_filter,
    Finset.sum_eq_single (Nat.Partition.indiscrete j)
      (fun ν _ hν ↦ ite_eq_right ((hinter ν).not.mpr hν))
      (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left ((hinter _).mpr rfl), ← finrank_spechtModule, finrank_spechtModule_indiscrete,
    Nat.cast_one]

/-- Fixed-point transform of the one-row partition `(n)`: `Φ_{(n)}(1 + t) = E_n(t)`. -/
theorem fixedPointTransform_indiscrete (n : ℕ) (t : ℝ) :
    fixedPointTransform (Nat.Partition.indiscrete n) (1 + t) = truncExp (n : ℤ) t := by
  rw [fixedPointTransform_one_add, truncExp_natCast]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [phiSeriesCoeff_indiscrete (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_one]

/-- Fixed-point transform of the one-row partition `(n)` evaluated at `a`: `Φ_{(n)}(a) = E_n(a-1)`.
-/
theorem fixedPointTransform_indiscrete_apply (n : ℕ) (a : ℝ) :
    fixedPointTransform (Nat.Partition.indiscrete n) a = truncExp (n : ℤ) (a - 1) := by
  simpa using fixedPointTransform_indiscrete n (a - 1)

private theorem interlacedBy_tailPartition_of_interlacedBy {n j : ℕ} {μ : n.Partition}
    {ν : j.Partition}
    (h : (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)) :
    (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition (tailPartition μ)) := by
  rw [YoungDiagram.interlacedBy_iff] at h ⊢
  intro i
  rw [rowLen_ofPartition_tailPartition]
  exact ⟨(h (i + 1)).2, (h i).1⟩

private theorem interlacedBy_iff_tailPartition_of_le_firstRowLen {n j : ℕ} {μ : n.Partition}
    {ν : j.Partition} (hj : j ≤ firstRowLen μ) :
    (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν) ↔
      (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition (tailPartition μ)) := by
  refine ⟨interlacedBy_tailPartition_of_interlacedBy, fun h ↦ ?_⟩
  rw [YoungDiagram.interlacedBy_iff] at h ⊢
  intro i
  cases i with
  | zero =>
    have h0 := (h 0).2
    rw [rowLen_ofPartition_tailPartition] at h0
    refine ⟨h0, ?_⟩
    rw [← firstRowLen_def μ, ← firstRowLen_def ν]
    exact (firstRowLen_le ν).trans hj
  | succ k =>
    have hk := (h k).1
    have hk1 := (h (k + 1)).2
    rw [rowLen_ofPartition_tailPartition] at hk hk1
    exact ⟨hk1, hk⟩

/-- Part 1 of `lem:A_lambda_j bound`: `A_{μ,j} = 0` for `j < tailSum μ`. -/
theorem phiSeriesCoeff_eq_zero_of_lt_tailSum {n : ℕ} (μ : n.Partition) {j : ℕ}
    (hj : j < tailSum μ) : phiSeriesCoeff μ j = 0 := by
  rw [phiSeriesCoeff_eq_sum_interlacedBy]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  have hint := interlacedBy_tailPartition_of_interlacedBy (Finset.mem_filter.mp hν).2
  have hle : (YoungDiagram.ofPartition (tailPartition μ)).card ≤
      (YoungDiagram.ofPartition ν).card := Finset.card_le_card hint.le
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hle
  omega

/-- Dimension identity for horizontal strips over `κ ⊢ d`:
`∑_{ν ⊢ d+r, ν/κ horiz.} f^ν = \binom{d+r}{d} f^κ`. -/
theorem sum_interlacedBy_standardCount {d : ℕ} (κ : d.Partition) (r : ℕ) :
    ∑ ν ∈ Finset.univ.filter (fun ν : (d + r).Partition ↦
        (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition κ)),
      standardCount (YoungDiagram.ofPartition ν) =
      (d + r).choose d * standardCount (YoungDiagram.ofPartition κ) := by
  classical
  let f : ClassFunction ℂ (Equiv.Perm (Fin d)) :=
    ClassFunction.ofCharacter (spechtModuleℂ κ).ρ
  let g : ClassFunction ℂ (Equiv.Perm (Fin r)) :=
    ClassFunction.ofCharacter (spechtModuleℂ (Nat.Partition.indiscrete r)).ρ
  let hOut : ClassFunction ℂ (Equiv.Perm (Fin (d + r))) := ClassFunction.outerIndProd f g
  have hch : stableFrobeniusCharacteristic (d + r) hOut =
      ∑ ν ∈ Finset.univ.filter (fun ν : (d + r).Partition ↦
          (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition κ)),
        DirectSum.of _ (d + r) (stableSchur ℂ ν) := by
    rw [stableFrobeniusCharacteristic_outerIndProd,
      stableFrobeniusCharacteristic_spechtCharacter,
      stableFrobeniusCharacteristic_spechtCharacter,
      show stableSchur ℂ (Nat.Partition.indiscrete r) = stableHsymm ℂ r from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      mul_comm]
    exact TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableSchur r κ
  let pOnes : TauCeti.SymmetricFunction ℂ :=
    DirectSum.of _ (d + r) (stablePsumPartBases ℂ (TauCeti.Nat.Partition.ones (d + r)))
  have hpair := congrArg (TauCeti.SymmetricFunction.hallInner ℂ pOnes) hch
  have hrhs : TauCeti.SymmetricFunction.hallInner ℂ pOnes
      (∑ ν ∈ Finset.univ.filter (fun ν : (d + r).Partition ↦
          (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition κ)),
        DirectSum.of _ (d + r) (stableSchur ℂ ν)) =
      ((∑ ν ∈ Finset.univ.filter (fun ν : (d + r).Partition ↦
          (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition κ)),
        standardCount (YoungDiagram.ofPartition ν) : ℕ) : ℂ) := by
    rw [map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [TauCeti.SymmetricFunction.hallInner_of_same,
      stableHallInner_stablePsumPart_stableSchur, spechtCharValue_ones_right, Int.cast_natCast]
  have hlhs1 : TauCeti.SymmetricFunction.hallInner ℂ pOnes
      (stableFrobeniusCharacteristic (d + r) hOut) = hOut.1 1 := by
    rw [stableFrobeniusCharacteristic_apply, TauCeti.SymmetricFunction.hallInner_of_same,
      stableHallInner_eq_hallInner (le_rfl : d + r ≤ d + r)]
    have hp : stableSymmetricProj ℂ (d + r) (d + r)
          (stablePsumPartBases ℂ (TauCeti.Nat.Partition.ones (d + r))) =
        ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ (TauCeti.Nat.Partition.ones (d + r)),
          psumPart_mem_symmetricHomogeneousSubmodule ℂ _⟩ :=
      Subtype.ext (coe_stableSymmetricProj_stablePsumPart_bases (d + r) _)
    have hfc : stableSymmetricProj ℂ (d + r) (d + r)
          (stableFrobeniusCharacteristicHomogeneous (d + r) hOut) =
        ((d + r).factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin (d + r)),
          hOut.1 π • ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ π.partition, by
            simpa [Fintype.card_fin] using
              psumPart_mem_symmetricHomogeneousSubmodule (σ := Fin (d + r)) ℂ π.partition⟩ := by
      apply Subtype.ext
      rw [coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous,
        frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin (d + r)) (by simp),
        Submodule.coe_smul, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul]
      exact frobeniusCharacteristic_eq_sum_psumPart (Fin (d + r)) (by simp) hOut
    rw [hp, hfc, map_smul, map_sum, smul_eq_mul]
    have hsum : (∑ π : Equiv.Perm (Fin (d + r)),
        hallInner (Fin (d + r)) ℂ (d + r)
          ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ (TauCeti.Nat.Partition.ones (d + r)),
            psumPart_mem_symmetricHomogeneousSubmodule ℂ _⟩
          (hOut.1 π • ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ π.partition, by
            simpa [Fintype.card_fin] using
              psumPart_mem_symmetricHomogeneousSubmodule (σ := Fin (d + r)) ℂ π.partition⟩)) =
        hOut.1 1 * ((d + r).factorial : ℂ) := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (d + r))) ?_
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [map_smul, smul_eq_mul,
          show (⟨MvPolynomial.psumPart (Fin (d + r)) ℂ (1 : Equiv.Perm (Fin (d + r))).partition, by
                simpa [Fintype.card_fin] using
                  psumPart_mem_symmetricHomogeneousSubmodule (σ := Fin (d + r)) ℂ
                    (1 : Equiv.Perm (Fin (d + r))).partition⟩ :
              symmetricHomogeneousSubmodule (Fin (d + r)) ℂ (d + r)) =
            ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ (TauCeti.Nat.Partition.ones (d + r)),
              psumPart_mem_symmetricHomogeneousSubmodule ℂ _⟩ from
            Subtype.ext (by
              simp only [MvPolynomial.psumPart, Equiv.Perm.parts_partition,
                Equiv.Perm.cycleType_one, Equiv.Perm.support_one, Finset.card_empty,
                Fintype.card_fin, Nat.sub_zero, zero_add, TauCeti.Nat.Partition.ones_parts]),
          hallInner_psumPart (by simp : d + r ≤ Fintype.card (Fin (d + r))),
          ite_eq_left rfl, ← partitionEquivConjClasses_symm_mk_one,
          zPart_partitionEquivConjClasses_symm_mk, zPart_partition_one, Fintype.card_fin]
      · intro π _ hπ1
        rw [map_smul, smul_eq_mul]
        have hpart : (⟨MvPolynomial.psumPart (Fin (d + r)) ℂ π.partition, by
                simpa [Fintype.card_fin] using
                  psumPart_mem_symmetricHomogeneousSubmodule (σ := Fin (d + r)) ℂ π.partition⟩ :
              symmetricHomogeneousSubmodule (Fin (d + r)) ℂ (d + r)) =
            ⟨MvPolynomial.psumPart (Fin (d + r)) ℂ
              ((partitionEquivConjClasses (d + r)).symm (ConjClasses.mk π)),
              psumPart_mem_symmetricHomogeneousSubmodule ℂ _⟩ :=
          Subtype.ext (by
            simp only [MvPolynomial.psumPart, parts_partitionEquivConjClasses_symm_mk])
        rw [hpart, hallInner_psumPart (by simp : d + r ≤ Fintype.card (Fin (d + r)))]
        have hne : TauCeti.Nat.Partition.ones (d + r) ≠
            (partitionEquivConjClasses (d + r)).symm (ConjClasses.mk π) := by
          intro hEq
          rw [← partitionEquivConjClasses_symm_mk_one,
            (partitionEquivConjClasses (d + r)).symm.injective.eq_iff,
            ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] at hEq
          exact hπ1 hEq
        rw [ite_eq_right hne, mul_zero]
    have hfac : ((d + r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d + r).factorial_ne_zero
    rw [hsum, ← mul_assoc, mul_comm _ (hOut.1 1), mul_assoc, inv_mul_cancel₀ hfac, mul_one]
  have hlhs2 : hOut.1 1 =
      (((d + r).choose d * standardCount (YoungDiagram.ofPartition κ) : ℕ) : ℂ) := by
    have hS : IsUnit (Nat.card (Equiv.Perm.finBlockSubgroup d r) : ℂ) := by
      rw [Equiv.Perm.natCard_finBlockSubgroup, isUnit_iff_ne_zero]
      exact Nat.cast_ne_zero.mpr (mul_ne_zero d.factorial_ne_zero r.factorial_ne_zero)
    rw [show hOut = ClassFunction.outerIndProd f g from rfl,
      ClassFunction.outerIndProd_apply, Subgroup.indClassFun_eq_natCard_inv_mul_sum _ hS
        (ClassFunction.comap _ (ClassFunction.externalProd f g)).2,
      Equiv.Perm.natCard_finBlockSubgroup]
    have hterm : ∀ x : Equiv.Perm (Fin (d + r)),
        (if h : x⁻¹ * 1 * x ∈ Equiv.Perm.finBlockSubgroup d r then
          (ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv d r).symm.toMonoidHom
            (ClassFunction.externalProd f g)).1 ⟨x⁻¹ * 1 * x, h⟩
        else 0) = f.1 1 * g.1 1 := fun x ↦ by
      have h1 : x⁻¹ * (1 : Equiv.Perm (Fin (d + r))) * x = 1 := by group
      have hmem : x⁻¹ * (1 : Equiv.Perm (Fin (d + r))) * x ∈ Equiv.Perm.finBlockSubgroup d r := by
        rw [h1]
        exact (Equiv.Perm.finBlockSubgroup d r).one_mem
      rw [dite_eq_left hmem]
      have heq : (⟨x⁻¹ * 1 * x, hmem⟩ : Equiv.Perm.finBlockSubgroup d r) = 1 := Subtype.ext h1
      rw [heq, ClassFunction.comap_apply, map_one,
        ClassFunction.externalProd_apply, Prod.fst_one, Prod.snd_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hf1 : f.1 1 = (standardCount (YoungDiagram.ofPartition κ) : ℂ) := by
      dsimp only [f]
      rw [ClassFunction.ofCharacter_apply, FDRep.character_ρ,
        character_spechtModuleℂ_intCast, spechtChar_one, finrank_spechtModule, Int.cast_natCast]
    have hg1 : g.1 1 = 1 := by
      dsimp only [g]
      rw [ClassFunction.ofCharacter_apply, FDRep.character_ρ,
        character_spechtModuleℂ_intCast, spechtChar_indiscrete, Int.cast_one]
    have hch_fac : (d + r).choose d * (d.factorial * r.factorial) = (d + r).factorial := by
      simpa [Nat.add_sub_cancel_left, mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d r)
    have hdiv : ((d.factorial * r.factorial : ℕ) : ℂ)⁻¹ * ((d + r).factorial : ℂ) =
        ((d + r).choose d : ℂ) := by
      have hne : ((d.factorial * r.factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero d.factorial_ne_zero r.factorial_ne_zero)
      rw [inv_mul_eq_iff_eq_mul₀ hne, ← Nat.cast_mul, mul_comm, hch_fac]
    rw [hf1, hg1, mul_one, ← mul_assoc, hdiv, Nat.cast_mul]
  rw [hlhs1, hlhs2] at hpair
  exact Nat.cast_injective (hpair.trans hrhs).symm

/-- Part 2a of `lem:A_lambda_j bound`: `A_{μ,j} ≤ \binom{j}{d} f^{\overline{μ}}` for `j ≥ d`. -/
theorem phiSeriesCoeff_le_choose_mul_standardCount_tailPartition {n : ℕ} (μ : n.Partition)
    {j : ℕ} (hj : tailSum μ ≤ j) :
    phiSeriesCoeff μ j ≤
      (j.choose (tailSum μ) : ℝ) *
        (standardCount (YoungDiagram.ofPartition (tailPartition μ)) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [phiSeriesCoeff_eq_sum_interlacedBy]
  have hsub : Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)) ⊆
      Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
        (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition (tailPartition μ))) :=
    fun ν hν ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ν,
      interlacedBy_tailPartition_of_interlacedBy (Finset.mem_filter.mp hν).2⟩
  calc ∑ ν ∈ Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)),
        (standardCount (YoungDiagram.ofPartition ν) : ℝ)
      ≤ ∑ ν ∈ Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
          (YoungDiagram.ofPartition ν).InterlacedBy (YoungDiagram.ofPartition (tailPartition μ))),
        (standardCount (YoungDiagram.ofPartition ν) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    _ = ((tailSum μ + r).choose (tailSum μ) : ℝ) *
          (standardCount (YoungDiagram.ofPartition (tailPartition μ)) : ℝ) := by
        exact_mod_cast sum_interlacedBy_standardCount (tailPartition μ) r

/-- Part 2b of `lem:A_lambda_j bound`: equality `A_{μ,j} = \binom{j}{d} f^{\overline{μ}}` when
`tailSum μ ≤ j ≤ firstRowLen μ`. -/
theorem phiSeriesCoeff_eq_choose_mul_standardCount_tailPartition {n : ℕ} (μ : n.Partition)
    {j : ℕ} (hj_lo : tailSum μ ≤ j) (hj_hi : j ≤ firstRowLen μ) :
    phiSeriesCoeff μ j =
      (j.choose (tailSum μ) : ℝ) *
        (standardCount (YoungDiagram.ofPartition (tailPartition μ)) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj_lo
  rw [phiSeriesCoeff_eq_sum_interlacedBy]
  have hcongr : Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)) =
      Finset.univ.filter (fun ν : (tailSum μ + r).Partition ↦
        (YoungDiagram.ofPartition ν).InterlacedBy
          (YoungDiagram.ofPartition (tailPartition μ))) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact interlacedBy_iff_tailPartition_of_le_firstRowLen hj_hi
  rw [hcongr]
  exact_mod_cast sum_interlacedBy_standardCount (tailPartition μ) r

/-- Removing the first row does not increase the number of standard Young tableaux:
`f^{\overline{μ}} ≤ f^μ`. -/
theorem standardCount_tailPartition_le {n : ℕ} (μ : n.Partition) :
    standardCount (YoungDiagram.ofPartition (tailPartition μ)) ≤
      standardCount (YoungDiagram.ofPartition μ) := by
  let D := YoungDiagram.ofPartition μ
  let D' := YoungDiagram.ofPartition (tailPartition μ)
  let ℓ := firstRowLen μ
  have hℓn : ℓ + tailSum μ = n := firstRowLen_add_tailSum μ
  have hD_card : D.card = n := YoungDiagram.card_ofPartition μ
  have hD'_card : D'.card = tailSum μ := YoungDiagram.card_ofPartition (tailPartition μ)
  have hmem_row0 : ∀ {j : ℕ}, (0, j) ∈ D ↔ j < ℓ := fun {j} ↦ by
    dsimp only [D, ℓ]
    rw [YoungDiagram.mem_iff_lt_rowLen, firstRowLen_def]
  have hmem_succ : ∀ {i j : ℕ}, (i + 1, j) ∈ D ↔ (i, j) ∈ D' := fun {i j} ↦ by
    dsimp only [D, D']
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_ofPartition_tailPartition]
  let f : StandardYoungTableau D' → ↥D.cells → Fin n := fun T c ↦
    if hc : c.1.1 = 0 then
      ⟨c.1.2, (hmem_row0.mp (hc ▸ c.2)).trans_le (by omega)⟩
    else
      let c' : ↥D'.cells := ⟨(c.1.1 - 1, c.1.2), hmem_succ.mp (by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]
        exact c.2)⟩
      ⟨ℓ + (T c').val, by
        have hlt : (T c').val < tailSum μ := lt_of_lt_of_eq (T c').isLt hD'_card
        omega⟩
  have hf_inj : ∀ T : StandardYoungTableau D', Function.Injective (f T) := by
    intro T c₁ c₂ hEq
    have hval := congrArg Fin.val hEq
    by_cases h1 : c₁.1.1 = 0 <;> by_cases h2 : c₂.1.1 = 0
    · simp only [f, dite_eq_left h1, dite_eq_left h2] at hval
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) hval)
    · exfalso
      simp only [f, dite_eq_left h1, dite_eq_right h2] at hval
      have hlt : c₁.1.2 < ℓ := hmem_row0.mp (h1 ▸ c₁.2)
      omega
    · exfalso
      simp only [f, dite_eq_right h1, dite_eq_left h2] at hval
      have hlt : c₂.1.2 < ℓ := hmem_row0.mp (h2 ▸ c₂.2)
      omega
    · simp only [f, dite_eq_right h1, dite_eq_right h2] at hval
      have hTval : T ⟨(c₁.1.1 - 1, c₁.1.2), _⟩ = T ⟨(c₂.1.1 - 1, c₂.1.2), _⟩ :=
        Fin.ext (by omega)
      have hcell := congrArg (fun x : ↥D'.cells ↦ x.1) (T.injective hTval)
      have hfst := congrArg Prod.fst hcell
      have hsnd := congrArg Prod.snd hcell
      dsimp only at hfst hsnd
      exact Subtype.ext (Prod.ext (by omega) hsnd)
  have hf_bij : ∀ T : StandardYoungTableau D', Function.Bijective (f T) := fun T ↦
    (Fintype.bijective_iff_injective_and_card (f T)).mpr ⟨hf_inj T, by
      rw [Fintype.card_coe]
      change D.card = Fintype.card (Fin n)
      rw [hD_card, Fintype.card_fin]⟩
  let toTab : StandardYoungTableau D' → YoungTableau D := fun T ↦
    (Equiv.ofBijective (f T) (hf_bij T)).trans
      (Fin.castOrderIso hD_card.symm).toEquiv
  let extendT : StandardYoungTableau D' → StandardYoungTableau D := fun T ↦
    { toTableau := toTab T
      row_strict' := fun {i j₁ j₂} hlt hcell ↦ by
        simp only [toTab, Equiv.trans_apply, Equiv.ofBijective_apply, RelIso.coe_fn_toEquiv,
          Fin.castOrderIso_apply, Fin.lt_def, Fin.val_cast]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [f, dite_eq_left (rfl : (0 : ℕ) = 0)]
          exact hlt
        · simp only [f, dite_eq_right hi0, add_lt_add_iff_left, Fin.val_fin_lt]
          have hcell' : (i - 1, j₂) ∈ D' := hmem_succ.mp (by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
            exact hcell)
          exact T.row_strict hlt hcell'
      col_strict' := fun {i₁ i₂ j} hlt hcell ↦ by
        simp only [toTab, Equiv.trans_apply, Equiv.ofBijective_apply, RelIso.coe_fn_toEquiv,
          Fin.castOrderIso_apply, Fin.lt_def, Fin.val_cast]
        rcases eq_or_ne i₁ 0 with rfl | hi1
        · have hi2 : i₂ ≠ 0 := by omega
          have hjℓ : j < ℓ := hmem_row0.mp (D.up_left_mem (Nat.zero_le i₂) le_rfl hcell)
          simp only [f, dite_eq_left (rfl : (0 : ℕ) = 0), dite_eq_right hi2]
          omega
        · have hi2 : i₂ ≠ 0 := by omega
          simp only [f, dite_eq_right hi1, dite_eq_right hi2, add_lt_add_iff_left, Fin.val_fin_lt]
          have hcell' : (i₂ - 1, j) ∈ D' := hmem_succ.mp (by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi2)]
            exact hcell)
          exact T.col_strict (by omega : i₁ - 1 < i₂ - 1) hcell' }
  have hext_inj : Function.Injective extendT := by
    intro T₁ T₂ hEq
    refine StandardYoungTableau.ext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_
    have hcell : (i + 1, j) ∈ D := hmem_succ.mpr hij
    have hval := congrArg (fun T : StandardYoungTableau D ↦ (T ⟨(i + 1, j), hcell⟩).val) hEq
    have hval1 : (extendT T₁ ⟨(i + 1, j), hcell⟩).val = ℓ + (T₁ ⟨(i, j), hij⟩).val := by
      change (toTab T₁ ⟨(i + 1, j), hcell⟩).val = _
      simp only [toTab, Equiv.trans_apply, Equiv.ofBijective_apply, RelIso.coe_fn_toEquiv,
        Fin.castOrderIso_apply, Fin.val_cast, f, dite_eq_right (Nat.succ_ne_zero i)]
      rfl
    have hval2 : (extendT T₂ ⟨(i + 1, j), hcell⟩).val = ℓ + (T₂ ⟨(i, j), hij⟩).val := by
      change (toTab T₂ ⟨(i + 1, j), hcell⟩).val = _
      simp only [toTab, Equiv.trans_apply, Equiv.ofBijective_apply, RelIso.coe_fn_toEquiv,
        Fin.castOrderIso_apply, Fin.val_cast, f, dite_eq_right (Nat.succ_ne_zero i)]
      rfl
    rw [hval1, hval2] at hval
    exact Fin.ext (by omega)
  rw [standardCount_def, standardCount_def]
  exact Fintype.card_le_of_injective extendT hext_inj

/-- For `t ≥ 1`, `Φ_μ(t) ≥ 0`. -/
theorem fixedPointTransform_nonneg_of_one_le {n : ℕ} (μ : n.Partition) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ fixedPointTransform μ t := by
  rw [show t = 1 + (t - 1) by ring, fixedPointTransform_one_add]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (phiSeriesCoeff_nonneg μ j)
  exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht) j) (Nat.cast_nonneg _)

end HorizontalStrip

end Papers.arxiv_2609_21645
