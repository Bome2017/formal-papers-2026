module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09057.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy–Schwarz Multiplier Reduction and Integral Estimates for the Upper Bound

This module formalizes the Cauchy–Schwarz multiplier reduction of Section 2 (lines 302–327),
Remark 2 (lines 380–383), and the sum-integral estimates `\eqref{S13}` and `\eqref{S16}`
(lines 355–403) used in proving the upper bound in Theorem `\ref{th2}`.

## Main declarations

* `Papers.arxiv_2606_09057.weightedHardyConst_le_of_mul_seq`:
  Cauchy–Schwarz reduction $d(n, \epsilon) \le \max_{1 \le i \le n} M_i$ for any nonzero
  multiplier sequence $\mu_1, \dots, \mu_n$.
* `Papers.arxiv_2606_09057.weightedHardyConst_le_four_div_sq`:
  Remark 2 bound $d(n, \epsilon) \le \beta^{-2} = (2 / (1 - \epsilon))^2$ via
  $\mu_i = i^{(\beta-1)/2}$.
* `Papers.arxiv_2606_09057.majorantSumOne_le`:
  bound `\eqref{S13}` on $M_1 = \sum_{k=i}^n k^{-(1+2\beta)} \sum_{j=1}^k j^{\beta-1}$.
* `Papers.arxiv_2606_09057.integral_rpow_mul_log_sq`:
  exact evaluation $\int_1^{k+1} x^{\beta-1} \ln^2 x\,dx$.
* `Papers.arxiv_2606_09057.majorantSumTwo_ge`:
  lower bound `\eqref{S16}` on $A \ln^2(n+1) M_2$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Section 2 (lines 302–327): `weightedHardyConst_le_of_mul_seq`.
  - Section 2, Remark 2 (lines 380–383): `weightedHardyConst_le_four_div_sq`.
  - Section 2 (lines 355–378, Eq. `\eqref{S13}`): `majorantSumOne_le`.
  - Section 2 (lines 385–403, Eq. `\eqref{S16}`): `integral_rpow_mul_log_sq`,
    `majorantSumTwo_ge`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_09057

/-- Cauchy–Schwarz multiplier reduction (Section 2, lines 302–327): if $\mu_i \ne 0$ for all
$1 \le i \le n$ and $\beta = (1 - \epsilon) / 2$, then $d(n, \epsilon) \le B$ whenever
$i^{2\beta - 1} \mu_i^{-2} \sum_{k=i}^n k^{-(2\beta + 1)} \sum_{j=1}^k \mu_j^2 \le B$ for every
$1 \le i \le n$. -/
theorem weightedHardyConst_le_of_mul_seq {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ} (_hB : 0 ≤ B) {μ : ℕ → ℝ}
    (hμ : ∀ i ∈ Finset.Icc 1 n, μ i ≠ 0)
    (hM : ∀ i ∈ Finset.Icc 1 n,
      (i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
        (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) *
          ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2) ≤ B) :
    weightedHardyConst n ε ≤ B := by
  refine weightedHardyConst_le_of_isWeightedHardyConst hn ?_
  rw [isWeightedHardyConst_iff]
  intro a
  rw [weightedHardyLhs_def, weightedHardyRhs_def]
  have hcs_term : ∀ k ∈ Finset.Icc 1 n,
      ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε ≤
      ∑ i ∈ Finset.Icc 1 k,
        (a i) ^ 2 * (i : ℝ) ^ ε *
          ((i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
            ((k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) * ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcs : (∑ j ∈ Finset.Icc 1 k, a j) ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2) * ∑ i ∈ Finset.Icc 1 k, (a i / μ i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k) μ (fun i ↦ a i / μ i)
      have hcongr : ∑ j ∈ Finset.Icc 1 k, μ j * (a j / μ j) = ∑ j ∈ Finset.Icc 1 k, a j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hkn hj
        exact mul_div_cancel₀ _ (hμ j hj_mem)
      rwa [hcongr] at h
    have hpow_k : (k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) = (k : ℝ) ^ ε / (k : ℝ) ^ 2 := by
      have hexp : -(2 * ((1 - ε) / 2) + 1) = ε - 2 := by ring
      rw [hexp, Real.rpow_sub hk_pos, Real.rpow_two]
    calc ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε
        = (∑ j ∈ Finset.Icc 1 k, a j) ^ 2 * ((k : ℝ) ^ ε / (k : ℝ) ^ 2) := by
          rw [div_pow]; ring
      _ ≤ ((∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2) * ∑ i ∈ Finset.Icc 1 k, (a i / μ i) ^ 2) *
            ((k : ℝ) ^ ε / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = ∑ i ∈ Finset.Icc 1 k,
            (a i) ^ 2 * (i : ℝ) ^ ε *
              ((i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
                ((k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) * ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by
          rw [Finset.mul_sum, Finset.sum_mul, hpow_k]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp hi).1; omega)
          have hpow_i : (i : ℝ) ^ ε * (i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) = 1 := by
            rw [← Real.rpow_add hi_pos]
            have : ε + (2 * ((1 - ε) / 2) - 1) = 0 := by ring
            rw [this, Real.rpow_zero]
          rw [div_eq_mul_inv, mul_pow]
          calc (∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2) * ((a i) ^ 2 * (μ i)⁻¹ ^ 2) *
                ((k : ℝ) ^ ε / (k : ℝ) ^ 2)
              = (a i) ^ 2 * 1 * ((μ i)⁻¹ ^ 2 * ((k : ℝ) ^ ε / (k : ℝ) ^ 2 *
                  ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by ring
            _ = (a i) ^ 2 * ((i : ℝ) ^ ε * (i : ℝ) ^ (2 * ((1 - ε) / 2) - 1)) *
                  ((μ i)⁻¹ ^ 2 * ((k : ℝ) ^ ε / (k : ℝ) ^ 2 *
                    ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by rw [hpow_i]
            _ = (a i) ^ 2 * (i : ℝ) ^ ε *
                  ((i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
                    ((k : ℝ) ^ ε / (k : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by ring
  let term : ℕ → ℕ → ℝ := fun k i ↦
    (a i) ^ 2 * (i : ℝ) ^ ε *
      ((i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
        ((k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) * ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2))
  calc ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε
      ≤ ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k, term k i :=
        Finset.sum_le_sum hcs_term
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, (if i ≤ k then term k i else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (if i ≤ k then term k i else 0) :=
        Finset.sum_comm (s := Finset.Icc 1 n) (t := Finset.Icc 1 n)
          (f := fun k i ↦ if i ≤ k then term k i else 0)
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc i n, term k i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    _ = ∑ i ∈ Finset.Icc 1 n,
          (a i) ^ 2 * (i : ℝ) ^ ε *
            ((i : ℝ) ^ (2 * ((1 - ε) / 2) - 1) * (μ i)⁻¹ ^ 2 *
              (∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(2 * ((1 - ε) / 2) + 1)) *
                ∑ j ∈ Finset.Icc 1 k, (μ j) ^ 2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [term]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (a i) ^ 2 * (i : ℝ) ^ ε * B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left (hM i hi)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg i) ε))
    _ = B * ∑ i ∈ Finset.Icc 1 n, (a i) ^ 2 * (i : ℝ) ^ ε := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma rpow_sub_one_sum_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1) ≤ ((k : ℝ) ^ β + β - 1) / β := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [div_self hβ0.ne']
  | succ m hm ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [Finset.sum_Icc_succ_top hm1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h_int : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (β - 1) =
        (((m + 1 : ℕ) : ℝ) ^ β - (m : ℝ) ^ β) / β := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ x ^ β / β) (f' := fun x : ℝ ↦ x ^ (β - 1))
        (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
        (fun x hx ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
          have hd := (Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')).div_const β
          refine hd.congr_deriv ?_
          field_simp [hβ0.ne'])
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
          exact (Real.continuousAt_rpow_const x (β - 1) (Or.inl hx_pos.ne')).continuousWithinAt))
      rw [hftc, sub_div]
    have h_le_int : ((m + 1 : ℕ) : ℝ) ^ (β - 1) ≤
        ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (β - 1) := by
      have hc : ((m + 1 : ℕ) : ℝ) ^ (β - 1) =
          ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (β - 1) := by
        simp
      rw [hc]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
          exact (Real.continuousAt_rpow_const x (β - 1) (Or.inl hx_pos.ne')).continuousWithinAt)) ?_
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by linarith)
    rw [h_int] at h_le_int
    have hadd : ((m : ℝ) ^ β + β - 1) / β + (((m + 1 : ℕ) : ℝ) ^ β - (m : ℝ) ^ β) / β =
        (((m + 1 : ℕ) : ℝ) ^ β + β - 1) / β := by ring
    linarith

private noncomputable def gFun (β x : ℝ) : ℝ :=
  (x ^ β + β - 1) / x ^ (1 + 2 * β)

private lemma antitoneOn_gFun {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β ≤ 1 / 2) :
    AntitoneOn (gFun β) (Set.Ici 1) := by
  have h_eq : ∀ x : ℝ, 0 < x → gFun β x = x ^ (-1 - β) + (β - 1) * x ^ (-1 - 2 * β) := by
    intro x hx
    simp only [gFun]
    have hp1 : x ^ β / x ^ (1 + 2 * β) = x ^ (-1 - β) := by
      rw [← Real.rpow_sub hx]; congr 1; ring
    have hp2 : (β - 1) / x ^ (1 + 2 * β) = (β - 1) * x ^ (-1 - 2 * β) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]; congr 2; ring
    rw [add_sub_assoc, add_div, hp1, hp2]
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    change ContinuousWithinAt (fun t : ℝ ↦ (t ^ β + β - 1) / t ^ (1 + 2 * β)) (Set.Ici 1) x
    have hc1 := ((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).add
      (continuousAt_const (y := β))).sub (continuousAt_const (y := (1 : ℝ)))
    have hc2 := Real.continuousAt_rpow_const x (1 + 2 * β) (Or.inl hx_pos.ne')
    exact (hc1.div hc2 (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    change DifferentiableWithinAt ℝ (fun t : ℝ ↦ (t ^ β + β - 1) / t ^ (1 + 2 * β))
      (interior (Set.Ici 1)) x
    have hd1 := ((Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')).add
      (hasDerivAt_const x β)).sub (hasDerivAt_const x 1)
    have hd2 := Real.hasDerivAt_rpow_const (x := x) (p := 1 + 2 * β) (Or.inl hx_pos.ne')
    exact (hd1.div hd2 (Real.rpow_pos_of_pos hx_pos _).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hd1 := Real.hasDerivAt_rpow_const (x := x) (p := -1 - β) (Or.inl hx_pos.ne')
    have hd2 := (Real.hasDerivAt_rpow_const (x := x) (p := -1 - 2 * β)
      (Or.inl hx_pos.ne')).const_mul (β - 1)
    have hd := hd1.add hd2
    have h_nhds : gFun β =ᶠ[nhds x] fun t ↦ t ^ (-1 - β) + (β - 1) * t ^ (-1 - 2 * β) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun t ht ↦ h_eq t ht
    rw [(hd.congr_of_eventuallyEq h_nhds).deriv]
    have hpow : x ^ (-1 - β - 1) = x ^ β * x ^ (-1 - 2 * β - 1) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [hpow]
    have hfac : (-1 - β) * (x ^ β * x ^ (-1 - 2 * β - 1)) +
          (β - 1) * ((-1 - 2 * β) * x ^ (-1 - 2 * β - 1)) =
        x ^ (-1 - 2 * β - 1) * (-(1 + β) * x ^ β + (1 - β) * (1 + 2 * β)) := by ring
    rw [hfac]
    have hxβ_ge : 1 ≤ x ^ β := Real.one_le_rpow hx.le hβ0.le
    have hneg : -(1 + β) * x ^ β + (1 - β) * (1 + 2 * β) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx_pos.le _) hneg

/-- Upper bound `\eqref{S13}` on $M_1 = \sum_{k=i}^n k^{-(1+2\beta)}\sum_{j=1}^k j^{\beta-1}$
(Section 2, lines 355–378). -/
theorem majorantSumOne_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) {i n : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (-(1 + 2 * β)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1) ≤
      1 / (β ^ 2 * (i : ℝ) ^ β) -
        1 / β ^ 2 * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hin_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
  have h1 : ∑ k ∈ Finset.Icc i n,
        (k : ℝ) ^ (-(1 + 2 * β)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1) ≤
      (1 / β) * ∑ k ∈ Finset.Icc i n, gFun β (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans hi1 (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hinner := rpow_sub_one_sum_le hβ0 hβ1 hk1
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hk_pos.le (-(1 + 2 * β)))
    refine hmul.trans_eq ?_
    simp only [gFun]
    rw [Real.rpow_neg hk_pos.le]
    ring
  have hant := antitoneOn_gFun hβ0 hβ1
  have hg_int : ∑ k ∈ Finset.Icc i n, gFun β (k : ℝ) ≤
      gFun β (i : ℝ) + ∫ x in (i : ℝ)..(n : ℝ), gFun β x := by
    have h_split : Finset.Icc i n = insert i (Finset.Ioc i n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [h_split, Finset.sum_insert (by simp)]
    have h_ind : ∀ m : ℕ, i ≤ m →
        ∑ k ∈ Finset.Ioc i m, gFun β (k : ℝ) ≤ ∫ x in (i : ℝ)..(m : ℝ), gFun β x := by
      intro m him
      induction m, him using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h_ioc : Finset.Ioc i (m + 1) = insert (m + 1) (Finset.Ioc i m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [h_ioc, Finset.sum_insert (by simp)]
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := le_trans hi_ge1 (by exact_mod_cast hm)
        have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
        have hcont : ContinuousOn (gFun β) (Set.Icc (i : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
          change ContinuousWithinAt (fun t : ℝ ↦ (t ^ β + β - 1) / t ^ (1 + 2 * β))
            (Set.Icc (i : ℝ) ((m + 1 : ℕ) : ℝ)) x
          exact ((((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).add
            continuousAt_const).sub continuousAt_const).div
            (Real.continuousAt_rpow_const x (1 + 2 * β) (Or.inl hx_pos.ne'))
            (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
        have h_adj : ∫ x in (i : ℝ)..((m + 1 : ℕ) : ℝ), gFun β x =
            (∫ x in (i : ℝ)..(m : ℝ), gFun β x) +
              (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), gFun β x) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le (by exact_mod_cast hm)]
              exact hcont.mono (Set.Icc_subset_Icc_right (by push_cast; linarith))))
            (ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le (by push_cast; linarith)]
              exact hcont.mono (Set.Icc_subset_Icc_left (by exact_mod_cast hm))))).symm
        have h_step_int : gFun β ((m + 1 : ℕ) : ℝ) ≤
            ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), gFun β x := by
          have hc : gFun β ((m + 1 : ℕ) : ℝ) =
              ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), gFun β ((m + 1 : ℕ) : ℝ) := by simp
          rw [hc]
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            intervalIntegrable_const
            (ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le (by push_cast; linarith)]
              exact hcont.mono (Set.Icc_subset_Icc_left (by exact_mod_cast hm)))) ?_
          intro x hx
          exact hant (le_trans hm_ge1 hx.1)
            (le_trans hm_ge1 (by push_cast; linarith)) hx.2
        linarith
    linarith [h_ind n hin]
  have hint_eval : ∫ x in (i : ℝ)..(n : ℝ), gFun β x =
      1 / (β * (i : ℝ) ^ β) + (β - 1) / (2 * β * (i : ℝ) ^ (2 * β)) -
        1 / β * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by
    set G : ℝ → ℝ := fun x ↦ -(1 / (β * x ^ β)) - (β - 1) / (2 * β * x ^ (2 * β))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (f' := gFun β)
      (a := (i : ℝ)) (b := (n : ℝ))
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hin_real] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
        have hd1 := ((Real.hasDerivAt_rpow_const (x := x) (p := -β)
          (Or.inl hx_pos.ne')).const_mul (-(1 / β)))
        have hd2 := ((Real.hasDerivAt_rpow_const (x := x) (p := -(2 * β))
          (Or.inl hx_pos.ne')).const_mul (-((β - 1) / (2 * β))))
        have h_nhds : G =ᶠ[nhds x] fun t ↦
            -(1 / β) * t ^ (-β) + -((β - 1) / (2 * β)) * t ^ (-(2 * β)) := by
          refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun t ht ↦ ?_
          dsimp [G]
          rw [Real.rpow_neg ht.le, Real.rpow_neg ht.le]
          ring
        refine ((hd1.add hd2).congr_of_eventuallyEq h_nhds).congr_deriv ?_
        simp only [gFun]
        have hpow1 : x ^ (-β - 1) = x ^ β / x ^ (1 + 2 * β) := by
          rw [← Real.rpow_sub hx_pos]; congr 1; ring
        have hpow2 : x ^ (-(2 * β) - 1) = 1 / x ^ (1 + 2 * β) := by
          rw [one_div, ← Real.rpow_neg hx_pos.le]; congr 1; ring
        rw [hpow1, hpow2]
        field_simp [hβ0.ne']
        ring)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hin_real]
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
        change ContinuousWithinAt (fun t : ℝ ↦ (t ^ β + β - 1) / t ^ (1 + 2 * β))
          (Set.Icc (i : ℝ) (n : ℝ)) x
        exact ((((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).add
          continuousAt_const).sub continuousAt_const).div
          (Real.continuousAt_rpow_const x (1 + 2 * β) (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt))
    rw [hftc]
    dsimp [G]
    ring
  have hg1_nonpos : gFun β (i : ℝ) + (β - 1) / (2 * β * (i : ℝ) ^ (2 * β)) ≤ 0 := by
    simp only [gFun]
    have hpow : (i : ℝ) ^ (1 + 2 * β) = (i : ℝ) * (i : ℝ) ^ (2 * β) := by
      rw [← Real.rpow_one_add' hi_pos.le (by positivity)]
    have h_rew : ((i : ℝ) ^ β + β - 1) / (i : ℝ) ^ (1 + 2 * β) +
          (β - 1) / (2 * β * (i : ℝ) ^ (2 * β)) =
        ((i : ℝ) ^ β + β - 1 + (β - 1) / (2 * β) * (i : ℝ)) / (i : ℝ) ^ (1 + 2 * β) := by
      rw [hpow]
      have hi_ne : (i : ℝ) ≠ 0 := hi_pos.ne'
      have h2β_ne : (i : ℝ) ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hi_pos _).ne'
      field_simp [hβ0.ne', hi_ne, h2β_ne]
    rw [h_rew]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg hi_pos.le _)
    have h_at1 : (1 : ℝ) ^ β + β - 1 + (β - 1) / (2 * β) * 1 ≤ 0 := by
      rw [Real.one_rpow]
      have : 1 + β - 1 + (β - 1) / (2 * β) * 1 = (2 * β - 1) * (β + 1) / (2 * β) := by
        field_simp [hβ0.ne']; ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)
    have h_ant1 :
        AntitoneOn (fun x : ℝ ↦ x ^ β + β - 1 + (β - 1) / (2 * β) * x) (Set.Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
      · intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
        have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ β + β - 1) x :=
          ((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).add continuousAt_const).sub
            continuousAt_const
        have hc2 : ContinuousAt (fun t : ℝ ↦ (β - 1) / (2 * β) * t) x :=
          continuousAt_const.mul continuousAt_id
        exact (hc1.add hc2).continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := lt_trans zero_lt_one hx
        have hd_p := Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ β + β - 1 + (β - 1) / (2 * β) * t)
            (β * x ^ (β - 1) + (β - 1) / (2 * β) * 1) x :=
          (((hd_p.add (hasDerivAt_const x β)).sub (hasDerivAt_const x 1)).add
            ((hasDerivAt_id' x).const_mul ((β - 1) / (2 * β)))).congr_deriv (by ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := lt_trans zero_lt_one hx
        have hd_p := Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ β + β - 1 + (β - 1) / (2 * β) * t)
            (β * x ^ (β - 1) + (β - 1) / (2 * β) * 1) x :=
          (((hd_p.add (hasDerivAt_const x β)).sub (hasDerivAt_const x 1)).add
            ((hasDerivAt_id' x).const_mul ((β - 1) / (2 * β)))).congr_deriv (by ring)
        rw [hd.deriv]
        have hxp : x ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
        have hle1 : β * x ^ (β - 1) + (β - 1) / (2 * β) ≤ β * 1 + (β - 1) / (2 * β) := by nlinarith
        have h1_nonpos : β * 1 + (β - 1) / (2 * β) ≤ 0 := by
          have : β * 1 + (β - 1) / (2 * β) = (2 * β - 1) * (β + 1) / (2 * β) := by
            field_simp [hβ0.ne']; ring
          rw [this]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
    exact (h_ant1 le_rfl hi_ge1 hi_ge1).trans h_at1
  have h_sum_le : ∑ k ∈ Finset.Icc i n, gFun β (k : ℝ) ≤
      1 / (β * (i : ℝ) ^ β) - 1 / β * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by
    linarith [hg_int, hint_eval, hg1_nonpos]
  calc ∑ k ∈ Finset.Icc i n,
        (k : ℝ) ^ (-(1 + 2 * β)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1)
      ≤ (1 / β) * ∑ k ∈ Finset.Icc i n, gFun β (k : ℝ) := h1
    _ ≤ (1 / β) * (1 / (β * (i : ℝ) ^ β) -
          1 / β * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β)))) :=
        mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = 1 / (β ^ 2 * (i : ℝ) ^ β) -
          1 / β ^ 2 * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by ring

/-- Remark 2 (Section 2, lines 380–383): taking $\mu_i = i^{(\beta - 1)/2}$ yields
$d(n, \epsilon) \le \beta^{-2} = \left(\frac{2}{1 - \epsilon}\right)^2$ for all $n \ge 1$ and
$0 \le \epsilon < 1$. -/
theorem weightedHardyConst_le_four_div_sq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (_hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    weightedHardyConst n ε ≤ (2 / (1 - ε)) ^ 2 := by
  set β : ℝ := (1 - ε) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 / 2 := by dsimp [β]; linarith
  have hsq : (2 / (1 - ε)) ^ 2 = 1 / β ^ 2 := by
    dsimp [β]; field_simp [hβ0.ne']
  rw [hsq]
  refine weightedHardyConst_le_of_mul_seq hn (by positivity)
    (μ := fun i : ℕ ↦ (i : ℝ) ^ ((β - 1) / 2)) (fun i hi ↦ ?_) ?_
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by
      have := (Finset.mem_Icc.mp hi).1; omega)
    exact (Real.rpow_pos_of_pos hi_pos _).ne'
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ_sq : ∀ j : ℕ, 0 < j → ((j : ℝ) ^ ((β - 1) / 2)) ^ 2 = (j : ℝ) ^ (β - 1) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
      congr 1; push_cast; ring
    have hsum_eq : ∑ k ∈ Finset.Icc i n,
          (k : ℝ) ^ (-(2 * β + 1)) * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ ((β - 1) / 2)) ^ 2 =
        ∑ k ∈ Finset.Icc i n,
          (k : ℝ) ^ (-(1 + 2 * β)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (β - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : -(2 * β + 1) = -(1 + 2 * β) := by ring
      rw [hexp]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ hμ_sq j (by
        have := (Finset.mem_Icc.mp hj).1; omega)
    have hM1 := majorantSumOne_le hβ0 hβ1 hi1 hin
    have htail_nonneg : 0 ≤ 1 / β ^ 2 * (1 / (n : ℝ) ^ β - (1 - β) / (2 * (n : ℝ) ^ (2 * β))) := by
      refine mul_nonneg (by positivity) ?_
      have hnβ_ge : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hn) hβ0.le
      have hn2β : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ β * (n : ℝ) ^ β := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hn2β, sub_nonneg, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn_pos _)]
      nlinarith [Real.rpow_pos_of_pos hn_pos β]
    have hM1_le : ∑ k ∈ Finset.Icc i n,
          (k : ℝ) ^ (-(2 * β + 1)) * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ ((β - 1) / 2)) ^ 2 ≤
        1 / (β ^ 2 * (i : ℝ) ^ β) := by
      rw [hsum_eq]; linarith
    have hpref : (i : ℝ) ^ (2 * β - 1) * (((i : ℝ) ^ ((β - 1) / 2))⁻¹) ^ 2 = (i : ℝ) ^ β := by
      rw [inv_pow, hμ_sq i (by omega), ← Real.rpow_neg hi_pos.le, ← Real.rpow_add hi_pos]
      congr 1; ring
    have hβ_eq : (1 - ε) / 2 = β := rfl
    rw [hβ_eq, hpref]
    calc (i : ℝ) ^ β * ∑ k ∈ Finset.Icc i n,
            (k : ℝ) ^ (-(2 * β + 1)) * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ ((β - 1) / 2)) ^ 2
        ≤ (i : ℝ) ^ β * (1 / (β ^ 2 * (i : ℝ) ^ β)) :=
          mul_le_mul_of_nonneg_left hM1_le (Real.rpow_nonneg hi_pos.le _)
      _ = 1 / β ^ 2 := by
          have hiβ_ne : (i : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hi_pos _).ne'
          field_simp [hβ0.ne', hiβ_ne]

private lemma hasDerivAt_log_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x := by
  have hd_log := Real.hasDerivAt_log hx.ne'
  have hd_mul := (hd_log.fun_mul hd_log).congr_deriv
    (by ring : x⁻¹ * Real.log x + Real.log x * x⁻¹ = 2 * Real.log x * x⁻¹)
  convert hd_mul using 1
  ext t
  ring

/-- Exact evaluation of $\int_1^b x^{\beta - 1} \ln^2 x\,dx$ for $b \ge 1$ and $\beta > 0$
(Section 2, line 388). -/
theorem integral_rpow_mul_log_sq {β b : ℝ} (hβ0 : 0 < β) (hb : 1 ≤ b) :
    ∫ x in (1 : ℝ)..b, x ^ (β - 1) * (Real.log x) ^ 2 =
      β⁻¹ * (b ^ β * ((Real.log b) ^ 2 - 2 * β⁻¹ * Real.log b + 2 * β⁻¹ ^ 2) - 2 * β⁻¹ ^ 2) := by
  set F : ℝ → ℝ := fun x ↦
    β⁻¹ * (x ^ β * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := fun x : ℝ ↦ x ^ (β - 1) * (Real.log x) ^ 2) (a := 1) (b := b)
    (fun x hx ↦ by
      rw [Set.uIcc_of_le hb] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have hd_pow := Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')
      have hd_log := Real.hasDerivAt_log hx_pos.ne'
      have hd_log2 := hasDerivAt_log_sq hx_pos
      have hd_poly := (hd_log2.sub (hd_log.const_mul (2 * β⁻¹))).add_const (2 * β⁻¹ ^ 2)
      have hd_all := (hd_pow.mul hd_poly).const_mul β⁻¹
      refine hd_all.congr_deriv ?_
      have hpow : x ^ β * x⁻¹ = x ^ (β - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos, sub_eq_add_neg]
      have h1 : β⁻¹ * (β * x ^ (β - 1) *
            ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2)) =
          x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) := by
        field_simp [hβ0.ne']
      have h2 : β⁻¹ * (x ^ β * (2 * Real.log x * x⁻¹ - 2 * β⁻¹ * x⁻¹)) =
          x ^ (β - 1) * (2 * β⁻¹ * Real.log x - 2 * β⁻¹ ^ 2) := by
        rw [← hpow]
        field_simp [hβ0.ne', hx_pos.ne']
      simp only [Pi.sub_apply]
      rw [mul_add, h1, h2]
      ring)
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hb]
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      exact ((Real.continuousAt_rpow_const x (β - 1) (Or.inl hx_pos.ne')).mul
        ((Real.continuousAt_log hx_pos.ne').pow 2)).continuousWithinAt))
  rw [hftc]
  dsimp [F]
  rw [Real.one_rpow, Real.log_one]
  ring

private noncomputable def phiLogPoly (β x : ℝ) : ℝ :=
  x ^ β * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2)

private lemma monotoneOn_phiLogPoly {β : ℝ} (hβ0 : 0 < β) :
    MonotoneOn (phiLogPoly β) (Set.Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    change ContinuousWithinAt
      (fun t : ℝ ↦ t ^ β * ((Real.log t) ^ 2 - 2 * β⁻¹ * Real.log t + 2 * β⁻¹ ^ 2))
      (Set.Ici 1) x
    have hc_log := Real.continuousAt_log hx_pos.ne'
    exact ((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).mul
      (((hc_log.pow 2).sub (continuousAt_const.mul hc_log)).add
        continuousAt_const)).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hd_pow := Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')
    have hd_log := Real.hasDerivAt_log hx_pos.ne'
    have hd_log2 := hasDerivAt_log_sq hx_pos
    have hd := hd_pow.mul ((hd_log2.sub (hd_log.const_mul (2 * β⁻¹))).add_const (2 * β⁻¹ ^ 2))
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hd_pow := Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx_pos.ne')
    have hd_log := Real.hasDerivAt_log hx_pos.ne'
    have hd_log2 := hasDerivAt_log_sq hx_pos
    have hd : HasDerivAt (phiLogPoly β)
        (β * x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) +
          x ^ β * (2 * Real.log x * x⁻¹ - 2 * β⁻¹ * x⁻¹)) x :=
      hd_pow.mul ((hd_log2.sub (hd_log.const_mul (2 * β⁻¹))).add_const (2 * β⁻¹ ^ 2))
    rw [hd.deriv]
    have hpow : x ^ β * x⁻¹ = x ^ (β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1
    have heq : β * x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) +
          x ^ β * (2 * Real.log x * x⁻¹ - 2 * β⁻¹ * x⁻¹) =
        β * x ^ (β - 1) * (Real.log x) ^ 2 := by
      calc β * x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) +
            x ^ β * (2 * Real.log x * x⁻¹ - 2 * β⁻¹ * x⁻¹)
          = β * x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) +
              (x ^ β * x⁻¹) * (2 * Real.log x - 2 * β⁻¹) := by ring
        _ = β * x ^ (β - 1) * ((Real.log x) ^ 2 - 2 * β⁻¹ * Real.log x + 2 * β⁻¹ ^ 2) +
              x ^ (β - 1) * (2 * Real.log x - 2 * β⁻¹) := by rw [hpow]
        _ = x ^ (β - 1) * (β * (Real.log x) ^ 2 +
              (2 - 2 * (β * β⁻¹)) * Real.log x + (2 * (β * β⁻¹) * β⁻¹ - 2 * β⁻¹)) := by ring
        _ = β * x ^ (β - 1) * (Real.log x) ^ 2 := by
            rw [mul_inv_cancel₀ hβ0.ne']; ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hx_pos.le _)) (sq_nonneg _)

/-- Lower bound `\eqref{S16}` on $A \ln^2(n + 1) M_2$ (Section 2, lines 385–403). -/
theorem majorantSumTwo_ge {β : ℝ} (hβ0 : 0 < β) {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {η : ℝ} (hη_mem : η ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)) :
    ((Real.log η) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * η ^ (-β)) / (β ^ 2 * η ^ β) -
        ((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
          (β ^ 2 * ((n : ℝ) + 1) ^ β) ≤
      ∑ k ∈ Finset.Icc i n,
        (k : ℝ) ^ (-(1 + 2 * β)) *
          ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi_ge1
  have hη_ge1 : 1 ≤ η := le_trans hi_ge1 hη_mem.1
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge1
  have hη_le_np1 : η ≤ (n : ℝ) + 1 := by
    have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    linarith [hη_mem.2]
  set f : ℝ → ℝ := fun x ↦ (phiLogPoly β x - 2 * β⁻¹ ^ 2) / x ^ (1 + 2 * β)
  have hf_cont : ContinuousOn f (Set.Ici 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hc_log := Real.continuousAt_log hx_pos.ne'
    have hc1 : ContinuousAt (fun t : ℝ ↦ phiLogPoly β t - 2 * β⁻¹ ^ 2) x :=
      ((Real.continuousAt_rpow_const x β (Or.inl hx_pos.ne')).mul
        (((hc_log.pow 2).sub (continuousAt_const.mul hc_log)).add
          continuousAt_const)).sub continuousAt_const
    have hc2 : ContinuousAt (fun t : ℝ ↦ t ^ (1 + 2 * β)) x :=
      Real.continuousAt_rpow_const x (1 + 2 * β) (Or.inl hx_pos.ne')
    exact (hc1.div hc2 (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
  have hf_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    dsimp [f]
    refine div_nonneg ?_ (Real.rpow_nonneg hx_pos.le _)
    have hmono := monotoneOn_phiLogPoly hβ0 le_rfl hx hx
    have hphi1 : phiLogPoly β 1 = 2 * β⁻¹ ^ 2 := by simp [phiLogPoly]
    linarith
  have hstep : ∀ k ∈ Finset.Icc i n,
      β⁻¹ * ∫ x in (k : ℝ)..((k : ℝ) + 1), f x ≤
        (k : ℝ) ^ (-(1 + 2 * β)) *
          ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hik, _⟩
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := le_trans hi_ge1 (by exact_mod_cast hik)
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
    rw [integral_rpow_mul_log_sq hβ0 (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)]
    set c_k : ℝ := (phiLogPoly β ((k : ℝ) + 1) - 2 * β⁻¹ ^ 2) / (k : ℝ) ^ (1 + 2 * β)
    have hrew : (k : ℝ) ^ (-(1 + 2 * β)) *
          (β⁻¹ * (((k : ℝ) + 1) ^ β *
            ((Real.log ((k : ℝ) + 1)) ^ 2 - 2 * β⁻¹ * Real.log ((k : ℝ) + 1) + 2 * β⁻¹ ^ 2) -
              2 * β⁻¹ ^ 2)) =
        β⁻¹ * ∫ _x in (k : ℝ)..((k : ℝ) + 1), c_k := by
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul]
      dsimp [c_k, phiLogPoly]
      rw [Real.rpow_neg hk_pos.le]
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on (by linarith)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by linarith)]
        exact hf_cont.mono fun x hx ↦ le_trans hk_ge1 hx.1))
      intervalIntegrable_const ?_
    intro x hx
    dsimp [f, c_k]
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hnum_le : phiLogPoly β x - 2 * β⁻¹ ^ 2 ≤ phiLogPoly β ((k : ℝ) + 1) - 2 * β⁻¹ ^ 2 := by
      have := monotoneOn_phiLogPoly hβ0 (le_trans hk_ge1 hx.1)
        (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) hx.2
      linarith
    have hnum_nonneg : 0 ≤ phiLogPoly β x - 2 * β⁻¹ ^ 2 := by
      have := hf_nonneg x (le_trans hk_ge1 hx.1)
      dsimp [f] at this
      exact (div_nonneg_iff.mp this).resolve_right
        (fun h ↦ not_lt_of_ge h.2 (Real.rpow_pos_of_pos hx_pos _)) |>.1
    have hden_le : (k : ℝ) ^ (1 + 2 * β) ≤ x ^ (1 + 2 * β) :=
      Real.rpow_le_rpow hk_pos.le hx.1 (by positivity)
    exact div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le (Real.rpow_pos_of_pos hk_pos _) hden_le
  have hsum_int :
      β⁻¹ * ∫ x in (i : ℝ)..((n : ℝ) + 1), f x ≤
        ∑ k ∈ Finset.Icc i n,
          (k : ℝ) ^ (-(1 + 2 * β)) *
            ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := by
    have h_adj : ∑ k ∈ Finset.Icc i n, ∫ x in (k : ℝ)..((k : ℝ) + 1), f x =
        ∫ x in (i : ℝ)..((n : ℝ) + 1), f x := by
      have h_range : ∑ k ∈ Finset.Ico i (n + 1), ∫ x in (k : ℝ)..((k : ℝ) + 1), f x =
          ∫ x in (i : ℝ)..(((n + 1 : ℕ) : ℝ)), f x := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun m : ℕ ↦ (m : ℝ)) (f := f) (Nat.le_succ_of_le hin) fun k hk ↦
            ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le (by push_cast; linarith)]
              exact hf_cont.mono fun x hx ↦
                le_trans hi_ge1 (le_trans (by
                  have hk1 : i ≤ k := hk.1
                  exact_mod_cast hk1) hx.1))
      have h_ico : Finset.Ico i (n + 1) = Finset.Icc i n := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h_ico] at h_range
      simpa using h_range
    rw [← h_adj, Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have hsplit :
      ∫ x in (i : ℝ)..((n : ℝ) + 1), f x =
        (∫ x in (i : ℝ)..η, f x) + (∫ x in η..((n : ℝ) + 1), f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hη_mem.1]
        exact hf_cont.mono fun x hx ↦ le_trans hi_ge1 hx.1))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hη_le_np1]
        exact hf_cont.mono fun x hx ↦ le_trans hη_ge1 hx.1))).symm
  have hfirst_nonneg : 0 ≤ ∫ x in (i : ℝ)..η, f x :=
    intervalIntegral.integral_nonneg hη_mem.1 fun x hx ↦ hf_nonneg x (le_trans hi_ge1 hx.1)
  set H : ℝ → ℝ := fun x ↦
    -(((Real.log x) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * x ^ (-β)) / (β ^ 2 * x ^ β))
  have heval_tail :
      β⁻¹ * ∫ x in η..((n : ℝ) + 1), f x = H ((n : ℝ) + 1) - H η := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ β * H x) (f' := f) (a := η) (b := (n : ℝ) + 1)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hη_le_np1] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le hη_pos hx.1
        have hd_xβ := Real.hasDerivAt_rpow_const (x := x) (p := -β) (Or.inl hx_pos.ne')
        have hd_x2β := Real.hasDerivAt_rpow_const (x := x) (p := -(2 * β)) (Or.inl hx_pos.ne')
        have hd_log := Real.hasDerivAt_log hx_pos.ne'
        have hd_log2 := hasDerivAt_log_sq hx_pos
        have hd_comb := (((hd_xβ.mul hd_log2).const_mul (-(1 / β))).add
          (hd_xβ.const_mul (-(2 * β⁻¹ ^ 3)))).add (hd_x2β.const_mul (β⁻¹ ^ 3))
        have h_nhds : (fun t ↦ β * H t) =ᶠ[nhds x] fun t ↦
            -(1 / β) * (t ^ (-β) * (Real.log t) ^ 2) +
              -(2 * β⁻¹ ^ 3) * t ^ (-β) + β⁻¹ ^ 3 * t ^ (-(2 * β)) := by
          refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun t ht ↦ ?_
          dsimp [H]
          have htβ : t ^ (-β) = (t ^ β)⁻¹ := Real.rpow_neg ht.le β
          have ht2β : t ^ (-(2 * β)) = (t ^ β)⁻¹ * (t ^ β)⁻¹ := by
            rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
          rw [htβ, ht2β]
          have htβ_ne : t ^ β ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
          field_simp [hβ0.ne', htβ_ne]
          ring
        refine (hd_comb.congr_of_eventuallyEq h_nhds).congr_deriv ?_
        dsimp [f, phiLogPoly]
        have hp1 : x ^ (-β - 1) = x ^ β / x ^ (1 + 2 * β) := by
          rw [← Real.rpow_sub hx_pos]; congr 1; ring
        have hp2 : x ^ (-β) * x⁻¹ = x ^ β / x ^ (1 + 2 * β) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]; congr 1; ring
        have hp3 : x ^ (-(2 * β) - 1) = 1 / x ^ (1 + 2 * β) := by
          rw [one_div, ← Real.rpow_neg hx_pos.le]; congr 1; ring
        have hrew_prod : x ^ (-β) * (2 * Real.log x * x⁻¹) =
            (x ^ (-β) * x⁻¹) * (2 * Real.log x) := by ring
        rw [hrew_prod, hp1, hp2, hp3]
        have hx12_ne : x ^ (1 + 2 * β) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        field_simp [hβ0.ne', hx12_ne]
        ring)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hη_le_np1]
        exact hf_cont.mono fun x hx ↦ le_trans hη_ge1 hx.1))
    calc β⁻¹ * ∫ x in η..((n : ℝ) + 1), f x
        = β⁻¹ * (β * H ((n : ℝ) + 1) - β * H η) := by rw [hftc]
      _ = (β⁻¹ * β) * (H ((n : ℝ) + 1) - H η) := by ring
      _ = H ((n : ℝ) + 1) - H η := by rw [inv_mul_cancel₀ hβ0.ne', one_mul]
  have h_diff : H ((n : ℝ) + 1) - H η =
      ((Real.log η) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * η ^ (-β)) / (β ^ 2 * η ^ β) -
        ((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
          (β ^ 2 * ((n : ℝ) + 1) ^ β) := by
    dsimp [H]; ring
  have hmul_first : 0 ≤ β⁻¹ * ∫ x in (i : ℝ)..η, f x :=
    mul_nonneg (by positivity) hfirst_nonneg
  calc ((Real.log η) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * η ^ (-β)) / (β ^ 2 * η ^ β) -
          ((Real.log ((n : ℝ) + 1)) ^ 2 + 2 * β⁻¹ ^ 2 - β⁻¹ ^ 2 * ((n : ℝ) + 1) ^ (-β)) /
            (β ^ 2 * ((n : ℝ) + 1) ^ β)
      = β⁻¹ * ∫ x in η..((n : ℝ) + 1), f x := by linarith [heval_tail, h_diff]
    _ ≤ β⁻¹ * ((∫ x in (i : ℝ)..η, f x) + (∫ x in η..((n : ℝ) + 1), f x)) := by linarith
    _ = β⁻¹ * ∫ x in (i : ℝ)..((n : ℝ) + 1), f x := by rw [← hsplit]
    _ ≤ ∑ k ∈ Finset.Icc i n,
          (k : ℝ) ^ (-(1 + 2 * β)) *
            ∫ x in (1 : ℝ)..((k : ℝ) + 1), x ^ (β - 1) * (Real.log x) ^ 2 := hsum_int

end Papers.arxiv_2606_09057
