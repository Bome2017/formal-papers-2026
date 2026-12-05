module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2611_12688.CauchyHeine
public import Papers.arxiv_2611_12688.Defs

public import Papers.arxiv_2611_12688.TruncatedCauchyHeine

import PaperLib.Analysis.Asymptotics.SectorCauchy
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2611_12688.AsymptoticSectors
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.StokesMonodromy

/-!
# Truncated Cauchy–Heine Representations, Late-Coefficient Asymptotics, and Level 0/1 Bounds (§9)

This module formalizes the remaining §9 results of `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

* `remainderE_eq_cauchyHeine`, `remainderTheta_eq_cauchyHeine`: truncated Cauchy–Heine remainder
  formulas (`\eqref{truncated}`, `\eqref{RNz}`).
* `cCoeff_eq_cauchyHeine`, `cCoeff_eq_cauchyHeine_neg`, `cCoeff_eq_cauchyHeineTheta`,
  `cCoeff_eq_cauchyHeineTheta_neg`: integral representations `\eqref{cnCH}` for $c_n$ (with the
  corrected minus sign before the $(-t)^{-n-1}$ contour integral), together with
  `cCoeff_cauchyHeine_paper_sign_counterexample` proving the `+` sign in the preprint's
  `\eqref{cnCH}` fails at $n = 0$, $q = 1/2$, $a = b = \delta_0$.
* `cCoeff_asymptotic_prefix`, `cCoeff_tendsto_stokesMult`: late-coefficient asymptotics
  `\eqref{cnasymptotics}` and the limit $\lim_{n \to \infty} c_n = K(q)$ (§1.2).
* `remainder_level0_optimal_bound`, `remainderE_level1_expansion`, and
  `remainder_level1_term_tendsto_zero`: Level 0 optimal truncation bound
  $O(z^{3/2} \exp(\ln^2|z|/(2\ln q)))$ and Level 1 hyperterminant re-expansion
  `\eqref{RNzLevel1}` with $\lim_{N_o \to \infty} d_{N_o} z^{N_o} = 0$.
-/

public section

namespace Papers.arxiv_2611_12688

open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### §9 Late-Coefficient Asymptotics (`\eqref{cnasymptotics}`, §1.2 $\lim c_n = K(q)$) -/

section LateCoefficientAsymptotics

private lemma cCoeff_q_exp_eq (m n : ℕ) :
    -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ) =
      -(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ) := by
  have hm1 : ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hev : Even (m * (m - 1)) := Nat.even_mul_pred_self m
    rcases hev with ⟨k, hk⟩
    have hk_nat : m * (m - 1) = 2 * k := by simpa [two_mul] using hk
    have hnat : m * (m - 1) / 2 = k := by omega
    have hk' : (m : ℤ) * ((m : ℤ) - 1) = 2 * (k : ℤ) := by
      cases m with
      | zero => simp at hk_nat ⊢; omega
      | succ m =>
        have hk1 : (m + 1) * m = 2 * k := by simpa [Nat.add_sub_cancel] using hk_nat
        zify at hk1
        simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hk1
    rw [hnat, hk']
    omega
  rw [hm1]
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self (m : ℤ)
  have ha1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = a := by omega
  have ha2 : (m : ℤ) * ((m : ℤ) + 3) / 2 = a + 2 * (m : ℤ) := by
    have h2 : (m : ℤ) * ((m : ℤ) + 3) = 2 * (a + 2 * (m : ℤ)) := by linarith
    omega
  rw [ha1, ha2]; ring

private lemma int_mul_sub_five_div_two_step (l : ℕ) (_hl : 5 ≤ l) :
    (((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - 5)) / 2 =
      ((l : ℤ) * ((l : ℤ) - 5)) / 2 + ((l : ℤ) - 2) := by
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self ((l : ℤ) - 2)
  have h1 : (l : ℤ) * ((l : ℤ) - 5) = 2 * a - 6 := by
    have h_alg : (l : ℤ) * ((l : ℤ) - 5) = ((l : ℤ) - 2) * ((l : ℤ) - 2 - 1) - 6 := by ring
    rw [h_alg, ha]; ring
  have h2 : ((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - 5) = 2 * (a + (l : ℤ) - 2) - 6 := by
    push_cast; linarith
  have hdiv1 : (l : ℤ) * ((l : ℤ) - 5) / 2 = a - 3 := by omega
  have hdiv2 : ((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - 5) / 2 = a + (l : ℤ) - 5 := by omega
  rw [hdiv1, hdiv2]; omega

private lemma int_mul_sub_five_div_two_ge (l₀ r : ℕ) (hl : 5 ≤ l₀) :
    ((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2 + (r : ℤ) * ((l₀ : ℤ) - 2) ≤
      (((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, int_mul_sub_five_div_two_step (l₀ + r) (by omega)]
    push_cast at ih ⊢
    linarith [Int.natCast_nonneg r]

/-- Late-coefficient asymptotic expansion (`\eqref{cnasymptotics}`): for any fixed truncation
order $K_0 \in \mathbb{N}$,
$$c_n = K(q) \sum_{m=0}^{K_0 - 1} (-1)^m d_m\, q^{-\frac{1}{2} m (m + 3) + m n} + O(q^{K_0 n})
  \qquad (n \to \infty).$$ -/
theorem cCoeff_asymptotic_prefix {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) (K₀ : ℕ) :
    (fun n : ℕ ↦
      cCoeff (q : ℂ) a b n -
        stokesMult (q : ℂ) a b *
          ∑ m ∈ Finset.range K₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ))) =O[atTop]
      (fun n : ℕ ↦ q ^ (K₀ * n)) := by
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 hA hB ha hb
  obtain ⟨K, hK_pos, hK⟩ := norm_alphaCoeff_le hq0 hq1 hA hB ha hb
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_ne_all : ∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have hpow : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hpow
    exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hpow
  have hs_stokes := summable_norm_stokesMult_term hq0 hq1 hM.le hD hsum
  let S_α : ℝ := ∑' l : ℕ,
    ‖alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2)‖
  have hS_α_nn : 0 ≤ S_α := tsum_nonneg fun _ ↦ norm_nonneg _
  have hs_d := summable_dCoeff_mul_pow hq0 hq1 hA hB ha hb
    (z := ((2 * max A B * q ^ 2 : ℝ)⁻¹ : ℂ)) (by
      have hC_pos : 0 < max A B := lt_max_iff.mpr (Or.inl hA)
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_of_pos hq0]))
  let R_d : ℝ := 2 * max A B * q ^ 2
  have hRd_pos : 0 < R_d := by positivity
  have htend_d : Tendsto (fun m : ℕ ↦ dCoeff (q : ℂ) a b m * ((R_d⁻¹ : ℝ) : ℂ) ^ m) atTop (𝓝 0) :=
    by simpa [R_d] using hs_d.tendsto_atTop_zero
  obtain ⟨M_d, hMd_pos, hd_bd⟩ : ∃ M_d : ℝ, 0 < M_d ∧
      ∀ m : ℕ, ‖dCoeff (q : ℂ) a b m‖ ≤ M_d * R_d ^ m := by
    have hbd : ∀ᶠ m in atTop, ‖dCoeff (q : ℂ) a b m * ((R_d⁻¹ : ℝ) : ℂ) ^ m‖ ≤ 1 :=
      (Metric.tendsto_nhds.mp htend_d) 1 one_pos |>.mono fun m hm ↦ by
        simpa [Real.dist_eq, sub_zero] using hm.le
    obtain ⟨N_d, hN_d⟩ := eventually_atTop.mp hbd
    let M_d : ℝ := max 1 (∑ m ∈ Finset.range N_d,
      ‖dCoeff (q : ℂ) a b m * ((R_d⁻¹ : ℝ) : ℂ) ^ m‖)
    refine ⟨M_d, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
    have hm1 : ‖dCoeff (q : ℂ) a b m * ((R_d⁻¹ : ℝ) : ℂ) ^ m‖ ≤ M_d := by
      by_cases hm : m < N_d
      · exact (Finset.single_le_sum (f := fun j ↦ ‖dCoeff (q : ℂ) a b j * ((R_d⁻¹ : ℝ) : ℂ) ^ j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
      · exact (hN_d m (not_lt.mp hm)).trans (le_max_left _ _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hRd_pos.le),
      inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hRd_pos m)] at hm1
    exact hm1
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, 6 ≤ L₁ ∧ K * q ^ ((L₁ : ℤ) - 2) ≤ 1 / 2 := by
    have ht : Tendsto (fun l : ℕ ↦ K * q ^ l) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    obtain ⟨L, hL⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (1 / 2) (by norm_num))
    refine ⟨max 6 (L + 2), le_max_left _ _, ?_⟩
    have hL' := hL (max 6 (L + 2) - 2) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL'
    rw [show ((max 6 (L + 2) : ℕ) : ℤ) - 2 = ((max 6 (L + 2) - 2 : ℕ) : ℤ) by omega, zpow_natCast]
    exact hL'.le
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℕ, L₁ ≤ L₂ ∧ K * q ^ (L₂ : ℤ) ≤ 1 := by
    have ht : Tendsto (fun l : ℕ ↦ K * q ^ l) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    obtain ⟨L, hL⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) 1 one_pos)
    refine ⟨max L₁ L, le_max_left _ _, ?_⟩
    have hL' := hL (max L₁ L) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL'
    rw [zpow_natCast]; exact hL'.le
  obtain ⟨N_Rd, hN_Rd⟩ : ∃ N_Rd : ℕ, K₀ + 4 ≤ N_Rd ∧
      R_d * q ^ (((N_Rd : ℤ) - (K₀ : ℤ) - 4) / 2) ≤ 1 / 2 := by
    have ht : Tendsto (fun l : ℕ ↦ R_d * q ^ l) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R_d)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    obtain ⟨L, hL⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (1 / 2) (by norm_num))
    refine ⟨K₀ + 4 + 2 * L, by omega, ?_⟩
    have hL' := hL L le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL'
    have hexp : (((K₀ + 4 + 2 * L : ℕ) : ℤ) - (K₀ : ℤ) - 4) / 2 = (L : ℤ) := by omega
    rw [hexp, zpow_natCast]; exact hL'.le
  let N_start : ℕ := max N_Rd (2 * (L₂ + K₀ + 10) + 2 * K₀ * (K₀ + 3))
  let C_pre : ℝ := 2 * ∑ m ∈ Finset.range K₀,
    ‖dCoeff (q : ℂ) a b m‖ * q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2))
  let C_ico : ℝ := 2 * M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1))
  refine IsBigO.of_bound (C_pre + C_ico) ?_
  rw [eventually_atTop]
  refine ⟨N_start, fun n hn ↦ ?_⟩
  have hn_K₀ : K₀ ≤ n := by
    have h1 : N_Rd ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hcn := cCoeff_eq_sum_dCoeff_alphaCoeff hq_ne hq_ne_all ha0 hb0 n
  rw [hcn, ← Finset.sum_range_add_sum_Ico _ (by omega : K₀ ≤ n + 1)]
  have hpre_split :
      (∑ m ∈ Finset.range K₀,
        dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)) -
        stokesMult (q : ℂ) a b *
          ∑ m ∈ Finset.range K₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ)) =
      ∑ m ∈ Finset.range K₀,
        (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
          (q : ℂ) ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ)) *
          (-(∑' r : ℕ,
            alphaCoeff (q : ℂ) a b (n - m + 1 + r) * (-1 : ℂ) ^ (n - m + 1 + r) *
              (q : ℂ) ^ ((((n - m + 1 + r : ℕ) : ℤ) *
                (((n - m + 1 + r : ℕ) : ℤ) - 5)) / 2))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < K₀ := Finset.mem_range.mp hm
    have hsplit_α :
        (∑ l ∈ Finset.range (n - m + 1),
          alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
            (-1 : ℂ) ^ (l + m)) =
          (-1 : ℂ) ^ m * (stokesMult (q : ℂ) a b -
            ∑' r : ℕ,
              alphaCoeff (q : ℂ) a b (n - m + 1 + r) * (-1 : ℂ) ^ (n - m + 1 + r) *
                (q : ℂ) ^ ((((n - m + 1 + r : ℕ) : ℤ) *
                  (((n - m + 1 + r : ℕ) : ℤ) - 5)) / 2)) := by
      have hhas : HasSum
          (fun l : ℕ ↦
            alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2))
          (stokesMult (q : ℂ) a b) := by
        rw [stokesMult_def]; exact hs_stokes.of_norm.hasSum
      have htail := ((hasSum_nat_add_iff' (n - m + 1)).mpr hhas).tsum_eq
      have htail' :
          (∑' r : ℕ,
            alphaCoeff (q : ℂ) a b (n - m + 1 + r) * (-1 : ℂ) ^ (n - m + 1 + r) *
              (q : ℂ) ^ ((((n - m + 1 + r : ℕ) : ℤ) *
                (((n - m + 1 + r : ℕ) : ℤ) - 5)) / 2)) =
            stokesMult (q : ℂ) a b -
              ∑ i ∈ Finset.range (n - m + 1),
                alphaCoeff (q : ℂ) a b i * (-1 : ℂ) ^ i *
                  (q : ℂ) ^ (((i : ℤ) * ((i : ℤ) - 5)) / 2) := by
        simpa only [add_comm (n - m + 1)] using htail
      have hsum_m :
          (∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)) =
            (-1 : ℂ) ^ m * ∑ l ∈ Finset.range (n - m + 1),
              alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l *
                (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [pow_add]; ring
      rw [hsum_m, htail', sub_sub_cancel]
    rw [cCoeff_q_exp_eq m n, hsplit_α]
    ring
  have hpre_bd :
      ‖(∑ m ∈ Finset.range K₀,
        dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)) -
        stokesMult (q : ℂ) a b *
          ∑ m ∈ Finset.range K₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ))‖ ≤
        C_pre * q ^ (K₀ * n) := by
    rw [hpre_split]
    calc ‖∑ m ∈ Finset.range K₀, _‖
        ≤ ∑ m ∈ Finset.range K₀,
            ‖(-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2) + (m : ℤ) * (n : ℤ)) *
              (-(∑' r : ℕ,
                alphaCoeff (q : ℂ) a b (n - m + 1 + r) * (-1 : ℂ) ^ (n - m + 1 + r) *
                  (q : ℂ) ^ ((((n - m + 1 + r : ℕ) : ℤ) *
                    (((n - m + 1 + r : ℕ) : ℤ) - 5)) / 2)))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range K₀,
            2 * ‖dCoeff (q : ℂ) a b m‖ * q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2)) *
              q ^ (K₀ * n) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : m < K₀ := Finset.mem_range.mp hm
          let l₀ : ℕ := n - m + 1
          have hl₀_ge : L₂ ≤ l₀ := by
            have hn2 : 2 * (L₂ + K₀ + 10) + 2 * K₀ * (K₀ + 3) ≤ n :=
              le_trans (le_max_right _ _) hn
            dsimp [l₀]; omega
          have hl₀_L1 : L₁ ≤ l₀ := hL₂.1.trans hl₀_ge
          have htail_bd :
              ‖∑' r : ℕ,
                alphaCoeff (q : ℂ) a b (l₀ + r) * (-1 : ℂ) ^ (l₀ + r) *
                  (q : ℂ) ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)‖ ≤
                2 * (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) := by
            have hs_shift : Summable fun r : ℕ ↦
                ‖alphaCoeff (q : ℂ) a b (l₀ + r) * (-1 : ℂ) ^ (l₀ + r) *
                  (q : ℂ) ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)‖ := by
              simpa only [add_comm l₀] using (summable_nat_add_iff l₀).mpr hs_stokes
            have hterm_le : ∀ r : ℕ,
                ‖alphaCoeff (q : ℂ) a b (l₀ + r) * (-1 : ℂ) ^ (l₀ + r) *
                    (q : ℂ) ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)‖ ≤
                  (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) * (1 / 2 : ℝ) ^ r := by
              intro r
              rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
                ← Complex.ofReal_zpow, Complex.norm_real,
                Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
              have hexp_ge := int_mul_sub_five_div_two_ge l₀ r (by omega)
              have hq_le1 := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp_ge
              have hq_exp : q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2 + (r : ℤ) * ((l₀ : ℤ) - 2)) =
                  q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2) * (q ^ ((l₀ : ℤ) - 2)) ^ r := by
                rw [zpow_add₀ hq0.ne', mul_comm (r : ℤ) ((l₀ : ℤ) - 2), zpow_mul, zpow_natCast]
              have hkq_r : K * q ^ ((l₀ : ℤ) - 2) ≤ 1 / 2 := by
                have : q ^ ((l₀ : ℤ) - 2) ≤ q ^ ((L₁ : ℤ) - 2) :=
                  zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
                exact (mul_le_mul_of_nonneg_left this hK_pos.le).trans hL₁.2
              calc ‖alphaCoeff (q : ℂ) a b (l₀ + r)‖ *
                    q ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)
                  ≤ K ^ (l₀ + r) *
                      q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2 + (r : ℤ) * ((l₀ : ℤ) - 2)) :=
                    mul_le_mul (hK _) hq_le1 (zpow_nonneg hq0.le _) (pow_nonneg hK_pos.le _)
                _ = (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) *
                      (K * q ^ ((l₀ : ℤ) - 2)) ^ r := by
                    rw [hq_exp, pow_add, mul_pow]; ring
                _ ≤ (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) * (1 / 2 : ℝ) ^ r := by
                    gcongr
            calc ‖∑' r : ℕ, _‖
                ≤ ∑' r : ℕ, ‖alphaCoeff (q : ℂ) a b (l₀ + r) * (-1 : ℂ) ^ (l₀ + r) *
                    (q : ℂ) ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)‖ :=
                  norm_tsum_le_tsum_norm hs_shift
              _ ≤ ∑' r : ℕ, (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) *
                    (1 / 2 : ℝ) ^ r :=
                  hs_shift.tsum_le_tsum hterm_le (hasSum_geometric_two.summable.mul_left _)
              _ = (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) * 2 := by
                  rw [tsum_mul_left, tsum_geometric_two]
              _ = 2 * (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2)) := by ring
          have hq_quad :
              (l₀ : ℤ) * (L₂ : ℤ) + ((K₀ : ℤ) * (n : ℤ)) - (m : ℤ) * (n : ℤ) ≤
                ((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2 := by
            have hn2 : 2 * (L₂ + K₀ + 10) + 2 * K₀ * (K₀ + 3) ≤ n :=
              le_trans (le_max_right _ _) hn
            have hn2_z :
                (n : ℤ) ≥ 2 * (L₂ : ℤ) + 2 * (K₀ : ℤ) + 20 + 2 * (K₀ : ℤ) * ((K₀ : ℤ) + 3) := by
              zify at hn2; linarith
            have h_l₀ : (l₀ : ℤ) ≥ (n : ℤ) - (K₀ : ℤ) + 1 := by dsimp [l₀]; omega
            have h_sq : (l₀ : ℤ) ≥ 2 * (L₂ : ℤ) + 2 * (K₀ : ℤ) + 21 + 2 * (K₀ : ℤ) ^ 2 := by
              have hK0_nn : (0 : ℤ) ≤ (K₀ : ℤ) := Int.natCast_nonneg _
              nlinarith
            have hl0_pos : (0 : ℤ) ≤ (l₀ : ℤ) := Int.natCast_nonneg _
            have hn_le_l0 : (n : ℤ) ≤ (l₀ : ℤ) + (K₀ : ℤ) := by dsimp [l₀]; omega
            have h1 : 2 * ((l₀ : ℤ) * (L₂ : ℤ) + (K₀ : ℤ) * (n : ℤ)) ≤
                (l₀ : ℤ) * ((l₀ : ℤ) - 5) - 1 := by
              have hK0_nn : (0 : ℤ) ≤ (K₀ : ℤ) := Int.natCast_nonneg _
              have hL2_nn : (0 : ℤ) ≤ (L₂ : ℤ) := Int.natCast_nonneg _
              have hA_sq : 2 * (l₀ : ℤ) * (L₂ : ℤ) + 2 * (K₀ : ℤ) * (l₀ : ℤ) +
                  2 * (K₀ : ℤ) ^ 2 + 1 ≤ (l₀ : ℤ) * ((l₀ : ℤ) - 5) := by
                have h_diff : (l₀ : ℤ) * ((l₀ : ℤ) - 5 - 2 * (L₂ : ℤ) - 2 * (K₀ : ℤ)) ≥
                    (l₀ : ℤ) * (16 + 2 * (K₀ : ℤ) ^ 2) := by
                  gcongr; linarith
                nlinarith
              nlinarith
            have h2 : 0 ≤ (m : ℤ) * (n : ℤ) :=
              mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg n)
            omega
          have hKq_tail :
              K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2) * q ^ ((m : ℤ) * (n : ℤ)) ≤
                q ^ (K₀ * n) := by
            have hq_mono := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hq_quad
            have hK_pow : K ^ l₀ * q ^ ((l₀ : ℤ) * (L₂ : ℤ)) ≤ 1 := by
              rw [mul_comm (l₀ : ℤ) (L₂ : ℤ), zpow_mul, zpow_natCast, zpow_natCast, ← mul_pow]
              exact pow_le_one₀ (by positivity) hL₂.2
            calc K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2) * q ^ ((m : ℤ) * (n : ℤ))
                ≤ K ^ l₀ * q ^ ((l₀ : ℤ) * (L₂ : ℤ) + (K₀ : ℤ) * (n : ℤ) -
                    (m : ℤ) * (n : ℤ)) * q ^ ((m : ℤ) * (n : ℤ)) := by
                  gcongr
              _ = (K ^ l₀ * q ^ ((l₀ : ℤ) * (L₂ : ℤ))) * q ^ ((K₀ : ℤ) * (n : ℤ)) := by
                  rw [zpow_sub₀ hq0.ne', zpow_add₀ hq0.ne', mul_assoc (K ^ l₀),
                    div_mul_cancel₀ _ (zpow_ne_zero _ hq0.ne')]
                  ring
              _ ≤ 1 * q ^ ((K₀ : ℤ) * (n : ℤ)) := by gcongr
              _ = q ^ (K₀ * n) := by rw [one_mul, ← Nat.cast_mul, zpow_natCast]
          rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, ← Complex.ofReal_zpow, Complex.norm_real,
            Real.norm_of_nonneg (zpow_nonneg hq0.le _), zpow_add₀ hq0.ne']
          calc ‖dCoeff (q : ℂ) a b m‖ *
                (q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2)) * q ^ ((m : ℤ) * (n : ℤ))) *
                ‖∑' r : ℕ, alphaCoeff (q : ℂ) a b (l₀ + r) * (-1 : ℂ) ^ (l₀ + r) *
                  (q : ℂ) ^ ((((l₀ + r : ℕ) : ℤ) * (((l₀ + r : ℕ) : ℤ) - 5)) / 2)‖
              ≤ ‖dCoeff (q : ℂ) a b m‖ *
                  (q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2)) * q ^ ((m : ℤ) * (n : ℤ))) *
                  (2 * (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2))) := by gcongr
            _ = 2 * ‖dCoeff (q : ℂ) a b m‖ * q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2)) *
                  (K ^ l₀ * q ^ (((l₀ : ℤ) * ((l₀ : ℤ) - 5)) / 2) * q ^ ((m : ℤ) * (n : ℤ))) := by
                ring
            _ ≤ 2 * ‖dCoeff (q : ℂ) a b m‖ * q ^ (-(((m : ℤ) * ((m : ℤ) + 3)) / 2)) *
                  q ^ (K₀ * n) := by gcongr
      _ = C_pre * q ^ (K₀ * n) := by
          dsimp [C_pre]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hico_bd :
      ‖∑ m ∈ Finset.Ico K₀ (n + 1),
        dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)‖ ≤
        C_ico * q ^ (K₀ * n) := by
    have hterm_ico : ∀ m ∈ Finset.Ico K₀ (n + 1),
        ‖dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)‖ ≤
          M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
            q ^ (K₀ * n) * (1 / 2 : ℝ) ^ (m - K₀) := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have hα_sum_le :
          ‖∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (l + m)‖ ≤ S_α := by
        calc ‖∑ l ∈ Finset.range (n - m + 1), _‖
            ≤ ∑ l ∈ Finset.range (n - m + 1),
                ‖alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l *
                  (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2)‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [pow_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
          _ ≤ S_α := hs_stokes.sum_le_tsum (Finset.range (n - m + 1)) fun _ _ ↦ norm_nonneg _
      have hexp_ge :
          (K₀ : ℤ) * (n : ℤ) - (((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1) +
              ((m - K₀ : ℕ) : ℤ) * (((n : ℤ) - (K₀ : ℤ) - 4) / 2) ≤
            -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ) := by
        rw [cCoeff_q_exp_eq m n]
        have hmK : (m : ℤ) - (K₀ : ℤ) ≥ 0 := by omega
        have hnK : (n : ℤ) ≥ (K₀ : ℤ) + 4 := by
          have : N_Rd ≤ n := le_trans (le_max_left _ _) hn
          omega
        have hrem_div : (((n : ℤ) - (K₀ : ℤ) - 4) / 2) * 2 ≤ (n : ℤ) - (K₀ : ℤ) - 4 :=
          Int.ediv_mul_le _ (by norm_num)
        have h2m_id : (m : ℤ) * ((m : ℤ) + 3) - (K₀ : ℤ) * ((K₀ : ℤ) + 3) =
            ((m : ℤ) - (K₀ : ℤ)) * ((m : ℤ) + (K₀ : ℤ) + 3) := by ring
        have h_prod : ((m : ℤ) - (K₀ : ℤ)) * ((n : ℤ) - (K₀ : ℤ) - 4) ≤
            ((m : ℤ) - (K₀ : ℤ)) * (2 * (n : ℤ) - (m : ℤ) - (K₀ : ℤ) - 3) := by
          nlinarith [show (m : ℤ) ≤ (n : ℤ) by omega]
        have h_prod2 : ((m : ℤ) - (K₀ : ℤ)) * (2 * (((n : ℤ) - (K₀ : ℤ) - 4) / 2)) ≤
            ((m : ℤ) - (K₀ : ℤ)) * ((n : ℤ) - (K₀ : ℤ) - 4) := by
          nlinarith
        have h_div_m := Int.ediv_mul_le ((m : ℤ) * ((m : ℤ) + 3)) (by norm_num : (2 : ℤ) ≠ 0)
        have h_div_K := Int.ediv_mul_le ((K₀ : ℤ) * ((K₀ : ℤ) + 3)) (by norm_num : (2 : ℤ) ≠ 0)
        have hmK_eq : ((m - K₀ : ℕ) : ℤ) = (m : ℤ) - (K₀ : ℤ) := by omega
        rw [hmK_eq]
        have h_lt_m :=
          Int.lt_ediv_add_one_mul_self ((m : ℤ) * ((m : ℤ) + 3)) (by norm_num : (0 : ℤ) < 2)
        have h_lt_K :=
          Int.lt_ediv_add_one_mul_self ((K₀ : ℤ) * ((K₀ : ℤ) + 3)) (by norm_num : (0 : ℤ) < 2)
        nlinarith
      have hq_exp_le :
          q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) ≤
            q ^ (K₀ * n) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
              (q ^ (((n : ℤ) - (K₀ : ℤ) - 4) / 2)) ^ (m - K₀) := by
        have h1 := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp_ge
        refine h1.trans_eq ?_
        rw [zpow_add₀ hq0.ne', zpow_sub₀ hq0.ne', zpow_neg, div_eq_mul_inv,
          show q ^ ((K₀ : ℤ) * (n : ℤ)) = q ^ (K₀ * n) by rw [← Nat.cast_mul, zpow_natCast],
          mul_comm ((m - K₀ : ℕ) : ℤ), zpow_mul, zpow_natCast]
      have hRd_step : R_d * q ^ (((n : ℤ) - (K₀ : ℤ) - 4) / 2) ≤ 1 / 2 := by
        have hle : (((N_Rd : ℤ) - (K₀ : ℤ) - 4) / 2) ≤ (((n : ℤ) - (K₀ : ℤ) - 4) / 2) := by
          have : N_Rd ≤ n := le_trans (le_max_left _ _) hn
          omega
        have hq_le := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hle
        exact (mul_le_mul_of_nonneg_left hq_le hRd_pos.le).trans hN_Rd.2
      have hRd_pow : R_d ^ m = R_d ^ K₀ * R_d ^ (m - K₀) := by
        rw [← pow_add, Nat.add_sub_cancel' hm.1]
      rw [norm_mul, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
        Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
      calc ‖dCoeff (q : ℂ) a b m‖ *
            q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) *
            ‖∑ l ∈ Finset.range (n - m + 1), _‖
          ≤ (M_d * R_d ^ m) *
              (q ^ (K₀ * n) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
                (q ^ (((n : ℤ) - (K₀ : ℤ) - 4) / 2)) ^ (m - K₀)) * S_α :=
            mul_le_mul (mul_le_mul (hd_bd m) hq_exp_le (zpow_nonneg hq0.le _) (by positivity))
              hα_sum_le (norm_nonneg _) (by positivity)
        _ = M_d * S_α * R_d ^ K₀ * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
              q ^ (K₀ * n) * (R_d * q ^ (((n : ℤ) - (K₀ : ℤ) - 4) / 2)) ^ (m - K₀) := by
            rw [hRd_pow, mul_pow]; ring
        _ ≤ M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
              q ^ (K₀ * n) * (1 / 2 : ℝ) ^ (m - K₀) := by
            gcongr
            exact le_max_right _ _
    have hsum_half : ∑ m ∈ Finset.Ico K₀ (n + 1), (1 / 2 : ℝ) ^ (m - K₀) ≤ 2 := by
      have hreidx : ∑ m ∈ Finset.Ico K₀ (n + 1), (1 / 2 : ℝ) ^ (m - K₀) =
          ∑ j ∈ Finset.range (n + 1 - K₀), (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_bij (fun m _ ↦ m - K₀) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          (fun j hj ↦ ⟨j + K₀, ?_, by omega⟩) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
        · rw [Finset.mem_Ico] at hm₁ hm₂; omega
        · rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hreidx, geom_sum_eq (by norm_num)]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1 - K₀) := by positivity
      linarith [show ((1 / 2 : ℝ) ^ (n + 1 - K₀) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (n + 1 - K₀) by ring]
    calc ‖∑ m ∈ Finset.Ico K₀ (n + 1), _‖
        ≤ ∑ m ∈ Finset.Ico K₀ (n + 1), _ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico K₀ (n + 1),
            M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
              q ^ (K₀ * n) * (1 / 2 : ℝ) ^ (m - K₀) :=
          Finset.sum_le_sum hterm_ico
      _ = M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
            q ^ (K₀ * n) * ∑ m ∈ Finset.Ico K₀ (n + 1), (1 / 2 : ℝ) ^ (m - K₀) := by
          rw [← Finset.mul_sum]
      _ ≤ M_d * S_α * max 1 (R_d ^ K₀) * q ^ (-(((K₀ : ℤ) * ((K₀ : ℤ) + 3)) / 2 + 1)) *
            q ^ (K₀ * n) * 2 := by gcongr
      _ = C_ico * q ^ (K₀ * n) := by dsimp [C_ico]; ring
  rw [add_sub_right_comm]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C_pre * q ^ (K₀ * n) + C_ico * q ^ (K₀ * n) := add_le_add hpre_bd hico_bd
    _ = (C_pre + C_ico) * ‖q ^ (K₀ * n)‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg hq0.le _)]; ring

/-- Limit $\lim_{n \to \infty} c_n = K(q)$ (§1.2, L139; $K_0 = 1$ case of
`\eqref{cnasymptotics}`). -/
theorem cCoeff_tendsto_stokesMult {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    Tendsto (fun n : ℕ ↦ cCoeff (q : ℂ) a b n) atTop (𝓝 (stokesMult (q : ℂ) a b)) := by
  have hO := cCoeff_asymptotic_prefix hq0 hq1 hA hB ha0 hb0 ha hb 1
  have hsimp : (fun n : ℕ ↦ cCoeff (q : ℂ) a b n - stokesMult (q : ℂ) a b) =O[atTop]
      (fun n : ℕ ↦ q ^ n) := by
    refine hO.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · simp [Finset.range_one, dCoeff_zero]
    · simp
  have h0 : Tendsto (fun n : ℕ ↦ cCoeff (q : ℂ) a b n - stokesMult (q : ℂ) a b) atTop (𝓝 0) :=
    hsimp.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  simpa using h0.add (tendsto_const_nhds (x := stokesMult (q : ℂ) a b))

end LateCoefficientAsymptotics

/-! ### §9 Level 0 Optimal Truncation & Level 1 Hyperasymptotics (`\eqref{RNzLevel1}`) -/

section Hyperasymptotics

private lemma optimal_truncation_term1_bound {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    let N₀ : ℕ := Nat.floor (Real.log r / Real.log q)
    r ^ N₀ * q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) ≤
      q ^ (-2 : ℤ) * r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) := by
  intro N₀
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  let x : ℝ := Real.log r / Real.log q
  have hx_pos : 0 < x := div_pos_of_neg_of_neg hlogr hlogq
  have hx_ge : (N₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogr_eq : Real.log r = x * Real.log q := (div_mul_cancel₀ _ hlogq.ne).symm
  have heven_diff : ((N₀ : ℤ) * ((N₀ : ℤ) - 3)) = (((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2) * 2 := by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (N₀ : ℤ)
    have h2 : (N₀ : ℤ) * ((N₀ : ℤ) - 3) = 2 * (k - (N₀ : ℤ)) := by linarith
    omega
  have hexp_real : (((((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2 : ℤ) : ℝ)) =
      (N₀ : ℝ) * ((N₀ : ℝ) - 3) / 2 := by
    have h2 : (((((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2 : ℤ) : ℝ)) * 2 = (N₀ : ℝ) * ((N₀ : ℝ) - 3) := by
      exact_mod_cast heven_diff.symm
    linarith
  have hLHS_pos : 0 < r ^ N₀ * q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) :=
    mul_pos (pow_pos hr0 N₀) (zpow_pos hq0 _)
  have hRHS_pos : 0 < q ^ (-2 : ℤ) * r ^ (3 / 2 : ℝ) *
      Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) :=
    mul_pos (mul_pos (zpow_pos hq0 _) (Real.rpow_pos_of_pos hr0 _)) (Real.exp_pos _)
  rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos, Real.exp_le_exp]
  rw [Real.log_mul (pow_pos hr0 N₀).ne' (zpow_pos hq0 _).ne',
    Real.log_pow, Real.log_zpow, Int.cast_neg, hexp_real]
  rw [Real.log_mul (mul_pos (zpow_pos hq0 _) (Real.rpow_pos_of_pos hr0 _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (zpow_pos hq0 _).ne' (Real.rpow_pos_of_pos hr0 _).ne',
    Real.log_zpow, Real.log_rpow hr0, Real.log_exp]
  have hsq_ge : (N₀ : ℝ) * x - (N₀ : ℝ) * ((N₀ : ℝ) - 3) / 2 ≥
      x ^ 2 / 2 + (3 / 2 : ℝ) * x - 2 := by
    have hdx : ((N₀ : ℝ) - x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith
    nlinarith
  have hmul_neg := mul_le_mul_of_nonpos_left hsq_ge hlogq.le
  calc (N₀ : ℝ) * Real.log r + -((N₀ : ℝ) * ((N₀ : ℝ) - 3) / 2) * Real.log q
      = Real.log q * ((N₀ : ℝ) * x - (N₀ : ℝ) * ((N₀ : ℝ) - 3) / 2) := by
        rw [hlogr_eq]; ring
    _ ≤ Real.log q * (x ^ 2 / 2 + (3 / 2 : ℝ) * x - 2) := hmul_neg
    _ = ((-2 : ℤ) : ℝ) * Real.log q + (3 / 2 : ℝ) * Real.log r +
          (Real.log r) ^ 2 / (2 * Real.log q) := by
        have hq_ne : Real.log q ≠ 0 := hlogq.ne
        rw [hlogr_eq]
        field_simp [hq_ne]
        ring

private lemma optimal_truncation_term2_bound {q D r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hD : 0 < D) (hr0 : 0 < r) (hr1 : r < 1) (hr_rad : r ≤ q / (2 * D)) :
    let N₀ : ℕ := Nat.floor (Real.log r / Real.log q)
    let c₁ : ℝ := Real.log (D / q) / Real.log q - 5 / 2
    r ^ N₀ * (D / q) ^ N₀ / (1 - r * D / q) ≤
      2 * Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
        r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) := by
  intro N₀ c₁
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  let x : ℝ := Real.log r / Real.log q
  have hx_pos : 0 < x := div_pos_of_neg_of_neg hlogr hlogq
  have hx_ge : (N₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogr_eq : Real.log r = x * Real.log q := (div_mul_cancel₀ _ hlogq.ne).symm
  have hden : 1 / 2 ≤ 1 - r * D / q := by
    have h1 : r * D / q ≤ 1 / 2 := by
      rw [div_le_iff₀ hq0]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp hr_rad
      linarith
    linarith
  have hLHS_pos : 0 < r ^ N₀ * (D / q) ^ N₀ :=
    mul_pos (pow_pos hr0 N₀) (pow_pos (div_pos hD hq0) N₀)
  have hC_pos : 0 < Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) :=
    Real.exp_pos _
  have hRHS_pos : 0 < Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
      r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) :=
    mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hr0 _)) (Real.exp_pos _)
  have hpow_le : r ^ N₀ * (D / q) ^ N₀ ≤
      Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
        r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) := by
    rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos, Real.exp_le_exp]
    rw [Real.log_mul (pow_pos hr0 N₀).ne' (pow_pos (div_pos hD hq0) N₀).ne',
      Real.log_pow, Real.log_pow]
    rw [Real.log_mul (mul_pos hC_pos (Real.rpow_pos_of_pos hr0 _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hr0 _).ne',
      Real.log_exp, Real.log_rpow hr0, Real.log_exp]
    have hNx : (N₀ : ℝ) * x ≥ x ^ 2 - x := by
      have : (x - 1) ≤ (N₀ : ℝ) := by linarith
      nlinarith
    have hNDq :
        (N₀ : ℝ) * Real.log (D / q) ≤ x * Real.log (D / q) + max 0 (-Real.log (D / q)) := by
      by_cases hneg : 0 ≤ Real.log (D / q)
      · have h1 : (N₀ : ℝ) * Real.log (D / q) ≤ x * Real.log (D / q) :=
          mul_le_mul_of_nonneg_right hx_ge hneg
        linarith [le_max_left (0 : ℝ) (-Real.log (D / q))]
      · push Not at hneg
        have h1 : (N₀ : ℝ) * Real.log (D / q) ≤ (x - 1) * Real.log (D / q) :=
          mul_le_mul_of_nonpos_right (by linarith) hneg.le
        have h2 : -Real.log (D / q) ≤ max 0 (-Real.log (D / q)) := le_max_right _ _
        linarith
    have hcomp : Real.log q * (x ^ 2 / 2 + c₁ * x) ≤ -(Real.log q / 2) * c₁ ^ 2 := by
      have hid : Real.log q * (x ^ 2 / 2 + c₁ * x) =
          -(Real.log q / 2) * c₁ ^ 2 + (Real.log q / 2) * (x + c₁) ^ 2 := by ring
      rw [hid]
      have hnonpos : (Real.log q / 2) * (x + c₁) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hlogDq : Real.log (D / q) = (c₁ + 5 / 2) * Real.log q := by
      dsimp [c₁]; field_simp [hlogq.ne]; ring
    calc (N₀ : ℝ) * Real.log r + (N₀ : ℝ) * Real.log (D / q)
        ≤ Real.log q * (x ^ 2 - x) + (x * Real.log (D / q) + max 0 (-Real.log (D / q))) := by
          have hm : (N₀ : ℝ) * (x * Real.log q) ≤ (x ^ 2 - x) * Real.log q := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonpos_right hNx hlogq.le
          rw [hlogr_eq]
          linarith
      _ = Real.log q * (x ^ 2 / 2 + c₁ * x) + max 0 (-Real.log (D / q)) +
            (3 / 2 : ℝ) * Real.log r + (Real.log r) ^ 2 / (2 * Real.log q) := by
          rw [hlogr_eq, hlogDq]; field_simp [hlogq.ne]; ring
      _ ≤ -(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q)) +
            (3 / 2 : ℝ) * Real.log r + (Real.log r) ^ 2 / (2 * Real.log q) := by linarith
  calc r ^ N₀ * (D / q) ^ N₀ / (1 - r * D / q)
      ≤ (r ^ N₀ * (D / q) ^ N₀) / (1 / 2) :=
        div_le_div_of_nonneg_left hLHS_pos.le (by norm_num) hden
    _ = 2 * (r ^ N₀ * (D / q) ^ N₀) := by ring
    _ ≤ 2 * (Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
          r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q))) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = 2 * Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
          r ^ (3 / 2 : ℝ) * Real.exp ((Real.log r) ^ 2 / (2 * Real.log q)) := by ring

/-- Level 0 optimal truncation bound (L927–930): taking
$N_o(z) = \lfloor \ln\|z\| / \ln q \rfloor$ on $0 < \|z\| < \min(1, q / (2D))$ in any proper
sector $|\arg z| \le \theta < \pi$,
$$\|R_{N_o, E}(z)\| \le C_{\mathrm{opt}}\, \|z\|^{3/2}
  \exp\!\left(\frac{\ln^2\|z\|}{2\ln q}\right).$$ -/
theorem remainder_level0_optimal_bound {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (_hθ0 : 0 ≤ θ) (hθ : θ < Real.pi) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ C_opt : ℝ, 0 ≤ C_opt ∧ ∀ {z : ℂ}, z ≠ 0 → |z.arg| ≤ θ →
      ‖z‖ < min 1 (q / (2 * D)) →
      ‖remainderE q a b (Nat.floor (Real.log ‖z‖ / Real.log q)) z‖ ≤
        C_opt * ‖z‖ ^ (3 / 2 : ℝ) * Real.exp ((Real.log ‖z‖) ^ 2 / (2 * Real.log q)) := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let c₁ : ℝ := Real.log (D / q) / Real.log q - 5 / 2
  let C_q : ℝ := max 1 (Real.exp (-((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q)))
  let Q_inf : ℝ := max 0 (TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q)
  let C_opt : ℝ := C_q * M *
    (q ^ (-2 : ℤ) * Q_inf +
      2 * Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))))
  have hCq_pos : 0 < C_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ_nn : 0 ≤ Q_inf := le_max_left _ _
  have hC_opt_nn : 0 ≤ C_opt := by
    dsimp [C_opt]; positivity
  refine ⟨C_opt, hC_opt_nn, fun {z} hz0 harg hz_rad ↦ ?_⟩
  have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr1 : ‖z‖ < 1 := hz_rad.trans_le (min_le_left _ _)
  have hr_half : ‖z‖ < q / (2 * D) := hz_rad.trans_le (min_le_right _ _)
  have hr_rad : ‖z‖ < q / D := lt_trans hr_half (by
    rw [div_lt_div_iff₀ (by positivity) hD]; nlinarith)
  set N₀ : ℕ := Nat.floor (Real.log ‖z‖ / Real.log q)
  have hrem_bd :
      ‖remainderE q a b N₀ z‖ ≤
        C_q * M * ‖z‖ ^ N₀ *
          (q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) *
              TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
            (D / q) ^ N₀ / (1 - ‖z‖ * D / q)) := by
    by_cases hM0 : M = 0
    · by_cases hpi2 : |z.arg| ≤ Real.pi / 2
      · have hbase := remainderE_bound_halfplane hq0 hq1 hM hD ha0 hb0 hsum hz0 hpi2 hr_rad N₀
        simpa [hM0] using hbase
      · have hz_lo : Real.pi / 2 < |z.arg| := not_le.mp hpi2
        have hz_slit : z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_arg]
          have hlt : z.arg < Real.pi := (abs_lt.mp (lt_of_le_of_lt harg hθ)).2
          exact ⟨hlt.ne, hz0⟩
        have hbase := remainderE_bound_sector hq0 hq1 hM hD ha0 hb0 hsum hz_slit hz_lo hr_rad N₀
        simpa [hM0] using hbase
    · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      by_cases hpi2 : |z.arg| ≤ Real.pi / 2
      · have hbase := remainderE_bound_halfplane hq0 hq1 hM hD ha0 hb0 hsum hz0 hpi2 hr_rad N₀
        have hfactor_nn :
            0 ≤ M * ‖z‖ ^ N₀ *
              (q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) *
                  TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
                (D / q) ^ N₀ / (1 - ‖z‖ * D / q)) :=
          (norm_nonneg (remainderE q a b N₀ z)).trans hbase
        have h1_le : 1 ≤ C_q := le_max_left _ _
        calc ‖remainderE q a b N₀ z‖
            ≤ 1 * (M * ‖z‖ ^ N₀ * _) := by simpa using hbase
          _ ≤ C_q * (M * ‖z‖ ^ N₀ * _) := mul_le_mul_of_nonneg_right h1_le hfactor_nn
          _ = C_q * M * ‖z‖ ^ N₀ * _ := by ring
      · have hz_lo : Real.pi / 2 < |z.arg| := not_le.mp hpi2
        have hz_slit : z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_arg]
          have hlt : z.arg < Real.pi := (abs_lt.mp (lt_of_le_of_lt harg hθ)).2
          exact ⟨hlt.ne, hz0⟩
        have hbase := remainderE_bound_sector hq0 hq1 hM hD ha0 hb0 hsum hz_slit hz_lo hr_rad N₀
        have hsq : (|z.arg| - Real.pi / 2) ^ 2 ≤ (max 0 (θ - Real.pi / 2)) ^ 2 := by
          have hpos1 : 0 ≤ |z.arg| - Real.pi / 2 := sub_nonneg.mpr hz_lo.le
          have hle1 : |z.arg| - Real.pi / 2 ≤ max 0 (θ - Real.pi / 2) :=
            le_trans (by linarith) (le_max_right _ _)
          exact pow_le_pow_left₀ hpos1 hle1 2
        have harg_le : -((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q) ≤
            -((max 0 (θ - Real.pi / 2)) ^ 2) / (2 * Real.log q) := by
          rw [neg_div, neg_div, neg_le_neg_iff, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonpos_right hsq (inv_nonpos.mpr (by linarith))
        have hexp_le : Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) ≤ C_q :=
          (Real.exp_le_exp.mpr harg_le).trans (le_max_right _ _)
        have hsum_nn :
            0 ≤ q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) *
                TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
              (D / q) ^ N₀ / (1 - ‖z‖ * D / q) := by
          by_contra hneg
          push Not at hneg
          have hpos_pref :
              0 < Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) *
                M * ‖z‖ ^ N₀ := by
            positivity
          have h1 : Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) * M * ‖z‖ ^ N₀ *
              (q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) *
                  TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
                (D / q) ^ N₀ / (1 - ‖z‖ * D / q)) < 0 :=
            mul_neg_of_pos_of_neg hpos_pref hneg
          have hrem0 : ‖remainderE q a b N₀ z‖ < 0 := lt_of_le_of_lt hbase h1
          exact (norm_nonneg (remainderE q a b N₀ z)).not_gt hrem0
        calc ‖remainderE q a b N₀ z‖
            ≤ Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) *
                (M * ‖z‖ ^ N₀ * _) := by simpa [mul_assoc] using hbase
          _ ≤ C_q * (M * ‖z‖ ^ N₀ * _) :=
              mul_le_mul_of_nonneg_right hexp_le
                (mul_nonneg (mul_nonneg hM (pow_nonneg hr0.le _)) hsum_nn)
          _ = C_q * M * ‖z‖ ^ N₀ * _ := by ring
  have ht1 := optimal_truncation_term1_bound hq0 hq1 hr0 hr1
  have ht2 := optimal_truncation_term2_bound hq0 hq1 hD hr0 hr1 hr_half.le
  calc ‖remainderE q a b N₀ z‖
      ≤ C_q * M * ‖z‖ ^ N₀ *
          (q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2)) * Q_inf +
            (D / q) ^ N₀ / (1 - ‖z‖ * D / q)) := by
        refine hrem_bd.trans ?_
        gcongr
        exact le_max_right _ _
    _ = C_q * M * ((‖z‖ ^ N₀ * q ^ (-(((N₀ : ℤ) * ((N₀ : ℤ) - 3)) / 2))) * Q_inf +
          ‖z‖ ^ N₀ * (D / q) ^ N₀ / (1 - ‖z‖ * D / q)) := by ring
    _ ≤ C_q * M * ((q ^ (-2 : ℤ) * ‖z‖ ^ (3 / 2 : ℝ) *
            Real.exp ((Real.log ‖z‖) ^ 2 / (2 * Real.log q))) * Q_inf +
          2 * Real.exp (-(Real.log q / 2) * c₁ ^ 2 + max 0 (-Real.log (D / q))) *
            ‖z‖ ^ (3 / 2 : ℝ) * Real.exp ((Real.log ‖z‖) ^ 2 / (2 * Real.log q))) := by
        gcongr
    _ = C_opt * ‖z‖ ^ (3 / 2 : ℝ) * Real.exp ((Real.log ‖z‖) ^ 2 / (2 * Real.log q)) := by
        dsimp [C_opt]; ring

/-- Exact hyperterminant change-of-variables identity on $(0, \infty)$: for $0 < q < 1$,
$n \in \mathbb{N}$, and $z \in \mathbb{C} \setminus (-\infty, 0]$,
$$\int_0^\infty \frac{\kappa_E(q^2 t)\, t^{-n}}{z + t}\,dt
  = q^{-\frac{1}{2}n(n-5)}\, z^{-n}\, v_{n, E}(z).$$ -/
theorem integral_Ioi_kappaE_mul_zpow_div_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (∫ t in Set.Ioi (0 : ℝ),
        kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-(n : ℤ)) / (z + (t : ℂ))) =
      (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 5)) / 2)) * z ^ (-(n : ℤ)) * vHyperE q n z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hv := zpow_mul_kappa_div_one_add_eq hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n hz
  have hexp_sum :
      ((n : ℤ) * ((n : ℤ) - 3)) / 2 + (-(((n : ℤ) * ((n : ℤ) - 5)) / 2)) = (n : ℤ) := by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
    have h1 : (n : ℤ) * ((n : ℤ) - 3) = 2 * (k - (n : ℤ)) := by linarith
    have h2 : (n : ℤ) * ((n : ℤ) - 5) = 2 * (k - 2 * (n : ℤ)) := by linarith
    have hd1 : (n : ℤ) * ((n : ℤ) - 3) / 2 = k - (n : ℤ) := by omega
    have hd2 : (n : ℤ) * ((n : ℤ) - 5) / 2 = k - 2 * (n : ℤ) := by omega
    rw [hd1, hd2]; omega
  have hrhs_eq :
      (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 5)) / 2)) * z ^ (-(n : ℤ)) * vHyperE q n z =
        (q : ℂ) ^ n *
          ∫ τ in Set.Ioi (0 : ℝ),
            (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
    rw [vHyperE_def, hv]
    calc (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 5)) / 2)) * z ^ (-(n : ℤ)) *
          ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
            ∫ τ in Set.Ioi (0 : ℝ),
              (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z))
        = ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
              (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 5)) / 2))) *
            (z ^ (-(n : ℤ)) * z ^ (n : ℤ)) *
            ∫ τ in Set.Ioi (0 : ℝ),
              (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
          rw [zpow_natCast]; ring
      _ = (q : ℂ) ^ n *
            ∫ τ in Set.Ioi (0 : ℝ),
              (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
          rw [← zpow_add₀ hq_ne, hexp_sum, zpow_natCast, ← zpow_add₀ hz0, neg_add_cancel,
            zpow_zero, mul_one]
  rw [hrhs_eq]
  have him : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u, fun ht ↦ ⟨Real.log t, Real.exp_log ht⟩⟩
  let F : ℝ → ℂ := fun t ↦
    kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-(n : ℤ)) / (z + (t : ℂ))
  let G : ℝ → ℂ := fun τ ↦
    (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)
  have hcov_F : (∫ t in Set.Ioi (0 : ℝ), F t) =
      ∫ u : ℝ, (Real.exp u : ℂ) * F (Real.exp u) := by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn F
    rw [him, MeasureTheory.setIntegral_univ] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
  have hcov_G : (∫ τ in Set.Ioi (0 : ℝ), G τ) =
      ∫ v : ℝ, (Real.exp v : ℂ) * G (Real.exp v) := by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn G
    rw [him, MeasureTheory.setIntegral_univ] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos v), Complex.real_smul]
  have hshift : (∫ u : ℝ, (Real.exp u : ℂ) * F (Real.exp u)) =
      ∫ v : ℝ, (Real.exp (-v - Real.log q) : ℂ) * F (Real.exp (-v - Real.log q)) := by
    have h1 : (∫ u : ℝ, (Real.exp u : ℂ) * F (Real.exp u)) =
        ∫ u : ℝ, (Real.exp (-u) : ℂ) * F (Real.exp (-u)) :=
      (integral_neg_eq_self (fun u : ℝ ↦ (Real.exp u : ℂ) * F (Real.exp u)) volume).symm
    have h2 : (∫ u : ℝ, (Real.exp (-u) : ℂ) * F (Real.exp (-u))) =
        ∫ v : ℝ, (Real.exp (-(v + Real.log q)) : ℂ) * F (Real.exp (-(v + Real.log q))) :=
      (integral_add_right_eq_self (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * F (Real.exp (-u)))
        (Real.log q)).symm
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [show -(v + Real.log q) = -v - Real.log q by ring]
  rw [hcov_F, hshift, hcov_G, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  let τ : ℝ := Real.exp v
  have hτ_pos : 0 < τ := Real.exp_pos v
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
  have hτ_slit : (τ : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hτ_pos)
  have hexp_eq : Real.exp (-v - Real.log q) = (q * τ)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hq0]
    dsimp [τ]; ring
  have hexp_c : (Real.exp (-v - Real.log q) : ℂ) = ((q : ℂ) * (τ : ℂ))⁻¹ := by
    rw [hexp_eq]; push_cast; rfl
  have hκ_eq : kappaE q ((q : ℂ) ^ 2 * ((q : ℂ) * (τ : ℂ))⁻¹) = kappaE q (τ : ℂ) := by
    have harg : (q : ℂ) ^ 2 * ((q : ℂ) * (τ : ℂ))⁻¹ = (q : ℂ) ^ (1 : ℤ) * (τ : ℂ)⁻¹ := by
      rw [zpow_one]; field_simp [hq_ne, hτ_ne]
    rw [harg, kappaE_qpow_mul hq0 hq1 1 (inv_ne_zero hτ_ne), zpow_one,
      show ((1 : ℤ) - 1) = 0 by rfl, mul_zero, Int.zero_ediv, zpow_zero, mul_one,
      kappaE_inv hq0 hq1 hτ_slit]
    field_simp [hτ_ne]
  have hden_ne : 1 + (τ : ℂ) * (q : ℂ) * z ≠ 0 := by
    intro h0
    have hprod : (τ : ℂ) * (q : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
    have hz_eq : z = -(((τ * q : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hqt : (τ : ℂ) * (q : ℂ) ≠ 0 := mul_ne_zero hτ_ne hq_ne
      calc z = ((τ : ℂ) * (q : ℂ))⁻¹ * ((τ : ℂ) * (q : ℂ) * z) := by field_simp [hτ_ne, hq_ne]
        _ = ((τ : ℂ) * (q : ℂ))⁻¹ * (-1) := by rw [hprod]
        _ = -(((τ * q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hz_eq] at hz
    rcases hz with hre | him
    · simp only [Complex.neg_re, Complex.ofReal_re] at hre
      have : 0 < (τ * q)⁻¹ := inv_pos.mpr (mul_pos hτ_pos hq0)
      linarith
    · simp at him
  dsimp [F, G]
  rw [hexp_c, hκ_eq, inv_zpow, zpow_neg, inv_inv, mul_zpow, zpow_natCast, zpow_natCast]
  have hpow_tau : (τ : ℂ) ^ ((n : ℤ) - 1) = (τ : ℂ) ^ n * (τ : ℂ)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hτ_ne, zpow_natCast, zpow_neg_one]
  rw [hpow_tau]
  field_simp [hq_ne, hτ_ne, hden_ne]
  ring

/-- Level 1 hyperterminant re-expansion (`\eqref{RNzLevel1}`, L913–921): for $M_0 \le N_0$,
$0 < R < q / D$, and $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < R$,
$$R_{N_0, E}(z) = (-1)^{N_0} K(q) \sum_{m=0}^{M_0 - 1} (-z)^m d_m\,
    q^{-\frac{1}{2}(N_0 - m)(N_0 - m - 5)} v_{N_0 - m, E}(z) + \mathrm{err}_{N_0, M_0}(z),$$
where the error equals the sum of the $u$-Maclaurin tail integral on $(0, R)$, the truncated
infinite tail on $[R, \infty)$, and the outer circle integral on $|t| = R$. -/
theorem remainderE_level1_expansion {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (N₀ M₀ : ℕ) (hMN : M₀ ≤ N₀)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hzR : ‖z‖ < R) :
    remainderE q a b N₀ z =
      (-1 : ℂ) ^ N₀ * stokesMult (q : ℂ) a b *
          (∑ m ∈ Finset.range M₀,
            (-z) ^ m * dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
              vHyperE q (N₀ - m) z) +
        ((-z) ^ N₀ * stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
                (uSol (q : ℂ) a b (-(t : ℂ)) -
                  ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
                (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ))) -
          (-z) ^ N₀ * stokesMult (q : ℂ) a b *
            ∑ m ∈ Finset.range M₀,
              (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
                (∫ t in Set.Ici R,
                  kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-((N₀ - m : ℕ) : ℤ)) /
                    (z + (t : ℂ))) +
          z ^ N₀ * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolE q a b t * t ^ (-(N₀ : ℤ)) / (t - z))) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hκ_cont : ContinuousOn (kappaE q) Complex.slitPlane :=
    (differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn
  have hκ_bd : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ k * kappaE q (x : ℂ)‖ ≤ C := fun k ↦ by
    obtain ⟨C, hC, hbd⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hpi2_pos.le
      hpi2_lt k
    refine ⟨C, hC, fun x hx ↦ (hbd (x : ℂ) (Complex.ofReal_mem_openSector hx hpi2_pos)).trans ?_⟩
    exact div_le_self hC (by have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _; nlinarith)
  have hIoo_k : ∀ k : ℤ, IntegrableOn
      (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
      (Set.Ioo (0 : ℝ) R) := fun k ↦ by
    obtain ⟨c, hc_pos, hlow⟩ := slitPlane_add_real_pos_norm_ge hz
    obtain ⟨C_k, hCk, hk_bd⟩ := hκ_bd k
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
        (volume.restrict (Set.Ioo (0 : ℝ) R)) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
          (Set.Ioo (0 : ℝ) R) := fun t ht ↦ by
        have hqt_slit : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            exact mul_pos (sq_pos_of_pos hq0) ht.1)
        have hden : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
          have := hlow t ht.1; rw [h0, norm_zero] at this; linarith
        have h1 : ContinuousAt (fun s : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (s : ℂ))) t :=
          ((hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hqt_slit)).comp
            (continuousAt_const.mul continuousAt_id :
              ContinuousAt (fun w : ℂ ↦ (q : ℂ) ^ 2 * w) (t : ℂ))).comp
            Complex.continuous_ofReal.continuousAt
        have hzpow_c : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ k) (t : ℂ) :=
          differentiableAt_id.zpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
        have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ k) t :=
          hzpow_c.continuousAt.comp Complex.continuous_ofReal.continuousAt
        have h3 : ContinuousAt (fun s : ℝ ↦ z + (s : ℂ)) t :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact ((h1.mul h2).div h3 hden).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := C_k * q ^ (-(2 * k)) / c)
      (hs := by simp [Real.volume_Ioo])).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hqt_pos : 0 < q ^ 2 * t := mul_pos (sq_pos_of_pos hq0) ht.1
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hpow_eq : (t : ℂ) ^ k = (q : ℂ) ^ (-(2 * k)) * ((q : ℂ) ^ 2 * (t : ℂ)) ^ k := by
      rw [mul_zpow, ← zpow_ofNat, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hq_ne,
        show -(2 * k) + 2 * k = 0 by ring, zpow_zero, one_mul]
    have hnorm_kap : ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ ≤ C_k := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using hk_bd (q ^ 2 * t) hqt_pos
    rw [norm_div, hpow_eq, show kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
        ((q : ℂ) ^ (-(2 * k)) * ((q : ℂ) ^ 2 * (t : ℂ)) ^ k) =
        (q : ℂ) ^ (-(2 * k)) * (((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))) by
        ring, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
    have hnum : q ^ (-(2 * k)) *
        ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ ≤
        C_k * q ^ (-(2 * k)) :=
      (mul_le_mul_of_nonneg_left hnorm_kap (zpow_nonneg hq0.le _)).trans_eq (mul_comm _ _)
    exact div_le_div₀ (by positivity) hnum hc_pos (hlow t ht.1)
  have hIoi_k : ∀ k : ℤ, IntegrableOn
      (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := fun k ↦ by
    obtain ⟨c, hc_pos, hlow⟩ := slitPlane_add_real_pos_norm_ge hz
    obtain ⟨C_k, hCk, hk_bd⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hpi2_pos.le
      hpi2_lt k
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
          (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        have hqt_slit : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            exact mul_pos (sq_pos_of_pos hq0) ht_pos)
        have hden : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
          have := hlow t ht_pos; rw [h0, norm_zero] at this; linarith
        have h1 : ContinuousAt (fun s : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (s : ℂ))) t :=
          ((hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hqt_slit)).comp
            (continuousAt_const.mul continuousAt_id :
              ContinuousAt (fun w : ℂ ↦ (q : ℂ) ^ 2 * w) (t : ℂ))).comp
            Complex.continuous_ofReal.continuousAt
        have hzpow_c : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ k) (t : ℂ) :=
          differentiableAt_id.zpow (Or.inl (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
        have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ k) t :=
          hzpow_c.continuousAt.comp Complex.continuous_ofReal.continuousAt
        have h3 : ContinuousAt (fun s : ℝ ↦ z + (s : ℂ)) t :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact ((h1.mul h2).div h3 hden).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hmaj : IntegrableOn (fun t : ℝ ↦ (C_k * q ^ (-(2 * k)) / (c * q ^ 4)) / (1 + t) ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
      have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
      have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
        (measurableEmbedding_addRight (1 : ℝ)) (f := fun u : ℝ ↦ u ^ (-2 : ℝ)) (s := Set.Ioi 1)
      rw [hpre] at hmp
      have h1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        (hmp.mpr h0).congr_fun (fun t _ ↦ by dsimp; rw [add_comm]) measurableSet_Ioi
      exact (h1.const_mul (C_k * q ^ (-(2 * k)) / (c * q ^ 4))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
          dsimp only
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht1.le,
            Real.rpow_natCast, ← div_eq_mul_inv])
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hqt_pos : 0 < q ^ 2 * t := mul_pos (sq_pos_of_pos hq0) ht_pos
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hpow_eq : (t : ℂ) ^ k = (q : ℂ) ^ (-(2 * k)) * ((q : ℂ) ^ 2 * (t : ℂ)) ^ k := by
      rw [mul_zpow, ← zpow_ofNat, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hq_ne,
        show -(2 * k) + 2 * k = 0 by ring, zpow_zero, one_mul]
    have hqt_mem : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.openSector (Real.pi / 2) := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using
        Complex.ofReal_mem_openSector hqt_pos hpi2_pos
    have hnorm_kap :
        ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ ≤
          C_k / (1 + q ^ 2 * t) ^ 2 := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul, Real.norm_of_nonneg hqt_pos.le,
        abs_of_pos ht_pos] using hk_bd ((q : ℂ) ^ 2 * (t : ℂ)) hqt_mem
    have hq_sq_lt1 : q ^ 2 ≤ 1 := by nlinarith
    have hden_q : q ^ 2 * (1 + t) ≤ 1 + q ^ 2 * t := by nlinarith
    have hden_sq : q ^ 4 * (1 + t) ^ 2 ≤ (1 + q ^ 2 * t) ^ 2 := by
      have h1 : (q ^ 2 * (1 + t)) ^ 2 ≤ (1 + q ^ 2 * t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_q 2
      linarith [show (q ^ 2 * (1 + t)) ^ 2 = q ^ 4 * (1 + t) ^ 2 by ring]
    have hkap_inv : C_k / (1 + q ^ 2 * t) ^ 2 ≤ C_k / (q ^ 4 * (1 + t) ^ 2) :=
      div_le_div_of_nonneg_left hCk (by positivity) hden_sq
    rw [norm_div, hpow_eq, show kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
        ((q : ℂ) ^ (-(2 * k)) * ((q : ℂ) ^ 2 * (t : ℂ)) ^ k) =
        (q : ℂ) ^ (-(2 * k)) * (((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))) by
        ring, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
    calc q ^ (-(2 * k)) * ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ /
          ‖z + (t : ℂ)‖
        ≤ (q ^ (-(2 * k)) * (C_k / (q ^ 4 * (1 + t) ^ 2))) / c :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hnorm_kap.trans hkap_inv) (zpow_nonneg hq0.le _))
            hc_pos (hlow t ht_pos)
      _ = (C_k * q ^ (-(2 * k)) / (c * q ^ 4)) / (1 + t) ^ 2 := by
          have ht1_ne : (1 + t) ^ 2 ≠ 0 := by positivity
          field_simp [hq0.ne', hc_pos.ne', ht1_ne]
  rw [remainderE_eq_cauchyHeine hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR N₀ hz hzR]
  have h_u_base : IntegrableOn
      (fun t : ℝ ↦
        kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
          (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)))
      (Set.Ioo (0 : ℝ) R) :=
    integrableOn_Ioo_kappa_uSol_zpow_div hq0 hq1 hD hR_pos hR hsum hκ_cont hκ_bd hz (-(N₀ : ℤ))
  have h_u_sum : IntegrableOn
      (fun t : ℝ ↦
        ∑ m ∈ Finset.range M₀,
          (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
            (kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) / (z + (t : ℂ))))
      (Set.Ioo (0 : ℝ) R) :=
    integrable_finsetSum _ fun m _ ↦ (hIoo_k ((m : ℤ) - (N₀ : ℤ))).const_mul _
  have h_u_split :
      (∫ t in Set.Ioo (0 : ℝ) R,
        kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
          (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ))) =
        (∑ m ∈ Finset.range M₀,
          (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
            ∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) / (z + (t : ℂ))) +
          ∫ t in Set.Ioo (0 : ℝ) R,
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
              (uSol (q : ℂ) a b (-(t : ℂ)) -
                ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
              (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)) := by
    have h_eq_fn :
        Set.EqOn
          (fun t : ℝ ↦
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)))
          (fun t : ℝ ↦
            (∑ m ∈ Finset.range M₀,
              (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
                (kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) /
                  (z + (t : ℂ)))) +
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
                (uSol (q : ℂ) a b (-(t : ℂ)) -
                  ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
                (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)))
          (Set.Ioo (0 : ℝ) R) := fun t ht ↦ by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hpow_split : ∀ m : ℕ,
          (-(t : ℂ)) ^ m * (t : ℂ) ^ (-(N₀ : ℤ)) =
            (-1 : ℂ) ^ m * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) :=
        fun m ↦ by
          rw [neg_eq_neg_one_mul, mul_pow, ← zpow_natCast (t : ℂ) m, mul_assoc, ← zpow_add₀ ht0,
            sub_eq_add_neg]
      have hu_eq : uSol (q : ℂ) a b (-(t : ℂ)) =
          (∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) +
            (uSol (q : ℂ) a b (-(t : ℂ)) -
              ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) := by ring
      calc kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ))
          = (∑ m ∈ Finset.range M₀,
                kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
                  (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ))) +
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
                (uSol (q : ℂ) a b (-(t : ℂ)) -
                  ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
                (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)) := by
            conv_lhs => rw [hu_eq, mul_add, add_mul, add_div, Finset.mul_sum, Finset.sum_mul,
              Finset.sum_div]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
                (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)) =
                dCoeff (q : ℂ) a b m * ((-(t : ℂ)) ^ m * (t : ℂ) ^ (-(N₀ : ℤ))) *
                  kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) / (z + (t : ℂ)) by ring, hpow_split m]
            ring
    have h_u_tail : IntegrableOn
        (fun t : ℝ ↦
          kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) *
            (uSol (q : ℂ) a b (-(t : ℂ)) -
              ∑ m ∈ Finset.range M₀, dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m) *
            (t : ℂ) ^ (-(N₀ : ℤ)) / (z + (t : ℂ)))
        (Set.Ioo (0 : ℝ) R) := by
      refine (h_u_base.sub h_u_sum).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      simp only [Pi.sub_apply]
      exact (eq_sub_of_add_eq' (h_eq_fn ht).symm).symm
    have h_sum_int :
        (∫ t in Set.Ioo (0 : ℝ) R,
          ∑ m ∈ Finset.range M₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              (kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) /
                (z + (t : ℂ)))) =
          ∑ m ∈ Finset.range M₀,
            ∫ t in Set.Ioo (0 : ℝ) R,
              (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
                (kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) /
                  (z + (t : ℂ))) :=
      integral_finsetSum _ fun m _ ↦ (hIoo_k ((m : ℤ) - (N₀ : ℤ))).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq_fn, integral_add h_u_sum h_u_tail, h_sum_int]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul]
  have h_split_tail : ∀ m ∈ Finset.range M₀,
      (∫ t in Set.Ioo (0 : ℝ) R,
        kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) / (z + (t : ℂ))) =
        (q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
          z ^ (-((N₀ - m : ℕ) : ℤ)) * vHyperE q (N₀ - m) z -
        ∫ t in Set.Ici R,
          kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-((N₀ - m : ℕ) : ℤ)) / (z + (t : ℂ)) := by
    intro m hm
    have hm_lt : m < M₀ := Finset.mem_range.mp hm
    have hexp_mn : (m : ℤ) - (N₀ : ℤ) = -((N₀ - m : ℕ) : ℤ) := by omega
    rw [hexp_mn]
    have hint_all := hIoi_k (-((N₀ - m : ℕ) : ℤ))
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) R) (Set.Ici R) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt.mpr h2 h1.2
    have hunion : Set.Ioo (0 : ℝ) R ∪ Set.Ici R = Set.Ioi (0 : ℝ) :=
      Set.Ioo_union_Ici_eq_Ioi hR_pos
    have hadd := setIntegral_union hdisj measurableSet_Ici
      (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_left))
      (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_right))
    rw [hunion, integral_Ioi_kappaE_mul_zpow_div_add hq0 hq1 (N₀ - m) hz] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have hsum_terms :
      (-z) ^ N₀ * stokesMult (q : ℂ) a b *
          (∑ m ∈ Finset.range M₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              ∫ t in Set.Ioo (0 : ℝ) R,
                kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) /
                  (z + (t : ℂ))) =
        (-1 : ℂ) ^ N₀ * stokesMult (q : ℂ) a b *
            (∑ m ∈ Finset.range M₀,
              (-z) ^ m * dCoeff (q : ℂ) a b m *
                (q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
                vHyperE q (N₀ - m) z) -
          (-z) ^ N₀ * stokesMult (q : ℂ) a b *
            ∑ m ∈ Finset.range M₀,
              (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
                ∫ t in Set.Ici R,
                  kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-((N₀ - m : ℕ) : ℤ)) /
                    (z + (t : ℂ)) := by
    have h_inner :
        (∑ m ∈ Finset.range M₀,
          (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
            ∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ ((m : ℤ) - (N₀ : ℤ)) / (z + (t : ℂ))) =
          (∑ m ∈ Finset.range M₀,
            (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
              ((q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
                z ^ (-((N₀ - m : ℕ) : ℤ)) * vHyperE q (N₀ - m) z)) -
            ∑ m ∈ Finset.range M₀,
              (-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
                ∫ t in Set.Ici R,
                  kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * (t : ℂ) ^ (-((N₀ - m : ℕ) : ℤ)) /
                    (z + (t : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [h_split_tail m hm, mul_sub]
    rw [h_inner, mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ N₀ := (Finset.mem_range.mp hm).le.trans hMN
    have hz_pow : (-z) ^ N₀ * (-1 : ℂ) ^ m * z ^ (-((N₀ - m : ℕ) : ℤ)) =
        (-1 : ℂ) ^ N₀ * (-z) ^ m := by
      rw [neg_eq_neg_one_mul z, mul_pow, mul_pow, ← zpow_natCast z N₀, ← zpow_natCast z m]
      have hz_exp : z ^ (N₀ : ℤ) * z ^ (-((N₀ - m : ℕ) : ℤ)) = z ^ (m : ℤ) := by
        rw [← zpow_add₀ hz0]; congr 1; omega
      calc (-1 : ℂ) ^ N₀ * z ^ (N₀ : ℤ) * (-1 : ℂ) ^ m * z ^ (-((N₀ - m : ℕ) : ℤ))
          = (-1 : ℂ) ^ N₀ * ((-1 : ℂ) ^ m * (z ^ (N₀ : ℤ) * z ^ (-((N₀ - m : ℕ) : ℤ)))) := by
            ring
        _ = (-1 : ℂ) ^ N₀ * ((-1 : ℂ) ^ m * z ^ (m : ℤ)) := by rw [hz_exp]
    calc (-z) ^ N₀ * stokesMult (q : ℂ) a b *
          ((-1 : ℂ) ^ m * dCoeff (q : ℂ) a b m *
            ((q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
              z ^ (-((N₀ - m : ℕ) : ℤ)) * vHyperE q (N₀ - m) z))
        = stokesMult (q : ℂ) a b * dCoeff (q : ℂ) a b m *
            (q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
            vHyperE q (N₀ - m) z * ((-z) ^ N₀ * (-1 : ℂ) ^ m * z ^ (-((N₀ - m : ℕ) : ℤ))) := by
          ring
      _ = stokesMult (q : ℂ) a b * dCoeff (q : ℂ) a b m *
            (q : ℂ) ^ (-((((N₀ - m : ℕ) : ℤ) * (((N₀ - m : ℕ) : ℤ) - 5)) / 2)) *
            vHyperE q (N₀ - m) z * ((-1 : ℂ) ^ N₀ * (-z) ^ m) := by rw [hz_pow]
      _ = _ := by ring
  rw [h_u_split, mul_add, hsum_terms]
  ring

/-- Level 1 Taylor term decay (L935–938): for $\|z\| < (\max(A, B)\, q^2)^{-1}$, the $N_o$-th
term of the convergent Taylor series of $u(z)$ tends to $0$ as $N_o \to \infty$:
$$\lim_{N_o \to \infty} d_{N_o} z^{N_o} = 0.$$ -/
theorem remainder_level1_term_tendsto_zero {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m)
    {z : ℂ} (hz : ‖z‖ < (max A B * q ^ 2)⁻¹) :
    Tendsto (fun N₀ : ℕ ↦ dCoeff (q : ℂ) a b N₀ * z ^ N₀) atTop (𝓝 0) :=
  (summable_dCoeff_mul_pow hq0 hq1 hA hB ha hb hz).tendsto_atTop_zero

end Hyperasymptotics

end Papers.arxiv_2611_12688
