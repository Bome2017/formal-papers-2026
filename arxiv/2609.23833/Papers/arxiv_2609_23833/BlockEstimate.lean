module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Solodky, Y. A. Volynets, "Numerical
   differentiation of functions on the half-line in a weighted uniform metric",
   arXiv:2609.23833, https://arxiv.org/abs/2609.23833. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23833/README.md.
-/

public import Papers.arxiv_2609_23833.Preliminaries
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Block Estimate, Sharpness of Noise Propagation, and Post–Widder Inversion

Formalizes the lower block estimate for derivatives of orthonormal Laguerre polynomials from
Section 4, its application to the sharpness of the noise-propagation bound
from Section 2, and the analytical Post–Widder Laplace inversion
formulas for `F(t) = (t + 3)⁻¹` from Section 5 (`(\ref{postwidder})`) of Solodky and Volynets,
*Numerical differentiation of functions on the half-line in a weighted uniform metric*
(`arXiv:2609.23833`).

## Main declarations

* **Modified Bessel bound and block constant**: `besselI_zero_one_lt`, `two_sub_besselI_mul_exp_gt`,
  `blockConst`, `blockConst_def`, `blockConst_pos`.
* **Block lower estimate (Lemma 4.1, )**: `lemma_BE_term` (single-term lower
  bound at `t_* = 1 / (12 N)`) and `lemma_BE` (uniform weighted block lower bound
  `‖f^{(r)} √w‖_C ≥ \bar{c} N^{r + 1}`).
* **Sharpness of noise propagation (Remark 2.4, )**: `rem_noise_sharp`.
* **Post–Widder Laplace inversion (Section 5, `(\ref{postwidder})`)**: `postWidderOp`,
  `postWidderOp_def`, `iteratedDeriv_inv_add_three`, `postWidderOp_inv_add_three`, and
  `tendsto_postWidderOp_inv_add_three`.

## Source correspondence

* Section 4 (, lines 751–810), `DifLag_20260920_en.tex`:
  - `(\ref{bessel})` and `I_0(1) = 1.2660658\ldots`: `besselI_zero_one_lt`,
    `two_sub_besselI_mul_exp_gt`.
  - `\bar{c} = \frac{0.7039}{\Gamma(\alpha + r + 1)} 12^{-\alpha/2}`: `blockConst`.
  - Lemma 4.1: `lemma_BE_term`, `lemma_BE`.
* Section 2 (lines 535–542), `DifLag_20260920_en.tex`:
  - Remark 2.4: `rem_noise_sharp`.
* Section 5 (lines 1304–1314), `DifLag_20260920_en.tex`:
  - `(\ref{postwidder})` and `F(t) = 1 / (t + 3)`: `postWidderOp`, `iteratedDeriv_inv_add_three`,
    `postWidderOp_inv_add_three`, `tendsto_postWidderOp_inv_add_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal lp Nat Real Topology

namespace Papers.arxiv_2609_23833

/-! ### 1. Modified Bessel `I_0(1)` Bound and Block Constant `\bar{c}` -/

/-- Upper numerical bound `I_0(1) < 12661 / 10000` obtained from the first five terms of the
power series `I_0(1) = ∑_{j=0}^∞ (1 / 4)^j / (j!)^2` and a geometric tail bound. -/
theorem besselI_zero_one_lt : Real.besselI 0 1 < (12661 / 10000 : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))
  have hsum : HasSum a (Real.besselI 0 1) := by
    simpa [a, Nat.cast_zero, add_zero] using Real.hasSum_besselI_natCast 0 1
  have hsplit : Real.besselI 0 1 = (∑ j ∈ range 5, a j) + ∑' k : ℕ, a (k + 5) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add 5]
  have hhead : ∑ j ∈ range 5, a j = 186689 / 147456 := by
    rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl]
    repeat rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, zero_add, a, Nat.factorial]
    norm_num
  have hgeom_sum : Summable fun k : ℕ ↦ (1 / 14745600 : ℝ) * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∑' k : ℕ, a (k + 5) ≤ 1 / 11059200 := by
    have hterm : ∀ k : ℕ, a (k + 5) ≤ (1 / 14745600 : ℝ) * (1 / 4 : ℝ) ^ k := by
      intro k
      have hfac5 : (120 : ℝ) ≤ ((k + 5)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : 5 ≤ k + 5)
      have hfac_sq : (14400 : ℝ) ≤ ((k + 5)! : ℝ) * ((k + 5)! : ℝ) := by nlinarith
      have hpow : ((1 : ℝ) / 2) ^ (2 * (k + 5)) = (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [show 2 * (k + 5) = 10 + 2 * k by omega, pow_add, pow_mul]
        norm_num
      dsimp [a]
      rw [hpow]
      calc (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ k / (((k + 5)! : ℝ) * ((k + 5)! : ℝ))
          ≤ (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ k / 14400 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac_sq
        _ = (1 / 14745600 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
    calc ∑' k : ℕ, a (k + 5)
        ≤ ∑' k : ℕ, (1 / 14745600 : ℝ) * (1 / 4 : ℝ) ^ k :=
          (hsum.summable.comp_injective (add_left_injective 5)).tsum_le_tsum hterm hgeom_sum
      _ = (1 / 14745600 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := tsum_mul_left
      _ = (1 / 14745600 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / 11059200 := by norm_num
  have hnum : (186689 / 147456 : ℝ) + 1 / 11059200 < 12661 / 10000 := by norm_num
  rw [hsplit, hhead]
  linarith

/-- Lower numerical bound `(2 - I_0(1)) * exp (-1 / 24) > 7039 / 10000` used in Lemma 4.1. -/
theorem two_sub_besselI_mul_exp_gt :
    (7039 / 10000 : ℝ) < (2 - Real.besselI 0 1) * Real.exp (-1 / 24) := by
  have hI0 : (7339 / 10000 : ℝ) < 2 - Real.besselI 0 1 := by linarith [besselI_zero_one_lt]
  have hexp_up : Real.exp (1 / 24 : ℝ) ≤ 64855 / 62208 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 24)
      (by norm_num : (1 / 24 : ℝ) ≤ 1) zero_lt_three
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl] at hb
    repeat rw [Finset.sum_range_succ] at hb
    simp only [Finset.sum_range_zero, zero_add, Nat.factorial] at hb
    linarith
  have hexp_low : (62208 / 64855 : ℝ) ≤ Real.exp (-1 / 24) := by
    rw [show (-1 / 24 : ℝ) = -(1 / 24 : ℝ) by ring, Real.exp_neg]
    exact (inv_anti₀ (Real.exp_pos _) hexp_up).trans_eq' (by norm_num)
  calc (7039 / 10000 : ℝ) < (7339 / 10000 : ℝ) * (62208 / 64855 : ℝ) := by norm_num
    _ ≤ (2 - Real.besselI 0 1) * Real.exp (-1 / 24) :=
        mul_le_mul hI0.le hexp_low (by norm_num) (by linarith)

/-- The positive block constant `\bar{c} = (0.7039 / Γ(α + r + 1)) * 12 ^ (-α / 2)` from
Lemma 4.1. -/
@[expose] def blockConst (α : ℝ) (r : ℕ) : ℝ :=
  ((7039 / 10000 : ℝ) / Real.Gamma (α + r + 1)) * (12 : ℝ) ^ (-α / 2)

/-- Definitional unfolding of `blockConst`. -/
theorem blockConst_def (α : ℝ) (r : ℕ) :
    blockConst α r = ((7039 / 10000 : ℝ) / Real.Gamma (α + r + 1)) * (12 : ℝ) ^ (-α / 2) :=
  rfl

/-- Strict positivity of `blockConst α r` for `0 ≤ α`. -/
theorem blockConst_pos {α : ℝ} (hα : 0 ≤ α) (r : ℕ) : 0 < blockConst α r := by
  have hΓ : 0 < Real.Gamma (α + r + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [blockConst_def]
  positivity

private lemma gamma_div_gamma_mul_factorial_eq_choose {β : ℝ} (hβ : -1 < β) {m j : ℕ}
    (hjm : j ≤ m) :
    Real.Gamma ((m : ℝ) + β + 1) / (Real.Gamma ((j : ℝ) + β + 1) * ((m - j)! : ℝ)) =
      Ring.choose ((m : ℝ) + β) (m - j) := by
  have h := Polynomial.Gamma_add_nat_add_one_div_factorial (α := β + j)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (m - j)
  have harg1 : β + (j : ℝ) + ((m - j : ℕ) : ℝ) + 1 = (m : ℝ) + β + 1 := by
    rw [Nat.cast_sub hjm]; ring
  have harg2 : β + (j : ℝ) + 1 = (j : ℝ) + β + 1 := by ring
  have harg3 : β + (j : ℝ) + ((m - j : ℕ) : ℝ) = (m : ℝ) + β := by
    rw [Nat.cast_sub hjm]; ring
  rw [harg1, harg2, harg3] at h
  have hΓj : Real.Gamma ((j : ℝ) + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hmj0 : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have h1 : Real.Gamma ((m : ℝ) + β + 1) =
      Real.Gamma ((j : ℝ) + β + 1) * Ring.choose ((m : ℝ) + β) (m - j) * ((m - j)! : ℝ) :=
    (div_eq_iff hmj0).mp h
  rw [div_eq_iff (mul_ne_zero hΓj hmj0)]
  linear_combination h1

private lemma genLaguerre_eval_ge_sub_besselI {β t : ℝ} (hβ : 0 ≤ β) (ht0 : 0 ≤ t)
    (m : ℕ) (hmt : (m : ℝ) * t ≤ 1 / 4) :
    Ring.choose ((m : ℝ) + β) m * (2 - Real.besselI 0 1) ≤
      (Polynomial.genLaguerre ℝ β m).eval t := by
  let c₀ : ℝ := Ring.choose ((m : ℝ) + β) m
  have hc₀_eq : Real.Gamma ((m : ℝ) + β + 1) / (Real.Gamma (β + 1) * (m ! : ℝ)) = c₀ := by
    simpa [c₀] using gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) (Nat.zero_le m)
  have hc₀ : 0 < c₀ := by
    have hΓm : 0 < Real.Gamma ((m : ℝ) + β + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hΓβ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [← hc₀_eq]
    positivity
  rw [Polynomial.genLaguerre_eval_eq_sum_gamma (by linarith) m t]
  have hsplit : ∑ j ∈ range (m + 1),
      Real.Gamma ((m : ℝ) + β + 1) / (Real.Gamma ((j : ℝ) + β + 1) * ((m - j)! : ℝ)) *
        ((-t) ^ j / (j ! : ℝ)) =
      c₀ + ∑ j ∈ Finset.Ico 1 (m + 1),
        Ring.choose ((m : ℝ) + β) (m - j) * ((-t) ^ j / (j ! : ℝ)) := by
    have hIco : range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    congr 1
    · simpa [c₀] using hc₀_eq
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      rw [gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) hjm]
  have htail_bound :
      -(c₀ * ∑ j ∈ Finset.Ico 1 (m + 1), ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) ≤
        ∑ j ∈ Finset.Ico 1 (m + 1),
          Ring.choose ((m : ℝ) + β) (m - j) * ((-t) ^ j / (j ! : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hch_nn : 0 ≤ Ring.choose ((m : ℝ) + β) (m - j) := by
      rw [← gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) hjm]
      have hΓm : 0 < Real.Gamma ((m : ℝ) + β + 1) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hΓj : 0 < Real.Gamma ((j : ℝ) + β + 1) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
      positivity
    have hratio := Real.choose_add_div_choose_le hβ hjm
    have hch_le : Ring.choose ((m : ℝ) + β) (m - j) ≤ c₀ * ((m : ℝ) ^ j / (j ! : ℝ)) :=
      (div_le_iff₀ hc₀).mp hratio |>.trans_eq (mul_comm _ _)
    have hterm_abs :
        Ring.choose ((m : ℝ) + β) (m - j) * (t ^ j / (j ! : ℝ)) ≤
          c₀ * (((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) := by
      calc Ring.choose ((m : ℝ) + β) (m - j) * (t ^ j / (j ! : ℝ))
          ≤ (c₀ * ((m : ℝ) ^ j / (j ! : ℝ))) * (t ^ j / (j ! : ℝ)) := by gcongr
        _ = c₀ * (((m : ℝ) * t) ^ j / ((j ! : ℝ) * (j ! : ℝ))) := by
            rw [mul_pow]; ring
        _ ≤ c₀ * ((1 / 4 : ℝ) ^ j / ((j ! : ℝ) * (j ! : ℝ))) := by gcongr
        _ = c₀ * (((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) := by
            rw [pow_mul]; norm_num
    have hneg_le : -(Ring.choose ((m : ℝ) + β) (m - j) * (t ^ j / (j ! : ℝ))) ≤
        Ring.choose ((m : ℝ) + β) (m - j) * ((-t) ^ j / (j ! : ℝ)) := by
      have habs : |Ring.choose ((m : ℝ) + β) (m - j) * ((-t) ^ j / (j ! : ℝ))| =
          Ring.choose ((m : ℝ) + β) (m - j) * (t ^ j / (j ! : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hch_nn, abs_div, abs_pow, abs_neg, abs_of_nonneg ht0,
          abs_of_pos (by positivity : 0 < (j ! : ℝ))]
      rw [← habs]
      exact neg_abs_le _
    linarith
  have hbessel_sub :
      ∑ j ∈ Finset.Ico 1 (m + 1), ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ)) ≤
        Real.besselI 0 1 - 1 := by
    have hb : HasSum (fun j : ℕ ↦ ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ)))
        (Real.besselI 0 1) := by
      simpa [Nat.cast_zero, add_zero] using Real.hasSum_besselI_natCast 0 1
    have hrange_le :
        ∑ j ∈ range (m + 1), ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ)) ≤
          Real.besselI 0 1 :=
      (hb.summable.sum_le_tsum (range (m + 1)) fun j _ ↦ by positivity).trans_eq hb.tsum_eq
    have hIco : range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp)] at hrange_le
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at hrange_le
    linarith
  rw [hsplit]
  have hmul_sub :
      c₀ * (∑ j ∈ Finset.Ico 1 (m + 1), ((1 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) ≤
        c₀ * (Real.besselI 0 1 - 1) :=
    mul_le_mul_of_nonneg_left hbessel_sub hc₀.le
  linarith

private lemma pow_le_factorial_add_div_factorial (m r : ℕ) :
    (m : ℝ) ^ r ≤ (((m + r)! : ℝ) / (m ! : ℝ)) := by
  induction r with
  | zero => simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  | succ r ih =>
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hstep : (((m + (r + 1))! : ℝ) / (m ! : ℝ)) =
        (((m + r)! : ℝ) / (m ! : ℝ)) * (((m + r : ℕ) : ℝ) + 1) := by
      rw [show m + (r + 1) = (m + r) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hm_fac]
    rw [pow_succ, hstep]
    exact mul_le_mul ih (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
      (Nat.cast_nonneg m) (by positivity)

/-! ### 2. Block Lower Estimate (Lemma 4.1, ) -/

/-- **Single-term block estimate (Lemma 4.1, )**: for `0 ≤ α`, `1 ≤ N`,
`1 ≤ r ≤ N`, and `N + r ≤ k ≤ 3 * N + r`, at `t_* = 1 / (12 N)` with `m = k - r`,
`(-1)^r (ℓ_k^{(α)})^{(r)}(t_*) √w(t_*) ≥ \bar{c} m^{r + α / 2} N^{-α / 2} ≥ \bar{c} N^r`. -/
theorem lemma_BE_term {α : ℝ} (hα : 0 ≤ α) {N r k : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hrN : r ≤ N) (hk1 : N + r ≤ k) (hk2 : k ≤ 3 * N + r) :
    let t_star : ℝ := 1 / (12 * (N : ℝ))
    let m : ℕ := k - r
    blockConst α r * (N : ℝ) ^ r ≤
        blockConst α r * (m : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2) ∧
      blockConst α r * (m : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2) ≤
        (-1 : ℝ) ^ r *
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star *
          Real.sqrt (MeasureTheory.laguerreWeight α t_star) := by
  intro t_star m
  have hrk : r ≤ k := by omega
  have hNm : N ≤ m := by dsimp [m]; omega
  have hm3N : m ≤ 3 * N := by dsimp [m]; omega
  have hm1 : 1 ≤ m := hN.trans hNm
  have hrm : r ≤ m := hrN.trans hNm
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have ht_pos : 0 < t_star := by dsimp [t_star]; positivity
  have hc_pos : 0 < blockConst α r := blockConst_pos hα r
  have hfirst : blockConst α r * (N : ℝ) ^ r ≤
      blockConst α r * (m : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2) := by
    have hN_split : (N : ℝ) ^ r = (N : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2) := by
      rw [← Real.rpow_add hN_pos, show (r : ℝ) + α / 2 + -α / 2 = (r : ℝ) by ring,
        Real.rpow_natCast]
    have hNm_pow : (N : ℝ) ^ ((r : ℝ) + α / 2) ≤ (m : ℝ) ^ ((r : ℝ) + α / 2) :=
      Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNm) (by positivity)
    rw [hN_split, mul_assoc]
    gcongr
  refine ⟨hfirst, ?_⟩
  let β : ℝ := α + r
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hΓβ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hred : (-1 : ℝ) ^ r *
      iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star *
      Real.sqrt (MeasureTheory.laguerreWeight α t_star) =
      Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) * t_star ^ (-(r : ℝ) / 2) *
        Real.laguerreFun β m t_star := by
    have h1 := reduction_identity α hrk ht_pos
    have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ r *
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star *
          Real.sqrt (MeasureTheory.laguerreWeight α t_star)
        = (-1 : ℝ) ^ r *
            (iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star *
              Real.sqrt (MeasureTheory.laguerreWeight α t_star)) := by ring
      _ = (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) *
            t_star ^ (-(r : ℝ) / 2) * Real.laguerreFun β m t_star) := by
          rw [h1]
      _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) *
            t_star ^ (-(r : ℝ) / 2) * Real.laguerreFun β m t_star := by ring
      _ = Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) * t_star ^ (-(r : ℝ) / 2) *
            Real.laguerreFun β m t_star := by rw [hsign, one_mul]
  have hmt : (m : ℝ) * t_star ≤ 1 / 4 := by
    dsimp [t_star]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm3N' : (m : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hm3N
    linarith
  have hgen := genLaguerre_eval_ge_sub_besselI hβ ht_pos.le m hmt
  let G : ℝ := Real.Gamma ((m : ℝ) + β + 1) / (m ! : ℝ)
  have hG_pos : 0 < G := by
    have hΓm : 0 < Real.Gamma ((m : ℝ) + β + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hc₀_G : Ring.choose ((m : ℝ) + β) m = G / Real.Gamma (β + 1) := by
    have h := gamma_div_gamma_mul_factorial_eq_choose (β := β) (by linarith) (Nat.zero_le m)
    simp only [Nat.cast_zero, zero_add, Nat.sub_zero] at h
    dsimp [G]
    rw [← h]
    ring
  have hsqrt_G : Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1)) *
      Ring.choose ((m : ℝ) + β) m = Real.sqrt G / Real.Gamma (β + 1) := by
    have hinv : (m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1) = G⁻¹ := by
      dsimp [G]; rw [inv_div]
    rw [hc₀_G, hinv, Real.sqrt_inv]
    have hsq : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG_pos.le
    calc (Real.sqrt G)⁻¹ * (G / Real.Gamma (β + 1))
        = (Real.sqrt G)⁻¹ * (Real.sqrt G * Real.sqrt G) / Real.Gamma (β + 1) := by rw [hsq]; ring
      _ = Real.sqrt G / Real.Gamma (β + 1) := by
          rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hG_pos).ne']
  have hpow_t : t_star ^ (-(r : ℝ) / 2) * t_star ^ (β / 2) =
      (12 : ℝ) ^ (-α / 2) * (N : ℝ) ^ (-α / 2) := by
    have h1 : t_star ^ (-(r : ℝ) / 2) * t_star ^ (β / 2) = t_star ^ (α / 2) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      dsimp [β]; ring
    rw [h1]
    dsimp [t_star]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by norm_num) hN_pos.le]
    congr 2 <;> ring
  have hexp_ge : Real.exp (-1 / 24) ≤ Real.exp (-t_star / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have ht_le : t_star ≤ 1 / 12 := by
      dsimp [t_star]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hm_pow1 : (m : ℝ) ^ ((r : ℝ) / 2) ≤ Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) := by
    have hk_eq : k = m + r := by dsimp [m]; omega
    have h1 : (m : ℝ) ^ ((r : ℝ) / 2) = Real.sqrt ((m : ℝ) ^ r) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) r, ← Real.rpow_mul hm_pos.le, mul_one_div]
    rw [h1, hk_eq]
    exact Real.sqrt_le_sqrt (pow_le_factorial_add_div_factorial m r)
  have hm_pow2 : (m : ℝ) ^ (β / 2) ≤ Real.sqrt G := by
    have h1 : (m : ℝ) ^ (β / 2) = Real.sqrt ((m : ℝ) ^ β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le, mul_one_div]
    rw [h1]
    exact Real.sqrt_le_sqrt (Real.rpow_le_Gamma_add_div_factorial hβ hm1)
  have hm_pow_prod : (m : ℝ) ^ ((r : ℝ) / 2) * (m : ℝ) ^ (β / 2) =
      (m : ℝ) ^ ((r : ℝ) + α / 2) := by
    rw [← Real.rpow_add hm_pos]
    congr 1
    dsimp [β]; ring
  have h2I0_nn : 0 ≤ 2 - Real.besselI 0 1 := by linarith [besselI_zero_one_lt]
  have hconst_le : blockConst α r ≤
      ((2 - Real.besselI 0 1) * Real.exp (-1 / 24) / Real.Gamma (β + 1)) * (12 : ℝ) ^ (-α / 2) := by
    rw [blockConst_def]
    have hnum : (7039 / 10000 : ℝ) / Real.Gamma (α + r + 1) ≤
        (2 - Real.besselI 0 1) * Real.exp (-1 / 24) / Real.Gamma (β + 1) := by
      change (7039 / 10000 : ℝ) / Real.Gamma (α + r + 1) ≤
        (2 - Real.besselI 0 1) * Real.exp (-1 / 24) / Real.Gamma (α + r + 1)
      exact div_le_div_of_nonneg_right two_sub_besselI_mul_exp_gt.le hΓβ.le
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (by norm_num) _)
  rw [hred, Real.laguerreFun_def, Polynomial.unitLaguerrePoly_def, Polynomial.eval_mul,
    Polynomial.eval_C]
  have h_eq : Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) * t_star ^ (-(r : ℝ) / 2) *
      (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1)) *
        (Polynomial.genLaguerre ℝ β m).eval t_star * t_star ^ (β / 2) *
        Real.exp (-t_star / 2)) =
      (Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) *
        (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1)) *
          (Polynomial.genLaguerre ℝ β m).eval t_star)) *
      (t_star ^ (-(r : ℝ) / 2) * t_star ^ (β / 2)) * Real.exp (-t_star / 2) := by ring
  rw [h_eq, hpow_t]
  calc blockConst α r * (m : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2)
      ≤ (((2 - Real.besselI 0 1) * Real.exp (-1 / 24) / Real.Gamma (β + 1)) *
          (12 : ℝ) ^ (-α / 2)) * (m : ℝ) ^ ((r : ℝ) + α / 2) * (N : ℝ) ^ (-α / 2) := by gcongr
    _ = ((m : ℝ) ^ ((r : ℝ) / 2) * ((m : ℝ) ^ (β / 2) / Real.Gamma (β + 1)) *
          (2 - Real.besselI 0 1)) * ((12 : ℝ) ^ (-α / 2) * (N : ℝ) ^ (-α / 2)) *
          Real.exp (-1 / 24) := by
        rw [← hm_pow_prod]
        ring
    _ ≤ (Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) * (Real.sqrt G / Real.Gamma (β + 1)) *
          (2 - Real.besselI 0 1)) * ((12 : ℝ) ^ (-α / 2) * (N : ℝ) ^ (-α / 2)) *
          Real.exp (-t_star / 2) := by gcongr
    _ = (Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) *
          (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1)) *
            (Ring.choose ((m : ℝ) + β) m * (2 - Real.besselI 0 1)))) *
          ((12 : ℝ) ^ (-α / 2) * (N : ℝ) ^ (-α / 2)) * Real.exp (-t_star / 2) := by
        rw [← hsqrt_G]; ring
    _ ≤ (Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) *
          (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + β + 1)) *
            (Polynomial.genLaguerre ℝ β m).eval t_star)) *
          ((12 : ℝ) ^ (-α / 2) * (N : ℝ) ^ (-α / 2)) * Real.exp (-t_star / 2) := by gcongr

/-- **Block lower estimate (Lemma 4.1, )**: for `0 ≤ α`, `1 ≤ N`, `1 ≤ r ≤ N`,
and any `N`-element block `Ω ⊆ [N + r, 3 N + r]`, setting `f(t) = ∑_{k ∈ Ω} ℓ_k^{(α)}(t)`,
`‖f^{(r)} √w‖_C ≥ \bar{c} N^{r + 1}`. -/
theorem lemma_BE {α : ℝ} (hα : 0 ≤ α) {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    (Ω : Finset ℕ) (hΩsub : Ω ⊆ Finset.Icc (N + r) (3 * N + r)) (hΩcard : Ω.card = N) :
    let f : ℝ → ℝ := fun t ↦ ∑ k ∈ Ω, (Polynomial.unitLaguerrePoly α k).eval t
    ENNReal.ofReal (blockConst α r * (N : ℝ) ^ (r + 1)) ≤
      weightedSupNorm α (fun t ↦ iteratedDeriv r f t.1) := by
  intro f
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let t_star : ℝ := 1 / (12 * (N : ℝ))
  have ht_pos : 0 < t_star := by dsimp [t_star]; positivity
  let t₀ : Set.Ioi (0 : ℝ) := ⟨t_star, ht_pos⟩
  have hdiff : ∀ k ∈ Ω, ContDiffAt ℝ r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x)
      t_star := by
    intro k _
    have hcont : ContDiff ℝ (r : WithTop ℕ∞)
        (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) := by
      induction Polynomial.unitLaguerrePoly α k using Polynomial.induction_on' with
      | add p q hp hq => simpa using hp.add hq
      | monomial m a => simpa using contDiff_const.mul (contDiff_id.pow m)
    exact hcont.contDiffAt
  have hderiv_sum : iteratedDeriv r f t_star =
      ∑ k ∈ Ω, iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star :=
    iteratedDeriv_fun_sum hdiff
  have hsum_terms :
      blockConst α r * (N : ℝ) ^ (r + 1) ≤
        (-1 : ℝ) ^ r * iteratedDeriv r f t_star *
          Real.sqrt (MeasureTheory.laguerreWeight α t_star) := by
    rw [hderiv_sum, Finset.mul_sum, Finset.sum_mul]
    calc blockConst α r * (N : ℝ) ^ (r + 1)
        = ∑ _k ∈ Ω, blockConst α r * (N : ℝ) ^ r := by
          rw [Finset.sum_const, hΩcard, nsmul_eq_mul, pow_succ]
          ring
      _ ≤ ∑ k ∈ Ω, (-1 : ℝ) ^ r *
            iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t_star *
            Real.sqrt (MeasureTheory.laguerreWeight α t_star) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIcc := Finset.mem_Icc.mp (hΩsub hk)
          have hterm := lemma_BE_term hα hN hr hrN hkIcc.1 hkIcc.2
          exact hterm.1.trans hterm.2
  have habs_le :
      blockConst α r * (N : ℝ) ^ (r + 1) ≤
        |iteratedDeriv r f t_star| * Real.sqrt (MeasureTheory.laguerreWeight α t_star) := by
    have hsign : (-1 : ℝ) ^ r * iteratedDeriv r f t_star ≤ |iteratedDeriv r f t_star| := by
      have habs : |(-1 : ℝ) ^ r * iteratedDeriv r f t_star| = |iteratedDeriv r f t_star| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← habs]
      exact le_abs_self _
    exact hsum_terms.trans (mul_le_mul_of_nonneg_right hsign (Real.sqrt_nonneg _))
  exact (ENNReal.ofReal_le_ofReal habs_le).trans
    (le_weightedSupNorm α (fun t ↦ iteratedDeriv r f t.1) t₀)

/-! ### 3. Sharpness of Noise Propagation (Remark 2.4, ) -/

private lemma memℓp_ite_finset_const (Ω : Finset ℕ) (c : ℝ) (p : ℝ≥0∞) :
    Memℓp (fun k : ℕ ↦ if k ∈ Ω then c else 0) p := by
  refine (memℓp_zero ?_).of_exponent_ge bot_le
  refine Ω.finite_toSet.subset fun k hk ↦ ?_
  by_contra hkΩ
  exact hk (ite_eq_right hkΩ)

private lemma norm_lp_ite_finset_const {Ω : Finset ℕ} (hΩ : Ω.Nonempty) {c : ℝ} (hc : 0 < c)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let ξ : ℕ → ℝ := fun k ↦ if k ∈ Ω then c else 0
    ‖(⟨ξ, memℓp_ite_finset_const Ω c p⟩ : ℓ^p(ℕ, ℝ))‖ = (Ω.card : ℝ) ^ invExp p * c := by
  intro ξ
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [lp.norm_eq_ciSup, invExp_top, Real.rpow_zero, one_mul]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · dsimp [ξ]
      split_ifs
      · rw [abs_of_pos hc]
      · rw [abs_zero]; exact hc.le
    · obtain ⟨k₀, hk₀⟩ := hΩ
      have hle : ‖(⟨ξ, memℓp_ite_finset_const Ω c ⊤⟩ : ℓ^⊤(ℕ, ℝ)) k₀‖ ≤
          ⨆ k, ‖(⟨ξ, memℓp_ite_finset_const Ω c ⊤⟩ : ℓ^⊤(ℕ, ℝ)) k‖ :=
        le_ciSup (f := fun k ↦ ‖(⟨ξ, memℓp_ite_finset_const Ω c ⊤⟩ : ℓ^⊤(ℕ, ℝ)) k‖)
          (memℓp_infty_iff.mp (memℓp_ite_finset_const Ω c ⊤)) k₀
      simpa [ξ, hk₀, Real.norm_of_nonneg hc.le] using hle
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have instFact : Fact (1 ≤ p) := ⟨hp⟩
    have hcard_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
    have hpow : ‖(⟨ξ, memℓp_ite_finset_const Ω c p⟩ : ℓ^p(ℕ, ℝ))‖ ^ p.toReal =
        ((Ω.card : ℝ) ^ invExp p * c) ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp0]
      have hterm : (fun k ↦ ‖(⟨ξ, memℓp_ite_finset_const Ω c p⟩ : ℓ^p(ℕ, ℝ)) k‖ ^ p.toReal) =
          fun k ↦ if k ∈ Ω then c ^ p.toReal else 0 := by
        ext k
        change ‖ξ k‖ ^ p.toReal = _
        dsimp [ξ]
        split_ifs
        · rw [abs_of_pos hc]
        · simp [Real.zero_rpow hp0.ne']
      rw [hterm, tsum_eq_sum (s := Ω) fun k hk ↦ by simp [hk],
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk]
      rw [Finset.sum_const, nsmul_eq_mul, Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) hc.le,
        ← Real.rpow_mul hcard_pos.le, invExp_eq_inv_toReal, inv_mul_cancel₀ hp0.ne',
        Real.rpow_one]
    have hrhs_nn : 0 ≤ (Ω.card : ℝ) ^ invExp p * c :=
      mul_nonneg (Real.rpow_nonneg hcard_pos.le _) hc.le
    exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) hrhs_nn hpow

/-- **Sharpness of noise propagation (Remark 2.4, )**: for `0 ≤ α`,
`1 ≤ r`, `4 * r ≤ N`, `1 ≤ p`, and `0 < δ`, setting `m = ⌊(N - r) / 3⌋`,
`Ω = [m + r, 2 m + r)`, and `ξ_k = δ m^{-1/p}` on `Ω` (`0` elsewhere), we have
`‖ξ‖_{ℓ_p} ≤ δ` and `‖(S_N^1 ξ)^{(r)} √w‖_C ≥ (\bar{c} / 6^{r + 1}) δ N^{r + 1 - 1 / p}`. -/
theorem rem_noise_sharp {α : ℝ} (hα : 0 ≤ α) {r N : ℕ} (hr : 1 ≤ r) (hN : 4 * r ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let m : ℕ := (N - r) / 3
    let Ω : Finset ℕ := Finset.Ico (m + r) (2 * m + r)
    let ξ : ℕ → ℝ := fun k ↦ if k ∈ Ω then δ * (m : ℝ) ^ (-invExp p) else 0
    (∃ hξ : Memℓp ξ p, ‖(⟨ξ, hξ⟩ : ℓ^p(ℕ, ℝ))‖ ≤ δ) ∧
      ENNReal.ofReal ((blockConst α r / (6 : ℝ) ^ (r + 1)) * δ *
          (N : ℝ) ^ ((r : ℝ) + 1 - invExp p)) ≤
        weightedSupNorm α (fun t ↦ iteratedDeriv r (summationApprox α fourierArray N ξ) t.1) := by
  intro m Ω ξ
  have hrm : r ≤ m := by dsimp [m]; omega
  have hm1 : 1 ≤ m := hr.trans hrm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h3mN : 3 * m + r ≤ N := by dsimp [m]; omega
  have hN6m : N ≤ 6 * m := by dsimp [m]; omega
  have hΩcard : Ω.card = m := by
    dsimp [Ω]
    rw [Nat.card_Ico]
    omega
  have hΩne : Ω.Nonempty := Finset.card_pos.mp (hΩcard ▸ hm1)
  have hΩsub_Icc : Ω ⊆ Finset.Icc (m + r) (3 * m + r) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc]
    omega
  have hΩsub_range : Ω ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  let c : ℝ := δ * (m : ℝ) ^ (-invExp p)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨?_, ?_⟩
  · refine ⟨memℓp_ite_finset_const Ω c p, ?_⟩
    rw [norm_lp_ite_finset_const hΩne hc_pos hp, hΩcard]
    dsimp [c]
    rw [← mul_assoc, mul_comm ((m : ℝ) ^ invExp p) δ, mul_assoc, ← Real.rpow_add hm_pos,
      add_neg_cancel, Real.rpow_zero, mul_one]
  · let f : ℝ → ℝ := fun t ↦ ∑ k ∈ Ω, (Polynomial.unitLaguerrePoly α k).eval t
    have hS_eq : summationApprox α fourierArray N ξ = fun t ↦ c * f t := by
      ext t
      rw [summationApprox_def]
      have hterm : (fun k : ℕ ↦ fourierArray N k * ξ k *
          (Polynomial.unitLaguerrePoly α k).eval t) =
          fun k : ℕ ↦ if k ∈ Ω then c * (Polynomial.unitLaguerrePoly α k).eval t else 0 := by
        ext k
        rw [fourierArray_apply]
        dsimp [ξ, c]
        split_ifs <;> ring
      rw [hterm, ← Finset.sum_subset hΩsub_range (fun k _ hkΩ ↦ ite_eq_right hkΩ),
        Finset.sum_congr rfl (fun k hk ↦ ite_eq_left hk), ← Finset.mul_sum]
    have hderiv_eq : (fun t : Set.Ioi (0 : ℝ) ↦
        iteratedDeriv r (summationApprox α fourierArray N ξ) t.1) =
        c • fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r f t.1 := by
      ext t
      rw [hS_eq, iteratedDeriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
    rw [hderiv_eq, weightedSupNorm_smul, abs_of_pos hc_pos]
    have hBE := lemma_BE hα hm1 hr hrm Ω hΩsub_Icc hΩcard
    have hmul_le : ENNReal.ofReal (c * (blockConst α r * (m : ℝ) ^ (r + 1))) ≤
        ENNReal.ofReal c * weightedSupNorm α (fun t ↦ iteratedDeriv r f t.1) := by
      rw [ENNReal.ofReal_mul hc_pos.le]
      exact mul_le_mul_of_nonneg_left hBE bot_le
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmul_le
    have hexp_pos : 0 < (r : ℝ) + 1 - invExp p := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith [invExp_le_one hp]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN6_le_m : (N : ℝ) / 6 ≤ (m : ℝ) := by
      have hN6 : (N : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hN6m
      linarith
    have h6_pow : (6 : ℝ) ^ ((r : ℝ) + 1 - invExp p) ≤ (6 : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast (6 : ℝ) (r + 1), Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [invExp_nonneg p])
    have hrpow_cmp : (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) / (6 : ℝ) ^ (r + 1) ≤
        (m : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
      calc (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) / (6 : ℝ) ^ (r + 1)
          ≤ (N : ℝ) ^ ((r : ℝ) + 1 - invExp p) / (6 : ℝ) ^ ((r : ℝ) + 1 - invExp p) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by positivity) h6_pow
        _ = ((N : ℝ) / 6) ^ ((r : ℝ) + 1 - invExp p) :=
            (Real.div_rpow hN_pos.le (by norm_num) _).symm
        _ ≤ (m : ℝ) ^ ((r : ℝ) + 1 - invExp p) :=
            Real.rpow_le_rpow (by positivity) hN6_le_m hexp_pos.le
    have hm_combine : c * (blockConst α r * (m : ℝ) ^ (r + 1)) =
        blockConst α r * δ * (m : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
      dsimp [c]
      rw [← Real.rpow_natCast (m : ℝ) (r + 1), Nat.cast_add, Nat.cast_one]
      calc δ * (m : ℝ) ^ (-invExp p) * (blockConst α r * (m : ℝ) ^ ((r : ℝ) + 1))
          = blockConst α r * δ * ((m : ℝ) ^ (-invExp p) * (m : ℝ) ^ ((r : ℝ) + 1)) := by ring
        _ = blockConst α r * δ * (m : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by
            rw [← Real.rpow_add hm_pos]
            congr 2
            ring
    rw [hm_combine]
    have hcα_pos : 0 < blockConst α r := blockConst_pos hα r
    calc (blockConst α r / (6 : ℝ) ^ (r + 1)) * δ * (N : ℝ) ^ ((r : ℝ) + 1 - invExp p)
        = (blockConst α r * δ) *
            ((N : ℝ) ^ ((r : ℝ) + 1 - invExp p) / (6 : ℝ) ^ (r + 1)) := by ring
      _ ≤ (blockConst α r * δ) * (m : ℝ) ^ ((r : ℝ) + 1 - invExp p) := by gcongr

/-! ### 4. Section 5 Analytical Post–Widder Laplace Inversion Formulas -/

/-- The Post–Widder Laplace inversion operator
`P_r F(x) = ((-1)^r / r!) * (r / x)^{r + 1} * F^{(r)}(r / x)` from `(\ref{postwidder})`. -/
@[expose] def postWidderOp (r : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ r / (r ! : ℝ)) * ((r : ℝ) / x) ^ (r + 1) * iteratedDeriv r F ((r : ℝ) / x)

/-- Definitional unfolding of `postWidderOp`. -/
theorem postWidderOp_def (r : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    postWidderOp r F x =
      ((-1 : ℝ) ^ r / (r ! : ℝ)) * ((r : ℝ) / x) ^ (r + 1) * iteratedDeriv r F ((r : ℝ) / x) :=
  rfl

/-- Exact `r`-th derivative of `u ↦ (u + 3)⁻¹` away from the pole `t = -3`. -/
theorem iteratedDeriv_inv_add_three (r : ℕ) {t : ℝ} (ht : t ≠ -3) :
    iteratedDeriv r (fun u : ℝ ↦ (u + 3)⁻¹) t =
      (-1 : ℝ) ^ r * (r ! : ℝ) * (t + 3)⁻¹ ^ (r + 1) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have ht3 : t + 3 ≠ 0 := by intro h; exact ht (by linarith)
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun u : ℝ ↦ (u + 3)⁻¹) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (-1 : ℝ) ^ r * (r ! : ℝ) * (s + 3)⁻¹ ^ (r + 1) := by
      have hopen : IsOpen {s : ℝ | s + 3 ≠ 0} :=
        isOpen_ne.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds ht3] with s hs
      exact ih fun h ↦ hs (by linarith)
    rw [hev.deriv_eq]
    have hinv : HasDerivAt (fun s : ℝ ↦ (s + 3)⁻¹) (-(1 / (t + 3) ^ 2)) t :=
      (((hasDerivAt_id' t).add_const 3).inv ht3).congr_deriv (by ring)
    have hpow : HasDerivAt (fun s : ℝ ↦ (s + 3)⁻¹ ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (t + 3)⁻¹ ^ r * (-(1 / (t + 3) ^ 2))) t :=
      hinv.pow (r + 1)
    rw [(hpow.const_mul ((-1 : ℝ) ^ r * (r ! : ℝ))).deriv]
    rw [pow_succ (-1 : ℝ) r, Nat.factorial_succ, Nat.cast_mul, pow_succ (t + 3)⁻¹ (r + 1),
      pow_succ (t + 3)⁻¹ r]
    field_simp [ht3]

/-- Closed-form evaluation `P_r (u ↦ (u + 3)⁻¹)(x) = (1 + 3 x / r)^{-(r + 1)}` from Section 5
(`(\ref{postwidder})`). -/
theorem postWidderOp_inv_add_three {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    postWidderOp r (fun u : ℝ ↦ (u + 3)⁻¹) x = (1 + 3 * x / (r : ℝ))⁻¹ ^ (r + 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_pos : 0 < (r : ℝ) / x := div_pos hr_pos hx
  have ht_ne : (r : ℝ) / x ≠ -3 := by linarith
  have ht3_ne : (r : ℝ) / x + 3 ≠ 0 := by linarith
  have h1x_ne : 1 + 3 * x / (r : ℝ) ≠ 0 := by positivity
  have hfac_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [postWidderOp_def, iteratedDeriv_inv_add_three r ht_ne]
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hbase : ((r : ℝ) / x) * ((r : ℝ) / x + 3)⁻¹ = (1 + 3 * x / (r : ℝ))⁻¹ := by
    calc ((r : ℝ) / x) * ((r : ℝ) / x + 3)⁻¹
        = (((r : ℝ) / x) * ((r : ℝ) / x + 3)⁻¹) * (1 + 3 * x / (r : ℝ)) *
            (1 + 3 * x / (r : ℝ))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h1x_ne, mul_one]
      _ = 1 * (1 + 3 * x / (r : ℝ))⁻¹ := by
          congr 1
          field_simp [hx.ne', hr_pos.ne', ht3_ne]
      _ = (1 + 3 * x / (r : ℝ))⁻¹ := one_mul _
  calc ((-1 : ℝ) ^ r / (r ! : ℝ)) * ((r : ℝ) / x) ^ (r + 1) *
        ((-1 : ℝ) ^ r * (r ! : ℝ) * ((r : ℝ) / x + 3)⁻¹ ^ (r + 1))
      = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * ((r ! : ℝ) / (r ! : ℝ)) *
          (((r : ℝ) / x) * ((r : ℝ) / x + 3)⁻¹) ^ (r + 1) := by
        rw [mul_pow]; ring
    _ = (1 + 3 * x / (r : ℝ))⁻¹ ^ (r + 1) := by
        rw [hsign, div_self hfac_ne, hbase, one_mul, one_mul]

/-- Convergence `P_r (u ↦ (u + 3)⁻¹)(x) → exp (-3 x)` as `r → ∞` for `x > 0`
(`(\ref{postwidder})`). -/
theorem tendsto_postWidderOp_inv_add_three {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun r : ℕ ↦ postWidderOp r (fun u : ℝ ↦ (u + 3)⁻¹) x)
      Filter.atTop (nhds (Real.exp (-3 * x))) := by
  have hbase : Tendsto (fun r : ℕ ↦ 1 + 3 * x / (r : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hpow_r : Tendsto (fun r : ℕ ↦ (1 + (3 * x) / (r : ℝ)) ^ r) atTop
      (nhds (Real.exp (3 * x))) :=
    Real.tendsto_one_add_div_pow_exp (3 * x)
  have hpow_succ : Tendsto (fun r : ℕ ↦ (1 + 3 * x / (r : ℝ)) ^ (r + 1)) atTop
      (nhds (Real.exp (3 * x))) := by
    have hmul : Tendsto (fun r : ℕ ↦ (1 + 3 * x / (r : ℝ)) ^ r * (1 + 3 * x / (r : ℝ)))
        atTop (nhds (Real.exp (3 * x) * 1)) :=
      hpow_r.mul hbase
    simpa only [pow_succ, mul_one] using hmul
  have hinv : Tendsto (fun r : ℕ ↦ (1 + 3 * x / (r : ℝ))⁻¹ ^ (r + 1)) atTop
      (nhds (Real.exp (-3 * x))) := by
    have h0 := hpow_succ.inv₀ (Real.exp_ne_zero (3 * x))
    rw [show (-3 * x : ℝ) = -(3 * x) by ring, Real.exp_neg]
    simpa only [inv_pow] using h0
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (postWidderOp_inv_add_three hr hx).symm

end Papers.arxiv_2609_23833
