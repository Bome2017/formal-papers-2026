module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15394.AnalyticEstimates
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Analytic Proof of Positivity for the Reciprocal Divisor-Sum Coefficients

This module formalizes Section 4.2 (`prop:pos`) and the remaining lemmas of Appendix A
(`a:positiv`) of Heim, Neuhauser, and Ono under standard Lean axioms, building on the tail,
derivative, and boundary estimates in `Papers.arxiv_2606_15394.AnalyticEstimates`.

## Main declarations

* `Papers.arxiv_2606_15394.divisorAltRoot`, `existsUnique_root_divisorAltComplex`:
  Lemma `lem:small-zero`, the unique simple real zero $t_0 \in (315/767, 586/1423)$ of $S(t)$
  in the open disk $|t| < 1/2$.
* `Papers.arxiv_2606_15394.divisorResidue`, `divisorResidue_eq`, `divisorResidue_re_bounds`:
  Lemma `lem:residue-bound`, $-4/9 < \mathrm{Res}_{t = t_0}(1 / S(t)) < -10/41$.
* `Papers.arxiv_2606_15394.divisorRecipRemainder`,
  `norm_iteratedDeriv_divisorRecipRemainder_div_factorial_le`, `coeffC_eq_pole_add_remainder`:
  the holomorphic remainder $F(t) = 1 / S(t) - \Omega / (t - t_0)$, Cauchy coefficient estimate,
  and singular decomposition of $c_m$.
* `Papers.arxiv_2606_15394.coeffC_pos_of_ge`, `coeffC_pos_of_le_twenty`,
  `coeffC_pos_of_analytic`: Lemma `lem:large-coefficients`, Table `tab:small-c` verification, and
  Proposition 4.2 (`prop:pos`: $c_m > 0$ for every $m \ge 0$).

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Section 4.2 Proposition `prop:pos`, Appendix A `a:positiv`,
  Lemmas `lem:small-zero`, `lem:residue-bound`, `lem:large-coefficients`, Table `tab:small-c`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Complex Filter Metric Set Topology
open scoped ArithmeticFunction ENNReal NNReal

/-! ### Exact rational evaluations and unique simple real zero -/

private def sigma1Lt22 : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 6 | 6 => 12 | 7 => 8 | 8 => 15
  | 9 => 13 | 10 => 18 | 11 => 12 | 12 => 28 | 13 => 14 | 14 => 24 | 15 => 24
  | 16 => 31 | 17 => 18 | 18 => 39 | 19 => 20 | 20 => 42 | 21 => 32 | _ => 0

private lemma sigma_one_eq_lt22_fin (k : Fin 22) (hk : 1 ≤ k.1) :
    ArithmeticFunction.sigma 1 k.1 = sigma1Lt22 k.1 := by
  fin_cases k <;> first | omega | decide

private lemma sigma_one_eq_lt22 {n : ℕ} (hn1 : 1 ≤ n) (hn21 : n ≤ 21) :
    ArithmeticFunction.sigma 1 n = sigma1Lt22 n :=
  sigma_one_eq_lt22_fin ⟨n, by omega⟩ hn1

private def trunc19Num (a b : ℤ) : ℤ :=
  ∑ m ∈ Finset.range 19, (-1 : ℤ) ^ m * (sigma1Lt22 (m + 1) : ℤ) * a ^ m * b ^ (18 - m)

private def derivTrunc19Num (a b : ℤ) : ℤ :=
  ∑ m ∈ Finset.range 19,
    (m : ℤ) * (-1 : ℤ) ^ m * (sigma1Lt22 (m + 1) : ℤ) * a ^ (m - 1) * b ^ (17 - (m - 1))

private lemma divisorAltTrunc_nineteen_div (a : ℤ) {b : ℤ} (hb : (b : ℂ) ≠ 0) :
    divisorAltTrunc 19 ((a : ℂ) / b) = (trunc19Num a b : ℂ) / (b : ℂ) ^ 18 := by
  rw [eq_div_iff (pow_ne_zero 18 hb), divisorAltTrunc_apply, Finset.sum_mul, trunc19Num]
  push_cast
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm19 : m < 19 := Finset.mem_range.mp hm
  rw [sigma_one_eq_lt22 (by omega) (by omega), div_pow]
  have hpow : (b : ℂ) ^ 18 = (b : ℂ) ^ m * (b : ℂ) ^ (18 - m) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  conv_lhs => rhs; rw [hpow]
  field_simp

private lemma deriv_divisorAltTrunc_nineteen_div (a : ℤ) {b : ℤ} (hb : (b : ℂ) ≠ 0) :
    deriv (divisorAltTrunc 19) ((a : ℂ) / b) = (derivTrunc19Num a b : ℂ) / (b : ℂ) ^ 17 := by
  rw [eq_div_iff (pow_ne_zero 17 hb), deriv_divisorAltTrunc, Finset.sum_mul, derivTrunc19Num]
  push_cast
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm19 : m < 19 := Finset.mem_range.mp hm
  rcases m with _ | m
  · simp
  · rw [sigma_one_eq_lt22 (by omega) (by omega), Nat.add_sub_cancel, div_pow]
    have hpow : (b : ℂ) ^ 17 = (b : ℂ) ^ m * (b : ℂ) ^ (17 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    conv_lhs => rhs; rw [hpow]
    field_simp

private lemma int_div_re (a b : ℤ) : (((a : ℂ) / (b : ℂ))).re = (a : ℝ) / (b : ℝ) := by
  have heq : (a : ℂ) / (b : ℂ) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.ofReal_re]

private lemma trunc19_315_767_gt :
    (29 / 16384 : ℝ) < (divisorAltTrunc 19 ((315 / 767 : ℝ) : ℂ)).re := by
  have hcast : ((315 / 767 : ℝ) : ℂ) = ((315 : ℤ) : ℂ) / ((767 : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, divisorAltTrunc_nineteen_div 315 (by norm_num), ← Int.cast_pow, int_div_re,
    lt_div_iff₀ (by positivity)]
  have hint : (29 : ℤ) * (767 : ℤ) ^ 18 < 16384 * trunc19Num 315 767 := by decide
  have hreal : ((29 : ℤ) * (767 : ℤ) ^ 18 : ℝ) < ((16384 : ℤ) * trunc19Num 315 767 : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal ⊢
  linarith

private lemma trunc19_586_1423_lt :
    (divisorAltTrunc 19 ((586 / 1423 : ℝ) : ℂ)).re < -(29 / 16384 : ℝ) := by
  have hcast : ((586 / 1423 : ℝ) : ℂ) = ((586 : ℤ) : ℂ) / ((1423 : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, divisorAltTrunc_nineteen_div 586 (by norm_num), ← Int.cast_pow, int_div_re,
    div_lt_iff₀ (by positivity)]
  have hint : (16384 : ℤ) * trunc19Num 586 1423 < -(29 : ℤ) * (1423 : ℤ) ^ 18 := by decide
  have hreal : ((16384 : ℤ) * trunc19Num 586 1423 : ℝ) < (-(29 : ℤ) * (1423 : ℤ) ^ 18 : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal ⊢
  linarith

private lemma deriv_trunc19_315_767_gt :
    -(317 / 100 : ℝ) < (deriv (divisorAltTrunc 19) ((315 / 767 : ℝ) : ℂ)).re := by
  have hcast : ((315 / 767 : ℝ) : ℂ) = ((315 : ℤ) : ℂ) / ((767 : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, deriv_divisorAltTrunc_nineteen_div 315 (by norm_num), ← Int.cast_pow, int_div_re,
    lt_div_iff₀ (by positivity)]
  have hint : -(317 : ℤ) * (767 : ℤ) ^ 17 < 100 * derivTrunc19Num 315 767 := by decide
  have hreal : (-(317 : ℤ) * (767 : ℤ) ^ 17 : ℝ) < ((100 : ℤ) * derivTrunc19Num 315 767 : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal ⊢
  linarith

private lemma deriv_trunc19_586_1423_lt :
    (deriv (divisorAltTrunc 19) ((586 / 1423 : ℝ) : ℂ)).re < -(159 / 50 : ℝ) := by
  have hcast : ((586 / 1423 : ℝ) : ℂ) = ((586 : ℤ) : ℂ) / ((1423 : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, deriv_divisorAltTrunc_nineteen_div 586 (by norm_num), ← Int.cast_pow, int_div_re,
    div_lt_iff₀ (by positivity)]
  have hint : (50 : ℤ) * derivTrunc19Num 586 1423 < -(159 : ℤ) * (1423 : ℤ) ^ 17 := by decide
  have hreal : ((50 : ℤ) * derivTrunc19Num 586 1423 : ℝ) < (-(159 : ℤ) * (1423 : ℤ) ^ 17 : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal ⊢
  linarith

private lemma divisorAltReal_continuousOn_Icc :
    ContinuousOn divisorAltReal (Icc (315 / 767 : ℝ) (586 / 1423)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Icc (315 / 767 : ℝ) (586 / 1423)) (ball 0 1) := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hc := analyticOnNhd_divisorAltComplex.continuousOn.comp
    continuous_ofReal.continuousOn hmaps
  have hre : divisorAltReal = Complex.re ∘ divisorAltComplex ∘ (fun t : ℝ ↦ (t : ℂ)) := by
    funext t; simp [divisorAltReal_apply]
  rw [hre]
  exact continuous_re.comp_continuousOn hc

private lemma divisorAltReal_left_pos : 0 < divisorAltReal (315 / 767) := by
  have hnorm : ‖((315 / 767 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have herr := norm_divisorAltComplex_sub_trunc_nineteen_le hnorm
  have hre : |((divisorAltComplex ((315 / 767 : ℝ) : ℂ) -
      divisorAltTrunc 19 ((315 / 767 : ℝ) : ℂ))).re| ≤ 29 / 16384 :=
    (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re, abs_le] at hre
  have hgt := trunc19_315_767_gt
  rw [divisorAltReal_apply]
  linarith

private lemma divisorAltReal_right_neg : divisorAltReal (586 / 1423) < 0 := by
  have hnorm : ‖((586 / 1423 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have herr := norm_divisorAltComplex_sub_trunc_nineteen_le hnorm
  have hre : |((divisorAltComplex ((586 / 1423 : ℝ) : ℂ) -
      divisorAltTrunc 19 ((586 / 1423 : ℝ) : ℂ))).re| ≤ 29 / 16384 :=
    (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re, abs_le] at hre
  have hlt := trunc19_586_1423_lt
  rw [divisorAltReal_apply]
  linarith

private lemma exists_root_divisorAltReal :
    ∃ t₀ ∈ Ioo (315 / 767 : ℝ) (586 / 1423), divisorAltReal t₀ = 0 := by
  have hmem : (0 : ℝ) ∈ Ioo (divisorAltReal (586 / 1423)) (divisorAltReal (315 / 767)) :=
    ⟨divisorAltReal_right_neg, divisorAltReal_left_pos⟩
  rcases intermediate_value_Ioo' (by norm_num : (315 / 767 : ℝ) ≤ 586 / 1423)
      divisorAltReal_continuousOn_Icc hmem with ⟨t₀, ht₀, hzero⟩
  exact ⟨t₀, ht₀, hzero⟩

/-- Real zero $t_0 \in (315/767, 586/1423)$ of $S(t)$ inside the disk $|t| < 1/2$. -/
noncomputable def divisorAltRoot : ℝ :=
  Classical.choose exists_root_divisorAltReal

theorem divisorAltRoot_mem_Ioo :
    divisorAltRoot ∈ Ioo (315 / 767 : ℝ) (586 / 1423) :=
  (Classical.choose_spec exists_root_divisorAltReal).1

theorem divisorAltRoot_pos : 0 < divisorAltRoot :=
  lt_trans (by norm_num) divisorAltRoot_mem_Ioo.1

theorem divisorAltRoot_lt_half : divisorAltRoot < 1 / 2 :=
  lt_trans divisorAltRoot_mem_Ioo.2 (by norm_num)

theorem divisorAltRoot_mem_ball_half : (divisorAltRoot : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos divisorAltRoot_pos]
  exact divisorAltRoot_lt_half

@[simp]
theorem divisorAltComplex_divisorAltRoot : divisorAltComplex (divisorAltRoot : ℂ) = 0 := by
  have hr : divisorAltReal divisorAltRoot = 0 :=
    (Classical.choose_spec exists_root_divisorAltReal).2
  rw [divisorAltComplex_ofReal, hr, Complex.ofReal_zero]

private lemma finsum_analyticOrderNatAt_lin :
    (∑ᶠ z ∈ ball (0 : ℂ) (1 / 2), analyticOrderNatAt (fun t : ℂ ↦ 1 - (17 / 7 : ℂ) * t) z) =
      1 := by
  let f : ℂ → ℂ := fun t ↦ 1 - (17 / 7 : ℂ) * t
  have hf_an : AnalyticOnNhd ℂ f (closedBall 0 (1 / 2)) := by
    intro z _
    fun_prop
  have hf0 : f 0 ≠ 0 := by norm_num [f]
  rcases hf_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (by norm_num : (0 : ℂ) ∈ closedBall 0 (1 / 2)) hf0 with ⟨S, hS_mem, hS_sum⟩
  have hS_eq : S = {(7 / 17 : ℂ)} := by
    ext z
    rw [hS_mem, Finset.mem_singleton, mem_ball_zero_iff]
    constructor
    · rintro ⟨_, hz⟩
      have hsub : (17 / 7 : ℂ) * z = 1 := sub_eq_zero.mp hz |>.symm
      calc
        z = (7 / 17 : ℂ) * ((17 / 7 : ℂ) * z) := by ring
        _ = 7 / 17 := by rw [hsub, mul_one]
    · rintro rfl
      refine ⟨?_, by norm_num [f]⟩
      norm_num
  have hf_at : AnalyticAt ℂ f (7 / 17) := by fun_prop
  have hf_root : f (7 / 17) = 0 := by norm_num [f]
  have hderiv : deriv f (7 / 17) ≠ 0 := by
    have hd : HasDerivAt f (-(17 / 7 : ℂ)) (7 / 17) := by
      simpa [f] using ((hasDerivAt_id (7 / 17 : ℂ)).const_mul (17 / 7 : ℂ)).const_sub (1 : ℂ)
    rw [hd.deriv]
    norm_num
  have hord : analyticOrderAt f (7 / 17) = 1 :=
    hf_at.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf_root hderiv
  have hnat : analyticOrderNatAt f (7 / 17) = 1 := by
    have htop : analyticOrderAt f (7 / 17) ≠ ⊤ := by rw [hord]; simp
    have hcoe : (analyticOrderNatAt f (7 / 17) : ℕ∞) = 1 := by
      rw [Nat.cast_analyticOrderNatAt htop, hord]
    exact Nat.cast_injective hcoe
  rw [hS_sum, hS_eq, Finset.sum_singleton, hnat]

theorem divisorAltRoot_unique {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2))
    (hzero : divisorAltComplex z = 0) : z = (divisorAltRoot : ℂ) := by
  let f : ℂ → ℂ := fun t ↦ 1 - (17 / 7 : ℂ) * t
  let g : ℂ → ℂ := fun t ↦ precondW t * divisorAltComplex t
  have hf_an : AnalyticOnNhd ℂ f (closedBall 0 (1 / 2)) := fun w _ ↦ by fun_prop
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 (1 / 2)) :=
    (analyticOnNhd_precondW.mono (subset_univ _)).mul
      (analyticOnNhd_divisorAltComplex.mono (closedBall_subset_ball (by norm_num)))
  have hrouche := TauCeti.rouche hf_an hg_an fun w hw ↦
    norm_lin_sub_precondW_mul_lt_on_sphere hw
  rw [finsum_analyticOrderNatAt_lin] at hrouche
  have hg0 : g 0 ≠ 0 := by simp [g]
  rcases hg_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (by norm_num : (0 : ℂ) ∈ closedBall 0 (1 / 2)) hg0 with ⟨S, hS_mem, hS_sum⟩
  have hsum_one : ∑ w ∈ S, analyticOrderNatAt g w = 1 := by
    rw [← hS_sum, ← hrouche]
  have hzS : z ∈ S := (hS_mem z).mpr ⟨hz, by simp [g, hzero]⟩
  have hrS : (divisorAltRoot : ℂ) ∈ S :=
    (hS_mem (divisorAltRoot : ℂ)).mpr ⟨divisorAltRoot_mem_ball_half, by simp [g]⟩
  by_contra hne
  have hg_ball : AnalyticOnNhd ℂ g (ball 0 (1 / 2)) := hg_an.mono ball_subset_closedBall
  have hg0_ord : analyticOrderAt g 0 ≠ ⊤ := by
    rw [hg_an 0 (by norm_num) |>.analyticOrderAt_eq_zero |>.mpr hg0]
    simp
  have hord_pos : ∀ w ∈ S, 1 ≤ analyticOrderNatAt g w := by
    intro w hw
    rcases (hS_mem w).mp hw with ⟨hw_ball, hgw⟩
    have hw_top : analyticOrderAt g w ≠ ⊤ :=
      hg_ball.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
        (by norm_num) hw_ball hg0_ord
    have hw_nz : analyticOrderAt g w ≠ 0 :=
      (hg_ball w hw_ball).analyticOrderAt_ne_zero.mpr hgw
    by_contra hlt
    have h0 : analyticOrderNatAt g w = 0 := by omega
    have hcoe : analyticOrderAt g w = (0 : ℕ∞) := by
      rw [← Nat.cast_analyticOrderNatAt hw_top, h0, Nat.cast_zero]
    exact hw_nz hcoe
  have hsub : ({z, (divisorAltRoot : ℂ)} : Finset ℂ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have h2 : 2 ≤ ∑ w ∈ S, analyticOrderNatAt g w := by
    calc
      2 = 1 + 1 := rfl
      _ ≤ analyticOrderNatAt g z + analyticOrderNatAt g (divisorAltRoot : ℂ) :=
          Nat.add_le_add (hord_pos z hzS) (hord_pos (divisorAltRoot : ℂ) hrS)
      _ = ∑ w ∈ ({z, (divisorAltRoot : ℂ)} : Finset ℂ), analyticOrderNatAt g w := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ w ∈ S, analyticOrderNatAt g w := Finset.sum_le_sum_of_subset hsub
  omega

/-! ### Derivative bounds at the root and residue bound -/

private lemma deriv_divisorAltComplex_im_ofReal {t : ℝ} (ht : |t| < 1) :
    (deriv divisorAltComplex (t : ℂ)).im = 0 := by
  have ht1 : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hs := hasSum_deriv_divisorAltComplex ht1
  rw [← hs.tsum_eq]
  have him := Complex.imCLM.map_tsum hs.summable
  have hzero : ∀ m : ℕ, Complex.imCLM ((m : ℂ) *
      ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) * (t : ℂ) ^ (m - 1)) = 0 := by
    intro m
    have hcast : (m : ℂ) * ((-1 : ℂ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) *
        (t : ℂ) ^ (m - 1) =
        (((m : ℝ) * ((-1 : ℝ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℝ)) *
          t ^ (m - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.imCLM_apply, hcast, Complex.ofReal_im]
  simpa [hzero] using him

private lemma norm_deriv_divisorAltComplex_sub_le {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) (1 / 2))
    (hy : y ∈ closedBall (0 : ℂ) (1 / 2)) :
    ‖deriv divisorAltComplex y - deriv divisorAltComplex x‖ ≤ 768 * ‖y - x‖ := by
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      DifferentiableAt ℂ (deriv divisorAltComplex) z := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
    exact (analyticOnNhd_divisorAltComplex z hz1).deriv.differentiableAt
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖deriv (deriv divisorAltComplex) z‖ ≤ 768 := by
    intro z hz
    rw [show deriv (deriv divisorAltComplex) z = iteratedDeriv 2 divisorAltComplex z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    rw [mem_closedBall_zero_iff] at hz
    exact norm_iteratedDeriv_two_divisorAltComplex_le hz
  exact (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hbound hx hy

theorem deriv_divisorAltComplex_root_im :
    (deriv divisorAltComplex (divisorAltRoot : ℂ)).im = 0 := by
  refine deriv_divisorAltComplex_im_ofReal ?_
  rw [abs_of_pos divisorAltRoot_pos]
  exact lt_trans divisorAltRoot_lt_half (by norm_num)

/-- Lower and upper bounds on $S'(t_0)$ from Appendix A: $-41/10 < S'(t_0) < -9/4$. -/
theorem deriv_divisorAltComplex_root_re_bounds :
    -(41 / 10 : ℝ) < (deriv divisorAltComplex (divisorAltRoot : ℂ)).re ∧
      (deriv divisorAltComplex (divisorAltRoot : ℂ)).re < -(9 / 4 : ℝ) := by
  have hr_mem : ((586 / 1423 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hl_mem : ((315 / 767 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have ht0_mem : (divisorAltRoot : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) :=
    ball_subset_closedBall divisorAltRoot_mem_ball_half
  have hIoo := divisorAltRoot_mem_Ioo
  have hmv_r := norm_deriv_divisorAltComplex_sub_le hr_mem ht0_mem
  have hmv_l := norm_deriv_divisorAltComplex_sub_le hl_mem ht0_mem
  have hr_norm : ‖(divisorAltRoot : ℂ) - ((586 / 1423 : ℝ) : ℂ)‖ ≤ 586 / 1423 - 315 / 767 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hIoo.2)]
    linarith [hIoo.1]
  have hl_norm : ‖(divisorAltRoot : ℂ) - ((315 / 767 : ℝ) : ℂ)‖ ≤ 586 / 1423 - 315 / 767 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hIoo.1)]
    linarith [hIoo.2]
  have herr_r := norm_deriv_divisorAltComplex_sub_trunc_nineteen_le
    (mem_closedBall_zero_iff.mp hr_mem)
  have herr_l := norm_deriv_divisorAltComplex_sub_trunc_nineteen_le
    (mem_closedBall_zero_iff.mp hl_mem)
  have hre_mv_r : |(deriv divisorAltComplex (divisorAltRoot : ℂ) -
      deriv divisorAltComplex ((586 / 1423 : ℝ) : ℂ)).re| ≤
      768 * (586 / 1423 - 315 / 767) :=
    (Complex.abs_re_le_norm _).trans (hmv_r.trans (by gcongr))
  have hre_mv_l : |(deriv divisorAltComplex (divisorAltRoot : ℂ) -
      deriv divisorAltComplex ((315 / 767 : ℝ) : ℂ)).re| ≤
      768 * (586 / 1423 - 315 / 767) :=
    (Complex.abs_re_le_norm _).trans (hmv_l.trans (by gcongr))
  have hre_tr_r : |(deriv divisorAltComplex ((586 / 1423 : ℝ) : ℂ) -
      deriv (divisorAltTrunc 19) ((586 / 1423 : ℝ) : ℂ)).re| ≤ 2343 / 32768 :=
    (Complex.abs_re_le_norm _).trans herr_r
  have hre_tr_l : |(deriv divisorAltComplex ((315 / 767 : ℝ) : ℂ) -
      deriv (divisorAltTrunc 19) ((315 / 767 : ℝ) : ℂ)).re| ≤ 2343 / 32768 :=
    (Complex.abs_re_le_norm _).trans herr_l
  rw [Complex.sub_re, abs_le] at hre_mv_r hre_mv_l hre_tr_r hre_tr_l
  have hlt := deriv_trunc19_586_1423_lt
  have hgt := deriv_trunc19_315_767_gt
  constructor <;> linarith

theorem deriv_divisorAltComplex_root_ne_zero :
    deriv divisorAltComplex (divisorAltRoot : ℂ) ≠ 0 := by
  intro h0
  have hlt := deriv_divisorAltComplex_root_re_bounds.2
  rw [h0, Complex.zero_re] at hlt
  norm_num at hlt

/-- Lemma `lem:small-zero` (multiplicity): the unique zero $t_0$ of $S(t)$ in $|t| < 1/2$ is
simple. -/
theorem analyticOrderAt_divisorAltComplex_root :
    analyticOrderAt divisorAltComplex (divisorAltRoot : ℂ) = 1 :=
  (analyticOnNhd_divisorAltComplex (divisorAltRoot : ℂ)
      (ball_subset_ball (by norm_num)
        divisorAltRoot_mem_ball_half)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    divisorAltComplex_divisorAltRoot deriv_divisorAltComplex_root_ne_zero

theorem existsUnique_root_divisorAltComplex :
    ∃! z ∈ ball (0 : ℂ) (1 / 2),
      divisorAltComplex z = 0 ∧ analyticOrderAt divisorAltComplex z = 1 :=
  ⟨(divisorAltRoot : ℂ),
    ⟨divisorAltRoot_mem_ball_half, divisorAltComplex_divisorAltRoot,
      analyticOrderAt_divisorAltComplex_root⟩,
    fun _ ⟨hz, hzero, _⟩ ↦ divisorAltRoot_unique hz hzero⟩

/-- The residue $\Omega = \mathrm{Res}_{t = t_0} \frac{1}{S(t)}$ at the simple pole $t_0$. -/
noncomputable def divisorResidue : ℂ :=
  TauCeti.Contour.residue (fun t : ℂ ↦ (divisorAltComplex t)⁻¹) (divisorAltRoot : ℂ)

private lemma tendsto_sub_mul_inv_divisorAltComplex :
    Tendsto (fun z : ℂ ↦ (z - (divisorAltRoot : ℂ)) * (divisorAltComplex z)⁻¹)
      (𝓝[≠] (divisorAltRoot : ℂ)) (𝓝 (deriv divisorAltComplex (divisorAltRoot : ℂ))⁻¹) := by
  have hd : HasDerivAt divisorAltComplex (deriv divisorAltComplex (divisorAltRoot : ℂ))
      (divisorAltRoot : ℂ) :=
    (analyticOnNhd_divisorAltComplex (divisorAltRoot : ℂ)
      (ball_subset_ball (by norm_num) divisorAltRoot_mem_ball_half)).differentiableAt.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hinv := hslope.inv₀ deriv_divisorAltComplex_root_ne_zero
  refine hinv.congr' ?_
  have hball : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (divisorAltRoot : ℂ) :=
    isOpen_ball.mem_nhds divisorAltRoot_mem_ball_half
  filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with z _ hzne
  rw [slope_def_field, divisorAltComplex_divisorAltRoot, sub_zero, div_eq_inv_mul]
  rw [mul_inv, inv_inv, mul_comm]

theorem meromorphicAt_inv_divisorAltComplex_root :
    MeromorphicAt (fun t : ℂ ↦ (divisorAltComplex t)⁻¹) (divisorAltRoot : ℂ) := by
  refine TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul ?_ tendsto_sub_mul_inv_divisorAltComplex
  have hball : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (divisorAltRoot : ℂ) :=
    isOpen_ball.mem_nhds divisorAltRoot_mem_ball_half
  filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with z hz_ball hzne
  have hdz : DifferentiableAt ℂ divisorAltComplex z :=
    (analyticOnNhd_divisorAltComplex z
      (ball_subset_ball (by norm_num) hz_ball)).differentiableAt
  have hnz : divisorAltComplex z ≠ 0 := fun hz0 ↦ hzne (divisorAltRoot_unique hz_ball hz0)
  exact hdz.inv hnz

/-- Formula $\Omega = \mathrm{Res}_{t = t_0} \frac{1}{S(t)} = \frac{1}{S'(t_0)}$. -/
theorem divisorResidue_eq :
    divisorResidue = (deriv divisorAltComplex (divisorAltRoot : ℂ))⁻¹ :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul meromorphicAt_inv_divisorAltComplex_root
    tendsto_sub_mul_inv_divisorAltComplex

theorem divisorResidue_im : divisorResidue.im = 0 := by
  have heq : deriv divisorAltComplex (divisorAltRoot : ℂ) =
      ((deriv divisorAltComplex (divisorAltRoot : ℂ)).re : ℂ) :=
    Complex.ext rfl deriv_divisorAltComplex_root_im
  rw [divisorResidue_eq, heq, ← Complex.ofReal_inv, Complex.ofReal_im]

/-- Lemma `lem:residue-bound`: $-\frac{4}{9} < \mathrm{Res}_{t = t_0} \frac{1}{S(t)} <
-\frac{10}{41}$. -/
theorem divisorResidue_re_bounds :
    -(4 / 9 : ℝ) < divisorResidue.re ∧ divisorResidue.re < -(10 / 41 : ℝ) := by
  have heq : deriv divisorAltComplex (divisorAltRoot : ℂ) =
      ((deriv divisorAltComplex (divisorAltRoot : ℂ)).re : ℂ) :=
    Complex.ext rfl deriv_divisorAltComplex_root_im
  have hre : divisorResidue.re = ((deriv divisorAltComplex (divisorAltRoot : ℂ)).re)⁻¹ := by
    rw [divisorResidue_eq]
    conv_lhs => rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre]
  rcases deriv_divisorAltComplex_root_re_bounds with ⟨hl, hr⟩
  have hpos : 0 < -(deriv divisorAltComplex (divisorAltRoot : ℂ)).re := by linarith
  have h1 : (9 / 4 : ℝ) < -(deriv divisorAltComplex (divisorAltRoot : ℂ)).re := by linarith
  have h2 : -(deriv divisorAltComplex (divisorAltRoot : ℂ)).re < (41 / 10 : ℝ) := by linarith
  have hi1 := (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < 9 / 4)).mpr h1
  have hi2 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 41 / 10) hpos).mpr h2
  rw [inv_neg] at hi1 hi2
  norm_num at hi1 hi2
  exact ⟨by linarith, by linarith⟩

private lemma norm_divisorResidue_lt : ‖divisorResidue‖ < 4 / 9 := by
  have heq : divisorResidue = (divisorResidue.re : ℂ) :=
    Complex.ext rfl divisorResidue_im
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  rcases divisorResidue_re_bounds with ⟨hl, hr⟩
  exact ⟨hl, lt_trans hr (by norm_num)⟩

/-! ### Holomorphic remainder, Cauchy estimate, and asymptotic positivity -/

private noncomputable def divisorDslope (t : ℂ) : ℂ :=
  dslope divisorAltComplex (divisorAltRoot : ℂ) t

private lemma analyticOnNhd_divisorDslope :
    AnalyticOnNhd ℂ divisorDslope (closedBall 0 (1 / 2)) :=
  (analyticOnNhd_divisorAltComplex.mono (closedBall_subset_ball (by norm_num))).dslope
    (divisorAltRoot : ℂ)

private lemma divisorDslope_ne_zero {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) (1 / 2)) :
    divisorDslope t ≠ 0 := by
  by_cases hne : t = (divisorAltRoot : ℂ)
  · subst hne
    rw [divisorDslope, dslope_same]
    exact deriv_divisorAltComplex_root_ne_zero
  · rw [divisorDslope, dslope_of_ne _ hne, slope_def_field, divisorAltComplex_divisorAltRoot,
      sub_zero]
    have hnz : divisorAltComplex t ≠ 0 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp ht) with hlt | heq
      · exact fun ht0 ↦ hne (divisorAltRoot_unique (mem_ball_zero_iff.mpr hlt) ht0)
      · intro ht0
        have hgt := norm_divisorAltComplex_gt_on_sphere heq
        rw [ht0, norm_zero] at hgt
        norm_num at hgt
    exact div_ne_zero hnz (sub_ne_zero.mpr hne)

/-- The holomorphic remainder $F(t) = \frac{1}{S(t)} - \frac{\Omega}{t - t_0}$ on $|t| \le 1/2$,
extended holomorphically across $t = t_0$. -/
noncomputable def divisorRecipRemainder (t : ℂ) : ℂ :=
  dslope (fun w : ℂ ↦ (divisorDslope w)⁻¹) (divisorAltRoot : ℂ) t

theorem analyticOnNhd_divisorRecipRemainder :
    AnalyticOnNhd ℂ divisorRecipRemainder (closedBall (0 : ℂ) (1 / 2)) := by
  have hinv : AnalyticOnNhd ℂ (fun w : ℂ ↦ (divisorDslope w)⁻¹) (closedBall (0 : ℂ) (1 / 2)) :=
    fun w hw ↦ (analyticOnNhd_divisorDslope w hw).inv (divisorDslope_ne_zero hw)
  exact hinv.dslope (divisorAltRoot : ℂ)

theorem divisorRecipRemainder_eq_of_ne {t : ℂ} (hne : t ≠ (divisorAltRoot : ℂ)) :
    divisorRecipRemainder t =
      (divisorAltComplex t)⁻¹ - divisorResidue / (t - (divisorAltRoot : ℂ)) := by
  rw [divisorRecipRemainder, dslope_of_ne _ hne, slope_def_field]
  have hgt : divisorDslope t = (t - (divisorAltRoot : ℂ))⁻¹ * divisorAltComplex t := by
    rw [divisorDslope, dslope_of_ne _ hne, slope_def_field, divisorAltComplex_divisorAltRoot,
      sub_zero, div_eq_inv_mul]
  have hgt0 : divisorDslope (divisorAltRoot : ℂ) = divisorResidue⁻¹ := by
    rw [divisorDslope, dslope_same, divisorResidue_eq, inv_inv]
  rw [hgt, hgt0, mul_inv, inv_inv, inv_inv]
  have hsub : t - (divisorAltRoot : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  field_simp

theorem norm_divisorRecipRemainder_lt_on_sphere {t : ℂ} (ht : t ∈ sphere (0 : ℂ) (1 / 2)) :
    ‖divisorRecipRemainder t‖ < 147013 / 4518 := by
  have ht_norm : ‖t‖ = 1 / 2 := by simpa [mem_sphere_iff_norm] using ht
  have hne : t ≠ (divisorAltRoot : ℂ) := by
    intro heq
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos divisorAltRoot_pos] at ht_norm
    linarith [divisorAltRoot_lt_half]
  rw [divisorRecipRemainder_eq_of_ne hne]
  have hS : ‖(divisorAltComplex t)⁻¹‖ < 55 / 2 := by
    rw [norm_inv]
    have hgt := norm_divisorAltComplex_gt_on_sphere ht_norm
    have hpos : 0 < ‖divisorAltComplex t‖ := by linarith
    have h := (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < 2 / 55)).mpr hgt
    simpa using h
  have hdist : 1 / 2 - 586 / 1423 < ‖t - (divisorAltRoot : ℂ)‖ := by
    have htri : ‖t‖ - ‖(divisorAltRoot : ℂ)‖ ≤ ‖t - (divisorAltRoot : ℂ)‖ := norm_sub_norm_le _ _
    have hroot : ‖(divisorAltRoot : ℂ)‖ < 586 / 1423 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos divisorAltRoot_pos]
      exact divisorAltRoot_mem_Ioo.2
    linarith
  have hΩ : ‖divisorResidue / (t - (divisorAltRoot : ℂ))‖ < (4 / 9) / (1 / 2 - 586 / 1423) := by
    rw [norm_div]
    have hpos : (0 : ℝ) < 1 / 2 - 586 / 1423 := by norm_num
    have h1 : ‖divisorResidue‖ / ‖t - (divisorAltRoot : ℂ)‖ ≤
        ‖divisorResidue‖ / (1 / 2 - 586 / 1423) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hpos hdist.le
    have h2 : ‖divisorResidue‖ / (1 / 2 - 586 / 1423) < (4 / 9) / (1 / 2 - 586 / 1423) :=
      div_lt_div_of_pos_right norm_divisorResidue_lt hpos
    exact h1.trans_lt h2
  calc
    ‖(divisorAltComplex t)⁻¹ - divisorResidue / (t - (divisorAltRoot : ℂ))‖
        ≤ ‖(divisorAltComplex t)⁻¹‖ + ‖divisorResidue / (t - (divisorAltRoot : ℂ))‖ :=
          norm_sub_le _ _
    _ < 55 / 2 + (4 / 9) / (1 / 2 - 586 / 1423) := add_lt_add hS hΩ
    _ = 147013 / 4518 := by norm_num

/-- Cauchy coefficient bound for the holomorphic remainder $F(t) = \sum_{m \ge 0} \omega_m t^m$:
$|\omega_m| \le \frac{147013}{4518} 2^m$. -/
theorem norm_iteratedDeriv_divisorRecipRemainder_div_factorial_le (m : ℕ) :
    ‖iteratedDeriv m divisorRecipRemainder 0 / (m.factorial : ℂ)‖ ≤
      (147013 / 4518 : ℝ) * 2 ^ m := by
  have hdiff : DiffContOnCl ℂ divisorRecipRemainder (ball (0 : ℂ) (1 / 2)) := by
    refine ⟨(analyticOnNhd_divisorRecipRemainder.mono ball_subset_closedBall).differentiableOn, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num)]
    exact analyticOnNhd_divisorRecipRemainder.continuousOn
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff
    fun z hz ↦ (norm_divisorRecipRemainder_lt_on_sphere hz).le
  rw [norm_div, Complex.norm_natCast]
  have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hm_pos]
  calc
    ‖iteratedDeriv m divisorRecipRemainder 0‖
        ≤ (m.factorial : ℝ) * (147013 / 4518 : ℝ) / (1 / 2 : ℝ) ^ m := hcauchy
    _ = (147013 / 4518 : ℝ) * 2 ^ m * (m.factorial : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul]
          ring

private lemma iteratedDeriv_divisorAltComplex_zero (n : ℕ) :
    iteratedDeriv n divisorAltComplex 0 =
      (n.factorial : ℂ) * ((-1 : ℂ) ^ n * (ArithmeticFunction.sigma 1 (n + 1) : ℂ)) := by
  have hfac := hasFPowerSeriesOnBall_divisorAltComplex.factorial_smul n (y := (1 : ℂ))
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  rw [← hfac, FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul]
  simp

private lemma iteratedDeriv_pole_zero (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ divisorResidue / (t - (divisorAltRoot : ℂ))) 0 =
      -(k.factorial : ℂ) * divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (k + 1) := by
  have hcomp : (fun t : ℂ ↦ divisorResidue / (t - (divisorAltRoot : ℂ))) =
      fun t : ℂ ↦ (fun y : ℂ ↦ divisorResidue / y) (t - (divisorAltRoot : ℂ)) := rfl
  rw [hcomp, iteratedDeriv_comp_sub_const]
  have hdiv := TauCeti.iteratedDeriv_const_div k divisorResidue (0 - (divisorAltRoot : ℂ))
  change iteratedDeriv k (fun y : ℂ ↦ divisorResidue / y) (0 - (divisorAltRoot : ℂ)) = _
  rw [hdiv]
  rw [zero_sub, neg_eq_neg_one_mul (divisorAltRoot : ℂ), mul_pow, div_eq_mul_inv, mul_inv,
    ← inv_pow, ← inv_pow]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ)⁻¹ ^ (k + 1) = -1 := by
    rw [inv_neg, inv_one, pow_succ, ← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul]
    norm_num
  calc
    (-1 : ℂ) ^ k * (k.factorial : ℂ) * divisorResidue * ((-1 : ℂ)⁻¹ ^ (k + 1) *
        ((divisorAltRoot : ℂ)⁻¹) ^ (k + 1))
        = (-1 : ℂ) ^ k * (-1 : ℂ)⁻¹ ^ (k + 1) * (k.factorial : ℂ) * divisorResidue *
            ((divisorAltRoot : ℂ)⁻¹) ^ (k + 1) := by ring
    _ = -(k.factorial : ℂ) * divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (k + 1) := by
          rw [hsign]
          ring

/-- Singular decomposition $c_m = -\Omega t_0^{-m-1} + \omega_m$ for all $m \ge 0$. -/
theorem coeffC_eq_pole_add_remainder (m : ℕ) :
    (coeffC m : ℂ) =
      -divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (m + 1) +
        iteratedDeriv m divisorRecipRemainder 0 / (m.factorial : ℂ) := by
  let H : ℂ → ℂ := fun t ↦ divisorResidue / (t - (divisorAltRoot : ℂ)) + divisorRecipRemainder t
  have hH_an : AnalyticAt ℂ H 0 := by
    have hpole : AnalyticAt ℂ (fun t : ℂ ↦ divisorResidue / (t - (divisorAltRoot : ℂ))) 0 := by
      have hne : (0 : ℂ) - (divisorAltRoot : ℂ) ≠ 0 := by
        simpa using Complex.ofReal_ne_zero.mpr divisorAltRoot_pos.ne'
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hne
    have hrem : AnalyticAt ℂ divisorRecipRemainder 0 :=
      analyticOnNhd_divisorRecipRemainder 0 (by norm_num)
    exact hpole.add hrem
  have hev : (fun t : ℂ ↦ divisorAltComplex t * H t) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    have hball : ball (0 : ℂ) divisorAltRoot ∈ 𝓝 (0 : ℂ) :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by simpa using divisorAltRoot_pos))
    filter_upwards [hball] with t ht
    rw [mem_ball_zero_iff] at ht
    have ht_ball : t ∈ ball (0 : ℂ) (1 / 2) :=
      mem_ball_zero_iff.mpr (ht.trans divisorAltRoot_lt_half)
    have hne : t ≠ (divisorAltRoot : ℂ) := by
      intro heq
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos divisorAltRoot_pos] at ht
      exact lt_irrefl _ ht
    have hSnz : divisorAltComplex t ≠ 0 := fun h0 ↦ hne (divisorAltRoot_unique ht_ball h0)
    have hF := divisorRecipRemainder_eq_of_ne hne
    dsimp [H]
    rw [hF]
    have hsimp : divisorResidue / (t - (divisorAltRoot : ℂ)) +
        ((divisorAltComplex t)⁻¹ - divisorResidue / (t - (divisorAltRoot : ℂ))) =
        (divisorAltComplex t)⁻¹ := by ring
    rw [hsimp, mul_inv_cancel₀ hSnz]
  let w : ℕ → ℂ := fun n ↦ iteratedDeriv n H 0 / (n.factorial : ℂ)
  have hw_eq : ∀ n : ℕ, w n = (coeffC n : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | k
        · have hev0 : divisorAltComplex 0 * H 0 = 1 := hev.eq_of_nhds
          simp only [divisorAltComplex_zero, one_mul] at hev0
          simp [w, hev0]
        · have hprod0 : iteratedDeriv (k + 1) (divisorAltComplex * H) 0 = 0 := by
            have h1 : iteratedDeriv (k + 1) (fun t : ℂ ↦ divisorAltComplex t * H t) 0 =
                iteratedDeriv (k + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 :=
              hev.iteratedDeriv_eq (k + 1)
            simpa [Pi.mul_def, iteratedDeriv_const] using h1
          have hleib := iteratedDeriv_mul
            (analyticOnNhd_divisorAltComplex 0 (by norm_num)).contDiffAt hH_an.contDiffAt
            (n := k + 1)
          rw [hprod0] at hleib
          have hconv : ∑ i ∈ Finset.range (k + 1 + 1),
              (-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ) * w (k + 1 - i) = 0 := by
            have hfac_nz : ((k + 1).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [← mul_eq_zero_iff_left hfac_nz, Finset.mul_sum, hleib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hcomb := Nat.choose_mul_factorial_mul_factorial hik
            have hcombC : ((k + 1).choose i : ℂ) * (i.factorial : ℂ) *
                ((k + 1 - i).factorial : ℂ) = ((k + 1).factorial : ℂ) := by
              exact_mod_cast hcomb
            rw [iteratedDeriv_divisorAltComplex_zero i]
            dsimp [w]
            have hfi : ((k + 1 - i).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            calc
              ((k + 1).factorial : ℂ) *
                    ((-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ) *
                      (iteratedDeriv (k + 1 - i) H 0 / ((k + 1 - i).factorial : ℂ)))
                  = (((k + 1).choose i : ℂ) * (i.factorial : ℂ) * ((k + 1 - i).factorial : ℂ)) *
                      ((-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ)) *
                      (iteratedDeriv (k + 1 - i) H 0 / ((k + 1 - i).factorial : ℂ)) := by
                        rw [hcombC]; ring
              _ = ((k + 1).choose i : ℂ) *
                    ((i.factorial : ℂ) * ((-1 : ℂ) ^ i *
                      (ArithmeticFunction.sigma 1 (i + 1) : ℂ))) *
                    iteratedDeriv (k + 1 - i) H 0 := by
                      field_simp
          have hrefl : ∑ j ∈ Finset.range (k + 2),
              (-1 : ℂ) ^ (k + 1 - j) * (ArithmeticFunction.sigma 1 (k + 1 - j + 1) : ℂ) *
                w j = 0 := by
            have hr := Finset.sum_range_reflect (fun i ↦
              (-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ) * w (k + 1 - i)) (k + 2)
            have hr' : ∑ j ∈ Finset.range (k + 2),
                (-1 : ℂ) ^ (k + 1 - j) * (ArithmeticFunction.sigma 1 (k + 1 - j + 1) : ℂ) *
                  w j =
                ∑ i ∈ Finset.range (k + 2),
                  (-1 : ℂ) ^ i * (ArithmeticFunction.sigma 1 (i + 1) : ℂ) * w (k + 1 - i) := by
              rw [← hr]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [show k + 2 - 1 = k + 1 by omega, Nat.sub_sub_self hjle]
            exact hr'.trans hconv
          have hc_sum : ∑ j ∈ Finset.range (k + 2),
              (-1 : ℂ) ^ (k + 1 - j) * (ArithmeticFunction.sigma 1 (k + 1 - j + 1) : ℂ) *
                (coeffC j : ℂ) = 0 := by
            exact_mod_cast sum_sigma_alt_mul_coeffC (k := k + 1) (by omega)
          have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, zero_add, hsig1, Nat.cast_one,
            one_mul, one_mul] at hrefl hc_sum
          have hprev : ∑ j ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ (k + 1 - j) * (ArithmeticFunction.sigma 1 (k + 1 - j + 1) : ℂ) * w j =
              ∑ j ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ (k + 1 - j) * (ArithmeticFunction.sigma 1 (k + 1 - j + 1) : ℂ) *
                (coeffC j : ℂ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [ih j (Finset.mem_range.mp hj)]
          rw [hprev] at hrefl
          linear_combination hrefl - hc_sum
  have hpole_an : ContDiffAt ℂ m (fun t : ℂ ↦ divisorResidue / (t - (divisorAltRoot : ℂ))) 0 := by
    have hne : (0 : ℂ) - (divisorAltRoot : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr divisorAltRoot_pos.ne'
    exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hne).contDiffAt
  have hrem_an : ContDiffAt ℂ m divisorRecipRemainder 0 :=
    (analyticOnNhd_divisorRecipRemainder 0 (by norm_num)).contDiffAt
  have hadd := iteratedDeriv_add hpole_an hrem_an
  have hm_nz : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← hw_eq m]
  dsimp [w, H]
  change (iteratedDeriv m ((fun t : ℂ ↦ divisorResidue / (t - (divisorAltRoot : ℂ))) +
      divisorRecipRemainder) 0) / (m.factorial : ℂ) = _
  rw [hadd, add_div, iteratedDeriv_pole_zero m]
  have hleft : -(m.factorial : ℂ) * divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (m + 1) /
      (m.factorial : ℂ) = -divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (m + 1) := by
    field_simp
  rw [hleft]

/-- Lemma `lem:large-coefficients`: $c_m > 0$ for every $m \ge 21$. -/
theorem coeffC_pos_of_ge {m : ℕ} (hm : 21 ≤ m) : 0 < coeffC m := by
  have hdecomp := congrArg Complex.re (coeffC_eq_pole_add_remainder m)
  have hre_c : ((coeffC m : ℂ)).re = (coeffC m : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.ofReal_re]
  have hre_pole : (-divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (m + 1)).re =
      (-divisorResidue.re) * divisorAltRoot⁻¹ ^ (m + 1) := by
    have hΩ : divisorResidue = (divisorResidue.re : ℂ) := Complex.ext rfl divisorResidue_im
    have hpow : -divisorResidue * ((divisorAltRoot : ℂ)⁻¹) ^ (m + 1) =
        (((-divisorResidue.re) * divisorAltRoot⁻¹ ^ (m + 1) : ℝ) : ℂ) := by
      conv_lhs => rw [hΩ]
      push_cast
      rfl
    rw [hpow, Complex.ofReal_re]
  rw [hre_c, Complex.add_re, hre_pole] at hdecomp
  have hrem : |((iteratedDeriv m divisorRecipRemainder 0 / (m.factorial : ℂ))).re| ≤
      (147013 / 4518 : ℝ) * 2 ^ m :=
    (Complex.abs_re_le_norm _).trans (norm_iteratedDeriv_divisorRecipRemainder_div_factorial_le m)
  rw [abs_le] at hrem
  have hΩ_lb : (10 / 41 : ℝ) < -divisorResidue.re := by linarith [divisorResidue_re_bounds.2]
  have hinv_lb : (1423 / 586 : ℝ) < divisorAltRoot⁻¹ := by
    have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 586 / 1423) divisorAltRoot_pos).mpr
      divisorAltRoot_mem_Ioo.2
    simpa using h
  have hpow_lb : (1423 / 586 : ℝ) ^ (m + 1) < divisorAltRoot⁻¹ ^ (m + 1) :=
    pow_lt_pow_left₀ hinv_lb (by norm_num) (Nat.succ_ne_zero m)
  have hterm_lb : (10 / 41 : ℝ) * (1423 / 586 : ℝ) ^ (m + 1) <
      (-divisorResidue.re) * divisorAltRoot⁻¹ ^ (m + 1) :=
    mul_lt_mul' hΩ_lb.le hpow_lb (by positivity) (by linarith)
  have hratio : (1423 / 1172 : ℝ) ^ 21 ≤ (1423 / 1172 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hm
  have h21 : (147013 / 4518 : ℝ) < (10 / 41 : ℝ) * (1423 / 586 : ℝ) * (1423 / 1172 : ℝ) ^ 21 := by
    have hint : (147013 : ℤ) * 41 * 586 * 1172 ^ 21 < 4518 * 10 * 1423 ^ 22 := by decide
    have hreal : ((147013 : ℤ) * 41 * 586 * 1172 ^ 21 : ℝ) <
        (4518 * 10 * 1423 ^ 22 : ℝ) := by
      exact_mod_cast hint
    push_cast at hreal
    rw [div_lt_iff₀ (by norm_num), show (10 / 41 : ℝ) * (1423 / 586) * (1423 / 1172) ^ 21 =
        (10 * 1423 ^ 22) / (41 * 586 * 1172 ^ 21) by ring]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  have h2m : (147013 / 4518 : ℝ) * 2 ^ m < (10 / 41 : ℝ) * (1423 / 586 : ℝ) ^ (m + 1) := by
    have hmul := mul_lt_mul_of_pos_right (h21.trans_le (mul_le_mul_of_nonneg_left hratio
      (by positivity))) (by positivity : (0 : ℝ) < 2 ^ m)
    refine hmul.trans_eq ?_
    rw [pow_succ']
    ring_nf
    rw [← mul_pow]
    norm_num
  have hc_pos : (0 : ℝ) < (coeffC m : ℝ) := by linarith [hrem.1]
  exact_mod_cast hc_pos

private def smallCoeffCTable : ℕ → ℤ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 10 | 4 => 25 | 5 => 64 | 6 => 160 | 7 => 390
  | 8 => 940 | 9 => 2270 | 10 => 5515 | 11 => 13440 | 12 => 32735 | 13 => 79610
  | 14 => 193480 | 15 => 470306 | 16 => 1143585 | 17 => 2781070 | 18 => 6762990
  | 19 => 16445100 | 20 => 39987325 | _ => 0

private lemma smallCoeffCTable_rec (n : Fin 20) :
    (∑ k ∈ Finset.range (n.1 + 1),
      (-1 : ℤ) ^ (n.1 + 1 - k + 1) * (sigma1Lt22 (n.1 + 1 - k + 1) : ℤ) *
        smallCoeffCTable k) = smallCoeffCTable (n.1 + 1) := by
  fin_cases n <;> decide

private lemma coeffC_eq_smallCoeffCTable : ∀ m : ℕ, m ≤ 20 → coeffC m = smallCoeffCTable m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | n
      · simp [smallCoeffCTable]
      · rw [coeffC_succ]
        have hsum : ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + 1 - k + 1) *
              (ArithmeticFunction.sigma 1 (n + 1 - k + 1) : ℤ) * coeffC k =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (n + 1 - k + 1) * (sigma1Lt22 (n + 1 - k + 1) : ℤ) *
                smallCoeffCTable k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k < n + 1 := Finset.mem_range.mp hk
          rw [sigma_one_eq_lt22 (by omega) (by omega), ih k hkn (by omega)]
        rw [hsum]
        exact smallCoeffCTable_rec ⟨n, by omega⟩

private lemma smallCoeffCTable_pos (m : Fin 21) : 0 < smallCoeffCTable m.1 := by
  fin_cases m <;> decide

/-- Table `tab:small-c` positivity check: $c_m > 0$ for every $0 \le m \le 20$. -/
theorem coeffC_pos_of_le_twenty {m : ℕ} (hm : m ≤ 20) : 0 < coeffC m := by
  rw [coeffC_eq_smallCoeffCTable m hm]
  exact smallCoeffCTable_pos ⟨m, by omega⟩

/-- Analytic positivity of the reciprocal divisor-sum coefficients: $c_m > 0$ for every
$m \ge 0$. -/
theorem coeffC_pos_of_analytic (m : ℕ) : 0 < coeffC m := by
  rcases le_or_gt m 20 with hm | hm
  · exact coeffC_pos_of_le_twenty hm
  · exact coeffC_pos_of_ge hm

end Papers.arxiv_2606_15394

end
