module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2608_27495.ClassicalPolynomials
public import Papers.arxiv_2608_27495.MehlerHeineProfiles

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Uniform Gamma-Ratio Expansion, Convolution Limit, and Classical Mehler--Heine Formulas

This module establishes the uniform second-order Gamma-ratio expansion on compact subsets of `ℂ`,
the real leading Pochhammer asymptotic `(γ)_n / n! ~ n^{γ - 1} / Γ(γ)`, the general locally
uniform Mehler--Heine convolution limit theorem, and the classical locally uniform Mehler--Heine
formulas for `monicCharlier` and `monicMeixner` (Proposition 2.3).

## Main declarations

* `Papers.arxiv_2608_27495.exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le`,
  `Papers.arxiv_2608_27495.exists_norm_Gamma_div_Gamma_sub_cpow_mul_second_order_le`: uniform
  two-term Gamma-ratio asymptotic on pairs of compact subsets of `ℂ`.
* `Papers.arxiv_2608_27495.exists_abs_ascPochhammer_div_factorial_div_rpow_sub_one_le`: real
  leading Pochhammer asymptotic `(γ)_n / n! = (n^{γ - 1} / Γ(γ))(1 + O(1 / n))`.
* `Papers.arxiv_2608_27495.tendstoUniformlyOn_mehlerHeine_conv`: general locally uniform
  Mehler--Heine convolution limit theorem.
* `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner`: classical
  locally uniform Mehler--Heine formulas on `ℂ`.

## Source correspondence

* `MHMP_full.tex`:
  * `\label{prop:MH}`, `\label{eq:classicalMH}`:
    `tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner`.
  * `\label{lem:gammaratio}`, `\label{eq:gammaratio}`:
    `exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le`,
    `exists_norm_Gamma_div_Gamma_sub_cpow_mul_second_order_le`.
  * `\label{eq:pochleading}`:
    `exists_abs_ascPochhammer_div_factorial_div_rpow_sub_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Filter Set Topology
open PaperLib.Polynomial (monicCharlier)
open scoped Nat

/-! ### Uniform Second-Order Gamma-Ratio Expansion and Real Pochhammer Asymptotic -/

private lemma norm_log_one_add_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hw (by norm_num))
  have hT : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring
  rw [show (2 : ℕ) + 1 = 3 by rfl, hT] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h3 : ((2 : ℝ) + 1) = 3 := by norm_num
  rw [Nat.cast_ofNat] at h
  calc
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by
      simpa only [h3] using h
    _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
    _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]

private lemma norm_logGamma_natCast_add_second_order_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 2 * R + 2 ≤ (n : ℝ)) {a : ℂ} (ha : ‖a‖ ≤ R) :
    let base : ℂ := ((n : ℂ) - 1 / 2) * Complex.log (n : ℂ) - (n : ℂ) +
      (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * (n : ℂ))⁻¹
    ‖TauCeti.logGamma ((n : ℂ) + a) -
        (base + a * Complex.log (n : ℂ) + (a ^ 2 - a) / (2 * (n : ℂ)))‖ ≤
      (4 * Complex.stirlingSectorConst 2 (Real.pi / 2) +
        (R + 1 / 2) * R ^ 2 / 2 + 2 * R ^ 3 + R / 6) / (n : ℝ) ^ 2 := by
  intro base
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos)
  set s : ℂ := (n : ℂ) + a
  have ha_re : -R ≤ a.re := (abs_le.mp ((Complex.abs_re_le_norm a).trans ha)).1
  have hs_re_half : (n : ℝ) / 2 ≤ s.re := by
    simp only [s, Complex.add_re, Complex.natCast_re]; linarith
  have hs_re_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hs_re_pos; exact lt_irrefl 0 hs_re_pos
  have hs_norm : (n : ℝ) / 2 ≤ ‖s‖ := hs_re_half.trans (Complex.re_le_norm s)
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)]
  set C_S : ℝ := Complex.stirlingSectorConst 2 (Real.pi / 2)
  have hCS_nonneg : 0 ≤ C_S :=
    Complex.stirlingSectorConst_nonneg 2 (by positivity) (half_lt_self Real.pi_pos)
  have hstirling : ‖TauCeti.logGamma s - Complex.stirlingApprox 1 s‖ ≤ 4 * C_S / (n : ℝ) ^ 2 := by
    refine (Complex.norm_logGamma_sub_stirlingApprox_even_le (M := 1) le_rfl (δ := Real.pi / 2)
      (by positivity) (half_lt_self Real.pi_pos) hs_arg hs_ne).trans ?_
    calc
      C_S / ‖s‖ ^ 2 ≤ C_S / ((n : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hCS_nonneg (by positivity)
          (pow_le_pow_left₀ (by positivity) hs_norm 2)
      _ = 4 * C_S / (n : ℝ) ^ 2 := by ring
  set w : ℂ := a / (n : ℂ)
  have hw_le_Rn : ‖w‖ ≤ R / (n : ℝ) := by
    rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right ha hn_pos.le
  have hw_half : ‖w‖ ≤ 1 / 2 := hw_le_Rn.trans ((div_le_div_iff₀ hn_pos two_pos).mpr (by linarith))
  have h1w_ne : (1 : ℂ) + w ≠ 0 := fun h0 ↦ by
    have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have hlog_split : Complex.log s = Complex.log (n : ℂ) + Complex.log (1 + w) := by
    have hs_eq : s = ((n : ℝ) : ℂ) * (1 + w) := by
      simp only [s, w, Complex.ofReal_natCast]; field_simp [hn_ne]
    rw [hs_eq, Complex.log_ofReal_mul hn_pos h1w_ne, Complex.ofReal_log hn_pos.le,
      Complex.ofReal_natCast]
  set r : ℂ := Complex.log (1 + w) - (w - w ^ 2 / 2)
  have hr_bound : ‖r‖ ≤ R ^ 3 / (n : ℝ) ^ 3 :=
    (norm_log_one_add_sub_quad_le hw_half).trans <|
      (pow_le_pow_left₀ (norm_nonneg _) hw_le_Rn 3).trans_eq (div_pow _ _ _)
  have halg :
      TauCeti.logGamma s - (base + a * Complex.log (n : ℂ) + (a ^ 2 - a) / (2 * (n : ℂ))) =
        (TauCeti.logGamma s - Complex.stirlingApprox 1 s) +
        (-((a - 1 / 2) * a ^ 2 / (2 * (n : ℂ) ^ 2)) +
          ((s - 1 / 2) * r + (-a / (12 * (n : ℂ) * s)))) := by
    rw [Complex.stirlingApprox_one, hlog_split,
      show Complex.log (1 + w) = w - w ^ 2 / 2 + r by simp only [r]; ring]
    have hinv : (12 * s)⁻¹ - (12 * (n : ℂ))⁻¹ = -a / (12 * (n : ℂ) * s) := by
      field_simp [hs_ne, hn_ne]; simp only [s]; ring
    have hmain : (s - 1 / 2) * (Complex.log (n : ℂ) + (w - w ^ 2 / 2 + r)) - s -
        (((n : ℂ) - 1 / 2) * Complex.log (n : ℂ) - (n : ℂ) + a * Complex.log (n : ℂ) +
          (a ^ 2 - a) / (2 * (n : ℂ))) =
        -((a - 1 / 2) * a ^ 2 / (2 * (n : ℂ) ^ 2)) + (s - 1 / 2) * r := by
      simp only [s, w]; field_simp [hn_ne]; ring
    dsimp only [base]
    linear_combination hmain + hinv
  rw [halg]
  have ht2 : ‖-((a - 1 / 2) * a ^ 2 / (2 * (n : ℂ) ^ 2))‖ ≤
      (R + 1 / 2) * R ^ 2 / 2 / (n : ℝ) ^ 2 := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_ofNat]
    have ha_half : ‖a - 1 / 2‖ ≤ R + 1 / 2 :=
      (norm_sub_le a (1 / 2)).trans (by rw [norm_div, norm_one, Complex.norm_ofNat]; linarith)
    calc
      ‖a - 1 / 2‖ * ‖a‖ ^ 2 / (2 * (n : ℝ) ^ 2)
        ≤ (R + 1 / 2) * R ^ 2 / (2 * (n : ℝ) ^ 2) := by
          gcongr
      _ = (R + 1 / 2) * R ^ 2 / 2 / (n : ℝ) ^ 2 := by ring
  have ht3 : ‖(s - 1 / 2) * r‖ ≤ 2 * R ^ 3 / (n : ℝ) ^ 2 := by
    rw [norm_mul]
    have hs_half_norm : ‖s - 1 / 2‖ ≤ 2 * (n : ℝ) := by
      have h1 := norm_sub_le s (1 / 2 : ℂ)
      have h2 := norm_add_le (n : ℂ) a
      rw [Complex.norm_natCast] at h2
      rw [norm_div, norm_one, Complex.norm_ofNat] at h1
      linarith
    calc
      ‖s - 1 / 2‖ * ‖r‖ ≤ (2 * (n : ℝ)) * (R ^ 3 / (n : ℝ) ^ 3) :=
        mul_le_mul hs_half_norm hr_bound (norm_nonneg _) (by positivity)
      _ = 2 * R ^ 3 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have ht4 : ‖-a / (12 * (n : ℂ) * s)‖ ≤ R / 6 / (n : ℝ) ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    calc
      ‖a‖ / (12 * (n : ℝ) * ‖s‖) ≤ R / (12 * (n : ℝ) * ((n : ℝ) / 2)) :=
        div_le_div₀ hR ha (by positivity) (by gcongr)
      _ = R / 6 / (n : ℝ) ^ 2 := by ring
  have htri := (norm_add_le _ _).trans (add_le_add hstirling
    ((norm_add_le _ _).trans (add_le_add ht2 ((norm_add_le _ _).trans (add_le_add ht3 ht4)))))
  refine htri.trans_eq ?_
  ring

private lemma exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le_ball (R : ℝ) (hR : 0 ≤ R) :
    ∃ N₀ : ℕ, ∃ C > 0, ∀ n ≥ N₀, ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R →
      ‖(Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b)) / (n : ℂ) ^ (a - b) -
          (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ)))‖ ≤ C / (n : ℝ) ^ 2 := by
  set C₁ : ℝ := 4 * Complex.stirlingSectorConst 2 (Real.pi / 2) +
    (R + 1 / 2) * R ^ 2 / 2 + 2 * R ^ 3 + R / 6
  have hC₁ : 0 ≤ C₁ := by
    have := Complex.stirlingSectorConst_nonneg 2 (by positivity) (half_lt_self Real.pi_pos)
    positivity
  set M_u : ℝ := R * (2 * R + 1)
  have hMu : 0 ≤ M_u := by positivity
  set C : ℝ := 4 * Real.exp 1 * C₁ + M_u ^ 2 + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (2 * R + 2) (max (2 * C₁ + 1) (M_u + 1)))
  refine ⟨N₀, C, by positivity, fun n hn a b ha hb ↦ ?_⟩
  have hn_ge : max (2 * R + 2) (max (2 * C₁ + 1) (M_u + 1)) ≤ (n : ℝ) :=
    hN₀.trans (Nat.cast_le.mpr hn)
  have hn_2R : 2 * R + 2 ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge
  have hn_C₁ : 2 * C₁ + 1 ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
  have hn_Mu : M_u + 1 ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos)
  set u : ℂ := (a - b) * (a + b - 1) / (2 * (n : ℂ))
  set err : ℂ := (TauCeti.logGamma ((n : ℂ) + a) - TauCeti.logGamma ((n : ℂ) + b) -
    (a - b) * Complex.log (n : ℂ)) - u
  have herr_bound : ‖err‖ ≤ 2 * C₁ / (n : ℝ) ^ 2 := by
    have hha := norm_logGamma_natCast_add_second_order_le hR hn_2R ha
    have hhb := norm_logGamma_natCast_add_second_order_le hR hn_2R hb
    dsimp only at hha hhb
    have hdiff : err =
        (TauCeti.logGamma ((n : ℂ) + a) -
          ((((n : ℂ) - 1 / 2) * Complex.log (n : ℂ) - (n : ℂ) +
              (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * (n : ℂ))⁻¹) +
            a * Complex.log (n : ℂ) + (a ^ 2 - a) / (2 * (n : ℂ)))) -
        (TauCeti.logGamma ((n : ℂ) + b) -
          ((((n : ℂ) - 1 / 2) * Complex.log (n : ℂ) - (n : ℂ) +
              (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * (n : ℂ))⁻¹) +
            b * Complex.log (n : ℂ) + (b ^ 2 - b) / (2 * (n : ℂ)))) := by
      simp only [err, u]; ring
    rw [hdiff]
    calc
      ‖_‖ ≤ C₁ / (n : ℝ) ^ 2 + C₁ / (n : ℝ) ^ 2 := (norm_sub_le _ _).trans (add_le_add hha hhb)
      _ = 2 * C₁ / (n : ℝ) ^ 2 := by ring
  have hu_bound : ‖u‖ ≤ M_u / (n : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have hab1 : ‖a - b‖ ≤ 2 * R := (norm_sub_le a b).trans (by linarith)
    have hab2 : ‖a + b - 1‖ ≤ 2 * R + 1 := by
      have h1 := norm_sub_le (a + b) (1 : ℂ)
      have h2 := norm_add_le a b
      rw [norm_one] at h1
      linarith
    calc
      ‖a - b‖ * ‖a + b - 1‖ / (2 * (n : ℝ)) ≤ (2 * R) * (2 * R + 1) / (2 * (n : ℝ)) := by gcongr
      _ = M_u / (n : ℝ) := by simp only [M_u]; ring
  have hu_le_one : ‖u‖ ≤ 1 := hu_bound.trans ((div_le_one hn_pos).mpr (by linarith))
  have herr_le_one : ‖err‖ ≤ 1 := herr_bound.trans <|
    (div_le_one (sq_pos_of_pos hn_pos)).mpr (by nlinarith)
  have hmem_slit : ∀ c : ℂ, ‖c‖ ≤ R → (n : ℂ) + c ∈ Complex.slitPlane := fun c hc ↦ by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : -R ≤ c.re := (abs_le.mp ((Complex.abs_re_le_norm c).trans hc)).1
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  have hexp_eq :
      (Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b)) / (n : ℂ) ^ (a - b) =
        Complex.exp (u + err) := by
    rw [show u + err = TauCeti.logGamma ((n : ℂ) + a) - TauCeti.logGamma ((n : ℂ) + b) -
        (a - b) * Complex.log (n : ℂ) by simp only [err]; ring,
      Complex.exp_sub, Complex.exp_sub, TauCeti.exp_logGamma (hmem_slit a ha),
      TauCeti.exp_logGamma (hmem_slit b hb), Complex.cpow_def_of_ne_zero hn_ne,
      mul_comm (Complex.log (n : ℂ)) (a - b)]
  rw [hexp_eq,
    show Complex.exp (u + err) - (1 + u) =
      Complex.exp u * (Complex.exp err - 1) + (Complex.exp u - 1 - u) by rw [Complex.exp_add]; ring]
  have h1 : ‖Complex.exp u * (Complex.exp err - 1)‖ ≤ 4 * Real.exp 1 * C₁ / (n : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_exp]
    have hre : Real.exp u.re ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm u).trans hu_le_one)
    have h2 : ‖Complex.exp err - 1‖ ≤ 2 * (2 * C₁ / (n : ℝ) ^ 2) :=
      (Complex.norm_exp_sub_one_le herr_le_one).trans
        (mul_le_mul_of_nonneg_left herr_bound zero_le_two)
    calc
      Real.exp u.re * ‖Complex.exp err - 1‖ ≤ Real.exp 1 * (2 * (2 * C₁ / (n : ℝ) ^ 2)) :=
        mul_le_mul hre h2 (norm_nonneg _) (Real.exp_pos 1).le
      _ = 4 * Real.exp 1 * C₁ / (n : ℝ) ^ 2 := by ring
  have h2 : ‖Complex.exp u - 1 - u‖ ≤ M_u ^ 2 / (n : ℝ) ^ 2 :=
    (Complex.norm_exp_sub_one_sub_id_le hu_le_one).trans <|
      (pow_le_pow_left₀ (norm_nonneg _) hu_bound 2).trans_eq (div_pow _ _ _)
  calc
    ‖Complex.exp u * (Complex.exp err - 1) + (Complex.exp u - 1 - u)‖
      ≤ 4 * Real.exp 1 * C₁ / (n : ℝ) ^ 2 + M_u ^ 2 / (n : ℝ) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ C / (n : ℝ) ^ 2 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by simp only [C]; linarith) (sq_nonneg _)

/-- **Uniform second-order Gamma-ratio expansion (relative-error form)**: for any compact subsets
`K_a, K_b ⊆ ℂ`, there exist `N₀ : ℕ` and `C > 0` such that for all `n ≥ N₀`, `a ∈ K_a`, `b ∈ K_b`,
`‖(Γ(n + a) / Γ(n + b)) / n ^ (a - b) - (1 + (a - b) * (a + b - 1) / (2 * n))‖ ≤ C / n ^ 2`. -/
theorem exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le
    {K_a K_b : Set ℂ} (hKa : IsCompact K_a) (hKb : IsCompact K_b) :
    ∃ N₀ : ℕ, ∃ C > 0, ∀ n ≥ N₀, ∀ a ∈ K_a, ∀ b ∈ K_b,
      ‖(Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b)) / (n : ℂ) ^ (a - b) -
          (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ)))‖ ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨Ra, hRa⟩ := hKa.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨Rb, hRb⟩ := hKb.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N₀, C, hC, hbound⟩ :=
    exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le_ball (max 0 (max Ra Rb))
      (le_max_left _ _)
  refine ⟨N₀, C, hC, fun n hn a ha b hb ↦ hbound n hn a b ?_ ?_⟩
  · exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hRa ha : ‖a‖ ≤ Ra).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hRb hb : ‖b‖ ≤ Rb).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- **Uniform second-order Gamma-ratio expansion (product-error form)**: for any compact subsets
`K_a, K_b ⊆ ℂ`, there exist `N₀ : ℕ` and `C > 0` such that for all `n ≥ N₀`, `a ∈ K_a`, `b ∈ K_b`,
`‖Γ(n + a) / Γ(n + b) - n ^ (a - b) * (1 + (a - b) * (a + b - 1) / (2 * n))‖ ≤
  C * n ^ (a.re - b.re - 2)`. -/
theorem exists_norm_Gamma_div_Gamma_sub_cpow_mul_second_order_le
    {K_a K_b : Set ℂ} (hKa : IsCompact K_a) (hKb : IsCompact K_b) :
    ∃ N₀ : ℕ, ∃ C > 0, ∀ n ≥ N₀, ∀ a ∈ K_a, ∀ b ∈ K_b,
      ‖Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b) -
          (n : ℂ) ^ (a - b) * (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ)))‖ ≤
        C * (n : ℝ) ^ (a.re - b.re - 2) := by
  obtain ⟨N₀, C, hC, hrel⟩ :=
    exists_norm_Gamma_div_Gamma_div_cpow_sub_second_order_le hKa hKb
  refine ⟨max N₀ 1, C, hC, fun n hn a ha b hb ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcpow_ne : (n : ℂ) ^ (a - b) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    exact Complex.exp_ne_zero _
  have hfac :
      Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b) -
          (n : ℂ) ^ (a - b) * (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ))) =
        (n : ℂ) ^ (a - b) *
          ((Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b)) / (n : ℂ) ^ (a - b) -
            (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ)))) := by
    field_simp [hcpow_ne]
  have hnorm_cpow : ‖(n : ℂ) ^ (a - b)‖ = (n : ℝ) ^ (a.re - b.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.sub_re]
  rw [hfac, norm_mul, hnorm_cpow]
  calc
    (n : ℝ) ^ (a.re - b.re) *
        ‖(Complex.Gamma ((n : ℂ) + a) / Complex.Gamma ((n : ℂ) + b)) / (n : ℂ) ^ (a - b) -
          (1 + (a - b) * (a + b - 1) / (2 * (n : ℂ)))‖
      ≤ (n : ℝ) ^ (a.re - b.re) * (C / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hrel n hn₀ a ha b hb) (Real.rpow_nonneg hn_pos.le _)
    _ = C * ((n : ℝ) ^ (a.re - b.re) / (n : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
    _ = C * (n : ℝ) ^ (a.re - b.re - 2) := by rw [← Real.rpow_sub hn_pos]

/-- Leading real Pochhammer asymptotic for `γ > 0`:
`(γ)_n / n! = (n ^ (γ - 1) / Γ(γ)) * (1 + O(1 / n))` as `n → ∞`. -/
theorem exists_abs_ascPochhammer_div_factorial_div_rpow_sub_one_le
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∃ C > 0, ∀ n ≥ N₀,
      |((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) /
          ((n : ℝ) ^ (γ - 1) / Real.Gamma γ) - 1| ≤ C / (n : ℝ) := by
  set R : ℝ := max γ 1
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (8 + 6 * R ^ 2 + 2 * R))
  refine ⟨N₀, 16 + 12 * R ^ 2 + 4 * R, by positivity, fun n hn ↦ ?_⟩
  have hn_ge : max 1 (8 + 6 * R ^ 2 + 2 * R) ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [(le_max_left _ _).trans hn_ge]
  have hγ_ne : ∀ k : ℕ, (γ : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congr_arg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpoch : (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) =
      Complex.Gamma ((n : ℂ) + (γ : ℂ)) / Complex.Gamma (γ : ℂ) := by
    have hmap : (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) := by
      rw [← Complex.coe_algebraMap, ← Polynomial.eval_map_apply, ascPochhammer_map,
        Complex.coe_algebraMap]
    rw [hmap, ← Complex.Gamma_add_nat_div_Gamma_eq (γ : ℂ) hγ_ne, add_comm]
  have hratio :
      ((((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) /
          ((n : ℝ) ^ (γ - 1) / Real.Gamma γ) - 1 : ℝ) : ℂ) =
        Complex.Gamma ((n : ℂ) + (γ : ℂ)) / Complex.Gamma ((n : ℂ) + 1) /
          ((n : ℂ) ^ ((γ : ℂ) - 1)) - 1 := by
    have hGγ : Complex.Gamma (γ : ℂ) ≠ 0 := Complex.Gamma_ne_zero hγ_ne
    have hcpow : (((n : ℝ) ^ (γ - 1) : ℝ) : ℂ) = (n : ℂ) ^ ((γ : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast, Complex.ofReal_sub,
        Complex.ofReal_one]
    push_cast
    rw [hpoch, ← Complex.Gamma_nat_eq_factorial n, hcpow, ← Complex.Gamma_ofReal]
    field_simp [hGγ]
  have hnorm_eq :
      |((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) /
          ((n : ℝ) ^ (γ - 1) / Real.Gamma γ) - 1| =
        ‖Complex.Gamma ((n : ℂ) + (γ : ℂ)) / Complex.Gamma ((n : ℂ) + 1) /
          ((n : ℂ) ^ ((γ : ℂ) - 1)) - 1‖ := by
    rw [← hratio, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR ((le_max_right _ _).trans hn_ge)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hγ.le]; exact le_max_left _ _)
    (by rw [norm_one]; exact le_max_right _ _)

/-! ### General Locally Uniform Mehler--Heine Convolution Engine -/

private lemma descFactorial_natCast_eq_prod_conv {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k : ℂ) = ∏ j ∈ Finset.range k, ((n : ℂ) - (j : ℂ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j hj ↦
    Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hj)) hk)

private lemma prod_ratio_telescope {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∏ j ∈ Finset.range k, ((a + (j : ℝ) + 1) / (a + (j : ℝ))) = (a + (k : ℝ)) / a := by
  induction k with
  | zero => simp [div_self ha.ne']
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : a + (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [ha.ne', hne]; ring

private lemma prod_nat_add_div_succ_le (R k : ℕ) :
    ∏ j ∈ Finset.range k, (((R + 1 + j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) ^ R := by
  induction R with
  | zero =>
    simp only [zero_add, pow_zero]
    have h1 : ∀ j ∈ Finset.range k, (((1 + j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) = 1 := fun j _ ↦ by
      rw [add_comm 1 j]; exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
  | succ R ih =>
    have hsplit :
        ∏ j ∈ Finset.range k, (((R + 1 + 1 + j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) =
          (∏ j ∈ Finset.range k, (((R + 1 + j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) *
          (∏ j ∈ Finset.range k,
            (((R + 1 : ℕ) : ℝ) + (j : ℝ) + 1) / (((R + 1 : ℕ) : ℝ) + (j : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne1 : (((R + 1 : ℕ) : ℝ) + (j : ℝ)) ≠ 0 := by positivity
      have hne2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
    rw [hsplit, prod_ratio_telescope (by positivity : (0 : ℝ) < ((R + 1 : ℕ) : ℝ)) k, pow_succ]
    have hle : (((R + 1 : ℕ) : ℝ) + (k : ℝ)) / ((R + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
    exact mul_le_mul ih hle (by positivity) (by positivity)

private lemma norm_ascPochhammer_eval_neg_div_factorial_le {R : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ))
    (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval (-z) / (k.factorial : ℂ)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ R := by
  have hpoch : (ascPochhammer ℂ k).eval (-z) = ∏ j ∈ Finset.range k, (-z + (j : ℂ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  have hfac : (k.factorial : ℂ) = ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℂ) := by
    clear hpoch
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
  rw [hpoch, hfac, ← Finset.prod_div_distrib, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans
    (prod_nat_add_div_succ_le R k)
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htri : ‖-z + (j : ℂ)‖ ≤ (R : ℝ) + (j : ℝ) :=
    (norm_add_le _ _).trans (by rw [norm_neg, Complex.norm_natCast]; linarith)
  push_cast; linarith

private lemma head_term_eq_one_div_Gamma_mul_prod {R n m : ℕ} (hn : 4 * R + 4 ≤ n)
    (hm : m < n / 2) {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ)) :
    ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
        ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)) =
      (1 / Complex.Gamma (-z)) *
        ((n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)) := by
  have hmn : m ≤ n := by omega
  have hfac_div : (n.factorial : ℂ) / ((n - m).factorial : ℂ) = (n.descFactorial m : ℂ) := by
    have hnat : (n - m).factorial * n.descFactorial m = n.factorial :=
      Nat.factorial_mul_descFactorial hmn
    have hne : ((n - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff hne, mul_comm, ← Nat.cast_mul, hnat]
  have hprod_ne : (∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    have hjm : j < m := Finset.mem_range.mp hj
    have hre_z : z.re ≤ (R : ℝ) := (Complex.re_le_norm z).trans hz
    have hjn : ((j : ℝ) + 1 + (R : ℝ)) < (n : ℝ) := by exact_mod_cast (by omega : j + 1 + R < n)
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have htheta := prod_mul_mehlerHeineTheta_eq 1 hmn z
  simp only [mehlerHeineTheta_def, one_pow, one_mul] at htheta
  have hG_eq : 1 / Complex.Gamma ((n : ℂ) - z) =
      (1 / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)) *
        (1 / Complex.Gamma (((n - m : ℕ) : ℂ) - z)) := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff hprod_ne, mul_comm, htheta]
  calc
    ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
        ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))
      = ((n.factorial : ℂ) / ((n - m).factorial : ℂ)) *
          ((1 / Complex.Gamma ((n : ℂ) - z)) * (ascPochhammer ℂ (n - m)).eval (-z)) := by ring
    _ = ((ascPochhammer ℂ (n - m)).eval (-z) / Complex.Gamma (((n - m : ℕ) : ℂ) - z)) *
          ((n.descFactorial m : ℂ) /
            ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)) := by rw [hfac_div, hG_eq]; ring
    _ = (1 / Complex.Gamma (-z)) *
          ((n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)) := by
        rw [ascPochhammer_eval_neg_div_Gamma]

private lemma norm_descFactorial_div_prod_le {R n m : ℕ} (hn : 4 * R + 4 ≤ n)
    (hm : m < n / 2) {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ)) :
    ‖(n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)‖ ≤
      Real.exp (2 * ((R : ℝ) + 1)) := by
  have hmn : m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [descFactorial_natCast_eq_prod_conv hmn, ← Finset.prod_div_distrib, norm_prod]
  have hfac : ∀ j ∈ Finset.range m,
      ‖((n : ℂ) - (j : ℂ)) / ((n : ℂ) - 1 - (j : ℂ) - z)‖ ≤
        Real.exp (4 * ((R : ℝ) + 1) / (n : ℝ)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjn : j ≤ n := by omega
    have hnum : ‖(n : ℂ) - (j : ℂ)‖ = (n : ℝ) - (j : ℝ) := by
      rw [← Nat.cast_sub hjn, Complex.norm_natCast, Nat.cast_sub hjn]
    have hden_ge_quarter : (n : ℝ) / 4 ≤ (n : ℝ) - 1 - (j : ℝ) - (R : ℝ) := by
      have hreal : 4 * (1 + (j : ℝ) + (R : ℝ)) ≤ 3 * (n : ℝ) := by
        exact_mod_cast (by omega : 4 * (1 + j + R) ≤ 3 * n)
      linarith
    have hden_pos : 0 < (n : ℝ) - 1 - (j : ℝ) - (R : ℝ) := by linarith
    have hden_le_norm : (n : ℝ) - 1 - (j : ℝ) - (R : ℝ) ≤ ‖(n : ℂ) - 1 - (j : ℂ) - z‖ := by
      have hre_z : z.re ≤ (R : ℝ) := (Complex.re_le_norm z).trans hz
      have hre : ((n : ℂ) - 1 - (j : ℂ) - z).re = (n : ℝ) - 1 - (j : ℝ) - z.re := by simp
      exact (by linarith : (n : ℝ) - 1 - (j : ℝ) - (R : ℝ) ≤
        ((n : ℂ) - 1 - (j : ℂ) - z).re).trans (Complex.re_le_norm _)
    rw [norm_div, hnum]
    calc
      ((n : ℝ) - (j : ℝ)) / ‖(n : ℂ) - 1 - (j : ℂ) - z‖
        ≤ ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - 1 - (j : ℝ) - (R : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le_norm
      _ = 1 + ((R : ℝ) + 1) / ((n : ℝ) - 1 - (j : ℝ) - (R : ℝ)) := by
          field_simp [hden_pos.ne']; ring
      _ ≤ 1 + ((R : ℝ) + 1) / ((n : ℝ) / 4) := by gcongr
      _ = 4 * ((R : ℝ) + 1) / (n : ℝ) + 1 := by ring
      _ ≤ Real.exp (4 * ((R : ℝ) + 1) / (n : ℝ)) := Real.add_one_le_exp _
  calc
    ∏ j ∈ Finset.range m, ‖((n : ℂ) - (j : ℂ)) / ((n : ℂ) - 1 - (j : ℂ) - z)‖
      ≤ ∏ _j ∈ Finset.range m, Real.exp (4 * ((R : ℝ) + 1) / (n : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
    _ = Real.exp ((m : ℝ) * (4 * ((R : ℝ) + 1) / (n : ℝ))) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    _ ≤ Real.exp (2 * ((R : ℝ) + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        have hm2 : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        nlinarith

private lemma tendsto_tail_bound (R : ℕ) {C₀ r : ℝ} (hC₀ : 0 ≤ C₀) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto
      (fun n : ℕ ↦ 3 * C₀ * ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2))
      atTop (𝓝 0) := by
  have hinv_gt : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hbase : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 * R + 2) / (r⁻¹) ^ (k + 1))
        atTop (𝓝 0) :=
      (tendsto_pow_const_div_const_pow_of_one_lt (2 * R + 2) hinv_gt).comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun k : ℕ ↦ r⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (2 * R + 2) / (r⁻¹) ^ (k + 1)))
        atTop (𝓝 0) := by simpa using h2.const_mul r⁻¹
    refine h3.congr fun k ↦ ?_
    rw [pow_succ', inv_pow]; field_simp [hr0.ne']; rw [pow_succ']
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hcomp : Tendsto
      (fun n : ℕ ↦ (3 * C₀ * (2 : ℝ) ^ (2 * R + 2)) *
        (((n / 2 + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (hbase.comp hhalf).const_mul (3 * C₀ * (2 : ℝ) ^ (2 * R + 2))
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards with n
  rw [Real.norm_of_nonneg (by positivity)]
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * (n / 2 + 1))
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) ≤
      (2 : ℝ) ^ (2 * R + 2) * ((n / 2 + 1 : ℕ) : ℝ) ^ (2 * R + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn_le _
  have hmul : 3 * C₀ * ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2) ≤
      3 * C₀ * ((2 : ℝ) ^ (2 * R + 2) * ((n / 2 + 1 : ℕ) : ℝ) ^ (2 * R + 2)) * r ^ (n / 2) := by
    gcongr
  linarith

private lemma norm_tail_sum_le {c : ℂ → ℕ → ℂ} {R : ℕ} (hR1 : 1 ≤ R)
    {C₀ r : ℝ} (hC₀ : 0 ≤ C₀) (hr0 : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hn : 8 + 6 * (R : ℝ) ^ 2 + 2 * (R : ℝ) ≤ (n : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ))
    (hc : ∀ m : ℕ, ‖c z m‖ ≤ C₀ * r ^ m) :
    ‖((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
        ∑ m ∈ Finset.Ico (n / 2) (n + 1),
          c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖ ≤
      3 * C₀ * ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hG_bound : ‖(n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)‖ ≤
      3 * ((n + 1 : ℕ) : ℝ) ^ (R + 1) := by
    have hrel := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le (Nat.cast_nonneg R) hn
      (by rw [norm_one]; exact_mod_cast hR1 : ‖(1 : ℂ)‖ ≤ (R : ℝ))
      (by rwa [norm_neg] : ‖-z‖ ≤ (R : ℝ))
    have hrel_le2 :
        ‖Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) + (-z)) /
            ((n : ℂ) ^ ((1 : ℂ) - (-z))) - 1‖ ≤ 2 :=
      hrel.trans ((div_le_iff₀ hn_pos).mpr (by linarith))
    have hdiv_le3 :
        ‖Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) - z) /
            ((n : ℂ) ^ ((1 : ℂ) - (-z)))‖ ≤ 3 := by
      have htri := norm_sub_norm_le
        (Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) + (-z)) /
          ((n : ℂ) ^ ((1 : ℂ) - (-z)))) 1
      rw [norm_one] at htri
      rw [sub_eq_add_neg (n : ℂ) z]
      linarith
    have hcpow_ne : (n : ℂ) ^ ((1 : ℂ) - (-z)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by
        intro h0; rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos))]
      exact Complex.exp_ne_zero _
    have hnorm_cpow : ‖(n : ℂ) ^ ((1 : ℂ) - (-z))‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (R + 1) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        sub_neg_eq_add, Complex.add_re, Complex.one_re]
      have hre : 1 + z.re ≤ ((R + 1 : ℕ) : ℝ) := by
        have := (Complex.re_le_norm z).trans hz; push_cast; linarith
      calc
        (n : ℝ) ^ (1 + z.re) ≤ (n : ℝ) ^ ((R + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 hre
        _ = (n : ℝ) ^ (R + 1) := Real.rpow_natCast _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (R + 1) := pow_le_pow_left₀ hn_pos.le (by push_cast; linarith) _
    have hmul : Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) - z) =
        (Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) - z) /
          ((n : ℂ) ^ ((1 : ℂ) - (-z)))) * (n : ℂ) ^ ((1 : ℂ) - (-z)) :=
      (div_mul_cancel₀ _ hcpow_ne).symm
    rw [← Complex.Gamma_nat_eq_factorial n, hmul, norm_mul]
    exact mul_le_mul hdiv_le3 hnorm_cpow (norm_nonneg _) (by positivity)
  have hsum_bound :
      ‖∑ m ∈ Finset.Ico (n / 2) (n + 1),
          c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖ ≤
        C₀ * ((n + 1 : ℕ) : ℝ) ^ (R + 1) * r ^ (n / 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Ico (n / 2) (n + 1),
        ‖c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖ ≤
          C₀ * r ^ (n / 2) * ((n + 1 : ℕ) : ℝ) ^ R := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      rw [norm_mul]
      have hcm : ‖c z m‖ ≤ C₀ * r ^ (n / 2) :=
        (hc m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hm.1) hC₀)
      have hp : ‖(ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)‖ ≤
          ((n + 1 : ℕ) : ℝ) ^ R :=
        (norm_ascPochhammer_eval_neg_div_factorial_le hz (n - m)).trans <|
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n - m + 1 ≤ n + 1)) R
      exact mul_le_mul hcm hp (norm_nonneg _) (by positivity)
    have hcard : ((Finset.Ico (n / 2) (n + 1)).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (Nat.sub_le (n + 1) (n / 2))
    calc
      ∑ m ∈ Finset.Ico (n / 2) (n + 1),
          ‖c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖
        ≤ ((Finset.Ico (n / 2) (n + 1)).card : ℝ) *
            (C₀ * r ^ (n / 2) * ((n + 1 : ℕ) : ℝ) ^ R) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ ((n + 1 : ℕ) : ℝ) * (C₀ * r ^ (n / 2) * ((n + 1 : ℕ) : ℝ) ^ R) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C₀ * ((n + 1 : ℕ) : ℝ) ^ (R + 1) * r ^ (n / 2) := by rw [pow_succ']; ring
  rw [norm_mul]
  calc
    ‖(n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)‖ *
        ‖∑ m ∈ Finset.Ico (n / 2) (n + 1),
            c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖
      ≤ (3 * ((n + 1 : ℕ) : ℝ) ^ (R + 1)) *
          (C₀ * ((n + 1 : ℕ) : ℝ) ^ (R + 1) * r ^ (n / 2)) :=
        mul_le_mul hG_bound hsum_bound (norm_nonneg _) (by positivity)
    _ = 3 * C₀ * ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2) := by
        rw [show 2 * R + 2 = (R + 1) + (R + 1) by omega, pow_add]; ring

private lemma norm_sub_sum_range_le_geom {f : ℕ → ℂ} {S : ℂ} (hS : HasSum f S)
    {C₀ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ m : ℕ, ‖f m‖ ≤ C₀ * r ^ m) (M : ℕ) :
    ‖S - ∑ m ∈ Finset.range M, f m‖ ≤ C₀ * r ^ M / (1 - r) := by
  have hshift : HasSum (fun k : ℕ ↦ f (k + M)) (S - ∑ m ∈ Finset.range M, f m) :=
    (hasSum_nat_add_iff' M).mpr hS
  have hgeom : HasSum (fun k : ℕ ↦ C₀ * r ^ M * r ^ k) (C₀ * r ^ M / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C₀ * r ^ M)
  have hle : ∀ k : ℕ, ‖f (k + M)‖ ≤ C₀ * r ^ M * r ^ k := fun k ↦
    (hf (k + M)).trans_eq (by rw [pow_add]; ring)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖f (k + M)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc
    ‖S - ∑ m ∈ Finset.range M, f m‖ = ‖∑' k : ℕ, f (k + M)‖ := by rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖f (k + M)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, C₀ * r ^ M * r ^ k := hnorm_sum.tsum_le_tsum hle hgeom.summable
    _ = C₀ * r ^ M / (1 - r) := hgeom.tsum_eq

private lemma sum_Ico_geom_le {C₀ r : ℝ} (hC₀ : 0 ≤ C₀) (hr0 : 0 ≤ r) (hr1 : r < 1) (M K : ℕ) :
    ∑ m ∈ Finset.Ico M K, C₀ * r ^ m ≤ C₀ * r ^ M / (1 - r) := by
  rcases le_or_gt M K with hMK | hKM
  · have hgeom : HasSum (fun k : ℕ ↦ C₀ * r ^ M * r ^ k) (C₀ * r ^ M / (1 - r)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C₀ * r ^ M)
    have hrew : ∑ m ∈ Finset.Ico M K, C₀ * r ^ m =
        ∑ k ∈ Finset.range (K - M), C₀ * r ^ M * r ^ k := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
    rw [hrew, ← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum (Finset.range (K - M)) (fun _ _ ↦ by positivity)
  · rw [Finset.Ico_eq_empty_of_le hKM.le, Finset.sum_empty]
    exact div_nonneg (by positivity) (sub_pos.mpr hr1).le

private lemma mehlerHeine_conv_split {c : ℂ → ℕ → ℂ} {S : ℂ → ℂ} {R n M_cut : ℕ}
    (hn4 : 4 * R + 4 ≤ n) (hM : M_cut ≤ n / 2) {z : ℂ} (hzn : ‖z‖ ≤ (R : ℝ)) :
    let W : ℕ → ℂ := fun m ↦
      (n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)
    ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
        ∑ m ∈ Finset.range (n + 1),
          c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)) -
      S z / Complex.Gamma (-z) =
    (1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.range M_cut, c z m * (W m - 1)) +
    ((1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m) -
      (1 / Complex.Gamma (-z)) * (S z - ∑ m ∈ Finset.range M_cut, c z m)) +
    ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
      ∑ m ∈ Finset.Ico (n / 2) (n + 1),
        c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)) := by
  intro W
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 ≤ n + 1), mul_add]
  have hhead :
      ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
          ∑ m ∈ Finset.range (n / 2),
            c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)) =
        (1 / Complex.Gamma (-z)) * ∑ m ∈ Finset.range (n / 2), c z m * W m := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hterm := head_term_eq_one_div_Gamma_mul_prod hn4 (Finset.mem_range.mp hm) hzn
    calc
      ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
          (c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)))
        = c z m * (((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
            ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))) := by ring
      _ = c z m * ((1 / Complex.Gamma (-z)) * W m) := by rw [hterm]
      _ = (1 / Complex.Gamma (-z)) * (c z m * W m) := by ring
  rw [hhead, ← Finset.sum_range_add_sum_Ico _ hM,
    show ∑ m ∈ Finset.range M_cut, c z m * (W m - 1) =
      (∑ m ∈ Finset.range M_cut, c z m * W m) - ∑ m ∈ Finset.range M_cut, c z m by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- **General locally uniform Mehler--Heine convolution limit**: on any compact set `K ⊆ ℂ`, if a
family of coefficient sequences `c z m` satisfies a uniform geometric bound `‖c z m‖ ≤ C₀ * q ^ m`
(`0 ≤ q < 1`) and `HasSum (c z) (S z)` for all `z ∈ K`, then the reciprocal-Gamma-normalised
rising-factorial convolution converges uniformly on `K` to `S z / Γ(-z)`. -/
theorem tendstoUniformlyOn_mehlerHeine_conv
    {c : ℂ → ℕ → ℂ} {S : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    {q C₀ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC₀ : 0 ≤ C₀)
    (hc_bound : ∀ z ∈ K, ∀ m : ℕ, ‖c z m‖ ≤ C₀ * q ^ m)
    (hc_sum : ∀ z ∈ K, HasSum (c z) (S z)) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        ((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
          ∑ m ∈ Finset.range (n + 1),
            c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)))
      (fun z ↦ S z / Complex.Gamma (-z))
      atTop K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℕ := max 1 ⌈R₀⌉₊
  have hR1 : 1 ≤ R := le_max_left _ _
  have hKR : ∀ z ∈ K, ‖z‖ ≤ (R : ℝ) := fun z hz ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz : ‖z‖ ≤ R₀).trans
      ((Nat.le_ceil R₀).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hG_cont : Continuous (fun z : ℂ ↦ (Complex.Gamma (-z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp continuous_neg
  obtain ⟨B_G₀, hB_G₀⟩ := (hK.image hG_cont).isBounded.subset_closedBall (0 : ℂ)
  set B_G : ℝ := max 1 B_G₀
  have hB_G_pos : 0 < B_G := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKG : ∀ z ∈ K, ‖(Complex.Gamma (-z))⁻¹‖ ≤ B_G := fun z hz ↦ by
    have hmem : (Complex.Gamma (-z))⁻¹ ∈ Metric.closedBall (0 : ℂ) B_G₀ := hB_G₀ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right _ _)
  set r : ℝ := max q (1 / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hq1 (by norm_num)
  have hc_r : ∀ z ∈ K, ∀ m : ℕ, ‖c z m‖ ≤ C₀ * r ^ m := fun z hz m ↦
    (hc_bound z hz m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 (le_max_left _ _) m) hC₀)
  set B_W : ℝ := Real.exp (2 * ((R : ℝ) + 1))
  have hBW_pos : 0 < B_W := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hgeom_zero :
      Tendsto (fun M : ℕ ↦ B_G * (B_W + 1) * (C₀ * r ^ M / (1 - r))) atTop (𝓝 0) := by
    simpa [mul_zero, zero_div] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C₀).div_const
        (1 - r)).const_mul (B_G * (B_W + 1))
  obtain ⟨M_cut, hM_cut⟩ :=
    (hgeom_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  set δ : ℝ := ε / (3 * (M_cut + 1 : ℝ) * (B_G * (C₀ + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hfin_ev : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range M_cut, ∀ z ∈ K,
      ‖(n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z) - 1‖ < δ := by
    rw [Filter.eventually_all_finset]
    intro m _
    exact ((Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_descFactorial_div_prod m hK)) δ hδ_pos).mono
      fun n hn z hz ↦ by simpa [dist_eq_norm, norm_sub_rev] using hn z hz
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      3 * C₀ * ((n + 1 : ℕ) : ℝ) ^ (2 * R + 2) * r ^ (n / 2) < ε / 3 :=
    (tendsto_tail_bound R hC₀ hr0 hr1).eventually (gt_mem_nhds (by positivity))
  obtain ⟨N_asymp, hN_asymp⟩ := exists_nat_ge (8 + 6 * (R : ℝ) ^ 2 + 2 * (R : ℝ))
  filter_upwards [hfin_ev, htail_ev, eventually_ge_atTop (4 * R + 4),
    eventually_ge_atTop (2 * M_cut + 2), eventually_ge_atTop N_asymp] with
      n hfin htail hn4 hnM hnA z hz
  have hzn : ‖z‖ ≤ (R : ℝ) := hKR z hz
  have hGn : ‖(Complex.Gamma (-z))⁻¹‖ ≤ B_G := hKG z hz
  have hM_le_half : M_cut ≤ n / 2 := by omega
  set W : ℕ → ℂ := fun m ↦
    (n.descFactorial m : ℂ) / ∏ j ∈ Finset.range m, ((n : ℂ) - 1 - (j : ℂ) - z)
  have hpart1 :
      ‖(1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.range M_cut, c z m * (W m - 1))‖ < ε / 3 := by
    rw [norm_mul, one_div]
    have hsum1 : ‖∑ m ∈ Finset.range M_cut, c z m * (W m - 1)‖ ≤
        (M_cut : ℝ) * ((C₀ + 1) * δ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ m ∈ Finset.range M_cut, ‖c z m * (W m - 1)‖
          ≤ ∑ _m ∈ Finset.range M_cut, ((C₀ + 1) * δ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [norm_mul]
            have hcm : ‖c z m‖ ≤ C₀ + 1 := by
              have h1 := hc_r z hz m
              have hrpow : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
              nlinarith
            exact mul_le_mul hcm (hfin m hm z hz).le (norm_nonneg _) (by positivity)
        _ = (M_cut : ℝ) * ((C₀ + 1) * δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle := mul_le_mul hGn hsum1 (norm_nonneg _) hB_G_pos.le
    refine lt_of_le_of_lt hle ?_
    have hprod_lt : B_G * ((M_cut : ℝ) * ((C₀ + 1) * δ)) <
        B_G * (((M_cut : ℝ) + 1) * ((C₀ + 1) * δ)) := by
      have hpos : 0 < B_G * ((C₀ + 1) * δ) := by positivity
      nlinarith
    refine hprod_lt.trans_eq ?_
    simp only [δ]
    field_simp [hB_G_pos.ne', (by positivity : (M_cut : ℝ) + 1 ≠ 0), (by positivity : C₀ + 1 ≠ 0)]
  have hpart2 :
      ‖(1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m) -
        (1 / Complex.Gamma (-z)) * (S z - ∑ m ∈ Finset.range M_cut, c z m)‖ < ε / 3 := by
    have ha :
        ‖(1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m)‖ ≤
          B_G * B_W * (C₀ * r ^ M_cut / (1 - r)) := by
      rw [norm_mul, one_div]
      have hsum : ‖∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m‖ ≤
          B_W * (C₀ * r ^ M_cut / (1 - r)) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ m ∈ Finset.Ico M_cut (n / 2), ‖c z m * W m‖
            ≤ ∑ m ∈ Finset.Ico M_cut (n / 2), (C₀ * r ^ m) * B_W := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hc_r z hz m)
                (norm_descFactorial_div_prod_le hn4 (Finset.mem_Ico.mp hm).2 hzn)
                (norm_nonneg _) (by positivity)
          _ = B_W * ∑ m ∈ Finset.Ico M_cut (n / 2), C₀ * r ^ m := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ ≤ B_W * (C₀ * r ^ M_cut / (1 - r)) :=
              mul_le_mul_of_nonneg_left (sum_Ico_geom_le hC₀ hr0.le hr1 M_cut (n / 2)) hBW_pos.le
      exact (mul_le_mul hGn hsum (norm_nonneg _) hB_G_pos.le).trans_eq (by ring)
    have hb :
        ‖(1 / Complex.Gamma (-z)) * (S z - ∑ m ∈ Finset.range M_cut, c z m)‖ ≤
          B_G * (C₀ * r ^ M_cut / (1 - r)) := by
      rw [norm_mul, one_div]
      exact mul_le_mul hGn (norm_sub_sum_range_le_geom (hc_sum z hz) hr0.le hr1 (hc_r z hz) M_cut)
        (norm_nonneg _) hB_G_pos.le
    calc
      ‖_‖ ≤ B_G * B_W * (C₀ * r ^ M_cut / (1 - r)) + B_G * (C₀ * r ^ M_cut / (1 - r)) :=
        (norm_sub_le _ _).trans (add_le_add ha hb)
      _ = B_G * (B_W + 1) * (C₀ * r ^ M_cut / (1 - r)) := by ring
      _ < ε / 3 := hM_cut
  have hpart3 :
      ‖((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
        ∑ m ∈ Finset.Ico (n / 2) (n + 1),
          c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ))‖ < ε / 3 :=
    lt_of_le_of_lt
      (norm_tail_sum_le hR1 hC₀ hr0 hr1 (hN_asymp.trans (Nat.cast_le.mpr hnA)) hzn (hc_r z hz))
      htail
  rw [dist_eq_norm, norm_sub_rev, mehlerHeine_conv_split hn4 hM_le_half hzn]
  have htri1 := norm_add_le
    ((1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.range M_cut, c z m * (W m - 1)) +
      ((1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m) -
        (1 / Complex.Gamma (-z)) * (S z - ∑ m ∈ Finset.range M_cut, c z m)))
    (((n.factorial : ℂ) / Complex.Gamma ((n : ℂ) - z)) *
      ∑ m ∈ Finset.Ico (n / 2) (n + 1),
        c z m * ((ascPochhammer ℂ (n - m)).eval (-z) / ((n - m).factorial : ℂ)))
  have htri2 := norm_add_le
    ((1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.range M_cut, c z m * (W m - 1)))
    ((1 / Complex.Gamma (-z)) * (∑ m ∈ Finset.Ico M_cut (n / 2), c z m * W m) -
      (1 / Complex.Gamma (-z)) * (S z - ∑ m ∈ Finset.range M_cut, c z m))
  linarith

/-! ### Classical Mehler--Heine Type Formulas (Proposition 2.3) -/

/-- **Classical Mehler--Heine formula for monic Charlier polynomials**:
locally uniformly in `z ∈ ℂ`, `θ_n(z) C_n^μ(z) → φ_C(z) = e^μ / Γ(-z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier (μ : ℝ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) n z * (monicCharlier (μ : ℂ) n).eval z)
      (charlierPhi μ) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  have hconv := tendstoUniformlyOn_mehlerHeine_conv
    (c := fun (_ : ℂ) (m : ℕ) ↦ ((μ : ℂ) ^ m / (m.factorial : ℂ)))
    (S := fun _ ↦ Complex.exp (μ : ℂ)) hK
    (q := 1 / 2) (C₀ := Real.exp (2 * |μ|)) (by norm_num) (by norm_num) (Real.exp_pos _).le
    (fun _ _ m ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have h1 : |μ| ^ m / (m.factorial : ℝ) ≤
          (2 * |μ|) ^ m / (m.factorial : ℝ) * (1 / 2 : ℝ) ^ m := by
        rw [mul_pow, one_div, inv_pow]
        have hpow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        exact le_of_eq (by field_simp [hpow, hmf])
      have hexp : (2 * |μ|) ^ m / (m.factorial : ℝ) ≤ Real.exp (2 * |μ|) :=
        Real.pow_div_factorial_le_exp (2 * |μ|) (by positivity) m
      calc |μ| ^ m / (m.factorial : ℝ)
          ≤ (2 * |μ|) ^ m / (m.factorial : ℝ) * (1 / 2 : ℝ) ^ m := h1
        _ ≤ Real.exp (2 * |μ|) * (1 / 2 : ℝ) ^ m := by gcongr)
    (fun _ _ ↦ by
      simpa [← Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (μ : ℂ))
  refine (hconv.congr (Filter.Eventually.of_forall fun n z _ ↦ ?_)).congr_right
    fun z _ ↦ (charlierPhi_eq_exp_div_Gamma μ z).symm
  dsimp only
  rw [mehlerHeineTheta_def, ← eval_monicCharlier_convolution (μ : ℂ) z n]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hnf]

/-- **Classical Mehler--Heine formula for monic Meixner polynomials**:
for `0 < μ < 1` and `γ : ℝ`, locally uniformly in `z ∈ ℂ`,
`θ_n(z) M_n^{γ,μ}(z) → φ_M(z) = ((1 - μ)^{γ + z} Γ(-z))⁻¹` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z * (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval z)
      (meixnerPhi γ μ) atTop univ := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hμne1 : ((μ : ℂ)) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℕ := max 1 ⌈R₀ + |γ|⌉₊
  have hKR : ∀ z ∈ K, ‖z + (γ : ℂ)‖ ≤ (R : ℝ) := fun z hz ↦ by
    have hz0 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    have htri : ‖z + (γ : ℂ)‖ ≤ R₀ + |γ| :=
      (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    exact htri.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  set q : ℝ := (μ + 1) / 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by simp only [q]; linarith
  have hμ_lt_q : μ < q := by simp only [q]; linarith
  set r_ratio : ℝ := μ / q
  have hr_pos : 0 < r_ratio := div_pos hμ0 (by positivity)
  have hr_lt1 : r_ratio < 1 := (div_lt_one (by positivity)).mpr hμ_lt_q
  have hfin : ∃ M₀ : ℕ, ∀ m ≥ M₀, ((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m ≤ 1 := by
    have ht : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m) atTop (𝓝 0) := by
      have hinv : 1 < r_ratio⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt1
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ R / (r_ratio⁻¹) ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_const_div_const_pow_of_one_lt R hinv).comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun m : ℕ ↦ r_ratio⁻¹ * (((m + 1 : ℕ) : ℝ) ^ R / (r_ratio⁻¹) ^ (m + 1)))
          atTop (𝓝 0) := by simpa using h2.const_mul r_ratio⁻¹
      refine h3.congr fun m ↦ ?_
      rw [pow_succ', inv_pow]; field_simp [hr_pos.ne']
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
    exact ⟨M₀, fun m hm ↦ (hM₀ m hm).le⟩
  obtain ⟨M₀, hM₀⟩ := hfin
  set C₀ : ℝ := (∑ m ∈ Finset.range (M₀ + 1), ((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m) + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  have hconv := tendstoUniformlyOn_mehlerHeine_conv
    (c := fun (z : ℂ) (m : ℕ) ↦
      ((ascPochhammer ℂ m).eval (z + (γ : ℂ)) / (m.factorial : ℂ)) * (μ : ℂ) ^ m)
    (S := fun z ↦ Complex.exp (-(((γ : ℂ) + z) * (Real.log (1 - μ) : ℂ)))) hK
    hq0 hq1 hC₀
    (fun z hz m ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hμ0.le]
      have hpoch : ‖(ascPochhammer ℂ m).eval (z + (γ : ℂ)) / (m.factorial : ℂ)‖ ≤
          ((m + 1 : ℕ) : ℝ) ^ R := by
        have hneg : (ascPochhammer ℂ m).eval (z + (γ : ℂ)) =
            (ascPochhammer ℂ m).eval (-(-(z + (γ : ℂ)))) := by rw [neg_neg]
        rw [hneg]
        refine norm_ascPochhammer_eval_neg_div_factorial_le ?_ m
        rw [norm_neg]; exact hKR z hz
      have hμ_eq : μ ^ m = r_ratio ^ m * q ^ m := by
        simp only [r_ratio]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m (by positivity))]
      have hcoef_le : ((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m ≤ C₀ := by
        by_cases hm : m < M₀ + 1
        · have hmem : ((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m ≤
              ∑ j ∈ Finset.range (M₀ + 1), ((j + 1 : ℕ) : ℝ) ^ R * r_ratio ^ j :=
            Finset.single_le_sum (f := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ R * r_ratio ^ j)
              (fun j _ ↦ by positivity) (Finset.mem_range.mpr hm)
          linarith
        · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (M₀ + 1), ((j + 1 : ℕ) : ℝ) ^ R * r_ratio ^ j :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          exact (hM₀ m (by omega)).trans (by simp only [C₀]; linarith)
      calc
        ‖(ascPochhammer ℂ m).eval (z + (γ : ℂ)) / (m.factorial : ℂ)‖ * μ ^ m
          = ‖(ascPochhammer ℂ m).eval (z + (γ : ℂ)) / (m.factorial : ℂ)‖ *
              (r_ratio ^ m * q ^ m) := by rw [hμ_eq]
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ R * (r_ratio ^ m * q ^ m) :=
            mul_le_mul_of_nonneg_right hpoch (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) ^ R * r_ratio ^ m) * q ^ m := by ring
        _ ≤ C₀ * q ^ m := mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hq0 m))
    (fun z _ ↦ by
      have hbinom := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
        (r := z + (γ : ℂ)) (z := (μ : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hμ0.le]; exact hμ1)
      have hS_eq : 1 / ((1 : ℂ) - (μ : ℂ)) ^ (z + (γ : ℂ)) =
          Complex.exp (-(((γ : ℂ) + z) * (Real.log (1 - μ) : ℂ))) := by
        have hsub : (1 : ℂ) - (μ : ℂ) = ((1 - μ : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, one_div, ← Complex.cpow_neg, one_sub_ofReal_cpow_eq_exp hμ1]
        congr 1; ring
      rw [← hS_eq]
      refine hbinom.congr_fun fun m ↦ ?_
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (z + (γ : ℂ)) m
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
      rw [← hm]; field_simp [hmf])
  refine (hconv.congr (Filter.Eventually.of_forall fun n z _ ↦ ?_)).congr_right
    fun z _ ↦ (meixnerPhi_eq_exp_div_Gamma hμ1 γ z).symm
  dsimp only
  rw [mehlerHeineTheta_def, ← eval_monicMeixner_convolution hμne1 (γ : ℂ) z n]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsub : ((μ - 1 : ℝ) : ℂ) = (μ : ℂ) - 1 := by push_cast; ring
  rw [hsub]
  field_simp [hnf]

end Papers.arxiv_2608_27495
