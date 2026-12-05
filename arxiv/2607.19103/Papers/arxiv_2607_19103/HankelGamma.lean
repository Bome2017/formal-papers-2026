module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19103.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Multivariate Series Convergence, Hankel Reciprocal Gamma Integral, and Sector Bounds

Establishes absolute convergence and coordinatewise entireness of the multivariate Mittag-Leffler
series for $\mathrm{Re}(\alpha_j) > 0$, proves Hankel's reciprocal Gamma contour integral
representation along $\omega(\varepsilon; \eta)$ for $\frac{\pi b}{2} < \eta \le \pi b$, and
derives the angular separation and super-exponential contour integral decay estimates used in the
integral representations and sectorial asymptotics.

## Main declarations

- `Papers.arxiv_2607_19103.summable_norm_multivariateMittagLeffler_term`,
  `Papers.arxiv_2607_19103.hasSum_multivariateMittagLeffler`,
  `Papers.arxiv_2607_19103.differentiable_multivariateMittagLeffler_coord`,
  `Papers.arxiv_2607_19103.analyticOnNhd_multivariateMittagLeffler_coord`: absolute
  summability and coordinatewise entire analyticity of $E_{\alpha_1, \dots, \alpha_n}$.
- `Papers.arxiv_2607_19103.inv_Gamma_eq_hankelLogBranchIntegral`: Hankel's reciprocal Gamma
  integral representation
  $\Gamma(a)^{-1} = (2\pi\mathrm{i}b)^{-1} \int_{\omega(\varepsilon; \eta)}
  \mathrm{e}^{s^{1/b}} s^{\frac{1-a}{b}-1}\,\mathrm{d}s$ for $\frac{\pi b}{2} < \eta \le \pi b$.
- `Papers.arxiv_2607_19103.exists_local_hankelDenom_lb`,
  `Papers.arxiv_2607_19103.outer_sector_denom_lb`,
  `Papers.arxiv_2607_19103.inner_sector_denom_lb`: uniform lower bounds on
  $\|s^{1/b} - z\|$ along the Hankel contour in exterior and interior sectors.
- `Papers.arxiv_2607_19103.integrableOn_hankelPower_ray`,
  `Papers.arxiv_2607_19103.hankelLogPolarIntegral_norm_le`: super-exponential convergence and
  norm bounds for weighted Hankel contour integrals when $\cos(\theta / b) < 0$.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 3: `summable_norm_multivariateMittagLeffler_term`,
    `exists_local_hankelDenom_lb`.
  - Section 4, eqs. `\label{gamma integral representation}` and `\label{1.6}`:
    `inv_Gamma_eq_hankelLogBranchIntegral`, `outer_sector_denom_lb`, `inner_sector_denom_lb`,
    `integrableOn_hankelPower_ray`.
  - Section 5, eq. `\label{5.21}`: `outer_sector_denom_lb`,
    `inner_sector_denom_lb`, `hankelLogPolarIntegral_norm_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Multivariate Series Convergence and Coordinatewise Analyticity -/

private lemma summable_pi_prod_geom {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : Fin n → ℕ ↦ ∏ j : Fin n, q ^ k j := by
  induction n with
  | zero =>
    exact (hasSum_single (0 : Fin 0 → ℕ) fun k hk ↦ (hk (Subsingleton.elim k 0)).elim).summable
  | succ n ih =>
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv fun _ : Fin (n + 1) ↦ ℕ
    rw [← e.summable_iff]
    have hcomp : ((fun k : Fin (n + 1) → ℕ ↦ ∏ j : Fin (n + 1), q ^ k j) ∘ ⇑e) =
        fun p : ℕ × (Fin n → ℕ) ↦ q ^ p.1 * ∏ j : Fin n, q ^ p.2 j := by
      ext ⟨m, k'⟩
      simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    exact Summable.mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1) ih
      (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _)

/-- Uniform Gamma growth bound for multi-index linear combinations $\mu + \sum_{j=1}^n \alpha_j k_j$
when $\mathrm{Re}(\alpha_j) > 0$ for all $j$. -/
theorem summable_prod_pow_div_norm_Gamma {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, 0 < (α j).re) (μ : ℂ) {R : Fin n → ℝ} (hR : ∀ j : Fin n, 0 ≤ R j) :
    Summable fun k : Fin n → ℕ ↦
      (∏ j : Fin n, R j ^ k j) / ‖Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))‖ := by
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · exact (hasSum_single (0 : Fin n → ℕ) fun k hk ↦ (hk (Subsingleton.elim k 0)).elim).summable
  · let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty R
    have hRmax : 0 ≤ Rmax := le_trans (hR hne.some) (Finset.le_sup' R (Finset.mem_univ _))
    let aMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin n ↦ (α j).re)
    have haMin : 0 < aMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hα j
    let aMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖α j‖)
    have haMax : 0 ≤ aMax :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun j : Fin n ↦ ‖α j‖) (Finset.mem_univ hne.some))
    let A : ℝ := aMin / 2
    have hA : 0 < A := half_pos haMin
    have hAaMin : A ≤ aMin := half_le_self haMin.le
    let K : ℝ := (π + 1) * (aMax + ‖μ‖ + 1) + Real.log (2 * Rmax + 2) + 4
    let M₀ : ℕ := Nat.ceil ((max 0 (-μ.re + 1) + Real.exp (K / A) + 2) / A) + 1
    have hev : ∀ k : Fin n → ℕ, M₀ ≤ ∑ j : Fin n, k j →
        (∏ j : Fin n, R j ^ k j) /
          ‖Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))‖ ≤
        ∏ j : Fin n, (1 / 2 : ℝ) ^ k j := by
      intro k hkM
      let M : ℕ := ∑ j : Fin n, k j
      let s : ℂ := μ + ∑ j : Fin n, α j * (k j : ℂ)
      have hM_ge : ((max 0 (-μ.re + 1) + Real.exp (K / A) + 2) / A) ≤ (M : ℝ) := by
        have h1 : (Nat.ceil ((max 0 (-μ.re + 1) + Real.exp (K / A) + 2) / A) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hkM
        exact (Nat.le_ceil _).trans h1
      have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by
        have h1 : (1 : ℕ) ≤ M := le_trans (Nat.le_add_left 1 _) hkM
        exact_mod_cast h1
      have hAM : max 0 (-μ.re + 1) + Real.exp (K / A) + 2 ≤ A * (M : ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hA).mp hM_ge
      have hsum_re : aMin * (M : ℝ) ≤ ∑ j : Fin n, (α j).re * (k j : ℝ) := by
        have h1 : ∑ j : Fin n, aMin * (k j : ℝ) ≤ ∑ j : Fin n, (α j).re * (k j : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact Finset.inf'_le (fun i : Fin n ↦ (α i).re) (Finset.mem_univ j)
        rw [← Finset.mul_sum, ← Nat.cast_sum] at h1
        exact h1
      have hs_re : μ.re + aMin * (M : ℝ) ≤ s.re := by
        dsimp only [s]
        rw [Complex.add_re, Complex.re_sum]
        have hre_term : ∀ j : Fin n, (α j * (k j : ℂ)).re = (α j).re * (k j : ℝ) := by
          intro j; simp [Complex.mul_re]
        simp_rw [hre_term]
        linarith
      have haMin_le : A * (M : ℝ) ≤ aMin * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hAaMin (Nat.cast_nonneg _)
      have haMin_eq : aMin * (M : ℝ) = A * (M : ℝ) + A * (M : ℝ) := by dsimp only [A]; ring
      have hmu_le : -μ.re + 1 ≤ max 0 (-μ.re + 1) := le_max_right _ _
      have hexp_pos : 0 < Real.exp (K / A) := Real.exp_pos _
      have hAM_sub : -μ.re + 3 ≤ A * (M : ℝ) := by linarith
      have hs_re_pos : 0 < s.re := by linarith
      have hre_lin : A * (M : ℝ) ≤ s.re - 1 / 2 := by linarith
      have hs_norm_le : ‖s‖ ≤ (aMax + ‖μ‖ + 1) * (M : ℝ) := by
        have hsum_norm : ∑ j : Fin n, ‖α j‖ * (k j : ℝ) ≤ aMax * (M : ℝ) := by
          have h1 : ∑ j : Fin n, ‖α j‖ * (k j : ℝ) ≤ ∑ j : Fin n, aMax * (k j : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact Finset.le_sup' (fun i : Fin n ↦ ‖α i‖) (Finset.mem_univ j)
          rw [← Finset.mul_sum, ← Nat.cast_sum] at h1
          exact h1
        calc ‖s‖ ≤ ‖μ‖ + ‖∑ j : Fin n, α j * (k j : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖μ‖ + ∑ j : Fin n, ‖α j * (k j : ℂ)‖ := by gcongr; exact norm_sum_le _ _
          _ = ‖μ‖ + ∑ j : Fin n, ‖α j‖ * (k j : ℝ) := by simp
          _ ≤ ‖μ‖ + aMax * (M : ℝ) := by linarith
          _ ≤ (aMax + ‖μ‖ + 1) * (M : ℝ) := by nlinarith [norm_nonneg μ]
      have hs_norm_ge1 : 1 ≤ ‖s‖ := by
        have : 1 ≤ s.re := by linarith [show (0 : ℝ) ≤ A * (M : ℝ) by positivity]
        exact this.trans (Complex.re_le_norm s)
      have hs_log_ge : K / A ≤ Real.log ‖s‖ := by
        have h1 : Real.exp (K / A) ≤ ‖s‖ := by
          have : 0 ≤ max 0 (-μ.re + 1) := le_max_left _ _
          linarith [Complex.re_le_norm s]
        rw [← Real.log_exp (K / A)]
        exact Real.log_le_log (Real.exp_pos _) h1
      have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
      have harg : |s.arg| ≤ π - π / 2 := by
        linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)]
      have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
        (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
      have herr : 2 / ‖s‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
      have him_arg : |s.im * s.arg| ≤ π * ‖s‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (Complex.abs_arg_le_pi _) (Complex.abs_im_le_norm _)
          (abs_nonneg _) Real.pi_nonneg
      have hmain : K * (M : ℝ) ≤ (s.re - 1 / 2) * Real.log ‖s‖ := by
        calc K * (M : ℝ) = (K / A) * (A * (M : ℝ)) := by field_simp [hA.ne']
          _ ≤ Real.log ‖s‖ * (s.re - 1 / 2) :=
              mul_le_mul hs_log_ge hre_lin (by positivity) (Real.log_nonneg hs_norm_ge1)
          _ = (s.re - 1 / 2) * Real.log ‖s‖ := mul_comm _ _
      have hlogG : (M : ℝ) * Real.log (2 * Rmax + 2) ≤ Real.log ‖Complex.Gamma s‖ := by
        have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
          div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
        have hpi1 : (π + 1) * ‖s‖ ≤ ((π + 1) * (aMax + ‖μ‖ + 1)) * (M : ℝ) := by
          calc (π + 1) * ‖s‖ ≤ (π + 1) * ((aMax + ‖μ‖ + 1) * (M : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_norm_le (by positivity)
            _ = ((π + 1) * (aMax + ‖μ‖ + 1)) * (M : ℝ) := (mul_assoc _ _ _).symm
        have hlow := (abs_le.mp hst).1
        have hre_le := Complex.re_le_norm s
        have hpi2 : π * ‖s‖ + s.re ≤ (π + 1) * ‖s‖ := by nlinarith
        dsimp only [K] at hmain
        have hmain' : ((π + 1) * (aMax + ‖μ‖ + 1)) * (M : ℝ) +
            (M : ℝ) * Real.log (2 * Rmax + 2) + 4 * (M : ℝ) ≤
            (s.re - 1 / 2) * Real.log ‖s‖ := by linear_combination hmain
        linarith [(abs_le.mp him_arg).1, (abs_le.mp him_arg).2]
      have hG_pos : 0 < ‖Complex.Gamma s‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_re_pos)
      have hpow_le : (2 * Rmax + 2) ^ M ≤ ‖Complex.Gamma s‖ := by
        rw [← Real.exp_log hG_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod_le : (∏ j : Fin n, R j ^ k j) ≤ Rmax ^ M := by
        calc (∏ j : Fin n, R j ^ k j) ≤ ∏ j : Fin n, Rmax ^ k j :=
              Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hR j) (k j)) fun j _ ↦
                pow_le_pow_left₀ (hR j) (Finset.le_sup' R (Finset.mem_univ j)) (k j)
          _ = Rmax ^ M := by rw [← Finset.prod_pow_eq_pow_sum]
      have hhalf_prod : (1 / 2 : ℝ) ^ M = ∏ j : Fin n, (1 / 2 : ℝ) ^ k j := by
        rw [← Finset.prod_pow_eq_pow_sum]
      calc (∏ j : Fin n, R j ^ k j) / ‖Complex.Gamma s‖
          ≤ Rmax ^ M / (2 * Rmax + 2) ^ M :=
            div_le_div₀ (pow_nonneg hRmax M) hprod_le (by positivity) hpow_le
        _ = (Rmax / (2 * Rmax + 2)) ^ M := (div_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) M
        _ = ∏ j : Fin n, (1 / 2 : ℝ) ^ k j := hhalf_prod
    let bad : Set (Fin n → ℕ) := {k : Fin n → ℕ | ∑ j : Fin n, k j < M₀}
    have hbad_fin : bad.Finite := by
      refine Set.Finite.subset (Set.Finite.pi fun _ : Fin n ↦ Set.finite_lt_nat M₀) ?_
      intro k hk j _
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hk
    classical
    let tailFun : (Fin n → ℕ) → ℝ := fun k ↦
      if M₀ ≤ ∑ j : Fin n, k j then
        (∏ j : Fin n, R j ^ k j) / ‖Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))‖
      else 0
    have htail_sum : Summable tailFun := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        (summable_pi_prod_geom (q := 1 / 2) (by norm_num) (by norm_num))
      · dsimp only [tailFun]
        split_ifs
        · exact div_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j) _) (norm_nonneg _)
        · exact le_rfl
      · dsimp only [tailFun]
        split_ifs with h
        · exact hev k h
        · exact Finset.prod_nonneg fun _ _ ↦ by positivity
    refine (summable_congr_cofinite ?_).mp htail_sum
    refine hbad_fin.subset fun k hk ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hk
    dsimp only [tailFun, bad] at hk ⊢
    split_ifs at hk with hge
    · exact (hk rfl).elim
    · exact not_le.mp hge

/-- Norm-summability of the multivariate Mittag-Leffler series when $\mathrm{Re}(\alpha_j) > 0$
for all $j$. -/
theorem summable_norm_multivariateMittagLeffler_term {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, 0 < (α j).re) (μ : ℂ) (z : Fin n → ℂ) :
    Summable fun k : Fin n → ℕ ↦
      ‖(∏ j : Fin n, z j ^ k j) / Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))‖ := by
  refine (summable_prod_pow_div_norm_Gamma hα μ (fun j ↦ norm_nonneg (z j))).congr fun k ↦ ?_
  rw [norm_div, norm_prod]
  simp only [norm_pow]

/-- The multivariate Mittag-Leffler series sums to `multivariateMittagLeffler α μ z` when
$\mathrm{Re}(\alpha_j) > 0$ for all $j$. -/
theorem hasSum_multivariateMittagLeffler {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, 0 < (α j).re) (μ : ℂ) (z : Fin n → ℂ) :
    HasSum (fun k : Fin n → ℕ ↦
      (∏ j : Fin n, z j ^ k j) / Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ)))
      (multivariateMittagLeffler α μ z) :=
  (summable_norm_multivariateMittagLeffler_term hα μ z).of_norm.hasSum

/-- Coordinatewise complex differentiability of `multivariateMittagLeffler α μ` on $\mathbb{C}$
when $\mathrm{Re}(\alpha_j) > 0$ for all $j$. -/
theorem differentiable_multivariateMittagLeffler_coord {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, 0 < (α j).re) (μ : ℂ) (z : Fin n → ℂ) (l : Fin n) :
    Differentiable ℂ fun w : ℂ ↦ multivariateMittagLeffler α μ (Function.update z l w) := by
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  let Rvec : Fin n → ℝ := Function.update (fun j ↦ ‖z j‖) l R
  have hRvec : ∀ j : Fin n, 0 ≤ Rvec j := by
    intro j
    by_cases hj : j = l
    · subst hj; dsimp only [Rvec, R]; simp only [Function.update_self]; positivity
    · simp [Rvec, hj]
  let c : (Fin n → ℕ) → ℂ := fun k ↦
    (∏ j ∈ Finset.univ.erase l, z j ^ k j) /
      Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))
  let u : (Fin n → ℕ) → ℝ := fun k ↦
    (∏ j : Fin n, Rvec j ^ k j) / ‖Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))‖
  have hu : Summable u := summable_prod_pow_div_norm_Gamma hα μ hRvec
  have hbound : ∀ k : Fin n → ℕ, ∀ w ∈ Metric.ball w₀ 1, ‖c k * w ^ k l‖ ≤ u k := by
    intro k w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hwR : ‖w‖ ≤ R := by
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by congr 1; ring
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖w₀‖ := by linarith
        _ = R := add_comm _ _
    dsimp only [c, u]
    rw [norm_mul, norm_div, norm_prod]
    simp_rw [norm_pow]
    have hprod_split : (∏ j : Fin n, Rvec j ^ k j) =
        (∏ j ∈ Finset.univ.erase l, ‖z j‖ ^ k j) * R ^ k l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
      simp only [Rvec, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod_split, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_
      (norm_nonneg (Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))))
    have hpow_le : ‖w‖ ^ k l ≤ R ^ k l := pow_le_pow_left₀ (norm_nonneg w) hwR (k l)
    exact mul_le_mul_of_nonneg_left hpow_le
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hunif : TendstoUniformlyOn
      (fun (s : Finset (Fin n → ℕ)) (w : ℂ) ↦ ∑ k ∈ s, c k * w ^ k l)
      (fun w : ℂ ↦ ∑' k : Fin n → ℕ, c k * w ^ k l)
      atTop (Metric.ball w₀ 1) :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiffOn : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' k : Fin n → ℕ, c k * w ^ k l) (Metric.ball w₀ 1) :=
    TendstoUniformlyOn.differentiableOn hunif
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun k _ ↦
        ((differentiable_pow (k l)).const_mul (c k)).differentiableOn)
      Metric.isOpen_ball
  have hfun : (fun w : ℂ ↦ multivariateMittagLeffler α μ (Function.update z l w)) =
      fun w : ℂ ↦ ∑' k : Fin n → ℕ, c k * w ^ k l := by
    ext w
    rw [multivariateMittagLeffler_def]
    congr 1; ext k
    dsimp only [c]
    rw [div_mul_eq_mul_div, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      Function.update_self, mul_comm]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  exact (hdiffOn w₀ (Metric.mem_ball_self zero_lt_one)).differentiableAt
    (Metric.ball_mem_nhds w₀ zero_lt_one)

/-- Coordinatewise entire analyticity of `multivariateMittagLeffler α μ` on $\mathbb{C}$ when
$\mathrm{Re}(\alpha_j) > 0$ for all $j$. -/
theorem analyticOnNhd_multivariateMittagLeffler_coord {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, 0 < (α j).re) (μ : ℂ) (z : Fin n → ℂ) (l : Fin n) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ multivariateMittagLeffler α μ (Function.update z l w))
      Set.univ :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (differentiable_multivariateMittagLeffler_coord hα μ z l).differentiableOn

/-! ### Hankel Reciprocal Gamma Representation on $\frac{\pi b}{2} < \eta \le \pi b$ -/

private lemma cos_neg_of_Ioo_pi_div_two_pi {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) :
    Real.cos φ < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)

private lemma tendsto_mul_exp_add_mul_atBot {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + M * u) atTop atBot := by
  have hzero : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ κ + M * (u / Real.exp u)) atTop (𝓝 κ) := by
    simpa using tendsto_const_nhds.add hzero
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hexp]

private lemma integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  have hdom : ∀ᶠ u : ℝ in atTop, Real.exp (κ * Real.exp u + M * u) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_mul_exp_add_mul_atBot hκ (M + 1)).eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a R
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
  exact h1.union h2

/-- Extension of `Complex.inv_Gamma_eq_hankelLogPolarIntegral` to include the endpoint
$\varphi = \pi$. -/
theorem inv_Gamma_eq_hankelLogPolarIntegral_le_pi (a : ℝ) {φ : ℝ}
    (hφ₁ : π / 2 < φ) (hφ₂ : φ ≤ π) (s : ℂ) :
    (Complex.Gamma s)⁻¹ = (2 * (π : ℂ) * I)⁻¹ *
      Complex.hankelLogPolarIntegral a φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)) := by
  rcases hφ₂.eq_or_lt with rfl | hlt
  · let φ₀ : ℝ := 3 * π / 4
    have hφ₀₁ : π / 2 < φ₀ := by dsimp only [φ₀]; linarith [Real.pi_pos]
    have hφ₀₂ : φ₀ < π := by dsimp only [φ₀]; linarith [Real.pi_pos]
    rw [Complex.inv_Gamma_eq_hankelLogPolarIntegral a hφ₀₁ hφ₀₂ s]
    congr 1
    let F : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)
    have hF_diff : Differentiable ℂ F := fun _ ↦ by dsimp only [F]; fun_prop
    have hF_cont : Continuous F := hF_diff.continuous
    have hnormF : ∀ u θ : ℝ, ‖F ((u : ℂ) + (θ : ℂ) * I)‖ =
        Real.exp (Real.exp u * Real.cos θ + (1 - s).re * u - (1 - s).im * θ) := by
      intro u θ
      dsimp only [F]
      rw [Complex.norm_exp, Complex.add_re, Complex.exp_add, Complex.mul_re,
        ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      ring_nf
    have hint_ray : ∀ θ : ℝ, π / 2 < |θ| → |θ| ≤ π →
        IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi a) := by
      intro θ hθ₁ hθ₂
      have hcos_neg : Real.cos θ < 0 := by
        rw [← Real.cos_abs]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith)
      have hdom := (integrableOn_exp_superexp_Ioi hcos_neg (1 - s).re a).const_mul
        (Real.exp (-(1 - s).im * θ))
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [hnormF, ← Real.exp_add]
      exact le_of_eq (congrArg Real.exp (by ring))
    have htrunc : ∀ b : ℝ,
        (∫ u in a..b, F ((u : ℂ) + (φ₀ : ℂ) * I)) - (∫ u in a..b, F ((u : ℂ) - (φ₀ : ℂ) * I)) +
          I * (∫ y in -φ₀..φ₀, F ((a : ℂ) + (y : ℂ) * I)) =
        (∫ u in a..b, F ((u : ℂ) + (π : ℂ) * I)) - (∫ u in a..b, F ((u : ℂ) - (π : ℂ) * I)) +
          I * (∫ y in -π..π, F ((a : ℂ) + (y : ℂ) * I)) -
        I * ((∫ y in -π..-φ₀, F ((b : ℂ) + (y : ℂ) * I)) +
          (∫ y in φ₀..π, F ((b : ℂ) + (y : ℂ) * I))) := by
      intro b
      have hup := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        F ⟨a, φ₀⟩ ⟨b, π⟩ hF_diff.differentiableOn
      have hlo := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        F ⟨a, -π⟩ ⟨b, -φ₀⟩ hF_diff.differentiableOn
      simp only [smul_eq_mul] at hup hlo
      have hneg_eq : ∀ ψ : ℝ, (fun u : ℝ ↦ F ((u : ℂ) + ((-ψ : ℝ) : ℂ) * I)) =
          fun u : ℝ ↦ F ((u : ℂ) - (ψ : ℂ) * I) := fun ψ ↦ by
        ext u; simp [sub_eq_add_neg]
      rw [hneg_eq φ₀, hneg_eq π] at hlo
      have harc_int : ∀ c d : ℝ, IntervalIntegrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * I))
          volume c d := fun c d ↦ (hF_cont.comp (by fun_prop)).intervalIntegrable _ _
      have harc_split : (∫ y in -π..-φ₀, F ((a : ℂ) + (y : ℂ) * I)) +
          (∫ y in -φ₀..φ₀, F ((a : ℂ) + (y : ℂ) * I)) +
          (∫ y in φ₀..π, F ((a : ℂ) + (y : ℂ) * I)) =
          ∫ y in -π..π, F ((a : ℂ) + (y : ℂ) * I) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (harc_int _ _) (harc_int _ _),
          intervalIntegral.integral_add_adjacent_intervals (harc_int _ _) (harc_int _ _)]
      linear_combination hup + hlo + I * harc_split
    have hL : Tendsto (fun b : ℝ ↦
        (∫ u in a..b, F ((u : ℂ) + (φ₀ : ℂ) * I)) - (∫ u in a..b, F ((u : ℂ) - (φ₀ : ℂ) * I)) +
          I * (∫ y in -φ₀..φ₀, F ((a : ℂ) + (y : ℂ) * I)))
        atTop (𝓝 (Complex.hankelLogPolarIntegral a φ₀ F)) := by
      rw [Complex.hankelLogPolarIntegral_def]
      have hi1 := hint_ray φ₀ (by simpa [abs_of_pos (by linarith : 0 < φ₀)] using hφ₀₁)
        (by simpa [abs_of_pos (by linarith : 0 < φ₀)] using hφ₀₂.le)
      have hi2 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ₀ : ℂ) * I)) (Set.Ioi a) := by
        have h := hint_ray (-φ₀) (by simp [abs_of_pos (by linarith : 0 < φ₀), hφ₀₁])
          (by simp [abs_of_pos (by linarith : 0 < φ₀), hφ₀₂.le])
        refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        simp [sub_eq_add_neg]
      exact ((intervalIntegral_tendsto_integral_Ioi a hi1 tendsto_id).sub
        (intervalIntegral_tendsto_integral_Ioi a hi2 tendsto_id)).add tendsto_const_nhds
    have hedge_zero : ∀ c d : ℝ, -π ≤ c → c ≤ d → d ≤ π →
        (∀ y ∈ Set.Icc c d, Real.cos y ≤ Real.cos φ₀) →
        Tendsto (fun b : ℝ ↦ ∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      intro c d hc_pi hcd hd_pi hcos_le
      let M : ℝ := Real.exp (|(1 - s).im| * π)
      have hlim_exp : Tendsto (fun b : ℝ ↦
          (d - c) * (M * Real.exp (Real.cos φ₀ * Real.exp b + (1 - s).re * b))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := d - c)).mul
          ((tendsto_const_nhds (x := M)).mul
            (Real.tendsto_exp_atBot.comp
              (tendsto_mul_exp_add_mul_atBot (cos_neg_of_Ioo_pi_div_two_pi hφ₀₁ hφ₀₂) (1 - s).re)))
      refine squeeze_zero_norm (fun b ↦ ?_) hlim_exp
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := M * Real.exp (Real.cos φ₀ * Real.exp b + (1 - s).re * b))
        (f := fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * I)) (fun y hy ↦ ?_)
      · rwa [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm] at hbd
      · rw [Set.uIoc_of_le hcd] at hy
        rw [hnormF]
        have hy_pi : |y| ≤ π := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have him : -(1 - s).im * y ≤ |(1 - s).im| * π := by
          calc -(1 - s).im * y ≤ |-(1 - s).im * y| := le_abs_self _
            _ = |(1 - s).im| * |y| := by rw [abs_mul, abs_neg]
            _ ≤ |(1 - s).im| * π := mul_le_mul_of_nonneg_left hy_pi (abs_nonneg _)
        dsimp only [M]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by nlinarith [Real.exp_pos b, hcos_le y ⟨hy.1.le, hy.2⟩])
    have htail_hi := hedge_zero φ₀ π (by linarith [Real.pi_pos]) hφ₀₂.le le_rfl fun y hy ↦
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hy.2 hy.1
    have htail_lo := hedge_zero (-π) (-φ₀) le_rfl (by linarith) (by linarith [Real.pi_pos])
      fun y hy ↦ by
        rw [← Real.cos_neg y]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [hy.1])
          (by linarith [hy.2])
    have hR : Tendsto (fun b : ℝ ↦
        (∫ u in a..b, F ((u : ℂ) + (π : ℂ) * I)) - (∫ u in a..b, F ((u : ℂ) - (π : ℂ) * I)) +
          I * (∫ y in -π..π, F ((a : ℂ) + (y : ℂ) * I)) -
        I * ((∫ y in -π..-φ₀, F ((b : ℂ) + (y : ℂ) * I)) +
          (∫ y in φ₀..π, F ((b : ℂ) + (y : ℂ) * I))))
        atTop (𝓝 (Complex.hankelLogPolarIntegral a π F)) := by
      rw [Complex.hankelLogPolarIntegral_def]
      have hi1 := hint_ray π (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
        (by simp [abs_of_pos Real.pi_pos])
      have hi2 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (π : ℂ) * I)) (Set.Ioi a) := by
        have h := hint_ray (-π) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
          (by simp [abs_of_pos Real.pi_pos])
        refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        simp [sub_eq_add_neg]
      have hmain := ((intervalIntegral_tendsto_integral_Ioi a hi1 tendsto_id).sub
        (intervalIntegral_tendsto_integral_Ioi a hi2 tendsto_id)).add
        (tendsto_const_nhds (x := I * ∫ y in -π..π, F ((a : ℂ) + (y : ℂ) * I)))
      simpa using hmain.sub (tendsto_const_nhds.mul (htail_lo.add htail_hi))
    exact tendsto_nhds_unique (hL.congr htrunc) hR
  · exact Complex.inv_Gamma_eq_hankelLogPolarIntegral a hφ₁ hlt s

/-- Linear rescaling of `Complex.hankelLogPolarIntegral` under $w = b \zeta$ for $b > 0$. -/
theorem hankelLogPolarIntegral_comp_mul_ofReal {b : ℝ} (hb : 0 < b) (a φ : ℝ) (F : ℂ → ℂ) :
    Complex.hankelLogPolarIntegral a φ F =
      (b : ℂ) * Complex.hankelLogPolarIntegral (a / b) (φ / b) (fun ζ ↦ F ((b : ℂ) * ζ)) := by
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def]
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hcov_ray : ∀ σ : ℝ,
      (∫ u in Set.Ioi a, F ((u : ℂ) + (σ : ℂ) * I)) =
        (b : ℂ) * ∫ v in Set.Ioi (a / b), F ((b : ℂ) * ((v : ℂ) + ((σ / b : ℝ) : ℂ) * I)) := by
    intro σ
    have hsmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (a / b) hb
    rw [mul_div_cancel₀ _ hb.ne'] at hsmul
    have hmul : (∫ u in Set.Ioi a, F ((u : ℂ) + (σ : ℂ) * I)) =
        b • ∫ v in Set.Ioi (a / b), F (((b * v : ℝ) : ℂ) + (σ : ℂ) * I) := by
      rw [hsmul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    rw [hmul, Complex.real_smul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    congr 1
    push_cast
    field_simp [hbℂ]
  have hpos := hcov_ray φ
  have hneg : (∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * I)) =
      (b : ℂ) * ∫ v in Set.Ioi (a / b), F ((b : ℂ) * ((v : ℂ) - ((φ / b : ℝ) : ℂ) * I)) := by
    have h0 : (∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * I)) =
        ∫ u in Set.Ioi a, F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [h0, hcov_ray (-φ)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp [sub_eq_add_neg, neg_div]
  have harc : (∫ θ in -φ..φ, F ((a : ℂ) + (θ : ℂ) * I)) =
      (b : ℂ) * ∫ ψ in -(φ / b)..(φ / b),
        F ((b : ℂ) * (((a / b : ℝ) : ℂ) + (ψ : ℂ) * I)) := by
    have hsmul := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ F ((a : ℂ) + (θ : ℂ) * I)) hb.ne' (a := -(φ / b)) (b := φ / b)
    rw [mul_neg, mul_div_cancel₀ _ hb.ne'] at hsmul
    have hmul : (∫ θ in -φ..φ, F ((a : ℂ) + (θ : ℂ) * I)) =
        b • ∫ ψ in -(φ / b)..(φ / b), F ((a : ℂ) + ((b * ψ : ℝ) : ℂ) * I) := by
      rw [hsmul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    rw [hmul, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    congr 1
    push_cast
    field_simp [hbℂ]
  rw [hpos, hneg, harc]
  ring

/-- **Hankel's reciprocal Gamma contour integral** along $\omega(\varepsilon; \eta)$ for any
$b > 0$, $\varepsilon > 0$, $\frac{\pi b}{2} < \eta \le \pi b$, and $a \in \mathbb{C}$:
$$\frac{1}{\Gamma(a)} = \frac{1}{2\pi\mathrm{i}b} \int_{\omega(\varepsilon; \eta)}
  \mathrm{e}^{s^{1/b}} s^{\frac{1-a}{b}-1}\,\mathrm{d}s.$$ -/
theorem inv_Gamma_eq_hankelLogBranchIntegral {b ε η : ℝ} (hb : 0 < b)
    (hη₁ : π * b / 2 < η) (hη₂ : η ≤ π * b) (a : ℂ) :
    (Complex.Gamma a)⁻¹ = (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
      hankelLogBranchIntegral ε η
        (fun w ↦ Complex.exp (Complex.exp (w / (b : ℂ)) + ((1 - a) / (b : ℂ) - 1) * w)) := by
  have hφ₁ : π / 2 < η / b := by
    rw [lt_div_iff₀ hb]; linarith
  have hφ₂ : η / b ≤ π := (div_le_iff₀ hb).mpr hη₂
  rw [inv_Gamma_eq_hankelLogPolarIntegral_le_pi (Real.log ε / b) hφ₁ hφ₂ a]
  rw [hankelLogBranchIntegral_def, hankelLogPolarIntegral_comp_mul_ofReal hb (Real.log ε) η]
  have hcongr : Complex.hankelLogPolarIntegral (Real.log ε / b) (η / b)
      (fun ζ ↦ Complex.exp (Complex.exp ((b : ℂ) * ζ / (b : ℂ)) +
        ((1 - a) / (b : ℂ) - 1) * ((b : ℂ) * ζ)) * Complex.exp ((b : ℂ) * ζ)) =
      Complex.hankelLogPolarIntegral (Real.log ε / b) (η / b)
        (fun ζ ↦ Complex.exp (Complex.exp ζ + (1 - a) * ζ)) := by
    have hfun : (fun ζ : ℂ ↦ Complex.exp (Complex.exp ((b : ℂ) * ζ / (b : ℂ)) +
          ((1 - a) / (b : ℂ) - 1) * ((b : ℂ) * ζ)) * Complex.exp ((b : ℂ) * ζ)) =
        fun ζ : ℂ ↦ Complex.exp (Complex.exp ζ + (1 - a) * ζ) := by
      ext ζ
      have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      rw [← Complex.exp_add, mul_div_cancel_left₀ _ hbℂ]
      congr 1
      field_simp [hbℂ]
      ring
    rw [hfun]
  rw [hcongr]
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hscal : ((2 * (π : ℂ) * I)⁻¹ : ℂ) =
      (2 * (π : ℂ) * I * (b : ℂ))⁻¹ * (b : ℂ) := by
    field_simp [hbℂ]
  rw [← mul_assoc ((2 * (π : ℂ) * I * (b : ℂ))⁻¹), ← hscal]

/-! ### Angular Separation Lower Bounds and Super-Exponential Contour Bounds -/

private lemma cos_sub_le_cos_of_abs_ge_of_abs_le {ψ r γ θ : ℝ}
    (hψr : ψ < r) (hr : r ≤ π) (hγ_lo : r ≤ |γ|) (hγ_hi : |γ| ≤ π) (hθ : |θ| ≤ ψ) :
    Real.cos (γ - θ) ≤ Real.cos (r - ψ) := by
  rw [← Real.cos_abs (γ - θ)]
  rcases le_or_gt |γ - θ| π with hle | hgt
  · refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle ?_
    linarith [abs_sub_abs_le_abs_sub γ θ]
  · have hsum : |γ - θ| ≤ π + ψ := (abs_sub γ θ).trans (add_le_add hγ_hi hθ)
    rw [← Real.cos_two_pi_sub |γ - θ|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- Angular separation lower bound on $\|t \mathrm{e}^{\mathrm{i}\theta} - z\|$ when
$|\theta| \le \psi < r \le |\arg z|$ and $t \ge 0$. -/
theorem mul_add_le_norm_exp_mul_I_sub {ψ r t θ : ℝ} {z : ℂ}
    (hψr : ψ < r) (hr : r ≤ π) (ht : 0 ≤ t) (hθ : |θ| ≤ ψ) (hz : r ≤ |z.arg|) :
    ((1 - Real.cos (r - ψ)) / 2) * (‖z‖ + t) ≤ ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ := by
  let c : ℝ := (1 - Real.cos (r - ψ)) / 2
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ = ‖s + (t : ℂ)‖ := by
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith [Real.cos_le_one (r - ψ)]
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith [Real.neg_one_le_cos (r - ψ)]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    have hre_calc : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have hprod : s = ((-‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * I) := by
        dsimp only [s]
        conv_lhs => rw [hz_pol]
        rw [Complex.ofReal_neg, neg_mul, mul_assoc, ← Complex.exp_add]
        push_cast; ring_nf
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [hre_calc, hnorm_s]
    have hcos := cos_sub_le_cos_of_abs_ge_of_abs_le hψr hr hz (Complex.abs_arg_le_pi z) hθ
    have h2c : 2 * c - 1 = -Real.cos (r - ψ) := by dsimp only [c]; ring
    rw [h2c]
    nlinarith [norm_nonneg z]
  rw [hnorm_eq, ← hnorm_s]
  exact Complex.mul_norm_add_le_norm_add_ofReal hc0 hc1 ht hs_re

/-- Lower bound on $\|\mathrm{e}^{w / b} - z\|$ for $\mathrm{Re}(w) \ge \log \varepsilon$,
$|\mathrm{Im}(w)| \le \eta$, and $r \le |\arg z|$ with $\eta / b < r \le \pi$. -/
theorem norm_exp_div_sub_ge_of_abs_arg_ge {b ε η r : ℝ} {z w : ℂ}
    (hb : 0 < b) (hε : 0 < ε) (hηr : η / b < r) (hr : r ≤ π) (hz : r ≤ |z.arg|)
    (hw_re : Real.log ε ≤ w.re) (hw_im : |w.im| ≤ η) :
    ((1 - Real.cos (r - η / b)) / 2) * (‖z‖ + rescaledRadius ε b) ≤
      ‖Complex.exp (w / (b : ℂ)) - z‖ := by
  have hexp : Complex.exp (w / (b : ℂ)) =
      ((Real.exp (w.re / b) : ℝ) : ℂ) * Complex.exp (((w.im / b : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp [Complex.div_ofReal_re]
    · simp [Complex.div_ofReal_im]
  rw [hexp]
  have hθ : |w.im / b| ≤ η / b := by
    rw [abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right hw_im hb.le
  have hbd := mul_add_le_norm_exp_mul_I_sub hηr hr (Real.exp_pos (w.re / b)).le hθ hz
  have hexp_ge : rescaledRadius ε b ≤ Real.exp (w.re / b) := by
    rw [rescaledRadius_def, Real.rpow_def_of_pos hε]
    exact Real.exp_le_exp.mpr (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hw_re hb.le)
  have hc_nn : 0 ≤ (1 - Real.cos (r - η / b)) / 2 := by
    linarith [Real.cos_le_one (r - η / b)]
  calc ((1 - Real.cos (r - η / b)) / 2) * (‖z‖ + rescaledRadius ε b)
      ≤ ((1 - Real.cos (r - η / b)) / 2) * (‖z‖ + Real.exp (w.re / b)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ ≤ _ := hbd

/-- Local uniform lower bound on $\|\mathrm{e}^{w / b} - z\|$ for $z$ in a neighborhood of any
$z_0 \in \Omega^{(-)}(\varepsilon^{1/b}; \eta / b)$ and $w$ on the Hankel contour
$H(\log \varepsilon, \eta)$. -/
theorem exists_local_hankelDenom_lb {b ε η : ℝ} (hb : 0 < b) (hε : 0 < ε) (hη₀ : 0 < η)
    {z₀ : ℂ} (hz₀ : z₀ ∈ hankelLeftRegion (rescaledRadius ε b) (rescaledAngle η b)) :
    ∃ δ > 0, ∃ m > 0, ∀ z ∈ Metric.ball z₀ δ, ∀ w : ℂ,
      Real.log ε ≤ w.re → |w.im| ≤ η → m ≤ ‖Complex.exp (w / (b : ℂ)) - z‖ := by
  rw [mem_hankelLeftRegion_iff, rescaledAngle_def] at hz₀
  rcases hz₀ with hball | hsec
  · let δ : ℝ := (rescaledRadius ε b - ‖z₀‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    refine ⟨δ, hδ, δ, hδ, fun z hz w hw_re _ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + δ := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by congr 1; ring
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ δ + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + δ := add_comm _ _
    have hexp_n : ‖Complex.exp (w / (b : ℂ))‖ = Real.exp (w.re / b) := by
      rw [Complex.norm_exp, Complex.div_ofReal_re]
    have hexp_ge : rescaledRadius ε b ≤ Real.exp (w.re / b) := by
      rw [rescaledRadius_def, Real.rpow_def_of_pos hε]
      exact Real.exp_le_exp.mpr (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hw_re hb.le)
    have hrev := norm_sub_norm_le (Complex.exp (w / (b : ℂ))) z
    dsimp only [δ] at hzn ⊢
    linarith [hexp_n ▸ hrev]
  · let r' : ℝ := (η / b + |z₀.arg|) / 2
    have hψ : 0 < η / b := div_pos hη₀ hb
    have hr'_lo : η / b < r' := by dsimp only [r']; linarith
    have hr'_hi : r' < |z₀.arg| := by dsimp only [r']; linarith
    have hr'_pi : r' < π := lt_of_lt_of_le hr'_hi (Complex.abs_arg_le_pi z₀)
    have hopen : IsOpen {z : ℂ | r' < |z.arg|} := by
      have heq : {z : ℂ | r' < |z.arg|} = hankelLeftRegion 0 r' := by
        ext z; simp [mem_hankelLeftRegion_iff, not_lt.mpr (norm_nonneg z)]
      rw [heq]
      exact isOpen_hankelLeftRegion 0 (lt_trans hψ hr'_lo) hr'_pi.le
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen z₀ hr'_hi
    have hcos_lt : Real.cos (r' - η / b) < 1 := by
      have hpos : 0 < r' - η / b := sub_pos.mpr hr'_lo
      have hlt : r' - η / b < π := by linarith
      calc Real.cos (r' - η / b) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
        _ = 1 := Real.cos_zero
    let m : ℝ := ((1 - Real.cos (r' - η / b)) / 2) * rescaledRadius ε b
    have hm : 0 < m := mul_pos (by linarith) (rescaledRadius_pos hε b)
    refine ⟨δ, hδ, m, hm, fun z hz w hw_re hw_im ↦ ?_⟩
    have hbd := norm_exp_div_sub_ge_of_abs_arg_ge hb hε hr'_lo hr'_pi.le (hsub hz).le hw_re hw_im
    have hc_nn : 0 ≤ (1 - Real.cos (r' - η / b)) / 2 := by
      linarith [Real.cos_le_one (r' - η / b)]
    exact le_trans (by dsimp only [m]; nlinarith [norm_nonneg z]) hbd

/-- Outer-sector lower bound (eq. `(4.6)` / `(5.21)`): when $\theta < \tau$ and
$\tau / b \le |\arg z| \le \pi$, $\|\mathrm{e}^{w / b} - z\| \ge
\frac{1 - \cos((\tau - \theta)/b)}{2} \|z\|$ for all $w$ with $\mathrm{Re}(w) \ge 0$ and
$|\mathrm{Im}(w)| \le \theta$. -/
theorem outer_sector_denom_lb {b θ τ : ℝ} (hb : 0 < b) (hθτ : θ < τ)
    {z w : ℂ} (hz : τ / b ≤ |z.arg|) (hw_re : 0 ≤ w.re) (hw_im : |w.im| ≤ θ) :
    ((1 - Real.cos ((τ - θ) / b)) / 2) * ‖z‖ ≤ ‖Complex.exp (w / (b : ℂ)) - z‖ := by
  have hr_pi : τ / b ≤ π := hz.trans (Complex.abs_arg_le_pi z)
  have hθr : θ / b < τ / b := div_lt_div_of_pos_right hθτ hb
  have hbd := norm_exp_div_sub_ge_of_abs_arg_ge hb zero_lt_one hθr hr_pi hz
    (by simpa using hw_re) hw_im
  rw [show τ / b - θ / b = (τ - θ) / b by ring, rescaledRadius_def, Real.one_rpow] at hbd
  have hc_nn : 0 ≤ (1 - Real.cos ((τ - θ) / b)) / 2 := by
    linarith [Real.cos_le_one ((τ - θ) / b)]
  nlinarith [norm_nonneg z]

/-- Inner-sector lower bound (eq. `(4.6)` / `(5.21)`): when $0 < \tau < \theta \le \pi b$ and
$|\arg z| \le \tau / b$ with $\|z\| \ge 2$, $\|\mathrm{e}^{w / b} - z\| \ge c \|z\|$ for all $w$
lying on the Hankel contour $H(0, \theta)$ (i.e. $w = u \pm \mathrm{i}\theta$ with $u \ge 0$, or
$w = \mathrm{i}\psi$ with $|\psi| \le \theta$). -/
theorem inner_sector_denom_lb {b τ θ : ℝ} (hb : 0 < b) (hτθ : τ < θ)
    (hθb : θ ≤ π * b) {z w : ℂ} (hz_arg : |z.arg| ≤ τ / b) (hz_norm : 2 ≤ ‖z‖)
    (hw : (0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) :
    min ((1 - Real.cos ((θ - τ) / b)) / 2) (1 / 2) * ‖z‖ ≤
      ‖Complex.exp (w / (b : ℂ)) - z‖ := by
  rcases hw with ⟨hw_re, hw_im⟩ | ⟨hw_re, _⟩
  · have hr_pi : θ / b ≤ π := (div_le_iff₀ hb).mpr hθb
    have hψr : τ / b < θ / b := div_lt_div_of_pos_right hτθ hb
    let hexp_w : ℂ := Complex.exp (w / (b : ℂ))
    have hexp_eq : hexp_w =
        ((Real.exp (w.re / b) : ℝ) : ℂ) * Complex.exp (((w.im / b : ℝ) : ℂ) * I) := by
      dsimp only [hexp_w]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    let c : ℝ := (1 - Real.cos ((θ - τ) / b)) / 2
    let s : ℂ := -z * Complex.exp (-((w.im / b : ℝ) : ℂ) * I)
    have hnorm_s : ‖s‖ = ‖z‖ := by
      dsimp only [s]
      rw [norm_mul, norm_neg, show -((w.im / b : ℝ) : ℂ) * I = ((-(w.im / b) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_eq : ‖hexp_w - z‖ = ‖s + ((Real.exp (w.re / b) : ℝ) : ℂ)‖ := by
      rw [hexp_eq]
      have hfac : ((Real.exp (w.re / b) : ℝ) : ℂ) * Complex.exp (((w.im / b : ℝ) : ℂ) * I) - z =
          Complex.exp (((w.im / b : ℝ) : ℂ) * I) * (s + ((Real.exp (w.re / b) : ℝ) : ℂ)) := by
        dsimp only [s]
        have hmul : Complex.exp (((w.im / b : ℝ) : ℂ) * I) *
            Complex.exp (-((w.im / b : ℝ) : ℂ) * I) = 1 := by
          rw [← Complex.exp_add]; simp
        calc ((Real.exp (w.re / b) : ℝ) : ℂ) * Complex.exp (((w.im / b : ℝ) : ℂ) * I) - z
            = ((Real.exp (w.re / b) : ℝ) : ℂ) * Complex.exp (((w.im / b : ℝ) : ℂ) * I) -
                z * (Complex.exp (((w.im / b : ℝ) : ℂ) * I) *
                  Complex.exp (-((w.im / b : ℝ) : ℂ) * I)) := by rw [hmul, mul_one]
          _ = Complex.exp (((w.im / b : ℝ) : ℂ) * I) *
                (s + ((Real.exp (w.re / b) : ℝ) : ℂ)) := by ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith [Real.cos_le_one ((θ - τ) / b)]
    have hc1 : c ≤ 1 := by dsimp only [c]; linarith [Real.neg_one_le_cos ((θ - τ) / b)]
    have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
      have hre_calc : s.re = -‖z‖ * Real.cos (w.im / b - z.arg) := by
        have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hprod : s = ((-‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg - w.im / b : ℝ) : ℂ) * I) := by
          dsimp only [s]
          conv_lhs => rw [hz_pol]
          rw [Complex.ofReal_neg, neg_mul, mul_assoc, ← Complex.exp_add]
          push_cast; ring_nf
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, Real.cos_sub, Real.cos_sub]
        ring
      rw [hre_calc, hnorm_s]
      have habs_im : |w.im / b| = θ / b := by
        rw [abs_div, abs_of_pos hb, hw_im]
      have hcos := cos_sub_le_cos_of_abs_ge_of_abs_le hψr hr_pi (le_of_eq habs_im.symm)
        (habs_im ▸ hr_pi) hz_arg
      have h2c : 2 * c - 1 = -Real.cos ((θ - τ) / b) := by dsimp only [c]; ring
      rw [h2c]
      rw [show θ / b - τ / b = (θ - τ) / b by ring] at hcos
      nlinarith [norm_nonneg z]
    have hbd := Complex.mul_norm_add_le_norm_add_ofReal hc0 hc1
      (Real.exp_pos (w.re / b)).le hs_re
    rw [hnorm_eq, ← hnorm_s]
    calc min c (1 / 2) * ‖s‖ ≤ c * ‖s‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg s)
      _ ≤ c * (‖s‖ + Real.exp (w.re / b)) := by nlinarith [Real.exp_pos (w.re / b)]
      _ ≤ ‖s + ((Real.exp (w.re / b) : ℝ) : ℂ)‖ := hbd
  · have hexp_n : ‖Complex.exp (w / (b : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, Complex.div_ofReal_re, hw_re, zero_div, Real.exp_zero]
    have hrev := norm_sub_norm_le z (Complex.exp (w / (b : ℂ)))
    rw [norm_sub_rev, hexp_n] at hrev
    calc min ((1 - Real.cos ((θ - τ) / b)) / 2) (1 / 2) * ‖z‖
        ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)
      _ ≤ ‖z‖ - 1 := by linarith
      _ ≤ ‖Complex.exp (w / (b : ℂ)) - z‖ := hrev

/-- Super-exponential integrability along the rays $\mathrm{Re}(w) > a$ and
$\mathrm{Im}(w) = \pm \theta$ whenever $\frac{\pi b}{2} < \theta \le \pi b$. -/
theorem integrableOn_hankelPower_ray {b : ℝ} (hb : 0 < b) {θ : ℝ}
    (hθ₁ : π * b / 2 < θ) (hθ₂ : θ ≤ π * b) (a : ℝ) (c : ℂ) (σ : ℝ)
    (hσ : σ = θ ∨ σ = -θ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp (((u : ℂ) + (σ : ℂ) * I) / (b : ℂ)) +
        c * ((u : ℂ) + (σ : ℂ) * I)))
      (Set.Ioi a) := by
  have hcos_eq : Real.cos (σ / b) = Real.cos (θ / b) := by
    rcases hσ with rfl | rfl
    · rfl
    · rw [neg_div, Real.cos_neg]
  have hκ : Real.cos (θ / b) < 0 := by
    rcases ((div_le_iff₀ hb).mpr hθ₂).eq_or_lt with heq | hlt
    · rw [heq, Real.cos_pi]; norm_num
    · exact cos_neg_of_Ioo_pi_div_two_pi ((lt_div_iff₀ hb).mpr (by linarith)) hlt
  have hreal_int : IntegrableOn (fun u : ℝ ↦
      Real.exp (Real.cos (θ / b) * Real.exp (u / b) + c.re * u)) (Set.Ioi a) := by
    have hbot : Tendsto (fun u : ℝ ↦ Real.cos (θ / b) * Real.exp (u / b) + (c.re + 1) * u)
        atTop atBot := by
      have hdiv : Tendsto (fun u : ℝ ↦ u / b) atTop atTop :=
        Filter.Tendsto.atTop_div_const hb tendsto_id
      have hlim := (tendsto_mul_exp_add_mul_atBot hκ ((c.re + 1) * b)).comp hdiv
      refine hlim.congr fun u ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      field_simp [hb.ne']
    have hdom : ∀ᶠ u : ℝ in atTop,
        Real.exp (Real.cos (θ / b) * Real.exp (u / b) + c.re * u) ≤ Real.exp (-u) := by
      filter_upwards [hbot.eventually_le_atBot 0] with u hu
      exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
    let B : ℝ := max a R
    have h1 : IntegrableOn (fun u : ℝ ↦
        Real.exp (Real.cos (θ / b) * Real.exp (u / b) + c.re * u)) (Set.Ioc a B) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun u : ℝ ↦
        Real.exp (Real.cos (θ / b) * Real.exp (u / b) + c.re * u)) (Set.Ioi B) := by
      refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) B).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
    rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
    exact h1.union h2
  have hdom := hreal_int.const_mul (Real.exp (-c.im * σ))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Complex.norm_exp, Complex.add_re]
  have hre1 : (Complex.exp (((u : ℂ) + (σ : ℂ) * I) / (b : ℂ))).re =
      Real.exp (u / b) * Real.cos (σ / b) := by
    rw [Complex.exp_re, Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp [Complex.add_re, Complex.add_im]
  have hre2 : (c * ((u : ℂ) + (σ : ℂ) * I)).re = c.re * u - c.im * σ := by
    simp [Complex.mul_re]
  rw [hre1, hre2, hcos_eq, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Uniform norm bound for a weighted `Complex.hankelLogPolarIntegral` at $a = 0$: if
$\|F(w)\| \le M(w)$ on the two rays and the vertical arc, then
$\|\mathrm{hankelLogPolarIntegral}\ 0\ \theta\ F\| \le
\int_0^\infty M(u + \mathrm{i}\theta)\,\mathrm{d}u +
\int_0^\infty M(u - \mathrm{i}\theta)\,\mathrm{d}u +
\int_{-\theta}^\theta M(\mathrm{i}\psi)\,\mathrm{d}\psi$. -/
theorem hankelLogPolarIntegral_zero_norm_le {θ : ℝ} (hθ : 0 ≤ θ) {F : ℂ → ℂ} {M : ℂ → ℝ}
    (hF_pos : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0))
    (hF_neg : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0))
    (hF_arc : ContinuousOn (fun ψ : ℝ ↦ F ((ψ : ℂ) * I)) (Set.Icc (-θ) θ))
    (hM_pos : IntegrableOn (fun u : ℝ ↦ M ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0))
    (hM_neg : IntegrableOn (fun u : ℝ ↦ M ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0))
    (hM_arc : IntervalIntegrable (fun ψ : ℝ ↦ M ((ψ : ℂ) * I)) volume (-θ) θ)
    (hbound_pos : ∀ u : ℝ, 0 < u → ‖F ((u : ℂ) + (θ : ℂ) * I)‖ ≤ M ((u : ℂ) + (θ : ℂ) * I))
    (hbound_neg : ∀ u : ℝ, 0 < u → ‖F ((u : ℂ) - (θ : ℂ) * I)‖ ≤ M ((u : ℂ) - (θ : ℂ) * I))
    (hbound_arc : ∀ ψ : ℝ, ψ ∈ Set.Icc (-θ) θ → ‖F ((ψ : ℂ) * I)‖ ≤ M ((ψ : ℂ) * I)) :
    ‖Complex.hankelLogPolarIntegral 0 θ F‖ ≤
      (∫ u in Set.Ioi (0 : ℝ), M ((u : ℂ) + (θ : ℂ) * I)) +
      (∫ u in Set.Ioi (0 : ℝ), M ((u : ℂ) - (θ : ℂ) * I)) +
      (∫ ψ in -θ..θ, M ((ψ : ℂ) * I)) := by
  rw [Complex.hankelLogPolarIntegral_def]
  have h1 : ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (θ : ℂ) * I)‖ ≤
      ∫ u in Set.Ioi (0 : ℝ), M ((u : ℂ) + (θ : ℂ) * I) :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hF_pos.norm hM_pos measurableSet_Ioi fun u hu ↦ hbound_pos u hu)
  have h2 : ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (θ : ℂ) * I)‖ ≤
      ∫ u in Set.Ioi (0 : ℝ), M ((u : ℂ) - (θ : ℂ) * I) :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hF_neg.norm hM_neg measurableSet_Ioi fun u hu ↦ hbound_neg u hu)
  have hle : -θ ≤ θ := by linarith
  have h3 : ‖I * ∫ ψ in -θ..θ, F ((0 : ℝ) + (ψ : ℂ) * I)‖ ≤
      ∫ ψ in -θ..θ, M ((ψ : ℂ) * I) := by
    rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM_ioc : IntegrableOn (fun ψ : ℝ ↦ M ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hM_arc
    have hF_ioc : IntegrableOn (fun ψ : ℝ ↦ F ((0 : ℝ) + (ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := by
      have hcongr : (fun ψ : ℝ ↦ F ((0 : ℝ) + (ψ : ℂ) * I)) = fun ψ : ℝ ↦ F ((ψ : ℂ) * I) := by
        ext ψ; simp
      rw [hcongr]
      refine hM_ioc.mono'
        ((hF_arc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
      exact hbound_arc ψ ⟨hψ.1.le, hψ.2⟩
    refine setIntegral_mono_on hF_ioc.norm hM_ioc measurableSet_Ioc fun ψ hψ ↦ ?_
    simp only [Complex.ofReal_zero, zero_add]
    exact hbound_arc ψ ⟨hψ.1.le, hψ.2⟩
  calc ‖(∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (θ : ℂ) * I)) -
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (θ : ℂ) * I)) +
          I * ∫ ψ in -θ..θ, F ((0 : ℝ) + (ψ : ℂ) * I)‖
      ≤ ‖(∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (θ : ℂ) * I)) -
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (θ : ℂ) * I))‖ +
          ‖I * ∫ ψ in -θ..θ, F ((0 : ℝ) + (ψ : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (θ : ℂ) * I)‖ +
          ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (θ : ℂ) * I)‖ +
          ‖I * ∫ ψ in -θ..θ, F ((0 : ℝ) + (ψ : ℂ) * I)‖ := by
        linarith [norm_sub_le (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (θ : ℂ) * I))
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (θ : ℂ) * I))]
    _ ≤ _ := by linarith

end Papers.arxiv_2607_19103
