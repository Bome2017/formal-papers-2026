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

public import Papers.arxiv_2607_19103.HankelGamma

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hankel Contour Integral Representations of the Multivariate Mittag-Leffler Function

Derives the Hankel contour integral representations for the $n$-variable Mittag-Leffler
function $E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu)$ in both the exterior region
$z_j \in \Omega^{(-)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ (Lemma 5.1) and the interior
region $z_j \in \Omega^{(+)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ (Lemma 5.2), as well as
for general mixed subsets $S \subseteq \{1, \dots, n\}$ of interior variables.

## Main declarations

- `Papers.arxiv_2607_19103.multivariateHankelKernel`,
  `Papers.arxiv_2607_19103.multivariateHankelKernel_def`: log-polar Hankel integrand for
  $E_{\alpha_1, \dots, \alpha_n}$.
- `Papers.arxiv_2607_19103.multivariateMittagLeffler_eq_hankelLogPolarIntegral` (Lemma 5.1,
  eq. `\label{multi variable integral representation}`): Hankel contour integral representation
  when $z_j \in \Omega^{(-)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ for all $j = 1, \dots, n$.
- `Papers.arxiv_2607_19103.multivariateMittagLeffler_eq_hankelContourIntegral`: direct
  `hankelContourIntegral` / `Complex.cpow` form of Lemma 5.1 for
  $\eta < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 5, Lemma 5.1, eq.
    `\label{multi variable integral representation}`:
    `multivariateMittagLeffler_eq_hankelLogPolarIntegral`,
    `multivariateMittagLeffler_eq_hankelContourIntegral`.
- -/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Log-Polar Multivariate Hankel Kernel -/

/-- Log-polar Hankel integrand ($s = \mathrm{e}^w$, $\mathrm{d}s = \mathrm{e}^w\,\mathrm{d}w$) for
the $n$-variable Mittag-Leffler function:
$$K_n(\alpha, \mu, z; w) =
  \frac{\exp\!\left(\mathrm{e}^{w / b} + \frac{\sum_{j=1}^n \alpha_j + 1 - \mu}{b} w\right)}
       {\prod_{j=1}^n (\mathrm{e}^{w / \beta_j} - z_j)},
  \qquad b = \prod_{j=1}^n \alpha_j.$$ -/
noncomputable def multivariateHankelKernel {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (z : Fin n → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.exp (w / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
    (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w) /
    ∏ j : Fin n, (Complex.exp (w / (betaScale α j : ℂ)) - z j)

/-- Definitional unfolding of `multivariateHankelKernel`. -/
lemma multivariateHankelKernel_def {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (z : Fin n → ℂ) (w : ℂ) :
    multivariateHankelKernel α μ z w =
      Complex.exp (Complex.exp (w / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w) /
        ∏ j : Fin n, (Complex.exp (w / (betaScale α j : ℂ)) - z j) := rfl

/-! ### Polydisk Series Expansion and Coordinatewise Analytic Continuation (Lemma 5.1) -/

private lemma prod_tsum_geom_fin {n : ℕ} (q : Fin n → ℂ) (hq : ∀ j : Fin n, ‖q j‖ < 1) :
    (Summable fun k : Fin n → ℕ ↦ ‖∏ j : Fin n, q j ^ k j‖) ∧
    (∑' k : Fin n → ℕ, ∏ j : Fin n, q j ^ k j) = ∏ j : Fin n, (1 - q j)⁻¹ := by
  induction n with
  | zero =>
    refine ⟨(hasSum_single (0 : Fin 0 → ℕ) fun k hk ↦ (hk (Subsingleton.elim k 0)).elim).summable,
      ?_⟩
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; exact (hk (Subsingleton.elim k 0)).elim
  | succ n ih =>
    let q' : Fin n → ℂ := fun j ↦ q j.succ
    have hq' : ∀ j : Fin n, ‖q' j‖ < 1 := fun j ↦ hq j.succ
    obtain ⟨hsum', htsum'⟩ := ih q' hq'
    have hsum0 : Summable fun m : ℕ ↦ ‖q 0 ^ m‖ := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg (q 0)) (hq 0)
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv fun _ : Fin (n + 1) ↦ ℕ
    have hmul : (fun p : ℕ × (Fin n → ℕ) ↦ ∏ j : Fin (n + 1), q j ^ (e p) j) =
        fun p : ℕ × (Fin n → ℕ) ↦ q 0 ^ p.1 * ∏ j : Fin n, q' j ^ p.2 j := by
      ext ⟨m, k'⟩
      simp [e, q', Fin.prod_univ_succ]
    have hpair_norm : Summable fun p : ℕ × (Fin n → ℕ) ↦
        ‖q 0 ^ p.1 * ∏ j : Fin n, q' j ^ p.2 j‖ := by
      simp_rw [norm_mul]
      exact hsum0.mul_of_nonneg hsum' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      change Summable fun p : ℕ × (Fin n → ℕ) ↦ ‖∏ j : Fin (n + 1), q j ^ (e p) j‖
      exact hpair_norm.congr fun p ↦ congrArg norm (congrFun hmul p).symm
    · rw [← e.tsum_eq]
      change ∑' p : ℕ × (Fin n → ℕ), ∏ j : Fin (n + 1), q j ^ (e p) j = _
      simp_rw [hmul]
      rw [← tsum_mul_tsum_of_summable_norm hsum0 hsum',
        tsum_geometric_of_norm_lt_one (hq 0), htsum', Fin.prod_univ_succ]

private lemma pointwise_multivariate_kernel_tsum {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {z : Fin n → ℂ} {w : ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ < Real.exp (w.re / betaScale α j)) :
    (∑' k : Fin n → ℕ, (∏ j : Fin n, z j ^ k j) *
      Complex.exp (Complex.exp (w / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) /
          ((∏ j : Fin n, α j : ℝ) : ℂ)) * w)) =
    multivariateHankelKernel α μ z w := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  let q : Fin n → ℂ := fun j ↦ z j * Complex.exp (-w / (betaScale α j : ℂ))
  have hq : ∀ j : Fin n, ‖q j‖ < 1 := by
    intro j
    have hβ : 0 < betaScale α j := betaScale_pos hα j
    dsimp only [q]
    rw [norm_mul, Complex.norm_exp, neg_div, Complex.neg_re, Complex.div_ofReal_re,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hz j
  have hterm : ∀ k : Fin n → ℕ,
      (∏ j : Fin n, z j ^ k j) *
        Complex.exp (Complex.exp (w / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * w) =
      Complex.exp (Complex.exp (w / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * w) *
        ∏ j : Fin n, q j ^ k j := by
    intro k
    dsimp only [q]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]
    have hexp_mul : Complex.exp (Complex.exp (w / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * w) *
        ((∏ j : Fin n, z j ^ k j) *
          Complex.exp (∑ j : Fin n, (k j : ℂ) * (-w / (betaScale α j : ℂ)))) =
        (∏ j : Fin n, z j ^ k j) *
          (Complex.exp (Complex.exp (w / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * w) *
            Complex.exp (∑ j : Fin n, (k j : ℂ) * (-w / (betaScale α j : ℂ)))) := by ring
    rw [hexp_mul, ← Complex.exp_add]
    congr 2
    have hsum_eq : (∑ j : Fin n, (k j : ℂ) * (-w / (betaScale α j : ℂ))) =
        -((∑ j : Fin n, (α j : ℂ) * (k j : ℂ)) / (b : ℂ)) * w := by
      have hterm_j : ∀ j : Fin n,
          (k j : ℂ) * (-w / (betaScale α j : ℂ)) =
            -((α j : ℂ) * (k j : ℂ) / (b : ℂ)) * w := by
        intro j
        have hβℂ : (betaScale α j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (betaScale_pos hα j).ne'
        have hβ_eq : (betaScale α j : ℂ) * (α j : ℂ) = (b : ℂ) := by
          exact_mod_cast betaScale_mul_self α j (hα j).ne'
        rw [← hβ_eq]
        field_simp [hβℂ, Complex.ofReal_ne_zero.mpr (hα j).ne']
      simp_rw [hterm_j]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum_eq]
    ring
  have htsum_eq : (∑' k : Fin n → ℕ, (∏ j : Fin n, z j ^ k j) *
      Complex.exp (Complex.exp (w / (b : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * w)) =
      ∑' k : Fin n → ℕ,
        Complex.exp (Complex.exp (w / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * w) *
          ∏ j : Fin n, q j ^ k j := by
    congr 1; ext k; exact hterm k
  dsimp only [b] at htsum_eq
  rw [htsum_eq, tsum_mul_left, (prod_tsum_geom_fin q hq).2]
  have hprod_inv : (∏ j : Fin n, (1 - q j)⁻¹) =
      Complex.exp (((∑ j : Fin n, α j : ℝ) / (b : ℂ)) * w) /
        ∏ j : Fin n, (Complex.exp (w / (betaScale α j : ℂ)) - z j) := by
    have hfac : ∀ j : Fin n,
        (1 - q j)⁻¹ = Complex.exp (w / (betaScale α j : ℂ)) /
          (Complex.exp (w / (betaScale α j : ℂ)) - z j) := by
      intro j
      dsimp only [q]
      have h1 : 1 - z j * Complex.exp (-w / (betaScale α j : ℂ)) =
          (Complex.exp (w / (betaScale α j : ℂ)) - z j) *
            Complex.exp (-w / (betaScale α j : ℂ)) := by
        rw [sub_mul, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
      rw [h1, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_div, neg_neg]
      ring_nf
    simp_rw [hfac, Finset.prod_div_distrib, ← Complex.exp_sum]
    congr 2
    have hsum_β : (∑ j : Fin n, w / (betaScale α j : ℂ)) =
        ((∑ j : Fin n, α j : ℝ) / (b : ℂ)) * w := by
      have hterm_j : ∀ j : Fin n, w / (betaScale α j : ℂ) = ((α j : ℂ) / (b : ℂ)) * w := by
        intro j
        have hβℂ : (betaScale α j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (betaScale_pos hα j).ne'
        have hβ_eq : (betaScale α j : ℂ) * (α j : ℂ) = (b : ℂ) := by
          exact_mod_cast betaScale_mul_self α j (hα j).ne'
        rw [← hβ_eq]
        field_simp [hβℂ, Complex.ofReal_ne_zero.mpr (hα j).ne']
      simp_rw [hterm_j, ← Finset.sum_mul, ← Finset.sum_div, Complex.ofReal_sum]
    rw [hsum_β]
  rw [hprod_inv, mul_div_assoc', ← Complex.exp_add, multivariateHankelKernel_def]
  congr 2
  dsimp only [b]
  ring

private lemma tsum_integral_multivariate_piece {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) {S : Set ℝ} (hS : MeasurableSet S)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {ε : ℝ} (hε : 0 < ε)
    (hγ_re : ∀ t ∈ S, Real.log ε ≤ (γ t).re) (μ : ℂ) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ < rescaledRadius ε (betaScale α j))
    (hbase : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        ((1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)) S) :
    (Summable fun k : Fin n → ℕ ↦ (∏ j : Fin n, z j ^ k j) * ∫ t in S,
      Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) /
          ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)) ∧
    (∑' k : Fin n → ℕ, (∏ j : Fin n, z j ^ k j) * ∫ t in S,
      Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) /
          ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)) =
    ∫ t in S, multivariateHankelKernel α μ z (γ t) := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  let q : Fin n → ℂ := fun j ↦
    ((‖z j‖ / rescaledRadius ε (betaScale α j) : ℝ) : ℂ)
  have hq : ∀ j : Fin n, ‖q j‖ < 1 := by
    intro j
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (norm_nonneg _) (rescaledRadius_pos hε _).le),
      div_lt_one (rescaledRadius_pos hε _)]
    exact hz j
  let base : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.exp (γ t / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * γ t)
  let g : (Fin n → ℕ) → ℝ → ℂ := fun k t ↦
    (∏ j : Fin n, z j ^ k j) *
      Complex.exp (Complex.exp (γ t / (b : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * γ t)
  have hterm_norm : ∀ k : Fin n → ℕ, ∀ t ∈ S,
      ‖g k t‖ ≤ ‖base t‖ * ∏ j : Fin n, ‖q j ^ k j‖ := by
    intro k t ht
    have hsplit : g k t = base t *
        ∏ j : Fin n, (z j * Complex.exp (-(γ t) / (betaScale α j : ℂ))) ^ k j := by
      dsimp only [g, base]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]
      have hexp_mul : Complex.exp (Complex.exp (γ t / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * γ t) *
          ((∏ j : Fin n, z j ^ k j) *
            Complex.exp (∑ j : Fin n, (k j : ℂ) * (-(γ t) / (betaScale α j : ℂ)))) =
          (∏ j : Fin n, z j ^ k j) *
            (Complex.exp (Complex.exp (γ t / (b : ℂ)) + ((1 - μ) / (b : ℂ)) * γ t) *
              Complex.exp (∑ j : Fin n, (k j : ℂ) * (-(γ t) / (betaScale α j : ℂ)))) := by ring
      rw [hexp_mul, ← Complex.exp_add]
      congr 2
      have hsum_eq : (∑ j : Fin n, (k j : ℂ) * (-(γ t) / (betaScale α j : ℂ))) =
          -((∑ j : Fin n, (α j : ℂ) * (k j : ℂ)) / (b : ℂ)) * γ t := by
        have hterm_j : ∀ j : Fin n,
            (k j : ℂ) * (-(γ t) / (betaScale α j : ℂ)) =
              -((α j : ℂ) * (k j : ℂ) / (b : ℂ)) * γ t := by
          intro j
          have hβℂ : (betaScale α j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (betaScale_pos hα j).ne'
          have hβ_eq : (betaScale α j : ℂ) * (α j : ℂ) = (b : ℂ) := by
            exact_mod_cast betaScale_mul_self α j (hα j).ne'
          rw [← hβ_eq]
          field_simp [hβℂ, Complex.ofReal_ne_zero.mpr (hα j).ne']
        simp_rw [hterm_j]
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [hsum_eq]
      ring
    rw [hsplit, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [norm_pow, norm_pow, norm_mul, Complex.norm_exp, neg_div, Complex.neg_re,
      Complex.div_ofReal_re, Real.exp_neg, ← div_eq_mul_inv]
    refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.exp_pos _).le) ?_ (k j)
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (norm_nonneg _) (rescaledRadius_pos hε _).le)]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (rescaledRadius_pos hε _) ?_
    rw [rescaledRadius_def, Real.rpow_def_of_pos hε]
    exact Real.exp_le_exp.mpr
      (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (hγ_re t ht) (betaScale_pos hα j).le)
  have hbase_norm : IntegrableOn (fun t : ℝ ↦ ‖base t‖) S := hbase.norm
  have hpiece_int : ∀ k : Fin n → ℕ, IntegrableOn (g k) S := by
    intro k
    refine (hbase_norm.mul_const (∏ j : Fin n, ‖q j ^ k j‖)).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [g]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    exact hterm_norm k t ht
  have hsum_q : Summable fun k : Fin n → ℕ ↦ ∏ j : Fin n, ‖q j ^ k j‖ :=
    (prod_tsum_geom_fin q hq).1.congr fun k ↦ norm_prod _ _
  let C : ℝ := ∫ t in S, ‖base t‖
  have hdom_sum : Summable fun k : Fin n → ℕ ↦ C * ∏ j : Fin n, ‖q j ^ k j‖ :=
    hsum_q.mul_left C
  have hsum : Summable fun k : Fin n → ℕ ↦ (∏ j : Fin n, z j ^ k j) * ∫ t in S,
      Complex.exp (Complex.exp (γ t / (b : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * γ t) := by
    refine Summable.of_norm_bounded hdom_sum fun k ↦ ?_
    have hgk : (∏ j : Fin n, z j ^ k j) * ∫ t in S,
        Complex.exp (Complex.exp (γ t / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * γ t) =
        ∫ t in S, g k t := by
      dsimp only [g]; rw [← integral_const_mul]
    rw [hgk]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hpiece_int k).norm
        (hbase_norm.mul_const (∏ j : Fin n, ‖q j ^ k j‖)) hS fun t ht ↦ hterm_norm k t ht).trans
        (by rw [integral_mul_const]))
  refine ⟨hsum, ?_⟩
  have hlintegral_sum : (∑' k : Fin n → ℕ, ∫⁻ t in S, ‖g k t‖ₑ) ≠ ⊤ := by
    have hle : (∑' k : Fin n → ℕ, ∫⁻ t in S, ‖g k t‖ₑ) ≤
        ENNReal.ofReal (∑' k : Fin n → ℕ, ∏ j : Fin n, ‖q j ^ k j‖) * ∫⁻ t in S, ‖base t‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hsum_q,
        ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun k ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS] with t ht
      rw [← ofReal_norm, ← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hterm_norm k t ht)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict S) (f := g)
    (fun k ↦ Continuous.aestronglyMeasurable (by dsimp only [g]; fun_prop)) hlintegral_sum
  have hlhs : (∑' k : Fin n → ℕ, (∏ j : Fin n, z j ^ k j) * ∫ t in S,
      Complex.exp (Complex.exp (γ t / (b : ℂ)) +
        ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * γ t)) =
      ∑' k : Fin n → ℕ, ∫ t in S, g k t := by
    congr 1; ext k; dsimp only [g]; rw [← integral_const_mul]
  rw [hlhs, ← htsum]
  refine setIntegral_congr_fun hS fun t ht ↦ ?_
  refine pointwise_multivariate_kernel_tsum hα μ fun j ↦ ?_
  calc ‖z j‖ < rescaledRadius ε (betaScale α j) := hz j
    _ ≤ Real.exp ((γ t).re / betaScale α j) := by
        rw [rescaledRadius_def, Real.rpow_def_of_pos hε]
        exact Real.exp_le_exp.mpr (by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hγ_re t ht) (betaScale_pos hα j).le)

private lemma multivariateMittagLeffler_eq_hankel_of_polydisk {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η) (hη₂ : η ≤ min π (π * (∏ j : Fin n, α j)))
    {z : Fin n → ℂ} (hz : ∀ j : Fin n, ‖z j‖ < rescaledRadius ε (betaScale α j)) :
    multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η (multivariateHankelKernel α μ z) := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hη_b : η ≤ π * b := le_trans hη₂ (min_le_right _ _)
  have hη_pos : 0 < η := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hη₁
  have hml : multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (2 * (π : ℂ) * I * (b : ℂ))⁻¹ * ∑' k : Fin n → ℕ,
        (∏ j : Fin n, z j ^ k j) * hankelLogBranchIntegral ε η
          (fun w ↦ Complex.exp (Complex.exp (w / (b : ℂ)) +
            ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ) - 1) * w)) := by
    rw [multivariateMittagLeffler_def, ← tsum_mul_left]
    congr 1; ext k
    rw [div_eq_mul_inv, inv_Gamma_eq_hankelLogBranchIntegral hb hη₁ hη_b]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_multivariate_piece hα measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (η : ℂ) * I) (by fun_prop) hε
    (fun u hu ↦ by simpa using hu.le) μ hz
    (integrableOn_hankelPower_ray hb hη₁ hη_b (Real.log ε) ((1 - μ) / (b : ℂ)) η (Or.inl rfl))
  have hneg_ray : IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp (((u : ℂ) + ((-η : ℝ) : ℂ) * I) / (b : ℂ)) +
        ((1 - μ) / (b : ℂ)) * ((u : ℂ) + ((-η : ℝ) : ℂ) * I))) (Set.Ioi (Real.log ε)) :=
    integrableOn_hankelPower_ray hb hη₁ hη_b (Real.log ε) ((1 - μ) / (b : ℂ)) (-η) (Or.inr rfl)
  have hneg := tsum_integral_multivariate_piece hα measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (η : ℂ) * I) (by fun_prop) hε
    (fun u hu ↦ by simpa using hu.le) μ hz
    (hneg_ray.congr_fun (fun u _ ↦ by
      dsimp only [b]; push_cast; simp [sub_eq_add_neg]) measurableSet_Ioi)
  have harc := tsum_integral_multivariate_piece hα
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (-η) η))
    (γ := fun θ : ℝ ↦ (Real.log ε : ℂ) + (θ : ℂ) * I) (by fun_prop) hε
    (fun _ _ ↦ by simp) μ hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -η ≤ η := by linarith
  have hterm_split : ∀ k : Fin n → ℕ,
      (∏ j : Fin n, z j ^ k j) * hankelLogBranchIntegral ε η
        (fun w ↦ Complex.exp (Complex.exp (w / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ) - 1) * w)) =
      ((∏ j : Fin n, z j ^ k j) * ∫ u in Set.Ioi (Real.log ε),
        Complex.exp (Complex.exp (((u : ℂ) + (η : ℂ) * I) / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) *
            ((u : ℂ) + (η : ℂ) * I))) -
      ((∏ j : Fin n, z j ^ k j) * ∫ u in Set.Ioi (Real.log ε),
        Complex.exp (Complex.exp (((u : ℂ) - (η : ℂ) * I) / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) *
            ((u : ℂ) - (η : ℂ) * I))) +
      I * ((∏ j : Fin n, z j ^ k j) * ∫ θ in Set.Ioc (-η) η,
        Complex.exp (Complex.exp (((Real.log ε : ℂ) + (θ : ℂ) * I) / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) *
            ((Real.log ε : ℂ) + (θ : ℂ) * I))) := by
    intro k
    rw [hankelLogBranchIntegral_def, Complex.hankelLogPolarIntegral_def,
      intervalIntegral.integral_of_le hle]
    have hsimp : ∀ w : ℂ,
        Complex.exp (Complex.exp (w / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ) - 1) * w) *
          Complex.exp w =
        Complex.exp (Complex.exp (w / (b : ℂ)) +
          ((1 - (μ + ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) * w) := by
      intro w; rw [← Complex.exp_add]; congr 1; ring
    simp_rw [hsimp]
    ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left I), hpos.1.tsum_sub hneg.1, tsum_mul_left,
    hpos.2, hneg.2, harc.2, Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

private lemma differentiableOn_hankel_piece_coord {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) {S : Set ℝ} (hS : MeasurableSet S)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {ε η : ℝ} (hε : 0 < ε) (hη₀ : 0 < η)
    (hγ_re : ∀ t ∈ S, Real.log ε ≤ (γ t).re) (hγ_im : ∀ t ∈ S, |(γ t).im| ≤ η)
    (μ : ℂ) (z : Fin n → ℂ) (l : Fin n)
    (hz_other : ∀ j : Fin n, j ≠ l →
      z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j)) (rescaledAngle η (betaScale α j)))
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)‖) S) :
    DifferentiableOn ℂ (fun w_l : ℂ ↦
      ∫ t in S, multivariateHankelKernel α μ (Function.update z l w_l) (γ t))
      (hankelLeftRegion (rescaledRadius ε (betaScale α l)) (rescaledAngle η (betaScale α l))) := by
  intro w₀ hw₀
  obtain ⟨δ, hδ, m_l, hm_l, hlb_l⟩ :=
    exists_local_hankelDenom_lb (betaScale_pos hα l) hε hη₀ hw₀
  have hother_exists : ∀ j ∈ Finset.univ.erase l, ∃ m_j > 0, ∀ t ∈ S,
      m_j ≤ ‖Complex.exp (γ t / (betaScale α j : ℂ)) - z j‖ := by
    intro j hj
    have hjl : j ≠ l := Finset.ne_of_mem_erase hj
    obtain ⟨_, _, m_j, hm_j, hlb_j⟩ :=
      exists_local_hankelDenom_lb (betaScale_pos hα j) hε hη₀ (hz_other j hjl)
    exact ⟨m_j, hm_j, fun t ht ↦ hlb_j (z j) (Metric.mem_ball_self (by positivity))
      (γ t) (hγ_re t ht) (hγ_im t ht)⟩
  choose m_other hm_other_pos hlb_other using hother_exists
  let M_other : ℝ := ∏ j ∈ Finset.univ.erase l,
    (if hj : j ∈ Finset.univ.erase l then (m_other j hj)⁻¹ else 1)
  have hM_other_nn : 0 ≤ M_other := by
    refine Finset.prod_nonneg fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    exact inv_nonneg.mpr (hm_other_pos j hj).le
  let b : ℝ := ∏ j : Fin n, α j
  let num : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.exp (γ t / (b : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * γ t)
  let otherDenom : ℝ → ℂ := fun t ↦
    ∏ j ∈ Finset.univ.erase l, (Complex.exp (γ t / (betaScale α j : ℂ)) - z j)
  let F : ℂ → ℝ → ℂ := fun w_l t ↦
    multivariateHankelKernel α μ (Function.update z l w_l) (γ t)
  let F' : ℂ → ℝ → ℂ := fun w_l t ↦
    F w_l t * (Complex.exp (γ t / (betaScale α l : ℂ)) - w_l)⁻¹
  let bound : ℝ → ℝ := fun t ↦ ‖num t‖ * M_other * (m_l⁻¹) ^ 2
  have hF_eq : ∀ w_l : ℂ, ∀ t : ℝ,
      F w_l t = (num t / otherDenom t) * (Complex.exp (γ t / (betaScale α l : ℂ)) - w_l)⁻¹ := by
    intro w_l t
    have hprod_erase : (∏ j : Fin n,
        (Complex.exp (γ t / (betaScale α j : ℂ)) - Function.update z l w_l j)) =
        (Complex.exp (γ t / (betaScale α l : ℂ)) - w_l) *
          ∏ j ∈ Finset.univ.erase l, (Complex.exp (γ t / (betaScale α j : ℂ)) - z j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only [F, multivariateHankelKernel, num, otherDenom, b]
    rw [hprod_erase, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (_ - w_l)⁻¹]
    ring
  have hother_bd : ∀ t ∈ S, ‖otherDenom t‖⁻¹ ≤ M_other := by
    intro t ht
    dsimp only [otherDenom, M_other]
    rw [norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    exact inv_anti₀ (hm_other_pos j hj) (hlb_other j hj t ht)
  have hF_norm_bd : ∀ w_l ∈ Metric.ball w₀ δ, ∀ t ∈ S,
      ‖F w_l t‖ ≤ ‖num t‖ * M_other * m_l⁻¹ := by
    intro w_l hw_l t ht
    rw [hF_eq, norm_mul, norm_div]
    have h1 : ‖num t‖ / ‖otherDenom t‖ ≤ ‖num t‖ * M_other := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hother_bd t ht) (norm_nonneg _)
    have h2 : ‖(Complex.exp (γ t / (betaScale α l : ℂ)) - w_l)⁻¹‖ ≤ m_l⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hm_l (hlb_l w_l hw_l (γ t) (hγ_re t ht) (hγ_im t ht))
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM_other_nn)
  have hF_meas : ∀ w_l : ℂ, AEStronglyMeasurable (F w_l) (volume.restrict S) := fun w_l ↦ by
    have heq : F w_l = fun t : ℝ ↦
        Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t) *
          (∏ j : Fin n, (Complex.exp (γ t / (betaScale α j : ℂ)) -
            Function.update z l w_l j))⁻¹ := by
      ext t; dsimp only [F, multivariateHankelKernel]; rw [div_eq_mul_inv]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Measurable.inv (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict S) := by
    refine (hnum_int.mul_const (M_other * m_l⁻¹)).mono' (hF_meas w₀) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    have hbd := hF_norm_bd w₀ (Metric.mem_ball_self hδ) t ht
    dsimp only [num, b] at hbd
    linarith [mul_assoc ‖Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)‖
      M_other m_l⁻¹]
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict S) := by
    dsimp only [F']
    exact (hF_meas w₀).mul
      (Measurable.inv (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict S) := by
    have h1 := hnum_int.mul_const (M_other * (m_l⁻¹) ^ 2)
    have hfun : (fun t : ℝ ↦ ‖Complex.exp (Complex.exp (γ t / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * γ t)‖ *
        (M_other * (m_l⁻¹) ^ 2)) = bound := by
      ext t; dsimp only [bound, num, b]; ring
    rwa [hfun] at h1
  have h_bound : ∀ᵐ t ∂(volume.restrict S), ∀ w_l ∈ Metric.ball w₀ δ, ‖F' w_l t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem hS] with t ht w_l hw_l
    dsimp only [F', bound]
    rw [norm_mul, norm_inv]
    have h2 : ‖Complex.exp (γ t / (betaScale α l : ℂ)) - w_l‖⁻¹ ≤ m_l⁻¹ :=
      inv_anti₀ hm_l (hlb_l w_l hw_l (γ t) (hγ_re t ht) (hγ_im t ht))
    calc ‖F w_l t‖ * ‖Complex.exp (γ t / (betaScale α l : ℂ)) - w_l‖⁻¹
        ≤ (‖num t‖ * M_other * m_l⁻¹) * m_l⁻¹ :=
          mul_le_mul (hF_norm_bd w_l hw_l t ht) h2 (inv_nonneg.mpr (norm_nonneg _))
            (by positivity)
      _ = ‖num t‖ * M_other * (m_l⁻¹) ^ 2 := by ring
  have h_diff : ∀ᵐ t ∂(volume.restrict S), ∀ w_l ∈ Metric.ball w₀ δ,
      HasDerivAt (fun w : ℂ ↦ F w t) (F' w_l t) w_l := by
    filter_upwards [ae_restrict_mem hS] with t ht w_l hw_l
    have hne : Complex.exp (γ t / (betaScale α l : ℂ)) - w_l ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hm_l (hlb_l w_l hw_l (γ t) (hγ_re t ht) (hγ_im t ht)))
    have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (γ t / (betaScale α l : ℂ)) - w) (-1) w_l :=
      (hasDerivAt_id w_l).const_sub _
    have hd2 : HasDerivAt (fun w : ℂ ↦ (Complex.exp (γ t / (betaScale α l : ℂ)) - w)⁻¹)
        (-(-1) / (Complex.exp (γ t / (betaScale α l : ℂ)) - w_l) ^ 2) w_l := hd1.inv hne
    have hd3 := hd2.const_mul (num t / otherDenom t)
    have hfun_eq : (fun w : ℂ ↦ (num t / otherDenom t) *
        (Complex.exp (γ t / (betaScale α l : ℂ)) - w)⁻¹) = fun w : ℂ ↦ F w t := by
      ext w; exact (hF_eq w t).symm
    rw [hfun_eq] at hd3
    have hder_eq : (num t / otherDenom t) *
        (-(-1) / (Complex.exp (γ t / (betaScale α l : ℂ)) - w_l) ^ 2) = F' w_l t := by
      dsimp only [F']
      rw [hF_eq]
      field_simp [hne]
    rwa [hder_eq] at hd3
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hδ) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma differentiableOn_hankelLogPolarIntegral_coord {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η) (hη₂ : η ≤ π * (∏ j : Fin n, α j))
    (μ : ℂ) (z : Fin n → ℂ) (l : Fin n)
    (hz_other : ∀ j : Fin n, j ≠ l →
      z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j)) (rescaledAngle η (betaScale α j))) :
    DifferentiableOn ℂ (fun w_l : ℂ ↦
      (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η
          (multivariateHankelKernel α μ (Function.update z l w_l)))
      (hankelLeftRegion (rescaledRadius ε (betaScale α l)) (rescaledAngle η (betaScale α l))) := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hη₀ : 0 < η := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hη₁
  have hle : -η ≤ η := by linarith
  have hpos := differentiableOn_hankel_piece_coord hα measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (η : ℂ) * I) (by fun_prop) hε hη₀
    (fun u hu ↦ by simpa using hu.le)
    (fun u _ ↦ by simp [abs_of_pos hη₀])
    μ z l hz_other
    (integrableOn_hankelPower_ray hb hη₁ hη₂ (Real.log ε)
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) η (Or.inl rfl)).norm
  have hneg_ray : IntegrableOn (fun u : ℝ ↦
      ‖Complex.exp (Complex.exp (((u : ℂ) + ((-η : ℝ) : ℂ) * I) / (b : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * ((u : ℂ) + ((-η : ℝ) : ℂ) * I))‖)
      (Set.Ioi (Real.log ε)) :=
    (integrableOn_hankelPower_ray hb hη₁ hη₂ (Real.log ε)
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) (-η) (Or.inr rfl)).norm
  have hneg := differentiableOn_hankel_piece_coord hα measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (η : ℂ) * I) (by fun_prop) hε hη₀
    (fun u hu ↦ by simpa using hu.le)
    (fun u _ ↦ by simp [abs_of_pos hη₀])
    μ z l hz_other
    (hneg_ray.congr_fun (fun u _ ↦ by
      dsimp only [b]; push_cast; simp [sub_eq_add_neg]) measurableSet_Ioi)
  have harc := differentiableOn_hankel_piece_coord hα
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (-η) η))
    (γ := fun θ : ℝ ↦ (Real.log ε : ℂ) + (θ : ℂ) * I) (by fun_prop) hε hη₀
    (fun _ _ ↦ by simp)
    (fun θ hθ ↦ by
      have him : ((Real.log ε : ℂ) + (θ : ℂ) * I).im = θ := by simp
      rw [him]
      exact abs_le.mpr ⟨hθ.1.le, hθ.2⟩)
    μ z l hz_other
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hcomb : (fun w_l : ℂ ↦
      (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η
          (multivariateHankelKernel α μ (Function.update z l w_l))) =
      fun w_l : ℂ ↦ (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
        ((∫ u in Set.Ioi (Real.log ε),
            multivariateHankelKernel α μ (Function.update z l w_l) ((u : ℂ) + (η : ℂ) * I)) -
          (∫ u in Set.Ioi (Real.log ε),
            multivariateHankelKernel α μ (Function.update z l w_l) ((u : ℂ) - (η : ℂ) * I)) +
          I * ∫ θ in Set.Ioc (-η) η,
            multivariateHankelKernel α μ (Function.update z l w_l)
              ((Real.log ε : ℂ) + (θ : ℂ) * I)) := by
    ext w_l
    rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]
  rw [hcomb]
  exact ((hpos.sub hneg).add (harc.const_mul I)).const_mul _

private lemma multivariateMittagLeffler_eq_hankelLogPolarIntegral_aux {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η) (hη₂ : η ≤ min π (π * (∏ j : Fin n, α j))) :
    ∀ (m : ℕ) (z : Fin n → ℂ),
      (∀ j : Fin n, z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j))
        (rescaledAngle η (betaScale α j))) →
      (Finset.univ.filter (fun j : Fin n ↦
        rescaledRadius ε (betaScale α j) ≤ ‖z j‖)).card ≤ m →
      multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
        (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η (multivariateHankelKernel α μ z) := by
  intro m
  induction m with
  | zero =>
    intro z _ hm
    rw [Nat.le_zero, Finset.card_eq_zero] at hm
    refine multivariateMittagLeffler_eq_hankel_of_polydisk hα μ hε hη₁ hη₂ fun j ↦ ?_
    by_contra hge
    push Not at hge
    have hj : j ∈ Finset.univ.filter (fun i : Fin n ↦ rescaledRadius ε (betaScale α i) ≤ ‖z i‖) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
    rw [hm] at hj
    exact Finset.notMem_empty j hj
  | succ m ih =>
    intro z hz hm
    let outside : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ rescaledRadius ε (betaScale α j) ≤ ‖z j‖)
    rcases outside.eq_empty_or_nonempty with hemp | ⟨l, hl⟩
    · exact ih z hz (by dsimp only [outside] at hemp; rw [hemp]; simp)
    · have hb : 0 < ∏ j : Fin n, α j := Finset.prod_pos fun j _ ↦ hα j
      have hη₀ : 0 < η := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hη₁
      have hη_b : η ≤ π * (∏ j : Fin n, α j) := le_trans hη₂ (min_le_right _ _)
      have hl_mem : rescaledRadius ε (betaScale α l) ≤ ‖z l‖ :=
        (Finset.mem_filter.mp hl).2
      have hzl_arg : rescaledAngle η (betaScale α l) < |(z l).arg| := by
        rcases mem_hankelLeftRegion_iff.mp (hz l) with hlt | harg
        · linarith
        · exact harg
      have hηl_lt_pi : rescaledAngle η (betaScale α l) < π :=
        lt_of_lt_of_le hzl_arg (Complex.abs_arg_le_pi (z l))
      have hηl_pos : 0 < rescaledAngle η (betaScale α l) := by
        rw [rescaledAngle_def]
        exact div_pos hη₀ (betaScale_pos hα l)
      let U : Set ℂ :=
        hankelLeftRegion (rescaledRadius ε (betaScale α l)) (rescaledAngle η (betaScale α l))
      have hU_open : IsOpen U :=
        isOpen_hankelLeftRegion _ hηl_pos hηl_lt_pi.le
      have hU_pre : IsPreconnected U :=
        isPreconnected_hankelLeftRegion (rescaledRadius_pos hε _) _
      have h0_mem : (0 : ℂ) ∈ U :=
        zero_mem_hankelLeftRegion (rescaledRadius_pos hε _) _
      let f : ℂ → ℂ := fun w ↦
        multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ (Function.update z l w)
      let g : ℂ → ℂ := fun w ↦
        (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel α μ (Function.update z l w))
      have hf_an : AnalyticOnNhd ℂ f U :=
        (analyticOnNhd_multivariateMittagLeffler_coord
          (fun j ↦ by simp [hα j]) μ z l).mono (Set.subset_univ U)
      have hg_an : AnalyticOnNhd ℂ g U :=
        (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr
          (differentiableOn_hankelLogPolarIntegral_coord hα hε hη₁ hη_b μ z l
            fun j hjl ↦ hz j)
      have hball_eq : ∀ w ∈ Metric.ball (0 : ℂ) (rescaledRadius ε (betaScale α l)),
          f w = g w := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        refine ih (Function.update z l w) (fun j ↦ ?_) ?_
        · by_cases hjl : j = l
          · subst hjl; simpa [U] using mem_hankelLeftRegion_of_norm_lt hw
          · simpa [Function.update_of_ne hjl] using hz j
        · let outside' : Finset (Fin n) := Finset.univ.filter
            (fun j : Fin n ↦ rescaledRadius ε (betaScale α j) ≤ ‖Function.update z l w j‖)
          have hsub : outside' ⊆ outside.erase l := by
            intro j hj
            have hj_ge : rescaledRadius ε (betaScale α j) ≤ ‖Function.update z l w j‖ :=
              (Finset.mem_filter.mp hj).2
            have hjl : j ≠ l := by
              intro rfl
              simp only [Function.update_self] at hj_ge
              linarith
            refine Finset.mem_erase.mpr ⟨hjl, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
            simpa [Function.update_of_ne hjl] using hj_ge
          calc outside'.card ≤ (outside.erase l).card := Finset.card_le_card hsub
            _ = outside.card - 1 := Finset.card_erase_of_mem hl
            _ ≤ m := Nat.sub_le_of_le_add hm
      have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f w = g w := by
        refine Filter.Eventually.frequently ?_
        filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℂ) (rescaledRadius_pos hε (betaScale α l)))] with w hw
        exact hball_eq w hw
      have heq := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_pre h0_mem hfreq (hz l)
      simpa [f, g] using heq

/-- **Lemma 5.1 (`\label{l5.1}`, eq. `\label{multi variable integral representation}`)**:
Log-polar Hankel contour integral representation of
$E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu)$
when $z_j \in \Omega^{(-)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ for all $j = 1, \dots, n$. -/
theorem multivariateMittagLeffler_eq_hankelLogPolarIntegral {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (_hα₂ : ∀ j : Fin n, α j < 2)
    (_hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η) (hη₂ : η ≤ min π (π * (∏ j : Fin n, α j)))
    {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j))
      (rescaledAngle η (betaScale α j))) :
    multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η (multivariateHankelKernel α μ z) :=
  multivariateMittagLeffler_eq_hankelLogPolarIntegral_aux hα μ hε hη₁ hη₂ n z hz
    (le_trans (Finset.card_filter_le _ _) (by simp))

/-- Direct `hankelContourIntegral` (`Complex.cpow` / $\mathrm{d}s$) form of **Lemma 5.1** for
$\eta < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$:
$$E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu) =
  \frac{1}{2\pi\mathrm{i} \prod_{j=1}^n \alpha_j} \int_{\omega(\varepsilon; \eta)}
  \frac{\mathrm{e}^{s^{1 / \prod_{j=1}^n \alpha_j}}
        s^{\frac{\sum_{j=1}^n \alpha_j + 1 - \mu}{\prod_{j=1}^n \alpha_j} - 1}}
       {\prod_{j=1}^n (s^{1 / \beta_j} - z_j)}\,\mathrm{d}s.$$ -/
theorem multivariateMittagLeffler_eq_hankelContourIntegral {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η) (hη₂ : η < min π (π * (∏ j : Fin n, α j)))
    {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j))
      (rescaledAngle η (betaScale α j))) :
    multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
        hankelContourIntegral ε η fun s : ℂ ↦
          (Complex.exp (s ^ ((1 : ℂ) / ((∏ j : Fin n, α j : ℝ) : ℂ))) *
            s ^ ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) - 1)) /
            ∏ j : Fin n, (s ^ ((1 : ℂ) / (betaScale α j : ℂ)) - z j) := by
  rw [multivariateMittagLeffler_eq_hankelLogPolarIntegral hα hα₂ hprod μ hε hη₁ hη₂.le hz]
  congr 1
  have hb : 0 < ∏ j : Fin n, α j := Finset.prod_pos fun j _ ↦ hα j
  have hη₀ : 0 < η := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hη₁
  have hηπ : η < π := lt_of_lt_of_le hη₂ (min_le_left _ _)
  have hbranch := hankelLogBranchIntegral_eq_hankelContourIntegral (ε := ε) hη₀
    (f := fun w : ℂ ↦ multivariateHankelKernel α μ z w * Complex.exp (-w))
    (g := fun s : ℂ ↦
      (Complex.exp (s ^ ((1 : ℂ) / ((∏ j : Fin n, α j : ℝ) : ℂ))) *
        s ^ ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) - 1)) /
        ∏ j : Fin n, (s ^ ((1 : ℂ) / (betaScale α j : ℂ)) - z j))
    (fun w hw ↦ by
      have hw_lt : |w.im| < π := lt_of_le_of_lt hw hηπ
      have hw₁ : -π < w.im := (abs_lt.mp hw_lt).1
      have hw₂ : w.im < π := (abs_lt.mp hw_lt).2
      dsimp only [multivariateHankelKernel]
      rw [exp_cpow_eq_exp_mul hw₁ hw₂, exp_cpow_eq_exp_mul hw₁ hw₂, Complex.exp_add]
      simp_rw [exp_cpow_eq_exp_mul hw₁ hw₂]
      have hexp_sub : (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ) - 1) * w =
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w - w := by ring
      rw [hexp_sub, Complex.exp_sub, Complex.exp_neg]
      simp only [div_eq_mul_inv]
      ring_nf)
  rw [hankelLogBranchIntegral_def] at hbranch
  have hmul_cancel : (fun w : ℂ ↦
      multivariateHankelKernel α μ z w * Complex.exp (-w) * Complex.exp w) =
      multivariateHankelKernel α μ z := by
    ext w
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rwa [hmul_cancel] at hbranch

end Papers.arxiv_2607_19103
