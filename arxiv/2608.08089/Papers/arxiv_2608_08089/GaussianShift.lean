module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian-Shift Continuity in $L^p$

This module formalizes the Gaussian density domination inequality, uniform Gaussian-shift bound,
absolute-continuity transfer from Lebesgue measure, and Gaussian-shift $L^p$ continuity on
`EuclideanSpace ℝ (Fin n)` for arbitrary normed targets (including matrices equipped with the
Frobenius norm).

## Main declarations

- `posDef_smul_one`: positive definiteness of positive scalar multiples of the
  identity matrix.
- `exists_uniform_gaussian_shift_bound`: measure-level uniform Gaussian-shift
  domination against the inflated-variance Gaussian `N(μ, (1 + η) * σ² • 1)`.
- `uniform_gaussian_shift_bound`,
  `uniform_gaussian_shift_bound_nat`,
  `uniform_gaussian_shift_bound_npow`,
  `uniform_gaussian_shift_bound_matrix`: Bochner-integral uniform Gaussian-shift
  bounds for `L^p` functions under independent Gaussians `Y ~ N(μ, σ² • 1)` and
  `W ~ N(0, σ² • 1)`.
- `memLp_of_memLp_inflated`: `r = 0` specialization showing that `L^p` membership
  under the inflated Gaussian implies `L^p` membership under `N(μ, σ² • 1)`.
- `ae_prod_of_ae_volume_indep_gaussian`: almost-everywhere transfer from
  product Lebesgue measure to `(Y, s • W)` for independent Gaussians and `s > 0`.
- `gaussian_shift_continuity`,
  `tendsto_gaussian_shift_continuity`,
  `gaussian_shift_continuity_nat`,
  `tendsto_gaussian_shift_continuity_nat`,
  `gaussian_shift_continuity_npow`,
  `tendsto_gaussian_shift_continuity_npow`: Gaussian-shift $L^p$ continuity
  (`∀ δ > 0, ∃ ε > 0, ...` and `Filter.Tendsto` supremum formulations).
- `gaussian_shift_continuity_matrix`,
  `tendsto_gaussian_shift_continuity_matrix`,
  `tendsto_gaussian_shift_continuity_matrix_nat`,
  `tendsto_gaussian_shift_continuity_matrix_npow`: specializations for
  matrix-valued functions with `Matrix.frobeniusNormedAddCommGroup`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Appendix A, Subsection
  "Technical lemma" (lines 1900–1976):
  - : `exists_uniform_gaussian_shift_bound`,
    `uniform_gaussian_shift_bound`, `memLp_of_memLp_inflated`.
  - : `gaussian_shift_continuity`,
    `tendsto_gaussian_shift_continuity`, `tendsto_gaussian_shift_continuity_matrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_08089

/-! ### Positive-definite scalar matrices and Gaussian densities -/

/-- A positive scalar multiple of the identity matrix is positive definite. -/
theorem posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma rpow_neg_half_gap {n : ℕ} (σ : ℝ) {η : ℝ} (hη : 0 < η) :
    (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) =
      (1 + η) ^ ((n : ℝ) / 2) * (2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
  calc (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2)
      = (1 + η) ^ ((n : ℝ) / 2) * (1 + η) ^ (-(n : ℝ) / 2) *
          (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity),
          show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    _ = (1 + η) ^ ((n : ℝ) / 2) *
          ((1 + η) ^ (-(n : ℝ) / 2) * (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2)) := mul_assoc _ _ _
    _ = (1 + η) ^ ((n : ℝ) / 2) * (2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        ring

private lemma multivariateGaussianPDFReal_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c)
    (m x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (c • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      (2 * π * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * c)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hdet : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det = c ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_rpow :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) = c ^ (-(n : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hinv_inner :
      ⟪x - m, ((c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (x - m)⟫ =
        c⁻¹ * ‖x - m‖ ^ 2 := by
    rw [smul_one_inv hc.ne', map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  dsimp only
  rw [hdet_rpow, hinv_inner, ← Real.mul_rpow (by positivity) hc.le]
  congr 2
  field_simp [hc.ne']

private lemma gaussian_shift_complete_square {n : ℕ} (z w : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ‖z - r • w‖ ^ 2 + ‖w‖ ^ 2 =
      (1 + r ^ 2) * ‖w - (r / (1 + r ^ 2)) • z‖ ^ 2 + (1 / (1 + r ^ 2)) * ‖z‖ ^ 2 := by
  have h1 : 1 + r ^ 2 ≠ 0 := by positivity
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_right, real_inner_smul_right, real_inner_comm w z]
  have hsq1 : (|r| * ‖w‖) ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hsq2 : (|r / (1 + r ^ 2)| * ‖z‖) ^ 2 = (r / (1 + r ^ 2)) ^ 2 * ‖z‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq1, hsq2]
  field_simp [h1]
  ring

private lemma rpow_add_le_two_rpow {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (add_nonneg ha hb) hmax hm
    _ = 2 ^ m * (max a b) ^ m := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha m)
      · rw [max_eq_left hba]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hb m)

private lemma rpow_three_add_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) :
    (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  have hmax : a + b + c ≤ 3 * max a (max b c) := by
    linarith [le_max_left a (max b c), le_trans (le_max_left b c) (le_max_right a (max b c)),
      le_trans (le_max_right b c) (le_max_right a (max b c))]
  have hmax_nn : 0 ≤ max a (max b c) := le_trans ha (le_max_left a _)
  calc (a + b + c) ^ p ≤ (3 * max a (max b c)) ^ p :=
        Real.rpow_le_rpow (add_nonneg (add_nonneg ha hb) hc) hmax hp
    _ = 3 ^ p * (max a (max b c)) ^ p := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
      gcongr
      rcases le_total a (max b c) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total b c with h2 | h2
        · rw [max_eq_right h2]
          linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]
        · rw [max_eq_left h2]
          linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hc p]
      · rw [max_eq_left h1]
        linarith [Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]

private lemma rpow_mul_exp_neg_le {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 < δ) :
    ∃ B ≥ 0, ∀ t : ℝ, 0 ≤ t → t ^ m * Real.exp (-δ * t ^ 2) ≤ B := by
  let k : ℕ := Nat.ceil (m / 2)
  refine ⟨max 1 ((Nat.factorial k : ℝ) / δ ^ k), by positivity, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : t ^ m ≤ 1 := by
      simpa using Real.rpow_le_rpow ht ht1 hm
    have hexp : Real.exp (-δ * t ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    nlinarith [Real.rpow_nonneg ht m, Real.exp_pos (-δ * t ^ 2)]
  · push Not at ht1
    refine le_trans ?_ (le_max_right _ _)
    have hm2k : m ≤ ((2 * k : ℕ) : ℝ) := by
      have hk : m / 2 ≤ (k : ℝ) := Nat.le_ceil (m / 2)
      push_cast
      linarith
    have hpow : t ^ m ≤ (t ^ 2) ^ k := by
      calc t ^ m ≤ t ^ ((2 * k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hm2k
        _ = t ^ (2 * k) := Real.rpow_natCast t (2 * k)
        _ = (t ^ 2) ^ k := pow_mul t 2 k
    have hexp_k : (δ * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (δ * t ^ 2) :=
      Real.pow_div_factorial_le_exp (δ * t ^ 2) (mul_nonneg hδ.le (sq_nonneg t)) k
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hδk : (0 : ℝ) < δ ^ k := pow_pos hδ k
    have hbound : (t ^ 2) ^ k * Real.exp (-δ * t ^ 2) ≤ (Nat.factorial k : ℝ) / δ ^ k := by
      rw [show -δ * t ^ 2 = -(δ * t ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hδk]
      rw [div_le_iff₀ hfac] at hexp_k
      rw [mul_pow] at hexp_k
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hbound

private lemma integrable_norm_rpow_gaussian {n : ℕ} {c m : ℝ} (_hc : 0 < c) (hm : 0 ≤ m) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ m)
      (multivariateGaussian 0 (c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp
  · have hmem : MemLp id (ENNReal.ofReal m) γ :=
      IsGaussian.memLp_id γ (ENNReal.ofReal m) ENNReal.ofReal_ne_top
    have hm0 : ENNReal.ofReal m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm_pos
    simpa [ENNReal.toReal_ofReal hm] using hmem.integrable_norm_rpow hm0 ENNReal.ofReal_ne_top

private lemma integrable_norm_rpow_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {c m : ℝ} (_hc : 0 < c) (hm : 0 ≤ m)
    {μ : EuclideanSpace ℝ (Fin n)} {W : Ω → EuclideanSpace ℝ (Fin n)}
    (hW : HasLaw W (multivariateGaussian μ (c • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    Integrable (fun ω ↦ ‖W ω‖ ^ m) P := by
  have := hW.isProbabilityMeasure
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp
  · have hmem : MemLp W (ENNReal.ofReal m) P :=
      hW.memLp (IsGaussian.memLp_id _ (ENNReal.ofReal m) ENNReal.ofReal_ne_top)
    have hm0 : ENNReal.ofReal m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm_pos
    simpa [ENNReal.toReal_ofReal hm] using hmem.integrable_norm_rpow hm0 ENNReal.ofReal_ne_top

/-! ### Density domination and uniform Gaussian-shift bound -/

private lemma multivariateGaussianPDFReal_domination {n : ℕ} {σ η m : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) :
    ∀ (μ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
      ∀ (u v : EuclideanSpace ℝ (Fin n)),
        let c_r := (r / (1 + r ^ 2)) • (u - μ)
        ‖v + c_r‖ ^ m *
            TauCeti.Probability.multivariateGaussianPDFReal μ (σ ^ 2 • 1) (u - r • (v + c_r)) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • 1) (v + c_r) ≤
          (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
            ((‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-((η / 2) /
              (2 * σ ^ 2 * (1 + η / 2) * (1 + η))) * ‖u - μ‖ ^ 2)) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • 1) v *
            TauCeti.Probability.multivariateGaussianPDFReal μ (((1 + η) * σ ^ 2) • 1) u := by
  let δ : ℝ := (η / 2) / (2 * σ ^ 2 * (1 + η / 2) * (1 + η))
  intro μ r hr0 hrη u v
  dsimp only
  set z : EuclideanSpace ℝ (Fin n) := u - μ
  set c_r : EuclideanSpace ℝ (Fin n) := (r / (1 + r ^ 2)) • z
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hησ2 : 0 < (1 + η) * σ ^ 2 := by positivity
  rw [multivariateGaussianPDFReal_smul_one hσ2, multivariateGaussianPDFReal_smul_one hσ2,
    multivariateGaussianPDFReal_smul_one hσ2, multivariateGaussianPDFReal_smul_one hησ2]
  simp only [sub_zero]
  have hcr_coeff : |r / (1 + r ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 (by positivity)), div_le_one (by positivity)]
    nlinarith [sq_nonneg (r - 1)]
  have hnorm_cr : ‖c_r‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg z) hcr_coeff
  have hnorm_sum : ‖v + c_r‖ ^ m ≤ 2 ^ m * (‖v‖ ^ m + ‖z‖ ^ m) := by
    calc ‖v + c_r‖ ^ m ≤ (‖v‖ + ‖c_r‖) ^ m :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le v c_r) hm
      _ ≤ (‖v‖ + ‖z‖) ^ m := Real.rpow_le_rpow (by positivity) (by gcongr) hm
      _ ≤ 2 ^ m * (‖v‖ ^ m + ‖z‖ ^ m) := rpow_add_le_two_rpow (norm_nonneg v) (norm_nonneg z) hm
  have hsq : u - r • (v + c_r) - μ = z - r • (v + c_r) := by simp only [z]; abel
  have hcomp := gaussian_shift_complete_square z (v + c_r) r
  have hv_eq : v + c_r - (r / (1 + r ^ 2)) • z = v := by simp only [c_r, add_sub_cancel_right]
  rw [hv_eq] at hcomp
  have hr2 : r ^ 2 ≤ η / 2 := by
    calc r ^ 2 ≤ (√(η / 2)) ^ 2 := pow_le_pow_left₀ hr0 hrη 2
      _ = η / 2 := Real.sq_sqrt (by positivity)
  have hexp_v : -(1 + r ^ 2) * ‖v‖ ^ 2 / (2 * σ ^ 2) ≤ -‖v‖ ^ 2 / (2 * σ ^ 2) := by
    have hr2_ge : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
    have hnum : ‖v‖ ^ 2 ≤ (1 + r ^ 2) * ‖v‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hr2_ge
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hgap :
      δ * ‖z‖ ^ 2 + ‖z‖ ^ 2 / (2 * ((1 + η) * σ ^ 2)) ≤
        (1 / (1 + r ^ 2)) * ‖z‖ ^ 2 / (2 * σ ^ 2) := by
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have h1η2 : 0 < 1 + η / 2 := by positivity
    have h1η : 0 < 1 + η := by positivity
    have hcoeff :
        δ + 1 / (2 * ((1 + η) * σ ^ 2)) ≤ (1 / (1 + r ^ 2)) / (2 * σ ^ 2) := by
      have hdiff :
          (1 / (1 + r ^ 2)) / (2 * σ ^ 2) - 1 / (2 * ((1 + η) * σ ^ 2)) =
            (η - r ^ 2) / (2 * σ ^ 2 * (1 + r ^ 2) * (1 + η)) := by
        field_simp [hσ.ne', h1r.ne', h1η.ne']
        ring
      have hsub : η / 2 ≤ η - r ^ 2 := by linarith
      have hden : 2 * σ ^ 2 * (1 + r ^ 2) * (1 + η) ≤ 2 * σ ^ 2 * (1 + η / 2) * (1 + η) := by
        gcongr
      have hfrac :
          δ ≤ (η - r ^ 2) / (2 * σ ^ 2 * (1 + r ^ 2) * (1 + η)) := by
        calc δ = (η / 2) / (2 * σ ^ 2 * (1 + η / 2) * (1 + η)) := rfl
          _ ≤ (η - r ^ 2) / (2 * σ ^ 2 * (1 + η / 2) * (1 + η)) :=
              div_le_div_of_nonneg_right hsub (by positivity)
          _ ≤ (η - r ^ 2) / (2 * σ ^ 2 * (1 + r ^ 2) * (1 + η)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden
      linarith
    calc δ * ‖z‖ ^ 2 + ‖z‖ ^ 2 / (2 * ((1 + η) * σ ^ 2))
        = (δ + 1 / (2 * ((1 + η) * σ ^ 2))) * ‖z‖ ^ 2 := by ring
      _ ≤ ((1 / (1 + r ^ 2)) / (2 * σ ^ 2)) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (1 / (1 + r ^ 2)) * ‖z‖ ^ 2 / (2 * σ ^ 2) := by ring
  have hexp_prod :
      Real.exp (-‖u - r • (v + c_r) - μ‖ ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-‖v + c_r‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (-δ * ‖z‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-‖z‖ ^ 2 / (2 * ((1 + η) * σ ^ 2))) := by
    rw [hsq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsum_exp :
        -‖z - r • (v + c_r)‖ ^ 2 / (2 * σ ^ 2) + -‖v + c_r‖ ^ 2 / (2 * σ ^ 2) =
          -(1 + r ^ 2) * ‖v‖ ^ 2 / (2 * σ ^ 2) - (1 / (1 + r ^ 2)) * ‖z‖ ^ 2 / (2 * σ ^ 2) := by
      calc -‖z - r • (v + c_r)‖ ^ 2 / (2 * σ ^ 2) + -‖v + c_r‖ ^ 2 / (2 * σ ^ 2)
          = -(‖z - r • (v + c_r)‖ ^ 2 + ‖v + c_r‖ ^ 2) / (2 * σ ^ 2) := by ring
        _ = -((1 + r ^ 2) * ‖v‖ ^ 2 + 1 / (1 + r ^ 2) * ‖z‖ ^ 2) / (2 * σ ^ 2) := by rw [hcomp]
        _ = -(1 + r ^ 2) * ‖v‖ ^ 2 / (2 * σ ^ 2) -
              (1 / (1 + r ^ 2)) * ‖z‖ ^ 2 / (2 * σ ^ 2) := by ring
    rw [hsum_exp]
    simp only [neg_div] at hexp_v ⊢
    linarith
  have hpref :
      (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) =
        (1 + η) ^ ((n : ℝ) / 2) * (2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) :=
    rpow_neg_half_gap σ hη
  calc
    ‖v + c_r‖ ^ m *
        ((2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖u - r • (v + c_r) - μ‖ ^ 2 / (2 * σ ^ 2))) *
        ((2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖v + c_r‖ ^ 2 / (2 * σ ^ 2)))
      = ‖v + c_r‖ ^ m * (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) *
          (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖u - r • (v + c_r) - μ‖ ^ 2 / (2 * σ ^ 2)) *
            Real.exp (-‖v + c_r‖ ^ 2 / (2 * σ ^ 2))) := by ring
    _ ≤ (2 ^ m * (‖v‖ ^ m + ‖z‖ ^ m)) * (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) *
          (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) *
          (Real.exp (-δ * ‖z‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) *
            Real.exp (-‖z‖ ^ 2 / (2 * ((1 + η) * σ ^ 2)))) := by
        gcongr
    _ = (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) * ((‖v‖ ^ m + ‖z‖ ^ m) * Real.exp (-δ * ‖z‖ ^ 2)) *
          ((2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))) *
          ((2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / (2 * ((1 + η) * σ ^ 2)))) := by
        nth_rw 1 [hpref]
        ring

private lemma gaussian_shift_lintegral_rew {n : ℕ} {σ m : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖p'.2‖ ^ m) * Φ (p'.1 + r • p'.2)
        ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod
          (multivariateGaussian 0 (σ ^ 2 • 1))) =
      ∫⁻ u, Φ u * ∫⁻ w, ENNReal.ofReal (‖w‖ ^ m) *
        TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • 1) (u - r • w) *
        TauCeti.Probability.multivariateGaussianPDF 0 (σ ^ 2 • 1) w ∂volume ∂volume := by
  let S₀ : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • 1
  have hS₀ : S₀.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  let γ₀ := multivariateGaussian μ S₀
  let γW := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S₀
  have hγ₀ : γ₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S₀) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ
  have hγW : γW = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S₀) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ 0
  have hmeas_prod :
      Measurable fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p'.2‖ ^ m) * Φ (p'.1 + r • p'.2) :=
    (by fun_prop : Measurable fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖p'.2‖ ^ m)).mul (hΦ.comp (by fun_prop))
  have hswap1 :
      ∫⁻ p', ENNReal.ofReal (‖p'.2‖ ^ m) * Φ (p'.1 + r • p'.2) ∂(γ₀.prod γW) =
        ∫⁻ w, ∫⁻ y, ENNReal.ofReal (‖w‖ ^ m) * Φ (y + r • w) ∂γ₀ ∂γW := by
    rw [lintegral_prod _ hmeas_prod.aemeasurable, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hshift_y (w : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ y, ENNReal.ofReal (‖w‖ ^ m) * Φ (y + r • w) ∂γ₀ =
        ∫⁻ u, ENNReal.ofReal (‖w‖ ^ m) *
          TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • w) * Φ u ∂volume := by
    have hgm : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖w‖ ^ m) * Φ (y + r • w) :=
      measurable_const.mul (hΦ.comp (measurable_id.add_const (r • w)))
    rw [hγ₀, lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ S₀) hgm]
    rw [← lintegral_sub_right_eq_self _ (r • w)]
    refine lintegral_congr fun u ↦ ?_
    simp only [Pi.mul_apply, sub_add_cancel]
    ring
  have hmeas_triple :
      Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.Probability.multivariateGaussianPDF 0 S₀ q.1 *
          (ENNReal.ofReal (‖q.1‖ ^ m) *
            TauCeti.Probability.multivariateGaussianPDF μ S₀ (q.2 - r • q.1) * Φ q.2) :=
    ((TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀).comp measurable_fst).mul
      ((((by fun_prop : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖q.1‖ ^ m)).mul
        ((TauCeti.Probability.measurable_multivariateGaussianPDF μ S₀).comp (by fun_prop))).mul
        (hΦ.comp measurable_snd)))
  rw [hswap1]
  simp_rw [hshift_y]
  rw [hγW, lintegral_withDensity_eq_lintegral_mul volume
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀)]
  · have hpull :
        (∫⁻ w, (TauCeti.Probability.multivariateGaussianPDF 0 S₀ *
            fun w ↦ ∫⁻ u, ENNReal.ofReal (‖w‖ ^ m) *
              TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • w) * Φ u ∂volume) w
            ∂volume) =
          ∫⁻ w, ∫⁻ u, TauCeti.Probability.multivariateGaussianPDF 0 S₀ w *
            (ENNReal.ofReal (‖w‖ ^ m) *
              TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • w) * Φ u) ∂volume
            ∂volume := by
      refine lintegral_congr fun w ↦ ?_
      rw [Pi.mul_apply, ← lintegral_const_mul]
      exact (measurable_const.mul ((TauCeti.Probability.measurable_multivariateGaussianPDF
        μ S₀).comp (measurable_id.sub_const (r • w)))).mul hΦ
    rw [hpull, lintegral_lintegral_swap hmeas_triple.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hfactor :
        (∫⁻ w, TauCeti.Probability.multivariateGaussianPDF 0 S₀ w *
            (ENNReal.ofReal (‖w‖ ^ m) *
              TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • w) * Φ u) ∂volume) =
          ∫⁻ w, Φ u * (ENNReal.ofReal (‖w‖ ^ m) *
            TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • w) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ w) ∂volume := by
      refine lintegral_congr fun w ↦ ?_
      ring
    rw [hfactor, lintegral_const_mul]
    exact ((by fun_prop : Measurable fun w ↦ ENNReal.ofReal (‖w‖ ^ m)).mul
      ((TauCeti.Probability.measurable_multivariateGaussianPDF μ S₀).comp
        (measurable_const.sub (measurable_id.const_smul r)))).mul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀)
  · refine Measurable.lintegral_prod_right ?_
    exact ((by fun_prop : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖q.1‖ ^ m)).mul
      ((TauCeti.Probability.measurable_multivariateGaussianPDF μ S₀).comp (by fun_prop))).mul
      (hΦ.comp measurable_snd)

private lemma gaussian_shift_kernel_bound (n : ℕ) {σ η m : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) :
    ∃ C ≥ 0, ∀ (μ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
      ∀ (u : EuclideanSpace ℝ (Fin n)),
        ∫⁻ w, ENNReal.ofReal (‖w‖ ^ m) *
            TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • 1) (u - r • w) *
            TauCeti.Probability.multivariateGaussianPDF 0 (σ ^ 2 • 1) w ∂volume ≤
          ENNReal.ofReal C *
            TauCeti.Probability.multivariateGaussianPDF μ (((1 + η) * σ ^ 2) • 1) u := by
  let S₀ : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • 1
  let Sη : Matrix (Fin n) (Fin n) ℝ := ((1 + η) * σ ^ 2) • 1
  have hS₀ : S₀.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  let δ : ℝ := (η / 2) / (2 * σ ^ 2 * (1 + η / 2) * (1 + η))
  have hδ : 0 < δ := by positivity
  obtain ⟨B, hB, hB_le⟩ := rpow_mul_exp_neg_le hm hδ
  let γW := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S₀
  have hγW : γW = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S₀) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ 0
  let M_m : ℝ := ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ m ∂γW
  have hM_int : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ m) γW :=
    integrable_norm_rpow_gaussian (sq_pos_of_pos hσ) hm
  have hM_nn : 0 ≤ M_m := integral_nonneg fun v ↦ Real.rpow_nonneg (norm_nonneg v) m
  let C : ℝ := 2 ^ m * (1 + η) ^ ((n : ℝ) / 2) * (M_m + B)
  refine ⟨C, by positivity, fun μ r hr0 hrη u ↦ ?_⟩
  have hdom := multivariateGaussianPDFReal_domination (n := n) hσ hη hm
  let c_r : EuclideanSpace ℝ (Fin n) := (r / (1 + r ^ 2)) • (u - μ)
  rw [← lintegral_add_right_eq_self _ c_r]
  have hpt (v : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal (‖v + c_r‖ ^ m) *
          TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • (v + c_r)) *
          TauCeti.Probability.multivariateGaussianPDF 0 S₀ (v + c_r) ≤
        ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
          TauCeti.Probability.multivariateGaussianPDF μ Sη u *
          (ENNReal.ofReal (‖v‖ ^ m) * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v +
            ENNReal.ofReal B * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v) := by
    have hpt1 :
        ENNReal.ofReal (‖v + c_r‖ ^ m) *
            TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • (v + c_r)) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ (v + c_r) ≤
          ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
            ENNReal.ofReal ((‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2)) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ v *
            TauCeti.Probability.multivariateGaussianPDF μ Sη u := by
      simp only [TauCeti.Probability.multivariateGaussianPDF_def]
      have hnn1 : 0 ≤ ‖v + c_r‖ ^ m := Real.rpow_nonneg (norm_nonneg _) m
      have hnn2 :
          0 ≤ ‖v + c_r‖ ^ m *
            TauCeti.Probability.multivariateGaussianPDFReal μ S₀ (u - r • (v + c_r)) :=
        mul_nonneg hnn1 (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      have hnn3 : 0 ≤ 2 ^ m * (1 + η) ^ ((n : ℝ) / 2) := by positivity
      have hnn4 : 0 ≤ (‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2) :=
        mul_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
          (Real.rpow_nonneg (norm_nonneg _) m)) (Real.exp_pos _).le
      have hnn5 :
          0 ≤ 2 ^ m * (1 + η) ^ ((n : ℝ) / 2) *
            ((‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2)) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S₀ v :=
        mul_nonneg (mul_nonneg hnn3 hnn4)
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
        ← ENNReal.ofReal_mul hnn3, ← ENNReal.ofReal_mul (mul_nonneg hnn3 hnn4),
        ← ENNReal.ofReal_mul hnn5]
      exact ENNReal.ofReal_le_ofReal (hdom μ hr0 hrη u v)
    have hexp1 : Real.exp (-δ * ‖u - μ‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u - μ‖])
    have hexp2 : ‖u - μ‖ ^ m * Real.exp (-δ * ‖u - μ‖ ^ 2) ≤ B :=
      hB_le ‖u - μ‖ (norm_nonneg _)
    have hinner_real :
        (‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2) ≤ ‖v‖ ^ m + B := by
      have hvm : ‖v‖ ^ m * Real.exp (-δ * ‖u - μ‖ ^ 2) ≤ ‖v‖ ^ m * 1 :=
        mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg (norm_nonneg v) m)
      linarith [show (‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2) =
        ‖v‖ ^ m * Real.exp (-δ * ‖u - μ‖ ^ 2) + ‖u - μ‖ ^ m * Real.exp (-δ * ‖u - μ‖ ^ 2) by
          ring]
    have hinner_enn :
        ENNReal.ofReal ((‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2)) ≤
          ENNReal.ofReal (‖v‖ ^ m) + ENNReal.ofReal B :=
      (ENNReal.ofReal_le_ofReal hinner_real).trans_eq
        (ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg v) m) hB)
    calc
      ENNReal.ofReal (‖v + c_r‖ ^ m) *
          TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • (v + c_r)) *
          TauCeti.Probability.multivariateGaussianPDF 0 S₀ (v + c_r)
        ≤ ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
            ENNReal.ofReal ((‖v‖ ^ m + ‖u - μ‖ ^ m) * Real.exp (-δ * ‖u - μ‖ ^ 2)) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ v *
            TauCeti.Probability.multivariateGaussianPDF μ Sη u := hpt1
      _ ≤ ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
            (ENNReal.ofReal (‖v‖ ^ m) + ENNReal.ofReal B) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ v *
            TauCeti.Probability.multivariateGaussianPDF μ Sη u := by gcongr
      _ = ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
            TauCeti.Probability.multivariateGaussianPDF μ Sη u *
            (ENNReal.ofReal (‖v‖ ^ m) * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v +
              ENNReal.ofReal B * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v) := by
            ring
  have hint1 :
      ∫⁻ v, ENNReal.ofReal (‖v‖ ^ m) *
          TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume =
        ENNReal.ofReal M_m := by
    have hmul :
        (∫⁻ v, ENNReal.ofReal (‖v‖ ^ m) *
            TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume) =
          ∫⁻ v, ENNReal.ofReal (‖v‖ ^ m) ∂γW := by
      rw [hγW, lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀) (by fun_prop)]
      refine lintegral_congr fun v ↦ ?_
      rw [Pi.mul_apply, mul_comm]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hM_int
      (ae_of_all _ fun v ↦ Real.rpow_nonneg (norm_nonneg v) m)]
  have hint2 : ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume = 1 := by
    have h1 :
        ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume =
          ∫⁻ _, (1 : ℝ≥0∞) ∂γW := by
      rw [hγW, lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀) measurable_const]
      simp
    rw [h1, lintegral_const, measure_univ, one_mul]
  calc
    ∫⁻ v, ENNReal.ofReal (‖v + c_r‖ ^ m) *
        TauCeti.Probability.multivariateGaussianPDF μ S₀ (u - r • (v + c_r)) *
        TauCeti.Probability.multivariateGaussianPDF 0 S₀ (v + c_r) ∂volume
      ≤ ∫⁻ v, ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
          TauCeti.Probability.multivariateGaussianPDF μ Sη u *
          (ENNReal.ofReal (‖v‖ ^ m) * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v +
            ENNReal.ofReal B * TauCeti.Probability.multivariateGaussianPDF 0 S₀ v) ∂volume :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ m * (1 + η) ^ ((n : ℝ) / 2)) *
          TauCeti.Probability.multivariateGaussianPDF μ Sη u *
          ((∫⁻ v, ENNReal.ofReal (‖v‖ ^ m) *
              TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume) +
            ENNReal.ofReal B *
              ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 S₀ v ∂volume) := by
        rw [lintegral_const_mul, lintegral_add_left, lintegral_const_mul]
        · exact TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀
        · exact (by fun_prop : Measurable fun v ↦ ENNReal.ofReal (‖v‖ ^ m)).mul
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀)
        · exact ((by fun_prop : Measurable fun v ↦ ENNReal.ofReal (‖v‖ ^ m)).mul
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀)).add
            (measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀))
    _ = ENNReal.ofReal C * TauCeti.Probability.multivariateGaussianPDF μ Sη u := by
        rw [hint1, hint2, mul_one, ← ENNReal.ofReal_add hM_nn hB, mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Uniform Gaussian-shift bound (measure form).** Given dimension `n`, noise scale `σ > 0`,
variance inflation `η > 0`, and moment exponent `m ≥ 0`, there is a constant `C ≥ 0` uniform in
the mean `μ`, the shift `r ∈ [0, √(η / 2)]`, and measurable nonnegative test functions `Φ`, such
that the product Gaussian integral of `‖W‖ ^ m * Φ (Y + r • W)` is bounded by `C` times the
integral of `Φ` under the inflated Gaussian `multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)`. -/
theorem exists_uniform_gaussian_shift_bound (n : ℕ) {σ η m : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) :
    ∃ C ≥ 0, ∀ (μ : EuclideanSpace ℝ (Fin n)) {r : ℝ},
      0 ≤ r → r ≤ √(η / 2) →
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, Measurable Φ →
        ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (‖p'.2‖ ^ m) * Φ (p'.1 + r • p'.2)
            ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod
              (multivariateGaussian 0 (σ ^ 2 • 1))) ≤
          ENNReal.ofReal C *
            ∫⁻ u, Φ u ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
  let Sη : Matrix (Fin n) (Fin n) ℝ := ((1 + η) * σ ^ 2) • 1
  have hSη : Sη.PosDef := posDef_smul_one (by positivity)
  obtain ⟨C, hC, hinner⟩ := gaussian_shift_kernel_bound n hσ hη hm
  refine ⟨C, hC, fun μ r hr0 hrη Φ hΦ ↦ ?_⟩
  have hγη :
      multivariateGaussian μ Sη =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ Sη) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hSη μ
  calc
    ∫⁻ p', ENNReal.ofReal (‖p'.2‖ ^ m) * Φ (p'.1 + r • p'.2)
        ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod (multivariateGaussian 0 (σ ^ 2 • 1)))
      = ∫⁻ u, Φ u * ∫⁻ w, ENNReal.ofReal (‖w‖ ^ m) *
          TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • 1) (u - r • w) *
          TauCeti.Probability.multivariateGaussianPDF 0 (σ ^ 2 • 1) w ∂volume ∂volume :=
        gaussian_shift_lintegral_rew hσ μ r hΦ
    _ ≤ ∫⁻ u, Φ u * (ENNReal.ofReal C *
          TauCeti.Probability.multivariateGaussianPDF μ Sη u) ∂volume :=
        lintegral_mono fun u ↦ mul_le_mul_right (hinner μ hr0 hrη u) _
    _ = ENNReal.ofReal C * ∫⁻ u, Φ u ∂(multivariateGaussian μ Sη) := by
        rw [hγη, lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_multivariateGaussianPDF μ Sη) hΦ,
          ← lintegral_const_mul _ ((TauCeti.Probability.measurable_multivariateGaussianPDF
            μ Sη).mul hΦ)]
        refine lintegral_congr fun u ↦ ?_
        rw [Pi.mul_apply]
        ring

/-- **Specialization of `MemLp` from the variance-inflated Gaussian.** If `h` belongs to
`L^p(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))` with `σ > 0` and `η > 0`, then `h` belongs
to `L^p(multivariateGaussian μ (σ ^ 2 • 1))`. -/
theorem memLp_of_memLp_inflated
    {n : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    {μ : EuclideanSpace ℝ (Fin n)}
    {F : Type*} [NormedAddCommGroup F]
    {h : EuclideanSpace ℝ (Fin n) → F} {p : ℝ≥0∞}
    (hh : MemLp h p (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    MemLp h p (multivariateGaussian μ (σ ^ 2 • 1)) := by
  let S₀ : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • 1
  let Sη : Matrix (Fin n) (Fin n) ℝ := ((1 + η) * σ ^ 2) • 1
  have hS₀ : S₀.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  have hSη : Sη.PosDef := posDef_smul_one (by positivity)
  let c : ℝ := (1 + η) ^ ((n : ℝ) / 2)
  have hc_nn : 0 ≤ c := by positivity
  have hle : multivariateGaussian μ S₀ ≤ ENNReal.ofReal c • multivariateGaussian μ Sη := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hSη μ, Measure.le_iff]
    intro s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
      ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF μ Sη)]
    refine setLIntegral_mono' hs fun x _ ↦ ?_
    simp only [TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul hc_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [multivariateGaussianPDFReal_smul_one (sq_pos_of_pos hσ),
      multivariateGaussianPDFReal_smul_one (by positivity : 0 < (1 + η) * σ ^ 2)]
    have hpref :
        (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) =
          c * (2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) :=
      rpow_neg_half_gap σ hη
    have hexp :
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) ≤
          Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η) * σ ^ 2))) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [sq_pos_of_pos hσ])
    calc (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))
        = c * (2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) := by rw [hpref]
      _ ≤ c * ((2 * π * ((1 + η) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η) * σ ^ 2)))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hc_nn
  exact (hh.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

private lemma ae_shift_eq_of_ae_inflated {Ω F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → F}
    (hEq : g₁ =ᵐ[multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)] g₂)
    {r : ℝ} (hr0 : 0 ≤ r) (hrη : r ≤ √(η / 2)) :
    (fun ω ↦ g₁ (Y ω + r • W ω)) =ᵐ[P] fun ω ↦ g₂ (Y ω + r • W ω) := by
  have := hY.isProbabilityMeasure
  let γη := multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hEq)
  obtain ⟨C, _, hbound⟩ := exists_uniform_gaussian_shift_bound n hσ hη (m := 0) le_rfl
  have hprod :
      HasLaw (fun ω ↦ (Y ω, W ω))
        ((multivariateGaussian μ (σ ^ 2 • 1)).prod (multivariateGaussian 0 (σ ^ 2 • 1))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hW).1 hYW
  have hlint :
      ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖p'.2‖ ^ (0 : ℝ)) * N.indicator 1 (p'.1 + r • p'.2)
          ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod (multivariateGaussian 0 (σ ^ 2 • 1))) ≤
        ENNReal.ofReal C * ∫⁻ u, N.indicator 1 u ∂γη :=
    hbound μ hr0 hrη (measurable_one.indicator hN_meas)
  have hzero_prod :
      ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          N.indicator 1 (p'.1 + r • p'.2)
          ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod
            (multivariateGaussian 0 (σ ^ 2 • 1))) = 0 := by
    have hrhs0 : ∫⁻ u, N.indicator 1 u ∂γη = 0 := by
      simp only [lintegral_indicator hN_meas, Pi.one_apply, setLIntegral_one]
      exact hN_null
    rw [hrhs0, mul_zero, le_zero_iff] at hlint
    simpa only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] using hlint
  have hpre_meas :
      MeasurableSet {p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p'.1 + r • p'.2 ∈ N} :=
    hN_meas.preimage (by fun_prop)
  have hprod_ae :
      ∀ᵐ p' ∂((multivariateGaussian μ (σ ^ 2 • 1)).prod (multivariateGaussian 0 (σ ^ 2 • 1))),
        p'.1 + r • p'.2 ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    rw [← lintegral_indicator_one hpre_meas]
    convert hzero_prod using 2
    ext p'
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    simp
  have hP_ae : ∀ᵐ ω ∂P, Y ω + r • W ω ∉ N :=
    (hprod.ae_iff (measurableSet_setOfPred.1 hpre_meas.compl)).2 hprod_ae
  filter_upwards [hP_ae] with ω hω
  by_contra hne
  exact hω (hN_sub hne)

private lemma aestronglyMeasurable_comp_aemeasurable {Ω F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace F] {P : Measure Ω} {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → F}
    (hg : StronglyMeasurable g) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : AEMeasurable X P) :
    AEStronglyMeasurable (fun ω ↦ g (X ω)) P :=
  ⟨g ∘ hX.mk X, hg.comp_measurable hX.measurable_mk, hX.ae_eq_mk.fun_comp g⟩

private lemma aestronglyMeasurable_norm_rpow_mul {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {P : Measure Ω} {n : ℕ}
    {W : Ω → EuclideanSpace ℝ (Fin n)} (hW : AEMeasurable W P) (m p : ℝ)
    {Z : Ω → F} (hZ : AEStronglyMeasurable Z P) :
    AEStronglyMeasurable (fun ω ↦ ‖W ω‖ ^ m * ‖Z ω‖ ^ p) P :=
  (((measurable_id.pow_const m).comp_aemeasurable hW.norm).mul
    ((measurable_id.pow_const p).comp_aemeasurable hZ.norm.aemeasurable)).aestronglyMeasurable

/-- **Uniform Gaussian-shift bound (Bochner integral form).** For independent Gaussian random
vectors `Y ~ N(μ, σ ^ 2 • 1)` and `W ~ N(0, σ ^ 2 • 1)`, there is a constant `C ≥ 0` uniform in
`p ≥ 1`, `h ∈ L^p(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))`, and `r ∈ [0, √(η / 2)]` such
that `ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p` is integrable and its expectation is at most
`C` times `∫ u, ‖h u‖ ^ p ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))`. -/
theorem uniform_gaussian_shift_bound
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {P : Measure Ω} {n : ℕ} {σ η m : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C ≥ 0, ∀ {p : ℝ}, 1 ≤ p →
      ∀ {h : EuclideanSpace ℝ (Fin n) → F},
        MemLp h (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) →
        ∀ {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
          Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P ∧
            ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P ≤
              C * ∫ u, ‖h u‖ ^ p ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
  have := hY.isProbabilityMeasure
  obtain ⟨C, hC, hbound⟩ := exists_uniform_gaussian_shift_bound n hσ hη hm
  refine ⟨C, hC, fun {p} hp {h} hh {r} hr0 hrη ↦ ?_⟩
  let γ₀ := multivariateGaussian μ (σ ^ 2 • 1)
  let γW := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
  let γη := multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)
  let g := hh.aestronglyMeasurable.mk h
  have hg_sm : StronglyMeasurable g := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : h =ᵐ[γη] g := hh.aestronglyMeasurable.ae_eq_mk
  have hshift_ae : (fun ω ↦ h (Y ω + r • W ω)) =ᵐ[P] fun ω ↦ g (Y ω + r • W ω) :=
    ae_shift_eq_of_ae_inflated hσ hη hY hW hYW hg_ae hr0 hrη
  have hprod : HasLaw (fun ω ↦ (Y ω, W ω)) (γ₀.prod γW) P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hW).1 hYW
  have hshift_meas : AEStronglyMeasurable (fun ω ↦ g (Y ω + r • W ω)) P :=
    aestronglyMeasurable_comp_aemeasurable hg_sm
      (hY.aemeasurable.add (hW.aemeasurable.const_smul r))
  have haes : AEStronglyMeasurable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P := by
    refine (aestronglyMeasurable_norm_rpow_mul hW.aemeasurable m p hshift_meas).congr ?_
    filter_upwards [hshift_ae.symm] with ω hω
    simp [hω]
  have hΦ : Measurable fun u : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖g u‖ ^ p) :=
    (hg_sm.norm.measurable.pow_const p).ennreal_ofReal
  have hlint_le := hbound μ hr0 hrη hΦ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hint_h : Integrable (fun u ↦ ‖h u‖ ^ p) γη := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hh.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top
  have hlhs_eq :
      ∫⁻ ω, ‖‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p‖ₑ ∂P =
        ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖p'.2‖ ^ m) * ENNReal.ofReal (‖g (p'.1 + r • p'.2)‖ ^ p)
          ∂(γ₀.prod γW) := by
    have hcomp_eq :
        ∫⁻ ω, ‖‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p‖ₑ ∂P =
          ∫⁻ ω, ENNReal.ofReal (‖W ω‖ ^ m) * ENNReal.ofReal (‖g (Y ω + r • W ω)‖ ^ p) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hshift_ae] with ω hω
      rw [hω, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
          (Real.rpow_nonneg (norm_nonneg _) p)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) m)]
    rw [hcomp_eq]
    refine hprod.lintegral_comp (f := fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p'.2‖ ^ m) * ENNReal.ofReal (‖g (p'.1 + r • p'.2)‖ ^ p)) ?_
    have hm1 : Measurable fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p'.2‖ ^ m) := by fun_prop
    exact (hm1.mul (hΦ.comp (by fun_prop))).aemeasurable
  have hrhs_eq :
      ∫⁻ u, ENNReal.ofReal (‖g u‖ ^ p) ∂γη = ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂γη) := by
    have hae : (fun u ↦ ENNReal.ofReal (‖g u‖ ^ p)) =ᵐ[γη] fun u ↦ ENNReal.ofReal (‖h u‖ ^ p) := by
      filter_upwards [hg_ae] with u hu
      rw [hu]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_h
      (ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg (h u)) p)]
  have hfin : HasFiniteIntegral (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P := by
    rw [HasFiniteIntegral, hlhs_eq]
    calc
      ∫⁻ p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖p'.2‖ ^ m) * ENNReal.ofReal (‖g (p'.1 + r • p'.2)‖ ^ p) ∂(γ₀.prod γW)
        ≤ ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (‖g u‖ ^ p) ∂γη := hlint_le
      _ = ENNReal.ofReal C * ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂γη) := by rw [hrhs_eq]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P := ⟨haes, hfin⟩
  refine ⟨hint, ?_⟩
  have hofReal_le :
      ENNReal.ofReal (∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P) ≤
        ENNReal.ofReal (C * ∫ u, ‖h u‖ ^ p ∂γη) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
        (Real.rpow_nonneg (norm_nonneg _) p)),
      ENNReal.ofReal_mul hC, ← hrhs_eq]
    have hlhs_ofReal :
        ∫⁻ ω, ENNReal.ofReal (‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) ∂P =
          ∫⁻ ω, ‖‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p‖ₑ ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
          (Real.rpow_nonneg (norm_nonneg _) p))]
    rw [hlhs_ofReal, hlhs_eq]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun u ↦
    Real.rpow_nonneg (norm_nonneg (h u)) p))).1 hofReal_le

/-- `ℕ`-exponent version of `uniform_gaussian_shift_bound` with `‖W ω‖ ^ m`
for `m : ℕ`. -/
theorem uniform_gaussian_shift_bound_nat
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {P : Measure Ω} {n m : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C ≥ 0, ∀ {p : ℝ}, 1 ≤ p →
      ∀ {h : EuclideanSpace ℝ (Fin n) → F},
        MemLp h (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) →
        ∀ {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
          Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P ∧
            ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P ≤
              C * ∫ u, ‖h u‖ ^ p ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
  simpa only [Real.rpow_natCast] using
    uniform_gaussian_shift_bound hσ hη (Nat.cast_nonneg m) hY hW hYW

/-- `ℕ`-exponent version of `uniform_gaussian_shift_bound` with both
`m : ℕ` and `p : ℕ` (`1 ≤ p`). -/
theorem uniform_gaussian_shift_bound_npow
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {P : Measure Ω} {n m : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C ≥ 0, ∀ {p : ℕ}, 1 ≤ p →
      ∀ {h : EuclideanSpace ℝ (Fin n) → F},
        MemLp h p (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) →
        ∀ {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
          Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P ∧
            ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P ≤
              C * ∫ u, ‖h u‖ ^ p ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
  obtain ⟨C, hC, hbound⟩ :=
    uniform_gaussian_shift_bound (F := F) hσ hη (Nat.cast_nonneg m) hY hW hYW
  refine ⟨C, hC, fun {p} hp {h} hh {r} hr0 hrη ↦ ?_⟩
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hh_real :
      MemLp h (ENNReal.ofReal (p : ℝ)) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
    simpa only [ENNReal.ofReal_natCast] using hh
  have hres := hbound (h := h) hp_real hh_real hr0 hrη
  simpa only [Real.rpow_natCast] using hres

/-! ### Almost-everywhere transfer from Lebesgue product measure -/

/-- **Almost-everywhere transfer from product Lebesgue measure.** If a property holds
`(volume.prod volume)`-almost everywhere on `E × E` where `E = EuclideanSpace ℝ (Fin n)`, and
`Y ~ N(μ, σ ^ 2 • 1)`, `W ~ N(0, σ ^ 2 • 1)` are independent with `σ > 0` and `s > 0`, then
`(Y ω, s • W ω) ∈ S` holds `P`-almost surely. -/
theorem ae_prod_of_ae_volume_indep_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hS : ∀ᵐ q ∂(volume.prod volume), q ∈ S) :
    ∀ᵐ ω ∂P, (Y ω, s • W ω) ∈ S := by
  have := hY.isProbabilityMeasure
  let γ₀ := multivariateGaussian μ (σ ^ 2 • 1)
  let γsW := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((s * σ) ^ 2 • 1)
  have hsW_law : HasLaw (fun ω ↦ s • W ω) γsW P := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) (posDef_smul_one (sq_pos_of_pos hσ)).posSemidef 0 s
    have hcov : s ^ 2 • (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = (s * σ) ^ 2 • 1 := by
      rw [smul_smul]
      congr 1
      ring
    simp only [smul_zero, add_zero, zero_add, hcov] at hmap
    exact ⟨hW.aemeasurable.const_smul s, by
      change P.map ((fun z ↦ s • z) ∘ W) = γsW
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW.aemeasurable, hW.map_eq, hmap]⟩
  have hYW_s : IndepFun Y (fun ω ↦ s • W ω) P :=
    hYW.comp measurable_id (measurable_const_smul s)
  have hprod : HasLaw (fun ω ↦ (Y ω, s • W ω)) (γ₀.prod γsW) P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hsW_law).1 hYW_s
  have hγ₀ : γ₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • 1)) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one (sq_pos_of_pos hσ)) μ
  have hγsW : γsW =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 ((s * σ) ^ 2 • 1)) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (posDef_smul_one (sq_pos_of_pos (mul_pos hs hσ))) 0
  have hac : γ₀.prod γsW ≪ volume.prod volume := by
    rw [hγ₀, hγsW, prod_withDensity
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ (σ ^ 2 • 1))
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 ((s * σ) ^ 2 • 1))]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  have hN_prod : (γ₀.prod γsW) N = 0 := hac hN_null
  have hprod_ae : ∀ᵐ q ∂(γ₀.prod γsW), q ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN_prod
  have hP_ae : ∀ᵐ ω ∂P, (Y ω, s • W ω) ∉ N :=
    (hprod.ae_iff (measurableSet_setOfPred.1 hN_meas.compl)).2 hprod_ae
  filter_upwards [hP_ae] with ω hω
  by_contra hnot
  exact hω (hN_sub hnot)

/-! ### Gaussian-shift $L^p$ continuity -/

private lemma gaussian_shift_compact_approx_bound
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {P : Measure Ω} {n : ℕ} {σ η m p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {g : EuclideanSpace ℝ (Fin n) → F} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ ε > 0, ε ≤ √(η / 2) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p) P ∧
        ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P < δ₀ := by
  have := hY.isProbabilityMeasure
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM (x : EuclideanSpace ℝ (Fin n)) : ‖g x‖ ≤ M := (hM₀ x).trans (le_max_left _ _)
  let Im : ℝ := ∫ ω, ‖W ω‖ ^ m ∂P
  let Im1 : ℝ := ∫ ω, ‖W ω‖ ^ (m + 1) ∂P
  have hWm_int : Integrable (fun ω ↦ ‖W ω‖ ^ m) P :=
    integrable_norm_rpow_hasLaw_gaussian (sq_pos_of_pos hσ) hm hW
  have hWm1_int : Integrable (fun ω ↦ ‖W ω‖ ^ (m + 1)) P :=
    integrable_norm_rpow_hasLaw_gaussian (sq_pos_of_pos hσ) (by linarith) hW
  have hIm_nn : 0 ≤ Im := integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) m
  have hIm1_nn : 0 ≤ Im1 := integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) (m + 1)
  let R : ℝ := max 1 (2 * ((2 * M) ^ p * Im1 + 1) / δ₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ρ : ℝ := (δ₀ / (2 * (Im + 1))) ^ (1 / p)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨η_uc, hη_uc, hg_unif⟩ := Metric.uniformContinuous_iff.1 hg_uc ρ hρ_pos
  let ε : ℝ := min (√(η / 2)) (η_uc / (2 * R))
  have hε_pos : 0 < ε := lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  refine ⟨ε, hε_pos, min_le_left _ _, fun r hr0 hrε ↦ ?_⟩
  have hdg_aes : AEStronglyMeasurable
      (fun ω ↦ ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ g (Y ω + r • W ω)) P :=
      aestronglyMeasurable_comp_aemeasurable hg_cont.stronglyMeasurable
        (hY.aemeasurable.add (hW.aemeasurable.const_smul r))
    have h2 : AEStronglyMeasurable (fun ω ↦ g (Y ω)) P :=
      aestronglyMeasurable_comp_aemeasurable hg_cont.stronglyMeasurable hY.aemeasurable
    exact aestronglyMeasurable_norm_rpow_mul hW.aemeasurable m p (h1.sub h2)
  have hdg_pt (ω : Ω) :
      ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ≤
        ρ ^ p * ‖W ω‖ ^ m + (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1) := by
    by_cases hW_le : ‖W ω‖ ≤ R
    · have hdist : dist (Y ω + r • W ω) (Y ω) < η_uc := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
        calc r * ‖W ω‖ ≤ ε * R := mul_le_mul hrε hW_le (norm_nonneg _) hε_pos.le
          _ ≤ (η_uc / (2 * R)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
          _ = η_uc / 2 := by field_simp [hR_pos.ne']
          _ < η_uc := half_lt_self hη_uc
      have hgnorm : ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ≤ ρ ^ p := by
        have hd : ‖g (Y ω + r • W ω) - g (Y ω)‖ < ρ := by
          simpa only [dist_eq_norm] using hg_unif hdist
        exact Real.rpow_le_rpow (norm_nonneg _) hd.le hp_pos.le
      have hterm1 : ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ≤ ρ ^ p * ‖W ω‖ ^ m := by
        rw [mul_comm (ρ ^ p)]
        exact mul_le_mul_of_nonneg_left hgnorm (Real.rpow_nonneg (norm_nonneg _) m)
      have hterm2 : 0 ≤ (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) p) (inv_nonneg.mpr hR_pos.le))
          (Real.rpow_nonneg (norm_nonneg _) (m + 1))
      linarith
    · push Not at hW_le
      have hW_pos : 0 < ‖W ω‖ := lt_trans hR_pos hW_le
      have hWm_le : ‖W ω‖ ^ m ≤ R⁻¹ * ‖W ω‖ ^ (m + 1) := by
        rw [Real.rpow_add_one hW_pos.ne']
        calc ‖W ω‖ ^ m = 1 * ‖W ω‖ ^ m := (one_mul _).symm
          _ ≤ (R⁻¹ * ‖W ω‖) * ‖W ω‖ ^ m := by
              gcongr
              rw [← div_eq_inv_mul, one_le_div hR_pos]
              exact hW_le.le
          _ = R⁻¹ * (‖W ω‖ ^ m * ‖W ω‖) := by ring
      have hgnorm : ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ≤ (2 * M) ^ p := by
        have htri : ‖g (Y ω + r • W ω) - g (Y ω)‖ ≤ 2 * M := by
          calc ‖g (Y ω + r • W ω) - g (Y ω)‖ ≤ ‖g (Y ω + r • W ω)‖ + ‖g (Y ω)‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring
        exact Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
      have hterm2 :
          ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ≤
            (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1) := by
        calc ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p
            ≤ (R⁻¹ * ‖W ω‖ ^ (m + 1)) * (2 * M) ^ p :=
              mul_le_mul hWm_le hgnorm (Real.rpow_nonneg (norm_nonneg _) p)
                (mul_nonneg (inv_nonneg.mpr hR_pos.le) (Real.rpow_nonneg (norm_nonneg _) (m + 1)))
          _ = (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1) := by ring
      have hterm1 : 0 ≤ ρ ^ p * ‖W ω‖ ^ m :=
        mul_nonneg (Real.rpow_nonneg hρ_pos.le p) (Real.rpow_nonneg (norm_nonneg _) m)
      linarith
  have hdg_dom_int :
      Integrable (fun ω ↦ ρ ^ p * ‖W ω‖ ^ m + (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1)) P :=
    (hWm_int.const_mul _).add (hWm1_int.const_mul _)
  have hdg_int : Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p) P := by
    refine hdg_dom_int.mono' hdg_aes (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    exact hdg_pt ω
  refine ⟨hdg_int, ?_⟩
  have h1 :
      ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P ≤
        ρ ^ p * Im + (2 * M) ^ p * R⁻¹ * Im1 := by
    calc ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P
        ≤ ∫ ω, (ρ ^ p * ‖W ω‖ ^ m + (2 * M) ^ p * R⁻¹ * ‖W ω‖ ^ (m + 1)) ∂P :=
          integral_mono hdg_int hdg_dom_int hdg_pt
      _ = ρ ^ p * Im + (2 * M) ^ p * R⁻¹ * Im1 := by
          rw [integral_add (hWm_int.const_mul _) (hWm1_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hρp : ρ ^ p * Im < δ₀ / 2 := by
    have hρ_eq : ρ ^ p = δ₀ / (2 * (Im + 1)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hρ_eq]
    calc (δ₀ / (2 * (Im + 1))) * Im
        < (δ₀ / (2 * (Im + 1))) * (Im + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one Im) (div_pos hδ₀ (mul_pos two_pos (by linarith)))
      _ = δ₀ / 2 := by field_simp [(by linarith : Im + 1 ≠ 0)]
  have hR_le : (2 * M) ^ p * R⁻¹ * Im1 < δ₀ / 2 := by
    have hR_ge : 2 * ((2 * M) ^ p * Im1 + 1) / δ₀ ≤ R := le_max_right _ _
    have hmul : (2 * M) ^ p * Im1 + 1 ≤ δ₀ * R / 2 := by
      rw [div_le_iff₀ hδ₀] at hR_ge
      rw [le_div_iff₀ two_pos]
      linarith
    calc (2 * M) ^ p * R⁻¹ * Im1 = ((2 * M) ^ p * Im1) / R := by ring
      _ < ((2 * M) ^ p * Im1 + 1) / R := by gcongr; linarith
      _ ≤ (δ₀ * R / 2) / R := by gcongr
      _ = δ₀ / 2 := by field_simp [hR_pos.ne']
  linarith

/-- **Gaussian-shift $L^p$ continuity (`ε`-`δ` form).** If `Y ~ N(μ, σ ^ 2 • 1)` and
`W ~ N(0, σ ^ 2 • 1)` are independent and `f` lies in
`L^p(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))` for `p ≥ 1` and `η > 0`, then for every
`m ≥ 0` and `δ > 0`, there exists `ε > 0` such that
`∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P < δ` for all `r ∈ [0, ε]`. -/
theorem gaussian_shift_continuity
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n : ℕ} {σ η m p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    ∀ δ > 0, ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P < δ := by
  have := hY.isProbabilityMeasure
  let γη := multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)
  obtain ⟨C, hC, hbound⟩ := uniform_gaussian_shift_bound (F := F) hσ hη hm hY hW hYW
  intro δ hδ
  let Kp : ℝ := 3 ^ p
  have hKp : 0 < Kp := by positivity
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ε_apx : ℝ := δ / (4 * Kp * (C + 1))
  have hε_apx : 0 < ε_apx := by positivity
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_integral_rpow_sub_le hp_pos hε_apx
  obtain ⟨ε, hε_pos, hεη, hdg_bound⟩ :=
    gaussian_shift_compact_approx_bound hσ hη hm hp hY hW hg_cont hg_supp
      (by positivity : 0 < δ / (2 * Kp))
  refine ⟨ε, hε_pos, fun r hr0 hrε ↦ ?_⟩
  have hrη : r ≤ √(η / 2) := hrε.trans hεη
  have h0η : (0 : ℝ) ≤ √(η / 2) := Real.sqrt_nonneg _
  let h : EuclideanSpace ℝ (Fin n) → F := f - g
  have hh_mem : MemLp h (ENNReal.ofReal p) γη := hf.sub hg_mem
  obtain ⟨hint_r, hle_r⟩ := hbound hp hh_mem hr0 hrη
  obtain ⟨hint_0, hle_0⟩ := hbound hp hh_mem le_rfl h0η
  obtain ⟨hdg_int, hdg_int_le⟩ := hdg_bound r hr0 hrε
  let rhsFn (ω : Ω) : ℝ :=
    Kp * (‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p +
      ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p + ‖W ω‖ ^ m * ‖h (Y ω)‖ ^ p)
  have hrhs_int : Integrable rhsFn P := by
    refine ((hint_r.add hdg_int).add ?_).const_mul Kp
    simpa only [zero_smul, add_zero] using hint_0
  have hf_pt (ω : Ω) : ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ≤ rhsFn ω := by
    have hsplit : f (Y ω + r • W ω) - f (Y ω) =
        h (Y ω + r • W ω) + (g (Y ω + r • W ω) - g (Y ω)) + (-h (Y ω)) := by
      simp only [h, Pi.sub_apply]
      abel
    have hnorm_le :
        ‖f (Y ω + r • W ω) - f (Y ω)‖ ≤
          ‖h (Y ω + r • W ω)‖ + ‖g (Y ω + r • W ω) - g (Y ω)‖ + ‖h (Y ω)‖ := by
      rw [hsplit]
      calc ‖h (Y ω + r • W ω) + (g (Y ω + r • W ω) - g (Y ω)) + -h (Y ω)‖
          ≤ ‖h (Y ω + r • W ω) + (g (Y ω + r • W ω) - g (Y ω))‖ + ‖-h (Y ω)‖ := norm_add_le _ _
        _ ≤ (‖h (Y ω + r • W ω)‖ + ‖g (Y ω + r • W ω) - g (Y ω)‖) + ‖h (Y ω)‖ := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_neg]
    have hrpow :
        ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ≤
          Kp * (‖h (Y ω + r • W ω)‖ ^ p + ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p + ‖h (Y ω)‖ ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le).trans
        (rpow_three_add_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hp_pos.le)
    calc ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p
        ≤ ‖W ω‖ ^ m * (Kp * (‖h (Y ω + r • W ω)‖ ^ p +
            ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p + ‖h (Y ω)‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (norm_nonneg _) m)
      _ = rhsFn ω := by simp only [rhsFn]; ring
  let f' := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'_ae : f =ᵐ[γη] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hfr_ae := ae_shift_eq_of_ae_inflated hσ hη hY hW hYW hf'_ae hr0 hrη
  have hf0_ae : (fun ω ↦ f (Y ω)) =ᵐ[P] fun ω ↦ f' (Y ω) := by
    simpa only [zero_smul, add_zero] using
      ae_shift_eq_of_ae_inflated hσ hη hY hW hYW hf'_ae le_rfl h0η
  have hf_aes : AEStronglyMeasurable (fun ω ↦ ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ f' (Y ω + r • W ω)) P :=
      aestronglyMeasurable_comp_aemeasurable hf'_sm
        (hY.aemeasurable.add (hW.aemeasurable.const_smul r))
    have h2 : AEStronglyMeasurable (fun ω ↦ f' (Y ω)) P :=
      aestronglyMeasurable_comp_aemeasurable hf'_sm hY.aemeasurable
    refine (aestronglyMeasurable_norm_rpow_mul hW.aemeasurable m p (h1.sub h2)).congr ?_
    filter_upwards [hfr_ae.symm, hf0_ae.symm] with ω h1 h2
    simp [h1, h2]
  have hf_int : Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p) P := by
    refine hrhs_int.mono' hf_aes (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    exact hf_pt ω
  have hle_sum :
      ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P ≤
        Kp * (C * ε_apx + ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P + C * ε_apx) := by
    have h0' : ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω)‖ ^ p ∂P ≤ C * ∫ u, ‖h u‖ ^ p ∂γη := by
      simpa only [zero_smul, add_zero] using hle_0
    have hint_0' : Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω)‖ ^ p) P := by
      simpa only [zero_smul, add_zero] using hint_0
    have h_err_int : ∫ u, ‖h u‖ ^ p ∂γη ≤ ε_apx := by
      simpa only [h, Pi.sub_apply] using hg_err
    calc ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P
        ≤ ∫ ω, rhsFn ω ∂P := integral_mono hf_int hrhs_int hf_pt
      _ = Kp * ((∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P +
            ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P) +
            ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω)‖ ^ p ∂P) := by
          simp only [rhsFn]
          rw [integral_const_mul,
            integral_add (f := fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p +
              ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p)
              (hint_r.add hdg_int) hint_0',
            integral_add hint_r hdg_int]
      _ ≤ Kp * ((C * ∫ u, ‖h u‖ ^ p ∂γη +
            ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P) +
            C * ∫ u, ‖h u‖ ^ p ∂γη) := by gcongr
      _ ≤ Kp * (C * ε_apx + ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P +
            C * ε_apx) := by
          gcongr
  have hCε : Kp * (2 * C * ε_apx) ≤ δ / 2 := by
    have hC1 : C ≤ C + 1 := by linarith
    calc Kp * (2 * C * ε_apx)
        ≤ Kp * (2 * (C + 1) * ε_apx) := by gcongr
      _ = δ / 2 := by
          simp only [ε_apx]
          field_simp [hKp.ne', (by linarith : C + 1 ≠ 0)]
          ring
  calc ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P
      ≤ Kp * (C * ε_apx + ∫ ω, ‖W ω‖ ^ m * ‖g (Y ω + r • W ω) - g (Y ω)‖ ^ p ∂P +
          C * ε_apx) := hle_sum
    _ < Kp * (C * ε_apx + δ / (2 * Kp) + C * ε_apx) := by gcongr
    _ = Kp * (2 * C * ε_apx) + δ / 2 := by field_simp [hKp.ne']; ring
    _ ≤ δ / 2 + δ / 2 := by gcongr
    _ = δ := add_halves δ

/-- **Gaussian-shift $L^p$ continuity (`Filter.Tendsto` supremum form).** For independent
Gaussian vectors `Y ~ N(μ, σ ^ 2 • 1)` and `W ~ N(0, σ ^ 2 • 1)` and
`f ∈ L^p(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))` with `p ≥ 1`, `m ≥ 0`, `η > 0`, `σ > 0`,
the supremum over `r ∈ [0, ε]` of `∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P`
tends to `0` as `ε → 0⁺`. -/
theorem tendsto_gaussian_shift_continuity
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n : ℕ} {σ η m p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀, hcont⟩ :=
    gaussian_shift_continuity hσ hη hm hp hY hW hYW hf (δ / 2) (half_pos hδ)
  refine ⟨ε₀, hε₀, fun ε hε_mem hε_dist ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := hε_mem
  have hε_lt : ε < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    exact hε_dist
  let I : ℝ → ℝ := fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P
  have hI_nonneg (r : ℝ) : 0 ≤ I r :=
    integral_nonneg fun ω ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) m)
      (Real.rpow_nonneg (norm_nonneg _) p)
  have hne : (I '' Set.Icc 0 ε).Nonempty := ⟨I 0, 0, ⟨le_rfl, hε_pos.le⟩, rfl⟩
  have hbdd : BddAbove (I '' Set.Icc 0 ε) := by
    refine ⟨δ / 2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hcont r hr.1 (hr.2.trans hε_lt.le)).le
  have hsSup_nonneg : 0 ≤ sSup (I '' Set.Icc 0 ε) :=
    (hI_nonneg 0).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hε_pos.le⟩, rfl⟩)
  have hsSup_le : sSup (I '' Set.Icc 0 ε) ≤ δ / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (hcont r hr.1 (hr.2.trans hε_lt.le)).le
  change |sSup (I '' Set.Icc 0 ε) - 0| < δ
  rw [sub_zero, abs_of_nonneg hsSup_nonneg]
  exact hsSup_le.trans_lt (half_lt_self hδ)

/-- `ℕ`-exponent version of `gaussian_shift_continuity` with `‖W ω‖ ^ m`
for `m : ℕ`. -/
theorem gaussian_shift_continuity_nat
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n m : ℕ} {σ η p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    ∀ δ > 0, ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P < δ := by
  simpa only [Real.rpow_natCast] using
    gaussian_shift_continuity hσ hη (Nat.cast_nonneg m) hp hY hW hYW hf

/-- `ℕ`-exponent version of `tendsto_gaussian_shift_continuity` with
`‖W ω‖ ^ m` for `m : ℕ`. -/
theorem tendsto_gaussian_shift_continuity_nat
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n m : ℕ} {σ η p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
  simpa only [Real.rpow_natCast] using
    tendsto_gaussian_shift_continuity hσ hη (Nat.cast_nonneg m) hp hY hW hYW hf

/-- `ℕ`-exponent version of `gaussian_shift_continuity` with both
`m : ℕ` and `p : ℕ` (`1 ≤ p`). -/
theorem gaussian_shift_continuity_npow
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n m p : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f p (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    ∀ δ > 0, ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P < δ := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hf_real :
      MemLp f (ENNReal.ofReal (p : ℝ)) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
    simpa only [ENNReal.ofReal_natCast] using hf
  simpa only [Real.rpow_natCast] using
    gaussian_shift_continuity hσ hη (Nat.cast_nonneg m) hp_real hY hW hYW hf_real

/-- `ℕ`-exponent version of `tendsto_gaussian_shift_continuity` with both
`m : ℕ` and `p : ℕ` (`1 ≤ p`). -/
theorem tendsto_gaussian_shift_continuity_npow
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {n m p : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f p (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hf_real :
      MemLp f (ENNReal.ofReal (p : ℝ)) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) := by
    simpa only [ENNReal.ofReal_natCast] using hf
  simpa only [Real.rpow_natCast] using
    tendsto_gaussian_shift_continuity hσ hη (Nat.cast_nonneg m) hp_real hY hW hYW hf_real

/-! ### Matrix-Frobenius specializations -/

section MatrixFrobenius

open scoped Matrix.Norms.Frobenius

/-- Matrix-Frobenius specialization of `uniform_gaussian_shift_bound` for
`Matrix ι₁ ι₂ ℝ` equipped with `Matrix.frobeniusNormedAddCommGroup`. -/
theorem uniform_gaussian_shift_bound_matrix
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    {P : Measure Ω} {n : ℕ} {σ η m : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C ≥ 0, ∀ {p : ℝ}, 1 ≤ p →
      ∀ {h : EuclideanSpace ℝ (Fin n) → Matrix ι₁ ι₂ ℝ},
        MemLp h (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) →
        ∀ {r : ℝ}, 0 ≤ r → r ≤ √(η / 2) →
          Integrable (fun ω ↦ ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p) P ∧
            ∫ ω, ‖W ω‖ ^ m * ‖h (Y ω + r • W ω)‖ ^ p ∂P ≤
              C * ∫ u, ‖h u‖ ^ p ∂(multivariateGaussian μ (((1 + η) * σ ^ 2) • 1)) :=
  uniform_gaussian_shift_bound hσ hη hm hY hW hYW

/-- Matrix-Frobenius specialization of `gaussian_shift_continuity` for
`Matrix ι₁ ι₂ ℝ` equipped with `Matrix.frobeniusNormedAddCommGroup`. -/
theorem gaussian_shift_continuity_matrix
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    {P : Measure Ω} {n : ℕ} {σ η m p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → Matrix ι₁ ι₂ ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    ∀ δ > 0, ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P < δ :=
  gaussian_shift_continuity hσ hη hm hp hY hW hYW hf

/-- Matrix-Frobenius specialization of `tendsto_gaussian_shift_continuity` for
`Matrix ι₁ ι₂ ℝ` equipped with `Matrix.frobeniusNormedAddCommGroup`. -/
theorem tendsto_gaussian_shift_continuity_matrix
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    {P : Measure Ω} {n : ℕ} {σ η m p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hm : 0 ≤ m) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → Matrix ι₁ ι₂ ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) :=
  tendsto_gaussian_shift_continuity hσ hη hm hp hY hW hYW hf

/-- Matrix-Frobenius `ℕ`-exponent specialization (`m : ℕ`) of
`tendsto_gaussian_shift_continuity`. -/
theorem tendsto_gaussian_shift_continuity_matrix_nat
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    {P : Measure Ω} {n m : ℕ} {σ η p : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → Matrix ι₁ ι₂ ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) :=
  tendsto_gaussian_shift_continuity_nat hσ hη hp hY hW hYW hf

/-- Matrix-Frobenius `ℕ`-exponent specialization (`m, p : ℕ`, `1 ≤ p`) of
`tendsto_gaussian_shift_continuity`. -/
theorem tendsto_gaussian_shift_continuity_matrix_npow
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    {P : Measure Ω} {n m p : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hp : 1 ≤ p)
    {μ : EuclideanSpace ℝ (Fin n)} {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    {f : EuclideanSpace ℝ (Fin n) → Matrix ι₁ ι₂ ℝ}
    (hf : MemLp f p (multivariateGaussian μ (((1 + η) * σ ^ 2) • 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sSup ((fun r ↦ ∫ ω, ‖W ω‖ ^ m * ‖f (Y ω + r • W ω) - f (Y ω)‖ ^ p ∂P) ''
        Set.Icc 0 ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) :=
  tendsto_gaussian_shift_continuity_npow hσ hη hp hY hW hYW hf

end MatrixFrobenius

end Papers.arxiv_2608_08089
