module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import Papers.arxiv_2606_03018.ErdosRenyiConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-!
# Hotelling Sample Correlation Concentration and Gaussian Rotational Invariance

Formalization of Sections 6.7 and 6.8 of Park, Ye, and Chen (`arXiv:2606.03018v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
bridge hypotheses.

## Formalization Notes

* Section 6.7 (`main.tex` line 1371, `arXiv:2606.03018v1`): for `0 < ε < ρ`,
  `(1 + ρ)^2 (1 - ρ)^(-1/2) + (1 - ρ^2)^(-1) > 2 (1 - ρ)^(-1)` at `ρ = 1 / 2`, and the lower
  tail `(-1, ρ - ε)` also includes `(-1, 0)`. See `hotelling_line1371_prefactor_counterexample`
  and `hotelling_two_sided_tail_integral_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_03018

/-! ### Section 6.7: Hotelling's Sample Correlation Density and Tail Concentration -/

/-- Hotelling's sample correlation probability density $f_n(r \mid \rho)$ (`main.tex` L1261). -/
noncomputable def hotellingDensity (n : ℕ) (ρ r : ℝ) : ℝ :=
  ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
    (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) *
    (1 - ρ ^ 2) ^ ((n : ℝ) / 2) * (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
    (1 - ρ * r) ^ (-(n : ℝ) + 1 / 2) *
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2)

theorem hotellingDensity_def (n : ℕ) (ρ r : ℝ) :
    hotellingDensity n ρ r =
      ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
        (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) *
        (1 - ρ ^ 2) ^ ((n : ℝ) / 2) * (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (1 - ρ * r) ^ (-(n : ℝ) + 1 / 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2) := by
  rfl

private lemma hotellingDensity_neg (n : ℕ) (ρ r : ℝ) :
    hotellingDensity n (-ρ) (-r) = hotellingDensity n ρ r := by
  simp only [hotellingDensity_def, neg_sq, neg_mul_neg]

private lemma hypergeom_coeff_bounds (n k : ℕ) :
    0 ≤ ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ k).eval ((n : ℝ) + 1 / 2))⁻¹) ∧
    ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ k).eval ((n : ℝ) + 1 / 2))⁻¹) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hden : 0 < ((k : ℝ) + 1) * ((n : ℝ) + 1 / 2 + k) := by positivity
    have hsucc : (((k + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) *
        ((ascPochhammer ℝ (k + 1)).eval ((n : ℝ) + 1 / 2))⁻¹) =
        ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ k).eval ((n : ℝ) + 1 / 2))⁻¹) *
          (((1 / 2 : ℝ) + k) * ((1 / 2 : ℝ) + k) / (((k : ℝ) + 1) * ((n : ℝ) + 1 / 2 + k))) := by
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        ascPochhammer_succ_eval, div_eq_mul_inv, mul_inv_rev]; ring
    have hrat : ((1 / 2 : ℝ) + k) * ((1 / 2 : ℝ) + k) /
        (((k : ℝ) + 1) * ((n : ℝ) + 1 / 2 + k)) ≤ 1 := by
      rw [div_le_one hden]
      exact mul_le_mul (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        (by positivity)
    rw [hsucc]
    exact ⟨mul_nonneg ih0 (div_nonneg (by positivity) hden.le),
      (mul_le_mul ih1 hrat (div_nonneg (by positivity) hden.le) zero_le_one).trans_eq (mul_one 1)⟩

/-- Nonnegativity of `₂F₁(1/2, 1/2; n + 1/2; x)` for `x ≥ 0` (`main.tex` line 1273). -/
theorem ordinaryHypergeometric_half_half_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) x := by
  rw [ordinaryHypergeometric_eq_tsum]
  exact tsum_nonneg fun k ↦
    by rw [smul_eq_mul]; exact mul_nonneg (hypergeom_coeff_bounds n k).1 (pow_nonneg hx0 k)

/-- Geometric comparison bound `₂F₁(1/2, 1/2; n + 1/2; x) ≤ (1 - x)⁻¹` for `0 ≤ x < 1`
(`main.tex` line 1273). -/
theorem ordinaryHypergeometric_half_half_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) x ≤ (1 - x)⁻¹ := by
  rw [ordinaryHypergeometric_eq_tsum]; simp_rw [smul_eq_mul]
  have hgeom := summable_geometric_of_lt_one hx0 hx1
  have hle : ∀ k : ℕ, ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ k).eval ((n : ℝ) + 1 / 2))⁻¹) * x ^ k ≤ x ^ k := fun k ↦ by
    simpa using mul_le_mul_of_nonneg_right (hypergeom_coeff_bounds n k).2 (pow_nonneg hx0 k)
  exact ((Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hypergeom_coeff_bounds n k).1
    (pow_nonneg hx0 k)) hle hgeom).tsum_le_tsum hle hgeom).trans_eq
    (tsum_geometric_of_lt_one hx0 hx1)

/-- Uniform upper bound `₂F₁(1/2, 1/2; n + 1/2; (1 + rρ)/2) ≤ 2 / (1 - ρ)` (`main.tex` L1273). -/
theorem ordinaryHypergeometric_half_half_corr_le (n : ℕ) {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2) ≤
      2 / (1 - ρ) := by
  have h1 : -ρ ≤ r * ρ := by nlinarith [hr.1]
  have h2 : r * ρ ≤ ρ := by nlinarith [hr.2]
  exact (ordinaryHypergeometric_half_half_le n (by linarith) (by linarith)).trans
    ((inv_anti₀ (by linarith) (by linarith : (1 - ρ) / 2 ≤ 1 - (1 + r * ρ) / 2)).trans_eq
      (inv_div _ _))

/-- Gamma ratio bound `Γ(n) / Γ(n + 1/2) ≤ 2 / √n` for `1 ≤ n` (`main.tex` line 1312). -/
theorem gamma_nat_div_gamma_add_half_le {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2) ≤ 2 / Real.sqrt (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Real.Gamma_one, Real.sqrt_one, div_one]
    have hg : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
      rw [add_comm (1 : ℝ) (1 / 2 : ℝ), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hg, div_div_eq_mul_div, one_mul]
    exact div_le_self zero_le_two (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_h : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, Real.Gamma_add_one hm_pos.ne',
      show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hm_h.ne',
      mul_div_mul_comm]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [show (m : ℝ) / ((m : ℝ) + 1 / 2) * (2 / Real.sqrt (m : ℝ)) =
        2 * Real.sqrt (m : ℝ) / ((m : ℝ) + 1 / 2) by
      calc _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / ((m : ℝ) + 1 / 2) *
            (2 / Real.sqrt (m : ℝ)) := by rw [Real.mul_self_sqrt hm_pos.le]
        _ = _ := by field_simp [hsm.ne', hm_h.ne'], div_le_div_iff₀ hm_h hsm1]
    have hpr : Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 / 2 := by
      rw [← Real.sqrt_mul hm_pos.le, Real.sqrt_le_left hm_h.le]; nlinarith
    linarith

/-- Uniform Gamma prefactor bound `(n - 1) Γ(n) / (√(n - 3) Γ(n + 1/2)) ≤ 3` (`main.tex` L1312). -/
theorem hotellingGammaPrefactor_le {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) - 1) * Real.Gamma (n : ℝ) /
      (Real.sqrt ((n : ℝ) - 3) * Real.Gamma ((n : ℝ) + 1 / 2)) ≤ 3 := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hsub3 : 0 < (n : ℝ) - 3 := by linarith
  have h1 : ((n : ℝ) - 1) * Real.Gamma (n : ℝ) /
      (Real.sqrt ((n : ℝ) - 3) * Real.Gamma ((n : ℝ) + 1 / 2)) ≤
      ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) - 3) * (2 / Real.sqrt (n : ℝ)) := by
    rw [← div_mul_div_comm]
    exact mul_le_mul_of_nonneg_left (gamma_nat_div_gamma_add_half_le (by omega))
      (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  refine h1.trans ?_
  rw [show ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) - 3) * (2 / Real.sqrt (n : ℝ)) =
    2 * ((n : ℝ) - 1) / (Real.sqrt ((n : ℝ) - 3) * Real.sqrt (n : ℝ)) by ring,
    div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hsub3) (Real.sqrt_pos.mpr (by linarith)))]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hsub3.le, Real.sq_sqrt (by linarith)]; nlinarith

private lemma lintegral_gaussianPDFReal_tail_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ}
    (hε : 0 ≤ ε) (upper : Bool) :
    ∫⁻ x in (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)),
        ENNReal.ofReal (gaussianPDFReal μ v x) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < v := hv
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal μ v) (gaussianReal μ v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hreal : (gaussianReal μ v).real (if upper then Set.Ici (μ + ε) else Set.Iic (μ - ε)) ≤
      Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
    cases upper
    · let t : ℝ := -(ε / (v : ℝ))
      refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := gaussianReal μ v) (X := id)
        (μ - ε) (neg_nonpos.mpr (div_nonneg hε hv_pos.le))
        (integrable_exp_mul_gaussianReal t)).trans_eq ?_
      rw [mgf_gaussianReal hlaw t, ← Real.exp_add]
      congr 1; dsimp [t]; field_simp [hv_pos.ne']; ring
    · let t : ℝ := ε / (v : ℝ)
      refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := gaussianReal μ v) (X := id)
        (μ + ε) (div_nonneg hε hv_pos.le) (integrable_exp_mul_gaussianReal t)).trans_eq ?_
      rw [mgf_gaussianReal hlaw t, ← Real.exp_add]
      congr 1; dsimp [t]; field_simp [hv_pos.ne']; ring
  have hsub : (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)) ⊆
      (if upper then Set.Ici (μ + ε) else Set.Iic (μ - ε)) := by
    cases upper <;> [exact Set.Iio_subset_Iic_self; exact Set.Ioi_subset_Ici_self]
  calc ∫⁻ x in (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)),
          ENNReal.ofReal (gaussianPDFReal μ v x)
      = gaussianReal μ v (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)) := by
          rw [gaussianReal_apply _ hv.ne']; rfl
    _ ≤ gaussianReal μ v (if upper then Set.Ici (μ + ε) else Set.Iic (μ - ε)) := measure_mono hsub
    _ = ENNReal.ofReal
          ((gaussianReal μ v).real (if upper then Set.Ici (μ + ε) else Set.Iic (μ - ε))) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) := ENNReal.ofReal_le_ofReal hreal

/-- Lebesgue upper tail bound for `gaussianPDFReal μ v` on `Set.Ioi (μ + ε)`. -/
theorem lintegral_gaussianPDFReal_Ioi_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫⁻ x in Set.Ioi (μ + ε), ENNReal.ofReal (gaussianPDFReal μ v x) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) :=
  lintegral_gaussianPDFReal_tail_le μ hv hε true

/-- Bochner upper tail integral bound for `gaussianPDFReal μ v` on `Set.Ioi (μ + ε)`. -/
theorem setIntegral_gaussianPDFReal_Ioi_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∫ x in Set.Ioi (μ + ε), gaussianPDFReal μ v x ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hlint := lintegral_gaussianPDFReal_Ioi_le μ hv hε
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ v).restrict
    (ae_of_all _ (gaussianPDFReal_nonneg μ v))] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint

/-- Bochner lower tail integral bound for `gaussianPDFReal μ v` on `Set.Iio (μ - ε)`. -/
theorem setIntegral_gaussianPDFReal_Iio_le (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∫ x in Set.Iio (μ - ε), gaussianPDFReal μ v x ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hlint : ∫⁻ x in Set.Iio (μ - ε), ENNReal.ofReal (gaussianPDFReal μ v x) ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) :=
    lintegral_gaussianPDFReal_tail_le μ hv hε false
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ v).restrict
    (ae_of_all _ (gaussianPDFReal_nonneg μ v))] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint

private lemma setIntegral_exp_neg_sq_div_le (μ : ℝ) {v : ℝ} (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε)
    (upper : Bool) :
    ∫ x in (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)),
        Real.exp (-(x - μ) ^ 2 / (2 * v)) ≤
      Real.sqrt (2 * Real.pi * v) * Real.exp (-ε ^ 2 / (2 * v)) := by
  let v' : ℝ≥0 := ⟨v, hv.le⟩
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
  have hfun : (fun x ↦ gaussianPDFReal μ v' x) =
      fun x ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)) := by
    ext x; rw [gaussianPDFReal_def]; rfl
  have hint : ∫ x in (if upper then Set.Ioi (μ + ε) else Set.Iio (μ - ε)), gaussianPDFReal μ v' x ≤
      Real.exp (-ε ^ 2 / (2 * v)) := by
    cases upper
    · exact setIntegral_gaussianPDFReal_Iio_le μ (v := v') hv hε
    · exact setIntegral_gaussianPDFReal_Ioi_le μ (v := v') hv hε
  rw [hfun, integral_const_mul] at hint
  rw [← one_mul (∫ x in _, _), ← mul_inv_cancel₀ hsqrt.ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left hint hsqrt.le

private lemma exp_neg_mul_div_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    Real.exp (-a / (2 * b)) ≤ Real.exp (-a / (2 * c)) := by
  apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ha (by positivity) (by linarith)

private lemma hotelling_kernel_amgm_le {m : ℕ} {ρ r : ℝ} (hρ_abs : |ρ| < 1)
    (hr_abs : |r| < 1) :
    (1 - ρ ^ 2) ^ ((m : ℝ) / 2) * (1 - r ^ 2) ^ ((m : ℝ) / 2) * (1 - ρ * r) ^ (-(m : ℝ)) ≤
      Real.exp (-(m : ℝ) * (r - ρ) ^ 2 / (2 * (1 - ρ * r))) := by
  have hρ_b := abs_lt.mp hρ_abs; have hr_b := abs_lt.mp hr_abs
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1ρr : 0 < 1 - ρ * r := by nlinarith
  rw [show (1 - ρ ^ 2) ^ ((m : ℝ) / 2) = (Real.sqrt (1 - ρ ^ 2)) ^ m by
      symm; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1ρ2.le]; ring_nf,
    show (1 - r ^ 2) ^ ((m : ℝ) / 2) = (Real.sqrt (1 - r ^ 2)) ^ m by
      symm; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1r2.le]; ring_nf,
    show (1 - ρ * r) ^ (-(m : ℝ)) = (1 - ρ * r)⁻¹ ^ m by
      symm; rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul h1ρr.le]; ring_nf,
    ← mul_pow, ← mul_pow]
  have hamgm : 2 * Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - r ^ 2) ≤ (1 - ρ ^ 2) + (1 - r ^ 2) := by
    have h := two_mul_le_add_sq (Real.sqrt (1 - ρ ^ 2)) (Real.sqrt (1 - r ^ 2))
    rwa [Real.sq_sqrt h1ρ2.le, Real.sq_sqrt h1r2.le] at h
  have hbase_le : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - r ^ 2) * (1 - ρ * r)⁻¹ ≤
      1 - (r - ρ) ^ 2 / (2 * (1 - ρ * r)) := by
    rw [← show ((1 - ρ ^ 2) + (1 - r ^ 2)) / (2 * (1 - ρ * r)) =
        1 - (r - ρ) ^ 2 / (2 * (1 - ρ * r)) by field_simp [h1ρr.ne']; ring,
      le_div_iff₀ (by positivity)]
    have heq : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - r ^ 2) * (1 - ρ * r)⁻¹ *
        (2 * (1 - ρ * r)) = 2 * Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - r ^ 2) := by
      field_simp [h1ρr.ne']
    linarith
  have hbase_exp : 1 - (r - ρ) ^ 2 / (2 * (1 - ρ * r)) ≤
      Real.exp (-(r - ρ) ^ 2 / (2 * (1 - ρ * r))) := by
    have h := Real.add_one_le_exp (-(r - ρ) ^ 2 / (2 * (1 - ρ * r)))
    rw [neg_div] at h ⊢; linarith
  refine ((pow_le_pow_left₀ (by positivity) hbase_le m).trans
    (pow_le_pow_left₀ (le_trans (by positivity) hbase_le) hbase_exp m)).trans_eq ?_
  rw [← Real.exp_nat_mul]; ring_nf

private lemma hotelling_pointwise_exp_bound {n : ℕ} (hn : 4 ≤ n) {ρ r a num : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hr_abs : |r| < 1) (ha_pos : 0 < a) (ha_le : a ≤ 1 - ρ * r)
    (_hnum_pos : 0 < num) (hnum_ge : 1 - ρ * r ≤ num) :
    hotellingDensity n ρ r ≤ (2 / (1 - ρ)) * (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
        (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) *
      ((1 - ρ ^ 2) ^ (3 / 2 : ℝ) * a ^ (-(5 / 2 : ℝ))) *
      Real.exp (-((n - 3 : ℕ) : ℝ) * (r - ρ) ^ 2 / (2 * num)) := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hm_eq : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr_b := abs_lt.mp hr_abs
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1ρr : 0 < 1 - ρ * r := by nlinarith
  have hg1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hhyper := ordinaryHypergeometric_half_half_corr_le n hρ0 hρ1 ⟨hr_b.1.le, hr_b.2.le⟩
  have hsplit1 : (1 - ρ ^ 2) ^ ((n : ℝ) / 2) =
      (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add h1ρ2, hm_eq]; congr 1; ring
  have hsplit2 : (1 - ρ * r) ^ (-(n : ℝ) + 1 / 2) =
      (1 - ρ * r) ^ (-(5 / 2 : ℝ)) * (1 - ρ * r) ^ (-((n - 3 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add h1ρr, hm_eq]; congr 1; ring
  have hamgm := hotelling_kernel_amgm_le (m := n - 3) (abs_lt.mpr ⟨by linarith, hρ1⟩) hr_abs
  have hrpow : (1 - ρ * r) ^ (-(5 / 2 : ℝ)) ≤ a ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha_pos ha_le (by norm_num)
  have hexp : Real.exp (-((n - 3 : ℕ) : ℝ) * (r - ρ) ^ 2 / (2 * (1 - ρ * r))) ≤
      Real.exp (-((n - 3 : ℕ) : ℝ) * (r - ρ) ^ 2 / (2 * num)) := by
    simp only [neg_mul]; exact exp_neg_mul_div_le (by positivity) h1ρr hnum_ge
  rw [hotellingDensity_def, hsplit1, hsplit2]
  have hrew : ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
      (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) *
      ((1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2)) *
      (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
      ((1 - ρ * r) ^ (-(5 / 2 : ℝ)) * (1 - ρ * r) ^ (-((n - 3 : ℕ) : ℝ))) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2) =
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2) *
        (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
          (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) *
        ((1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ * r) ^ (-(5 / 2 : ℝ))) *
        ((1 - ρ ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) * (1 - r ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) *
          (1 - ρ * r) ^ (-((n - 3 : ℕ) : ℝ))) := by rw [hm_eq]; ring
  rw [hrew]
  have hker_nn : 0 ≤ (1 - ρ ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) *
      (1 - r ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) * (1 - ρ * r) ^ (-((n - 3 : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h1ρ2.le _) (Real.rpow_nonneg h1r2 _))
      (Real.rpow_nonneg h1ρr.le _)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgam_nn : 0 ≤ ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
      (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) :=
    mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (div_nonneg hg1.le hg2.le)
  have hcore_nn : 0 ≤ (2 / (1 - ρ)) * (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
      (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) :=
    mul_nonneg (div_nonneg zero_le_two h1ρ.le) hgam_nn
  have hmid_nn : 0 ≤ (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ * r) ^ (-(5 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h1ρ2.le _) (Real.rpow_nonneg h1ρr.le _)
  calc _ ≤ (2 / (1 - ρ)) * (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
          (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) *
        ((1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ * r) ^ (-(5 / 2 : ℝ))) *
        ((1 - ρ ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) * (1 - r ^ 2) ^ (((n - 3 : ℕ) : ℝ) / 2) *
          (1 - ρ * r) ^ (-((n - 3 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhyper hgam_nn) hmid_nn) hker_nn
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow
        (Real.rpow_nonneg h1ρ2.le _)) hcore_nn) (hamgm.trans hexp) hker_nn
        (mul_nonneg hcore_nn (mul_nonneg (Real.rpow_nonneg h1ρ2.le _)
          (Real.rpow_nonneg ha_pos.le _)))

private lemma measurable_hotellingDensity (n : ℕ) (ρ : ℝ) : Measurable (hotellingDensity n ρ) := by
  unfold hotellingDensity
  have hhyper : Measurable (fun r : ℝ ↦
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((1 + r * ρ) / 2)) := by
    simp_rw [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
    exact Measurable.tsum fun k ↦ (by fun_prop : Continuous fun r : ℝ ↦
      ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1 / 2))⁻¹) * ((1 + r * ρ) / 2) ^ k).measurable
  exact (((((measurable_const (a := ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
    (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) *
    (1 - ρ ^ 2) ^ ((n : ℝ) / 2))).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (((n : ℝ) - 3) / 2))).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
        (-(n : ℝ) + 1 / 2)))).mul hhyper)

private lemma hotellingDensity_nonneg {n : ℕ} (hn : 4 ≤ n) {ρ r : ℝ} (hρ : |ρ| < 1)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ hotellingDensity n ρ r := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hg1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hρ_b := abs_lt.mp hρ
  have h1ρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1ρr : 0 ≤ 1 - ρ * r := by nlinarith [hr.1, hr.2]
  have hhyp : 0 ≤ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2)
      ((1 + r * ρ) / 2) :=
    ordinaryHypergeometric_half_half_nonneg n (by nlinarith [hr.1, hr.2])
  rw [hotellingDensity_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (by linarith) (by positivity)) (div_nonneg hg1.le hg2.le))
    (Real.rpow_nonneg h1ρ2 _)) (Real.rpow_nonneg h1r2 _)) (Real.rpow_nonneg h1ρr _)) hhyp

private lemma integrableOn_hotellingDensity {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ : |ρ| < 1) :
    IntegrableOn (hotellingDensity n ρ) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hg1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1ρ : 0 < 1 - |ρ| := sub_pos.mpr hρ
  let C : ℝ := ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
    (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) * (1 - ρ ^ 2) ^ ((n : ℝ) / 2) * 1 *
    (1 - |ρ|) ^ (-(n : ℝ) + 1 / 2) * (2 / (1 - |ρ|))
  refine IntegrableOn.of_bound (by simp) (measurable_hotellingDensity n ρ).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (hotellingDensity_nonneg hn hρ ⟨hr.1.le, hr.2.le⟩)]
  have hrpow1 : (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) ≤ 1 :=
    Real.rpow_le_one (by nlinarith [hr.1, hr.2]) (by nlinarith [sq_nonneg r]) (by linarith)
  have h_abs : |r * ρ| ≤ |ρ| := (abs_mul r ρ).symm ▸
    (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hr.1.le, hr.2.le⟩) (abs_nonneg ρ)).trans_eq
      (one_mul _)
  have h1ρr_le : 1 - |ρ| ≤ 1 - ρ * r := by
    have := le_abs_self (r * ρ); rw [mul_comm r ρ] at this h_abs; linarith
  have hrpow2 : (1 - ρ * r) ^ (-(n : ℝ) + 1 / 2) ≤ (1 - |ρ|) ^ (-(n : ℝ) + 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos h1ρ h1ρr_le (by linarith)
  have hhyp : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2)
      ((1 + r * ρ) / 2) ≤ 2 / (1 - |ρ|) := by
    have hlo : -|ρ| ≤ r * ρ := by linarith [neg_le_abs (r * ρ), h_abs]
    have hhi : r * ρ ≤ |ρ| := (le_abs_self _).trans h_abs
    exact (ordinaryHypergeometric_half_half_le n (by linarith) (by linarith)).trans
      ((inv_anti₀ (by positivity) (by linarith : (1 - |ρ|) / 2 ≤ 1 - (1 + r * ρ) / 2)).trans_eq
        (inv_div _ _))
  have h1ρ2_nn : 0 ≤ (1 - ρ ^ 2) ^ ((n : ℝ) / 2) :=
    Real.rpow_nonneg (by have := abs_lt.mp hρ; nlinarith) _
  have hpre_nn : 0 ≤ ((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
      (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2)) * (1 - ρ ^ 2) ^ ((n : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
      (div_nonneg hg1.le hg2.le)) h1ρ2_nn
  have hrpow2_nn : 0 ≤ (1 - ρ * r) ^ (-(n : ℝ) + 1 / 2) :=
    Real.rpow_nonneg (lt_of_lt_of_le h1ρ h1ρr_le).le _
  have h1ρ_pow_nn : 0 ≤ (1 - |ρ|) ^ (-(n : ℝ) + 1 / 2) := Real.rpow_nonneg h1ρ.le _
  have hhyp_nn : 0 ≤ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) ((n : ℝ) + 1 / 2)
      ((1 + r * ρ) / 2) :=
    ordinaryHypergeometric_half_half_nonneg n (by
      have hlo : -|ρ| ≤ r * ρ := by linarith [neg_le_abs (r * ρ), h_abs]
      linarith)
  rw [hotellingDensity_def]; dsimp [C]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 hpre_nn) hrpow2 hrpow2_nn
    (mul_nonneg hpre_nn zero_le_one)) hhyp hhyp_nn
    (mul_nonneg (mul_nonneg hpre_nn zero_le_one) h1ρ_pow_nn)

private lemma hotelling_tail_reduce {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {ε c num : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hnum : 0 < num) {S : Set ℝ}
    (hmS : MeasurableSet S) (hS_U : S ⊆ Set.Ioo (-1 : ℝ) 1) (upper : Bool)
    (hS_tail : S ⊆ if upper then Set.Ioi (ρ + ε) else Set.Iio (ρ - ε))
    (hpt : ∀ r ∈ S, hotellingDensity n ρ r ≤ (2 / (1 - ρ)) *
      (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
        (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) *
      c * Real.exp (-((n - 3 : ℕ) : ℝ) * (r - ρ) ^ 2 / (2 * num))) :
    ∫ r in S, hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (c * Real.sqrt num) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * num)) := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let v : ℝ := num / ((n - 3 : ℕ) : ℝ); have hv : 0 < v := div_pos hnum hm_pos
  let A : ℝ := (2 / (1 - ρ)) * (((n : ℝ) - 1) / Real.sqrt (2 * Real.pi) *
    (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2))) * c
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hg1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hA_nn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (div_nonneg zero_le_two h1ρ.le)
      (mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
        (div_nonneg hg1.le hg2.le))) hc
  let T := if upper then Set.Ioi (ρ + ε) else Set.Iio (ρ - ε)
  have hmT : MeasurableSet T := by cases upper <;> simp [T, measurableSet_Ioi, measurableSet_Iio]
  have hg_int : IntegrableOn (fun r ↦ A * Real.exp (-(r - ρ) ^ 2 / (2 * v))) T volume := by
    let v' : ℝ≥0 := ⟨v, hv.le⟩
    have hfn : (fun r ↦ A * Real.exp (-(r - ρ) ^ 2 / (2 * v))) =
        fun r ↦ (A * Real.sqrt (2 * Real.pi * v)) * gaussianPDFReal ρ v' r := by
      ext r; have hs : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
      rw [gaussianPDFReal_def]; change _ = A * Real.sqrt (2 * Real.pi * v) *
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(r - ρ) ^ 2 / (2 * v)))
      field_simp [hs.ne']
    rw [hfn]; exact (integrable_gaussianPDFReal ρ v').restrict.const_mul _
  have hpt' : ∀ r ∈ S, hotellingDensity n ρ r ≤ A * Real.exp (-(r - ρ) ^ 2 / (2 * v)) := by
    intro r hr; refine (hpt r hr).trans_eq ?_
    rw [show -((n - 3 : ℕ) : ℝ) * (r - ρ) ^ 2 / (2 * num) = -(r - ρ) ^ 2 / (2 * v) by
      dsimp [v]; field_simp [hm_pos.ne', hnum.ne']]
  have hint_le : ∫ r in S, hotellingDensity n ρ r ≤
      A * ∫ r in T, Real.exp (-(r - ρ) ^ 2 / (2 * v)) := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_on ((integrableOn_hotellingDensity hn (abs_lt.mpr
      ⟨by linarith, hρ1⟩)).mono_set hS_U) (hg_int.mono_set hS_tail) hmS hpt').trans
      (setIntegral_mono_set hg_int (ae_restrict_of_forall_mem hmT fun _ _ ↦ by positivity)
        (Filter.EventuallySubset.of_subset hS_tail))
  have hg_tail := setIntegral_exp_neg_sq_div_le ρ hv hε upper
  have hsqrt_v : Real.sqrt (2 * Real.pi * v) =
      Real.sqrt (2 * Real.pi) * Real.sqrt num / Real.sqrt ((n - 3 : ℕ) : ℝ) := by
    dsimp [v]; rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hexp_v : Real.exp (-ε ^ 2 / (2 * v)) =
      Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * num)) := by
    dsimp [v]; congr 1; field_simp [hm_pos.ne', hnum.ne']
  have hm_cast : Real.sqrt ((n - 3 : ℕ) : ℝ) = Real.sqrt ((n : ℝ) - 3) := by
    congr 1; rw [Nat.cast_sub (by omega)]; norm_num
  have hsqrt_2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_m : 0 < Real.sqrt ((n : ℝ) - 3) := Real.sqrt_pos.mpr (by linarith)
  have hgam := hotellingGammaPrefactor_le hn
  have hsimp : A * (Real.sqrt (2 * Real.pi * v) * Real.exp (-ε ^ 2 / (2 * v))) =
      (2 / (1 - ρ)) * (((n : ℝ) - 1) * Real.Gamma (n : ℝ) /
        (Real.sqrt ((n : ℝ) - 3) * Real.Gamma ((n : ℝ) + 1 / 2))) *
        (c * Real.sqrt num) * Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * num)) := by
    rw [hsqrt_v, hexp_v, hm_cast]; dsimp [A]
    field_simp [hsqrt_2pi.ne', hsqrt_m.ne']
  refine (hint_le.trans (mul_le_mul_of_nonneg_left hg_tail hA_nn)).trans ?_; rw [hsimp]; gcongr

/-- Case (i) of Hotelling's tail integral bound (`main.tex` lines 1269–1311). -/
theorem hotelling_upper_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ r in Set.Ioo (ρ + ε) 1, hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 - ρ ^ 2))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  refine (hotelling_tail_reduce hn hρ0 hρ1 hε (by positivity) h1ρ2 measurableSet_Ioo
    (fun _ hr ↦ ⟨by linarith [hr.1], hr.2⟩) true Set.Ioo_subset_Ioi_self fun r hr ↦
      hotelling_pointwise_exp_bound hn hρ0 hρ1 (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩) h1ρ
        (by nlinarith [hr.2]) h1ρ2 (by nlinarith [hr.1])).trans_eq ?_
  have hρ_alg : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (1 - ρ ^ 2) =
      (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_right_comm, Real.sqrt_eq_rpow, ← Real.rpow_add h1ρ2,
      show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two,
      show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring, mul_pow,
      show (1 - ρ) ^ 2 = (1 - ρ) ^ (2 : ℝ) by norm_num, mul_assoc, ← Real.rpow_add h1ρ,
      show (2 : ℝ) + -(5 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  rw [mul_assoc ((2 / (1 - ρ)) * 3) _ _, mul_assoc ((2 / (1 - ρ)) * 3) _ _, hρ_alg]; ring

/-- Case (ii) of Hotelling's tail integral bound (`main.tex` lines 1317–1343). -/
theorem hotelling_inner_lower_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε < ρ) :
    ∫ r in Set.Ioo 0 (ρ - ε), hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (1 - ρ ^ 2)⁻¹ * Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / 2) := by
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc_nn : 0 ≤ (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ ^ 2) ^ (-(5 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h1ρ2.le _) (Real.rpow_nonneg h1ρ2.le _)
  refine (hotelling_tail_reduce hn hρ0 hρ1 hε hc_nn zero_lt_one measurableSet_Ioo
    (fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩) false Set.Ioo_subset_Iio_self
    fun r hr ↦ hotelling_pointwise_exp_bound hn hρ0 hρ1
      (abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩) h1ρ2 (by nlinarith [hr.2])
      zero_lt_one (by nlinarith [hr.1])).trans_eq ?_
  have hρ_alg : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 - ρ ^ 2) ^ (-(5 / 2 : ℝ)) = (1 - ρ ^ 2)⁻¹ := by
    rw [← Real.rpow_add h1ρ2, show (3 / 2 : ℝ) + -(5 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [Real.sqrt_one, mul_one, hρ_alg, mul_one]

private lemma hotelling_Ioo_neg_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε b : ℝ} (hε : 0 ≤ ε) (hb0 : b ≤ 0) (hb_le : b ≤ ρ - ε) :
    ∫ r in Set.Ioo (-1) b, hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (1 + ρ) ^ (1 / 2 : ℝ) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + ρ))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1ρ_plus : 0 < 1 + ρ := by linarith
  have hbase := hotelling_tail_reduce (c := (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) hn hρ0 hρ1 hε
    (Real.rpow_nonneg (by nlinarith) _) h1ρ_plus measurableSet_Ioo
    (fun _ hr ↦ ⟨hr.1, by linarith [hr.2]⟩) false
    (fun _ hr ↦ hr.2.trans_le hb_le) fun r hr ↦ by
      have hr_nonpos : r ≤ 0 := hr.2.le.trans hb0
      simpa only [Real.one_rpow, mul_one] using hotelling_pointwise_exp_bound hn hρ0 hρ1
        (abs_lt.mpr ⟨hr.1, by linarith [hr.2]⟩) zero_lt_one (by nlinarith) h1ρ_plus
        (by nlinarith [hr.1])
  have h1ρ2_le : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by nlinarith) (by nlinarith) (by norm_num)
  have hpre : (2 / (1 - ρ)) * 3 * ((1 - ρ ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt (1 + ρ)) ≤
      (2 / (1 - ρ)) * 3 * (1 + ρ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hmul : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * (1 + ρ) ^ (1 / 2 : ℝ) ≤ (1 + ρ) ^ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_right h1ρ2_le (by positivity)).trans_eq (one_mul _)
    gcongr
  exact hbase.trans (mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le)

/-- Case (iii) of Hotelling's tail integral bound (`main.tex` lines 1346–1367). -/
theorem hotelling_outer_lower_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hρε : ρ < ε) :
    ∫ r in Set.Ioo (-1) (ρ - ε), hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (1 + ρ) ^ (1 / 2 : ℝ) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + ρ))) :=
  hotelling_Ioo_neg_tail_integral_le hn hρ0 hρ1 (by linarith) (by linarith) le_rfl

/-- Negative-half lower tail integral bound on `Set.Ioo (-1) 0` for `0 ≤ ε < ρ`. -/
theorem hotelling_neg_half_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε < ρ) :
    ∫ r in Set.Ioo (-1) 0, hotellingDensity n ρ r ≤
      (2 / (1 - ρ)) * 3 * (1 + ρ) ^ (1 / 2 : ℝ) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + ρ))) :=
  hotelling_Ioo_neg_tail_integral_le hn hρ0 hρ1 hε le_rfl (by linarith)

/-- Counterexample to the combined prefactor in `main.tex` line 1371 at `ρ = 1 / 2`. -/
theorem hotelling_line1371_prefactor_counterexample :
    let ρ : ℝ := 1 / 2
    2 * (1 - ρ)⁻¹ < (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) + (1 - ρ ^ 2)⁻¹ := by
  intro ρ
  have h1 : (1 - ρ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
    dsimp [ρ]; rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow]
  rw [h1]; dsimp [ρ]
  have hsqrt : (32 : ℝ) < 27 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = Real.sqrt (32 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show (27 : ℝ) * Real.sqrt 2 = Real.sqrt (27 ^ 2 * 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma setIntegral_hotellingDensity_union_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : |ρ| < 1) {S T : Set ℝ} (hS : S ⊆ Set.Ioo (-1 : ℝ) 1)
    (hT : T ⊆ Set.Ioo (-1 : ℝ) 1) (hmS : MeasurableSet S) (hmT : MeasurableSet T) :
    ∫ r in S ∪ T, hotellingDensity n ρ r ≤
      (∫ r in S, hotellingDensity n ρ r) + ∫ r in T, hotellingDensity n ρ r := by
  have hint_U := integrableOn_hotellingDensity hn hρ
  have hnn : ∀ {U : Set ℝ}, U ⊆ Set.Ioo (-1 : ℝ) 1 → MeasurableSet U →
      ∀ᵐ r ∂(volume.restrict U), 0 ≤ hotellingDensity n ρ r := fun hU hmU ↦
    ae_restrict_of_forall_mem hmU fun r hr ↦ hotellingDensity_nonneg hn hρ
      ⟨(hU hr).1.le, (hU hr).2.le⟩
  have hlint := MeasureTheory.lintegral_union_le (μ := volume)
    (fun r ↦ ENNReal.ofReal (hotellingDensity n ρ r)) S T
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_U.mono_set (Set.union_subset hS hT))
      (hnn (Set.union_subset hS hT) (hmS.union hmT)),
    ← ofReal_integral_eq_lintegral_ofReal (hint_U.mono_set hS) (hnn hS hmS),
    ← ofReal_integral_eq_lintegral_ofReal (hint_U.mono_set hT) (hnn hT hmT),
    ← ENNReal.ofReal_add (integral_nonneg_of_ae (hnn hS hmS))
      (integral_nonneg_of_ae (hnn hT hmT))] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg_of_ae (hnn hS hmS))
    (integral_nonneg_of_ae (hnn hT hmT)))).mp hlint

/-- Repaired two-sided Hotelling tail integral bound (`main.tex` L1371–1376) for `0 ≤ ρ < 1`. -/
theorem hotelling_two_sided_tail_integral_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let M₁ : ℝ := 2 / (1 - ρ)
    let M₂ : ℝ := 3
    ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|}, hotellingDensity n ρ r ≤
      6 * M₁ * M₂ * (1 - ρ)⁻¹ * Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + ρ))) := by
  intro M₁ M₂
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_plus : 0 < 1 + ρ := by linarith
  let E : ℝ := Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + ρ)))
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have h_case1 : ∫ r in Set.Ioo (ρ + ε) 1, hotellingDensity n ρ r ≤
      3 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by
    refine (hotelling_upper_tail_integral_le hn hρ0 hρ1 hε).trans ?_
    have hexp1 : Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 - ρ ^ 2))) ≤ E := by
      simp only [E, neg_mul]; exact exp_neg_mul_div_le (by positivity) (by nlinarith) (by nlinarith)
    have hpre1 : (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) ≤ 3 * (1 - ρ)⁻¹ := by
      have h_id : (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) =
          ((1 + ρ) ^ (3 / 2 : ℝ) * Real.sqrt (1 - ρ ^ 2)) * (1 - ρ)⁻¹ := by
        have h1 : (1 + ρ) ^ 2 = (1 + ρ) ^ (3 / 2 : ℝ) * (1 + ρ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add h1ρ_plus, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
        have h2 : (1 - ρ) ^ (1 / 2 : ℝ) * (1 - ρ)⁻¹ = (1 - ρ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add h1ρ,
            show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
        rw [Real.sqrt_eq_rpow, show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring,
          Real.mul_rpow h1ρ_plus.le h1ρ.le, h1]
        calc (1 + ρ) ^ (3 / 2 : ℝ) * (1 + ρ) ^ (1 / 2 : ℝ) * (1 - ρ) ^ (-(1 / 2 : ℝ))
            = (1 + ρ) ^ (3 / 2 : ℝ) * (1 + ρ) ^ (1 / 2 : ℝ) *
                ((1 - ρ) ^ (1 / 2 : ℝ) * (1 - ρ)⁻¹) := by rw [h2]
          _ = _ := by ring
      have h1 : (1 + ρ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow h1ρ_plus.le (by linarith) (by norm_num)
      have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 3 by norm_num]; norm_num)
      rw [h_id]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (h1.trans h23) (Real.sqrt_le_one.mpr
        (by nlinarith)) (Real.sqrt_nonneg _) (by norm_num)).trans_eq (mul_one 3))
        (inv_nonneg.mpr h1ρ.le)
    calc (2 / (1 - ρ)) * 3 * (1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 - ρ ^ 2)))
        = M₁ * M₂ * ((1 + ρ) ^ 2 * (1 - ρ) ^ (-(1 / 2 : ℝ))) *
            Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 - ρ ^ 2))) := by dsimp [M₁, M₂]; ring
      _ ≤ M₁ * M₂ * (3 * (1 - ρ)⁻¹) * E := by gcongr
      _ = 3 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by ring
  have h_case3_gen : ∀ {b : ℝ}, b ≤ 0 → b ≤ ρ - ε →
      ∫ r in Set.Ioo (-1) b, hotellingDensity n ρ r ≤ 2 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by
    intro b hb0 hb_le
    refine (hotelling_Ioo_neg_tail_integral_le hn hρ0 hρ1 hε hb0 hb_le).trans ?_
    have h1 : (1 + ρ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow h1ρ_plus.le (by linarith) (by norm_num)
    have h21 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num)
    have hpre3 : (1 + ρ) ^ (1 / 2 : ℝ) ≤ 2 * (1 - ρ)⁻¹ := by
      rw [show (1 + ρ) ^ (1 / 2 : ℝ) = ((1 + ρ) ^ (1 / 2 : ℝ) * (1 - ρ)) * (1 - ρ)⁻¹ by
        rw [mul_assoc, mul_inv_cancel₀ h1ρ.ne', mul_one]]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (h1.trans h21) (by linarith : 1 - ρ ≤ 1)
        h1ρ.le (by norm_num)).trans_eq (mul_one 2)) (inv_nonneg.mpr h1ρ.le)
    calc (2 / (1 - ρ)) * 3 * (1 + ρ) ^ (1 / 2 : ℝ) * E
        = M₁ * M₂ * (1 + ρ) ^ (1 / 2 : ℝ) * E := by rfl
      _ ≤ M₁ * M₂ * (2 * (1 - ρ)⁻¹) * E := by gcongr
      _ = 2 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by ring
  let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|}
  have hint_U := integrableOn_hotellingDensity hn hρ_abs
  by_cases hερ : ε < ρ
  · have h_case2 : ∫ r in Set.Ioo 0 (ρ - ε), hotellingDensity n ρ r ≤
        1 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by
      refine (hotelling_inner_lower_tail_integral_le hn hρ0 hρ1 hε hερ).trans ?_
      have hexp2 : Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / 2) ≤ E := by
        simp only [E, neg_mul]
        simpa [mul_one] using exp_neg_mul_div_le (a := ((n - 3 : ℕ) : ℝ) * ε ^ 2)
          (by positivity) zero_lt_one (by linarith)
      have hpre2 : (1 - ρ ^ 2)⁻¹ ≤ 1 * (1 - ρ)⁻¹ := by
        rw [one_mul]; exact inv_anti₀ h1ρ (by nlinarith)
      calc (2 / (1 - ρ)) * 3 * (1 - ρ ^ 2)⁻¹ * Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / 2)
          = M₁ * M₂ * (1 - ρ ^ 2)⁻¹ * Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / 2) := by rfl
        _ ≤ M₁ * M₂ * (1 * (1 - ρ)⁻¹) * E := by gcongr
        _ = 1 * M₁ * M₂ * (1 - ρ)⁻¹ * E := by ring
    let T := Set.Ioo (ρ + ε) 1 ∪ (Set.Ioo (-1 : ℝ) 0 ∪ ({0} ∪ Set.Ioo 0 (ρ - ε)))
    have hST : S ⊆ T := by
      rintro r ⟨⟨hr1, hr2⟩, hlt⟩; change ε < |r - ρ| at hlt; rw [lt_abs] at hlt
      rcases hlt with hgt | hlt
      · exact Or.inl ⟨by linarith, hr2⟩
      · rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
        · exact Or.inr (Or.inl ⟨hr1, hr_neg⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨hr_pos, by linarith⟩))
    have hT1 : Set.Ioo (ρ + ε) 1 ⊆ Set.Ioo (-1 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
    have hT2 : Set.Ioo (-1 : ℝ) 0 ⊆ Set.Ioo (-1 : ℝ) 1 := fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩
    have hT3 : ({0} : Set ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by simp
    have hT4 : Set.Ioo 0 (ρ - ε) ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hmT : MeasurableSet T := measurableSet_Ioo.union (measurableSet_Ioo.union
      ((measurableSet_singleton 0).union measurableSet_Ioo))
    have hmono := setIntegral_mono_set (hint_U.mono_set (Set.union_subset hT1
      (Set.union_subset hT2 (Set.union_subset hT3 hT4))))
      (ae_restrict_of_forall_mem hmT fun r hr ↦
        let h := Set.union_subset hT1 (Set.union_subset hT2 (Set.union_subset hT3 hT4)) hr
        hotellingDensity_nonneg hn hρ_abs ⟨h.1.le, h.2.le⟩) (Filter.EventuallySubset.of_subset hST)
    have hu1 := setIntegral_hotellingDensity_union_le hn hρ_abs hT1
      (Set.union_subset hT2 (Set.union_subset hT3 hT4)) measurableSet_Ioo
      (measurableSet_Ioo.union ((measurableSet_singleton 0).union measurableSet_Ioo))
    have hu2 := setIntegral_hotellingDensity_union_le hn hρ_abs hT2
      (Set.union_subset hT3 hT4) measurableSet_Ioo
      ((measurableSet_singleton 0).union measurableSet_Ioo)
    have hu3 := setIntegral_hotellingDensity_union_le hn hρ_abs hT3 hT4
      (measurableSet_singleton 0) measurableSet_Ioo
    have h0_int : ∫ r in ({0} : Set ℝ), hotellingDensity n ρ r = 0 := by
      rw [integral_singleton, Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul]
    have hneg_half := h_case3_gen le_rfl (by linarith)
    linarith
  · push Not at hερ
    let T := Set.Ioo (ρ + ε) 1 ∪ Set.Ioo (-1 : ℝ) (ρ - ε)
    have hST : S ⊆ T := by
      rintro r ⟨⟨hr1, hr2⟩, hlt⟩; change ε < |r - ρ| at hlt; rw [lt_abs] at hlt
      exact hlt.elim (fun _ ↦ Or.inl ⟨by linarith, hr2⟩) fun _ ↦ Or.inr ⟨hr1, by linarith⟩
    have hT1 : Set.Ioo (ρ + ε) 1 ⊆ Set.Ioo (-1 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
    have hT2 : Set.Ioo (-1 : ℝ) (ρ - ε) ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩
    have hmono := setIntegral_mono_set (hint_U.mono_set (Set.union_subset hT1 hT2))
      (ae_restrict_of_forall_mem (measurableSet_Ioo.union measurableSet_Ioo) fun r hr ↦
        let h := Set.union_subset hT1 hT2 hr; hotellingDensity_nonneg hn hρ_abs ⟨h.1.le, h.2.le⟩)
      (Filter.EventuallySubset.of_subset hST)
    have hu := setIntegral_hotellingDensity_union_le hn hρ_abs hT1 hT2
      measurableSet_Ioo measurableSet_Ioo
    have h_case3 := h_case3_gen (by linarith) le_rfl
    have hnonneg_extra : 0 ≤ M₁ * M₂ * (1 - ρ)⁻¹ * E := by dsimp [M₁, M₂]; positivity
    linarith

private lemma hotelling_two_sided_tail_integral_abs_le {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : |ρ| < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|}, hotellingDensity n ρ r ≤
      36 / (1 - |ρ|) ^ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (4 * (1 + |ρ|)))) := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h1ρ : 0 < 1 - |ρ| := sub_pos.mpr hρ; have h1ρ_plus : 0 < 1 + |ρ| := by positivity
  have hexp_n : Real.exp (-((n - 3 : ℕ) : ℝ) * ε ^ 2 / (2 * (1 + |ρ|))) ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (4 * (1 + |ρ|)))) := by
    apply Real.exp_le_exp.mpr
    have hm_ge : (n : ℝ) / 4 ≤ ((n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num; linarith
    rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff,
      show (n : ℝ) * ε ^ 2 / (2 * (4 * (1 + |ρ|))) = ((n : ℝ) / 4) * ε ^ 2 / (2 * (1 + |ρ|)) by
        field_simp [h1ρ_plus.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge (sq_nonneg ε))
      (by positivity)
  have hpref : 6 * (2 / (1 - |ρ|)) * 3 * (1 - |ρ|)⁻¹ = 36 / (1 - |ρ|) ^ 2 := by
    field_simp [h1ρ.ne']; ring
  by_cases hρ0 : 0 ≤ ρ
  · have habs : |ρ| = ρ := abs_of_nonneg hρ0
    have hbase := hotelling_two_sided_tail_integral_le hn hρ0 (habs ▸ hρ) hε
    dsimp at hbase; rw [habs] at hpref hexp_n; rw [hpref] at hbase
    rw [habs]
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_n (by positivity))
  · push Not at hρ0
    have habs : |ρ| = -ρ := abs_of_neg hρ0
    have hbase := hotelling_two_sided_tail_integral_le hn (by linarith : 0 ≤ -ρ)
      (by linarith : -ρ < 1) hε
    dsimp at hbase; rw [habs] at hpref hexp_n; rw [hpref] at hbase
    have heq_int :
        ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|}, hotellingDensity n ρ r =
        ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - (-ρ)|}, hotellingDensity n (-ρ) r := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - (-ρ)|}) =
          Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|} := by
        ext r; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        · rwa [show -r - -ρ = -(r - ρ) by ring, abs_neg] at h3
        · rwa [show -r - -ρ = -(r - ρ) by ring, abs_neg]
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (hotellingDensity n (-ρ)) _, hpre]
      exact setIntegral_congr_fun (measurableSet_Ioo.inter (measurableSet_lt measurable_const
        (_root_.continuous_abs.measurable.comp (continuous_sub_right ρ).measurable)))
        fun r _ ↦ (hotellingDensity_neg n ρ r).symm
    rw [heq_int, habs]; exact hbase.trans (mul_le_mul_of_nonneg_left hexp_n (by positivity))

/-- Sub-Gaussian two-sided tail integral bound for Hotelling's density (`main.tex` L1373–1376). -/
theorem hotelling_two_sided_tail_integral_subgaussian {ρ : ℝ} (hρ : |ρ| < 1) :
    ∃ s₁' > 0, ∃ s₂' > 0, ∀ {n : ℕ}, 4 ≤ n → ∀ {ε : ℝ}, 0 ≤ ε →
      ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ {r | ε < |r - ρ|}, hotellingDensity n ρ r ≤
        s₁' * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₂')) := by
  have h1ρ : 0 < 1 - |ρ| := sub_pos.mpr hρ; have h1ρ_plus : 0 < 1 + |ρ| := by positivity
  exact ⟨36 / (1 - |ρ|) ^ 2, by positivity, 4 * (1 + |ρ|), by positivity,
    fun {_} hn {_} hε ↦ hotelling_two_sided_tail_integral_abs_le hn hρ hε⟩

/-- Probability measure on `ℝ` with Hotelling's sample correlation density on `(-1, 1)`. -/
noncomputable def hotellingMeasure (n : ℕ) (ρ : ℝ) : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal
    (Set.indicator (Set.Ioo (-1 : ℝ) 1) (hotellingDensity n ρ) r))

theorem hotellingMeasure_def (n : ℕ) (ρ : ℝ) :
    hotellingMeasure n ρ = volume.withDensity (fun r ↦ ENNReal.ofReal
      (Set.indicator (Set.Ioo (-1 : ℝ) 1) (hotellingDensity n ρ) r)) := by rfl

private lemma prob_le_two_mul_exp_of_le_one_of_le_C_mul_exp {p C α t : ℝ} (hp1 : p ≤ 1)
    (hpC : p ≤ C * Real.exp (-t)) (hC2 : 2 ≤ C) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hαC : α * (2 * Real.log C) ≤ Real.log 2) (ht : 0 ≤ t) :
    p ≤ 2 * Real.exp (-α * t) := by
  by_cases ht_le : t ≤ 2 * Real.log C
  · have h1 : α * t ≤ Real.log 2 := (mul_le_mul_of_nonneg_left ht_le hα0.le).trans hαC
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-α * t) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  · push Not at ht_le
    have hlogC : 0 < Real.log C := Real.log_pos (by linarith)
    calc p ≤ C * Real.exp (-t) := hpC
      _ = Real.exp (Real.log C - t) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 2 * Real.exp (-α * t) := by linarith [Real.exp_pos (-α * t)]

/-- Derivation of `HasSubgaussianCorrelationConcentration` for sample
correlations distributed with Hotelling's density (`main.tex` Section 6.7). -/
theorem hasSubgaussianCorrelationConcentration_of_hotellingDensity {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ) {n : ℕ} (hn : 4 ≤ n)
    (hρ : ∀ i j, |ρ i j| < 1)
    (hR : ∀ i j, HasLaw (R i j) (hotellingMeasure n (ρ i j)) P) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ HasSubgaussianCorrelationConcentration P R ρ n s₁ := by
  classical
  let ρ₀ : ℝ := if h : (Finset.univ : Finset (Fin p × Fin q)).Nonempty then
    Finset.univ.sup' h (fun ij ↦ |ρ ij.1 ij.2|) else 0
  have hρ₀_nn : 0 ≤ ρ₀ := by
    dsimp [ρ₀]; split_ifs with h
    · obtain ⟨ij, hij⟩ := h
      exact (abs_nonneg _).trans (Finset.le_sup' (fun x : Fin p × Fin q ↦ |ρ x.1 x.2|) hij)
    · exact le_rfl
  have hρ₀_lt : ρ₀ < 1 := by
    dsimp [ρ₀]; split_ifs with h
    · exact (Finset.sup'_lt_iff h).mpr fun ij _ ↦ hρ ij.1 ij.2
    · exact zero_lt_one
  have hρ_le : ∀ i j, |ρ i j| ≤ ρ₀ := fun i j ↦ by
    dsimp [ρ₀]; split
    · exact Finset.le_sup' (fun x : Fin p × Fin q ↦ |ρ x.1 x.2|) (Finset.mem_univ (i, j))
    · next h => exact absurd ⟨(i, j), Finset.mem_univ _⟩ h
  have h1ρ₀ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt
  have h1ρ₀_sq : (1 - ρ₀) ^ 2 ≤ 1 := by nlinarith
  let C : ℝ := 36 / (1 - ρ₀) ^ 2
  have hC_ge : 2 ≤ C := by dsimp [C]; rw [le_div_iff₀ (sq_pos_of_pos h1ρ₀)]; nlinarith
  let s₂' : ℝ := 4 * (1 + ρ₀); have hs₂'_pos : 0 < s₂' := by positivity
  let α : ℝ := min (1 / 2) (Real.log 2 / (2 * Real.log C))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC_pos : 0 < Real.log C := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hlog2_pos (by positivity))
  have hαC : α * (2 * Real.log C) ≤ Real.log 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  let s₁ : ℝ := Real.sqrt (s₂' / α)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (div_pos hs₂'_pos hα_pos)
  have hs₁_sq : s₁ ^ 2 = s₂' / α := Real.sq_sqrt (div_pos hs₂'_pos hα_pos).le
  have htail_lt : ∀ i j (a : ℝ), 0 < a →
      P.real {ω | a < |R i j ω - ρ i j|} ≤ 2 * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)) := by
    intro i j a ha
    let S : Set ℝ := {r : ℝ | a < |r - ρ i j|}
    have hmS : MeasurableSet S := measurableSet_lt measurable_const
      (_root_.continuous_abs.measurable.comp (continuous_sub_right (ρ i j)).measurable)
    have hprob_eq : P.real {ω | a < |R i j ω - ρ i j|} =
        ∫ r in Set.Ioo (-1 : ℝ) 1 ∩ S, hotellingDensity n (ρ i j) r := by
      have hmap : P (R i j ⁻¹' S) = hotellingMeasure n (ρ i j) S := by
        rw [← Measure.map_apply_of_aemeasurable (hR i j).aemeasurable hmS, (hR i j).map_eq]
      have h_ind : (fun r ↦ ENNReal.ofReal
          ((Set.Ioo (-1 : ℝ) 1).indicator (hotellingDensity n (ρ i j)) r)) =
          (Set.Ioo (-1 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (hotellingDensity n (ρ i j) r))
            := by ext r; by_cases hr : r ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hr]
      have hlint : hotellingMeasure n (ρ i j) S =
          ENNReal.ofReal (∫ r in Set.Ioo (-1 : ℝ) 1 ∩ S, hotellingDensity n (ρ i j) r) := by
        rw [hotellingMeasure_def, withDensity_apply _ hmS, h_ind,
          setLIntegral_indicator measurableSet_Ioo,
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_hotellingDensity hn (hρ i j)).mono_set Set.inter_subset_left)
            (ae_restrict_of_forall_mem (measurableSet_Ioo.inter hmS) fun r hr ↦
              hotellingDensity_nonneg hn (hρ i j) ⟨hr.1.1.le, hr.1.2.le⟩)]
      rw [show {ω | a < |R i j ω - ρ i j|} = R i j ⁻¹' S from rfl, Measure.real, hmap, hlint,
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Ioo.inter hmS) fun r hr ↦
          hotellingDensity_nonneg hn (hρ i j) ⟨hr.1.1.le, hr.1.2.le⟩)]
    have htail_abs : P.real {ω | a < |R i j ω - ρ i j|} ≤
        C * Real.exp (-((n : ℝ) * a ^ 2 / (2 * s₂'))) := by
      rw [hprob_eq]; refine (hotelling_two_sided_tail_integral_abs_le hn (hρ i j) ha.le).trans ?_
      have hC_ij : 36 / (1 - |ρ i j|) ^ 2 ≤ C :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1ρ₀)
          (pow_le_pow_left₀ h1ρ₀.le (by linarith [hρ_le i j]) 2)
      have hexp_ij : Real.exp (-(n : ℝ) * a ^ 2 / (2 * (4 * (1 + |ρ i j|)))) ≤
          Real.exp (-((n : ℝ) * a ^ 2 / (2 * s₂'))) := by
        rw [neg_mul, ← neg_div]
        exact exp_neg_mul_div_le (by positivity) (by positivity)
          (by dsimp [s₂']; linarith [hρ_le i j])
      exact mul_le_mul hC_ij hexp_ij (Real.exp_pos _).le (by positivity)
    rw [show -(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2) = -α * ((n : ℝ) * a ^ 2 / (2 * s₂')) by
      rw [hs₁_sq]; field_simp [hs₂'_pos.ne', hα_pos.ne']]
    exact prob_le_two_mul_exp_of_le_one_of_le_C_mul_exp MeasureTheory.measureReal_le_one
      htail_abs hC_ge hα_pos (min_le_left _ _) hαC (by positivity)
  exact ⟨s₁, hs₁_pos,
    { three_lt_n := by omega, s₁_pos := hs₁_pos, rho_abs_lt_one := hρ,
      tail_bound := htail_lt }⟩

/-! ### Section 6.8: Rotational Invariance and Sample Correlation Independence -/

private lemma householder_invol {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    (fun y ↦ y - (2 * ⟪y, u⟫_ℝ / ‖u‖ ^ 2) • u) (x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u) = x := by
  dsimp only; by_cases hu : u = 0
  · simp [hu]
  · have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have h_inner : ⟪x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u, u⟫_ℝ = -⟪x, u⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; field_simp [hu_sq]; ring
    rw [h_inner, show 2 * -⟪x, u⟫_ℝ / ‖u‖ ^ 2 = -(2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) by ring,
      neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householder_norm_sq {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    ‖x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u‖ = ‖x‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm u x]
    simp only [conj_trivial]; field_simp [hu_sq]; ring

/-- Householder reflection $H_u(x) = x - \frac{2\langle x, u\rangle}{\|u\|^2} u$ across $u^\perp$
(`main.tex` Section 6.8). -/
noncomputable def householderReflection {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u
  invFun x := x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u
  left_inv := householder_invol u
  right_inv := householder_invol u
  map_add' x y := by
    rw [inner_add_left, show 2 * (⟪x, u⟫_ℝ + ⟪y, u⟫_ℝ) / ‖u‖ ^ 2 =
      2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2 + 2 * ⟪y, u⟫_ℝ / ‖u‖ ^ 2 by ring, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_left, RingHom.id_apply]; simp only [conj_trivial]
    rw [show 2 * (c * ⟪x, u⟫_ℝ) / ‖u‖ ^ 2 = c * (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) by ring,
      smul_sub, ← smul_assoc, smul_eq_mul]
  norm_map' := householder_norm_sq u

@[simp]
theorem householderReflection_apply {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    householderReflection u x = x - (2 * ⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u := by rfl

@[simp]
theorem householderReflection_symm {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (householderReflection u).symm = householderReflection u := by rfl

/-- The Householder reflection across `y₁ - e₀` maps `e₀ ↦ y₁` and fixes any vector `v`
orthogonal to both `y₁` and `e₀`. -/
theorem householderReflection_apply_left_unit {n : ℕ}
    {y₁ e₀ v : EuclideanSpace ℝ (Fin n)} (hy₁ : ‖y₁‖ = 1) (he₀ : ‖e₀‖ = 1)
    (hy₁v : ⟪y₁, v⟫_ℝ = 0) (he₀v : ⟪e₀, v⟫_ℝ = 0) :
    householderReflection (y₁ - e₀) e₀ = y₁ ∧ householderReflection (y₁ - e₀) v = v := by
  constructor
  · by_cases h : y₁ = e₀
    · simp [h]
    · have hu_sq : ‖y₁ - e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
      have hnorm : ‖y₁ - e₀‖ ^ 2 = 2 * (1 - ⟪e₀, y₁⟫_ℝ) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy₁, he₀, real_inner_comm y₁ e₀]
        ring
      have hnum : 2 * ⟪e₀, y₁ - e₀⟫_ℝ = -‖y₁ - e₀‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀, hnorm]; ring
      rw [householderReflection_apply, hnum, neg_div, div_self hu_sq, neg_one_smul,
        sub_neg_eq_add, add_sub_cancel]
  · have hv_inner : ⟪v, y₁ - e₀⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_comm y₁ v, hy₁v, real_inner_comm e₀ v, he₀v, sub_zero]
    simp [householderReflection_apply, hv_inner]

/-- If `Y₁` and `Y₂` are independent, `Y₁` lies in the unit sphere of `vᗮ`, and `Y₂` is
orthogonally invariant on `vᗮ`, then `Y₁` is independent of `⟪Y₁, Y₂⟫_ℝ` (`main.tex` L1384–1394). -/
theorem indepFun_inner_of_orthogonalInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin n)} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hIndep : IndepFun Y₁ Y₂ P) (v e₀ : EuclideanSpace ℝ (Fin n))
    (hY₁_unit : ∀ ω, ‖Y₁ ω‖ = 1 ∧ ⟪Y₁ ω, v⟫_ℝ = 0)
    (he₀ : ‖e₀‖ = 1 ∧ ⟪e₀, v⟫_ℝ = 0)
    (hInv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U v = v → P.map (U ∘ Y₂) = P.map Y₂) :
    IndepFun Y₁ (fun ω ↦ ⟪Y₁ ω, Y₂ ω⟫_ℝ) P := by
  classical
  let R₁₂ : Ω → ℝ := fun ω ↦ ⟪Y₁ ω, Y₂ ω⟫_ℝ
  have hprod_eq : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = (P.map Y₁).prod (P.map Y₂) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable
      hY₂.aemeasurable).mp hIndep
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  have h_joint : ∀ A' : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A' →
      P (Y₁ ⁻¹' A' ∩ R₁₂ ⁻¹' B) = (P.map Y₁) A' * (P.map Y₂) {z | ⟪e₀, z⟫_ℝ ∈ B} := by
    intro A' hA'
    let S' : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {p | p.1 ∈ A' ∧ ⟪p.1, p.2⟫_ℝ ∈ B}
    have hmS' : MeasurableSet S' :=
      (hA'.preimage measurable_fst).inter (hB.preimage continuous_inner.measurable)
    rw [show Y₁ ⁻¹' A' ∩ R₁₂ ⁻¹' B = (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' S' by ext ω; simp [S', R₁₂],
      ← Measure.map_apply (hY₁.prodMk hY₂) hmS', hprod_eq, Measure.prod_apply hmS']
    have h_ae : ∀ᵐ y₁ ∂(P.map Y₁), ‖y₁‖ = 1 ∧ ⟪y₁, v⟫_ℝ = 0 := by
      let S_u : Set (EuclideanSpace ℝ (Fin n)) := {y₁ | ‖y₁‖ = 1 ∧ ⟪y₁, v⟫_ℝ = 0}
      have hm_u : MeasurableSet S_u :=
        (isClosed_eq continuous_norm continuous_const).measurableSet.inter
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
      rw [ae_iff, show {a | ¬(‖a‖ = 1 ∧ ⟪a, v⟫_ℝ = 0)} = S_uᶜ from rfl,
        Measure.map_apply hY₁ hm_u.compl]
      have hpre : Y₁ ⁻¹' S_uᶜ = ∅ := by ext ω; simp [S_u, hY₁_unit ω]
      rw [hpre, measure_empty]
    have hslice_ae : (fun y₁ ↦ (P.map Y₂) (Prod.mk y₁ ⁻¹' S')) =ᵐ[P.map Y₁]
        fun y₁ ↦ if y₁ ∈ A' then (P.map Y₂) {z | ⟪e₀, z⟫_ℝ ∈ B} else 0 := by
      filter_upwards [h_ae] with y₁ ⟨hy₁_norm, hy₁_v⟩
      by_cases hy₁A : y₁ ∈ A'
      · simp only [hy₁A, ↓reduceIte]
        let U := householderReflection (y₁ - e₀)
        obtain ⟨hUe₀, hUv⟩ := householderReflection_apply_left_unit hy₁_norm he₀.1 hy₁_v he₀.2
        have hslice_set : Prod.mk y₁ ⁻¹' S' = U ⁻¹' {z | ⟪e₀, z⟫_ℝ ∈ B} := by
          ext y₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S', hy₁A, true_and]
          have hUU : U (U y₂) = y₂ := by
            calc U (U y₂) = U (U.symm y₂) := by dsimp [U]; rw [householderReflection_symm]
              _ = y₂ := U.apply_symm_apply y₂
          rw [show ⟪y₁, y₂⟫_ℝ = ⟪e₀, U y₂⟫_ℝ from by
            calc ⟪y₁, y₂⟫_ℝ = ⟪U e₀, U (U y₂)⟫_ℝ := by rw [hUe₀, hUU]
              _ = ⟪e₀, U y₂⟫_ℝ := U.inner_map_map e₀ (U y₂)]
        have hm_e₀B : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ⟪e₀, z⟫_ℝ ∈ B} :=
          hB.preimage (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
        rw [hslice_set, ← Measure.map_apply U.continuous.measurable hm_e₀B,
          Measure.map_map U.continuous.measurable hY₂, hInv U hUv]
      · simp [hy₁A, show Prod.mk y₁ ⁻¹' S' = ∅ by ext y₂; simp [S', hy₁A]]
    have hind : (fun y₁ ↦ if y₁ ∈ A' then (P.map Y₂) {z | ⟪e₀, z⟫_ℝ ∈ B} else 0) =
        A'.indicator (fun _ ↦ (P.map Y₂) {z | ⟪e₀, z⟫_ℝ ∈ B}) := by
      ext y₁; by_cases h : y₁ ∈ A' <;> simp [h]
    rw [lintegral_congr_ae hslice_ae, hind, lintegral_indicator hA', setLIntegral_const, mul_comm]
  have huniv := h_joint Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.univ_inter, Measure.map_apply hY₁ MeasurableSet.univ,
    measure_univ, one_mul] at huniv
  rw [h_joint A hA, huniv, Measure.map_apply hY₁ hA]

/-- Independence of `⟪Y₁, Y₃⟫_ℝ` and `⟪Y₁, Y₂⟫_ℝ` when `Y₃` is independent of `(Y₁, Y₂)` and `Y₂`
is orthogonally invariant on `vᗮ` (`main.tex` line 1394). -/
theorem indepFun_inner_corr_of_orthogonalInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y₁ Y₂ Y₃ : Ω → EuclideanSpace ℝ (Fin n)}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hY₃ : Measurable Y₃)
    (h12 : IndepFun Y₁ Y₂ P) (h3_12 : IndepFun Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω)) P)
    (v e₀ : EuclideanSpace ℝ (Fin n)) (hY₁_unit : ∀ ω, ‖Y₁ ω‖ = 1 ∧ ⟪Y₁ ω, v⟫_ℝ = 0)
    (he₀ : ‖e₀‖ = 1 ∧ ⟪e₀, v⟫_ℝ = 0)
    (hInv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U v = v → P.map (U ∘ Y₂) = P.map Y₂) :
    IndepFun (fun ω ↦ ⟪Y₁ ω, Y₃ ω⟫_ℝ) (fun ω ↦ ⟪Y₁ ω, Y₂ ω⟫_ℝ) P := by
  have h1_12 := indepFun_inner_of_orthogonalInvariant hY₁ hY₂ h12 v e₀ hY₁_unit he₀ hInv
  let Z : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun ω ↦ (Y₁ ω, Y₂ ω)
  have hZ : Measurable Z := hY₁.prodMk hY₂
  have hprod3 : P.map (fun ω ↦ (Y₃ ω, Z ω)) = (P.map Y₃).prod (P.map Z) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hY₃.aemeasurable
      hZ.aemeasurable).mp h3_12
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro C B hC hB
  let R₁₂ : Ω → ℝ := fun ω ↦ ⟪Y₁ ω, Y₂ ω⟫_ℝ
  let T : Set (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
    {q | ⟪q.2.1, q.1⟫_ℝ ∈ C ∧ ⟪q.2.1, q.2.2⟫_ℝ ∈ B}
  let T₀ : Set (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := {q | ⟪q.2.1, q.1⟫_ℝ ∈ C}
  have hmT₀ : MeasurableSet T₀ :=
    hC.preimage (continuous_inner.measurable.comp (measurable_snd.fst.prodMk measurable_fst))
  have hmT : MeasurableSet T := hmT₀.inter
    (hB.preimage (continuous_inner.measurable.comp (measurable_snd.fst.prodMk measurable_snd.snd)))
  rw [show (fun ω ↦ ⟪Y₁ ω, Y₃ ω⟫_ℝ) ⁻¹' C ∩ R₁₂ ⁻¹' B = (fun ω ↦ (Y₃ ω, Z ω)) ⁻¹' T by
      ext ω; simp [T, Z, R₁₂],
    ← Measure.map_apply (hY₃.prodMk hZ) hmT, hprod3, Measure.prod_apply hmT]
  have hslice : ∀ y₃ : EuclideanSpace ℝ (Fin n),
      (P.map Z) (Prod.mk y₃ ⁻¹' T) = (P.map Z) (Prod.mk y₃ ⁻¹' T₀) * P (R₁₂ ⁻¹' B) := by
    intro y₃; let A_y₃ : Set (EuclideanSpace ℝ (Fin n)) := {y₁ | ⟪y₁, y₃⟫_ℝ ∈ C}
    have hmA_y₃ : MeasurableSet A_y₃ :=
      hC.preimage (continuous_id.inner continuous_const).measurable
    have hm1 : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ A_y₃ ∧ ⟪p.1, p.2⟫_ℝ ∈ B} :=
      (hmA_y₃.preimage measurable_fst).inter (hB.preimage continuous_inner.measurable)
    have hm3 : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ⟪p.1, y₃⟫_ℝ ∈ C} :=
      hC.preimage ((continuous_id.inner continuous_const).comp continuous_fst).measurable
    rw [show Prod.mk y₃ ⁻¹' T = {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.1 ∈ A_y₃ ∧ ⟪p.1, p.2⟫_ℝ ∈ B} from rfl, Measure.map_apply hZ hm1,
      show Z ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.1 ∈ A_y₃ ∧ ⟪p.1, p.2⟫_ℝ ∈ B} = Y₁ ⁻¹' A_y₃ ∩ R₁₂ ⁻¹' B by ext ω; simp [Z, A_y₃, R₁₂],
      show Prod.mk y₃ ⁻¹' T₀ = {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ⟪p.1, y₃⟫_ℝ ∈ C} from rfl, Measure.map_apply hZ hm3,
      show Z ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ⟪p.1, y₃⟫_ℝ ∈ C} = Y₁ ⁻¹' A_y₃ by ext ω; simp [Z, A_y₃]]
    exact (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h1_12) A_y₃ B hmA_y₃ hB
  simp_rw [hslice]; rw [lintegral_mul_const _ (measurable_measure_prodMk_left hmT₀)]
  congr 1
  rw [show (fun ω ↦ ⟪Y₁ ω, Y₃ ω⟫_ℝ) ⁻¹' C = (fun ω ↦ (Y₃ ω, Z ω)) ⁻¹' T₀ by ext ω; simp [T₀, Z],
    ← Measure.map_apply (hY₃.prodMk hZ) hmT₀, hprod3, Measure.prod_apply hmT₀]

private lemma hasLaw_inner_pi_gaussianReal {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * w j)
      (gaussianReal (μ * ⟪w, WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)⟫_ℝ) (v * ‖w‖₊ ^ 2))
      (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) := by
  classical
  let P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal μ v
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j g ↦ g j * w j
  have hpi : iIndepFun (fun (j : Fin n) (g : Fin n → ℝ) ↦ g j) P₀ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hindep : iIndepFun X P₀ := by
    simpa [X, Function.comp_def] using
      hpi.comp (fun j (x : ℝ) ↦ x * w j) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : Fin n,
      HasLaw (X j) (gaussianReal (w j * μ) (NNReal.mk ((w j) ^ 2) (sq_nonneg _) * v)) P₀ :=
    fun j ↦ by
      have hcoord : HasLaw (fun g : Fin n → ℝ ↦ g j) (gaussianReal μ v) P₀ :=
        ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
      exact gaussianReal_mul_const hcoord (w j)
  have hsum : ∀ s : Finset (Fin n),
      HasLaw (∑ j ∈ s, X j)
        (gaussianReal (∑ j ∈ s, w j * μ) (∑ j ∈ s, NNReal.mk ((w j) ^ 2) (sq_nonneg _) * v))
        P₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert j s hj ih =>
      have hind :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun k ↦ (hlaw k).aemeasurable) hj).symm
      have hadd := hind.hasLaw_add (hlaw j) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hj] using hadd
  have hX : (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * w j) = ∑ j : Fin n, X j := by
    funext g
    exact (Finset.sum_apply g Finset.univ X).symm
  let e₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have he₁_inner : ⟪w, e₁⟫_ℝ = ∑ j : Fin n, w j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₁, dotProduct]
  have hmean : (∑ j : Fin n, w j * μ) = μ * ⟪w, e₁⟫_ℝ := by
    rw [he₁_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvar : (∑ j : Fin n, NNReal.mk ((w j) ^ 2) (sq_nonneg _) * v) = v * ‖w‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hX, ← hmean, ← hvar]
  exact hsum Finset.univ

/-- Orthogonal invariance of i.i.d. Gaussian vectors `X ~ N(μ 1, v I_n)` under orthogonal
transformations fixing the all-ones vector `1` (`main.tex` Section 6.8). -/
theorem orthogonalInvariant_pi_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw (WithLp.ofLp ∘ X) (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) P)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : U (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) =
      WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) :
    P.map (U ∘ X) = P.map X := by
  let e₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have hX_meas : AEMeasurable X P := by
    rw [show X = WithLp.toLp 2 ∘ (WithLp.ofLp ∘ X) by ext ω i; rfl]
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp_aemeasurable hX.aemeasurable
  have : IsFiniteMeasure (P.map (U ∘ X)) := Measure.isFiniteMeasure_map P (U ∘ X)
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [show P.map (U ∘ X) = (P.map X).map U.toContinuousLinearMap from
    (AEMeasurable.map_map_of_aemeasurable U.continuous.measurable.aemeasurable hX_meas).symm,
    charFunDual_map]
  have hchar_eq : ∀ L' : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L'
      charFunDual (P.map X) L' =
        Complex.exp ((μ * ⟪w, e₁⟫_ℝ : ℝ) * Complex.I - ((v * ‖w‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) := by
    intro L' w
    rw [charFunDual_eq_charFun_map_one,
      AEMeasurable.map_map_of_aemeasurable L'.continuous.measurable.aemeasurable hX_meas]
    have hL'X : L' ∘ X = (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * w j) ∘ (WithLp.ofLp ∘ X) := by
      ext ω; simp only [Function.comp_apply,
        ← InnerProductSpace.toDual_symm_apply (x := X ω) (y := L'),
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; rfl
    have hlaw_w := (hasLaw_inner_pi_gaussianReal μ v w).comp hX
    rw [← hL'X] at hlaw_w; rw [hlaw_w.map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one]; rfl
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hcomp_dual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (L.comp U.toContinuousLinearMap) = U.symm w := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective; ext x
    rw [LinearIsometryEquiv.apply_symm_apply]
    change L (U x) = ⟪U.symm w, x⟫_ℝ
    rw [← InnerProductSpace.toDual_symm_apply]
    calc ⟪w, U x⟫_ℝ = ⟪U (U.symm w), U x⟫_ℝ := by rw [U.apply_symm_apply]
      _ = ⟪U.symm w, x⟫_ℝ := U.inner_map_map (U.symm w) x
  rw [hchar_eq (L.comp U.toContinuousLinearMap), hchar_eq L, hcomp_dual,
    show ⟪U.symm w, e₁⟫_ℝ = ⟪w, e₁⟫_ℝ from by
      calc ⟪U.symm w, e₁⟫_ℝ = ⟪U (U.symm w), U e₁⟫_ℝ := (U.inner_map_map (U.symm w) e₁).symm
        _ = ⟪w, e₁⟫_ℝ := by rw [U.apply_symm_apply, hU],
    U.symm.nnNorm_map w]

/-- Centered and standardized sample vector
$Y = (X - \bar{X}\mathbf{1}) / \|X - \bar{X}\mathbf{1}\|$ (`main.tex` line 1382). -/
noncomputable def sampleStandardize {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  let z := x - ((∑ j : Fin n, x j) / (n : ℝ)) • v₀
  ‖z‖⁻¹ • z

theorem sampleStandardize_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sampleStandardize x =
      let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
      let z := x - ((∑ j : Fin n, x j) / (n : ℝ)) • v₀
      ‖z‖⁻¹ • z := by rfl

private lemma exists_unit_orth_allOnes {n : ℕ} (hn : 2 ≤ n) :
    ∃ e₀ : EuclideanSpace ℝ (Fin n),
      ‖e₀‖ = 1 ∧ ⟪e₀, WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)⟫_ℝ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let d := EuclideanSpace.single i₀ (1 : ℝ) - EuclideanSpace.single i₁ (1 : ℝ)
  have hd_norm : ‖d‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two,
      EuclideanSpace.real_norm_sq_eq]
    have hsum : (∑ j : Fin n, (d j) ^ 2) =
        ∑ j : Fin n, ((if j = i₀ then (1 : ℝ) else 0) - if j = i₁ then 1 else 0) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [d, EuclideanSpace.single, PiLp.single_apply]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj; simp [hj.1, hj.2.1]]
    simp [hi₀₁, hi₀₁.symm]; norm_num
  refine ⟨(Real.sqrt 2)⁻¹ • d,
    by rw [norm_smul, hd_norm, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)], ?_⟩
  rw [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [starRingEnd_apply, star_trivial, dotProduct]
  have hsum : (∑ j : Fin n, (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)).ofLp j * d.ofLp j) =
      ∑ j : Fin n, ((if j = i₀ then (1 : ℝ) else 0) - if j = i₁ then 1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [d, EuclideanSpace.single, PiLp.single_apply]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

/-- Independence of Gaussian sample correlations $R_{13} = \langle Y_1, Y_3\rangle$ and
$R_{12} = \langle Y_1, Y_2\rangle$ for mutually independent i.i.d. Gaussian vectors
$X_1, X_2, X_3$ (`n ≥ 2`, `main.tex` Section 6.8, lines 1382–1394). -/
theorem gaussian_sample_corr_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    (μ₁ μ₂ μ₃ : ℝ) {v₁ v₂ v₃ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    {X₁ X₂ X₃ : Ω → EuclideanSpace ℝ (Fin n)}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂) (hX₃_meas : Measurable X₃)
    (hX₁ : HasLaw (WithLp.ofLp ∘ X₁) (Measure.pi fun _ : Fin n ↦ gaussianReal μ₁ v₁) P)
    (hX₂ : HasLaw (WithLp.ofLp ∘ X₂) (Measure.pi fun _ : Fin n ↦ gaussianReal μ₂ v₂) P)
    (hX₃ : HasLaw (WithLp.ofLp ∘ X₃) (Measure.pi fun _ : Fin n ↦ gaussianReal μ₃ v₃) P)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, X₃] i) P) :
    IndepFun (fun ω ↦ ⟪sampleStandardize (X₁ ω), sampleStandardize (X₃ ω)⟫_ℝ)
      (fun ω ↦ ⟪sampleStandardize (X₁ ω), sampleStandardize (X₂ ω)⟫_ℝ) P := by
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have hv₀_sq : ‖v₀‖ ^ 2 = (n : ℝ) := by rw [EuclideanSpace.real_norm_sq_eq]; simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hv₀_sq
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  obtain ⟨e₀, he₀_norm, he₀_v₀⟩ := exists_unit_orth_allOnes hn
  let projOrth : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ x - (⟪x, v₀⟫_ℝ / ‖v₀‖ ^ 2) • v₀
  have hproj_eq : ∀ x, projOrth x = x - ((∑ j : Fin n, x j) / (n : ℝ)) • v₀ := fun x ↦ by
    dsimp [projOrth]; rw [show ⟪x, v₀⟫_ℝ = ∑ j : Fin n, x j by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [v₀, dotProduct], hv₀_sq]
  have hproj_v₀ : ∀ x, ⟪projOrth x, v₀⟫_ℝ = 0 := fun x ↦ by
    dsimp [projOrth]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀_ne)), sub_self]
  have hproj_U : ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      U v₀ = v₀ → ∀ x, projOrth (U x) = U (projOrth x) := fun U hU x ↦ by
    dsimp [projOrth]; rw [map_sub, map_smul, hU]
    rw [show ⟪U x, v₀⟫_ℝ = ⟪x, v₀⟫_ℝ from by
      calc ⟪U x, v₀⟫_ℝ = ⟪U x, U v₀⟫_ℝ := by rw [hU]
        _ = ⟪x, v₀⟫_ℝ := U.inner_map_map x v₀]
  let safeStd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if projOrth x = 0 then e₀ else ‖projOrth x‖⁻¹ • projOrth x
  have hsafeStd_meas : Measurable safeStd := by
    have hproj_cont : Continuous projOrth := by dsimp [projOrth]; fun_prop
    exact Measurable.ite ((isClosed_singleton.preimage hproj_cont).measurableSet) measurable_const
      ((continuous_norm.comp hproj_cont).measurable.inv.smul hproj_cont.measurable)
  have hsafeStd_unit : ∀ x, ‖safeStd x‖ = 1 ∧ ⟪safeStd x, v₀⟫_ℝ = 0 := fun x ↦ by
    dsimp [safeStd]; split_ifs with h0
    · exact ⟨he₀_norm, he₀_v₀⟩
    · exact ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)],
        by rw [inner_smul_left, starRingEnd_apply, star_trivial, hproj_v₀ x, mul_zero]⟩
  have hae_nonzero : ∀ {μ : ℝ} {v : ℝ≥0} (_ : 0 < v) {X : Ω → EuclideanSpace ℝ (Fin n)},
      Measurable X → HasLaw (WithLp.ofLp ∘ X) (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) P →
      ∀ᵐ ω ∂P, projOrth (X ω) ≠ 0 := by
    intro μ v hv X hX_meas hX_law
    have hinner_law : HasLaw (fun ω ↦ ⟪e₀, X ω⟫_ℝ) (gaussianReal 0 v) P := by
      have hdot := (hasLaw_inner_pi_gaussianReal μ v e₀).comp hX_law
      have hfun : (fun ω ↦ ⟪e₀, X ω⟫_ℝ) =
          (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * e₀ j) ∘ (WithLp.ofLp ∘ X) := by
        ext ω; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have he₀_nnnorm : ‖e₀‖₊ = 1 := by ext; exact he₀_norm
      rw [he₀_v₀, mul_zero, he₀_nnnorm, one_pow, mul_one] at hdot; rwa [hfun]
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv.ne'
    have hzero_null : P {ω | ⟪e₀, X ω⟫_ℝ = 0} = 0 := by
      have hm_in : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪e₀, x⟫_ℝ) :=
        Continuous.inner (𝕜 := ℝ) continuous_const continuous_id |>.measurable
      rw [show {ω | ⟪e₀, X ω⟫_ℝ = 0} = ((fun x ↦ ⟪e₀, x⟫_ℝ) ∘ X) ⁻¹' {0} by rfl,
        ← Measure.map_apply (hm_in.comp hX_meas) (measurableSet_singleton 0),
        show Measure.map ((fun x ↦ ⟪e₀, x⟫_ℝ) ∘ X) P = Measure.map (fun ω ↦ ⟪e₀, X ω⟫_ℝ) P from
          rfl, hinner_law.map_eq, measure_singleton]
    have hsub : {ω | projOrth (X ω) = 0} ⊆ {ω | ⟪e₀, X ω⟫_ℝ = 0} := fun ω hω ↦ by
      have he0_proj : ⟪e₀, projOrth (X ω)⟫_ℝ = ⟪e₀, X ω⟫_ℝ := by
        dsimp [projOrth]; rw [inner_sub_right, inner_smul_right, he₀_v₀, mul_zero, sub_zero]
      simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← he0_proj, hω, inner_zero_right]
    exact compl_mem_ae_iff.mpr (measure_mono_null hsub hzero_null)
  let Y₁' := safeStd ∘ X₁; let Y₂' := safeStd ∘ X₂; let Y₃' := safeStd ∘ X₃
  have hX_vec_meas : ∀ i : Fin 3, Measurable (![X₁, X₂, X₃] i) := fun i ↦ by
    fin_cases i <;> assumption
  have h3_12_X : IndepFun X₃ (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    (hIndep.indepFun_finset ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))
      (by decide) hX_vec_meas).comp
      (f := fun a (i : ({2} : Finset (Fin 3))) ↦ ![X₁, X₂, X₃] i a)
      (g := fun a (i : ({0, 1} : Finset (Fin 3))) ↦ ![X₁, X₂, X₃] i a)
      (measurable_pi_apply (⟨2, by simp⟩ : ({2} : Finset (Fin 3))))
      ((measurable_pi_apply (⟨0, by simp⟩ : ({0, 1} : Finset (Fin 3)))).prodMk
        (measurable_pi_apply (⟨1, by simp⟩ : ({0, 1} : Finset (Fin 3)))))
  have hInv_Y₂' : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U v₀ = v₀ → P.map (U ∘ Y₂') = P.map Y₂' := fun U hU ↦ by
    have hae_comm : (U ∘ safeStd ∘ X₂) =ᵐ[P] (safeStd ∘ U ∘ X₂) := by
      filter_upwards [hae_nonzero hv₂ hX₂_meas hX₂] with ω hω
      simp only [Function.comp_apply, safeStd]
      have hUω : projOrth (U (X₂ ω)) ≠ 0 := by
        rw [hproj_U U hU (X₂ ω)]; exact fun h0 ↦ hω (U.injective (by simpa using h0))
      simp [hω, hproj_U U hU (X₂ ω), U.norm_map, map_smul]
    calc P.map (U ∘ Y₂') = P.map (safeStd ∘ U ∘ X₂) := Measure.map_congr hae_comm
      _ = (P.map (U ∘ X₂)).map safeStd :=
          (Measure.map_map hsafeStd_meas (U.continuous.measurable.comp hX₂_meas)).symm
      _ = (P.map X₂).map safeStd := by rw [orthogonalInvariant_pi_gaussianReal μ₂ v₂ hX₂ U hU]
      _ = P.map Y₂' := Measure.map_map hsafeStd_meas hX₂_meas
  have hindep_Y' := indepFun_inner_corr_of_orthogonalInvariant (hsafeStd_meas.comp hX₁_meas)
    (hsafeStd_meas.comp hX₂_meas) (hsafeStd_meas.comp hX₃_meas)
    ((hIndep.indepFun (by decide : (0 : Fin 3) ≠ 1)).comp hsafeStd_meas hsafeStd_meas)
    (h3_12_X.comp hsafeStd_meas ((hsafeStd_meas.comp measurable_fst).prodMk
      (hsafeStd_meas.comp measurable_snd)))
    v₀ e₀ (fun ω ↦ hsafeStd_unit (X₁ ω)) ⟨he₀_norm, he₀_v₀⟩ hInv_Y₂'
  have hae_std : ∀ {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) {X : Ω → EuclideanSpace ℝ (Fin n)},
      Measurable X → HasLaw (WithLp.ofLp ∘ X) (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) P →
      (safeStd ∘ X) =ᵐ[P] (sampleStandardize ∘ X) := fun {μ v} hv {X} hXm hXl ↦ by
    filter_upwards [hae_nonzero hv hXm hXl] with ω hω
    dsimp only [Function.comp_apply, safeStd]
    split
    · next h0 => exact absurd h0 hω
    · rw [hproj_eq, sampleStandardize_def]
  exact hindep_Y'.congr
    (by filter_upwards [hae_std hv₁ hX₁_meas hX₁, hae_std hv₃ hX₃_meas hX₃] with ω h1 h3
        simp only [Function.comp_apply] at h1 h3 ⊢; rw [h1, h3])
    (by filter_upwards [hae_std hv₁ hX₁_meas hX₁, hae_std hv₂ hX₂_meas hX₂] with ω h1 h2
        simp only [Function.comp_apply] at h1 h2 ⊢; rw [h1, h2])

/-- Non-degenerate instantiation of `gaussian_sample_corr_indepFun` (`n = 2`) with all Gaussian
law, positive-variance, measurability, and mutual-independence hypotheses explicit in the type. -/
theorem gaussian_sample_corr_indepFun_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ X₃ : Ω → EuclideanSpace ℝ (Fin 2))
      (μ₁ μ₂ μ₃ : ℝ) (v₁ v₂ v₃ : ℝ≥0),
      0 < v₁ ∧ 0 < v₂ ∧ 0 < v₃ ∧
      Measurable X₁ ∧ Measurable X₂ ∧ Measurable X₃ ∧
      HasLaw (WithLp.ofLp ∘ X₁) (Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₁ v₁) P ∧
      HasLaw (WithLp.ofLp ∘ X₂) (Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₂ v₂) P ∧
      HasLaw (WithLp.ofLp ∘ X₃) (Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₃ v₃) P ∧
      iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, X₃] i) P ∧
      IndepFun (fun ω ↦ ⟪sampleStandardize (X₁ ω), sampleStandardize (X₃ ω)⟫_ℝ)
        (fun ω ↦ ⟪sampleStandardize (X₁ ω), sampleStandardize (X₂ ω)⟫_ℝ) P := by
  let μ_vec : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1
  have : IsProbabilityMeasure μ_vec := Measure.pi.instIsProbabilityMeasure _
  let P : Measure (Fin 3 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ_vec
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let toE : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  have htoE : Measurable toE := WithLp.measurable_toLp 2 (Fin 2 → ℝ)
  let X : Fin 3 → (Fin 3 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ toE (ω i)
  have hX_meas : ∀ i : Fin 3, Measurable (X i) := fun i ↦ htoE.comp (measurable_pi_apply i)
  have hX_law : ∀ i : Fin 3, HasLaw (WithLp.ofLp ∘ X i) μ_vec P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hIndep : iIndepFun (fun i : Fin 3 ↦ ![X 0, X 1, X 2] i) P := by
    have hpi : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → Fin 2 → ℝ) ↦ ω i) P :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    refine (hpi.comp (fun _ ↦ toE) (fun _ ↦ htoE)).congr fun i ↦
      Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases i <;> rfl
  exact ⟨Fin 3 → Fin 2 → ℝ, inferInstance, P, inferInstance, X 0, X 1, X 2, 0, 0, 0, 1, 1, 1,
    zero_lt_one, zero_lt_one, zero_lt_one, hX_meas 0, hX_meas 1, hX_meas 2,
    hX_law 0, hX_law 1, hX_law 2, hIndep,
    gaussian_sample_corr_indepFun le_rfl 0 0 0 zero_lt_one zero_lt_one zero_lt_one
      (hX_meas 0) (hX_meas 1) (hX_meas 2) (hX_law 0) (hX_law 1) (hX_law 2) hIndep⟩

end Papers.arxiv_2606_03018
