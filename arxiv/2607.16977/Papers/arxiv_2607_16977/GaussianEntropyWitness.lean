module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon, "Relative
   Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems",
   arXiv:2607.16977, https://arxiv.org/abs/2607.16977. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_16977.FokkerPlanckRate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Fokker–Planck Witness for Relative Entropy Growth Rate

This module constructs a concrete, non-degenerate PDE witness instantiating
`FokkerPlanckEntropySetup` (from `Papers.arxiv_2607_16977.FokkerPlanckRate`) on pairs of
isotropic drifting Gaussian densities `gaussianDriftDensity c σ t` and
`gaussianDriftDensity cHat σ t` solving the constant-drift Fokker–Planck equation with
diffusion $D = \sigma^2 I$, and shows that Lemma 1 (`deriv_klDiv_fokkerPlanck_le`) is sharp
(equality holds at $\|c - \hat{c}\|^2 / (2 \sigma^2)$).

## Main declarations

* `gaussianDriftDensity`, `gaussianDriftDensity_pos`, `integral_gaussianDriftDensity_eq_one`:
  isotropic drifting Gaussian transition density on `EuclideanSpace ℝ ι`.
* `deriv_gaussianDriftDensity_eq_fokkerPlanckRHS`: exact verification that `gaussianDriftDensity`
  solves the Fokker–Planck PDE for all $t > 0$ and $\sigma > 0$.
* `norm_inv_sqrt_toEuclideanLin_sq`, `posDef_spherical`, `norm_inv_sqrt_spherical_sq`:
  quadratic form reduction for `‖(CFC.sqrt D)⁻¹.toEuclideanLin v‖ ^ 2` and specialization to
  spherical $D = \sigma^2 I$.
* `gaussianDriftDensity_fokkerPlanckSetup`: full `FokkerPlanckEntropySetup` instantiation for two
  constant drifts $c, \hat{c}$ and common isotropic diffusion $\sigma^2 I$.
* `deriv_klDiv_gaussianDrift_eq` and `deriv_klDiv_gaussianDrift_le`: exact relative entropy growth
  rate $\|c - \hat{c}\|^2 / (2 \sigma^2)$ and sharpness witness for `deriv_klDiv_fokkerPlanck_le`.

## Source correspondence

* Section IV (`KLD_upper_bound.tex`): concrete Gaussian solution witness
  verifying joint satisfiability of `FokkerPlanckEntropySetup` and sharpness of Lemma 1.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2607_16977

section GaussianFokkerPlanckWitness

variable {ι : Type*}

/-- Isotropic Brownian-with-constant-drift density
$p_t(x) = (2\pi t \sigma^2)^{-|\iota|/2} \exp(-\|x - t c\|^2 / (2 t \sigma^2))$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) (σ t : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * Real.pi * t * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-‖x - t • c‖ ^ 2 / (2 * t * σ ^ 2))

/-- Function-level definitional equation for `gaussianDriftDensity`. -/
lemma gaussianDriftDensity_def [Fintype ι] (c : EuclideanSpace ℝ ι) (σ t : ℝ) :
    gaussianDriftDensity c σ t = fun x ↦
      (2 * Real.pi * t * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x - t • c‖ ^ 2 / (2 * t * σ ^ 2)) := rfl

/-- Pointwise evaluation of `gaussianDriftDensity`. -/
@[simp, grind =]
lemma gaussianDriftDensity_apply [Fintype ι] (c : EuclideanSpace ℝ ι) (σ t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianDriftDensity c σ t x =
      (2 * Real.pi * t * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x - t • c‖ ^ 2 / (2 * t * σ ^ 2)) := rfl

/-- Strict positivity of `gaussianDriftDensity` for $t > 0$ and $\sigma > 0$. -/
theorem gaussianDriftDensity_pos [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) (x : EuclideanSpace ℝ ι) : 0 < gaussianDriftDensity c σ t x := by
  rw [gaussianDriftDensity_apply]
  positivity

/-- Factorization of `gaussianDriftDensity` as a product of 1D Gaussian PDFs for $t > 0$ and
$\sigma > 0$. -/
theorem gaussianDriftDensity_eq_prod_gaussianPDFReal [Fintype ι] (c : EuclideanSpace ℝ ι)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    gaussianDriftDensity c σ t x =
      ∏ i : ι, ProbabilityTheory.gaussianPDFReal (t * c i)
        (⟨t * σ ^ 2, by positivity⟩ : ℝ≥0) (x i) := by
  have hvar : 0 < 2 * Real.pi * (t * σ ^ 2) := by positivity
  simp only [gaussianDriftDensity_apply, ProbabilityTheory.gaussianPDFReal]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 1
  · change (2 * Real.pi * t * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi * (t * σ ^ 2)))⁻¹ ^ Fintype.card ι
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hvar.le,
      ← Real.rpow_natCast ((2 * Real.pi * (t * σ ^ 2)) ^ (-(1 / 2 : ℝ))) (Fintype.card ι),
      ← Real.rpow_mul hvar.le]
    congr 1 <;> ring
  · have hnorm : ‖x - t • c‖ ^ 2 = ∑ i : ι, (x i - t * c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    change Real.exp (-‖x - t • c‖ ^ 2 / (2 * t * σ ^ 2)) =
      Real.exp (∑ i : ι, -(x i - t * c i) ^ 2 / (2 * (t * σ ^ 2)))
    rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Unit total mass $\int p_t(x) \, dx = 1$ for `gaussianDriftDensity` when $t > 0$ and
$\sigma > 0$. -/
theorem integral_gaussianDriftDensity_eq_one [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) : ∫ x, gaussianDriftDensity c σ t x = 1 := by
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ gaussianDriftDensity c σ t x) =
      fun x ↦ ∏ i : ι,
        ProbabilityTheory.gaussianPDFReal (t * c i) (⟨t * σ ^ 2, by positivity⟩ : ℝ≥0) (x i) :=
    funext (gaussianDriftDensity_eq_prod_gaussianPDFReal c hσ ht)
  rw [hprod, ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  simp only
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun i (r : ℝ) ↦
      ProbabilityTheory.gaussianPDFReal (t * c i) (⟨t * σ ^ 2, by positivity⟩ : ℝ≥0) r)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (t * c i)
    (NNReal.coe_ne_zero.mp (mul_pos ht (sq_pos_of_pos hσ)).ne')

private lemma integrable_pow_mul_exp_neg_sq_real {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun r : ℝ ↦ |r| ^ k * Real.exp (-c * r ^ 2)) volume := by
  have hc2 : 0 < c / 2 := by positivity
  let C : ℝ := 1 + (2 / c) ^ k * (Nat.factorial k : ℝ)
  refine (integrable_exp_neg_mul_sq hc2).const_mul C |>.mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)
  have hle1 : |r| ^ k ≤ 1 + (r ^ 2) ^ k := by
    rcases le_or_gt |r| 1 with hr | hr
    · exact (pow_le_one₀ (abs_nonneg r) hr).trans (by linarith [pow_nonneg (sq_nonneg r) k])
    · calc |r| ^ k ≤ |r| ^ (k + k) := pow_le_pow_right₀ hr.le (by omega)
        _ = (r ^ 2) ^ k := by rw [← two_mul, pow_mul, sq_abs]
        _ ≤ 1 + (r ^ 2) ^ k := by linarith
  have hfac : ((c / 2) * r ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((c / 2) * r ^ 2) := by
    have h0 := Real.pow_div_factorial_le_exp (x := (c / 2) * r ^ 2) (by positivity) k
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm (Real.exp _)] at h0
    exact h0
  have hre : (r ^ 2) ^ k * Real.exp (-(c / 2) * r ^ 2) ≤ (2 / c) ^ k * (Nat.factorial k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(c / 2) * r ^ 2)).le
    rw [mul_assoc, ← Real.exp_add,
      show c / 2 * r ^ 2 + -(c / 2) * r ^ 2 = 0 by ring, Real.exp_zero, mul_one, mul_pow,
      mul_assoc] at hmul
    have hpos : 0 < (c / 2) ^ k := by positivity
    rw [← le_div_iff₀' hpos] at hmul
    refine hmul.trans_eq ?_
    simp_rw [div_pow]
    field_simp
  have hexp_split : Real.exp (-c * r ^ 2) =
      Real.exp (-(c / 2) * r ^ 2) * Real.exp (-(c / 2) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity), hexp_split, ← mul_assoc]
  have h1 : |r| ^ k * Real.exp (-(c / 2) * r ^ 2) ≤ C := by
    calc |r| ^ k * Real.exp (-(c / 2) * r ^ 2)
        ≤ (1 + (r ^ 2) ^ k) * Real.exp (-(c / 2) * r ^ 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * r ^ 2) + (r ^ 2) ^ k * Real.exp (-(c / 2) * r ^ 2) := by ring
      _ ≤ 1 + (2 / c) ^ k * (Nat.factorial k : ℝ) :=
          add_le_add (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) hre
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma integrable_one_add_norm_pow4_mul_exp_neg_sq [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖ ^ 4) * Real.exp (-c * ‖x‖ ^ 2)) volume := by
  classical
  let G : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (1 + (Fintype.card ι : ℝ) * ∑ j : ι, (x j) ^ 4) * Real.exp (-c * ‖x‖ ^ 2)
  have hG_int : Integrable G volume := by
    rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
    have hexp_prod : ∀ y : ι → ℝ,
        Real.exp (-c * ‖WithLp.toLp 2 y‖ ^ 2) = ∏ i : ι, Real.exp (-c * (y i) ^ 2) := fun y ↦ by
      have hn : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : ι, (y i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [sq]
      rw [hn, Finset.mul_sum, Real.exp_sum]
    have hsplit : (G ∘ WithLp.toLp 2) = fun y : ι → ℝ ↦
        (∏ i : ι, Real.exp (-c * (y i) ^ 2)) +
          (Fintype.card ι : ℝ) * ∑ j : ι,
            ∏ i : ι, (if i = j then (y i) ^ 4 * Real.exp (-c * (y i) ^ 2)
              else Real.exp (-c * (y i) ^ 2)) := by
      ext y
      dsimp only [Function.comp_def, G]
      rw [hexp_prod, add_mul, one_mul, mul_assoc]
      congr 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : (∏ i : ι, (if i = j then (y i) ^ 4 * Real.exp (-c * (y i) ^ 2)
          else Real.exp (-c * (y i) ^ 2))) =
          (∏ i : ι, (if i = j then (y i) ^ 4 else 1)) * ∏ i : ι, Real.exp (-c * (y i) ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hprod, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    change Integrable (G ∘ WithLp.toLp 2) volume
    rw [hsplit]
    have h0 : Integrable (fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (-c * (y i) ^ 2)) volume := by
      rw [MeasureTheory.volume_pi]
      exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hc
    have hj : ∀ j : ι, Integrable (fun y : ι → ℝ ↦
        ∏ i : ι, (if i = j then (y i) ^ 4 * Real.exp (-c * (y i) ^ 2)
          else Real.exp (-c * (y i) ^ 2))) volume := fun j ↦ by
      rw [MeasureTheory.volume_pi]
      refine Integrable.fintype_prod
        (f := fun i (r : ℝ) ↦ if i = j then r ^ 4 * Real.exp (-c * r ^ 2)
          else Real.exp (-c * r ^ 2)) fun i ↦ ?_
      split_ifs
      · have hpow4 : ∀ r : ℝ, |r| ^ 4 = r ^ 4 := fun r ↦ by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        simpa only [hpow4] using integrable_pow_mul_exp_neg_sq_real hc 4
      · exact integrable_exp_neg_mul_sq hc
    exact h0.add ((integrable_finsetSum Finset.univ fun j _ ↦ hj j).const_mul _)
  refine hG_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hnorm_four : ‖x‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (x i) ^ 4 := by
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : ι, (x i) ^ 2) ^ 2 := by rw [hnorm_sq]
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ((x i) ^ 2) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ (x i) ^ 2)
      _ = (Fintype.card ι : ℝ) * ∑ i : ι, (x i) ^ 4 := by
          refine congrArg ((Fintype.card ι : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma hasFDerivAt_gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (gaussianDriftDensity c σ t)
      ((-(gaussianDriftDensity c σ t x / (t * σ ^ 2))) • innerSL ℝ (x - t • c)) x := by
  have hnorm : HasFDerivAt (fun y ↦ ‖y - t • c‖ ^ 2) (2 • innerSL ℝ (x - t • c)) x :=
    ((hasFDerivAt_id x).sub_const (t • c)).norm_sq
  have hexp_arg : HasFDerivAt (fun y ↦ -‖y - t • c‖ ^ 2 / (2 * t * σ ^ 2))
      ((-(2 * t * σ ^ 2)⁻¹) • (2 • innerSL ℝ (x - t • c))) x := by
    have hneg := hnorm.neg.mul_const (2 * t * σ ^ 2)⁻¹
    refine (hneg.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [div_eq_mul_inv])).congr_fderiv ?_
    ext1 v
    simp
  have hprod := (hexp_arg.exp).const_mul ((2 * Real.pi * t * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2))
  refine hprod.congr_fderiv ?_
  ext1 v
  simp only [gaussianDriftDensity_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [ht.ne', hσ.ne']
  ring

private lemma spatialGrad_gaussianDriftDensity [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    spatialGrad (gaussianDriftDensity c σ t) x =
      (-(gaussianDriftDensity c σ t x / (t * σ ^ 2))) • (x - t • c) := by
  ext i
  rw [spatialGrad_apply, (hasFDerivAt_gaussianDriftDensity c hσ ht x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]

@[fun_prop]
private lemma continuous_gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ} :
    Continuous (gaussianDriftDensity c σ t) := by
  unfold gaussianDriftDensity
  fun_prop

@[fun_prop]
private lemma measurable_gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ} :
    Measurable (gaussianDriftDensity c σ t) :=
  (continuous_gaussianDriftDensity c).measurable

private lemma hasDerivAt_gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun u ↦ gaussianDriftDensity c σ u x)
      (gaussianDriftDensity c σ t x *
        (-(Fintype.card ι : ℝ) / (2 * t) + ⟪x - t • c, c⟫_ℝ / (t * σ ^ 2) +
          ‖x - t • c‖ ^ 2 / (2 * t ^ 2 * σ ^ 2))) t := by
  let d : ℝ := Fintype.card ι
  have harg1 : HasDerivAt (fun u ↦ 2 * Real.pi * u * σ ^ 2) (2 * Real.pi * σ ^ 2) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).mul_const (σ ^ 2)
    refine this.congr_deriv ?_; ring
  have hrpow : HasDerivAt (fun u ↦ (2 * Real.pi * u * σ ^ 2) ^ (-d / 2))
      ((-d / 2) * (2 * Real.pi * t * σ ^ 2) ^ (-d / 2 - 1) * (2 * Real.pi * σ ^ 2)) t :=
    (harg1.rpow_const (Or.inl (by positivity))).congr_deriv (by ring)
  have hrpow' : HasDerivAt (fun u ↦ (2 * Real.pi * u * σ ^ 2) ^ (-d / 2))
      ((2 * Real.pi * t * σ ^ 2) ^ (-d / 2) * (-d / (2 * t))) t := by
    refine hrpow.congr_deriv ?_
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp [ht.ne', hσ.ne', Real.pi_ne_zero]
  have hvec : HasDerivAt (fun u ↦ x - u • c) (-c) t := by
    simpa using ((hasDerivAt_id t).smul_const c).const_sub x
  have hnsq : HasDerivAt (fun u ↦ ‖x - u • c‖ ^ 2) (2 * ⟪x - t • c, -c⟫_ℝ) t := hvec.norm_sq
  have hden : HasDerivAt (fun u ↦ 2 * u * σ ^ 2) (2 * σ ^ 2) t := by
    have := ((hasDerivAt_id t).const_mul 2).mul_const (σ ^ 2)
    refine this.congr_deriv ?_; ring
  have hquot : HasDerivAt (fun u ↦ -‖x - u • c‖ ^ 2 / (2 * u * σ ^ 2))
      ((-(2 * ⟪x - t • c, -c⟫_ℝ) * (2 * t * σ ^ 2) - (-‖x - t • c‖ ^ 2) * (2 * σ ^ 2)) /
        (2 * t * σ ^ 2) ^ 2) t :=
    (hnsq.neg).div hden (by positivity)
  have hprod := hrpow'.mul hquot.exp
  refine hprod.congr_deriv ?_
  simp only [gaussianDriftDensity_apply, inner_neg_right, d]
  field_simp [ht.ne', hσ.ne', Real.pi_ne_zero]
  ring

private lemma gaussianDriftDensity_flux_eq [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    (fun y ↦ -(gaussianDriftDensity c σ t y • c) +
      (1 / 2 : ℝ) • ((σ ^ 2) • (1 : Matrix ι ι ℝ)).toEuclideanLin
        (spatialGrad (gaussianDriftDensity c σ t) y)) =
      fun y ↦ gaussianDriftDensity c σ t y • (-c - (2 * t)⁻¹ • (y - t • c)) := by
  ext y i
  have hD : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).toEuclideanLin
      (spatialGrad (gaussianDriftDensity c σ t) y) =
      σ ^ 2 • spatialGrad (gaussianDriftDensity c σ t) y := by
    ext j
    simp
  rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, hD,
    spatialGrad_gaussianDriftDensity c hσ ht y]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.neg_apply]
  field_simp [ht.ne', hσ.ne']; ring

private lemma fderiv_gaussianDriftDensity_flux_apply [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ (gaussianDriftDensity c σ t y • (-c - (2 * t)⁻¹ • (y - t • c))) i) x
        (EuclideanSpace.single i 1) =
      gaussianDriftDensity c σ t x *
        (-(t * σ ^ 2)⁻¹ * (x i - t * c i) * (-c i - (2 * t)⁻¹ * (x i - t * c i)) -
          (2 * t)⁻¹) := by
  have h1 := hasFDerivAt_gaussianDriftDensity c hσ ht x
  let πi : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y i) πi x := πi.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ -c i - (2 * t)⁻¹ * (y i - t * c i))
      ((-(2 * t)⁻¹) • πi) x :=
    (((hcoord.sub_const (t * c i)).const_mul
      (2 * t)⁻¹).const_sub (-c i)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have heq : (fun y ↦ (gaussianDriftDensity c σ t y • (-c - (2 * t)⁻¹ • (y - t • c))) i) =
      fun y ↦ gaussianDriftDensity c σ t y * (-c i - (2 * t)⁻¹ * (y i - t * c i)) := by
    ext y; simp
  rw [heq, (HasFDerivAt.fun_mul h1 h2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, πi,
    PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
    PiLp.sub_apply, PiLp.smul_apply]
  field_simp [ht.ne', hσ.ne']; ring

/-- `gaussianDriftDensity c σ` solves the constant-drift isotropic Fokker–Planck PDE
$\partial_t p_t = -\nabla \cdot (p_t c) + \frac{1}{2} \nabla \cdot (\sigma^2 I \nabla p_t)$
for all $t > 0$ and $\sigma > 0$. -/
theorem deriv_gaussianDriftDensity_eq_fokkerPlanckRHS [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    deriv (fun u ↦ gaussianDriftDensity c σ u x) t =
      fokkerPlanckRHS (fun _ ↦ c) ((σ ^ 2) • (1 : Matrix ι ι ℝ))
        (gaussianDriftDensity c σ t) x := by
  rw [(hasDerivAt_gaussianDriftDensity c hσ ht x).deriv]
  let p := gaussianDriftDensity c σ t
  have hp_diff : Differentiable ℝ p :=
    fun y ↦ (hasFDerivAt_gaussianDriftDensity c hσ ht y).differentiableAt
  have hgrad_diff : Differentiable ℝ (spatialGrad p) := by
    have heq : spatialGrad p = (-(t * σ ^ 2)⁻¹) • fun y ↦ p y • (y - t • c) := by
      ext y i
      dsimp only [p]
      rw [Pi.smul_apply, spatialGrad_gaussianDriftDensity c hσ ht y]
      simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]; exact (hp_diff.smul (differentiable_id.sub_const (t • c))).const_smul _
  rw [fokkerPlanckRHS_eq_vecDiv_flux (differentiableAt_const c) (hp_diff x) (hgrad_diff x),
    gaussianDriftDensity_flux_eq c hσ ht, vecDiv_apply]
  simp_rw [fderiv_gaussianDriftDensity_flux_apply c hσ ht _ x, ← Finset.mul_sum]
  congr 1
  have hsplit : (∑ i : ι, (-(t * σ ^ 2)⁻¹ * (x i - t * c i) *
      (-c i - (2 * t)⁻¹ * (x i - t * c i)) - (2 * t)⁻¹)) =
      ∑ i : ι, ((x i - t * c i) * c i / (t * σ ^ 2) + (x i - t * c i) ^ 2 / (2 * t ^ 2 * σ ^ 2)) -
        ∑ _i : ι, (2 * t)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [ht.ne', hσ.ne']; ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.sum_div]
  have h1 : ∑ i : ι, (x i - t * c i) * c i = ⟪x - t • c, c⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have h2 : ∑ i : ι, (x i - t * c i) ^ 2 = ‖x - t • c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [h1, h2]; ring

private lemma gaussianDriftDensity_le_exp_bound [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t τ : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ 2 * t) (x : EuclideanSpace ℝ ι) :
    gaussianDriftDensity c σ τ x ≤
      (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp ((2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2)) *
        Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith) hτ1
  have hpi_le : (2 * Real.pi * τ * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) ≤
      (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ1 (by positivity)) (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hsq_half : (1 / 2 : ℝ) * ‖x‖ ^ 2 - ‖τ • c‖ ^ 2 ≤ ‖x - τ • c‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg x)
      (by simpa [sub_add_cancel] using norm_add_le (x - τ • c) (τ • c)) 2
    linarith [two_mul_le_add_sq ‖x - τ • c‖ ‖τ • c‖]
  have htau_norm : ‖τ • c‖ ^ 2 ≤ (2 * t * ‖c‖) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hτ2 (norm_nonneg _)) 2
  have hexp : -‖x - τ • c‖ ^ 2 / (2 * τ * σ ^ 2) ≤
      (2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2) - (1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2 := by
    have h1 : -‖x - τ • c‖ ^ 2 / (2 * τ * σ ^ 2) ≤
        (‖τ • c‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) / (2 * τ * σ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : ‖τ • c‖ ^ 2 / (2 * τ * σ ^ 2) ≤ (2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2) :=
      div_le_div₀ (by positivity) htau_norm (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ1 (by norm_num)) (by positivity))
    have h3 : (1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖ ^ 2) / (2 * τ * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc (1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2 * (2 * τ * σ ^ 2)
          ≤ (1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2 * (4 * t * σ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by field_simp [ht.ne', hσ.ne']; ring
    linarith [show (‖τ • c‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) / (2 * τ * σ ^ 2) =
      ‖τ • c‖ ^ 2 / (2 * τ * σ ^ 2) - ((1 / 2 : ℝ) * ‖x‖ ^ 2) / (2 * τ * σ ^ 2) by ring]
  calc gaussianDriftDensity c σ τ x
      ≤ (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp ((2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2) - (1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2) :=
        mul_le_mul hpi_le (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [Real.exp_sub, div_eq_mul_inv (Real.exp _), ← Real.exp_neg, neg_mul]
        ring

private lemma integrable_of_abs_le_poly_gaussian [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t C : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) {F : EuclideanSpace ℝ ι → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : ∀ x, |F x| ≤ C * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ t x) :
    Integrable F volume := by
  let P : ℝ := (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp ((2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2))
  refine ((integrable_one_add_norm_pow4_mul_exp_neg_sq
    (by positivity : 0 < 1 / (8 * t * σ ^ 2))).const_mul (|C| * P)).mono' hFm
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |F x| ≤ C * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ t x := hF x
    _ ≤ |C| * (1 + ‖x‖ ^ 4) * (P * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (gaussianDriftDensity_le_exp_bound c hσ ht (by linarith) (by linarith) x)
          (gaussianDriftDensity_pos c hσ ht x).le (by positivity)
    _ = |C| * P * ((1 + ‖x‖ ^ 4) * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2)) := by ring


/-- Quadratic form reduction for the inverse square root of a positive-definite matrix:
$\|D^{-1/2} v\|^2 = \langle D^{-1} v, v \rangle$. -/
theorem norm_inv_sqrt_toEuclideanLin_sq [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt D)⁻¹.toEuclideanLin v‖ ^ 2 = ⟪D⁻¹.toEuclideanLin v, v⟫_ℝ := by
  have hR_herm : (CFC.sqrt D).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).isHermitian
  have hR_inv_herm : (CFC.sqrt D)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hR_herm.eq]
  have hRR_inv : (CFC.sqrt D)⁻¹ * (CFC.sqrt D)⁻¹ = D⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
  rw [← real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply (CFC.sqrt D)⁻¹ v,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    hR_inv_herm.eq, ← mul_apply_eq_comp, ← map_mul, hRR_inv, Matrix.toEuclideanCLM_apply,
    real_inner_comm]

/-- Positive definiteness of spherical diffusion $D = \sigma^2 I$ for $\sigma > 0$. -/
theorem posDef_spherical [Finite ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  · have hmul : ((σ ^ 2) • (1 : Matrix ι ι ℝ)) *ᵥ x = σ ^ 2 • x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    have hdot : 0 < x ⬝ᵥ x := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    rw [hmul, star_trivial, dotProduct_smul, smul_eq_mul]
    exact mul_pos (sq_pos_of_pos hσ) hdot

/-- Spherical-noise identity $\|(\sigma^2 I)^{-1/2} v\|^2 = \|v\|^2 / \sigma^2$ for
$\sigma > 0$. -/
theorem norm_inv_sqrt_spherical_sq [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)))⁻¹.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 / σ ^ 2 := by
  have hD := posDef_spherical (ι := ι) hσ
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', mul_one, one_smul])
  have hlin : ((σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v = (σ ^ 2)⁻¹ • v := by
    ext i
    simp
  rw [norm_inv_sqrt_toEuclideanLin_sq hD v, hinv, hlin, inner_smul_left,
    real_inner_self_eq_norm_sq, conj_trivial, div_eq_inv_mul]

private lemma integrable_gaussianDriftDensity [Fintype ι] (c : EuclideanSpace ℝ ι) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) : Integrable (gaussianDriftDensity c σ t) volume := by
  by_contra hni
  have h1 := integral_gaussianDriftDensity_eq_one c hσ ht
  rw [integral_undef hni] at h1
  exact zero_ne_one h1

private lemma integrable_of_abs_le_poly_exp [Fintype ι] {a C : ℝ} (ha : 0 < a)
    {F : EuclideanSpace ℝ ι → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : ∀ x, |F x| ≤ C * (1 + ‖x‖ ^ 4) * Real.exp (-a * ‖x‖ ^ 2)) :
    Integrable F volume := by
  refine ((integrable_one_add_norm_pow4_mul_exp_neg_sq ha).const_mul |C|).mono' hFm
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |F x| ≤ C * (1 + ‖x‖ ^ 4) * Real.exp (-a * ‖x‖ ^ 2) := hF x
    _ ≤ |C| * (1 + ‖x‖ ^ 4) * Real.exp (-a * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (Real.exp_pos _).le
    _ = |C| * ((1 + ‖x‖ ^ 4) * Real.exp (-a * ‖x‖ ^ 2)) := by ring

private lemma integrable_of_abs_le_poly_gaussian_nhd [Fintype ι] (c : EuclideanSpace ℝ ι)
    {σ t τ C : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ 2 * t)
    {F : EuclideanSpace ℝ ι → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : ∀ x, |F x| ≤ C * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ τ x) :
    Integrable F volume := by
  let P : ℝ := (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp ((2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2))
  refine integrable_of_abs_le_poly_exp (by positivity : 0 < 1 / (8 * t * σ ^ 2)) hFm
    (C := |C| * P) fun x ↦ ?_
  calc |F x| ≤ C * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ τ x := hF x
    _ ≤ |C| * (1 + ‖x‖ ^ 4) * (P * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (gaussianDriftDensity_le_exp_bound c hσ ht hτ1 hτ2 x)
          (gaussianDriftDensity_pos c hσ (lt_of_lt_of_le (by linarith) hτ1) x).le
          (by positivity)
    _ = |C| * P * (1 + ‖x‖ ^ 4) * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2) := by ring

private lemma differentiable_spatialGrad_gaussianDriftDensity [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Differentiable ℝ (spatialGrad (gaussianDriftDensity c σ t)) := by
  have hp_diff : Differentiable ℝ (gaussianDriftDensity c σ t) :=
    fun y ↦ (hasFDerivAt_gaussianDriftDensity c hσ ht y).differentiableAt
  have heq : spatialGrad (gaussianDriftDensity c σ t) =
      (-(t * σ ^ 2)⁻¹) • fun y ↦ gaussianDriftDensity c σ t y • (y - t • c) := by
    ext y i
    rw [Pi.smul_apply, spatialGrad_gaussianDriftDensity c hσ ht y]
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [heq]
  exact (hp_diff.smul (differentiable_id.sub_const (t • c))).const_smul _

private lemma log_gaussianDriftDensity_div_eq [Fintype ι] (c cHat : EuclideanSpace ℝ ι)
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (x : EuclideanSpace ℝ ι) :
    Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x) =
      (2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)) / (2 * s * σ ^ 2) := by
  have hpre : (2 * Real.pi * s * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 := by positivity
  have hdiff_sq : -‖x - s • c‖ ^ 2 + ‖x - s • cHat‖ ^ 2 =
      2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
      inner_smul_right, inner_smul_right, inner_sub_right]
    ring
  have hdiv : gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x =
      Real.exp ((2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)) /
        (2 * s * σ ^ 2)) := by
    simp only [gaussianDriftDensity_apply]
    rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub, ← hdiff_sq]
    congr 1; ring
  rw [hdiv, Real.log_exp]

private lemma logScore_gaussianDriftDensity [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    logScore (gaussianDriftDensity c σ t) x = (-(t * σ ^ 2)⁻¹) • (x - t • c) := by
  rw [logScore_eq_inv_smul_spatialGrad (hasFDerivAt_gaussianDriftDensity c hσ ht x).differentiableAt
    (gaussianDriftDensity_pos c hσ ht x).ne', spatialGrad_gaussianDriftDensity c hσ ht x,
    smul_smul]
  congr 1
  have hp : gaussianDriftDensity c σ t x ≠ 0 := (gaussianDriftDensity_pos c hσ ht x).ne'
  field_simp [hp]

private lemma logScore_gaussianDriftDensity_sub [Fintype ι] [DecidableEq ι]
    (c cHat : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    logScore (gaussianDriftDensity c σ t) x - logScore (gaussianDriftDensity cHat σ t) x =
      (σ ^ 2)⁻¹ • (c - cHat) := by
  rw [logScore_gaussianDriftDensity c hσ ht x, logScore_gaussianDriftDensity cHat hσ ht x]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [ht.ne', hσ.ne']
  ring

private lemma one_add_norm_mul_one_add_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    (1 + ‖x‖) * (1 + ‖x‖ ^ 2) ≤ 4 * (1 + ‖x‖ ^ 4) := by
  have hr : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 4 := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · linarith [pow_nonneg hr 4]
    · have : ‖x‖ ^ 1 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx.le (by omega)
      linarith
  have h2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4 := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
  have h3 : ‖x‖ ^ 3 ≤ 1 + ‖x‖ ^ 4 := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have : ‖x‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hr hx 3
      linarith [pow_nonneg hr 4]
    · have : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx.le (by omega)
      linarith
  nlinarith

private lemma one_add_norm_le_four_mul {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    1 + ‖x‖ ≤ 4 * (1 + ‖x‖ ^ 4) := by
  have h1 := one_add_norm_mul_one_add_norm_sq_le x
  have h2 : 1 + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖x‖ ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖])
  linarith

private lemma one_add_norm_sq_le_four_mul {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    1 + ‖x‖ ^ 2 ≤ 4 * (1 + ‖x‖ ^ 4) := by
  have h1 := one_add_norm_mul_one_add_norm_sq_le x
  have h2 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) * (1 + ‖x‖ ^ 2) :=
    le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg x])
  linarith

private lemma norm_sub_smul_sq_le_nhd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2 * t) (c x : E) :
    ‖x - s • c‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * (2 * t * ‖c‖) ^ 2 := by
  have h1 : ‖x - s • c‖ ≤ ‖x‖ + 2 * t * ‖c‖ := by
    calc ‖x - s • c‖ ≤ ‖x‖ + ‖s • c‖ := norm_sub_le x (s • c)
      _ = ‖x‖ + s * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ ‖x‖ + 2 * t * ‖c‖ := by gcongr
  have h2 : ‖x - s • c‖ ^ 2 ≤ (‖x‖ + 2 * t * ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - 2 * t * ‖c‖)]

private lemma abs_gaussianDrift_derivFactor_le [Fintype ι] (u : EuclideanSpace ℝ ι)
    {σ t s : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hs1 : t / 2 ≤ s) (hs2 : s ≤ 2 * t)
    (x : EuclideanSpace ℝ ι) :
    |-(Fintype.card ι : ℝ) / (2 * s) + ⟪x - s • u, u⟫_ℝ / (s * σ ^ 2) +
        ‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)| ≤
      ((Fintype.card ι : ℝ) / t + (2 * t * ‖u‖ ^ 2 + ‖u‖) / (t / 2 * σ ^ 2) +
        ((2 * t * ‖u‖) ^ 2 + 1) / ((t / 2) ^ 2 * σ ^ 2)) * (1 + ‖x‖ ^ 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs1
  have h1 : |-(Fintype.card ι : ℝ) / (2 * s)| ≤ (Fintype.card ι : ℝ) / t := by
    rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht (by linarith)
  have h2 : |⟪x - s • u, u⟫_ℝ / (s * σ ^ 2)| ≤
      (2 * t * ‖u‖ ^ 2 + ‖u‖) / (t / 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos hs_pos (sq_pos_of_pos hσ))]
    have hnorm : |⟪x - s • u, u⟫_ℝ| ≤ (2 * t * ‖u‖ ^ 2 + ‖u‖) * (1 + ‖x‖ ^ 2) := by
      calc |⟪x - s • u, u⟫_ℝ| ≤ ‖x - s • u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖x‖ + 2 * t * ‖u‖) * ‖u‖ := by
            gcongr
            calc ‖x - s • u‖ ≤ ‖x‖ + ‖s • u‖ := norm_sub_le x (s • u)
              _ = ‖x‖ + s * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
              _ ≤ ‖x‖ + 2 * t * ‖u‖ := by gcongr
        _ = ‖u‖ * ‖x‖ + 2 * t * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ * (1 + ‖x‖ ^ 2) + 2 * t * ‖u‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)])
                (norm_nonneg u))
              (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖]))
        _ = (2 * t * ‖u‖ ^ 2 + ‖u‖) * (1 + ‖x‖ ^ 2) := by ring
    calc |⟪x - s • u, u⟫_ℝ| / (s * σ ^ 2)
        ≤ (2 * t * ‖u‖ ^ 2 + ‖u‖) * (1 + ‖x‖ ^ 2) / (s * σ ^ 2) :=
          div_le_div_of_nonneg_right hnorm (by positivity)
      _ ≤ (2 * t * ‖u‖ ^ 2 + ‖u‖) * (1 + ‖x‖ ^ 2) / (t / 2 * σ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hs1 (by positivity))
      _ = (2 * t * ‖u‖ ^ 2 + ‖u‖) / (t / 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
  have h3 : |‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)| ≤
      ((2 * t * ‖u‖) ^ 2 + 1) / ((t / 2) ^ 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    have hn := norm_sub_smul_sq_le_nhd hs_pos.le hs2 u x
    calc ‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)
        ≤ (2 * ‖x‖ ^ 2 + 2 * (2 * t * ‖u‖) ^ 2) / (2 * (t / 2) ^ 2 * σ ^ 2) :=
          div_le_div₀ (by positivity) hn (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs1 2) (by norm_num))
              (by positivity))
      _ = (‖x‖ ^ 2 + (2 * t * ‖u‖) ^ 2) / ((t / 2) ^ 2 * σ ^ 2) := by ring
      _ ≤ (((2 * t * ‖u‖) ^ 2 + 1) * (1 + ‖x‖ ^ 2)) / ((t / 2) ^ 2 * σ ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (2 * t * ‖u‖), sq_nonneg ‖x‖]
      _ = ((2 * t * ‖u‖) ^ 2 + 1) / ((t / 2) ^ 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
  calc |-(Fintype.card ι : ℝ) / (2 * s) + ⟪x - s • u, u⟫_ℝ / (s * σ ^ 2) +
          ‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)|
      ≤ |-(Fintype.card ι : ℝ) / (2 * s) + ⟪x - s • u, u⟫_ℝ / (s * σ ^ 2)| +
          |‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)| := abs_add_le _ _
    _ ≤ (|-(Fintype.card ι : ℝ) / (2 * s)| + |⟪x - s • u, u⟫_ℝ / (s * σ ^ 2)|) +
          |‖x - s • u‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Fintype.card ι : ℝ) / t * (1 + ‖x‖ ^ 2) +
          (2 * t * ‖u‖ ^ 2 + ‖u‖) / (t / 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) +
          ((2 * t * ‖u‖) ^ 2 + 1) / ((t / 2) ^ 2 * σ ^ 2) * (1 + ‖x‖ ^ 2) := by
        refine add_le_add (add_le_add ?_ h2) h3
        calc |-(Fintype.card ι : ℝ) / (2 * s)| ≤ (Fintype.card ι : ℝ) / t := h1
          _ ≤ (Fintype.card ι : ℝ) / t * (1 + ‖x‖ ^ 2) :=
              le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖])
    _ = _ := by ring

/-- Instantiates `FokkerPlanckEntropySetup` on the genuine, non-degenerate pair of constant-drift
isotropic Gaussian PDE solutions `gaussianDriftDensity c σ` and `gaussianDriftDensity cHat σ`
with diffusion matrix $D = \sigma^2 I$ at any positive time $t > 0$ and noise scale
$\sigma > 0$. -/
theorem gaussianDriftDensity_fokkerPlanckSetup [Fintype ι] [DecidableEq ι]
    (c cHat : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Nonempty (FokkerPlanckEntropySetup ι (gaussianDriftDensity c σ)
      (gaussianDriftDensity cHat σ) (fun _ _ ↦ c) (fun _ _ ↦ cHat)
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)) t) := by
  let D : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hD : D.PosDef := posDef_spherical (ι := ι) hσ
  let nhd : Set ℝ := Set.Icc (t / 2) (2 * t)
  have hnhd : nhd ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hs_pos : ∀ s ∈ nhd, 0 < s := fun s hs ↦ lt_of_lt_of_le (by linarith) hs.1
  let Cd : EuclideanSpace ℝ ι → ℝ := fun u ↦
    (Fintype.card ι : ℝ) / t + (2 * t * ‖u‖ ^ 2 + ‖u‖) / (t / 2 * σ ^ 2) +
      ((2 * t * ‖u‖) ^ 2 + 1) / ((t / 2) ^ 2 * σ ^ 2)
  let Ckl : ℝ := (2 * ‖c - cHat‖ + 2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) / σ ^ 2
  have hlog_abs : ∀ s ∈ nhd, ∀ x,
      |Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)| ≤
        Ckl * (1 + ‖x‖) := fun s hs x ↦ by
    have hsp := hs_pos s hs
    rw [log_gaussianDriftDensity_div_eq c cHat hσ hsp x, abs_div,
      abs_of_pos (by positivity : 0 < 2 * s * σ ^ 2)]
    have hnum : |2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)| ≤
        2 * s * (‖x‖ * ‖c - cHat‖) + s * (2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) := by
      calc |2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)|
          ≤ |2 * s * ⟪x, c - cHat⟫_ℝ| + |s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)| := abs_add_le _ _
        _ = 2 * s * |⟪x, c - cHat⟫_ℝ| + s ^ 2 * |‖cHat‖ ^ 2 - ‖c‖ ^ 2| := by
            simp_rw [abs_mul]
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsp,
              abs_of_pos (sq_pos_of_pos hsp)]
        _ ≤ 2 * s * (‖x‖ * ‖c - cHat‖) + s * (2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (c - cHat)) (by positivity)) ?_
            calc s ^ 2 * |‖cHat‖ ^ 2 - ‖c‖ ^ 2| = s * (s * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) := by ring
              _ ≤ s * (2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)) hsp.le
    calc |2 * s * ⟪x, c - cHat⟫_ℝ + s ^ 2 * (‖cHat‖ ^ 2 - ‖c‖ ^ 2)| / (2 * s * σ ^ 2)
        ≤ (2 * s * (‖x‖ * ‖c - cHat‖) + s * (2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|)) /
            (2 * s * σ ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 * ‖c - cHat‖ * ‖x‖ + 2 * t * |‖cHat‖ ^ 2 - ‖c‖ ^ 2|) / (2 * σ ^ 2) := by
          field_simp [hsp.ne', hσ.ne']
      _ ≤ Ckl * (1 + ‖x‖) := by
          dsimp only [Ckl]
          rw [div_mul_eq_mul_div]
          refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [sq_pos_of_pos hσ])
          nlinarith [norm_nonneg x, norm_nonneg (c - cHat), abs_nonneg (‖cHat‖ ^ 2 - ‖c‖ ^ 2),
            mul_nonneg (norm_nonneg x) (abs_nonneg (‖cHat‖ ^ 2 - ‖c‖ ^ 2))]
  let P_c : ℝ := (2 * Real.pi * (t / 2) * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp ((2 * t * ‖c‖) ^ 2 / (2 * (t / 2) * σ ^ 2))
  let Cbound : ℝ := (4 * Cd c * (Ckl + 1) + 4 * Cd cHat) * P_c
  let boundFn : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ Cbound * (1 + ‖x‖ ^ 4) * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2)
  have hflux_int : ∀ (u : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ) (Cg : ℝ),
      AEStronglyMeasurable g volume →
      (∀ x, |g x| ≤ Cg * (1 + ‖x‖)) →
      ∀ i : ι,
        Integrable (fun x ↦
          ((-(gaussianDriftDensity u σ t x • u) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) x)) i) *
            (gaussianDriftDensity c σ t x / gaussianDriftDensity u σ t x) * g x) volume := by
    intro u g Cg hgm hg i
    have hfl := gaussianDriftDensity_flux_eq u hσ ht
    have heq : (fun x ↦
        ((-(gaussianDriftDensity u σ t x • u) +
          (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) x)) i) *
          (gaussianDriftDensity c σ t x / gaussianDriftDensity u σ t x) * g x) =
        fun x ↦ gaussianDriftDensity c σ t x * (-u i - (2 * t)⁻¹ * (x i - t * u i)) * g x := by
      ext x
      have hxi := congrFun (congrArg (fun f y ↦ (f y) i) hfl) x
      dsimp only at hxi
      rw [hxi]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.neg_apply]
      have hne : gaussianDriftDensity u σ t x ≠ 0 := (gaussianDriftDensity_pos u hσ ht x).ne'
      field_simp [hne]
    rw [heq]
    let Cu : ℝ := ‖u‖ + (2 * t)⁻¹ * (1 + t * ‖u‖)
    refine integrable_of_abs_le_poly_gaussian_nhd c hσ ht (τ := t) (by linarith) (by linarith)
      (C := 4 * Cu * |Cg|) ((by fun_prop : AEStronglyMeasurable
        (fun x ↦ gaussianDriftDensity c σ t x * (-u i - (2 * t)⁻¹ * (x i - t * u i)))
        volume).mul hgm) fun x ↦ ?_
    have hx_i : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hu_i : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hfac : |-u i - (2 * t)⁻¹ * (x i - t * u i)| ≤ Cu * (1 + ‖x‖ ^ 2) := by
      have habs_sub : |x i - t * u i| ≤ ‖x‖ + t * ‖u‖ := by
        calc |x i - t * u i| ≤ |x i| + |t * u i| := abs_sub _ _
          _ = |x i| + t * |u i| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ ‖x‖ + t * ‖u‖ := add_le_add hx_i (mul_le_mul_of_nonneg_left hu_i ht.le)
      calc |-u i - (2 * t)⁻¹ * (x i - t * u i)|
          ≤ |-u i| + |(2 * t)⁻¹ * (x i - t * u i)| := abs_sub _ _
        _ = |u i| + (2 * t)⁻¹ * |x i - t * u i| := by
            rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * t))]
        _ ≤ ‖u‖ + (2 * t)⁻¹ * (‖x‖ + t * ‖u‖) :=
            add_le_add hu_i (mul_le_mul_of_nonneg_left habs_sub (by positivity))
        _ ≤ ‖u‖ * (1 + ‖x‖ ^ 2) + (2 * t)⁻¹ * ((1 + ‖x‖ ^ 2) + t * ‖u‖ * (1 + ‖x‖ ^ 2)) := by
            refine add_le_add
              (le_mul_of_one_le_right (norm_nonneg _) (by linarith [sq_nonneg ‖x‖])) ?_
            refine mul_le_mul_of_nonneg_left (add_le_add
              (by nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)])
              (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖])))
              (by positivity)
        _ = Cu * (1 + ‖x‖ ^ 2) := by dsimp only [Cu]; ring
    have hg_x : |g x| ≤ |Cg| * (1 + ‖x‖) :=
      (hg x).trans (mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity))
    rw [abs_mul, abs_mul, abs_of_pos (gaussianDriftDensity_pos c hσ ht x)]
    calc gaussianDriftDensity c σ t x * |-u i - (2 * t)⁻¹ * (x i - t * u i)| * |g x|
        ≤ gaussianDriftDensity c σ t x * (Cu * (1 + ‖x‖ ^ 2)) * (|Cg| * (1 + ‖x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac (gaussianDriftDensity_pos c hσ ht x).le)
            hg_x (abs_nonneg _)
            (mul_nonneg (gaussianDriftDensity_pos c hσ ht x).le (by dsimp only [Cu]; positivity))
      _ = (Cu * |Cg|) * ((1 + ‖x‖) * (1 + ‖x‖ ^ 2)) * gaussianDriftDensity c σ t x := by ring
      _ ≤ (Cu * |Cg|) * (4 * (1 + ‖x‖ ^ 4)) * gaussianDriftDensity c σ t x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_add_norm_mul_one_add_norm_sq_le x)
              (mul_nonneg (by dsimp only [Cu]; positivity) (abs_nonneg Cg)))
            (gaussianDriftDensity_pos c hσ ht x).le
      _ = 4 * Cu * |Cg| * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ t x := by ring
  have hflux_deriv_int : ∀ (u : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ) (Cg : ℝ),
      AEStronglyMeasurable g volume →
      (∀ x, |g x| ≤ Cg * (1 + ‖x‖)) →
      ∀ i : ι,
        Integrable (fun x ↦
          fderiv ℝ (fun y ↦
            (-(gaussianDriftDensity u σ t y • u) +
              (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) y)) i)
            x (EuclideanSpace.single i 1) *
            (gaussianDriftDensity c σ t x / gaussianDriftDensity u σ t x) * g x) volume := by
    intro u g Cg hgm hg i
    have hfl := gaussianDriftDensity_flux_eq u hσ ht
    have hfd : ∀ x,
        fderiv ℝ (fun y ↦
          (-(gaussianDriftDensity u σ t y • u) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) y)) i)
          x (EuclideanSpace.single i 1) =
          gaussianDriftDensity u σ t x *
            (-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) -
              (2 * t)⁻¹) := fun x ↦ by
      have hfn : (fun y ↦
          (-(gaussianDriftDensity u σ t y • u) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) y)) i) =
          fun y ↦ (gaussianDriftDensity u σ t y • (-u - (2 * t)⁻¹ • (y - t • u))) i := by
        ext y; exact congrFun (congrArg (fun f z ↦ (f z) i) hfl) y
      rw [hfn, fderiv_gaussianDriftDensity_flux_apply u hσ ht i x]
    have heq : (fun x ↦
        fderiv ℝ (fun y ↦
          (-(gaussianDriftDensity u σ t y • u) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (gaussianDriftDensity u σ t) y)) i)
          x (EuclideanSpace.single i 1) *
          (gaussianDriftDensity c σ t x / gaussianDriftDensity u σ t x) * g x) =
        fun x ↦ gaussianDriftDensity c σ t x *
          (-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) - (2 * t)⁻¹) *
            g x := by
      ext x
      rw [hfd x]
      have hne : gaussianDriftDensity u σ t x ≠ 0 := (gaussianDriftDensity_pos u hσ ht x).ne'
      field_simp [hne]
    rw [heq]
    let Cu1 : ℝ := 1 + t * ‖u‖
    let Cu2 : ℝ := ‖u‖ + (2 * t)⁻¹ * (1 + t * ‖u‖)
    let Cfac : ℝ := (t * σ ^ 2)⁻¹ * Cu1 * Cu2 + (2 * t)⁻¹
    refine integrable_of_abs_le_poly_gaussian_nhd c hσ ht (τ := t) (by linarith) (by linarith)
      (C := 8 * Cfac * |Cg|) ((by fun_prop : AEStronglyMeasurable
        (fun x ↦ gaussianDriftDensity c σ t x *
          (-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) - (2 * t)⁻¹))
        volume).mul hgm) fun x ↦ ?_
    have hx_i : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hu_i : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hxi_u : |x i - t * u i| ≤ Cu1 * (1 + ‖x‖) := by
      have habs_sub : |x i - t * u i| ≤ ‖x‖ + t * ‖u‖ := by
        calc |x i - t * u i| ≤ |x i| + |t * u i| := abs_sub _ _
          _ = |x i| + t * |u i| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ ‖x‖ + t * ‖u‖ := add_le_add hx_i (mul_le_mul_of_nonneg_left hu_i ht.le)
      calc |x i - t * u i| ≤ ‖x‖ + t * ‖u‖ := habs_sub
        _ ≤ (1 + ‖x‖) + t * ‖u‖ * (1 + ‖x‖) :=
            add_le_add (by linarith) (le_mul_of_one_le_right (by positivity)
              (by linarith [norm_nonneg x]))
        _ = Cu1 * (1 + ‖x‖) := by dsimp only [Cu1]; ring
    have hfac2 : |-u i - (2 * t)⁻¹ * (x i - t * u i)| ≤ Cu2 * (1 + ‖x‖) := by
      calc |-u i - (2 * t)⁻¹ * (x i - t * u i)|
          ≤ |-u i| + |(2 * t)⁻¹ * (x i - t * u i)| := abs_sub _ _
        _ = |u i| + (2 * t)⁻¹ * |x i - t * u i| := by
            rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * t))]
        _ ≤ ‖u‖ * (1 + ‖x‖) + (2 * t)⁻¹ * (Cu1 * (1 + ‖x‖)) :=
            add_le_add (le_trans hu_i (le_mul_of_one_le_right (norm_nonneg _)
              (by linarith [norm_nonneg x]))) (mul_le_mul_of_nonneg_left hxi_u (by positivity))
        _ = Cu2 * (1 + ‖x‖) := by dsimp only [Cu1, Cu2]; ring
    have h1x_sq : (1 + ‖x‖) * (1 + ‖x‖) ≤ 2 * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hprod_fac :
        |-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) - (2 * t)⁻¹| ≤
          2 * Cfac * (1 + ‖x‖ ^ 2) := by
      have hterm1 : (t * σ ^ 2)⁻¹ * |x i - t * u i| * |-u i - (2 * t)⁻¹ * (x i - t * u i)| ≤
          (t * σ ^ 2)⁻¹ * (Cu1 * (1 + ‖x‖)) * (Cu2 * (1 + ‖x‖)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hxi_u (by positivity)) hfac2 (abs_nonneg _)
          (by positivity)
      have hterm2 : (2 * t)⁻¹ ≤ (2 * t)⁻¹ * ((1 + ‖x‖) * (1 + ‖x‖)) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith [norm_nonneg x])
      calc |-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) - (2 * t)⁻¹|
          ≤ |-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i))| +
              |(2 * t)⁻¹| := abs_sub _ _
        _ = (t * σ ^ 2)⁻¹ * |x i - t * u i| * |-u i - (2 * t)⁻¹ * (x i - t * u i)| +
              (2 * t)⁻¹ := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : 0 < t * σ ^ 2)),
              abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * t))]
        _ ≤ (t * σ ^ 2)⁻¹ * (Cu1 * (1 + ‖x‖)) * (Cu2 * (1 + ‖x‖)) +
              (2 * t)⁻¹ * ((1 + ‖x‖) * (1 + ‖x‖)) := add_le_add hterm1 hterm2
        _ = Cfac * ((1 + ‖x‖) * (1 + ‖x‖)) := by dsimp only [Cfac]; ring
        _ ≤ Cfac * (2 * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1x_sq (by dsimp only [Cfac]; positivity)
        _ = 2 * Cfac * (1 + ‖x‖ ^ 2) := by ring
    have hg_x : |g x| ≤ |Cg| * (1 + ‖x‖) :=
      (hg x).trans (mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity))
    rw [abs_mul, abs_mul, abs_of_pos (gaussianDriftDensity_pos c hσ ht x)]
    calc gaussianDriftDensity c σ t x *
            |-(t * σ ^ 2)⁻¹ * (x i - t * u i) * (-u i - (2 * t)⁻¹ * (x i - t * u i)) - (2 * t)⁻¹| *
            |g x|
        ≤ gaussianDriftDensity c σ t x * (2 * Cfac * (1 + ‖x‖ ^ 2)) * (|Cg| * (1 + ‖x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_fac (gaussianDriftDensity_pos c hσ ht x).le)
            hg_x (abs_nonneg _)
            (mul_nonneg (gaussianDriftDensity_pos c hσ ht x).le
              (by dsimp only [Cfac, Cu1, Cu2]; positivity))
      _ = (2 * Cfac * |Cg|) * ((1 + ‖x‖) * (1 + ‖x‖ ^ 2)) * gaussianDriftDensity c σ t x := by ring
      _ ≤ (2 * Cfac * |Cg|) * (4 * (1 + ‖x‖ ^ 4)) * gaussianDriftDensity c σ t x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_add_norm_mul_one_add_norm_sq_le x)
              (by dsimp only [Cfac, Cu1, Cu2]; positivity))
            (gaussianDriftDensity_pos c hσ ht x).le
      _ = 8 * Cfac * |Cg| * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ t x := by ring
  have hlog_sub_deriv : ∀ i x,
      fderiv ℝ (fun y ↦ Real.log (gaussianDriftDensity c σ t y) + 1 -
        Real.log (gaussianDriftDensity cHat σ t y)) x (EuclideanSpace.single i 1) =
        (σ ^ 2)⁻¹ * (c i - cHat i) := fun i x ↦ by
    have hl1 : DifferentiableAt ℝ (fun y ↦ Real.log (gaussianDriftDensity c σ t y)) x :=
      (hasFDerivAt_gaussianDriftDensity c hσ ht x).differentiableAt.log
        (gaussianDriftDensity_pos c hσ ht x).ne'
    have hl2 : DifferentiableAt ℝ (fun y ↦ Real.log (gaussianDriftDensity cHat σ t y)) x :=
      (hasFDerivAt_gaussianDriftDensity cHat hσ ht x).differentiableAt.log
        (gaussianDriftDensity_pos cHat hσ ht x).ne'
    have hgrad_eq :
        spatialGrad (fun y ↦ Real.log (gaussianDriftDensity c σ t y) + 1 -
          Real.log (gaussianDriftDensity cHat σ t y)) x = (σ ^ 2)⁻¹ • (c - cHat) := by
      rw [spatialGrad_sub (hl1.add_const 1) hl2]
      have ha1 : spatialGrad (fun y ↦ Real.log (gaussianDriftDensity c σ t y) + 1) x =
          logScore (gaussianDriftDensity c σ t) x := by
        rw [spatialGrad_add hl1 (differentiableAt_const 1), spatialGrad_const, add_zero,
          logScore_apply]
      rw [ha1]
      change logScore (gaussianDriftDensity c σ t) x -
          logScore (gaussianDriftDensity cHat σ t) x = _
      exact logScore_gaussianDriftDensity_sub c cHat hσ ht x
    have hc := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hgrad_eq
    simpa [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] using hc
  have hlog_plus_one_meas : AEStronglyMeasurable
      (fun x ↦ Real.log (gaussianDriftDensity c σ t x) + 1 -
        Real.log (gaussianDriftDensity cHat σ t x)) volume := by
    have heq : (fun x ↦ Real.log (gaussianDriftDensity c σ t x) + 1 -
        Real.log (gaussianDriftDensity cHat σ t x)) =
        fun x ↦ Real.log (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x) + 1 := by
      ext x
      rw [Real.log_div (gaussianDriftDensity_pos c hσ ht x).ne'
        (gaussianDriftDensity_pos cHat hσ ht x).ne']
      ring
    rw [heq]
    simp_rw [log_gaussianDriftDensity_div_eq c cHat hσ ht]
    fun_prop
  have hlog_plus_one_abs : ∀ x,
      |Real.log (gaussianDriftDensity c σ t x) + 1 -
        Real.log (gaussianDriftDensity cHat σ t x)| ≤ (Ckl + 1) * (1 + ‖x‖) := fun x ↦ by
    have heq : Real.log (gaussianDriftDensity c σ t x) + 1 -
        Real.log (gaussianDriftDensity cHat σ t x) =
        Real.log (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x) + 1 := by
      rw [Real.log_div (gaussianDriftDensity_pos c hσ ht x).ne'
        (gaussianDriftDensity_pos cHat hσ ht x).ne']
      ring
    rw [heq]
    calc |Real.log (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x) + 1|
        ≤ |Real.log (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x)| +
            |(1 : ℝ)| := abs_add_le _ (1 : ℝ)
      _ = |Real.log (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x)| + 1 := by
          rw [abs_one]
      _ ≤ Ckl * (1 + ‖x‖) + 1 * (1 + ‖x‖) :=
          add_le_add (hlog_abs t ⟨by linarith, by linarith⟩ x) (by linarith [norm_nonneg x])
      _ = (Ckl + 1) * (1 + ‖x‖) := by ring
  refine ⟨{
    D_posDef := hD
    nhd := nhd
    nhd_mem := hnhd
    pi_pos := fun s hs x ↦ gaussianDriftDensity_pos c hσ (hs_pos s hs) x
    piHat_pos := fun s hs x ↦ gaussianDriftDensity_pos cHat hσ (hs_pos s hs) x
    pi_mass := fun s hs ↦ integral_gaussianDriftDensity_eq_one c hσ (hs_pos s hs)
    piHat_mass := fun s hs ↦ integral_gaussianDriftDensity_eq_one cHat hσ (hs_pos s hs)
    pi_continuous := fun s hs ↦
      continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_gaussianDriftDensity c hσ (hs_pos s hs) x).continuousAt
    piHat_continuous := fun s hs ↦
      continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_gaussianDriftDensity cHat hσ (hs_pos s hs) x).continuousAt
    pi_diff_time := fun x s hs ↦
      (hasDerivAt_gaussianDriftDensity c hσ (hs_pos s hs) x).differentiableAt
    piHat_diff_time := fun x s hs ↦
      (hasDerivAt_gaussianDriftDensity cHat hσ (hs_pos s hs) x).differentiableAt
    pi_diff_space := fun y ↦ (hasFDerivAt_gaussianDriftDensity c hσ ht y).differentiableAt
    piHat_diff_space := fun y ↦ (hasFDerivAt_gaussianDriftDensity cHat hσ ht y).differentiableAt
    phi_diff_space := differentiable_const c
    fHat_diff_space := differentiable_const cHat
    grad_pi_diff_space := differentiable_spatialGrad_gaussianDriftDensity c hσ ht
    grad_piHat_diff_space := differentiable_spatialGrad_gaussianDriftDensity cHat hσ ht
    fp_pi := fun x ↦ deriv_gaussianDriftDensity_eq_fokkerPlanckRHS c hσ ht x
    fp_piHat := fun x ↦ deriv_gaussianDriftDensity_eq_fokkerPlanckRHS cHat hσ ht x
    kl_integrable := fun s hs ↦ by
      have hsp := hs_pos s hs
      have hmeas : AEStronglyMeasurable
          (fun x ↦ gaussianDriftDensity c σ s x *
            Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)) volume := by
        simp_rw [log_gaussianDriftDensity_div_eq c cHat hσ hsp]
        fun_prop
      refine integrable_of_abs_le_poly_gaussian_nhd c hσ ht (τ := s) hs.1 hs.2 (C := 4 * Ckl)
        hmeas fun x ↦ ?_
      rw [abs_mul, abs_of_pos (gaussianDriftDensity_pos c hσ hsp x)]
      calc gaussianDriftDensity c σ s x *
              |Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)|
          ≤ gaussianDriftDensity c σ s x * (Ckl * (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left (hlog_abs s hs x) (gaussianDriftDensity_pos c hσ hsp x).le
        _ ≤ gaussianDriftDensity c σ s x * (Ckl * (4 * (1 + ‖x‖ ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (one_add_norm_le_four_mul x) (by positivity))
              (gaussianDriftDensity_pos c hσ hsp x).le
        _ = 4 * Ckl * (1 + ‖x‖ ^ 4) * gaussianDriftDensity c σ s x := by ring
    dt_aestronglyMeasurable := by
      have heq : (fun x ↦
          deriv (fun u ↦ gaussianDriftDensity c σ u x) t *
            (Real.log (gaussianDriftDensity c σ t x) + 1 -
              Real.log (gaussianDriftDensity cHat σ t x)) -
            deriv (fun u ↦ gaussianDriftDensity cHat σ u x) t *
              (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x)) =
          fun x ↦
            gaussianDriftDensity c σ t x *
                (-(Fintype.card ι : ℝ) / (2 * t) + ⟪x - t • c, c⟫_ℝ / (t * σ ^ 2) +
                  ‖x - t • c‖ ^ 2 / (2 * t ^ 2 * σ ^ 2)) *
                (Real.log (gaussianDriftDensity c σ t x) + 1 -
                  Real.log (gaussianDriftDensity cHat σ t x)) -
              gaussianDriftDensity cHat σ t x *
                (-(Fintype.card ι : ℝ) / (2 * t) + ⟪x - t • cHat, cHat⟫_ℝ / (t * σ ^ 2) +
                  ‖x - t • cHat‖ ^ 2 / (2 * t ^ 2 * σ ^ 2)) *
                (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x) := by
        ext x
        rw [(hasDerivAt_gaussianDriftDensity c hσ ht x).deriv,
          (hasDerivAt_gaussianDriftDensity cHat hσ ht x).deriv]
      rw [heq]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    bound := boundFn
    bound_integrable :=
      ((integrable_one_add_norm_pow4_mul_exp_neg_sq
        (c := 1 / (8 * t * σ ^ 2)) (by positivity)).const_mul Cbound).congr
        (ae_of_all _ fun x ↦ by dsimp only [boundFn]; ring)
    dt_bound := fun x s hs ↦ by
      have hsp := hs_pos s hs
      rw [(hasDerivAt_gaussianDriftDensity c hσ hsp x).deriv,
        (hasDerivAt_gaussianDriftDensity cHat hσ hsp x).deriv]
      have hratio : gaussianDriftDensity cHat σ s x *
          (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x) =
          gaussianDriftDensity c σ s x :=
        mul_div_cancel₀ _ (gaussianDriftDensity_pos cHat hσ hsp x).ne'
      have hfc := abs_gaussianDrift_derivFactor_le c hσ ht hs.1 hs.2 x
      have hfch := abs_gaussianDrift_derivFactor_le cHat hσ ht hs.1 hs.2 x
      have hlog1 : |Real.log (gaussianDriftDensity c σ s x) + 1 -
          Real.log (gaussianDriftDensity cHat σ s x)| ≤ (Ckl + 1) * (1 + ‖x‖) := by
        have hre : Real.log (gaussianDriftDensity c σ s x) + 1 -
            Real.log (gaussianDriftDensity cHat σ s x) =
            Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x) + 1 := by
          rw [Real.log_div (gaussianDriftDensity_pos c hσ hsp x).ne'
            (gaussianDriftDensity_pos cHat hσ hsp x).ne']
          ring
        rw [hre]
        calc |Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x) + 1|
            ≤ |Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)| +
                |(1 : ℝ)| := abs_add_le _ (1 : ℝ)
          _ = |Real.log (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)| + 1 := by
              rw [abs_one]
          _ ≤ Ckl * (1 + ‖x‖) + 1 * (1 + ‖x‖) :=
              add_le_add (hlog_abs s hs x) (by linarith [norm_nonneg x])
          _ = (Ckl + 1) * (1 + ‖x‖) := by ring
      have hps := gaussianDriftDensity_le_exp_bound c hσ ht hs.1 hs.2 x
      have hp_pos := (gaussianDriftDensity_pos c hσ hsp x).le
      set fc := -(Fintype.card ι : ℝ) / (2 * s) + ⟪x - s • c, c⟫_ℝ / (s * σ ^ 2) +
        ‖x - s • c‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)
      set fch := -(Fintype.card ι : ℝ) / (2 * s) + ⟪x - s • cHat, cHat⟫_ℝ / (s * σ ^ 2) +
        ‖x - s • cHat‖ ^ 2 / (2 * s ^ 2 * σ ^ 2)
      calc |gaussianDriftDensity c σ s x * fc *
                (Real.log (gaussianDriftDensity c σ s x) + 1 -
                  Real.log (gaussianDriftDensity cHat σ s x)) -
              gaussianDriftDensity cHat σ s x * fch *
                (gaussianDriftDensity c σ s x / gaussianDriftDensity cHat σ s x)|
          = |gaussianDriftDensity c σ s x * fc *
                (Real.log (gaussianDriftDensity c σ s x) + 1 -
                  Real.log (gaussianDriftDensity cHat σ s x)) -
              gaussianDriftDensity c σ s x * fch| := by
            congr 2; rw [mul_right_comm, hratio]
        _ ≤ |gaussianDriftDensity c σ s x * fc *
                (Real.log (gaussianDriftDensity c σ s x) + 1 -
                  Real.log (gaussianDriftDensity cHat σ s x))| +
              |gaussianDriftDensity c σ s x * fch| := abs_sub _ _
        _ = gaussianDriftDensity c σ s x * |fc| *
                |Real.log (gaussianDriftDensity c σ s x) + 1 -
                  Real.log (gaussianDriftDensity cHat σ s x)| +
              gaussianDriftDensity c σ s x * |fch| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_pos]
        _ ≤ gaussianDriftDensity c σ s x * (Cd c * (1 + ‖x‖ ^ 2)) * ((Ckl + 1) * (1 + ‖x‖)) +
              gaussianDriftDensity c σ s x * (Cd cHat * (1 + ‖x‖ ^ 2)) :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfc hp_pos) hlog1 (abs_nonneg _)
                (by positivity))
              (mul_le_mul_of_nonneg_left hfch hp_pos)
        _ = gaussianDriftDensity c σ s x *
              (Cd c * (Ckl + 1) * ((1 + ‖x‖) * (1 + ‖x‖ ^ 2)) + Cd cHat * (1 + ‖x‖ ^ 2)) := by
            ring
        _ ≤ gaussianDriftDensity c σ s x *
              (Cd c * (Ckl + 1) * (4 * (1 + ‖x‖ ^ 4)) + Cd cHat * (4 * (1 + ‖x‖ ^ 4))) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (one_add_norm_mul_one_add_norm_sq_le x)
                (by dsimp only [Cd, Ckl]; positivity))
              (mul_le_mul_of_nonneg_left (one_add_norm_sq_le_four_mul x)
                (by dsimp only [Cd]; positivity))) hp_pos
        _ = (4 * Cd c * (Ckl + 1) + 4 * Cd cHat) * (1 + ‖x‖ ^ 4) *
              gaussianDriftDensity c σ s x := by ring
        _ ≤ (4 * Cd c * (Ckl + 1) + 4 * Cd cHat) * (1 + ‖x‖ ^ 4) *
              (P_c * Real.exp (-(1 / (8 * t * σ ^ 2)) * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hps (by dsimp only [Cd, Ckl]; positivity)
        _ = boundFn x := by dsimp only [boundFn, Cbound, P_c]; ring
    flux_pi_mul_log_integrable := fun i ↦ by
      have hi := hflux_int c _ (Ckl + 1) hlog_plus_one_meas hlog_plus_one_abs i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [D]
      rw [div_self (gaussianDriftDensity_pos c hσ ht x).ne', mul_one]
    flux_pi_deriv_mul_log_integrable := fun i ↦ by
      have hi := hflux_deriv_int c _ (Ckl + 1) hlog_plus_one_meas hlog_plus_one_abs i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [D]
      rw [div_self (gaussianDriftDensity_pos c hσ ht x).ne', mul_one]
    flux_pi_mul_log_deriv_integrable := fun i ↦ by
      let const_i : ℝ := (σ ^ 2)⁻¹ * (c i - cHat i)
      have hi := hflux_int c (fun _ ↦ const_i) |const_i| (by fun_prop)
        (fun x ↦ le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])) i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [D]
      rw [hlog_sub_deriv i x, div_self (gaussianDriftDensity_pos c hσ ht x).ne', mul_one]
    flux_piHat_mul_ratio_integrable := fun i ↦ by
      have hi := hflux_int cHat (fun _ ↦ (1 : ℝ)) 1 (by fun_prop)
        (fun x ↦ by simp [norm_nonneg x]) i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [D]
      rw [mul_one]
    flux_piHat_deriv_mul_ratio_integrable := fun i ↦ by
      have hi := hflux_deriv_int cHat (fun _ ↦ (1 : ℝ)) 1 (by fun_prop)
        (fun x ↦ by simp [norm_nonneg x]) i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [D]
      rw [mul_one]
    flux_piHat_mul_ratio_deriv_integrable := fun i ↦ by
      let const_i : ℝ := (σ ^ 2)⁻¹ * (c i - cHat i)
      have hi := hflux_int cHat (fun _ ↦ const_i) |const_i| (by fun_prop)
        (fun x ↦ le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])) i
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      have hdiv_deriv :
          fderiv ℝ (fun y ↦ gaussianDriftDensity c σ t y / gaussianDriftDensity cHat σ t y) x
              (EuclideanSpace.single i 1) =
            (gaussianDriftDensity c σ t x / gaussianDriftDensity cHat σ t x) * const_i := by
        have hg := spatialGrad_div_eq_smul_sub_logScore
          (hasFDerivAt_gaussianDriftDensity c hσ ht x).differentiableAt
          (hasFDerivAt_gaussianDriftDensity cHat hσ ht x).differentiableAt
          (gaussianDriftDensity_pos c hσ ht x).ne'
          (gaussianDriftDensity_pos cHat hσ ht x).ne'
        have hc := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hg
        rw [spatialGrad_apply, logScore_gaussianDriftDensity_sub c cHat hσ ht x] at hc
        simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] using hc
      dsimp only [D]
      rw [hdiv_deriv, mul_assoc]
    drift_inner_integrable := by
      have hconst : (fun x ↦ gaussianDriftDensity c σ t x *
          ⟪c - cHat, logScore (gaussianDriftDensity c σ t) x -
            logScore (gaussianDriftDensity cHat σ t) x⟫_ℝ) =
          fun x ↦ gaussianDriftDensity c σ t x * (‖c - cHat‖ ^ 2 / σ ^ 2) := by
        ext x
        rw [logScore_gaussianDriftDensity_sub c cHat hσ ht x, inner_smul_right,
          real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm (σ ^ 2)⁻¹]
      rw [hconst]
      exact (integrable_gaussianDriftDensity c hσ ht).mul_const _
    fisher_integrable := by
      have hconst : (fun x ↦ gaussianDriftDensity c σ t x *
          ‖(CFC.sqrt D).toEuclideanLin (logScore (gaussianDriftDensity c σ t) x -
            logScore (gaussianDriftDensity cHat σ t) x)‖ ^ 2) =
          fun x ↦ gaussianDriftDensity c σ t x *
            ‖(CFC.sqrt D).toEuclideanLin ((σ ^ 2)⁻¹ • (c - cHat))‖ ^ 2 := by
        ext x
        rw [logScore_gaussianDriftDensity_sub c cHat hσ ht x]
      rw [hconst]
      exact (integrable_gaussianDriftDensity c hσ ht).mul_const _
    discrepancy_integrable :=
      (integrable_gaussianDriftDensity c hσ ht).mul_const
        (‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)))⁻¹.toEuclideanLin (c - cHat)‖ ^ 2)
  }⟩

/-- **Exact relative entropy growth rate for drifting Gaussians**: for two isotropic Brownian
motions with constant drifts $c, \hat{c}$ and common diffusion $\sigma^2 I$,
$\frac{d}{dt} R(\pi_t \| \hat{\pi}_t) = \frac{\|c - \hat{c}\|^2}{2 \sigma^2}$. -/
theorem deriv_klDiv_gaussianDrift_eq [Fintype ι]
    (c cHat : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    deriv (fun s ↦ (InformationTheory.klDiv (densityMeasure (gaussianDriftDensity c σ s))
        (densityMeasure (gaussianDriftDensity cHat σ s))).toReal) t =
      ‖c - cHat‖ ^ 2 / (2 * σ ^ 2) := by
  classical
  obtain ⟨h⟩ := gaussianDriftDensity_fokkerPlanckSetup c cHat hσ ht
  have hder := (hasDerivAt_klDiv_fokkerPlanck h).deriv
  have hD_quad : ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ))).toEuclideanLin
      ((σ ^ 2)⁻¹ • (c - cHat))‖ ^ 2 = ‖c - cHat‖ ^ 2 / σ ^ 2 := by
    have hR_herm : (CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ))).IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
    have hDD : CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)) *
        CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)) = (σ ^ 2) • (1 : Matrix ι ι ℝ) :=
      CFC.sqrt_mul_sqrt_self _ h.D_posDef.posSemidef.nonneg
    have hq : ∀ v : EuclideanSpace ℝ ι,
        ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ))).toEuclideanLin v‖ ^ 2 =
          ⟪((σ ^ 2) • (1 : Matrix ι ι ℝ)).toEuclideanLin v, v⟫_ℝ := fun v ↦ by
      rw [← real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply _ v,
        ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
        hR_herm.eq, ← mul_apply_eq_comp, ← map_mul, hDD, Matrix.toEuclideanCLM_apply,
        real_inner_comm]
    have hlin : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).toEuclideanLin ((σ ^ 2)⁻¹ • (c - cHat)) =
        c - cHat := by
      ext i
      simp
      field_simp [hσ.ne']
    rw [hq, hlin, inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm]
  have h1 : (∫ x, gaussianDriftDensity c σ t x *
      ⟪c - cHat, logScore (gaussianDriftDensity c σ t) x -
        logScore (gaussianDriftDensity cHat σ t) x⟫_ℝ) = ‖c - cHat‖ ^ 2 / σ ^ 2 := by
    have heq : (fun x ↦ gaussianDriftDensity c σ t x *
        ⟪c - cHat, logScore (gaussianDriftDensity c σ t) x -
          logScore (gaussianDriftDensity cHat σ t) x⟫_ℝ) =
        fun x ↦ gaussianDriftDensity c σ t x * (‖c - cHat‖ ^ 2 / σ ^ 2) := by
      ext x
      rw [logScore_gaussianDriftDensity_sub c cHat hσ ht x, inner_smul_right,
        real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm (σ ^ 2)⁻¹]
    rw [heq, integral_mul_const, integral_gaussianDriftDensity_eq_one c hσ ht, one_mul]
  have h2 : (∫ x, gaussianDriftDensity c σ t x *
      ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ))).toEuclideanLin
        (logScore (gaussianDriftDensity c σ t) x -
          logScore (gaussianDriftDensity cHat σ t) x)‖ ^ 2) = ‖c - cHat‖ ^ 2 / σ ^ 2 := by
    have heq : (fun x ↦ gaussianDriftDensity c σ t x *
        ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ))).toEuclideanLin
          (logScore (gaussianDriftDensity c σ t) x -
            logScore (gaussianDriftDensity cHat σ t) x)‖ ^ 2) =
        fun x ↦ gaussianDriftDensity c σ t x * (‖c - cHat‖ ^ 2 / σ ^ 2) := by
      ext x
      rw [logScore_gaussianDriftDensity_sub c cHat hσ ht x, hD_quad]
    rw [heq, integral_mul_const, integral_gaussianDriftDensity_eq_one c hσ ht, one_mul]
  change deriv (fun s ↦ (InformationTheory.klDiv (densityMeasure (gaussianDriftDensity c σ s))
    (densityMeasure (gaussianDriftDensity cHat σ s))).toReal) t = _
  rw [hder, h1, h2]
  ring

/-- Sharpness witness for `deriv_klDiv_fokkerPlanck_le`: for drifting Gaussians with drifts
$c, \hat{c}$ and diffusion $\sigma^2 I$, the Fokker–Planck upper bound evaluates to
$\|c - \hat{c}\|^2 / (2 \sigma^2)$ and holds with equality. -/
theorem deriv_klDiv_gaussianDrift_le [Fintype ι] [DecidableEq ι]
    (c cHat : EuclideanSpace ℝ ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    deriv (fun s ↦ (InformationTheory.klDiv (densityMeasure (gaussianDriftDensity c σ s))
        (densityMeasure (gaussianDriftDensity cHat σ s))).toReal) t ≤
      (1 / 2 : ℝ) * ∫ _x, ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)))⁻¹.toEuclideanLin
        (c - cHat)‖ ^ 2 ∂(densityMeasure (gaussianDriftDensity c σ t)) ∧
      (1 / 2 : ℝ) * ∫ _x, ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)))⁻¹.toEuclideanLin
        (c - cHat)‖ ^ 2 ∂(densityMeasure (gaussianDriftDensity c σ t)) =
        ‖c - cHat‖ ^ 2 / (2 * σ ^ 2) := by
  obtain ⟨h⟩ := gaussianDriftDensity_fokkerPlanckSetup c cHat hσ ht
  have hle := deriv_klDiv_fokkerPlanck_le h
  have hmeas := (continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_gaussianDriftDensity c hσ ht x).continuousAt).measurable
  have hint : ∫ _x, ‖(CFC.sqrt ((σ ^ 2) • (1 : Matrix ι ι ℝ)))⁻¹.toEuclideanLin
      (c - cHat)‖ ^ 2 ∂(densityMeasure (gaussianDriftDensity c σ t)) =
      ‖c - cHat‖ ^ 2 / σ ^ 2 := by
    rw [integral_densityMeasure_eq hmeas (fun x ↦ (gaussianDriftDensity_pos c hσ ht x).le),
      norm_inv_sqrt_spherical_sq hσ (c - cHat), integral_mul_const,
      integral_gaussianDriftDensity_eq_one c hσ ht, one_mul]
  refine ⟨hle, ?_⟩
  rw [hint]
  ring

end GaussianFokkerPlanckWitness

end Papers.arxiv_2607_16977
