module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2604_14061.IncrementalPhi
public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion
public import Papers.arxiv_2604_14061.Tensorization

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Standard 1-D Gaussian Example Verification: $\mathcal{N}(0, 1)$

This module formalizes the standard 1-dimensional Gaussian example verification in Section III
(lines 339–341) of Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a
Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`), under standard Lean axioms:

1. **Bivariate Gaussian couplings and quadratic Donsker–Varadhan bounds** (`corrCovMatrix`,
   `gaussianCorrCoupling`, `klDiv_multivariateGaussian_corrCovMatrix`,
   `mul_integral_inner_le_mutualInfo_add_stdGaussian_fin_one`).
2. **Standard 1-D Gaussian $\mathcal{N}(0, 1)$** (`stdGaussian (EuclideanSpace ℝ (Fin 1))`,
   lines 339–341): explicit two-sided bounds on `infoConstrainedOT`, `infoRegularizedOT`,
   `selfRateDistortion`, `incrementalPhi`, and `∫ α in Set.Ioi β, incrementalPhi`, limits as
   $\beta \downarrow 0$, $\Theta(\beta^{-1})$ behavior as $\beta \to \infty$, and universal-constant
   two-sided comparison (`twoSided_infoRegularizedOT_stdGaussian_fin_one`).

## Source correspondence

* `ISIT2026.tex`, Section III (lines 339–341).

## Formalization notes

None (note that `selfRateDistortion (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ ≥ 1 / 12` holds
for `0 < σ ≤ 1 / 2`, while at `σ = 0` we have `ennrealSelfRateDistortion = ⊤` whose `.toReal`
default is `0`; `incrementalPhi` takes the infimum strictly over `σ > 0`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_14061

/-! ### Shared Private Helpers -/

private lemma continuous_single0 :
    Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  have heq : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext x; exact PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp
  rw [heq]; exact continuous_id.smul continuous_const

private lemma measurePreserving_eval0_stdGaussian :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (gaussianReal 0 1) := by
  simpa [multivariateGaussian_zero_one] using measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.PosSemidef.one (i := 0)

private lemma map_single0_gaussianReal :
    (gaussianReal 0 1).map (EuclideanSpace.single (0 : Fin 1)) =
      stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
  rw [← measurePreserving_eval0_stdGaussian.map_eq,
    Measure.map_map continuous_single0.measurable (by fun_prop)]
  have hid : (EuclideanSpace.single (0 : Fin 1) ∘
      fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = id :=
    funext fun x ↦ PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp
  rw [hid, Measure.map_id]

private lemma integrable_norm_sq_stdGaussian_fin_one :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
  integrable_norm_sq_stdGaussian

private lemma klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private def splitFinSucc (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) where
  toFun x :=
    WithLp.toLp 2 (EuclideanSpace.single 0 (x 0), WithLp.toLp 2 fun i : Fin d ↦ x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons (p.fst 0) p.snd.ofLp)
  left_inv x := PiLp.ext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp

private lemma isTheta_nonneg_of_bounds {f g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hg : ∀ᶠ x in atTop, 0 ≤ g x)
    (hup : ∀ᶠ x in atTop, f x ≤ c₁ * g x) (hlo : ∀ᶠ x in atTop, g x ≤ c₂ * f x) :
    Asymptotics.IsTheta atTop f g := by
  refine ⟨Asymptotics.IsBigO.of_bound c₁ ?_, Asymptotics.IsBigO.of_bound c₂ ?_⟩
  · filter_upwards [hf, hg, hup] with x hfx hgx hx
    rwa [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx]
  · filter_upwards [hf, hg, hlo] with x hfx hgx hx
    rwa [Real.norm_of_nonneg hgx, Real.norm_of_nonneg hfx]

/-! ### 1. Bivariate Gaussian Coupling and Quadratic Donsker–Varadhan Bounds -/

section BivariateGaussianAndDV

/-- The `2 × 2` correlation covariance matrix `!![1, r; r, 1]`. -/
def corrCovMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, r; r, 1]

/-- Definitional unfolding of `corrCovMatrix`. -/
theorem corrCovMatrix_def (r : ℝ) : corrCovMatrix r = !![1, r; r, 1] := by rfl

/-- Diagonal `(0, 0)` entry of `corrCovMatrix r` equals `1`. -/
@[simp, grind =]
theorem corrCovMatrix_zero_zero (r : ℝ) : corrCovMatrix r 0 0 = 1 := by
  rw [corrCovMatrix_def]; rfl

/-- Diagonal `(1, 1)` entry of `corrCovMatrix r` equals `1`. -/
@[simp, grind =]
theorem corrCovMatrix_one_one (r : ℝ) : corrCovMatrix r 1 1 = 1 := by
  rw [corrCovMatrix_def]; rfl

/-- Off-diagonal `(0, 1)` entry of `corrCovMatrix r` equals `r`. -/
@[simp, grind =]
theorem corrCovMatrix_zero_one (r : ℝ) : corrCovMatrix r 0 1 = r := by
  rw [corrCovMatrix_def]; rfl

/-- Off-diagonal `(1, 0)` entry of `corrCovMatrix r` equals `r`. -/
@[simp, grind =]
theorem corrCovMatrix_one_zero (r : ℝ) : corrCovMatrix r 1 0 = r := by
  rw [corrCovMatrix_def]; rfl

/-- For `|r| < 1`, `corrCovMatrix r` is positive definite. -/
theorem corrCovMatrix_posDef {r : ℝ} (hr : |r| < 1) : (corrCovMatrix r).PosDef := by
  have hr2 : 0 < 1 - r ^ 2 := by rw [abs_lt] at hr; nlinarith [hr.1, hr.2]
  have hH : (corrCovMatrix r).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
    corrCovMatrix_zero_zero, corrCovMatrix_zero_one, corrCovMatrix_one_zero,
    corrCovMatrix_one_one]
  rw [show x 0 * (1 * x 0 + r * x 1) + x 1 * (r * x 0 + 1 * x 1) =
    (x 0 + r * x 1) ^ 2 + (1 - r ^ 2) * x 1 ^ 2 by ring]
  have h1 : 0 ≤ (x 0 + r * x 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - r ^ 2) * x 1 ^ 2 := mul_nonneg hr2.le (sq_nonneg _)
  by_contra hle; push Not at hle
  have hz1 : (x 0 + r * x 1) ^ 2 = 0 := by linarith
  have hz2 : (1 - r ^ 2) * x 1 ^ 2 = 0 := by linarith
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hz2).elim (fun h0 ↦ by linarith) sq_eq_zero_iff.mp
  have hx0 : x 0 = 0 := by
    have h0 := sq_eq_zero_iff.mp hz1; rw [hx1, mul_zero, add_zero] at h0; exact h0
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Determinant of `corrCovMatrix r`. -/
theorem corrCovMatrix_det (r : ℝ) : (corrCovMatrix r).det = 1 - r ^ 2 := by
  rw [corrCovMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Inverse of `corrCovMatrix r` when `|r| < 1`. -/
theorem corrCovMatrix_inv {r : ℝ} (hr : |r| < 1) :
    (corrCovMatrix r)⁻¹ = (1 - r ^ 2)⁻¹ • !![1, -r; -r, 1] := by
  have hr2 : 1 - r ^ 2 ≠ 0 := by rw [abs_lt] at hr; nlinarith [hr.1, hr.2]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [corrCovMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr2] <;> ring

private lemma corrCovMatrix_inv_quadratic {r : ℝ} (hr : |r| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (corrCovMatrix r)⁻¹.toEuclideanLin x⟫ =
      (1 - r ^ 2)⁻¹ * (x 0 ^ 2 - 2 * r * (x 0 * x 1) + x 1 ^ 2) := by
  rw [corrCovMatrix_inv hr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (((1 - r ^ 2)⁻¹ • !![1, -r; -r, 1]).toLpLin 2 2 x).ofLp ⬝ᵥ x.ofLp = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact KL divergence between the bivariate correlated Gaussian `N(0, corrCovMatrix r)` and
the 2-D standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem klDiv_multivariateGaussian_corrCovMatrix {r : ℝ} (hr : |r| < 1) :
    InformationTheory.klDiv (multivariateGaussian 0 (corrCovMatrix r))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - r ^ 2)) := by
  have hr2 : 0 < 1 - r ^ 2 := by rw [abs_lt] at hr; nlinarith [hr.1, hr.2]
  have hS : (corrCovMatrix r).PosDef := corrCovMatrix_posDef hr
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  let P := multivariateGaussian 0 (corrCovMatrix r)
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  change InformationTheory.klDiv P (stdGaussian (EuclideanSpace ℝ (Fin 2))) = _
  rw [← multivariateGaussian_zero_one (ι := Fin 2)]
  change InformationTheory.klDiv P Q = _
  let p := TauCeti.Probability.multivariateGaussianPDFReal 0 (corrCovMatrix r)
  let q := TauCeti.Probability.multivariateGaussianPDFReal
    (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hp_pos : ∀ x, 0 < p x := fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos 0 x
  have hq_pos : ∀ x, 0 < q x := fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos h1.det_pos 0 x
  have hp_meas : Measurable p := TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
  have hq_meas : Measurable q := TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
  have hP_dens : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    simpa [P, TauCeti.Probability.multivariateGaussianPDF_def, p] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  have hQ_dens : Q = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) := by
    simpa [Q, TauCeti.Probability.multivariateGaussianPDF_def, q] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity h1 0
  have hP_ac_vol : P ≪ volume := hP_dens ▸ withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := hP_ac_vol.trans <| hQ_dens ▸
    withDensity_absolutelyContinuous' hq_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne')
  have hrn_Q : P.rnDeriv Q =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x / q x) := by
    have h1r := Measure.rnDeriv_withDensity_right P volume hq_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    have h2r := Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal
    rw [← hQ_dens] at h1r; rw [← hP_dens] at h2r
    filter_upwards [h1r, h2r] with x hx1 hx2
    rw [hx1, hx2, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (hq_pos x)]
  let quad : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -(1 - r ^ 2)⁻¹ * (x 0 ^ 2 - 2 * r * (x 0 * x 1) + x 1 ^ 2) / 2 + (x 0 ^ 2 + x 1 ^ 2) / 2
  have hllr_ae : llr P Q =ᵐ[P] fun x ↦ -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) + quad x := by
    filter_upwards [hP_ac_vol.ae_eq hrn_Q] with x hx
    have hpq : p x / q x = (1 - r ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (quad x) := by
      simp only [p, q, quad, TauCeti.Probability.multivariateGaussianPDFReal_def,
        corrCovMatrix_det r, Matrix.det_one, Real.one_rpow, mul_one, sub_zero,
        corrCovMatrix_inv_quadratic hr x, inv_one]
      have h1lin : (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = x := by
        change (Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = x
        rw [Matrix.toLpLin_one, LinearMap.id_apply]
      rw [h1lin, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hc : (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) ≠ 0 := by positivity
      rw [mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    rw [llr_def]; dsimp only
    rw [hx, ENNReal.toReal_ofReal (div_pos (hp_pos x) (hq_pos x)).le, hpq,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hr2, Real.log_exp]; ring
  have hmem : ∀ i : Fin 2, MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 P := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := P))
  have hint00 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) P :=
    (hmem 0).integrable_sq
  have hint11 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) P :=
    (hmem 1).integrable_sq
  have hint01 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) P :=
    (hmem 0).integrable_mul (hmem 1)
  have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - 2 * r * (x 0 * x 1)) P :=
    hint00.sub (hint01.const_mul (2 * r))
  have hnum : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 0 ^ 2 - 2 * r * (x 0 * x 1) + x 1 ^ 2) P := h12.add hint11
  have hq1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(1 - r ^ 2)⁻¹ * (x 0 ^ 2 - 2 * r * (x 0 * x 1) + x 1 ^ 2) / 2) P :=
    (hnum.const_mul (-(1 - r ^ 2)⁻¹)).div_const 2
  have hq2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + x 1 ^ 2) / 2) P :=
    (hint00.add hint11).div_const 2
  have hq_int : Integrable quad P := hq1.add hq2
  have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 2 : ℝ) * Real.log (1 - r ^ 2)) P := integrable_const _
  have hm : ∀ i : Fin 2, ∫ x, x i ∂P = 0 := fun i ↦
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 (corrCovMatrix r) i).trans rfl
  have hIii : ∀ i : Fin 2, ∫ x, x i ^ 2 ∂P = 1 := fun i ↦ by
    have hv := variance_eval_multivariateGaussian (μ := 0) hS.posSemidef i
    rw [variance_of_integral_eq_zero (by fun_prop) (hm i)] at hv
    fin_cases i <;> simpa using hv
  have hI01 : ∫ x, x 0 * x 1 ∂P = r := by
    have hc := covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef 0 1
    rw [covariance, hm 0, hm 1] at hc; simpa using hc
  have hI_quad : ∫ x, quad x ∂P = 0 := by
    change ∫ x, (-(1 - r ^ 2)⁻¹ * (x 0 ^ 2 - 2 * r * (x 0 * x 1) + x 1 ^ 2) / 2 +
      (x 0 ^ 2 + x 1 ^ 2) / 2) ∂P = 0
    rw [integral_add hq1 hq2, integral_div, integral_const_mul, integral_add h12 hint11,
      integral_sub hint00 (hint01.const_mul (2 * r)), integral_const_mul,
      integral_div, integral_add hint00 hint11, hIii 0, hIii 1, hI01]
    field_simp [hr2.ne']; ring
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ ((hconst.add hq_int).congr hllr_ae.symm),
    integral_congr_ae hllr_ae, integral_add hconst hq_int, integral_const, hI_quad, add_zero]
  simp only [probReal_univ, one_smul, add_sub_cancel_right]

private def coordPairE1 :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) where
  toFun x := (EuclideanSpace.single 0 (x 0), EuclideanSpace.single 0 (x 1))
  invFun p := WithLp.toLp 2 ![p.1 0, p.2 0]
  left_inv x := PiLp.ext fun i ↦ by fin_cases i <;> simp
  right_inv p := Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp)
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp)
  measurable_toFun :=
    (continuous_single0.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurable
      |>.prodMk
      (continuous_single0.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurable
  measurable_invFun := (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp <|
    Measurable.of_eval fun i ↦ by
      fin_cases i
      · change Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0)
        fun_prop
      · change Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0)
        fun_prop

private lemma map_coordPairE1_stdGaussian :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map coordPairE1 =
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have heq : (coordPairE1 : EuclideanSpace ℝ (Fin 2) → _) = WithLp.ofLp ∘ splitFinSucc 1 :=
    funext fun x ↦ Prod.ext rfl (PiLp.ext fun i ↦ by
      rw [Fin.eq_zero i]
      change (EuclideanSpace.single (0 : Fin 1) (x 1)).ofLp 0 =
        (WithLp.toLp 2 fun j : Fin 1 ↦ x j.succ).ofLp 0
      simp)
  rw [heq, ← Measure.map_map (WithLp.measurable_ofLp 2 _) (splitFinSucc 1).continuous.measurable,
    stdGaussian_map (splitFinSucc 1), ← l2ProdMeasure_stdGaussian, map_ofLp_l2ProdMeasure]

/-- Explicit bivariate Gaussian coupling on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`
with correlation `r`. -/
def gaussianCorrCoupling (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (multivariateGaussian 0 (corrCovMatrix r)).map
    fun x ↦ (EuclideanSpace.single 0 (x 0), EuclideanSpace.single 0 (x 1))

/-- Definitional unfolding of `gaussianCorrCoupling`. -/
theorem gaussianCorrCoupling_def (r : ℝ) :
    gaussianCorrCoupling r =
      (multivariateGaussian 0 (corrCovMatrix r)).map
        fun x ↦ (EuclideanSpace.single 0 (x 0), EuclideanSpace.single 0 (x 1)) := by rfl

/-- For `|r| < 1`, `gaussianCorrCoupling r` is a coupling of
`stdGaussian (EuclideanSpace ℝ (Fin 1))` with itself. -/
theorem isCoupling_gaussianCorrCoupling {r : ℝ} (hr : |r| < 1) :
    TauCeti.IsCoupling (gaussianCorrCoupling r)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have hS : (corrCovMatrix r).PosSemidef := (corrCovMatrix_posDef hr).posSemidef
  have hmap : gaussianCorrCoupling r = (multivariateGaussian 0 (corrCovMatrix r)).map coordPairE1 :=
    gaussianCorrCoupling_def r
  refine ⟨?_, ?_⟩
  · rw [hmap, Measure.fst, Measure.map_map measurable_fst coordPairE1.measurable]
    change ((multivariateGaussian 0 (corrCovMatrix r)).map
      (EuclideanSpace.single (0 : Fin 1) ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)) = _
    rw [← Measure.map_map continuous_single0.measurable (by fun_prop),
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 0)).map_eq]
    simpa [corrCovMatrix_zero_zero] using map_single0_gaussianReal
  · rw [hmap, Measure.snd, Measure.map_map measurable_snd coordPairE1.measurable]
    change ((multivariateGaussian 0 (corrCovMatrix r)).map
      (EuclideanSpace.single (0 : Fin 1) ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)) = _
    rw [← Measure.map_map continuous_single0.measurable (by fun_prop),
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 1)).map_eq]
    simpa [corrCovMatrix_one_one] using map_single0_gaussianReal

/-- Expected inner product under `gaussianCorrCoupling r` equals `r`. -/
theorem integral_inner_gaussianCorrCoupling {r : ℝ} (hr : |r| < 1) :
    ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), ⟪p.1, p.2⟫
      ∂(gaussianCorrCoupling r) = r := by
  have hS : (corrCovMatrix r).PosSemidef := (corrCovMatrix_posDef hr).posSemidef
  change ∫ p, ⟪p.1, p.2⟫ ∂((multivariateGaussian 0 (corrCovMatrix r)).map coordPairE1) = r
  rw [integral_map coordPairE1.measurable.aemeasurable continuous_inner.aestronglyMeasurable]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪(coordPairE1 x).1, (coordPairE1 x).2⟫) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1 := funext fun x ↦ by
    change ⟪EuclideanSpace.single (0 : Fin 1) (x 0),
      EuclideanSpace.single (0 : Fin 1) (x 1)⟫ = x 0 * x 1
    simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  have hm0 : ∫ x, x 0 ∂multivariateGaussian 0 (corrCovMatrix r) = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 (corrCovMatrix r) 0).trans rfl
  have hm1 : ∫ x, x 1 ∂multivariateGaussian 0 (corrCovMatrix r) = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 (corrCovMatrix r) 1).trans rfl
  have hc := covariance_eval_multivariateGaussian (μ := 0) hS 0 1
  rw [covariance, hm0, hm1] at hc; simpa using hc

/-- Mutual information of `gaussianCorrCoupling r` is bounded by `-(1 / 2) * log (1 - r ^ 2)`. -/
theorem mutualInfo_gaussianCorrCoupling_le {r : ℝ} (hr : |r| < 1) :
    InformationTheory.mutualInfo (gaussianCorrCoupling r) ≤
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - r ^ 2)) := by
  have hcoupl := isCoupling_gaussianCorrCoupling hr
  rw [InformationTheory.mutualInfo_def, hcoupl.fst_eq, hcoupl.snd_eq]
  change InformationTheory.klDiv ((multivariateGaussian 0 (corrCovMatrix r)).map coordPairE1) _ ≤ _
  rw [← map_coordPairE1_stdGaussian, ← klDiv_multivariateGaussian_corrCovMatrix hr]
  exact InformationTheory.klDiv_map_le _ _ coordPairE1.measurable

/-- The second moment of `stdGaussian (EuclideanSpace ℝ (Fin 1))` equals `1`. -/
theorem integral_norm_sq_stdGaussian_fin_one :
    ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 1 := by
  have h1 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2 :=
    funext fun z ↦ by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [heq, ← h1, ← measurePreserving_eval0_stdGaussian.map_eq, integral_map hm.aemeasurable
    (by fun_prop)]

/-- Expected squared Euclidean distance under `gaussianCorrCoupling r` equals `2 - 2 * r`. -/
theorem integral_dist_sq_gaussianCorrCoupling {r : ℝ} (hr : |r| < 1) :
    ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), dist p.1 p.2 ^ 2
      ∂(gaussianCorrCoupling r) = 2 - 2 * r := by
  have hid := integral_norm_sub_sq_of_isCoupling (isCoupling_gaussianCorrCoupling hr)
    integrable_norm_sq_stdGaussian_fin_one integrable_norm_sq_stdGaussian_fin_one
  simp_rw [← dist_eq_norm] at hid
  rw [hid, integral_norm_sq_stdGaussian_fin_one, integral_inner_gaussianCorrCoupling hr]; ring

private lemma mul_le_klFun_add_exp_sub_one {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    u * v ≤ InformationTheory.klFun u + Real.exp v - 1 := by
  rw [InformationTheory.klFun_apply]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [(Real.exp_pos v).le]
  · have hadd := Real.add_one_le_exp (v - Real.log u)
    have hmul := mul_le_mul_of_nonneg_left hadd hu
    have hexp : u * Real.exp (v - Real.log u) = Real.exp v := by
      rw [Real.exp_sub, Real.exp_log hu_pos]; field_simp [hu_pos.ne']
    linarith

private lemma integrable_exp_mul_sq_gaussianReal_zero_one {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x ^ 2)) (gaussianReal 0 1) := by
  have h := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 a).mpr (by linarith)
  simpa [integrableExpSet] using h

private lemma integral_exp_mul_sq_gaussianReal_zero_one {a : ℝ} (ha : a < 1 / 2) :
    ∫ x : ℝ, Real.exp (a * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - 2 * a))⁻¹ := by
  have h := TauCeti.Probability.mgf_sq_gaussianReal_one 0 (t := a) (by linarith)
  rw [mgf] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    Real.exp_zero, mul_one] at h
  rw [h, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
    ← Real.sqrt_eq_rpow]

private lemma integrable_and_integral_exp_mul_inner_stdGaussian_fin_one
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (c * ⟪p.1, p.2⟫))
      ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))) ∧
      ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), Real.exp (c * ⟪p.1, p.2⟫)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))) =
        (Real.sqrt (1 - c ^ 2))⁻¹ := by
  have hc2 : c ^ 2 / 2 < 1 / 2 := by nlinarith
  have hmp2 := measurePreserving_eval0_stdGaussian.prod measurePreserving_eval0_stdGaussian
  have hmp2_meas : Measurable (Prod.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) := by fun_prop
  have hm_q : Continuous (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 * q.2))) := by fun_prop
  have hf_eq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (c * ⟪p.1, p.2⟫)) =
      (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 * q.2))) ∘
        Prod.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    funext fun p ↦ by simp [PiLp.inner_apply, mul_comm]
  have hlint : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (c * (q.1 * q.2)))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal ((Real.sqrt (1 - c ^ 2))⁻¹) := by
    rw [lintegral_prod _ (by fun_prop)]
    dsimp only
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (x * y))) ∂gaussianReal 0 1 =
        ENNReal.ofReal (Real.exp ((c ^ 2 / 2) * x ^ 2)) := fun x ↦ by
      have hint_x : Integrable (fun y : ℝ ↦ Real.exp (c * (x * y))) (gaussianReal 0 1) := by
        simpa only [mul_assoc] using integrable_exp_mul_gaussianReal (c * x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      simp_rw [← mul_assoc]; rw [TauCeti.Probability.gaussian_exp_integral (c * x)]
      congr 1; ring_nf
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_sq_gaussianReal_zero_one hc2)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_sq_gaussianReal_zero_one hc2]
    congr 2; ring
  have hint_q : Integrable (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 * q.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨hm_q.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [hf_eq, ← integrable_map_measure hm_q.aestronglyMeasurable hmp2_meas.aemeasurable,
      hmp2.map_eq]
    exact hint_q
  · have hid := integral_map
      (μ := (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      hmp2_meas.aemeasurable (f := fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 * q.2)))
      hm_q.aestronglyMeasurable
    rw [hmp2.map_eq] at hid
    rw [hf_eq]
    dsimp only [Function.comp_def]
    rw [← hid, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hm_q.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal (by positivity)]

/-- **Donsker–Varadhan quadratic Gaussian bound**: for any coupling `ρ` of
`stdGaussian (EuclideanSpace ℝ (Fin 1))` with itself having finite mutual information and any
`0 ≤ c < 1`, `c * ∫ p, ⟪p.1, p.2⟫ ∂ρ ≤ (mutualInfo ρ).toReal + ((√(1 - c²))⁻¹ - 1)`. -/
theorem mul_integral_inner_le_mutualInfo_add_stdGaussian_fin_one
    {ρ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hρ : TauCeti.IsCoupling ρ
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (stdGaussian (EuclideanSpace ℝ (Fin 1))))
    (hmi : InformationTheory.mutualInfo ρ ≠ ⊤) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    c * ∫ p, ⟪p.1, p.2⟫ ∂ρ ≤
      (InformationTheory.mutualInfo ρ).toReal + ((Real.sqrt (1 - c ^ 2))⁻¹ - 1) := by
  let γ₂ := (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  have hmi' : InformationTheory.klDiv ρ γ₂ ≠ ⊤ := by
    dsimp only [γ₂]; rwa [InformationTheory.mutualInfo_def, hρ.fst_eq, hρ.snd_eq] at hmi
  obtain ⟨hac, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hmi'
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hkl_int := (InformationTheory.integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hkl_val : ∫ p, InformationTheory.klFun (ρ.rnDeriv γ₂ p).toReal ∂γ₂ =
      (InformationTheory.mutualInfo ρ).toReal := by
    rw [InformationTheory.mutualInfo_def, hρ.fst_eq, hρ.snd_eq]
    exact (InformationTheory.toReal_klDiv_eq_integral_klFun hac).symm
  obtain ⟨hexp_int, hexp_val⟩ := integrable_and_integral_exp_mul_inner_stdGaussian_fin_one hc0 hc1
  have hrn_int := (integrable_rnDeriv_smul_iff hac).mpr <|
    (integrable_inner_of_isCoupling hρ integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one).const_mul c
  have hrn_val : ∫ p, (ρ.rnDeriv γ₂ p).toReal • (c * ⟪p.1, p.2⟫) ∂γ₂ =
      c * ∫ p, ⟪p.1, p.2⟫ ∂ρ := by
    rw [integral_rnDeriv_smul hac, integral_const_mul]
  have hrhs1 : Integrable (fun p ↦ InformationTheory.klFun (ρ.rnDeriv γ₂ p).toReal +
      Real.exp (c * ⟪p.1, p.2⟫)) γ₂ := hkl_int.add hexp_int
  have hmono := integral_mono hrn_int (hrhs1.sub (integrable_const 1))
    fun p ↦ mul_le_klFun_add_exp_sub_one ENNReal.toReal_nonneg (c * ⟪p.1, p.2⟫)
  simp only [Pi.sub_apply] at hmono
  rw [hrn_val, integral_sub hrhs1 (integrable_const 1), integral_add hkl_int hexp_int,
    integral_const, probReal_univ, one_smul, hkl_val, hexp_val] at hmono
  linarith

end BivariateGaussianAndDV

/-! ### 2. Standard 1-D Gaussian $\mathcal{N}(0, 1)$ -/

section StandardOneDimGaussian

/-- Explicit lower bound `√(1 - exp (-2 R)) ≤ infoConstrainedOT γ₁ γ₁ R` for `R ≥ 0`. -/
theorem sqrt_one_sub_exp_le_infoConstrainedOT_stdGaussian_fin_one {R : ℝ} (hR : 0 ≤ R) :
    Real.sqrt (1 - Real.exp (-2 * R)) ≤
      infoConstrainedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp only [mul_zero, Real.exp_zero, sub_self, Real.sqrt_zero]
    exact infoConstrainedOT_stdGaussian_nonneg 0 integrable_norm_sq_stdGaussian_fin_one
  · have hexp_lt : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let r : ℝ := Real.sqrt (1 - Real.exp (-2 * R))
    have hr_abs : |r| < 1 := by
      rw [abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
      exact (Real.sqrt_lt_sqrt (sub_nonneg.mpr hexp_lt.le)
        (by linarith [Real.exp_pos (-2 * R)])).trans_eq Real.sqrt_one
    have hmi_eq : -(1 / 2 : ℝ) * Real.log (1 - r ^ 2) = R := by
      rw [Real.sq_sqrt (by linarith), show 1 - (1 - Real.exp (-2 * R)) = Real.exp (-2 * R) by ring,
        Real.log_exp]; ring
    have hmem : gaussianCorrCoupling r ∈ admissibleInfoCouplings
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) (stdGaussian (EuclideanSpace ℝ (Fin 1))) R :=
      mem_admissibleInfoCouplings_iff.mpr ⟨isCoupling_gaussianCorrCoupling hr_abs,
        (mutualInfo_gaussianCorrCoupling_le hr_abs).trans_eq (by rw [hmi_eq])⟩
    have hle := le_infoConstrainedOT_of_mem hmem integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one
    rwa [integral_inner_gaussianCorrCoupling hr_abs] at hle

private lemma inv_sqrt_one_sub_sq_sub_one_le_sq {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) :
    (Real.sqrt (1 - c ^ 2))⁻¹ - 1 ≤ c ^ 2 := by
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hc4 : c ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg c]
  have h1c2 : 0 < 1 - c ^ 2 := by linarith
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr h1c2),
    ← Real.sqrt_sq (by nlinarith [sq_nonneg c] : 0 ≤ c ^ 2 + 1),
    mul_comm, ← Real.sqrt_mul h1c2.le]
  nth_rw 1 [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])

/-- Explicit upper bound `infoConstrainedOT γ₁ γ₁ R ≤ min 1 (2 √R)` for `R ≥ 0`. -/
theorem infoConstrainedOT_stdGaussian_fin_one_le {R : ℝ} (hR : 0 ≤ R) :
    infoConstrainedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) R ≤
      min 1 (2 * Real.sqrt R) := by
  have hle1 : infoConstrainedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) R ≤ 1 := by
    have h := infoConstrainedOT_le_half_add_integral_norm_sq (γ := stdGaussian _)
      (μ := stdGaussian _) R integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one
    rwa [integral_norm_sq_stdGaussian_fin_one, show (1 + 1 : ℝ) / 2 = 1 by norm_num] at h
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine le_min hle1 ?_
  rcases le_or_gt (1 / 4 : ℝ) R with hR_ge | hR_lt
  · linarith [Real.sqrt_le_sqrt hR_ge]
  · rw [infoConstrainedOT_def]
    refine csSup_le (Set.Nonempty.image _ ⟨_, prod_mem_admissibleInfoCouplings _ _ R⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rcases mem_admissibleInfoCouplings_iff.mp hρ with ⟨hcoupl, hmi_R⟩
    have hmi_ne := (hmi_R.trans_lt ENNReal.ofReal_lt_top).ne
    have hmi_real : (InformationTheory.mutualInfo ρ).toReal ≤ R :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_R).trans_eq (ENNReal.toReal_ofReal hR)
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [Real.sqrt_zero, mul_zero, zero_add]
      let c : ℝ := min (1 / 2) ε
      have hc0 : 0 < c := lt_min (by norm_num) hε
      have hdv := mul_integral_inner_le_mutualInfo_add_stdGaussian_fin_one hcoupl hmi_ne
        hc0.le (by linarith [min_le_left (1 / 2 : ℝ) ε])
      have htail := inv_sqrt_one_sub_sq_sub_one_le_sq hc0.le (min_le_left _ _)
      have hmul : c * ∫ p, ⟪p.1, p.2⟫ ∂ρ ≤ c ^ 2 := by linarith
      exact ((mul_le_mul_iff_right₀ hc0).mp (hmul.trans_eq (sq c))).trans (min_le_right _ _)
    · let c : ℝ := Real.sqrt R
      have hc0 : 0 < c := Real.sqrt_pos.mpr hR_pos
      have hdv := mul_integral_inner_le_mutualInfo_add_stdGaussian_fin_one hcoupl hmi_ne
        hc0.le (by linarith [hhalf ▸ Real.sqrt_le_sqrt hR_lt.le])
      have htail := inv_sqrt_one_sub_sq_sub_one_le_sq hc0.le (hhalf ▸ Real.sqrt_le_sqrt hR_lt.le)
      have hc_sq : c ^ 2 = R := Real.sq_sqrt hR
      rw [← hc_sq] at hmi_real
      have hmul : c * ∫ p, ⟪p.1, p.2⟫ ∂ρ ≤ c * (2 * c) := by linarith
      exact (mul_le_mul_iff_right₀ hc0).mp hmul

/-- At `β = 0`, `infoRegularizedOT γ₁ γ₁ 0 = 1`. -/
theorem infoRegularizedOT_stdGaussian_fin_one_zero :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [infoRegularizedOT_def]
    refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
    rintro _ ⟨R, hR, rfl⟩
    linarith [(infoConstrainedOT_stdGaussian_fin_one_le hR.le).trans (min_le_left _ _)]
  · by_contra! hlt
    let f0 := infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) 0
    let δ : ℝ := min (1 / 2) ((1 - f0) / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let R : ℝ := -(1 / 2 : ℝ) * Real.log δ
    have hR_pos : 0 < R := by have := Real.log_neg hδ_pos hδ_lt; dsimp only [R]; nlinarith
    have hreg := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one le_rfl hR_pos
    have hlow := sqrt_one_sub_exp_le_infoConstrainedOT_stdGaussian_fin_one hR_pos.le
    rw [show -2 * R = Real.log δ by dsimp only [R]; ring, Real.exp_log hδ_pos] at hlow
    have hsqrt_le : 1 - δ ≤ Real.sqrt (1 - δ) :=
      (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    linarith [min_le_right (1 / 2 : ℝ) ((1 - f0) / 2)]

/-- As `β ↓ 0`, `infoRegularizedOT γ₁ γ₁ β → 1`. -/
theorem tendsto_infoRegularizedOT_stdGaussian_fin_one_zero :
    Tendsto (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hup : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) β ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    exact (infoRegularizedOT_antitone integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one le_rfl hβ.le).trans_eq
      infoRegularizedOT_stdGaussian_fin_one_zero
  let g : ℝ → ℝ := fun β ↦ Real.sqrt (1 - Real.sqrt β / 2) - Real.sqrt β
  have hlow : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g β ≤ infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) β := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    let R : ℝ := (Real.sqrt β)⁻¹
    have hsqβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hR : 0 < R := inv_pos.mpr hsqβ
    have hreg := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one hβ.le hR
    have hw := sqrt_one_sub_exp_le_infoConstrainedOT_stdGaussian_fin_one hR.le
    have hexp_le : Real.exp (-2 * R) ≤ Real.sqrt β / 2 := by
      rw [show -2 * R = -(2 * R) by ring, Real.exp_neg]
      calc (Real.exp (2 * R))⁻¹ ≤ (2 * R + 1)⁻¹ :=
            inv_anti₀ (by positivity) (Real.add_one_le_exp (2 * R))
        _ ≤ (2 * R)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = Real.sqrt β / 2 := by dsimp only [R]; rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have hsqrt_le := Real.sqrt_le_sqrt (by linarith : 1 - Real.sqrt β / 2 ≤ 1 - Real.exp (-2 * R))
    have hβR : β * R = Real.sqrt β := by
      dsimp only [R]; nth_rw 1 [← Real.mul_self_sqrt hβ.le]
      rw [mul_assoc, mul_inv_cancel₀ hsqβ.ne', mul_one]
    dsimp only [g]; linarith
  have hg_tend : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : ContinuousAt g 0 := by dsimp only [g]; fun_prop
    simpa [g] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tend tendsto_const_nhds hlow hup

/-- Lower bound `(1 / 4) * β⁻¹ ≤ infoRegularizedOT γ₁ γ₁ β` for `1 ≤ β`. -/
theorem quarter_inv_le_infoRegularizedOT_stdGaussian_fin_one {β : ℝ} (hβ : 1 ≤ β) :
    (1 / 4 : ℝ) * β⁻¹ ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) β := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let R : ℝ := (1 / 4 : ℝ) * β⁻¹ ^ 2
  have hR_pos : 0 < R := by positivity
  have hR_le : R ≤ 1 / 2 := by
    have : β⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_le_one_of_one_le₀ hβ, inv_pos.mpr hβ_pos]
    dsimp only [R]; linarith
  have hexp_le : Real.exp (-2 * R) ≤ 1 - R := by
    rw [show -2 * R = -(2 * R) by ring, Real.exp_neg]
    refine (inv_anti₀ (by positivity) (Real.add_one_le_exp (2 * R))).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
  have hw := sqrt_one_sub_exp_le_infoConstrainedOT_stdGaussian_fin_one hR_pos.le
  have hsqrt : (1 / 2 : ℝ) * β⁻¹ ≤ Real.sqrt (1 - Real.exp (-2 * R)) := by
    have hsr : (1 / 2 : ℝ) * β⁻¹ = Real.sqrt R := by
      dsimp only [R]
      rw [show (1 / 4 : ℝ) * β⁻¹ ^ 2 = ((1 / 2 : ℝ) * β⁻¹) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    exact hsr ▸ Real.sqrt_le_sqrt (by linarith)
  have hreg := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian_fin_one
    integrable_norm_sq_stdGaussian_fin_one hβ_pos.le hR_pos
  have hβR : β * R = (1 / 4 : ℝ) * β⁻¹ := by dsimp only [R]; field_simp [hβ_pos.ne']
  linarith

/-- Upper bound `infoRegularizedOT γ₁ γ₁ β ≤ β⁻¹` for `0 < β`. -/
theorem infoRegularizedOT_stdGaussian_fin_one_le_inv {β : ℝ} (hβ : 0 < β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) β ≤ β⁻¹ := by
  rw [infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R, hR, rfl⟩
  have hR_pos : 0 < R := hR
  have hw := (infoConstrainedOT_stdGaussian_fin_one_le hR_pos.le).trans (min_le_right _ _)
  have hsq : 0 ≤ (Real.sqrt β * Real.sqrt R - (Real.sqrt β)⁻¹) ^ 2 := sq_nonneg _
  have hsb_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hexp : (Real.sqrt β * Real.sqrt R - (Real.sqrt β)⁻¹) ^ 2 =
      Real.sqrt β ^ 2 * Real.sqrt R ^ 2 - 2 * Real.sqrt R + (Real.sqrt β)⁻¹ ^ 2 := by
    calc (Real.sqrt β * Real.sqrt R - (Real.sqrt β)⁻¹) ^ 2
        = Real.sqrt β ^ 2 * Real.sqrt R ^ 2 -
            2 * (Real.sqrt β * (Real.sqrt β)⁻¹) * Real.sqrt R + (Real.sqrt β)⁻¹ ^ 2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hsb_ne, mul_one]
  rw [hexp, Real.sq_sqrt hβ.le, Real.sq_sqrt hR_pos.le, inv_pow, Real.sq_sqrt hβ.le] at hsq
  linarith

/-- As `β → ∞`, `infoRegularizedOT γ₁ γ₁ β = Θ(β⁻¹)`. -/
theorem isTheta_infoRegularizedOT_stdGaussian_fin_one :
    Asymptotics.IsTheta atTop
      (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      (fun β : ℝ ↦ β⁻¹) :=
  isTheta_nonneg_of_bounds (c₁ := 1) (c₂ := 4)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        exact infoRegularizedOT_stdGaussian_nonneg integrable_norm_sq_stdGaussian_fin_one
          (zero_le_one.trans hβ))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        exact inv_nonneg.mpr (zero_le_one.trans hβ))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        rw [one_mul]; exact infoRegularizedOT_stdGaussian_fin_one_le_inv (zero_lt_one.trans_le hβ))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        linarith [quarter_inv_le_infoRegularizedOT_stdGaussian_fin_one hβ])

/-- Upper bound `selfRateDistortion γ₁ σ ≤ -(1 / 2) * log (σ² - σ⁴ / 4)` for `0 < σ < 2`. -/
theorem selfRateDistortion_stdGaussian_fin_one_le {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    selfRateDistortion (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ ≤
      -(1 / 2 : ℝ) * Real.log (σ ^ 2 - σ ^ 4 / 4) := by
  let r : ℝ := 1 - σ ^ 2 / 2
  have hr_abs : |r| < 1 := by
    rw [abs_lt]; constructor <;> dsimp only [r] <;> nlinarith [sq_pos_of_pos hσ0]
  have h1r2_eq : 1 - r ^ 2 = σ ^ 2 - σ ^ 4 / 4 := by dsimp only [r]; ring
  have h1r2_pos : 0 < 1 - r ^ 2 := by rw [abs_lt] at hr_abs; nlinarith [hr_abs.1, hr_abs.2]
  have hlog_nonpos := Real.log_nonpos h1r2_pos.le (by linarith [sq_nonneg r])
  have hcoupl := isCoupling_gaussianCorrCoupling hr_abs
  have hint := integrable_dist_sq_of_isCoupling hcoupl integrable_norm_sq_stdGaussian_fin_one
    integrable_norm_sq_stdGaussian_fin_one
  have hdist : ∫ p, dist p.1 p.2 ^ 2 ∂(gaussianCorrCoupling r) ≤ σ ^ 2 := by
    rw [integral_dist_sq_gaussianCorrCoupling hr_abs]; dsimp only [r]; linarith
  have henn := (ennrealSelfRateDistortion_le_of_mem
    (mem_selfCouplingsWithin_iff.mpr ⟨hcoupl, hint, hdist⟩)).trans
    (mutualInfo_gaussianCorrCoupling_le hr_abs)
  rw [h1r2_eq] at henn hlog_nonpos
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (by nlinarith), ← selfRateDistortion_def] at hto

/-- For `2 ≤ σ`, `selfRateDistortion γ₁ σ = 0`. -/
theorem selfRateDistortion_stdGaussian_fin_one_eq_zero {σ : ℝ} (hσ : 2 ≤ σ) :
    selfRateDistortion (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ = 0 := by
  refine selfRateDistortion_eq_zero_of_ge integrable_norm_sq_stdGaussian_fin_one ?_
  rw [integral_norm_sq_stdGaussian_fin_one, Real.sqrt_one, mul_one]; exact hσ

/-- Extended-real lower bound `ENNReal.ofReal (1 / 12) ≤ ennrealSelfRateDistortion γ₁ σ`
for `0 ≤ σ ≤ 1 / 2`. -/
theorem ennrealSelfRateDistortion_stdGaussian_fin_one_ge {σ : ℝ} (_ : 0 ≤ σ) (hσ : σ ≤ 1 / 2) :
    ENNReal.ofReal (1 / 12 : ℝ) ≤
      ennrealSelfRateDistortion (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ := by
  rw [ennrealSelfRateDistortion_def]
  refine le_iInf₂ fun ρ hρ ↦ ?_
  by_cases hmi : InformationTheory.mutualInfo ρ = ⊤
  · rw [hmi]; exact le_top
  · rcases mem_selfCouplingsWithin_iff.mp hρ with ⟨hcoupl, _, hdist⟩
    have hid := integral_norm_sub_sq_of_isCoupling hcoupl integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one
    simp_rw [← dist_eq_norm] at hid
    rw [integral_norm_sq_stdGaussian_fin_one] at hid
    have hσ_sq : σ ^ 2 ≤ 1 / 4 := by nlinarith
    have hinner : (7 / 8 : ℝ) ≤ ∫ p, ⟪p.1, p.2⟫ ∂ρ := by linarith
    have hdv := mul_integral_inner_le_mutualInfo_add_stdGaussian_fin_one hcoupl hmi
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have htail := inv_sqrt_one_sub_sq_sub_one_le_sq
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    have hmi_ge : (1 / 12 : ℝ) ≤ (InformationTheory.mutualInfo ρ).toReal := by linarith
    rw [← ENNReal.ofReal_toReal hmi]
    exact ENNReal.ofReal_le_ofReal hmi_ge

/-- Real-valued lower bound `(1 / 12 : ℝ) ≤ selfRateDistortion γ₁ σ` for `0 < σ ≤ 1 / 2`. -/
theorem selfRateDistortion_stdGaussian_fin_one_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 2) :
    (1 / 12 : ℝ) ≤ selfRateDistortion (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ := by
  have hfin := ennrealSelfRateDistortion_ne_top_of_pos integrable_norm_sq_stdGaussian_fin_one hσ0
  have h := ENNReal.toReal_mono hfin (ennrealSelfRateDistortion_stdGaussian_fin_one_ge hσ0.le hσ)
  rwa [ENNReal.toReal_ofReal (by norm_num), ← selfRateDistortion_def] at h

private lemma incrementalPhi_stdGaussian_fin_one_le_small {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤
      (1 + (1 / 2 : ℝ) * Real.log (4 / 3)) + 2 * α ^ (-(1 / 2 : ℝ)) := by
  have h1 := incrementalPhi_le_of_pos (stdGaussian (EuclideanSpace ℝ (Fin 1))) α hα0
  have h2 := selfRateDistortion_stdGaussian_fin_one_le hα0 (by linarith : α < 2)
  have hdiv : α ^ 2 / α ^ 2 = 1 := div_self (sq_pos_of_pos hα0).ne'
  rw [hdiv] at h1
  have hprod : (3 / 4 : ℝ) * α ^ 2 ≤ α ^ 2 - α ^ 4 / 4 := by
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_pos_of_pos hα0]
  have hlog_ge := Real.log_le_log (by positivity) hprod
  have hlog_eq : Real.log ((3 / 4 : ℝ) * α ^ 2) = Real.log (3 / 4) + 2 * Real.log α := by
    rw [Real.log_mul (by norm_num) (sq_pos_of_pos hα0).ne', Real.log_pow]; ring
  have hlog34 : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by rw [← Real.log_inv]; norm_num
  have hneg_log : -Real.log α ≤ 2 * α ^ (-(1 / 2 : ℝ)) := by
    have hu : 0 < α ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hα0 _
    have hlog_le := (Real.log_le_sub_one_of_pos hu).trans (by linarith : α ^ (-(1 / 2 : ℝ)) - 1 ≤ _)
    rw [Real.log_rpow hα0] at hlog_le; linarith
  linarith

private lemma incrementalPhi_stdGaussian_fin_one_le_large {α : ℝ} :
    incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤ 4 / α ^ 2 := by
  have h1 := incrementalPhi_le_of_pos (stdGaussian (EuclideanSpace ℝ (Fin 1))) α two_pos
  rw [selfRateDistortion_stdGaussian_fin_one_eq_zero le_rfl, zero_add] at h1; linarith

private lemma incrementalPhi_stdGaussian_fin_one_ge {α : ℝ} :
    min (1 / 12 : ℝ) (1 / (4 * α ^ 2)) ≤
      incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α := by
  refine le_incrementalPhi fun σ hσ ↦ ?_
  rcases le_or_gt σ (1 / 2 : ℝ) with hle | hgt
  · exact (min_le_left _ _).trans (by
      linarith [selfRateDistortion_stdGaussian_fin_one_ge hσ hle,
        div_nonneg (sq_nonneg σ) (sq_nonneg α)])
  · have h1 := selfRateDistortion_nonneg (stdGaussian (EuclideanSpace ℝ (Fin 1))) σ
    have hsq : (1 / 4 : ℝ) ≤ σ ^ 2 := by nlinarith
    have h2 : 1 / (4 * α ^ 2) ≤ σ ^ 2 / α ^ 2 := by
      rw [show (1 / (4 * α ^ 2) : ℝ) = (1 / 4) / α ^ 2 by ring]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg α)
    exact (min_le_right _ _).trans (by linarith)

private lemma Ioi_zero_eq_Ioc_union_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
  ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  refine ⟨fun hx ↦ (le_or_gt x 1).imp (fun h ↦ ⟨hx, h⟩) id, ?_⟩
  rintro (⟨hx, _⟩ | hx)
  · exact hx
  · exact zero_lt_one.trans hx

private lemma integrableOn_Ioc_rpow_neg_half :
    IntegrableOn (fun α : ℝ ↦ α ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))

private lemma setIntegral_Ioi_rpow_neg_two {b : ℝ} (hb : 0 < b) :
    ∫ α in Set.Ioi b, α ^ (-2 : ℝ) = b⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring

/-- `incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1)))` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_incrementalPhi_stdGaussian_fin_one :
    IntegrableOn (incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1)))) (Set.Ioi 0) := by
  have hae : AEStronglyMeasurable (incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
      (incrementalPhi_antitoneOn _)).aestronglyMeasurable
  rw [Ioi_zero_eq_Ioc_union_Ioi]
  refine IntegrableOn.union ?_ ?_
  · have hdom := (integrableOn_const (C := 1 + (1 / 2 : ℝ) * Real.log (4 / 3))
        (hs := measure_Ioc_lt_top.ne)).add (integrableOn_Ioc_rpow_neg_half.const_mul 2)
    refine hdom.mono' (hae.mono_set Set.Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ ?_)
    rw [Real.norm_of_nonneg (incrementalPhi_nonneg _ _)]
    exact incrementalPhi_stdGaussian_fin_one_le_small hα.1 hα.2
  · have hdom : IntegrableOn (fun α : ℝ ↦ 4 * α ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 4
    refine hdom.mono' (hae.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
    rw [Real.norm_of_nonneg (incrementalPhi_nonneg _ _)]
    refine incrementalPhi_stdGaussian_fin_one_le_large.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast α 2,
      ← Real.rpow_neg (zero_lt_one.trans hα).le]; norm_num

/-- Lower bound `(1 / 4) * β⁻¹ ≤ ∫ α in Set.Ioi β, incrementalPhi γ₁ α` for `√3 ≤ β`. -/
theorem quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one
    {β : ℝ} (hβ : Real.sqrt 3 ≤ β) :
    (1 / 4 : ℝ) * β⁻¹ ≤
      ∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hβ
  have hint := integrableOn_incrementalPhi_stdGaussian_fin_one.mono_set
    (Set.Ioi_subset_Ioi hβ_pos.le)
  have hdom : IntegrableOn (fun α : ℝ ↦ (1 / 4 : ℝ) * α ^ (-2 : ℝ)) (Set.Ioi β) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hβ_pos).const_mul (1 / 4)
  calc (1 / 4 : ℝ) * β⁻¹
      = ∫ α in Set.Ioi β, (1 / 4 : ℝ) * α ^ (-2 : ℝ) := by
        rw [integral_const_mul, setIntegral_Ioi_rpow_neg_two hβ_pos]
    _ ≤ ∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α := by
        refine setIntegral_mono_on hdom hint measurableSet_Ioi fun α hα ↦ ?_
        have hα_pos : 0 < α := hβ_pos.trans hα
        have hα_sq : 3 ≤ α ^ 2 := by
          have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          nlinarith [hβ.trans hα.le, Real.sqrt_nonneg 3]
        have hmin : min (1 / 12 : ℝ) (1 / (4 * α ^ 2)) = 1 / (4 * α ^ 2) :=
          min_eq_right (by rw [div_le_iff₀ (by positivity)]; nlinarith)
        have hlow := incrementalPhi_stdGaussian_fin_one_ge (α := α)
        rw [hmin] at hlow
        refine le_trans ?_ hlow
        have hle_eq : (1 / 4 : ℝ) * α ^ (-2 : ℝ) = 1 / (4 * α ^ 2) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα_pos.le,
            Real.rpow_natCast, one_div]
          ring
        exact hle_eq.le

/-- Positivity of `∫ α in Set.Ioi 0, incrementalPhi γ₁ α`. -/
theorem setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_pos :
    0 < ∫ α in Set.Ioi 0, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α := by
  have h1 : (0 : ℝ) < (1 / 4 : ℝ) * (Real.sqrt 3)⁻¹ := by positivity
  have h2 := quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one
    (β := Real.sqrt 3) le_rfl
  have h3 := setIntegral_mono_set integrableOn_incrementalPhi_stdGaussian_fin_one
    (ae_of_all _ fun α ↦ incrementalPhi_nonneg _ _)
    (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (Real.sqrt_nonneg 3)))
  linarith

/-- Upper bound `∫ α in Set.Ioi β, incrementalPhi γ₁ α ≤ 4 * β⁻¹` for all `0 < β`. -/
theorem setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_le {β : ℝ} (hβ : 0 < β) :
    ∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤ 4 * β⁻¹ := by
  have hint := integrableOn_incrementalPhi_stdGaussian_fin_one.mono_set (Set.Ioi_subset_Ioi hβ.le)
  have hdom : IntegrableOn (fun α : ℝ ↦ 4 * α ^ (-2 : ℝ)) (Set.Ioi β) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hβ).const_mul 4
  calc ∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α
      ≤ ∫ α in Set.Ioi β, 4 * α ^ (-2 : ℝ) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun α hα ↦ ?_
        refine incrementalPhi_stdGaussian_fin_one_le_large.trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_natCast α 2, ← Real.rpow_neg (hβ.trans hα).le]; norm_num
    _ = 4 * β⁻¹ := by rw [integral_const_mul, setIntegral_Ioi_rpow_neg_two hβ]

private lemma setIntegral_Ioi_zero_incrementalPhi_stdGaussian_fin_one_le_ten :
    ∫ α in Set.Ioi 0, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤ 10 := by
  have h1 : IntegrableOn (incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      (Set.Ioc 0 1) :=
    integrableOn_incrementalPhi_stdGaussian_fin_one.mono_set Set.Ioc_subset_Ioi_self
  have h2 : IntegrableOn (incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))))
      (Set.Ioi 1) :=
    integrableOn_incrementalPhi_stdGaussian_fin_one.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [Ioi_zero_eq_Ioc_union_Ioi,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have hrpow_val : ∫ α in Set.Ioc (0 : ℝ) 1, α ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
      Real.zero_rpow (by norm_num), Real.one_rpow]
    norm_num
  have hcst : IntegrableOn (fun _ : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.log (4 / 3)) (Set.Ioc 0 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h2rp : IntegrableOn (fun α : ℝ ↦ 2 * α ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    integrableOn_Ioc_rpow_neg_half.const_mul 2
  have hdom : IntegrableOn
      (fun α : ℝ ↦ (1 + (1 / 2 : ℝ) * Real.log (4 / 3)) + 2 * α ^ (-(1 / 2 : ℝ)))
      (Set.Ioc 0 1) := hcst.add h2rp
  have hpart1 : ∫ α in Set.Ioc (0 : ℝ) 1,
      incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤ 6 := by
    have hm := setIntegral_mono_on h1 hdom measurableSet_Ioc fun α hα ↦
      incrementalPhi_stdGaussian_fin_one_le_small hα.1 hα.2
    have hadd : ∫ α in Set.Ioc (0 : ℝ) 1,
        ((1 + (1 / 2 : ℝ) * Real.log (4 / 3)) + 2 * α ^ (-(1 / 2 : ℝ))) =
        (∫ _ in Set.Ioc (0 : ℝ) 1, 1 + (1 / 2 : ℝ) * Real.log (4 / 3)) +
          ∫ α in Set.Ioc (0 : ℝ) 1, 2 * α ^ (-(1 / 2 : ℝ)) := integral_add hcst h2rp
    rw [hadd, integral_const_mul, hrpow_val, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le zero_le_one] at hm
    have hlog43 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hpart2 : ∫ α in Set.Ioi 1,
      incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α ≤ 4 := by
    simpa using setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_le (β := 1) zero_lt_one
  linarith

/-- Continuity at `0⁺`:
`∫ α in Set.Ioi β, incrementalPhi γ₁ α → ∫ α in Set.Ioi 0, incrementalPhi γ₁ α`. -/
theorem tendsto_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_zero :
    Tendsto (fun β : ℝ ↦ ∫ α in Set.Ioi β,
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ α in Set.Ioi 0, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)) := by
  let f := incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  have hf_int := integrableOn_incrementalPhi_stdGaussian_fin_one
  have heq : ∀ β ∈ Set.Ioi (0 : ℝ),
      ∫ α in Set.Ioi β, f α = ∫ α in Set.Ioi (0 : ℝ), (Set.Ioi β).indicator f α := by
    intro β (hβ : 0 < β)
    symm; rw [setIntegral_indicator (s := Set.Ioi 0) measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right hβ.le]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun β α ↦ (Set.Ioi β).indicator f α)
    (μ := volume.restrict (Set.Ioi 0)) (f := f) (bound := fun α ↦ ‖f α‖) ?_ ?_ ?_ ?_).congr'
    (by filter_upwards [self_mem_nhdsWithin] with β hβ; exact (heq β hβ).symm)
  · filter_upwards [self_mem_nhdsWithin] with β _
    exact hf_int.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with β _
    refine ae_of_all _ fun α ↦ ?_
    by_cases hα : α ∈ Set.Ioi β
    · rw [Set.indicator_of_mem hα]
    · rw [Set.indicator_of_notMem hα, norm_zero]; exact norm_nonneg _
  · exact hf_int.norm
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hα] with β hβ
    exact (Set.indicator_of_mem hβ.2 f).symm

/-- As `β → ∞`, `∫ α in Set.Ioi β, incrementalPhi γ₁ α = Θ(β⁻¹)`. -/
theorem isTheta_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one :
    Asymptotics.IsTheta atTop
      (fun β : ℝ ↦ ∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)
      (fun β : ℝ ↦ β⁻¹) :=
  isTheta_nonneg_of_bounds (c₁ := 4) (c₂ := 4)
    (by filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with β _
        exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ incrementalPhi_nonneg _ _)
    (by filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with β hβ
        exact inv_nonneg.mpr ((Real.sqrt_nonneg 3).trans hβ))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        exact setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_le (zero_lt_one.trans_le hβ))
    (by filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with β hβ
        linarith [quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one hβ])

/-- Universal-constant two-sided verification for `\mathcal{N}(0, 1)` across all `β ≥ 0`:
`(1 / 40) * ∫_β^∞ φ(γ₁, α) dα ≤ f(γ₁, γ₁, β) ≤ 8 * ∫_β^∞ φ(γ₁, α) dα`. -/
theorem twoSided_infoRegularizedOT_stdGaussian_fin_one {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 40 : ℝ) * (∫ α in Set.Ioi β,
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α) ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) β ∧
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) β ≤
      8 * (∫ α in Set.Ioi β, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α) := by
  let f := infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
    (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  let Φ : ℝ → ℝ := fun t ↦ ∫ α in Set.Ioi t,
    incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α
  change (1 / 40 : ℝ) * Φ β ≤ f β ∧ f β ≤ 8 * Φ β
  have hsq3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hf_le1 : ∀ t, 0 ≤ t → f t ≤ 1 := fun t ht ↦
    (infoRegularizedOT_antitone integrable_norm_sq_stdGaussian_fin_one
      integrable_norm_sq_stdGaussian_fin_one le_rfl ht).trans_eq
      infoRegularizedOT_stdGaussian_fin_one_zero
  have hΦ_le_zero : ∀ t, 0 ≤ t → Φ t ≤ 10 := fun t ht ↦
    (setIntegral_mono_set integrableOn_incrementalPhi_stdGaussian_fin_one
      (ae_of_all _ fun _ ↦ incrementalPhi_nonneg _ _)
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi ht))).trans
      setIntegral_Ioi_zero_incrementalPhi_stdGaussian_fin_one_le_ten
  have hΦ_ge_two : ∀ t, 0 ≤ t → t ≤ 2 → (1 / 8 : ℝ) ≤ Φ t := fun t ht0 ht2 ↦ by
    have h2 : (1 / 8 : ℝ) ≤ Φ 2 :=
      (by norm_num : (1 / 8 : ℝ) = (1 / 4 : ℝ) * 2⁻¹).trans_le
        (quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one hsq3)
    exact h2.trans (setIntegral_mono_set
      (integrableOn_incrementalPhi_stdGaussian_fin_one.mono_set (Set.Ioi_subset_Ioi ht0))
      (ae_of_all _ fun _ ↦ incrementalPhi_nonneg _ _)
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi ht2)))
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hf_low : (1 / 4 : ℝ) ≤ f β := by
      have h1 : (1 / 4 : ℝ) ≤ f 1 := by
        simpa [f] using quarter_inv_le_infoRegularizedOT_stdGaussian_fin_one (β := 1) le_rfl
      exact h1.trans (infoRegularizedOT_antitone integrable_norm_sq_stdGaussian_fin_one
        integrable_norm_sq_stdGaussian_fin_one hβ hβ1)
    exact ⟨by linarith [hΦ_le_zero β hβ], by linarith [hf_le1 β hβ, hΦ_ge_two β hβ (by linarith)]⟩
  · have hβ_pos : 0 < β := by linarith
    have hf_low : (1 / 4 : ℝ) * β⁻¹ ≤ f β :=
      quarter_inv_le_infoRegularizedOT_stdGaussian_fin_one hβ1.le
    have hf_high : f β ≤ β⁻¹ := infoRegularizedOT_stdGaussian_fin_one_le_inv hβ_pos
    have hΦ_high : Φ β ≤ 4 * β⁻¹ := setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_le hβ_pos
    rcases lt_or_ge β 2 with hβ2 | hβ2
    · have hΦ_low := hΦ_ge_two β hβ hβ2.le
      have hβinv_le : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ1.le
      constructor <;> nlinarith
    · have hΦ_low := quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one
        (hsq3.trans hβ2)
      constructor <;> nlinarith

end StandardOneDimGaussian

end Papers.arxiv_2604_14061

end
