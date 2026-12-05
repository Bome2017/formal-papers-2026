module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2602_07752.Defs

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Equilibrium Normalization and Moment Closure Identities for the 3D FENE Model

Formalizes the exact unit-ball normalization integral and the factor-of-two discrepancy in eq.
(126), the conformation tensor and unclosed moment equation (Section 5.1, eqs. 385–401), the
FENE-P small-trace expansion (Section 5.2, eq. 418), and the FENE-QE quasi-equilibrium closure
identity, ODE reduction, polymer stress tensor, coaxiality, and three-plane reflection symmetry
(Section 5.3, eqs. 429–447, and Section 6). All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open Filter MeasureTheory Set
open scoped Asymptotics InnerProductSpace Matrix Real Topology

/-! ### 1. Exact Unit-Ball Normalization Integral and Equilibrium Constant Repair (Eq. 126) -/

/-- The radial integrand $r^2 (1 - r^2)^s$ equals $\frac{1}{2} (r^2)^{1/2} (1 - r^2)^s (2r)$
on $[0, 1]$. -/
private theorem radial_beta_integrand_eq (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * (1 - r ^ 2) ^ s =
      (1 / 2 : ℝ) * (((r ^ 2) ^ (1 / 2 : ℝ) * (1 - r ^ 2) ^ s) * (2 * r)) := by
  have hsqrt : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  rw [hsqrt]
  ring

/-- Integrability of `u ↦ u ^ (1 / 2) * (1 - u) ^ s` on `(0, 1)` for `s > -1`. -/
private theorem intervalIntegrable_beta_half {s : ℝ} (hs : -1 < s) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * (1 - u) ^ s) volume 0 1 := by
  have hC := Complex.betaIntegral_convergent (u := (3 / 2 : ℂ)) (v := ((s + 1 : ℝ) : ℂ))
    (by norm_num) (by simp; linarith)
  refine hC.norm.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  rcases hu with ⟨hu0, hu1⟩
  have h1 : ‖(u : ℂ) ^ ((3 / 2 : ℂ) - 1)‖ = u ^ (1 / 2 : ℝ) := by
    have heq : ((3 / 2 : ℂ) - 1) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simp
  have h2 : ‖(1 - (u : ℂ)) ^ (((s + 1 : ℝ) : ℂ) - 1)‖ = (1 - u) ^ s := by
    have heq1 : (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
    have heq2 : (((s + 1 : ℝ) : ℂ) - 1) = (s : ℂ) := by push_cast; ring
    rw [heq1, heq2]
    by_cases hlt : u < 1
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hlt)]; simp
    · have hu_eq : u = 1 := le_antisymm hu1 (not_lt.mp hlt)
      subst hu_eq
      simp only [sub_self, Complex.ofReal_zero]
      by_cases hs0 : s = 0
      · subst hs0; simp
      · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hs0), norm_zero, Real.zero_rpow hs0]
  rw [norm_mul, h1, h2]

/-- Integrability of `feneWeight s` on `unitBall` for every exponent `s > -1`. -/
theorem integrableOn_feneWeight_unitBall {s : ℝ} (hs : -1 < s) :
    IntegrableOn (feneWeight s) (unitBall : Set ConfigSpace) volume := by
  have hfun : feneWeight s = fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) ^ s := by
    ext q; exact feneWeight_def s q
  rw [unitBall_coe, hfun,
    MeasureTheory.integrableOn_fun_norm_ball_iff (n := 3) (by norm_num) 1
      (fun r ↦ (1 - r ^ 2) ^ s)]
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hcomp :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
      (g := fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * (1 - u) ^ s)
      (a := 0) (b := 1)
      (continuous_pow 2).continuousOn
      (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
      (fun r hr ↦ by rw [min_eq_left zero_le_one] at hr; linarith [hr.1])).mpr
      (by simpa using intervalIntegrable_beta_half hs)
  refine (hcomp.const_mul (1 / 2 : ℝ)).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le zero_le_one] at hr
  simpa [Function.comp_def, Nat.reduceSub] using (radial_beta_integrand_eq s hr.1.le).symm

/-- Exact normalization integral of the FENE weight over the 3D unit ball:
$\int_\Omega (1 - |\bm{q}|^2)^{b/2}\,\mathrm{d}\bm{q} =
\frac{\pi^{3/2}\Gamma(b/2+1)}{\Gamma(b/2+5/2)}$ for $b > -2$. -/
theorem integral_feneWeight_unitBall {b : ℝ} (hb : -2 < b) :
    ∫ q in (unitBall : Set ConfigSpace), feneWeight (b / 2) q =
      Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (b / 2 + 1) / Real.Gamma (b / 2 + 5 / 2) := by
  have hfun : feneWeight (b / 2) = fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) ^ (b / 2) := by
    ext q; exact feneWeight_def (b / 2) q
  rw [unitBall_coe, hfun,
    MeasureTheory.setIntegral_fun_norm_ball (n := 3) (by norm_num) 1
      (fun r ↦ (1 - r ^ 2) ^ (b / 2))]
  have hvol : (volume (Metric.ball (0 : ConfigSpace) 1)).toReal = Real.pi * 4 / 3 := by
    rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hvol, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub :
      ∫ r in (0 : ℝ)..1, r ^ (3 - 1) * (1 - r ^ 2) ^ (b / 2) =
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (1 / 2 : ℝ) * (1 - u) ^ (b / 2) := by
    have hcongr :
        ∫ r in (0 : ℝ)..1, r ^ (3 - 1) * (1 - r ^ 2) ^ (b / 2) =
          ∫ r in (0 : ℝ)..1,
            (1 / 2 : ℝ) * (((r ^ 2) ^ (1 / 2 : ℝ) * (1 - r ^ 2) ^ (b / 2)) * (2 * r)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      simpa using radial_beta_integrand_eq (b / 2) hr.1
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    simpa [Function.comp_def] using
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
        (g := fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * (1 - u) ^ (b / 2))
        (a := 0) (b := 1)
        (continuous_pow 2).continuousOn
        (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
        (fun r hr ↦ by rw [min_eq_left zero_le_one] at hr; linarith [hr.1])
  rw [hsub, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hbeta := Real.betaIntegral_eq_gamma_div (a := (3 / 2 : ℝ)) (b := b / 2 + 1)
    (by norm_num) (by linarith)
  have hbeta' :
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (1 / 2 : ℝ) * (1 - u) ^ (b / 2) =
        Real.Gamma (3 / 2) * Real.Gamma (b / 2 + 1) / Real.Gamma (b / 2 + 5 / 2) := by
    convert hbeta using 2
    · ext u; congr 2 <;> ring
    · congr 1; ring
  rw [hbeta']
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    have h1 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hG32, hpi32]
  ring

/-- Sharp repair for eq. (126): the corrected constant `cEqTrue b` normalizes
$f_{eq}(\bm{q}) = C_{eq}^{\mathrm{true}}(1 - |\bm{q}|^2)^{b/2}$ to unit mass on `unitBall`. -/
theorem integral_cEqTrue_mul_feneWeight {b : ℝ} (hb : -2 < b) :
    ∫ q in (unitBall : Set ConfigSpace), cEqTrue b * feneWeight (b / 2) q = 1 := by
  rw [integral_const_mul, integral_feneWeight_unitBall hb, cEqTrue_def]
  have hpi : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hG1 : Real.Gamma (b / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (b / 2 + 5 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_mul_div_cancel₀ (mul_ne_zero hpi hG1), div_self hG2]

/-- Erratum verification for eq. (126): the stated constant `cEqPaper b` yields total
probability mass `1 / 2` instead of `1`. -/
theorem integral_cEqPaper_mul_feneWeight {b : ℝ} (hb : -2 < b) :
    ∫ q in (unitBall : Set ConfigSpace), cEqPaper b * feneWeight (b / 2) q = 1 / 2 := by
  have h : (fun q : ConfigSpace ↦ cEqPaper b * feneWeight (b / 2) q) =
      fun q ↦ (1 / 2 : ℝ) * (cEqTrue b * feneWeight (b / 2) q) := by
    ext q; rw [cEqPaper_eq_half_cEqTrue]; ring
  rw [h, integral_const_mul, integral_cEqTrue_mul_feneWeight hb, mul_one]

/-- Erratum counterexample: for every $b > -2$, the normalization constant `cEqPaper b`
stated in eq. (126) fails to normalize $f_{eq}$ on `unitBall`. -/
theorem integral_cEqPaper_mul_feneWeight_ne_one {b : ℝ} (hb : -2 < b) :
    ∫ q in (unitBall : Set ConfigSpace), cEqPaper b * feneWeight (b / 2) q ≠ 1 := by
  rw [integral_cEqPaper_mul_feneWeight hb]
  norm_num

/-! ### 2. Conformation Tensor and Exact Unclosed Moment Equation (Section 5.1) -/

/-- The conformation tensor $\bm{C}[f] = \int_\Omega \bm{q}\bm{q}\,f(\bm{q})\,\mathrm{d}\bm{q}$
from eq. (385). -/
def conformationTensor (f : ConfigSpace → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ q in (unitBall : Set ConfigSpace), q i * q j * f q

/-- Defining formula for `conformationTensor`. -/
theorem conformationTensor_def (f : ConfigSpace → ℝ) :
    conformationTensor f =
      Matrix.of fun i j ↦ ∫ q in (unitBall : Set ConfigSpace), q i * q j * f q := by
  rfl

/-- Entry formula for `conformationTensor`. -/
@[simp] theorem conformationTensor_apply (f : ConfigSpace → ℝ) (i j : Fin 3) :
    conformationTensor f i j = ∫ q in (unitBall : Set ConfigSpace), q i * q j * f q := by
  rfl

/-- Symmetry of the conformation tensor: $\bm{C}[f]^\top = \bm{C}[f]$. -/
theorem conformationTensor_transpose (f : ConfigSpace → ℝ) :
    (conformationTensor f)ᵀ = conformationTensor f := by
  ext i j
  simp only [Matrix.transpose_apply, conformationTensor_apply]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  ring

/-- Helper: `q ↦ q i * q j * f q` is integrable on `unitBall` whenever `f` is. -/
private theorem integrableOn_coord_mul_coord_mul {f : ConfigSpace → ℝ}
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume) (i j : Fin 3) :
    IntegrableOn (fun q : ConfigSpace ↦ q i * q j * f q) (unitBall : Set ConfigSpace) volume := by
  refine hf_int.norm.mono' ?_ ?_
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).aestronglyMeasurable).mul
      hf_int.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
    have hi : |q i| ≤ 1 := (PiLp.norm_apply_le q i).trans hq1
    have hj : |q j| ≤ 1 := (PiLp.norm_apply_le q j).trans hq1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |q i| * |q j| * |f q| ≤ 1 * 1 * |f q| := by gcongr
      _ = |f q| := by ring

/-- Quadratic-form nonnegativity of `conformationTensor f` for any nonnegative integrable `f`. -/
theorem dotProduct_conformationTensor_mulVec_nonneg {f : ConfigSpace → ℝ}
    (hf_nn : ∀ q ∈ unitBall, 0 ≤ f q)
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume) (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((conformationTensor f).mulVec v) := by
  have hint : ∀ i j : Fin 3,
      IntegrableOn (fun q : ConfigSpace ↦ v i * (q i * q j * f q) * v j)
        (unitBall : Set ConfigSpace) volume := fun i j ↦
    ((integrableOn_coord_mul_coord_mul hf_int i j).const_mul (v i)).mul_const (v j)
  have hsum :
      dotProduct v ((conformationTensor f).mulVec v) =
        ∫ q in (unitBall : Set ConfigSpace), (∑ i : Fin 3, v i * q i) ^ 2 * f q := by
    simp only [dotProduct, Matrix.mulVec, conformationTensor_apply]
    calc ∑ i : Fin 3,
            v i * ∑ j : Fin 3, (∫ q in (unitBall : Set ConfigSpace), q i * q j * f q) * v j
        = ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ q in (unitBall : Set ConfigSpace), v i * (q i * q j * f q) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      _ = ∫ q in (unitBall : Set ConfigSpace),
            ∑ i : Fin 3, ∑ j : Fin 3, v i * (q i * q j * f q) * v j := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hint i j]
      _ = ∫ q in (unitBall : Set ConfigSpace), (∑ i : Fin 3, v i * q i) ^ 2 * f q := by
          refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hsum]
  exact setIntegral_nonneg unitBall.isOpen.measurableSet fun q hq ↦
    mul_nonneg (sq_nonneg _) (hf_nn q hq)

/-- Positive semidefiniteness of `conformationTensor f` for any nonnegative integrable PDF `f`. -/
theorem conformationTensor_posSemidef {f : ConfigSpace → ℝ}
    (hf_nn : ∀ q ∈ unitBall, 0 ≤ f q)
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume) :
    (conformationTensor f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact conformationTensor_transpose f
  · simpa using dotProduct_conformationTensor_mulVec_nonneg hf_nn hf_int v

/-- Trace identity $\mathrm{tr}(\bm{C}[f]) = \int_\Omega |\bm{q}|^2 f(\bm{q})\,\mathrm{d}\bm{q}$. -/
theorem trace_conformationTensor {f : ConfigSpace → ℝ}
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume) :
    Matrix.trace (conformationTensor f) =
      ∫ q in (unitBall : Set ConfigSpace), ‖q‖ ^ 2 * f q := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, conformationTensor_apply]
  rw [← integral_finsetSum _ fun i _ ↦ integrableOn_coord_mul_coord_mul hf_int i i]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Nonnegativity of $\mathrm{tr}(\bm{C}[f])$ for any nonnegative integrable PDF `f`. -/
theorem trace_conformationTensor_nonneg {f : ConfigSpace → ℝ}
    (hf_nn : ∀ q ∈ unitBall, 0 ≤ f q)
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume) :
    0 ≤ Matrix.trace (conformationTensor f) := by
  rw [trace_conformationTensor hf_int]
  exact setIntegral_nonneg unitBall.isOpen.measurableSet fun q hq ↦
    mul_nonneg (sq_nonneg _) (hf_nn q hq)

/-- Strict upper bound $\mathrm{tr}(\bm{C}[f]) < 1$ for any probability density `f` on
`unitBall`. -/
theorem trace_conformationTensor_lt_one {f : ConfigSpace → ℝ}
    (hf_nn : ∀ q ∈ unitBall, 0 ≤ f q)
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume)
    (hf_one : ∫ q in (unitBall : Set ConfigSpace), f q = 1) :
    Matrix.trace (conformationTensor f) < 1 := by
  rw [trace_conformationTensor hf_int]
  have hnorm_int : IntegrableOn (fun q : ConfigSpace ↦ ‖q‖ ^ 2 * f q)
      (unitBall : Set ConfigSpace) volume := by
    refine hf_int.norm.mono' ?_ ?_
    · exact ((continuous_norm.pow 2).aestronglyMeasurable).mul hf_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hq1 : ‖q‖ ^ 2 ≤ 1 := by nlinarith [mem_unitBall_iff.mp hq, norm_nonneg q]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      calc ‖q‖ ^ 2 * |f q| ≤ 1 * |f q| := by gcongr
        _ = |f q| := one_mul _
  have hdiff_int : IntegrableOn (fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) * f q)
      (unitBall : Set ConfigSpace) volume := by
    have heq : (fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) * f q) =
        fun q ↦ f q - ‖q‖ ^ 2 * f q := by ext q; ring
    rw [heq]
    exact hf_int.sub hnorm_int
  have hdiff_nn : 0 ≤ ∫ q in (unitBall : Set ConfigSpace), (1 - ‖q‖ ^ 2) * f q :=
    setIntegral_nonneg unitBall.isOpen.measurableSet fun q hq ↦
      mul_nonneg (one_sub_norm_sq_pos hq).le (hf_nn q hq)
  have hdiff_ne : ∫ q in (unitBall : Set ConfigSpace), (1 - ‖q‖ ^ 2) * f q ≠ 0 := by
    intro h0
    have hae : (fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) * f q) =ᵐ[volume.restrict unitBall] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hdiff_int).mp h0
      filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      exact mul_nonneg (one_sub_norm_sq_pos hq).le (hf_nn q hq)
    have hf0 : f =ᵐ[volume.restrict unitBall] 0 := by
      filter_upwards [hae, ae_restrict_mem unitBall.isOpen.measurableSet] with q hq0 hqm
      exact (mul_eq_zero.mp hq0).resolve_left (one_sub_norm_sq_pos hqm).ne'
    have hzero : ∫ q in (unitBall : Set ConfigSpace), f q = 0 := by
      rw [integral_congr_ae hf0]; exact integral_zero _ _
    linarith
  have hdiff_eq :
      ∫ q in (unitBall : Set ConfigSpace), (1 - ‖q‖ ^ 2) * f q =
        1 - ∫ q in (unitBall : Set ConfigSpace), ‖q‖ ^ 2 * f q := by
    have heq : (fun q : ConfigSpace ↦ (1 - ‖q‖ ^ 2) * f q) =
        fun q ↦ f q - ‖q‖ ^ 2 * f q := by ext q; ring
    rw [heq, integral_sub hf_int hnorm_int, hf_one]
  linarith [lt_of_le_of_ne hdiff_nn hdiff_ne.symm]

/-- Physical upper bound $\mathrm{tr}(\bm{C}[f]) \le 1$ for any probability density `f` on
`unitBall`. -/
theorem trace_conformationTensor_le_one {f : ConfigSpace → ℝ}
    (hf_nn : ∀ q ∈ unitBall, 0 ≤ f q)
    (hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume)
    (hf_one : ∫ q in (unitBall : Set ConfigSpace), f q = 1) :
    Matrix.trace (conformationTensor f) ≤ 1 :=
  (trace_conformationTensor_lt_one hf_nn hf_int hf_one).le

/-- Directional derivative support is contained in the support of the original function. -/
private theorem tsupport_fderiv_apply_subset (h : ConfigSpace → ℝ) (v : ConfigSpace) :
    tsupport (fun q ↦ fderiv ℝ h q v) ⊆ tsupport h := by
  have hsub : Function.support (fun q ↦ fderiv ℝ h q v) ⊆ Function.support (fderiv ℝ h) :=
    fun q hq h0 ↦ hq (by simp [h0])
  exact (closure_mono hsub).trans (tsupport_fderiv_subset ℝ)

/-- Directional derivative of a compactly supported function has compact support. -/
private theorem hasCompactSupport_fderiv_apply {h : ConfigSpace → ℝ} (hh : HasCompactSupport h)
    (v : ConfigSpace) : HasCompactSupport (fun q ↦ fderiv ℝ h q v) :=
  HasCompactSupport.of_support_subset_isCompact hh
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset h v))

/-- Coordinate projection on `ConfigSpace` as a continuous linear map. -/
private abbrev coordProj (i : Fin 3) : ConfigSpace →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- Coordinate product `x ↦ x i * x j` is `C^1` on `ConfigSpace`. -/
private theorem contDiff_coord_mul (i j : Fin 3) :
    ContDiff ℝ 1 (fun x : ConfigSpace ↦ x i * x j) :=
  (coordProj i).contDiff.mul (coordProj j).contDiff

/-- Integration by parts on `unitBall` for a `C^1` function `g` and a compactly supported `C^1`
function `h` with `tsupport h ⊆ unitBall`. -/
private theorem setIntegral_fderiv_single_mul_eq_neg {g h : ConfigSpace → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ (unitBall : Set ConfigSpace)) (k : Fin 3) :
    ∫ q in (unitBall : Set ConfigSpace), g q * fderiv ℝ h q (EuclideanSpace.single k 1) =
      -∫ q in (unitBall : Set ConfigSpace), fderiv ℝ g q (EuclideanSpace.single k 1) * h q := by
  let u : ConfigSpace → ℝ := fun q ↦ g q * h q
  have hzero : ∫ q, fderiv ℝ u q (EuclideanSpace.single k 1) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg.mul hh) hh_supp.mul_left
      (EuclideanSpace.single k 1)
  have hprod : ∀ q, fderiv ℝ u q (EuclideanSpace.single k 1) =
      fderiv ℝ g q (EuclideanSpace.single k 1) * h q +
        g q * fderiv ℝ h q (EuclideanSpace.single k 1) := by
    intro q
    have hfd := ((hg.differentiable one_ne_zero q).hasFDerivAt.fun_mul
      (hh.differentiable one_ne_zero q).hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun hfd (EuclideanSpace.single k 1)
    simpa [u, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc, add_comm] using h1
  have htsupp_fh : tsupport (fun q ↦ fderiv ℝ h q (EuclideanSpace.single k 1)) ⊆ unitBall :=
    (tsupport_fderiv_apply_subset h _).trans hh_sub
  have hsupp_fh : HasCompactSupport (fun q ↦ fderiv ℝ h q (EuclideanSpace.single k 1)) :=
    hasCompactSupport_fderiv_apply hh_supp _
  have h1_int : Integrable (fun q ↦ fderiv ℝ g q (EuclideanSpace.single k 1) * h q) volume :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hh.continuous).integrable_of_hasCompactSupport hh_supp.mul_left
  have h2_int : Integrable (fun q ↦ g q * fderiv ℝ h q (EuclideanSpace.single k 1)) volume :=
    (hg.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hsupp_fh.mul_left
  have hsum :
      (∫ q, fderiv ℝ g q (EuclideanSpace.single k 1) * h q) +
        (∫ q, g q * fderiv ℝ h q (EuclideanSpace.single k 1)) = 0 := by
    rw [← integral_add h1_int h2_int]
    simpa [hprod] using hzero
  have hset1 :
      ∫ q in (unitBall : Set ConfigSpace), fderiv ℝ g q (EuclideanSpace.single k 1) * h q =
        ∫ q, fderiv ℝ g q (EuclideanSpace.single k 1) * h q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hq (hh_sub hm))]
  have hset2 :
      ∫ q in (unitBall : Set ConfigSpace), g q * fderiv ℝ h q (EuclideanSpace.single k 1) =
        ∫ q, g q * fderiv ℝ h q (EuclideanSpace.single k 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hq (htsupp_fh hm))]
  rw [hset1, hset2]
  linarith

/-- Partial derivative of `q ↦ q i * q j` along `e_k`. -/
private theorem fderiv_coord_mul_single (i j k : Fin 3) (q : ConfigSpace) :
    fderiv ℝ (fun x : ConfigSpace ↦ x i * x j) q (EuclideanSpace.single k 1) =
      (if k = i then q j else 0) + (if k = j then q i else 0) := by
  have hfd := (((coordProj i).hasFDerivAt (x := q)).fun_mul
    ((coordProj j).hasFDerivAt (x := q))).fderiv
  have h1 := DFunLike.congr_fun hfd (EuclideanSpace.single k 1)
  simp only [add_apply, coordProj, EuclideanSpace.coe_proj] at h1
  rw [h1]
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj, eq_comm] <;> ring

/-- Smoothness of the coordinate-derivative weight `(if k = i then x j else 0) + (if k = j then x i
else 0)`. -/
private theorem contDiff_coord_ite (i j k : Fin 3) :
    ContDiff ℝ 1 (fun x : ConfigSpace ↦
      (if k = i then x j else 0) + (if k = j then x i else 0)) := by
  have hc1 : ContDiff ℝ 1 (fun x : ConfigSpace ↦ if k = i then x j else 0) :=
    if h : k = i then by simpa [h] using (coordProj j).contDiff
    else by simpa [h] using contDiff_const
  have hc2 : ContDiff ℝ 1 (fun x : ConfigSpace ↦ if k = j then x i else 0) :=
    if h : k = j then by simpa [h] using (coordProj i).contDiff
    else by simpa [h] using contDiff_const
  exact hc1.add hc2

/-- Exact convection moment identity (Section 5.1, line 393):
$\int_\Omega q_i q_j (-\nabla_{\bm{q}} \cdot (\bm{K}\bm{q} f))\,\mathrm{d}\bm{q} =
(\bm{K}\bm{C}[f] + \bm{C}[f]\bm{K}^\top)_{ij}$. -/
theorem moment_convection_term (K : Matrix (Fin 3) (Fin 3) ℝ) {f : ConfigSpace → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ (unitBall : Set ConfigSpace)) (i j : Fin 3) :
    ∫ q in (unitBall : Set ConfigSpace),
        q i * q j *
          (-(∑ k : Fin 3,
            fderiv ℝ (fun x : ConfigSpace ↦ matMulConfig K x k * f x) q
              (EuclideanSpace.single k 1))) =
      (K * conformationTensor f + conformationTensor f * Kᵀ) i j := by
  have hcd_q := contDiff_coord_mul i j
  have hcd_h : ∀ k : Fin 3, ContDiff ℝ 1 (fun x : ConfigSpace ↦ matMulConfig K x k * f x) := by
    intro k
    have hmul : (fun x : ConfigSpace ↦ matMulConfig K x k * f x) =
        fun x ↦ ((coordProj k).comp (matMulConfigCLM K)) x * f x := by
      ext x; simp [coordProj, matMulConfig_apply]
    rw [hmul]
    exact ((coordProj k).comp (matMulConfigCLM K)).contDiff.mul hf
  have hsupp_h : ∀ k : Fin 3,
      HasCompactSupport (fun x : ConfigSpace ↦ matMulConfig K x k * f x) :=
    fun _ ↦ hf_supp.mul_left
  have hsub_h : ∀ k : Fin 3,
      tsupport (fun x : ConfigSpace ↦ matMulConfig K x k * f x) ⊆ unitBall :=
    fun _ ↦ (tsupport_mul_subset_right (f := fun x ↦ matMulConfig K x _) (g := f)).trans hf_sub
  have hint_k : ∀ k : Fin 3,
      IntegrableOn
        (fun q : ConfigSpace ↦
          q i * q j * fderiv ℝ (fun x ↦ matMulConfig K x k * f x) q (EuclideanSpace.single k 1))
        (unitBall : Set ConfigSpace) volume := fun k ↦
    (hcd_q.continuous.mul (((hcd_h k).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hsupp_h k) _).mul_left |>.integrableOn
  have hrew : (fun q : ConfigSpace ↦ q i * q j * (-(∑ k : Fin 3,
        fderiv ℝ (fun x ↦ matMulConfig K x k * f x) q (EuclideanSpace.single k 1)))) =
      fun q ↦ -(∑ k : Fin 3,
        q i * q j * fderiv ℝ (fun x ↦ matMulConfig K x k * f x) q (EuclideanSpace.single k 1)) := by
    ext q; rw [mul_neg, Finset.mul_sum]
  rw [hrew, integral_neg, integral_finsetSum _ fun k _ ↦ hint_k k, ← Finset.sum_neg_distrib]
  have hterm : ∀ k : Fin 3,
      -(∫ q in (unitBall : Set ConfigSpace),
          q i * q j * fderiv ℝ (fun x ↦ matMulConfig K x k * f x) q (EuclideanSpace.single k 1)) =
        ∫ q in (unitBall : Set ConfigSpace),
          ((if k = i then q j else 0) + (if k = j then q i else 0)) *
            (matMulConfig K q k * f q) := by
    intro k
    rw [setIntegral_fderiv_single_mul_eq_neg hcd_q (hcd_h k) (hsupp_h k) (hsub_h k) k, neg_neg]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
    rw [fderiv_coord_mul_single]
  simp_rw [hterm]
  have hf_int : IntegrableOn f (unitBall : Set ConfigSpace) volume :=
    (hf.continuous.integrable_of_hasCompactSupport hf_supp).integrableOn
  have hterm_int : ∀ k : Fin 3,
      IntegrableOn (fun q : ConfigSpace ↦
        ((if k = i then q j else 0) + (if k = j then q i else 0)) *
          (matMulConfig K q k * f q)) (unitBall : Set ConfigSpace) volume := fun k ↦
    (((contDiff_coord_ite i j k).continuous.mul
      (hcd_h k).continuous).integrable_of_hasCompactSupport ((hsupp_h k).mul_left)).integrableOn
  rw [← integral_finsetSum _ fun k _ ↦ hterm_int k]
  have hcollapse :
      (fun q : ConfigSpace ↦ ∑ k : Fin 3,
          ((if k = i then q j else 0) + (if k = j then q i else 0)) *
            (matMulConfig K q k * f q)) =
      fun q ↦ (∑ m : Fin 3, K i m * (q m * q j * f q)) +
          (∑ m : Fin 3, (q i * q m * f q) * K j m) := by
    ext q
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simp only [matMulConfig_coord, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;> ring
  rw [hcollapse,
    integral_add
      (integrable_finsetSum _ fun m _ ↦ (integrableOn_coord_mul_coord_mul hf_int m j).const_mul _)
      (integrable_finsetSum _ fun m _ ↦ (integrableOn_coord_mul_coord_mul hf_int i m).mul_const _),
    integral_finsetSum _ fun m _ ↦ (integrableOn_coord_mul_coord_mul hf_int m j).const_mul _,
    integral_finsetSum _ fun m _ ↦ (integrableOn_coord_mul_coord_mul hf_int i m).mul_const _]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, conformationTensor_apply,
    integral_const_mul, integral_mul_const]

/-- Exact diffusion moment identity (Section 5.1, line 394):
$\frac{1}{\mathrm{De}} \int_\Omega q_i q_j (\Delta_{\bm{q}} f)\,\mathrm{d}\bm{q} =
\frac{2}{\mathrm{De}} I_{ij}$ for a normalized compactly supported $C^2$ PDF $f$. -/
theorem moment_diffusion_term (De : ℝ) {f : ConfigSpace → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ (unitBall : Set ConfigSpace))
    (hf_one : ∫ q in (unitBall : Set ConfigSpace), f q = 1) (i j : Fin 3) :
    (1 / De) *
        ∫ q in (unitBall : Set ConfigSpace),
          q i * q j *
            (∑ k : Fin 3,
              fderiv ℝ (fun x : ConfigSpace ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) q
                (EuclideanSpace.single k 1)) =
      (2 / De) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hcd_q := contDiff_coord_mul i j
  have hcd_df : ∀ k : Fin 3,
      ContDiff ℝ 1 (fun x : ConfigSpace ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) :=
    fun _ ↦ (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hsupp_df : ∀ k : Fin 3,
      HasCompactSupport (fun x : ConfigSpace ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) :=
    fun _ ↦ hasCompactSupport_fderiv_apply hf_supp _
  have hsub_df : ∀ k : Fin 3,
      tsupport (fun x : ConfigSpace ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) ⊆ unitBall :=
    fun _ ↦ (tsupport_fderiv_apply_subset f _).trans hf_sub
  have hint_k : ∀ k : Fin 3,
      IntegrableOn
        (fun q : ConfigSpace ↦ q i * q j *
          fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) q
            (EuclideanSpace.single k 1))
        (unitBall : Set ConfigSpace) volume := fun k ↦
    (hcd_q.continuous.mul (((hcd_df k).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hsupp_df k) _).mul_left |>.integrableOn
  have hrew : (fun q : ConfigSpace ↦ q i * q j * ∑ k : Fin 3,
        fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) q
          (EuclideanSpace.single k 1)) =
      fun q ↦ ∑ k : Fin 3, q i * q j *
        fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) q
          (EuclideanSpace.single k 1) := by ext q; rw [Finset.mul_sum]
  rw [hrew, integral_finsetSum _ fun k _ ↦ hint_k k]
  have hterm : ∀ k : Fin 3,
      ∫ q in (unitBall : Set ConfigSpace), q i * q j *
          fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) q
            (EuclideanSpace.single k 1) =
        ((if k = i ∧ k = j then (1 : ℝ) else 0) + (if k = j ∧ k = i then 1 else 0)) := by
    intro k
    rw [setIntegral_fderiv_single_mul_eq_neg hcd_q (hcd_df k) (hsupp_df k) (hsub_df k) k]
    let g1 : ConfigSpace → ℝ := fun x ↦ (if k = i then x j else 0) + (if k = j then x i else 0)
    have hcongr1 :
        ∫ q in (unitBall : Set ConfigSpace),
            fderiv ℝ (fun x : ConfigSpace ↦ x i * x j) q (EuclideanSpace.single k 1) *
              fderiv ℝ f q (EuclideanSpace.single k 1) =
          ∫ q in (unitBall : Set ConfigSpace), g1 q * fderiv ℝ f q (EuclideanSpace.single k 1) :=
      setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ by
        rw [fderiv_coord_mul_single]
    rw [hcongr1, setIntegral_fderiv_single_mul_eq_neg (contDiff_coord_ite i j k)
      (hf.of_le (by norm_num)) hf_supp hf_sub k, neg_neg]
    have hfd_g1 : ∀ q, fderiv ℝ g1 q (EuclideanSpace.single k 1) =
        (if k = i ∧ k = j then (1 : ℝ) else 0) + (if k = j ∧ k = i then 1 else 0) := by
      intro q
      have h1 : HasFDerivAt (fun x : ConfigSpace ↦ if k = i then x j else 0)
          (if k = i then coordProj j else 0) q := by
        split_ifs
        · exact (coordProj j).hasFDerivAt
        · exact hasFDerivAt_const 0 q
      have h2 : HasFDerivAt (fun x : ConfigSpace ↦ if k = j then x i else 0)
          (if k = j then coordProj i else 0) q := by
        split_ifs
        · exact (coordProj i).hasFDerivAt
        · exact hasFDerivAt_const 0 q
      rw [DFunLike.congr_fun (h1.fun_add h2).fderiv (EuclideanSpace.single k 1)]
      by_cases hi : k = i
      · subst hi; by_cases hj : k = j
        · subst hj; simp [coordProj]
        · simp [hj, Ne.symm hj, coordProj]
      · by_cases hj : k = j
        · subst hj; simp [hi, Ne.symm hi, coordProj]
        · simp [hi, hj]
    have hcongr2 :
        ∫ q in (unitBall : Set ConfigSpace), fderiv ℝ g1 q (EuclideanSpace.single k 1) * f q =
          ((if k = i ∧ k = j then (1 : ℝ) else 0) + (if k = j ∧ k = i then 1 else 0)) *
            ∫ q in (unitBall : Set ConfigSpace), f q := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ by rw [hfd_g1]
    rw [hcongr2, hf_one, mul_one]
  simp_rw [hterm]
  have hsum :
      (∑ k : Fin 3,
        ((if k = i ∧ k = j then (1 : ℝ) else 0) + (if k = j ∧ k = i then 1 else 0))) =
      2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    by_cases hij : i = j
    · subst hij
      simp only [and_self, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.one_apply_eq]
      norm_num
    · have hne : ∀ k : Fin 3, ¬(k = i ∧ k = j) ∧ ¬(k = j ∧ k = i) := fun k ↦
        ⟨fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2), fun ⟨h1, h2⟩ ↦ hij (h2.symm.trans h1)⟩
      simp [hij, hne]
  rw [hsum]
  ring

/-- Exact spring-force moment identity (Section 5.1, line 395):
$\frac{b}{\mathrm{De}} \int_\Omega q_i q_j \nabla_{\bm{q}}\cdot
\left(f\frac{\bm{q}}{1-|\bm{q}|^2}\right)\,\mathrm{d}\bm{q} =
-\frac{2b}{\mathrm{De}} \int_\Omega \frac{q_i q_j}{1-|\bm{q}|^2} f(\bm{q})\,\mathrm{d}\bm{q}$. -/
theorem moment_spring_term (b De : ℝ) {f : ConfigSpace → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ (unitBall : Set ConfigSpace)) (i j : Fin 3) :
    (b / De) *
        ∫ q in (unitBall : Set ConfigSpace),
          q i * q j *
            (∑ k : Fin 3,
              fderiv ℝ (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) q
                (EuclideanSpace.single k 1)) =
      -(2 * b / De) *
        ∫ q in (unitBall : Set ConfigSpace), (q i * q j / (1 - ‖q‖ ^ 2)) * f q := by
  have hcd_q := contDiff_coord_mul i j
  have hcd_h : ∀ k : Fin 3,
      ContDiff ℝ 1 (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ (unitBall : Set ConfigSpace)
    · have hden : ContDiffAt ℝ 1 (fun x : ConfigSpace ↦ 1 - ‖x‖ ^ 2) q :=
        contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
      exact (hf.contDiffAt.mul (coordProj k).contDiff.contDiffAt).div hden
        (one_sub_norm_sq_pos hq).ne'
    · have hnot : q ∉ tsupport f := fun hm ↦ hq (hf_sub hm)
      have hzero : (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) =ᶠ[𝓝 q] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have htsupp_h : ∀ k : Fin 3,
      tsupport (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) ⊆ tsupport f :=
    fun _ ↦ closure_mono fun _ hx hf0 ↦ hx (by simp [hf0])
  have hsupp_h : ∀ k : Fin 3,
      HasCompactSupport (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) :=
    fun _ ↦ hf_supp.mono fun _ hx hf0 ↦ hx (by simp [hf0])
  have hsub_h : ∀ k : Fin 3,
      tsupport (fun x : ConfigSpace ↦ f x * x k / (1 - ‖x‖ ^ 2)) ⊆ unitBall :=
    fun k ↦ (htsupp_h k).trans hf_sub
  have hint_k : ∀ k : Fin 3,
      IntegrableOn (fun q : ConfigSpace ↦ q i * q j *
          fderiv ℝ (fun x ↦ f x * x k / (1 - ‖x‖ ^ 2)) q (EuclideanSpace.single k 1))
        (unitBall : Set ConfigSpace) volume := fun k ↦
    (hcd_q.continuous.mul (((hcd_h k).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hsupp_h k) _).mul_left |>.integrableOn
  have hrew : (fun q : ConfigSpace ↦ q i * q j * ∑ k : Fin 3,
        fderiv ℝ (fun x ↦ f x * x k / (1 - ‖x‖ ^ 2)) q (EuclideanSpace.single k 1)) =
      fun q ↦ ∑ k : Fin 3, q i * q j *
        fderiv ℝ (fun x ↦ f x * x k / (1 - ‖x‖ ^ 2)) q (EuclideanSpace.single k 1) := by
    ext q; rw [Finset.mul_sum]
  rw [hrew, integral_finsetSum _ fun k _ ↦ hint_k k]
  have hterm : ∀ k : Fin 3,
      ∫ q in (unitBall : Set ConfigSpace), q i * q j *
          fderiv ℝ (fun x ↦ f x * x k / (1 - ‖x‖ ^ 2)) q (EuclideanSpace.single k 1) =
        -∫ q in (unitBall : Set ConfigSpace),
          ((if k = i then q j else 0) + (if k = j then q i else 0)) *
            (f q * q k / (1 - ‖q‖ ^ 2)) := by
    intro k
    rw [setIntegral_fderiv_single_mul_eq_neg hcd_q (hcd_h k) (hsupp_h k) (hsub_h k) k]
    congr 1
    exact setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ by
      rw [fderiv_coord_mul_single]
  simp_rw [hterm, Finset.sum_neg_distrib]
  have hint_t : ∀ k : Fin 3,
      IntegrableOn (fun q : ConfigSpace ↦
          ((if k = i then q j else 0) + (if k = j then q i else 0)) *
            (f q * q k / (1 - ‖q‖ ^ 2)))
        (unitBall : Set ConfigSpace) volume := fun k ↦
    (((contDiff_coord_ite i j k).continuous.mul
      (hcd_h k).continuous).integrable_of_hasCompactSupport ((hsupp_h k).mul_left)).integrableOn
  rw [← integral_finsetSum _ fun k _ ↦ hint_t k]
  have hcollapse :
      ∫ q in (unitBall : Set ConfigSpace), ∑ k : Fin 3,
          ((if k = i then q j else 0) + (if k = j then q i else 0)) *
            (f q * q k / (1 - ‖q‖ ^ 2)) =
        2 * ∫ q in (unitBall : Set ConfigSpace), (q i * q j / (1 - ‖q‖ ^ 2)) * f q := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hcollapse]
  ring

/-- Geometric series expansion of the nonlinear spring integrand (Section 5.1, line 401):
$\frac{q_i q_j}{1 - |\bm{q}|^2} = \sum_{k=0}^\infty q_i q_j |\bm{q}|^{2k}$ on `unitBall`. -/
theorem hasSum_moment_spring_geom {q : ConfigSpace} (hq : q ∈ unitBall) (i j : Fin 3) :
    HasSum (fun k : ℕ ↦ q i * q j * (‖q‖ ^ 2) ^ k) (q i * q j / (1 - ‖q‖ ^ 2)) := by
  have hlt : ‖q‖ ^ 2 < 1 := by nlinarith [mem_unitBall_iff.mp hq, norm_nonneg q]
  simpa [div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one (sq_nonneg ‖q‖) hlt).mul_left (q i * q j)

/-! ### 3. FENE-P Small-Trace Asymptotic Expansion (Section 5.2, Eq. 418) -/

/-- Exact algebraic remainder for the Peterlin factor:
$\frac{1}{1 - t} - (1 + t) = \frac{t^2}{1 - t}$ for $t \ne 1$. -/
theorem inv_one_sub_sub_linear {t : ℝ} (ht : t ≠ 1) :
    1 / (1 - t) - (1 + t) = t ^ 2 / (1 - t) := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hne]
  ring

/-- Asymptotic expansion (eq. 418):
$\frac{1}{1 - t} = 1 + t + O(t^2)$ as $t \to 0$. -/
theorem isBigO_feneP_expansion :
    (fun t : ℝ ↦ 1 / (1 - t) - (1 + t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have hlt : t < 1 / 2 := (abs_lt.mp ht).2
  have hpos : (1 / 2 : ℝ) < 1 - t := by linarith
  have hne : t ≠ 1 := by linarith
  rw [inv_one_sub_sub_linear hne, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (by linarith : 0 < 1 - t)]
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  nlinarith [abs_nonneg (t ^ 2)]

/-! ### 4. FENE-QE Quasi-Equilibrium Model, Closure Identity, and Symmetries (Section 5.3) -/

/-- Unnormalized FENE-QE density $(1 - |\bm{q}|^2)^{b/2}\exp(\bm{\lambda}:\bm{q}\bm{q})$
from eq. (430). -/
def fQEUnnorm (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) : ℝ :=
  feneWeight (b / 2) q * Real.exp (tensorContract Λ q)

/-- Defining formula for `fQEUnnorm`. -/
theorem fQEUnnorm_def (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) :
    fQEUnnorm b Λ q = feneWeight (b / 2) q * Real.exp (tensorContract Λ q) := by
  rfl

/-- Partition function $Z(\bm{\lambda}) = \int_\Omega (1 - |\bm{q}|^2)^{b/2}
\exp(\bm{\lambda}:\bm{q}\bm{q})\,\mathrm{d}\bm{q}$ from eq. (430). -/
def fQEPartition (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ q in (unitBall : Set ConfigSpace), fQEUnnorm b Λ q

/-- Defining formula for `fQEPartition`. -/
theorem fQEPartition_def (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    fQEPartition b Λ = ∫ q in (unitBall : Set ConfigSpace), fQEUnnorm b Λ q := by
  rfl

/-- Normalized FENE-QE probability density $f_{\mathrm{QE}}(\bm{q}) = Z(\bm{\lambda})^{-1}
(1 - |\bm{q}|^2)^{b/2}\exp(\bm{\lambda}:\bm{q}\bm{q})$ from eq. (430). -/
def fQE (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) : ℝ :=
  (fQEPartition b Λ)⁻¹ * fQEUnnorm b Λ q

/-- Defining formula for `fQE`. -/
theorem fQE_def (b : ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ) (q : ConfigSpace) :
    fQE b Λ q = (fQEPartition b Λ)⁻¹ * fQEUnnorm b Λ q := by
  rfl

/-- Uniform bound on `|tensorContract Λ q|` on `unitBall`. -/
private theorem abs_tensorContract_le (Λ : Matrix (Fin 3) (Fin 3) ℝ) {q : ConfigSpace}
    (hq : q ∈ unitBall) : |tensorContract Λ q| ≤ ‖matMulConfigCLM Λ‖ := by
  rw [tensorContract_def]
  calc |⟪q, matMulConfig Λ q⟫_ℝ| ≤ ‖q‖ * ‖matMulConfig Λ q‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖matMulConfigCLM Λ‖ :=
      mul_le_mul (mem_unitBall_iff.mp hq).le (norm_matMulConfig_le_opNorm Λ hq)
        (norm_nonneg _) zero_le_one
    _ = ‖matMulConfigCLM Λ‖ := one_mul _

/-- Continuity of `tensorContract Λ` on `ConfigSpace`. -/
private theorem continuous_tensorContract (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (tensorContract Λ) := by
  have heq : tensorContract Λ = fun q ↦ ⟪q, matMulConfigCLM Λ q⟫_ℝ := by
    ext q; rw [tensorContract_def, matMulConfig_apply]
  rw [heq]
  exact continuous_id.inner (matMulConfigCLM Λ).continuous

/-- Integrability of `feneWeight s * Real.exp (tensorContract Λ ·)` on `unitBall` for `s > -1`. -/
private theorem integrableOn_feneWeight_mul_exp {s : ℝ} (hs : -1 < s)
    (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    IntegrableOn (fun q : ConfigSpace ↦ feneWeight s q * Real.exp (tensorContract Λ q))
      (unitBall : Set ConfigSpace) volume := by
  refine ((integrableOn_feneWeight_unitBall hs).const_mul
    (Real.exp ‖matMulConfigCLM Λ‖)).mono' ?_ ?_
  · exact (measurable_feneWeight s).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_tensorContract Λ)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
    have hexp : Real.exp (tensorContract Λ q) ≤ Real.exp ‖matMulConfigCLM Λ‖ :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_tensorContract_le Λ hq))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (feneWeight_nonneg hq),
      abs_of_pos (Real.exp_pos _)]
    calc feneWeight s q * Real.exp (tensorContract Λ q)
        ≤ feneWeight s q * Real.exp ‖matMulConfigCLM Λ‖ :=
          mul_le_mul_of_nonneg_left hexp (feneWeight_nonneg hq)
      _ = Real.exp ‖matMulConfigCLM Λ‖ * feneWeight s q := mul_comm _ _

/-- `fQEUnnorm b Λ` is integrable on `unitBall` for `0 < b`. -/
theorem integrableOn_fQEUnnorm {b : ℝ} (hb : 0 < b) (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    IntegrableOn (fQEUnnorm b Λ) (unitBall : Set ConfigSpace) volume := by
  have heq : fQEUnnorm b Λ = fun q ↦ feneWeight (b / 2) q * Real.exp (tensorContract Λ q) := by
    ext q; exact fQEUnnorm_def b Λ q
  rw [heq]
  exact integrableOn_feneWeight_mul_exp (s := b / 2) (by linarith) Λ

/-- The FENE-QE partition function is strictly positive for $b > 0$. -/
theorem fQEPartition_pos {b : ℝ} (hb : 0 < b) (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    0 < fQEPartition b Λ := by
  rw [fQEPartition_def]
  have hlow : ∀ q ∈ (unitBall : Set ConfigSpace),
      Real.exp (-‖matMulConfigCLM Λ‖) * feneWeight (b / 2) q ≤ fQEUnnorm b Λ q := by
    intro q hq
    rw [fQEUnnorm_def, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (feneWeight_nonneg hq)
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_tensorContract_le Λ hq))
  have hint_low :
      IntegrableOn (fun q ↦ Real.exp (-‖matMulConfigCLM Λ‖) * feneWeight (b / 2) q)
        (unitBall : Set ConfigSpace) volume :=
    (integrableOn_feneWeight_unitBall (by linarith)).const_mul _
  have hle := setIntegral_mono_on hint_low (integrableOn_fQEUnnorm hb Λ)
    unitBall.isOpen.measurableSet hlow
  have hpos : 0 < ∫ q in (unitBall : Set ConfigSpace),
      Real.exp (-‖matMulConfigCLM Λ‖) * feneWeight (b / 2) q := by
    rw [integral_const_mul, integral_feneWeight_unitBall (by linarith)]
    exact mul_pos (Real.exp_pos _) (div_pos
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
  exact hpos.trans_le hle

/-- The normalized FENE-QE density `fQE b Λ` integrates to `1` on `unitBall` for $b > 0$. -/
theorem integral_fQE_eq_one {b : ℝ} (hb : 0 < b) (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ q in (unitBall : Set ConfigSpace), fQE b Λ q = 1 := by
  have heq : fQE b Λ = fun q ↦ (fQEPartition b Λ)⁻¹ * fQEUnnorm b Λ q := by
    ext q; exact fQE_def b Λ q
  rw [heq, integral_const_mul, ← fQEPartition_def, inv_mul_cancel₀ (fQEPartition_pos hb Λ).ne']

/-- Embedding a 1D slice along coordinate `j` with transverse coordinates `y : Fin 2 → ℝ`. -/
private def sliceConfig (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) : ConfigSpace :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (j.insertNth t y)

/-- Norm squared of `sliceConfig j y t` equals `t ^ 2 + ∑ m, (y m) ^ 2`. -/
private theorem norm_sq_sliceConfig (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    ‖sliceConfig j y t‖ ^ 2 = t ^ 2 + ∑ m : Fin 2, (y m) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [sliceConfig, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succAbove _ j]
  simp

/-- Derivative of a coordinate `i` of `sliceConfig j y t` with respect to `t`. -/
private theorem hasDerivAt_sliceConfig_coord (j i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sliceConfig j y s i) (if i = j then 1 else 0) t := by
  by_cases hij : i = j
  · subst hij
    simpa [sliceConfig] using hasDerivAt_id' t
  · have hconst : (fun s : ℝ ↦ sliceConfig j y s i) = fun _ ↦ sliceConfig j y 0 i := by
      ext s
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [sliceConfig]
    rw [hconst, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    exact hasDerivAt_const t _

/-- Derivative of `tensorContract Λ (sliceConfig j y t)` for symmetric `Λ`. -/
private theorem hasDerivAt_tensorContract_slice {Λ : Matrix (Fin 3) (Fin 3) ℝ} (hΛ : Λᵀ = Λ)
    (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tensorContract Λ (sliceConfig j y s))
      (2 * ∑ k : Fin 3, sliceConfig j y t k * Λ k j) t := by
  have heq : (fun s : ℝ ↦ tensorContract Λ (sliceConfig j y s)) =
      fun s ↦ ∑ p : Fin 3, ∑ r : Fin 3, Λ p r * sliceConfig j y s p * sliceConfig j y s r := by
    ext s; exact tensorContract_eq_sum Λ (sliceConfig j y s)
  rw [heq]
  have hd : HasDerivAt
      (fun s : ℝ ↦ ∑ p : Fin 3, ∑ r : Fin 3, Λ p r * sliceConfig j y s p * sliceConfig j y s r)
      (∑ p : Fin 3, ∑ r : Fin 3,
        ((Λ p r * (if p = j then 1 else 0)) * sliceConfig j y t r +
          (Λ p r * sliceConfig j y t p) * (if r = j then 1 else 0))) t := by
    refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun r _ ↦ ?_
    exact ((hasDerivAt_sliceConfig_coord j p y t).const_mul (Λ p r)).mul
      (hasDerivAt_sliceConfig_coord j r y t)
  convert hd using 1
  simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hswap : (∑ p : Fin 3, ∑ r : Fin 3, if p = j then Λ p r * sliceConfig j y t r else 0) =
      ∑ r : Fin 3, Λ j r * sliceConfig j y t r := by
    rw [Finset.sum_comm]; simp
  rw [hswap]
  have hsymm : ∀ k : Fin 3, Λ j k = Λ k j := fun k ↦ by
    have := congr_fun (congr_fun hΛ k) j
    simpa [Matrix.transpose_apply] using this
  calc 2 * ∑ k : Fin 3, sliceConfig j y t k * Λ k j
      = ∑ k : Fin 3, (Λ j k * sliceConfig j y t k + Λ k j * sliceConfig j y t k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsymm k]; ring
    _ = (∑ r : Fin 3, Λ j r * sliceConfig j y t r) + ∑ p : Fin 3, Λ p j * sliceConfig j y t p :=
        Finset.sum_add_distrib

/-- 1D slice derivative for the FENE-QE closure identity (eq. 439). -/
private theorem hasDerivAt_slice_fQEUnnorm {b : ℝ} {Λ : Matrix (Fin 3) (Fin 3) ℝ} (hΛ : Λᵀ = Λ)
    (i j : Fin 3) (y : Fin 2 → ℝ) {t : ℝ} (ht : sliceConfig j y t ∈ unitBall) :
    HasDerivAt (fun s : ℝ ↦ sliceConfig j y s i * fQEUnnorm b Λ (sliceConfig j y s))
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
          sliceConfig j y t i * (b * sliceConfig j y t j / (1 - ‖sliceConfig j y t‖ ^ 2)) +
          2 * sliceConfig j y t i * (∑ k : Fin 3, sliceConfig j y t k * Λ k j)) *
        fQEUnnorm b Λ (sliceConfig j y t)) t := by
  have hpos : 0 < 1 - ‖sliceConfig j y t‖ ^ 2 := one_sub_norm_sq_pos ht
  have hw_eq : (fun s : ℝ ↦ 1 - ‖sliceConfig j y s‖ ^ 2) =
      fun s ↦ (1 - ∑ m : Fin 2, (y m) ^ 2) - s ^ 2 := by
    ext s; rw [norm_sq_sliceConfig]; ring
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - ‖sliceConfig j y s‖ ^ 2) (-(2 * t)) t := by
    rw [hw_eq]
    convert (hasDerivAt_const t (1 - ∑ m : Fin 2, (y m) ^ 2)).sub (hasDerivAt_pow 2 t) using 1
    simp
  have hw : HasDerivAt (fun s : ℝ ↦ feneWeight (b / 2) (sliceConfig j y s))
      ((b / 2) * (1 - ‖sliceConfig j y t‖ ^ 2) ^ (b / 2 - 1) * (-(2 * t))) t := by
    have h1 := hsub.rpow_const (p := b / 2) (Or.inl hpos.ne')
    convert h1 using 1
    · ext s; exact feneWeight_def _ _
    · ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (tensorContract Λ (sliceConfig j y s)))
      (Real.exp (tensorContract Λ (sliceConfig j y t)) *
        (2 * ∑ k : Fin 3, sliceConfig j y t k * Λ k j)) t :=
    (hasDerivAt_tensorContract_slice hΛ j y t).exp
  have hprod := (hasDerivAt_sliceConfig_coord j i y t).mul (hw.mul hexp)
  convert hprod using 1
  · ext s; exact congrArg (sliceConfig j y s i * ·) (fQEUnnorm_def b Λ (sliceConfig j y s))
  · have hqt : sliceConfig j y t j = t := by simp [sliceConfig]
    have hrpow : (1 - ‖sliceConfig j y t‖ ^ 2) ^ (b / 2 - 1) =
        feneWeight (b / 2) (sliceConfig j y t) / (1 - ‖sliceConfig j y t‖ ^ 2) := by
      rw [feneWeight_div_one_sub_norm_sq ht, feneWeight_def]
    simp only [Pi.mul_apply]
    rw [fQEUnnorm_def, hrpow, hqt, Matrix.one_apply]
    field_simp [hpos.ne']
    ring

/-- Key FENE-QE Closure Identity (Section 5.3, eq. 439) for $b > 0$ and symmetric $\bm{\lambda}$:
$$\int_\Omega q_i \frac{b q_j}{1 - |\bm{q}|^2} f_{\mathrm{QE}}(\bm{q})\,\mathrm{d}\bm{q} =
I_{ij} + 2 (\bm{C}[f_{\mathrm{QE}}] \cdot \bm{\lambda})_{ij}.$$ -/
theorem feneQE_closure_identity {b : ℝ} (hb : 0 < b) {Λ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΛ : Λᵀ = Λ) (i j : Fin 3) :
    ∫ q in (unitBall : Set ConfigSpace),
        q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQE b Λ q =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * (conformationTensor (fQE b Λ) * Λ) i j := by
  let g : ConfigSpace → ℝ := fun q ↦
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - q i * (b * q j / (1 - ‖q‖ ^ 2)) +
      2 * q i * (∑ k : Fin 3, q k * Λ k j)) * fQEUnnorm b Λ q
  have h2_unnorm : IntegrableOn
      (fun q : ConfigSpace ↦ q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQEUnnorm b Λ q)
      (unitBall : Set ConfigSpace) volume := by
    refine ((integrableOn_feneWeight_mul_exp (s := b / 2 - 1) (by linarith) Λ).const_mul |b|).mono'
      ?_ ?_
    · have hm1 : Measurable (fun q : ConfigSpace ↦ q i * (b * q j / (1 - ‖q‖ ^ 2))) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable.mul
          ((measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable).div
            (measurable_const.sub (continuous_norm.measurable.pow_const 2)))
      exact hm1.aestronglyMeasurable.mul (integrableOn_fQEUnnorm hb Λ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
      have hq1 : ‖q‖ ≤ 1 := (mem_unitBall_iff.mp hq).le
      have hi : |q i| ≤ 1 := (PiLp.norm_apply_le q i).trans hq1
      have hj : |q j| ≤ 1 := (PiLp.norm_apply_le q j).trans hq1
      have hrew : q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQEUnnorm b Λ q =
          b * q i * q j * (feneWeight (b / 2 - 1) q * Real.exp (tensorContract Λ q)) := by
        rw [fQEUnnorm_def, ← feneWeight_div_one_sub_norm_sq hq]; ring
      have hnn : 0 ≤ feneWeight (b / 2 - 1) q * Real.exp (tensorContract Λ q) :=
        mul_nonneg (feneWeight_nonneg hq) (Real.exp_pos _).le
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hnn]
      calc |b| * |q i| * |q j| * (feneWeight (b / 2 - 1) q * Real.exp (tensorContract Λ q))
          ≤ |b| * 1 * 1 * (feneWeight (b / 2 - 1) q * Real.exp (tensorContract Λ q)) := by gcongr
        _ = |b| * (feneWeight (b / 2 - 1) q * Real.exp (tensorContract Λ q)) := by ring
  have hg_int : IntegrableOn g (unitBall : Set ConfigSpace) volume := by
    have h1 : IntegrableOn (fun q ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQEUnnorm b Λ q)
        (unitBall : Set ConfigSpace) volume :=
      (integrableOn_fQEUnnorm hb Λ).const_mul _
    have h3 : IntegrableOn
        (fun q : ConfigSpace ↦ 2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQEUnnorm b Λ q)
        (unitBall : Set ConfigSpace) volume := by
      have heq : (fun q : ConfigSpace ↦ 2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQEUnnorm b Λ q) =
          fun q ↦ ∑ k : Fin 3, (2 * Λ k j) * (q i * q k * fQEUnnorm b Λ q) := by
        ext q; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [heq]
      exact integrable_finsetSum _ fun k _ ↦
        (integrableOn_coord_mul_coord_mul (integrableOn_fQEUnnorm hb Λ) i k).const_mul _
    have heq : g = fun q ↦
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQEUnnorm b Λ q -
          q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQEUnnorm b Λ q) +
          2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQEUnnorm b Λ q := by
      ext q; simp only [g]; ring
    rw [heq]
    exact (h1.sub h2_unnorm).add h3
  -- Push the integral over `unitBall` to `ℝ × (Fin 2 → ℝ)` via `piFinSuccAbove j`.
  let e : ConfigSpace ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3))
  have he_symm : ∀ p : ℝ × (Fin 2 → ℝ), e.symm p = sliceConfig j p.2 p.1 := fun _ ↦ rfl
  let G : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ (unitBall : Set ConfigSpace).indicator g (e.symm p)
  have hG_int : Integrable G (volume.prod volume) := by
    have hind : Integrable ((unitBall : Set ConfigSpace).indicator g) volume :=
      (integrable_indicator_iff unitBall.isOpen.measurableSet).mpr hg_int
    exact (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hind
  have hzero : ∫ q in (unitBall : Set ConfigSpace), g q = 0 := by
    rw [← integral_indicator unitBall.isOpen.measurableSet, ← he_mp.symm.integral_comp']
    rw [MeasureTheory.integral_prod_symm G hG_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hG_int.swap.prod_right_ae] with y hy_int
    let r2 : ℝ := ∑ m : Fin 2, (y m) ^ 2
    by_cases hr2 : r2 < 1
    · let a : ℝ := √(1 - r2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hr2)
      have hmem_iff : ∀ t : ℝ,
          sliceConfig j y t ∈ (unitBall : Set ConfigSpace) ↔ t ∈ Ioo (-a) a := by
        intro t
        rw [SetLike.mem_coe, mem_unitBall_iff, Set.mem_Ioo]
        have hnsq : ‖sliceConfig j y t‖ ^ 2 = t ^ 2 + r2 := norm_sq_sliceConfig j y t
        have ha2 : a ^ 2 = 1 - r2 := Real.sq_sqrt (sub_pos.mpr hr2).le
        constructor
        · intro h
          have h1 : t ^ 2 < a ^ 2 := by nlinarith [norm_nonneg (sliceConfig j y t)]
          exact abs_lt.mp (by nlinarith [sq_abs t, abs_nonneg t])
        · intro ⟨h1, h2⟩
          have h3 : t ^ 2 < a ^ 2 := by nlinarith
          have h4 : ‖sliceConfig j y t‖ ^ 2 < 1 := by linarith
          nlinarith [norm_nonneg (sliceConfig j y t)]
      have hG_eq : ∫ t : ℝ, G (t, y) = ∫ t in (-a)..a, g (sliceConfig j y t) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioo (-a) a
        · simp only [G, he_symm, Set.indicator_of_mem ((hmem_iff t).mpr ht),
            Set.indicator_of_mem ht]
        · simp only [G, he_symm, Set.indicator_of_notMem (fun h ↦ ht ((hmem_iff t).mp h)),
            Set.indicator_of_notMem ht]
      rw [hG_eq]
      have hIint : IntervalIntegrable (fun t ↦ g (sliceConfig j y t)) volume (-a) a := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
        refine (hy_int.integrableOn (s := Ioo (-a) a)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        simp only [Function.comp_apply, Prod.swap_prod_mk, G, he_symm,
          Set.indicator_of_mem ((hmem_iff t).mpr ht)]
      have hcont : Continuous
          (fun t : ℝ ↦ sliceConfig j y t i * fQEUnnorm b Λ (sliceConfig j y t)) := by
        have hsl : Continuous (sliceConfig j y) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
          rw [continuous_pi_iff]
          intro k
          by_cases hk : k = j
          · subst hk; simpa using continuous_id'
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk; simpa using continuous_const
        have h1 : Continuous (fun t ↦ sliceConfig j y t i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hsl
        have h2 : Continuous (fun t ↦ feneWeight (b / 2) (sliceConfig j y t)) := by
          have hw : (fun t ↦ feneWeight (b / 2) (sliceConfig j y t)) =
              fun t ↦ (1 - ‖sliceConfig j y t‖ ^ 2) ^ (b / 2) := by
            ext t; exact feneWeight_def _ _
          rw [hw]
          exact (continuous_const.sub ((continuous_norm.comp hsl).pow 2)).rpow_const
            (fun _ ↦ Or.inr (by linarith))
        have heq_f : (fun t ↦ sliceConfig j y t i * fQEUnnorm b Λ (sliceConfig j y t)) =
            fun t ↦ sliceConfig j y t i * (feneWeight (b / 2) (sliceConfig j y t) *
              Real.exp (tensorContract Λ (sliceConfig j y t))) := by
          ext t; rw [fQEUnnorm_def]
        rw [heq_f]
        exact h1.mul (h2.mul (Real.continuous_exp.comp ((continuous_tensorContract Λ).comp hsl)))
      have hzero_end : ∀ s : ℝ, s ^ 2 = a ^ 2 →
          sliceConfig j y s i * fQEUnnorm b Λ (sliceConfig j y s) = 0 := by
        intro s hs
        have h0 : 1 - ‖sliceConfig j y s‖ ^ 2 = 0 := by
          rw [norm_sq_sliceConfig, hs, Real.sq_sqrt (sub_pos.mpr hr2).le]; ring
        simp [fQEUnnorm_def, feneWeight_def, h0, Real.zero_rpow (by linarith : b / 2 ≠ 0)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        (a := -a) (b := a) (by linarith)
        (f := fun t ↦ sliceConfig j y t i * fQEUnnorm b Λ (sliceConfig j y t))
        (f' := fun t ↦ g (sliceConfig j y t)) (fa := 0) (fb := 0)
        (fun t ht ↦ hasDerivAt_slice_fQEUnnorm hΛ i j y ((hmem_iff t).mpr ht)) hIint
        (by rw [← hzero_end (-a) (by ring)]
            exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by rw [← hzero_end a rfl]
            exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using hftc
    · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      have hnot : sliceConfig j y t ∉ (unitBall : Set ConfigSpace) := by
        rw [SetLike.mem_coe, mem_unitBall_iff]
        intro h
        have h1 : ‖sliceConfig j y t‖ ^ 2 < 1 := by nlinarith [norm_nonneg (sliceConfig j y t)]
        rw [norm_sq_sliceConfig] at h1
        nlinarith [sq_nonneg t]
      simp only [G, he_symm, Set.indicator_of_notMem hnot, Pi.zero_apply]
  -- Multiply by `Z⁻¹` and split the integral into its three terms.
  have hfQE_int : IntegrableOn (fQE b Λ) (unitBall : Set ConfigSpace) volume := by
    have : fQE b Λ = fun q ↦ (fQEPartition b Λ)⁻¹ * fQEUnnorm b Λ q := by
      ext q; exact fQE_def b Λ q
    rw [this]; exact (integrableOn_fQEUnnorm hb Λ).const_mul _
  have h1_int : IntegrableOn (fun q ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQE b Λ q)
      (unitBall : Set ConfigSpace) volume := hfQE_int.const_mul _
  have h2_int : IntegrableOn (fun q : ConfigSpace ↦ q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQE b Λ q)
      (unitBall : Set ConfigSpace) volume :=
    IntegrableOn.congr_fun (h2_unnorm.const_mul (fQEPartition b Λ)⁻¹)
      (fun q _ ↦ by rw [fQE_def]; ring) unitBall.isOpen.measurableSet
  have h3_eq : (fun q : ConfigSpace ↦ 2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQE b Λ q) =
      fun q ↦ ∑ k : Fin 3, (2 * Λ k j) * (q i * q k * fQE b Λ q) := by
    ext q; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have h3_int : IntegrableOn
      (fun q : ConfigSpace ↦ 2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQE b Λ q)
      (unitBall : Set ConfigSpace) volume := by
    rw [h3_eq]
    exact integrable_finsetSum _ fun k _ ↦
      (integrableOn_coord_mul_coord_mul hfQE_int i k).const_mul _
  have h12_int : IntegrableOn (fun q : ConfigSpace ↦
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQE b Λ q -
        q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQE b Λ q)
      (unitBall : Set ConfigSpace) volume := h1_int.sub h2_int
  have hzero_norm :
      ∫ q in (unitBall : Set ConfigSpace),
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQE b Λ q -
          q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQE b Λ q) +
          2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQE b Λ q = 0 := by
    have heq : (fun q : ConfigSpace ↦
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * fQE b Λ q -
          q i * (b * q j / (1 - ‖q‖ ^ 2)) * fQE b Λ q) +
          2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQE b Λ q) =
        fun q ↦ (fQEPartition b Λ)⁻¹ * g q := by
      ext q; simp only [g, fQE_def]; ring
    rw [heq, integral_const_mul, hzero, mul_zero]
  rw [integral_add h12_int h3_int, integral_sub h1_int h2_int, integral_const_mul,
    integral_fQE_eq_one hb Λ, mul_one] at hzero_norm
  have h3_val :
      ∫ q in (unitBall : Set ConfigSpace), 2 * q i * (∑ k : Fin 3, q k * Λ k j) * fQE b Λ q =
        2 * (conformationTensor (fQE b Λ) * Λ) i j := by
    rw [h3_eq, integral_finsetSum _ fun k _ ↦
      (integrableOn_coord_mul_coord_mul hfQE_int i k).const_mul _,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, conformationTensor_apply]; ring
  linarith

/-- Potential-gradient form of the FENE-QE Closure Identity (eq. 439):
$\int_\Omega q_i (\nabla_{\bm{q}} U(\bm{q}))_j f_{\mathrm{QE}}(\bm{q})\,\mathrm{d}\bm{q} =
I_{ij} + 2(\bm{C}[f_{\mathrm{QE}}]\cdot\bm{\lambda})_{ij}$. -/
theorem feneQE_closure_identity_potential {b : ℝ} (hb : 0 < b) {Λ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΛ : Λᵀ = Λ) (i j : Fin 3) :
    ∫ q in (unitBall : Set ConfigSpace),
        q i * fderiv ℝ (fenePotential b) q (EuclideanSpace.single j 1) * fQE b Λ q =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * (conformationTensor (fQE b Λ) * Λ) i j := by
  rw [← feneQE_closure_identity hb hΛ i j]
  refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q hq ↦ ?_
  have hgrad := (hasGradientAt_fenePotential b hq).hasFDerivAt.fderiv
  have hev := DFunLike.congr_fun hgrad (EuclideanSpace.single j 1)
  rw [hev, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  ring

/-- Closed FENE-QE ODE reduction (eqs. 435 + 439 $\Rightarrow$ eq. 443):
substituting $\langle \bm{q}(\nabla U)^\top\rangle_{\mathrm{QE}} = \bm{I} + 2\bm{C}\bm{\lambda}$
cancels the diffusive identity term. -/
theorem feneQE_ode_reduction (De : ℝ) (K C Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    K * C + C * Kᵀ + (2 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 / De) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • (C * Λ)) =
      K * C + C * Kᵀ - (4 / De) • (C * Λ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- FENE-QE polymer stress tensor identity (eq. 445):
$\bm{\tau}_p = \langle \bm{q}(\nabla U)^\top\rangle_{\mathrm{QE}} - \bm{I} =
2\bm{C}\bm{\lambda}$. -/
theorem feneQE_polymerStress (C Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • (C * Λ)) - (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (2 : ℝ) • (C * Λ) := by
  ext i j; simp

/-- Associativity of matrix-vector action `matMulConfig`:
`matMulConfig A (matMulConfig B x) = matMulConfig (A * B) x`. -/
private theorem matMulConfig_matMulConfig (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : ConfigSpace) :
    matMulConfig A (matMulConfig B x) = matMulConfig (A * B) x := by
  ext i
  rw [matMulConfig_coord, matMulConfig_coord]
  simp_rw [matMulConfig_coord, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Identity matrix acts trivially under `matMulConfig`. -/
private theorem matMulConfig_one (x : ConfigSpace) : matMulConfig 1 x = x := by
  ext i; rw [matMulConfig_coord]; simp [Matrix.one_apply]

/-- Orthogonal linear isometry equivalence induced by an orthogonal $3 \times 3$ matrix `Q`. -/
private def orthogonalLIE (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ₁ : Q * Qᵀ = 1) (hQ₂ : Qᵀ * Q = 1) : ConfigSpace ≃ₗᵢ[ℝ] ConfigSpace where
  toLinearEquiv :=
    { toFun := matMulConfig Q
      invFun := matMulConfig Qᵀ
      map_add' := fun x y ↦ by simp only [matMulConfig_apply, map_add]
      map_smul' := fun c x ↦ by simp only [matMulConfig_apply, map_smul]; rfl
      left_inv := fun x ↦ by rw [matMulConfig_matMulConfig, hQ₂, matMulConfig_one]
      right_inv := fun x ↦ by rw [matMulConfig_matMulConfig, hQ₁, matMulConfig_one] }
  norm_map' := fun x ↦ by
    have hsq : ‖matMulConfig Q x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, matMulConfig_coord]
      simp only [sq]
      calc ∑ i : Fin 3, (∑ j : Fin 3, Q i j * x j) * ∑ k : Fin 3, Q i k * x k
          = ∑ j : Fin 3, ∑ k : Fin 3, (Qᵀ * Q) j k * (x j * x k) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.transpose_apply]; ring
        _ = ∑ j : Fin 3, x j * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hQ₂, Matrix.one_apply]
    change ‖matMulConfig Q x‖ = ‖x‖
    nlinarith [norm_nonneg (matMulConfig Q x), norm_nonneg x]

/-- Diagonal reflection matrix is involutive and symmetric. -/
private theorem reflectAxisMat_mul_self (k : Fin 3) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun m ↦ if m = k then (-1 : ℝ) else 1
    D * Dᵀ = 1 ∧ Dᵀ * D = 1 := by
  intro D
  have htr : Dᵀ = D := by
    ext i j; simp only [D, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hmul : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = k <;> simp [hi]
    · simp [hij]
  rw [htr]; exact ⟨hmul, hmul⟩

/-- Coordinate-axis reflection `y_k ↦ -y_k` as a linear isometry equivalence on `ConfigSpace`. -/
private def reflectAxisLIE (k : Fin 3) : ConfigSpace ≃ₗᵢ[ℝ] ConfigSpace :=
  orthogonalLIE (Matrix.diagonal fun m : Fin 3 ↦ if m = k then (-1 : ℝ) else 1)
    (reflectAxisMat_mul_self k).1 (reflectAxisMat_mul_self k).2

/-- Action of `reflectAxisLIE k` on coordinates. -/
private theorem reflectAxisLIE_coord (k m : Fin 3) (y : ConfigSpace) :
    reflectAxisLIE k y m = if m = k then -y m else y m := by
  change matMulConfig (Matrix.diagonal fun r : Fin 3 ↦ if r = k then (-1 : ℝ) else 1) y m = _
  rw [matMulConfig_coord]
  by_cases hmk : m = k <;> simp [Matrix.diagonal_apply, hmk]

/-- Diagonalized quadratic contraction under orthogonal change of variables. -/
private theorem tensorContract_diag_orth {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₂ : Qᵀ * Q = 1) (d : Fin 3 → ℝ) (y : ConfigSpace) :
    tensorContract (Q * Matrix.diagonal d * Qᵀ) (matMulConfig Q y) =
      tensorContract (Matrix.diagonal d) y := by
  have h1 : ∀ m : Fin 3, matMulConfig (Q * Matrix.diagonal d * Qᵀ) (matMulConfig Q y) m =
      ∑ r : Fin 3, Q m r * (d r * y r) := by
    intro m
    rw [matMulConfig_matMulConfig, Matrix.mul_assoc, Matrix.mul_assoc, hQ₂, Matrix.mul_one,
      matMulConfig_coord]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.mul_diagonal]; ring
  rw [tensorContract_def, tensorContract_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, h1, matMulConfig_coord]
  calc ∑ m : Fin 3, (∑ r : Fin 3, Q m r * (d r * y r)) * ∑ j : Fin 3, Q m j * y j
      = ∑ r : Fin 3, ∑ j : Fin 3, (Qᵀ * Q) r j * (d r * y r * y j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.transpose_apply]; ring
    _ = ∑ r : Fin 3, (∑ j : Fin 3, Matrix.diagonal d r j * y j) * y r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [hQ₂, Matrix.one_apply, Matrix.diagonal_apply]

/-- Reflection across the hyperplane orthogonal to column `k` of `Q`. -/
def reflectPlane (Q : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (q : ConfigSpace) : ConfigSpace :=
  matMulConfig Q (reflectAxisLIE k (matMulConfig Qᵀ q))

/-- Explicit Householder formula for `reflectPlane Q k q`:
$R_k(\bm{q}) = \bm{q} - 2 \langle \bm{q}, \bm{q}_k \rangle \bm{q}_k$ where $\bm{q}_k$ is the
$k$-th column of `Q`. -/
theorem reflectPlane_eq_householder {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ₁ : Q * Qᵀ = 1)
    (k : Fin 3) (q : ConfigSpace) :
    reflectPlane Q k q =
      q - (2 * ⟪q, matMulConfig Q (EuclideanSpace.single k 1)⟫_ℝ) •
        matMulConfig Q (EuclideanSpace.single k 1) := by
  ext m
  have hcol : ∀ r : Fin 3, matMulConfig Q (EuclideanSpace.single k 1) r = Q r k := fun r ↦ by
    rw [matMulConfig_coord]; simp [PiLp.single_apply]
  have hinn : ⟪q, matMulConfig Q (EuclideanSpace.single k 1)⟫_ℝ = matMulConfig Qᵀ q k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, hcol]
    rw [matMulConfig_coord]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, mul_comm]
  rw [reflectPlane, matMulConfig_coord, hinn]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcol, reflectAxisLIE_coord]
  have hident : ∑ r : Fin 3, Q m r * matMulConfig Qᵀ q r = q m := by
    rw [← matMulConfig_coord, matMulConfig_matMulConfig, hQ₁, matMulConfig_one]
  have hsplit :
      (∑ r : Fin 3, Q m r * (if r = k then -matMulConfig Qᵀ q r else matMulConfig Qᵀ q r)) =
        (∑ r : Fin 3, Q m r * matMulConfig Qᵀ q r) - 2 * (Q m k * matMulConfig Qᵀ q k) := by
    have hdiff : ∀ r : Fin 3,
        Q m r * (if r = k then -matMulConfig Qᵀ q r else matMulConfig Qᵀ q r) =
          Q m r * matMulConfig Qᵀ q r -
            if r = k then 2 * (Q m r * matMulConfig Qᵀ q r) else 0 := fun r ↦ by
      by_cases hr : r = k <;> simp [hr]; ring
    simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit, hident]
  ring

/-- Three-Plane Reflection Symmetry (Section 6, line 645): if `Q` is orthogonal and diagonalizes
`Λ`, then `fQE b Λ` is invariant under reflection across each of the three mutually orthogonal
planes defined by the columns of `Q`. -/
theorem fQE_reflectPlane_inv (b : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q * Qᵀ = 1) (hQ₂ : Qᵀ * Q = 1) (d : Fin 3 → ℝ) (k : Fin 3) (q : ConfigSpace) :
    fQE b (Q * Matrix.diagonal d * Qᵀ) (reflectPlane Q k q) =
      fQE b (Q * Matrix.diagonal d * Qᵀ) q := by
  let L := orthogonalLIE Q hQ₁ hQ₂
  have hq : q = matMulConfig Q (matMulConfig Qᵀ q) := (L.right_inv q).symm
  rw [fQE_def, fQE_def, fQEUnnorm_def, fQEUnnorm_def, reflectPlane]
  congr 1; congr 1
  · rw [feneWeight_def, feneWeight_def]
    have hn1 : ‖matMulConfig Q (reflectAxisLIE k (matMulConfig Qᵀ q))‖ = ‖q‖ := by
      calc ‖matMulConfig Q (reflectAxisLIE k (matMulConfig Qᵀ q))‖
          = ‖reflectAxisLIE k (matMulConfig Qᵀ q)‖ := L.norm_map _
        _ = ‖matMulConfig Qᵀ q‖ := (reflectAxisLIE k).norm_map _
        _ = ‖L.symm q‖ := rfl
        _ = ‖q‖ := L.symm.norm_map q
    rw [hn1]
  · congr 1
    conv_rhs => rw [hq]
    rw [tensorContract_diag_orth hQ₂, tensorContract_diag_orth hQ₂,
      tensorContract_eq_sum, tensorContract_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs; simp only [reflectAxisLIE_coord]; by_cases hrk : r = k <;> simp [hrk]
    · simp [hrs]

/-- Coaxiality Theorem (Section 5.3, line 447): if an orthogonal matrix `Q` diagonalizes
$\bm{\lambda} = \bm{Q}\,\mathrm{diag}(\bm{d})\,\bm{Q}^\top$, then `Q` also diagonalizes the
FENE-QE conformation tensor $\bm{C}[f_{\mathrm{QE}}]$. -/
theorem fQE_coaxiality {b : ℝ} (hb : 0 < b) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q * Qᵀ = 1) (hQ₂ : Qᵀ * Q = 1) (d : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    (Qᵀ * conformationTensor (fQE b (Q * Matrix.diagonal d * Qᵀ)) * Q) i j = 0 := by
  let Λ := Q * Matrix.diagonal d * Qᵀ
  let L := orthogonalLIE Q hQ₁ hQ₂
  have hf_int : IntegrableOn (fQE b Λ) (unitBall : Set ConfigSpace) volume := by
    have : fQE b Λ = fun q ↦ (fQEPartition b Λ)⁻¹ * fQEUnnorm b Λ q := by
      ext q; exact fQE_def b Λ q
    rw [this]; exact (integrableOn_fQEUnnorm hb Λ).const_mul _
  have hQ_ball : L ⁻¹' (unitBall : Set ConfigSpace) = (unitBall : Set ConfigSpace) := by
    ext y; simp
  have hR_ball : (reflectAxisLIE i) ⁻¹' (unitBall : Set ConfigSpace) =
      (unitBall : Set ConfigSpace) := by
    ext y; simp
  have hstep1 :
      (Qᵀ * conformationTensor (fQE b Λ) * Q) i j =
        ∫ q in (unitBall : Set ConfigSpace),
          matMulConfig Qᵀ q i * matMulConfig Qᵀ q j * fQE b Λ q := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, conformationTensor_apply]
    calc ∑ r : Fin 3,
            (∑ p : Fin 3, Q p i * ∫ q in (unitBall : Set ConfigSpace), q p * q r * fQE b Λ q) *
              Q r j
        = ∑ r : Fin 3, ∑ p : Fin 3,
            ∫ q in (unitBall : Set ConfigSpace), Q p i * (q p * q r * fQE b Λ q) * Q r j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← integral_const_mul, ← integral_mul_const]
      _ = ∫ q in (unitBall : Set ConfigSpace),
            ∑ r : Fin 3, ∑ p : Fin 3, Q p i * (q p * q r * fQE b Λ q) * Q r j := by
          rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun p _ ↦
            ((integrableOn_coord_mul_coord_mul hf_int p r).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_finsetSum _ fun p _ ↦
            ((integrableOn_coord_mul_coord_mul hf_int p r).const_mul _).mul_const _]
      _ = ∫ q in (unitBall : Set ConfigSpace),
            matMulConfig Qᵀ q i * matMulConfig Qᵀ q j * fQE b Λ q := by
          refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun q _ ↦ ?_
          simp only [matMulConfig_coord, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  have hstep2 :
      ∫ q in (unitBall : Set ConfigSpace),
          matMulConfig Qᵀ q i * matMulConfig Qᵀ q j * fQE b Λ q =
        ∫ y in (unitBall : Set ConfigSpace), y i * y j * fQE b Λ (matMulConfig Q y) := by
    have hmp : MeasurePreserving L.toMeasurableEquiv
        (volume.restrict unitBall) (volume.restrict unitBall) := by
      have := (L.measurePreserving).restrict_preimage unitBall.isOpen.measurableSet
      rwa [hQ_ball] at this
    rw [← hmp.integral_comp'
      (g := fun q ↦ matMulConfig Qᵀ q i * matMulConfig Qᵀ q j * fQE b Λ q)]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun y _ ↦ ?_
    have hinv : matMulConfig Qᵀ (L y) = y := L.left_inv y
    change matMulConfig Qᵀ (L y) i * matMulConfig Qᵀ (L y) j * fQE b Λ (L y) = _
    rw [hinv]; rfl
  have hstep3 :
      ∫ y in (unitBall : Set ConfigSpace), y i * y j * fQE b Λ (matMulConfig Q y) =
        -(∫ y in (unitBall : Set ConfigSpace), y i * y j * fQE b Λ (matMulConfig Q y)) := by
    have hmp : MeasurePreserving (reflectAxisLIE i).toMeasurableEquiv
        (volume.restrict unitBall) (volume.restrict unitBall) := by
      have := ((reflectAxisLIE i).measurePreserving).restrict_preimage
        unitBall.isOpen.measurableSet
      rwa [hR_ball] at this
    conv_lhs =>
      rw [← hmp.integral_comp' (g := fun y ↦ y i * y j * fQE b Λ (matMulConfig Q y))]
    rw [← integral_neg]
    refine setIntegral_congr_fun unitBall.isOpen.measurableSet fun y _ ↦ ?_
    have hinv_f : fQE b Λ (matMulConfig Q (reflectAxisLIE i y)) = fQE b Λ (matMulConfig Q y) := by
      have h := fQE_reflectPlane_inv b hQ₁ hQ₂ d i (matMulConfig Q y)
      rw [reflectPlane, matMulConfig_matMulConfig, hQ₂, matMulConfig_one] at h
      exact h
    change (reflectAxisLIE i y) i * (reflectAxisLIE i y) j *
        fQE b Λ (matMulConfig Q (reflectAxisLIE i y)) = _
    have hji : j ≠ i := hij.symm
    rw [hinv_f, reflectAxisLIE_coord, reflectAxisLIE_coord]
    simp only [↓reduceIte, hji]
    ring
  rw [hstep1, hstep2]
  linarith

end Papers.arxiv_2602_07752
