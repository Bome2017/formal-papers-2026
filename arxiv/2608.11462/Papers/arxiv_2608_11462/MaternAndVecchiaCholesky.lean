module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matérn-1 Precision Operator, Small-Argument Asymptotics, and Vecchia Inverse Cholesky

Formalization of Section 2.2 of Geoga and O'Neil (`arXiv:2608.11462`): the Whittle--Matérn
precision operator identity, Matérn-1 ($\nu = 1$) covariance kernel, small-argument expansion,
Gaussian Kriging conditionals, exact upper-triangular inverse Cholesky factorization, and Vecchia
sparse inverse Cholesky preconditioner.

## Main declarations

* `biharmonicOp`, `helmholtzPrecisionSqOp`, `helmholtzPrecisionSqOp_eq`:
  $(\alpha^2 - \Delta)^2 u = \Delta^2 u - 2\alpha^2 \Delta u + \alpha^4 u$ for $u \in C^4$.
* `besselK1`, `mul_besselK1_eq_integral`, `maternOneProfile`, `maternOneKernel`, `maternOneMatrix`,
  `maternOneKernel_eq_gaussianScaleMixture`, `isStrictlyPosDefKernel_maternOneKernel`,
  `posDef_maternOneMatrix`: Matérn-1 kernel, Gaussian scale mixture, and strict positive
  definiteness.
* `maternOneAsympConst`, `exists_abs_mul_besselK1_sub_approx_le`, `isBigO_mul_besselK1_sub_approx`:
  $z K_1(z) = 1 + c_M z^2 + \frac{z^2}{2}\log\frac{z}{2} + O(z^4 \log z)$ as $z \to 0^+$.
* `principalSubmatrix`, `posDef_principalSubmatrix`, `prefixIndices`, `krigingWeights`,
  `condVariance`, `condVariance_pos`, `krigingWeights_mmse_eq`, `condVariance_le_mmse`,
  `exactInvCholesky`, `isUpperTriangular_exactInvCholesky`, `exactInvCholesky_diag_pos`,
  `isUnit_exactInvCholesky`, `exactInvCholesky_transpose_mul_mul`,
  `inv_eq_exactInvCholesky_mul_transpose`, `quadForm_inv_eq_sum_condVariance`: Gaussian Kriging
  conditionals and exact inverse Cholesky factor $U$ with $U^\top \Sigma U = I$ and
  $\Sigma^{-1} = U U^\top$.
* `vecchiaWeights`, `vecchiaCondVariance`, `vecchiaCondVariance_pos`,
  `condVariance_le_vecchiaCondVariance`, `vecchiaInvCholesky`,
  `isUpperTriangular_vecchiaInvCholesky`, `vecchiaInvCholesky_diag_pos`,
  `isUnit_vecchiaInvCholesky`, `posDef_vecchiaPrecision`,
  `card_offDiag_support_vecchiaInvCholesky_le`, `quadForm_vecchiaPrecision_eq_sum`,
  `diag_vecchiaInvCholesky_transpose_mul_mul`, `trace_vecchiaInvCholesky_transpose_mul_mul`,
  `vecchiaInvCholesky_prefixIndices_eq`, `exists_maternOne_vecchiaCholesky_witness`: Vecchia
  sparse inverse Cholesky factor $\tilde{U}$ and concrete $3 \times 3$ Matérn-1 witness.

## Source correspondence

`main.tex`:
* Whittle--Matérn precision operator identity: `biharmonicOp`, `helmholtzPrecisionSqOp`,
  `helmholtzPrecisionSqOp_eq`.
* Matérn-1 kernel, scale mixture, strict positive definiteness, and small-argument expansion:
  `besselK1`, `maternOneProfile`, `maternOneKernel`, `maternOneMatrix`,
  `maternOneKernel_eq_gaussianScaleMixture`, `isStrictlyPosDefKernel_maternOneKernel`,
  `posDef_maternOneMatrix`, `maternOneAsympConst`, `exists_abs_mul_besselK1_sub_approx_le`,
  `isBigO_mul_besselK1_sub_approx`.
* Gaussian Kriging conditionals and exact inverse Cholesky factor $U$: `principalSubmatrix`,
  `prefixIndices`, `krigingWeights`, `condVariance`, `condVariance_pos`, `krigingWeights_mmse_eq`,
  `exactInvCholesky`, `exactInvCholesky_transpose_mul_mul`, `inv_eq_exactInvCholesky_mul_transpose`,
  `quadForm_inv_eq_sum_condVariance`.
* Vecchia sparse inverse Cholesky factor $\tilde{U}$: `vecchiaWeights`, `vecchiaCondVariance`,
  `condVariance_le_vecchiaCondVariance`, `vecchiaInvCholesky`, `posDef_vecchiaPrecision`,
  `card_offDiag_support_vecchiaInvCholesky_le`, `quadForm_vecchiaPrecision_eq_sum`,
  `diag_vecchiaInvCholesky_transpose_mul_mul`, `trace_vecchiaInvCholesky_transpose_mul_mul`,
  `vecchiaInvCholesky_prefixIndices_eq`, `exists_maternOne_vecchiaCholesky_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Function InnerProductSpace Matrix
open scoped InnerProductSpace Topology ContDiff Matrix

namespace Papers.arxiv_2608_11462

/-! ### 1. Biharmonic and Whittle--Matérn Precision Operator Identity -/

/-- The biharmonic differential operator $\Delta^2 u = \Delta(\Delta u)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def biharmonicOp {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  Laplacian.laplacian (Laplacian.laplacian u)

/-- Definitional formula for `biharmonicOp`. -/
theorem biharmonicOp_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    biharmonicOp u = Laplacian.laplacian (Laplacian.laplacian u) :=
  rfl

@[simp, grind =]
theorem biharmonicOp_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    biharmonicOp u x = Laplacian.laplacian (Laplacian.laplacian u) x :=
  rfl

/-- The squared Helmholtz / Whittle--Matérn precision operator $(\alpha^2 - \Delta)^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def helmholtzPrecisionSqOp {d : ℕ} (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  let Lu := α ^ 2 • u - Laplacian.laplacian u
  α ^ 2 • Lu - Laplacian.laplacian Lu

/-- Definitional formula for `helmholtzPrecisionSqOp`. -/
theorem helmholtzPrecisionSqOp_def {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    helmholtzPrecisionSqOp α u =
      let Lu := α ^ 2 • u - Laplacian.laplacian u
      α ^ 2 • Lu - Laplacian.laplacian Lu :=
  rfl

theorem helmholtzPrecisionSqOp_apply {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzPrecisionSqOp α u x =
      α ^ 2 * (α ^ 2 * u x - Laplacian.laplacian u x) -
        Laplacian.laplacian (α ^ 2 • u - Laplacian.laplacian u) x :=
  rfl

/-- **Whittle--Matérn precision operator expansion**: for every $C^4$ scalar field $u$ on
`EuclideanSpace ℝ (Fin d)`,
$(\alpha^2 - \Delta)^2 u(x) = \Delta^2 u(x) - 2\alpha^2 \Delta u(x) + \alpha^4 u(x)$. -/
theorem helmholtzPrecisionSqOp_eq {d : ℕ} (α : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 4 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzPrecisionSqOp α u x =
      biharmonicOp u x - 2 * α ^ 2 * Laplacian.laplacian u x + α ^ 4 * u x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hsmul : ContDiff ℝ 2 (α ^ 2 • u) := hu2.const_smul (α ^ 2)
  have hlap : ContDiff ℝ 2 (Laplacian.laplacian u) := hu.laplacian (m := 2) (by norm_num)
  rw [helmholtzPrecisionSqOp_apply, hsmul.contDiffAt.laplacian_sub hlap.contDiffAt,
    laplacian_smul (α ^ 2) hu2.contDiffAt, biharmonicOp_apply]
  ring

/-! ### 2. Modified Bessel $K_1$ and Matérn-1 Covariance Kernel -/

/-- The modified Bessel function $K_1(z)$ of the second kind of order $1$, defined for $z > 0$ via
$K_1(z) = z^{-1} \int_0^\infty \exp(-t - z^2 / (4t))\,\mathrm{d}t$, and $0$ for $z \le 0$. -/
noncomputable def besselK1 (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else z⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - z ^ 2 / (4 * t))

/-- Definitional formula for `besselK1`. -/
theorem besselK1_def (z : ℝ) :
    besselK1 z =
      if z ≤ 0 then 0 else z⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - z ^ 2 / (4 * t)) :=
  rfl

@[simp, grind =]
theorem besselK1_of_nonpos {z : ℝ} (hz : z ≤ 0) : besselK1 z = 0 := by
  simp [besselK1_def, hz]

/-- Integral representation of $z K_1(z)$ for $z > 0$:
$z K_1(z) = \int_0^\infty \exp(-t - z^2 / (4t))\,\mathrm{d}t$. -/
theorem mul_besselK1_eq_integral {z : ℝ} (hz : 0 < z) :
    z * besselK1 z = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - z ^ 2 / (4 * t)) := by
  rw [besselK1_def, ite_eq_right (not_le.mpr hz), mul_inv_cancel_left₀ hz.ne']

/-- The Matérn-1 ($\nu = 1$) radial profile $\phi_{\alpha}(r) = (\alpha r) K_1(\alpha r)$ for
$r > 0$, extended continuously to $\phi_{\alpha}(r) = 1$ for $r \le 0$. -/
noncomputable def maternOneProfile (α r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else (α * r) * besselK1 (α * r)

/-- Definitional formula for `maternOneProfile`. -/
theorem maternOneProfile_def (α r : ℝ) :
    maternOneProfile α r = if r ≤ 0 then 1 else (α * r) * besselK1 (α * r) :=
  rfl

@[simp, grind =]
theorem maternOneProfile_zero_right (α : ℝ) : maternOneProfile α 0 = 1 := by
  simp [maternOneProfile_def]

private lemma maternOneProfile_eq_integral {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    maternOneProfile α r = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - (α * r) ^ 2 / (4 * t)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [maternOneProfile_zero_right, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero, integral_exp_neg_Ioi_zero]
  · rw [maternOneProfile_def, ite_eq_right (not_le.mpr hr_pos),
      mul_besselK1_eq_integral (mul_pos hα hr_pos)]

/-- The Matérn-1 ($\nu = 1$) radial covariance kernel
$K_{\alpha}(x, y) = \phi_{\alpha}(\|x - y\|)$ on a seminormed additive commutative group. -/
noncomputable def maternOneKernel {V : Type*} [SeminormedAddCommGroup V] (α : ℝ)
    (x y : V) : ℝ :=
  maternOneProfile α ‖x - y‖

/-- Definitional formula for `maternOneKernel`. -/
theorem maternOneKernel_def {V : Type*} [SeminormedAddCommGroup V] (α : ℝ) (x y : V) :
    maternOneKernel α x y = maternOneProfile α ‖x - y‖ :=
  rfl

@[simp, grind =]
theorem maternOneKernel_self {V : Type*} [SeminormedAddCommGroup V] (α : ℝ) (x : V) :
    maternOneKernel α x x = 1 := by
  simp [maternOneKernel_def]

/-- Symmetry of `maternOneKernel`. -/
theorem maternOneKernel_symm {V : Type*} [SeminormedAddCommGroup V] (α : ℝ) (x y : V) :
    maternOneKernel α x y = maternOneKernel α y x := by
  rw [maternOneKernel_def, maternOneKernel_def, norm_sub_rev]

/-- The $n \times n$ Matérn-1 kernel Gram matrix at points $x_0, \dots, x_{n-1}$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def maternOneMatrix {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ maternOneKernel α (x i) (x j)

/-- Definitional formula for `maternOneMatrix`. -/
theorem maternOneMatrix_def {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    maternOneMatrix α x = Matrix.of fun i j ↦ maternOneKernel α (x i) (x j) :=
  rfl

@[simp, grind =]
theorem maternOneMatrix_apply {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    maternOneMatrix α x i j = maternOneKernel α (x i) (x j) :=
  rfl

/-- **Gaussian scale-mixture representation of `maternOneKernel`**: for every $\alpha > 0$ and
$x, y \in V$,
$$K_\alpha(x, y) = \int_0^\infty \frac{\alpha^2}{4 s^2} \exp\!\left(-\frac{\alpha^2}{4s}\right)
  \exp\!\left(-s \|x - y\|^2\right)\,\mathrm{d}s.$$ -/
theorem maternOneKernel_eq_gaussianScaleMixture {V : Type*} [SeminormedAddCommGroup V]
    {α : ℝ} (hα : 0 < α) (x y : V) :
    maternOneKernel α x y =
      ∫ s in Set.Ioi (0 : ℝ),
        (α ^ 2 / (4 * s ^ 2) * Real.exp (-(α ^ 2 / (4 * s)))) *
          RadialBasis.gaussianKernel s x y := by
  rw [maternOneKernel_def, maternOneProfile_eq_integral hα (norm_nonneg (x - y))]
  let f : ℝ → ℝ := fun s ↦ α ^ 2 / (4 * s)
  have hf_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt f (-(α ^ 2 / 4) / s ^ 2) (Set.Ioi 0) s := fun s hs ↦ by
    have hinv := (hasDerivAt_inv (ne_of_gt hs)).const_mul (α ^ 2 / 4)
    rw [show (fun u : ℝ ↦ (α ^ 2 / 4) * u⁻¹) = f by ext u; simp [f]; ring] at hinv
    exact hinv.hasDerivWithinAt.congr_deriv (by ring)
  have hf_inj : Set.InjOn f (Set.Ioi 0) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    have h1 := ne_of_gt hs₁; have h2 := ne_of_gt hs₂
    simp only [f] at h12; field_simp at h12; exact h12.symm
  have hf_img : f '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, f]
    exact ⟨fun ⟨s, hs, ht⟩ ↦ ht ▸ by positivity,
      fun ht ↦ ⟨α ^ 2 / (4 * t), by positivity, by field_simp⟩⟩
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t - (α * ‖x - y‖) ^ 2 / (4 * t))
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj g
  rw [hf_img] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : s ≠ 0 := ne_of_gt hs
  have habs : |-(α ^ 2 / 4) / s ^ 2| = α ^ 2 / (4 * s ^ 2) := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (sq_pos_of_pos hs)]; ring
  have hexp : g (f s) = Real.exp (-(α ^ 2 / (4 * s))) * RadialBasis.gaussianKernel s x y := by
    rw [RadialBasis.gaussianKernel_def]; dsimp only [g, f]; rw [← Real.exp_add]
    congr 1; field_simp [hα.ne', hs0]; ring
  rw [smul_eq_mul, habs, hexp, mul_assoc]

private lemma continuousOn_maternOneMixWeight (α : ℝ) :
    ContinuousOn (fun s : ℝ ↦ α ^ 2 / (4 * s ^ 2) * Real.exp (-(α ^ 2 / (4 * s))))
      (Set.Ioi 0) := fun _ hs ↦
  ContinuousAt.continuousWithinAt
    ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero four_ne_zero (pow_ne_zero 2 (ne_of_gt hs)))).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero four_ne_zero (ne_of_gt hs))).neg))

private lemma integrableOn_maternOneMixWeight {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s : ℝ ↦ α ^ 2 / (4 * s ^ 2) * Real.exp (-(α ^ 2 / (4 * s))))
      (Set.Ioi 0) := by
  let w : ℝ → ℝ := fun s ↦ α ^ 2 / (4 * s ^ 2) * Real.exp (-(α ^ 2 / (4 * s)))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi 0)) :=
    (continuousOn_maternOneMixWeight α).aestronglyMeasurable measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨(integrableOn_const (C := 16 / α ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      (hw_meas.mono_set Set.Ioc_subset_Ioi_self) ?_,
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (α ^ 2 / 4)).mono' (hw_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    rw [Real.norm_of_nonneg (by positivity)]
    let u : ℝ := α ^ 2 / (4 * s)
    have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by
      gcongr; linarith [Real.add_one_le_exp (u / 2)]
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by norm_num; ring] at hsq
    have hu_le : u ^ 2 * Real.exp (-u) ≤ 4 :=
      (mul_le_mul_of_nonneg_right (by linarith : u ^ 2 ≤ 4 * Real.exp u)
        (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    calc w s = (4 / α ^ 2) * (u ^ 2 * Real.exp (-u)) := by
          dsimp only [w, u]; field_simp [hα.ne', hs_pos.ne']
      _ ≤ 16 / α ^ 2 := (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp1 : Real.exp (-(α ^ 2 / (4 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc w s ≤ α ^ 2 / (4 * s ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = (α ^ 2 / 4) * s ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
            Real.rpow_natCast]; ring

/-- **Unconditional strict positive definiteness of `maternOneKernel`**: for every $\alpha > 0$
and every real inner-product space $V$, `maternOneKernel α` is strictly positive definite. -/
theorem isStrictlyPosDefKernel_maternOneKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α : ℝ} (hα : 0 < α) :
    Matrix.IsStrictlyPosDefKernel (maternOneKernel α (V := V)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨maternOneKernel_symm α, fun N x hx c hc ↦ ?_⟩
  let w : ℝ → ℝ := fun s ↦ α ^ 2 / (4 * s ^ 2) * Real.exp (-(α ^ 2 / (4 * s)))
  have hw_int := integrableOn_maternOneMixWeight hα
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ :=
    fun j k s ↦ c j * c k * (w s * RadialBasis.gaussianKernel s (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Set.Ioi 0) := fun j k ↦ by
    have hgk_cont : ContinuousOn
        (fun s : ℝ ↦ RadialBasis.gaussianKernel s (x j) (x k)) (Set.Ioi 0) := by
      rw [show (fun s : ℝ ↦ RadialBasis.gaussianKernel s (x j) (x k)) =
          fun s : ℝ ↦ Real.exp (-s * ‖x j - x k‖ ^ 2) by
        ext s; rw [RadialBasis.gaussianKernel_def]]
      exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s * ‖x j - x k‖ ^ 2)).continuousOn
    refine (hw_int.const_mul |c j * c k|).mono'
      ((continuousOn_const.mul ((continuousOn_maternOneMixWeight α).mul
        hgk_cont)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hws : 0 ≤ w s := by dsimp [w]; positivity
    have hgk_nn : 0 ≤ RadialBasis.gaussianKernel s (x j) (x k) := by
      rw [RadialBasis.gaussianKernel_def]; exact (Real.exp_pos _).le
    have hgk_le : RadialBasis.gaussianKernel s (x j) (x k) ≤ 1 := by
      rw [RadialBasis.gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hs.out, sq_nonneg ‖x j - x k‖])
    rw [Real.norm_eq_abs, abs_mul, abs_mul (w s), abs_of_nonneg hws, abs_of_nonneg hgk_nn]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hws hgk_le) (abs_nonneg _)
  let F : ℝ → ℝ := fun s ↦ ∑ j, ∑ k, g j k s
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, c j * c k * maternOneKernel α (x j) (x k)) =
      ∫ s in Set.Ioi (0 : ℝ), F s := by
    have hsum_j : ∀ j, (∑ k, ∫ s in Set.Ioi (0 : ℝ), g j k s) =
        ∫ s in Set.Ioi (0 : ℝ), ∑ k, g j k s :=
      fun j ↦ (integral_finsetSum _ fun k _ ↦ hg_int j k).symm
    simp_rw [maternOneKernel_eq_gaussianScaleMixture hα, ← integral_const_mul]
    change (∑ j, ∑ k, ∫ s in Set.Ioi (0 : ℝ), g j k s) = ∫ s in Set.Ioi (0 : ℝ), F s
    simp_rw [hsum_j]
    exact (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  have hF_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < F s := fun s hs ↦ by
    have hs_pos : 0 < s := hs
    have hgauss := (Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := V) hs)).2 N x hx c hc
    have hws : 0 < w s := by dsimp [w]; positivity
    rw [show F s = w s * ∑ j, ∑ k, c j * c k * RadialBasis.gaussianKernel s (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos hws hgauss
  rw [hquad, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (hF_pos s hs).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun s hs ↦ ⟨(hF_pos s (lt_trans zero_lt_one hs.1)).ne',
      lt_trans zero_lt_one hs.1⟩)

/-- For $\alpha > 0$ and pairwise distinct nodes $x_0, \dots, x_{n-1} \in \mathbb{R}^d$, the
Matérn-1 kernel matrix `maternOneMatrix α x` is positive definite. -/
theorem posDef_maternOneMatrix {d n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (maternOneMatrix α x).PosDef :=
  (isStrictlyPosDefKernel_maternOneKernel hα).posDef_of_injective hx

/-- The quadratic coefficient $(2\gamma - 1)/4$ in the small-argument expansion of
$z K_1(z)$, expressed via Euler's constant
$\gamma = \int_0^1 \frac{1 - e^{-u}}{u}\,\mathrm{d}u - \int_1^\infty \frac{e^{-t}}{t}\,\mathrm{d}t$.
-/
noncomputable def maternOneAsympConst : ℝ :=
  (2 * ((∫ u in Set.Ioc 0 1, (1 - Real.exp (-u)) / u) -
    ∫ t in Set.Ioi 1, Real.exp (-t) / t) - 1) / 4

/-- Definitional formula for `maternOneAsympConst`. -/
theorem maternOneAsympConst_def :
    maternOneAsympConst =
      (2 * ((∫ u in Set.Ioc 0 1, (1 - Real.exp (-u)) / u) -
        ∫ t in Set.Ioi 1, Real.exp (-t) / t) - 1) / 4 :=
  rfl

private lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

private lemma one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_sub_one_add_nonneg {x : ℝ} : 0 ≤ Real.exp (-x) - 1 + x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_sub_one_add_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - 1 + x ≤ x := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma exp_neg_sub_one_add_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - 1 + x ≤ x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y ↦ y ^ 2 / 2 - (Real.exp (-y) - 1 + y)
  have hderiv : ∀ y : ℝ, HasDerivAt f (y + Real.exp (-y) - 1) y := fun y ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1 + s) (-Real.exp (-y) + 1) y := by
      convert ((hasDerivAt_neg y).exp.sub_const 1).add (hasDerivAt_id y) using 1
      · ext s; rfl
      · ring
    convert h1.sub h2 using 1; ring
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt)
    (fun y _ ↦ by rw [(hderiv y).deriv]; linarith [Real.add_one_le_exp (-y)])
    Set.self_mem_Ici hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, add_zero] at h0
  linarith

private lemma exp_neg_div_sub_one_add_nonneg {a t : ℝ} :
    0 ≤ Real.exp (-a / t) - 1 + a / t := by
  rw [neg_div]; exact exp_neg_sub_one_add_nonneg

private lemma exp_neg_div_sub_one_add_le_of_one_le {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    Real.exp (-a / t) - 1 + a / t ≤ a ^ 2 / 2 := by
  rw [neg_div]
  exact (exp_neg_sub_one_add_le_sq_div_two
    (div_nonneg ha (zero_lt_one.trans_le ht).le)).trans (by gcongr; exact div_le_self ha ht)

private lemma continuousOn_exp_neg_div_sub_one (a : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-a / t) - 1) (Set.Ioi 0) := fun _ ht ↦
  ContinuousAt.continuousWithinAt
    ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id (ne_of_gt ht))).sub_const 1)

private lemma continuousOn_exp_neg_div_sub_one_add (a : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-a / t) - 1 + a / t) (Set.Ioi 0) := fun t ht ↦
  (continuousOn_exp_neg_div_sub_one a t ht).add
    (ContinuousAt.continuousWithinAt (continuousAt_const.div continuousAt_id (ne_of_gt ht)))

private lemma integrableOn_exp_neg_div_sub_one_Ioc {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a / t) - 1) (Set.Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (((continuousOn_exp_neg_div_sub_one a).mono
      Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_sub_comm, neg_div,
    abs_of_nonneg (one_sub_exp_neg_nonneg (div_nonneg ha ht.1.le))]
  linarith [Real.exp_pos (-(a / t))]

private lemma integrableOn_one_sub_exp_div_Ioc :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - Real.exp (-s)).continuousAt.div
        continuousAt_id (ne_of_gt hu.1)).continuousWithinAt) measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (div_nonneg (one_sub_exp_neg_nonneg hu.1.le) hu.1.le), div_le_one hu.1]
  exact one_sub_exp_neg_le

private lemma integrableOn_exp_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul a⁻¹).mono'
    (ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).continuousAt.div
        continuousAt_id (ne_of_gt (ha.trans ht))).continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (ha.trans ht).le),
    div_eq_mul_inv, mul_comm (Real.exp (-t)) t⁻¹]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (le_of_lt ht)) (Real.exp_pos _).le

private lemma integrableOn_one_sub_exp_mul_rem {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t))
      (Set.Ioc 0 1) := by
  refine (integrableOn_const (C := a) (hs := measure_Ioc_lt_top.ne)).mono'
    (((by fun_prop : Continuous fun s : ℝ ↦ 1 - Real.exp (-s)).continuousOn.mul
      ((continuousOn_exp_neg_div_sub_one_add a).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_exp_neg_nonneg ht.1.le)
    exp_neg_div_sub_one_add_nonneg)]
  calc (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t)
      ≤ t * (a / t) := mul_le_mul one_sub_exp_neg_le
        (by rw [neg_div]; exact exp_neg_sub_one_add_le_self (div_nonneg ha ht.1.le))
        exp_neg_div_sub_one_add_nonneg ht.1.le
    _ = a := mul_div_cancel₀ a ht.1.ne'

private lemma integrableOn_exp_neg_mul_rem {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-a / t) - 1 + a / t)) (Set.Ioi 1) := by
  refine ((integrableOn_exp_neg_Ioi 1).const_mul (a ^ 2 / 2)).mono'
    (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).continuousOn.mul
      ((continuousOn_exp_neg_div_sub_one_add a).mono
        (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le exp_neg_div_sub_one_add_nonneg)]
  nlinarith [Real.exp_pos (-t), exp_neg_div_sub_one_add_le_of_one_le ha ht.le]

private lemma integral_Ioc_exp_neg_div_sub_one {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-a / t) - 1) =
      (Real.exp (-a) - 1) - a * ∫ s in Set.Ioi a, Real.exp (-s) / s := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-a / t) - 1
  have hf_int : IntegrableOn f (Set.Ioc 0 1) := integrableOn_exp_neg_div_sub_one_Ioc ha.le
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, f t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, f t)) := by
    refine Tendsto.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [intervalIntegral.integral_of_le hε.2.le,
        ← Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hε.1.le),
        ← setIntegral_indicator measurableSet_Ioc]) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun ε ↦
        (hf_int.indicator (measurableSet_Ioc (a := ε) (b := 1))).aestronglyMeasurable) ?_
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      by_cases htε : t ∈ Set.Ioc ε 1
      · rw [Set.indicator_of_mem htε, abs_sub_comm, neg_div,
          abs_of_nonneg (one_sub_exp_neg_nonneg (div_nonneg ha.le ht.1.le))]
        linarith [Real.exp_pos (-(a / t))]
      · simp [htε]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hev : (fun ε : ℝ ↦ (Set.Ioc ε 1).indicator f t) =ᶠ[𝓝[>] 0] fun _ ↦ f t := by
        filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
        exact Set.indicator_of_mem (show t ∈ Set.Ioc ε 1 from ⟨hε.2, ht.2⟩) f
      exact tendsto_const_nhds.congr' hev.symm
  let G : ℝ → ℝ := fun u ↦ ∫ s in a..u, Real.exp (-s) / s
  have hG_deriv : ∀ u : ℝ, 0 < u → HasDerivAt G (Real.exp (-u) / u) u := fun u hu ↦ by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-s) / s) (Set.Ioi 0) := fun s hs ↦
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).continuousAt.div
        continuousAt_id (ne_of_gt hs)).continuousWithinAt
    have hint_au : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) / s) volume a u :=
      (hcont.mono fun s hs ↦ by
        rcases le_total a u with hau | hua
        · rw [Set.uIcc_of_le hau] at hs; exact ha.trans_le hs.1
        · rw [Set.uIcc_of_ge hua] at hs; exact hu.trans_le hs.1).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_au
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi u hu)
      ((hcont u hu).continuousAt (isOpen_Ioi.mem_nhds hu))
  have h_ibp : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ t in ε..1, f t =
        (Real.exp (-a) - 1) - ε * (Real.exp (-a / ε) - 1) - a * G (a / ε) := fun ε hε ↦ by
    let F : ℝ → ℝ := fun t ↦ t * f t + a * G (a / t)
    have hF_deriv : ∀ t ∈ Set.uIcc ε 1, HasDerivAt F (f t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hε.2.le] at ht
      have ht_pos : 0 < t := hε.1.trans_le ht.1
      have hf_d : HasDerivAt f ((a / t ^ 2) * Real.exp (-a / t)) t := by
        simpa [f, mul_comm, div_eq_mul_inv] using
          (((hasDerivAt_inv ht_pos.ne').const_mul (-a)).congr_deriv (by ring)).exp.sub_const 1
      have h1 : HasDerivAt (fun s : ℝ ↦ s * f s) (f t + a * (Real.exp (-a / t) / t)) t :=
        ((hasDerivAt_id t).mul hf_d).congr_deriv (by simp only [id_eq]; field_simp [ht_pos.ne'])
      have hdiv : HasDerivAt (fun s : ℝ ↦ a / s) (-a / t ^ 2) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv ht_pos.ne').const_mul a).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ a * G (a / s)) (-a * (Real.exp (-a / t) / t)) t :=
        (((hG_deriv (a / t) (div_pos ha ht_pos)).comp t hdiv).const_mul a).congr_deriv
          (by field_simp [ha.ne', ht_pos.ne'])
      convert h1.add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((continuousOn_exp_neg_div_sub_one a).mono fun t ht ↦ by
        rw [Set.uIcc_of_le hε.2.le] at ht; exact hε.1.trans_le ht.1).intervalIntegrable]
    simp only [F, f, G, div_one, intervalIntegral.integral_same, mul_zero, add_zero, one_mul]
    ring
  have hlim_G : Tendsto (fun ε : ℝ ↦ a * G (a / ε)) (𝓝[>] 0)
      (𝓝 (a * ∫ s in Set.Ioi a, Real.exp (-s) / s)) := by
    have htop : Tendsto (fun ε : ℝ ↦ a / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    exact (intervalIntegral_tendsto_integral_Ioi a (integrableOn_exp_div_Ioi ha) htop).const_mul a
  have hlim_bd : Tendsto (fun ε : ℝ ↦ ε * (Real.exp (-a / ε) - 1)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := id) ?_ continuousAt_id.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε, abs_sub_comm, neg_div,
      abs_of_nonneg (one_sub_exp_neg_nonneg (div_nonneg ha.le hε.le))]
    have hexp : 0 < Real.exp (-(a / ε)) := Real.exp_pos _
    simp only [id_eq]; nlinarith
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ (Real.exp (-a) - 1) - ε * (Real.exp (-a / ε) - 1) - a * G (a / ε))
      (𝓝[>] 0) (𝓝 ((Real.exp (-a) - 1) - a * ∫ s in Set.Ioi a, Real.exp (-s) / s)) := by
    simpa using (tendsto_const_nhds.sub hlim_bd).sub hlim_G
  have h_ev :
      (fun ε : ℝ ↦ (Real.exp (-a) - 1) - ε * (Real.exp (-a / ε) - 1) - a * G (a / ε)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ t in ε..1, f t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact (h_ibp ε hε).symm
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' h_ev)

private lemma integrableOn_inv_Ioc {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹) (Set.Ioc a 1) :=
  ((continuousOn_inv₀.mono fun s (hs : s ∈ Set.Icc a 1) ↦
    ne_of_gt (ha.trans_le hs.1)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma disjoint_Ioc_Ioc (a : ℝ) : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_lt h2.1).false

private lemma integral_Ioi_exp_div_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ s in Set.Ioi a, Real.exp (-s) / s =
      -Real.log a - ((∫ u in Set.Ioc 0 1, (1 - Real.exp (-u)) / u) -
        ∫ t in Set.Ioi 1, Real.exp (-t) / t) +
        ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u := by
  have hsplit1 : ∫ s in Set.Ioi a, Real.exp (-s) / s =
      (∫ s in Set.Ioc a 1, Real.exp (-s) / s) + ∫ s in Set.Ioi 1, Real.exp (-s) / s := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha1, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((integrableOn_exp_div_Ioi ha).mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_exp_div_Ioi zero_lt_one)]
  have h_rem_int : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (Set.Ioc a 1) :=
    integrableOn_one_sub_exp_div_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha.le)
  have ha1_eq : ∫ s in Set.Ioc a 1, Real.exp (-s) / s =
      -Real.log a - ∫ s in Set.Ioc a 1, (1 - Real.exp (-s)) / s := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ by ring :
        Set.EqOn (fun s : ℝ ↦ Real.exp (-s) / s) (fun s : ℝ ↦ s⁻¹ - (1 - Real.exp (-s)) / s)
          (Set.Ioc a 1)),
      integral_sub (integrableOn_inv_Ioc ha) h_rem_int, ← intervalIntegral.integral_of_le ha1,
      integral_inv_of_pos ha zero_lt_one, one_div, Real.log_inv]
  have hsplit2 : ∫ s in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-s)) / s =
      (∫ s in Set.Ioc 0 a, (1 - Real.exp (-s)) / s) +
        ∫ s in Set.Ioc a 1, (1 - Real.exp (-s)) / s := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le ha1, setIntegral_union (disjoint_Ioc_Ioc a)
      measurableSet_Ioc
      (integrableOn_one_sub_exp_div_Ioc.mono_set (Set.Ioc_subset_Ioc_right ha1)) h_rem_int]
  rw [hsplit1, ha1_eq]
  rw [show ∫ s in Set.Ioc a 1, (1 - Real.exp (-s)) / s =
      (∫ s in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-s)) / s) -
        ∫ s in Set.Ioc 0 a, (1 - Real.exp (-s)) / s by linarith [hsplit2]]
  ring

private lemma integral_Ioi_exp_neg_sub_div_asymp_identity {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t) =
      1 + 4 * maternOneAsympConst * a + a * Real.log a +
        (Real.exp (-a) - 1 + a) -
        a * (∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u) -
        (∫ t in Set.Ioc 0 1, (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t)) +
        (∫ t in Set.Ioi 1, Real.exp (-t) * (Real.exp (-a / t) - 1 + a / t)) := by
  have hexp0_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hexpa_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t - a / t)) (Set.Ioi 0) :=
    hexp0_int.mono' (ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.sub
        (continuousAt_const.div continuousAt_id (ne_of_gt ht)))).continuousWithinAt)
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [div_nonneg ha.le ht.le]))
  have heq_prod : (fun t : ℝ ↦ Real.exp (-t - a / t) - Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-a / t) - 1) := by
    ext t; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have hdiff_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-a / t) - 1))
      (Set.Ioi 0) := by
    rw [← heq_prod]; exact hexpa_int.sub hexp0_int
  have hsub1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t)) - 1 =
      (∫ t in Set.Ioc 0 1, Real.exp (-t) * (Real.exp (-a / t) - 1)) +
        ∫ t in Set.Ioi 1, Real.exp (-t) * (Real.exp (-a / t) - 1) := by
    rw [show (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t)) - 1 =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t)) -
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) by rw [integral_exp_neg_Ioi_zero],
      ← integral_sub hexpa_int hexp0_int, heq_prod,
      ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hdiff_int.mono_set Set.Ioc_subset_Ioi_self)
        (hdiff_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hIoc_eq : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * (Real.exp (-a / t) - 1) =
      (∫ t in Set.Ioc 0 1, Real.exp (-a / t) - 1) +
        a * (∫ t in Set.Ioc 0 1, (1 - Real.exp (-t)) / t) -
        ∫ t in Set.Ioc 0 1, (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t) := by
    have hfun : Set.EqOn (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-a / t) - 1))
        (fun t : ℝ ↦ (Real.exp (-a / t) - 1 + a * ((1 - Real.exp (-t)) / t)) -
          (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t)) (Set.Ioc 0 1) :=
      fun t ht ↦ by field_simp [ht.1.ne']; ring
    have hg12 : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-a / t) - 1 + a * ((1 - Real.exp (-t)) / t)) (Set.Ioc 0 1) := by
      convert (integrableOn_exp_neg_div_sub_one_Ioc ha.le).add
        (integrableOn_one_sub_exp_div_Ioc.const_mul a) using 1
    rw [setIntegral_congr_fun measurableSet_Ioc hfun,
      integral_sub hg12 (integrableOn_one_sub_exp_mul_rem ha.le)]
    have hadd := integral_add (integrableOn_exp_neg_div_sub_one_Ioc ha.le)
      (integrableOn_one_sub_exp_div_Ioc.const_mul a)
    simp only [integral_const_mul] at hadd
    rw [hadd]
  have hIoi_eq : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * (Real.exp (-a / t) - 1) =
      -a * (∫ t in Set.Ioi 1, Real.exp (-t) / t) +
        ∫ t in Set.Ioi 1, Real.exp (-t) * (Real.exp (-a / t) - 1 + a / t) := by
    have hfun : Set.EqOn (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-a / t) - 1))
        (fun t : ℝ ↦ -a * (Real.exp (-t) / t) +
          Real.exp (-t) * (Real.exp (-a / t) - 1 + a / t)) (Set.Ioi 1) := fun _ _ ↦ by ring
    have hadd := integral_add ((integrableOn_exp_div_Ioi zero_lt_one).const_mul (-a))
      (integrableOn_exp_neg_mul_rem ha.le)
    simp only [integral_const_mul] at hadd
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, hadd]
  have hsub2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t) =
      1 + ((∫ t in Set.Ioc 0 1, Real.exp (-t) * (Real.exp (-a / t) - 1)) +
        ∫ t in Set.Ioi 1, Real.exp (-t) * (Real.exp (-a / t) - 1)) := by linarith [hsub1]
  rw [hsub2, hIoc_eq, hIoi_eq, integral_Ioc_exp_neg_div_sub_one ha,
    integral_Ioi_exp_div_eq ha ha1, maternOneAsympConst_def]
  ring

private lemma abs_integral_Ioi_exp_neg_sub_div_approx_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    |(∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t)) -
        (1 + 4 * maternOneAsympConst * a + a * Real.log a)| ≤
      4 * a ^ 2 + (a ^ 2 / 2) * |Real.log a| := by
  have hid := integral_Ioi_exp_neg_sub_div_asymp_identity ha ha1
  set T1 : ℝ := Real.exp (-a) - 1 + a
  set T2 : ℝ := a * ∫ u in Set.Ioc 0 a, (1 - Real.exp (-u)) / u
  set T3 : ℝ := ∫ t in Set.Ioc 0 1, (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t)
  set T4 : ℝ := ∫ t in Set.Ioi 1, Real.exp (-t) * (Real.exp (-a / t) - 1 + a / t)
  have hdiff : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - a / t)) -
      (1 + 4 * maternOneAsympConst * a + a * Real.log a) = T1 - T2 - T3 + T4 := by
    rw [hid]; dsimp only [T1, T2, T3, T4]; ring
  rw [hdiff]
  have hT1 : |T1| ≤ a ^ 2 := by
    rw [abs_of_nonneg exp_neg_sub_one_add_nonneg]
    exact (exp_neg_sub_one_add_le_sq_div_two ha.le).trans (by nlinarith [sq_nonneg a])
  have hT2 : |T2| ≤ a ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg ha.le (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      div_nonneg (one_sub_exp_neg_nonneg hu.1.le) hu.1.le))]
    have hint_le : ∫ u in Set.Ioc (0 : ℝ) a, (1 - Real.exp (-u)) / u ≤ a := by
      nth_rw 2 [← show ∫ _ in Set.Ioc (0 : ℝ) a, (1 : ℝ) = a by simp [ha.le]]
      exact setIntegral_mono_on
        (integrableOn_one_sub_exp_div_Ioc.mono_set (Set.Ioc_subset_Ioc_right ha1))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun u hu ↦ (div_le_one hu.1).mpr one_sub_exp_neg_le
    exact (mul_le_mul_of_nonneg_left hint_le ha.le).trans_eq (sq a).symm
  have hT3 : |T3| ≤ a ^ 2 + (a ^ 2 / 2) * |Real.log a| := by
    let φ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) * (Real.exp (-a / t) - 1 + a / t)
    have hφ_int := integrableOn_one_sub_exp_mul_rem ha.le
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (one_sub_exp_neg_nonneg ht.1.le) exp_neg_div_sub_one_add_nonneg)]
    have hsplit : T3 = (∫ t in Set.Ioc 0 a, φ t) + ∫ t in Set.Ioc a 1, φ t := by
      dsimp only [T3, φ]
      rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le ha1, setIntegral_union (disjoint_Ioc_Ioc a)
        measurableSet_Ioc (hφ_int.mono_set (Set.Ioc_subset_Ioc_right ha1))
        (hφ_int.mono_set (Set.Ioc_subset_Ioc_left ha.le))]
    have h0a : ∫ t in Set.Ioc (0 : ℝ) a, φ t ≤ a ^ 2 := by
      rw [← show ∫ _ in Set.Ioc (0 : ℝ) a, a = a ^ 2 by simp [ha.le, sq]]
      refine setIntegral_mono_on (hφ_int.mono_set (Set.Ioc_subset_Ioc_right ha1))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
      calc φ t ≤ t * (a / t) := mul_le_mul one_sub_exp_neg_le
            (by rw [neg_div]; exact exp_neg_sub_one_add_le_self (div_nonneg ha.le ht.1.le))
            exp_neg_div_sub_one_add_nonneg ht.1.le
        _ = a := mul_div_cancel₀ a ht.1.ne'
    have ha1_bound : ∫ t in Set.Ioc a 1, φ t ≤ (a ^ 2 / 2) * |Real.log a| := by
      have hle : ∫ t in Set.Ioc a 1, φ t ≤ ∫ t in Set.Ioc a 1, (a ^ 2 / 2) * t⁻¹ := by
        refine setIntegral_mono_on (hφ_int.mono_set (Set.Ioc_subset_Ioc_left ha.le))
          ((integrableOn_inv_Ioc ha).const_mul (a ^ 2 / 2)) measurableSet_Ioc fun t ht ↦ ?_
        calc φ t ≤ t * ((a / t) ^ 2 / 2) := mul_le_mul one_sub_exp_neg_le
              (by rw [neg_div]
                  exact exp_neg_sub_one_add_le_sq_div_two (div_nonneg ha.le (ha.trans ht.1).le))
              exp_neg_div_sub_one_add_nonneg (ha.trans ht.1).le
          _ = (a ^ 2 / 2) * t⁻¹ := by field_simp [(ha.trans ht.1).ne']
      rw [integral_const_mul, ← show (∫ t in a..1, t⁻¹) = ∫ t in Set.Ioc a 1, t⁻¹ from
          intervalIntegral.integral_of_le ha1,
        integral_inv_of_pos ha zero_lt_one, one_div, Real.log_inv] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (neg_le_abs (Real.log a)) (by positivity))
    linarith
  have hT4 : |T4| ≤ a ^ 2 := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le exp_neg_div_sub_one_add_nonneg)]
    have hle : T4 ≤ ∫ t in Set.Ioi (1 : ℝ), (a ^ 2 / 2) * Real.exp (-t) := by
      refine setIntegral_mono_on (integrableOn_exp_neg_mul_rem ha.le)
        ((integrableOn_exp_neg_Ioi 1).const_mul (a ^ 2 / 2)) measurableSet_Ioi fun t ht ↦ ?_
      nlinarith [Real.exp_pos (-t), exp_neg_div_sub_one_add_le_of_one_le ha.le ht.le]
    rw [integral_const_mul, integral_exp_neg_Ioi 1] at hle
    have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [sq_nonneg a]
  calc |T1 - T2 - T3 + T4|
      ≤ |T1 - T2 - T3| + |T4| := abs_add_le _ _
    _ ≤ (|T1 - T2| + |T3|) + |T4| := by gcongr; exact abs_sub _ _
    _ ≤ ((|T1| + |T2|) + |T3|) + |T4| := by gcongr; exact abs_sub _ _
    _ ≤ ((a ^ 2 + a ^ 2) + (a ^ 2 + (a ^ 2 / 2) * |Real.log a|)) + a ^ 2 := by gcongr
    _ = 4 * a ^ 2 + (a ^ 2 / 2) * |Real.log a| := by ring

/-- **Small-argument pointwise remainder bound for $z K_1(z)$**: for all $z \in (0, 1]$,
$$\left|z K_1(z) - \left(1 + c_M z^2 + \frac{z^2}{2}\log\frac{z}{2}\right)\right|
  \le C z^4 (1 + |\log z|).$$ -/
theorem exists_abs_mul_besselK1_sub_approx_le :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      |z * besselK1 z -
          (1 + maternOneAsympConst * z ^ 2 + (z ^ 2 / 2) * Real.log (z / 2))| ≤
        C * z ^ 4 * (1 + |Real.log z|) := by
  refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := hz.1
  have ha_pos : 0 < z ^ 2 / 4 := by positivity
  have ha1 : z ^ 2 / 4 ≤ 1 := by nlinarith [hz.2]
  have hlog_eq : (z ^ 2 / 4) * Real.log (z ^ 2 / 4) = (z ^ 2 / 2) * Real.log (z / 2) := by
    rw [show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Real.log_pow]; push_cast; ring
  have hlog_abs : |Real.log (z ^ 2 / 4)| ≤ 2 * (1 + |Real.log z|) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    rw [show Real.log (z ^ 2 / 4) = 2 * Real.log z - Real.log 4 by
      rw [Real.log_div (pow_ne_zero 2 hz_pos.ne') (by norm_num), Real.log_pow]; push_cast; ring]
    calc |2 * Real.log z - Real.log 4|
        ≤ |2 * Real.log z| + |Real.log 4| := abs_sub _ _
      _ = 2 * |Real.log z| + Real.log 4 := by
          rw [abs_mul, abs_of_pos zero_lt_two,
            abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]
      _ ≤ 2 * (1 + |Real.log z|) := by linarith
  have hmain := abs_integral_Ioi_exp_neg_sub_div_approx_le ha_pos ha1
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - (z ^ 2 / 4) / t)) = z * besselK1 z := by
    rw [mul_besselK1_eq_integral hz_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
  rw [hint_eq, show 4 * maternOneAsympConst * (z ^ 2 / 4) = maternOneAsympConst * z ^ 2 by ring,
    hlog_eq] at hmain
  refine hmain.trans ?_
  calc 4 * (z ^ 2 / 4) ^ 2 + ((z ^ 2 / 4) ^ 2 / 2) * |Real.log (z ^ 2 / 4)|
      ≤ 4 * (z ^ 2 / 4) ^ 2 + ((z ^ 2 / 4) ^ 2 / 2) * (2 * (1 + |Real.log z|)) := by gcongr
    _ = (1 / 4 : ℝ) * z ^ 4 + (1 / 16 : ℝ) * z ^ 4 * (1 + |Real.log z|) := by ring
    _ ≤ (1 / 4 : ℝ) * z ^ 4 * (1 + |Real.log z|) +
          (1 / 16 : ℝ) * z ^ 4 * (1 + |Real.log z|) :=
        add_le_add (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log z)]))
          le_rfl
    _ ≤ 1 * z ^ 4 * (1 + |Real.log z|) := by nlinarith [pow_pos hz_pos 4, abs_nonneg (Real.log z)]

/-- **Asymptotic expansion of $z K_1(z)$ as $z \to 0^+$**:
$$z K_1(z) - \left(1 + c_M z^2 + \frac{z^2}{2}\log\frac{z}{2}\right)
  = O(z^4 \log z) \qquad (z \to 0^+).$$ -/
theorem isBigO_mul_besselK1_sub_approx :
    (fun z : ℝ ↦
        z * besselK1 z - (1 + maternOneAsympConst * z ^ 2 + (z ^ 2 / 2) * Real.log (z / 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun z : ℝ ↦ z ^ 4 * Real.log z) := by
  obtain ⟨C, _, hC⟩ := exists_abs_mul_besselK1_sub_approx_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1 : ℝ))] with z hz
  have hz_pos : 0 < z := hz.1
  have hlog_neg : Real.log z ≤ -1 := by
    simpa [Real.log_exp] using (Real.log_lt_log hz_pos hz.2).le
  have h1_le : 1 + |Real.log z| ≤ 2 * |Real.log z| := by
    rw [abs_of_neg (by linarith)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz_pos 4)]
  calc |z * besselK1 z - (1 + maternOneAsympConst * z ^ 2 + (z ^ 2 / 2) * Real.log (z / 2))|
      ≤ C * z ^ 4 * (1 + |Real.log z|) :=
        hC z ⟨hz_pos, (hz.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le⟩
    _ ≤ C * z ^ 4 * (2 * |Real.log z|) := by gcongr
    _ = 2 * C * (z ^ 4 * |Real.log z|) := by ring

/-! ### 3. Gaussian Kriging Conditionals and Exact Inverse Cholesky Factor -/

/-- Principal submatrix $K_{s, s}$ indexed by a subset `s : Finset (Fin n)`. -/
def principalSubmatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    Matrix s s ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- Definitional formula for `principalSubmatrix`. -/
theorem principalSubmatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    principalSubmatrix K s = K.submatrix Subtype.val Subtype.val :=
  rfl

@[simp, grind =]
theorem principalSubmatrix_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (i j : s) :
    principalSubmatrix K s i j = K i.1 j.1 :=
  rfl

/-- Every principal submatrix of a positive-definite real matrix is positive definite. -/
theorem posDef_principalSubmatrix {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (s : Finset (Fin n)) :
    (principalSubmatrix K s).PosDef :=
  hK.submatrix Subtype.val_injective

/-- The prefix index set $\{i : \mathrm{Fin}\ n \mid i < j\}$ of predecessors of $j$. -/
def prefixIndices {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i < j)

/-- Definitional formula for `prefixIndices`. -/
theorem prefixIndices_def {n : ℕ} (j : Fin n) :
    prefixIndices j = Finset.univ.filter (fun i ↦ i < j) :=
  rfl

@[simp, grind =]
theorem mem_prefixIndices {n : ℕ} (j i : Fin n) :
    i ∈ prefixIndices j ↔ i < j := by
  simp [prefixIndices_def]

private lemma symm_of_posDef {m : Type*} {M : Matrix m m ℝ}
    (hM : M.PosDef) (i j : m) : M i j = M j i := by
  simpa using hM.isHermitian.apply j i

private noncomputable def subsetKrigingWeights {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (j : Fin n) : s → ℝ :=
  (principalSubmatrix K s)⁻¹ *ᵥ fun i : s ↦ K i.1 j

private noncomputable def subsetCondVariance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (j : Fin n) : ℝ :=
  K j j - dotProduct (fun i : s ↦ K j i.1) (subsetKrigingWeights K s j)

private def residualVec {n : ℕ} (s : Finset (Fin n)) (j : Fin n) (w : s → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if i = j then 1 else if h : i ∈ s then -w ⟨i, h⟩ else 0

private lemma residualVec_ne_zero {n : ℕ} (s : Finset (Fin n)) (j : Fin n) (w : s → ℝ) :
    residualVec s j w ≠ 0 := fun h0 ↦ by
  have hj := congrFun h0 j
  simp [residualVec] at hj

private lemma sum_mul_residualVec {n : ℕ} {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    (w : s → ℝ) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a * residualVec s j w a = f j - ∑ i : s, f i.1 * w i := by
  have hsub : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      a ∉ insert j s → f a * residualVec s j w a = 0 := fun a _ ha ↦ by
    simp only [Finset.mem_insert, not_or] at ha
    simp [residualVec, ha.1, ha.2]
  rw [← Finset.sum_subset (Finset.subset_univ (insert j s)) hsub, Finset.sum_insert hj]
  have hj_val : f j * residualVec s j w j = f j := by simp [residualVec]
  have hs_val : ∑ a ∈ s, f a * residualVec s j w a = -∑ i : s, f i.1 * w i := by
    rw [← Finset.sum_coe_sort s, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [residualVec, show i.1 ≠ j from fun h ↦ hj (h ▸ i.2), i.2]
  rw [hj_val, hs_val, sub_eq_add_neg]

private lemma mulVec_residualVec_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) (w : s → ℝ) (b : Fin n) :
    (K *ᵥ residualVec s j w) b = K b j - ∑ i : s, K b i.1 * w i :=
  sum_mul_residualVec hj w (K b)

private lemma dotProduct_residualVec_mulVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    {s' : Finset (Fin n)} {k : Fin n} (hk : k ∉ s') (w' : s' → ℝ) (v : Fin n → ℝ) :
    dotProduct (residualVec s' k w') (K *ᵥ v) =
      (K *ᵥ v) k - ∑ b : s', w' b * (K *ᵥ v) b.1 := by
  simp_rw [dotProduct, mul_comm (residualVec s' k w' _)]
  rw [sum_mul_residualVec hk w' (K *ᵥ v)]
  simp_rw [mul_comm ((K *ᵥ v) _)]

private lemma principalSubmatrix_mulVec_subsetKrigingWeights {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (s : Finset (Fin n)) (j : Fin n) :
    principalSubmatrix K s *ᵥ subsetKrigingWeights K s j = fun i : s ↦ K i.1 j := by
  rw [subsetKrigingWeights, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_principalSubmatrix hK s).isUnit),
    Matrix.one_mulVec]

private lemma mulVec_residualVec_subsetKrigingWeights_mem {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) (b : s) :
    (K *ᵥ residualVec s j (subsetKrigingWeights K s j)) b.1 = 0 := by
  rw [mulVec_residualVec_apply K hj]
  have hmul := congrFun (principalSubmatrix_mulVec_subsetKrigingWeights hK s j) b
  rw [Matrix.mulVec, dotProduct] at hmul
  simp only [principalSubmatrix_apply] at hmul
  linarith

private lemma quadForm_residualVec_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) (w : s → ℝ) :
    dotProduct (residualVec s j w) (K *ᵥ residualVec s j w) =
      K j j - 2 * dotProduct (fun i : s ↦ K j i.1) w +
        dotProduct w (principalSubmatrix K s *ᵥ w) := by
  rw [dotProduct_residualVec_mulVec K hj, mulVec_residualVec_apply K hj]
  simp_rw [mulVec_residualVec_apply K hj]
  simp only [dotProduct, Matrix.mulVec, principalSubmatrix_apply, mul_sub, Finset.sum_sub_distrib]
  have hsym : ∑ b : s, w b * K b.1 j = ∑ i : s, K j i.1 * w i :=
    Finset.sum_congr rfl fun b _ ↦ by rw [symm_of_posDef hK b.1 j, mul_comm]
  linarith

private lemma subsetKrigingWeights_mmse_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {s : Finset (Fin n)} (j : Fin n) (w : s → ℝ) :
    K j j - 2 * dotProduct (fun i : s ↦ K j i.1) w +
        dotProduct w (principalSubmatrix K s *ᵥ w) =
      subsetCondVariance K s j +
        dotProduct (w - subsetKrigingWeights K s j)
          (principalSubmatrix K s *ᵥ (w - subsetKrigingWeights K s j)) := by
  let A := principalSubmatrix K s
  let lam := subsetKrigingWeights K s j
  let b : s → ℝ := fun i ↦ K j i.1
  have hA : A.PosDef := posDef_principalSubmatrix hK s
  have hAlam : A *ᵥ lam = b := by
    ext i
    rw [congrFun (principalSubmatrix_mulVec_subsetKrigingWeights hK s j) i]
    exact symm_of_posDef hK i.1 j
  have hsym_cross : dotProduct lam (A *ᵥ w) = dotProduct b w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq, hAlam]
  have hquad : dotProduct (w - lam) (A *ᵥ (w - lam)) =
      dotProduct w (A *ᵥ w) - 2 * dotProduct b w + dotProduct b lam := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAlam, hsym_cross,
      dotProduct_comm w b, dotProduct_comm lam b]
    ring
  change K j j - 2 * dotProduct b w + dotProduct w (A *ᵥ w) =
    (K j j - dotProduct b lam) + dotProduct (w - lam) (A *ᵥ (w - lam))
  rw [hquad]; ring

private lemma quadForm_residualVec_subsetKrigingWeights {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) :
    dotProduct (residualVec s j (subsetKrigingWeights K s j))
      (K *ᵥ residualVec s j (subsetKrigingWeights K s j)) = subsetCondVariance K s j := by
  rw [quadForm_residualVec_eq hK hj, subsetKrigingWeights_mmse_eq hK j,
    sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]

private lemma subsetCondVariance_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) :
    0 < subsetCondVariance K s j := by
  have hpos := hK.dotProduct_mulVec_pos (residualVec_ne_zero s j (subsetKrigingWeights K s j))
  rwa [star_trivial, quadForm_residualVec_subsetKrigingWeights hK hj] at hpos

private lemma transpose_mul_mul_apply_of_residualVec {n : ℕ}
    (K U : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Finset (Fin n))
    (w : ∀ j, σ j → ℝ) (c : Fin n → ℝ)
    (hU : ∀ i j, U i j = (Real.sqrt (c j))⁻¹ * residualVec (σ j) j (w j) i)
    (k j : Fin n) :
    (Uᵀ * K * U) k j =
      ((Real.sqrt (c k))⁻¹ * (Real.sqrt (c j))⁻¹) *
        dotProduct (residualVec (σ k) k (w k)) (K *ᵥ residualVec (σ j) j (w j)) := by
  have hcol : ∀ x : Fin n,
      (K * U) x j = (Real.sqrt (c j))⁻¹ * (K *ᵥ residualVec (σ j) j (w j)) x := fun x ↦ by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hU i j]; ring
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Matrix.transpose_apply, hU x k, hcol x]; ring

private lemma transpose_mul_mul_diag_of_residualVec {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (U : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n))
    (hU : ∀ i j, U i j =
      (Real.sqrt (subsetCondVariance K (σ j) j))⁻¹ *
        residualVec (σ j) j (subsetKrigingWeights K (σ j) j) i)
    {j : Fin n} (hj : j ∉ σ j) :
    (Uᵀ * K * U) j j = 1 := by
  rw [transpose_mul_mul_apply_of_residualVec K U σ (fun a ↦ subsetKrigingWeights K (σ a) a)
    (fun a ↦ subsetCondVariance K (σ a) a) hU j j,
    quadForm_residualVec_subsetKrigingWeights hK hj]
  have hc_pos : 0 < subsetCondVariance K (σ j) j := subsetCondVariance_pos hK hj
  rw [← mul_inv, Real.mul_self_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']

/-- The exact Gaussian Kriging prediction weight vector
$\bm{\lambda}_j = K_{<j, <j}^{-1} K_{<j, j}$ for predicting coordinate $j$ from
predecessors $\{i \mid i < j\}$. -/
noncomputable def krigingWeights {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    prefixIndices j → ℝ :=
  (principalSubmatrix K (prefixIndices j))⁻¹ *ᵥ fun i : prefixIndices j ↦ K i.1 j

/-- Definitional formula for `krigingWeights`. -/
theorem krigingWeights_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    krigingWeights K j =
      (principalSubmatrix K (prefixIndices j))⁻¹ *ᵥ fun i : prefixIndices j ↦ K i.1 j :=
  rfl

private lemma krigingWeights_eq_subset {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    krigingWeights K j = subsetKrigingWeights K (prefixIndices j) j := rfl

/-- The exact Gaussian conditional variance
$\sigma_j^2 = K_{j,j} - K_{j, <j} \bm{\lambda}_j$ given $\{i \mid i < j\}$. -/
noncomputable def condVariance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  K j j - dotProduct (fun i : prefixIndices j ↦ K j i.1) (krigingWeights K j)

/-- Definitional formula for `condVariance`. -/
theorem condVariance_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    condVariance K j =
      K j j - dotProduct (fun i : prefixIndices j ↦ K j i.1) (krigingWeights K j) :=
  rfl

private lemma condVariance_eq_subset {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    condVariance K j = subsetCondVariance K (prefixIndices j) j := rfl

/-- Strict positivity of the conditional variance `condVariance K j` for positive-definite `K`. -/
theorem condVariance_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (j : Fin n) :
    0 < condVariance K j := by
  rw [condVariance_eq_subset]; exact subsetCondVariance_pos hK (by simp)

/-- **Quadratic MMSE decomposition for Gaussian Kriging**: for every candidate weight vector
$w$ on `prefixIndices j`,
$$K_{j,j} - 2 K_{j, <j} w + w^\top K_{<j, <j} w
  = \mathrm{condVariance}(K, j) +
    (w - \bm{\lambda}_j)^\top K_{<j, <j} (w - \bm{\lambda}_j).$$ -/
theorem krigingWeights_mmse_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (j : Fin n) (w : prefixIndices j → ℝ) :
    K j j - 2 * dotProduct (fun i : prefixIndices j ↦ K j i.1) w +
        dotProduct w (principalSubmatrix K (prefixIndices j) *ᵥ w) =
      condVariance K j +
        dotProduct (w - krigingWeights K j)
          (principalSubmatrix K (prefixIndices j) *ᵥ (w - krigingWeights K j)) := by
  rw [condVariance_eq_subset, krigingWeights_eq_subset]; exact subsetKrigingWeights_mmse_eq hK j w

/-- **MMSE optimality of Kriging weights**: `krigingWeights K j` minimizes the prediction error
quadratic form over all weight vectors on `prefixIndices j`. -/
theorem condVariance_le_mmse {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (j : Fin n) (w : prefixIndices j → ℝ) :
    condVariance K j ≤
      K j j - 2 * dotProduct (fun i : prefixIndices j ↦ K j i.1) w +
        dotProduct w (principalSubmatrix K (prefixIndices j) *ᵥ w) := by
  rw [krigingWeights_mmse_eq hK j w]
  have hnonneg :=
    (posDef_principalSubmatrix hK (prefixIndices j)).posSemidef.dotProduct_mulVec_nonneg
      (w - krigingWeights K j)
  rw [star_trivial] at hnonneg; linarith

/-- The exact upper-triangular inverse Cholesky factor $U$ of $K$, with diagonal
$U_{j,j} = (\mathrm{condVariance}(K, j))^{-1/2}$ and off-diagonal entries
$U_{i,j} = -(\mathrm{condVariance}(K, j))^{-1/2} (\bm{\lambda}_j)_i$ for $i < j$. -/
noncomputable def exactInvCholesky {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (Real.sqrt (condVariance K j))⁻¹
    else if h : i < j then
      -(Real.sqrt (condVariance K j))⁻¹ *
        krigingWeights K j ⟨i, (mem_prefixIndices j i).mpr h⟩
    else 0

/-- Definitional formula for `exactInvCholesky`. -/
theorem exactInvCholesky_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    exactInvCholesky K =
      Matrix.of fun i j ↦
        if i = j then (Real.sqrt (condVariance K j))⁻¹
        else if h : i < j then
          -(Real.sqrt (condVariance K j))⁻¹ *
            krigingWeights K j ⟨i, (mem_prefixIndices j i).mpr h⟩
        else 0 :=
  rfl

private lemma exactInvCholesky_apply_eq_residualVec {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    exactInvCholesky K i j =
      (Real.sqrt (subsetCondVariance K (prefixIndices j) j))⁻¹ *
        residualVec (prefixIndices j) j (subsetKrigingWeights K (prefixIndices j) j) i := by
  rw [exactInvCholesky_def, Matrix.of_apply, residualVec, ← condVariance_eq_subset,
    ← krigingWeights_eq_subset]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hlt : i < j
    · simp [hij, hlt, (mem_prefixIndices j i).mpr hlt]
    · simp [hij, hlt]

/-- `exactInvCholesky K` is upper triangular. -/
theorem isUpperTriangular_exactInvCholesky {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (exactInvCholesky K).IsUpperTriangular := by
  intro i j hji
  have hne : i ≠ j := ne_of_gt hji
  have hij : ¬ i < j := lt_asymm hji
  simp [exactInvCholesky_def, hne, hij]

/-- Every diagonal entry of `exactInvCholesky K` is strictly positive when `K.PosDef`. -/
theorem exactInvCholesky_diag_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (j : Fin n) :
    0 < exactInvCholesky K j j := by
  rw [exactInvCholesky_def, Matrix.of_apply, ite_eq_left rfl]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (condVariance_pos hK j))

/-- `exactInvCholesky K` is an invertible matrix when `K.PosDef`. -/
theorem isUnit_exactInvCholesky {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) :
    IsUnit (exactInvCholesky K) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_exactInvCholesky K), isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (exactInvCholesky_diag_pos hK j).ne'

private lemma dotProduct_residualVec_prefix_of_lt {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {k j : Fin n} (hkj : k < j) :
    dotProduct (residualVec (prefixIndices k) k (krigingWeights K k))
      (K *ᵥ residualVec (prefixIndices j) j (krigingWeights K j)) = 0 := by
  have hk_notMem : k ∉ prefixIndices k := by simp
  have hj_notMem : j ∉ prefixIndices j := by simp
  rw [dotProduct_residualVec_mulVec K hk_notMem, krigingWeights_eq_subset K j]
  simp [mulVec_residualVec_subsetKrigingWeights_mem hK hj_notMem
      ⟨k, (mem_prefixIndices j k).mpr hkj⟩,
    fun b : prefixIndices k ↦ mulVec_residualVec_subsetKrigingWeights_mem hK hj_notMem
      ⟨b.1, (mem_prefixIndices j b.1).mpr (((mem_prefixIndices k b.1).mp b.2).trans hkj)⟩]

private lemma dotProduct_residualVec_prefix_of_ne {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {k j : Fin n} (hkj : k ≠ j) :
    dotProduct (residualVec (prefixIndices k) k (krigingWeights K k))
      (K *ᵥ residualVec (prefixIndices j) j (krigingWeights K j)) = 0 := by
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · exact dotProduct_residualVec_prefix_of_lt hK hlt
  · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hK.isHermitian).eq, dotProduct_comm]
    exact dotProduct_residualVec_prefix_of_lt hK hgt

/-- **Exact whitening / inverse Cholesky orthogonality**: for `K.PosDef`,
$U^\top K U = I$ where $U = \mathrm{exactInvCholesky}(K)$. -/
theorem exactInvCholesky_transpose_mul_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) :
    (exactInvCholesky K)ᵀ * K * exactInvCholesky K = 1 := by
  ext k j
  by_cases hkj : k = j
  · subst hkj; rw [Matrix.one_apply_eq]
    exact transpose_mul_mul_diag_of_residualVec hK (exactInvCholesky K) prefixIndices
      (exactInvCholesky_apply_eq_residualVec K) (by simp)
  · rw [Matrix.one_apply_ne hkj,
      transpose_mul_mul_apply_of_residualVec K (exactInvCholesky K) prefixIndices
        (krigingWeights K) (condVariance K) (exactInvCholesky_apply_eq_residualVec K) k j,
      dotProduct_residualVec_prefix_of_ne hK hkj, mul_zero]

/-- **Exact inverse Cholesky factorization of the precision matrix**: for `K.PosDef`,
$K^{-1} = U U^\top$ where $U = \mathrm{exactInvCholesky}(K)$. -/
theorem inv_eq_exactInvCholesky_mul_transpose {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) :
    K⁻¹ = exactInvCholesky K * (exactInvCholesky K)ᵀ := by
  let U := exactInvCholesky K
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp (isUnit_exactInvCholesky hK)
  exact Matrix.inv_eq_left_inv (by
    calc (U * Uᵀ) * K
        = (U * Uᵀ) * K * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hU_det, Matrix.mul_one]
      _ = U * (Uᵀ * K * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * 1 * U⁻¹ := by rw [exactInvCholesky_transpose_mul_mul hK]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv U hU_det])

/-! ### 4. Vecchia Sparse Inverse Cholesky Factor -/

/-- The Vecchia Kriging prediction weight vector
$\tilde{\bm{\lambda}}_j = K_{\sigma(j), \sigma(j)}^{-1} K_{\sigma(j), j}$ on a
conditioning subset `σ j : Finset (Fin n)`. -/
noncomputable def vecchiaWeights {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) : (σ j) → ℝ :=
  (principalSubmatrix K (σ j))⁻¹ *ᵥ fun i : σ j ↦ K i.1 j

/-- Definitional formula for `vecchiaWeights`. -/
theorem vecchiaWeights_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) :
    vecchiaWeights K σ j =
      (principalSubmatrix K (σ j))⁻¹ *ᵥ fun i : σ j ↦ K i.1 j :=
  rfl

private lemma vecchiaWeights_eq_subset {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) :
    vecchiaWeights K σ j = subsetKrigingWeights K (σ j) j := rfl

/-- The Vecchia conditional variance
$\tilde{\sigma}_j^2 = K_{j,j} - K_{j, \sigma(j)} \tilde{\bm{\lambda}}_j$ given
`σ j`. -/
noncomputable def vecchiaCondVariance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) : ℝ :=
  K j j - dotProduct (fun i : σ j ↦ K j i.1) (vecchiaWeights K σ j)

/-- Definitional formula for `vecchiaCondVariance`. -/
theorem vecchiaCondVariance_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) :
    vecchiaCondVariance K σ j =
      K j j - dotProduct (fun i : σ j ↦ K j i.1) (vecchiaWeights K σ j) :=
  rfl

private lemma vecchiaCondVariance_eq_subset {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (j : Fin n) :
    vecchiaCondVariance K σ j = subsetCondVariance K (σ j) j := rfl

/-- Strict positivity of the Vecchia conditional variance `vecchiaCondVariance K σ j` whenever
`K.PosDef` and `σ j ⊆ prefixIndices j`. -/
theorem vecchiaCondVariance_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)} {j : Fin n}
    (hσ : ∀ i ∈ σ j, i < j) :
    0 < vecchiaCondVariance K σ j := by
  rw [vecchiaCondVariance_eq_subset]
  exact subsetCondVariance_pos hK fun hj ↦ (lt_irrefl j) (hσ j hj)

/-- **Conditional-variance monotonicity under Vecchia screening**: when `K.PosDef` and
`σ j ⊆ prefixIndices j`, conditioning on the smaller subset `σ j` increases conditional variance:
`condVariance K j ≤ vecchiaCondVariance K σ j`. -/
theorem condVariance_le_vecchiaCondVariance {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)} {j : Fin n}
    (hσ : ∀ i ∈ σ j, i < j) :
    condVariance K j ≤ vecchiaCondVariance K σ j := by
  let u : prefixIndices j → ℝ := fun i ↦
    if h : i.1 ∈ σ j then vecchiaWeights K σ j ⟨i.1, h⟩ else 0
  have hres : residualVec (prefixIndices j) j u =
      residualVec (σ j) j (vecchiaWeights K σ j) := by
    ext a; simp only [residualVec, u]
    by_cases haj : a = j
    · subst haj; simp
    · by_cases haσ : a ∈ σ j
      · simp [haj, (mem_prefixIndices j a).mpr (hσ a haσ), haσ]
      · simp [haj, haσ]
  have h1 : condVariance K j ≤
      dotProduct (residualVec (prefixIndices j) j u)
        (K *ᵥ residualVec (prefixIndices j) j u) := by
    rw [quadForm_residualVec_eq hK (by simp)]; exact condVariance_le_mmse hK j u
  have h2 : dotProduct (residualVec (σ j) j (vecchiaWeights K σ j))
      (K *ᵥ residualVec (σ j) j (vecchiaWeights K σ j)) = vecchiaCondVariance K σ j := by
    rw [vecchiaWeights_eq_subset, vecchiaCondVariance_eq_subset]
    exact quadForm_residualVec_subsetKrigingWeights hK fun hj ↦ (lt_irrefl j) (hσ j hj)
  rw [hres, h2] at h1; exact h1

/-- The Vecchia sparse upper-triangular inverse Cholesky factor $\tilde{U}$ of $K$ relative
to conditioning sets `σ : Fin n → Finset (Fin n)`. -/
noncomputable def vecchiaInvCholesky {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (Real.sqrt (vecchiaCondVariance K σ j))⁻¹
    else if h : i < j ∧ i ∈ σ j then
      -(Real.sqrt (vecchiaCondVariance K σ j))⁻¹ * vecchiaWeights K σ j ⟨i, h.2⟩
    else 0

/-- Definitional formula for `vecchiaInvCholesky`. -/
theorem vecchiaInvCholesky_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) :
    vecchiaInvCholesky K σ =
      Matrix.of fun i j ↦
        if i = j then (Real.sqrt (vecchiaCondVariance K σ j))⁻¹
        else if h : i < j ∧ i ∈ σ j then
          -(Real.sqrt (vecchiaCondVariance K σ j))⁻¹ * vecchiaWeights K σ j ⟨i, h.2⟩
        else 0 :=
  rfl

private lemma vecchiaInvCholesky_apply_eq_residualVec {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) (i j : Fin n) :
    vecchiaInvCholesky K σ i j =
      (Real.sqrt (subsetCondVariance K (σ j) j))⁻¹ *
        residualVec (σ j) j (subsetKrigingWeights K (σ j) j) i := by
  rw [vecchiaInvCholesky_def, Matrix.of_apply, residualVec, ← vecchiaCondVariance_eq_subset,
    ← vecchiaWeights_eq_subset]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hiσ : i ∈ σ j
    · simp [hij, hσ j i hiσ, hiσ]
    · simp [hij, hiσ]

/-- `vecchiaInvCholesky K σ` is upper triangular. -/
theorem isUpperTriangular_vecchiaInvCholesky {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) :
    (vecchiaInvCholesky K σ).IsUpperTriangular := by
  intro i j hji
  have hne : i ≠ j := ne_of_gt hji
  have hij : ¬ i < j := lt_asymm hji
  simp [vecchiaInvCholesky_def, hne, hij]

/-- Every diagonal entry of `vecchiaInvCholesky K σ` is strictly positive when `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`. -/
theorem vecchiaInvCholesky_diag_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) (j : Fin n) :
    0 < vecchiaInvCholesky K σ j j := by
  rw [vecchiaInvCholesky_def, Matrix.of_apply, ite_eq_left rfl]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (vecchiaCondVariance_pos hK (hσ j)))

/-- `vecchiaInvCholesky K σ` is an invertible matrix when `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`. -/
theorem isUnit_vecchiaInvCholesky {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    IsUnit (vecchiaInvCholesky K σ) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_vecchiaInvCholesky K σ),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (vecchiaInvCholesky_diag_pos hK hσ j).ne'

/-- **Symmetric positive definiteness of the Vecchia sparse precision matrix**: when `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`, the Vecchia precision matrix $\tilde{U}\tilde{U}^\top$ is positive
definite. -/
theorem posDef_vecchiaPrecision {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    (vecchiaInvCholesky K σ * (vecchiaInvCholesky K σ)ᵀ).PosDef := by
  let U := vecchiaInvCholesky K σ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun x hx ↦ ?_⟩
  have hU_det : IsUnit Uᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp (isUnit_vecchiaInvCholesky hK hσ)
  have hUx : Uᵀ *ᵥ x ≠ 0 := by
    simpa using
      (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Uᵀ).mpr hU_det)).ne hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hUx
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- **Column sparsity of the Vecchia inverse Cholesky factor**: in every column $j$, the number of
strictly off-diagonal nonzero entries of `vecchiaInvCholesky K σ` is at most $|\sigma(j)|$. -/
theorem card_offDiag_support_vecchiaInvCholesky_le {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Finset (Fin n)) (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≠ j ∧ vecchiaInvCholesky K σ i j ≠ 0).card ≤
      (σ j).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨_, hij, hne⟩
  rw [vecchiaInvCholesky_def, Matrix.of_apply, ite_eq_right hij] at hne
  by_cases h : i < j ∧ i ∈ σ j
  · exact h.2
  · rw [dite_eq_right_iff.mpr fun h' ↦ (h h').elim] at hne; exact (hne rfl).elim

/-- **Gaussian quadratic-form telescoping for the Vecchia precision matrix**: for `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`,
$$y^\top (\tilde{U}\tilde{U}^\top) y =
  \sum_{j=0}^{n-1} \frac{(y_j - \tilde{\bm{\lambda}}_j^\top y_{\sigma(j)})^2}
    {\tilde{\sigma}_j^2}.$$ -/
theorem quadForm_vecchiaPrecision_eq_sum {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) (y : Fin n → ℝ) :
    dotProduct y ((vecchiaInvCholesky K σ * (vecchiaInvCholesky K σ)ᵀ) *ᵥ y) =
      ∑ j : Fin n,
        (y j - dotProduct (vecchiaWeights K σ j) (fun i : σ j ↦ y i.1)) ^ 2 /
          vecchiaCondVariance K σ j := by
  let U := vecchiaInvCholesky K σ
  rw [show dotProduct y ((U * Uᵀ) *ᵥ y) = dotProduct (Uᵀ *ᵥ y) (Uᵀ *ᵥ y) by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose], dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_notMem : j ∉ σ j := fun hj ↦ (lt_irrefl j) (hσ j j hj)
  have hUty : (Uᵀ *ᵥ y) j = (Real.sqrt (vecchiaCondVariance K σ j))⁻¹ *
      (y j - dotProduct (vecchiaWeights K σ j) (fun i : σ j ↦ y i.1)) := by
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ i : Fin n, Uᵀ j i * y i = (Real.sqrt (vecchiaCondVariance K σ j))⁻¹ *
        ∑ i : Fin n, y i * residualVec (σ j) j (vecchiaWeights K σ j) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U]
      rw [Matrix.transpose_apply, vecchiaInvCholesky_apply_eq_residualVec K hσ i j,
        ← vecchiaCondVariance_eq_subset, ← vecchiaWeights_eq_subset]; ring
    rw [hsum, sum_mul_residualVec hj_notMem]; simp [dotProduct, mul_comm]
  rw [hUty]
  have hc_pos : 0 < vecchiaCondVariance K σ j := vecchiaCondVariance_pos hK (hσ j)
  have hsq : (Real.sqrt (vecchiaCondVariance K σ j))⁻¹ *
      (Real.sqrt (vecchiaCondVariance K σ j))⁻¹ = (vecchiaCondVariance K σ j)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc_pos.le]
  rw [div_eq_mul_inv, ← hsq]; ring

/-- Exact recovery of `vecchiaInvCholesky` when conditioning on full prefixes `prefixIndices`:
$\tilde{U} = U$. -/
theorem vecchiaInvCholesky_prefixIndices_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    vecchiaInvCholesky K prefixIndices = exactInvCholesky K := by
  ext i j
  rw [vecchiaInvCholesky_def, exactInvCholesky_def, Matrix.of_apply, Matrix.of_apply]
  change (if i = j then (Real.sqrt (condVariance K j))⁻¹
    else if h : i < j ∧ i ∈ prefixIndices j then
      -(Real.sqrt (condVariance K j))⁻¹ * krigingWeights K j ⟨i, h.2⟩
    else 0) = _
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j
    · simp [hij, hlt, (mem_prefixIndices j i).mpr hlt]
    · simp [hij, hlt]

/-- **Gaussian quadratic-form telescoping for the exact precision matrix $K^{-1}$**:
for `K.PosDef`,
$$y^\top K^{-1} y =
  \sum_{j=0}^{n-1} \frac{(y_j - \bm{\lambda}_j^\top y_{<j})^2}{\sigma_j^2}.$$ -/
theorem quadForm_inv_eq_sum_condVariance {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (y : Fin n → ℝ) :
    dotProduct y (K⁻¹ *ᵥ y) =
      ∑ j : Fin n,
        (y j - dotProduct (krigingWeights K j) (fun i : prefixIndices j ↦ y i.1)) ^ 2 /
          condVariance K j := by
  rw [inv_eq_exactInvCholesky_mul_transpose hK, ← vecchiaInvCholesky_prefixIndices_eq K]
  exact quadForm_vecchiaPrecision_eq_sum hK (fun j i hi ↦ (mem_prefixIndices j i).mp hi) y

/-- **Diagonal normalization of the Vecchia preconditioned covariance**: for `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`, every diagonal entry of $\tilde{U}^\top K \tilde{U}$ equals $1$. -/
theorem diag_vecchiaInvCholesky_transpose_mul_mul {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) (j : Fin n) :
    ((vecchiaInvCholesky K σ)ᵀ * K * vecchiaInvCholesky K σ) j j = 1 :=
  transpose_mul_mul_diag_of_residualVec hK (vecchiaInvCholesky K σ) σ
    (vecchiaInvCholesky_apply_eq_residualVec K hσ) fun hj ↦ (lt_irrefl j) (hσ j j hj)

/-- **Trace identity for the Vecchia preconditioned covariance**: for `K.PosDef` and
`∀ j, ∀ i ∈ σ j, i < j`,
$\mathrm{tr}(\tilde{U}^\top K \tilde{U}) = n$. -/
theorem trace_vecchiaInvCholesky_transpose_mul_mul {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {σ : Fin n → Finset (Fin n)}
    (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    ((vecchiaInvCholesky K σ)ᵀ * K * vecchiaInvCholesky K σ).trace = n := by
  rw [Matrix.trace]; simp [diag_vecchiaInvCholesky_transpose_mul_mul hK hσ]

/-! ### 5. Concrete $3 \times 3$ Matérn-1 Vecchia Cholesky Witness -/

/-- Concrete $3 \times 3$ Matérn-1 Vecchia Cholesky witness on three non-collinear points in
$\mathbb{R}^2$ with conditioning sets of size at most $1$: the Matérn-1 Gram matrix $K$ and
the Vecchia precision matrix $\tilde{U} \tilde{U}^\top$ are both positive definite, $\tilde{U}$ is
upper triangular with at most $1$ nonzero off-diagonal entry per column,
$\mathrm{tr}(\tilde{U}^\top K \tilde{U}) = 3$, and the Vecchia conditional variance at index
$2$ dominates the full Kriging conditional variance. -/
theorem exists_maternOne_vecchiaCholesky_witness :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → Finset (Fin 3)),
      let K := maternOneMatrix 1 x
      let U := vecchiaInvCholesky K σ
      K.PosDef ∧
        U.IsUpperTriangular ∧
        (U * Uᵀ).PosDef ∧
        (∀ j : Fin 3,
          (Finset.univ.filter fun i : Fin 3 ↦ i ≠ j ∧ U i j ≠ 0).card ≤ 1) ∧
        (Uᵀ * K * U).trace = 3 ∧
        condVariance K 2 ≤ vecchiaCondVariance K σ 2 := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  let σ : Fin 3 → Finset (Fin 3) := ![∅, {0}, {0}]
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 h1 ⊢
  have hσ : ∀ j : Fin 3, ∀ i ∈ σ j, i < j := fun j i hi ↦ by
    fin_cases j
    · simp [σ] at hi
    · change i ∈ ({0} : Finset (Fin 3)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide
    · change i ∈ ({0} : Finset (Fin 3)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide
  have hK : (maternOneMatrix 1 x).PosDef := posDef_maternOneMatrix zero_lt_one hx
  exact ⟨x, σ, hK, isUpperTriangular_vecchiaInvCholesky _ σ, posDef_vecchiaPrecision hK hσ,
    fun j ↦ (card_offDiag_support_vecchiaInvCholesky_le (maternOneMatrix 1 x) σ j).trans
      (by fin_cases j <;> simp [σ]),
    by simpa using trace_vecchiaInvCholesky_transpose_mul_mul hK hσ,
    condVariance_le_vecchiaCondVariance hK (hσ 2)⟩

end Papers.arxiv_2608_11462
