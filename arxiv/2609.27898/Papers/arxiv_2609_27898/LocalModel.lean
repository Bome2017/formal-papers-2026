module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27898.CantorSet
public import Papers.arxiv_2609_27898.SmoothTools
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Local Model with Cantor Degeneracy

This module formalizes the convex local model on the unit ball $B^m \subset \mathbb{R}^m$ whose
Hessian is positive definite away from the Cantor-set locus $K = E \times \{0\}$ and has rank
exactly $m - 1$ at every point of $K$:

1. The constant $\varepsilon = 1/100$, the smooth even $[0, 1]$-valued zero-set functions
   `scaledCantorQ` and `paperQ`, and the one-dimensional integrated profile
   $u(t) = \varepsilon \int_0^t (t - s) q(s)\,ds$ with its derivatives, smoothness, parity, and
   quadratic bounds.
2. The orthogonal coordinate splitting $x = t e_0 + y$ of $\mathbb{R}^m$ (`axisVec`, `tCoordCLM`,
   `yProjCLM`) and its inner-product and norm identities.
3. The local model functions $U_0(t, y) = u(t) + \frac{\varepsilon}{2}(4 + t^2)|y|^2$ and
   $U(t, y) = U_0(t, y) - \frac{1}{2}$, their explicit first and second Fréchet derivatives, the
   Schur-complement completing-the-square identity, convexity on $B^m$, strict positive
   definiteness on $B^m \setminus K$, kernel and Hessian rank $m - 1$ on $K$, and the bound
   $0 \le U_0(x) \le 3\varepsilon$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

/-! ### Part 1: Constants, Canonical Choice of `q`, and 1D Function `u` -/

/-- The local model scale constant $\varepsilon = 1/100$. -/
def localEps : ℝ := 1 / 100

/-- Definitional unfolding of `localEps`. -/
theorem localEps_def : localEps = 1 / 100 := by rfl

/-- The local model scale constant $\varepsilon = 1/100$ is strictly positive. -/
theorem localEps_pos : 0 < localEps := by
  rw [localEps_def]
  norm_num

/-- A chosen smooth even $[0, 1]$-valued function on $\mathbb{R}$ whose zero set is
`scaledCantorSet ρ`. -/
def scaledCantorQ (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) : ℝ → ℝ :=
  Classical.choose
    (exists_smooth_even_zeroSet (isClosed_scaledCantorSet hρ₀ hρ₁) (neg_scaledCantorSet hρ₀ hρ₁))

/-- `scaledCantorQ ρ` is smooth on $\mathbb{R}$. -/
theorem contDiff_scaledCantorQ {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ContDiff ℝ ∞ (scaledCantorQ ρ hρ₀ hρ₁) :=
  (Classical.choose_spec (exists_smooth_even_zeroSet
    (isClosed_scaledCantorSet hρ₀ hρ₁) (neg_scaledCantorSet hρ₀ hρ₁))).1

/-- `scaledCantorQ ρ` is an even function on $\mathbb{R}$. -/
theorem scaledCantorQ_even {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (t : ℝ) :
    scaledCantorQ ρ hρ₀ hρ₁ (-t) = scaledCantorQ ρ hρ₀ hρ₁ t :=
  (Classical.choose_spec (exists_smooth_even_zeroSet
    (isClosed_scaledCantorSet hρ₀ hρ₁) (neg_scaledCantorSet hρ₀ hρ₁))).2.1 t

/-- `scaledCantorQ ρ` takes values in $[0, 1]$. -/
theorem scaledCantorQ_bounds {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (t : ℝ) :
    0 ≤ scaledCantorQ ρ hρ₀ hρ₁ t ∧ scaledCantorQ ρ hρ₀ hρ₁ t ≤ 1 :=
  (Classical.choose_spec (exists_smooth_even_zeroSet
    (isClosed_scaledCantorSet hρ₀ hρ₁) (neg_scaledCantorSet hρ₀ hρ₁))).2.2.1 t

/-- The zero set of `scaledCantorQ ρ` equals `scaledCantorSet ρ`. -/
theorem scaledCantorQ_zeroSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    scaledCantorQ ρ hρ₀ hρ₁ ⁻¹' {0} = scaledCantorSet ρ :=
  (Classical.choose_spec (exists_smooth_even_zeroSet
    (isClosed_scaledCantorSet hρ₀ hρ₁) (neg_scaledCantorSet hρ₀ hρ₁))).2.2.2

/-- The canonical smooth even $[0, 1]$-valued function $q$ whose zero set is `cantorE`. -/
def paperQ : ℝ → ℝ :=
  scaledCantorQ (1 / 4) (by norm_num) (by norm_num)

/-- Definitional unfolding of `paperQ`. -/
theorem paperQ_def : paperQ = scaledCantorQ (1 / 4) (by norm_num) (by norm_num) := by rfl

/-- `paperQ` is smooth on $\mathbb{R}$. -/
theorem contDiff_paperQ : ContDiff ℝ ∞ paperQ :=
  contDiff_scaledCantorQ (by norm_num) (by norm_num)

/-- `paperQ` is an even function on $\mathbb{R}$. -/
theorem paperQ_even (t : ℝ) : paperQ (-t) = paperQ t :=
  scaledCantorQ_even (by norm_num) (by norm_num) t

/-- `paperQ` takes values in $[0, 1]$. -/
theorem paperQ_bounds (t : ℝ) : 0 ≤ paperQ t ∧ paperQ t ≤ 1 :=
  scaledCantorQ_bounds (by norm_num) (by norm_num) t

/-- The zero set of `paperQ` equals `cantorE`. -/
theorem paperQ_zeroSet : paperQ ⁻¹' {0} = cantorE := by
  rw [paperQ_def, cantorE_def]
  exact scaledCantorQ_zeroSet (by norm_num) (by norm_num)

/-- The one-dimensional integrated profile $u(t) = \varepsilon \int_0^t (t - s) q(s)\,ds$. -/
def localU1D (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  localEps * ∫ s in (0 : ℝ)..t, (t - s) * q s

/-- Definitional unfolding of `localU1D`. -/
theorem localU1D_def (q : ℝ → ℝ) :
    localU1D q = fun t ↦ localEps * ∫ s in (0 : ℝ)..t, (t - s) * q s := by rfl

/-- Pointwise evaluation of `localU1D`. -/
theorem localU1D_apply (q : ℝ → ℝ) (t : ℝ) :
    localU1D q t = localEps * ∫ s in (0 : ℝ)..t, (t - s) * q s := by rfl

private lemma localU1D_eq_split {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    localU1D q t =
      localEps * (t * (∫ s in (0 : ℝ)..t, q s) - ∫ s in (0 : ℝ)..t, s * q s) := by
  rw [localU1D_apply]
  congr 1
  have h1 : IntervalIntegrable (fun s ↦ t * q s) volume (0 : ℝ) t :=
    (continuous_const.mul hq).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s ↦ s * q s) volume (0 : ℝ) t :=
    (continuous_id.mul hq).intervalIntegrable _ _
  have heq : (fun s ↦ (t - s) * q s) = fun s ↦ t * q s - s * q s := by
    ext s
    ring
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

/-- The first derivative of `localU1D q` at `t` is $\varepsilon \int_0^t q(s)\,ds$. -/
theorem hasDerivAt_localU1D {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (localU1D q) (localEps * ∫ s in (0 : ℝ)..t, q s) t := by
  have hq : Continuous q := hq_smooth.continuous
  have hfun : localU1D q = fun x ↦
      localEps * (x * (∫ s in (0 : ℝ)..x, q s) - ∫ s in (0 : ℝ)..x, s * q s) :=
    funext (localU1D_eq_split hq)
  rw [hfun]
  have hI1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, q s) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter volume (nhds t)) hq.continuousAt
  have hsq : Continuous (fun s : ℝ ↦ s * q s) := continuous_id.mul hq
  have hI2 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, s * q s) (t * q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hsq.intervalIntegrable _ _)
      (hsq.stronglyMeasurableAtFilter volume (nhds t)) hsq.continuousAt
  have hmul : HasDerivAt (fun x ↦ x * ∫ s in (0 : ℝ)..x, q s)
      (1 * (∫ s in (0 : ℝ)..t, q s) + t * q t) t :=
    (hasDerivAt_id t).mul hI1
  have hsub := (hmul.sub hI2).const_mul localEps
  convert hsub using 1
  ring

/-- Formula for `deriv (localU1D q) t`. -/
theorem deriv_localU1D {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) (t : ℝ) :
    deriv (localU1D q) t = localEps * ∫ s in (0 : ℝ)..t, q s :=
  (hasDerivAt_localU1D hq_smooth t).deriv

/-- The second derivative of `localU1D q` at `t` is $\varepsilon q(t)$. -/
theorem hasDerivAt_deriv_localU1D {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (deriv (localU1D q)) (localEps * q t) t := by
  have hq : Continuous q := hq_smooth.continuous
  have hfun : deriv (localU1D q) = fun x ↦ localEps * ∫ s in (0 : ℝ)..x, q s :=
    funext (deriv_localU1D hq_smooth)
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
    (hq.stronglyMeasurableAtFilter volume (nhds t)) hq.continuousAt).const_mul localEps

/-- Formula for the second derivative `deriv (deriv (localU1D q)) t = localEps * q t`. -/
theorem deriv_deriv_localU1D {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) (t : ℝ) :
    deriv (deriv (localU1D q)) t = localEps * q t :=
  (hasDerivAt_deriv_localU1D hq_smooth t).deriv

/-- `localU1D q` is smooth on $\mathbb{R}$ whenever `q` is smooth. -/
theorem contDiff_localU1D {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (localU1D q) := by
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv (localU1D q))) := by
    have hfun : deriv (deriv (localU1D q)) = fun t ↦ localEps * q t :=
      funext (deriv_deriv_localU1D hq_smooth)
    rw [hfun]
    exact contDiff_const.mul hq_smooth
  have hcd1 : ContDiff ℝ ∞ (deriv (localU1D q)) :=
    contDiff_infty_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_deriv_localU1D hq_smooth t).differentiableAt, hcd2⟩
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_localU1D hq_smooth t).differentiableAt, hcd1⟩

private lemma localU1D_neg_eq (q : ℝ → ℝ) (t : ℝ) :
    localU1D q (-t) = localU1D (fun s ↦ q (-s)) t := by
  rw [localU1D_apply, localU1D_apply]
  congr 1
  rw [intervalIntegral.integral_symm (-t) 0]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
    (f := fun s ↦ (-t - s) * q s)
  rw [neg_zero] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_neg]
  congr 1
  ext s
  ring

/-- `localU1D q` is even whenever `q` is even. -/
theorem localU1D_even {q : ℝ → ℝ} (hq_even : ∀ t, q (-t) = q t) (t : ℝ) :
    localU1D q (-t) = localU1D q t := by
  rw [localU1D_neg_eq]
  congr 1
  exact funext hq_even

/-- `localU1D q 0 = 0`. -/
@[simp]
theorem localU1D_zero (q : ℝ → ℝ) : localU1D q 0 = 0 := by
  rw [localU1D_apply, intervalIntegral.integral_same, mul_zero]

/-- `deriv (localU1D q) 0 = 0`. -/
theorem deriv_localU1D_zero {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    deriv (localU1D q) 0 = 0 := by
  rw [deriv_localU1D hq_smooth, intervalIntegral.integral_same, mul_zero]

private lemma localU1D_nonneg_of_nonneg {q : ℝ → ℝ} (hq : ∀ t, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ localU1D q t := by
  rw [localU1D_apply]
  refine mul_nonneg localEps_pos.le (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
  exact mul_nonneg (sub_nonneg.mpr hs.2) (hq s)

/-- `localU1D q t ≥ 0` for all $t \in \mathbb{R}$ when $0 \le q \le 1$. -/
theorem localU1D_nonneg {q : ℝ → ℝ} (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) (t : ℝ) :
    0 ≤ localU1D q t := by
  rcases le_total 0 t with ht | ht
  · exact localU1D_nonneg_of_nonneg (fun s ↦ (hq_bounds s).1) ht
  · rw [← neg_neg t, localU1D_neg_eq]
    exact localU1D_nonneg_of_nonneg (fun s ↦ (hq_bounds (-s)).1) (neg_nonneg.mpr ht)

private lemma localU1D_le_of_nonneg {q : ℝ → ℝ} (hq : Continuous q) (hq1 : ∀ t, q t ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : localU1D q t ≤ (localEps / 2) * t ^ 2 := by
  rw [localU1D_apply]
  have hmono : (∫ s in (0 : ℝ)..t, (t - s) * q s) ≤ ∫ s in (0 : ℝ)..t, (t - s) := by
    refine intervalIntegral.integral_mono_on ht
      (((continuous_const.sub continuous_id).mul hq).intervalIntegrable _ _)
      ((continuous_const.sub continuous_id).intervalIntegrable _ _) fun s hs ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    nlinarith [hq1 s]
  have heval : (∫ s in (0 : ℝ)..t, (t - s)) = t ^ 2 / 2 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ t * x - x ^ 2 / 2) (t - s) s := fun s _ ↦ by
      have h := ((hasDerivAt_id s).const_mul t).fun_sub ((hasDerivAt_pow 2 s).div_const 2)
      have hval : t * 1 - ↑(2 : ℕ) * s ^ (2 - 1) / 2 = t - s := by norm_num
      simpa only [id_eq, hval] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  have hmul : localEps * (∫ s in (0 : ℝ)..t, (t - s) * q s) ≤ localEps * (t ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (hmono.trans_eq heval) localEps_pos.le
  linarith

/-- Quadratic upper bound $u(t) \le \frac{\varepsilon}{2} t^2$ for all $t \in \mathbb{R}$. -/
theorem localU1D_le {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) (t : ℝ) :
    localU1D q t ≤ (localEps / 2) * t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact localU1D_le_of_nonneg hq_smooth.continuous (fun s ↦ (hq_bounds s).2) ht
  · rw [← neg_neg t, localU1D_neg_eq]
    have hqn : Continuous (fun s ↦ q (-s)) := hq_smooth.continuous.comp continuous_neg
    simpa [neg_sq] using localU1D_le_of_nonneg hqn (fun s ↦ (hq_bounds (-s)).2) (neg_nonneg.mpr ht)

/-- Linear derivative bound $|u'(t)| \le \varepsilon |t|$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_localU1D_le {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) (t : ℝ) :
    |deriv (localU1D q) t| ≤ localEps * |t| := by
  rw [deriv_localU1D hq_smooth, abs_mul, abs_of_pos localEps_pos]
  refine mul_le_mul_of_nonneg_left ?_ localEps_pos.le
  have hnorm : ‖∫ s in (0 : ℝ)..t, q s‖ ≤ 1 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hq_bounds s).1]
    exact (hq_bounds s).2
  simpa [Real.norm_eq_abs] using hnorm

/-! ### Part 2: Coordinate Splitting of $\mathbb{R}^m$ into $(t, y)$ -/

/-- The first standard basis vector $e_0 \in \mathbb{R}^m$ for $m \ge 1$. -/
def axisVec {m : ℕ} (hm : 1 ≤ m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single ⟨0, hm⟩ 1

/-- Definitional unfolding of `axisVec`. -/
theorem axisVec_def {m : ℕ} (hm : 1 ≤ m) :
    axisVec hm = EuclideanSpace.single ⟨0, hm⟩ 1 := by rfl

/-- The orthogonal coordinate projection $x \mapsto t = \langle e_0, x \rangle$. -/
def tCoordCLM {m : ℕ} (hm : 1 ≤ m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  innerSL ℝ (axisVec hm)

/-- Definitional unfolding of `tCoordCLM`. -/
theorem tCoordCLM_def {m : ℕ} (hm : 1 ≤ m) :
    tCoordCLM hm = innerSL ℝ (axisVec hm) := by rfl

/-- The orthogonal projection $x \mapsto y = x - \langle e_0, x \rangle e_0$ onto $e_0^\perp$. -/
def yProjCLM {m : ℕ} (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ _ - (tCoordCLM hm).smulRight (axisVec hm)

/-- Definitional unfolding of `yProjCLM`. -/
theorem yProjCLM_def {m : ℕ} (hm : 1 ≤ m) :
    yProjCLM hm = ContinuousLinearMap.id ℝ _ - (tCoordCLM hm).smulRight (axisVec hm) := by rfl

/-- `axisVec hm` has unit norm. -/
@[simp]
theorem norm_axisVec {m : ℕ} (hm : 1 ≤ m) : ‖axisVec hm‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 ⟨0, hm⟩

/-- `axisVec hm` is nonzero. -/
theorem axisVec_ne_zero {m : ℕ} (hm : 1 ≤ m) : axisVec hm ≠ 0 := by
  intro h
  have h1 : ‖axisVec hm‖ = 1 := norm_axisVec hm
  rw [h, norm_zero] at h1
  norm_num at h1

/-- `tCoordCLM hm x` extracts the $0$-th coordinate of `x`. -/
theorem tCoordCLM_apply {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    tCoordCLM hm x = x ⟨0, hm⟩ := by
  rw [tCoordCLM_def, innerSL_apply_apply, axisVec_def, EuclideanSpace.inner_single_left]
  simp

/-- Pointwise evaluation of `yProjCLM`. -/
theorem yProjCLM_apply {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    yProjCLM hm x = x - tCoordCLM hm x • axisVec hm := by rfl

/-- `tCoordCLM hm (axisVec hm) = 1`. -/
@[simp]
theorem tCoordCLM_axisVec {m : ℕ} (hm : 1 ≤ m) : tCoordCLM hm (axisVec hm) = 1 := by
  rw [tCoordCLM_apply, axisVec_def]
  simp [EuclideanSpace.single]

/-- `yProjCLM hm (axisVec hm) = 0`. -/
@[simp]
theorem yProjCLM_axisVec {m : ℕ} (hm : 1 ≤ m) : yProjCLM hm (axisVec hm) = 0 := by
  rw [yProjCLM_apply, tCoordCLM_axisVec, one_smul, sub_self]

/-- `tCoordCLM hm (yProjCLM hm x) = 0`. -/
@[simp]
theorem tCoordCLM_yProjCLM {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    tCoordCLM hm (yProjCLM hm x) = 0 := by
  rw [yProjCLM_apply, map_sub, map_smul, tCoordCLM_axisVec, smul_eq_mul, mul_one, sub_self]

/-- `axisVec hm` is orthogonal to `yProjCLM hm x`. -/
@[simp]
theorem inner_axisVec_yProjCLM {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (axisVec hm) (yProjCLM hm x) = 0 := by
  simpa [tCoordCLM_def, innerSL_apply_apply] using tCoordCLM_yProjCLM hm x

/-- Orthogonal decomposition $x = t(x) e_0 + y(x)$. -/
theorem eq_tCoord_smul_axisVec_add_yProj {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    x = tCoordCLM hm x • axisVec hm + yProjCLM hm x := by
  rw [yProjCLM_apply]
  abel

/-- `yProjCLM` is self-adjoint and idempotent: $\langle y(v), w \rangle = \langle y(v), y(w)
\rangle$. -/
theorem inner_yProjCLM_left {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (yProjCLM hm v) w = inner ℝ (yProjCLM hm v) (yProjCLM hm w) := by
  conv_lhs => rw [eq_tCoord_smul_axisVec_add_yProj hm w]
  rw [inner_add_right, real_inner_smul_right, real_inner_comm (axisVec hm) (yProjCLM hm v),
    inner_axisVec_yProjCLM, mul_zero, zero_add]

/-- Pythagorean decomposition $\|x\|^2 = t(x)^2 + \|y(x)\|^2$. -/
theorem norm_sq_decomp {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = (tCoordCLM hm x) ^ 2 + ‖yProjCLM hm x‖ ^ 2 := by
  conv_lhs => rw [eq_tCoord_smul_axisVec_add_yProj hm x]
  rw [norm_add_sq_real, norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, inner_axisVec_yProjCLM, mul_zero, mul_zero, add_zero]

/-- Coordinate bound $|t(x)| \le \|x\|$. -/
theorem abs_tCoordCLM_le_norm {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    |tCoordCLM hm x| ≤ ‖x‖ := by
  have hsq : |tCoordCLM hm x| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_decomp hm x]
    linarith [sq_nonneg ‖yProjCLM hm x‖]
  nlinarith [abs_nonneg (tCoordCLM hm x), norm_nonneg x]

/-- Transverse projection bound $\|y(x)\| \le \|x\|$. -/
theorem norm_yProjCLM_le_norm {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖yProjCLM hm x‖ ≤ ‖x‖ := by
  have hsq : ‖yProjCLM hm x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_decomp hm x]
    linarith [sq_nonneg (tCoordCLM hm x)]
  nlinarith [norm_nonneg (yProjCLM hm x), norm_nonneg x]

/-! ### Part 3: Local Model `U₀`, `U`, `K` and Convexity / Hessian Rank -/

/-- The unshifted local model $U_0(t, y) = u(t) + \frac{\varepsilon}{2}(4 + t^2)|y|^2$. -/
def localU₀ {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  localU1D q (tCoordCLM hm x) +
    (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2

/-- Definitional unfolding of `localU₀`. -/
theorem localU₀_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    localU₀ hm q = fun x ↦ localU1D q (tCoordCLM hm x) +
      (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `localU₀`. -/
theorem localU₀_apply {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    localU₀ hm q x = localU1D q (tCoordCLM hm x) +
      (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 := by rfl

/-- The shifted local model $U(t, y) = U_0(t, y) - \frac{1}{2}$. -/
def localU {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  localU₀ hm q x - 1 / 2

/-- Definitional unfolding of `localU`. -/
theorem localU_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    localU hm q = fun x ↦ localU₀ hm q x - 1 / 2 := by rfl

/-- Pointwise relation between `localU` and `localU₀`. -/
theorem localU_eq {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    localU hm q x = localU₀ hm q x - 1 / 2 := by rfl

/-- The singular degeneracy locus $K = E \times \{0\} \subset \mathbb{R}^m$. -/
def singularLocus {m : ℕ} (hm : 1 ≤ m) (E : Set ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  { x | tCoordCLM hm x ∈ E ∧ yProjCLM hm x = 0 }

/-- Definitional unfolding of `singularLocus`. -/
theorem singularLocus_def {m : ℕ} (hm : 1 ≤ m) (E : Set ℝ) :
    singularLocus hm E = { x | tCoordCLM hm x ∈ E ∧ yProjCLM hm x = 0 } := by rfl

/-- Membership characterization of `singularLocus`. -/
@[simp]
theorem mem_singularLocus_iff {m : ℕ} (hm : 1 ≤ m) {E : Set ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ singularLocus hm E ↔ tCoordCLM hm x ∈ E ∧ yProjCLM hm x = 0 := by rfl

/-- Parametric characterization of `singularLocus` along `axisVec`. -/
theorem mem_singularLocus_iff_exists {m : ℕ} (hm : 1 ≤ m) {E : Set ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ singularLocus hm E ↔ ∃ t ∈ E, x = t • axisVec hm := by
  constructor
  · intro ⟨ht, hy⟩
    refine ⟨tCoordCLM hm x, ht, ?_⟩
    conv_lhs => rw [eq_tCoord_smul_axisVec_add_yProj hm x, hy, add_zero]
  · rintro ⟨t, ht, rfl⟩
    simp [ht]

/-- If $E \subseteq [-1/16, 1/16]$, then `singularLocus hm E` lies in the open unit ball $B^m$. -/
theorem singularLocus_subset_ball {m : ℕ} (hm : 1 ≤ m) {E : Set ℝ}
    (hE : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    singularLocus hm E ⊆ Metric.ball 0 1 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := (mem_singularLocus_iff_exists hm).mp hx
  have hIcc := hE ht
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_axisVec, mul_one,
    Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hIcc.1, hIcc.2]

/-- Restriction of `localU₀` to the axis $\mathbb{R} e_0$. -/
@[simp]
theorem localU₀_smul_axisVec {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (t : ℝ) :
    localU₀ hm q (t • axisVec hm) = localU1D q t := by
  rw [localU₀_apply]
  simp

/-- Restriction of `localU` to the axis $\mathbb{R} e_0$. -/
@[simp]
theorem localU_smul_axisVec {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) (t : ℝ) :
    localU hm q (t • axisVec hm) = localU1D q t - 1 / 2 := by
  rw [localU_eq, localU₀_smul_axisVec]

/-- The Hessian matrix of a real-valued function on `EuclideanSpace ℝ (Fin m)` in the standard
basis. -/
def hessianMatrix {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hessianMatrix f x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- `localU₀ hm q` is smooth on $\mathbb{R}^m$ whenever `q` is smooth. -/
theorem contDiff_localU₀ {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (localU₀ hm q) := by
  rw [localU₀_def]
  have hu : ContDiff ℝ ∞ (fun x ↦ localU1D q (tCoordCLM hm x)) :=
    (contDiff_localU1D hq_smooth).comp (tCoordCLM hm).contDiff
  have hfac : ContDiff ℝ ∞ (fun x ↦ (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2)) :=
    contDiff_const.mul (contDiff_const.add ((tCoordCLM hm).contDiff.pow 2))
  have hnorm : ContDiff ℝ ∞ (fun x ↦ ‖yProjCLM hm x‖ ^ 2) := by
    have hfun : (fun x ↦ ‖yProjCLM hm x‖ ^ 2) = fun x ↦ inner ℝ (yProjCLM hm x) (yProjCLM hm x) :=
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    exact (yProjCLM hm).contDiff.inner ℝ (yProjCLM hm).contDiff
  exact hu.add (hfac.mul hnorm)

/-- `localU hm q` is smooth on $\mathbb{R}^m$ whenever `q` is smooth. -/
theorem contDiff_localU {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (localU hm q) := by
  rw [localU_def]
  exact (contDiff_localU₀ hm hq_smooth).sub contDiff_const

/-- The constant shift $-1/2$ does not change the first Fréchet derivative. -/
theorem fderiv_localU_eq_fderiv_localU₀ {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (localU hm q) x = fderiv ℝ (localU₀ hm q) x := by
  rw [localU_def]
  exact fderiv_sub_const (1 / 2 : ℝ)

/-- The constant shift $-1/2$ does not change the second Fréchet derivative. -/
theorem fderiv_fderiv_localU_eq {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (localU hm q)) x = fderiv ℝ (fderiv ℝ (localU₀ hm q)) x := by
  have hfun : fderiv ℝ (localU hm q) = fderiv ℝ (localU₀ hm q) :=
    funext (fderiv_localU_eq_fderiv_localU₀ hm q)
  rw [hfun]

private lemma hasFDerivAt_yProj_norm_sq {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z ↦ ‖yProjCLM hm z‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (yProjCLM hm x)).comp (yProjCLM hm))) x := by
  have hfun : (fun z ↦ ‖yProjCLM hm z‖ ^ 2) = fun z ↦ inner ℝ (yProjCLM hm z) (yProjCLM hm z) :=
    funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  have h := (yProjCLM hm).hasFDerivAt.inner ℝ (yProjCLM hm).hasFDerivAt (x := x)
  convert h using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    innerSL_apply_apply, fderivInnerCLM_apply, smul_eq_mul]
  rw [real_inner_comm (yProjCLM hm x) (yProjCLM hm v)]
  ring

private lemma hasFDerivAt_localU₀ {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (localU₀ hm q)
      ((deriv (localU1D q) (tCoordCLM hm x) +
          localEps * tCoordCLM hm x * ‖yProjCLM hm x‖ ^ 2) • tCoordCLM hm +
        (localEps * (4 + (tCoordCLM hm x) ^ 2)) •
          ((innerSL ℝ (yProjCLM hm x)).comp (yProjCLM hm))) x := by
  rw [localU₀_def]
  have h1 : HasFDerivAt (fun z ↦ localU1D q (tCoordCLM hm z))
      (deriv (localU1D q) (tCoordCLM hm x) • tCoordCLM hm) x := by
    have hd : HasDerivAt (localU1D q) (deriv (localU1D q) (tCoordCLM hm x)) (tCoordCLM hm x) := by
      rw [deriv_localU1D hq_smooth]
      exact hasDerivAt_localU1D hq_smooth (tCoordCLM hm x)
    exact hd.comp_hasFDerivAt x (tCoordCLM hm).hasFDerivAt
  have hfac : HasFDerivAt (fun z ↦ (localEps / 2) * (4 + (tCoordCLM hm z) ^ 2))
      ((localEps * tCoordCLM hm x) • tCoordCLM hm) x := by
    have hsq : HasFDerivAt (fun z ↦ (tCoordCLM hm z) ^ 2)
        ((2 * tCoordCLM hm x) • tCoordCLM hm) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * tCoordCLM hm x) (tCoordCLM hm x) := by
        simpa using hasDerivAt_pow 2 (tCoordCLM hm x)
      exact hp.comp_hasFDerivAt x (tCoordCLM hm).hasFDerivAt
    have hadd := hsq.const_add (4 : ℝ)
    have hmul := hadd.const_mul (localEps / 2)
    convert hmul using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hprod := hfac.mul (hasFDerivAt_yProj_norm_sq hm x)
  have hsum := h1.add hprod
  convert hsum using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

/-- Explicit first Fréchet derivative of `localU₀ hm q`. -/
theorem fderiv_localU₀_apply {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (localU₀ hm q) x v =
      deriv (localU1D q) (tCoordCLM hm x) * tCoordCLM hm v +
        localEps * tCoordCLM hm x * ‖yProjCLM hm x‖ ^ 2 * tCoordCLM hm v +
        localEps * (4 + (tCoordCLM hm x) ^ 2) * inner ℝ (yProjCLM hm x) (yProjCLM hm v) := by
  rw [(hasFDerivAt_localU₀ hm hq_smooth x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

private def yInnerCLM {m : ℕ} (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ℝ).flip
    (yProjCLM hm)).comp (innerSL ℝ)).comp (yProjCLM hm)

private lemma yInnerCLM_apply {m : ℕ} (hm : 1 ≤ m) (x v : EuclideanSpace ℝ (Fin m)) :
    yInnerCLM hm x v = inner ℝ (yProjCLM hm x) (yProjCLM hm v) := by
  rfl

/-- Explicit second Fréchet derivative (Hessian) of `localU₀ hm q`. -/
theorem fderiv_fderiv_localU₀_apply {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (localU₀ hm q)) x v w =
      localEps *
        ((q (tCoordCLM hm x) + ‖yProjCLM hm x‖ ^ 2) * (tCoordCLM hm v * tCoordCLM hm w) +
          2 * tCoordCLM hm x *
            (tCoordCLM hm v * inner ℝ (yProjCLM hm x) (yProjCLM hm w) +
              tCoordCLM hm w * inner ℝ (yProjCLM hm x) (yProjCLM hm v)) +
          (4 + (tCoordCLM hm x) ^ 2) * inner ℝ (yProjCLM hm v) (yProjCLM hm w)) := by
  have hfun : fderiv ℝ (localU₀ hm q) = fun z ↦
      (deriv (localU1D q) (tCoordCLM hm z) +
          localEps * tCoordCLM hm z * ‖yProjCLM hm z‖ ^ 2) • tCoordCLM hm +
        (localEps * (4 + (tCoordCLM hm z) ^ 2)) • yInnerCLM hm z := by
    ext z u
    rw [(hasFDerivAt_localU₀ hm hq_smooth z).fderiv]
    rfl
  rw [hfun]
  have hdu : HasFDerivAt (fun z ↦ deriv (localU1D q) (tCoordCLM hm z))
      ((localEps * q (tCoordCLM hm x)) • tCoordCLM hm) x :=
    (hasDerivAt_deriv_localU1D hq_smooth (tCoordCLM hm x)).comp_hasFDerivAt x
      (tCoordCLM hm).hasFDerivAt
  have hty : HasFDerivAt (fun z ↦ localEps * tCoordCLM hm z * ‖yProjCLM hm z‖ ^ 2)
      ((localEps * tCoordCLM hm x) •
          ((2 : ℝ) • ((innerSL ℝ (yProjCLM hm x)).comp (yProjCLM hm))) +
        (‖yProjCLM hm x‖ ^ 2) • (localEps • tCoordCLM hm)) x :=
    ((tCoordCLM hm).hasFDerivAt.const_mul localEps).mul (hasFDerivAt_yProj_norm_sq hm x)
  have hterm1 := (hdu.add hty).smul_const (tCoordCLM hm)
  have hfac2 : HasFDerivAt (fun z ↦ localEps * (4 + (tCoordCLM hm z) ^ 2))
      ((2 * localEps * tCoordCLM hm x) • tCoordCLM hm) x := by
    have hsq : HasFDerivAt (fun z ↦ (tCoordCLM hm z) ^ 2)
        ((2 * tCoordCLM hm x) • tCoordCLM hm) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * tCoordCLM hm x) (tCoordCLM hm x) := by
        simpa using hasDerivAt_pow 2 (tCoordCLM hm x)
      exact hp.comp_hasFDerivAt x (tCoordCLM hm).hasFDerivAt
    have hmul := (hsq.const_add (4 : ℝ)).const_mul localEps
    convert hmul using 1
    ext u
    simp only [smul_apply, smul_eq_mul]
    ring
  have hterm2 := hfac2.smul (yInnerCLM hm).hasFDerivAt
  have hsum : HasFDerivAt (fun z ↦
      (deriv (localU1D q) (tCoordCLM hm z) +
          localEps * tCoordCLM hm z * ‖yProjCLM hm z‖ ^ 2) • tCoordCLM hm +
        (localEps * (4 + (tCoordCLM hm z) ^ 2)) • yInnerCLM hm z) _ x :=
    hterm1.add hterm2
  rw [hsum.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, yInnerCLM_apply, smul_eq_mul]
  ring

/-- Schur-complement completing-the-square identity for the diagonal Hessian quadratic form of
`localU hm q`. -/
theorem hessian_localU_diag_eq {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (localU hm q)) x v v =
      localEps *
        ((q (tCoordCLM hm x) +
            (4 - 3 * (tCoordCLM hm x) ^ 2) / (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2) *
            (tCoordCLM hm v) ^ 2 +
          (4 + (tCoordCLM hm x) ^ 2) *
            ‖yProjCLM hm v +
              ((2 * tCoordCLM hm x * tCoordCLM hm v) / (4 + (tCoordCLM hm x) ^ 2)) •
                yProjCLM hm x‖ ^ 2) := by
  rw [fderiv_fderiv_localU_eq, fderiv_fderiv_localU₀_apply hm hq_smooth]
  have hden : 4 + (tCoordCLM hm x) ^ 2 ≠ 0 := by positivity
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_comm (yProjCLM hm v) (yProjCLM hm x), real_inner_self_eq_norm_sq]
  field_simp [hden]
  ring

/-- On the open unit ball $B^m$, the Hessian of `localU hm q` is everywhere positive semidefinite.
-/
theorem hessian_localU_posSemidef {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.ball 0 1) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fderiv ℝ (fderiv ℝ (localU hm q)) x v v := by
  rw [hessian_localU_diag_eq hm hq_smooth]
  have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have ht_abs : |tCoordCLM hm x| < 1 := (abs_tCoordCLM_le_norm hm x).trans_lt hnorm
  have ht_sq : (tCoordCLM hm x) ^ 2 < 1 := by
    nlinarith [sq_abs (tCoordCLM hm x), abs_nonneg (tCoordCLM hm x)]
  have hden : 0 < 4 + (tCoordCLM hm x) ^ 2 := by positivity
  have hnum : 0 < 4 - 3 * (tCoordCLM hm x) ^ 2 := by linarith
  have hcoef : 0 ≤ q (tCoordCLM hm x) +
      (4 - 3 * (tCoordCLM hm x) ^ 2) / (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 :=
    add_nonneg (hq_bounds _).1 (mul_nonneg (div_nonneg hnum.le hden.le) (sq_nonneg _))
  exact mul_nonneg localEps_pos.le
    (add_nonneg (mul_nonneg hcoef (sq_nonneg _)) (mul_nonneg hden.le (sq_nonneg _)))

/-- `localU hm q` is convex on the open unit ball $B^m$. -/
theorem convexOn_localU {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ConvexOn ℝ (Metric.ball 0 1) (localU hm q) :=
  convexOn_of_hessian_nonneg Metric.isOpen_ball (convex_ball 0 1)
    ((contDiff_localU hm hq_smooth).of_le (by norm_num)).contDiffOn
    fun _ hx v ↦ hessian_localU_posSemidef hm hq_smooth hq_bounds hx v

/-- On $B^m \setminus K$, the Hessian of `localU hm q` is strictly positive definite. -/
theorem hessian_localU_posDef_of_notMem_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1)
    (hxK : x ∉ singularLocus hm E) (v : EuclideanSpace ℝ (Fin m)) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (localU hm q)) x v v := by
  rw [hessian_localU_diag_eq hm hq_smooth]
  have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have ht_abs : |tCoordCLM hm x| < 1 := (abs_tCoordCLM_le_norm hm x).trans_lt hnorm
  have ht_sq : (tCoordCLM hm x) ^ 2 < 1 := by
    nlinarith [sq_abs (tCoordCLM hm x), abs_nonneg (tCoordCLM hm x)]
  have hden : 0 < 4 + (tCoordCLM hm x) ^ 2 := by positivity
  have hnum : 0 < 4 - 3 * (tCoordCLM hm x) ^ 2 := by linarith
  have hfrac : 0 < (4 - 3 * (tCoordCLM hm x) ^ 2) / (4 + (tCoordCLM hm x) ^ 2) :=
    div_pos hnum hden
  have hcoef : 0 < q (tCoordCLM hm x) +
      (4 - 3 * (tCoordCLM hm x) ^ 2) / (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 := by
    rw [mem_singularLocus_iff, not_and_or] at hxK
    rcases hxK with htE | hy0
    · have hqne : q (tCoordCLM hm x) ≠ 0 := by
        intro hq0
        apply htE
        rw [← hq_zero]
        exact hq0
      have hqpos : 0 < q (tCoordCLM hm x) := lt_of_le_of_ne (hq_bounds _).1 hqne.symm
      exact add_pos_of_pos_of_nonneg hqpos (mul_nonneg hfrac.le (sq_nonneg _))
    · have hypos : 0 < ‖yProjCLM hm x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      exact add_pos_of_nonneg_of_pos (hq_bounds _).1 (mul_pos hfrac hypos)
  refine mul_pos localEps_pos ?_
  by_cases hvt : tCoordCLM hm v = 0
  · have hvy : yProjCLM hm v ≠ 0 := by
      intro hy0
      apply hv
      rw [eq_tCoord_smul_axisVec_add_yProj hm v, hvt, hy0, zero_smul, add_zero]
    rw [hvt]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, zero_smul, add_zero, zero_add]
    exact mul_pos hden (sq_pos_of_pos (norm_pos_iff.mpr hvy))
  · exact add_pos_of_pos_of_nonneg (mul_pos hcoef (sq_pos_of_ne_zero hvt))
      (mul_nonneg hden.le (sq_nonneg _))

/-- Explicit bilinear form of the Hessian of `localU hm q` at a point of `singularLocus hm E`. -/
theorem hessian_localU_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_zero : q ⁻¹' {0} = E) {x : EuclideanSpace ℝ (Fin m)}
    (hxK : x ∈ singularLocus hm E) (v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (localU hm q)) x v w =
      localEps * (4 + (tCoordCLM hm x) ^ 2) * inner ℝ (yProjCLM hm v) (yProjCLM hm w) := by
  have htE : tCoordCLM hm x ∈ E := (mem_singularLocus_iff hm).mp hxK |>.1
  have hy0 : yProjCLM hm x = 0 := (mem_singularLocus_iff hm).mp hxK |>.2
  have hqt : q (tCoordCLM hm x) = 0 := by
    rw [← hq_zero] at htE
    exact htE
  rw [fderiv_fderiv_localU_eq, fderiv_fderiv_localU₀_apply hm hq_smooth, hqt, hy0]
  simp [mul_assoc]

/-- At a point of `singularLocus hm E`, the Hessian of `localU hm q` vanishes on `axisVec hm`. -/
theorem hessian_localU_axisVec_eq_zero {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_zero : q ⁻¹' {0} = E) {x : EuclideanSpace ℝ (Fin m)}
    (hxK : x ∈ singularLocus hm E) (w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (localU hm q)) x (axisVec hm) w = 0 := by
  rw [hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK, yProjCLM_axisVec, inner_zero_left,
    mul_zero]

/-- At a point of `singularLocus hm E`, the kernel of the Hessian of `localU hm q` is the line
spanned by `axisVec hm`. -/
theorem ker_hessian_localU_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_zero : q ⁻¹' {0} = E) {x : EuclideanSpace ℝ (Fin m)}
    (hxK : x ∈ singularLocus hm E) :
    LinearMap.ker (fderiv ℝ (fderiv ℝ (localU hm q)) x).toLinearMap = ℝ ∙ axisVec hm := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hdiag : fderiv ℝ (fderiv ℝ (localU hm q)) x v v = 0 := by
      have h0 : fderiv ℝ (fderiv ℝ (localU hm q)) x v = 0 := hv
      rw [h0]
      rfl
    rw [hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK] at hdiag
    have hfac : localEps * (4 + (tCoordCLM hm x) ^ 2) ≠ 0 := by
      exact mul_ne_zero localEps_pos.ne' (by positivity)
    have hinner : inner ℝ (yProjCLM hm v) (yProjCLM hm v) = 0 :=
      (mul_eq_zero.mp hdiag).resolve_left hfac
    have hy0 : yProjCLM hm v = 0 := inner_self_eq_zero.mp hinner
    refine ⟨tCoordCLM hm v, ?_⟩
    conv_rhs => rw [eq_tCoord_smul_axisVec_add_yProj hm v, hy0, add_zero]
  · rintro ⟨c, rfl⟩
    change fderiv ℝ (fderiv ℝ (localU hm q)) x (c • axisVec hm) = 0
    ext w
    simp only [map_smul, smul_apply, zero_apply, smul_eq_mul,
      hessian_localU_axisVec_eq_zero hm hq_smooth hq_zero hxK, mul_zero]

/-- At a point of `singularLocus hm E`, the range of the Hessian linear map has dimension $m - 1$.
-/
theorem finrank_range_hessian_localU_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_zero : q ⁻¹' {0} = E)
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ (localU hm q)) x).toLinearMap) =
      m - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (fderiv ℝ (localU hm q)) x).toLinearMap
  rw [ker_hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK,
    finrank_span_singleton (axisVec_ne_zero hm), finrank_euclideanSpace_fin] at hrn
  omega

/-- At a point of `singularLocus hm E`, the Hessian matrix of `localU hm q` has rank $m - 1$. -/
theorem rank_hessianMatrix_localU_on_singularLocus {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    {E : Set ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_zero : q ⁻¹' {0} = E)
    {x : EuclideanSpace ℝ (Fin m)} (hxK : x ∈ singularLocus hm E) :
    (hessianMatrix (localU hm q) x).rank = m - 1 := by
  let c : ℝ := localEps * (4 + (tCoordCLM hm x) ^ 2)
  have hc : c ≠ 0 := mul_ne_zero localEps_pos.ne' (by positivity)
  let d : Fin m → ℝ := fun i ↦ if i = ⟨0, hm⟩ then 0 else c
  have hy_single : ∀ k : Fin m, k ≠ ⟨0, hm⟩ →
      yProjCLM hm (EuclideanSpace.single k (1 : ℝ)) = EuclideanSpace.single k (1 : ℝ) := by
    intro k hk
    have htk : tCoordCLM hm (EuclideanSpace.single k (1 : ℝ)) = 0 := by
      rw [tCoordCLM_apply]
      simp [EuclideanSpace.single, Ne.symm hk]
    rw [yProjCLM_apply, htk, zero_smul, sub_zero]
  have hmat : hessianMatrix (localU hm q) x = Matrix.diagonal d := by
    ext i j
    rw [hessianMatrix_apply, hessian_localU_on_singularLocus hm hq_smooth hq_zero hxK,
      Matrix.diagonal_apply]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      have hsingle : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) = axisVec hm := rfl
      rw [hsingle, yProjCLM_axisVec, inner_zero_left, mul_zero]
      split_ifs <;> simp [d]
    · rw [hy_single i hi]
      by_cases hj : j = ⟨0, hm⟩
      · subst hj
        have hsingle : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) = axisVec hm := rfl
        rw [hsingle, yProjCLM_axisVec, inner_zero_right, mul_zero]
        simp [hi]
      · rw [hy_single j hj, EuclideanSpace.inner_single_left]
        by_cases hij : i = j
        · subst hij
          simp [EuclideanSpace.single, c, d, hi]
        · simp [EuclideanSpace.single, hij]
  rw [hmat, Matrix.rank_diagonal]
  have hcard :
      Fintype.card { i : Fin m // d i ≠ 0 } = Fintype.card { i : Fin m // i ≠ ⟨0, hm⟩ } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by
      simp only [d]
      split_ifs with hi
      · simp [hi]
      · simp [hi, hc])
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- Global bounds $0 \le U_0(x) \le 3\varepsilon$ on the closed unit ball $\overline{B}^m$. -/
theorem localU₀_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ localU₀ hm q x ∧ localU₀ hm q x ≤ 3 * localEps := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have ht_abs : |tCoordCLM hm x| ≤ 1 := (abs_tCoordCLM_le_norm hm x).trans hnorm
  have ht_sq : (tCoordCLM hm x) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (tCoordCLM hm x), abs_nonneg (tCoordCLM hm x)]
  have hy_norm : ‖yProjCLM hm x‖ ≤ 1 := (norm_yProjCLM_le_norm hm x).trans hnorm
  have hy_sq : ‖yProjCLM hm x‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (yProjCLM hm x)]
  rw [localU₀_apply]
  have hu_nonneg : 0 ≤ localU1D q (tCoordCLM hm x) := localU1D_nonneg hq_bounds _
  have hu_le : localU1D q (tCoordCLM hm x) ≤ localEps / 2 := by
    have h1 := localU1D_le hq_smooth hq_bounds (tCoordCLM hm x)
    nlinarith [localEps_pos]
  have h2_nonneg : 0 ≤ (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 := by
    positivity [localEps_pos.le]
  have h2_le : (localEps / 2) * (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 ≤
      (5 / 2) * localEps := by
    have hmid : (4 + (tCoordCLM hm x) ^ 2) * ‖yProjCLM hm x‖ ^ 2 ≤ 5 := by
      nlinarith [sq_nonneg (tCoordCLM hm x), sq_nonneg ‖yProjCLM hm x‖]
    nlinarith [localEps_pos]
  exact ⟨add_nonneg hu_nonneg h2_nonneg, by linarith⟩

/-- Bundled statement of the local model properties on $B^m$: convexity of $U$, strict positive
definiteness of $D^2 U$ on $B^m \setminus K$, Hessian rank $m - 1$ on $K$, and the bound
$0 \le U_0 \le 3\varepsilon$ on $B^m$. -/
theorem proposition_local_model {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) :
    ConvexOn ℝ (Metric.ball 0 1) (localU hm q) ∧
      (∀ x ∈ Metric.ball 0 1, x ∉ singularLocus hm E →
        ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (localU hm q)) x v v) ∧
      (∀ x ∈ singularLocus hm E, (hessianMatrix (localU hm q) x).rank = m - 1) ∧
      (∀ x ∈ Metric.ball 0 1, 0 ≤ localU₀ hm q x ∧ localU₀ hm q x ≤ 3 * localEps) :=
  ⟨convexOn_localU hm hq_smooth hq_bounds,
    fun _ hx hxK v hv ↦
      hessian_localU_posDef_of_notMem_singularLocus hm hq_smooth hq_bounds hq_zero hx hxK v hv,
    fun _ hxK ↦ rank_hessianMatrix_localU_on_singularLocus hm hq_smooth hq_zero hxK,
    fun _ hx ↦ localU₀_bounds hm hq_smooth hq_bounds (Metric.ball_subset_closedBall hx)⟩

end Papers.arxiv_2609_27898
