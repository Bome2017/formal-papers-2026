module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.Formulation
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Softplus-Penalized Polyhedral Projection and Zeroth-Order Stackelberg Seeking

This module formalizes Section III-A and Remark 1 of `arXiv:2605.00588` in Lean with standard
axioms.
-/

public section

open Filter Matrix MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Softplus-Penalized Smooth Polyhedral Projection -/

/-- Temperature-scaled softplus penalty $\mathrm{sftpl}(t) = \log(1 + e^{t/\beta})$. -/
@[nolint defsWithUnderscore] noncomputable def scaledSoftplus (β t : ℝ) : ℝ := Real.softplus (t / β)

/-- Definitional unfolding of `scaledSoftplus`. -/
theorem scaledSoftplus_def (β t : ℝ) : scaledSoftplus β t = Real.softplus (t / β) := by rfl

/-- Positivity of `scaledSoftplus`. -/
theorem scaledSoftplus_pos (β t : ℝ) : 0 < scaledSoftplus β t := Real.softplus_pos (t / β)

/-- Nonnegativity of `scaledSoftplus`. -/
theorem scaledSoftplus_nonneg (β t : ℝ) : 0 ≤ scaledSoftplus β t := (scaledSoftplus_pos β t).le

/-- On the nonpositive half-line `t ≤ 0`, `scaledSoftplus β t ≤ Real.log 2` whenever `0 < β`. -/
theorem scaledSoftplus_le_log_two {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    scaledSoftplus β t ≤ Real.log 2 := by
  have hdiv : t / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hβ.le
  exact (Real.strictMono_softplus.monotone hdiv).trans_eq Real.softplus_zero

/-- Hinge upper bound $\max(0, t) \le \beta\,\mathrm{sftpl}(t)$ for `0 < β`. -/
theorem max_zero_le_mul_scaledSoftplus {β t : ℝ} (hβ : 0 < β) :
    max 0 t ≤ β * scaledSoftplus β t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht]
    exact mul_nonneg hβ.le (scaledSoftplus_nonneg β t)
  · rw [max_eq_right ht.le]
    calc t = β * (t / β) := by field_simp [hβ.ne']
      _ ≤ β * scaledSoftplus β t :=
        mul_le_mul_of_nonneg_left (Real.lt_softplus (t / β)).le hβ.le

/-- `Real.softplus` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_real_softplus : ContDiff ℝ ω Real.softplus := by
  have hpos : ∀ x : ℝ, 1 + Real.exp x ≠ 0 := fun x ↦ by positivity
  simpa [funext Real.softplus_def] using (contDiff_const.add Real.contDiff_exp).log hpos

/-- `scaledSoftplus β` is real-analytic (`ContDiff ℝ ω`) whenever `β ≠ 0`. -/
theorem contDiff_scaledSoftplus {β : ℝ} (_hβ : β ≠ 0) : ContDiff ℝ ω (scaledSoftplus β) :=
  contDiff_real_softplus.comp (contDiff_id.div_const β)

private noncomputable def softplusGradWeight (s : ℝ) : ℝ :=
  Real.softplus s * (Real.exp s / (1 + Real.exp s))

private noncomputable def softplusHessWeight (s : ℝ) : ℝ :=
  (Real.exp s / (1 + Real.exp s)) ^ 2 +
    Real.softplus s * (Real.exp s / (1 + Real.exp s) ^ 2)

private lemma softplusGradWeight_nonneg (s : ℝ) : 0 ≤ softplusGradWeight s := by
  unfold softplusGradWeight
  have h1 := Real.softplus_nonneg s
  positivity

private lemma softplusHessWeight_pos (s : ℝ) : 0 < softplusHessWeight s := by
  unfold softplusHessWeight
  have h1 := Real.softplus_pos s
  positivity

private lemma contDiff_softplusGradWeight : ContDiff ℝ ω softplusGradWeight :=
  contDiff_real_softplus.mul
    (Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) fun _ ↦ by positivity)

private lemma hasDerivAt_softplus_sq (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.softplus u ^ 2) (2 * softplusGradWeight s) s := by
  refine ((Real.hasDerivAt_softplus s).pow 2).congr_deriv ?_
  simp [softplusGradWeight]; ring

private lemma hasDerivAt_softplusGradWeight (s : ℝ) :
    HasDerivAt softplusGradWeight (softplusHessWeight s) s := by
  have hden : 1 + Real.exp s ≠ 0 := by positivity
  have hsig : HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
      (Real.exp s / (1 + Real.exp s) ^ 2) s := by
    refine ((Real.hasDerivAt_exp s).div ((Real.hasDerivAt_exp s).const_add 1) hden).congr_deriv ?_
    field_simp [hden]; ring
  refine ((Real.hasDerivAt_softplus s).mul hsig).congr_deriv ?_
  simp [softplusHessWeight]; ring

private lemma strictMono_softplusGradWeight : StrictMono softplusGradWeight :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_softplusGradWeight s).deriv]
    exact softplusHessWeight_pos s

section SoftplusProjection
variable {q : ℕ} {ι : Type*} [Fintype ι]

private def rowVec (G : Matrix (Fin q) ι ℝ) (r : Fin q) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (G r)

private lemma inner_rowVec_left (G : Matrix (Fin q) ι ℝ) (r : Fin q) (x : EuclideanSpace ℝ ι) :
    ⟪rowVec G r, x⟫ = (G *ᵥ x.ofLp) r := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Smooth softplus-penalized quadratic projection objective
$\frac{1}{2}\|z - w\|^2 + \beta \sum_{r=1}^q \mathrm{sftpl}(G_r z - h_r)^2$. -/
@[nolint defsWithUnderscore]
noncomputable def softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (w z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖z - w‖ ^ 2 + β * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r)) ^ 2

/-- Definitional unfolding of `softplusPenaltyObj`. -/
theorem softplusPenaltyObj_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (w z : EuclideanSpace ℝ ι) :
    softplusPenaltyObj G h β w z =
      (1 / 2 : ℝ) * ‖z - w‖ ^ 2 +
        β * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r)) ^ 2 := by rfl

/-- Gradient of `softplusPenaltyObj G h β w` with respect to `z`. -/
@[nolint defsWithUnderscore]
noncomputable def softplusPenaltyGrad (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (w z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (z - w) + (2 : ℝ) • ∑ r : Fin q,
    (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r) *
      (Real.exp (((G *ᵥ z.ofLp) r - h r) / β) /
        (1 + Real.exp (((G *ᵥ z.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r)

/-- Definitional unfolding of `softplusPenaltyGrad`. -/
theorem softplusPenaltyGrad_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (w z : EuclideanSpace ℝ ι) :
    softplusPenaltyGrad G h β w z =
      (z - w) + (2 : ℝ) • ∑ r : Fin q,
        (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r) *
          (Real.exp (((G *ᵥ z.ofLp) r - h r) / β) /
            (1 + Real.exp (((G *ᵥ z.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r) := by rfl

/-- Target-independent monotone gradient map `z ↦ z + ∇_z (penalty(z))`. -/
@[nolint defsWithUnderscore]
noncomputable def softplusPenaltyGradMap (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  z + (2 : ℝ) • ∑ r : Fin q,
    (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r) *
      (Real.exp (((G *ᵥ z.ofLp) r - h r) / β) /
        (1 + Real.exp (((G *ᵥ z.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r)

/-- Definitional unfolding of `softplusPenaltyGradMap`. -/
theorem softplusPenaltyGradMap_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ ι) :
    softplusPenaltyGradMap G h β z =
      z + (2 : ℝ) • ∑ r : Fin q,
        (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r) *
          (Real.exp (((G *ᵥ z.ofLp) r - h r) / β) /
            (1 + Real.exp (((G *ᵥ z.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r) := by rfl

/-- Decomposition `softplusPenaltyGrad G h β w z = softplusPenaltyGradMap G h β z - w`. -/
theorem softplusPenaltyGrad_eq_gradMap_sub (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (w z : EuclideanSpace ℝ ι) :
    softplusPenaltyGrad G h β w z = softplusPenaltyGradMap G h β z - w := by
  rw [softplusPenaltyGrad_def, softplusPenaltyGradMap_def]; abel

private lemma hasFDerivAt_scaledRow (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ) (r : Fin q)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ((G *ᵥ x.ofLp) r - h r) / β)
      (β⁻¹ • innerSL ℝ (rowVec G r)) z := by
  have hrow : (fun x : EuclideanSpace ℝ ι ↦ ((G *ᵥ x.ofLp) r - h r) / β) =
      fun x ↦ β⁻¹ * (innerSL ℝ (rowVec G r) x - h r) := by
    ext x; simp [inner_rowVec_left, div_eq_inv_mul]
  rw [hrow]
  exact (((innerSL ℝ (rowVec G r)).hasFDerivAt.sub_const (h r)).const_mul β⁻¹)

/-- Fréchet gradient of `softplusPenaltyObj G h β w` at `z` for `0 < β`. -/
theorem hasGradientAt_softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (w z : EuclideanSpace ℝ ι) :
    HasGradientAt (softplusPenaltyObj G h β w) (softplusPenaltyGrad G h β w z) z := by
  have hquad : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x - w‖ ^ 2)
      (innerSL ℝ (z - w)) z := by
    have h0 := ((hasStrictFDerivAt_norm_sq (z - w)).comp z
      ((hasStrictFDerivAt_id z).sub_const w)).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine h0.congr_fderiv ?_
    ext d; simp
  have hterm (r : Fin q) :
      HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦
          (scaledSoftplus β ((G *ᵥ x.ofLp) r - h r)) ^ 2)
        ((2 * softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β) * β⁻¹) •
          innerSL ℝ (rowVec G r)) z := by
    have hc := (hasDerivAt_softplus_sq (((G *ᵥ z.ofLp) r - h r) / β)).comp_hasFDerivAt z
      (hasFDerivAt_scaledRow G h β r z)
    refine hc.congr_fderiv ?_
    ext d; simp [mul_assoc]
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        β * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ x.ofLp) r - h r)) ^ 2)
      (∑ r : Fin q, (2 * softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β)) •
        innerSL ℝ (rowVec G r)) z := by
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r).const_mul β
    refine hs.congr_fderiv ?_
    ext d
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hβne : β ≠ 0 := hβ.ne'
    calc β * (2 * softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β) * β⁻¹ *
            innerSL ℝ (rowVec G r) d)
        = (β * β⁻¹) * (2 * softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β) *
            innerSL ℝ (rowVec G r) d) := by ring
      _ = 2 * softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β) *
            innerSL ℝ (rowVec G r) d := by rw [mul_inv_cancel₀ hβne, one_mul]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hquad.add hsum).congr_fderiv ?_
  ext d
  simp [softplusPenaltyGrad_def, softplusGradWeight, scaledSoftplus_def, rowVec, Finset.mul_sum,
    mul_assoc]

/-- `1`-strong convexity of `softplusPenaltyObj G h β w` on `Set.univ` for `0 < β`. -/
theorem strongConvexOn_softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (w : EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ 1 (softplusPenaltyObj G h β w) := by
  rw [strongConvexOn_iff_convex]
  have hrewrite : (fun z : EuclideanSpace ℝ ι ↦
      softplusPenaltyObj G h β w z - 1 / (2 : ℝ) * ‖z‖ ^ 2) =
      fun z ↦ (-⟪w, z⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2) +
        β * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r)) ^ 2 := by
    ext z
    rw [softplusPenaltyObj_def, norm_sub_sq_real, real_inner_comm w z]
    ring
  rw [hrewrite]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : -⟪w, a • x + b • y⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2 =
      a * (-⟪w, x⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2) + b * (-⟪w, y⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -(1 / 2 : ℝ) * ‖w‖ ^ 2 * hab
  have hpen (r : Fin q) :
      (scaledSoftplus β ((G *ᵥ (a • x + b • y).ofLp) r - h r)) ^ 2 ≤
        a * (scaledSoftplus β ((G *ᵥ x.ofLp) r - h r)) ^ 2 +
          b * (scaledSoftplus β ((G *ᵥ y.ofLp) r - h r)) ^ 2 := by
    have haff : ((G *ᵥ (a • x + b • y).ofLp) r - h r) / β =
        a * (((G *ᵥ x.ofLp) r - h r) / β) + b * (((G *ᵥ y.ofLp) r - h r) / β) := by
      rw [← inner_rowVec_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_rowVec_left, inner_rowVec_left]
      calc (a * (G *ᵥ x.ofLp) r + b * (G *ᵥ y.ofLp) r - h r) / β
          = (a * (G *ᵥ x.ofLp) r + b * (G *ᵥ y.ofLp) r - (a + b) * h r) / β := by rw [hab, one_mul]
        _ = a * (((G *ᵥ x.ofLp) r - h r) / β) + b * (((G *ᵥ y.ofLp) r - h r) / β) := by ring
    have hsconv : scaledSoftplus β ((G *ᵥ (a • x + b • y).ofLp) r - h r) ≤
        a * scaledSoftplus β ((G *ᵥ x.ofLp) r - h r) +
          b * scaledSoftplus β ((G *ᵥ y.ofLp) r - h r) := by
      rw [scaledSoftplus_def, scaledSoftplus_def, scaledSoftplus_def, haff]
      exact Real.convexOn_softplus.2 (mem_univ _) (mem_univ _) ha hb hab
    set u := scaledSoftplus β ((G *ᵥ x.ofLp) r - h r)
    set v := scaledSoftplus β ((G *ᵥ y.ofLp) r - h r)
    have hu : 0 ≤ u := scaledSoftplus_nonneg _ _
    have hv : 0 ≤ v := scaledSoftplus_nonneg _ _
    have hsq1 : (scaledSoftplus β ((G *ᵥ (a • x + b • y).ofLp) r - h r)) ^ 2 ≤
        (a * u + b * v) ^ 2 := by
      gcongr
      exact scaledSoftplus_nonneg _ _
    have hsq2 : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have hsum_le : ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ (a • x + b • y).ofLp) r - h r)) ^ 2 ≤
      a * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ x.ofLp) r - h r)) ^ 2 +
        b * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ y.ofLp) r - h r)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦ hpen r
  nlinarith [hβ.le]

/-- Continuity of `softplusPenaltyObj G h β w`. -/
theorem continuous_softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (w : EuclideanSpace ℝ ι) : Continuous (softplusPenaltyObj G h β w) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasGradientAt_softplusPenaltyObj G h hβ w z).differentiableAt.continuousAt

/-- Quadratic lower bound `(1 / 2) * ‖z - w‖ ^ 2 ≤ softplusPenaltyObj G h β w z` for `0 < β`. -/
theorem half_norm_sub_sq_le_softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (w z : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ softplusPenaltyObj G h β w z := by
  rw [softplusPenaltyObj_def]
  have hpen : 0 ≤ β * ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ z.ofLp) r - h r)) ^ 2 :=
    mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Existence and uniqueness of the global minimizer of `softplusPenaltyObj G h β w`. -/
theorem existsUnique_isMinOn_softplusPenaltyObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) (w : EuclideanSpace ℝ ι) :
    ∃! zStar : EuclideanSpace ℝ ι, IsMinOn (softplusPenaltyObj G h β w) Set.univ zStar := by
  let R : ℝ := Real.sqrt (2 * |softplusPenaltyObj G h β w w|) + 1
  have hR_pos : 0 < R := by positivity
  have hw_mem : w ∈ Metric.closedBall w R := by
    simp [Metric.mem_closedBall, hR_pos.le]
  obtain ⟨zStar, _, hzStar⟩ := (isCompact_closedBall w R).exists_isMinOn ⟨w, hw_mem⟩
    (continuous_softplusPenaltyObj G h hβ w).continuousOn
  have hmin : IsMinOn (softplusPenaltyObj G h β w) Set.univ zStar := by
    intro z _
    by_cases hz : z ∈ Metric.closedBall w R
    · exact hzStar hz
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      have h1 : Real.sqrt (2 * |softplusPenaltyObj G h β w w|) < ‖z - w‖ := by
        dsimp [R] at hz; linarith
      have hR_sq : 2 * |softplusPenaltyObj G h β w w| < ‖z - w‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * |softplusPenaltyObj G h β w w|),
          Real.sqrt_nonneg (2 * |softplusPenaltyObj G h β w w|), norm_nonneg (z - w)]
      calc softplusPenaltyObj G h β w zStar
          ≤ softplusPenaltyObj G h β w w := hzStar hw_mem
        _ ≤ |softplusPenaltyObj G h β w w| := le_abs_self _
        _ ≤ (1 / 2 : ℝ) * ‖z - w‖ ^ 2 := by linarith
        _ ≤ softplusPenaltyObj G h β w z := half_norm_sub_sq_le_softplusPenaltyObj G h hβ w z
  refine ⟨zStar, hmin, fun z' hz' ↦ ?_⟩
  have hsc := (strongConvexOn_softplusPenaltyObj G h hβ w).2 (mem_univ zStar) (mem_univ z')
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm1 : softplusPenaltyObj G h β w zStar ≤
      softplusPenaltyObj G h β w ((1 / 2 : ℝ) • zStar + (1 / 2 : ℝ) • z') := hmin (mem_univ _)
  have hm2 : softplusPenaltyObj G h β w z' ≤ softplusPenaltyObj G h β w zStar := hz' (mem_univ _)
  simp only [smul_eq_mul] at hsc
  have hnorm_zero : ‖zStar - z'‖ = 0 := by
    nlinarith [sq_nonneg ‖zStar - z'‖, norm_nonneg (zStar - z')]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Smooth softplus-penalized polyhedral projection $x^{(\beta)}(w)$ solving Eq. (6). -/
@[nolint defsWithUnderscore]
noncomputable def softplusProj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Classical.choose (existsUnique_isMinOn_softplusPenaltyObj G h hβ w).exists

/-- `softplusProj G h hβ w` globally minimizes `softplusPenaltyObj G h β w`. -/
theorem isMinOn_softplusProj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (w : EuclideanSpace ℝ ι) :
    IsMinOn (softplusPenaltyObj G h β w) Set.univ (softplusProj G h hβ w) :=
  Classical.choose_spec (existsUnique_isMinOn_softplusPenaltyObj G h hβ w).exists

/-- Uniqueness characterization of `softplusProj` via global minimization. -/
theorem eq_softplusProj_iff_isMinOn (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    {w z : EuclideanSpace ℝ ι} :
    z = softplusProj G h hβ w ↔ IsMinOn (softplusPenaltyObj G h β w) Set.univ z := by
  refine ⟨fun hEq ↦ hEq ▸ isMinOn_softplusProj G h hβ w, fun hmin ↦ ?_⟩
  exact (existsUnique_isMinOn_softplusPenaltyObj G h hβ w).unique hmin
    (isMinOn_softplusProj G h hβ w)

/-- First-order optimality characterization `z = softplusProj G h hβ w ↔ ∇_z f(z) = 0`. -/
theorem eq_softplusProj_iff_grad_eq_zero (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) {w z : EuclideanSpace ℝ ι} :
    z = softplusProj G h hβ w ↔ softplusPenaltyGrad G h β w z = 0 := by
  refine ⟨fun hEq ↦ ?_, fun hgrad ↦ ?_⟩
  · subst hEq
    set g := softplusPenaltyGrad G h β w (softplusProj G h hβ w)
    have hline : HasDerivAt (fun t : ℝ ↦ softplusProj G h hβ w + t • (-g)) (-g) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-g)).const_add (softplusProj G h hβ w)
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ softplusPenaltyObj G h β w (softplusProj G h hβ w + t • (-g)))
        ⟪g, -g⟫ 0 := by
      have hf : HasFDerivAt (softplusPenaltyObj G h β w)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g)
          (softplusProj G h hβ w + (0 : ℝ) • (-g)) := by
        simpa using (hasGradientAt_softplusPenaltyObj G h hβ w (softplusProj G h hβ w)).hasFDerivAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ ↦
        t⁻¹ * (softplusPenaltyObj G h β w (softplusProj G h hβ w + t • (-g)) -
          softplusPenaltyObj G h β w (softplusProj G h hβ w))) (𝓝[>] 0) (𝓝 ⟪g, -g⟫) := by
      simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ t⁻¹ * (softplusPenaltyObj G h β w (softplusProj G h hβ w + t • (-g)) -
          softplusPenaltyObj G h β w (softplusProj G h hβ w)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hmin := isMinOn_softplusProj G h hβ w (mem_univ (softplusProj G h hβ w + t • (-g)))
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr hmin)
    have hge0' : 0 ≤ ⟪g, -g⟫ := ge_of_tendsto htend hnonneg
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hge0'
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖g‖, norm_nonneg g])
  · rw [eq_softplusProj_iff_isMinOn]
    intro z' _
    have hconv : ConvexOn ℝ Set.univ (softplusPenaltyObj G h β w) :=
      (strongConvexOn_softplusPenaltyObj G h hβ w).convexOn fun _ ↦
        mul_nonneg (by norm_num) (sq_nonneg _)
    have hgrad0 : HasGradientAt (softplusPenaltyObj G h β w) 0 z := by
      simpa [hgrad] using hasGradientAt_softplusPenaltyObj G h hβ w z
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (z' - z)) (z' - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z' - z)).const_add z
    have hderiv : HasDerivAt (fun t : ℝ ↦ softplusPenaltyObj G h β w (z + t • (z' - z))) 0 0 := by
      have hf : HasFDerivAt (softplusPenaltyObj G h β w)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (0 : EuclideanSpace ℝ ι))
          (z + (0 : ℝ) • (z' - z)) := by
        simpa using hgrad0.hasFDerivAt
      simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ ↦
        t⁻¹ * (softplusPenaltyObj G h β w (z + t • (z' - z)) - softplusPenaltyObj G h β w z))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (softplusPenaltyObj G h β w (z + t • (z' - z)) - softplusPenaltyObj G h β w z) ≤
          softplusPenaltyObj G h β w z' - softplusPenaltyObj G h β w z := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hc := hconv.2 (mem_univ z) (mem_univ z') (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      rw [show (1 - t) • z + t • z' = z + t • (z' - z) by module] at hc
      simp only [smul_eq_mul] at hc
      rw [inv_mul_le_iff₀ ht.1]
      linarith
    exact sub_nonneg.mp (le_of_tendsto htend hle)

/-- `softplusPenaltyGradMap G h β` is the exact right inverse of `softplusProj G h hβ`. -/
@[simp] theorem softplusPenaltyGradMap_softplusProj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (hβ : 0 < β) (w : EuclideanSpace ℝ ι) :
    softplusPenaltyGradMap G h β (softplusProj G h hβ w) = w := by
  have hg :=
    (eq_softplusProj_iff_grad_eq_zero G h hβ (w := w) (z := softplusProj G h hβ w)).mp rfl
  rw [softplusPenaltyGrad_eq_gradMap_sub, sub_eq_zero] at hg
  exact hg

/-- `1`-strong monotonicity of `softplusPenaltyGradMap G h β` for `0 < β`. -/
theorem one_strongMonotone_softplusPenaltyGradMap (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (hβ : 0 < β) (z₁ z₂ : EuclideanSpace ℝ ι) :
    ‖z₁ - z₂‖ ^ 2 ≤
      ⟪softplusPenaltyGradMap G h β z₁ - softplusPenaltyGradMap G h β z₂, z₁ - z₂⟫ := by
  rw [softplusPenaltyGradMap_def, softplusPenaltyGradMap_def, add_sub_add_comm, ← smul_sub,
    inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, inner_sub_left,
    sum_inner, sum_inner, ← Finset.sum_sub_distrib]
  have hsum_nonneg : 0 ≤ ∑ r : Fin q,
      (⟪(scaledSoftplus β ((G *ᵥ z₁.ofLp) r - h r) *
          (Real.exp (((G *ᵥ z₁.ofLp) r - h r) / β) /
            (1 + Real.exp (((G *ᵥ z₁.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r), z₁ - z₂⟫ -
        ⟪(scaledSoftplus β ((G *ᵥ z₂.ofLp) r - h r) *
          (Real.exp (((G *ᵥ z₂.ofLp) r - h r) / β) /
            (1 + Real.exp (((G *ᵥ z₂.ofLp) r - h r) / β)))) • WithLp.toLp 2 (G r), z₁ - z₂⟫) := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, ← sub_mul]
    change (softplusGradWeight (((G *ᵥ z₁.ofLp) r - h r) / β) -
      softplusGradWeight (((G *ᵥ z₂.ofLp) r - h r) / β)) * ⟪rowVec G r, z₁ - z₂⟫ ≥ 0
    rw [inner_rowVec_left]
    set s₁ := ((G *ᵥ z₁.ofLp) r - h r) / β
    set s₂ := ((G *ᵥ z₂.ofLp) r - h r) / β
    have hrow_diff : (G *ᵥ (z₁ - z₂).ofLp) r = β * (s₁ - s₂) := by
      rw [← inner_rowVec_left, inner_sub_right, inner_rowVec_left, inner_rowVec_left]
      dsimp only [s₁, s₂]
      field_simp [hβ.ne']; ring
    have hprod : (softplusGradWeight s₁ - softplusGradWeight s₂) * (β * (s₁ - s₂)) =
        ((softplusGradWeight s₁ - softplusGradWeight s₂) * (s₁ - s₂)) * β := by ring
    rw [hrow_diff, hprod]
    refine mul_nonneg ?_ hβ.le
    rcases le_total s₁ s₂ with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (strictMono_softplusGradWeight.monotone hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (strictMono_softplusGradWeight.monotone hle)) (sub_nonneg.mpr hle)
  linarith

/-- Non-expansiveness (`1`-Lipschitz continuity) of `softplusProj G h hβ`. -/
theorem lipschitzWith_one_softplusProj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ}
    (hβ : 0 < β) : LipschitzWith 1 (softplusProj G h hβ) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  set z₁ := softplusProj G h hβ w₁
  set z₂ := softplusProj G h hβ w₂
  have hmon := one_strongMonotone_softplusPenaltyGradMap G h hβ z₁ z₂
  rw [softplusPenaltyGradMap_softplusProj, softplusPenaltyGradMap_softplusProj] at hmon
  have hcs := hmon.trans (real_inner_le_norm (w₁ - w₂) (z₁ - z₂))
  by_cases hz : ‖z₁ - z₂‖ = 0
  · rw [hz]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith [sq ‖z₁ - z₂‖])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

private noncomputable def softplusPenaltyHessMap (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
    (2 * β⁻¹) • ∑ r : Fin q,
      softplusHessWeight (((G *ᵥ z.ofLp) r - h r) / β) •
        (innerSL ℝ (rowVec G r)).smulRight (rowVec G r)

private lemma hasFDerivAt_softplusPenaltyGradMap (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (_hβ : 0 < β) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (softplusPenaltyGradMap G h β) (softplusPenaltyHessMap G h β z) z := by
  have hterm (r : Fin q) :
      HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦
          softplusGradWeight (((G *ᵥ x.ofLp) r - h r) / β) • rowVec G r)
        ((softplusHessWeight (((G *ᵥ z.ofLp) r - h r) / β) * β⁻¹) •
          (innerSL ℝ (rowVec G r)).smulRight (rowVec G r)) z := by
    have hs := (hasDerivAt_softplusGradWeight (((G *ᵥ z.ofLp) r - h r) / β)).comp_hasFDerivAt z
      (hasFDerivAt_scaledRow G h β r z)
    refine (hs.smul_const (rowVec G r)).congr_fderiv ?_
    ext d; simp [mul_assoc]
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        (2 : ℝ) • ∑ r : Fin q, softplusGradWeight (((G *ᵥ x.ofLp) r - h r) / β) • rowVec G r)
      ((2 * β⁻¹) • ∑ r : Fin q,
        softplusHessWeight (((G *ᵥ z.ofLp) r - h r) / β) •
          (innerSL ℝ (rowVec G r)).smulRight (rowVec G r)) z := by
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r).const_smul (2 : ℝ)
    refine hs.congr_fderiv ?_
    ext d
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      Finset.smul_sum, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hrew : softplusPenaltyGradMap G h β = fun x : EuclideanSpace ℝ ι ↦
      x + (2 : ℝ) • ∑ r : Fin q, softplusGradWeight (((G *ᵥ x.ofLp) r - h r) / β) • rowVec G r :=
    funext fun x ↦ by
      simp [softplusPenaltyGradMap_def, softplusGradWeight, scaledSoftplus_def, rowVec]
  rw [hrew, softplusPenaltyHessMap]
  exact (hasFDerivAt_id z).add hsum

private lemma inner_softplusPenaltyHessMap_self_ge (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (hβ : 0 < β) (z d : EuclideanSpace ℝ ι) :
    ‖d‖ ^ 2 ≤ ⟪softplusPenaltyHessMap G h β z d, d⟫ := by
  simp only [softplusPenaltyHessMap, add_apply, ContinuousLinearMap.coe_id', id_eq,
    FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left]
  rw [sum_inner]
  have hnonneg : 0 ≤ ∑ r : Fin q,
      ⟪softplusHessWeight (((G *ᵥ z.ofLp) r - h r) / β) • ⟪rowVec G r, d⟫ • rowVec G r, d⟫ := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    have hw := (softplusHessWeight_pos (((G *ᵥ z.ofLp) r - h r) / β)).le
    nlinarith [sq_nonneg ⟪rowVec G r, d⟫]
  have h2β : 0 ≤ 2 * β⁻¹ := by positivity
  nlinarith

private noncomputable def softplusPenaltyHessEquiv (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  have hinj : Function.Injective (softplusPenaltyHessMap G h β z).toLinearMap := by
    intro d₁ d₂ hd
    have h0 : softplusPenaltyHessMap G h β z (d₁ - d₂) = 0 := by
      change (softplusPenaltyHessMap G h β z).toLinearMap (d₁ - d₂) = 0
      rw [map_sub, hd, sub_self]
    have hnorm := inner_softplusPenaltyHessMap_self_ge G h hβ z (d₁ - d₂)
    rw [h0, inner_zero_left] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [sq_nonneg ‖d₁ - d₂‖, norm_nonneg (d₁ - d₂)]))
  (LinearEquiv.ofBijective (softplusPenaltyHessMap G h β z).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private lemma contDiff_softplusPenaltyGradMap (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    {β : ℝ} (_hβ : 0 < β) : ContDiff ℝ ω (softplusPenaltyGradMap G h β) := by
  have hrew : softplusPenaltyGradMap G h β = fun x : EuclideanSpace ℝ ι ↦
      x + (2 : ℝ) • ∑ r : Fin q, softplusGradWeight (((G *ᵥ x.ofLp) r - h r) / β) • rowVec G r :=
    funext fun x ↦ by
      simp [softplusPenaltyGradMap_def, softplusGradWeight, scaledSoftplus_def, rowVec]
  rw [hrew]
  refine contDiff_id.add ((contDiff_const (c := (2 : ℝ))).smul
    (ContDiff.sum (f := fun (r : Fin q) (x : EuclideanSpace ℝ ι) ↦
      softplusGradWeight (((G *ᵥ x.ofLp) r - h r) / β) • rowVec G r) fun r _ ↦ ?_))
  refine (contDiff_softplusGradWeight.comp ?_).smul contDiff_const
  have hrow : (fun x : EuclideanSpace ℝ ι ↦ ((G *ᵥ x.ofLp) r - h r) / β) =
      fun x ↦ (β⁻¹ • innerSL ℝ (rowVec G r)) x - h r / β := by
    ext x; simp [inner_rowVec_left, div_eq_inv_mul]; ring
  rw [hrow]
  exact ((β⁻¹ • innerSL ℝ (rowVec G r)).contDiff).sub contDiff_const

/-- Real-analytic (`ContDiff ℝ ω`) smoothness of `softplusProj G h hβ` via the inverse function
theorem applied to the `1`-strongly monotone gradient map `softplusPenaltyGradMap`. -/
theorem contDiff_softplusProj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β) :
    ContDiff ℝ ω (softplusProj G h hβ) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  set z := softplusProj G h hβ w
  have hfderiv : HasFDerivAt (softplusPenaltyGradMap G h β)
      (softplusPenaltyHessEquiv G h hβ z : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) z :=
    hasFDerivAt_softplusPenaltyGradMap G h hβ z
  let Φ := ((contDiff_softplusPenaltyGradMap G h hβ).contDiffAt (x := z)).toOpenPartialHomeomorph
    (softplusPenaltyGradMap G h β) hfderiv (by simp)
  have hw_mem : w ∈ Φ.target := by
    rw [← softplusPenaltyGradMap_softplusProj G h hβ w]
    exact ((contDiff_softplusPenaltyGradMap G h hβ).contDiffAt
      (x := z)).image_mem_toOpenPartialHomeomorph_target hfderiv (by simp)
  have hinv := ((contDiff_softplusPenaltyGradMap G h hβ).contDiffAt (x := z)).to_localInverse
    hfderiv (by simp)
  rw [softplusPenaltyGradMap_softplusProj G h hβ w] at hinv
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hw_mem] with w' hw'
  have hF_eq : softplusPenaltyGradMap G h β (Φ.symm w') = w' := by
    have hcoe : (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = softplusPenaltyGradMap G h β :=
      ((contDiff_softplusPenaltyGradMap G h hβ).contDiffAt (x := z)).toOpenPartialHomeomorph_coe
        hfderiv (by simp)
    rw [← hcoe]
    exact Φ.right_inv hw'
  symm
  rw [eq_softplusProj_iff_grad_eq_zero, softplusPenaltyGrad_eq_gradMap_sub]
  change softplusPenaltyGradMap G h β (Φ.symm w') - w' = 0
  rw [hF_eq, sub_self]

/-- Smoothed parametric follower response
$x^{(\beta)}(y) = \mathrm{softplusProj}\ G\ h\ h\beta\ (\Theta_A y - \Theta_b)$. -/
@[nolint defsWithUnderscore] noncomputable def smoothParamResponse {T : ℕ}
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (y : TariffSpace T) : EuclideanSpace ℝ ι :=
  softplusProj G h hβ (eucLin Θ_A y - Θ_b)

/-- Definitional unfolding of `smoothParamResponse`. -/
theorem smoothParamResponse_def {T : ℕ}
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) (y : TariffSpace T) :
    smoothParamResponse G h hβ Θ_A Θ_b y = softplusProj G h hβ (eucLin Θ_A y - Θ_b) := by rfl

/-- Real-analytic (`ContDiff ℝ ω`) smoothness of `smoothParamResponse`. -/
theorem contDiff_smoothParamResponse {T : ℕ}
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    ContDiff ℝ ω (smoothParamResponse G h hβ Θ_A Θ_b) :=
  (contDiff_softplusProj G h hβ).comp ((eucLin Θ_A).contDiff.sub contDiff_const)

/-- Smooth Stackelberg leader objective $\tilde{J}_0(y) = J_0(y, x^{(\beta)}(y))$ in Eq. (6). -/
@[nolint defsWithUnderscore] noncomputable def smoothLeaderObj {T : ℕ} [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (y : TariffSpace T) : ℝ :=
  leaderObj A Λ μ lam yBar y (smoothParamResponse G h hβ Θ_A Θ_b y)

/-- Definitional unfolding of `smoothLeaderObj`. -/
theorem smoothLeaderObj_def {T : ℕ} [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (y : TariffSpace T) :
    smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar y =
      leaderObj A Λ μ lam yBar y (smoothParamResponse G h hβ Θ_A Θ_b y) := by rfl

/-- Real-analytic (`ContDiff ℝ ω`) smoothness of `smoothLeaderObj`. -/
theorem contDiff_smoothLeaderObj {T : ℕ} [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) {β : ℝ} (hβ : 0 < β)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) :
    ContDiff ℝ ω (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) := by
  have h1 : ContDiff ℝ ω (fun y : TariffSpace T ↦
      ⟪y, eucLin (Λ * A) (smoothParamResponse G h hβ Θ_A Θ_b y)⟫) :=
    contDiff_id.inner ℝ ((eucLin (Λ * A)).contDiff.comp
      (contDiff_smoothParamResponse G h hβ Θ_A Θ_b))
  have h2 : ContDiff ℝ ω (fun y : TariffSpace T ↦ μ * (innerSL ℝ (onesVec T) y - yBar) ^ 2) :=
    contDiff_const.mul (((innerSL ℝ (onesVec T)).contDiff.sub contDiff_const).pow 2)
  have h3 : ContDiff ℝ ω (fun y : TariffSpace T ↦ lam * ⟪y, y⟫) :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hrew : smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar = fun y : TariffSpace T ↦
      -⟪y, eucLin (Λ * A) (smoothParamResponse G h hβ Θ_A Θ_b y)⟫ +
        μ * (innerSL ℝ (onesVec T) y - yBar) ^ 2 + lam * ⟪y, y⟫ := by
    ext y
    rw [smoothLeaderObj_def, leaderObj_def, real_inner_self_eq_norm_sq, innerSL_apply_apply]
  rw [hrew]
  exact (h1.neg.add h2).add h3

/-- KKT dual multiplier representation of the Euclidean polyhedral projection `x* = proj_C(w)`:
there exists `lam ≥ 0` with `Gᵀ lam = w - x*` and complementary slackness
`lam_r (h_r - G_r x*) = 0`. -/
theorem exists_kkt_projPolyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) :
    ∃ lam : Fin q → ℝ, (∀ r : Fin q, 0 ≤ lam r) ∧
      Gᵀ *ᵥ lam = w.ofLp - (projPolyhedron G h hne w).ofLp ∧
      ∀ r : Fin q, lam r * (h r - (G *ᵥ (projPolyhedron G h hne w).ofLp) r) = 0 := by
  classical
  set xStar := projPolyhedron G h hne w
  let Act := {r : Fin q // (G *ᵥ xStar.ofLp) r = h r}
  let GAct : Matrix Act ι ℝ := fun a j ↦ G a.1 j
  have hcone : ∀ d : ι → ℝ, GAct *ᵥ d ≤ 0 → (w.ofLp - xStar.ofLp) ⬝ᵥ d ≤ 0 := by
    intro d hd
    let inact : Finset {r : Fin q // (G *ᵥ xStar.ofLp) r < h r} := Finset.univ
    let bound : {r : Fin q // (G *ᵥ xStar.ofLp) r < h r} → ℝ := fun r ↦
      (h r.1 - (G *ᵥ xStar.ofLp) r.1) / (|(G *ᵥ d) r.1| + 1)
    let t : ℝ := if hne_in : inact.Nonempty then (inact.inf' hne_in bound) / 2 else 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hne_in
      · have hinf : 0 < inact.inf' hne_in bound :=
          (Finset.lt_inf'_iff hne_in).mpr fun r _ ↦ div_pos (sub_pos.mpr r.2) (by positivity)
        positivity
      · exact zero_lt_one
    let z : EuclideanSpace ℝ ι := xStar + t • WithLp.toLp 2 d
    have hz_mem : z ∈ polyhedron G h := by
      rw [mem_polyhedron_iff]
      intro r
      have hlin : (G *ᵥ z.ofLp) r = (G *ᵥ xStar.ofLp) r + t * (G *ᵥ d) r := by
        rw [← inner_rowVec_left]
        change ⟪rowVec G r, xStar + t • WithLp.toLp 2 d⟫ = _
        rw [inner_add_right, real_inner_smul_right, inner_rowVec_left, inner_rowVec_left]
      rw [hlin]
      by_cases hact : (G *ᵥ xStar.ofLp) r = h r
      · have hda : (G *ᵥ d) r ≤ 0 := hd ⟨r, hact⟩
        nlinarith [ht_pos.le]
      · have hlt : (G *ᵥ xStar.ofLp) r < h r :=
          lt_of_le_of_ne ((mem_polyhedron_iff.mp (projPolyhedron_mem G h hne w)) r) hact
        have hne_in : inact.Nonempty := ⟨⟨r, hlt⟩, Finset.mem_univ _⟩
        have hinf_le : inact.inf' hne_in bound ≤ bound ⟨r, hlt⟩ :=
          Finset.inf'_le bound (Finset.mem_univ _)
        have ht_le : t < bound ⟨r, hlt⟩ := by
          have hpos_b : 0 < bound ⟨r, hlt⟩ := div_pos (sub_pos.mpr hlt) (by positivity)
          simp only [t, hne_in, ↓reduceDIte]
          linarith
        have h1 : t * (|(G *ᵥ d) r| + 1) < h r - (G *ᵥ xStar.ofLp) r :=
          (lt_div_iff₀ (by positivity)).mp ht_le
        have h2 : (G *ᵥ d) r ≤ |(G *ᵥ d) r| + 1 := by linarith [le_abs_self ((G *ᵥ d) r)]
        nlinarith [ht_pos.le]
    have hvi := inner_projPolyhedron_le_zero hne w hz_mem
    have hz_sub : z - xStar = t • WithLp.toLp 2 d := by simp [z]
    rw [hz_sub, real_inner_smul_right] at hvi
    have hnonpos : ⟪w - xStar, WithLp.toLp 2 d⟫ ≤ 0 :=
      nonpos_of_mul_nonpos_right hvi ht_pos
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hnonpos
  obtain ⟨u, hu_nonneg, hu_eq⟩ := (Matrix.farkas_homogeneous GAct (w.ofLp - xStar.ofLp)).mpr hcone
  let lam : Fin q → ℝ := fun r ↦ if hr : (G *ᵥ xStar.ofLp) r = h r then u ⟨r, hr⟩ else 0
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : (G *ᵥ xStar.ofLp) r = h r
    · simp only [lam, hr, ↓reduceDIte]; exact hu_nonneg ⟨r, hr⟩
    · simp [lam, hr]
  · ext j
    rw [← hu_eq]
    simp only [mulVec, dotProduct, transpose_apply]
    rw [← Finset.sum_filter_of_ne
      (p := fun r : Fin q ↦ (G *ᵥ xStar.ofLp) r = h r) fun r _ hne_r ↦ by
        by_contra hr
        simp [lam, hr] at hne_r]
    refine Finset.sum_bij (fun (r : Fin q) (hr : r ∈ Finset.univ.filter fun r : Fin q ↦
        (G *ᵥ xStar.ofLp) r = h r) ↦ (⟨r, (Finset.mem_filter.mp hr).2⟩ : Act))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ hEq ↦ congrArg Subtype.val hEq)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun r hr ↦ by
        have hact : (G *ᵥ xStar.ofLp) r = h r := (Finset.mem_filter.mp hr).2
        simp [lam, hact, GAct])
  · intro r
    by_cases hr : (G *ᵥ xStar.ofLp) r = h r
    · simp [lam, hr]
    · simp [lam, hr]

/-- Quantitative $O(\sqrt{\beta})$ approximation bound between `softplusProj` and `projPolyhedron`
given KKT multipliers `lam` for `projPolyhedron G h hne w`. -/
theorem norm_softplusProj_sub_projPolyhedron_le_of_kkt (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) {β : ℝ} (hβ : 0 < β) (w : EuclideanSpace ℝ ι)
    {lam : Fin q → ℝ} (hlam_nonneg : ∀ r : Fin q, 0 ≤ lam r)
    (hlam_eq : Gᵀ *ᵥ lam = w.ofLp - (projPolyhedron G h hne w).ofLp)
    (hlam_cs : ∀ r : Fin q, lam r * (h r - (G *ᵥ (projPolyhedron G h hne w).ofLp) r) = 0) :
    ‖softplusProj G h hβ w - projPolyhedron G h hne w‖ ≤
      Real.sqrt (2 * β * (∑ r : Fin q, lam r ^ 2 + 3 * (q : ℝ) * (Real.log 2) ^ 2)) := by
  set xStar := projPolyhedron G h hne w
  set zStar := softplusProj G h hβ w
  set s : Fin q → ℝ := fun r ↦ scaledSoftplus β ((G *ᵥ zStar.ofLp) r - h r)
  have hsc := (strongConvexOn_softplusPenaltyObj G h hβ w).2 (mem_univ zStar) (mem_univ xStar)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmin : softplusPenaltyObj G h β w zStar ≤
      softplusPenaltyObj G h β w ((1 / 2 : ℝ) • zStar + (1 / 2 : ℝ) • xStar) :=
    isMinOn_softplusProj G h hβ w (mem_univ _)
  simp only [smul_eq_mul] at hsc
  have hquad_diff : (1 / 4 : ℝ) * ‖zStar - xStar‖ ^ 2 ≤
      softplusPenaltyObj G h β w xStar - softplusPenaltyObj G h β w zStar := by
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) * ((1 : ℝ) / 2 * ‖zStar - xStar‖ ^ 2) =
        (1 / 8 : ℝ) * ‖zStar - xStar‖ ^ 2 := by ring
    linarith
  have hx_pen : softplusPenaltyObj G h β w xStar ≤
      (1 / 2 : ℝ) * ‖xStar - w‖ ^ 2 + β * (q : ℝ) * (Real.log 2) ^ 2 := by
    rw [softplusPenaltyObj_def]
    have hsum_le : ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ xStar.ofLp) r - h r)) ^ 2 ≤
        (q : ℝ) * (Real.log 2) ^ 2 := by
      calc ∑ r : Fin q, (scaledSoftplus β ((G *ᵥ xStar.ofLp) r - h r)) ^ 2
          ≤ ∑ _ : Fin q, (Real.log 2) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr_le : (G *ᵥ xStar.ofLp) r - h r ≤ 0 :=
              sub_nonpos.mpr ((mem_polyhedron_iff.mp (projPolyhedron_mem G h hne w)) r)
            have hsp := scaledSoftplus_le_log_two hβ hr_le
            have hsp_nn := scaledSoftplus_nonneg β ((G *ᵥ xStar.ofLp) r - h r)
            nlinarith
        _ = (q : ℝ) * (Real.log 2) ^ 2 := by simp
    nlinarith [hβ.le]
  have hnorm_id : ‖zStar - w‖ ^ 2 = ‖xStar - w‖ ^ 2 + ‖zStar - xStar‖ ^ 2 -
      2 * ⟪w - xStar, zStar - xStar⟫ := by
    have h1 : zStar - w = (xStar - w) + (zStar - xStar) := by abel
    rw [h1, norm_add_sq_real, show ⟪xStar - w, zStar - xStar⟫ = -⟪w - xStar, zStar - xStar⟫ by
      rw [← inner_neg_left]; congr 1; abel]
    ring
  have hmain_ineq : (3 / 4 : ℝ) * ‖zStar - xStar‖ ^ 2 + β * ∑ r : Fin q, s r ^ 2 ≤
      ⟪w - xStar, zStar - xStar⟫ + β * (q : ℝ) * (Real.log 2) ^ 2 := by
    rw [softplusPenaltyObj_def, softplusPenaltyObj_def, hnorm_id] at hquad_diff
    change (1 / 4 : ℝ) * ‖zStar - xStar‖ ^ 2 ≤
      softplusPenaltyObj G h β w xStar -
        ((1 / 2 : ℝ) * (‖xStar - w‖ ^ 2 + ‖zStar - xStar‖ ^ 2 - 2 * ⟪w - xStar, zStar - xStar⟫) +
          β * ∑ r : Fin q, s r ^ 2) at hquad_diff
    linarith
  have hinner_kkt : ⟪w - xStar, zStar - xStar⟫ ≤ β * ∑ r : Fin q, lam r * s r := by
    have hid : ⟪w - xStar, zStar - xStar⟫ =
        ∑ r : Fin q, lam r * ((G *ᵥ zStar.ofLp) r - (G *ᵥ xStar.ofLp) r) := by
      have hdot : (w.ofLp - xStar.ofLp) ⬝ᵥ (zStar.ofLp - xStar.ofLp) =
          ∑ r : Fin q, lam r * ((G *ᵥ zStar.ofLp) r - (G *ᵥ xStar.ofLp) r) := by
        rw [← hlam_eq]
        simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        calc ∑ i, G r i * lam r * (zStar.ofLp i - xStar.ofLp i)
            = ∑ i, lam r * (G r i * zStar.ofLp i - G r i * xStar.ofLp i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = lam r * (∑ i, G r i * zStar.ofLp i - ∑ i, G r i * xStar.ofLp i) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simpa [PiLp.inner_apply, dotProduct, mul_comm] using hdot
    rw [hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcs_r : lam r * ((G *ᵥ zStar.ofLp) r - (G *ᵥ xStar.ofLp) r) =
        lam r * ((G *ᵥ zStar.ofLp) r - h r) := by
      linarith [hlam_cs r]
    rw [hcs_r]
    have hmax : (G *ᵥ zStar.ofLp) r - h r ≤ β * s r :=
      (le_max_right 0 _).trans (max_zero_le_mul_scaledSoftplus hβ)
    calc lam r * ((G *ᵥ zStar.ofLp) r - h r)
        ≤ lam r * (β * s r) := mul_le_mul_of_nonneg_left hmax (hlam_nonneg r)
      _ = β * (lam r * s r) := by ring
  have hamgm : ∑ r : Fin q, lam r * s r ≤
      (1 / 2 : ℝ) * ∑ r : Fin q, s r ^ 2 + (1 / 2 : ℝ) * ∑ r : Fin q, lam r ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    nlinarith [sq_nonneg (lam r - s r)]
  have hnorm_sq : ‖zStar - xStar‖ ^ 2 ≤
      2 * β * (∑ r : Fin q, lam r ^ 2 + 3 * (q : ℝ) * (Real.log 2) ^ 2) := by
    have hβs : 0 ≤ β * ∑ r : Fin q, s r ^ 2 :=
      mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hβ_amgm : 0 ≤ β * ((1 / 2 : ℝ) * ∑ r : Fin q, s r ^ 2 +
        (1 / 2 : ℝ) * ∑ r : Fin q, lam r ^ 2 - ∑ r : Fin q, lam r * s r) :=
      mul_nonneg hβ.le (sub_nonneg.mpr hamgm)
    have hβ_lam : 0 ≤ β * ∑ r : Fin q, lam r ^ 2 :=
      mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hβ_q : 0 ≤ β * ((q : ℝ) * (Real.log 2) ^ 2) := by positivity
    have h34 : (3 / 4 : ℝ) * ‖zStar - xStar‖ ^ 2 ≤
        β * (∑ r : Fin q, lam r ^ 2 + 3 * (q : ℝ) * (Real.log 2) ^ 2) := by
      linarith
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)

/-- Quantitative $O(\sqrt{\beta})$ approximation bound on feasible points `w ∈ polyhedron G h`. -/
theorem norm_softplusProj_sub_projPolyhedron_le_of_mem (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) {β : ℝ} (hβ : 0 < β) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ polyhedron G h) :
    ‖softplusProj G h hβ w - projPolyhedron G h hne w‖ ≤
      Real.sqrt (6 * (q : ℝ) * β * (Real.log 2) ^ 2) := by
  have hx : projPolyhedron G h hne w = w := projPolyhedron_eq_self hne hw
  have h := norm_softplusProj_sub_projPolyhedron_le_of_kkt G h hne hβ w (lam := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (by ext j; simp [hx, mulVec, dotProduct]) (fun _ ↦ zero_mul _)
  refine h.trans_eq ?_
  congr 1; simp; ring

/-- Pointwise approximation error between `smoothLeaderObj` and `reducedLeaderObj`. -/
theorem abs_smoothLeaderObj_sub_reducedLeaderObj_le {T : ℕ} [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty) {β : ℝ}
    (hβ : 0 < β) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (y : TariffSpace T) :
    |smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar y -
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y| ≤
      ‖y‖ * ‖eucLin (Λ * A)‖ *
        ‖softplusProj G h hβ (eucLin Θ_A y - Θ_b) -
          projPolyhedron G h hne (eucLin Θ_A y - Θ_b)‖ := by
  rw [smoothLeaderObj_def, reducedLeaderObj_def, smoothParamResponse_def, paramResponse_def]
  simpa [Real.dist_eq, dist_eq_norm] using
    (lipschitzWith_leaderObj_right A Λ μ lam yBar y).dist_le_mul
      (softplusProj G h hβ (eucLin Θ_A y - Θ_b)) (projPolyhedron G h hne (eucLin Θ_A y - Θ_b))

/-- Concrete boundary witness on `C = {x ∈ ℝ¹ | x ≤ 0}` at `w = 0`: `softplusProj` separates
strictly from the boundary projection `0` for every `β > 0` and exhibits strictly superlinear
separation `M * β < ‖softplusProj - projPolyhedron‖` for small `β > 0`. -/
theorem exists_softplusProj_boundary_superlinear_witness :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (h : Fin 1 → ℝ) (hne : (polyhedron G h).Nonempty),
      projPolyhedron G h hne 0 = 0 ∧
      (∀ {β : ℝ} (hβ : 0 < β), 0 < ‖softplusProj G h hβ 0 - projPolyhedron G h hne 0‖) ∧
      (∀ M : ℝ, ∃ β₀ > 0, ∀ {β : ℝ} (hβ : 0 < β), β < β₀ →
        M * β < ‖softplusProj G h hβ 0 - projPolyhedron G h hne 0‖) := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let h : Fin 1 → ℝ := fun _ ↦ 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ polyhedron G h := by
    rw [mem_polyhedron_iff]; intro r; fin_cases r; simp [G, h, mulVec, dotProduct]
  have hne : (polyhedron G h).Nonempty := ⟨0, h0_mem⟩
  have hproj : projPolyhedron G h hne 0 = 0 := projPolyhedron_eq_self hne h0_mem
  have hgrad_coord {β : ℝ} (hβ : 0 < β) (z : EuclideanSpace ℝ (Fin 1)) :
      (softplusPenaltyGrad G h β 0 z) 0 = z 0 + 2 * softplusGradWeight (z 0 / β) := by
    rw [softplusPenaltyGrad_def]
    simp [softplusGradWeight, scaledSoftplus_def, G, h, mulVec, dotProduct]
  refine ⟨G, h, hne, hproj, ?_, ?_⟩
  · intro β hβ
    rw [hproj, sub_zero, norm_pos_iff]
    intro hz0
    have hg :=
      (eq_softplusProj_iff_grad_eq_zero G h hβ (w := 0) (z := softplusProj G h hβ 0)).mp rfl
    have hg0 : (softplusPenaltyGrad G h β 0 (softplusProj G h hβ 0)) 0 = 0 := by
      rw [hg]; rfl
    rw [hgrad_coord hβ, hz0] at hg0
    simp only [PiLp.zero_apply, zero_div, zero_add] at hg0
    have hpos : 0 < 2 * softplusGradWeight 0 := by
      unfold softplusGradWeight
      have := Real.softplus_pos 0
      positivity
    linarith
  · intro M
    let M' := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hw_pos : 0 < 2 * softplusGradWeight (-M') := by
      unfold softplusGradWeight
      have := Real.softplus_pos (-M')
      positivity
    refine ⟨(2 * softplusGradWeight (-M')) / M', div_pos hw_pos hM'_pos, fun {β} hβ hβ_lt ↦ ?_⟩
    rw [hproj, sub_zero]
    let zStar := softplusProj G h hβ 0
    have hg0 : zStar 0 + 2 * softplusGradWeight (zStar 0 / β) = 0 := by
      have hg := (eq_softplusProj_iff_grad_eq_zero G h hβ (w := 0) (z := zStar)).mp rfl
      have h0 : (softplusPenaltyGrad G h β 0 zStar) 0 = 0 := by rw [hg]; rfl
      rwa [hgrad_coord hβ] at h0
    have hlt_neg : zStar 0 < -M' * β := by
      by_contra hge
      push Not at hge
      have hdiv : -M' ≤ zStar 0 / β := by
        rw [le_div_iff₀ hβ]; exact hge
      have hmono := strictMono_softplusGradWeight.monotone hdiv
      have hβ_mul : M' * β < 2 * softplusGradWeight (-M') := by
        rw [mul_comm]; exact (lt_div_iff₀ hM'_pos).mp hβ_lt
      linarith
    have habs : M * β < |zStar 0| := by
      rw [abs_of_neg (by nlinarith)]
      nlinarith [le_max_left M 1, hβ.le]
    have hcoord_le : |zStar 0| ≤ ‖zStar‖ := by
      simpa using PiLp.norm_apply_le zStar (0 : Fin 1)
    exact habs.trans_le hcoord_le

end SoftplusProjection

end Papers.arxiv_2605_00588
