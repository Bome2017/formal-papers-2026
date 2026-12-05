module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_00482.Smoothness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pathological Mexican-Hat Variant, Smooth Extension, and Preconditioner Bounds

Construction and analytic properties of the two-dimensional nonconvex Mexican-hat variant used to
establish non-convergence (infinite spiraling) of AdaGrad without convexity, together with
dimension-free Loewner spectral bounds on the AdaGrad preconditioner for `L`-smooth objectives
bounded below, under standard Lean axioms.

## Main declarations

- **Polar frame**: `polarRadialVec`, `polarTangentVec`, `norm_polarRadialVec`,
  `norm_polarTangentVec`, `inner_polarRadialVec_polarTangentVec`,
  `eq_inner_polarRadialVec_add_polarTangentVec`, `norm_polar_linComb`.
- **Mexican-hat variant**: `mexicanHatVarS`, `mexicanHatTilde`, `mexicanHatTilde_polar`,
  `mexicanHatTilde_polar_eq_mexicanHatVarS`, `contDiffAt_mexicanHatTilde`,
  `contDiffOn_mexicanHatTilde`, `gradient_mexicanHatTilde_polar`,
  `gradient_eq_mexicanHatTilde_of_lt_norm`.
- **Smooth `L`-smooth extension**: `mexicanHatSmoothExt`, `contDiff_mexicanHatSmoothExt`,
  `mexicanHatSmoothExt_eq_on_compl_ball`, `mexicanHatSmoothExt_nonneg`,
  `mexicanHatSmoothExt_eq_zero_of_one_le_norm`, `exists_isLSmooth_mexicanHatSmoothExt`,
  `exists_isLSmooth_extension_mexicanHatTilde`.
- **Step-size & preconditioner bounds**: `adaGradIter_succ_le_of_isLSmooth`,
  `adaGradIter_succ_descent_of_isLSmooth`, `sqrt_add_gradNormSqSum_le_of_isLSmooth`,
  `summable_norm_gradient_sq_of_isLSmooth`, `adaGradPrecond_bounds_of_isLSmooth`,
  `adaGradPrecond_bounds_unit_step_of_isLSmooth`.

## Source correspondence

Anchored to `appendix.tex` (`arXiv:2608.00482v1`):
- `\label{eq:mexican-hat-function-variant}`, `\label{eq:mexican-hat-function-variant-variable-s}`:
  `mexicanHatTilde`, `mexicanHatVarS`, `mexicanHatTilde_polar_eq_mexicanHatVarS`.
- `\label{lemma:property-of-f}`, `\label{eq:gradient-f-polar}`: `contDiffOn_mexicanHatTilde`,
  `gradient_mexicanHatTilde_polar`.
- `\label{cor:L-smoothness}`: `mexicanHatSmoothExt`, `exists_isLSmooth_extension_mexicanHatTilde`.
- `\label{lemma:step-size-choice}`,
  `\label{eq:sum-square-grad-bounded}`: `adaGradIter_succ_descent_of_isLSmooth`,
  `sqrt_add_gradNormSqSum_le_of_isLSmooth`, `adaGradPrecond_bounds_of_isLSmooth`,
  `adaGradPrecond_bounds_unit_step_of_isLSmooth`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
  RealInnerProductSpace Topology

namespace Papers.arxiv_2608_00482

/-! ### 1. Orthonormal Polar Frame in `ℝ²` -/

/-- Radial unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarRadialVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `polarRadialVec`. -/
theorem polarRadialVec_def (θ : ℝ) :
    polarRadialVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- First Cartesian coordinate of `polarRadialVec θ`. -/
@[simp, grind =]
theorem polarRadialVec_zero_coord (θ : ℝ) : polarRadialVec θ 0 = Real.cos θ := by rfl

/-- Second Cartesian coordinate of `polarRadialVec θ`. -/
@[simp, grind =]
theorem polarRadialVec_one_coord (θ : ℝ) : polarRadialVec θ 1 = Real.sin θ := by rfl

/-- Tangential unit vector `(-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarTangentVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `polarTangentVec`. -/
theorem polarTangentVec_def (θ : ℝ) :
    polarTangentVec θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl

/-- First Cartesian coordinate of `polarTangentVec θ`. -/
@[simp, grind =]
theorem polarTangentVec_zero_coord (θ : ℝ) : polarTangentVec θ 0 = -Real.sin θ := by rfl

/-- Second Cartesian coordinate of `polarTangentVec θ`. -/
@[simp, grind =]
theorem polarTangentVec_one_coord (θ : ℝ) : polarTangentVec θ 1 = Real.cos θ := by rfl

/-- Inner product of `polarRadialVec θ` with itself is `1`. -/
theorem inner_polarRadialVec_self (θ : ℝ) : ⟪polarRadialVec θ, polarRadialVec θ⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [polarRadialVec_zero_coord, polarRadialVec_one_coord, RCLike.inner_apply, conj_trivial]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Inner product of `polarTangentVec θ` with itself is `1`. -/
theorem inner_polarTangentVec_self (θ : ℝ) : ⟪polarTangentVec θ, polarTangentVec θ⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [polarTangentVec_zero_coord, polarTangentVec_one_coord, RCLike.inner_apply,
    conj_trivial]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `polarRadialVec θ` has unit Euclidean norm. -/
@[simp] theorem norm_polarRadialVec (θ : ℝ) : ‖polarRadialVec θ‖ = 1 := by
  have h : ‖polarRadialVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_polarRadialVec_self]
  nlinarith [norm_nonneg (polarRadialVec θ)]

/-- `polarTangentVec θ` has unit Euclidean norm. -/
@[simp] theorem norm_polarTangentVec (θ : ℝ) : ‖polarTangentVec θ‖ = 1 := by
  have h : ‖polarTangentVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_polarTangentVec_self]
  nlinarith [norm_nonneg (polarTangentVec θ)]

/-- `polarRadialVec θ` and `polarTangentVec θ` are orthogonal. -/
@[simp] theorem inner_polarRadialVec_polarTangentVec (θ : ℝ) :
    ⟪polarRadialVec θ, polarTangentVec θ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [polarRadialVec_zero_coord, polarRadialVec_one_coord, polarTangentVec_zero_coord,
    polarTangentVec_one_coord, RCLike.inner_apply, conj_trivial]; ring

/-- `polarTangentVec θ` and `polarRadialVec θ` are orthogonal. -/
@[simp] theorem inner_polarTangentVec_polarRadialVec (θ : ℝ) :
    ⟪polarTangentVec θ, polarRadialVec θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_polarRadialVec_polarTangentVec]

/-- Orthonormal expansion of any `v : EuclideanSpace ℝ (Fin 2)` in the polar frame at angle `θ`. -/
theorem eq_inner_polarRadialVec_add_polarTangentVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪polarRadialVec θ, v⟫_ℝ • polarRadialVec θ +
      ⟪polarTangentVec θ, v⟫_ℝ • polarTangentVec θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Fin.isValue,
        polarRadialVec_zero_coord, polarRadialVec_one_coord, polarTangentVec_zero_coord,
        polarTangentVec_one_coord]
      conv_lhs => rw [← mul_one (v.ofLp _), ← hcs]
      ring

/-- Parseval identity in the polar frame `(polarRadialVec θ, polarTangentVec θ)`. -/
theorem norm_sq_eq_inner_polarRadialVec_sq_add_polarTangentVec_sq (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪polarRadialVec θ, v⟫_ℝ ^ 2 + ⟪polarTangentVec θ, v⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_inner_polarRadialVec_add_polarTangentVec θ v, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_polarRadialVec_self, inner_polarTangentVec_self, inner_polarRadialVec_polarTangentVec,
    inner_polarTangentVec_polarRadialVec, conj_trivial]; ring

/-- Norm of a linear combination `α • polarRadialVec θ + β • polarTangentVec θ`. -/
theorem norm_polar_linComb (θ α β : ℝ) :
    ‖α • polarRadialVec θ + β • polarTangentVec θ‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1; rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_polarRadialVec_self, inner_polarTangentVec_self, inner_polarRadialVec_polarTangentVec,
    inner_polarTangentVec_polarRadialVec, conj_trivial]; ring

/-! ### 2. Mexican-Hat Variant and Polar Variable-`s` Representation -/

/-- Polar `(s, θ)` representation of the Mexican-hat variant with `s = 1 - r`:
`s ^ (a + 1) + s ^ b * (1 - cos (θ + log s))` for `0 < s ≤ 1 / 2`, and `0` otherwise. -/
def mexicanHatVarS (a b : ℕ) (s θ : ℝ) : ℝ :=
  if 0 < s ∧ s ≤ 1 / 2 then s ^ (a + 1) + s ^ b * (1 - Real.cos (θ + Real.log s)) else 0

/-- Definitional unfolding of `mexicanHatVarS`. -/
theorem mexicanHatVarS_def (a b : ℕ) (s θ : ℝ) :
    mexicanHatVarS a b s θ =
      if 0 < s ∧ s ≤ 1 / 2 then s ^ (a + 1) + s ^ b * (1 - Real.cos (θ + Real.log s)) else 0 := by
  rfl

/-- Single-valued Cartesian representation of the Mexican-hat variant `\tilde{f}` on
`EuclideanSpace ℝ (Fin 2)`. For `x = r • polarRadialVec θ` with `r > 0` and `s = 1 - r`,
`(x 0 / ‖x‖) * cos (log s) - (x 1 / ‖x‖) * sin (log s) = cos (θ + log s)`. -/
def mexicanHatTilde (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < ‖x‖ ∧ ‖x‖ < 1 then
    (1 - ‖x‖) ^ (a + 1) + (1 - ‖x‖) ^ b *
      (1 - ((x 0 / ‖x‖) * Real.cos (Real.log (1 - ‖x‖)) -
        (x 1 / ‖x‖) * Real.sin (Real.log (1 - ‖x‖))))
  else 0

/-- Definitional unfolding of `mexicanHatTilde`. -/
theorem mexicanHatTilde_def (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    mexicanHatTilde a b x =
      if 0 < ‖x‖ ∧ ‖x‖ < 1 then
        (1 - ‖x‖) ^ (a + 1) + (1 - ‖x‖) ^ b *
          (1 - ((x 0 / ‖x‖) * Real.cos (Real.log (1 - ‖x‖)) -
            (x 1 / ‖x‖) * Real.sin (Real.log (1 - ‖x‖))))
      else 0 := by rfl

/-- Outside the open unit ball (`1 ≤ ‖x‖`), `mexicanHatTilde a b x` vanishes. -/
theorem mexicanHatTilde_eq_zero_of_one_le_norm {a b : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) : mexicanHatTilde a b x = 0 := by
  rw [mexicanHatTilde_def, ite_eq_right_iff]; rintro ⟨_, hlt⟩; linarith

/-- Polar evaluation of `mexicanHatTilde` at `r • polarRadialVec θ` for any `0 < r`. -/
theorem mexicanHatTilde_polar_of_pos {a b : ℕ} {r θ : ℝ} (hr : 0 < r) :
    mexicanHatTilde a b (r • polarRadialVec θ) =
       if r < 1 then (1 - r) ^ (a + 1) + (1 - r) ^ b * (1 - Real.cos (θ + Real.log (1 - r)))
      else 0 := by
  have hnorm : ‖r • polarRadialVec θ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_polarRadialVec, mul_one]
  rw [mexicanHatTilde_def, hnorm]
  by_cases hr1 : r < 1
  · simp only [hr, hr1, and_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      polarRadialVec_zero_coord, polarRadialVec_one_coord]
    rw [mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne', ← Real.cos_add]
  · simp [hr1]

/-- Polar correspondence of `mexicanHatTilde` on the domain `1 / 2 ≤ r`. -/
theorem mexicanHatTilde_polar {a b : ℕ} {r θ : ℝ} (hr : 1 / 2 ≤ r) :
    mexicanHatTilde a b (r • polarRadialVec θ) =
      if r < 1 then (1 - r) ^ (a + 1) + (1 - r) ^ b * (1 - Real.cos (θ + Real.log (1 - r)))
      else 0 := mexicanHatTilde_polar_of_pos (by linarith)

/-- Exact equivalence between `mexicanHatTilde a b (r • polarRadialVec θ)` and
`mexicanHatVarS a b (1 - r) θ` for `1 / 2 ≤ r`. -/
theorem mexicanHatTilde_polar_eq_mexicanHatVarS {a b : ℕ} {r θ : ℝ} (hr : 1 / 2 ≤ r) :
    mexicanHatTilde a b (r • polarRadialVec θ) = mexicanHatVarS a b (1 - r) θ := by
  rw [mexicanHatTilde_polar hr, mexicanHatVarS_def]
  by_cases hr1 : r < 1
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hr1 h,
      ite_eq_left_iff.2 fun h ↦ absurd ⟨by linarith, by linarith⟩ h]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hr1,
      ite_eq_right_iff.2 fun h ↦ absurd (by linarith [h.1] : r < 1) hr1]

/-- On any sphere `‖x‖ = r` with `0 < r < 1`, `mexicanHatTilde a b x` is bounded below by
`(1 - r) ^ (a + 1)`. -/
theorem le_mexicanHatTilde_of_norm_eq {a b : ℕ} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx : ‖x‖ = r) :
    (1 - r) ^ (a + 1) ≤ mexicanHatTilde a b x := by
  rw [mexicanHatTilde_def, hx]; simp only [hr0, hr1, and_self, ↓reduceIte]
  have hunit : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = 1 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
      rw [← hx, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    field_simp [hr0.ne']; exact hsq
  have hcs : (x 0 / r) * Real.cos (Real.log (1 - r)) -
      (x 1 / r) * Real.sin (Real.log (1 - r)) ≤ 1 := by
    have htrig := Real.cos_sq_add_sin_sq (Real.log (1 - r))
    nlinarith [sq_nonneg ((x 0 / r) - Real.cos (Real.log (1 - r))),
      sq_nonneg ((x 1 / r) + Real.sin (Real.log (1 - r)))]
  nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - r) b]

/-- Along the spiral trough `θ = -log s` (`s = 1 - r ∈ (0, 1)`), `mexicanHatTilde` attains the
radial minimum `s ^ (a + 1)`. -/
theorem mexicanHatTilde_polar_neg_log {a b : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    mexicanHatTilde a b ((1 - s) • polarRadialVec (-Real.log s)) = s ^ (a + 1) := by
  rw [mexicanHatTilde_polar_of_pos (by linarith)]
  simp [show 1 - s < 1 by linarith, sub_sub_cancel]

/-- `mexicanHatTilde` is globally nonnegative on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mexicanHatTilde_nonneg (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mexicanHatTilde a b x := by
  by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1
  · exact (pow_nonneg (by linarith [hx.2]) (a + 1)).trans
      (le_mexicanHatTilde_of_norm_eq hx.1 hx.2 rfl)
  · rw [mexicanHatTilde_def, ite_eq_right_iff.2 fun h ↦ absurd h hx]

/-! ### 3. `C²` Regularity and Explicit Polar Gradient Formula -/

private def posPowMul (g : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := if 0 < t then t ^ k * g t else 0

private lemma continuous_posPowMul {g : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hbdd : ∀ t > 0, |g t| ≤ 1) (hcont : ∀ t > 0, ContinuousAt g t) :
    Continuous (posPowMul g k) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds ht] with s hs; simp [posPowMul, not_lt.2 hs.le]
  · rw [ContinuousAt, show posPowMul g k 0 = 0 by simp [posPowMul]]
    have ht0 : ContinuousAt (fun s : ℝ ↦ |s| ^ k) 0 := by fun_prop
    rw [ContinuousAt, abs_zero, zero_pow (Nat.ne_of_gt hk)] at ht0
    refine squeeze_zero_norm (a := fun s : ℝ ↦ |s| ^ k) (fun s ↦ ?_) ht0
    rw [Real.norm_eq_abs]; by_cases hs : 0 < s
    · simp only [posPowMul, hs, ↓reduceIte, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg s) k) (hbdd s hs)
    · simp [posPowMul, hs]
  · refine ((continuousAt_id.pow k).mul (hcont t ht)).congr ?_
    filter_upwards [lt_mem_nhds ht] with s hs; simp [posPowMul, hs]

private lemma hasDerivAt_posPowMul {g g' : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hbdd : ∀ t > 0, |g t| ≤ 1) (hder : ∀ t > 0, HasDerivAt g (g' t * t⁻¹) t) (t : ℝ) :
    HasDerivAt (posPowMul g k) ((k : ℝ) * posPowMul g (k - 1) t + posPowMul g' (k - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : posPowMul g k =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs; simp [posPowMul, not_lt.2 hs.le]
    simpa [posPowMul, not_lt.2 ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [posPowMul, lt_irrefl, ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero,
      smul_eq_mul]
    have ht0 : ContinuousAt (fun s : ℝ ↦ |s| ^ (k - 1)) 0 := by fun_prop
    rw [ContinuousAt, abs_zero, zero_pow (show k - 1 ≠ 0 by omega)] at ht0
    refine (squeeze_zero_norm (a := fun s : ℝ ↦ |s| ^ (k - 1)) (fun s ↦ ?_) ht0).mono_left
      nhdsWithin_le_nhds
    rw [Real.norm_eq_abs]; by_cases hs : 0 < s
    · simp only [hs, ↓reduceIte, abs_mul, abs_inv, abs_pow, abs_of_pos hs]
      have hpow : s ^ k = s * s ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      rw [hpow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      exact mul_le_of_le_one_right (pow_nonneg hs.le _) (hbdd s hs)
    · simp [hs]
  · have heq : posPowMul g k =ᶠ[𝓝 t] fun s ↦ s ^ k * g s := by
      filter_upwards [lt_mem_nhds ht] with s hs; simp [posPowMul, hs]
    refine (((hasDerivAt_pow k t).fun_mul (hder t ht)).congr_of_eventuallyEq heq).congr_deriv ?_
    have hpow : t ^ k * t⁻¹ = t ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
      exact mul_inv_cancel_right₀ ht.ne' _
    simp only [posPowMul, ht, ↓reduceIte]; linear_combination g' t * hpow

private lemma contDiff_succ_of_hasDerivAt (n : ℕ) {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : ContDiff ℝ (n : ℕ∞ω) f') :
    ContDiff ℝ ((n : ℕ∞ω) + 1) f := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
  rwa [show deriv f = f' from funext fun t ↦ (hd t).deriv]

private lemma contDiff_two_posPow {m : ℕ} (hm : 3 ≤ m) :
    ContDiff ℝ 2 (posPowMul (fun _ ↦ 1) m) := by
  have hd : ∀ k ≥ 2, ∀ t, HasDerivAt (posPowMul (fun _ ↦ 1) k)
      ((k : ℝ) * posPowMul (fun _ ↦ 1) (k - 1) t) t := fun k hk t ↦ by
    have h := hasDerivAt_posPowMul (g := fun _ ↦ 1) (g' := fun _ ↦ 0) hk
      (fun _ _ ↦ by norm_num) (fun s _ ↦ by simpa using hasDerivAt_const s (1 : ℝ)) t
    rwa [show posPowMul (fun _ ↦ 0) (k - 1) t = 0 by simp [posPowMul], add_zero] at h
  have hc1 : ContDiff ℝ 1 (posPowMul (fun _ ↦ 1) (m - 1)) :=
    contDiff_succ_of_hasDerivAt 0 (hd (m - 1) (by omega)) (contDiff_zero.2 <|
      continuous_const.mul <| continuous_posPowMul (by omega) (fun _ _ ↦ by norm_num)
        fun _ _ ↦ continuousAt_const)
  exact contDiff_succ_of_hasDerivAt 1 (hd m (by omega)) (contDiff_const.mul hc1)

private lemma contDiff_two_posPowTrig {k : ℕ} (hk : 3 ≤ k) :
    ContDiff ℝ 2 (posPowMul (fun t ↦ Real.cos (Real.log t)) k) ∧
      ContDiff ℝ 2 (posPowMul (fun t ↦ Real.sin (Real.log t)) k) := by
  let gc : ℝ → ℝ := fun t ↦ Real.cos (Real.log t)
  let gs : ℝ → ℝ := fun t ↦ Real.sin (Real.log t)
  have hneg : ∀ m t, posPowMul (fun s ↦ -gs s) m t = -posPowMul gs m t := fun m t ↦ by
    by_cases ht : 0 < t <;> simp [posPowMul, ht]
  have hdc : ∀ m ≥ 2, ∀ t, HasDerivAt (posPowMul gc m)
      ((m : ℝ) * posPowMul gc (m - 1) t - posPowMul gs (m - 1) t) t := fun m hm t ↦ by
    have h := hasDerivAt_posPowMul (g := gc) (g' := fun s ↦ -gs s) hm
      (fun _ _ ↦ Real.abs_cos_le_one _)
      (fun s hs ↦ (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')) t
    rwa [hneg, ← sub_eq_add_neg] at h
  have hds : ∀ m ≥ 2, ∀ t, HasDerivAt (posPowMul gs m)
      ((m : ℝ) * posPowMul gs (m - 1) t + posPowMul gc (m - 1) t) t := fun m hm t ↦
    hasDerivAt_posPowMul (g := gs) (g' := gc) hm (fun _ _ ↦ Real.abs_sin_le_one _)
      (fun s hs ↦ (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')) t
  have hcc : ∀ m ≥ 1, Continuous (posPowMul gc m) := fun m hm ↦
    continuous_posPowMul hm (fun _ _ ↦ Real.abs_cos_le_one _)
      fun s hs ↦ Real.continuous_cos.continuousAt.comp (Real.continuousAt_log hs.ne')
  have hcs : ∀ m ≥ 1, Continuous (posPowMul gs m) := fun m hm ↦
    continuous_posPowMul hm (fun _ _ ↦ Real.abs_sin_le_one _)
      fun s hs ↦ Real.continuous_sin.continuousAt.comp (Real.continuousAt_log hs.ne')
  have hc1 : ContDiff ℝ 1 (posPowMul gc (k - 1)) := contDiff_succ_of_hasDerivAt 0
    (hdc (k - 1) (by omega)) (contDiff_zero.2 <|
      (continuous_const.mul (hcc _ (by omega))).sub (hcs _ (by omega)))
  have hs1 : ContDiff ℝ 1 (posPowMul gs (k - 1)) := contDiff_succ_of_hasDerivAt 0
    (hds (k - 1) (by omega)) (contDiff_zero.2 <|
      (continuous_const.mul (hcs _ (by omega))).add (hcc _ (by omega)))
  exact ⟨contDiff_succ_of_hasDerivAt 1 (hdc k (by omega)) ((contDiff_const.mul hc1).sub hs1),
    contDiff_succ_of_hasDerivAt 1 (hds k (by omega)) ((contDiff_const.mul hs1).add hc1)⟩

/-- For `3 ≤ b` and `b - 1 < a`, `mexicanHatTilde a b` is `C²` at every nonzero point
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiffAt_mexicanHatTilde {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (mexicanHatTilde a b) x := by
  have heq : mexicanHatTilde a b =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
      posPowMul (fun _ ↦ 1) (a + 1) (1 - ‖y‖) + posPowMul (fun _ ↦ 1) b (1 - ‖y‖) -
        (y 0 / ‖y‖) * posPowMul (fun t ↦ Real.cos (Real.log t)) b (1 - ‖y‖) +
        (y 1 / ‖y‖) * posPowMul (fun t ↦ Real.sin (Real.log t)) b (1 - ‖y‖) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y (hy : y ≠ 0)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [mexicanHatTilde_def]; by_cases hy1 : ‖y‖ < 1
    · simp only [hy_pos, hy1, and_self, ↓reduceIte, posPowMul, sub_pos.2 hy1]; ring
    · simp [hy1, posPowMul, show ¬ 0 < 1 - ‖y‖ by linarith]
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
    contDiffAt_id.norm ℝ hx
  have hs : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖) x :=
    contDiffAt_const.sub hnorm
  have hx0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / ‖y‖) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).div hnorm
      (norm_ne_zero_iff.2 hx)
  have hx1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / ‖y‖) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt).div hnorm
      (norm_ne_zero_iff.2 hx)
  obtain ⟨hcos, hsin⟩ := contDiff_two_posPowTrig hb
  exact (((((contDiff_two_posPow (m := a + 1) (by omega)).contDiffAt.comp x hs).add
    ((contDiff_two_posPow hb).contDiffAt.comp x hs)).sub
      (hx0.mul (hcos.contDiffAt.comp x hs))).add
        (hx1.mul (hsin.contDiffAt.comp x hs))).congr_of_eventuallyEq heq

/-- For `3 ≤ b` and `b - 1 < a`, `mexicanHatTilde a b` is `C²` on `ℝ² \ B(0, 1 / 2)`. -/
theorem contDiffOn_mexicanHatTilde {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a) :
    ContDiffOn ℝ 2 (mexicanHatTilde a b)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := fun x hx ↦
  (contDiffAt_mexicanHatTilde hb hab fun h0 ↦
    hx (h0 ▸ Metric.mem_ball_self (by norm_num))).contDiffWithinAt

private lemma hasGradientAt_congr_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g₁ g₂ x : E}
    (h : HasGradientAt f g₁ x) (heq : g₁ = g₂) : HasGradientAt f g₂ x := heq ▸ h

private lemma hasGradientAt_fun_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv ?_
  ext v; simp only [_root_.add_apply, _root_.smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]

private lemma hasGradientAt_norm_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (polarRadialVec θ)
      (r • polarRadialVec θ) := by
  set x := r • polarRadialVec θ
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_polarRadialVec, mul_one]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (TauCeti.hasFDerivAt_norm_of_ne
    (norm_ne_zero_iff.1 (hx_norm.trans_ne hr.ne'))).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, hx_norm, x, inv_mul_cancel_left₀ hr.ne']

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  exact (hf.fun_add hg).congr_fderiv (map_add _ f' g').symm

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  exact (hf.fun_sub hg).congr_fderiv (map_sub _ f' g').symm

/-- Explicit polar decomposition of `gradient (mexicanHatTilde a b)` on the open punctured unit
ball (`x = r • polarRadialVec θ` with `0 < r < 1` and `1 ≤ b`). -/
theorem gradient_mexicanHatTilde_polar {a b : ℕ} (hb : 1 ≤ b) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    let s := 1 - r
    let β := θ + Real.log s
    gradient (mexicanHatTilde a b) (r • polarRadialVec θ) =
      (-((a + 1 : ℕ) : ℝ) * s ^ a - (b : ℝ) * s ^ (b - 1) * (1 - Real.cos β) -
          s ^ (b - 1) * Real.sin β) • polarRadialVec θ +
        ((s ^ b * Real.sin β) / r) • polarTangentVec θ := by
  intro s β; set x := r • polarRadialVec θ; have hs0 : 0 < s := sub_pos.2 hr1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_polarRadialVec, mul_one]
  have hxs : 1 - ‖x‖ = s := by rw [hx_norm]
  have hg_norm := hasGradientAt_norm_polar hr0 θ
  have hg_s : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖) (-polarRadialVec θ) x :=
    by simpa using hasGradientAt_sub (hasGradientAt_const x (1 : ℝ)) hg_norm
  have hg_y0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (WithLp.toLp 2 ![1, 0]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hg_y1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (WithLp.toLp 2 ![0, 1]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hg_inv : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖)⁻¹)
      (-(r ^ 2)⁻¹ • polarRadialVec θ) x := by
    simpa [Function.comp_def, hx_norm] using
      HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
        (hasDerivAt_inv (hx_norm.trans_ne hr0.ne')) hg_norm
  have hcs := Real.cos_sq_add_sin_sq θ
  have hg_u0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / ‖y‖)
      (-(Real.sin θ / r) • polarTangentVec θ) x := by
    simp only [div_eq_mul_inv]
    refine hasGradientAt_congr_grad (hasGradientAt_fun_mul hg_y0 hg_inv) ?_
    ext i; fin_cases i
    · simp [x, hx_norm]; field_simp [hr0.ne']; nlinarith
    · simp [x, hx_norm]; field_simp [hr0.ne']
  have hg_u1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / ‖y‖)
      ((Real.cos θ / r) • polarTangentVec θ) x := by
    simp only [div_eq_mul_inv]
    refine hasGradientAt_congr_grad (hasGradientAt_fun_mul hg_y1 hg_inv) ?_
    ext i; fin_cases i
    · simp [x, hx_norm]; field_simp [hr0.ne']
    · simp [x, hx_norm]; field_simp [hr0.ne']; nlinarith
  have hg_cos : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.log (1 - ‖y‖)))
      ((Real.sin (Real.log s) / s) • polarRadialVec θ) x := by
    have hd1 := hxs ▸ (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs0.ne')
    refine hasGradientAt_congr_grad (HasDerivAt.comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖) hd1 hg_s) ?_
    ext i; simp [hxs, div_eq_mul_inv, mul_comm]
  have hg_sin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.log (1 - ‖y‖)))
      (-(Real.cos (Real.log s) / s) • polarRadialVec θ) x := by
    have hd1 := hxs ▸ (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs0.ne')
    refine hasGradientAt_congr_grad (HasDerivAt.comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖) hd1 hg_s) ?_
    ext i; simp [hxs, div_eq_mul_inv]
  have hg_pow : ∀ m : ℕ, HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖) ^ m)
      (-((m : ℝ) * s ^ (m - 1)) • polarRadialVec θ) x := fun m ↦ by
    refine hasGradientAt_congr_grad (HasDerivAt.comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖) (hxs ▸ hasDerivAt_pow m s) hg_s) ?_
    ext i; simp [hxs]
  have hux0 : x 0 / ‖x‖ = Real.cos θ := by simp [x, hx_norm, mul_div_cancel_left₀ _ hr0.ne']
  have hux1 : x 1 / ‖x‖ = Real.sin θ := by simp [x, hx_norm, mul_div_cancel_left₀ _ hr0.ne']
  have hg_osc : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ((y 0 / ‖y‖) * Real.cos (Real.log (1 - ‖y‖)) -
        (y 1 / ‖y‖) * Real.sin (Real.log (1 - ‖y‖))))
      (-(Real.sin β / s) • polarRadialVec θ + (Real.sin β / r) • polarTangentVec θ) x := by
    refine hasGradientAt_congr_grad (hasGradientAt_sub (hasGradientAt_const x (1 : ℝ))
      (hasGradientAt_sub (hasGradientAt_fun_mul hg_u0 hg_cos)
        (hasGradientAt_fun_mul hg_u1 hg_sin))) ?_
    ext i; simp only [hxs, hux0, hux1, β, Real.sin_add θ (Real.log s), PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
  have hg_tot := hasGradientAt_add (hg_pow (a + 1)) (hasGradientAt_fun_mul (hg_pow b) hg_osc)
  have heq : mexicanHatTilde a b =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 - ‖y‖) ^ (a + 1) + (1 - ‖y‖) ^ b * (1 - ((y 0 / ‖y‖) * Real.cos (Real.log (1 - ‖y‖)) -
        (y 1 / ‖y‖) * Real.sin (Real.log (1 - ‖y‖)))) := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hx_norm ▸ hr0, hx_norm ▸ hr1⟩]
      with y hy
    rw [mexicanHatTilde_def, ite_eq_left_iff.2 fun h ↦ absurd ⟨hy.1, hy.2⟩ h]
  rw [(hg_tot.congr_of_eventuallyEq heq).gradient]
  have hpowb : s ^ b / s = s ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ]
    exact mul_div_cancel_right₀ _ hs0.ne'
  ext i; simp only [Nat.add_sub_cancel, hxs, hux0, hux1, ← Real.cos_add θ (Real.log s),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -(Real.sin β * (polarRadialVec θ i)) * hpowb

/-- Outside the open unit ball (`1 ≤ ‖x‖`), `gradient (mexicanHatTilde a b) x = 0` when `3 ≤ b`
and `b - 1 < a`. -/
theorem gradient_mexicanHatTilde_eq_zero_of_one_le_norm {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    gradient (mexicanHatTilde a b) x = 0 := by
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hzero_gt : ∀ y : EuclideanSpace ℝ (Fin 2), 1 < ‖y‖ →
      gradient (mexicanHatTilde a b) y = 0 := fun y hy ↦ by
    have heq : mexicanHatTilde a b =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact mexicanHatTilde_eq_zero_of_one_le_norm hz.le
    exact ((hasGradientAt_const y (0 : ℝ)).congr_of_eventuallyEq heq).gradient
  rcases hx.lt_or_eq with hgt | heq_one
  · exact hzero_gt x hgt
  · have hcont : ContinuousAt (gradient (mexicanHatTilde a b)) x :=
      ((contDiffAt_mexicanHatTilde hb hab hx_ne).gradient_right (m := 1) (by norm_num)).continuousAt
    have htend_x : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) • x) atTop (𝓝 x) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).smul_const
          x
    have htend_g : Tendsto (fun k : ℕ ↦ gradient (mexicanHatTilde a b)
        ((1 + 1 / ((k : ℝ) + 1)) • x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun k ↦ (hzero_gt _ ?_).symm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← heq_one, mul_one]
      linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity]
    exact tendsto_nhds_unique (hcont.tendsto.comp htend_x) htend_g

/-- Any function `f` agreeing with `mexicanHatTilde a b` on `(Metric.ball 0 (1 / 2))ᶜ` has the
same gradient as `mexicanHatTilde a b` at every point `x` with `1 / 2 < ‖x‖`. -/
theorem gradient_eq_mexicanHatTilde_of_lt_norm {a b : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ, f y = mexicanHatTilde a b y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 < ‖x‖) :
    gradient f x = gradient (mexicanHatTilde a b) x := by
  have heq : f =ᶠ[𝓝 x] mexicanHatTilde a b := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf y (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hy.le)
  simp only [gradient, heq.fderiv_eq]

/-! ### 4. Smooth `L`-Smooth Extension `mexicanHatSmoothExt` -/

private def radialCutoff (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition ((36 / 5 : ℝ) * (‖x‖ ^ 2 - 1 / 9))

private lemma radialCutoff_eq_zero_of_norm_le {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1 / 3) :
    radialCutoff x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])

private lemma radialCutoff_eq_one_of_le_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 ≤ ‖x‖) :
    radialCutoff x = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)

private lemma contDiff_radialCutoff : ContDiff ℝ 2 radialCutoff :=
  (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))

/-- Global `C²` extension of `mexicanHatTilde a b` to `EuclideanSpace ℝ (Fin 2)` obtained by
multiplying by a smooth radial cutoff vanishing on `‖x‖ ≤ 1 / 3` and equal to `1` on
`1 / 2 ≤ ‖x‖`. -/
def mexicanHatSmoothExt (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialCutoff x * mexicanHatTilde a b x

/-- Definitional unfolding of `mexicanHatSmoothExt`. -/
theorem mexicanHatSmoothExt_def (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    mexicanHatSmoothExt a b x =
      Real.smoothTransition ((36 / 5 : ℝ) * (‖x‖ ^ 2 - 1 / 9)) * mexicanHatTilde a b x := by
  rfl

/-- For `3 ≤ b` and `b - 1 < a`, `mexicanHatSmoothExt a b` is globally `C²` on `ℝ²`. -/
theorem contDiff_mexicanHatSmoothExt {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a) :
    ContDiff ℝ 2 (mexicanHatSmoothExt a b) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx0 : x = 0
  · subst hx0
    have heq : mexicanHatSmoothExt a b =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (by norm_num : (0 : ℝ) < 1 / 3)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp [mexicanHatSmoothExt, radialCutoff_eq_zero_of_norm_le hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact contDiff_radialCutoff.contDiffAt.mul (contDiffAt_mexicanHatTilde hb hab hx0)

/-- `mexicanHatSmoothExt a b` agrees identically with `mexicanHatTilde a b` on
`(Metric.ball 0 (1 / 2))ᶜ`. -/
theorem mexicanHatSmoothExt_eq_on_compl_ball (a b : ℕ) :
    ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      mexicanHatSmoothExt a b x = mexicanHatTilde a b x := fun x hx ↦ by
  have hnorm : 1 / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  simp [mexicanHatSmoothExt, radialCutoff_eq_one_of_le_norm hnorm]

/-- `mexicanHatSmoothExt a b` is globally nonnegative on `ℝ²`. -/
theorem mexicanHatSmoothExt_nonneg (a b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mexicanHatSmoothExt a b x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (mexicanHatTilde_nonneg a b x)

/-- `mexicanHatSmoothExt a b` vanishes outside the open unit ball (`1 ≤ ‖x‖`). -/
theorem mexicanHatSmoothExt_eq_zero_of_one_le_norm (a b : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : 1 ≤ ‖x‖) :
    mexicanHatSmoothExt a b x = 0 := by
  simp [mexicanHatSmoothExt, mexicanHatTilde_eq_zero_of_one_le_norm hx]

/-- For `3 ≤ b` and `b - 1 < a`, `mexicanHatSmoothExt a b` is globally `L`-smooth for some
`L > 0`. -/
theorem exists_isLSmooth_mexicanHatSmoothExt {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a) :
    ∃ L > 0, IsLSmooth L (mexicanHatSmoothExt a b) := by
  have hC2 := contDiff_mexicanHatSmoothExt hb hab
  set g := gradient (mexicanHatSmoothExt a b)
  have hgC1 : ContDiff ℝ 1 g := hC2.gradient_right (m := 1) (by norm_num)
  have hg_diff : Differentiable ℝ g := hgC1.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).bddAbove_image
    (continuous_norm.comp (hgC1.continuous_fderiv one_ne_zero)).continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    isLSmooth_iff.2 ⟨hC2.differentiable (by norm_num), fun x y ↦ ?_⟩⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ g z‖ ≤ max M 1 := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    · exact (hM (mem_image_of_mem _ hz)).trans (le_max_left M 1)
    · have hz1 : 1 < ‖z‖ := by
        have hz2 : 2 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      have hg_zero : g =ᶠ[𝓝 z] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
        have hf_zero : mexicanHatSmoothExt a b =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
          exact mexicanHatSmoothExt_eq_zero_of_one_le_norm a b u hu.le
        exact ((hasGradientAt_const w (0 : ℝ)).congr_of_eventuallyEq hf_zero).gradient
      rw [hg_zero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact zero_le_one.trans (le_max_right M 1)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg_diff z)
    (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)

/-- Existence of a globally `C²` and `L`-smooth function `f : ℝ² → ℝ` (`L > 0`) agreeing with
`mexicanHatTilde a b` on `(Metric.ball 0 (1 / 2))ᶜ`. -/
theorem exists_isLSmooth_extension_mexicanHatTilde {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ),
      0 < L ∧ ContDiff ℝ 2 f ∧ IsLSmooth L f ∧
      ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
        f x = mexicanHatTilde a b x := by
  obtain ⟨L, hL_pos, hLs⟩ := exists_isLSmooth_mexicanHatSmoothExt hb hab
  exact ⟨mexicanHatSmoothExt a b, L, hL_pos, contDiff_mexicanHatSmoothExt hb hab, hLs,
    mexicanHatSmoothExt_eq_on_compl_ball a b⟩

/-! ### 5. Step-Size Choice, One-Step Descent, and Preconditioner Loewner Bounds -/

private lemma inner_mul_self_eq_norm_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (H * H).toEuclideanLin u⟫_ℝ = ‖H.toEuclideanLin u‖ ^ 2 := by
  have hadj : (H.toEuclideanLin).adjoint = H.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, show Matrix.toLpLin 2 2 H = H.toEuclideanLin from rfl,
    ← LinearMap.adjoint_inner_left, hadj]

private lemma dotProduct_mulVec_eq_inner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- One-step quadratic descent inequality for AdaGrad on any `L`-smooth function `f`. -/
theorem adaGradIter_succ_le_of_isLSmooth {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (variant : AdaGradVariant) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    let x := adaGradIter variant f δ η x₀
    let Γ_k := adaGradPrecond variant f δ η x₀ k
    let g_k := gradient f (x k)
    f (x (k + 1)) ≤
      f (x k) - ⟪g_k, (η • Γ_k - (L / 2 * η ^ 2) • (Γ_k * Γ_k)).toEuclideanLin g_k⟫_ℝ := by
  intro x Γ_k g_k
  have hdesc := (abs_le.1 (hf.abs_sub_inner_gradient_le (x k) (x (k + 1)))).2
  have hstep : x (k + 1) - x k = -(η • Γ_k.toEuclideanLin g_k) := by
    simp [x, Γ_k, g_k, sub_eq_add_neg]
  have hsymm := (inner_mul_self_eq_norm_sq (isHermitian_adaGradPrecond variant f δ η x₀ k) g_k).symm
  rw [hstep, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hsymm] at hdesc
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right]; linarith

private lemma inner_adaGradPrecond_le {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (adaGradPrecond variant f δ η x₀ k).toEuclideanLin u⟫_ℝ ≤ (1 / δ) * ‖u‖ ^ 2 := by
  set G := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (adaGradPrecond variant f δ η x₀ k)
  have hop : ‖G‖ ≤ 1 / δ :=
    (Matrix.l2_opNorm_toEuclideanCLM _).trans_le (norm_adaGradPrecond_le variant f hδ η x₀ k)
  rw [← Matrix.toEuclideanCLM_apply]
  calc ⟪u, G u⟫_ℝ ≤ ‖u‖ * (‖G‖ * ‖u‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (G.le_opNorm u) (norm_nonneg u))
    _ ≤ ‖u‖ * ((1 / δ) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop (norm_nonneg u)) (norm_nonneg u)
    _ = (1 / δ) * ‖u‖ ^ 2 := by ring

private lemma inner_adaGradPrecond_sq_le {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, (adaGradPrecond variant f δ η x₀ k * adaGradPrecond variant f δ η x₀ k).toEuclideanLin g⟫_ℝ
      ≤ (1 / δ) * ⟪g, (adaGradPrecond variant f δ η x₀ k).toEuclideanLin g⟫_ℝ := by
  set Γ := adaGradPrecond variant f δ η x₀ k
  have hpsd : Γ.PosSemidef := (posDef_adaGradPrecond variant f hδ η x₀ k).posSemidef
  let S := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (CFC.sqrt Γ)
  let G := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Γ
  have hSS : ∀ u, S (S u) = G u := fun u ↦
    DFunLike.congr_fun (by rw [← map_mul, CFC.sqrt_mul_sqrt_self Γ hpsd.nonneg] : S * S = G) u
  have hSu_sq : ∀ u, ‖S u‖ ^ 2 = ⟪u, G u⟫_ℝ := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simpa [S, G, CFC.sqrt_mul_sqrt_self Γ hpsd.nonneg] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Γ (1 : Matrix (Fin n) (Fin n) ℝ) u
  rw [inner_mul_self_eq_norm_sq hpsd.isHermitian g]
  have hSg : ⟪S g, G (S g)⟫_ℝ ≤ (1 / δ) * ‖S g‖ ^ 2 := by
    simpa [G, Matrix.toEuclideanCLM_apply] using inner_adaGradPrecond_le variant f hδ η x₀ k (S g)
  rw [← hSu_sq (S g), hSS g, hSu_sq g] at hSg
  simpa [G, Matrix.toEuclideanCLM_apply] using hSg

/-- Under the step-size condition `η / δ ≤ 1 / L` (`0 < L, η, δ`), each AdaGrad step decreases
`f` by at least `η * ⟪g_k, (Γ_k - (δ / 2) • Γ_k²) g_k⟫_ℝ` and at least
`(1 / 2) * η * ⟪g_k, Γ_k g_k⟫_ℝ`. -/
theorem adaGradIter_succ_descent_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (variant : AdaGradVariant)
    {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ) (hstep : η / δ ≤ 1 / L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x := adaGradIter variant f δ η x₀
    let Γ_k := adaGradPrecond variant f δ η x₀ k
    let g_k := gradient f (x k)
    f (x (k + 1)) ≤ f (x k) - η * ⟪g_k, (Γ_k - (δ / 2) • (Γ_k * Γ_k)).toEuclideanLin g_k⟫_ℝ ∧
      f (x (k + 1)) ≤ f (x k) - (1 / 2) * η * ⟪g_k, Γ_k.toEuclideanLin g_k⟫_ℝ := by
  intro x Γ_k g_k
  have hLη : L * η ≤ δ := by linarith [(div_le_div_iff₀ hδ hL).1 hstep]
  have hquad := adaGradIter_succ_le_of_isLSmooth hf variant δ η x₀ k
  dsimp only at hquad
  have hsq_nn : 0 ≤ ⟪g_k, (Γ_k * Γ_k).toEuclideanLin g_k⟫_ℝ := by
    rw [inner_mul_self_eq_norm_sq (isHermitian_adaGradPrecond variant f δ η x₀ k) g_k]
    exact sq_nonneg _
  have hcoef : L / 2 * η ^ 2 ≤ η * (δ / 2) := by nlinarith
  have hfirst : f (x (k + 1)) ≤
      f (x k) - η * ⟪g_k, (Γ_k - (δ / 2) • (Γ_k * Γ_k)).toEuclideanLin g_k⟫_ℝ := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right] at hquad ⊢; nlinarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hhalf : (δ / 2) * ⟪g_k, (Γ_k * Γ_k).toEuclideanLin g_k⟫_ℝ ≤
      (1 / 2) * ⟪g_k, Γ_k.toEuclideanLin g_k⟫_ℝ := by
    calc (δ / 2) * ⟪g_k, (Γ_k * Γ_k).toEuclideanLin g_k⟫_ℝ
        ≤ (δ / 2) * ((1 / δ) * ⟪g_k, Γ_k.toEuclideanLin g_k⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (inner_adaGradPrecond_sq_le variant f hδ η x₀ k g_k)
            (by positivity)
      _ = (1 / 2) * ⟪g_k, Γ_k.toEuclideanLin g_k⟫_ℝ := by field_simp [hδ.ne']
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right]; nlinarith

/-- Objective values `k ↦ f (x_k)` are monotonically nonincreasing when `η / δ ≤ 1 / L`. -/
theorem antitone_adaGradIter_val_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (variant : AdaGradVariant)
    {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ) (hstep : η / δ ≤ 1 / L)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ f (adaGradIter variant f δ η x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hd := (adaGradIter_succ_descent_of_isLSmooth hf variant hL hη hδ hstep x₀ k).2
    have hnn := (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)).trans
      (le_inner_adaGradPrecond_self variant f hδ η x₀ k
        (gradient f (adaGradIter variant f δ η x₀ k)))
    nlinarith

private lemma inv_add_le_inv_sub_half_sq {x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    1 / (x + δ) ≤ 1 / x - δ / (2 * x ^ 2) := by
  have hx_pos : 0 < x := hδ.trans_le hx
  rw [← sub_nonneg, show (1 / x - δ / (2 * x ^ 2)) - 1 / (x + δ) =
      δ * (x - δ) / (2 * x ^ 2 * (x + δ)) by
    field_simp [hx_pos.ne', (show x + δ ≠ 0 by positivity)]; ring]
  exact div_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hx)) (by positivity)

private lemma scalar_sqrt_add_sub_le {R δ s : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hs : 0 ≤ s) :
    Real.sqrt (R ^ 2 + s) - R ≤
      s * (1 / Real.sqrt (R ^ 2 + s) - δ / (2 * (Real.sqrt (R ^ 2 + s)) ^ 2)) := by
  set X := Real.sqrt (R ^ 2 + s)
  have hR_pos : 0 < R := hδ.trans_le hR
  have hX_ge_R : R ≤ X := (Real.sqrt_sq hR_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hdiff : X - R = s / (X + R) := by
    have hsq : X ^ 2 = R ^ 2 + s := Real.sq_sqrt (by positivity)
    field_simp [(show X + R ≠ 0 by linarith)]; linarith
  calc X - R = s / (X + R) := hdiff
    _ ≤ s / (X + δ) := div_le_div_of_nonneg_left hs (by linarith) (by linarith)
    _ = s * (1 / (X + δ)) := by ring
    _ ≤ s * (1 / X - δ / (2 * X ^ 2)) :=
        mul_le_mul_of_nonneg_left (inv_add_le_inv_sub_half_sq hδ (hR.trans hX_ge_R)) hs

private lemma sqrt_add_sum_sub_le_sum {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) :
    Real.sqrt (δ ^ 2 + ∑ i ∈ s, u i) - δ ≤ ∑ i ∈ s, (Real.sqrt (δ ^ 2 + u i) - δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.sqrt_sq hδ.le]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have huj : 0 ≤ u j := hu j (Finset.mem_insert_self j s)
    have hus : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    set a := Real.sqrt (δ ^ 2 + u j) - δ; set b := Real.sqrt (δ ^ 2 + ∑ i ∈ s, u i) - δ
    have ha : 0 ≤ a :=
      sub_nonneg.2 ((Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
    have hb : 0 ≤ b :=
      sub_nonneg.2 ((Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
    have ha_sq : (a + δ) ^ 2 = δ ^ 2 + u j := by
      simpa [a] using Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + u j)
    have hb_sq : (b + δ) ^ 2 = δ ^ 2 + ∑ i ∈ s, u i := by
      simpa [b] using Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + ∑ i ∈ s, u i)
    have hle : Real.sqrt (δ ^ 2 + (u j + ∑ i ∈ s, u i)) ≤ δ + a + b := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ δ + a + b)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha hb])
    linarith [ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
private lemma continuous_u_sq_div {a : ℝ} (ha : 0 < a) :
    Continuous (fun u : ℝ ↦ u ^ 2 / (u ^ 2 + a ^ 2)) :=
  Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
private lemma continuous_u_sq_div_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun u : ℝ ↦ u ^ 2 / ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))) :=
  Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
private lemma integral_u_sq_div_le {x δ R : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hR : 0 ≤ R) :
    ∫ u in (0 : ℝ)..R, u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + x ^ 2)) ≤
      (Real.pi / 2) / (x + δ) := by
  have hx_pos : 0 < x := hδ.trans_le hx
  rcases hx.eq_or_lt with rfl | hlt
  · let F : ℝ → ℝ := fun u ↦ (Real.arctan (u / δ) / δ - u / (u ^ 2 + δ ^ 2)) / 2
    have hderiv : ∀ u : ℝ, HasDerivAt F (u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + δ ^ 2))) u :=
      fun u ↦ by
        have hd1 := ((Real.hasDerivAt_arctan (u / δ)).comp u
          ((hasDerivAt_id u).div_const δ)).div_const δ
        have hd2 := (hasDerivAt_id u).div
          ((hasDerivAt_pow 2 u).add_const (δ ^ 2)) (by positivity : u ^ 2 + δ ^ 2 ≠ 0)
        refine ((hd1.sub hd2).div_const 2).congr_deriv ?_
        simp only [id_eq]
        field_simp [hδ.ne', (by positivity : u ^ 2 + δ ^ 2 ≠ 0),
          (by positivity : 1 + (u / δ) ^ 2 ≠ 0)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      ((continuous_u_sq_div_prod hδ hδ).intervalIntegrable 0 R),
      show F 0 = 0 by simp [F], sub_zero]; dsimp only [F]
    have hdiv : Real.arctan (R / δ) / δ ≤ (Real.pi / 2) / δ :=
      div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le hδ.le
    linarith [show 0 ≤ R / (R ^ 2 + δ ^ 2) by positivity,
      show ((Real.pi / 2) / δ) / 2 = (Real.pi / 2) / (δ + δ) by ring]
  · let F : ℝ → ℝ := fun u ↦ (x * Real.arctan (u / x) - δ * Real.arctan (u / δ)) / (x ^ 2 - δ ^ 2)
    have hdiff_pos : 0 < x ^ 2 - δ ^ 2 := by nlinarith
    have hderiv : ∀ u : ℝ, HasDerivAt F (u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + x ^ 2))) u :=
      fun u ↦ by
        have hd1 := ((Real.hasDerivAt_arctan (u / x)).comp u
          ((hasDerivAt_id u).div_const x)).const_mul x
        have hd2 := ((Real.hasDerivAt_arctan (u / δ)).comp u
          ((hasDerivAt_id u).div_const δ)).const_mul δ
        refine ((hd1.sub hd2).div_const (x ^ 2 - δ ^ 2)).congr_deriv ?_
        field_simp [hδ.ne', hx_pos.ne', hdiff_pos.ne', (by positivity : u ^ 2 + δ ^ 2 ≠ 0),
          (by positivity : u ^ 2 + x ^ 2 ≠ 0), (by positivity : 1 + (u / x) ^ 2 ≠ 0),
          (by positivity : 1 + (u / δ) ^ 2 ≠ 0)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      ((continuous_u_sq_div_prod hδ hx_pos).intervalIntegrable 0 R),
      show F 0 = 0 by simp [F], sub_zero]
    have hmono : Monotone F := monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt)
      fun u ↦ by rw [(hderiv u).deriv]; positivity
    have htx := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hx_pos)
    have htδ := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hδ)
    have htend : Tendsto F atTop (𝓝 ((Real.pi / 2) / (x + δ))) := by
      have hlim := ((htx.const_mul x).sub (htδ.const_mul δ)).div_const (x ^ 2 - δ ^ 2)
      rwa [show (x * (Real.pi / 2) - δ * (Real.pi / 2)) / (x ^ 2 - δ ^ 2) =
          (Real.pi / 2) / (x + δ) by
        rw [show x ^ 2 - δ ^ 2 = (x - δ) * (x + δ) by ring]
        field_simp [(by positivity : x + δ ≠ 0), sub_ne_zero.2 hlt.ne']] at hlim
    exact ge_of_tendsto htend (eventually_ge_atTop R |>.mono fun S hS ↦ hmono hS)

private lemma unitary_conj_diagonal_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : star U * U = 1) (d₁ d₂ : Fin n → ℝ) :
    (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U) =
      U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * star U := by
  calc (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U)
      = U * Matrix.diagonal d₁ * (star U * U) * Matrix.diagonal d₂ * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * star U := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
private lemma unitary_conj_smul_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * star U = 1) (c : ℝ) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ ↦ c) * star U := by
  have hd : Matrix.diagonal (fun _ : Fin n ↦ c) = c • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
private lemma unitary_conj_diagonal_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : star U * U = 1) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * star U).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
private lemma unitary_conj_diagonal_posSemidef {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      star (U : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  (Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).2
    (Matrix.posSemidef_diagonal_iff.2 hd)
private lemma cfcSqrt_eq_unitary_diagonal {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    let hHh := hH.isHermitian; let U : Matrix (Fin n) (Fin n) ℝ := hHh.eigenvectorUnitary
    CFC.sqrt H = U * Matrix.diagonal (fun i ↦ Real.sqrt (hHh.eigenvalues i)) * star U := by
  intro hHh U
  have hU_smul : star U * U = 1 := Unitary.coe_star_mul_self hHh.eigenvectorUnitary
  let S := U * Matrix.diagonal (fun i ↦ Real.sqrt (hHh.eigenvalues i)) * star U
  have hS_psd : S.PosSemidef :=
    unitary_conj_diagonal_posSemidef hHh.eigenvectorUnitary fun _ ↦ Real.sqrt_nonneg _
  rw [CFC.sqrt_eq_iff H S hH.nonneg hS_psd.nonneg]; dsimp only [S]
  rw [unitary_conj_diagonal_mul hU_smul,
    show (fun i ↦ Real.sqrt (hHh.eigenvalues i) * Real.sqrt (hHh.eigenvalues i)) =
      hHh.eigenvalues from funext fun i ↦ Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]
  exact (by simpa [U, Unitary.conjStarAlgAut_apply] using hHh.spectral_theorem : H = _).symm

private lemma inner_unitary_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, (U * Matrix.diagonal d * star U).toEuclideanLin g⟫_ℝ =
      ∑ i, d i * ((star U *ᵥ g.ofLp) i) ^ 2 := by
  set w := star U *ᵥ g.ofLp
  have htr : ∀ z : Fin n → ℝ, g.ofLp ⬝ᵥ (U *ᵥ z) = w ⬝ᵥ z := fun z ↦ by
    have hstar : ∀ i j, (star U) i j = U j i := fun _ _ ↦ rfl
    simp only [w, dotProduct, Matrix.mulVec, hstar, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← dotProduct_mulVec_eq_inner, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change g.ofLp ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ w)) = _
  rw [htr]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eigenvalues_ge_of_sub_smul_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hM_herm : M.IsHermitian)
    (hsub : (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i : Fin n) :
    c ≤ hM_herm.eigenvalues i := by
  let v := hM_herm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
  have hdot := hsub.dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, hM_herm.mulVec_eigenvectorBasis i, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [show v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫_ℝ by rw [PiLp.inner_apply]; simp [dotProduct, sq],
      real_inner_self_eq_norm_sq, hv_norm, one_pow]
  rw [star_trivial, hvv, mul_one, mul_one] at hdot; linarith

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ u in a..b, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfs : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add ((hf j (Finset.mem_insert_self j s)).intervalIntegrable a b)
      ((continuous_finset_sum_real s hfs).intervalIntegrable a b), ih hfs]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun R ↦ ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rankOne_trace_sqrt_sub_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hB : (B - (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (g : EuclideanSpace ℝ (Fin n)) :
    let A := B + Matrix.vecMulVec g.ofLp g.ofLp
    let Γ := (CFC.sqrt A)⁻¹
    (CFC.sqrt A - CFC.sqrt B).trace ≤ ⟪g, (Γ - (δ / 2) • (Γ * Γ)).toEuclideanLin g⟫_ℝ := by
  intro A Γ; set M := Matrix.vecMulVec g.ofLp g.ofLp
  have hM_psd : M.PosSemidef := by
    simpa only [M, adaGradGradMatrix_adaFull] using posSemidef_adaGradGradMatrix .adaFull g
  have hδ_psd : ((δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sq_nonneg δ)
  have hB_psd : B.PosSemidef := sub_add_cancel B ((δ ^ 2) • 1) ▸ hB.add hδ_psd
  have hA_sub : (A - (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (show A - (δ ^ 2) • 1 = (B - (δ ^ 2) • 1) + M by dsimp [A, M]; abel) ▸ hB.add hM_psd
  have hA_psd : A.PosSemidef := sub_add_cancel A ((δ ^ 2) • 1) ▸ hA_sub.add hδ_psd
  have hA_herm := hA_psd.isHermitian; have hB_herm := hB_psd.isHermitian
  let UA : Matrix (Fin n) (Fin n) ℝ := hA_herm.eigenvectorUnitary
  let UB : Matrix (Fin n) (Fin n) ℝ := hB_herm.eigenvectorUnitary
  have hUA_mul : UA * star UA = 1 := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
  have hUA_smul : star UA * UA = 1 := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
  have hUB_mul : UB * star UB = 1 := Unitary.coe_mul_star_self hB_herm.eigenvectorUnitary
  have hUB_smul : star UB * UB = 1 := Unitary.coe_star_mul_self hB_herm.eigenvectorUnitary
  have hA_diag : A = UA * Matrix.diagonal hA_herm.eigenvalues * star UA := by
    simpa [UA, Unitary.conjStarAlgAut_apply] using hA_herm.spectral_theorem
  have hB_diag : B = UB * Matrix.diagonal hB_herm.eigenvalues * star UB := by
    simpa [UB, Unitary.conjStarAlgAut_apply] using hB_herm.spectral_theorem
  have hLA_ge := eigenvalues_ge_of_sub_smul_posSemidef hA_herm hA_sub
  have hLB_ge := eigenvalues_ge_of_sub_smul_posSemidef hB_herm hB
  set x : Fin n → ℝ := fun i ↦ Real.sqrt (hA_herm.eigenvalues i)
  set y : Fin n → ℝ := fun i ↦ Real.sqrt (hB_herm.eigenvalues i)
  have hx_ge : ∀ i, δ ≤ x i := fun i ↦
    (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (hLA_ge i))
  have hy_ge : ∀ i, δ ≤ y i := fun i ↦
    (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (hLB_ge i))
  have hx_sq : ∀ i, (x i) ^ 2 = hA_herm.eigenvalues i := fun i ↦
    Real.sq_sqrt ((sq_nonneg δ).trans (hLA_ge i))
  have hy_sq : ∀ i, (y i) ^ 2 = hB_herm.eigenvalues i := fun i ↦
    Real.sq_sqrt ((sq_nonneg δ).trans (hLB_ge i))
  have hXA : CFC.sqrt A = UA * Matrix.diagonal x * star UA := cfcSqrt_eq_unitary_diagonal hA_psd
  have hXB : CFC.sqrt B = UB * Matrix.diagonal y * star UB := cfcSqrt_eq_unitary_diagonal hB_psd
  have hΓ_eq : Γ = UA * Matrix.diagonal (fun i ↦ 1 / x i) * star UA := by
    dsimp only [Γ]; rw [hXA]; refine Matrix.inv_eq_right_inv ?_
    rw [unitary_conj_diagonal_mul hUA_smul,
      show (fun i ↦ x i * (1 / x i)) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ mul_one_div_cancel (hδ.trans_le (hx_ge i)).ne',
      Matrix.diagonal_one, Matrix.mul_one, hUA_mul]
  set w := star UA *ᵥ g.ofLp
  have hlhs_eq : (CFC.sqrt A - CFC.sqrt B).trace = ∑ i, (x i - y i) := by
    rw [Matrix.trace_sub, hXA, hXB, unitary_conj_diagonal_trace hUA_smul,
      unitary_conj_diagonal_trace hUB_smul, ← Finset.sum_sub_distrib]
  have hrhs_eq : ⟪g, (Γ - (δ / 2) • (Γ * Γ)).toEuclideanLin g⟫_ℝ =
      ∑ i, (w i) ^ 2 * (1 / x i - δ / (2 * (x i) ^ 2)) := by
    have hΓ_sub : Γ - (δ / 2) • (Γ * Γ) =
        UA * Matrix.diagonal (fun i ↦ 1 / x i - δ / (2 * (x i) ^ 2)) * star UA := by
      rw [hΓ_eq, unitary_conj_diagonal_mul hUA_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      have hsm : (δ / 2) • Matrix.diagonal (fun i ↦ 1 / x i * (1 / x i)) =
          Matrix.diagonal (fun i ↦ δ / (2 * (x i) ^ 2)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      rw [hsm, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hΓ_sub, inner_unitary_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpt : ∀ u : ℝ,
      ∑ i, (u ^ 2 / (u ^ 2 + (y i) ^ 2) - u ^ 2 / (u ^ 2 + (x i) ^ 2)) ≤
        ∑ i, (w i) ^ 2 * (u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + (x i) ^ 2))) := fun u ↦ by
    let C := (u ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + B
    let Q := UB * Matrix.diagonal (fun i ↦ 1 / (u ^ 2 + (y i) ^ 2)) * star UB
    let P := UA * Matrix.diagonal (fun i ↦ 1 / (u ^ 2 + (x i) ^ 2)) * star UA
    have hC_diag : C = UB * Matrix.diagonal (fun i ↦ u ^ 2 + (y i) ^ 2) * star UB := by
      dsimp only [C]
      rw [unitary_conj_smul_one hUB_mul (u ^ 2), hB_diag,
        show hB_herm.eigenvalues = fun i ↦ (y i) ^ 2 from funext fun i ↦ (hy_sq i).symm,
        ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    have hCA_diag : C + M = UA * Matrix.diagonal (fun i ↦ u ^ 2 + (x i) ^ 2) * star UA := by
      rw [show C + M = (u ^ 2) • 1 + A by dsimp [C, A, M]; abel,
        unitary_conj_smul_one hUA_mul (u ^ 2), hA_diag,
        show hA_herm.eigenvalues = fun i ↦ (x i) ^ 2 from funext fun i ↦ (hx_sq i).symm,
        ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    have hCQ : C * Q = 1 := by
      rw [hC_diag, unitary_conj_diagonal_mul hUB_smul,
        show (fun i ↦ (u ^ 2 + (y i) ^ 2) * (1 / (u ^ 2 + (y i) ^ 2))) = fun _ ↦ 1 from
          funext fun i ↦ mul_one_div_cancel (by have := hδ.trans_le (hy_ge i); positivity),
        Matrix.diagonal_one, Matrix.mul_one, hUB_mul]
    have hPC : P * (C + M) = 1 := by
      rw [hCA_diag, unitary_conj_diagonal_mul hUA_smul,
        show (fun i ↦ 1 / (u ^ 2 + (x i) ^ 2) * (u ^ 2 + (x i) ^ 2)) = fun _ ↦ 1 from
          funext fun i ↦ one_div_mul_cancel (by have := hδ.trans_le (hx_ge i); positivity),
        Matrix.diagonal_one, Matrix.mul_one, hUA_mul]
    have hQ_psd : Q.PosSemidef := unitary_conj_diagonal_posSemidef hB_herm.eigenvectorUnitary
      fun i ↦ by have := hδ.trans_le (hy_ge i); positivity
    set q := Q *ᵥ g.ofLp; set α := 1 + g.ofLp ⬝ᵥ q
    have hα_pos : 0 < α := by
      have hgq_nn : 0 ≤ g.ofLp ⬝ᵥ q := by simpa [q] using hQ_psd.dotProduct_mulVec_nonneg g.ofLp
      dsimp [α]; linarith
    have hCq : C *ᵥ q = g.ofLp := by rw [Matrix.mulVec_mulVec, hCQ, Matrix.one_mulVec]
    have hCMq : (C + M) *ᵥ q = α • g.ofLp := by
      rw [Matrix.add_mulVec, hCq]; ext i
      simp only [M, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, α, mul_assoc, ← Finset.mul_sum]; ring
    have hPg : P *ᵥ g.ofLp = α⁻¹ • q := by
      have hq : q = α • (P *ᵥ g.ofLp) := by
        calc q = (P * (C + M)) *ᵥ q := by rw [hPC, Matrix.one_mulVec]
          _ = α • (P *ᵥ g.ofLp) := by rw [← Matrix.mulVec_mulVec, hCMq, Matrix.mulVec_smul]
      rw [hq, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    have hQP : Q - P = P * M * Q := by
      calc Q - P = (P * (C + M)) * Q - P * (C * Q) := by
            rw [hPC, hCQ, Matrix.one_mul, Matrix.mul_one]
        _ = P * M * Q := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    have htr_QP : (Q - P).trace = α⁻¹ * (q ⬝ᵥ q) := by
      have hdiag : ∀ i, (P * M * Q) i i = (P *ᵥ g.ofLp) i * q i := fun i ↦ by
        simp only [M, q, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hji : Q j i = Q i j := by simpa using congr_fun (congr_fun hQ_psd.isHermitian.eq i) j
        rw [hji]; ring
      rw [hQP, Matrix.trace]
      calc ∑ i, (P * M * Q).diag i
          = ∑ i, α⁻¹ * (q i * q i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [Matrix.diag_apply, hdiag i, hPg, Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = α⁻¹ * (q ⬝ᵥ q) := by rw [← Finset.mul_sum]; rfl
    have hPg_inner : ⟪g, P.toEuclideanLin g⟫_ℝ = α⁻¹ * (g.ofLp ⬝ᵥ q) := by
      rw [← dotProduct_mulVec_eq_inner, hPg, dotProduct_smul, smul_eq_mul]
    have hqq_le : (u ^ 2 + δ ^ 2) * (q ⬝ᵥ q) ≤ g.ofLp ⬝ᵥ q := by
      have hdot := hB.dotProduct_mulVec_nonneg q
      rw [show B - (δ ^ 2) • 1 = C - (u ^ 2 + δ ^ 2) • 1 by dsimp [C]; rw [add_smul]; abel,
        Matrix.sub_mulVec, hCq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm q g.ofLp] at hdot; linarith
    have hmain : u ^ 2 * (Q - P).trace ≤
        (u ^ 2 / (u ^ 2 + δ ^ 2)) * ⟪g, P.toEuclideanLin g⟫_ℝ := by
      rw [htr_QP, hPg_inner, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hqq_le
        (mul_nonneg (sq_nonneg u) (inv_nonneg.2 hα_pos.le))]
    rw [Matrix.trace_sub, unitary_conj_diagonal_trace hUB_smul,
      unitary_conj_diagonal_trace hUA_smul, inner_unitary_diagonal UA _ g,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum] at hmain
    refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)).trans
      (hmain.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)))
    · field_simp [(by have := hδ.trans_le (hy_ge i); positivity : u ^ 2 + (y i) ^ 2 ≠ 0),
        (by have := hδ.trans_le (hx_ge i); positivity : u ^ 2 + (x i) ^ 2 ≠ 0)]
    · dsimp only [w]
      field_simp [(by positivity : u ^ 2 + δ ^ 2 ≠ 0),
        (by have := hδ.trans_le (hx_ge i); positivity : u ^ 2 + (x i) ^ 2 ≠ 0)]
  have hint_R : ∀ R : ℝ, 0 ≤ R →
      ∑ i, (x i * Real.arctan (R / x i) - y i * Real.arctan (R / y i)) ≤
        (Real.pi / 2) * ∑ i, (w i) ^ 2 / (x i + δ) := fun R hR ↦ by
    have hlhs_int : ∀ z : ℝ, 0 < z →
        ∫ u in (0 : ℝ)..R, u ^ 2 / (u ^ 2 + z ^ 2) = R - z * Real.arctan (R / z) := fun z hz ↦ by
      let G : ℝ → ℝ := fun u ↦ u - z * Real.arctan (u / z)
      have hd : ∀ u : ℝ, HasDerivAt G (u ^ 2 / (u ^ 2 + z ^ 2)) u := fun u ↦ by
        refine ((hasDerivAt_id u).sub (((Real.hasDerivAt_arctan (u / z)).comp u
          ((hasDerivAt_id u).div_const z)).const_mul z)).congr_deriv ?_
        field_simp [hz.ne', (by positivity : u ^ 2 + z ^ 2 ≠ 0),
          (by positivity : 1 + (u / z) ^ 2 ≠ 0)]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((continuous_u_sq_div hz).intervalIntegrable 0 R)]; simp [G]
    have hfl : ∀ i ∈ (Finset.univ : Finset (Fin n)), Continuous (fun u : ℝ ↦
        u ^ 2 / (u ^ 2 + (y i) ^ 2) - u ^ 2 / (u ^ 2 + (x i) ^ 2)) := fun i _ ↦
      (continuous_u_sq_div (hδ.trans_le (hy_ge i))).sub
        (continuous_u_sq_div (hδ.trans_le (hx_ge i)))
    have hfr : ∀ i ∈ (Finset.univ : Finset (Fin n)), Continuous (fun u : ℝ ↦
        (w i) ^ 2 * (u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + (x i) ^ 2)))) := fun i _ ↦
      continuous_const.mul (continuous_u_sq_div_prod hδ (hδ.trans_le (hx_ge i)))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hR
      ((continuous_finset_sum_real _ hfl).intervalIntegrable 0 R)
      ((continuous_finset_sum_real _ hfr).intervalIntegrable 0 R) fun u _ ↦ hpt u
    have hint_diff : ∫ u in (0 : ℝ)..R,
        (∑ i, (u ^ 2 / (u ^ 2 + (y i) ^ 2) - u ^ 2 / (u ^ 2 + (x i) ^ 2))) =
        ∑ i, (x i * Real.arctan (R / x i) - y i * Real.arctan (R / y i)) := by
      rw [intervalIntegral_finset_sum_real _ 0 R hfl]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_sub
        ((continuous_u_sq_div (hδ.trans_le (hy_ge i))).intervalIntegrable 0 R)
        ((continuous_u_sq_div (hδ.trans_le (hx_ge i))).intervalIntegrable 0 R),
        hlhs_int (y i) (hδ.trans_le (hy_ge i)), hlhs_int (x i) (hδ.trans_le (hx_ge i))]; ring
    have hint_rhs : ∫ u in (0 : ℝ)..R,
        (∑ i, (w i) ^ 2 * (u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + (x i) ^ 2)))) ≤
        (Real.pi / 2) * ∑ i, (w i) ^ 2 / (x i + δ) := by
      rw [intervalIntegral_finset_sum_real _ 0 R hfr, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      calc (w i) ^ 2 * ∫ u in (0 : ℝ)..R, u ^ 2 / ((u ^ 2 + δ ^ 2) * (u ^ 2 + (x i) ^ 2))
          ≤ (w i) ^ 2 * ((Real.pi / 2) / (x i + δ)) :=
            mul_le_mul_of_nonneg_left (integral_u_sq_div_le hδ (hx_ge i) hR) (sq_nonneg _)
        _ = (Real.pi / 2) * ((w i) ^ 2 / (x i + δ)) := by ring
    exact (hint_diff ▸ hmono).trans hint_rhs
  have htend_lhs : Tendsto
      (fun R : ℝ ↦ ∑ i, (x i * Real.arctan (R / x i) - y i * Real.arctan (R / y i)))
      atTop (𝓝 ((Real.pi / 2) * ∑ i, (x i - y i))) := by
    rw [Finset.mul_sum]; refine tendsto_finset_sum_real _ fun i _ ↦ ?_
    have htx := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const (hδ.trans_le (hx_ge i)))
    have hty := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const (hδ.trans_le (hy_ge i)))
    simpa [mul_sub, mul_comm] using (htx.const_mul (x i)).sub (hty.const_mul (y i))
  have hsum_le : ∑ i, (x i - y i) ≤ ∑ i, (w i) ^ 2 / (x i + δ) :=
    le_of_mul_le_mul_left (le_of_tendsto htend_lhs (eventually_ge_atTop (0 : ℝ) |>.mono hint_R))
      (by positivity : 0 < Real.pi / 2)
  rw [hlhs_eq, hrhs_eq]
  refine hsum_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (inv_add_le_inv_sub_half_sq hδ (hx_ge i)) (sq_nonneg _)

/-- Dimension-free cumulative squared-gradient bound for all three AdaGrad variants on any
`L`-smooth objective `f` bounded below when `η / δ ≤ 1 / L`:
`√(δ² + S_T) ≤ δ + (f x₀ - inf f) / η`. -/
theorem sqrt_add_gradNormSqSum_le_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hstep : η / δ ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) T) ≤
      δ + (f x₀ - sInf (Set.range f)) / η := by
  set x := adaGradIter variant f δ η x₀
  set Γ := fun k ↦ adaGradPrecond variant f δ η x₀ k
  set g := fun k ↦ gradient f (x k)
  have htel : ∑ k ∈ Finset.range (T + 1),
      ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ ≤
      (f x₀ - sInf (Set.range f)) / η := by
    rw [le_div_iff₀' hη, Finset.mul_sum]
    have hsum_le : ∑ k ∈ Finset.range (T + 1),
        η * ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ ≤
        ∑ k ∈ Finset.range (T + 1), (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ by
        linarith [(adaGradIter_succ_descent_of_isLSmooth hf variant hL hη hδ hstep x₀ k).1]
    have htel_f : ∑ k ∈ Finset.range (T + 1), (f (x k) - f (x (k + 1))) = f x₀ - f (x (T + 1)) := by
      simpa [x] using Finset.sum_range_sub' (fun k ↦ f (x k)) (T + 1)
    linarith [csInf_le hbdd (mem_range_self (x (T + 1)))]
  suffices hmain : Real.sqrt (δ ^ 2 + gradNormSqSum f x T) - δ ≤
      ∑ k ∈ Finset.range (T + 1),
        ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ by linarith
  cases variant with
  | adaNorm =>
    let M : ℕ → ℝ := fun k ↦ δ ^ 2 + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
    have hM_ge : ∀ k, δ ≤ Real.sqrt (M k) := fun k ↦ by
      have hnn : 0 ≤ ∑ s ∈ Finset.range k, ‖g s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (by dsimp [M]; linarith))
    have hstep_k : ∀ k, Real.sqrt (M (k + 1)) - Real.sqrt (M k) ≤
        ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ := fun k ↦ by
      have hMk : M (k + 1) = δ ^ 2 + gradNormSqSum f x k := by simp [M, gradNormSqSum_def, g]
      have hM_succ : (Real.sqrt (M k)) ^ 2 + ‖g k‖ ^ 2 = M (k + 1) := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        simp [M, Finset.sum_range_succ, add_assoc]
      have hΓk : Γ k = (1 / Real.sqrt (M (k + 1))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        simpa [Γ, x, hMk] using adaGradPrecond_adaNorm f hδ η x₀ k
      have h1_apply : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (g k) = g k := by
        ext i; simp [Matrix.toEuclideanLin]
      have hquad : ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ =
          ‖g k‖ ^ 2 * (1 / Real.sqrt (M (k + 1)) - δ / (2 * (Real.sqrt (M (k + 1))) ^ 2)) := by
        rw [hΓk]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, map_sub,
          map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_apply, inner_sub_right,
          inner_smul_right, real_inner_self_eq_norm_sq]; ring
      rw [hquad, ← hM_succ]; exact scalar_sqrt_add_sub_le hδ (hM_ge k) (sq_nonneg _)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep_k k
    rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (M k)) (T + 1),
      show Real.sqrt (M 0) = δ by simp [M, Real.sqrt_sq hδ.le],
      show M (T + 1) = δ ^ 2 + gradNormSqSum f x T by simp [M, gradNormSqSum_def, g]] at hsum
    exact hsum
  | adaDiag =>
    let M : Fin n → ℕ → ℝ := fun i k ↦ δ ^ 2 + ∑ s ∈ Finset.range k, (g s i) ^ 2
    have hM_ge : ∀ i k, δ ≤ Real.sqrt (M i k) := fun i k ↦ by
      have hnn : 0 ≤ ∑ s ∈ Finset.range k, (g s i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt (by dsimp [M]; linarith))
    have hstep_k : ∀ k, (∑ i : Fin n, (Real.sqrt (M i (k + 1)) - Real.sqrt (M i k))) ≤
        ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ := fun k ↦ by
      have hΓk : Γ k = Matrix.diagonal (fun i ↦ 1 / Real.sqrt (M i (k + 1))) := by
        simpa [Γ, x, M, g] using adaGradPrecond_adaDiag f hδ η x₀ k
      have hdiag : Γ k - (δ / 2) • (Γ k * Γ k) =
          Matrix.diagonal (fun i ↦
            1 / Real.sqrt (M i (k + 1)) - δ / (2 * (Real.sqrt (M i (k + 1))) ^ 2)) := by
        rw [hΓk, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      have hquad : ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ =
          ∑ i : Fin n, (g k i) ^ 2 *
            (1 / Real.sqrt (M i (k + 1)) - δ / (2 * (Real.sqrt (M i (k + 1))) ^ 2)) := by
        rw [hdiag]; simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hquad]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hM_succ : (Real.sqrt (M i k)) ^ 2 + (g k i) ^ 2 = M i (k + 1) := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        simp [M, Finset.sum_range_succ, add_assoc]
      rw [← hM_succ]; exact scalar_sqrt_add_sub_le hδ (hM_ge i k) (sq_nonneg _)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep_k k
    rw [Finset.sum_comm, show (∑ i : Fin n, ∑ k ∈ Finset.range (T + 1),
        (Real.sqrt (M i (k + 1)) - Real.sqrt (M i k))) =
        ∑ i : Fin n, (Real.sqrt (M i (T + 1)) - δ) from Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (M i k)) (T + 1)]; simp [M, Real.sqrt_sq hδ.le]]
      at hsum
    have hS_eq : gradNormSqSum f x T = ∑ i : Fin n, ∑ s ∈ Finset.range (T + 1), (g s i) ^ 2 := by
      rw [gradNormSqSum_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [g, sq]
    rw [hS_eq]
    exact (sqrt_add_sum_sub_le_sum Finset.univ hδ
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hsum
  | adaFull =>
    let B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ match k with
      | 0 => (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
      | m + 1 => adaGradAccumulator .adaFull f δ η x₀ m
    have hB_succ : ∀ k, B (k + 1) = B k + Matrix.vecMulVec (g k).ofLp (g k).ofLp := fun k ↦ by
      cases k with
      | zero => simp [B, g, x]
      | succ m =>
        change adaGradAccumulator .adaFull f δ η x₀ (m + 1) = _
        rw [adaGradAccumulator_succ, adaGradGradMatrix_adaFull]
    have hB_sub : ∀ k, (B k - (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := fun k ↦ by
      cases k with
      | zero => simpa [B] using Matrix.PosSemidef.zero
      | succ m => exact posSemidef_adaGradAccumulator_sub_smul_one .adaFull f δ η x₀ m
    have hstep_k : ∀ k, (CFC.sqrt (B (k + 1))).trace - (CFC.sqrt (B k)).trace ≤
        ⟪g k, (Γ k - (δ / 2) • (Γ k * Γ k)).toEuclideanLin (g k)⟫_ℝ := fun k ↦ by
      have hr1 := rankOne_trace_sqrt_sub_le hδ (hB_sub k) (g k)
      have hΓk : (CFC.sqrt (B k + Matrix.vecMulVec (g k).ofLp (g k).ofLp))⁻¹ = Γ k := by
        rw [← hB_succ k, ← adaGradPrecond_eq]
      rw [← Matrix.trace_sub, hB_succ k]; simpa only [hΓk] using hr1
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep_k k
    rw [Finset.sum_range_sub (fun k ↦ (CFC.sqrt (B k)).trace) (T + 1)] at hsum
    let GT := adaGradAccumulator .adaFull f δ η x₀ T
    let H := GT - (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hH_psd : H.PosSemidef := posSemidef_adaGradAccumulator_sub_smul_one .adaFull f δ η x₀ T
    have hGT_psd : GT.PosSemidef := posSemidef_adaGradAccumulator .adaFull f δ η x₀ T
    have hGT_herm := hGT_psd.isHermitian; let ev := hGT_herm.eigenvalues
    let UG : Matrix (Fin n) (Fin n) ℝ := hGT_herm.eigenvectorUnitary
    have hUG_smul : star UG * UG = 1 := Unitary.coe_star_mul_self hGT_herm.eigenvectorUnitary
    have hev_ge : ∀ i, δ ^ 2 ≤ ev i := eigenvalues_ge_of_sub_smul_posSemidef hGT_herm hH_psd
    have hB0_sqrt : CFC.sqrt (B 0) = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      dsimp only [B]
      rw [CFC.sqrt_eq_iff _ _ (Matrix.PosDef.one.posSemidef.smul (sq_nonneg δ)).nonneg
        (Matrix.PosDef.one.posSemidef.smul hδ.le).nonneg, smul_mul_smul_comm, mul_one, ← sq]
    have htr_diff : (CFC.sqrt (B (T + 1))).trace - (CFC.sqrt (B 0)).trace =
        ∑ i : Fin n, (Real.sqrt (δ ^ 2 + (ev i - δ ^ 2)) - δ) := by
      change (CFC.sqrt GT).trace - (CFC.sqrt (B 0)).trace = _
      rw [cfcSqrt_eq_unitary_diagonal hGT_psd, unitary_conj_diagonal_trace hUG_smul, hB0_sqrt,
        show (δ • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = ∑ _ : Fin n, δ by simp [Matrix.trace],
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel]
    have hS_eq : gradNormSqSum f x T = ∑ i : Fin n, (ev i - δ ^ 2) := by
      have hGT_diag : GT = UG * Matrix.diagonal ev * star UG := by
        simpa [UG, ev, Unitary.conjStarAlgAut_apply] using hGT_herm.spectral_theorem
      have htrH1 : H.trace = ∑ i : Fin n, (ev i - δ ^ 2) := by
        dsimp only [H]
        rw [Matrix.trace_sub, congrArg Matrix.trace hGT_diag,
          unitary_conj_diagonal_trace hUG_smul,
          show ((δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = ∑ _ : Fin n, δ ^ 2 by
            simp [Matrix.trace], ← Finset.sum_sub_distrib]
      have hH_sum : H = ∑ s ∈ Finset.range (T + 1),
          Matrix.vecMulVec (g s).ofLp (g s).ofLp := by
        dsimp only [H, GT]; rw [adaGradAccumulator_eq, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun s _ ↦ adaGradGradMatrix_adaFull _
      have htrH2 : H.trace = gradNormSqSum f x T := by
        rw [hH_sum, gradNormSqSum_def, Matrix.trace_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, g, sq]
      rw [← htrH2, htrH1]
    rw [htr_diff] at hsum; rw [hS_eq]
    exact (sqrt_add_sum_sub_le_sum Finset.univ hδ fun i _ ↦ sub_nonneg.2 (hev_ge i)).trans hsum

/-- Explicit upper bound on the cumulative squared gradient norm `S_T` for `L`-smooth functions
bounded below under `η / δ ≤ 1 / L`. -/
theorem gradNormSqSum_le_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hstep : η / δ ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    gradNormSqSum f (adaGradIter variant f δ η x₀) T ≤
      ((f x₀ - sInf (Set.range f)) / η + δ) ^ 2 - δ ^ 2 := by
  have hsqrt := sqrt_add_gradNormSqSum_le_of_isLSmooth hf hbdd variant hL hη hδ hstep x₀ T
  have hnn : 0 ≤ δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) T :=
    add_nonneg (sq_nonneg δ) (gradNormSqSum_nonneg _ _ _)
  have hsq : δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) T ≤
      (δ + (f x₀ - sInf (Set.range f)) / η) ^ 2 := by
    rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  linarith [show (δ + (f x₀ - sInf (Set.range f)) / η) ^ 2 =
    ((f x₀ - sInf (Set.range f)) / η + δ) ^ 2 by ring]

/-- Squared gradient norms `k ↦ ‖∇ f (x_k)‖²` are summable along any AdaGrad trajectory on an
`L`-smooth objective bounded below when `η / δ ≤ 1 / L`. -/
theorem summable_norm_gradient_sq_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hstep : η / δ ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := ((f x₀ - sInf (Set.range f)) / η + δ) ^ 2 - δ ^ 2) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    have hdiv := div_nonneg (sub_nonneg.2 (csInf_le hbdd (mem_range_self x₀))) hη.le
    nlinarith
  · obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [← gradNormSqSum_def]
    exact gradNormSqSum_le_of_isLSmooth hf hbdd variant hL hη hδ hstep x₀ T

/-- Two-sided Loewner spectral bounds on the scaled AdaGrad preconditioner `η • Γ_k` under
`η / δ ≤ 1 / L` on any `L`-smooth objective bounded below:
`(η / (δ + (f x₀ - inf f) / η)) • 1 ≤ η • Γ_k ≤ (1 / L) • 1`. -/
theorem adaGradPrecond_bounds_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ η : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hstep : η / δ ≤ 1 / L) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((1 / L) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        η • adaGradPrecond variant f δ η x₀ k).PosSemidef ∧
      (η • adaGradPrecond variant f δ η x₀ k -
        (η / (δ + (f x₀ - sInf (Set.range f)) / η)) •
          (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  set Γ := adaGradPrecond variant f δ η x₀ k
  have hΓ_herm := isHermitian_adaGradPrecond variant f δ η x₀ k
  have hherm_lin : ∀ a b : ℝ,
      (a • (1 : Matrix (Fin n) (Fin n) ℝ) - b • Γ).IsHermitian ∧
        (b • Γ - a • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := fun a b ↦ by
    constructor <;>
      · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, star_trivial]
        have hji : Γ j i = Γ i j := by simpa using congr_fun (congr_fun hΓ_herm.eq i) j
        by_cases hij : i = j <;> simp [hij, eq_comm, hji]
  have hdot_inner : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      star v ⬝ᵥ (M *ᵥ v) = ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := fun M v ↦ by
    simpa [star_trivial] using dotProduct_mulVec_eq_inner M (WithLp.toLp 2 v)
  have hvv_norm : ∀ v : Fin n → ℝ,
      star v ⬝ᵥ v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hherm_lin (1 / L) η).1, fun v ↦ ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot_inner, hvv_norm]
    set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hη_quad : η * ⟪u, Γ.toEuclideanLin u⟫_ℝ ≤ (1 / L) * ‖u‖ ^ 2 := by
      calc η * ⟪u, Γ.toEuclideanLin u⟫_ℝ
          ≤ η * ((1 / δ) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (inner_adaGradPrecond_le variant f hδ η x₀ k u) hη.le
        _ = (η / δ) * ‖u‖ ^ 2 := by ring
        _ ≤ (1 / L) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hherm_lin _ η).2, fun v ↦ ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot_inner, hvv_norm]
    set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hlo := le_inner_adaGradPrecond_self variant f hδ η x₀ k u
    have hsqrt_le := sqrt_add_gradNormSqSum_le_of_isLSmooth hf hbdd variant hL hη hδ hstep x₀ k
    have hsqrt_pos : 0 < Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) k) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg _ _ _))
    have hdiv_le : ‖u‖ ^ 2 / (δ + (f x₀ - sInf (Set.range f)) / η) ≤ ⟪u, Γ.toEuclideanLin u⟫_ℝ :=
      (div_le_div_of_nonneg_left (sq_nonneg _) hsqrt_pos hsqrt_le).trans hlo
    linarith [mul_le_mul_of_nonneg_left hdiv_le hη.le,
      show η * (‖u‖ ^ 2 / (δ + (f x₀ - sInf (Set.range f)) / η)) =
        (η / (δ + (f x₀ - sInf (Set.range f)) / η)) * ‖u‖ ^ 2 by ring]

/-- Unit-step (`η = 1`) specialization of `adaGradPrecond_bounds_of_isLSmooth` for `L ≤ δ`:
`(1 / (δ + f x₀ - inf f)) • 1 ≤ Γ_k ≤ (1 / δ) • 1`. -/
theorem adaGradPrecond_bounds_unit_step_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    (variant : AdaGradVariant) {δ : ℝ} (hL : 0 < L) (hLδ : L ≤ δ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((1 / δ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        adaGradPrecond variant f δ 1 x₀ k).PosSemidef ∧
      (adaGradPrecond variant f δ 1 x₀ k -
        (1 / (δ + f x₀ - sInf (Set.range f))) •
          (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hδ : 0 < δ := hL.trans_le hLδ
  have hstep : (1 : ℝ) / δ ≤ 1 / L := one_div_le_one_div_of_le hL hLδ
  obtain ⟨_, hlo⟩ := adaGradPrecond_bounds_of_isLSmooth hf hbdd variant hL zero_lt_one hδ hstep
    x₀ k
  obtain ⟨hf_diff, hf_lip⟩ := isLSmooth_iff.1 hf
  have hfδ : IsLSmooth δ f := isLSmooth_iff.2
    ⟨hf_diff, fun x y ↦ (hf_lip x y).trans (mul_le_mul_of_nonneg_right hLδ (norm_nonneg _))⟩
  exact ⟨by simpa using (adaGradPrecond_bounds_of_isLSmooth hfδ hbdd variant hδ zero_lt_one hδ
    le_rfl x₀ k).1, by simpa [add_sub_assoc] using hlo⟩

end Papers.arxiv_2608_00482
