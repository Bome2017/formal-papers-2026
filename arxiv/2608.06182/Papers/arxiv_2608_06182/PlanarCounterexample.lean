module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Planar Counterexample VIP Family, Complex Step Multipliers, and Rademacher Spaces

This module formalizes the two-dimensional linear stochastic variational inequality family, its
complex-plane representation and step multipliers, quantitative Taylor bounds for modulus logarithms
and arguments, and canonical i.i.d. uniform `{0, 1}` probability spaces and filtrations used in
Yoon and Loizou (`arXiv:2608.06182v1`).

## Main declarations

- Planar identification and skew rotation: `Papers.arxiv_2608_06182.planarToComplex`,
  `planarToComplex_re`, `planarToComplex_im`, `planarToComplex_symm_apply_zero`,
  `planarToComplex_symm_apply_one`, `norm_planarToComplex`, `rotJ`, `planarToComplex_rotJ`,
  `inner_rotJ_self`, `isMonotoneOperatorOn_rotJ`, `rotJ_unique_minty_sol`,
  `rotJ_restrictedGap_closedBall`.
- Two-sample VIP family: `Papers.arxiv_2608_06182.signOfIdx`, `planarSampleOp`,
  `mean_planarSampleOp`, `norm_planarSampleOp`, `lipschitzWith_planarSampleOp`,
  `lipschitz_planarSampleOp`, `planarToComplex_planarSampleOp`.
- Complex multipliers and recursions: `Papers.arxiv_2608_06182.ssegFactor`,
  `isegFactor`, `ssegFactor_eq_one_sub`, `isegFactor_eq_one_sub`, `planarToComplex_extrapStep`,
  `planarToComplex_ssegStep`, `planarToComplex_isegStep`.
- Taylor modulus/argument/complex-log bounds: `normSq_ssegFactor_two_zero`,
  `ssegFactor_two_zero_ne_zero`, `normSq_isegFactor_two_zero`, `isegFactor_two_zero_ne_zero`,
  `abs_log_norm_ssegFactor_two_zero_le`, `abs_arg_ssegFactor_two_zero_le`,
  `abs_log_norm_isegFactor_two_zero_le`, `abs_arg_isegFactor_two_zero_le`,
  `normSq_isegFactor_zero_two`, `isegFactor_zero_two_ne_zero`,
  `abs_log_norm_isegFactor_zero_two_le`, `abs_log_norm_isegFactor_zero_two_sq_le`,
  `abs_arg_isegFactor_zero_two_le`, `norm_and_abs_arg_extrapFactor_two_zero`,
  `norm_and_abs_arg_extrapFactor_zero_two`, `norm_ssegFactor_nu_zero_sub_one_le`,
  `norm_clog_ssegFactor_nu_zero_sub_le`.
- Canonical Rademacher spaces: `Papers.arxiv_2608_06182.fairBitMeasure`,
  `iidBitMeasure`, `iidBitPairMeasure`, `iidBitFiltration`, `iidBitPairFiltration`,
  `iidBitPairHalfFiltration`, `iIndepFun_eval_iidBitMeasure`, `iIndepFun_signOfIdx_iidBitMeasure`,
  `iIndepFun_pair_components_iidBitPairMeasure`, `integral_signOfIdx_iidBitMeasure`,
  `integral_signOfIdx_sq_iidBitMeasure`, `indep_iidBitFiltration_shift`,
  `indep_iidBitPairFiltration_shift`, `condExp_planarSampleOp_iidBitFiltration`,
  `condExp_planarSampleOp_fst_iidBitPairFiltration`,
  `condExp_planarSampleOp_snd_iidBitPairHalfFiltration`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):
`\label{lemma:stochastic-vip-counterexample}`,
`\label{theorem:same-sample-DSEG-gamma-average-divergence}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06182

section PlanarComplexAndRotJ

/-- Linear isometric identification `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending `(x₀, x₁)` to
`x₀ + i x₁`. -/
noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

lemma planarToComplex_def (x : EuclideanSpace ℝ (Fin 2)) : planarToComplex x = ⟨x 0, x 1⟩ := rfl
lemma planarToComplex_symm_apply (z : ℂ) :
    planarToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl
@[simp] lemma planarToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).re = x 0 := rfl
@[simp] lemma planarToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).im = x 1 := rfl
@[simp] lemma planarToComplex_symm_apply_zero (z : ℂ) : planarToComplex.symm z 0 = z.re := rfl
@[simp] lemma planarToComplex_symm_apply_one (z : ℂ) : planarToComplex.symm z 1 = z.im := rfl

/-- Norm preservation of `planarToComplex`. -/
theorem norm_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖planarToComplex x‖ = ‖x‖ :=
  planarToComplex.norm_map x

/-- Skew-symmetric planar rotation `(x₀, x₁) ↦ (-x₁, x₀)` matching `GameTheory.planarSkew`. -/
def rotJ (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := GameTheory.planarSkew x

lemma rotJ_def (x : EuclideanSpace ℝ (Fin 2)) : rotJ x = GameTheory.planarSkew x := rfl
@[simp, grind =] lemma rotJ_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rotJ x 0 = -x 1 :=
  GameTheory.planarSkew_apply_zero x
@[simp, grind =] lemma rotJ_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rotJ x 1 = x 0 :=
  GameTheory.planarSkew_apply_one x
@[simp] lemma rotJ_zero : rotJ 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem norm_rotJ (x : EuclideanSpace ℝ (Fin 2)) : ‖rotJ x‖ = ‖x‖ :=
  GameTheory.norm_planarSkew x

/-- Under `planarToComplex`, `rotJ` acts as multiplication by `Complex.I`. -/
theorem planarToComplex_rotJ (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (rotJ x) = Complex.I * planarToComplex x := by apply Complex.ext <;> simp

private lemma inner_rotJ (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rotJ x) y = -x 1 * y 0 + x 0 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, rotJ_apply_zero, rotJ_apply_one]; ring

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` is orthogonal to `rotJ x`. -/
theorem inner_rotJ_self (x : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rotJ x) x = 0 := by
  rw [inner_rotJ]; ring

private lemma inner_rotJ_eq_inner_neg_rotJ (u x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rotJ u) x = inner ℝ u (-rotJ x) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, PiLp.neg_apply, rotJ_apply_zero, rotJ_apply_one]; ring

/-- The skew-symmetric planar rotation `rotJ` is monotone on `Set.univ`. -/
theorem isMonotoneOperatorOn_rotJ : GameTheory.IsMonotoneOperatorOn Set.univ rotJ :=
  GameTheory.isMonotoneOperatorOn_planarSkew Set.univ

/-- The unique Minty variational inequality solution of `rotJ` on `EuclideanSpace ℝ (Fin 2)` is
`0`. -/
theorem rotJ_unique_minty_sol (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ u, inner ℝ (rotJ u) (x - u) ≤ 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx u ↦ ?_⟩
  · have htest := h (-rotJ x)
    rw [inner_sub_right, inner_rotJ_self (-rotJ x), sub_zero, inner_rotJ_eq_inner_neg_rotJ,
      real_inner_self_eq_norm_sq, norm_neg, norm_rotJ] at htest
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  · subst hx; rw [zero_sub, inner_neg_right, inner_rotJ_self, neg_zero]

/-- On `Metric.closedBall 0 D` (`0 ≤ D`), the restricted Minty gap of `rotJ` at `x` equals
`D * ‖x‖`. -/
theorem rotJ_restrictedGap_closedBall (D : ℝ) (hD : 0 ≤ D) (x : EuclideanSpace ℝ (Fin 2)) :
    sSup ((fun u ↦ inner ℝ (rotJ u) (x - u)) '' Metric.closedBall 0 D) = D * ‖x‖ := by
  let S : Set ℝ := (fun u ↦ inner ℝ (rotJ u) (x - u)) '' Metric.closedBall 0 D
  have hS_ne : S.Nonempty := ⟨0, 0, Metric.mem_closedBall_self hD, by simp⟩
  have hS_le : ∀ y ∈ S, y ≤ D * ‖x‖ := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    calc inner ℝ (rotJ u) (x - u) = inner ℝ u (-rotJ x) := by
          rw [inner_sub_right, inner_rotJ_self, sub_zero, inner_rotJ_eq_inner_neg_rotJ]
      _ ≤ ‖u‖ * ‖-rotJ x‖ := real_inner_le_norm _ _
      _ ≤ D * ‖x‖ := by
          rw [norm_neg, norm_rotJ]; exact mul_le_mul_of_nonneg_right hu_norm (norm_nonneg x)
  refine le_antisymm (csSup_le hS_ne hS_le) (le_csSup ⟨D * ‖x‖, hS_le⟩ ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, Metric.mem_closedBall_self hD, by simp⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨(D / ‖x‖) • (-rotJ x), ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hD hx_pos.le), norm_neg, norm_rotJ,
        div_mul_cancel₀ _ hx_pos.ne', le_rfl]
    · dsimp only
      rw [inner_sub_right, inner_rotJ_self, sub_zero, inner_rotJ_eq_inner_neg_rotJ,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_neg, norm_rotJ, sq, ← mul_assoc,
        div_mul_cancel₀ _ hx_pos.ne']

end PlanarComplexAndRotJ

section PlanarSampleFamily

/-- Sign encoding of binary sample indices: `signOfIdx 0 = 1` and `signOfIdx 1 = -1`. -/
def signOfIdx (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma signOfIdx_def (i : Fin 2) : signOfIdx i = if i = 0 then 1 else -1 := rfl
@[simp] lemma signOfIdx_zero : signOfIdx 0 = 1 := rfl
@[simp] lemma signOfIdx_one : signOfIdx 1 = -1 := by simp [signOfIdx]
@[simp] lemma signOfIdx_sq (i : Fin 2) : signOfIdx i ^ 2 = 1 := by fin_cases i <;> simp
@[simp] lemma abs_signOfIdx (i : Fin 2) : |signOfIdx i| = 1 := by fin_cases i <;> simp
lemma signOfIdx_ne_zero (i : Fin 2) : signOfIdx i ≠ 0 := by fin_cases i <;> simp

/-- Two-sample linear stochastic VIP family `F(x; ξ_i) = (s_i ρ I + (1 + s_i ν) J) x`. -/
def planarSampleOp (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (signOfIdx i * ρ) • x + (1 + signOfIdx i * ν) • rotJ x

lemma planarSampleOp_def (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSampleOp ρ ν i x = (signOfIdx i * ρ) • x + (1 + signOfIdx i * ν) • rotJ x := rfl
lemma planarSampleOp_apply (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSampleOp ρ ν i x = (signOfIdx i * ρ) • x + (1 + signOfIdx i * ν) • rotJ x := rfl
@[simp] lemma planarSampleOp_zero_vec (ρ ν : ℝ) (i : Fin 2) : planarSampleOp ρ ν i 0 = 0 := by
  simp [planarSampleOp]

private lemma planarSampleOp_sub (ρ ν : ℝ) (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarSampleOp ρ ν i x - planarSampleOp ρ ν i y = planarSampleOp ρ ν i (x - y) := by
  have hrot : rotJ (x - y) = rotJ x - rotJ y := by
    ext j; fin_cases j
    · change -(x 1 - y 1) = -x 1 - -y 1; ring
    · rfl
  simp only [planarSampleOp_apply, hrot, smul_sub]; abel

/-- The uniform mean operator `(1 / 2) • (F(x; ξ_0) + F(x; ξ_1))` equals `rotJ x`. -/
theorem mean_planarSampleOp (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) • (planarSampleOp ρ ν 0 x + planarSampleOp ρ ν 1 x) = rotJ x := by
  simp only [planarSampleOp_apply, signOfIdx_zero, signOfIdx_one, one_mul, neg_one_mul]
  ext i; fin_cases i <;> simp <;> ring

/-- Exact squared Euclidean norm of `planarSampleOp ρ ν i x`. -/
theorem norm_planarSampleOp_sq (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp ρ ν i x‖ ^ 2 = (ρ ^ 2 + (1 + signOfIdx i * ν) ^ 2) * ‖x‖ ^ 2 := by
  rw [planarSampleOp_apply, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, norm_rotJ, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, inner_rotJ_self]
  simp only [mul_zero, mul_pow, sq_abs, signOfIdx_sq]; ring

/-- Exact Euclidean norm of `planarSampleOp ρ ν i x`. -/
theorem norm_planarSampleOp (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp ρ ν i x‖ = Real.sqrt (ρ ^ 2 + (1 + signOfIdx i * ν) ^ 2) * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_planarSampleOp_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-- Exact squared noise norm `‖F(x; ξ_i) - J x‖ ^ 2 = (ρ ^ 2 + ν ^ 2) * ‖x‖ ^ 2`. -/
theorem norm_planarSampleOp_sub_rotJ_sq (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp ρ ν i x - rotJ x‖ ^ 2 = (ρ ^ 2 + ν ^ 2) * ‖x‖ ^ 2 := by
  have hsub : planarSampleOp ρ ν i x - rotJ x =
      (signOfIdx i * ρ) • x + (signOfIdx i * ν) • rotJ x := by
    simp only [planarSampleOp_apply]; ext j; fin_cases j <;> simp <;> ring
  rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_rotJ, real_inner_smul_left, real_inner_smul_right, real_inner_comm, inner_rotJ_self]
  simp only [mul_zero, mul_pow, sq_abs, signOfIdx_sq]; ring

/-- Uniform `LipschitzWith` bound for `planarSampleOp ρ ν i`. -/
theorem lipschitzWith_planarSampleOp (ρ ν : ℝ) (i : Fin 2) :
    LipschitzWith (Real.toNNReal (Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)))
      (planarSampleOp ρ ν i) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _), planarSampleOp_sub,
    norm_planarSampleOp]
  have h1 : |1 + signOfIdx i * ν| ≤ 1 + |ν| := by
    simpa [abs_mul, abs_signOfIdx] using abs_add_le (1 : ℝ) (signOfIdx i * ν)
  have h2 : (1 + signOfIdx i * ν) ^ 2 ≤ (1 + |ν|) ^ 2 := by
    rw [← sq_abs (1 + signOfIdx i * ν)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _)

/-- Uniform Lipschitz bound `‖F(x; ξ_i) - F(y; ξ_i)‖ ≤ √(ρ ^ 2 + (1 + |ν|) ^ 2) * ‖x - y‖`. -/
theorem lipschitz_planarSampleOp (ρ ν : ℝ) (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp ρ ν i x - planarSampleOp ρ ν i y‖ ≤
      Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2) * ‖x - y‖ := by
  simpa only [dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
    (lipschitzWith_planarSampleOp ρ ν i).dist_le_mul x y

/-- Complex representation of the sample operator `planarSampleOp ρ ν i`. -/
theorem planarToComplex_planarSampleOp (ρ ν : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (planarSampleOp ρ ν i x) =
      (↑(signOfIdx i * ρ) + Complex.I * ↑(1 + signOfIdx i * ν)) * planarToComplex x := by
  rw [planarSampleOp_apply, map_add, map_smul, map_smul, planarToComplex_rotJ]
  simp only [Complex.real_smul]; ring

end PlanarSampleFamily

section ComplexMultipliers

/-- Complex S-SEG step multiplier `b_s(γ, γ̂)` for `planarSampleOp`. -/
noncomputable def ssegFactor (ρ ν s γ γHat : ℝ) : ℂ :=
  1 + ((γ * ((ρ ^ 2 - (1 + s * ν) ^ 2) * γHat - s * ρ) : ℝ) : ℂ) +
    Complex.I * ((γ * ((1 + s * ν) * (2 * s * ρ * γHat - 1)) : ℝ) : ℂ)

lemma ssegFactor_def (ρ ν s γ γHat : ℝ) :
    ssegFactor ρ ν s γ γHat =
      1 + ((γ * ((ρ ^ 2 - (1 + s * ν) ^ 2) * γHat - s * ρ) : ℝ) : ℂ) +
        Complex.I * ((γ * ((1 + s * ν) * (2 * s * ρ * γHat - 1)) : ℝ) : ℂ) := rfl

@[simp] lemma ssegFactor_re (ρ ν s γ γHat : ℝ) :
    (ssegFactor ρ ν s γ γHat).re = 1 + γ * ((ρ ^ 2 - (1 + s * ν) ^ 2) * γHat - s * ρ) := by
  rw [ssegFactor]; simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

@[simp] lemma ssegFactor_im (ρ ν s γ γHat : ℝ) :
    (ssegFactor ρ ν s γ γHat).im = γ * ((1 + s * ν) * (2 * s * ρ * γHat - 1)) := by
  rw [ssegFactor]; simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]

/-- Complex I-SEG step multiplier `c_{u,s}(γ, γ̂)` (`u` extrapolation, `s` update). -/
noncomputable def isegFactor (ρ ν u s γ γHat : ℝ) : ℂ :=
  1 + ((γ * ((ρ ^ 2 * s * u - (1 + s * ν) * (1 + u * ν)) * γHat - s * ρ) : ℝ) : ℂ) +
    Complex.I * ((γ * (ρ * (s + u + 2 * s * u * ν) * γHat - (1 + s * ν)) : ℝ) : ℂ)

lemma isegFactor_def (ρ ν u s γ γHat : ℝ) :
    isegFactor ρ ν u s γ γHat =
      1 + ((γ * ((ρ ^ 2 * s * u - (1 + s * ν) * (1 + u * ν)) * γHat - s * ρ) : ℝ) : ℂ) +
        Complex.I * ((γ * (ρ * (s + u + 2 * s * u * ν) * γHat - (1 + s * ν)) : ℝ) : ℂ) := rfl

@[simp] lemma isegFactor_re (ρ ν u s γ γHat : ℝ) :
    (isegFactor ρ ν u s γ γHat).re =
      1 + γ * ((ρ ^ 2 * s * u - (1 + s * ν) * (1 + u * ν)) * γHat - s * ρ) := by
  rw [isegFactor]; simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

@[simp] lemma isegFactor_im (ρ ν u s γ γHat : ℝ) :
    (isegFactor ρ ν u s γ γHat).im = γ * (ρ * (s + u + 2 * s * u * ν) * γHat - (1 + s * ν)) := by
  rw [isegFactor]; simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]

/-- Factorization of `ssegFactor ρ ν s γ γHat` when `s ^ 2 = 1`. -/
theorem ssegFactor_eq_one_sub {ρ ν s γ γHat : ℝ} (hs : s ^ 2 = 1) :
    ssegFactor ρ ν s γ γHat =
      1 - ↑γ * (↑(s * ρ) + Complex.I * ↑(1 + s * ν)) *
        (1 - ↑γHat * (↑(s * ρ) + Complex.I * ↑(1 + s * ν))) := by
  apply Complex.ext <;> simp only [ssegFactor_re, ssegFactor_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

/-- Factorization of `isegFactor ρ ν u s γ γHat`. -/
theorem isegFactor_eq_one_sub (ρ ν u s γ γHat : ℝ) :
    isegFactor ρ ν u s γ γHat =
      1 - ↑γ * (↑(s * ρ) + Complex.I * ↑(1 + s * ν)) *
        (1 - ↑γHat * (↑(u * ρ) + Complex.I * ↑(1 + u * ν))) := by
  apply Complex.ext <;> simp only [isegFactor_re, isegFactor_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- When `u = s` and `s ^ 2 = 1`, `isegFactor` reduces to `ssegFactor`. -/
theorem ssegFactor_eq_isegFactor {ρ ν s γ γHat : ℝ} (hs : s ^ 2 = 1) :
    ssegFactor ρ ν s γ γHat = isegFactor ρ ν s s γ γHat := by
  rw [ssegFactor_eq_one_sub hs, isegFactor_eq_one_sub]

/-- Complex representation of an unconstrained extrapolation step. -/
theorem planarToComplex_extrapStep (ρ ν : ℝ) (i : Fin 2) (γHat : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (x - γHat • planarSampleOp ρ ν i x) =
      (1 - ↑γHat * (↑(signOfIdx i * ρ) + Complex.I * ↑(1 + signOfIdx i * ν))) *
        planarToComplex x := by
  rw [map_sub, map_smul, planarToComplex_planarSampleOp, Complex.real_smul]; ring

/-- Complex representation of a full unconstrained S-SEG step on `planarSampleOp ρ ν`. -/
theorem planarToComplex_ssegStep (ρ ν : ℝ) (i : Fin 2) (γ γHat : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (x - γ • planarSampleOp ρ ν i (x - γHat • planarSampleOp ρ ν i x)) =
      ssegFactor ρ ν (signOfIdx i) γ γHat * planarToComplex x := by
  rw [map_sub, map_smul, planarToComplex_planarSampleOp, planarToComplex_extrapStep,
    Complex.real_smul, ssegFactor_eq_one_sub (signOfIdx_sq i)]; ring

/-- Complex representation of a full unconstrained I-SEG step on `planarSampleOp ρ ν`. -/
theorem planarToComplex_isegStep (ρ ν : ℝ) (iHat i : Fin 2) (γ γHat : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (x - γ • planarSampleOp ρ ν i (x - γHat • planarSampleOp ρ ν iHat x)) =
      isegFactor ρ ν (signOfIdx iHat) (signOfIdx i) γ γHat * planarToComplex x := by
  rw [map_sub, map_smul, planarToComplex_planarSampleOp, planarToComplex_extrapStep,
    Complex.real_smul, isegFactor_eq_one_sub]; ring

end ComplexMultipliers

section ConcreteTaylorBounds

private lemma abs_log_one_add_sub_two_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2)| ≤ 2 * |t| ^ 3 := by
  have hraw := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hraw
  have h1 : (-t) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-t) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
      Real.log (1 - -t) = Real.log (1 + t) - (t - t ^ 2 / 2) := by norm_num; ring
  have h2 : |-t| ^ (2 + 1) / (1 - |-t|) ≤ 2 * |t| ^ 3 := by
    rw [abs_neg]
    calc |t| ^ 3 / (1 - |t|)
        ≤ |t| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) 3)
          (by norm_num) (by linarith)
      _ = 2 * |t| ^ 3 := by ring
  simpa only [Nat.cast_zero, Nat.cast_one, zero_add, Nat.cast_ofNat] using (h1 ▸ hraw.trans h2)

private lemma abs_log_one_add_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * |t| ^ 2 := by
  have hraw := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 1
  rw [Finset.sum_range_one] at hraw
  have h1 : (-t) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + Real.log (1 - -t) =
      Real.log (1 + t) - t := by norm_num; ring
  have h2 : |-t| ^ (1 + 1) / (1 - |-t|) ≤ 2 * |t| ^ 2 := by
    rw [abs_neg]
    calc |t| ^ 2 / (1 - |t|)
        ≤ |t| ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg |t|) (by norm_num) (by linarith)
      _ = 2 * |t| ^ 2 := by ring
  simpa only [Nat.cast_zero, zero_add] using (h1 ▸ hraw.trans h2)

private lemma abs_arctan_sub_self_le (y : ℝ) : |Real.arctan y - y| ≤ |y| ^ 3 / 3 := by
  wlog hy : 0 ≤ y
  · have h := this (-y) (neg_nonneg.mpr (le_of_not_ge hy))
    rw [Real.arctan_neg, abs_neg] at h
    simpa only [← abs_neg (Real.arctan y - y), neg_sub, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg] using h
  let f : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - (t - Real.arctan t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ 4 / (1 + t ^ 2)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    convert hd1.sub hd2 using 1
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have h0 : 0 ≤ y ^ 3 / 3 - (y - Real.arctan y) := by
    have hmono : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ by rw [(hderiv t).deriv]; positivity)
    simpa [f] using hmono hy
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.arctan_le_self hy)), neg_sub, abs_of_nonneg hy]
  linarith

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have harg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]

private lemma abs_arg_le_pi_div_six_of_div {z : ℂ} (hre : 0 < z.re)
    (hdiv : |z.im / z.re| ≤ (Real.sqrt 3)⁻¹) : |z.arg| ≤ Real.pi / 6 := by
  rw [arg_eq_arctan_of_re_pos hre]
  calc |Real.arctan (z.im / z.re)| = Real.arctan |z.im / z.re| := by
        rcases le_total 0 (z.im / z.re) with h | h
        · rw [abs_of_nonneg (Real.arctan_nonneg.mpr h), abs_of_nonneg h]
        · rw [abs_of_nonpos (Real.arctan_le_zero.mpr h), abs_of_nonpos h, Real.arctan_neg]
    _ ≤ Real.arctan (Real.sqrt 3)⁻¹ := Real.arctan_mono hdiv
    _ = Real.pi / 6 := Real.arctan_inv_sqrt_three

/-- Exact squared modulus of `ssegFactor 2 0 s γ γ` for `s ^ 2 = 1`. -/
theorem normSq_ssegFactor_two_zero {s γ : ℝ} (hs : s ^ 2 = 1) :
    Complex.normSq (ssegFactor 2 0 s γ γ) =
      1 - 4 * s * γ + 11 * γ ^ 2 - 20 * s * γ ^ 3 + 25 * γ ^ 4 := by
  rw [Complex.normSq_apply, ssegFactor_re, ssegFactor_im]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

/-- Positivity of `(ssegFactor 2 0 s γ γ).re` for all `γ : ℝ` when `s ^ 2 = 1`. -/
theorem ssegFactor_two_zero_re_pos {s : ℝ} (hs : s ^ 2 = 1) (γ : ℝ) :
    0 < (ssegFactor 2 0 s γ γ).re := by
  rw [ssegFactor_re]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · nlinarith [sq_nonneg (γ - 1 / 3)]
  · nlinarith [sq_nonneg (γ + 1 / 3)]

/-- Nonvanishing of `ssegFactor 2 0 s γ γ` for all `γ : ℝ` when `s ^ 2 = 1`. -/
theorem ssegFactor_two_zero_ne_zero {s : ℝ} (hs : s ^ 2 = 1) (γ : ℝ) :
    ssegFactor 2 0 s γ γ ≠ 0 := by
  intro h; have hre := ssegFactor_two_zero_re_pos hs γ; rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Exact squared modulus of `isegFactor 2 0 u s γ γ` for `u ^ 2 = 1` and `s ^ 2 = 1`. -/
theorem normSq_isegFactor_two_zero {u s γ : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1) :
    Complex.normSq (isegFactor 2 0 u s γ γ) =
      1 - 4 * s * γ + (3 + 8 * u * s) * γ ^ 2 - 20 * u * γ ^ 3 + 25 * γ ^ 4 := by
  rw [Complex.normSq_apply, isegFactor_re, isegFactor_im]
  rcases sq_eq_one_iff.mp hu with rfl | rfl <;> rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

/-- Nonvanishing of `isegFactor 2 0 u s γ γ` for `u ^ 2 = 1`, `s ^ 2 = 1`, and `0 ≤ γ ≤ 1 / 16`. -/
theorem isegFactor_two_zero_ne_zero {u s γ : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) : isegFactor 2 0 u s γ γ ≠ 0 := by
  intro h
  have hre : (isegFactor 2 0 u s γ γ).re = 0 := by rw [h, Complex.zero_re]
  rw [isegFactor_re] at hre
  rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> nlinarith

private lemma abs_log_norm_poly4_le (z : ℂ) {a₁ a₂ a₃ a₄ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16)
    (ha₁ : |a₁| ≤ 4) (ha₂ : |a₂| ≤ 11) (ha₃ : |a₃| ≤ 20) (ha₄ : |a₄| ≤ 25)
    (hsq : Complex.normSq z = 1 + a₁ * γ + a₂ * γ ^ 2 + a₃ * γ ^ 3 + a₄ * γ ^ 4) :
    |Real.log ‖z‖ - ((a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2)| ≤ 165 * γ ^ 3 ∧
      |Real.log ‖z‖| ≤ 165 * γ := by
  let q : ℝ := a₂ + a₃ * γ + a₄ * γ ^ 2
  let t : ℝ := a₁ * γ + q * γ ^ 2
  have hγ2 : γ ^ 2 ≤ 1 / 256 := by nlinarith
  have hq : |q| ≤ 13 := by
    have hq1 := (abs_add_le a₂ (a₃ * γ)).trans_eq (by rw [abs_mul, abs_of_nonneg hγ₀])
    have hq2 := (abs_add_le (a₂ + a₃ * γ) (a₄ * γ ^ 2)).trans_eq
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg γ)])
    change |q| ≤ |a₂ + a₃ * γ| + |a₄| * γ ^ 2 at hq2
    nlinarith [abs_nonneg a₃, abs_nonneg a₄]
  have ht_le : |t| ≤ 5 * γ := by
    have hb := (abs_add_le (a₁ * γ) (q * γ ^ 2)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg (sq_nonneg γ)])
    nlinarith [abs_nonneg a₁, abs_nonneg q]
  have hlog : Real.log ‖z‖ = (1 / 2) * Real.log (1 + t) := by
    rw [show 1 + t = Complex.normSq z by rw [hsq]; dsimp only [t, q]; ring,
      Complex.normSq_eq_norm_sq, Real.log_pow]; ring
  have hrem : |a₃ + a₄ * γ - a₁ * q - q ^ 2 * γ / 2| ≤ 80 := by
    have hq2 : q ^ 2 ≤ 169 := by nlinarith [abs_le.mp hq]
    have h1 := (abs_sub_le (a₃ + a₄ * γ - a₁ * q) 0 (q ^ 2 * γ / 2)).trans_eq
      (by rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ q ^ 2 * γ / 2)])
    have h2 := (abs_sub_le (a₃ + a₄ * γ) 0 (a₁ * q)).trans_eq
      (by rw [sub_zero, zero_sub, abs_neg, abs_mul])
    have h3 := (abs_add_le a₃ (a₄ * γ)).trans_eq (by rw [abs_mul, abs_of_nonneg hγ₀])
    nlinarith [abs_nonneg a₄, abs_nonneg a₁, abs_nonneg q]
  have hmain : |Real.log ‖z‖ - ((a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2)| ≤ 165 * γ ^ 3 := by
    have hsplit : Real.log ‖z‖ - ((a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2) =
        (1 / 2) * (Real.log (1 + t) - (t - t ^ 2 / 2)) +
          ((a₃ + a₄ * γ - a₁ * q - q ^ 2 * γ / 2) / 2) * γ ^ 3 := by
      rw [hlog]; dsimp only [t, q]; ring
    have htri := abs_add_le ((1 / 2) * (Real.log (1 + t) - (t - t ^ 2 / 2)))
      (((a₃ + a₄ * γ - a₁ * q - q ^ 2 * γ / 2) / 2) * γ ^ 3)
    rw [← hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (pow_nonneg hγ₀ 3)] at htri
    have hpow : |t| ^ 3 ≤ (5 * γ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ht_le 3
    nlinarith [abs_log_one_add_sub_two_le (by linarith : |t| ≤ 1 / 2), hrem, pow_nonneg hγ₀ 3]
  refine ⟨hmain, ?_⟩
  have hlin : |(a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2| ≤ 3 * γ := by
    have ha1sq : a₁ ^ 2 ≤ 16 := by nlinarith [abs_le.mp ha₁]
    have hcoef : |a₂ / 2 - a₁ ^ 2 / 4| ≤ 10 := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp ha₂, sq_nonneg a₁]
    have hb := (abs_add_le ((a₁ / 2) * γ) ((a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2)).trans_eq
      (by rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hγ₀, abs_of_nonneg (sq_nonneg γ)])
    nlinarith
  have htri := abs_add_le (Real.log ‖z‖ - ((a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2))
    ((a₁ / 2) * γ + (a₂ / 2 - a₁ ^ 2 / 4) * γ ^ 2)
  rw [sub_add_cancel] at htri; nlinarith

private lemma abs_arg_poly2_le (z : ℂ) {r₁ r₂ m₂ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 5) (hm₂ : |m₂| ≤ 4)
    (hre : z.re = 1 + r₁ * γ + r₂ * γ ^ 2) (him : z.im = -γ + m₂ * γ ^ 2) :
    |z.arg + γ - (m₂ + r₁) * γ ^ 2| ≤ 47 * γ ^ 3 ∧ |z.arg| ≤ 47 * γ := by
  have hre_ge : (1 / 2 : ℝ) ≤ z.re := by rw [hre]; nlinarith [abs_le.mp hr₁, abs_le.mp hr₂]
  have hre_pos : 0 < z.re := by linarith
  have harg_eq := arg_eq_arctan_of_re_pos hre_pos
  let y : ℝ := z.im / z.re
  have hy_abs : |y| ≤ 3 * γ := by
    have him_b : |z.im| ≤ (3 / 2) * γ := by
      have hb := (abs_add_le (-γ) (m₂ * γ ^ 2)).trans_eq
        (by rw [abs_neg, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg (sq_nonneg γ)])
      rw [← him] at hb; nlinarith [abs_nonneg m₂]
    calc |y| = |z.im| / z.re := by rw [abs_div, abs_of_pos hre_pos]
      _ ≤ ((3 / 2) * γ) / (1 / 2) := div_le_div₀ (by positivity) him_b (by norm_num) hre_ge
      _ = 3 * γ := by ring
  have hnum_abs : |(m₂ + r₁) * r₁ - r₂ + (m₂ + r₁) * r₂ * γ| ≤ 19 := by
    have hmr : |m₂ + r₁| ≤ 6 := (abs_add_le _ _).trans (by linarith)
    have h1 := (abs_sub_le ((m₂ + r₁) * r₁) 0 r₂).trans_eq
      (by rw [sub_zero, zero_sub, abs_neg, abs_mul])
    have h2 := (abs_add_le ((m₂ + r₁) * r₁ - r₂) ((m₂ + r₁) * r₂ * γ)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hγ₀])
    have ha : |m₂ + r₁| * |r₁| ≤ 6 * 2 := by gcongr
    have hb : |m₂ + r₁| * |r₂| * γ ≤ 6 * 5 * (1 / 16) := by gcongr
    linarith
  have hdiv_err : |y - (-γ + (m₂ + r₁) * γ ^ 2)| ≤ 38 * γ ^ 3 := by
    have hdiff : y - (-γ + (m₂ + r₁) * γ ^ 2) =
        -(((m₂ + r₁) * r₁ - r₂ + (m₂ + r₁) * r₂ * γ) * γ ^ 3) / z.re := by
      dsimp only [y]; field_simp [hre_pos.ne']; rw [hre, him]; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hre_pos, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ 3)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_abs (pow_nonneg hγ₀ 3))
      (by norm_num) hre_ge).trans_eq (by ring)
  have hmain : |z.arg + γ - (m₂ + r₁) * γ ^ 2| ≤ 47 * γ ^ 3 := by
    have hsplit : z.arg + γ - (m₂ + r₁) * γ ^ 2 =
        (Real.arctan y - y) + (y - (-γ + (m₂ + r₁) * γ ^ 2)) := by
      rw [harg_eq]; dsimp only [y]; ring
    have hpow : |y| ^ 3 ≤ (3 * γ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 3
    linarith [hsplit ▸ abs_add_le (Real.arctan y - y) (y - (-γ + (m₂ + r₁) * γ ^ 2)),
      abs_arctan_sub_self_le y, hdiv_err]
  refine ⟨hmain, ?_⟩
  have hmr : |m₂ + r₁| ≤ 6 := (abs_add_le _ _).trans (by linarith)
  have hlin := (abs_sub_le γ 0 ((m₂ + r₁) * γ ^ 2)).trans_eq
    (by rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hγ₀, abs_mul, abs_of_nonneg (sq_nonneg γ)])
  have htri := (abs_sub_le (z.arg + γ - (m₂ + r₁) * γ ^ 2) 0 (γ - (m₂ + r₁) * γ ^ 2)).trans_eq
    (by rw [sub_zero, zero_sub, abs_neg])
  rw [show z.arg + γ - (m₂ + r₁) * γ ^ 2 - (γ - (m₂ + r₁) * γ ^ 2) = z.arg by ring] at htri
  nlinarith

/-- Quantitative Taylor expansion for `Real.log ‖ssegFactor 2 0 s γ γ‖` when `s ^ 2 = 1` and
`0 ≤ γ ≤ 1 / 16`. -/
theorem abs_log_norm_ssegFactor_two_zero_le :
    ∃ C > 0, ∀ s : ℝ, s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |Real.log ‖ssegFactor 2 0 s γ γ‖ + 2 * s * γ - (3 / 2) * γ ^ 2| ≤ C * γ ^ 3 ∧
        |Real.log ‖ssegFactor 2 0 s γ γ‖| ≤ C * γ := by
  refine ⟨165, by norm_num, fun s hs γ hγ₀ hγ₁ ↦ ?_⟩
  have h1 := abs_log_norm_poly4_le (ssegFactor 2 0 s γ γ) hγ₀ hγ₁
    (a₁ := -4 * s) (a₂ := 11) (a₃ := -20 * s) (a₄ := 25)
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num) (by norm_num)
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num) (by norm_num)
    (by rw [normSq_ssegFactor_two_zero hs]; ring)
  rw [show ((-4 * s) / 2) * γ + (11 / 2 - (-4 * s) ^ 2 / 4) * γ ^ 2 =
    -2 * s * γ + (3 / 2) * γ ^ 2 by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring] at h1
  rwa [show Real.log ‖ssegFactor 2 0 s γ γ‖ + 2 * s * γ - (3 / 2) * γ ^ 2 =
    Real.log ‖ssegFactor 2 0 s γ γ‖ - (-2 * s * γ + (3 / 2) * γ ^ 2) by ring]

/-- Quantitative Taylor expansion for `(ssegFactor 2 0 s γ γ).arg` when `s ^ 2 = 1` and
`0 ≤ γ ≤ 1 / 16`. -/
theorem abs_arg_ssegFactor_two_zero_le :
    ∃ C > 0, ∀ s : ℝ, s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |(ssegFactor 2 0 s γ γ).arg + γ - 2 * s * γ ^ 2| ≤ C * γ ^ 3 ∧
        |(ssegFactor 2 0 s γ γ).arg| ≤ C * γ := by
  refine ⟨47, by norm_num, fun s hs γ hγ₀ hγ₁ ↦ ?_⟩
  have h1 := abs_arg_poly2_le (ssegFactor 2 0 s γ γ) hγ₀ hγ₁
    (r₁ := -2 * s) (r₂ := 3) (m₂ := 4 * s)
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num) (by norm_num)
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by simp only [ssegFactor_re]; ring) (by simp only [ssegFactor_im]; ring)
  simpa only [show (4 * s + -2 * s) * γ ^ 2 = 2 * s * γ ^ 2 by ring] using h1

/-- Quantitative Taylor expansion for `Real.log ‖isegFactor 2 0 u s γ γ‖` when `u ^ 2 = 1`,
`s ^ 2 = 1`, and `0 ≤ γ ≤ 1 / 16`. -/
theorem abs_log_norm_isegFactor_two_zero_le :
    ∃ C > 0, ∀ u s : ℝ, u ^ 2 = 1 → s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |Real.log ‖isegFactor 2 0 u s γ γ‖ + 2 * s * γ - (-(5 / 2) + 4 * u * s) * γ ^ 2| ≤
          C * γ ^ 3 ∧
        |Real.log ‖isegFactor 2 0 u s γ γ‖| ≤ C * γ := by
  refine ⟨165, by norm_num, fun u s hu hs γ hγ₀ hγ₁ ↦ ?_⟩
  have h1 := abs_log_norm_poly4_le (isegFactor 2 0 u s γ γ) hγ₀ hγ₁
    (a₁ := -4 * s) (a₂ := 3 + 8 * u * s) (a₃ := -20 * u) (a₄ := 25)
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by rcases sq_eq_one_iff.mp hu with rfl | rfl <;> norm_num) (by norm_num)
    (by rw [normSq_isegFactor_two_zero hu hs]; ring)
  rw [show ((-4 * s) / 2) * γ + ((3 + 8 * u * s) / 2 - (-4 * s) ^ 2 / 4) * γ ^ 2 =
    -2 * s * γ + (-(5 / 2) + 4 * u * s) * γ ^ 2 by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring] at h1
  rwa [show Real.log ‖isegFactor 2 0 u s γ γ‖ + 2 * s * γ - (-(5 / 2) + 4 * u * s) * γ ^ 2 =
    Real.log ‖isegFactor 2 0 u s γ γ‖ - (-2 * s * γ + (-(5 / 2) + 4 * u * s) * γ ^ 2) by ring]

/-- Quantitative Taylor expansion for `(isegFactor 2 0 u s γ γ).arg` when `u ^ 2 = 1`,
`s ^ 2 = 1`, and `0 ≤ γ ≤ 1 / 16`. -/
theorem abs_arg_isegFactor_two_zero_le :
    ∃ C > 0, ∀ u s : ℝ, u ^ 2 = 1 → s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |(isegFactor 2 0 u s γ γ).arg + γ - 2 * u * γ ^ 2| ≤ C * γ ^ 3 ∧
        |(isegFactor 2 0 u s γ γ).arg| ≤ C * γ := by
  refine ⟨47, by norm_num, fun u s hu hs γ hγ₀ hγ₁ ↦ ?_⟩
  have h1 := abs_arg_poly2_le (isegFactor 2 0 u s γ γ) hγ₀ hγ₁
    (r₁ := -2 * s) (r₂ := 4 * u * s - 1) (m₂ := 2 * (s + u))
    (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
    (by simp only [isegFactor_re]; ring) (by simp only [isegFactor_im]; ring)
  simpa only [show (2 * (s + u) + -2 * s) * γ ^ 2 = 2 * u * γ ^ 2 by ring] using h1

/-- Exact squared modulus of `isegFactor 0 2 u s γ γ` for `u ^ 2 = 1` and `s ^ 2 = 1`. -/
theorem normSq_isegFactor_zero_two {u s γ : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1) :
    Complex.normSq (isegFactor 0 2 u s γ γ) =
      1 + (3 - 4 * u - 8 * s * u) * γ ^ 2 + (1 + 2 * s) ^ 2 * (1 + 2 * u) ^ 2 * γ ^ 4 := by
  rw [Complex.normSq_apply, isegFactor_re, isegFactor_im]
  rcases sq_eq_one_iff.mp hu with rfl | rfl <;> rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

/-- Nonvanishing of `isegFactor 0 2 u s γ γ` for all `γ : ℝ` when `s ^ 2 = 1`. -/
theorem isegFactor_zero_two_ne_zero {u s γ : ℝ} (hs : s ^ 2 = 1) :
    isegFactor 0 2 u s γ γ ≠ 0 := by
  intro h
  have him : (isegFactor 0 2 u s γ γ).im = 0 := by rw [h, Complex.zero_im]
  have hre : (isegFactor 0 2 u s γ γ).re = 0 := by rw [h, Complex.zero_re]
  rw [isegFactor_im] at him; rw [isegFactor_re] at hre
  have h12s : 1 + 2 * s ≠ 0 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hγ0 : γ = 0 := (mul_eq_zero.mp (by linarith : γ * (1 + 2 * s) = 0)).resolve_right h12s
  rw [hγ0] at hre; norm_num at hre

/-- Quantitative Taylor expansion for `Real.log ‖isegFactor 0 2 u s γ γ‖` when `u ^ 2 = 1`,
`s ^ 2 = 1`, and `0 ≤ γ ≤ 1 / 16`. -/
theorem abs_log_norm_isegFactor_zero_two_le :
    ∃ C > 0, ∀ u s : ℝ, u ^ 2 = 1 → s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |Real.log ‖isegFactor 0 2 u s γ γ‖ - (3 / 2 - 2 * u - 4 * s * u) * γ ^ 2| ≤ C * γ ^ 4 := by
  refine ⟨297, by norm_num, fun u s hu hs γ hγ₀ hγ₁ ↦ ?_⟩
  let a₂ : ℝ := 3 - 4 * u - 8 * s * u
  let a₄ : ℝ := (1 + 2 * s) ^ 2 * (1 + 2 * u) ^ 2
  let t : ℝ := a₂ * γ ^ 2 + a₄ * γ ^ 4
  have ha₂ : |a₂| ≤ 15 := by
    dsimp only [a₂]; rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have ha₄ : 0 ≤ a₄ ∧ a₄ ≤ 81 := ⟨by positivity, by
    dsimp only [a₄]; rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num⟩
  have hγ2 : γ ^ 2 ≤ 1 / 256 := by nlinarith
  have ht_le : |t| ≤ 16 * γ ^ 2 := by
    have hb := (abs_add_le (a₂ * γ ^ 2) (a₄ * γ ^ 4)).trans_eq
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg γ), abs_mul, abs_of_nonneg ha₄.1,
        abs_of_nonneg (pow_nonneg hγ₀ 4)])
    have h4 : γ ^ 4 ≤ (1 / 256) * γ ^ 2 := by nlinarith [sq_nonneg γ]
    have h1 : a₄ * γ ^ 4 ≤ (81 / 256) * γ ^ 2 := by nlinarith [ha₄.1, ha₄.2]
    have h2 : |a₂| * γ ^ 2 ≤ 15 * γ ^ 2 := mul_le_mul_of_nonneg_right ha₂ (sq_nonneg γ)
    change |t| ≤ |a₂| * γ ^ 2 + a₄ * γ ^ 4 at hb
    linarith [sq_nonneg γ]
  have hlog : Real.log ‖isegFactor 0 2 u s γ γ‖ = (1 / 2) * Real.log (1 + t) := by
    rw [show 1 + t = Complex.normSq (isegFactor 0 2 u s γ γ) by
      rw [normSq_isegFactor_zero_two hu hs]; dsimp only [t, a₂, a₄]; ring,
      Complex.normSq_eq_norm_sq, Real.log_pow]; ring
  have hsplit : Real.log ‖isegFactor 0 2 u s γ γ‖ - (3 / 2 - 2 * u - 4 * s * u) * γ ^ 2 =
      (1 / 2) * (Real.log (1 + t) - t) + (a₄ / 2) * γ ^ 4 := by
    rw [hlog]; dsimp only [t, a₂]; ring
  have htri := abs_add_le ((1 / 2) * (Real.log (1 + t) - t)) ((a₄ / 2) * γ ^ 4)
  rw [← hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
    abs_of_nonneg (div_nonneg ha₄.1 zero_le_two), abs_of_nonneg (pow_nonneg hγ₀ 4)] at htri
  have hpow : |t| ^ 2 ≤ (16 * γ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_le 2
  nlinarith [abs_log_one_add_sub_one_le (by nlinarith : |t| ≤ 1 / 2), ha₄.2, pow_nonneg hγ₀ 4]

/-- Quadratic bound on `|Real.log ‖isegFactor 0 2 u s γ γ‖|` for `0 ≤ γ ≤ 1 / 16`. -/
theorem abs_log_norm_isegFactor_zero_two_sq_le :
    ∃ C > 0, ∀ u s : ℝ, u ^ 2 = 1 → s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 16 →
      |Real.log ‖isegFactor 0 2 u s γ γ‖| ≤ C * γ ^ 2 := by
  obtain ⟨C, hC, h⟩ := abs_log_norm_isegFactor_zero_two_le
  refine ⟨C + 8, by linarith, fun u s hu hs γ hγ₀ hγ₁ ↦ ?_⟩
  have hmain := h u s hu hs γ hγ₀ hγ₁
  have hquad : |(3 / 2 - 2 * u - 4 * s * u) * γ ^ 2| ≤ 8 * γ ^ 2 := by
    have hc : |3 / 2 - 2 * u - 4 * s * u| ≤ 8 := by
      rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
    rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg γ)
  have htri := abs_add_le (Real.log ‖isegFactor 0 2 u s γ γ‖ -
    (3 / 2 - 2 * u - 4 * s * u) * γ ^ 2) ((3 / 2 - 2 * u - 4 * s * u) * γ ^ 2)
  rw [sub_add_cancel] at htri
  have hγ4 : γ ^ 4 ≤ γ ^ 2 := by
    have h2 : γ ^ 2 ≤ 1 := by nlinarith
    rw [show γ ^ 4 = γ ^ 2 * γ ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg γ)).trans_eq (one_mul _)
  have hCγ : C * γ ^ 4 ≤ C * γ ^ 2 := mul_le_mul_of_nonneg_left hγ4 hC.le
  linarith

/-- Linear bound on `|(isegFactor 0 2 u s γ γ).arg|` for `0 ≤ γ`, `u ^ 2 = 1`, and `s ^ 2 = 1`. -/
theorem abs_arg_isegFactor_zero_two_le :
    ∃ C > 0, ∀ u s : ℝ, u ^ 2 = 1 → s ^ 2 = 1 → ∀ γ : ℝ, 0 ≤ γ →
      |(isegFactor 0 2 u s γ γ).arg| ≤ C * γ := by
  refine ⟨16 * Real.pi, by positivity, fun u s hu hs γ hγ₀ ↦ ?_⟩
  by_cases hγ₁ : γ ≤ 1 / 16
  · have hprod : |(1 + 2 * s) * (1 + 2 * u)| ≤ 9 := by
      rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
    have hre_ge : (1 / 2 : ℝ) ≤ (isegFactor 0 2 u s γ γ).re := by
      rw [isegFactor_re]; have hγ2 : γ ^ 2 ≤ 1 / 256 := by nlinarith
      nlinarith [abs_le.mp hprod]
    have hre_pos : 0 < (isegFactor 0 2 u s γ γ).re := by linarith
    have him_abs : |(isegFactor 0 2 u s γ γ).im| ≤ 3 * γ := by
      rw [isegFactor_im,
        show γ * (0 * (s + u + 2 * s * u * 2) * γ - (1 + s * 2)) = -((1 + 2 * s) * γ) by ring,
        abs_neg, abs_mul, abs_of_nonneg hγ₀]
      have h12s : |1 + 2 * s| ≤ 3 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
      gcongr
    have hbound : |(isegFactor 0 2 u s γ γ).arg| ≤ 6 * γ := by
      rw [arg_eq_arctan_of_re_pos hre_pos]
      calc |Real.arctan ((isegFactor 0 2 u s γ γ).im / (isegFactor 0 2 u s γ γ).re)|
          ≤ |(isegFactor 0 2 u s γ γ).im / (isegFactor 0 2 u s γ γ).re| := Real.abs_arctan_le_abs
        _ = |(isegFactor 0 2 u s γ γ).im| / (isegFactor 0 2 u s γ γ).re := by
          rw [abs_div, abs_of_pos hre_pos]
        _ ≤ (3 * γ) / (1 / 2) := div_le_div₀ (by positivity) him_abs (by norm_num) hre_ge
        _ = 6 * γ := by ring
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hγ₀)
  · have hgt : (1 / 16 : ℝ) < γ := lt_of_not_ge hγ₁
    calc |(isegFactor 0 2 u s γ γ).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
      _ = (16 * Real.pi) * (1 / 16) := by ring
      _ ≤ (16 * Real.pi) * γ := by gcongr

/-- Magnitude lower bound and `π / 6` argument bound for the `(2, 0)` extrapolation factor. -/
theorem norm_and_abs_arg_extrapFactor_two_zero {s γ : ℝ} (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) :
    1 / 2 ≤ ‖(1 : ℂ) - ↑γ * (↑(2 * s) + Complex.I)‖ ∧
      |((1 : ℂ) - ↑γ * (↑(2 * s) + Complex.I)).arg| ≤ Real.pi / 6 := by
  set z : ℂ := 1 - ↑γ * (↑(2 * s) + Complex.I)
  have hre : z.re = 1 - 2 * s * γ := by
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.I_re, Complex.ofReal_im]; ring
  have him : z.im = -γ := by
    simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, Complex.I_im]; ring
  have hre_ge : (7 / 8 : ℝ) ≤ z.re := by
    rw [hre]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
  refine ⟨le_trans (by norm_num) (hre_ge.trans (Complex.re_le_norm z)),
    abs_arg_le_pi_div_six_of_div (by linarith) ?_⟩
  rw [abs_div, abs_of_pos (by linarith : 0 < z.re), him, abs_neg, abs_of_nonneg hγ₀]
  have h1 : γ / z.re ≤ (1 / 16 : ℝ) / (7 / 8) :=
    div_le_div₀ (by norm_num) hγ₁ (by norm_num) hre_ge
  have h2 : (1 / 16 : ℝ) / (7 / 8) ≤ (Real.sqrt 3)⁻¹ := by
    rw [show (1 / 16 : ℝ) / (7 / 8) = (14 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  exact h1.trans h2

/-- Magnitude lower bound and `π / 6` argument bound for the `(0, 2)` extrapolation factor. -/
theorem norm_and_abs_arg_extrapFactor_zero_two {u γ : ℝ} (hu : u ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) :
    1 / 2 ≤ ‖(1 : ℂ) - ↑γ * (Complex.I * ↑(1 + 2 * u))‖ ∧
      |((1 : ℂ) - ↑γ * (Complex.I * ↑(1 + 2 * u))).arg| ≤ Real.pi / 6 := by
  set z : ℂ := 1 - ↑γ * (Complex.I * ↑(1 + 2 * u))
  have hre : z.re = 1 := by
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring
  have him : z.im = -(1 + 2 * u) * γ := by
    simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring
  refine ⟨le_trans (by norm_num) (hre ▸ Complex.re_le_norm z),
    abs_arg_le_pi_div_six_of_div (by linarith) ?_⟩
  rw [hre, div_one, him, abs_mul, abs_neg, abs_of_nonneg hγ₀]
  have h12u : |1 + 2 * u| ≤ 3 := by rcases sq_eq_one_iff.mp hu with rfl | rfl <;> norm_num
  have h2 : (3 / 16 : ℝ) ≤ (Real.sqrt 3)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith

/-- Linear norm bound on `ssegFactor ρ 0 s γ γHat - 1` for `s ^ 2 = 1` and `|γHat| ≤ 1`. -/
theorem norm_ssegFactor_nu_zero_sub_one_le {ρ s γ γHat : ℝ} (hs : s ^ 2 = 1) (hγHat : |γHat| ≤ 1) :
    ‖ssegFactor ρ 0 s γ γHat - 1‖ ≤ (|ρ ^ 2 - 1| + |ρ| + 2 * |ρ| + 1) * |γ| := by
  have hs_abs : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hre : |(ssegFactor ρ 0 s γ γHat - 1).re| ≤ (|ρ ^ 2 - 1| + |ρ|) * |γ| := by
    simp only [Complex.sub_re, ssegFactor_re, Complex.one_re, mul_zero, add_zero, one_pow,
      add_sub_cancel_left]
    rw [abs_mul, mul_comm |γ|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg γ)
    have h1 := (abs_sub_le ((ρ ^ 2 - 1) * γHat) 0 (s * ρ)).trans_eq
      (by rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, hs_abs, one_mul])
    have h2 : |ρ ^ 2 - 1| * |γHat| ≤ |ρ ^ 2 - 1| * 1 := by gcongr
    linarith
  have him : |(ssegFactor ρ 0 s γ γHat - 1).im| ≤ (2 * |ρ| + 1) * |γ| := by
    simp only [Complex.sub_im, ssegFactor_im, Complex.one_im, mul_zero, add_zero, one_mul, sub_zero]
    rw [abs_mul, mul_comm |γ|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg γ)
    have h1 := (abs_sub_le (2 * s * ρ * γHat) 0 1).trans_eq (by
      rw [sub_zero, zero_sub, abs_neg, abs_one, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hs_abs, mul_one])
    have h2 : 2 * |ρ| * |γHat| ≤ 2 * |ρ| * 1 := by gcongr
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Quadratic error bound for `Complex.log (ssegFactor ρ 0 s γ γHat)`. -/
theorem norm_clog_ssegFactor_nu_zero_sub_le {ρ s γ γHat : ℝ}
    (hnorm : ‖ssegFactor ρ 0 s γ γHat - 1‖ ≤ 1 / 2) :
    ‖Complex.log (ssegFactor ρ 0 s γ γHat) - (ssegFactor ρ 0 s γ γHat - 1)‖ ≤
      ‖ssegFactor ρ 0 s γ γHat - 1‖ ^ 2 := by
  set z := ssegFactor ρ 0 s γ γHat - 1
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hnorm (by norm_num)
  have hmain := Complex.norm_log_one_add_sub_self_le hz_lt
  rw [show (1 : ℂ) + z = ssegFactor ρ 0 s γ γHat by dsimp only [z]; ring] at hmain
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr hz_lt) (by norm_num)]; linarith
  exact hmain.trans (by calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring)

end ConcreteTaylorBounds

section CanonicalRademacherSpaces

/-- Uniform probability measure on `Fin 2`, assigning mass `1 / 2` to each of `0` and `1`. -/
noncomputable def fairBitMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

lemma fairBitMeasure_def :
    fairBitMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- `fairBitMeasure` is a probability measure on `Fin 2`. -/
instance : IsProbabilityMeasure fairBitMeasure := by
  constructor
  rw [fairBitMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simpa using ENNReal.inv_two_add_inv_two

@[simp] lemma fairBitMeasure_singleton (i : Fin 2) : fairBitMeasure {i} = 1 / 2 := by
  rw [fairBitMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton i),
    Measure.dirac_apply' _ (measurableSet_singleton i)]
  fin_cases i <;> simp

/-- Integration against `fairBitMeasure` averages the values at `0` and `1`. -/
theorem integral_fairBitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    ∫ i, f i ∂fairBitMeasure = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [Measure.real]

/-- Integration against `fairBitMeasure.prod fairBitMeasure` averages over all four pairs. -/
theorem integral_prod_fairBitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 × Fin 2 → E) :
    ∫ p, f p ∂(fairBitMeasure.prod fairBitMeasure) =
      (1 / 4 : ℝ) • (f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)) := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_fairBitMeasure]; module

/-- Canonical probability measure on `ℕ → Fin 2` realizing i.i.d. uniform `{0, 1}` coordinates. -/
noncomputable def iidBitMeasure : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ ↦ fairBitMeasure

lemma iidBitMeasure_def : iidBitMeasure = Measure.infinitePi fun _ ↦ fairBitMeasure := rfl

/-- `iidBitMeasure` is a probability measure on `ℕ → Fin 2`. -/
instance : IsProbabilityMeasure iidBitMeasure := by rw [iidBitMeasure_def]; infer_instance

/-- Probability measure on `ℕ → Fin 2 × Fin 2` realizing i.i.d. uniform `{0, 1}²` pairs. -/
noncomputable def iidBitPairMeasure : Measure (ℕ → Fin 2 × Fin 2) :=
  Measure.infinitePi fun _ ↦ fairBitMeasure.prod fairBitMeasure

lemma iidBitPairMeasure_def :
    iidBitPairMeasure = Measure.infinitePi fun _ ↦ fairBitMeasure.prod fairBitMeasure := rfl

/-- `iidBitPairMeasure` is a probability measure on `ℕ → Fin 2 × Fin 2`. -/
instance : IsProbabilityMeasure iidBitPairMeasure := by
  rw [iidBitPairMeasure_def]; infer_instance

lemma map_eval_iidBitMeasure (k : ℕ) :
    iidBitMeasure.map (fun ω : ℕ → Fin 2 ↦ ω k) = fairBitMeasure := by
  rw [iidBitMeasure_def, Measure.infinitePi_map_eval]

lemma map_eval_iidBitPairMeasure (k : ℕ) :
    iidBitPairMeasure.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k) =
      fairBitMeasure.prod fairBitMeasure := by
  rw [iidBitPairMeasure_def, Measure.infinitePi_map_eval]

lemma map_fst_eval_iidBitPairMeasure (k : ℕ) :
    iidBitPairMeasure.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) = fairBitMeasure := by
  change iidBitPairMeasure.map (Prod.fst ∘ fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k) = fairBitMeasure
  rw [← Measure.map_map measurable_fst (measurable_pi_apply k), map_eval_iidBitPairMeasure,
    Measure.map_fst_prod, measure_univ, one_smul]

lemma map_snd_eval_iidBitPairMeasure (k : ℕ) :
    iidBitPairMeasure.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).2) = fairBitMeasure := by
  change iidBitPairMeasure.map (Prod.snd ∘ fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k) = fairBitMeasure
  rw [← Measure.map_map measurable_snd (measurable_pi_apply k), map_eval_iidBitPairMeasure,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Coordinate projections on `ℕ → Fin 2` are mutually independent under `iidBitMeasure`. -/
theorem iIndepFun_eval_iidBitMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) iidBitMeasure :=
  iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : Fin 2 → Fin 2)) fun _ ↦ measurable_id

/-- Signed coordinates `ω ↦ signOfIdx (ω k)` are mutually independent under `iidBitMeasure`. -/
theorem iIndepFun_signOfIdx_iidBitMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2) ↦ signOfIdx (ω k)) iidBitMeasure :=
  iIndepFun_eval_iidBitMeasure.comp (fun _ ↦ signOfIdx) fun _ ↦ measurable_of_finite _

/-- Pair coordinates `ω ↦ ω k` are mutually independent under `iidBitPairMeasure`. -/
theorem iIndepFun_eval_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ ω k) iidBitPairMeasure :=
  iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : Fin 2 × Fin 2 → Fin 2 × Fin 2))
    fun _ ↦ measurable_id

private def pairSeqEquiv : (ℕ → Fin 2 × Fin 2) ≃ᵐ (ℕ × Fin 2 → Fin 2) where
  toFun ω p := if p.2 = 0 then (ω p.1).1 else (ω p.1).2
  invFun η k := (η (k, 0), η (k, 1))
  left_inv ω := by ext k <;> rfl
  right_inv η := by ext ⟨k, b⟩; fin_cases b <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun ⟨k, b⟩ ↦ by
    fin_cases b
    · exact measurable_fst.comp (measurable_pi_apply k)
    · exact measurable_snd.comp (measurable_pi_apply k)
  measurable_invFun :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k, 0)).prodMk (measurable_pi_apply (k, 1))

private lemma map_pairSeqEquiv_iidBitPairMeasure :
    iidBitPairMeasure.map pairSeqEquiv =
      Measure.infinitePi (fun _ : ℕ × Fin 2 ↦ fairBitMeasure) := by
  classical
  refine Measure.eq_infinitePi (fun _ : ℕ × Fin 2 ↦ fairBitMeasure) fun s t _ ↦ ?_
  rw [Measure.map_apply pairSeqEquiv.measurable (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  let K : Finset ℕ := s.image Prod.fst
  let u₀ : ℕ → Set (Fin 2) := fun k ↦ if (k, (0 : Fin 2)) ∈ s then t (k, 0) else Set.univ
  let u₁ : ℕ → Set (Fin 2) := fun k ↦ if (k, (1 : Fin 2)) ∈ s then t (k, 1) else Set.univ
  have hpre : pairSeqEquiv ⁻¹' (Set.pi (↑s) t) = Set.pi (↑K) (fun k ↦ u₀ k ×ˢ u₁ k) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, u₀, u₁, K,
      Finset.mem_image, Prod.exists]
    refine ⟨fun h k _ ↦ ⟨?_, ?_⟩, fun h p hp ↦ ?_⟩
    · split_ifs with hk0
      · simpa [pairSeqEquiv] using h (k, 0) hk0
      · exact Set.mem_univ _
    · split_ifs with hk1
      · simpa [pairSeqEquiv] using h (k, 1) hk1
      · exact Set.mem_univ _
    · rcases p with ⟨k, b⟩
      have hkK : ∃ a b_1, (a, b_1) ∈ s ∧ a = k := ⟨k, b, hp, rfl⟩
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · simpa [pairSeqEquiv, hp] using (h k hkK).1
      · simpa [pairSeqEquiv, hp] using (h k hkK).2
  rw [hpre, iidBitPairMeasure_def, Measure.infinitePi_pi
    (μ := fun _ ↦ fairBitMeasure.prod fairBitMeasure) (s := K) (t := fun k ↦ u₀ k ×ˢ u₁ k)
    (fun _ _ ↦ (MeasurableSet.of_discrete (α := Fin 2)).prod MeasurableSet.of_discrete)]
  have hprod_eq : ∀ k : ℕ, (fairBitMeasure.prod fairBitMeasure) (u₀ k ×ˢ u₁ k) =
      (if (k, (0 : Fin 2)) ∈ s then fairBitMeasure (t (k, 0)) else 1) *
        (if (k, (1 : Fin 2)) ∈ s then fairBitMeasure (t (k, 1)) else 1) := fun k ↦ by
    rw [Measure.prod_prod]; dsimp only [u₀, u₁]; split_ifs <;> simp [measure_univ]
  simp_rw [hprod_eq]
  have hsplit : (∏ k ∈ K,
      (if (k, (0 : Fin 2)) ∈ s then fairBitMeasure (t (k, 0)) else 1) *
        (if (k, (1 : Fin 2)) ∈ s then fairBitMeasure (t (k, 1)) else 1)) =
      ∏ p ∈ K ×ˢ (Finset.univ : Finset (Fin 2)),
        if p ∈ s then fairBitMeasure (t p) else 1 := by
    rw [Finset.prod_product]; exact Finset.prod_congr rfl fun k _ ↦ by rw [Fin.prod_univ_two]
  rw [hsplit, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext ⟨k, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
    Finset.mem_univ, and_true, K]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨k, b, h, rfl⟩, h⟩⟩

/-- All half-step coordinates `((k, 0) ↦ (ω k).1, (k, 1) ↦ (ω k).2)` are mutually independent
under `iidBitPairMeasure`. -/
theorem iIndepFun_pair_components_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun
      (fun (p : ℕ × Fin 2) (ω : ℕ → Fin 2 × Fin 2) ↦ if p.2 = 0 then (ω p.1).1 else (ω p.1).2)
      iidBitPairMeasure := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := iidBitPairMeasure)
    (X := fun (p : ℕ × Fin 2) (ω : ℕ → Fin 2 × Fin 2) ↦ pairSeqEquiv ω p)
    (fun p ↦ (measurable_pi_apply p).comp pairSeqEquiv.measurable)).mpr ?_
  change iidBitPairMeasure.map pairSeqEquiv = _
  rw [map_pairSeqEquiv_iidBitPairMeasure]
  refine congrArg Measure.infinitePi (funext fun ⟨k, b⟩ ↦ ?_)
  fin_cases b
  · exact (map_fst_eval_iidBitPairMeasure k).symm
  · exact (map_snd_eval_iidBitPairMeasure k).symm

/-- First coordinates `(ω k).1` are mutually independent under `iidBitPairMeasure`. -/
theorem iIndepFun_fst_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ (ω k).1) iidBitPairMeasure :=
  iIndepFun_pair_components_iidBitPairMeasure.precomp (g := fun k ↦ (k, (0 : Fin 2)))
    fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- Second coordinates `(ω k).2` are mutually independent under `iidBitPairMeasure`. -/
theorem iIndepFun_snd_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ (ω k).2) iidBitPairMeasure :=
  iIndepFun_pair_components_iidBitPairMeasure.precomp (g := fun k ↦ (k, (1 : Fin 2)))
    fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- Signed extrapolation coordinates `signOfIdx (ω k).1` are mutually independent under
`iidBitPairMeasure`. -/
theorem iIndepFun_signOfIdx_fst_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ signOfIdx (ω k).1)
      iidBitPairMeasure :=
  iIndepFun_fst_iidBitPairMeasure.comp (fun _ ↦ signOfIdx) fun _ ↦ measurable_of_finite _

/-- Signed update coordinates `signOfIdx (ω k).2` are mutually independent under
`iidBitPairMeasure`. -/
theorem iIndepFun_signOfIdx_snd_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ signOfIdx (ω k).2)
      iidBitPairMeasure :=
  iIndepFun_snd_iidBitPairMeasure.comp (fun _ ↦ signOfIdx) fun _ ↦ measurable_of_finite _

/-- Products `signOfIdx (ω k).1 * signOfIdx (ω k).2` are mutually independent across `k` under
`iidBitPairMeasure`. -/
theorem iIndepFun_signOfIdx_mul_iidBitPairMeasure :
    ProbabilityTheory.iIndepFun
      (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ signOfIdx (ω k).1 * signOfIdx (ω k).2)
      iidBitPairMeasure :=
  iIndepFun_eval_iidBitPairMeasure.comp
    (fun _ (p : Fin 2 × Fin 2) ↦ signOfIdx p.1 * signOfIdx p.2) fun _ ↦ measurable_of_finite _

/-- Any coordinatewise measurable observable of `ω k` is mutually independent across `k` under
`iidBitPairMeasure`. -/
theorem iIndepFun_comp_eval_iidBitPairMeasure {α : Type*} [MeasurableSpace α]
    (g : ℕ → Fin 2 × Fin 2 → α) (hg : ∀ k, Measurable (g k)) :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ g k (ω k))
      iidBitPairMeasure :=
  iIndepFun_eval_iidBitPairMeasure.comp g hg

lemma integrable_signOfIdx_iidBitMeasure (k : ℕ) :
    Integrable (fun ω : ℕ → Fin 2 ↦ signOfIdx (ω k)) iidBitMeasure :=
  (integrable_map_measure (measurable_of_finite signOfIdx).aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mp
    (by rw [map_eval_iidBitMeasure]; exact Integrable.of_finite)

private lemma integral_signOfIdx_map_fair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {idx : Ω → Fin 2} (hidx : Measurable idx) (hmap : μ.map idx = fairBitMeasure) :
    ∫ ω, signOfIdx (idx ω) ∂μ = 0 := by
  have h : ∫ ω, signOfIdx (idx ω) ∂μ = ∫ i : Fin 2, signOfIdx i ∂(μ.map idx) :=
    (integral_map hidx.aemeasurable (measurable_of_finite signOfIdx).aestronglyMeasurable).symm
  rw [h, hmap, integral_fairBitMeasure]; norm_num

/-- Zero mean of `signOfIdx (ω k)` under `iidBitMeasure`. -/
theorem integral_signOfIdx_iidBitMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2, signOfIdx (ω k) ∂iidBitMeasure = 0 :=
  integral_signOfIdx_map_fair (measurable_pi_apply k) (map_eval_iidBitMeasure k)

/-- Unit second moment of `signOfIdx (ω k)` under `iidBitMeasure`. -/
theorem integral_signOfIdx_sq_iidBitMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2, (signOfIdx (ω k)) ^ 2 ∂iidBitMeasure = 1 := by
  simp only [signOfIdx_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Zero mean of `signOfIdx (ω k).1` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_fst_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, signOfIdx (ω k).1 ∂iidBitPairMeasure = 0 :=
  integral_signOfIdx_map_fair (measurable_fst.comp (measurable_pi_apply k))
    (map_fst_eval_iidBitPairMeasure k)

/-- Zero mean of `signOfIdx (ω k).2` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_snd_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, signOfIdx (ω k).2 ∂iidBitPairMeasure = 0 :=
  integral_signOfIdx_map_fair (measurable_snd.comp (measurable_pi_apply k))
    (map_snd_eval_iidBitPairMeasure k)

/-- Zero mean of `signOfIdx (ω k).1 * signOfIdx (ω k).2` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_mul_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, signOfIdx (ω k).1 * signOfIdx (ω k).2 ∂iidBitPairMeasure = 0 := by
  let g : Fin 2 × Fin 2 → ℝ := fun p ↦ signOfIdx p.1 * signOfIdx p.2
  have h : ∫ ω : ℕ → Fin 2 × Fin 2, g (ω k) ∂iidBitPairMeasure =
      ∫ p : Fin 2 × Fin 2, g p ∂(iidBitPairMeasure.map (fun ω ↦ ω k)) :=
    (integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  change ∫ ω : ℕ → Fin 2 × Fin 2, g (ω k) ∂iidBitPairMeasure = 0
  rw [h, map_eval_iidBitPairMeasure, integral_prod_fairBitMeasure]; norm_num [g]

/-- Unit second moment of `signOfIdx (ω k).1` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_fst_sq_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, (signOfIdx (ω k).1) ^ 2 ∂iidBitPairMeasure = 1 := by
  simp only [signOfIdx_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Unit second moment of `signOfIdx (ω k).2` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_snd_sq_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, (signOfIdx (ω k).2) ^ 2 ∂iidBitPairMeasure = 1 := by
  simp only [signOfIdx_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Unit second moment of `signOfIdx (ω k).1 * signOfIdx (ω k).2` under `iidBitPairMeasure`. -/
theorem integral_signOfIdx_mul_sq_iidBitPairMeasure (k : ℕ) :
    ∫ ω : ℕ → Fin 2 × Fin 2, (signOfIdx (ω k).1 * signOfIdx (ω k).2) ^ 2 ∂iidBitPairMeasure =
      1 := by
  simp only [mul_pow, signOfIdx_sq, one_mul, integral_const, probReal_univ, smul_eq_mul]

/-- Average squared modulus `1 + 3 γ ^ 2 + 25 γ ^ 4` of `isegFactor 2 0 u s γ γ` under the
uniform pair law `fairBitMeasure.prod fairBitMeasure`. -/
theorem mean_normSq_isegFactor_two_zero (γ : ℝ) :
    ∫ p : Fin 2 × Fin 2, Complex.normSq (isegFactor 2 0 (signOfIdx p.1) (signOfIdx p.2) γ γ)
        ∂(fairBitMeasure.prod fairBitMeasure) = 1 + 3 * γ ^ 2 + 25 * γ ^ 4 := by
  rw [integral_prod_fairBitMeasure]
  simp only [signOfIdx_zero, signOfIdx_one, Complex.normSq_apply, isegFactor_re, isegFactor_im]
  ring

/-- Natural strict-prefix filtration on `ℕ → Fin 2` (`0 ↦ ⊥`, `k ↦ σ(ω 0, ..., ω (k - 1))`). -/
def iidBitFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2)) where
  seq k := ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω i) inferInstance
  mono' _ _ hjk := iSup_le fun i ↦ le_iSup_of_le ⟨i.1, i.2.trans_le hjk⟩ le_rfl
  le' _ := iSup_le fun i ↦ (measurable_pi_apply i.1).comap_le

lemma iidBitFiltration_def (k : ℕ) :
    iidBitFiltration k =
      ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω i) inferInstance := rfl
@[simp, grind =] lemma iidBitFiltration_apply (k : ℕ) :
    iidBitFiltration k =
      ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω i) inferInstance := rfl
lemma iidBitFiltration_zero : iidBitFiltration 0 = ⊥ := by simp [iidBitFiltration_apply]
lemma measurable_iidBitFiltration_of_lt {i k : ℕ} (hik : i < k) :
    Measurable[iidBitFiltration k] (fun ω : ℕ → Fin 2 ↦ ω i) :=
  Measurable.of_comap_le (le_iSup_of_le ⟨i, hik⟩ le_rfl)

/-- Natural strict-prefix filtration on `ℕ → Fin 2 × Fin 2` (`k ↦ σ(ω 0, ..., ω (k - 1))`). -/
def iidBitPairFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)) where
  seq k :=
    ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i) inferInstance
  mono' _ _ hjk := iSup_le fun i ↦ le_iSup_of_le ⟨i.1, i.2.trans_le hjk⟩ le_rfl
  le' _ := iSup_le fun i ↦ (measurable_pi_apply i.1).comap_le

lemma iidBitPairFiltration_def (k : ℕ) :
    iidBitPairFiltration k =
      ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i) inferInstance := rfl
@[simp, grind =] lemma iidBitPairFiltration_apply (k : ℕ) :
    iidBitPairFiltration k =
      ⨆ i : Fin k, MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i) inferInstance := rfl
lemma iidBitPairFiltration_zero : iidBitPairFiltration 0 = ⊥ := by simp [iidBitPairFiltration_apply]
lemma measurable_iidBitPairFiltration_of_lt {i k : ℕ} (hik : i < k) :
    Measurable[iidBitPairFiltration k] (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i) :=
  Measurable.of_comap_le (le_iSup_of_le ⟨i, hik⟩ le_rfl)
lemma measurable_fst_iidBitPairFiltration_of_lt {i k : ℕ} (hik : i < k) :
    Measurable[iidBitPairFiltration k] (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i).1) :=
  measurable_fst.comp (measurable_iidBitPairFiltration_of_lt hik)
lemma measurable_snd_iidBitPairFiltration_of_lt {i k : ℕ} (hik : i < k) :
    Measurable[iidBitPairFiltration k] (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i).2) :=
  measurable_snd.comp (measurable_iidBitPairFiltration_of_lt hik)

/-- Half-step filtration on `ℕ → Fin 2 × Fin 2`, adjoining `(ω k).1` to `iidBitPairFiltration k`. -/
def iidBitPairHalfFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)) where
  seq k := iidBitPairFiltration k ⊔
    MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) inferInstance
  mono' j k hjk := by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact sup_le ((iidBitPairFiltration.mono hjk).trans le_sup_left)
        ((measurable_fst_iidBitPairFiltration_of_lt hlt).comap_le.trans le_sup_left)
  le' k := sup_le (iidBitPairFiltration.le k) (measurable_fst.comp (measurable_pi_apply k)).comap_le

lemma iidBitPairHalfFiltration_def (k : ℕ) :
    iidBitPairHalfFiltration k =
      iidBitPairFiltration k ⊔
        MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) inferInstance := rfl
@[simp, grind =] lemma iidBitPairHalfFiltration_apply (k : ℕ) :
    iidBitPairHalfFiltration k =
      iidBitPairFiltration k ⊔
        MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) inferInstance := rfl
lemma iidBitPairFiltration_le_half (k : ℕ) :
    iidBitPairFiltration k ≤ iidBitPairHalfFiltration k := le_sup_left
lemma iidBitPairHalfFiltration_le_succ (k : ℕ) :
    iidBitPairHalfFiltration k ≤ iidBitPairFiltration (k + 1) :=
  sup_le (iidBitPairFiltration.mono (Nat.le_succ k))
    (measurable_fst_iidBitPairFiltration_of_lt (Nat.lt_succ_self k)).comap_le
lemma measurable_fst_iidBitPairHalfFiltration (k : ℕ) :
    Measurable[iidBitPairHalfFiltration k] (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) :=
  Measurable.of_comap_le le_sup_right
lemma measurable_iidBitPairHalfFiltration_of_lt {i k : ℕ} (hik : i < k) :
    Measurable[iidBitPairHalfFiltration k] (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω i) :=
  (measurable_iidBitPairFiltration_of_lt hik).mono (iidBitPairFiltration_le_half k) le_rfl

private lemma measurable_shift_blockSigma {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → α) ↦ ω i) (Set.Ici m)]
      (fun (ω : ℕ → α) (j : ℕ) ↦ ω (m + j)) := by
  rw [@measurable_pi_iff (ℕ → α) ℕ (fun _ ↦ α)
    (TauCeti.Probability.blockSigma (fun i (ω : ℕ → α) ↦ ω i) (Set.Ici m)) _ _]
  exact fun j ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun i (ω : ℕ → α) ↦ ω i)
    (Set.mem_Ici.mpr (Nat.le_add_right m j))

/-- Coordinate `ω k` is independent of `iidBitFiltration k` under `iidBitMeasure`. -/
theorem indep_eval_iidBitFiltration (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ ω k) inferInstance)
      (iidBitFiltration k) iidBitMeasure := by
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_iidBitMeasure
    (fun i ↦ measurable_pi_apply i) (S := {k}) (T := Set.Iio k)
    (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)
  exact indep_of_indep_of_le hblock
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun i (ω : ℕ → Fin 2) ↦ ω i)
      (Set.mem_singleton k)).comap_le
    (iSup_le fun i ↦ (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Fin 2) ↦ ω i) i.2).comap_le)

/-- `iidBitFiltration m` is independent of the shifted suffix `ω ↦ (j ↦ ω (m + j))`. -/
theorem indep_iidBitFiltration_shift (m : ℕ) :
    ProbabilityTheory.Indep (iidBitFiltration m)
      (MeasurableSpace.comap (fun (ω : ℕ → Fin 2) (j : ℕ) ↦ ω (m + j)) inferInstance)
      iidBitMeasure := by
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_iidBitMeasure
    (fun i ↦ measurable_pi_apply i) (S := Set.Iio m) (T := Set.Ici m) (Set.Iio_disjoint_Ici le_rfl)
  exact indep_of_indep_of_le hblock
    (iSup_le fun i ↦ (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Fin 2) ↦ ω i) i.2).comap_le)
    (measurable_shift_blockSigma m).comap_le

/-- The shifted trajectory `ω ↦ (j ↦ ω (m + j))` preserves `iidBitMeasure`. -/
theorem map_shift_iidBitMeasure (m : ℕ) :
    iidBitMeasure.map (fun (ω : ℕ → Fin 2) (j : ℕ) ↦ ω (m + j)) = iidBitMeasure := by
  have hind := iIndepFun_eval_iidBitMeasure.precomp (add_right_injective m)
  rw [hind.map_fun_eq_infinitePi_map (fun j ↦ measurable_pi_apply (m + j))]
  simp_rw [map_eval_iidBitMeasure]; rfl

/-- Exact probability `(1 / 2) ^ m` of fixing the first `m` bits under `iidBitMeasure`. -/
theorem iidBitMeasure_prefix_eq (m : ℕ) (v : Fin 2) :
    iidBitMeasure {ω : ℕ → Fin 2 | ∀ j < m, ω j = v} = (1 / 2 : ℝ≥0∞) ^ m := by
  have hset : {ω : ℕ → Fin 2 | ∀ j < m, ω j = v} = Set.pi (↑(Finset.range m)) (fun _ ↦ {v}) := by
    ext ω; simp
  rw [hset, iidBitMeasure_def, Measure.infinitePi_pi (μ := fun _ ↦ fairBitMeasure)
    (fun _ _ ↦ measurableSet_singleton v)]; simp

/-- Pair coordinate `ω k` is independent of `iidBitPairFiltration k` under `iidBitPairMeasure`. -/
theorem indep_eval_iidBitPairFiltration (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k) inferInstance)
      (iidBitPairFiltration k) iidBitPairMeasure := by
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_iidBitPairMeasure
    (fun i ↦ measurable_pi_apply i) (S := {k}) (T := Set.Iio k)
    (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)
  exact indep_of_indep_of_le hblock (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun i (ω : ℕ → Fin 2 × Fin 2) ↦ ω i) (Set.mem_singleton k)).comap_le
    (iSup_le fun i ↦ (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Fin 2 × Fin 2) ↦ ω i) i.2).comap_le)

/-- Extrapolation coordinate `(ω k).1` is independent of `iidBitPairFiltration k`. -/
theorem indep_fst_iidBitPairFiltration (k : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).1) inferInstance)
      (iidBitPairFiltration k) iidBitPairMeasure :=
  indep_of_indep_of_le_left (indep_eval_iidBitPairFiltration k)
    (measurable_fst.comp (comap_measurable (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k))).comap_le

/-- Update coordinate `(ω k).2` is independent of `iidBitPairHalfFiltration k`. -/
theorem indep_snd_iidBitPairHalfFiltration (k : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω k).2) inferInstance)
      (iidBitPairHalfFiltration k) iidBitPairMeasure := by
  let Z : ℕ × Fin 2 → (ℕ → Fin 2 × Fin 2) → Fin 2 :=
    fun p ω ↦ if p.2 = 0 then (ω p.1).1 else (ω p.1).2
  have hZ_meas : ∀ p, Measurable (Z p) := fun ⟨k', b⟩ ↦ by
    fin_cases b
    · exact measurable_fst.comp (measurable_pi_apply k')
    · exact measurable_snd.comp (measurable_pi_apply k')
  let T : Set (ℕ × Fin 2) := {p | p.1 < k} ∪ {(k, 0)}
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint
    iIndepFun_pair_components_iidBitPairMeasure hZ_meas (S := {(k, 1)}) (T := T)
    (by rw [Set.disjoint_singleton_left]; simp [T])
  refine indep_of_indep_of_le hblock (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := Z) (S := {(k, 1)}) (Set.mem_singleton (k, 1))).comap_le ?_
  rw [iidBitPairHalfFiltration_apply, iidBitPairFiltration_apply]
  refine sup_le (iSup_le fun i ↦ ?_) (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := Z) (S := T) (Or.inr (Set.mem_singleton (k, 0)))).comap_le
  have h0 : (i.1, (0 : Fin 2)) ∈ T := Or.inl (show ((i.1, (0 : Fin 2)) : ℕ × Fin 2).1 < k from i.2)
  have h1 : (i.1, (1 : Fin 2)) ∈ T := Or.inl (show ((i.1, (1 : Fin 2)) : ℕ × Fin 2).1 < k from i.2)
  exact ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) h0).prodMk
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) h1)).comap_le

/-- `iidBitPairFiltration m` is independent of the shifted suffix `ω ↦ (j ↦ ω (m + j))`. -/
theorem indep_iidBitPairFiltration_shift (m : ℕ) :
    ProbabilityTheory.Indep (iidBitPairFiltration m)
      (MeasurableSpace.comap (fun (ω : ℕ → Fin 2 × Fin 2) (j : ℕ) ↦ ω (m + j)) inferInstance)
      iidBitPairMeasure := by
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_eval_iidBitPairMeasure
    (fun i ↦ measurable_pi_apply i) (S := Set.Iio m) (T := Set.Ici m) (Set.Iio_disjoint_Ici le_rfl)
  exact indep_of_indep_of_le hblock
    (iSup_le fun i ↦ (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Fin 2 × Fin 2) ↦ ω i) i.2).comap_le)
    (measurable_shift_blockSigma m).comap_le

/-- The shifted trajectory `ω ↦ (j ↦ ω (m + j))` preserves `iidBitPairMeasure`. -/
theorem map_shift_iidBitPairMeasure (m : ℕ) :
    iidBitPairMeasure.map (fun (ω : ℕ → Fin 2 × Fin 2) (j : ℕ) ↦ ω (m + j)) =
      iidBitPairMeasure := by
  have hind : ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : ℕ → Fin 2 × Fin 2) ↦ ω (m + j))
      iidBitPairMeasure := iIndepFun_eval_iidBitPairMeasure.precomp (add_right_injective m)
  rw [hind.map_fun_eq_infinitePi_map (fun j ↦ measurable_pi_apply (m + j))]
  simp_rw [map_eval_iidBitPairMeasure]; rfl

/-- Exact probability `(1 / 2) ^ m` of fixing the first `m` second-component bits under
`iidBitPairMeasure`. -/
theorem iidBitPairMeasure_snd_prefix_eq (m : ℕ) (v : Fin 2) :
    iidBitPairMeasure {ω : ℕ → Fin 2 × Fin 2 | ∀ j < m, (ω j).2 = v} = (1 / 2 : ℝ≥0∞) ^ m := by
  have hset : {ω : ℕ → Fin 2 × Fin 2 | ∀ j < m, (ω j).2 = v} =
      Set.pi (↑(Finset.range m)) (fun _ ↦ (Set.univ ×ˢ ({v} : Set (Fin 2)))) := by
    ext ω; simp
  rw [hset, iidBitPairMeasure_def, Measure.infinitePi_pi
    (μ := fun _ ↦ fairBitMeasure.prod fairBitMeasure)
    (fun _ _ ↦ MeasurableSet.univ.prod (measurableSet_singleton v))]
  simp [Measure.prod_prod, measure_univ]

private lemma condExp_signOfIdx_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    (m : MeasurableSpace Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {idx : Ω → Fin 2}
    (hidx : Measurable[mΩ] idx)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap idx inferInstance) m μ)
    (hint_eq : ∫ ω, signOfIdx (idx ω) ∂μ = 0) :
    μ[fun ω ↦ signOfIdx (idx ω) | m] =ᵐ[μ] 0 := by
  have hm_idx : StronglyMeasurable[MeasurableSpace.comap idx inferInstance]
      (fun ω ↦ signOfIdx (idx ω)) :=
    ((measurable_of_finite signOfIdx).comp (comap_measurable idx)).stronglyMeasurable
  exact (condExp_indep_eq hidx.comap_le hm hm_idx hind).trans
    (Filter.Eventually.of_forall fun _ ↦ hint_eq)

/-- Conditional expectation of `signOfIdx (ω k)` given `iidBitFiltration k` is zero. -/
theorem condExp_signOfIdx_iidBitFiltration (k : ℕ) :
    iidBitMeasure[fun ω : ℕ → Fin 2 ↦ signOfIdx (ω k) | iidBitFiltration k] =ᵐ[iidBitMeasure] 0 :=
  condExp_signOfIdx_of_indep (iidBitFiltration k) (iidBitFiltration.le k) (measurable_pi_apply k)
    (indep_eval_iidBitFiltration k) (integral_signOfIdx_iidBitMeasure k)

/-- Conditional expectation of `signOfIdx (ω k) • X ω` given `iidBitFiltration k` is zero. -/
theorem condExp_signOfIdx_smul_iidBitFiltration {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {X : (ℕ → Fin 2) → E}
    (hX : StronglyMeasurable[iidBitFiltration k] X) (hXint : Integrable X iidBitMeasure) :
    iidBitMeasure[fun ω ↦ signOfIdx (ω k) • X ω | iidBitFiltration k] =ᵐ[iidBitMeasure] 0 := by
  have hsm : AEStronglyMeasurable (fun ω ↦ signOfIdx (ω k) • X ω) iidBitMeasure :=
    ((measurable_of_finite signOfIdx).comp (measurable_pi_apply k)).aestronglyMeasurable.smul
      (hX.mono (iidBitFiltration.le k)).aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ signOfIdx (ω k) • X ω) iidBitMeasure :=
    (integrable_norm_iff hsm).mp (by
      simpa only [norm_smul, Real.norm_eq_abs, abs_signOfIdx, one_mul] using hXint.norm)
  have hpull := condExp_smul_of_aestronglyMeasurable_right
    (integrable_signOfIdx_iidBitMeasure k) hint_prod hX.aestronglyMeasurable
  filter_upwards [hpull, condExp_signOfIdx_iidBitFiltration k] with ω hω1 hω2
  have h1 : iidBitMeasure[fun ω' ↦ signOfIdx (ω' k) • X ω' | iidBitFiltration k] ω =
      iidBitMeasure[fun ω' ↦ signOfIdx (ω' k) | iidBitFiltration k] ω • X ω := hω1
  have h2 : iidBitMeasure[fun ω' ↦ signOfIdx (ω' k) | iidBitFiltration k] ω = 0 := hω2
  rw [h1, h2, zero_smul]; rfl

/-- One-step conditional expectation of `f (X ω) (ω k)` given `iidBitFiltration k`. -/
theorem condExp_comp_iidBitFiltration {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {X : (ℕ → Fin 2) → α} (hX : Measurable[iidBitFiltration k] X) {f : α → Fin 2 → E}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f (X ω) (ω k)) iidBitMeasure) :
    iidBitMeasure[fun ω ↦ f (X ω) (ω k) | iidBitFiltration k] =ᵐ[iidBitMeasure]
      fun ω ↦ (1 / 2 : ℝ) • (f (X ω) 0 + f (X ω) 1) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (iidBitFiltration.le k) hX (measurable_pi_apply k) (indep_eval_iidBitFiltration k) hf hint
  filter_upwards [hce] with ω hω
  dsimp only [Function.uncurry] at hω
  rw [hω, map_eval_iidBitMeasure, integral_fairBitMeasure, smul_add]

private lemma stronglyMeasurable_uncurry_planarSampleOp (ρ ν : ℝ) :
    StronglyMeasurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
      planarSampleOp ρ ν i x) := by
  have hcont : ∀ i : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      planarSampleOp ρ ν i x) := fun i ↦ (lipschitzWith_planarSampleOp ρ ν i).continuous
  rw [show (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
      planarSampleOp ρ ν i x) = fun p ↦
      if p.2 = 0 then planarSampleOp ρ ν 0 p.1 else planarSampleOp ρ ν 1 p.1 from by
    funext ⟨x, i⟩; fin_cases i <;> rfl]
  exact StronglyMeasurable.ite (measurable_snd (measurableSet_singleton 0))
    ((hcont 0).stronglyMeasurable.comp_measurable measurable_fst)
    ((hcont 1).stronglyMeasurable.comp_measurable measurable_fst)

private lemma integrable_planarSampleOp_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ ν : ℝ} {idx : Ω → Fin 2} {X : Ω → EuclideanSpace ℝ (Fin 2)}
    (hidx : Measurable idx) (hX : Measurable X) (hXint : Integrable X μ) :
    Integrable (fun ω ↦ planarSampleOp ρ ν (idx ω) (X ω)) μ := by
  refine Integrable.mono' (hXint.norm.const_mul (Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)))
    (((stronglyMeasurable_uncurry_planarSampleOp ρ ν).comp_measurable
      (hX.prodMk hidx)).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [planarSampleOp_zero_vec, sub_zero] using lipschitz_planarSampleOp ρ ν (idx ω) (X ω) 0

/-- Conditional unbiasedness of `planarSampleOp` under `iidBitMeasure`. -/
theorem condExp_planarSampleOp_iidBitFiltration {ρ ν : ℝ} {k : ℕ}
    {X : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)} (hX : Measurable[iidBitFiltration k] X)
    (hXint : Integrable X iidBitMeasure) :
    iidBitMeasure[fun ω ↦ planarSampleOp ρ ν (ω k) (X ω) | iidBitFiltration k] =ᵐ[iidBitMeasure]
      fun ω ↦ rotJ (X ω) := by
  have hce := condExp_comp_iidBitFiltration hX (stronglyMeasurable_uncurry_planarSampleOp ρ ν)
    (integrable_planarSampleOp_comp (measurable_pi_apply k)
      (hX.mono (iidBitFiltration.le k) le_rfl) hXint)
  filter_upwards [hce] with ω hω; rw [hω]; exact mean_planarSampleOp ρ ν (X ω)

/-- Conditional expectation of `signOfIdx (ω k).1` given `iidBitPairFiltration k` is zero. -/
theorem condExp_signOfIdx_fst_iidBitPairFiltration (k : ℕ) :
    iidBitPairMeasure[fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω k).1 |
      iidBitPairFiltration k] =ᵐ[iidBitPairMeasure] 0 :=
  condExp_signOfIdx_of_indep (iidBitPairFiltration k) (iidBitPairFiltration.le k)
    (measurable_fst.comp (measurable_pi_apply k)) (indep_fst_iidBitPairFiltration k)
    (integral_signOfIdx_fst_iidBitPairMeasure k)

/-- Conditional expectation of `signOfIdx (ω k).2` given `iidBitPairHalfFiltration k` is zero. -/
theorem condExp_signOfIdx_snd_iidBitPairHalfFiltration (k : ℕ) :
    iidBitPairMeasure[fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω k).2 |
      iidBitPairHalfFiltration k] =ᵐ[iidBitPairMeasure] 0 :=
  condExp_signOfIdx_of_indep (iidBitPairHalfFiltration k) (iidBitPairHalfFiltration.le k)
    (measurable_snd.comp (measurable_pi_apply k)) (indep_snd_iidBitPairHalfFiltration k)
    (integral_signOfIdx_snd_iidBitPairMeasure k)

/-- One-step conditional expectation of `f (X ω) (ω k)` given `iidBitPairFiltration k`. -/
theorem condExp_comp_iidBitPairFiltration {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {X : (ℕ → Fin 2 × Fin 2) → α} (hX : Measurable[iidBitPairFiltration k] X)
    {f : α → Fin 2 × Fin 2 → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f (X ω) (ω k)) iidBitPairMeasure) :
    iidBitPairMeasure[fun ω ↦ f (X ω) (ω k) | iidBitPairFiltration k] =ᵐ[iidBitPairMeasure]
      fun ω ↦ (1 / 4 : ℝ) •
        (f (X ω) (0, 0) + f (X ω) (0, 1) + f (X ω) (1, 0) + f (X ω) (1, 1)) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (iidBitPairFiltration.le k) hX (measurable_pi_apply k) (indep_eval_iidBitPairFiltration k)
    hf hint
  filter_upwards [hce] with ω hω; dsimp only [Function.uncurry] at hω
  rw [hω, map_eval_iidBitPairMeasure, integral_prod_fairBitMeasure]

/-- Half-step conditional expectation of `f (X ω) (ω k).2` given `iidBitPairHalfFiltration k`. -/
theorem condExp_comp_iidBitPairHalfFiltration {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {X : (ℕ → Fin 2 × Fin 2) → α} (hX : Measurable[iidBitPairHalfFiltration k] X)
    {f : α → Fin 2 → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f (X ω) (ω k).2) iidBitPairMeasure) :
    iidBitPairMeasure[fun ω ↦ f (X ω) (ω k).2 | iidBitPairHalfFiltration k] =ᵐ[iidBitPairMeasure]
      fun ω ↦ (1 / 2 : ℝ) • (f (X ω) 0 + f (X ω) 1) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (iidBitPairHalfFiltration.le k) hX (measurable_snd.comp (measurable_pi_apply k))
    (indep_snd_iidBitPairHalfFiltration k) hf hint
  filter_upwards [hce] with ω hω; dsimp only [Function.uncurry, Function.comp_def] at hω
  rw [hω, map_snd_eval_iidBitPairMeasure, integral_fairBitMeasure, smul_add]

/-- Conditional unbiasedness of the extrapolation sample `planarSampleOp ρ ν (ω k).1`. -/
theorem condExp_planarSampleOp_fst_iidBitPairFiltration {ρ ν : ℝ} {k : ℕ}
    {X : (ℕ → Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hX : Measurable[iidBitPairFiltration k] X) (hXint : Integrable X iidBitPairMeasure) :
    iidBitPairMeasure[fun ω ↦ planarSampleOp ρ ν (ω k).1 (X ω) | iidBitPairFiltration k]
      =ᵐ[iidBitPairMeasure] fun ω ↦ rotJ (X ω) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (iidBitPairFiltration.le k) hX (measurable_fst.comp (measurable_pi_apply k))
    (indep_fst_iidBitPairFiltration k) (stronglyMeasurable_uncurry_planarSampleOp ρ ν)
    (integrable_planarSampleOp_comp (measurable_fst.comp (measurable_pi_apply k))
      (hX.mono (iidBitPairFiltration.le k) le_rfl) hXint)
  filter_upwards [hce] with ω hω; dsimp only [Function.uncurry, Function.comp_def] at hω
  rw [hω, map_fst_eval_iidBitPairMeasure, integral_fairBitMeasure, ← smul_add]
  exact mean_planarSampleOp ρ ν (X ω)

/-- Conditional unbiasedness of the update sample `planarSampleOp ρ ν (ω k).2`. -/
theorem condExp_planarSampleOp_snd_iidBitPairHalfFiltration {ρ ν : ℝ} {k : ℕ}
    {X : (ℕ → Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hX : Measurable[iidBitPairHalfFiltration k] X) (hXint : Integrable X iidBitPairMeasure) :
    iidBitPairMeasure[fun ω ↦ planarSampleOp ρ ν (ω k).2 (X ω) | iidBitPairHalfFiltration k]
      =ᵐ[iidBitPairMeasure] fun ω ↦ rotJ (X ω) := by
  have hce := condExp_comp_iidBitPairHalfFiltration hX
    (stronglyMeasurable_uncurry_planarSampleOp ρ ν)
    (integrable_planarSampleOp_comp (measurable_snd.comp (measurable_pi_apply k))
      (hX.mono (iidBitPairHalfFiltration.le k) le_rfl) hXint)
  filter_upwards [hce] with ω hω; rw [hω]; exact mean_planarSampleOp ρ ν (X ω)

end CanonicalRademacherSpaces

end Papers.arxiv_2608_06182
