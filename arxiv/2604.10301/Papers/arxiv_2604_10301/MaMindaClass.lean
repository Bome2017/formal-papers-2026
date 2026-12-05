module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for certain convex subclass of functions",
   arXiv:2604.10301, https://arxiv.org/abs/2604.10301v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Quadratic Ma–Minda Function and Convex Subclass $\mathcal{C}(\varphi)$

Formalizes the geometric, analytic, and integral-representation properties of the quadratic
Ma–Minda function $\varphi(z) = (1 + z / 2)^2 = 1 + z + z^2 / 4$ and its associated Ma–Minda
convex class $\mathcal{C}(\varphi)$ (`Complex.IsMaMindaConvex quadMaMinda`) on the open unit disc
`Metric.ball (0 : ℂ) 1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10301.quadMaMinda`, `Papers.arxiv_2604_10301.quadMaMinda_conj`,
  `Papers.arxiv_2604_10301.mem_image_quadMaMinda_ball_conj_iff`: the quadratic Ma–Minda kernel,
  its polynomial expansion, derivatives, Maclaurin coefficients, and conjugation symmetry.
- `Papers.arxiv_2604_10301.norm_quadMaMinda_bounds_closedBall`,
  `Papers.arxiv_2604_10301.injOn_quadMaMinda_closedBall`,
  `Papers.arxiv_2604_10301.injOn_quadMaMinda_ball`: sharp modulus bounds $1/4 \le |\varphi(z)|
  \le 9/4$ and univalence on $\overline{\mathbb{D}}$ and $\mathbb{D}$.
- `Papers.arxiv_2604_10301.isStarlikeUnivalent_quadMaMinda_sub_one`,
  `Papers.arxiv_2604_10301.starConvex_one_image_quadMaMinda_ball`,
  `Papers.arxiv_2604_10301.quarter_lt_re_quadMaMinda`,
  `Papers.arxiv_2604_10301.isNormalizedCaratheodory_quadMaMinda`: starlikeness with respect to
  $\varphi(0) = 1$, lower bound $\mathrm{Re}\,\varphi(z) > 1/4$, and Carathéodory membership.
- `Papers.arxiv_2604_10301.isConvexAnalytic_of_isMaMindaConvex_quadMaMinda`,
  `Papers.arxiv_2604_10301.rotateNormalized`,
  `Papers.arxiv_2604_10301.isMaMindaConvex_rotateNormalized`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_rotateNormalized`: convexity, univalence, rotational
  invariance $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$, and rotated Taylor coefficients.
- `Papers.arxiv_2604_10301.radialIntegral`, `Papers.arxiv_2604_10301.quadConvexFromSchwarz`,
  `Papers.arxiv_2604_10301.distinguishedQuadConvex`,
  `Papers.arxiv_2604_10301.exists_isSchwarzMap_integral_repr_of_isMaMindaConvex`,
  `Papers.arxiv_2604_10301.isSchwarzMap_pow`: radial integral representations of
  $\mathcal{C}(\varphi)$, the distinguished function $\widetilde{f}$, and monomial Schwarz maps.

## Source correspondence

In `Bern_Con_quad.tex` (`arXiv:2604.10301`):
- Section 1 & Section 2 (lines 240–292): `quadMaMinda`, `quadMaMinda_eq_poly`,
  `quadMaMinda_zero`, `deriv_quadMaMinda`, `deriv_quadMaMinda_zero_re_pos`,
  `taylorCoeffZero_quadMaMinda_zero`, `taylorCoeffZero_quadMaMinda_one`,
  `taylorCoeffZero_quadMaMinda_two`, `taylorCoeffZero_quadMaMinda_of_gt_two`, `quadMaMinda_conj`,
  `mem_image_quadMaMinda_ball_conj_iff`, `norm_quadMaMinda_bounds_closedBall`,
  `injOn_quadMaMinda_closedBall`, `injOn_quadMaMinda_ball`.
- Section 2 (lines 293–404): `mul_deriv_quadMaMinda_div_sub_one`,
  `re_one_add_half_div_one_add_quarter_pos`, `re_mul_deriv_quadMaMinda_div_sub_one_pos`,
  `isStarlikeUnivalent_quadMaMinda_sub_one`, `starConvex_one_image_quadMaMinda_ball`,
  `quarter_lt_re_quadMaMinda`, `re_quadMaMinda_pos`, `isNormalizedCaratheodory_quadMaMinda`,
  `isConvexAnalytic_of_isMaMindaConvex_quadMaMinda`, `isSchlicht_of_isMaMindaConvex_quadMaMinda`,
  `convex_image_of_isMaMindaConvex_quadMaMinda`.
- Section 2 (`\label{eq:2.2}`–`\label{eq:2.7}`, lines 407–435) & Section 3 (lines 539–547):
  `rotateNormalized`, `isMaMindaConvex_rotateNormalized`, `taylorCoeffZero_rotateNormalized`,
  `radialIntegral`, `quadConvexFromSchwarz`, `distinguishedQuadConvex`,
  `isMaMindaConvex_quadConvexFromSchwarz`, `ode_quadConvexFromSchwarz`,
  `log_deriv_quadConvexFromSchwarz`, `exists_isSchwarzMap_integral_repr_of_isMaMindaConvex`,
  `isMaMindaConvex_distinguishedQuadConvex`, `log_deriv_distinguishedQuadConvex`,
  `isSchwarzMap_pow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2604_10301

/-! ### 1. The quadratic Ma–Minda function $\varphi(z) = (1 + z / 2)^2$ -/

/-- The quadratic Ma–Minda function $\varphi(z) = (1 + z / 2)^2$. -/
def quadMaMinda (z : ℂ) : ℂ := (1 + z / 2) ^ 2

/-- Definitional formula for `quadMaMinda` as a function `ℂ → ℂ`. -/
theorem quadMaMinda_def : quadMaMinda = fun z ↦ (1 + z / 2) ^ 2 := by rfl

/-- Pointwise evaluation formula `quadMaMinda z = (1 + z / 2) ^ 2`. -/
@[simp, grind =]
theorem quadMaMinda_apply (z : ℂ) : quadMaMinda z = (1 + z / 2) ^ 2 := by rfl

/-- Expanded quadratic polynomial form `quadMaMinda z = 1 + z + z ^ 2 / 4`. -/
theorem quadMaMinda_eq_poly (z : ℂ) : quadMaMinda z = 1 + z + z ^ 2 / 4 := by
  rw [quadMaMinda_apply]; ring

private lemma hasDerivAt_quadMaMinda (z : ℂ) : HasDerivAt quadMaMinda (1 + z / 2) z := by
  rw [quadMaMinda_def]
  exact ((((hasDerivAt_id z).div_const (2 : ℂ)).const_add 1).pow 2).congr_deriv (by norm_num; ring)

/-- `quadMaMinda` is entire (`Differentiable ℂ quadMaMinda`). -/
theorem differentiable_quadMaMinda : Differentiable ℂ quadMaMinda :=
  fun z ↦ (hasDerivAt_quadMaMinda z).differentiableAt

/-- `quadMaMinda` is complex differentiable on any subset `s : Set ℂ`. -/
theorem differentiableOn_quadMaMinda (s : Set ℂ) : DifferentiableOn ℂ quadMaMinda s :=
  differentiable_quadMaMinda.differentiableOn

/-- Normalization at the origin: `quadMaMinda 0 = 1`. -/
@[simp high]
theorem quadMaMinda_zero : quadMaMinda 0 = 1 := by simp [quadMaMinda_apply]

/-- First derivative formula `deriv quadMaMinda z = 1 + z / 2`. -/
theorem deriv_quadMaMinda (z : ℂ) : deriv quadMaMinda z = 1 + z / 2 :=
  (hasDerivAt_quadMaMinda z).deriv

/-- First derivative at the origin: `deriv quadMaMinda 0 = 1`. -/
@[simp]
theorem deriv_quadMaMinda_zero : deriv quadMaMinda 0 = 1 := by rw [deriv_quadMaMinda]; norm_num

/-- Strict positivity of the real part of `deriv quadMaMinda 0`. -/
theorem deriv_quadMaMinda_zero_re_pos : 0 < (deriv quadMaMinda 0).re := by
  rw [deriv_quadMaMinda_zero, Complex.one_re]; exact zero_lt_one

private lemma iteratedDeriv_two_quadMaMinda_eq :
    iteratedDeriv 2 quadMaMinda = fun _ ↦ (1 / 2 : ℂ) := by
  ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_quadMaMinda]
  exact (((hasDerivAt_id z).div_const (2 : ℂ)).const_add 1).deriv.trans (by norm_num)

/-- Second derivative at the origin: `iteratedDeriv 2 quadMaMinda 0 = 1 / 2`. -/
theorem iteratedDeriv_two_quadMaMinda_zero : iteratedDeriv 2 quadMaMinda 0 = 1 / 2 :=
  congrFun iteratedDeriv_two_quadMaMinda_eq 0

/-- Zeroth Maclaurin coefficient of `quadMaMinda`: `taylorCoeffZero quadMaMinda 0 = 1`. -/
theorem taylorCoeffZero_quadMaMinda_zero : Complex.taylorCoeffZero quadMaMinda 0 = 1 := by
  rw [Complex.taylorCoeffZero_zero, quadMaMinda_zero]

/-- First Maclaurin coefficient of `quadMaMinda`: `taylorCoeffZero quadMaMinda 1 = 1`. -/
theorem taylorCoeffZero_quadMaMinda_one : Complex.taylorCoeffZero quadMaMinda 1 = 1 := by
  rw [Complex.taylorCoeffZero_one, deriv_quadMaMinda_zero]

/-- Second Maclaurin coefficient of `quadMaMinda`: `taylorCoeffZero quadMaMinda 2 = 1 / 4`. -/
theorem taylorCoeffZero_quadMaMinda_two : Complex.taylorCoeffZero quadMaMinda 2 = 1 / 4 := by
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_two_quadMaMinda_zero]; norm_num

private lemma iteratedDeriv_add_three_quadMaMinda (k : ℕ) :
    iteratedDeriv (k + 3) quadMaMinda = fun _ ↦ 0 := by
  induction k with
  | zero =>
    ext z; rw [zero_add, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_two_quadMaMinda_eq, deriv_const]
  | succ k ih =>
    ext z; rw [show k + 1 + 3 = (k + 3) + 1 from by omega, iteratedDeriv_succ, ih, deriv_const]

/-- All Maclaurin coefficients of `quadMaMinda` of order strictly greater than `2` vanish. -/
theorem taylorCoeffZero_quadMaMinda_of_gt_two {n : ℕ} (hn : 2 < n) :
    Complex.taylorCoeffZero quadMaMinda n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_add_three_quadMaMinda k, zero_div]

/-! ### 2. Real-axis conjugation symmetry -/

/-- Conjugation equivariance of `quadMaMinda`: $\varphi(\overline{z}) = \overline{\varphi(z)}$. -/
theorem quadMaMinda_conj (z : ℂ) :
    quadMaMinda (starRingEnd ℂ z) = starRingEnd ℂ (quadMaMinda z) := by
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := by simp [Complex.ext_iff]
  simp [quadMaMinda_apply, h2]

private lemma mem_image_quadMaMinda_ball_conj {w : ℂ} (hw : w ∈ quadMaMinda '' Metric.ball 0 1) :
    starRingEnd ℂ w ∈ quadMaMinda '' Metric.ball 0 1 := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨starRingEnd ℂ z, by simpa [mem_ball_zero_iff, Complex.norm_conj] using hz,
    quadMaMinda_conj z⟩

/-- The image $\varphi(\mathbb{D})$ is symmetric with respect to the real axis. -/
theorem mem_image_quadMaMinda_ball_conj_iff {w : ℂ} :
    starRingEnd ℂ w ∈ quadMaMinda '' Metric.ball 0 1 ↔ w ∈ quadMaMinda '' Metric.ball 0 1 :=
  ⟨fun h ↦ by simpa using mem_image_quadMaMinda_ball_conj h, mem_image_quadMaMinda_ball_conj⟩

/-! ### 3. Sharp modulus bounds on the closed unit disc -/

/-- Lower modulus bound `1 / 2 ≤ ‖1 + z / 2‖` on the closed unit disc. -/
theorem half_le_norm_one_add_half {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 / 2 : ℝ) ≤ ‖1 + z / 2‖ := by
  have htri : ‖(1 : ℂ)‖ ≤ ‖1 + z / 2‖ + ‖-(z / 2)‖ := by
    simpa only [add_neg_cancel_right] using norm_add_le (1 + z / 2) (-(z / 2))
  simp only [norm_one, norm_neg, norm_div, Complex.norm_ofNat] at htri
  linarith [mem_closedBall_zero_iff.mp hz]

/-- Upper modulus bound `‖1 + z / 2‖ ≤ 3 / 2` on the closed unit disc. -/
theorem norm_one_add_half_le_three_halves {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖1 + z / 2‖ ≤ 3 / 2 := by
  have htri : ‖1 + z / 2‖ ≤ ‖(1 : ℂ)‖ + ‖z / 2‖ := norm_add_le 1 (z / 2)
  simp only [norm_one, norm_div, Complex.norm_ofNat] at htri
  linarith [mem_closedBall_zero_iff.mp hz]

/-- Lower modulus bound `1 / 4 ≤ ‖quadMaMinda z‖` on the closed unit disc. -/
theorem quarter_le_norm_quadMaMinda {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 / 4 : ℝ) ≤ ‖quadMaMinda z‖ := by
  rw [quadMaMinda_apply, norm_pow]; nlinarith [half_le_norm_one_add_half hz]

/-- Upper modulus bound `‖quadMaMinda z‖ ≤ 9 / 4` on the closed unit disc. -/
theorem norm_quadMaMinda_le_nine_quarters {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖quadMaMinda z‖ ≤ 9 / 4 := by
  rw [quadMaMinda_apply, norm_pow]
  nlinarith [norm_one_add_half_le_three_halves hz, norm_nonneg (1 + z / 2)]

/-- Combined two-sided modulus bounds `1 / 4 ≤ ‖quadMaMinda z‖ ≤ 9 / 4` on the closed unit disc. -/
theorem norm_quadMaMinda_bounds_closedBall {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 / 4 : ℝ) ≤ ‖quadMaMinda z‖ ∧ ‖quadMaMinda z‖ ≤ 9 / 4 :=
  ⟨quarter_le_norm_quadMaMinda hz, norm_quadMaMinda_le_nine_quarters hz⟩

/-! ### 4. Univalence on $\overline{\mathbb{D}}$ and $\mathbb{D}$ -/

/-- `quadMaMinda` is injective on the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
theorem injOn_quadMaMinda_closedBall : Set.InjOn quadMaMinda (Metric.closedBall 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [quadMaMinda_apply, quadMaMinda_apply] at heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
  · linear_combination 2 * hpos
  · have hsum : z₁ + z₂ = -4 := by linear_combination 2 * hneg
    have hnorm : ‖z₁ + z₂‖ = 4 := by rw [hsum]; norm_num
    linarith [norm_add_le z₁ z₂, mem_closedBall_zero_iff.mp hz₁, mem_closedBall_zero_iff.mp hz₂]

/-- `quadMaMinda` is univalent (injective) on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_quadMaMinda_ball : Set.InjOn quadMaMinda (Metric.ball 0 1) :=
  injOn_quadMaMinda_closedBall.mono Metric.ball_subset_closedBall

/-! ### 5. Starlikeness with respect to $\varphi(0) = 1$ -/

private lemma one_add_quarter_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z / 4).re := by
  have hzre := neg_lt_of_abs_lt ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have hre : (1 + z / 4).re = 1 + z.re / 4 := by simp
  linarith

private lemma one_add_quarter_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z / 4 ≠ 0 := fun h0 ↦ by
  have hpos := one_add_quarter_re_pos hz; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Algebraic simplification of the logarithmic derivative quotient of `quadMaMinda - 1` on the
punctured open unit disc. -/
theorem mul_deriv_quadMaMinda_div_sub_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z * deriv quadMaMinda z / (quadMaMinda z - 1) = (1 + z / 2) / (1 + z / 4) := by
  have hsub_ne : quadMaMinda z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    hz0 (injOn_quadMaMinda_ball hz (mem_ball_self one_pos) (h.trans quadMaMinda_zero.symm))
  rw [div_eq_div_iff hsub_ne (one_add_quarter_ne_zero hz), deriv_quadMaMinda, quadMaMinda_eq_poly]
  ring

/-- Strict positivity `0 < ((1 + z / 2) / (1 + z / 4)).re` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem re_one_add_half_div_one_add_quarter_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + z / 2) / (1 + z / 4)).re := by
  have hzre := neg_lt_of_abs_lt ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr (one_add_quarter_ne_zero hz))
  have hre1 : (1 + z / 2).re = 1 + z.re / 2 := by simp
  have hre2 : (1 + z / 4).re = 1 + z.re / 4 := by simp
  have him1 : (1 + z / 2).im = z.im / 2 := by simp
  have him2 : (1 + z / 4).im = z.im / 4 := by simp
  rw [hre1, hre2, him1, him2]; nlinarith [sq_nonneg z.im]

/-- Strict positivity of $\mathrm{Re}(z \varphi'(z) / (\varphi(z) - 1))$ on the punctured open unit
disc. -/
theorem re_mul_deriv_quadMaMinda_div_sub_one_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : 0 < (z * deriv quadMaMinda z / (quadMaMinda z - 1)).re := by
  rw [mul_deriv_quadMaMinda_div_sub_one hz hz0]; exact re_one_add_half_div_one_add_quarter_pos hz

/-- The shifted map `z ↦ quadMaMinda z - 1` belongs to the geometric starlike class
`Complex.IsStarlikeUnivalent`. -/
theorem isStarlikeUnivalent_quadMaMinda_sub_one :
    PaperLib.Complex.IsStarlikeUnivalent (fun z ↦ quadMaMinda z - 1) := by
  have hderiv : deriv (fun z ↦ quadMaMinda z - 1) = deriv quadMaMinda :=
    funext fun _ ↦ deriv_sub_const 1
  rw [PaperLib.Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos]
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr
      ⟨(differentiableOn_quadMaMinda _).sub (differentiableOn_const 1), by simp,
        by rw [hderiv, deriv_quadMaMinda_zero]⟩, fun z hz hz0 ↦
    ⟨sub_ne_zero.mpr fun h ↦
      hz0 (injOn_quadMaMinda_ball hz (mem_ball_self one_pos) (h.trans quadMaMinda_zero.symm)),
      by rw [hderiv]; exact re_mul_deriv_quadMaMinda_div_sub_one_pos hz hz0⟩⟩

/-- The image `quadMaMinda '' Metric.ball 0 1` is star-convex over `ℝ` with respect to `1`. -/
theorem starConvex_one_image_quadMaMinda_ball :
    StarConvex ℝ (1 : ℂ) (quadMaMinda '' Metric.ball 0 1) := by
  rintro _ ⟨z, hz, rfl⟩ a b ha hb hab
  obtain ⟨w, hw, hw_eq⟩ := isStarlikeUnivalent_quadMaMinda_sub_one.starConvex_image_ball
    ⟨z, hz, rfl⟩ ha hb hab
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  simp only [smul_zero, zero_add, Complex.real_smul] at hw_eq ⊢
  exact ⟨w, hw, by linear_combination hw_eq - hab_c⟩

/-! ### 6. Positive real part $\mathrm{Re}\,\varphi(z) > 1 / 4 > 0$ and Carathéodory membership -/

/-- Sharp lower bound `1 / 4 < (quadMaMinda z).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem quarter_lt_re_quadMaMinda {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 4 : ℝ) < (quadMaMinda z).re := by
  have hnsq : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    simpa [Complex.normSq_apply, sq] using h
  have hre : (quadMaMinda z).re = (1 + z.re / 2) ^ 2 - (z.im / 2) ^ 2 := by
    rw [quadMaMinda_apply, sq, Complex.mul_re]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    have hre_div : (z / 2).re = z.re / 2 := by simp
    have him_div : (z / 2).im = z.im / 2 := by simp
    rw [hre_div, him_div]; ring
  rw [hre]; nlinarith [sq_nonneg (z.re + 1)]

/-- Every `z ∈ Metric.ball (0 : ℂ) 1` satisfies `0 < (quadMaMinda z).re`. -/
theorem re_quadMaMinda_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (quadMaMinda z).re := by
  linarith [quarter_lt_re_quadMaMinda hz]

/-- `quadMaMinda` belongs to the normalized Carathéodory class `Complex.IsNormalizedCaratheodory`.
-/
theorem isNormalizedCaratheodory_quadMaMinda : Complex.IsNormalizedCaratheodory quadMaMinda := by
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  exact ⟨⟨differentiableOn_quadMaMinda _, fun _ hz ↦ (re_quadMaMinda_pos hz).le⟩, quadMaMinda_zero⟩

/-! ### 7. Convexity, univalence, and rotational invariance of $\mathcal{C}(\varphi)$ -/

/-- Every function in `Complex.IsMaMindaConvex quadMaMinda` belongs to `Complex.IsConvexAnalytic`.
-/
theorem isConvexAnalytic_of_isMaMindaConvex_quadMaMinda {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) : Complex.IsConvexAnalytic f :=
  hf.isConvexAnalytic isNormalizedCaratheodory_quadMaMinda

/-- Every function in `Complex.IsMaMindaConvex quadMaMinda` is univalent (`Complex.IsSchlicht`). -/
theorem isSchlicht_of_isMaMindaConvex_quadMaMinda {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) : Complex.IsSchlicht f :=
  hf.isSchlicht isNormalizedCaratheodory_quadMaMinda

/-- Every function in `Complex.IsMaMindaConvex quadMaMinda` maps `Metric.ball (0 : ℂ) 1` onto a
real-convex domain. -/
theorem convex_image_of_isMaMindaConvex_quadMaMinda {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) : Convex ℝ (f '' Metric.ball 0 1) :=
  hf.convex_image_ball isNormalizedCaratheodory_quadMaMinda

/-- Normalized rotation $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$ of a complex function `f`. -/
noncomputable def rotateNormalized (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z)

/-- Definitional formula for `rotateNormalized`. -/
theorem rotateNormalized_def (θ : ℝ) (f : ℂ → ℂ) :
    rotateNormalized θ f = fun z ↦
      Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z) := by rfl

/-- Pointwise evaluation formula for `rotateNormalized`. -/
@[simp, grind =]
theorem rotateNormalized_apply (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    rotateNormalized θ f z =
      Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z) := by rfl

private lemma exp_mul_I_mem_ball (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- For any symbol `Φ`, the Ma–Minda convex class `Complex.IsMaMindaConvex Φ` is invariant under
`rotateNormalized θ`. -/
theorem isMaMindaConvex_rotateNormalized {Φ f : ℂ → ℂ} (θ : ℝ)
    (hf : Complex.IsMaMindaConvex Φ f) : Complex.IsMaMindaConvex Φ (rotateNormalized θ f) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let u_inv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_mul : u_inv * u = 1 := by
    dsimp [u, u_inv]
    rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hfA := hf.isNormalizedAnalytic
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (rotateNormalized θ f) (deriv f (u * z)) z := fun z hz ↦
    (((hfA.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (exp_mul_I_mem_ball θ hz))).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id z).const_mul u)).const_mul u_inv).congr_deriv
      (by linear_combination deriv f (u * z) * hu_mul)
  have hdf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (rotateNormalized θ f) z = deriv f (u * z) := fun z hz ↦ (hd1 z hz).deriv
  have hdf2_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv (rotateNormalized θ f)) z = u * deriv (deriv f) (u * z) := fun z hz ↦ by
    have hev : deriv (rotateNormalized θ f) =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf_eq
    rw [hev.deriv_eq]
    exact ((((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (exp_mul_I_mem_ball θ hz))).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id z).const_mul u)).congr_deriv (mul_comm _ _)).deriv
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  refine Complex.isMaMindaConvex_iff.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr
        ⟨fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt,
          by simp [rotateNormalized_apply, hfA.map_zero],
          by rw [hdf_eq 0 (mem_ball_self one_pos), mul_zero, hfA.deriv_zero]⟩,
      fun z hz ↦ by rw [hdf_eq z hz]; exact hf.deriv_ne_zero (exp_mul_I_mem_ball θ hz),
      Complex.isSubordinate_iff.mpr
        ⟨fun z ↦ ω (u * z), hω.comp_mul (by rw [Complex.norm_exp_ofReal_mul_I]), fun z hz ↦ ?_⟩⟩
  dsimp only [Function.comp_apply]
  rw [hdf_eq z hz, hdf2_eq z hz, ← mul_assoc, mul_comm z u]
  exact hsub (exp_mul_I_mem_ball θ hz)

/-- Maclaurin coefficient transformation under `rotateNormalized θ`: for `1 ≤ n`,
$a_n(f_\theta) = e^{i(n - 1)\theta} a_n(f)$. -/
theorem taylorCoeffZero_rotateNormalized (θ : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero (rotateNormalized θ f) n =
      Complex.exp (((n - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * Complex.taylorCoeffZero f n := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let u_inv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (u_inv * u ^ k * Complex.taylorCoeffZero f k) * z ^ k)
        (rotateNormalized θ f z) := fun z hz ↦
    ((Complex.hasSum_taylorCoeffZero_mul_pow hf (exp_mul_I_mem_ball θ hz)).mul_left
      u_inv).congr_fun fun k ↦ by dsimp [u, u_inv]; rw [mul_pow]; ring
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
  have hexp : u_inv * u ^ n = Complex.exp (((n - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
    dsimp [u, u_inv]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; rw [Nat.cast_sub hn]; ring
  rw [hexp]

/-! ### 8. Integral representations of $\mathcal{C}(\varphi)$ and monomial Schwarz maps -/

/-- Radial path integral $\int_0^z g(\zeta)\,d\zeta = \int_0^1 z\,g(t z)\,dt$ along the segment
from `0` to `z`. -/
noncomputable def radialIntegral (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)

/-- Definitional formula for `radialIntegral`. -/
theorem radialIntegral_def (g : ℂ → ℂ) :
    radialIntegral g = fun z ↦ ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by rfl

/-- Pointwise evaluation formula for `radialIntegral`. -/
@[simp, grind =]
theorem radialIntegral_apply (g : ℂ → ℂ) (z : ℂ) :
    radialIntegral g z = ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by rfl

/-- Integral representation operator reconstructing a function in $\mathcal{C}(\varphi)$ from a
Schwarz map `w`:
$f(z) = \int_0^z \exp\left(\int_0^\zeta \frac{\varphi(w(t)) - 1}{t}\,dt\right) d\zeta$. -/
noncomputable def quadConvexFromSchwarz (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  radialIntegral (fun ζ ↦ Complex.exp (radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) ζ)) z

/-- Definitional formula for `quadConvexFromSchwarz`. -/
theorem quadConvexFromSchwarz_def (w : ℂ → ℂ) :
    quadConvexFromSchwarz w = fun z ↦ radialIntegral
      (fun ζ ↦ Complex.exp (radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) ζ)) z := by rfl

/-- Pointwise evaluation formula for `quadConvexFromSchwarz`. -/
@[simp, grind =]
theorem quadConvexFromSchwarz_apply (w : ℂ → ℂ) (z : ℂ) :
    quadConvexFromSchwarz w z = radialIntegral
      (fun ζ ↦ Complex.exp (radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) ζ)) z := by rfl

/-- The distinguished Ma–Minda convex function $\widetilde{f}$ (`quadConvexFromSchwarz id`)
associated to the identity Schwarz map $w(t) = t$. -/
noncomputable def distinguishedQuadConvex : ℂ → ℂ := quadConvexFromSchwarz id

/-- Definitional formula for `distinguishedQuadConvex`. -/
theorem distinguishedQuadConvex_def : distinguishedQuadConvex = quadConvexFromSchwarz id := by rfl

/-- Pointwise evaluation formula for `distinguishedQuadConvex`. -/
@[simp, grind =]
theorem distinguishedQuadConvex_apply (z : ℂ) :
    distinguishedQuadConvex z = quadConvexFromSchwarz id z := by rfl

private lemma radialIntegral_zero (g : ℂ → ℂ) : radialIntegral g 0 = 0 := by
  simp [radialIntegral_apply]

private lemma ofReal_mul_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)).trans_lt
    (by simpa using mem_ball_zero_iff.mp hz)

private lemma radialIntegral_eq_sub_of_hasDerivAt {h F : ℂ → ℂ}
    (hh : ContinuousOn h (Metric.ball 0 1))
    (hF : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (h w) w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : radialIntegral h z = F z - F 0 := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact ofReal_mul_mem_ball ht.1 ht.2 hz
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (F ∘ γ) (z * h (γ t)) t := fun t ht ↦
    ((hF (γ t) (hγ_mem t ht)).scomp t
      (by simpa [γ] using (hasDerivAt_id t).ofReal_comp.mul_const z)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hcont : ContinuousOn (fun t : ℝ ↦ z * h (γ t)) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul (hh.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      hγ_mem)
  simpa [radialIntegral_apply, γ] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma hasDerivAt_radialIntegral {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (radialIntegral h) (h z) z := by
  obtain ⟨H, hH⟩ := hh.isExactOn_ball
  exact ((hH z hz).sub_const (H 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ radialIntegral_eq_sub_of_hasDerivAt hh.continuousOn hH hw)

private lemma norm_radialIntegral_le {h : ℂ → ℂ} {M : ℝ}
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ M) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖radialIntegral h z‖ ≤ M * ‖z‖ := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖z‖) (f := fun t : ℝ ↦ z * h ((t : ℂ) * z)) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound _ (ofReal_mul_mem_ball ht.1.le ht.2 hz))
        (norm_nonneg z)
  have habs : |(1 : ℝ) - 0| = 1 := by norm_num
  rwa [← radialIntegral_apply, habs, mul_one] at hle

private lemma radialIntegral_div_eq_dslope {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) (z : ℂ) :
    radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) z =
      radialIntegral (dslope (quadMaMinda ∘ w) 0) z := by
  rw [radialIntegral_apply, radialIntegral_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · have htz : (t : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') hz0
    rw [dslope_of_ne _ htz, slope_def_field]; simp [hw.map_zero]

private lemma dslope_quadMaMinda_comp_props {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) :
    DifferentiableOn ℂ (dslope (quadMaMinda ∘ w) 0) (Metric.ball 0 1) ∧
      (∀ ζ : ℂ, ζ * dslope (quadMaMinda ∘ w) 0 ζ = quadMaMinda (w ζ) - 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖dslope (quadMaMinda ∘ w) 0 ζ‖ ≤ 5 / 4 := by
  let u : ℂ → ℂ := quadMaMinda ∘ w
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    differentiable_quadMaMinda.comp_differentiableOn hw.differentiableOn
  have hu0 : u 0 = 1 := by simp [u, hw.map_zero]
  have hds_diff : DifferentiableOn ℂ (dslope u 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu_diff
  have hmul : ∀ ζ : ℂ, ζ * dslope u 0 ζ = quadMaMinda (w ζ) - 1 := fun ζ ↦ by
    have h := sub_smul_dslope u 0 ζ; rw [sub_zero, smul_eq_mul, hu0] at h; exact h
  refine ⟨hds_diff, hmul, fun ζ hζ ↦ ?_⟩
  have hfactor : dslope u 0 ζ = dslope w 0 ζ * (1 + w ζ / 4) := by
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hw_d := (hw.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      have hq_d : HasDerivAt quadMaMinda 1 (w 0) := by
        rw [hw.map_zero]; simpa using hasDerivAt_quadMaMinda 0
      rw [dslope_same, dslope_same, ((hq_d.comp 0 hw_d).congr_deriv (one_mul _)).deriv, hw.map_zero]
      norm_num
    · rw [dslope_of_ne _ hζ0, dslope_of_ne _ hζ0, slope_def_field, slope_def_field, hu0,
        hw.map_zero, sub_zero, sub_zero]
      dsimp only [u, Function.comp_apply]; rw [quadMaMinda_eq_poly]; field_simp [hζ0]; ring
  rw [hfactor, norm_mul]
  have htri : ‖1 + w ζ / 4‖ ≤ ‖(1 : ℂ)‖ + ‖w ζ / 4‖ := norm_add_le 1 (w ζ / 4)
  simp only [norm_one, norm_div, Complex.norm_ofNat] at htri
  have hd2 : ‖1 + w ζ / 4‖ ≤ 5 / 4 := by linarith [mem_ball_zero_iff.mp (hw.mapsTo hζ)]
  nlinarith [hw.norm_dslope_le_one hζ, norm_nonneg (dslope w 0 ζ), norm_nonneg (1 + w ζ / 4)]

private lemma quadConvexFromSchwarz_core {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) :
    let G : ℂ → ℂ := radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t)
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (dslope (quadMaMinda ∘ w) 0 z) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ < Real.pi) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (quadConvexFromSchwarz w) (Complex.exp (G z)) z := by
  obtain ⟨hψ_diff, _, hψ_bound⟩ := dslope_quadMaMinda_comp_props hw
  let G : ℂ → ℂ := radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t)
  have hG_eq : G = radialIntegral (dslope (quadMaMinda ∘ w) 0) :=
    funext (radialIntegral_div_eq_dslope hw)
  have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt G (dslope (quadMaMinda ∘ w) 0 z) z :=
    fun z hz ↦ hG_eq ▸ hasDerivAt_radialIntegral hψ_diff hz
  have hG_lt_pi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ < Real.pi := fun z hz ↦ by
    have hle : ‖G z‖ ≤ (5 / 4 : ℝ) * ‖z‖ := hG_eq ▸ norm_radialIntegral_le hψ_bound hz
    linarith [mem_ball_zero_iff.mp hz, Real.two_le_pi]
  exact ⟨hG_deriv, hG_lt_pi, fun z hz ↦ hasDerivAt_radialIntegral
    (fun ζ hζ ↦ (hG_deriv ζ hζ).cexp.differentiableAt.differentiableWithinAt) hz⟩

/-- For every Schwarz map `w`, `quadConvexFromSchwarz w` satisfies the Ma–Minda convex differential
equation $1 + z f''(z) / f'(z) = \varphi(w(z))$ on `Metric.ball (0 : ℂ) 1`. -/
theorem ode_quadConvexFromSchwarz {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (quadConvexFromSchwarz w)) z / deriv (quadConvexFromSchwarz w) z =
      quadMaMinda (w z) := by
  obtain ⟨_, hmul_ψ, _⟩ := dslope_quadMaMinda_comp_props hw
  obtain ⟨hG_deriv, _, hf_deriv⟩ := quadConvexFromSchwarz_core hw
  let G : ℂ → ℂ := radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t)
  have hdf_eq : Set.EqOn (deriv (quadConvexFromSchwarz w)) (fun ζ ↦ Complex.exp (G ζ))
      (Metric.ball 0 1) := fun ζ hζ ↦ (hf_deriv ζ hζ).deriv
  rw [hdf_eq hz, (hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    (hG_deriv z hz).cexp.deriv, ← mul_assoc, mul_comm z (Complex.exp (G z)), mul_assoc,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero (G z)), hmul_ψ z]; ring

/-- Every Schwarz map `w` produces a function `quadConvexFromSchwarz w` in
`Complex.IsMaMindaConvex quadMaMinda`. -/
theorem isMaMindaConvex_quadConvexFromSchwarz {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) :
    Complex.IsMaMindaConvex quadMaMinda (quadConvexFromSchwarz w) := by
  obtain ⟨_, _, hf_deriv⟩ := quadConvexFromSchwarz_core hw
  refine Complex.isMaMindaConvex_iff.mpr ⟨Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt, radialIntegral_zero _,
        by rw [(hf_deriv 0 (mem_ball_self one_pos)).deriv, radialIntegral_zero, Complex.exp_zero]⟩,
    fun z hz ↦ by rw [(hf_deriv z hz).deriv]; exact Complex.exp_ne_zero _,
    Complex.isSubordinate_iff.mpr ⟨w, hw, fun _ hz ↦ ode_quadConvexFromSchwarz hw hz⟩⟩

/-- Principal logarithmic derivative representation for `quadConvexFromSchwarz w` on
`Metric.ball (0 : ℂ) 1`: $\log f'(z) = \int_0^z \frac{\varphi(w(t)) - 1}{t}\,dt$. -/
theorem log_deriv_quadConvexFromSchwarz {w : ℂ → ℂ} (hw : Complex.IsSchwarzMap w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.log (deriv (quadConvexFromSchwarz w) z) =
      radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) z := by
  obtain ⟨_, hG_lt_pi, hf_deriv⟩ := quadConvexFromSchwarz_core hw
  have him_abs := (Complex.abs_im_le_norm _).trans_lt (hG_lt_pi z hz)
  rw [(hf_deriv z hz).deriv]
  exact Complex.log_exp (neg_lt_of_abs_lt him_abs) (lt_of_abs_lt him_abs).le

/-- **Integral representation theorem for $\mathcal{C}(\varphi)$.** Every function `f` in
`Complex.IsMaMindaConvex quadMaMinda` admits a Schwarz map `w` realizing the differential equation
$1 + z f''(z) / f'(z) = \varphi(w(z))$, the logarithmic derivative integral formula, and the
iterated radial integral representation $f(z) = \mathrm{quadConvexFromSchwarz}\ w\ z$ throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_isSchwarzMap_integral_repr_of_isMaMindaConvex {f : ℂ → ℂ}
    (hf : Complex.IsMaMindaConvex quadMaMinda f) :
    ∃ w : ℂ → ℂ, Complex.IsSchwarzMap w ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (w z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.log (deriv f z) = radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = quadConvexFromSchwarz w z := by
  have hfA := hf.isNormalizedAnalytic
  obtain ⟨w, hw, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  have hode : ∀ z ∈ Metric.ball 0 1, 1 + z * deriv (deriv f) z / deriv f z = quadMaMinda (w z) :=
    hsub
  obtain ⟨hψ_diff, hmul_ψ, _⟩ := dslope_quadMaMinda_comp_props hw
  obtain ⟨hG_deriv, _, _⟩ := quadConvexFromSchwarz_core hw
  let ψ : ℂ → ℂ := dslope (quadMaMinda ∘ w) 0
  let G : ℂ → ℂ := radialIntegral (fun t ↦ (quadMaMinda (w t) - 1) / t)
  have hf1_diff := hfA.differentiableOn.deriv isOpen_ball
  have hf2_diff := hf1_diff.deriv isOpen_ball
  have hz_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * (deriv (deriv f) z - ψ z * deriv f z) = 0 :=
    fun z hz ↦ by
      have hdiv : z * deriv (deriv f) z / deriv f z = quadMaMinda (w z) - 1 := by
        linear_combination hode z hz
      have hmul : z * deriv (deriv f) z = (quadMaMinda (w z) - 1) * deriv f z := by
        rw [← hdiv, div_mul_cancel₀ _ (hf.deriv_ne_zero hz)]
      linear_combination hmul - (hmul_ψ z : z * ψ z = quadMaMinda (w z) - 1) * deriv f z
  have hf2_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv f) z = ψ z * deriv f z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      let δ : ℂ → ℂ := fun ζ ↦ deriv (deriv f) ζ - ψ ζ * deriv f ζ
      have hδ : DifferentiableAt ℂ δ 0 := (hf2_diff.sub (hψ_diff.mul hf1_diff)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hd1 : HasDerivAt (fun ζ ↦ ζ * δ ζ) (δ 0) 0 :=
        ((hasDerivAt_id (0 : ℂ)).mul hδ.hasDerivAt).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun ζ ↦ ζ * δ ζ) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hz_rel)
      exact sub_eq_zero.mp (hd1.unique hd2)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (hz_rel z hz)).resolve_left hz0)
  let k : ℂ → ℂ := fun z ↦ deriv f z * Complex.exp (-G z)
  have hk_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    ((hf1_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hG_deriv z hz).neg.cexp).congr_deriv (by rw [hf2_eq z hz]; ring)
  have hdf_eq_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = Complex.exp (G z) := fun z hz ↦ by
    have hk_const : k z = k 0 := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun ζ hζ ↦ (hk_deriv ζ hζ).differentiableAt.differentiableWithinAt)
      (fun ζ hζ ↦ (hk_deriv ζ hζ).deriv) hz (mem_ball_self one_pos)
    have hk0 : k 0 = 1 := by simp [k, G, hfA.deriv_zero]
    rw [← one_mul (Complex.exp (G z)), ← hk0, ← hk_const]; dsimp [k]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hf_eq : Set.EqOn f (quadConvexFromSchwarz w) (Metric.ball 0 1) := fun z hz ↦ by
    rw [quadConvexFromSchwarz_apply, radialIntegral_eq_sub_of_hasDerivAt
      (fun ζ hζ ↦ (hG_deriv ζ hζ).cexp.continuousAt.continuousWithinAt)
      (fun ζ hζ ↦ hdf_eq_exp ζ hζ ▸
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt) hz,
      hfA.map_zero, sub_zero]
  refine ⟨w, hw, hode, fun z hz ↦ ?_, hf_eq⟩
  rw [(hf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    log_deriv_quadConvexFromSchwarz hw hz]

/-- The distinguished function `distinguishedQuadConvex` ($\widetilde{f}$) belongs to
`Complex.IsMaMindaConvex quadMaMinda`. -/
theorem isMaMindaConvex_distinguishedQuadConvex :
    Complex.IsMaMindaConvex quadMaMinda distinguishedQuadConvex :=
  distinguishedQuadConvex_def ▸ isMaMindaConvex_quadConvexFromSchwarz Complex.isSchwarzMap_id

/-- Principal logarithmic derivative representation for `distinguishedQuadConvex`:
$\log \widetilde{f}'(z) = \int_0^z \frac{\varphi(t) - 1}{t}\,dt$ on `Metric.ball (0 : ℂ) 1`. -/
theorem log_deriv_distinguishedQuadConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.log (deriv distinguishedQuadConvex z) =
      radialIntegral (fun t ↦ (quadMaMinda t - 1) / t) z :=
  distinguishedQuadConvex_def ▸ log_deriv_quadConvexFromSchwarz Complex.isSchwarzMap_id hz

/-- Every positive power map `z ↦ z ^ k` (`1 ≤ k`) belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_pow {k : ℕ} (hk : 1 ≤ k) : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ k) :=
  Complex.isSchwarzMap_of_mapsTo_closedBall (differentiableOn_id.pow k)
    (zero_pow (Nat.one_le_iff_ne_zero.mp hk)) fun z hz ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le

end Papers.arxiv_2604_10301
end
