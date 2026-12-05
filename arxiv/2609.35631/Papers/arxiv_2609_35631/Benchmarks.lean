module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_35631.VRAF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Dimensional Composite Monotone Inclusion Benchmark

Formalization in Lean with standard axioms of the non-degenerate two-dimensional composite
monotone inclusion benchmark from Appendix E.4 (Problem 3) of *Accelerated Algorithms for
Stochastic Monotone Inclusions with Fixed Queries* (`arXiv:2609.35631`), together with a joint
instantiation of the VRAF expected squared residual convergence bound on the infinite product
probability space of four-Rademacher seeds.

## Main declarations

- `Papers.arxiv_2609_35631.R2`, `Papers.arxiv_2609_35631.problem3Phi`,
  `Papers.arxiv_2609_35631.problem3F`, `Papers.arxiv_2609_35631.isMonotoneOperator_problem3F`,
  `Papers.arxiv_2609_35631.lipschitzWith_one_problem3F`
- `Papers.arxiv_2609_35631.problem3A`, `Papers.arxiv_2609_35631.softThreshold`,
  `Papers.arxiv_2609_35631.isSetMonotone_problem3A`,
  `Papers.arxiv_2609_35631.isMaximalMonotone_problem3A`,
  `Papers.arxiv_2609_35631.resolvent_problem3A`,
  `Papers.arxiv_2609_35631.problem3_zero_mem_zeroSet`,
  `Papers.arxiv_2609_35631.problem3_not_locally_strongly_monotone`,
  `Papers.arxiv_2609_35631.problem3A1`, `Papers.arxiv_2609_35631.problem3_residual_sq_eq`,
  `Papers.arxiv_2609_35631.problem3_residual_sq_explicit`
- `Papers.arxiv_2609_35631.Problem3Seed`, `Papers.arxiv_2609_35631.problem3SeedLaw`,
  `Papers.arxiv_2609_35631.rademacherSign`, `Papers.arxiv_2609_35631.problem3Oracle`,
  `Papers.arxiv_2609_35631.problem3Z0`,
  `Papers.arxiv_2609_35631.problem3_isMonotoneLipschitzInclusion`,
  `Papers.arxiv_2609_35631.problem3_isUnbiasedBoundedOracle`,
  `Papers.arxiv_2609_35631.problem3_isMeanSquareLipschitzNoise`,
  `Papers.arxiv_2609_35631.problem3_isVRAFSampleSeq`,
  `Papers.arxiv_2609_35631.problem3_vraf_convergence`

## Source correspondence

Anchored to `appendices/experiments_full.tex` (Appendix E.4,
Problem 3, lines 100–135):
- Smooth nonlinear map $F$ and $\phi(t) = t - \arctan t$ (lines 101–119): `problem3Phi`,
  `problem3F`, `isMonotoneOperator_problem3F`, `lipschitzWith_one_problem3F`.
- Nonsmooth subdifferential $A = \partial(\frac{1}{3}|z^{(1)}|)$, solution $z_\star = 0$, lack of
  local strong monotonicity, soft-thresholding resolvent, and residual formula (lines 101–134):
  `problem3A`, `softThreshold`, `isMaximalMonotone_problem3A`, `resolvent_problem3A`,
  `problem3_zero_mem_zeroSet`, `problem3_not_locally_strongly_monotone`,
  `problem3_residual_sq_eq`, `problem3_residual_sq_explicit`.
- Four-Rademacher stochastic oracle, constants $(L, L_\Delta, \overline{L}, \sigma, D)$, and VRAF
  convergence instantiation (lines 124–130): `Problem3Seed`, `problem3SeedLaw`, `problem3Oracle`,
  `problem3_isMonotoneLipschitzInclusion`, `problem3_isUnbiasedBoundedOracle`,
  `problem3_isMeanSquareLipschitzNoise`, `problem3_vraf_convergence`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Ambient Plane and Smooth Nonlinear Component -/

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma r2_inner_eq (x y : R2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma r2_norm_sq_eq (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma r2_sub_norm_sq_eq (x y : R2) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [r2_norm_sq_eq]; rfl

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Scalar nonlinearity $\phi(t) = t - \arctan t$. -/
noncomputable def problem3Phi (t : ℝ) : ℝ := t - Real.arctan t

/-- Definitional unfolding of `problem3Phi`. -/
theorem problem3Phi_def (t : ℝ) : problem3Phi t = t - Real.arctan t := by rfl

/-- Pointwise evaluation formula for `problem3Phi`. -/
@[simp]
theorem problem3Phi_apply (t : ℝ) : problem3Phi t = t - Real.arctan t := by rfl

/-- Value at the origin: $\phi(0) = 0$. -/
theorem problem3Phi_zero : problem3Phi 0 = 0 := by simp [problem3Phi_apply]

/-- Derivative of $\phi$: $\phi'(t) = 1 - (1 + t^2)^{-1}$. -/
theorem hasDerivAt_problem3Phi (t : ℝ) : HasDerivAt problem3Phi (1 - 1 / (1 + t ^ 2)) t :=
  (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)

/-- The scalar nonlinearity $\phi$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_problem3Phi : Monotone problem3Phi := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_problem3Phi t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_problem3Phi t).deriv, sub_nonneg, div_le_one (by positivity)]
  linarith [sq_nonneg t]

/-- The scalar nonlinearity $\phi$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_problem3Phi : LipschitzWith 1 problem3Phi := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_problem3Phi t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_problem3Phi t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have h0 : 0 ≤ 1 - 1 / (1 + t ^ 2) := by rw [sub_nonneg, div_le_one hpos]; linarith [sq_nonneg t]
  rw [abs_of_nonneg h0]
  linarith [div_pos one_pos hpos]

/-- Absolute Lipschitz inequality $|\phi(s) - \phi(t)| \le |s - t|$. -/
theorem abs_problem3Phi_sub_le (s t : ℝ) : |problem3Phi s - problem3Phi t| ≤ |s - t| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    lipschitzWith_one_problem3Phi.dist_le_mul s t

/-- Monotonicity product inequality $0 \le (s - t)(\phi(s) - \phi(t))$. -/
theorem mul_sub_problem3Phi_nonneg (s t : ℝ) : 0 ≤ (s - t) * (problem3Phi s - problem3Phi t) := by
  rcases le_total s t with hst | hts
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hst)
      (sub_nonpos.mpr (monotone_problem3Phi hst))
  · exact mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (monotone_problem3Phi hts))

/-- Smooth nonlinear operator $F(z) = \frac{1}{3}(1 + \phi(z_0) + 2 z_1,\, z_1 - 2 z_0)$ on
$\mathbb{R}^2$. -/
noncomputable def problem3F (z : R2) : R2 :=
  WithLp.toLp 2 ![(1 / 3 : ℝ) * (1 + problem3Phi (z 0) + 2 * z 1), (1 / 3 : ℝ) * (z 1 - 2 * z 0)]

/-- Definitional unfolding of `problem3F`. -/
theorem problem3F_def (z : R2) :
    problem3F z = WithLp.toLp 2
      ![(1 / 3 : ℝ) * (1 + problem3Phi (z 0) + 2 * z 1), (1 / 3 : ℝ) * (z 1 - 2 * z 0)] := by rfl

/-- First coordinate of `problem3F z`. -/
@[simp]
theorem problem3F_apply_zero (z : R2) :
    problem3F z 0 = (1 / 3 : ℝ) * (1 + problem3Phi (z 0) + 2 * z 1) := by rfl

/-- Second coordinate of `problem3F z`. -/
@[simp]
theorem problem3F_apply_one (z : R2) :
    problem3F z 1 = (1 / 3 : ℝ) * (z 1 - 2 * z 0) := by rfl

/-- The smooth component `problem3F` is a monotone operator on $\mathbb{R}^2$. -/
theorem isMonotoneOperator_problem3F : IsMonotoneOperator problem3F := by
  intro x y
  rw [r2_inner_eq]
  change 0 ≤ (problem3F x 0 - problem3F y 0) * (x 0 - y 0) +
      (problem3F x 1 - problem3F y 1) * (x 1 - y 1)
  simp only [problem3F_apply_zero, problem3F_apply_one]
  have halg : ((1 / 3 : ℝ) * (1 + problem3Phi (x 0) + 2 * x 1) -
        (1 / 3 : ℝ) * (1 + problem3Phi (y 0) + 2 * y 1)) * (x 0 - y 0) +
      ((1 / 3 : ℝ) * (x 1 - 2 * x 0) - (1 / 3 : ℝ) * (y 1 - 2 * y 0)) * (x 1 - y 1) =
      (1 / 3 : ℝ) * ((x 0 - y 0) * (problem3Phi (x 0) - problem3Phi (y 0)) + (x 1 - y 1) ^ 2) := by
    ring
  rw [halg]
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_sub_problem3Phi_nonneg (x 0) (y 0)) (sq_nonneg _))

/-- The smooth component `problem3F` is $1$-Lipschitz on $\mathbb{R}^2$. -/
theorem lipschitzWith_one_problem3F : LipschitzWith (1 : ℝ).toNNReal problem3F := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal 1 zero_le_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [r2_sub_norm_sq_eq, r2_sub_norm_sq_eq]
  simp only [problem3F_apply_zero, problem3F_apply_one]
  set dx : ℝ := x 0 - y 0
  set dy : ℝ := x 1 - y 1
  set u : ℝ := problem3Phi (x 0) - problem3Phi (y 0)
  have hu : |u| ≤ |dx| := abs_problem3Phi_sub_le (x 0) (y 0)
  have hu_sq : u ^ 2 ≤ dx ^ 2 := by
    rw [← sq_abs u, ← sq_abs dx]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h1 : u * dy ≤ |dx| * |dy| := by
    calc u * dy ≤ |u * dy| := le_abs_self _
      _ = |u| * |dy| := abs_mul u dy
      _ ≤ |dx| * |dy| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have h2 : -(dx * dy) ≤ |dx| * |dy| := by simpa only [abs_mul] using neg_le_abs (dx * dy)
  have hsq : 0 ≤ 4 * (|dx| - |dy|) ^ 2 := by positivity
  have hdx_sq : |dx| ^ 2 = dx ^ 2 := sq_abs dx
  have hdy_sq : |dy| ^ 2 = dy ^ 2 := sq_abs dy
  have hgoal : ((1 / 3 : ℝ) * (1 + problem3Phi (x 0) + 2 * x 1) -
        (1 / 3 : ℝ) * (1 + problem3Phi (y 0) + 2 * y 1)) ^ 2 +
      ((1 / 3 : ℝ) * (x 1 - 2 * x 0) - (1 / 3 : ℝ) * (y 1 - 2 * y 0)) ^ 2 =
      (1 / 9 : ℝ) * ((u + 2 * dy) ^ 2 + (dy - 2 * dx) ^ 2) := by
    dsimp only [dx, dy, u]; ring
  rw [hgoal]
  nlinarith

/-! ### 2. Nonsmooth Subdifferential Operator, Soft Thresholding, and Residuals -/

/-- Set-valued subdifferential operator $A = \partial(\frac{1}{3}|z_0|)$ on $\mathbb{R}^2$. -/
def problem3A (z : R2) : Set R2 :=
  {h | h 1 = 0 ∧ (0 < z 0 → h 0 = 1 / 3) ∧ (z 0 < 0 → h 0 = -(1 / 3)) ∧
    (z 0 = 0 → |h 0| ≤ 1 / 3)}

/-- Definitional unfolding of `problem3A`. -/
theorem problem3A_def (z : R2) :
    problem3A z = {h | h 1 = 0 ∧ (0 < z 0 → h 0 = 1 / 3) ∧ (z 0 < 0 → h 0 = -(1 / 3)) ∧
      (z 0 = 0 → |h 0| ≤ 1 / 3)} := by rfl

/-- Membership characterization for `problem3A`. -/
@[simp]
theorem mem_problem3A_iff {z h : R2} :
    h ∈ problem3A z ↔
      h 1 = 0 ∧ (0 < z 0 → h 0 = 1 / 3) ∧ (z 0 < 0 → h 0 = -(1 / 3)) ∧
        (z 0 = 0 → |h 0| ≤ 1 / 3) := by rfl

/-- Subgradient characterization: `problem3A z` is the convex subdifferential of
$z \mapsto \frac{1}{3}|z_0|$. -/
theorem mem_problem3A_iff_subgradient {z h : R2} :
    h ∈ problem3A z ↔ ∀ y : R2, (1 / 3 : ℝ) * |z 0| + ⟪h, y - z⟫_ℝ ≤ (1 / 3 : ℝ) * |y 0| := by
  constructor
  · intro hh y
    obtain ⟨h1, hpos, hneg, hzero⟩ := mem_problem3A_iff.mp hh
    rw [r2_inner_eq]
    change (1 / 3 : ℝ) * |z 0| + (h 0 * (y 0 - z 0) + h 1 * (y 1 - z 1)) ≤ (1 / 3 : ℝ) * |y 0|
    rw [h1, zero_mul, add_zero]
    rcases lt_trichotomy (z 0) 0 with hz | hz | hz
    · rw [hneg hz, abs_of_neg hz]; linarith [neg_le_abs (y 0)]
    · rw [hz, abs_zero, mul_zero, zero_add, sub_zero]
      have hbd : h 0 * y 0 ≤ |h 0| * |y 0| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [hzero hz, abs_nonneg (y 0)]
    · rw [hpos hz, abs_of_pos hz]; linarith [le_abs_self (y 0)]
  · intro hsub
    have htest : ∀ a b : ℝ,
        (1 / 3 : ℝ) * |z 0| + (h 0 * (a - z 0) + h 1 * (b - z 1)) ≤ (1 / 3 : ℝ) * |a| := by
      intro a b
      have h := hsub (WithLp.toLp 2 ![a, b])
      rw [r2_inner_eq] at h
      simpa only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h
    have h1 : h 1 = 0 := by linarith [htest (z 0) (z 1 + 1), htest (z 0) (z 1 - 1)]
    refine mem_problem3A_iff.mpr ⟨h1, fun hz ↦ ?_, fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hlo := htest 0 (z 1); have hhi := htest (2 * z 0) (z 1)
      rw [abs_of_pos hz, abs_zero] at hlo
      rw [abs_of_pos hz, abs_of_pos (by linarith)] at hhi; nlinarith
    · have hlo := htest 0 (z 1); have hhi := htest (2 * z 0) (z 1)
      rw [abs_of_neg hz, abs_zero] at hlo
      rw [abs_of_neg hz, abs_of_neg (by linarith)] at hhi; nlinarith
    · have hp := htest 1 (z 1); have hm := htest (-1) (z 1)
      rw [hz, abs_zero] at hp hm; norm_num at hp hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Scalar soft-thresholding map $x \mapsto \mathrm{sign}(x)\max\{|x| - \tau, 0\}$. -/
noncomputable def softThreshold (τ x : ℝ) : ℝ :=
  if τ < x then x - τ else if x < -τ then x + τ else 0

/-- Definitional unfolding of `softThreshold`. -/
theorem softThreshold_def (τ x : ℝ) :
    softThreshold τ x = if τ < x then x - τ else if x < -τ then x + τ else 0 := by rfl

/-- Pointwise evaluation formula for `softThreshold`. -/
@[simp]
theorem softThreshold_apply (τ x : ℝ) :
    softThreshold τ x = if τ < x then x - τ else if x < -τ then x + τ else 0 := by rfl

private lemma sub_softThreshold_mem_problem3A {α : ℝ} (hα : 0 < α) (y : R2) :
    let x : R2 := WithLp.toLp 2 ![softThreshold (α / 3) (y 0), y 1]
    α⁻¹ • (y - x) ∈ problem3A x := by
  intro x
  refine mem_problem3A_iff.mpr ⟨?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · change α⁻¹ * (y 1 - y 1) = 0; ring
  · change α⁻¹ * (y 0 - softThreshold (α / 3) (y 0)) = 1 / 3
    change 0 < softThreshold (α / 3) (y 0) at hx
    rw [softThreshold_apply] at hx ⊢; split_ifs at hx ⊢
    · field_simp [hα.ne']; ring
    · linarith
    · linarith
  · change α⁻¹ * (y 0 - softThreshold (α / 3) (y 0)) = -(1 / 3)
    change softThreshold (α / 3) (y 0) < 0 at hx
    rw [softThreshold_apply] at hx ⊢; split_ifs at hx ⊢
    · linarith
    · field_simp [hα.ne']; ring
    · linarith
  · change |α⁻¹ * (y 0 - softThreshold (α / 3) (y 0))| ≤ 1 / 3
    change softThreshold (α / 3) (y 0) = 0 at hx
    rw [hx, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hα)]
    rw [softThreshold_apply] at hx
    have hnot1 : ¬ α / 3 < y 0 := fun h1 ↦ by simp only [h1, ↓reduceIte] at hx; linarith
    have hnot2 : ¬ y 0 < -(α / 3) := fun h2 ↦ by simp only [hnot1, h2, ↓reduceIte] at hx; linarith
    calc α⁻¹ * |y 0| ≤ α⁻¹ * (α / 3) :=
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (inv_pos.mpr hα).le
      _ = 1 / 3 := by field_simp [hα.ne']

/-- The nonsmooth component `problem3A` is a monotone set-valued operator on $\mathbb{R}^2$. -/
theorem isSetMonotone_problem3A : MonotoneOperator.IsSetMonotone problem3A := by
  intro x y u v hu hv
  have h1 := (mem_problem3A_iff_subgradient.mp hu) y
  have h2 := (mem_problem3A_iff_subgradient.mp hv) x
  have hsub : ⟪x - y, u - v⟫_ℝ = -(⟪u, y - x⟫_ℝ + ⟪v, x - y⟫_ℝ) := by
    rw [inner_sub_right, real_inner_comm u (x - y), real_inner_comm v (x - y),
      show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- The nonsmooth component `problem3A` is maximally monotone on $\mathbb{R}^2$. -/
theorem isMaximalMonotone_problem3A : MonotoneOperator.IsMaximalMonotone problem3A := by
  refine isSetMonotone_problem3A.isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨WithLp.toLp 2 ![softThreshold (1 / 3) (y 0), y 1], ?_⟩
  simpa only [inv_one, one_smul] using sub_softThreshold_mem_problem3A one_pos y

/-- Closed-form resolvent of `problem3A`: soft-thresholding on the first coordinate and the
identity on the second coordinate. -/
theorem resolvent_problem3A {α : ℝ} (hα : 0 < α) (z : R2) :
    MonotoneOperator.resolvent problem3A α z =
      WithLp.toLp 2 ![softThreshold (α / 3) (z 0), z 1] :=
  ((isMaximalMonotone_problem3A.eq_resolvent_iff_mem hα).mpr
    (sub_softThreshold_mem_problem3A hα z)).symm

/-- The origin $0 \in \mathbb{R}^2$ solves the composite inclusion $0 \in (F + A)(0)$. -/
theorem problem3_zero_mem_zeroSet :
    (0 : R2) ∈ MonotoneOperator.zeroSet (inclusionOp problem3F problem3A) := by
  rw [mem_zeroSet_inclusionOp_iff]
  refine ⟨WithLp.toLp 2 ![-(1 / 3 : ℝ), 0],
    mem_problem3A_iff.mpr ⟨rfl, by simp, by simp, fun _ ↦ by norm_num⟩, ?_⟩
  refine r2_ext ?_ ?_
  · change problem3F 0 0 + -(1 / 3 : ℝ) = 0; simp [problem3F_apply_zero]
  · change problem3F 0 1 + 0 = 0; simp [problem3F_apply_one]

/-- Failure of local strong monotonicity around $0$: along $z_t = (t, 0)$ with $t > 0$, the common
selection $(1/3, 0) \in A(t, 0) \cap A(0, 0)$ yields inner product $t \phi(t) / 3 = o(t^2)$ as
$t \to 0^+$, so no $\mu > 0$ and $\delta > 0$ witness local $\mu$-strong monotonicity at $0$. -/
theorem problem3_not_locally_strongly_monotone :
    (∀ t : ℝ, 0 < t →
      WithLp.toLp 2 ![(1 / 3 : ℝ), 0] ∈ problem3A (WithLp.toLp 2 ![t, 0]) ∩ problem3A 0 ∧
        ⟪(problem3F (WithLp.toLp 2 ![t, 0]) + WithLp.toLp 2 ![(1 / 3 : ℝ), 0]) -
            (problem3F 0 + WithLp.toLp 2 ![(1 / 3 : ℝ), 0]),
          WithLp.toLp 2 ![t, 0] - 0⟫_ℝ = t * problem3Phi t / 3) ∧
      Tendsto (fun t : ℝ ↦ (t * problem3Phi t / 3) / t ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ μ : ℝ, 0 < μ → ∀ δ : ℝ, 0 < δ →
        ∃ z u v : R2, ‖z‖ < δ ∧ u ∈ inclusionOp problem3F problem3A z ∧
          v ∈ inclusionOp problem3F problem3A 0 ∧ ⟪u - v, z - 0⟫_ℝ < μ * ‖z - 0‖ ^ 2 := by
  have hsel : ∀ t : ℝ, 0 < t →
      WithLp.toLp 2 ![(1 / 3 : ℝ), 0] ∈ problem3A (WithLp.toLp 2 ![t, 0]) ∩ problem3A 0 ∧
        ⟪(problem3F (WithLp.toLp 2 ![t, 0]) + WithLp.toLp 2 ![(1 / 3 : ℝ), 0]) -
            (problem3F 0 + WithLp.toLp 2 ![(1 / 3 : ℝ), 0]),
          WithLp.toLp 2 ![t, 0] - 0⟫_ℝ = t * problem3Phi t / 3 := by
    intro t ht
    refine ⟨⟨mem_problem3A_iff.mpr ⟨rfl, fun _ ↦ rfl, fun h ↦ by change t < 0 at h; linarith,
        fun h ↦ by change t = 0 at h; linarith⟩,
      mem_problem3A_iff.mpr ⟨rfl, by simp, by simp, fun _ ↦ by norm_num⟩⟩, ?_⟩
    rw [r2_inner_eq]
    change ((problem3F (WithLp.toLp 2 ![t, 0]) 0 + 1 / 3) - (problem3F 0 0 + 1 / 3)) * (t - 0) +
        ((problem3F (WithLp.toLp 2 ![t, 0]) 1 + 0) - (problem3F 0 1 + 0)) * (0 - 0) = _
    simp only [problem3F_apply_zero, problem3F_apply_one, PiLp.zero_apply, problem3Phi_zero]
    change ((1 / 3 : ℝ) * (1 + problem3Phi t + 2 * 0) + 1 / 3 -
        ((1 / 3 : ℝ) * (1 + 0 + 2 * 0) + 1 / 3)) * (t - 0) + _ = _
    ring
  have htend : Tendsto (fun t : ℝ ↦ (t * problem3Phi t / 3) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hderiv0 : HasDerivAt problem3Phi 0 0 := by simpa using hasDerivAt_problem3Phi 0
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (problem3Phi t - problem3Phi 0)) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left (nhdsWithin_mono 0 hsub)
      simpa only [smul_eq_mul, zero_add] using h
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 3 : ℝ) * (t⁻¹ * (problem3Phi t - problem3Phi 0)))
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using hslope.const_mul (1 / 3 : ℝ)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [problem3Phi_zero, sub_zero]; field_simp [(ne_of_gt ht)]
  refine ⟨hsel, htend, fun μ hμ δ hδ ↦ ?_⟩
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t * problem3Phi t / 3) / t ^ 2 < μ :=
    htend.eventually (Iio_mem_nhds hμ)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  obtain ⟨t, ht_pos, ht_lt, ht_δ⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) (hev1.and hev2)).exists
  set z : R2 := WithLp.toLp 2 ![t, 0]
  set h : R2 := WithLp.toLp 2 ![(1 / 3 : ℝ), 0]
  obtain ⟨⟨hhz, hh0⟩, hinner⟩ := hsel t ht_pos
  have hz_sq : ‖z - 0‖ ^ 2 = t ^ 2 := by
    rw [sub_zero, r2_norm_sq_eq]; change t ^ 2 + 0 ^ 2 = t ^ 2; ring
  have hz_norm : ‖z‖ < δ := by
    have hsq : ‖z‖ ^ 2 = t ^ 2 := by simpa only [sub_zero] using hz_sq
    nlinarith [norm_nonneg z, ht_pos]
  refine ⟨z, problem3F z + h, problem3F 0 + h, hz_norm,
    mem_inclusionOp_iff.mpr ⟨h, hhz, rfl⟩, mem_inclusionOp_iff.mpr ⟨h, hh0, rfl⟩, ?_⟩
  rw [hinner, hz_sq]
  exact (div_lt_iff₀ (sq_pos_of_pos ht_pos)).mp ht_lt

/-- First-coordinate subdifferential slice $\frac{1}{3}\partial|t| \subseteq \mathbb{R}$. -/
noncomputable def problem3A1 (t : ℝ) : Set ℝ :=
  if 0 < t then {1 / 3} else if t < 0 then {-(1 / 3)} else Set.Icc (-(1 / 3)) (1 / 3)

/-- Definitional unfolding of `problem3A1`. -/
theorem problem3A1_def (t : ℝ) :
    problem3A1 t =
      if 0 < t then {1 / 3} else if t < 0 then {-(1 / 3)} else Set.Icc (-(1 / 3)) (1 / 3) := by rfl

/-- Membership characterization of `problem3A1`. -/
@[simp]
theorem mem_problem3A1_iff {t s : ℝ} :
    s ∈ problem3A1 t ↔
      (0 < t → s = 1 / 3) ∧ (t < 0 → s = -(1 / 3)) ∧ (t = 0 → |s| ≤ 1 / 3) := by
  rw [problem3A1_def]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt ht)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht h), mem_singleton_iff]
    exact ⟨fun hs ↦ ⟨fun h ↦ by linarith, fun _ ↦ hs, fun h ↦ by linarith⟩, fun h ↦ h.2.1 ht⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), mem_Icc]
    exact ⟨fun hs ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ abs_le.mpr hs⟩,
      fun h ↦ abs_le.mp (h.2.2 rfl)⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), mem_singleton_iff]
    exact ⟨fun hs ↦ ⟨fun _ ↦ hs, fun h ↦ by linarith, fun h ↦ by linarith⟩, fun h ↦ h.1 ht⟩

private lemma problem3_best_slice (z : R2) :
    ∃ s ∈ problem3A1 (z 0),
      Metric.infDist (-(problem3F z 0)) (problem3A1 (z 0)) = |problem3F z 0 + s| ∧
      problem3F z 0 + s =
        (if 0 < z 0 then problem3F z 0 + 1 / 3
          else if z 0 < 0 then problem3F z 0 - 1 / 3
          else softThreshold (1 / 3) (problem3F z 0)) ∧
      ∀ s' ∈ problem3A1 (z 0), |problem3F z 0 + s| ≤ |problem3F z 0 + s'| := by
  suffices h : ∃ s ∈ problem3A1 (z 0),
      problem3F z 0 + s =
        (if 0 < z 0 then problem3F z 0 + 1 / 3
          else if z 0 < 0 then problem3F z 0 - 1 / 3
          else softThreshold (1 / 3) (problem3F z 0)) ∧
      ∀ s' ∈ problem3A1 (z 0), |problem3F z 0 + s| ≤ |problem3F z 0 + s'| by
    obtain ⟨s, hs_mem, hs_eq, hs_min⟩ := h
    refine ⟨s, hs_mem, le_antisymm ?_ ?_, hs_eq, hs_min⟩
    · have hle := Metric.infDist_le_dist_of_mem (x := -(problem3F z 0)) hs_mem
      rwa [Real.dist_eq, show -(problem3F z 0) - s = -(problem3F z 0 + s) by ring, abs_neg] at hle
    · refine (Metric.le_infDist ⟨s, hs_mem⟩).mpr fun s' hs' ↦ ?_
      rw [Real.dist_eq, show -(problem3F z 0) - s' = -(problem3F z 0 + s') by ring, abs_neg]
      exact hs_min s' hs'
  rcases lt_trichotomy (z 0) 0 with hz | hz | hz
  · refine ⟨-(1 / 3 : ℝ), mem_problem3A1_iff.mpr
      ⟨fun h ↦ by linarith, fun _ ↦ rfl, fun h ↦ by linarith⟩,
      by simp only [not_lt_of_gt hz, hz, ↓reduceIte]; ring,
      fun s' hs' ↦ by rw [(mem_problem3A1_iff.mp hs').2.1 hz]⟩
  · set a : ℝ := problem3F z 0
    have hite : ¬ 0 < z 0 ∧ ¬ z 0 < 0 := ⟨by linarith, by linarith⟩
    by_cases ha1 : (1 / 3 : ℝ) < a
    · refine ⟨-(1 / 3 : ℝ), mem_problem3A1_iff.mpr
        ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ by norm_num⟩,
        by simp only [hite.1, hite.2, softThreshold_apply, ha1, ↓reduceIte]; ring, fun s' hs' ↦ ?_⟩
      have hle := abs_le.mp ((mem_problem3A1_iff.mp hs').2.2 hz)
      rw [abs_of_pos (by linarith : 0 < a + -(1 / 3 : ℝ)), abs_of_pos (by linarith : 0 < a + s')]
      linarith
    · by_cases ha2 : a < -(1 / 3 : ℝ)
      · refine ⟨1 / 3, mem_problem3A1_iff.mpr
          ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ by norm_num⟩,
          by simp only [hite.1, hite.2, softThreshold_apply, ha1, ha2, ↓reduceIte], fun s' hs' ↦ ?_⟩
        have hle := abs_le.mp ((mem_problem3A1_iff.mp hs').2.2 hz)
        rw [abs_of_neg (by linarith : a + 1 / 3 < 0), abs_of_neg (by linarith : a + s' < 0)]
        linarith
      · refine ⟨-a, mem_problem3A1_iff.mpr ⟨fun h ↦ by linarith, fun h ↦ by linarith,
          fun _ ↦ by rw [abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩,
          by simp only [hite.1, hite.2, softThreshold_apply, ha1, ha2, ↓reduceIte, add_neg_cancel],
          fun s' _ ↦ by rw [add_neg_cancel, abs_zero]; exact abs_nonneg _⟩
  · refine ⟨1 / 3, mem_problem3A1_iff.mpr ⟨fun _ ↦ rfl, fun h ↦ by linarith, fun h ↦ by linarith⟩,
      by simp only [hz, ↓reduceIte], fun s' hs' ↦ by rw [(mem_problem3A1_iff.mp hs').1 hz]⟩

/-- Exact squared residual decomposition:
$\mathcal{R}(z)^2 = \mathrm{dist}(-F_0(z), \frac{1}{3}\partial|z_0|)^2 + F_1(z)^2$. -/
theorem problem3_residual_sq_eq (z : R2) :
    residual problem3F problem3A z ^ 2 =
      Metric.infDist (-(problem3F z 0)) (problem3A1 (z 0)) ^ 2 + problem3F z 1 ^ 2 := by
  obtain ⟨s, hs_mem, h1d, _, hs_min⟩ := problem3_best_slice z
  set h : R2 := WithLp.toLp 2 ![s, 0]
  have hh_mem : h ∈ problem3A z := by
    obtain ⟨hp, hn, hz⟩ := mem_problem3A1_iff.mp hs_mem
    exact mem_problem3A_iff.mpr ⟨rfl, hp, hn, hz⟩
  have hnorm_h : ‖problem3F z + h‖ ^ 2 = (problem3F z 0 + s) ^ 2 + problem3F z 1 ^ 2 := by
    rw [r2_norm_sq_eq]; change (problem3F z 0 + s) ^ 2 + (problem3F z 1 + 0) ^ 2 = _; ring
  have hres_eq : residual problem3F problem3A z = ‖problem3F z + h‖ := by
    refine le_antisymm (residual_le_norm_add_of_mem hh_mem) ?_
    rw [residual_def]
    refine (Metric.le_infDist ⟨problem3F z + h, mem_inclusionOp_iff.mpr ⟨h, hh_mem, rfl⟩⟩).mpr ?_
    rintro w hw
    obtain ⟨h', hh', rfl⟩ := mem_inclusionOp_iff.mp hw
    rw [dist_zero_left]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm_h, r2_norm_sq_eq]
    obtain ⟨h'1, hp, hn, hz⟩ := mem_problem3A_iff.mp hh'
    have hsq_le : (problem3F z 0 + s) ^ 2 ≤ (problem3F z 0 + h' 0) ^ 2 := by
      rw [← sq_abs (problem3F z 0 + s), ← sq_abs (problem3F z 0 + h' 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs_min (h' 0) (mem_problem3A1_iff.mpr ⟨hp, hn, hz⟩)) 2
    change (problem3F z 0 + s) ^ 2 + problem3F z 1 ^ 2 ≤
      (problem3F z 0 + h' 0) ^ 2 + (problem3F z 1 + h' 1) ^ 2
    rw [h'1, add_zero]; linarith
  rw [hres_eq, hnorm_h, h1d, sq_abs]

/-- Explicit piecewise closed form of the squared inclusion residual. -/
theorem problem3_residual_sq_explicit (z : R2) :
    residual problem3F problem3A z ^ 2 =
      (if 0 < z 0 then problem3F z 0 + 1 / 3
        else if z 0 < 0 then problem3F z 0 - 1 / 3
        else softThreshold (1 / 3) (problem3F z 0)) ^ 2 + problem3F z 1 ^ 2 := by
  obtain ⟨s, _, h1d, hs_eq, _⟩ := problem3_best_slice z
  rw [problem3_residual_sq_eq, h1d, sq_abs, hs_eq]

/-! ### 3. Four-Rademacher Stochastic Oracle and Problem Verification -/

/-- Four-bit seed space carrying four independent Rademacher variables. -/
abbrev Problem3Seed := Fin 4 → Bool

/-- Uniform probability measure on the 16-element seed space `Problem3Seed`. -/
noncomputable def problem3SeedLaw : Measure Problem3Seed := (1 / 16 : ENNReal) • Measure.count

/-- Definitional unfolding of `problem3SeedLaw`. -/
theorem problem3SeedLaw_def :
    problem3SeedLaw = (1 / 16 : ENNReal) • Measure.count := by rfl

/-- `problem3SeedLaw` is a probability measure. -/
instance instIsProbabilityMeasureProblem3SeedLaw : IsProbabilityMeasure problem3SeedLaw := by
  refine ⟨?_⟩
  rw [problem3SeedLaw_def, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hcard : (Fintype.card Problem3Seed : ENNReal) = 16 := by
    norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [ENat.toENNReal_coe, hcard, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Rademacher sign map `true ↦ 1`, `false ↦ -1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `rademacherSign`. -/
theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

/-- Value of `rademacherSign` at `true`. -/
@[simp]
theorem rademacherSign_true : rademacherSign true = 1 := by rfl

/-- Value of `rademacherSign` at `false`. -/
@[simp]
theorem rademacherSign_false : rademacherSign false = -1 := by rfl

private lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num

private lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Four-Rademacher stochastic oracle
$F_\xi(z) = F(z) + 0.1(\rho_0 \tanh z_0,\, \rho_1 \tanh z_1) + 0.35(\rho_2,\, \rho_3)$. -/
noncomputable def problem3Oracle (ξ : Problem3Seed) (z : R2) : R2 :=
  problem3F z + WithLp.toLp 2
    ![(1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
        (7 / 20 : ℝ) * rademacherSign (ξ 2),
      (1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
        (7 / 20 : ℝ) * rademacherSign (ξ 3)]

/-- Definitional unfolding of `problem3Oracle`. -/
theorem problem3Oracle_def (ξ : Problem3Seed) (z : R2) :
    problem3Oracle ξ z = problem3F z + WithLp.toLp 2
      ![(1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
          (7 / 20 : ℝ) * rademacherSign (ξ 2),
        (1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
          (7 / 20 : ℝ) * rademacherSign (ξ 3)] := by rfl

/-- Pointwise evaluation formula for `problem3Oracle`. -/
@[simp]
theorem problem3Oracle_apply (ξ : Problem3Seed) (z : R2) :
    problem3Oracle ξ z = problem3F z + WithLp.toLp 2
      ![(1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
          (7 / 20 : ℝ) * rademacherSign (ξ 2),
        (1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
          (7 / 20 : ℝ) * rademacherSign (ξ 3)] := by rfl

/-- Initial iterate $z_0 = (2, -2) \in \mathbb{R}^2$. -/
def problem3Z0 : R2 := WithLp.toLp 2 ![2, -2]

/-- Definitional unfolding of `problem3Z0`. -/
theorem problem3Z0_def : problem3Z0 = WithLp.toLp 2 ![2, -2] := by rfl

/-- First coordinate of `problem3Z0`. -/
@[simp]
theorem problem3Z0_apply_zero : problem3Z0 0 = 2 := by rfl

/-- Second coordinate of `problem3Z0`. -/
@[simp]
theorem problem3Z0_apply_one : problem3Z0 1 = -2 := by rfl

private lemma integral_problem3SeedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Problem3Seed → E) :
    ∫ ξ, f ξ ∂problem3SeedLaw = (1 / 16 : ℝ) • ∑ ξ : Problem3Seed, f ξ := by
  rw [problem3SeedLaw_def, integral_smul_measure, integral_count]; congr 1; simp

private def seedEquivBool4 : (Bool × Bool × Bool × Bool) ≃ Problem3Seed where
  toFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
  invFun ξ := (ξ 0, ξ 1, ξ 2, ξ 3)
  left_inv p := by rcases p with ⟨b0, b1, b2, b3⟩; rfl
  right_inv ξ := by funext i; fin_cases i <;> rfl

private lemma sum_problem3Seed (g : Bool → Bool → Bool → Bool → ℝ) :
    ∑ ξ : Problem3Seed, g (ξ 0) (ξ 1) (ξ 2) (ξ 3) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, g b0 b1 b2 b3 := by
  rw [← Equiv.sum_comp seedEquivBool4]
  simp only [seedEquivBool4, Equiv.coe_fn_mk, Fintype.sum_prod_type]

private lemma stronglyMeasurable_of_problem3Seed (f : Problem3Seed → R2) :
    StronglyMeasurable f := by
  let _ : MeasurableSpace R2 := borel R2
  have _ : BorelSpace R2 := ⟨rfl⟩
  exact Measurable.of_discrete.stronglyMeasurable

private lemma oracleNoise_problem3_eq (ξ : Problem3Seed) (z : R2) :
    oracleNoise problem3F problem3Oracle ξ z = WithLp.toLp 2
      ![(1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
          (7 / 20 : ℝ) * rademacherSign (ξ 2),
        (1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
          (7 / 20 : ℝ) * rademacherSign (ξ 3)] := by
  rw [oracleNoise_apply, problem3Oracle_apply, add_sub_cancel_left]

private lemma abs_noise_coord_le (b1 b2 : Bool) (t : ℝ) :
    |(1 / 10 : ℝ) * rademacherSign b1 * Real.tanh t + (7 / 20 : ℝ) * rademacherSign b2| ≤
      9 / 20 := by
  have hb1 : |rademacherSign b1| = 1 := by cases b1 <;> norm_num
  have hb2 : |rademacherSign b2| = 1 := by cases b2 <;> norm_num
  have ht : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  calc |(1 / 10 : ℝ) * rademacherSign b1 * Real.tanh t + (7 / 20 : ℝ) * rademacherSign b2|
      ≤ |(1 / 10 : ℝ) * rademacherSign b1 * Real.tanh t| + |(7 / 20 : ℝ) * rademacherSign b2| :=
        abs_add_le _ _
    _ = (1 / 10 : ℝ) * |rademacherSign b1| * |Real.tanh t| +
          (7 / 20 : ℝ) * |rademacherSign b2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
          abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20)]
    _ ≤ (1 / 10 : ℝ) * 1 * 1 + (7 / 20 : ℝ) * 1 := by rw [hb1, hb2]; linarith
    _ = 9 / 20 := by norm_num

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (Real.hasDerivAt_tanh t).differentiableAt) fun t ↦ ?_
    rw [(Real.hasDerivAt_tanh t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
      Real.norm_eq_abs]
    have hcosh : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hpos : 0 < Real.cosh t ^ 2 := by positivity
    rw [abs_of_pos (div_pos one_pos hpos), div_le_one hpos]; nlinarith
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul x y

private lemma noise_coord_diff_sq_le (b1 b2 : Bool) (a b : ℝ) :
    ((1 / 10 : ℝ) * rademacherSign b1 * Real.tanh a + (7 / 20 : ℝ) * rademacherSign b2 -
        ((1 / 10 : ℝ) * rademacherSign b1 * Real.tanh b + (7 / 20 : ℝ) * rademacherSign b2)) ^ 2 ≤
      (1 / 10 : ℝ) ^ 2 * (a - b) ^ 2 := by
  have hsq : rademacherSign b1 ^ 2 = 1 := rademacherSign_sq b1
  have halg : ((1 / 10 : ℝ) * rademacherSign b1 * Real.tanh a + (7 / 20 : ℝ) * rademacherSign b2 -
        ((1 / 10 : ℝ) * rademacherSign b1 * Real.tanh b + (7 / 20 : ℝ) * rademacherSign b2)) ^ 2 =
      (1 / 10 : ℝ) ^ 2 * (Real.tanh a - Real.tanh b) ^ 2 := by
    calc _ = (1 / 10 : ℝ) ^ 2 * rademacherSign b1 ^ 2 * (Real.tanh a - Real.tanh b) ^ 2 := by ring
      _ = _ := by rw [hsq, mul_one]
  rw [halg]
  have ht : (Real.tanh a - Real.tanh b) ^ 2 ≤ (a - b) ^ 2 := by
    rw [← sq_abs (Real.tanh a - Real.tanh b), ← sq_abs (a - b)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_sub_le a b) 2
  nlinarith

/-- Verification of the monotone $L$-Lipschitz inclusion assumptions with $L = 1$, $z_\star = 0$,
and $D = 2\sqrt{2}$. -/
theorem problem3_isMonotoneLipschitzInclusion :
    IsMonotoneLipschitzInclusion problem3F problem3A problem3Z0 0 1 (2 * Real.sqrt 2) := by
  refine ⟨by norm_num, by positivity, isMonotoneOperator_problem3F, lipschitzWith_one_problem3F,
    isMaximalMonotone_problem3A, problem3_zero_mem_zeroSet, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [sub_zero, r2_norm_sq_eq, problem3Z0_apply_zero, problem3Z0_apply_one]
  norm_num [mul_pow]

/-- Verification that the four-Rademacher oracle is unbiased with second-moment bound
$\sigma = \sqrt{53 / 200}$ ($\sigma^2 = 0.265$). -/
theorem problem3_isUnbiasedBoundedOracle :
    IsUnbiasedBoundedOracle problem3SeedLaw problem3F problem3Oracle (Real.sqrt (53 / 200)) := by
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · refine stronglyMeasurable_uncurry_on_separable_of_continuous_right (fun ξ ↦ ?_)
      fun z ↦ stronglyMeasurable_of_problem3Seed (fun ξ ↦ problem3Oracle ξ z)
    refine lipschitzWith_one_problem3F.continuous.add
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact (continuous_const.mul (Real.continuous_tanh.comp (PiLp.continuous_apply 2 _ 0))).add
        continuous_const
    · exact (continuous_const.mul (Real.continuous_tanh.comp (PiLp.continuous_apply 2 _ 1))).add
        continuous_const
  · intro z
    refine MemLp.of_bound
      (stronglyMeasurable_of_problem3Seed _).aestronglyMeasurable 1 (ae_of_all _ fun ξ ↦ ?_)
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [oracleNoise_problem3_eq, r2_norm_sq_eq]
    have hb0 := abs_noise_coord_le (ξ 0) (ξ 2) (z 0)
    have hb1 := abs_noise_coord_le (ξ 1) (ξ 3) (z 1)
    change ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
        (7 / 20 : ℝ) * rademacherSign (ξ 2)) ^ 2 +
      ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
        (7 / 20 : ℝ) * rademacherSign (ξ 3)) ^ 2 ≤ 1 ^ 2
    rw [← sq_abs ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) + _),
      ← sq_abs ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) + _)]
    nlinarith [abs_nonneg ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
      (7 / 20 : ℝ) * rademacherSign (ξ 2)),
      abs_nonneg ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
      (7 / 20 : ℝ) * rademacherSign (ξ 3))]
  · intro z
    rw [integral_problem3SeedLaw]
    let hflip : Equiv.Perm Problem3Seed :=
      { toFun := fun ξ i ↦ !(ξ i), invFun := fun ξ i ↦ !(ξ i),
        left_inv := fun ξ ↦ by funext i; simp, right_inv := fun ξ ↦ by funext i; simp }
    have hneg : ∀ ξ : Problem3Seed,
        oracleNoise problem3F problem3Oracle (hflip ξ) z =
          -oracleNoise problem3F problem3Oracle ξ z := fun ξ ↦ by
      apply r2_ext <;> rw [oracleNoise_problem3_eq, oracleNoise_problem3_eq]
      · change (1 / 10 : ℝ) * rademacherSign (!(ξ 0)) * Real.tanh (z 0) +
            (7 / 20 : ℝ) * rademacherSign (!(ξ 2)) =
          -((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
            (7 / 20 : ℝ) * rademacherSign (ξ 2))
        rw [rademacherSign_not, rademacherSign_not]; ring
      · change (1 / 10 : ℝ) * rademacherSign (!(ξ 1)) * Real.tanh (z 1) +
            (7 / 20 : ℝ) * rademacherSign (!(ξ 3)) =
          -((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
            (7 / 20 : ℝ) * rademacherSign (ξ 3))
        rw [rademacherSign_not, rademacherSign_not]; ring
    have h1 : ∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z =
        -(∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z) := by
      calc ∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z
          = ∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle (hflip ξ) z :=
            (Equiv.sum_comp hflip _).symm
        _ = ∑ ξ : Problem3Seed, -oracleNoise problem3F problem3Oracle ξ z :=
            Finset.sum_congr rfl fun ξ _ ↦ hneg ξ
        _ = -(∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z) :=
            Finset.sum_neg_distrib _
    have h2 : (2 : ℝ) • ∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z = 0 := by
      rw [two_smul]
      calc _ = ∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z +
            -(∑ ξ : Problem3Seed, oracleNoise problem3F problem3Oracle ξ z) := by
            conv_rhs => rw [← h1]
        _ = 0 := add_neg_cancel _
    rw [(smul_eq_zero.mp h2).resolve_left (by norm_num), smul_zero]
  · intro z
    rw [integral_problem3SeedLaw, smul_eq_mul, Real.sq_sqrt (by norm_num)]
    have hexp : ∀ ξ : Problem3Seed, ‖oracleNoise problem3F problem3Oracle ξ z‖ ^ 2 =
        ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (z 0) +
          (7 / 20 : ℝ) * rademacherSign (ξ 2)) ^ 2 +
        ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (z 1) +
          (7 / 20 : ℝ) * rademacherSign (ξ 3)) ^ 2 := fun ξ ↦ by
      rw [oracleNoise_problem3_eq, r2_norm_sq_eq]; rfl
    simp_rw [hexp]
    rw [sum_problem3Seed (fun b0 b1 b2 b3 ↦
      ((1 / 10 : ℝ) * rademacherSign b0 * Real.tanh (z 0) + (7 / 20 : ℝ) * rademacherSign b2) ^ 2 +
      ((1 / 10 : ℝ) * rademacherSign b1 * Real.tanh (z 1) + (7 / 20 : ℝ) * rademacherSign b3) ^ 2)]
    simp only [Fintype.sum_bool, rademacherSign_true, rademacherSign_false]
    linarith [Real.tanh_sq_lt_one (z 0), Real.tanh_sq_lt_one (z 1)]

/-- Verification that the stochastic oracle noise is mean-square Lipschitz with constant
$L_\Delta = 1 / 10$. -/
theorem problem3_isMeanSquareLipschitzNoise :
    IsMeanSquareLipschitzNoise problem3SeedLaw problem3F problem3Oracle (1 / 10) := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  have hpw : ∀ ξ : Problem3Seed,
      ‖oracleNoise problem3F problem3Oracle ξ x - oracleNoise problem3F problem3Oracle ξ y‖ ^ 2 ≤
        (1 / 10 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := fun ξ ↦ by
    rw [oracleNoise_problem3_eq, oracleNoise_problem3_eq, r2_sub_norm_sq_eq, r2_sub_norm_sq_eq]
    have h0 := noise_coord_diff_sq_le (ξ 0) (ξ 2) (x 0) (y 0)
    have h1 := noise_coord_diff_sq_le (ξ 1) (ξ 3) (x 1) (y 1)
    change ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (x 0) +
          (7 / 20 : ℝ) * rademacherSign (ξ 2) -
          ((1 / 10 : ℝ) * rademacherSign (ξ 0) * Real.tanh (y 0) +
            (7 / 20 : ℝ) * rademacherSign (ξ 2))) ^ 2 +
        ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (x 1) +
          (7 / 20 : ℝ) * rademacherSign (ξ 3) -
          ((1 / 10 : ℝ) * rademacherSign (ξ 1) * Real.tanh (y 1) +
            (7 / 20 : ℝ) * rademacherSign (ξ 3))) ^ 2 ≤ _
    nlinarith
  calc ∫ ξ, ‖oracleNoise problem3F problem3Oracle ξ x -
          oracleNoise problem3F problem3Oracle ξ y‖ ^ 2 ∂problem3SeedLaw
      ≤ ∫ _ : Problem3Seed, (1 / 10 : ℝ) ^ 2 * ‖x - y‖ ^ 2 ∂problem3SeedLaw :=
        integral_mono Integrable.of_finite (integrable_const _) hpw
    _ = (1 / 10 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Effective mean-square Lipschitz constant $\overline{L} = \sqrt{101 / 100} = \sqrt{1.01}$. -/
theorem problem3_effectiveLip_eq : effectiveLip 1 (1 / 10) = Real.sqrt (101 / 100) := by
  rw [effectiveLip_def]; congr 1; norm_num

/-! ### 4. Joint Non-Vacuity Instantiation of VRAF Convergence -/

/-- The coordinate projections on the infinite product space of `problem3SeedLaw` form a valid
i.i.d. VRAF sample sequence. -/
theorem problem3_isVRAFSampleSeq :
    IsVRAFSampleSeq (Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw)) problem3SeedLaw
      (fun k (ω : ℕ → Problem3Seed) ↦ ω k) :=
  ⟨fun k ↦ measurable_pi_apply k, fun k ↦ Measure.infinitePi_map_eval (fun _ ↦ problem3SeedLaw) k,
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id⟩

/-- Joint non-vacuity instantiation of the VRAF expected squared residual convergence rate on the
two-dimensional composite benchmark with the infinite product of four-Rademacher seed laws. -/
theorem problem3_vraf_convergence {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, residual problem3F problem3A
        (vrafZ problem3A problem3Oracle (vrafAlpha (effectiveLip 1 (1 / 10))) vrafBeta vrafGamma
          problem3Z0 (fun j ↦ ω j) N) ^ 2 ∂Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw) ≤
      35 * (effectiveLip 1 (1 / 10) ^ 2 * (2 * Real.sqrt 2) ^ 2 + Real.sqrt (53 / 200) ^ 2) /
        (N + 2 : ℝ) := by
  have h := vraf_inclusion_rate problem3_isMonotoneLipschitzInclusion
    problem3_isUnbiasedBoundedOracle problem3_isMeanSquareLipschitzNoise
    problem3_isVRAFSampleSeq hN
  simpa only [mul_div_assoc] using h

/-- Numerically simplified VRAF expected squared residual bound on the two-dimensional composite
benchmark: $\mathbb{E}[\mathcal{R}(z_N)^2] \le \frac{11683}{40(N + 2)}$ for every $N \ge 1$. -/
theorem problem3_vraf_convergence_explicit {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, residual problem3F problem3A
        (vrafZ problem3A problem3Oracle (vrafAlpha (effectiveLip 1 (1 / 10))) vrafBeta vrafGamma
          problem3Z0 (fun j ↦ ω j) N) ^ 2 ∂Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw) ≤
      11683 / (40 * (N + 2 : ℝ)) := by
  refine (problem3_vraf_convergence hN).trans_eq ?_
  rw [effectiveLip_sq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  field_simp [show (N : ℝ) + 2 ≠ 0 by positivity]
  ring

end Papers.arxiv_2609_35631
