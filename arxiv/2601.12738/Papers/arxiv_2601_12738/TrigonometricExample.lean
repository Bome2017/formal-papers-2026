module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Papers.arxiv_2601_12738.AffineExample

import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonlinear Non-Monotone Trigonometric System and Global Linear Convergence of GIPPA

This module formalizes the second concrete example in Section 5 ("Numerical Examples",
lines 1552–1585) of `arXiv:2601.12738v1` and establishes intended-domain joint non-vacuity
instantiations of the strong and $R$-linear convergence theorems of Section 4
(`Papers.arxiv_2601_12738.InertialConvergence`) on a nonlinear non-smooth non-monotone system on
$\mathbb{R}^3$:

For $f(x) = A x + g(x)$ on `EuclideanSpace ℝ (Fin 3)` with $A = \mathrm{diag}(-1, 5, 9)$ and
$g(x) = (2 \sin(|x_3| + x_2), \cos(|x_1| - x_2), 2 \cos x_2 - 3 \sin |x_3|)^\top$, we prove that
$A$, $g$, and $f$ are all non-monotone while $(f, A)$ is globally $\frac{1}{10}$-strongly monotone,
prove existence and uniqueness of a zero $x^* \in \mathrm{zer}(f)$ and surjectivity of
$\gamma f + A$ for all $\gamma > 0$ via Minty surjectivity applied to $z \mapsto f(A^{-1} z)$, and
instantiate global strong and $R$-linear convergence of `GIPPA` from arbitrary initial points
$x_0, x_1 \in \mathbb{R}^3$ (as well as both the warped and primal explicit small-inertia
contraction rates).

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Nonlinear trigonometric system and schedules: `example52MatrixA`, `example52MatrixA_def`,
  `example52LinA`, `example52LinA_def`, `example52LinA_apply`, `example52G`, `example52G_def`,
  `example52F`, `example52F_def`, `example52F_apply`, `example52Gamma`, `example52Gamma_def`,
  `example52Gamma_apply`, `example52Alpha`, `example52Alpha_def`, `example52Alpha_apply`.
- Non-monotonicity, strong pair monotonicity, Minty zero existence, and global linear convergence:
  `not_isSetMonotone_example52LinA`, `not_isSetMonotone_example52G`,
  `not_isSetMonotone_example52F`, `isStronglyMonotonePair_example52`,
  `isMonotonePair_example52`, `bijective_example52LinA`,
  `hasStronglyWeaklyClosedGraph_example52F`, `existsUnique_zero_example52F`,
  `isStronglyMonotoneWarpedKernel_example52_of_pos`, `isStronglyMonotoneWarpedKernel_example52`,
  `example52_gippa_linear_convergence`, `example52_gippa_explicit_small_alpha_rate`,
  `example52_gippa_explicit_primal_small_alpha_rate`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 5,
Example 5.2, lines 1552–1585):
- Operator definitions and schedules: `example52MatrixA`, `example52LinA`, `example52G`,
  `example52F`, `example52Gamma`, `example52Alpha`.
- Non-monotonicity of $A$, $g$, and $f$, and global $\frac{1}{10}$-strong monotonicity of $(f, A)$:
  `not_isSetMonotone_example52LinA`, `not_isSetMonotone_example52G`, `not_isSetMonotone_example52F`,
  `isStronglyMonotonePair_example52`, `isMonotonePair_example52`.
- Minty surjectivity, unique zero existence, and global strong/$R$-linear `GIPPA` convergence:
  `bijective_example52LinA`, `hasStronglyWeaklyClosedGraph_example52F`,
  `existsUnique_zero_example52F`, `isStronglyMonotoneWarpedKernel_example52_of_pos`,
  `isStronglyMonotoneWarpedKernel_example52`, `example52_gippa_linear_convergence`,
  `example52_gippa_explicit_small_alpha_rate`, `example52_gippa_explicit_primal_small_alpha_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix

/-! ### Nonlinear Non-Monotone Operator and Global Linear Convergence of GIPPA -/

section Example52

private lemma hasStronglyWeaklyClosedGraph_ofFun_of_continuous' {ι : Type*} [Finite ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Continuous f) :
    HasStronglyWeaklyClosedGraph (ofFun f) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  rw [hasStronglyWeaklyClosedGraph_iff]
  intro x y x₀ y₀ hmem hx_weak hy_lim
  have hpi : Tendsto (fun k ↦ (e (x k) : ι → ℝ)) atTop (𝓝 (e x₀)) :=
    tendsto_pi_nhds.mpr fun i ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) (EuclideanSpace.proj i)
  have hx_strong : Tendsto x atTop (𝓝 x₀) := (e.symm.continuous.tendsto (e x₀)).comp hpi
  have hfx_lim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) := (hf.tendsto x₀).comp hx_strong
  have hy_eq : y = fun n ↦ f (x n) := funext fun n ↦ mem_ofFun_iff.mp (hmem n)
  rw [hy_eq] at hy_lim
  exact mem_ofFun_iff.mpr (tendsto_nhds_unique hy_lim hfx_lim)

/-- Diagonal matrix $A = \mathrm{diag}(-1, 5, 9) \in \mathbb{R}^{3 \times 3}$ with mixed-sign
eigenvalues. -/
def example52MatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 5, 9]

/-- Definitional unfolding of `example52MatrixA`. -/
theorem example52MatrixA_def : example52MatrixA = Matrix.diagonal ![-1, 5, 9] := rfl

/-- Continuous linear operator $A : \mathbb{R}^3 \to_L \mathbb{R}^3$ induced by
`example52MatrixA`. -/
noncomputable def example52LinA :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  example52MatrixA.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `example52LinA`. -/
theorem example52LinA_def :
    example52LinA = example52MatrixA.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem example52LinA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example52LinA x = example52MatrixA.toEuclideanLin x := rfl

/-- Nonlinear non-smooth perturbation $g : \mathbb{R}^3 \to \mathbb{R}^3$ given by
$g(x) = (2 \sin(|x_3| + x_2), \cos(|x_1| - x_2), 2 \cos x_2 - 3 \sin |x_3|)^\top$ (with indices
$0, 1, 2$ corresponding to $x_1, x_2, x_3$). -/
noncomputable def example52G (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * Real.sin (|x 2| + x 1), Real.cos (|x 0| - x 1),
    2 * Real.cos (x 1) - 3 * Real.sin |x 2|]

/-- Definitional unfolding of `example52G`. -/
theorem example52G_def (x : EuclideanSpace ℝ (Fin 3)) :
    example52G x = WithLp.toLp 2 ![2 * Real.sin (|x 2| + x 1), Real.cos (|x 0| - x 1),
      2 * Real.cos (x 1) - 3 * Real.sin |x 2|] := rfl

/-- Nonlinear non-monotone operator $f(x) = A x + g(x)$ on $\mathbb{R}^3$. -/
noncomputable def example52F (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  example52LinA x + example52G x

/-- Definitional unfolding of `example52F`. -/
theorem example52F_def (x : EuclideanSpace ℝ (Fin 3)) :
    example52F x = example52LinA x + example52G x := rfl

@[simp, grind =]
theorem example52F_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example52F x = example52LinA x + example52G x := rfl

/-- Constant stepsize schedule $\gamma_n = \frac{1}{2}$ for $n \in \mathbb{N}$. -/
noncomputable def example52Gamma : ℕ → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional unfolding of `example52Gamma`. -/
theorem example52Gamma_def : example52Gamma = fun _ ↦ 1 / 2 := rfl

@[simp, grind =]
theorem example52Gamma_apply (n : ℕ) : example52Gamma n = 1 / 2 := rfl

/-- Inertial parameter schedule $\alpha_n = \min\bigl\{\frac{3}{10}, \frac{n}{n + 10}\bigr\}$ for
`example52F`. -/
noncomputable def example52Alpha : ℕ → ℝ :=
  example51Alpha

/-- Definitional unfolding of `example52Alpha`. -/
theorem example52Alpha_def : example52Alpha = example51Alpha := rfl

@[simp, grind =]
theorem example52Alpha_apply (n : ℕ) : example52Alpha n = example51Alpha n := rfl

private lemma example52LinA_coord (x : EuclideanSpace ℝ (Fin 3)) :
    example52LinA x 0 = -x 0 ∧ example52LinA x 1 = 5 * x 1 ∧ example52LinA x 2 = 9 * x 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change (example52MatrixA *ᵥ x.ofLp) 0 = -x 0
    rw [example52MatrixA_def, Matrix.mulVec_diagonal]; simp
  · change (example52MatrixA *ᵥ x.ofLp) 1 = 5 * x 1
    rw [example52MatrixA_def, Matrix.mulVec_diagonal]; simp
  · change (example52MatrixA *ᵥ x.ofLp) 2 = 9 * x 2
    rw [example52MatrixA_def, Matrix.mulVec_diagonal]; simp

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

private lemma norm_sq_fin3_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]
  ring

/-- The diagonal linear operator `example52LinA` ($A = \mathrm{diag}(-1, 5, 9)$) is not monotone on
$\mathbb{R}^3$ (witnessed at $x = (1, 0, 0)^\top$ and $y = 0$, where $\langle x, A x \rangle = -1$).
-/
theorem not_isSetMonotone_example52LinA : ¬ IsSetMonotone (ofFun example52LinA) := by
  rw [isSetMonotone_ofFun_iff, isMonotoneOperator_iff]
  intro h
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx := h x 0
  rw [map_zero, sub_zero, sub_zero, inner_fin3_eq] at hx
  obtain ⟨hc0, hc1, hc2⟩ := example52LinA_coord x
  rw [hc0, hc1, hc2] at hx
  change (0 : ℝ) ≤ -(1 : ℝ) * 1 + 5 * 0 * 0 + 9 * 0 * 0 at hx
  norm_num at hx

/-- The nonlinear trigonometric mapping `example52G` is not monotone on $\mathbb{R}^3$ (witnessed
at $x = (0, 0, \pi / 2)^\top$ and $y = 0$, where $\langle x - y, g(x) - g(y) \rangle = -3 \pi / 2
< 0$). -/
theorem not_isSetMonotone_example52G : ¬ IsSetMonotone (ofFun example52G) := by
  rw [isSetMonotone_ofFun_iff, isMonotoneOperator_iff]
  intro h
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, Real.pi / 2]
  have hx := h x 0
  rw [sub_zero, inner_fin3_eq] at hx
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = Real.pi / 2 := rfl
  have hg2_x : example52G x 2 = -1 := by
    change 2 * Real.cos (x 1) - 3 * Real.sin |x 2| = -1
    rw [hx1, hx2, abs_of_pos (half_pos Real.pi_pos), Real.cos_zero, Real.sin_pi_div_two]
    norm_num
  have hg2_0 : example52G 0 2 = 2 := by
    change 2 * Real.cos ((0 : EuclideanSpace ℝ (Fin 3)) 1) -
      3 * Real.sin |(0 : EuclideanSpace ℝ (Fin 3)) 2| = 2
    simp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : (example52G x - example52G 0) 0 * x 0 +
      (example52G x - example52G 0) 1 * x 1 +
      (example52G x - example52G 0) 2 * x 2 = -(3 * Real.pi / 2) := by
    simp only [PiLp.sub_apply, hx0, hx1, hx2, hg2_x, hg2_0]
    ring
  linarith

/-- The sum operator `example52F` ($f(x) = A x + g(x)$) is itself not monotone on $\mathbb{R}^3$
(witnessed at $x = (1, 0, 0)^\top$ and $y = 0$, where $\langle x - y, f(x) - f(y) \rangle = -1 <
0$). -/
theorem not_isSetMonotone_example52F : ¬ IsSetMonotone (ofFun example52F) := by
  rw [isSetMonotone_ofFun_iff, isMonotoneOperator_iff]
  intro h
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx := h x 0
  rw [sub_zero, inner_fin3_eq] at hx
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = 0 := rfl
  obtain ⟨hc0, -, -⟩ := example52LinA_coord x
  have hfx0 : example52F x 0 = -1 := by
    rw [example52F_apply, PiLp.add_apply, hc0, hx0]
    change -(1 : ℝ) + 2 * Real.sin (|x 2| + x 1) = -1
    rw [hx1, hx2]
    simp
  have hf00 : example52F 0 0 = 0 := by
    rw [example52F_apply, map_zero, zero_add]
    change 2 * Real.sin (|(0 : EuclideanSpace ℝ (Fin 3)) 2| + (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0
    simp
  have hval : (example52F x - example52F 0) 0 * x 0 +
      (example52F x - example52F 0) 1 * x 1 +
      (example52F x - example52F 0) 2 * x 2 = -1 := by
    simp only [PiLp.sub_apply, hx0, hx1, hx2, hfx0, hf00]
    ring
  linarith

/-- Although `example52F`, `example52LinA`, and `example52G` are all non-monotone, the pair
`(ofFun example52F, ofFun example52LinA)` is globally $\frac{1}{10}$-strongly monotone on
$\mathbb{R}^3$. -/
theorem isStronglyMonotonePair_example52 :
    IsStronglyMonotonePair (1 / 10) (ofFun example52F) (ofFun example52LinA) := by
  rw [isStronglyMonotonePair_iff]
  refine ⟨by norm_num, ?_⟩
  rintro x y _ _ _ _ rfl rfl rfl rfl
  let d₀ : ℝ := x 0 - y 0
  let d₁ : ℝ := x 1 - y 1
  let d₂ : ℝ := x 2 - y 2
  let u₀ : ℝ := |d₀|
  let u₁ : ℝ := |d₁|
  let u₂ : ℝ := |d₂|
  have hu₀_sq : u₀ ^ 2 = d₀ ^ 2 := sq_abs d₀
  have hu₁_sq : u₁ ^ 2 = d₁ ^ 2 := sq_abs d₁
  have hu₂_sq : u₂ ^ 2 = d₂ ^ 2 := sq_abs d₂
  have hnorm : ‖x - y‖ ^ 2 = u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := by
    rw [norm_sq_fin3_eq, hu₀_sq, hu₁_sq, hu₂_sq]
    rfl
  have hAx_sub : example52LinA x - example52LinA y = example52LinA (x - y) :=
    (map_sub example52LinA x y).symm
  obtain ⟨hA0, hA1, hA2⟩ := example52LinA_coord (x - y)
  have hA_inner : ⟪example52LinA x - example52LinA y, example52LinA x - example52LinA y⟫_ℝ =
      u₀ ^ 2 + 25 * u₁ ^ 2 + 81 * u₂ ^ 2 := by
    rw [hAx_sub, inner_fin3_eq, hA0, hA1, hA2, hu₀_sq, hu₁_sq, hu₂_sq]
    simp only [PiLp.sub_apply, d₀, d₁, d₂]
    ring
  have hg0_lip : |example52G x 0 - example52G y 0| ≤ 2 * u₁ + 2 * u₂ := by
    change |2 * Real.sin (|x 2| + x 1) - 2 * Real.sin (|y 2| + y 1)| ≤ 2 * u₁ + 2 * u₂
    rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
    have hsin := Real.abs_sin_sub_sin_le (|x 2| + x 1) (|y 2| + y 1)
    have htri : |(|x 2| + x 1) - (|y 2| + y 1)| ≤ u₂ + u₁ := by
      calc |(|x 2| + x 1) - (|y 2| + y 1)|
          = |(|x 2| - |y 2|) + (x 1 - y 1)| := by ring_nf
        _ ≤ |(|x 2| - |y 2|)| + |x 1 - y 1| := abs_add_le _ _
        _ ≤ |x 2 - y 2| + |x 1 - y 1| := add_le_add_left (abs_abs_sub_abs_le_abs_sub _ _) _
    dsimp only [u₁, u₂, d₁, d₂] at htri ⊢
    linarith
  have hg1_lip : |example52G x 1 - example52G y 1| ≤ u₀ + u₁ := by
    change |Real.cos (|x 0| - x 1) - Real.cos (|y 0| - y 1)| ≤ u₀ + u₁
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    calc |(|x 0| - x 1) - (|y 0| - y 1)|
        = |(|x 0| - |y 0|) - (x 1 - y 1)| := by ring_nf
      _ ≤ |(|x 0| - |y 0|)| + |x 1 - y 1| := abs_sub _ _
      _ ≤ |x 0 - y 0| + |x 1 - y 1| := add_le_add_left (abs_abs_sub_abs_le_abs_sub _ _) _
  have hg2_lip : |example52G x 2 - example52G y 2| ≤ 2 * u₁ + 3 * u₂ := by
    change |(2 * Real.cos (x 1) - 3 * Real.sin |x 2|) -
      (2 * Real.cos (y 1) - 3 * Real.sin |y 2|)| ≤ 2 * u₁ + 3 * u₂
    have hrew : (2 * Real.cos (x 1) - 3 * Real.sin |x 2|) -
        (2 * Real.cos (y 1) - 3 * Real.sin |y 2|) =
        2 * (Real.cos (x 1) - Real.cos (y 1)) - 3 * (Real.sin |x 2| - Real.sin |y 2|) := by ring
    rw [hrew]
    have h1 : |2 * (Real.cos (x 1) - Real.cos (y 1))| ≤ 2 * u₁ := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) zero_le_two
    have h2 : |3 * (Real.sin |x 2| - Real.sin |y 2|)| ≤ 3 * u₂ := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        ((Real.abs_sin_sub_sin_le _ _).trans (abs_abs_sub_abs_le_abs_sub _ _)) (by norm_num)
    linarith [abs_sub (2 * (Real.cos (x 1) - Real.cos (y 1)))
      (3 * (Real.sin |x 2| - Real.sin |y 2|))]
  have hterm0 : -(2 * u₀ * u₁ + 2 * u₀ * u₂) ≤ (example52G x 0 - example52G y 0) * (-d₀) := by
    have habs : |(example52G x 0 - example52G y 0) * (-d₀)| ≤ (2 * u₁ + 2 * u₂) * u₀ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right hg0_lip (abs_nonneg d₀)
    linarith [neg_abs_le ((example52G x 0 - example52G y 0) * (-d₀))]
  have hterm1 : -(5 * u₀ * u₁ + 5 * u₁ ^ 2) ≤ (example52G x 1 - example52G y 1) * (5 * d₁) := by
    have habs : |(example52G x 1 - example52G y 1) * (5 * d₁)| ≤ (u₀ + u₁) * (5 * u₁) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      exact mul_le_mul_of_nonneg_right hg1_lip (mul_nonneg (by norm_num) (abs_nonneg d₁))
    linarith [neg_abs_le ((example52G x 1 - example52G y 1) * (5 * d₁))]
  have hterm2 : -(18 * u₁ * u₂ + 27 * u₂ ^ 2) ≤ (example52G x 2 - example52G y 2) * (9 * d₂) := by
    have habs : |(example52G x 2 - example52G y 2) * (9 * d₂)| ≤ (2 * u₁ + 3 * u₂) * (9 * u₂) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
      exact mul_le_mul_of_nonneg_right hg2_lip (mul_nonneg (by norm_num) (abs_nonneg d₂))
    linarith [neg_abs_le ((example52G x 2 - example52G y 2) * (9 * d₂))]
  have hg_inner : -(7 * u₀ * u₁ + 2 * u₀ * u₂ + 18 * u₁ * u₂ + 5 * u₁ ^ 2 + 27 * u₂ ^ 2) ≤
      ⟪example52G x - example52G y, example52LinA x - example52LinA y⟫_ℝ := by
    rw [hAx_sub, inner_fin3_eq, hA0, hA1, hA2]
    simp only [PiLp.sub_apply]
    dsimp only [d₀, d₁, d₂] at hterm0 hterm1 hterm2
    linarith
  have hf_sub : example52F x - example52F y =
      (example52LinA x - example52LinA y) + (example52G x - example52G y) := by
    rw [example52F_apply, example52F_apply]
    abel
  have hquad : (1 / 10 : ℝ) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) ≤
      u₀ ^ 2 + 20 * u₁ ^ 2 + 54 * u₂ ^ 2 - 7 * u₀ * u₁ - 2 * u₀ * u₂ - 18 * u₁ * u₂ := by
    have hsq : u₀ ^ 2 + 20 * u₁ ^ 2 + 54 * u₂ ^ 2 - 7 * u₀ * u₁ - 2 * u₀ * u₂ - 18 * u₁ * u₂ -
        (1 / 10 : ℝ) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) =
        (9 / 10) * (u₀ - 35 / 9 * u₁ - 10 / 9 * u₂) ^ 2 +
          (283 / 45) * (u₁ - 580 / 283 * u₂) ^ 2 +
          (671733 / 25470) * u₂ ^ 2 := by ring
    have hnn : 0 ≤ (9 / 10 : ℝ) * (u₀ - 35 / 9 * u₁ - 10 / 9 * u₂) ^ 2 +
        (283 / 45) * (u₁ - 580 / 283 * u₂) ^ 2 + (671733 / 25470) * u₂ ^ 2 := by positivity
    linarith
  rw [hf_sub, inner_add_left, hA_inner, hnorm]
  linarith

/-- The pair `(ofFun example52F, ofFun example52LinA)` is globally monotone on $\mathbb{R}^3$. -/
theorem isMonotonePair_example52 :
    IsMonotonePair (ofFun example52F) (ofFun example52LinA) :=
  isStronglyMonotonePair_example52.isMonotonePair

private noncomputable def example52InvMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1 / 5, 1 / 9]

private noncomputable def example52InvLinA :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  example52InvMatrixA.toEuclideanLin.toContinuousLinearMap

private lemma example52LinA_inv_right (z : EuclideanSpace ℝ (Fin 3)) :
    example52LinA (example52InvLinA z) = z := by
  ext i
  change (example52MatrixA *ᵥ (example52InvMatrixA *ᵥ z.ofLp)) i = z i
  rw [example52MatrixA_def, example52InvMatrixA, Matrix.mulVec_mulVec,
    Matrix.diagonal_mul_diagonal]
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

private lemma example52LinA_inv_left (x : EuclideanSpace ℝ (Fin 3)) :
    example52InvLinA (example52LinA x) = x := by
  ext i
  change (example52InvMatrixA *ᵥ (example52MatrixA *ᵥ x.ofLp)) i = x i
  rw [example52MatrixA_def, example52InvMatrixA, Matrix.mulVec_mulVec,
    Matrix.diagonal_mul_diagonal]
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The diagonal continuous linear kernel `example52LinA` ($A = \mathrm{diag}(-1, 5, 9)$) is
bijective on $\mathbb{R}^3$. -/
theorem bijective_example52LinA : Function.Bijective example52LinA :=
  ⟨Function.LeftInverse.injective example52LinA_inv_left,
    Function.RightInverse.surjective example52LinA_inv_right⟩

private lemma continuous_example52G : Continuous example52G := by
  have heq : example52G =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
        fun x : EuclideanSpace ℝ (Fin 3) ↦
          ![2 * Real.sin (|x 2| + x 1), Real.cos (|x 0| - x 1),
            2 * Real.cos (x 1) - 3 * Real.sin |x 2|] := rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj 1).continuous
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj 2).continuous
  fin_cases i
  · exact continuous_const.mul (Real.continuous_sin.comp (hc2.abs.add hc1))
  · exact Real.continuous_cos.comp (hc0.abs.sub hc1)
  · exact (continuous_const.mul (Real.continuous_cos.comp hc1)).sub
      (continuous_const.mul (Real.continuous_sin.comp hc2.abs))

private lemma continuous_example52F : Continuous example52F :=
  example52LinA.continuous.add continuous_example52G

/-- The continuous nonlinear operator `example52F` on $\mathbb{R}^3$ has a strongly-weakly closed
graph. -/
theorem hasStronglyWeaklyClosedGraph_example52F :
    HasStronglyWeaklyClosedGraph (ofFun example52F) :=
  hasStronglyWeaklyClosedGraph_ofFun_of_continuous' continuous_example52F

private noncomputable def example52TransformedOp (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  example52F (example52InvLinA z)

private lemma norm_sq_le_mul_example52InvLinA (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ^ 2 ≤ 81 * ‖example52InvLinA z‖ ^ 2 := by
  have hc0 : example52InvLinA z 0 = -z 0 := by
    change (example52InvMatrixA *ᵥ z.ofLp) 0 = -z 0
    rw [example52InvMatrixA, Matrix.mulVec_diagonal]; simp
  have hc1 : example52InvLinA z 1 = (1 / 5) * z 1 := by
    change (example52InvMatrixA *ᵥ z.ofLp) 1 = (1 / 5) * z 1
    rw [example52InvMatrixA, Matrix.mulVec_diagonal]; simp
  have hc2 : example52InvLinA z 2 = (1 / 9) * z 2 := by
    change (example52InvMatrixA *ᵥ z.ofLp) 2 = (1 / 9) * z 2
    rw [example52InvMatrixA, Matrix.mulVec_diagonal]; simp
  rw [norm_sq_fin3_eq z, norm_sq_fin3_eq (example52InvLinA z), hc0, hc1, hc2]
  have hdiff : 81 * ((-z 0) ^ 2 + (1 / 5 * z 1) ^ 2 + (1 / 9 * z 2) ^ 2) -
      (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 80 * z 0 ^ 2 + (56 / 25) * z 1 ^ 2 := by ring
  have hnn : 0 ≤ 80 * z 0 ^ 2 + (56 / 25 : ℝ) * z 1 ^ 2 := by positivity
  linarith

private lemma isSetStronglyMonotone_example52TransformedOp :
    IsSetStronglyMonotone (1 / 810) (ofFun example52TransformedOp) := by
  rw [isSetStronglyMonotone_iff]
  rintro z₁ z₂ _ _ rfl rfl
  have hpair := isStronglyMonotonePair_example52.le_inner
    (x := example52InvLinA z₁) (y := example52InvLinA z₂)
    (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  rw [example52LinA_inv_right, example52LinA_inv_right, real_inner_comm] at hpair
  have hnorm : ‖z₁ - z₂‖ ^ 2 ≤ 81 * ‖example52InvLinA z₁ - example52InvLinA z₂‖ ^ 2 := by
    rw [← map_sub]
    exact norm_sq_le_mul_example52InvLinA (z₁ - z₂)
  dsimp only [example52TransformedOp]
  linarith

private lemma isMaximalMonotone_example52TransformedOp :
    IsMaximalMonotone (ofFun example52TransformedOp) := by
  refine isMaximalMonotone_ofFun_of_continuous ?_
    (continuous_example52F.comp example52InvLinA.continuous)
  rw [isMonotoneOperator_iff]
  intro z₁ z₂
  have hstr := isSetStronglyMonotone_example52TransformedOp (x := z₁) (y := z₂)
    (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  rw [real_inner_comm]
  exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans hstr

/-- The nonlinear non-monotone operator `example52F` admits a unique zero $x^* \in \mathrm{zer}(f)$
on $\mathbb{R}^3$. -/
theorem existsUnique_zero_example52F :
    ∃! xStar : EuclideanSpace ℝ (Fin 3), xStar ∈ zeroSet (ofFun example52F) := by
  obtain ⟨zStar, hzStar, huniq⟩ :=
    VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
      isMaximalMonotone_example52TransformedOp (by norm_num : (0 : ℝ) < 1 / 810)
      isSetStronglyMonotone_example52TransformedOp 0
  rw [mem_ofFun_iff] at hzStar
  refine ⟨example52InvLinA zStar, mem_zeroSet_iff.mpr (mem_ofFun_iff.mpr hzStar), fun x hx ↦ ?_⟩
  dsimp only at hx
  rw [mem_zeroSet_iff, mem_ofFun_iff] at hx
  have hAx : example52LinA x = zStar := by
    refine huniq (example52LinA x) ?_
    dsimp only
    rw [mem_ofFun_iff]
    dsimp only [example52TransformedOp]
    rw [example52LinA_inv_left]
    exact hx
  rw [← example52LinA_inv_left x, hAx]

/-- For every positive stepsize schedule $\gamma_n > 0$, `example52F`, `example52LinA`, and $\gamma$
satisfy `IsStronglyMonotoneWarpedKernel (1 / 10)` on $\mathbb{R}^3$. -/
theorem isStronglyMonotoneWarpedKernel_example52_of_pos {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) :
    IsStronglyMonotoneWarpedKernel (1 / 10) (ofFun example52F) example52LinA γ := by
  rw [isStronglyMonotoneWarpedKernel_iff]
  refine ⟨hγ, isStronglyMonotonePair_example52, fun n ↦ ?_⟩
  rintro w -
  obtain ⟨z, hz⟩ := (isMaximalMonotone_example52TransformedOp.opSmul (hγ n)).surjective_id_add w
  rw [opSmul_ofFun, mem_ofFun_iff] at hz
  refine mem_operatorRange_iff.mpr ⟨example52InvLinA z, mem_opAdd_iff.mpr ?_⟩
  refine ⟨γ n • example52F (example52InvLinA z),
    mem_opSmul_iff.mpr ⟨example52F (example52InvLinA z), mem_ofFun_iff.mpr rfl, rfl⟩,
    z, mem_ofFun_iff.mpr (example52LinA_inv_right z).symm, ?_⟩
  dsimp only [example52TransformedOp] at hz
  rw [← hz, sub_add_cancel]

/-- `example52F`, `example52LinA`, and `example52Gamma` ($\gamma_n = 1 / 2$) satisfy
`IsStronglyMonotoneWarpedKernel (1 / 10)` on $\mathbb{R}^3$. -/
theorem isStronglyMonotoneWarpedKernel_example52 :
    IsStronglyMonotoneWarpedKernel (1 / 10) (ofFun example52F) example52LinA example52Gamma :=
  isStronglyMonotoneWarpedKernel_example52_of_pos fun _ ↦ by rw [example52Gamma_apply]; norm_num

private lemma iInf_example52Gamma : (⨅ n, example52Gamma n) = 1 / 2 := by
  simp [example52Gamma_def]

/-- Global strong and $R$-linear convergence of `GIPPA` on the nonlinear non-monotone operator
`example52F` with kernel `example52LinA` and schedules `example52Gamma`, `example52Alpha`: for
arbitrary initial points $x_0, x_1 \in \mathbb{R}^3$, there exists a unique zero $x^* \in
\mathrm{zer}(f)$, $(x_n)$ converges strongly to $x^*$, and $\|x_n - x^*\| \le C \rho^n$ for all
$n \in \mathbb{N}$ with $C \ge 0$ and $\rho \in (0, 1)$. -/
theorem example52_gippa_linear_convergence (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    ∃! xStar : EuclideanSpace ℝ (Fin 3),
      xStar ∈ zeroSet (ofFun example52F) ∧
        Tendsto (gippaSeq (ofFun example52F) example52LinA example52Gamma example52Alpha x₀ x₁)
          atTop (𝓝 xStar) ∧
        ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n,
          ‖gippaSeq (ofFun example52F) example52LinA example52Gamma example52Alpha x₀ x₁ n -
            xStar‖ ≤ C * ρ ^ n := by
  have hαBar : (3 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 3) := ⟨by norm_num, by norm_num⟩
  have hγ_inf : 0 < ⨅ n, example52Gamma n := by rw [iInf_example52Gamma]; norm_num
  obtain ⟨xStar, hxStar, huniq_zero⟩ := existsUnique_zero_example52F
  obtain ⟨xLim, ⟨hxLim_zero, hxLim_conv⟩, -⟩ :=
    gippa_strong_convergence (x₀ := x₀) (x₁ := x₁) isStronglyMonotoneWarpedKernel_example52
      ⟨xStar, hxStar⟩ monotone_example51Alpha hαBar example51Alpha_mem_Icc hγ_inf
  have hxEq : xLim = xStar := huniq_zero xLim hxLim_zero
  rw [hxEq] at hxLim_conv
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    gippa_linear_convergence (x₀ := x₀) (x₁ := x₁) isStronglyMonotoneWarpedKernel_example52
      hxStar monotone_example51Alpha hαBar example51Alpha_mem_Icc hγ_inf bijective_example52LinA
  refine ⟨xStar, ⟨hxStar, hxLim_conv, C, hC, ρ, hρ, hrate⟩, ?_⟩
  rintro z ⟨hz, -, -⟩
  exact huniq_zero z hz

private lemma norm_example52LinA_sub_le (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖example52LinA x - example52LinA y‖ ≤ 9 * ‖x - y‖ := by
  rw [← map_sub]
  let z := x - y
  obtain ⟨hc0, hc1, hc2⟩ := example52LinA_coord z
  have hsq : ‖example52LinA z‖ ^ 2 ≤ (9 * ‖z‖) ^ 2 := by
    rw [mul_pow, norm_sq_fin3_eq (example52LinA z), norm_sq_fin3_eq z, hc0, hc1, hc2]
    have hdiff : 9 ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) -
        ((-z 0) ^ 2 + (5 * z 1) ^ 2 + (9 * z 2) ^ 2) = 80 * z 0 ^ 2 + 56 * z 1 ^ 2 := by ring
    have hnn : 0 ≤ 80 * z 0 ^ 2 + 56 * z 1 ^ 2 := by positivity
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))]
    at hsqrt

private lemma norm_sub_le_example52LinA (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ≤ 1 * ‖example52LinA x - example52LinA y‖ := by
  rw [one_mul, ← map_sub]
  let z := x - y
  obtain ⟨hc0, hc1, hc2⟩ := example52LinA_coord z
  have hsq : ‖z‖ ^ 2 ≤ ‖example52LinA z‖ ^ 2 := by
    rw [norm_sq_fin3_eq z, norm_sq_fin3_eq (example52LinA z), hc0, hc1, hc2]
    have hdiff : ((-z 0) ^ 2 + (5 * z 1) ^ 2 + (9 * z 2) ^ 2) -
        (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 24 * z 1 ^ 2 + 80 * z 2 ^ 2 := by ring
    have hnn : 0 ≤ 24 * z 1 ^ 2 + 80 * z 2 ^ 2 := by positivity
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Explicit small-inertia warped contraction rate instantiation on `example52F` with kernel
`example52LinA` ($L = 9$), stepsize $\gamma_n = 1 / 2$, $\kappa = 1620 / 1621$, and inertial bound
$\bar{\alpha} = 1 / 10000$: for every inertial sequence $\alpha_n \in [0, 1 / 10000]$ and initial
points $x_0, x_1 \in \mathbb{R}^3$, the explicit contraction factor $\rho \in (0, 1)$ governs
$\|A x_{n+1} - A x^*\|$ for all $n \ge 1$. -/
theorem example52_gippa_explicit_small_alpha_rate {α : ℕ → ℝ}
    (hα_mem : ∀ n, α n ∈ Set.Icc (0 : ℝ) (1 / 10000)) (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    let κ : ℝ := 1620 / 1621
    let ρ : ℝ := Real.sqrt (κ ^ 2 * (1 + 5 * (1 / 10000)) + (1 - κ ^ 2) / 2)
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ xStar ∈ zeroSet (ofFun example52F), ∀ n ≥ 1,
      ‖example52LinA (gippaSeq (ofFun example52F) example52LinA example52Gamma α x₀ x₁ (n + 1)) -
          example52LinA xStar‖ ≤
        ρ ^ n * Real.sqrt
          (‖example52LinA x₁ - example52LinA xStar‖ ^ 2 +
            ((1 - κ ^ 2) / 2) * ‖example52LinA x₀ - example52LinA xStar‖ ^ 2) := by
  intro κ ρ
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_zero_example52F
  have hγ_inf : 0 < ⨅ n, example52Gamma n := by rw [iInf_example52Gamma]; norm_num
  have hκ_eq : κ = 1 / (1 + (1 / 10 : ℝ) * (⨅ k, example52Gamma k) * (9 : ℝ)⁻¹ ^ 2) := by
    rw [iInf_example52Gamma]
    dsimp only [κ]
    norm_num
  obtain ⟨hρ_mem, hrate⟩ :=
    gippa_explicit_rate_map_of_small_alpha (x₀ := x₀) (x₁ := x₁)
      isStronglyMonotoneWarpedKernel_example52 hxStar
      (αBar := 1 / 10000) ⟨by norm_num, by norm_num⟩ hα_mem hγ_inf (by norm_num : (0 : ℝ) < 9)
      norm_example52LinA_sub_le hκ_eq rfl (by dsimp only [κ]; norm_num)
      (by dsimp only [κ]; norm_num)
  exact ⟨hρ_mem, xStar, hxStar, hrate⟩

/-- Explicit small-inertia primal contraction rate instantiation on `example52F` with kernel
`example52LinA` ($L = 9$, inverse Lipschitz constant $\ell = 1$), stepsize $\gamma_n = 1 / 2$,
$\kappa = 1620 / 1621$, and inertial bound $\bar{\alpha} = 1 / 10000$: for every inertial sequence
$\alpha_n \in [0, 1 / 10000]$ and initial points $x_0, x_1 \in \mathbb{R}^3$, the explicit
contraction factor $\rho \in (0, 1)$ governs $\|x_{n+1} - x^*\|$ for all $n \ge 1$. -/
theorem example52_gippa_explicit_primal_small_alpha_rate {α : ℕ → ℝ}
    (hα_mem : ∀ n, α n ∈ Set.Icc (0 : ℝ) (1 / 10000)) (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    let κ : ℝ := 1620 / 1621
    let ρ : ℝ := Real.sqrt (κ ^ 2 * (1 + 5 * (1 / 10000)) + (1 - κ ^ 2) / 2)
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ xStar ∈ zeroSet (ofFun example52F), ∀ n ≥ 1,
      ‖gippaSeq (ofFun example52F) example52LinA example52Gamma α x₀ x₁ (n + 1) - xStar‖ ≤
        ρ ^ n * Real.sqrt
          (‖example52LinA x₁ - example52LinA xStar‖ ^ 2 +
            ((1 - κ ^ 2) / 2) * ‖example52LinA x₀ - example52LinA xStar‖ ^ 2) := by
  intro κ ρ
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_zero_example52F
  have hγ_inf : 0 < ⨅ n, example52Gamma n := by rw [iInf_example52Gamma]; norm_num
  have hκ_eq : κ = 1 / (1 + (1 / 10 : ℝ) * (⨅ k, example52Gamma k) * (9 : ℝ)⁻¹ ^ 2) := by
    rw [iInf_example52Gamma]
    dsimp only [κ]
    norm_num
  obtain ⟨hρ_mem, hrate⟩ :=
    gippa_explicit_rate_of_small_alpha (x₀ := x₀) (x₁ := x₁)
      isStronglyMonotoneWarpedKernel_example52 hxStar
      (αBar := 1 / 10000) ⟨by norm_num, by norm_num⟩ hα_mem hγ_inf (by norm_num : (0 : ℝ) < 9)
      norm_example52LinA_sub_le zero_le_one norm_sub_le_example52LinA hκ_eq rfl
      (by dsimp only [κ]; norm_num) (by dsimp only [κ]; norm_num)
  refine ⟨hρ_mem, xStar, hxStar, fun n hn ↦ ?_⟩
  simpa only [one_mul] using hrate n hn

end Example52

end Papers.arxiv_2601_12738
