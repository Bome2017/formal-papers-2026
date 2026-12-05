module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# One-Dimensional Line Potentials, Geometry Factors, and Bernstein Radii

This module formalizes scalar line potentials along smooth curves in $\mathbb{R}^3$, complexified
squared-distance geometry factors at simple roots, the split-branch square root
$\sqrt{t+1}\sqrt{t-1}$, and the Bernstein radius $\varrho(t)$ bridged to
`Complex.joukowsky` and `Complex.bernsteinEllipse`, following Section 3.1 and Appendix B of
Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`) under standard Lean axioms.

## Main declarations

* `curveSqDist`, `curveSqDistComplex`, `linePotentialIntegrand`, `linePotentialIntegral`,
  `lineQuadApprox`, `lineQuadError`: real and complexified curve squared-distance functions and
  scalar line potential integrals and quadrature errors.
* `curveGeomFactor`, `hasDerivAt_curveSqDistComplex`,
  `tendsto_sub_div_curveSqDistComplex_eq_curveGeomFactor`, `norm_curveGeomFactor_conj`:
  complex geometry factor $G(w)$ and simple-root limit formula.
* `splitSqrtSubOne`, `bernsteinRadius`, `joukowsky_add_splitSqrtSubOne_joukowsky`,
  `bernsteinRadius_joukowsky`, `one_le_bernsteinRadius`, `one_lt_bernsteinRadius_iff`,
  `mem_bernsteinEllipse_iff_bernsteinRadius_lt`: split-branch square root, Bernstein radius, and
  exact Bernstein ellipse characterization.

## Source correspondence

* `\label{ss:error_formulas_one_dimension}`, `\eqref{eq:R2_curve}`–`\eqref{eq:En}`,
  `\eqref{eq:geom_fac}`, lines 359–360, lines 1734–1735.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Interval

namespace Papers.arxiv_2609_11778

/-! ### 1. Curve squared-distance and scalar line potentials -/

/-- Squared Euclidean distance $R_{\vec{y}}^2(t, \vec{x}) = \sum_{i=1}^3 (y_i(t) - x_i)^2$. -/
noncomputable def curveSqDist (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ := ∑ i : Fin 3, (y t i - x i) ^ 2

/-- Definitional sum formula for `curveSqDist`. -/
theorem curveSqDist_def (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : curveSqDist y x t = ∑ i : Fin 3, (y t i - x i) ^ 2 := rfl

/-- Identification of `curveSqDist` with `‖y t - x‖ ^ 2`. -/
@[simp, grind =]
theorem curveSqDist_eq_norm_sq (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : curveSqDist y x t = ‖y t - x‖ ^ 2 := by
  rw [curveSqDist_def, EuclideanSpace.real_norm_sq_eq]; rfl

/-- The squared distance `curveSqDist` is nonnegative. -/
theorem curveSqDist_nonneg (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : 0 ≤ curveSqDist y x t := by rw [curveSqDist_eq_norm_sq]; exact sq_nonneg _

/-- `curveSqDist y x t` vanishes if and only if `y t = x`. -/
@[grind =]
theorem curveSqDist_eq_zero_iff (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : curveSqDist y x t = 0 ↔ y t = x := by
  rw [curveSqDist_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- `curveSqDist y x t` is strictly positive if and only if `y t ≠ x`. -/
theorem curveSqDist_pos_iff (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : 0 < curveSqDist y x t ↔ y t ≠ x := by
  rw [lt_iff_le_and_ne, and_iff_right (curveSqDist_nonneg y x t), ne_comm, Ne,
    curveSqDist_eq_zero_iff]

/-- Continuity of `curveSqDist y x` on `s` when `y` is continuous on `s`. -/
theorem continuousOn_curveSqDist {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} (hy : ContinuousOn y s) :
    ContinuousOn (curveSqDist y x) s :=
  (((hy.sub continuousOn_const).norm).pow 2).congr fun t _ ↦ curveSqDist_eq_norm_sq y x t

/-- Complexified curve squared distance $\sum_{i=1}^3 (y_i(t) - x_i)^2$ for `t : ℂ`. -/
noncomputable def curveSqDistComplex (y : ℂ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℂ) : ℂ := ∑ i : Fin 3, (y t i - (x i : ℂ)) ^ 2

/-- Definitional sum formula for `curveSqDistComplex`. -/
theorem curveSqDistComplex_def (y : ℂ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℂ) :
    curveSqDistComplex y x t = ∑ i : Fin 3, (y t i - (x i : ℂ)) ^ 2 := rfl

/-- Agreement of `curveSqDistComplex` with `curveSqDist` on real
parameters when `y` extends `yReal`. -/
theorem curveSqDistComplex_ofReal {y : ℂ → Fin 3 → ℂ} {yReal : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ (t : ℝ) (i : Fin 3), y (t : ℂ) i = (yReal t i : ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    curveSqDistComplex y x (t : ℂ) = (curveSqDist yReal x t : ℂ) := by
  rw [curveSqDistComplex_def, curveSqDist_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hy t i]; push_cast; rfl

/-- Conjugate symmetry of `curveSqDistComplex` for real-symmetric curves `y`. -/
theorem curveSqDistComplex_conj {y : ℂ → Fin 3 → ℂ}
    (hy : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℂ) :
    curveSqDistComplex y x (starRingEnd ℂ t) = starRingEnd ℂ (curveSqDistComplex y x t) := by
  rw [curveSqDistComplex_def, curveSqDistComplex_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hy t i, map_pow, map_sub, Complex.conj_ofReal]

/-- Conjugate-pair zero equivalence for `curveSqDistComplex` on real-symmetric
curves. -/
theorem curveSqDistComplex_conj_eq_zero_iff {y : ℂ → Fin 3 → ℂ}
    (hy : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℂ) :
    curveSqDistComplex y x (starRingEnd ℂ t) = 0 ↔ curveSqDistComplex y x t = 0 := by
  rw [curveSqDistComplex_conj hy x t, map_eq_zero]

/-- Integrand $v_p(t) = g(t) / (R_{\vec{y}}^2(t, \vec{x}))^p$ of a scalar line potential. -/
noncomputable def linePotentialIntegrand (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t / (curveSqDist y x t) ^ p

/-- Definitional formula for `linePotentialIntegrand`. -/
theorem linePotentialIntegrand_def (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linePotentialIntegrand y x p g t = g t / (curveSqDist y x t) ^ p := rfl

/-- Nonnegativity of `linePotentialIntegrand` when `0 ≤ g t`. -/
theorem linePotentialIntegrand_nonneg (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) {g : ℝ → ℝ} {t : ℝ} (hg : 0 ≤ g t) :
    0 ≤ linePotentialIntegrand y x p g t :=
  div_nonneg hg (Real.rpow_nonneg (curveSqDist_nonneg y x t) p)

/-- Continuity of `linePotentialIntegrand` on `s` when `x` lies off `y`. -/
theorem continuousOn_linePotentialIntegrand {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (p : ℝ) {g : ℝ → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s) (hg : ContinuousOn g s) (hoff : ∀ t ∈ s, y t ≠ x) :
    ContinuousOn (linePotentialIntegrand y x p g) s := by
  have hrpow : ContinuousOn (fun t ↦ (curveSqDist y x t) ^ p) s :=
    (continuousOn_curveSqDist hy).rpow_const fun t ht ↦
      Or.inl ((curveSqDist_pos_iff y x t).mpr (hoff t ht)).ne'
  exact (hg.div hrpow fun t ht ↦
    (Real.rpow_pos_of_pos ((curveSqDist_pos_iff y x t).mpr (hoff t ht)) p).ne').congr
    fun t _ ↦ linePotentialIntegrand_def y x p g t

/-- Interval integrability of `linePotentialIntegrand` on `a..b`. -/
theorem intervalIntegrable_linePotentialIntegrand {a b : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (p : ℝ) {g : ℝ → ℝ} (hy : ContinuousOn y (Set.uIcc a b))
    (hg : ContinuousOn g (Set.uIcc a b)) (hoff : ∀ t ∈ Set.uIcc a b, y t ≠ x) :
    IntervalIntegrable (linePotentialIntegrand y x p g) MeasureTheory.volume a b :=
  (continuousOn_linePotentialIntegrand p hy hg hoff).intervalIntegrable

/-- Exact scalar line potential integral $I[v_p](\vec{x}) = \int_a^b v_p(t)\,dt$. -/
noncomputable def linePotentialIntegral (a b : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, linePotentialIntegrand y x p g t

/-- Definitional integral formula for `linePotentialIntegral`. -/
theorem linePotentialIntegral_def (a b : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) :
    linePotentialIntegral a b y x p g = ∫ t in a..b, linePotentialIntegrand y x p g t := rfl

/-- $n$-point quadrature approximation $Q_n[v] = \sum_{i=1}^n v(t_i) w_i$. -/
noncomputable def lineQuadApprox {n : ℕ} (nodes weights : Fin n → ℝ) (v : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, v (nodes i) * weights i

/-- Definitional finite-sum formula for `lineQuadApprox`. -/
theorem lineQuadApprox_def {n : ℕ} (nodes weights : Fin n → ℝ) (v : ℝ → ℝ) :
    lineQuadApprox nodes weights v = ∑ i : Fin n, v (nodes i) * weights i := rfl

@[simp, grind =]
theorem lineQuadApprox_zero {n : ℕ} (nodes weights : Fin n → ℝ) :
    lineQuadApprox nodes weights (fun _ ↦ 0) = 0 := by simp [lineQuadApprox_def]

/-- Line-potential quadrature error $E_{n,p}[g] = |I[v_p] - Q_n[v_p]|$. -/
noncomputable def lineQuadError (a b : ℝ) {n : ℕ} (nodes weights : Fin n → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) : ℝ :=
  |linePotentialIntegral a b y x p g -
    lineQuadApprox nodes weights (linePotentialIntegrand y x p g)|

/-- Definitional formula for `lineQuadError`. -/
theorem lineQuadError_def (a b : ℝ) {n : ℕ} (nodes weights : Fin n → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) :
    lineQuadError a b nodes weights y x p g = |linePotentialIntegral a b y x p g -
      lineQuadApprox nodes weights (linePotentialIntegrand y x p g)| := rfl

/-- `lineQuadError` is nonnegative. -/
theorem lineQuadError_nonneg (a b : ℝ) {n : ℕ} (nodes weights : Fin n → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ) (g : ℝ → ℝ) :
    0 ≤ lineQuadError a b nodes weights y x p g := abs_nonneg _

/-! ### 2. Geometry factor and simple-root limit -/

/-- Geometry factor $G(w) = \bigl(2 (\vec{y}(w) - \vec{x}) \cdot \vec{y}'(w)\bigr)^{-1}$. -/
noncomputable def curveGeomFactor (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (w : ℂ) : ℂ :=
  (2 * ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w)⁻¹

/-- Definitional formula for `curveGeomFactor`. -/
theorem curveGeomFactor_def (y : ℂ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (w : ℂ) :
    curveGeomFactor y x w =
      (2 * ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w)⁻¹ := rfl

/-- Complex derivative of `curveSqDistComplex` at a differentiable point `w`. -/
theorem hasDerivAt_curveSqDistComplex {y : ℂ → Fin 3 → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    {w : ℂ} (hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) w) :
    HasDerivAt (curveSqDistComplex y x)
      (2 * ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w) w := by
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun t ↦ (y t i - (x i : ℂ)) ^ 2)
      (2 * (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w) w := fun i ↦ by
    have hsub : HasDerivAt (fun t ↦ y t i - (x i : ℂ)) (deriv (fun t ↦ y t i) w) w := by
      simpa using (hy i).hasDerivAt.sub_const (x i : ℂ)
    convert hsub.fun_pow 2 using 1; ring
  change HasDerivAt (fun t ↦ ∑ i : Fin 3, (y t i - (x i : ℂ)) ^ 2) _ w
  convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i using 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Simple-root limit formula for the geometry factor**: at a simple root `w` of
`curveSqDistComplex y x`, $(t - w) / R_{\vec{y}}^2(t, \vec{x}) \to G(w)$ as $t \to w$. -/
theorem tendsto_sub_div_curveSqDistComplex_eq_curveGeomFactor {y : ℂ → Fin 3 → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} {w : ℂ}
    (hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) w)
    (hroot : curveSqDistComplex y x w = 0)
    (hsimple : ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w ≠ 0) :
    Filter.Tendsto (fun t : ℂ ↦ (t - w) / curveSqDistComplex y x t)
      (nhdsWithin w {w}ᶜ) (nhds (curveGeomFactor y x w)) := by
  have hslope := ((hasDerivAt_curveSqDistComplex (x := x) hy).tendsto_slope).congr fun t ↦ by
    rw [slope_def_field, hroot, sub_zero]
  exact (hslope.inv₀ (mul_ne_zero two_ne_zero hsimple)).congr fun t ↦ inv_div _ _

/-- Nonvanishing of `curveGeomFactor y x w` at a simple root. -/
theorem curveGeomFactor_ne_zero {y : ℂ → Fin 3 → ℂ} {x : EuclideanSpace ℝ (Fin 3)} {w : ℂ}
    (hsimple : ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w ≠ 0) :
    curveGeomFactor y x w ≠ 0 := by
  rw [curveGeomFactor_def]; exact inv_ne_zero (mul_ne_zero two_ne_zero hsimple)

private lemma deriv_conj_eq_conj_deriv {f : ℂ → ℂ}
    (hf_conj : ∀ t : ℂ, f (starRingEnd ℂ t) = starRingEnd ℂ (f t))
    {w : ℂ} (hf_diff : DifferentiableAt ℂ f w) :
    deriv f (starRingEnd ℂ w) = starRingEnd ℂ (deriv f w) := by
  have hconj_tend : Filter.Tendsto (starRingEnd ℂ)
      (nhdsWithin (starRingEnd ℂ w) {starRingEnd ℂ w}ᶜ) (nhdsWithin w {w}ᶜ) := by
    dsimp only [nhdsWithin]; rw [Filter.tendsto_inf]
    have hc : Filter.Tendsto (starRingEnd ℂ) (nhds (starRingEnd ℂ w)) (nhds w) := by
      simpa only [Complex.conj_conj] using Complex.continuous_conj.tendsto (starRingEnd ℂ w)
    refine ⟨hc.mono_left inf_le_left, ?_⟩
    rw [Filter.tendsto_principal]; filter_upwards [self_mem_nhdsWithin] with t ht htw
    exact ht (by simpa using congr_arg (starRingEnd ℂ) htw)
  have hcomp := (Complex.continuous_conj.tendsto (deriv f w)).comp
    (hf_diff.hasDerivAt.tendsto_slope.comp hconj_tend)
  exact (hasDerivAt_iff_tendsto_slope.mpr (hcomp.congr fun t ↦ by
    simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj,
      ← hf_conj])).deriv

/-- Conjugate symmetry of `curveGeomFactor` for real-symmetric curves. -/
theorem curveGeomFactor_conj {y : ℂ → Fin 3 → ℂ}
    (hy_conj : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    {x : EuclideanSpace ℝ (Fin 3)} {w : ℂ}
    (hy_diff : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) w) :
    curveGeomFactor y x (starRingEnd ℂ w) = starRingEnd ℂ (curveGeomFactor y x w) := by
  rw [curveGeomFactor_def, curveGeomFactor_def, map_inv₀, map_mul, map_ofNat, map_sum]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hy_conj w i, deriv_conj_eq_conj_deriv (fun t ↦ hy_conj t i) (hy_diff i),
      map_mul, map_sub, Complex.conj_ofReal]

/-- Conjugate norm invariance `‖G(w*)‖ = ‖G(w)‖` of `curveGeomFactor`. -/
theorem norm_curveGeomFactor_conj {y : ℂ → Fin 3 → ℂ}
    (hy_conj : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    {x : EuclideanSpace ℝ (Fin 3)} {w : ℂ}
    (hy_diff : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) w) :
    ‖curveGeomFactor y x (starRingEnd ℂ w)‖ = ‖curveGeomFactor y x w‖ := by
  rw [curveGeomFactor_conj hy_conj hy_diff, Complex.norm_conj]

/-! ### 3. Split-branch square root, Bernstein radius, and Joukowsky/Bernstein-ellipse bridge -/

/-- Split-branch square root $\sqrt{t+1}\sqrt{t-1}$ with branch cuts $-\pi < \arg(t \pm 1) \le
\pi$. -/
noncomputable def splitSqrtSubOne (t : ℂ) : ℂ := (t + 1) ^ (1 / 2 : ℂ) * (t - 1) ^ (1 / 2 : ℂ)

/-- Definitional product formula for `splitSqrtSubOne`. -/
theorem splitSqrtSubOne_def (t : ℂ) :
    splitSqrtSubOne t = (t + 1) ^ (1 / 2 : ℂ) * (t - 1) ^ (1 / 2 : ℂ) := rfl

@[simp, grind =]
theorem splitSqrtSubOne_one : splitSqrtSubOne 1 = 0 := by simp [splitSqrtSubOne_def]

@[simp, grind =]
theorem splitSqrtSubOne_neg_one : splitSqrtSubOne (-1) = 0 := by simp [splitSqrtSubOne_def]

/-- Squaring `splitSqrtSubOne t` yields $t^2 - 1$. -/
theorem splitSqrtSubOne_sq (t : ℂ) : (splitSqrtSubOne t) ^ 2 = t ^ 2 - 1 := by
  rw [splitSqrtSubOne_def, mul_pow, show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ from one_div 2,
    Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]; ring

/-- `splitSqrtSubOne t` vanishes if and only if $t = 1$ or $t = -1$. -/
theorem splitSqrtSubOne_eq_zero_iff (t : ℂ) : splitSqrtSubOne t = 0 ↔ t = 1 ∨ t = -1 := by
  have h12 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  rw [splitSqrtSubOne_def, mul_eq_zero, Complex.cpow_eq_zero_iff, Complex.cpow_eq_zero_iff]
  constructor
  · rintro (⟨ht, -⟩ | ⟨ht, -⟩)
    · exact Or.inr (eq_neg_of_add_eq_zero_left ht)
    · exact Or.inl (sub_eq_zero.mp ht)
  · rintro (rfl | rfl)
    · exact Or.inr ⟨sub_self 1, h12⟩
    · exact Or.inl ⟨neg_add_cancel 1, h12⟩

/-- Norm identity `‖splitSqrtSubOne t‖ ^ 2 = ‖t ^ 2 - 1‖`. -/
theorem norm_splitSqrtSubOne_sq (t : ℂ) : ‖splitSqrtSubOne t‖ ^ 2 = ‖t ^ 2 - 1‖ := by
  rw [← norm_pow, splitSqrtSubOne_sq]

/-- Conjugate norm invariance of `splitSqrtSubOne` everywhere on `ℂ`. -/
theorem norm_splitSqrtSubOne_conj (t : ℂ) :
    ‖splitSqrtSubOne (starRingEnd ℂ t)‖ = ‖splitSqrtSubOne t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_splitSqrtSubOne_sq,
    norm_splitSqrtSubOne_sq, show (starRingEnd ℂ t) ^ 2 - 1 = starRingEnd ℂ (t ^ 2 - 1) by
      rw [map_sub, map_pow, map_one], Complex.norm_conj]

private lemma ofReal_cpow_one_half_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow]

private lemma ofReal_cpow_one_half_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (-r) : ℂ) * Complex.I := by
  rw [Complex.ofReal_cpow_of_nonpos hr, ← Complex.ofReal_neg,
    ofReal_cpow_one_half_of_nonneg (neg_nonneg.mpr hr),
    show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- On `[-1, 1]`, `splitSqrtSubOne (x : ℂ)` evaluates to $i\sqrt{1 - x^2}$. -/
theorem splitSqrtSubOne_ofReal_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    splitSqrtSubOne (x : ℂ) = (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I := by
  have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
  rw [splitSqrtSubOne_def, show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg hx1, ofReal_cpow_one_half_of_nonpos (by linarith [hx.2]),
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hx1,
    show (x + 1) * -(x - 1) = 1 - x ^ 2 by ring]

/-- Branch-cut benchmark at $t = -2$: `splitSqrtSubOne (-2) = -√3`. -/
theorem splitSqrtSubOne_neg_two : splitSqrtSubOne (-2) = -(Real.sqrt 3 : ℂ) := by
  rw [splitSqrtSubOne_def, show (-2 + 1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; ring,
    show (-2 - 1 : ℂ) = ((-3 : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_one_half_of_nonpos (by norm_num), ofReal_cpow_one_half_of_nonpos (by norm_num)]
  norm_num
  calc Complex.I * ((Real.sqrt 3 : ℂ) * Complex.I)
      = (Real.sqrt 3 : ℂ) * (Complex.I * Complex.I) := by ring
    _ = -(Real.sqrt 3 : ℂ) := by rw [Complex.I_mul_I, mul_neg_one]

/-- The Bernstein radius $\varrho(t) = |t + \sqrt{t+1}\sqrt{t-1}|$. -/
noncomputable def bernsteinRadius (t : ℂ) : ℝ := ‖t + splitSqrtSubOne t‖

/-- Definitional formula for `bernsteinRadius`. -/
theorem bernsteinRadius_def (t : ℂ) : bernsteinRadius t = ‖t + splitSqrtSubOne t‖ := rfl

private lemma joukowsky_branch_factor {w : ℂ} (hw_gt : 1 < ‖w‖)
    (hw_sign : 0 < w.re ∨ (w.re = 0 ∧ 0 < w.im)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (Complex.joukowsky (w ^ 2) + (ε : ℂ)) ^ (1 / 2 : ℂ) =
      (w + (ε : ℂ) * w⁻¹) / (Real.sqrt 2 : ℂ) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw_gt).ne'
  have hr_gt : 1 < Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]; exact one_lt_pow₀ hw_gt two_ne_zero
  have hr_pos : 0 < Complex.normSq w := zero_lt_one.trans hr_gt
  have hinv_lt : (Complex.normSq w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  let u : ℂ := (w + (ε : ℂ) * w⁻¹) / (Real.sqrt 2 : ℂ)
  have h1p : 0 < 1 + ε * (Complex.normSq w)⁻¹ := by
    rcases hε with rfl | rfl <;> linarith [inv_pos.mpr hr_pos]
  have h1m : 0 < 1 - ε * (Complex.normSq w)⁻¹ := by
    rcases hε with rfl | rfl <;> linarith [inv_pos.mpr hr_pos]
  have hu_re : u.re = w.re * (1 + ε * (Complex.normSq w)⁻¹) / Real.sqrt 2 := by
    dsimp [u]
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.inv_re]; ring
  have hu_im : u.im = w.im * (1 - ε * (Complex.normSq w)⁻¹) / Real.sqrt 2 := by
    dsimp [u]
    rw [Complex.div_ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.inv_im]; ring
  have hu_arg : -(Real.pi / 2) < u.arg ∧ u.arg ≤ Real.pi / 2 := by
    rcases hw_sign with hre | ⟨hre, him⟩
    · have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hu_re]; positivity))
      exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    · rw [Complex.arg_eq_pi_div_two_iff.mpr
        ⟨by rw [hu_re, hre, zero_mul, zero_div], by rw [hu_im]; positivity⟩]
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hu_sq : u ^ 2 = Complex.joukowsky (w ^ 2) + (ε : ℂ) := by
    have hε_sq : (ε : ℂ) ^ 2 = 1 := by
      exact_mod_cast (by rcases hε with rfl | rfl <;> norm_num : ε ^ 2 = 1)
    dsimp [u]; rw [Complex.joukowsky_def, div_pow, hsq2, add_sq, mul_pow, inv_pow, hε_sq,
      mul_assoc 2 w ((ε : ℂ) * w⁻¹), mul_left_comm w (ε : ℂ) w⁻¹, mul_inv_cancel₀ hw0]; ring
  rw [← hu_sq, show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ from one_div 2]
  exact Complex.pow_cpow_ofNat_inv hu_arg.1 hu_arg.2

/-- **Outer Joukowsky inverse theorem**: for every `z : ℂ` with `1 < ‖z‖`,
$J(z) + \sqrt{J(z)+1}\sqrt{J(z)-1} = z$. -/
theorem joukowsky_add_splitSqrtSubOne_joukowsky {z : ℂ} (hz : 1 < ‖z‖) :
    Complex.joukowsky z + splitSqrtSubOne (Complex.joukowsky z) = z := by
  let w : ℂ := z ^ (1 / 2 : ℂ)
  have hw_sq : w ^ 2 = z := by
    dsimp [w]; rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ from one_div 2]
    exact Complex.cpow_ofNat_inv_pow z 2
  have hw_norm_sq : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hw_sq]
  have hw_norm_gt : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw_norm_gt).ne'
  have hw_arg : -(Real.pi / 2) < w.arg ∧ w.arg ≤ Real.pi / 2 := by
    have hw_trig : w = (Real.sqrt ‖z‖ : ℂ) *
        (Real.cos (z.arg / 2) + Real.sin (z.arg / 2) * Complex.I) := by
      dsimp [w]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.cpow_ofReal,
        ← Real.sqrt_eq_rpow]; push_cast; ring_nf
    have hz_arg := Complex.arg_mem_Ioc z
    have harg_eq : w.arg = z.arg / 2 := by
      rw [hw_trig, Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (zero_lt_one.trans hz))
        ⟨by linarith [hz_arg.1, Real.pi_pos], by linarith [hz_arg.2, Real.pi_pos]⟩
    rw [harg_eq]; exact ⟨by linarith [hz_arg.1], by linarith [hz_arg.2]⟩
  have hw_sign : 0 < w.re ∨ (w.re = 0 ∧ 0 < w.im) := by
    have h1 := Complex.neg_pi_div_two_lt_arg_iff.mp hw_arg.1
    have h2 := Complex.arg_le_pi_div_two_iff.mp hw_arg.2
    rcases lt_trichotomy w.re 0 with hre | hre | hre
    · exfalso; rcases h1 with hpos | him1 <;> rcases h2 with hpos2 | him2 <;> linarith
    · refine Or.inr ⟨hre, ?_⟩
      rcases h1 with hpos | him1
      · linarith
      · exact lt_of_le_of_ne him1 fun h0 ↦ hw0 (Complex.ext hre h0.symm)
    · exact Or.inl hre
  have h1 := joukowsky_branch_factor hw_norm_gt hw_sign (ε := 1) (Or.inl rfl)
  have h2 := joukowsky_branch_factor hw_norm_gt hw_sign (ε := -1) (Or.inr rfl)
  rw [hw_sq, Complex.ofReal_one, one_mul] at h1
  rw [hw_sq, Complex.ofReal_neg, Complex.ofReal_one, ← sub_eq_add_neg, neg_one_mul,
    ← sub_eq_add_neg] at h2
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [splitSqrtSubOne_def, h1, h2, Complex.joukowsky_def, div_mul_div_comm, ← sq, hsq2, ← hw_sq,
    ← inv_pow]; ring

/-- On `1 < ‖z‖`, the Bernstein radius of `Complex.joukowsky z` equals `‖z‖`. -/
theorem bernsteinRadius_joukowsky {z : ℂ} (hz : 1 < ‖z‖) :
    bernsteinRadius (Complex.joukowsky z) = ‖z‖ := by
  rw [bernsteinRadius_def, joukowsky_add_splitSqrtSubOne_joukowsky hz]

/-- Algebraic inverse identity $(t + \sqrt{t+1}\sqrt{t-1})(t - \sqrt{t+1}\sqrt{t-1}) = 1$. -/
theorem add_splitSqrtSubOne_mul_sub_splitSqrtSubOne (t : ℂ) :
    (t + splitSqrtSubOne t) * (t - splitSqrtSubOne t) = 1 := by
  calc (t + splitSqrtSubOne t) * (t - splitSqrtSubOne t) = t ^ 2 - (splitSqrtSubOne t) ^ 2 := by
        ring
    _ = 1 := by rw [splitSqrtSubOne_sq]; ring

/-- For every `t : ℂ`, `Complex.joukowsky (t + splitSqrtSubOne t) = t`. -/
theorem joukowsky_add_splitSqrtSubOne (t : ℂ) : Complex.joukowsky (t + splitSqrtSubOne t) = t := by
  have hinv : (t + splitSqrtSubOne t)⁻¹ = t - splitSqrtSubOne t :=
    inv_eq_of_mul_eq_one_right (add_splitSqrtSubOne_mul_sub_splitSqrtSubOne t)
  rw [Complex.joukowsky_def, hinv]; ring

/-- On `[-1, 1]`, the Bernstein radius equals `1`. -/
theorem bernsteinRadius_ofReal_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    bernsteinRadius (x : ℂ) = 1 := by
  rw [bernsteinRadius_def, splitSqrtSubOne_ofReal_Icc hx]
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hnsq : Complex.normSq ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I) = 1 := by
    rw [Complex.normSq_apply]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]; nlinarith [Real.sq_sqrt h1x]
  rw [Complex.norm_def, hnsq, Real.sqrt_one]

/-- For every `t : ℂ`, `1 ≤ bernsteinRadius t`. -/
theorem one_le_bernsteinRadius (t : ℂ) : 1 ≤ bernsteinRadius t := by
  let z : ℂ := t + splitSqrtSubOne t
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one (add_splitSqrtSubOne_mul_sub_splitSqrtSubOne t)
  by_contra! hlt; change ‖z‖ < 1 at hlt
  have hzinv_gt : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hlt
  have hinv := joukowsky_add_splitSqrtSubOne_joukowsky hzinv_gt
  rw [Complex.joukowsky_inv, joukowsky_add_splitSqrtSubOne] at hinv
  have hnorm_eq : ‖z‖ = ‖z⁻¹‖ := congrArg norm hinv
  linarith

/-- `1 < bernsteinRadius t` iff `t` lies outside `[-1, 1]`. -/
theorem one_lt_bernsteinRadius_iff (t : ℂ) :
    1 < bernsteinRadius t ↔ t ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  constructor
  · rintro hgt ⟨x, hx, rfl⟩; rw [bernsteinRadius_ofReal_Icc hx] at hgt; exact lt_irrefl 1 hgt
  · intro hnot; refine lt_of_le_of_ne (one_le_bernsteinRadius t) fun heq ↦ hnot ?_
    rw [← Complex.image_joukowsky_sphere_one]
    exact ⟨t + splitSqrtSubOne t, mem_sphere_zero_iff_norm.mpr heq.symm,
      joukowsky_add_splitSqrtSubOne t⟩

/-- Conjugate symmetry `bernsteinRadius (starRingEnd ℂ t) = bernsteinRadius t`. -/
theorem bernsteinRadius_conj (t : ℂ) : bernsteinRadius (starRingEnd ℂ t) = bernsteinRadius t := by
  by_cases ht : t ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  · rcases ht with ⟨x, _, rfl⟩; rw [Complex.conj_ofReal]
  · have hz_gt : 1 < ‖t + splitSqrtSubOne t‖ := (one_lt_bernsteinRadius_iff t).mpr ht
    rw [← show Complex.joukowsky (starRingEnd ℂ (t + splitSqrtSubOne t)) = starRingEnd ℂ t by
      rw [Complex.joukowsky_conj, joukowsky_add_splitSqrtSubOne],
      bernsteinRadius_joukowsky (by rwa [Complex.norm_conj]), Complex.norm_conj]; rfl

/-- Sign-reversal symmetry `bernsteinRadius (-t) = bernsteinRadius t`. -/
theorem bernsteinRadius_neg (t : ℂ) : bernsteinRadius (-t) = bernsteinRadius t := by
  by_cases ht : t ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  · rcases ht with ⟨x, hx, rfl⟩; rw [← Complex.ofReal_neg, bernsteinRadius_ofReal_Icc hx,
      bernsteinRadius_ofReal_Icc ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  · have hz_gt : 1 < ‖t + splitSqrtSubOne t‖ := (one_lt_bernsteinRadius_iff t).mpr ht
    rw [← show Complex.joukowsky (-(t + splitSqrtSubOne t)) = -t by
      rw [Complex.joukowsky_neg, joukowsky_add_splitSqrtSubOne],
      bernsteinRadius_joukowsky (by rwa [norm_neg]), norm_neg]; rfl

/-- **Exact Bernstein ellipse characterization**: for `ρ > 1` and `t : ℂ`,
`t ∈ Complex.bernsteinEllipse ρ` if and only if `bernsteinRadius t < ρ`. -/
theorem mem_bernsteinEllipse_iff_bernsteinRadius_lt {ρ : ℝ} (hρ : 1 < ρ) (t : ℂ) :
    t ∈ Complex.bernsteinEllipse ρ ↔ bernsteinRadius t < ρ := by
  constructor
  · intro ht; by_cases hseg : t ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    · rcases hseg with ⟨x, hx, rfl⟩; rwa [bernsteinRadius_ofReal_Icc hx]
    · obtain ⟨z, ⟨hz1, hzρ⟩, hzt⟩ := (Complex.bijOn_joukowsky_annulus hρ).surjOn ⟨ht, hseg⟩
      rw [← hzt, bernsteinRadius_joukowsky hz1]; exact hzρ
  · intro hlt; rw [← joukowsky_add_splitSqrtSubOne t]
    exact Complex.joukowsky_mem_bernsteinEllipse
      ((inv_lt_one_of_one_lt₀ hρ).trans_le (one_le_bernsteinRadius t)) hlt

/-- Branch-cut benchmark at $t = -2$: `bernsteinRadius (-2) = 2 + √3`. -/
theorem bernsteinRadius_neg_two : bernsteinRadius (-2) = 2 + Real.sqrt 3 := by
  rw [bernsteinRadius_def, splitSqrtSubOne_neg_two,
    show (-2 : ℂ) + -(Real.sqrt 3 : ℂ) = -((2 + Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- At the branch-cut point $t = -2$, `1 < bernsteinRadius (-2)`. -/
theorem one_lt_bernsteinRadius_neg_two : 1 < bernsteinRadius (-2) := by
  rw [bernsteinRadius_neg_two]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]


end Papers.arxiv_2609_11778
