module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.QuadraticEnergy
public import Papers.arxiv_2610_36198.QuadraticGreenLagrange

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Parametric Relation for the Quadratic Green–Lagrange Solitary Wave

Formalizes the explicit parametric representation `\xi \mapsto (z(\xi), f(\xi))` of the
quadratic Green–Lagrange compressive solitary wave for `\frac{1}{2} < \theta < 1` (Section 4.2.1),
including the derivative formula `z'(\xi) = \frac{2}{\sqrt{1-\theta^2}}\sqrt{\kappa/\mu}\,f(\xi)`,
strict monotonicity and bijectivity of `z`, qualitative properties of `f`, and exact matching with
the unique centered compressive solitary wave `centeredStrainProfile` / `centeredStretchProfile`,
from R. S. Hallyburton, I. Giorgio, and C. Rodriguez, *One-dimensional second-gradient elasticity:
pantograph-inspired energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `quadGLParamOmega`, `quadGLParamZ`, `quadGLParamF`: auxiliary parameter `\omega`, spatial
  coordinate `z(\xi)`, and stretch coordinate `f(\xi)`.
* `hasDerivAt_quadGLParamZ`, `quadGLParamF_properties`, `quadGLParamZ_strictMono_bijective`:
  derivative identity, qualitative stretch bounds/limits, and global bijectivity of `z`.
* `quadGLParam_matches_solitary_wave`: proof that the inverse-parameterized profile satisfies
  the universal first integral and coincides identically with the unique centered compressive
  solitary wave.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.2.1
(lines 1350–1367).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter Set Topology

/-! ### Section 4.2.1: Explicit Parametric Relation for Quadratic Green–Lagrange -/

/-- Auxiliary parameter `\omega := \sqrt{(1 - \theta) / (1 + \theta)}` for the explicit
parametric representation of the quadratic Green–Lagrange solitary wave. -/
noncomputable def quadGLParamOmega (θ : ℝ) : ℝ :=
  Real.sqrt ((1 - θ) / (1 + θ))

lemma quadGLParamOmega_def (θ : ℝ) :
    quadGLParamOmega θ = Real.sqrt ((1 - θ) / (1 + θ)) := by
  rfl

/-- Explicit spatial coordinate `z(\xi)` in the parametric representation of the quadratic
Green–Lagrange compressive solitary wave. -/
noncomputable def quadGLParamZ (κ μ θ ξ : ℝ) : ℝ :=
  Real.sqrt (κ / μ) *
    (2 * ξ / Real.sqrt (1 - θ ^ 2) - 4 * Real.artanh (quadGLParamOmega θ * Real.tanh ξ))

lemma quadGLParamZ_def (κ μ θ ξ : ℝ) :
    quadGLParamZ κ μ θ ξ =
      Real.sqrt (κ / μ) *
        (2 * ξ / Real.sqrt (1 - θ ^ 2) - 4 * Real.artanh (quadGLParamOmega θ * Real.tanh ξ)) := by
  rfl

/-- Explicit stretch coordinate `f(\xi)` in the parametric representation of the quadratic
Green–Lagrange compressive solitary wave. -/
noncomputable def quadGLParamF (θ ξ : ℝ) : ℝ :=
  1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ))

lemma quadGLParamF_def (θ ξ : ℝ) :
    quadGLParamF θ ξ = 1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ)) := by
  rfl

private lemma hasDerivAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have heq : Real.artanh =ᶠ[𝓝 x] fun y ↦ 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id' x).const_add 1
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  have h1_pos : 0 < 1 + x := by linarith [hx.1]
  have h2_pos : 0 < 1 - x := by linarith [hx.2]
  have hdiv : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    h1.div h2 h2_pos.ne'
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y)))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
    hdiv.log (div_pos h1_pos h2_pos).ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (1 / (1 - x ^ 2)) x := by
    convert hlog.const_mul (1 / 2) using 1
    have hne1 : 1 + x ≠ 0 := h1_pos.ne'
    have hne2 : 1 - x ≠ 0 := h2_pos.ne'
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hne1, hne2, hne3]
    ring
  exact hmul.congr_of_eventuallyEq heq

private lemma contDiffOn_artanh_Ioo : ContDiffOn ℝ (⊤ : ℕ∞) Real.artanh (Ioo (-1) 1) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (1 + y) / (1 - y)) (Ioo (-1) 1) :=
    (contDiffOn_const.add contDiffOn_id).div (contDiffOn_const.sub contDiffOn_id)
      (fun y hy ↦ by linarith [hy.2])
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (Ioo (-1) 1) :=
    contDiffOn_const.mul (h1.log fun y hy ↦
      (div_pos (by linarith [hy.1]) (by linarith [hy.2])).ne')
  exact h2.congr fun y hy ↦ Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

private lemma quadGLParamOmega_mem_Ioo {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) :
    0 < quadGLParamOmega θ ∧ quadGLParamOmega θ < 1 := by
  rw [quadGLParamOmega_def]
  have hpos : 0 < (1 - θ) / (1 + θ) := div_pos (by linarith) (by linarith)
  have hlt : (1 - θ) / (1 + θ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt' one_pos).mpr (by linarith)⟩

private lemma omega_mul_tanh_mem_Ioo {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) (ξ : ℝ) :
    quadGLParamOmega θ * Real.tanh ξ ∈ Ioo (-1) 1 := by
  obtain ⟨hω0, hω1⟩ := quadGLParamOmega_mem_Ioo hθ_lo hθ_hi
  have ht : Real.tanh ξ ∈ Ioo (-1) 1 := Real.tanh_bijOn.mapsTo (mem_univ ξ)
  constructor <;> nlinarith [ht.1, ht.2]

private lemma cosh_double_eq (ξ : ℝ) :
    Real.cosh (2 * ξ) = Real.cosh ξ ^ 2 + Real.sinh ξ ^ 2 := by
  rw [two_mul, Real.cosh_add, sq, sq]

private lemma denom_param_pos {θ : ℝ} (hθ_lo : 1 / 2 < θ) (ξ : ℝ) :
    0 < 1 + θ * Real.cosh (2 * ξ) := by
  have hc : 1 ≤ Real.cosh (2 * ξ) := Real.one_le_cosh (2 * ξ)
  nlinarith

/-- Derivative formula for the parametric spatial coordinate:
`z'(\xi) = \frac{2}{\sqrt{1-\theta^2}}\sqrt{\frac{\kappa}{\mu}}\, f(\xi)`. -/
theorem hasDerivAt_quadGLParamZ {κ μ θ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) (ξ : ℝ) :
    HasDerivAt (quadGLParamZ κ μ θ)
      (2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ ξ) ξ := by
  have hfun : quadGLParamZ κ μ θ = fun x ↦
      Real.sqrt (κ / μ) *
        (2 * x / Real.sqrt (1 - θ ^ 2) - 4 * Real.artanh (quadGLParamOmega θ * Real.tanh x)) :=
    funext (quadGLParamZ_def κ μ θ)
  rw [hfun]
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  have hs1θ : 0 < Real.sqrt (1 - θ ^ 2) := Real.sqrt_pos.mpr h1θ
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x / Real.sqrt (1 - θ ^ 2))
      (2 / Real.sqrt (1 - θ ^ 2)) ξ := by
    simpa only [mul_one] using ((hasDerivAt_id' ξ).const_mul 2).div_const (Real.sqrt (1 - θ ^ 2))
  have htanh : HasDerivAt Real.tanh (1 / Real.cosh ξ ^ 2) ξ := by
    have hteq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [hteq]
    convert (Real.hasDerivAt_sinh ξ).div (Real.hasDerivAt_cosh ξ) (Real.cosh_pos ξ).ne' using 1
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  have harg : HasDerivAt (fun x ↦ quadGLParamOmega θ * Real.tanh x)
      (quadGLParamOmega θ * (1 / Real.cosh ξ ^ 2)) ξ :=
    htanh.const_mul (quadGLParamOmega θ)
  have hartanh : HasDerivAt (fun x ↦ Real.artanh (quadGLParamOmega θ * Real.tanh x))
      (1 / (1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2) *
        (quadGLParamOmega θ * (1 / Real.cosh ξ ^ 2))) ξ := by
    have hcomp := (hasDerivAt_artanh_of_mem_Ioo (omega_mul_tanh_mem_Ioo hθ_lo hθ_hi ξ)).comp ξ harg
    exact hcomp
  have hsub := (hlin.sub (hartanh.const_mul 4)).const_mul (Real.sqrt (κ / μ))
  convert hsub using 1
  have hω_sq : (quadGLParamOmega θ) ^ 2 = (1 - θ) / (1 + θ) := by
    rw [quadGLParamOmega_def, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  have hω_mul : quadGLParamOmega θ * (1 + θ) = Real.sqrt (1 - θ ^ 2) := by
    have hpos : 0 < 1 + θ := by linarith
    have hsq : (quadGLParamOmega θ * (1 + θ)) ^ 2 = (Real.sqrt (1 - θ ^ 2)) ^ 2 := by
      rw [mul_pow, hω_sq, Real.sq_sqrt h1θ.le]
      field_simp [hpos.ne']
      ring
    have hlhs_nonneg : 0 ≤ quadGLParamOmega θ * (1 + θ) :=
      mul_nonneg (quadGLParamOmega_mem_Ioo hθ_lo hθ_hi).1.le hpos.le
    nlinarith [sq_nonneg (quadGLParamOmega θ * (1 + θ) - Real.sqrt (1 - θ ^ 2)),
      Real.sqrt_nonneg (1 - θ ^ 2)]
  have hcosh_ne : Real.cosh ξ ≠ 0 := (Real.cosh_pos ξ).ne'
  have h1plus_ne : 1 + θ ≠ 0 := by linarith
  have hden_ne : 1 + θ * Real.cosh (2 * ξ) ≠ 0 := (denom_param_pos hθ_lo ξ).ne'
  have hden_id : (1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2) * Real.cosh ξ ^ 2 =
      (1 + θ * Real.cosh (2 * ξ)) / (1 + θ) := by
    rw [mul_pow, hω_sq, Real.tanh_eq_sinh_div_cosh, div_pow, cosh_double_eq]
    have hcs : Real.cosh ξ ^ 2 - Real.sinh ξ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
    field_simp [hcosh_ne, h1plus_ne]
    nlinarith [hcs]
  have hden1_ne : 1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden_id
    have hpos_r : 0 < (1 + θ * Real.cosh (2 * ξ)) / (1 + θ) :=
      div_pos (denom_param_pos hθ_lo ξ) (by linarith)
    linarith
  have hsimp_term : 1 / (1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2) *
      (quadGLParamOmega θ * (1 / Real.cosh ξ ^ 2)) =
      Real.sqrt (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ)) := by
    have h1 : 1 / (1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2) *
        (quadGLParamOmega θ * (1 / Real.cosh ξ ^ 2)) =
        quadGLParamOmega θ / ((1 - (quadGLParamOmega θ * Real.tanh ξ) ^ 2) * Real.cosh ξ ^ 2) := by
      field_simp [hden1_ne, hcosh_ne]
    rw [h1, hden_id, div_div_eq_mul_div, hω_mul]
  rw [hsimp_term, quadGLParamF_def]
  have hsq_s1θ : Real.sqrt (1 - θ ^ 2) ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt h1θ.le
  have _ := hκ; have _ := hμ
  field_simp [hs1θ.ne', hden_ne]
  nlinarith [hsq_s1θ]

/-- Qualitative properties of the parametric stretch coordinate `f(\xi)`:
minimum value `f(0) = 2\theta - 1`, evenness, bounds `2\theta - 1 \le f(\xi) < 1`, and asymptotic
limit `f(\xi) \to 1` as `|\xi| \to \infty`. -/
theorem quadGLParamF_properties {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) :
    quadGLParamF θ 0 = 2 * θ - 1 ∧
    (∀ ξ, quadGLParamF θ (-ξ) = quadGLParamF θ ξ) ∧
    (∀ ξ, 2 * θ - 1 ≤ quadGLParamF θ ξ ∧ quadGLParamF θ ξ < 1) ∧
    Tendsto (quadGLParamF θ) (cocompact ℝ) (𝓝 1) := by
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadGLParamF_def, mul_zero, Real.cosh_zero, mul_one]
    have hne : 1 + θ ≠ 0 := by linarith
    field_simp [hne]; ring
  · intro ξ
    rw [quadGLParamF_def, quadGLParamF_def, mul_neg, Real.cosh_neg]
  · intro ξ
    rw [quadGLParamF_def]
    have hden_ge : 1 + θ ≤ 1 + θ * Real.cosh (2 * ξ) := by
      have hc : 1 ≤ Real.cosh (2 * ξ) := Real.one_le_cosh (2 * ξ)
      nlinarith
    have hden_pos : 0 < 1 + θ * Real.cosh (2 * ξ) := denom_param_pos hθ_lo ξ
    constructor
    · have hdiv_le : 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ)) ≤
          2 * (1 - θ ^ 2) / (1 + θ) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hden_ge
      have hval : 2 * (1 - θ ^ 2) / (1 + θ) = 2 * (1 - θ) := by
        have hne : 1 + θ ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    · linarith [div_pos (show 0 < 2 * (1 - θ ^ 2) by linarith) hden_pos]
  · have hcosh_top : Tendsto (fun ξ : ℝ ↦ Real.cosh (2 * ξ)) (cocompact ℝ) atTop := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      constructor
      · have h1 : Tendsto (fun ξ : ℝ ↦ Real.exp (-2 * ξ) / 2) atBot atTop := by
          have hlin : Tendsto (fun ξ : ℝ ↦ -2 * ξ) atBot atTop :=
            Tendsto.const_mul_atBot_of_neg (by norm_num) tendsto_id
          exact (Real.tendsto_exp_atTop.comp hlin).atTop_div_const two_pos
        exact tendsto_atTop_mono (fun ξ ↦ by
          rw [Real.cosh_eq, neg_mul]
          linarith [Real.exp_pos (2 * ξ)]) h1
      · have h1 : Tendsto (fun ξ : ℝ ↦ Real.exp (2 * ξ) / 2) atTop atTop := by
          have hlin : Tendsto (fun ξ : ℝ ↦ 2 * ξ) atTop atTop :=
            Tendsto.const_mul_atTop two_pos tendsto_id
          exact (Real.tendsto_exp_atTop.comp hlin).atTop_div_const two_pos
        exact tendsto_atTop_mono (fun ξ ↦ by
          rw [Real.cosh_eq]
          linarith [Real.exp_pos (-(2 * ξ))]) h1
    have hden_top : Tendsto (fun ξ : ℝ ↦ 1 + θ * Real.cosh (2 * ξ)) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_left _ 1 (hcosh_top.const_mul_atTop (by linarith))
    have hquot : Tendsto (fun ξ : ℝ ↦ 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ)))
        (cocompact ℝ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hfun : quadGLParamF θ = fun ξ ↦ 1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ)) :=
      funext (quadGLParamF_def θ)
    rw [hfun]
    simpa only [sub_zero] using tendsto_const_nhds.sub hquot

/-- The parametric spatial coordinate `z : \mathbb{R} \to \mathbb{R}` is strictly increasing and
bijective for `1/2 < \theta < 1`. -/
theorem quadGLParamZ_strictMono_bijective {κ μ θ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) :
    StrictMono (quadGLParamZ κ μ θ) ∧ Function.Bijective (quadGLParamZ κ μ θ) := by
  obtain ⟨-, -, hF_bounds, -⟩ := quadGLParamF_properties hθ_lo hθ_hi
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  let c₀ : ℝ := 2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * (2 * θ - 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    exact mul_pos (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr h1θ))
      (Real.sqrt_pos.mpr (div_pos hκ hμ))) (by linarith)
  have hderiv_ge : ∀ ξ, c₀ ≤ deriv (quadGLParamZ κ μ θ) ξ := fun ξ ↦ by
    rw [(hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi ξ).deriv]
    have hfac : 0 ≤ 2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) :=
      mul_nonneg (div_nonneg two_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (hF_bounds ξ).1 hfac
  have hstrict : StrictMono (quadGLParamZ κ μ θ) :=
    strictMono_of_deriv_pos fun ξ ↦ lt_of_lt_of_le hc₀_pos (hderiv_ge ξ)
  have hcont : Continuous (quadGLParamZ κ μ θ) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi ξ).continuousAt
  have hmono_diff : Monotone (fun ξ ↦ quadGLParamZ κ μ θ ξ - c₀ * ξ) := by
    refine monotone_of_deriv_nonneg ?_ (fun ξ ↦ ?_)
    · exact fun ξ ↦ ((hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi ξ).fun_sub
        ((hasDerivAt_id' ξ).const_mul c₀)).differentiableAt
    · have hd : HasDerivAt (fun x ↦ quadGLParamZ κ μ θ x - c₀ * x)
          (deriv (quadGLParamZ κ μ θ) ξ - c₀) ξ := by
        simpa only [mul_one, (hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi ξ).deriv] using
          (hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi ξ).fun_sub ((hasDerivAt_id' ξ).const_mul c₀)
      rw [hd.deriv]
      linarith [hderiv_ge ξ]
  have hz0 : quadGLParamZ κ μ θ 0 = 0 := by
    rw [quadGLParamZ_def, mul_zero, zero_div, Real.tanh_zero, mul_zero, Real.artanh_zero]
    ring
  have htop : Tendsto (quadGLParamZ κ μ θ) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc₀_pos)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
    have hm := hmono_diff hξ
    simp only [hz0, mul_zero, sub_zero, id_eq] at hm ⊢
    linarith
  have hbot : Tendsto (quadGLParamZ κ μ θ) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hc₀_pos)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    have hm := hmono_diff hξ
    simp only [hz0, mul_zero, sub_zero, id_eq] at hm ⊢
    linarith
  exact ⟨hstrict, hstrict.injective, hcont.surjective htop hbot⟩

private lemma contDiff_quadGLParamZ {κ μ θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (quadGLParamZ κ μ θ) := by
  have hfun : quadGLParamZ κ μ θ = fun x ↦
      Real.sqrt (κ / μ) *
        (2 * x / Real.sqrt (1 - θ ^ 2) - 4 * Real.artanh (quadGLParamOmega θ * Real.tanh x)) :=
    funext (quadGLParamZ_def κ μ θ)
  rw [hfun]
  have htanh_cd : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
    have hteq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [hteq]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hartanh_comp : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ Real.artanh (quadGLParamOmega θ * Real.tanh x)) :=
    contDiffOn_artanh_Ioo.comp_contDiff (contDiff_const.mul htanh_cd)
      (omega_mul_tanh_mem_Ioo hθ_lo hθ_hi)
  exact contDiff_const.mul (((contDiff_const.mul contDiff_id).div_const _).sub
    (contDiff_const.mul hartanh_comp))

private lemma contDiff_quadGLParamF {θ : ℝ} (hθ_lo : 1 / 2 < θ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadGLParamF θ) := by
  have hfun : quadGLParamF θ = fun x ↦ 1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * x)) :=
    funext (quadGLParamF_def θ)
  rw [hfun]
  have hcosh2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.cosh (2 * x)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.sub (contDiff_const.div (contDiff_const.add (contDiff_const.mul hcosh2))
    fun x ↦ (denom_param_pos hθ_lo x).ne')

private lemma hasDerivAt_quadGLParamF (θ : ℝ) (hθ_lo : 1 / 2 < θ) (ξ : ℝ) :
    HasDerivAt (quadGLParamF θ)
      (4 * θ * (1 - θ ^ 2) * Real.sinh (2 * ξ) / (1 + θ * Real.cosh (2 * ξ)) ^ 2) ξ := by
  have hfun : quadGLParamF θ = fun x ↦ 1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * x)) :=
    funext (quadGLParamF_def θ)
  rw [hfun]
  have h2ξ : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ξ := by
    simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul 2
  have hcosh : HasDerivAt (fun x : ℝ ↦ Real.cosh (2 * x)) (Real.sinh (2 * ξ) * 2) ξ :=
    (Real.hasDerivAt_cosh (2 * ξ)).comp ξ h2ξ
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + θ * Real.cosh (2 * x))
      (θ * (Real.sinh (2 * ξ) * 2)) ξ :=
    (hcosh.const_mul θ).const_add 1
  have hdiv : HasDerivAt (fun x : ℝ ↦ 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * x)))
      (-(2 * (1 - θ ^ 2)) * (θ * (Real.sinh (2 * ξ) * 2)) / (1 + θ * Real.cosh (2 * ξ)) ^ 2)
      ξ := by
    convert (hasDerivAt_const ξ (2 * (1 - θ ^ 2))).div hden (denom_param_pos hθ_lo ξ).ne' using 1
    ring
  convert hdiv.const_sub 1 using 1
  ring

/-- Identification of the explicit parametric curve `\xi \mapsto (z(\xi), f(\xi))` with the unique
centered compressive solitary wave of the quadratic Green–Lagrange model: the inverse-parameterized
strain profile solves the universal first integral, coincides everywhere with
`centeredStrainProfile`, and the stretch coincides with `centeredStretchProfile` both in physical
space and parametrically (`f_{\mathrm{centered}}(z(\xi)) = f(\xi)`). -/
theorem quadGLParam_matches_solitary_wave {κ μ ρ₀ c : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ₀)
    (hμ : 0 < μ) (hθ_lo : 1 / 2 < normalizedSpeed ρ₀ μ c)
    (hθ_hi : normalizedSpeed ρ₀ μ c < 1) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let A : ℝ := 2 * θ * (1 - θ)
    let q : ℝ → ℝ :=
      fun s ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (-s)
    let ξ_inv : ℝ → ℝ := Function.invFun (quadGLParamZ κ μ θ)
    let f_param : ℝ → ℝ := fun z ↦ quadGLParamF θ (ξ_inv z)
    let ε_param : ℝ → ℝ := fun z ↦ greenLagrangeNormalizedStrain.η (f_param z)
    (∀ z, κ / 2 * (deriv ε_param z) ^ 2 =
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (ε_param z)) ∧
    (∀ z, ε_param z = centeredStrainProfile (-1) κ q A z) ∧
    (∀ z, f_param z =
      centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A z) ∧
    (∀ ξ, centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A
      (quadGLParamZ κ μ θ ξ) = quadGLParamF θ ξ) := by
  intro θ A q ξ_inv f_param ε_param
  obtain ⟨hZ_strict, hZ_bij⟩ := quadGLParamZ_strictMono_bijective hκ hμ hθ_lo hθ_hi
  obtain ⟨hF0, hF_even, hF_bounds, -⟩ := quadGLParamF_properties hθ_lo hθ_hi
  have hZ_right : ∀ z, quadGLParamZ κ μ θ (ξ_inv z) = z := Function.rightInverse_invFun hZ_bij.2
  have hZ_left : ∀ ξ, ξ_inv (quadGLParamZ κ μ θ ξ) = ξ := Function.leftInverse_invFun hZ_bij.1
  have hξ_cont : Continuous ξ_inv := by
    let e := StrictMono.orderIsoOfSurjective (quadGLParamZ κ μ θ) hZ_strict hZ_bij.2
    have hfun : ξ_inv = e.symm := funext fun z ↦
      hZ_bij.1 ((hZ_right z).trans (e.apply_symm_apply z).symm)
    rw [hfun]
    exact e.symm.continuous
  have hZ'_pos : ∀ ξ, 0 < 2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ ξ := by
    intro ξ
    have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
    exact mul_pos (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr h1θ))
      (Real.sqrt_pos.mpr (div_pos hκ hμ))) (by linarith [(hF_bounds ξ).1])
  have hξ_hasDeriv : ∀ z, HasDerivAt ξ_inv
      (2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ (ξ_inv z))⁻¹ z := fun z ↦ by
    have hZd := hasDerivAt_quadGLParamZ hκ hμ hθ_lo hθ_hi (ξ_inv z)
    exact HasDerivAt.of_local_left_inverse hξ_cont.continuousAt hZd (hZ'_pos (ξ_inv z)).ne'
      (Eventually.of_forall hZ_right)
  have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ_inv := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => simpa using hξ_cont
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
      rw [hsucc, contDiff_succ_iff_deriv]
      refine ⟨fun z ↦ (hξ_hasDeriv z).differentiableAt, by simp, ?_⟩
      have hderiv_eq : deriv ξ_inv = fun z ↦
          (2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ (ξ_inv z))⁻¹ :=
        funext fun z ↦ (hξ_hasDeriv z).deriv
      rw [hderiv_eq]
      have hF_n : ContDiff ℝ (n : ℕ∞) (quadGLParamF θ) :=
        (contDiff_quadGLParamF hθ_lo).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (contDiff_const.mul (hF_n.comp ih)).inv fun z ↦ (hZ'_pos (ξ_inv z)).ne'
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_param := (contDiff_quadGLParamF hθ_lo).comp hξ_cd
  have hε_cd : ContDiff ℝ (⊤ : ℕ∞) ε_param := by
    have hfun : ε_param = fun z ↦ (f_param z ^ 2 - 1) / 2 :=
      funext fun z ↦ greenLagrangeNormalizedStrain_η (f_param z)
    rw [hfun]
    exact ((hf_cd.pow 2).sub contDiff_const).div_const 2
  have hε_hasDeriv : ∀ z, HasDerivAt ε_param
      (Real.sqrt (μ / κ) * (2 * θ * (1 - θ ^ 2) * Real.sqrt (1 - θ ^ 2) *
        Real.sinh (2 * ξ_inv z) / (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 2)) z := by
    intro z
    have hfun : ε_param = fun x ↦ (f_param x ^ 2 - 1) / 2 :=
      funext fun x ↦ greenLagrangeNormalizedStrain_η (f_param x)
    rw [hfun]
    have hf_d : HasDerivAt f_param
        ((4 * θ * (1 - θ ^ 2) * Real.sinh (2 * ξ_inv z) /
          (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 2) *
          (2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ (ξ_inv z))⁻¹) z :=
      (hasDerivAt_quadGLParamF θ hθ_lo (ξ_inv z)).comp z (hξ_hasDeriv z)
    have hε_d : HasDerivAt (fun x ↦ (f_param x ^ 2 - 1) / 2)
        (f_param z * ((4 * θ * (1 - θ ^ 2) * Real.sinh (2 * ξ_inv z) /
          (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 2) *
          (2 / Real.sqrt (1 - θ ^ 2) * Real.sqrt (κ / μ) * quadGLParamF θ (ξ_inv z))⁻¹)) z := by
      convert ((hf_d.pow 2).sub_const 1).div_const 2 using 1
      ring
    convert hε_d using 1
    have hf_ne : quadGLParamF θ (ξ_inv z) ≠ 0 := by linarith [(hF_bounds (ξ_inv z)).1]
    have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
    have hs1θ_ne : Real.sqrt (1 - θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1θ).ne'
    have hsk_ne : Real.sqrt (κ / μ) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hκ hμ)).ne'
    have hsm_eq : Real.sqrt (μ / κ) = (Real.sqrt (κ / μ))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    have hden_ne : 1 + θ * Real.cosh (2 * ξ_inv z) ≠ 0 := (denom_param_pos hθ_lo (ξ_inv z)).ne'
    dsimp only [f_param]
    rw [hsm_eq]
    field_simp [hf_ne, hs1θ_ne, hsk_ne, hden_ne]
    ring
  have hε_fi : ∀ z, κ / 2 * (deriv ε_param z) ^ 2 =
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (ε_param z) := by
    intro z
    have hF_pos : 0 < f_param z := by linarith [(hF_bounds (ξ_inv z)).1]
    have hε_eq : ε_param z = (f_param z ^ 2 - 1) / 2 := greenLagrangeNormalizedStrain_η (f_param z)
    rw [hε_eq, quadraticGL_effectivePotential_eq hρ.le hμ hF_pos, (hε_hasDeriv z).deriv]
    have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
    have hden_ne : 1 + θ * Real.cosh (2 * ξ_inv z) ≠ 0 := (denom_param_pos hθ_lo (ξ_inv z)).ne'
    have hsq1 : Real.sqrt (μ / κ) ^ 2 = μ / κ := Real.sq_sqrt (div_nonneg hμ.le hκ.le)
    have hsq2 : Real.sqrt (1 - θ ^ 2) ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt h1θ.le
    have hcs : Real.cosh (2 * ξ_inv z) ^ 2 - Real.sinh (2 * ξ_inv z) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (2 * ξ_inv z)
    dsimp only [f_param]
    rw [quadGLParamF_def]
    calc
      κ / 2 * (Real.sqrt (μ / κ) * (2 * θ * (1 - θ ^ 2) * Real.sqrt (1 - θ ^ 2) *
          Real.sinh (2 * ξ_inv z) / (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 2)) ^ 2
        = κ / 2 * Real.sqrt (μ / κ) ^ 2 * (4 * θ ^ 2 * (1 - θ ^ 2) ^ 2 *
            Real.sqrt (1 - θ ^ 2) ^ 2 * Real.sinh (2 * ξ_inv z) ^ 2 /
            (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 4) := by
          field_simp [hden_ne]
          ring
      _ = μ / 2 * (4 * θ ^ 2 * (1 - θ ^ 2) ^ 3 * Real.sinh (2 * ξ_inv z) ^ 2 /
            (1 + θ * Real.cosh (2 * ξ_inv z)) ^ 4) := by
          rw [hsq1, hsq2]; field_simp [hκ.ne']
      _ = μ / 2 * (1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ_inv z)) - 1) ^ 2 *
            ((1 + (1 - 2 * (1 - θ ^ 2) / (1 + θ * Real.cosh (2 * ξ_inv z)) - 1) / 2) ^ 2 -
              θ ^ 2) := by
          rw [show Real.sinh (2 * ξ_inv z) ^ 2 = Real.cosh (2 * ξ_inv z) ^ 2 - 1 by linarith [hcs]]
          field_simp [hden_ne]
          ring
  have hξ0 : ξ_inv 0 = 0 := by
    have hz0 : quadGLParamZ κ μ θ 0 = 0 := by
      rw [quadGLParamZ_def, mul_zero, zero_div, Real.tanh_zero, mul_zero, Real.artanh_zero]; ring
    calc ξ_inv 0 = ξ_inv (quadGLParamZ κ μ θ 0) := by rw [hz0]
      _ = 0 := hZ_left 0
  have hε0 : ε_param 0 = (-1) * A := by
    dsimp only [ε_param, f_param, A]
    rw [hξ0, hF0, greenLagrangeNormalizedStrain_η]
    ring
  have hε'0 : deriv ε_param 0 = 0 := by
    rw [(hε_hasDeriv 0).deriv, hξ0, mul_zero, Real.sinh_zero]
    ring
  have hε_mem : ∀ z, ε_param z ∈ greenLagrangeNormalizedStrain.range := fun z ↦ by
    rw [NormalizedStrain.range_def]
    have hθ' : 1 / 2 < θ := hθ_lo
    have hf_ge : 2 * θ - 1 ≤ f_param z := (hF_bounds (ξ_inv z)).1
    exact ⟨f_param z, by rw [greenLagrangeNormalizedStrain_J, mem_Ioi]; linarith, rfl⟩
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
      greenLagrangeNormalizedStrain.range :=
    contDiffOn_effectivePotential greenLagrangeNormalizedStrain ρ₀ c
      (quadraticEnergy_contDiff μ).contDiffOn
  have hε_ode_ne : ∀ z : ℝ, z ≠ 0 →
      κ * iteratedDeriv 2 ε_param z =
        deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
          (ε_param z) := by
    intro z hz
    have hE1 : HasDerivAt ε_param (deriv ε_param z) z :=
      (hε_cd.differentiable (by simp) z).hasDerivAt
    have hE2 : HasDerivAt (deriv ε_param) (iteratedDeriv 2 ε_param z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hε_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
        (n := 1)).differentiable (by simp) z |>.hasDerivAt
    have hQ_at : HasDerivAt
        (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
        (deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
          (ε_param z)) (ε_param z) :=
      ((hQ_cd.contDiffAt (greenLagrangeNormalizedStrain.isOpen_range.mem_nhds
        (hε_mem z))).differentiableAt (by simp)).hasDerivAt
    have hLHS_d : HasDerivAt (fun x ↦ κ / 2 * (deriv ε_param x) ^ 2)
        (κ * deriv ε_param z * iteratedDeriv 2 ε_param z) z := by
      convert (hE2.fun_pow 2).const_mul (κ / 2) using 1
      norm_num; ring
    have hRHS_d : HasDerivAt
        (fun x ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c
          (ε_param x))
        (deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
          (ε_param z) * deriv ε_param z) z :=
      hQ_at.comp z hE1
    have hfun_fi : (fun x ↦ κ / 2 * (deriv ε_param x) ^ 2) =
        fun x ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c
          (ε_param x) := funext hε_fi
    rw [hfun_fi] at hLHS_d
    have hmul_eq := hLHS_d.unique hRHS_d
    have hξ_ne : ξ_inv z ≠ 0 := fun h0 ↦ hz (by
      calc z = quadGLParamZ κ μ θ (ξ_inv z) := (hZ_right z).symm
        _ = quadGLParamZ κ μ θ (ξ_inv 0) := by rw [h0, hξ0]
        _ = 0 := hZ_right 0)
    have hsinh_ne : Real.sinh (2 * ξ_inv z) ≠ 0 := by
      intro h0
      have h2ξ : 2 * ξ_inv z = 0 :=
        Real.sinh_strictMono.injective (h0.trans Real.sinh_zero.symm)
      exact hξ_ne (by linarith)
    have hE'_ne : deriv ε_param z ≠ 0 := by
      rw [(hε_hasDeriv z).deriv]
      have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
      have hnum_ne : 2 * θ * (1 - θ ^ 2) * Real.sqrt (1 - θ ^ 2) *
          Real.sinh (2 * ξ_inv z) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) h1θ.ne')
          (Real.sqrt_pos.mpr h1θ).ne') hsinh_ne
      exact mul_ne_zero (Real.sqrt_pos.mpr (div_pos hμ hκ)).ne'
        (div_ne_zero hnum_ne (pow_ne_zero 2 (denom_param_pos hθ_lo (ξ_inv z)).ne'))
    have hfac : (κ * iteratedDeriv 2 ε_param z -
        deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
          (ε_param z)) * deriv ε_param z = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hE'_ne)
  have hε_ode : ∀ z : ℝ,
      κ * iteratedDeriv 2 ε_param z =
        deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
          (ε_param z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      have hLHS_cont : ContinuousAt (fun x ↦ κ * iteratedDeriv 2 ε_param x) 0 := by
        have h2 : Continuous (iteratedDeriv 2 ε_param) := by
          have heq : iteratedDeriv 2 ε_param = deriv (deriv ε_param) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]
          exact (((hε_cd.of_le (by simp : (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
            (n := 2)).deriv' (n := 1)).continuous
        exact (continuous_const.mul h2).continuousAt
      have hRHS_cont : ContinuousAt
          (fun x ↦ deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ)
            ρ₀ c) (ε_param x)) 0 := by
        have hQ'_cont : ContinuousAt
            (deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c))
            (ε_param 0) :=
          (hQ_cd.deriv_of_isOpen greenLagrangeNormalizedStrain.isOpen_range (m := (⊤ : ℕ∞))
            (by simp)).continuousOn.continuousAt
            (greenLagrangeNormalizedStrain.isOpen_range.mem_nhds (hε_mem 0))
        exact hQ'_cont.comp hε_cd.continuous.continuousAt
      have ht1 : Tendsto (fun x ↦ κ * iteratedDeriv 2 ε_param x) (𝓝[≠] 0)
          (𝓝 (κ * iteratedDeriv 2 ε_param 0)) :=
        hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun x ↦ deriv (effectivePotential greenLagrangeNormalizedStrain
          (quadraticEnergy μ) ρ₀ c) (ε_param x)) (𝓝[≠] 0)
          (𝓝 (deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c)
            (ε_param 0))) :=
        hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hε_ode_ne x hx).symm))
    · exact hε_ode_ne z hz
  have hμc : 0 < μ - ρ₀ * c ^ 2 := (normalizedSpeed_lt_one_iff hρ hμ).mp hθ_hi
  obtain ⟨hU0, hU'0, hU''0⟩ := quadraticEnergy_reference μ
  obtain ⟨⟨hA_pos, -⟩, hseg, -, hq_pos, hq_A, -, -, hq'_A⟩ :=
    quadraticGL_turning_point hρ hμ hθ_lo hθ_hi
  have hq_eq : (fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c ((-1) * s)) = q :=
    funext fun s ↦ by dsimp only [q]; rw [neg_one_mul]
  have hε_eq : ∀ z, ε_param z = centeredStrainProfile (-1) κ q A z := by
    have h := centeredStrainProfile_eq_of_first_integral greenLagrangeNormalizedStrain hκ hμc
      (quadraticEnergy_contDiff μ).contDiffOn hU0 hU'0 hU''0 (Or.inr rfl) hA_pos
      (by simpa only [neg_one_mul] using hseg)
      (fun s hs ↦ by simpa only [neg_one_mul] using hq_pos s hs)
      (by simpa only [neg_one_mul] using hq_A)
      (by rw [hq_eq]; exact hq'_A)
      (hε_cd.of_le (by simp)) hε_mem hε0 hε'0 hε_ode
    simpa only [hq_eq] using h
  have hf_eq : ∀ z, f_param z =
      centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A z :=
    fun z ↦ by
      rw [centeredStretchProfile_def, hq_eq, ← hε_eq z]
      have hθ' : 1 / 2 < θ := hθ_lo
      have hf_ge : 2 * θ - 1 ≤ f_param z := (hF_bounds (ξ_inv z)).1
      exact (greenLagrangeNormalizedStrain.inv_apply
        (by rw [greenLagrangeNormalizedStrain_J, mem_Ioi]; linarith)).symm
  have hf_param_eq : ∀ ξ,
      centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A
        (quadGLParamZ κ μ θ ξ) = quadGLParamF θ ξ := fun ξ ↦ by
    rw [← hf_eq (quadGLParamZ κ μ θ ξ)]
    dsimp only [f_param]
    rw [hZ_left]
  exact ⟨hε_fi, hε_eq, hf_eq, hf_param_eq⟩

end Papers.arxiv_2610_36198
