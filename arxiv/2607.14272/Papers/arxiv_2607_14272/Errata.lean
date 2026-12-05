module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2607_14272.Algorithms
public import Papers.arxiv_2607_14272.Contraction
public import Papers.arxiv_2607_14272.Equivalence
public import Papers.arxiv_2607_14272.PseudoProjection
public import Papers.arxiv_2607_14272.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples to Compiled-Source Discrepancies (`arXiv:2607.14272v1`)

Explicit, `sorry`-free Lean 4 counterexamples on canonical Euclidean and measure-theoretic carriers
(`ℝ`, `EuclideanSpace ℝ (Fin 1)`, `EuclideanSpace ℝ (Fin 2)`, Lebesgue `volume`, and
`Measure.dirac`) satisfying all standing hypotheses of Jingdong Zhang, Xinze Li, Yize Jiang, Luan
Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing
Generative Flows* (`arXiv:2607.14272v1`), for every compiled-source statement discrepancy.

## Main declarations

- **Multi-attractor local exponential stability**:
  - `erratum_prop1_nonzero_minimum`: on `ℝ`, `V x = x ^ 2 + 1` has global minimum `V 0 = 1` and
    `f x = -x` satisfies `deriv V x * f x = -2 * (V x - V 0)`, yet no `δ > 0` and `ε > 0` satisfy
    `∀ y ∈ Metric.ball 0 ε, deriv V y * f y ≤ -δ * V y`.
  - `anisotropicQuadV`, `anisotropicSpiralField`, `anisotropicSpiralInit`,
    `anisotropicSpiralOrbit`, `erratum_prop1_anisotropic_prefactor_and_exit`: on
    `EuclideanSpace ℝ (Fin 2)`, `V x = x 0 ^ 2 + 100 * x 1 ^ 2` and linear spiral drift satisfy
    `⟪∇ V x, f x⟫_ℝ = -2 * V x` globally, yet refuting both the un-prefactored decay bound and
    ball forward invariance without the sublevel-set condition.
- **Guided flow matching and Lyapunov control**:
  - `stationaryGaussP`, `stationaryGaussJ`, `stationaryGaussZ`, `stationaryGaussU`,
    `erratum_thm2_stationary_no_joint_control`, `erratum_thm2_stationary_no_tangential_control`:
    for the stationary 1D standard Gaussian path (`u = 0`, `J x = (1 / 2) * x 0 ^ 2`, `Z = 1 / √2`),
    positivity, Gaussian normalization, the base continuity PDE, global zero-integral
    compatibility, and `C^∞` smoothness of `normalControl` all hold, yet for every `ε > 0` and
    `δ > 0` no spatially differentiable controller `c` (nor tangential correction `c_top`) solves
    both the weighted divergence PDE and `IsLocalLyapunovOn` on `Metric.ball 0 ε`.
- **EBM Lyapunov potential sign**:
  - `erratum_prop2_ebm_sign`: on `ℝ` with `E x = (1 / 2) * x ^ 2`, `V_raw x = -E x` reverses the
    Boltzmann weight ordering and fails Lebesgue integrability, whereas `V x = E x` preserves both.
- **Pseudo-projection feasibility and Lipschitz regularity**:
  - `erratum_thm3_critical_point_infeasible`, `erratum_thm3_discontinuous_at_critical_point`,
    `noncriticalC1Potential`, `erratum_thm3_not_locallyLipschitz_noncritical`.
- **`LyaGuide-CS` coordinate update**:
  - `erratum_algo_lyaguide_cs_dimension_two`: on `EuclideanSpace ℝ (Fin 2)` with `V x = (1/2)‖x‖²`,
    `u = 0`, `c x = (1, 1)`, `δ = 1`, `x = (1, 1)`, `lyaGuideCSUpdateLiteral u c V δ x = 0` gives
    `⟪∇ V x, u x + lyaGuideCSUpdateLiteral u c V δ x⟫_ℝ = 0 > -1 = -δ * V x`.
- **Contraction and Wasserstein bounds**:
  - `erratum_thm_robust_scalar_lyapunov_insufficient`, `noncommutingGainMatrix`,
    `noncommutingGain`, `anisotropicConvexV`, `erratum_lem_lyap_to_contract_noncommuting`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section IV-A, Proposition 1 (`\label{lya cond}`, lines 296–301).
  - Section IV-A, Theorem 2 (`\label{main thm}`, lines 307–309) & Appendix B-B
    (`\label{proof main}`, lines 876–1031).
  - Section IV-A, Proposition 2 (`\label{prop1}`, line 349) & Appendix B-C
    (`\label{sec unifying results}`, lines 1059 and 1086–1092).
  - Section IV-B, Theorem 3 (`\label{thm st guarantee}`, lines 383–393) & Appendix B-C1
    (`\label{append proof pseudo}`, lines 1094–1128).
  - Appendix A, Algorithm 1 (`\label{algo1}`, line 837) & Algorithm 2 (`\label{algo2}`, line 866).
  - Appendix B-D, first Theorem *Robustness to Initial Distribution* (lines 1154–1160) & Lemma 1
    (`\label{lem:lyap-to-contract}`, lines 1162–1218).

## Formalization Notes

Documents and proves counterexamples on genuine carriers for the compiled-source statement
discrepancies listed in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal

private lemma hasGradientAt_real {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasGradientAt f f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt using 1
  ext
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

/-! ### 1. Multi-Attractor Local Exponential Stability -/

/-- On `ℝ`, `V x = x ^ 2 + 1` has global minimum at `x⋆ = 0` (`∀ y, V 0 ≤ V y`) and `f x = -x`
satisfies `HasDerivAt (fun s ↦ x₀ * Real.exp (-s)) (f (x₀ * Real.exp (-t))) t` and
`deriv V y * f y = -2 * (V y - V 0)` everywhere, yet for every `δ > 0` there is no `ε > 0` on
which `∀ y ∈ Metric.ball 0 ε, deriv V y * f y ≤ -δ * V y`, showing why `V x - V x⋆` is needed. -/
theorem erratum_prop1_nonzero_minimum :
    (∀ y : ℝ, (fun x : ℝ ↦ x ^ 2 + 1) 0 ≤ (fun x : ℝ ↦ x ^ 2 + 1) y) ∧
    (∀ y : ℝ, 1 * ‖y - 0‖ ^ 2 ≤ (fun x : ℝ ↦ x ^ 2 + 1) y - (fun x : ℝ ↦ x ^ 2 + 1) 0) ∧
    (∀ x₀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-s))
      ((fun x : ℝ ↦ -x) (x₀ * Real.exp (-t))) t) ∧
    (∀ y : ℝ, deriv (fun x : ℝ ↦ x ^ 2 + 1) y * (fun x : ℝ ↦ -x) y =
      -2 * ((fun x : ℝ ↦ x ^ 2 + 1) y - (fun x : ℝ ↦ x ^ 2 + 1) 0)) ∧
    (∀ δ > 0, ¬ ∃ ε > 0, ∀ y ∈ Metric.ball (0 : ℝ) ε,
      deriv (fun x : ℝ ↦ x ^ 2 + 1) y * (fun x : ℝ ↦ -x) y ≤
        -δ * (fun x : ℝ ↦ x ^ 2 + 1) y) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x₀ t ↦ ?_, fun y ↦ ?_, fun δ hδ ⟨ε, hε, hle⟩ ↦ ?_⟩
  · simp only [sq_nonneg, le_add_iff_nonneg_left, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  · simp only [sub_zero, Real.norm_eq_abs, sq_abs, one_mul, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, add_sub_cancel_right, le_rfl]
  · have h : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-s)) (x₀ * (Real.exp (-t) * (-1))) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg |>.const_mul x₀
    exact h.congr_deriv (by ring)
  · have hV : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const 1
    rw [hV.deriv]
    ring
  · have h0 := hle 0 (Metric.mem_ball_self hε)
    simp only [neg_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_one] at h0
    linarith

/-- Anisotropic quadratic Lyapunov potential `V x = x 0 ^ 2 + 100 * x 1 ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def anisotropicQuadV (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + 100 * x 1 ^ 2

@[simp, grind =]
theorem anisotropicQuadV_apply (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuadV x = x 0 ^ 2 + 100 * x 1 ^ 2 := by
  rfl

/-- Linear spiral vector field `f x = (-x 0 + 19 * x 1, -(19 / 100) * x 0 - x 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def anisotropicSpiralField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + 19 * x 1, -(19 / 100 : ℝ) * x 0 - x 1]

@[simp, grind =]
theorem anisotropicSpiralField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    anisotropicSpiralField x i =
      (![-x 0 + 19 * x 1, -(19 / 100 : ℝ) * x 0 - x 1] : Fin 2 → ℝ) i := by
  rfl

/-- Initial state `x₀ = (0, 1)` on `EuclideanSpace ℝ (Fin 2)` for the anisotropic spiral witness. -/
def anisotropicSpiralInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

@[simp, grind =]
theorem anisotropicSpiralInit_apply (i : Fin 2) :
    anisotropicSpiralInit i = (![0, 1] : Fin 2 → ℝ) i := by
  rfl

/-- Closed-form spiral trajectory
`x t = (10 * Real.exp (-t) * Real.sin ((19 / 10) * t), Real.exp (-t) * Real.cos ((19 / 10) * t))`
on `EuclideanSpace ℝ (Fin 2)` initialized at `anisotropicSpiralInit`. -/
def anisotropicSpiralOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![10 * Real.exp (-t) * Real.sin ((19 / 10 : ℝ) * t),
      Real.exp (-t) * Real.cos ((19 / 10 : ℝ) * t)]

@[simp, grind =]
theorem anisotropicSpiralOrbit_apply (t : ℝ) (i : Fin 2) :
    anisotropicSpiralOrbit t i =
      (![10 * Real.exp (-t) * Real.sin ((19 / 10 : ℝ) * t),
        Real.exp (-t) * Real.cos ((19 / 10 : ℝ) * t)] : Fin 2 → ℝ) i := by
  rfl

private lemma gradient_anisotropicQuadV (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ anisotropicQuadV z = WithLp.toLp 2 ![2 * z 0, 200 * z 1] := by
  have hgrad : HasGradientAt anisotropicQuadV (WithLp.toLp 2 ![2 * z 0, 200 * z 1]) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hfd : HasFDerivAt anisotropicQuadV
        ((2 • p0 z ^ (2 - 1)) • p0 + (100 : ℝ) • (2 • p1 z ^ (2 - 1)) • p1) z :=
      ((p0.hasFDerivAt (x := z)).pow 2).add (((p1.hasFDerivAt (x := z)).pow 2).const_mul 100)
    refine hfd.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
      add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, p0, p1,
      EuclideanSpace.coe_proj]
    ring
  exact hgrad.gradient

private lemma hasDerivAt_anisotropicSpiralOrbit (t : ℝ) :
    HasDerivAt anisotropicSpiralOrbit (anisotropicSpiralField (anisotropicSpiralOrbit t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((19 / 10 : ℝ) * s))
      ((19 / 10 : ℝ) * Real.cos ((19 / 10 : ℝ) * t)) t :=
    ((Real.hasDerivAt_sin ((19 / 10 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (19 / 10 : ℝ))).congr_deriv (by ring)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((19 / 10 : ℝ) * s))
      (-(19 / 10 : ℝ) * Real.sin ((19 / 10 : ℝ) * t)) t :=
    ((Real.hasDerivAt_cos ((19 / 10 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (19 / 10 : ℝ))).congr_deriv (by ring)
  have hx0 := (hexp.const_mul 10).mul hsin
  have hx1 := hexp.mul hcos
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hcomb := (hx0.smul_const e0).add (hx1.smul_const e1)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · ext i
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [e0, e1]
  · ext i
    rcases i with ⟨i, hi⟩
    interval_cases i <;>
      · simp [e0, e1]
        ring

private lemma norm_anisotropicSpiralInit : ‖anisotropicSpiralInit‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_anisotropicSpiralOrbit_at_pi_div :
    ‖anisotropicSpiralOrbit (5 * Real.pi / 19)‖ = 10 * Real.exp (-(5 * Real.pi / 19)) := by
  have hpos : 0 ≤ 10 * Real.exp (-(5 * Real.pi / 19)) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hpos, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hang : (19 / 10 : ℝ) * (5 * Real.pi / 19) = Real.pi / 2 := by ring
  simp only [anisotropicSpiralOrbit_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, hang, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma exp_neg_five_pi_div_nineteen_gt :
    (13 / 76 : ℝ) < Real.exp (-(5 * Real.pi / 19)) := by
  have ht_pos : 0 < 5 * Real.pi / 19 := by positivity [Real.pi_pos]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hadd := Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')
  linarith

/-- On `EuclideanSpace ℝ (Fin 2)`, the anisotropic quadratic `V = anisotropicQuadV`
(`c₀ = 1, C₀ = 100, p = 2`) and linear spiral field `f = anisotropicSpiralField` satisfy
`⟪∇ V z, f z⟫_ℝ = -2 * V z` (`δ = 2`) globally, yet at `t₁ = 5 * Real.pi / 19`,
`‖x t₁‖ = 10 * Real.exp (-t₁) > ‖x₀‖ * Real.exp (-(2 / 2) * t₁)`, and scaling
`x₀' = (4 / 5 : ℝ) • x₀` gives `x₀' ∈ Metric.ball 0 (5 / 4)` while
`x' t₁ ∉ Metric.ball 0 (5 / 4)`, showing necessity of both the `(C₀ / c₀) ^ (1 / p)` prefactor and
the sublevel-set hypothesis `V x₀ - V x⋆ < c₀ * ε ^ p`. -/
theorem erratum_prop1_anisotropic_prefactor_and_exit :
    (∀ z : EuclideanSpace ℝ (Fin 2),
      1 * ‖z‖ ^ 2 ≤ anisotropicQuadV z ∧ anisotropicQuadV z ≤ 100 * ‖z‖ ^ 2) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪∇ anisotropicQuadV z, anisotropicSpiralField z⟫_ℝ = -2 * anisotropicQuadV z) ∧
    IsLocalLyapunovOn (fun _ ↦ anisotropicSpiralField) (fun _ _ ↦ 0)
      anisotropicQuadV 0 Set.univ 2 ∧
    (anisotropicSpiralOrbit 0 = anisotropicSpiralInit ∧
      ∀ t : ℝ, HasDerivAt anisotropicSpiralOrbit
        (anisotropicSpiralField (anisotropicSpiralOrbit t)) t) ∧
    (let t₁ : ℝ := 5 * Real.pi / 19
     ‖anisotropicSpiralOrbit t₁‖ = 10 * Real.exp (-t₁) ∧
     ‖anisotropicSpiralInit‖ * Real.exp (-(2 / 2 : ℝ) * t₁) = Real.exp (-t₁) ∧
     ‖anisotropicSpiralInit‖ * Real.exp (-(2 / 2 : ℝ) * t₁) < ‖anisotropicSpiralOrbit t₁‖ ∧
     let x₀' : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • anisotropicSpiralInit
     let x' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (4 / 5 : ℝ) • anisotropicSpiralOrbit t
     x' 0 = x₀' ∧
     (∀ t : ℝ, HasDerivAt x' (anisotropicSpiralField (x' t)) t) ∧
     x₀' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) ∧
     x' t₁ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4)) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun _ z _ ↦ ?_, ⟨?_, hasDerivAt_anisotropicSpiralOrbit⟩, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [anisotropicQuadV_apply, Fin.isValue, Real.norm_eq_abs, sq_abs]
    constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  · rw [gradient_anisotropicQuadV, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      anisotropicSpiralField_apply, RCLike.inner_apply, conj_trivial, anisotropicQuadV_apply]
    ring
  · have hinner : ⟪∇ anisotropicQuadV z, anisotropicSpiralField z⟫_ℝ = -2 * anisotropicQuadV z := by
      rw [gradient_anisotropicQuadV, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        anisotropicSpiralField_apply, RCLike.inner_apply, conj_trivial, anisotropicQuadV_apply]
      ring
    simp [shiftedLyapunov_apply, hinner]
  · ext i
    fin_cases i <;> simp
  · dsimp only
    set t₁ : ℝ := 5 * Real.pi / 19
    have hnorm_t₁ : ‖anisotropicSpiralOrbit t₁‖ = 10 * Real.exp (-t₁) :=
      norm_anisotropicSpiralOrbit_at_pi_div
    have hRHS : ‖anisotropicSpiralInit‖ * Real.exp (-(2 / 2 : ℝ) * t₁) = Real.exp (-t₁) := by
      rw [norm_anisotropicSpiralInit, one_mul]
      congr 1
      ring
    have hlt : ‖anisotropicSpiralInit‖ * Real.exp (-(2 / 2 : ℝ) * t₁) <
        ‖anisotropicSpiralOrbit t₁‖ := by
      rw [hRHS, hnorm_t₁]
      linarith [Real.exp_pos (-t₁)]
    refine ⟨hnorm_t₁, hRHS, hlt, ?_, fun t ↦ ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp
    · have hd := (hasDerivAt_anisotropicSpiralOrbit t).const_smul (4 / 5 : ℝ)
      refine hd.congr_deriv ?_
      ext i
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        · simp
          ring
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_anisotropicSpiralInit]
      norm_num
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        hnorm_t₁, not_lt]
      linarith [exp_neg_five_pi_div_nineteen_gt]

/-! ### 2. Guided Flow Matching vs. Lyapunov Control -/

/-- Stationary 1D standard Gaussian density
`p t x = (1 / √(2π)) * exp (-(1 / 2) * x 0 ^ 2)` on `EuclideanSpace ℝ (Fin 1)`. -/
def stationaryGaussP (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x 0 ^ 2)

@[simp, grind =]
theorem stationaryGaussP_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryGaussP t x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x 0 ^ 2) := by
  rfl

/-- Quadratic energy and Lyapunov potential `J x = (1 / 2) * x 0 ^ 2` on
`EuclideanSpace ℝ (Fin 1)`. -/
def stationaryGaussJ (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2

@[simp, grind =]
theorem stationaryGaussJ_apply (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryGaussJ x = (1 / 2 : ℝ) * x 0 ^ 2 := by
  rfl

/-- Constant partition function `Z t = 1 / √2` for `stationaryGaussP` and `stationaryGaussJ`. -/
def stationaryGaussZ (_t : ℝ) : ℝ :=
  1 / Real.sqrt 2

@[simp, grind =]
theorem stationaryGaussZ_apply (t : ℝ) :
    stationaryGaussZ t = 1 / Real.sqrt 2 := by
  rfl

/-- Zero base velocity field `u t x = 0` generating the stationary path `stationaryGaussP`. -/
def stationaryGaussU (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  0

@[simp, grind =]
theorem stationaryGaussU_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryGaussU t x = 0 := by
  rfl

private lemma gradient_stationaryGaussJ (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ stationaryGaussJ x = x := by
  have heq : stationaryGaussJ = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [stationaryGaussJ_apply]
  rw [heq, TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x, one_smul]

private lemma differentiableAt_stationaryGauss_reweighted (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ
      (reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ t) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : DifferentiableAt ℝ (stationaryGaussP t) x := by
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (p0 y) ^ 2)) x
    exact (((p0.differentiableAt.pow 2).const_mul (-(1 / 2 : ℝ))).exp).const_mul _
  have hJ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (stationaryGaussZ t)⁻¹ * Real.exp (-stationaryGaussJ y)) x := by
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (stationaryGaussZ t)⁻¹ * Real.exp (-((1 / 2 : ℝ) * (p0 y) ^ 2))) x
    exact (((p0.differentiableAt.pow 2).const_mul (1 / 2 : ℝ)).neg.exp).const_mul _
  exact hJ.mul hp

private lemma hasDerivAt_fin_one_coord_eq_divField
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hF : ∀ x, DifferentiableAt ℝ F x) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (F (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0)
      (divField F (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) r := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he1 : emb 1 = e₀ := by simp [emb]
  have hcomp : HasDerivAt (fun s : ℝ ↦ (F (s • e₀)) 0)
      (p0 (fderiv ℝ F (r • e₀) (emb 1))) r := by
    have h1 := (p0.hasFDerivAt.comp r
      ((hF (emb r)).hasFDerivAt.comp r emb.hasFDerivAt)).hasDerivAt
    exact h1
  have hval : p0 (fderiv ℝ F (r • e₀) (emb 1)) = divField F (r • e₀) := by
    rw [divField_eq_sum, Fin.sum_univ_one, he1, PiLp.inner_apply, Fin.sum_univ_one]
    simp [p0, e₀]
  exact hcomp.congr_deriv hval

private lemma normalControl_stationaryGauss (δ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    normalControl stationaryGaussU stationaryGaussJ (fun _ _ ↦ δ) t x = -(δ / 2) • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [normalControl_of_gradient_eq_zero (by simp [gradient_stationaryGaussJ]), smul_zero]
  · have hg : ∇ stationaryGaussJ x ≠ 0 := by rwa [gradient_stationaryGaussJ]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    rw [normalControl_of_gradient_ne_zero hg, gradient_stationaryGaussJ, hnorm]
    simp only [stationaryGaussU_apply, inner_zero_right, zero_add, stationaryGaussJ_apply]
    congr 1
    field_simp [hx0]

/-- On `EuclideanSpace ℝ (Fin 1)`, the stationary standard Gaussian path `stationaryGaussP` with
zero base drift `stationaryGaussU = 0`, quadratic energy `stationaryGaussJ`, and partition function
`stationaryGaussZ` satisfies positivity, exact Gaussian normalization, the base continuity PDE, and
global zero-integral compatibility, yet for every `ε > 0` and `δ > 0` no spatially differentiable
control `c` simultaneously solves the weighted divergence PDE at `t = 0` and satisfies
`IsLocalLyapunovOn stationaryGaussU c stationaryGaussJ 0 (Metric.ball 0 ε) δ`. -/
theorem erratum_thm2_stationary_no_joint_control :
    (stationaryGaussJ 0 = 0 ∧ ∀ x, stationaryGaussJ 0 ≤ stationaryGaussJ x) ∧
    (∀ t x, 0 < stationaryGaussP t x ∧ 0 < stationaryGaussZ t) ∧
    (∀ t, stationaryGaussZ t =
      ∫ x, Real.exp (-stationaryGaussJ x) * stationaryGaussP t x) ∧
    (∀ t x, deriv (fun s ↦ stationaryGaussP s x) t +
      divField (fun y ↦ stationaryGaussP t y • stationaryGaussU t y) x = 0) ∧
    (∀ t, ∫ x, reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ t x *
      (⟪∇ stationaryGaussJ x, stationaryGaussU t x⟫_ℝ +
        deriv stationaryGaussZ t / stationaryGaussZ t) = 0) ∧
    (∀ ε > 0, ∀ δ > 0,
      ¬ ∃ c : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ x, DifferentiableAt ℝ (c 0) x) ∧
        (∀ x, divField (fun y ↦ reweightedDensity stationaryGaussP stationaryGaussJ
            stationaryGaussZ 0 y • c 0 y) x =
          reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ 0 x *
            (⟪∇ stationaryGaussJ x, stationaryGaussU 0 x⟫_ℝ +
              deriv stationaryGaussZ 0 / stationaryGaussZ 0)) ∧
        IsLocalLyapunovOn stationaryGaussU c stationaryGaussJ 0 (Metric.ball 0 ε) δ) := by
  refine ⟨⟨by simp, fun x ↦ ?_⟩, fun t x ↦ ?_, fun t ↦ ?_, fun t x ↦ ?_, fun t ↦ ?_,
    fun ε hε δ hδ ⟨c, hc_diff, hpde, hlyap⟩ ↦ ?_⟩
  · simp only [stationaryGaussJ_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity
  · simp only [stationaryGaussP_apply, stationaryGaussZ_apply]
    exact ⟨by positivity [Real.pi_pos], by positivity⟩
  · let e₁ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0
        invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_one]
          simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
          rfl }
    have hsub : ∀ x : EuclideanSpace ℝ (Fin 1),
        Real.exp (-stationaryGaussJ x) * stationaryGaussP t x =
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 * (e₁ x) ^ 2) := fun x ↦ by
      change Real.exp (-stationaryGaussJ x) * stationaryGaussP t x =
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 * (x 0) ^ 2)
      simp only [stationaryGaussJ_apply, stationaryGaussP_apply]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have heq_f : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-stationaryGaussJ x) * stationaryGaussP t x) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-1 * (e₁ x) ^ 2) :=
      funext hsub
    have hint1 : (∫ x : EuclideanSpace ℝ (Fin 1), (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-1 * (e₁ x) ^ 2)) =
        ∫ r : ℝ, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 * r ^ 2) :=
      e₁.measurePreserving.integral_comp e₁.toHomeomorph.measurableEmbedding
        (fun r : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 * r ^ 2))
    rw [heq_f, hint1, integral_const_mul, integral_gaussian]
    simp only [stationaryGaussZ_apply, div_one]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
      Real.sqrt_ne_zero'.mpr Real.pi_pos]
  · have hdt : deriv (fun s ↦ stationaryGaussP s x) t = 0 :=
      deriv_const t ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x 0 ^ 2))
    have hzero : (fun y ↦ stationaryGaussP t y • stationaryGaussU t y) = 0 := by
      ext y
      simp
    rw [hdt, hzero, divField_eq_sum, Fin.sum_univ_one]
    simp
  · have hZ : deriv stationaryGaussZ t = 0 := deriv_const t (1 / Real.sqrt 2)
    simp [hZ]
  · let p' : EuclideanSpace ℝ (Fin 1) → ℝ :=
      reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ 0
    have hp'_pos : ∀ y, 0 < p' y := fun y ↦ by
      simp only [p', reweightedDensity_apply, stationaryGaussZ_apply, stationaryGaussJ_apply,
        stationaryGaussP_apply]
      positivity [Real.pi_pos]
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ p' y • c 0 y
    have hF_diff : ∀ x, DifferentiableAt ℝ F x := fun x ↦
      (differentiableAt_stationaryGauss_reweighted 0 x).smul (hc_diff x)
    have hZ0 : deriv stationaryGaussZ 0 = 0 := deriv_const 0 (1 / Real.sqrt 2)
    have hdiv0 : ∀ x, divField F x = 0 := fun x ↦ by
      have hx := hpde x
      simp only [stationaryGaussU_apply, inner_zero_right, hZ0, zero_div, add_zero, mul_zero] at hx
      exact hx
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have he0_0 : e₀ 0 = 1 := by simp [e₀]
    have he0_norm : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        he0_0]
      norm_num
    let g : ℝ → ℝ := fun s ↦ (F (s • e₀)) 0
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦
      (hasDerivAt_fin_one_coord_eq_divField hF_diff s).congr_deriv (hdiv0 (s • e₀))
    have hng_deriv : ∀ s : ℝ, HasDerivAt (-g) 0 s := fun s ↦
      (hg_deriv s).neg.congr_deriv neg_zero
    have hng_cont : ContinuousOn (-g) (Ici (-(ε / 2))) :=
      (continuous_iff_continuousAt.mpr fun r ↦ (hng_deriv r).continuousAt).continuousOn
    have hng_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hng_cont
      (fun r _ ↦ (hng_deriv r).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (by linarith : -(ε / 2) ≤ ε / 2)
    simp only [Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] at hng_le
    let xp : EuclideanSpace ℝ (Fin 1) := (ε / 2) • e₀
    let xm : EuclideanSpace ℝ (Fin 1) := (-(ε / 2)) • e₀
    have hxp0 : xp 0 = ε / 2 := by simp [xp, he0_0]
    have hxm0 : xm 0 = -(ε / 2) := by simp [xm, he0_0]
    have hxp_ball : xp ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        he0_norm, mul_one]
      linarith
    have hxm_ball : xm ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
      linarith
    have hlyap_p := hlyap 0 xp hxp_ball
    rw [gradient_stationaryGaussJ, stationaryGaussU_apply, zero_add, shiftedLyapunov_apply,
      PiLp.inner_apply, Fin.sum_univ_one] at hlyap_p
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, stationaryGaussJ_apply,
      PiLp.zero_apply, hxp0] at hlyap_p
    have hcp_neg : (c 0 xp) 0 < 0 := by
      have hpos_rhs : 0 < δ * (1 / 2 * (ε / 2) ^ 2) := by positivity
      nlinarith
    have hg_pos_lt : g (ε / 2) < 0 := by
      change (p' xp • c 0 xp) 0 < 0
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (hp'_pos xp) hcp_neg
    have hlyap_m := hlyap 0 xm hxm_ball
    rw [gradient_stationaryGaussJ, stationaryGaussU_apply, zero_add, shiftedLyapunov_apply,
      PiLp.inner_apply, Fin.sum_univ_one] at hlyap_m
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, stationaryGaussJ_apply,
      PiLp.zero_apply, hxm0, neg_sq] at hlyap_m
    have hcm_pos : 0 < (c 0 xm) 0 := by
      have hpos_rhs : 0 < δ * (1 / 2 * (ε / 2) ^ 2) := by positivity
      nlinarith
    have hg_neg_gt : 0 < g (-(ε / 2)) := by
      change 0 < (p' xm • c 0 xm) 0
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (hp'_pos xm) hcm_pos
    linarith

/-- For the stationary 1D standard Gaussian path, the normal Lyapunov control
`normalControl stationaryGaussU stationaryGaussJ (fun _ _ ↦ δ) t x = -(δ / 2) • x` is `C^∞`
everywhere on `EuclideanSpace ℝ (Fin 1)`, yet for every `ε > 0` and `δ > 0` no spatially
differentiable tangential control `c_top` (`⟪∇ J x, c_top 0 x⟫_ℝ = 0` on `Metric.ball 0 ε`) solves
the residual weighted divergence PDE at `t = 0`. -/
theorem erratum_thm2_stationary_no_tangential_control :
    (∀ δ t x, normalControl stationaryGaussU stationaryGaussJ (fun _ _ ↦ δ) t x =
      -(δ / 2) • x) ∧
    (∀ ε > 0, ∀ δ > 0,
      ¬ ∃ c_top : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ x, DifferentiableAt ℝ (c_top 0) x) ∧
        (∀ x ∈ Metric.ball 0 ε, ⟪∇ stationaryGaussJ x, c_top 0 x⟫_ℝ = 0) ∧
        (∀ x, divField (fun y ↦ reweightedDensity stationaryGaussP stationaryGaussJ
            stationaryGaussZ 0 y • c_top 0 y) x =
          reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ 0 x *
            (⟪∇ stationaryGaussJ x, stationaryGaussU 0 x⟫_ℝ +
              deriv stationaryGaussZ 0 / stationaryGaussZ 0) -
            divField (fun y ↦ reweightedDensity stationaryGaussP stationaryGaussJ
              stationaryGaussZ 0 y •
              normalControl stationaryGaussU stationaryGaussJ (fun _ _ ↦ δ) 0 y) x)) := by
  refine ⟨normalControl_stationaryGauss, fun ε hε δ hδ ⟨c_top, hct_diff, horth, hres⟩ ↦ ?_⟩
  let cN := normalControl stationaryGaussU stationaryGaussJ (fun _ _ ↦ δ)
  let c : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ y ↦ cN 0 y + c_top 0 y
  have hcN_eq : cN 0 = fun y ↦ -(δ / 2) • y := funext (normalControl_stationaryGauss δ 0)
  have hcN_diff : ∀ x, DifferentiableAt ℝ (cN 0) x := fun x ↦ by
    rw [hcN_eq]
    exact differentiableAt_id.const_smul (-(δ / 2))
  refine erratum_thm2_stationary_no_joint_control.2.2.2.2.2 ε hε δ hδ ⟨c, ?_, ?_, ?_⟩
  · intro x
    exact (hcN_diff x).add (hct_diff x)
  · intro x
    let p' := reweightedDensity stationaryGaussP stationaryGaussJ stationaryGaussZ 0
    have hp'_diff : ∀ z, DifferentiableAt ℝ p' z :=
      differentiableAt_stationaryGauss_reweighted 0
    have hadd := divField_add (v := fun y ↦ p' y • cN 0 y) (w := fun y ↦ p' y • c_top 0 y)
      ((hp'_diff x).smul (hcN_diff x)) ((hp'_diff x).smul (hct_diff x))
    have heq : (fun y ↦ p' y • c 0 y) = fun y ↦ p' y • cN 0 y + p' y • c_top 0 y :=
      funext fun y ↦ smul_add _ _ _
    change divField (fun y ↦ p' y • c 0 y) x = _
    rw [heq, hadd, hres x]
    ring
  · intro t x hx
    rw [stationaryGaussU_apply, zero_add]
    change ⟪∇ stationaryGaussJ x, cN 0 x + c_top 0 x⟫_ℝ ≤
      -δ * shiftedLyapunov stationaryGaussJ 0 x
    rw [inner_add_right, horth x hx, add_zero, hcN_eq, gradient_stationaryGaussJ,
      inner_smul_right, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, shiftedLyapunov_apply,
      stationaryGaussJ_apply, PiLp.zero_apply]
    linarith

/-! ### 3. Energy-Based Model (EBM) Lyapunov Potential Sign -/

/-- On `ℝ` with quadratic energy `E x = (1 / 2) * x ^ 2`, setting `V_raw x = -E x` satisfies
`E 0 < E 1` yet assigns strictly larger unnormalized Gibbs weight
`Real.exp (-V_raw 0) < Real.exp (-V_raw 1)` to the higher-energy point `1` and fails Lebesgue
integrability (`¬ Integrable (fun x : ℝ ↦ Real.exp (-V_raw x))`), whereas `V x = E x` reverses the
inequality to `Real.exp (-V 1) < Real.exp (-V 0)` and is integrable. -/
theorem erratum_prop2_ebm_sign :
    let E : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let V_raw : ℝ → ℝ := fun x ↦ -E x
    E 0 < E 1 ∧
    Real.exp (-V_raw 0) < Real.exp (-V_raw 1) ∧
    ¬ Integrable (fun x : ℝ ↦ Real.exp (-V_raw x)) ∧
    Real.exp (-E 1) < Real.exp (-E 0) ∧
    Integrable (fun x : ℝ ↦ Real.exp (-E x)) := by
  dsimp only
  refine ⟨by norm_num, Real.exp_lt_exp.mpr (by norm_num), fun hint ↦ ?_,
    Real.exp_lt_exp.mpr (by norm_num), ?_⟩
  · have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine hint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_of_nonneg zero_le_one]
      exact Real.one_le_exp (by rw [neg_neg]; positivity)
    have h2 : ‖(1 : ℝ)‖ₑ = 0 ∨ volume (Set.univ : Set ℝ) < ∞ :=
      (integrableOn_const_iff (C := (1 : ℝ)) (s := Set.univ) (μ := volume)).mp h1.integrableOn
    rcases h2 with hzero | hfin
    · norm_num at hzero
    · simp at hfin
  · simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

/-! ### 4. Pseudo-Projection Feasibility and Lipschitz Regularity -/

/-- On `ℝ`, for `V x = 1 + x ^ 2`, `u = 0`, `c = 0`, and `δ = 1`, `0` is a critical point with
`V 0 = 1 > 0`, so `pseudoProjection u c V δ ∉ lyapunovControllerSet u V δ Set.univ` (and no vector
`v : ℝ` satisfies the Lyapunov inequality at `0`). -/
theorem erratum_thm3_critical_point_infeasible :
    let V : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    pseudoProjection (0 : ℝ → ℝ) (0 : ℝ → ℝ) V 1 ∉
      lyapunovControllerSet (0 : ℝ → ℝ) V 1 Set.univ ∧
    ∀ v : ℝ, ¬ (⟪∇ V 0, (0 : ℝ → ℝ) 0 + v⟫_ℝ + 1 * V 0 ≤ 0) := by
  dsimp only
  have hgrad0 : ∇ (fun x : ℝ ↦ 1 + x ^ 2) 0 = 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * 0) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
    simpa using (hasGradientAt_real hd).gradient
  refine ⟨fun hmem ↦ ?_, fun v hv ↦ ?_⟩
  · have h0 := (mem_lyapunovControllerSet_iff.mp hmem) 0 (Set.mem_univ 0)
    simp [hgrad0] at h0
    linarith
  · simp [hgrad0] at hv
    linarith

/-- On `ℝ`, the `C^∞` inputs `V x = x ^ 2`, `u = 0`, `c x = 1`, and `δ = 1` yield a
pseudo-projection that jumps from `1` on `(-2, 0]` to `-x / 2` on `(0, ∞)`, so
`¬ ContinuousAt (pseudoProjection u c V δ) 0` and
`¬ LocallyLipschitz (pseudoProjection u c V δ)`. -/
theorem erratum_thm3_discontinuous_at_critical_point :
    let V : ℝ → ℝ := fun x ↦ x ^ 2
    let c : ℝ → ℝ := fun _ ↦ 1
    ¬ ContinuousAt (pseudoProjection (0 : ℝ → ℝ) c V 1) 0 ∧
    ¬ LocallyLipschitz (pseudoProjection (0 : ℝ → ℝ) c V 1) := by
  dsimp only
  set V : ℝ → ℝ := fun x ↦ x ^ 2
  set c : ℝ → ℝ := fun _ ↦ 1
  let p : ℝ → ℝ := pseudoProjection (0 : ℝ → ℝ) c V 1
  have hgrad : ∀ x : ℝ, ∇ V x = 2 * x := fun x ↦
    (hasGradientAt_real (by simpa using hasDerivAt_pow 2 x)).gradient
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [pseudoProjection_of_gradient_eq_zero (by simp [hgrad])]
  have hp_pos : ∀ x : ℝ, 0 < x → p x = -x / 2 := fun x hx ↦ by
    have hnn : 0 ≤ ⟪∇ V x, (0 : ℝ → ℝ) x + c x⟫_ℝ + 1 * V x := by
      simp only [hgrad, Pi.zero_apply, zero_add, c, RCLike.inner_apply, conj_trivial, one_mul, V]
      positivity
    dsimp only [p]
    rw [pseudoProjection_apply, max_eq_right hnn, hgrad]
    simp only [Pi.zero_apply, zero_add, c, RCLike.inner_apply, conj_trivial, one_mul, V,
      Real.norm_eq_abs, sq_abs, smul_eq_mul]
    field_simp [hx.ne']
    ring
  have hnot_cont : ¬ ContinuousAt p 0 := by
    intro hcont
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    set x : ℝ := min (η / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hη) (by norm_num)
    have hx_lt : dist x 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)
    have hdist : dist (p x) (p 0) < 1 / 2 := hball hx_lt
    rw [hp_pos x hx_pos, hp0, Real.dist_eq] at hdist
    have habs : |-x / 2 - 1| = 1 + x / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith
  exact ⟨hnot_cont, fun hlip ↦ hnot_cont hlip.continuous.continuousAt⟩

/-- Everywhere `C¹`, non-critical potential
`V x = 1 + x + (2 / 3) * (if 0 ≤ x then x * Real.sqrt x else -((-x) * Real.sqrt (-x)))` on `ℝ`
whose derivative `deriv V x = 1 + Real.sqrt |x| ≥ 1` is continuous (`C⁰`) but not locally
Lipschitz at `0`. -/
def noncriticalC1Potential (x : ℝ) : ℝ :=
  1 + x + (2 / 3 : ℝ) * (if 0 ≤ x then x * Real.sqrt x else -((-x) * Real.sqrt (-x)))

@[simp, grind =]
theorem noncriticalC1Potential_apply (x : ℝ) :
    noncriticalC1Potential x =
      1 + x + (2 / 3 : ℝ) * (if 0 ≤ x then x * Real.sqrt x else -((-x) * Real.sqrt (-x))) := by
  rfl

private lemma hasDerivAt_noncriticalC1Potential (x : ℝ) :
    HasDerivAt noncriticalC1Potential (1 + Real.sqrt |x|) x := by
  let g : ℝ → ℝ := fun y ↦ if 0 ≤ y then y * Real.sqrt y else -((-y) * Real.sqrt (-y))
  have hg : HasDerivAt g ((3 / 2 : ℝ) * Real.sqrt |x|) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : g =ᶠ[𝓝 x] fun y ↦ -((-y) * Real.sqrt (-y)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [g, not_le.mpr hy]
      have hsq := (Real.hasDerivAt_sqrt (neg_pos.mpr hx).ne').comp x (hasDerivAt_id x).neg
      have hmul := (hasDerivAt_id x).neg.mul hsq
      have hneg0 : HasDerivAt (fun y ↦ -((-y) * Real.sqrt (-y)))
          (-(-1 * Real.sqrt (-x) + -x * (1 / (2 * Real.sqrt (-x)) * -1))) x := hmul.neg
      have hneg := hneg0.congr_of_eventuallyEq hev
      refine hneg.congr_deriv ?_
      have hsq_sq : Real.sqrt (-x) * Real.sqrt (-x) = -x :=
        Real.mul_self_sqrt (neg_pos.mpr hx).le
      have hne : Real.sqrt (-x) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hx)
      rw [abs_of_neg hx]
      field_simp [hne]
      linarith
    · rw [hasDerivAt_iff_tendsto_slope]
      have hslope : slope g 0 =ᶠ[𝓝[≠] (0 : ℝ)] fun y ↦ Real.sqrt |y| := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
        rw [slope_def_field]
        have hg0 : g 0 = 0 := by simp [g]
        rw [hg0, sub_zero, sub_zero]
        rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
        · simp only [g, not_le.mpr hy_neg, ↓reduceIte, abs_of_neg hy_neg]
          field_simp [hy]
        · simp only [g, hy_pos.le, ↓reduceIte, abs_of_pos hy_pos]
          field_simp [hy]
      have htend : Tendsto (fun y : ℝ ↦ Real.sqrt |y|) (𝓝[≠] 0) (𝓝 (Real.sqrt |(0 : ℝ)|)) :=
        (Real.continuous_sqrt.comp continuous_abs).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using htend.congr' hslope.symm
    · have hev : g =ᶠ[𝓝 x] fun y ↦ y * Real.sqrt y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [g, hy.le]
      have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
      have hpos0 : HasDerivAt (fun y ↦ y * Real.sqrt y)
          (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x := hmul
      have hpos := hpos0.congr_of_eventuallyEq hev
      refine hpos.congr_deriv ?_
      have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
      rw [abs_of_pos hx]
      field_simp [hne]
      linarith
  have hV := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add (hg.const_mul (2 / 3 : ℝ))
  refine hV.congr_deriv ?_
  ring

/-- On `ℝ`, `V = noncriticalC1Potential` is `C¹` (`ContDiff ℝ 1 V`) and locally Lipschitz
(`LocallyLipschitz V`) with continuous derivative `deriv V x = 1 + Real.sqrt |x| ≥ 1` everywhere
(`∀ x, ∇ V x ≠ 0`) and `pseudoProjection 0 0 V 1 ∈ lyapunovControllerSet 0 V 1 Set.univ`, yet
`¬ LocallyLipschitz (pseudoProjection (0 : ℝ → ℝ) (0 : ℝ → ℝ) V 1)`, showing necessity of local
Lipschitz regularity of `∇ V`. -/
theorem erratum_thm3_not_locallyLipschitz_noncritical :
    ContDiff ℝ 1 noncriticalC1Potential ∧
    LocallyLipschitz noncriticalC1Potential ∧
    (∀ x : ℝ, deriv noncriticalC1Potential x = 1 + Real.sqrt |x|) ∧
    (∀ x : ℝ, 1 ≤ ∇ noncriticalC1Potential x ∧ ∇ noncriticalC1Potential x ≠ 0) ∧
    pseudoProjection (0 : ℝ → ℝ) (0 : ℝ → ℝ) noncriticalC1Potential 1 ∈
      lyapunovControllerSet (0 : ℝ → ℝ) noncriticalC1Potential 1 Set.univ ∧
    ¬ LocallyLipschitz (pseudoProjection (0 : ℝ → ℝ) (0 : ℝ → ℝ) noncriticalC1Potential 1) := by
  have hderiv : ∀ x : ℝ, deriv noncriticalC1Potential x = 1 + Real.sqrt |x| := fun x ↦
    (hasDerivAt_noncriticalC1Potential x).deriv
  have hcd : ContDiff ℝ 1 noncriticalC1Potential := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_noncriticalC1Potential x).differentiableAt, ?_⟩
    rw [show deriv noncriticalC1Potential = fun x ↦ 1 + Real.sqrt |x| from funext hderiv]
    exact continuous_const.add (Real.continuous_sqrt.comp continuous_abs)
  have hgrad : ∀ x : ℝ, ∇ noncriticalC1Potential x = 1 + Real.sqrt |x| := fun x ↦
    (hasGradientAt_real (hasDerivAt_noncriticalC1Potential x)).gradient
  have hgrad_ge : ∀ x : ℝ, 1 ≤ ∇ noncriticalC1Potential x ∧ ∇ noncriticalC1Potential x ≠ 0 :=
    fun x ↦ by
      have h1 : 1 ≤ ∇ noncriticalC1Potential x := by
        rw [hgrad]
        linarith [Real.sqrt_nonneg |x|]
      exact ⟨h1, by linarith⟩
  refine ⟨hcd, hcd.locallyLipschitz, hderiv, hgrad_ge, ?_, fun hlip ↦ ?_⟩
  · exact pseudoProjection_mem_lyapunovControllerSet_of_ne_zero fun x _ ↦ (hgrad_ge x).2
  · let p : ℝ → ℝ := pseudoProjection (0 : ℝ → ℝ) (0 : ℝ → ℝ) noncriticalC1Potential 1
    obtain ⟨K, t, ht, hKt⟩ := hlip 0
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
    set s : ℝ := min (1 / 8 : ℝ) (min (r / 2) (1 / (4 * ((K : ℝ) + 1))))
    have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (half_pos hr) (by positivity))
    have hs_le_eighth : s ≤ 1 / 8 := min_le_left _ _
    have hs_le_r : s ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hs_le_K : s ≤ 1 / (4 * ((K : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hs2_mem : s ^ 2 ∈ t := by
      refine hrt ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg s)]
      have hs_lt_one : s < 1 := hs_le_eighth.trans_lt (by norm_num)
      calc s ^ 2 = s * s := sq s
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs_lt_one.le hs_pos.le
        _ = s := mul_one s
        _ ≤ r / 2 := hs_le_r
        _ < r := half_lt_self hr
    have h0_mem : (0 : ℝ) ∈ t := hrt (Metric.mem_ball_self hr)
    have hlip_ineq : |p (s ^ 2) - p 0| ≤ (K : ℝ) * s ^ 2 := by
      have h1 := hKt.dist_le_mul (s ^ 2) hs2_mem 0 h0_mem
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)] at h1
      exact h1
    have hp_nonneg : ∀ y : ℝ, 0 ≤ y →
        p y = -(1 + y + (2 / 3 : ℝ) * (y * Real.sqrt y)) / (1 + Real.sqrt y) := fun y hy ↦ by
      have hVy : noncriticalC1Potential y = 1 + y + (2 / 3 : ℝ) * (y * Real.sqrt y) := by
        simp [noncriticalC1Potential_apply, hy]
      have hgy : ∇ noncriticalC1Potential y = 1 + Real.sqrt y := by
        rw [hgrad, abs_of_nonneg hy]
      have hpos_V : 0 < noncriticalC1Potential y := by
        rw [hVy]
        positivity
      have hpos_g : 0 < 1 + Real.sqrt y := by positivity
      have hinner : ⟪∇ noncriticalC1Potential y, (0 : ℝ → ℝ) y + (0 : ℝ → ℝ) y⟫_ℝ +
          1 * noncriticalC1Potential y = noncriticalC1Potential y := by
        simp
      dsimp only [p]
      rw [pseudoProjection_apply, hinner, max_eq_right hpos_V.le]
      simp only [Pi.zero_apply, hgy, hVy, Real.norm_eq_abs, sq_abs, smul_eq_mul, zero_sub]
      field_simp [hpos_g.ne']
    have hp0_val : p 0 = -1 := by
      rw [hp_nonneg 0 le_rfl]
      norm_num
    have hps2_val : p (s ^ 2) = -(1 + s ^ 2 + (2 / 3 : ℝ) * s ^ 3) / (1 + s) := by
      rw [hp_nonneg (s ^ 2) (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      ring_nf
    have hdiff_eq : p (s ^ 2) - p 0 = s * (1 - s - (2 / 3 : ℝ) * s ^ 2) / (1 + s) := by
      rw [hps2_val, hp0_val]
      have h1s : 1 + s ≠ 0 := by positivity
      field_simp [h1s]
      ring
    have hnum_gt : (1 / 2 : ℝ) < 1 - s - (2 / 3 : ℝ) * s ^ 2 := by
      have hs2_le : s ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) hs_le_eighth
      linarith
    have hden_lt : 1 + s < 2 := by linarith
    have hlow : s / 4 < |p (s ^ 2) - p 0| := by
      have hpos_diff : 0 < p (s ^ 2) - p 0 := by
        rw [hdiff_eq]
        positivity
      rw [abs_of_pos hpos_diff, hdiff_eq]
      have h1 : s * (1 / 2 : ℝ) < s * (1 - s - (2 / 3 : ℝ) * s ^ 2) :=
        mul_lt_mul_of_pos_left hnum_gt hs_pos
      have h2 : s * (1 / 2 : ℝ) / 2 < s * (1 - s - (2 / 3 : ℝ) * s ^ 2) / (1 + s) := by
        calc s * (1 / 2 : ℝ) / 2
            < s * (1 - s - (2 / 3 : ℝ) * s ^ 2) / 2 := by linarith
          _ < s * (1 - s - (2 / 3 : ℝ) * s ^ 2) / (1 + s) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
      linarith
    have hKs_lt : (K : ℝ) * s < 1 / 4 := by
      have hK_pos : 0 < (K : ℝ) + 1 := by positivity
      calc (K : ℝ) * s
          ≤ (K : ℝ) * (1 / (4 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hs_le_K K.2
        _ = (K : ℝ) / (4 * ((K : ℝ) + 1)) := by ring
        _ < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hmul_lt : (K : ℝ) * s ^ 2 < s / 4 := by
      calc (K : ℝ) * s ^ 2
          = ((K : ℝ) * s) * s := by ring
        _ < (1 / 4 : ℝ) * s := mul_lt_mul_of_pos_right hKs_lt hs_pos
        _ = s / 4 := by ring
    linarith

/-! ### 5. `LyaGuide-CS` Update in Dimension `d ≥ 2` -/

/-- On `EuclideanSpace ℝ (Fin 2)` with `V x = (1 / 2) * ‖x‖ ^ 2`, `u = 0`, `c x = (1, 1)`, `δ = 1`,
and `x = (1, 1)`, normalizing each coordinate correction by `‖∇ V x‖ ^ 2 = 2` instead of
`(∇ V x i) ^ 2 = 1` produces `lyaGuideCSUpdateLiteral u c V δ x = 0`, yielding
`⟪∇ V x, u x + lyaGuideCSUpdateLiteral u c V δ x⟫_ℝ = 0 > -1 = -δ * V x` (and violating both the
standard and component-wise Lyapunov inequalities at `x`). -/
theorem erratum_algo_lyaguide_cs_dimension_two :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let δ : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let c_CS : EuclideanSpace ℝ (Fin 2) := lyaGuideCSUpdateLiteral u c V δ x
    c_CS = 0 ∧
    ⟪∇ V x, u x + c_CS⟫_ℝ = 0 ∧
    -δ * V x = -1 ∧
    -δ * V x < ⟪∇ V x, u x + c_CS⟫_ℝ ∧
    ∀ i : Fin 2, -δ * V x < ∇ V x i * (u x i + c_CS i) := by
  dsimp only
  set V : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  set u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  set c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  set δ : ℝ := 1
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hgrad : ∇ V x = x := by
    have heq : V = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by
      ext z
      simp [V]
    rw [heq, TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x, one_smul]
  have hnorm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hVx : V x = 1 := by
    simp [V, hnorm_sq]
  have hu0 : u x = 0 := rfl
  have hcCS : lyaGuideCSUpdateLiteral u c V δ x = 0 := by
    ext i
    rcases i with ⟨i, hi⟩
    interval_cases i <;>
      · simp only [lyaGuideCSUpdateLiteral_apply, hu0, PiLp.zero_apply, hgrad, hnorm_sq, hVx]
        norm_num [x, c, δ]
  refine ⟨hcCS, ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [hu0, hcCS, add_zero, inner_zero_right]
  · rw [hnorm_sq]
    norm_num [δ]
  · rw [hu0, hcCS, add_zero, inner_zero_right, hnorm_sq]
    norm_num [δ]
  · rw [hu0, hcCS, hnorm_sq]
    simp [δ]

/-! ### 6. Contraction and Wasserstein Robustness -/

private lemma lipschitzWith_anisotropicSpiralField :
    LipschitzWith 20 anisotropicSpiralField := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hsq : ‖anisotropicSpiralField a - anisotropicSpiralField b‖ ^ 2 ≤
      (20 * ‖a - b‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, anisotropicSpiralField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1),
      sq_nonneg (19 * (a 0 - b 0) + 19 * (a 1 - b 1))]
  exact le_of_sq_le_sq hsq (by positivity)

/-- For the 2D spiral flow `f = anisotropicSpiralField` and potential `V = anisotropicQuadV`
satisfying `⟪∇ V y, f y⟫_ℝ = -2 * V y` (`δ = 2 > 0`) globally, the pushforward marginals along
`Φ = TauCeti.flowOfLipschitz f hf` of `p₀ = Measure.dirac x₀` and `p₀Star = Measure.dirac 0` at
`t = 5 * Real.pi / 19 ∈ (0, 1]` are `Measure.dirac (x t)` and `Measure.dirac 0`, and satisfy
`ENNReal.ofReal (Real.exp (-2 * t)) * TauCeti.wassersteinEDist 2 p₀ p₀Star <
TauCeti.wassersteinEDist 2 (Measure.dirac (x t)) (Measure.dirac 0)`, showing that a scalar Lyapunov
condition with rate `δ` does not imply `W₂(p_t, p_t⋆) ≤ e^{-δ t} W₂(p₀, p₀⋆)`. -/
theorem erratum_thm_robust_scalar_lyapunov_insufficient :
    (∀ y : EuclideanSpace ℝ (Fin 2),
      ⟪∇ anisotropicQuadV y, anisotropicSpiralField y⟫_ℝ = -2 * anisotropicQuadV y) ∧
    (∃ (K : ℝ≥0) (hf : LipschitzWith K anisotropicSpiralField),
      ∀ t : ℝ,
        TauCeti.flowOfLipschitz anisotropicSpiralField hf t anisotropicSpiralInit =
          anisotropicSpiralOrbit t ∧
        TauCeti.flowOfLipschitz anisotropicSpiralField hf t 0 = 0 ∧
        (Measure.dirac anisotropicSpiralInit).map
          (TauCeti.flowOfLipschitz anisotropicSpiralField hf t) =
          Measure.dirac (anisotropicSpiralOrbit t) ∧
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).map
          (TauCeti.flowOfLipschitz anisotropicSpiralField hf t) =
          Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) ∧
    (let t : ℝ := 5 * Real.pi / 19
     let p₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac anisotropicSpiralInit
     let p₀Star : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
     0 < t ∧ t ≤ 1 ∧
     ENNReal.ofReal (Real.exp (-2 * t)) * TauCeti.wassersteinEDist 2 p₀ p₀Star <
       TauCeti.wassersteinEDist 2 (Measure.dirac (anisotropicSpiralOrbit t)) (Measure.dirac 0) ∧
     ENNReal.ofReal (Real.exp (-t)) * TauCeti.wassersteinEDist 2 p₀ p₀Star <
       TauCeti.wassersteinEDist 2 (Measure.dirac (anisotropicSpiralOrbit t))
         (Measure.dirac 0)) := by
  refine ⟨fun y ↦ ?_, ⟨20, lipschitzWith_anisotropicSpiralField, fun t ↦ ?_⟩, ?_⟩
  · rw [gradient_anisotropicQuadV, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      anisotropicSpiralField_apply, RCLike.inner_apply, conj_trivial, anisotropicQuadV_apply]
    ring
  · have hflow_x : TauCeti.flowOfLipschitz anisotropicSpiralField
        lipschitzWith_anisotropicSpiralField t anisotropicSpiralInit =
        anisotropicSpiralOrbit t := by
      have h := TauCeti.eq_flowOfLipschitz lipschitzWith_anisotropicSpiralField
        hasDerivAt_anisotropicSpiralOrbit t
      have h0 : anisotropicSpiralOrbit 0 = anisotropicSpiralInit := by
        ext i
        fin_cases i <;> simp
      rwa [h0, eq_comm] at h
    have hflow_0 : TauCeti.flowOfLipschitz anisotropicSpiralField
        lipschitzWith_anisotropicSpiralField t 0 = 0 := by
      refine (TauCeti.forall_flowOfLipschitz_eq_self_iff
        lipschitzWith_anisotropicSpiralField 0).mpr ?_ t
      ext i
      fin_cases i <;> simp
    refine ⟨hflow_x, hflow_0, ?_, ?_⟩
    · rw [Measure.map_dirac anisotropicSpiralInit, hflow_x]
    · rw [Measure.map_dirac (0 : EuclideanSpace ℝ (Fin 2)), hflow_0]
  · dsimp only
    set t : ℝ := 5 * Real.pi / 19
    have ht_pos : 0 < t := by positivity [Real.pi_pos]
    have ht_le : t ≤ 1 := by
      dsimp only [t]
      linarith [Real.pi_lt_d2]
    have hw_init : TauCeti.wassersteinEDist 2 (Measure.dirac anisotropicSpiralInit)
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) = 1 := by
      rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num : (2 : ℝ≥0∞) ≠ 0), edist_dist,
        dist_zero_right, norm_anisotropicSpiralInit, ENNReal.ofReal_one]
    have hw_t : TauCeti.wassersteinEDist 2 (Measure.dirac (anisotropicSpiralOrbit t))
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) =
        ENNReal.ofReal (10 * Real.exp (-t)) := by
      rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num : (2 : ℝ≥0∞) ≠ 0), edist_dist,
        dist_zero_right, norm_anisotropicSpiralOrbit_at_pi_div]
    rw [hw_init, hw_t, mul_one, mul_one]
    have hpos_rhs : 0 < 10 * Real.exp (-t) := by positivity
    refine ⟨ht_pos, ht_le, (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr ?_,
      (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr ?_⟩
    · have hexp_lt : Real.exp (-2 * t) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
      linarith [Real.exp_pos (-t)]
    · linarith [Real.exp_pos (-t)]

/-- Constant symmetric positive-definite gain matrix `K` on `Fin 2` with diagonal entries `2` and
off-diagonal entries `1`. -/
def noncommutingGainMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1

@[simp, grind =]
theorem noncommutingGainMatrix_apply (i j : Fin 2) :
    noncommutingGainMatrix i j = if i = j then 2 else 1 := by
  rfl

/-- Constant symmetric positive-definite linear gain operator
`K v = (2 * v 0 + v 1, v 0 + 2 * v 1)` on `EuclideanSpace ℝ (Fin 2)` corresponding to
`noncommutingGainMatrix`. -/
def noncommutingGain : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![2 * v 0 + v 1, v 0 + 2 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;>
          · simp
            ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;>
          · simp
            ring }

@[simp, grind =]
theorem noncommutingGain_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    noncommutingGain v i = (![2 * v 0 + v 1, v 0 + 2 * v 1] : Fin 2 → ℝ) i := by
  rfl

/-- Matrix-vector multiplication compatibility between `noncommutingGain` and
`noncommutingGainMatrix`. -/
theorem noncommutingGain_eq_mulVec (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    noncommutingGain v i = (noncommutingGainMatrix *ᵥ v.ofLp) i := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Strongly convex quadratic potential `V z = (1 / 2) * (z 0 ^ 2 + 100 * z 1 ^ 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def anisotropicConvexV (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z 0 ^ 2 + 100 * z 1 ^ 2)

@[simp, grind =]
theorem anisotropicConvexV_apply (z : EuclideanSpace ℝ (Fin 2)) :
    anisotropicConvexV z = (1 / 2 : ℝ) * (z 0 ^ 2 + 100 * z 1 ^ 2) := by
  rfl

private lemma hasGradientAt_anisotropicConvexV (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisotropicConvexV (WithLp.toLp 2 ![z 0, 100 * z 1]) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd : HasFDerivAt anisotropicConvexV
      ((1 / 2 : ℝ) • ((2 • p0 z ^ (2 - 1)) • p0 + (100 : ℝ) • (2 • p1 z ^ (2 - 1)) • p1)) z :=
    (((p0.hasFDerivAt (x := z)).pow 2).add
      (((p1.hasFDerivAt (x := z)).pow 2).const_mul 100)).const_mul (1 / 2 : ℝ)
  refine hfd.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul, p0, p1,
    EuclideanSpace.coe_proj]
  ring

private lemma gradient_anisotropicConvexV (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ anisotropicConvexV z = WithLp.toLp 2 ![z 0, 100 * z 1] :=
  (hasGradientAt_anisotropicConvexV z).gradient

private lemma fderiv_gradient_anisotropicConvexV (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (∇ anisotropicConvexV) z v = WithLp.toLp 2 ![v 0, 100 * v 1] := by
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 ![w 0, 100 * w 1]
        map_add' := fun a b ↦ by
          ext i
          rcases i with ⟨i, hi⟩
          interval_cases i <;> simp; ring
        map_smul' := fun c w ↦ by
          ext i
          rcases i with ⟨i, hi⟩
          interval_cases i <;> simp; ring }
  have heq : ∇ anisotropicConvexV = H := funext fun w ↦ gradient_anisotropicConvexV w
  rw [heq, H.fderiv]
  rfl

/-- On `EuclideanSpace ℝ (Fin 2)`, with `u = 0` (`L = 0`), constant symmetric positive-definite
operator `K = noncommutingGain` (`κ = 1, B = 0, ε = 0`), strongly convex quadratic
`V = anisotropicConvexV` (`m = 1`), and convex forward-invariant sublevel set
`S = sublevelSet V 100`, the points `x = (10, -1) ∈ S` and `y = (0, 0) ∈ S` satisfy
`⟪x - y, (-K (∇ V x)) - (-K (∇ V y))⟫_ℝ = 610 > -101 = -(1 * 1 - 0 - 0) * ‖x - y‖ ^ 2`
because `K` and `fderiv ℝ (∇ V)` do not commute. -/
theorem erratum_lem_lyap_to_contract_noncommuting :
    let K := noncommutingGain
    let V := anisotropicConvexV
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ -K (∇ V z)
    let S : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet V 100
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, -1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    (∀ v w : EuclideanSpace ℝ (Fin 2), ⟪w, K v⟫_ℝ = ⟪K w, v⟫_ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, K v⟫_ℝ) ∧
    (∀ z v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ) ∧
    Convex ℝ S ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ⟪∇ V z, f z⟫_ℝ ≤ 0) ∧
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 ∈ S → (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) → ∀ t ≥ 0, γ t ∈ S) ∧
    (x ∈ S ∧ y ∈ S) ∧
    ⟪x - y, f x - f y⟫_ℝ = 610 ∧
    -(1 * 1 - 0 - 0 : ℝ) * ‖x - y‖ ^ 2 = -101 ∧
    -(1 * 1 - 0 - 0 : ℝ) * ‖x - y‖ ^ 2 < ⟪x - y, f x - f y⟫_ℝ := by
  dsimp only
  set K := noncommutingGain
  set V := anisotropicConvexV
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ -K (∇ V z)
  set S : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet V 100
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, -1]
  set y : EuclideanSpace ℝ (Fin 2) := 0
  have hK_symm : ∀ v w : EuclideanSpace ℝ (Fin 2), ⟪w, K v⟫_ℝ = ⟪K w, v⟫_ℝ := fun v w ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, K, noncommutingGain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hK_pos : ∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, K v⟫_ℝ := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, K, noncommutingGain_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hV_sc : ∀ z v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ :=
    fun z v ↦ by
      rw [fderiv_gradient_anisotropicConvexV, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v 1)]
  have hS_conv : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    intro a ha b hb t s ht hs hts
    change V (t • a + s • b) ≤ 100
    have ha' : a 0 ^ 2 + 100 * a 1 ^ 2 ≤ 200 := by
      have := ha
      simp only [S, mem_sublevelSet_iff, V, anisotropicConvexV_apply] at this
      linarith
    have hb' : b 0 ^ 2 + 100 * b 1 ^ 2 ≤ 200 := by
      have := hb
      simp only [S, mem_sublevelSet_iff, V, anisotropicConvexV_apply] at this
      linarith
    have hq0 : (t * a 0 + s * b 0) ^ 2 ≤ t * a 0 ^ 2 + s * b 0 ^ 2 := by
      have hid : t * a 0 ^ 2 + s * b 0 ^ 2 - (t * a 0 + s * b 0) ^ 2 =
          t * s * (a 0 - b 0) ^ 2 := by
        calc t * a 0 ^ 2 + s * b 0 ^ 2 - (t * a 0 + s * b 0) ^ 2
            = t * (1 - t) * a 0 ^ 2 - 2 * t * s * a 0 * b 0 + s * (1 - s) * b 0 ^ 2 := by ring
          _ = t * s * a 0 ^ 2 - 2 * t * s * a 0 * b 0 + t * s * b 0 ^ 2 := by
              rw [show (1 : ℝ) - t = s by linarith, show (1 : ℝ) - s = t by linarith]; ring
          _ = t * s * (a 0 - b 0) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ht.le hs.le) (sq_nonneg (a 0 - b 0))]
    have hq1 : (t * a 1 + s * b 1) ^ 2 ≤ t * a 1 ^ 2 + s * b 1 ^ 2 := by
      have hid : t * a 1 ^ 2 + s * b 1 ^ 2 - (t * a 1 + s * b 1) ^ 2 =
          t * s * (a 1 - b 1) ^ 2 := by
        calc t * a 1 ^ 2 + s * b 1 ^ 2 - (t * a 1 + s * b 1) ^ 2
            = t * (1 - t) * a 1 ^ 2 - 2 * t * s * a 1 * b 1 + s * (1 - s) * b 1 ^ 2 := by ring
          _ = t * s * a 1 ^ 2 - 2 * t * s * a 1 * b 1 + t * s * b 1 ^ 2 := by
              rw [show (1 : ℝ) - t = s by linarith, show (1 : ℝ) - s = t by linarith]; ring
          _ = t * s * (a 1 - b 1) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ht.le hs.le) (sq_nonneg (a 1 - b 1))]
    simp only [V, anisotropicConvexV_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hlyap : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪∇ V z, f z⟫_ℝ ≤ 0 := fun z ↦ by
    simp only [f, inner_neg_right]
    linarith [hK_pos (∇ V z), sq_nonneg ‖∇ V z‖]
  have hinv : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 ∈ S → (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) → ∀ t ≥ 0, γ t ∈ S := by
    intro γ hγ0 hγ t ht
    have hV_diff : ∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ V z := fun z ↦
      (hasGradientAt_anisotropicConvexV z).differentiableAt
    have hcont : ContinuousOn (fun r ↦ V (γ r)) (Ici 0) :=
      (continuous_iff_continuousAt.mpr fun z ↦ (hV_diff z).continuousAt).comp
        (continuous_iff_continuousAt.mpr fun r ↦ (hγ r).continuousAt) |>.continuousOn
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun q ↦ V (γ q)) ⟪∇ V (γ r), f (γ r)⟫_ℝ (Ici r) r := fun r _ ↦
      hasDerivWithinAt_comp_of_differentiableAt (hV_diff (γ r)) (hγ r).hasDerivWithinAt
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont hderiv
      (fun r _ ↦ by simpa using hlyap (γ r)) ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
    exact hle.trans hγ0
  have hx_mem : x ∈ S := by
    simp only [S, mem_sublevelSet_iff, V, anisotropicConvexV_apply, x, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hy_mem : y ∈ S := by
    simp only [S, mem_sublevelSet_iff, V, anisotropicConvexV_apply, y, PiLp.zero_apply]
    norm_num
  have hnorm_xy_sq : ‖x - y‖ ^ 2 = 101 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, y]
    norm_num
  have hinner_val : ⟪x - y, f x - f y⟫_ℝ = 610 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.neg_apply, f, K, V, noncommutingGain_apply,
      gradient_anisotropicConvexV, x, y, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hrhs_val : -(1 * 1 - 0 - 0 : ℝ) * ‖x - y‖ ^ 2 = -101 := by
    rw [hnorm_xy_sq]
    norm_num
  refine ⟨hK_symm, hK_pos, hV_sc, hS_conv, hlyap, hinv, ⟨hx_mem, hy_mem⟩, hinner_val, hrhs_val, ?_⟩
  linarith

end Papers.arxiv_2607_14272

end
