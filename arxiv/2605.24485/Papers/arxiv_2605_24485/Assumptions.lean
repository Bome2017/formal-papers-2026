/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Standing Assumptions and Gibbs-Heat Objects

Foundational assumptions, Gibbs/heat/control definitions, and integrability and positivity APIs
for Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `BasicAssumptions`: standing regularity, coercivity, and exponential-moment
  assumptions on `f : EuclideanSpace ℝ (Fin d) → ℝ`, with `integrable_fderiv_mul_exp`,
  `integrable_abs_mul_exp`, `minVal`, `minVal_le`, `exists_minimizer`, and
  `of_quadLowerBound_polyDeriv`.
* `UniqueMinAssumptions`, `UniqueMinAssumptions.minVal_eq`:
  uniqueness of the global minimizer `xStar` and identification of `minVal`.
* `hessianMatrix`: coordinate Hessian matrix of `g` at `x`, with symmetry,
  quadratic form, and Laplacian trace identities.
* `NondegenerateAssumptions`: local `C^4` regularity and positive definiteness of
  the Hessian at `xStar`.
* `diffHeatKernel`, `invTemp`, `partitionFunc`, `gibbsDensity`, `gibbsMeasure`: diffusion heat
  kernel `G_r`, inverse temperature `α_λ`, partition function `M_λ`, and terminal Gibbs
  density/measure `π_λ`.
* `hLambda`, `hLambdaClosed`, `phiLambda`, `valueFun`, `valueFunClosed`, `optimalDrift`:
  Hopf–Cole heat solution `h_λ`, regularized potential `Φ_λ`, value function `V_λ`, and
  optimal Markov feedback `u_λ^*`.
* `penalizedEnergy`, `normConst`, `normConstPaper`, `condTermDensity`, `condTermMeasure`,
  `barycenter`, `condTermCov`, `traceCovSegment`: proximally penalized energy, conditional terminal
  law `η_{λ,t,x}`, barycenter `a_λ(t,x)`, covariance matrix, and segment trace covariance
  `C_{η_λ}(t,x_1,x_2)`.

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Assumption `\ref{basic_ass}`: `BasicAssumptions`
* Equations `\eqref{criterion_intro}`–`\eqref{direct_value_formula}`: `diffHeatKernel`, `invTemp`,
  `partitionFunc`, `gibbsDensity`, `hLambda`, `phiLambda`, `valueFun`, `optimalDrift`
* Equations `\eqref{terminal_eta}`, `\eqref{penalized_energy}`, `\eqref{def_a_lambda}`,
  `\eqref{eq:Ceta}`, `\eqref{eq:covariance}`: `condTermDensity`, `penalizedEnergy`, `normConst`,
  `normConstPaper`, `barycenter`, `condTermCov`, `traceCovSegment`
* Assumption `\ref{unique_min}`: `UniqueMinAssumptions`
* Assumption `\ref{nondegenerate_ass}`: `NondegenerateAssumptions`

## Formalization Notes

* In Proposition `\ref{penalized_gibbs}` (`LLTT_optimal_optimizer.tex`, line 440), the
  normalization constant `Z_{\lambda,t,x}` is written as
  `(4\pi\beta(T-t))^{-d/2} \int \exp(-\alpha_\lambda \mathcal{E}_{\lambda,t,x}(z))\,dz`
  (`normConstPaper`), which retains an extra prefactor `(4\pi\beta(T-t))^{-d/2}` and equals
  `M_\lambda h_\lambda(t,x)`; the unit-integral density `\eta_{\lambda,t,x}` has denominator
  `normConst = \int \exp(-\alpha_\lambda \mathcal{E}_{\lambda,t,x}(z))\,dz`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Standing Assumptions and Canonical Minimizer -/

/-- Standing assumptions on `f : EuclideanSpace ℝ (Fin d) → ℝ`: twice continuously
differentiable, bounded below, coercive at infinity, and exponentially integrable together with
its gradient and Hessian against `exp (-c * f)` for all `c > 0`. -/
structure BasicAssumptions {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `f` is twice continuously differentiable on `ℝ^d`. -/
  contDiff : ContDiff ℝ 2 f
  /-- `f` is bounded from below. -/
  bddBelow : BddBelow (Set.range f)
  /-- `f(x) → +∞` as `‖x‖ → ∞`. -/
  coercive : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop
  /-- `exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
  integrable_exp : ∀ c > 0, Integrable (fun y ↦ Real.exp (-c * f y))
  /-- `‖∇f‖ * exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
  integrable_grad_mul_exp : ∀ c > 0, Integrable (fun y ↦ ‖gradient f y‖ * Real.exp (-c * f y))
  /-- `‖D²f‖ * exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
  integrable_hess_mul_exp :
    ∀ c > 0, Integrable (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖ * Real.exp (-c * f y))

/-- The global minimum value `f_* = inf_{x ∈ ℝ^d} f(x)`. -/
def minVal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := sInf (Set.range f)

/-- Definitional unfolding of `minVal`. -/
theorem minVal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    minVal f = sInf (Set.range f) := rfl

namespace BasicAssumptions

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `‖Df‖ * exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
theorem integrable_fderiv_mul_exp (hf : BasicAssumptions f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y ↦ ‖fderiv ℝ f y‖ * Real.exp (-c * f y)) := by
  refine (hf.integrable_grad_mul_exp c hc).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [TauCeti.norm_gradient_eq_norm_fderiv]

/-- `|f| * exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
theorem integrable_abs_mul_exp (hf : BasicAssumptions f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y ↦ |f y| * Real.exp (-c * f y)) := by
  obtain ⟨m, hm⟩ := hf.bddBelow
  have hcont : Continuous f := hf.contDiff.continuous
  have hmeas : AEStronglyMeasurable (fun y ↦ |f y| * Real.exp (-c * f y)) volume :=
    (hcont.abs.mul (Real.continuous_exp.comp (continuous_const.mul hcont))).aestronglyMeasurable
  set C : ℝ := Real.exp (-(c / 2) * m) * (|m| + 2 / c)
  refine ((hf.integrable_exp (c / 2) (half_pos hc)).const_mul C).mono' hmeas
    (ae_of_all _ fun y ↦ ?_)
  have hs : 0 ≤ f y - m := sub_nonneg.2 (hm (Set.mem_range_self y))
  have hexp_ge : c / 2 * (f y - m) ≤ Real.exp (c / 2 * (f y - m)) := by
    linarith [Real.add_one_le_exp (c / 2 * (f y - m))]
  have hlin : (f y - m) * Real.exp (-(c / 2) * (f y - m)) ≤ 2 / c := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc f y - m = (2 / c) * (c / 2 * (f y - m)) := by field_simp
      _ ≤ (2 / c) * Real.exp (c / 2 * (f y - m)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have habs : |f y| ≤ (f y - m) + |m| := by
    calc |f y| = |(f y - m) + m| := by ring_nf
      _ ≤ |f y - m| + |m| := abs_add_le _ _
      _ = (f y - m) + |m| := by rw [abs_of_nonneg hs]
  have hhalf : |f y| * Real.exp (-(c / 2) * f y) ≤ C := by
    have hsplit : Real.exp (-(c / 2) * f y) =
        Real.exp (-(c / 2) * m) * Real.exp (-(c / 2) * (f y - m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le1 : Real.exp (-(c / 2) * (f y - m)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    rw [hsplit]
    calc |f y| * (Real.exp (-(c / 2) * m) * Real.exp (-(c / 2) * (f y - m)))
        ≤ ((f y - m) + |m|) *
            (Real.exp (-(c / 2) * m) * Real.exp (-(c / 2) * (f y - m))) := by gcongr
      _ = Real.exp (-(c / 2) * m) *
            (|m| * Real.exp (-(c / 2) * (f y - m)) +
              (f y - m) * Real.exp (-(c / 2) * (f y - m))) := by ring
      _ ≤ Real.exp (-(c / 2) * m) * (|m| * 1 + 2 / c) := by gcongr
      _ = C := by simp [C, mul_one]
  have hfull : Real.exp (-c * f y) =
      Real.exp (-(c / 2) * f y) * Real.exp (-(c / 2) * f y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_of_nonneg (by positivity), hfull, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

/-- Every value of `f` is at least `minVal f` when `f` satisfies `BasicAssumptions`. -/
theorem minVal_le (hf : BasicAssumptions f) (y : EuclideanSpace ℝ (Fin d)) :
    minVal f ≤ f y := by
  rw [minVal_def]
  exact csInf_le hf.bddBelow (Set.mem_range_self y)

/-- Under `BasicAssumptions f`, `f` attains a global minimum on `ℝ^d`. -/
theorem exists_minimizer (hf : BasicAssumptions f) : ∃ x₀, ∀ y, f x₀ ≤ f y :=
  hf.contDiff.continuous.exists_forall_le
    (hf.coercive.mono_left Metric.cobounded_eq_cocompact.symm.le)

/-- Sufficient condition for `BasicAssumptions`: `C^2` regularity, a quadratic lower bound
`a * ‖x‖^2 - b ≤ f x` (`a > 0`), and polynomial growth of `Df` and `D²f`. -/
theorem of_quadLowerBound_polyDeriv (hf : ContDiff ℝ 2 f) {a b Cg Ch : ℝ} {pg ph : ℕ}
    (ha : 0 < a) (hquad : ∀ x, a * ‖x‖ ^ 2 - b ≤ f x)
    (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ Cg * (1 + ‖x‖) ^ pg)
    (hhess : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Ch * (1 + ‖x‖) ^ ph) :
    BasicAssumptions f := by
  have hb : BddBelow (Set.range f) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hsq : 0 ≤ a * ‖x‖ ^ 2 := by positivity
    linarith [hquad x]
  have hcoerc : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop := by
    have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop
    exact tendsto_atTop_mono hquad ((hsq.const_mul_atTop ha).atTop_add tendsto_const_nhds)
  have hdom : ∀ c > 0, ∀ m : ℕ, ∃ K > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ m * Real.exp (-c * f y) ≤
        K * TauCeti.heatKernel (2 * (4 * (c * a))⁻¹) y := by
    intro c hc m
    set t : ℝ := (4 * (c * a))⁻¹
    have ht : 0 < t := by positivity
    obtain ⟨C, hC0, hC⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) ht m
    set K₀ : ℝ := Real.exp (c * b) * (4 * π * t) ^ ((d : ℝ) / 2)
    refine ⟨K₀ * C, by positivity, fun y ↦ ?_⟩
    have hexp_le : Real.exp (-c * f y) ≤ K₀ * TauCeti.heatKernel t y := by
      have h1 : -c * f y ≤ c * b - (c * a) * ‖y‖ ^ 2 := by nlinarith [hquad y]
      have h2 : Real.exp (-c * f y) ≤ Real.exp (c * b) * Real.exp (-(c * a) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add, show c * b + -(c * a) * ‖y‖ ^ 2 = c * b - (c * a) * ‖y‖ ^ 2 by ring]
        exact Real.exp_le_exp.2 h1
      have hhk : Real.exp (-(c * a) * ‖y‖ ^ 2) =
          (4 * π * t) ^ ((d : ℝ) / 2) * TauCeti.heatKernel t y := by
        rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        have harg : -‖y‖ ^ 2 / (4 * t) = -(c * a) * ‖y‖ ^ 2 := by simp only [t]; field_simp
        rw [harg, ← mul_assoc, neg_div, Real.rpow_neg (by positivity),
          mul_inv_cancel₀ (by positivity), one_mul]
      calc Real.exp (-c * f y)
          ≤ Real.exp (c * b) * Real.exp (-(c * a) * ‖y‖ ^ 2) := by
            simpa only [neg_mul, mul_assoc] using h2
        _ = K₀ * TauCeti.heatKernel t y := by
            rw [hhk]
            simp [K₀, mul_assoc]
    calc (1 + ‖y‖) ^ m * Real.exp (-c * f y)
        ≤ (1 + ‖y‖) ^ m * (K₀ * TauCeti.heatKernel t y) := by gcongr
      _ = K₀ * ((1 + ‖y‖) ^ m * TauCeti.heatKernel t y) := by ring
      _ ≤ K₀ * (C * TauCeti.heatKernel (2 * t) y) :=
          mul_le_mul_of_nonneg_left (hC y) (by positivity)
      _ = (K₀ * C) * TauCeti.heatKernel (2 * t) y := by ring
  refine ⟨hf, hb, hcoerc, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨K, _, hK⟩ := hdom c hc 0
    have hcont : Continuous (fun y ↦ Real.exp (-c * f y)) :=
      Real.continuous_exp.comp (continuous_const.mul hf.continuous)
    have hint : Integrable (fun y ↦
        K * TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (2 * (4 * (c * a))⁻¹) y) :=
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) (by positivity)).const_mul K
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_of_nonneg (Real.exp_pos _).le]
    simpa using hK y
  · obtain ⟨K, _, hK⟩ := hdom c hc pg
    have hcont_fd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).continuous
    have hcont : Continuous (fun y ↦ ‖gradient f y‖ * Real.exp (-c * f y)) := by
      simp_rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact hcont_fd.norm.mul (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
    have hCg : 0 ≤ Cg := by simpa using (norm_nonneg _).trans (hgrad 0)
    have hint : Integrable (fun y ↦ (Cg * K) *
        TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (2 * (4 * (c * a))⁻¹) y) :=
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) (by positivity)).const_mul
        (Cg * K)
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_of_nonneg (by positivity), TauCeti.norm_gradient_eq_norm_fderiv]
    calc ‖fderiv ℝ f y‖ * Real.exp (-c * f y)
        ≤ Cg * (1 + ‖y‖) ^ pg * Real.exp (-c * f y) := by gcongr; exact hgrad y
      _ ≤ Cg * (K * TauCeti.heatKernel (2 * (4 * (c * a))⁻¹) y) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK y) hCg
      _ = (Cg * K) * TauCeti.heatKernel (2 * (4 * (c * a))⁻¹) y := by ring
  · obtain ⟨K, _, hK⟩ := hdom c hc ph
    have hcont_h : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
    have hcont_hn : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖) := hcont_h.norm
    have hcont : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖ * Real.exp (-c * f y)) :=
      hcont_hn.mul (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
    have hCh : 0 ≤ Ch := by simpa using (norm_nonneg _).trans (hhess 0)
    have hint : Integrable (fun y ↦ (Ch * K) *
        TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (2 * (4 * (c * a))⁻¹) y) :=
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) (by positivity)).const_mul
        (Ch * K)
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_of_nonneg (by positivity)]
    calc ‖fderiv ℝ (fderiv ℝ f) y‖ * Real.exp (-c * f y)
        ≤ Ch * (1 + ‖y‖) ^ ph * Real.exp (-c * f y) := by gcongr; exact hhess y
      _ ≤ Ch * (K * TauCeti.heatKernel (2 * (4 * (c * a))⁻¹) y) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK y) hCh
      _ = (Ch * K) * TauCeti.heatKernel (2 * (4 * (c * a))⁻¹) y := by ring

end BasicAssumptions

/-- Assumption that `f` satisfies `BasicAssumptions f` and has a unique global minimizer
`xStar ∈ ℝ^d`. -/
structure UniqueMinAssumptions {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Standing regularity, coercivity, and exponential-integrability assumptions. -/
  basic : BasicAssumptions f
  /-- `xStar` is a global minimizer of `f`. -/
  isMin : ∀ y, f xStar ≤ f y
  /-- `xStar` is the unique global minimizer of `f`. -/
  unique : ∀ y, f y ≤ f xStar → y = xStar

/-- Under `UniqueMinAssumptions f xStar`, the global minimum value equals `f xStar`. -/
theorem UniqueMinAssumptions.minVal_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : UniqueMinAssumptions f xStar) :
    minVal f = f xStar := by
  refine le_antisymm (hf.basic.minVal_le xStar) ?_
  rw [minVal_def]
  exact le_csInf (Set.range_nonempty f) (Set.forall_mem_range.2 hf.isMin)

/-- Coordinate Hessian matrix of `g : EuclideanSpace ℝ (Fin d) → ℝ` at `x`:
`(hessianMatrix g x) i j = D²g(x)(e_i, e_j)`. -/
def hessianMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix g x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Coordinate entry formula for `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix g x i j =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- At a `C^2` point `x`, the Hessian matrix is symmetric. -/
theorem isSymm_hessianMatrix {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    (hessianMatrix g x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact hg.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- At a `C^2` point `x`, the Hessian matrix is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_hessianMatrix {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    (hessianMatrix g x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_hessianMatrix hg)

/-- Quadratic form of the coordinate Hessian matrix equals the second Fréchet derivative. -/
theorem quadraticForm_hessianMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (hessianMatrix g x *ᵥ v.ofLp) = fderiv ℝ (fderiv ℝ g) x v v := by
  classical
  have hv : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, hessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inner product pairing against `(hessianMatrix g x).toEuclideanLin` equals `D²g(x)`. -/
theorem inner_toEuclideanLin_hessianMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (hessianMatrix g x).toEuclideanLin v⟫_ℝ = fderiv ℝ (fderiv ℝ g) x u v := by
  classical
  have hu : u = ∑ i : Fin d, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u).symm
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_rhs => rw [hu, hv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hessianMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The trace of the Hessian matrix equals the Laplacian `Δ g x`. -/
theorem trace_hessianMatrix_eq_laplacian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix g x).trace = Δ g x := by
  classical
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [Matrix.trace, Matrix.diag_apply, hessianMatrix_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]

/-- Nondegeneracy assumption for Laplace asymptotics: `f` has a unique global minimizer
`xStar`, is `C^4` in a neighborhood of `xStar`, and has positive definite Hessian at `xStar`. -/
structure NondegenerateAssumptions {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- `f` satisfies `BasicAssumptions` and has unique global minimizer `xStar`. -/
  uniqueMin : UniqueMinAssumptions f xStar
  /-- `f` is `C^4` at (hence in a neighborhood of) `xStar`. -/
  contDiffAt : ContDiffAt ℝ 4 f xStar
  /-- The Hessian matrix `D²f(xStar)` is positive definite. -/
  posDef_hessian : (hessianMatrix f xStar).PosDef

/-! ### 2. Core Gibbs, Heat, and Control Definitions -/

/-- Diffusion heat kernel `G_r(z) = (4πβr)^(-d/2) exp (-‖z‖² / (4βr))` on `ℝ^d`. -/
def diffHeatKernel {d : ℕ} (β r : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatKernel (β * r) z

/-- Definitional unfolding of `diffHeatKernel`. -/
theorem diffHeatKernel_def {d : ℕ} (β r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    diffHeatKernel β r z = TauCeti.heatKernel (β * r) z := rfl

/-- Explicit Gaussian formula for `diffHeatKernel`. -/
theorem diffHeatKernel_apply {d : ℕ} (β r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    diffHeatKernel β r z =
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * (β * r))) := by
  rw [diffHeatKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

/-- `diffHeatKernel β r z` is strictly positive whenever `β > 0` and `r > 0`. -/
theorem diffHeatKernel_pos {d : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin d)) : 0 < diffHeatKernel β r z :=
  TauCeti.heatKernel_pos (mul_pos hβ hr) z

/-- `diffHeatKernel β r z` is bounded above by `(4πβr)^(-d/2)` whenever `β > 0` and `r > 0`. -/
theorem diffHeatKernel_le {d : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin d)) :
    diffHeatKernel β r z ≤ (4 * π * (β * r)) ^ (-(d : ℝ) / 2) := by
  simpa only [diffHeatKernel_def, finrank_euclideanSpace_fin] using
    TauCeti.heatKernel_le (mul_pos hβ hr) z

/-- `diffHeatKernel` is even in the spatial variable. -/
@[simp]
theorem diffHeatKernel_neg {d : ℕ} (β r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    diffHeatKernel β r (-z) = diffHeatKernel β r z :=
  TauCeti.heatKernel_neg (β * r) z

/-- `diffHeatKernel` is Lebesgue integrable for `β > 0` and `r > 0`. -/
theorem integrable_diffHeatKernel {d : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    Integrable (diffHeatKernel (d := d) β r) :=
  TauCeti.integrable_heatKernel (mul_pos hβ hr)

/-- `diffHeatKernel` has total integral `1` for `β > 0` and `r > 0`. -/
@[simp]
theorem integral_diffHeatKernel {d : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∫ z : EuclideanSpace ℝ (Fin d), diffHeatKernel β r z = 1 :=
  TauCeti.integral_heatKernel (mul_pos hβ hr)

/-- `diffHeatKernel β r` is `C^k` smooth in space for every `k`. -/
theorem contDiff_diffHeatKernel {d : ℕ} (β r : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (diffHeatKernel (d := d) β r) :=
  TauCeti.contDiff_heatKernel (β * r)

/-- Inverse temperature `α_λ = T / (2λβ)`. -/
def invTemp (T β lam : ℝ) : ℝ := T / (2 * lam * β)

/-- Definitional unfolding of `invTemp`. -/
theorem invTemp_def (T β lam : ℝ) : invTemp T β lam = T / (2 * lam * β) := rfl

/-- `invTemp T β lam > 0` whenever `T > 0`, `β > 0`, and `lam > 0`. -/
theorem invTemp_pos {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    0 < invTemp T β lam := by
  rw [invTemp_def]; positivity

/-- Identity `2β α_λ = T / λ` for `β ≠ 0` and `lam ≠ 0`. -/
theorem two_mul_beta_mul_invTemp {T β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) :
    2 * β * invTemp T β lam = T / lam := by
  rw [invTemp_def]; field_simp

/-- Partition function `M_λ = ∫ exp (-α_λ f(y)) dy`. -/
def partitionFunc {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) : ℝ :=
  ∫ y, Real.exp (-invTemp T β lam * f y)

/-- Definitional unfolding of `partitionFunc`. -/
theorem partitionFunc_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) :
    partitionFunc f T β lam = ∫ y, Real.exp (-invTemp T β lam * f y) := rfl

/-- Terminal Gibbs density `π_λ(y) = exp (-α_λ f(y)) / M_λ`. -/
def gibbsDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity f T β lam y = Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam := rfl

/-- Terminal Gibbs probability measure `π_λ(y) dy`. -/
def gibbsMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (gibbsDensity f T β lam y)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) :
    gibbsMeasure f T β lam =
      volume.withDensity fun y ↦ ENNReal.ofReal (gibbsDensity f T β lam y) := rfl

/-- Positivity of an everywhere positive integrable function on `EuclideanSpace ℝ (Fin d)`. -/
private lemma integral_pos_of_pos_integrable {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_pos : ∀ y, 0 < g y) (hg_int : Integrable g) : 0 < ∫ y, g y := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hg_pos y).le) hg_int]
  have hsupp : Function.support g = Set.univ :=
    Set.eq_univ_iff_forall.2 fun y ↦ (hg_pos y).ne'
  rw [hsupp]
  exact (isOpen_univ.measure_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d)))
    Set.univ_nonempty).bot_lt

/-- `partitionFunc f T β lam > 0` under `BasicAssumptions f` for `T, β, lam > 0`. -/
theorem partitionFunc_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    0 < partitionFunc f T β lam := by
  rw [partitionFunc_def]
  exact integral_pos_of_pos_integrable (fun _ ↦ Real.exp_pos _)
    (hf.integrable_exp _ (invTemp_pos hT hβ hlam))

/-- `gibbsDensity f T β lam y > 0` everywhere under `BasicAssumptions f` for `T, β, lam > 0`. -/
theorem gibbsDensity_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity f T β lam y := by
  rw [gibbsDensity_def]
  exact div_pos (Real.exp_pos _) (partitionFunc_pos hf hT hβ hlam)

/-- `gibbsDensity f T β lam` is integrable under `BasicAssumptions f` for `T, β, lam > 0`. -/
theorem integrable_gibbsDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (gibbsDensity f T β lam) := by
  have hfun : gibbsDensity f T β lam =
      fun y ↦ Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam :=
    funext (gibbsDensity_def f T β lam)
  rw [hfun]
  exact (hf.integrable_exp _ (invTemp_pos hT hβ hlam)).div_const _

/-- Total integral of `gibbsDensity f T β lam` is `1`. -/
theorem integral_gibbsDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ y, gibbsDensity f T β lam y = 1 := by
  simp only [gibbsDensity_def, integral_div, ← partitionFunc_def]
  exact div_self (partitionFunc_pos hf hT hβ hlam).ne'

/-- `gibbsMeasure f T β lam` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    IsProbabilityMeasure (gibbsMeasure f T β lam) where
  measure_univ := by
    rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gibbsDensity hf hT hβ hlam)
        (ae_of_all _ fun y ↦ (gibbsDensity_pos hf hT hβ hlam y).le),
      integral_gibbsDensity hf hT hβ hlam, ENNReal.ofReal_one]

/-- Pointwise upper bound `π_λ(y) ≤ exp (-α_λ minVal f) / M_λ`. -/
theorem gibbsDensity_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity f T β lam y ≤
      Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  have hM : 0 < partitionFunc f T β lam := partitionFunc_pos hf hT hβ hlam
  rw [gibbsDensity_def]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hM.le
  nlinarith [hf.minVal_le y]

/-- Hopf–Cole backward heat solution `h_λ(t, x) = (G_{T-t} * π_λ)(x)`. -/
def hLambda {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (diffHeatKernel β (T - t) ⋆ gibbsDensity f T β lam) x

/-- Definitional unfolding of `hLambda`. -/
theorem hLambda_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambda f T β lam t x = (diffHeatKernel β (T - t) ⋆ gibbsDensity f T β lam) x := rfl

/-- Integral representation `h_λ(t, x) = ∫ G_{T-t}(x - y) π_λ(y) dy`. -/
theorem hLambda_eq_integral {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambda f T β lam t x =
      ∫ y, diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y := by
  rw [hLambda_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self
    (fun y ↦ diffHeatKernel β (T - t) y * gibbsDensity f T β lam (x - y)) volume x]
  simp only [sub_sub_cancel]

/-- Extension of `h_λ` to `[0, T]` equal to `h_λ(t, x)` for `t < T` and `π_λ(x)` at `t = T`. -/
def hLambdaClosed {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t < T then hLambda f T β lam t x else gibbsDensity f T β lam x

/-- Definitional unfolding of `hLambdaClosed`. -/
theorem hLambdaClosed_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambdaClosed f T β lam t x =
      if t < T then hLambda f T β lam t x else gibbsDensity f T β lam x := rfl

/-- For `t < T`, `hLambdaClosed` coincides with `hLambda`. -/
theorem hLambdaClosed_eq_of_lt {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) {T β lam t : ℝ}
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    hLambdaClosed f T β lam t x = hLambda f T β lam t x := by
  simp [hLambdaClosed_def, ht]

/-- At terminal time `t = T`, `hLambdaClosed` equals `gibbsDensity`. -/
@[simp]
theorem hLambdaClosed_T {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambdaClosed f T β lam T x = gibbsDensity f T β lam x := by
  simp [hLambdaClosed_def]

/-- Regularized potential `Φ_λ(t, x) = -2β log h_λ(t, x)`. -/
def phiLambda {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * β * Real.log (hLambda f T β lam t x)

/-- Definitional unfolding of `phiLambda`. -/
theorem phiLambda_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phiLambda f T β lam t x = -2 * β * Real.log (hLambda f T β lam t x) := rfl

/-- Value function `V_λ(t, x) = (λ / T) Φ_λ(t, x) - (2λβ / T) log M_λ`. -/
def valueFun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam / T) * phiLambda f T β lam t x - (2 * lam * β / T) * Real.log (partitionFunc f T β lam)

/-- Definitional unfolding of `valueFun`. -/
theorem valueFun_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    valueFun f T β lam t x =
      (lam / T) * phiLambda f T β lam t x -
        (2 * lam * β / T) * Real.log (partitionFunc f T β lam) := rfl

/-- Closed-horizon value function equal to `V_λ(t, x)` for `t < T` and `f(x)` at `t = T`. -/
def valueFunClosed {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t < T then valueFun f T β lam t x else f x

/-- Definitional unfolding of `valueFunClosed`. -/
theorem valueFunClosed_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    valueFunClosed f T β lam t x = if t < T then valueFun f T β lam t x else f x := rfl

/-- For `t < T`, `valueFunClosed` coincides with `valueFun`. -/
theorem valueFunClosed_eq_of_lt {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) {T β lam t : ℝ}
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    valueFunClosed f T β lam t x = valueFun f T β lam t x := by
  simp [valueFunClosed_def, ht]

/-- At terminal time `t = T`, `valueFunClosed` equals `f`. -/
@[simp]
theorem valueFunClosed_T {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    valueFunClosed f T β lam T x = f x := by
  simp [valueFunClosed_def]

/-- Optimal Markov feedback `u_λ^*(t, x) = 2β ∇ log h_λ(t, x)`. -/
def optimalDrift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * β) • gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x

/-- Definitional unfolding of `optimalDrift`. -/
theorem optimalDrift_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      (2 * β) • gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x := rfl

/-- Integrability of `y ↦ G_{T-t}(x - y) * exp (-α_λ f(y))`. -/
private lemma integrable_diffHeatKernel_mul_exp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y)) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  set K : ℝ := (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2)
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y) :=
    ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous))
  refine ((hf.integrable_exp _ (invTemp_pos hT hβ hlam)).const_mul K).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hsub _).le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub (x - y)) (Real.exp_pos _).le

/-- `h_λ(t, x) > 0` for `t < T` under `BasicAssumptions f` and `T, β, lam > 0`. -/
theorem hLambda_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < hLambda f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hint : Integrable fun y ↦ diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y := by
    simpa only [gibbsDensity_def, mul_div_assoc'] using
      (integrable_diffHeatKernel_mul_exp hf hT hβ hlam ht x).div_const (partitionFunc f T β lam)
  rw [hLambda_eq_integral]
  exact integral_pos_of_pos_integrable
    (fun y ↦ mul_pos (diffHeatKernel_pos hβ hsub _) (gibbsDensity_pos hf hT hβ hlam y)) hint

/-- Uniform-in-time upper bound `h_λ(t, x) ≤ exp (-α_λ minVal f) / M_λ`. -/
theorem hLambda_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambda f T β lam t x ≤
      Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam := by
  have hsub : 0 < T - t := sub_pos.2 ht
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hbound : ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖gibbsDensity f T β lam y‖ ≤ B :=
    ae_of_all _ fun y ↦ by
      rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
      exact gibbsDensity_le hf hT hβ hlam y
  have hnorm := TauCeti.norm_heatKernel_convolution_le (mul_pos hβ hsub) hbound x
  have hker : diffHeatKernel (d := d) β (T - t) = TauCeti.heatKernel (β * (T - t)) :=
    funext (diffHeatKernel_def β (T - t))
  rw [hLambda_def, hker]
  exact (le_abs_self _).trans hnorm

/-- Heat-kernel peak upper bound `h_λ(t, x) ≤ (4πβ(T-t))^(-d/2)`. -/
theorem hLambda_le_heatKernel {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hLambda f T β lam t x ≤ (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  set K : ℝ := (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2)
  have hint : Integrable fun y ↦ diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y := by
    simpa only [gibbsDensity_def, mul_div_assoc'] using
      (integrable_diffHeatKernel_mul_exp hf hT hβ hlam ht x).div_const (partitionFunc f T β lam)
  rw [hLambda_eq_integral]
  calc ∫ y, diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y
      ≤ ∫ y, K * gibbsDensity f T β lam y := by
        refine integral_mono hint ((integrable_gibbsDensity hf hT hβ hlam).const_mul K) fun y ↦ ?_
        exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub (x - y))
          (gibbsDensity_pos hf hT hβ hlam y).le
    _ = K := by rw [integral_const_mul, integral_gibbsDensity hf hT hβ hlam, mul_one]

/-- Direct value-function formula:
`V_λ(t, x) = -(2λβ/T) log ∫ G_{T-t}(x - y) exp (-α_λ f(y)) dy`. -/
theorem valueFun_eq_neg_log_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    valueFun f T β lam t x =
      -(2 * lam * β / T) *
        Real.log (∫ y, diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y)) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  set I : ℝ := ∫ y, diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y)
  have hI_pos : 0 < I := integral_pos_of_pos_integrable
    (fun y ↦ mul_pos (diffHeatKernel_pos hβ hsub _) (Real.exp_pos _))
    (integrable_diffHeatKernel_mul_exp hf hT hβ hlam ht x)
  have hM_pos : 0 < partitionFunc f T β lam := partitionFunc_pos hf hT hβ hlam
  have hh_eq : hLambda f T β lam t x = I / partitionFunc f T β lam := by
    rw [hLambda_eq_integral]
    simp only [gibbsDensity_def, mul_div_assoc', integral_div, I]
  rw [valueFun_def, phiLambda_def, hh_eq, Real.log_div hI_pos.ne' hM_pos.ne']
  ring

/-! ### 3. Penalized Energy, Conditional Terminal Law, Barycenter, and Covariance -/

/-- Proximally penalized energy `E_{λ,t,x}(y) = f(y) + (λ / (2T(T-t))) ‖y - x‖²`. -/
def penalizedEnergy {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T lam t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f y + (lam / (2 * T * (T - t))) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `penalizedEnergy`. -/
theorem penalizedEnergy_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T lam t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    penalizedEnergy f T lam t x y = f y + (lam / (2 * T * (T - t))) * ‖y - x‖ ^ 2 := rfl

/-- True normalizing constant `∫ exp (-α_λ E_{λ,t,x}(z)) dz` of the conditional terminal
Gibbs density `η_{λ,t,x}`. -/
def normConst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, Real.exp (-invTemp T β lam * penalizedEnergy f T lam t x z)

/-- Definitional unfolding of `normConst`. -/
theorem normConst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normConst f T β lam t x =
      ∫ z, Real.exp (-invTemp T β lam * penalizedEnergy f T lam t x z) := rfl

/-- Pre-scaled normalization constant
`(4πβ(T-t))^(-d/2) ∫ exp (-α_λ E_{λ,t,x}(z)) dz`, equal to `M_λ h_λ(t, x)`. -/
def normConstPaper {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * π * β * (T - t)) ^ (-(d : ℝ) / 2) * normConst f T β lam t x

/-- Definitional unfolding of `normConstPaper`. -/
theorem normConstPaper_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normConstPaper f T β lam t x =
      (4 * π * β * (T - t)) ^ (-(d : ℝ) / 2) * normConst f T β lam t x := rfl

/-- Conditional terminal density `η_{λ,t,x}(y) = G_{T-t}(x - y) π_λ(y) / h_λ(t, x)`. -/
def condTermDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y / hLambda f T β lam t x

/-- Definitional unfolding of `condTermDensity`. -/
theorem condTermDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    condTermDensity f T β lam t x y =
      diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y / hLambda f T β lam t x := rfl

/-- Conditional terminal law `η_{λ,t,x}(y) dy`. -/
def condTermMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (condTermDensity f T β lam t x y)

/-- Definitional unfolding of `condTermMeasure`. -/
theorem condTermMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    condTermMeasure f T β lam t x =
      volume.withDensity fun y ↦ ENNReal.ofReal (condTermDensity f T β lam t x y) := rfl

/-- Barycenter `a_λ(t, x) = E_{η_{λ,t,x}}[Y]`. -/
def barycenter {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, y ∂(condTermMeasure f T β lam t x)

/-- Definitional unfolding of `barycenter`. -/
theorem barycenter_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barycenter f T β lam t x = ∫ y, y ∂(condTermMeasure f T β lam t x) := rfl

/-- Covariance matrix `Cov_{η_{λ,t,x}}(Y)` of the conditional terminal law. -/
def condTermCov {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (condTermMeasure f T β lam t x)

/-- Definitional unfolding of `condTermCov`. -/
theorem condTermCov_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    condTermCov f T β lam t x = TauCeti.covMatrix (condTermMeasure f T β lam t x) := rfl

/-- Segment-integrated trace covariance
`C_{η_λ}(t, x₁, x₂) = ∫_0^1 tr Cov_{η_{λ,t,x(θ)}}(Y) dθ` along `x(θ) = x₁ + θ(x₂ - x₁)`. -/
def traceCovSegment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace

/-- Definitional unfolding of `traceCovSegment`. -/
theorem traceCovSegment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovSegment f T β lam t x₁ x₂ =
      ∫ θ in (0 : ℝ)..1, (condTermCov f T β lam t (x₁ + θ • (x₂ - x₁))).trace := rfl

/-- Exact exponential identity linking `exp (-α_λ E_{λ,t,x}(y))` and
`G_{T-t}(x - y) exp (-α_λ f(y))`. -/
private lemma exp_neg_invTemp_mul_penalizedEnergy {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hlam : 0 < lam) (ht : t < T) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-invTemp T β lam * penalizedEnergy f T lam t x y) =
      (4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) *
        (diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y)) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  rw [penalizedEnergy_def, invTemp_def, diffHeatKernel_apply, norm_sub_rev x y]
  have hcoeff : -(T / (2 * lam * β)) * (f y + lam / (2 * T * (T - t)) * ‖y - x‖ ^ 2) =
      -‖y - x‖ ^ 2 / (4 * (β * (T - t))) + -(T / (2 * lam * β)) * f y := by
    field_simp; ring
  rw [hcoeff, Real.exp_add]
  have hpow : (4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) *
      (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2) = 1 := by
    rw [neg_div, Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity)]
  calc Real.exp (-‖y - x‖ ^ 2 / (4 * (β * (T - t)))) * Real.exp (-(T / (2 * lam * β)) * f y)
      = ((4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) *
          (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-‖y - x‖ ^ 2 / (4 * (β * (T - t)))) *
            Real.exp (-(T / (2 * lam * β)) * f y)) := by rw [hpow, one_mul]
    _ = _ := by ring

/-- `normConst f T β lam t x > 0` for `t < T` and `T, β, lam > 0`. -/
theorem normConst_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < normConst f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hint : Integrable fun z ↦
      Real.exp (-invTemp T β lam * penalizedEnergy f T lam t x z) := by
    simpa only [← exp_neg_invTemp_mul_penalizedEnergy f hT hβ hlam ht x] using
      (integrable_diffHeatKernel_mul_exp hf hT hβ hlam ht x).const_mul
        ((4 * π * (β * (T - t))) ^ ((d : ℝ) / 2))
  rw [normConst_def]
  exact integral_pos_of_pos_integrable (fun _ ↦ Real.exp_pos _) hint

/-- `normConstPaper f T β lam t x > 0` for `t < T` and `T, β, lam > 0`. -/
theorem normConstPaper_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < normConstPaper f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  rw [normConstPaper_def]
  exact mul_pos (by positivity) (normConst_pos hf hT hβ hlam ht x)

/-- Exact relation `normConstPaper f T β lam t x = M_λ h_λ(t, x)`. -/
theorem normConstPaper_eq_partitionFunc_mul_hLambda {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    normConstPaper f T β lam t x = partitionFunc f T β lam * hLambda f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hM : partitionFunc f T β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  rw [normConstPaper_def, normConst_def]
  simp_rw [exp_neg_invTemp_mul_penalizedEnergy f hT hβ hlam ht x, integral_const_mul, ← mul_assoc]
  rw [mul_assoc (4 * π) β (T - t), neg_div, Real.rpow_neg (by positivity),
    inv_mul_cancel₀ (by positivity), one_mul, hLambda_eq_integral]
  simp_rw [gibbsDensity_def, mul_div_assoc', integral_div]
  exact (mul_div_cancel₀ _ hM).symm

/-- `condTermDensity` in Gibbs form `exp (-α_λ E_{λ,t,x}(y)) / normConst`. -/
theorem condTermDensity_eq_exp_div_normConst {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x y : EuclideanSpace ℝ (Fin d)) :
    condTermDensity f T β lam t x y =
      Real.exp (-invTemp T β lam * penalizedEnergy f T lam t x y) /
        normConst f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hM : partitionFunc f T β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  have hh : hLambda f T β lam t x ≠ 0 := (hLambda_pos hf hT hβ hlam ht x).ne'
  have hZ : normConst f T β lam t x ≠ 0 := (normConst_pos hf hT hβ hlam ht x).ne'
  have hZp := normConstPaper_eq_partitionFunc_mul_hLambda hf hT hβ hlam ht x
  rw [normConstPaper_def, mul_assoc (4 * π) β (T - t)] at hZp
  have hpow_ne : (4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have hZ' : normConst f T β lam t x =
      (4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) *
        (partitionFunc f T β lam * hLambda f T β lam t x) := by
    calc normConst f T β lam t x
        = (4 * π * (β * (T - t))) ^ ((d : ℝ) / 2) *
            ((4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2) * normConst f T β lam t x) := by
          rw [← mul_assoc, neg_div, Real.rpow_neg (by positivity), mul_inv_cancel₀ hpow_ne,
            one_mul]
      _ = _ := by rw [hZp]
  rw [condTermDensity_def, gibbsDensity_def, exp_neg_invTemp_mul_penalizedEnergy f hT hβ hlam ht x,
    div_eq_div_iff (by positivity) hZ, hZ']
  field_simp

/-- `condTermDensity f T β lam t x y > 0` everywhere for `t < T` and `T, β, lam > 0`. -/
theorem condTermDensity_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < condTermDensity f T β lam t x y := by
  rw [condTermDensity_def]
  exact div_pos (mul_pos (diffHeatKernel_pos hβ (sub_pos.2 ht) _)
    (gibbsDensity_pos hf hT hβ hlam y)) (hLambda_pos hf hT hβ hlam ht x)

/-- `condTermDensity f T β lam t x` is integrable for `t < T` and `T, β, lam > 0`. -/
theorem integrable_condTermDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (condTermDensity f T β lam t x) := by
  have hfun : condTermDensity f T β lam t x = fun y ↦
      diffHeatKernel β (T - t) (x - y) * Real.exp (-invTemp T β lam * f y) /
        partitionFunc f T β lam / hLambda f T β lam t x := funext fun y ↦ by
    rw [condTermDensity_def, gibbsDensity_def, mul_div_assoc']
  rw [hfun]
  exact ((integrable_diffHeatKernel_mul_exp hf hT hβ hlam ht x).div_const _).div_const _

/-- `condTermDensity f T β lam t x` integrates to `1`. -/
theorem integral_condTermDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, condTermDensity f T β lam t x y = 1 := by
  simp only [condTermDensity_def, integral_div, ← hLambda_eq_integral]
  exact div_self (hLambda_pos hf hT hβ hlam ht x).ne'

/-- `condTermMeasure f T β lam t x` is a probability measure. -/
theorem isProbabilityMeasure_condTermMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (condTermMeasure f T β lam t x) where
  measure_univ := by
    rw [condTermMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_condTermDensity hf hT hβ hlam ht x)
        (ae_of_all _ fun y ↦ (condTermDensity_pos hf hT hβ hlam ht x y).le),
      integral_condTermDensity hf hT hβ hlam ht x, ENNReal.ofReal_one]

/-- Continuity of `condTermDensity f T β lam t x`. -/
private lemma continuous_condTermDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (condTermDensity f T β lam t x) := by
  have hfun : condTermDensity f T β lam t x = fun y ↦
      diffHeatKernel β (T - t) (x - y) *
        (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) /
          hLambda f T β lam t x :=
    funext fun y ↦ by rw [condTermDensity_def, gibbsDensity_def]
  rw [hfun]
  refine (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
    (continuous_const.sub continuous_id)).mul ?_).div_const _
  exact (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _

/-- Every polynomial moment `‖y‖^p` is integrable against `condTermDensity`. -/
theorem integrable_norm_pow_mul_condTermDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    Integrable (fun y ↦ ‖y‖ ^ p * condTermDensity f T β lam t x y) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hβsub : 0 < β * (T - t) := mul_pos hβ hsub
  obtain ⟨C, _, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) hβsub p
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  set hh : ℝ := hLambda f T β lam t x
  have hhh : 0 < hh := hLambda_pos hf hT hβ hlam ht x
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  set K : ℝ := (1 + ‖x‖) ^ p * B / hh * C
  have hint_kern : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      K * TauCeti.heatKernel (2 * (β * (T - t))) (x - y)) :=
    ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * (β * (T - t)))).comp_sub_left x
      ).const_mul K
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y‖ ^ p * condTermDensity f T β lam t x y) :=
    (continuous_norm.pow p).mul (continuous_condTermDensity hf T β lam t x)
  refine hint_kern.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hnorm_y : 1 + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
    have htr : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - y)
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have hpow_y : ‖y‖ ^ p ≤ (1 + ‖x‖) ^ p * (1 + ‖x - y‖) ^ p := by
    calc ‖y‖ ^ p ≤ (1 + ‖y‖) ^ p := pow_le_pow_left₀ (norm_nonneg y) (by linarith) p
      _ ≤ ((1 + ‖x‖) * (1 + ‖x - y‖)) ^ p := pow_le_pow_left₀ (by positivity) hnorm_y p
      _ = (1 + ‖x‖) ^ p * (1 + ‖x - y‖) ^ p := mul_pow _ _ _
  have hKpos : 0 ≤ TauCeti.heatKernel (β * (T - t)) (x - y) := (TauCeti.heatKernel_pos hβsub _).le
  have hpi : gibbsDensity f T β lam y ≤ B := gibbsDensity_le hf hT hβ hlam y
  have hpi_pos : 0 ≤ gibbsDensity f T β lam y := (gibbsDensity_pos hf hT hβ hlam y).le
  have hfac_nonneg : 0 ≤ (1 + ‖x‖) ^ p * B / hh := by positivity
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) p)
    (condTermDensity_pos hf hT hβ hlam ht x y).le), condTermDensity_def, diffHeatKernel_def]
  calc ‖y‖ ^ p * (TauCeti.heatKernel (β * (T - t)) (x - y) * gibbsDensity f T β lam y / hh)
      ≤ ((1 + ‖x‖) ^ p * (1 + ‖x - y‖) ^ p) *
          (TauCeti.heatKernel (β * (T - t)) (x - y) * B / hh) :=
        mul_le_mul hpow_y (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpi hKpos) hhh.le) (by positivity) (by positivity)
    _ = ((1 + ‖x‖) ^ p * B / hh) *
          ((1 + ‖x - y‖) ^ p * TauCeti.heatKernel (β * (T - t)) (x - y)) := by ring
    _ ≤ ((1 + ‖x‖) ^ p * B / hh) * (C * TauCeti.heatKernel (2 * (β * (T - t))) (x - y)) :=
        mul_le_mul_of_nonneg_left (hC (x - y)) hfac_nonneg
    _ = K * TauCeti.heatKernel (2 * (β * (T - t))) (x - y) := by simp [K]; ring

/-- The identity map on `ℝ^d` belongs to `L²(condTermMeasure f T β lam t x)`. -/
theorem memLp_two_id_condTermMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp id 2 (condTermMeasure f T β lam t x) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, condTermMeasure_def,
    integrable_withDensity_iff
      ((continuous_condTermDensity hf T β lam t x).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 2).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only [id_eq]
  rw [ENNReal.toReal_ofReal (condTermDensity_pos hf hT hβ hlam ht x y).le, mul_comm]

/-- Integral formula `a_λ(t, x) = ∫ y * η_{λ,t,x}(y) dy`. -/
theorem barycenter_eq_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    barycenter f T β lam t x = ∫ y, condTermDensity f T β lam t x y • y := by
  rw [barycenter_def, condTermMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_condTermDensity hf T β lam t x).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (condTermDensity_pos hf hT hβ hlam ht x y).le]

/-- Entrywise covariance formula for `condTermCov`. -/
theorem condTermCov_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    condTermCov f T β lam t x i j =
      cov[fun z ↦ z i, fun z ↦ z j; condTermMeasure f T β lam t x] := by
  rw [condTermCov_def, TauCeti.covMatrix_apply]

/-- Integral formula for the entries of `condTermCov`:
`Cov_{η_{λ,t,x}}(Y)_{i,j} = ∫ (y_i - a_λ(t,x)_i)(y_j - a_λ(t,x)_j) η_{λ,t,x}(y) dy`. -/
theorem condTermCov_apply_eq_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    condTermCov f T β lam t x i j =
      ∫ y, (y i - barycenter f T β lam t x i) * (y j - barycenter f T β lam t x j) *
        condTermDensity f T β lam t x y := by
  have _ : IsProbabilityMeasure (condTermMeasure f T β lam t x) :=
    isProbabilityMeasure_condTermMeasure hf hT hβ hlam ht x
  have hmem := memLp_two_id_condTermMeasure hf hT hβ hlam ht x
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z)
      (condTermMeasure f T β lam t x) := hmem.integrable one_le_two
  have hcoord : ∀ k : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), z k ∂(condTermMeasure f T β lam t x) =
        barycenter f T β lam t x k := fun k ↦ by
    rw [barycenter_def]
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj k).integral_comp_comm hint
  rw [condTermCov_apply]
  dsimp only [ProbabilityTheory.covariance]
  simp_rw [hcoord]
  rw [condTermMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_condTermDensity hf T β lam t x).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (condTermDensity_pos hf hT hβ hlam ht x y).le, smul_eq_mul, mul_comm]

/-- `condTermCov f T β lam t x` is positive semidefinite. -/
theorem posSemidef_condTermCov {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    (condTermCov f T β lam t x).PosSemidef := by
  have _ : IsProbabilityMeasure (condTermMeasure f T β lam t x) :=
    isProbabilityMeasure_condTermMeasure hf hT hβ hlam ht x
  rw [condTermCov_def]
  exact TauCeti.posSemidef_covMatrix _ (memLp_two_id_condTermMeasure hf hT hβ hlam ht x)

/-- `condTermCov f T β lam t x` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_condTermCov {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (condTermCov f T β lam t x).IsHermitian := by
  rw [condTermCov_def]
  exact TauCeti.isHermitian_covMatrix _

/-- Trace of the conditional terminal covariance matrix:
`tr Cov_{η_{λ,t,x}}(Y) = ∫ ‖y - a_λ(t,x)‖² η_{λ,t,x}(y) dy`. -/
theorem trace_condTermCov_eq_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    (condTermCov f T β lam t x).trace =
      ∫ y, ‖y - barycenter f T β lam t x‖ ^ 2 * condTermDensity f T β lam t x y := by
  have _ : IsProbabilityMeasure (condTermMeasure f T β lam t x) :=
    isProbabilityMeasure_condTermMeasure hf hT hβ hlam ht x
  have hmem := memLp_two_id_condTermMeasure hf hT hβ hlam ht x
  have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (condTermMeasure f T β lam t x) hmem (barycenter f T β lam t x)
  rw [← barycenter_def, sub_self, norm_zero, zero_pow (by norm_num), zero_add, ← condTermCov_def]
    at hvar
  rw [← hvar, condTermMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_condTermDensity hf T β lam t x).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (condTermDensity_pos hf hT hβ hlam ht x y).le, smul_eq_mul, mul_comm]

/-- Double-integral formula for the segment trace covariance:
`C_{η_λ}(t, x₁, x₂) = ∫_0^1 ∫ ‖y - a_λ(t, x(θ))‖² η_{λ,t,x(θ)}(y) dy dθ`. -/
theorem traceCovSegment_eq_double_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    traceCovSegment f T β lam t x₁ x₂ =
      ∫ θ in (0 : ℝ)..1,
        ∫ y, ‖y - barycenter f T β lam t (x₁ + θ • (x₂ - x₁))‖ ^ 2 *
          condTermDensity f T β lam t (x₁ + θ • (x₂ - x₁)) y := by
  rw [traceCovSegment_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  exact trace_condTermCov_eq_integral hf hT hβ hlam ht (x₁ + θ • (x₂ - x₁))

end Papers.arxiv_2605_24485

end
