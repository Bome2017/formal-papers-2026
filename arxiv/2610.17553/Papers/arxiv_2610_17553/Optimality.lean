module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2610_17553.ShallowRitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Order Optimality Conditions: Definitions and Linear-Weight Gradient (Section 2)

Formalization of Section 2 (`arXiv:2610.17553v1`, lines 341–447) under standard Lean axioms:
parameterized shallow ReLU objective `F(c, b) = J(u_n(·; c, b))`, Heaviside and ReLU basis
assemblies, stiffness matrix `A_{n+1}(b; a)`, load vector `f_{n+1}(b)`, boundary evaluation
vector `d`, partial and Fréchet gradients `∇_c F` and `∇_b F`, breakpoint residual `q_j(θ)`,
first-order stationarity system, and differentiation with respect to linear weights `c`.

## Main declarations (`namespace Papers.arxiv_2610_17553`)

* `heaviside`, `reluBasisFull`, `heavisideFull`, `heavisideInt`, `boundaryVec`, `paramReLU`,
  `ritzParamObj`: parameterized shallow ReLU representation and basis functions.
* `stiffMatFull`, `loadVecFull`, `reactionHat`, `interiorLeftRightSlope`, `gradC`,
  `breakpointResidual`, `gradB`, `isStationaryParams`: first-order stationarity system.
* `gradient_paramReLU_ae_eq`: almost-everywhere Heaviside expansion of `(paramReLU α c b)'`.
* `hasFDerivAt_ritzParamObj_c`, `hasDerivAt_ritzParamObj_coordC`: gradient with respect to linear
  weights `c`.

## Source correspondence

`main.tex` (Section 2, lines 341–447): `\label{cps_ode}`, `\label{opt_b_pde}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitOpt :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-! ### 1. Heaviside Step Function, Full ReLU Basis, and Parameterized Objective -/

/-- Heaviside unit step function `H(t)` with half-maximum convention `H(0) = 1 / 2`. -/
def heaviside (t : ℝ) : ℝ := if 0 < t then 1 else if t = 0 then (1 / 2 : ℝ) else 0
/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (t : ℝ) :
    heaviside t = if 0 < t then 1 else if t = 0 then (1 / 2 : ℝ) else 0 := by rfl
@[simp, grind =] theorem heaviside_apply (t : ℝ) :
    heaviside t = if 0 < t then 1 else if t = 0 then (1 / 2 : ℝ) else 0 := by rfl

theorem heaviside_of_pos {t : ℝ} (ht : 0 < t) : heaviside t = 1 := by
  rw [heaviside_def]; split_ifs; linarith
theorem heaviside_zero : heaviside 0 = 1 / 2 := by simp
theorem heaviside_of_neg {t : ℝ} (ht : t < 0) : heaviside t = 0 := by
  rw [heaviside_def]; split_ifs <;> linarith

/-- ReLU basis function `σ_i(x) = σ(x - b_i)` for `i ∈ {0, ..., n}`, where `b_0 = 0`. -/
def reluBasisFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)
/-- Definitional unfolding of `reluBasisFull`. -/
theorem reluBasisFull_def {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    reluBasisFull b i x = FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) := by rfl
@[simp, grind =] theorem reluBasisFull_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    reluBasisFull b i x = FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) := by rfl

/-- Heaviside step basis function `H_i(x) = H(x - b_i)` for `i ∈ {0, ..., n}`, where `b_0 = 0`. -/
def heavisideFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  heaviside (x - mkKnotVec b i.castSucc)
/-- Definitional unfolding of `heavisideFull`. -/
theorem heavisideFull_def {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    heavisideFull b i x = heaviside (x - mkKnotVec b i.castSucc) := by rfl
@[simp, grind =] theorem heavisideFull_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    heavisideFull b i x = heaviside (x - mkKnotVec b i.castSucc) := by rfl

/-- Interior Heaviside step function `H_{i+1}(x) = H(x - b_i)` for `i ∈ {0, ..., n - 1}`. -/
def heavisideInt {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ := heaviside (x - b i)
/-- Definitional unfolding of `heavisideInt`. -/
theorem heavisideInt_def {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    heavisideInt b i x = heaviside (x - b i) := by rfl
@[simp, grind =] theorem heavisideInt_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    heavisideInt b i x = heaviside (x - b i) := by rfl

theorem heavisideInt_eq_heavisideFull_succ {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    heavisideInt b i x = heavisideFull b i.succ x := by
  rw [heavisideInt_apply, heavisideFull_apply, ← Fin.succ_castSucc, mkKnotVec_interior]

/-- Right-boundary basis evaluation vector `d_i = σ_i(1)` for `i ∈ {0, ..., n}`. -/
def boundaryVec {n : ℕ} (b : Fin n → ℝ) : Fin (n + 1) → ℝ := fun i ↦ reluBasisFull b i 1
/-- Definitional unfolding of `boundaryVec`. -/
theorem boundaryVec_def {n : ℕ} (b : Fin n → ℝ) :
    boundaryVec b = fun i ↦ reluBasisFull b i 1 := by rfl
@[simp, grind =] theorem boundaryVec_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    boundaryVec b i = reluBasisFull b i 1 := by rfl

/-- When `b_i ≤ 1`, the boundary entry `d_i = σ_i(1)` simplifies to `1 - b_i`. -/
theorem boundaryVec_eq_one_sub {n : ℕ} {b : Fin n → ℝ} {i : Fin (n + 1)}
    (hi : mkKnotVec b i.castSucc ≤ 1) :
    boundaryVec b i = 1 - mkKnotVec b i.castSucc := by
  rw [boundaryVec_apply, reluBasisFull_apply, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hi)]

/-- Shallow ReLU network `u_n(·; c, b) ∈ H¹(0, 1)` with left Dirichlet bias `α`. -/
def paramReLU {n : ℕ} (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : H1Unit :=
  shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c)
/-- Definitional unfolding of `paramReLU`. -/
theorem paramReLU_def {n : ℕ} (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    paramReLU α c b = shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c) := by rfl

/-- Parameterized Ritz objective `F(c, b) = J(u_n(·; c, b))`. -/
def ritzParamObj {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : ℝ :=
  ritzFunctional a r₁ r₂ f β (paramReLU α c b)
/-- Definitional unfolding of `ritzParamObj`. -/
theorem ritzParamObj_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    ritzParamObj a r₁ r₂ f α β c b = ritzFunctional a r₁ r₂ f β (paramReLU α c b) := by rfl

/-! ### 2. Stiffness Matrix, Load Vector, Parameter Gradients, and Stationarity -/

/-- `(n + 1) × (n + 1)` stiffness matrix `A_{n+1}(b; a)_{ik} = ∫₀¹ a(x) H_i(x) H_k(x) dx`. -/
def stiffMatFull {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦ ∫ x in (0 : ℝ)..1, a x * heavisideFull b i x * heavisideFull b k x
/-- Definitional unfolding of `stiffMatFull`. -/
theorem stiffMatFull_def {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) :
    stiffMatFull a b =
      Matrix.of fun i k ↦ ∫ x in (0 : ℝ)..1, a x * heavisideFull b i x * heavisideFull b k x := by
  rfl
@[simp, grind =] theorem stiffMatFull_apply {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ)
    (i k : Fin (n + 1)) :
    stiffMatFull a b i k =
      ∫ x in (0 : ℝ)..1, a x * heavisideFull b i x * heavisideFull b k x := by rfl

/-- `(n + 1)`-component load vector `f_{n+1}(b)_i = ∫₀¹ f(x) σ_i(x) dx`. -/
def loadVecFull {n : ℕ} (f : ℝ → ℝ) (b : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ ∫ x in (0 : ℝ)..1, f x * reluBasisFull b i x
/-- Definitional unfolding of `loadVecFull`. -/
theorem loadVecFull_def {n : ℕ} (f : ℝ → ℝ) (b : Fin n → ℝ) :
    loadVecFull f b = fun i ↦ ∫ x in (0 : ℝ)..1, f x * reluBasisFull b i x := by rfl
@[simp, grind =] theorem loadVecFull_apply {n : ℕ} (f : ℝ → ℝ) (b : Fin n → ℝ)
    (i : Fin (n + 1)) :
    loadVecFull f b i = ∫ x in (0 : ℝ)..1, f x * reluBasisFull b i x := by rfl

/-- Cubic-linear reaction nonlinearity `r̂(u)(x) = r₁(x) u(x)³ + r₂(x) u(x)`. -/
def reactionHat (r₁ r₂ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  r₁ x * (u x) ^ 3 + r₂ x * u x
/-- Definitional unfolding of `reactionHat`. -/
theorem reactionHat_def (r₁ r₂ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reactionHat r₁ r₂ u x = r₁ x * (u x) ^ 3 + r₂ x * u x := by rfl
@[simp, grind =] theorem reactionHat_apply (r₁ r₂ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reactionHat r₁ r₂ u x = r₁ x * (u x) ^ 3 + r₂ x * u x := by rfl

/-- Half-maximum slope `u_n'(b_{j+1}) = ∑_{i=0}^j c_i + c_{j+1} / 2` at the interior knot `b j`. -/
def interiorLeftRightSlope {n : ℕ} (c : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), c i) + c j.succ / 2
/-- Definitional unfolding of `interiorLeftRightSlope`. -/
theorem interiorLeftRightSlope_def {n : ℕ} (c : Fin (n + 1) → ℝ) (j : Fin n) :
    interiorLeftRightSlope c j =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), c i) + c j.succ / 2 := by
  rfl

/-- Strict-inequality index form of `interiorLeftRightSlope`, matching
`∑_{i=0}^{j-1} c_i + c_j / 2` in 1-indexed notation. -/
theorem interiorLeftRightSlope_eq_sum_lt {n : ℕ} (c : Fin (n + 1) → ℝ) (j : Fin n) :
    interiorLeftRightSlope c j =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i < j.succ), c i) + c j.succ / 2 := by
  rw [interiorLeftRightSlope_def]; congr 2

/-- Gradient `∇_c F(c, b)` of the parameterized Ritz objective with respect to linear
weights `c`. -/
def gradC {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Fin (n + 1) → ℝ :=
  stiffMatFull a b *ᵥ c +
    (fun i ↦ ∫ x in (0 : ℝ)..1,
      reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x *
        reluBasisFull b i x) -
    loadVecFull f b - β • boundaryVec b
/-- Definitional unfolding of `gradC`. -/
theorem gradC_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    gradC a r₁ r₂ f α β c b =
      stiffMatFull a b *ᵥ c +
        (fun i ↦ ∫ x in (0 : ℝ)..1,
          reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x *
            reluBasisFull b i x) -
        loadVecFull f b - β • boundaryVec b := by rfl
@[simp, grind =] theorem gradC_apply {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (i : Fin (n + 1)) :
    gradC a r₁ r₂ f α β c b i =
      (stiffMatFull a b *ᵥ c) i +
        (∫ x in (0 : ℝ)..1,
          reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x *
            reluBasisFull b i x) -
        loadVecFull f b i - β * boundaryVec b i := by rfl

/-- Breakpoint residual `q_j(θ) = ∫_{b_j}^1 (f(x) - r̂(u_n)(x)) dx - a(b_j) u_n'(b_j)`. -/
def breakpointResidual {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∫ x in (b j)..1,
    (f x - reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x)) -
    a (b j) * interiorLeftRightSlope c j
/-- Definitional unfolding of `breakpointResidual`. -/
theorem breakpointResidual_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (j : Fin n) :
    breakpointResidual a r₁ r₂ f α c b j =
      (∫ x in (b j)..1,
        (f x - reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x)) -
        a (b j) * interiorLeftRightSlope c j := by rfl
@[simp, grind =] theorem breakpointResidual_apply {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (j : Fin n) :
    breakpointResidual a r₁ r₂ f α c b j =
      (∫ x in (b j)..1,
        (f x - reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x)) -
        a (b j) * interiorLeftRightSlope c j := by rfl

/-- Gradient `∇_b F(c, b) = D_n(ĉ)(q + β 1)` with respect to interior breakpoints `b`. -/
def gradB {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j ↦ c j.succ * (breakpointResidual a r₁ r₂ f α c b j + β)
/-- Definitional unfolding of `gradB`. -/
theorem gradB_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    gradB a r₁ r₂ f α β c b =
      fun j ↦ c j.succ * (breakpointResidual a r₁ r₂ f α c b j + β) := by rfl
@[simp, grind =] theorem gradB_apply {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (j : Fin n) :
    gradB a r₁ r₂ f α β c b j = c j.succ * (breakpointResidual a r₁ r₂ f α c b j + β) := by rfl

/-- First-order stationarity system `∇_c F(c, b) = 0 ∧ ∇_b F(c, b) = 0`. -/
def isStationaryParams {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : Prop :=
  gradC a r₁ r₂ f α β c b = 0 ∧ gradB a r₁ r₂ f α β c b = 0
/-- Definitional unfolding of `isStationaryParams`. -/
theorem isStationaryParams_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    isStationaryParams a r₁ r₂ f α β c b =
      (gradC a r₁ r₂ f α β c b = 0 ∧ gradB a r₁ r₂ f α β c b = 0) := by rfl
@[simp, grind =] theorem isStationaryParams_iff {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    isStationaryParams a r₁ r₂ f α β c b ↔
      gradC a r₁ r₂ f α β c b = 0 ∧ gradB a r₁ r₂ f α β c b = 0 := by rfl

/-! ### 3. Shared Knot, Integrability, and Spline Gradient Lemmas -/

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀)
    (hh : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 := by
  refine ii_Ioo (hh.bdd_mul hg.aestronglyMeasurable (c := ‖hg.toLp g‖) ?_)
  filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g)] with x hgx hle
  rwa [← hgx]

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma ii_grad_mul {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (u v : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x))
      volume 0 1 := ii_top_mul hg
  ((Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient v)))

private lemma ii_grad_sq {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient z x) ^ 2) volume 0 1 := by
  simpa only [sq] using ii_grad_mul hg z z

private lemma ii_ritzEnergy {a r₁ r₂ : ℝ → ℝ} (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₂ : MemLp r₂ ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ a x * (TauCeti.W1p.gradient z x) ^ 2 +
      (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
      r₂ x * (TauCeti.W1p.value z x) ^ 2) volume 0 1 :=
  ((ii_grad_sq ha z).add (by simpa only [mul_assoc] using
    (ii_val_mul hr₁ (memLp_top_pow (memLp_value_top z) 4)).const_mul (1 / 2 : ℝ))).add
    (ii_val_mul hr₂ (memLp_top_pow (memLp_value_top z) 2))

private lemma ii_ritzPair {a r₁ r₂ : ℝ → ℝ} (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₂ : MemLp r₂ ⊤ μ₀) (u w : H1Unit) :
    IntervalIntegrable (fun x ↦ a x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x +
      r₁ x * (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x +
      r₂ x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x ↦
      a x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_grad_mul ha u w
  have h2 : IntervalIntegrable (fun x ↦
      r₁ x * (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_val_mul hr₁
      (memLp_top_mul (memLp_top_pow (memLp_value_top u) 3) (memLp_value_top w))
  have h3 : IntervalIntegrable (fun x ↦
      r₂ x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_val_mul hr₂
      (memLp_top_mul (memLp_value_top u) (memLp_value_top w))
  exact (h1.add h2).add h3

private lemma gradient_add_ae (u w : H1Unit) :
    (TauCeti.W1p.gradient (u + w) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.gradient u x + TauCeti.W1p.gradient w x := by
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient w)] with x hx
  rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply]

private lemma value_add_ae' (u w : H1Unit) :
    (TauCeti.W1p.value (u + w) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.value u x + TauCeti.W1p.value w x := by
  filter_upwards [TauCeti.W1p.value_add_ae u w] with x hx; rw [hx, Pi.add_apply]

/-- Additivity of `shallowReLUH1` in the weight vector. -/
theorem shallowReLUH1_add {n : ℕ} (k c₁ c₂ : Fin (n + 2) → ℝ) :
    shallowReLUH1 k (c₁ + c₂) = shallowReLUH1 k c₁ + shallowReLUH1 k c₂ := by
  refine (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (2 : ENNReal)) zero_lt_one
    (absolutelyContinuousOnInterval_reluExpansion k (c₁ + c₂))
    (memLp_deriv_reluExpansion k (c₁ + c₂))).unique
    (fun x ↦ by rw [← h1Rep_def]; exact h1Rep_shallowReLUH1 k (c₁ + c₂) x) fun x ↦ ?_
  rw [← h1Rep_def, h1Rep_add, ContinuousMap.add_apply, h1Rep_shallowReLUH1, h1Rep_shallowReLUH1,
    FreeKnotSpline.reluExpansion_add]

/-- Splitting `mkCoeffVec α (c + h) = mkCoeffVec α c + mkCoeffVec 0 h`. -/
theorem mkCoeffVec_add {n : ℕ} (α : ℝ) (c h : Fin (n + 1) → ℝ) :
    mkCoeffVec α (c + h) = mkCoeffVec α c + mkCoeffVec 0 h := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [mkCoeffVec_zero]
  · simp [mkCoeffVec_succ]

/-- Linear perturbation decomposition `paramReLU α (c + h) b = paramReLU α c b + paramReLU 0 h b`.
-/
theorem paramReLU_add {n : ℕ} (α : ℝ) (c h : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    paramReLU α (c + h) b = paramReLU α c b + paramReLU 0 h b := by
  rw [paramReLU_def, mkCoeffVec_add, shallowReLUH1_add]; rfl

/-- Pointwise expansion of `reluExpansion (mkKnotVec b) (mkCoeffVec 0 h)`. -/
theorem reluExpansion_mkCoeffVec_zero {n : ℕ} (b : Fin n → ℝ) (h : Fin (n + 1) → ℝ) (x : ℝ) :
    FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 0 h) x =
      ∑ i : Fin (n + 1), h i * reluBasisFull b i x := by
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mkCoeffVec_succ, reluBasisFull_apply]

/-- Every knot `mkKnotVec b k` lies in `[0, 1]` for a strict subdivision of `[0, 1]`. -/
theorem mkKnotVec_mem_Icc {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (k : Fin (n + 2)) :
    mkKnotVec b k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le k),
   hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last k)⟩

/-- Nonnegativity of `reluBasisFull b i x`. -/
theorem reluBasisFull_nonneg {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ reluBasisFull b i x := FreeKnotSpline.relu_nonneg _

/-- Upper bound `reluBasisFull b i x ≤ 1` for `x ∈ [0, 1]`. -/
theorem reluBasisFull_le_one {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (i : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : reluBasisFull b i x ≤ 1 := by
  rw [reluBasisFull_apply, FreeKnotSpline.relu_def, max_le_iff]
  exact ⟨zero_le_one, by linarith [hx.2, (mkKnotVec_mem_Icc hb i.castSucc).1]⟩

/-- Nonnegativity of `heavisideFull b i x`. -/
theorem heavisideFull_nonneg {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ heavisideFull b i x := by
  rw [heavisideFull_apply, heaviside_def]; split_ifs <;> norm_num

/-- Upper bound `heavisideFull b i x ≤ 1`. -/
theorem heavisideFull_le_one {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    heavisideFull b i x ≤ 1 := by
  rw [heavisideFull_apply, heaviside_def]; split_ifs <;> norm_num

/-- Measurability of `heavisideFull b i`. -/
theorem measurable_heavisideFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    Measurable (heavisideFull b i) := by
  have h1 : MeasurableSet {x : ℝ | 0 < x - mkKnotVec b i.castSucc} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const) |>.measurableSet
  have h2 : MeasurableSet {x : ℝ | x - mkKnotVec b i.castSucc = 0} :=
    isClosed_eq (continuous_id.sub continuous_const) continuous_const |>.measurableSet
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

/-- `L^∞(0, 1)` membership of `heavisideFull b i`. -/
theorem memLp_heavisideFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    MemLp (heavisideFull b i) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound (measurable_heavisideFull b i).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (heavisideFull_nonneg b i x)]
      exact heavisideFull_le_one b i x

/-- Cellwise classical derivative formula `u_n'(x) = ∑_{i=0}^n c_i H_i(x)` on each open cell
`(b_m, b_{m+1})`. -/
theorem deriv_reluExpansion_eq_sum_heaviside {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (α : ℝ) (c : Fin (n + 1) → ℝ) {m : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ Set.Ioo (mkKnotVec b m.castSucc) (mkKnotVec b m.succ)) :
    deriv (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x =
      ∑ i : Fin (n + 1), c i * heavisideFull b i x := by
  rw [FreeKnotSpline.deriv_reluExpansion_of_mem_Ioo hb.isIntervalSubdivision.monotone _ hx,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m)]
  have h1 : ∑ i ∈ Finset.univ.filter (· ≤ m), mkCoeffVec α c i.succ =
      ∑ i ∈ Finset.univ.filter (· ≤ m), c i * heavisideFull b i x :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hle := hb.isIntervalSubdivision.monotone
        (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hi).2)
      rw [mkCoeffVec_succ, heavisideFull_apply, heaviside_of_pos (sub_pos.mpr (hle.trans_lt hx.1)),
        mul_one]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ m), c i * heavisideFull b i x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hle : m.succ ≤ i.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [heavisideFull_apply,
        heaviside_of_neg (sub_neg.mpr (hx.2.trans_le (hb.isIntervalSubdivision.monotone hle))),
        mul_zero]
  rw [h1, h2, add_zero]

/-- Almost-everywhere weak gradient formula `(paramReLU α c b)'(x) = ∑_{i=0}^n c_i H_i(x)`
on `(0, 1)`. -/
theorem gradient_paramReLU_ae_eq {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (α : ℝ) (c : Fin (n + 1) → ℝ) :
    (TauCeti.W1p.gradient (paramReLU α c b) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i : Fin (n + 1), c i * heavisideFull b i x := by
  have hnull : ∀ k : Fin (n + 2), ∀ᵐ x ∂μ₀, x ≠ mkKnotVec b k := fun k ↦
    ae_iff.mpr (by
      rw [show {x : ℝ | ¬ x ≠ mkKnotVec b k} = {mkKnotVec b k} by ext x; simp, μ₀,
        Measure.restrict_apply (MeasurableSet.singleton _)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _))
  filter_upwards [gradient_ae_eq_deriv_shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c),
    ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hnull] with x hx hxIoo hxne
  have hUnion := hb.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos n)
  have hxIcc : x ∈ Set.Icc (mkKnotVec b 0) (mkKnotVec b (Fin.last (n + 1))) := by
    rw [mkKnotVec_zero, mkKnotVec_last]; exact Set.Ioo_subset_Icc_self hxIoo
  rw [mkKnotVec_zero, mkKnotVec_last, ← hUnion, Set.mem_iUnion] at hxIcc
  obtain ⟨m, hm⟩ := hxIcc
  have hmIoo : x ∈ Set.Ioo (mkKnotVec b m.castSucc) (mkKnotVec b m.succ) :=
    ⟨lt_of_le_of_ne hm.1 (hxne m.castSucc).symm, lt_of_le_of_ne hm.2 (hxne m.succ)⟩
  rw [paramReLU_def, hx, deriv_reluExpansion_eq_sum_heaviside hb α c hmIoo]

/-! ### 4. Fréchet and Partial Gradients with Respect to Linear Weights `c` -/

private lemma ritzParamObj_c_linear_part {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀) (hr₂ : MemLp r₂ ⊤ μ₀)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (h : Fin (n + 1) → ℝ) :
    let u : H1Unit := paramReLU α c b
    let w : H1Unit := paramReLU 0 h b
    (∫ x in (0 : ℝ)..1, (a x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x +
      r₁ x * (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x +
      r₂ x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)) - ritzLinearForm f β w =
      (∑ i : Fin (n + 1), gradC a r₁ r₂ f α β c b i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) h := by
  intro u w
  let V (z : H1Unit) := TauCeti.W1p.value z; let G (z : H1Unit) := TauCeti.W1p.gradient z
  let uExp : ℝ → ℝ := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
  have hu_val : (V u : ℝ → ℝ) =ᵐ[μ₀] uExp :=
    value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c)
  have hu_grad : (G u : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ i : Fin (n + 1), c i * heavisideFull b i x :=
    gradient_paramReLU_ae_eq hb α c
  have hu_mem : MemLp uExp ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  have hbasis_mem : ∀ i : Fin (n + 1), MemLp (reluBasisFull b i) ⊤ μ₀ := fun i ↦
    continuous_memLp_top (by
      rw [show reluBasisFull b i = fun x ↦ FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) from
        funext (reluBasisFull_apply b i)]; fun_prop)
  have hw_val : (V w : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ i : Fin (n + 1), h i * reluBasisFull b i x := by
    filter_upwards [value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 0 h)] with x hx
    dsimp only [V, w]; rw [paramReLU_def, hx, reluExpansion_mkCoeffVec_zero]
  have hw_grad : (G w : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ i : Fin (n + 1), h i * heavisideFull b i x :=
    gradient_paramReLU_ae_eq hb 0 h
  have hw_right : h1Right w = ∑ i : Fin (n + 1), h i * boundaryVec b i := by
    dsimp only [w]; rw [h1Right_def, paramReLU_def, h1Rep_shallowReLUH1]
    change FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 0 h) 1 = _
    rw [reluExpansion_mkCoeffVec_zero]; rfl
  have hgrad_int : ∫ x in (0 : ℝ)..1, a x * G u x * G w x =
      ∑ i : Fin (n + 1), (stiffMatFull a b *ᵥ c) i * h i := by
    have hae : (fun x ↦ a x * G u x * G w x) =ᵐ[μ₀]
        fun x ↦ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
          (a x * heavisideFull b i x * heavisideFull b k x) * (c k * h i) := by
      filter_upwards [hu_grad, hw_grad] with x hgu hgw
      rw [hgu, hgw]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [iInt_congr_ae hae, iInt_eq, integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ ?_, Matrix.mulVec, dotProduct, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_mul_const, stiffMatFull_apply, iInt_eq]; ring
      · exact ((memLp_top_mul (memLp_top_mul ha (memLp_heavisideFull b i))
          (memLp_heavisideFull b k)).integrable le_top).mul_const _
    · refine integrable_finsetSum _ fun k _ ↦ ?_
      exact ((memLp_top_mul (memLp_top_mul ha (memLp_heavisideFull b i))
        (memLp_heavisideFull b k)).integrable le_top).mul_const _
  have hreact_int : ∫ x in (0 : ℝ)..1, (r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x) =
      ∑ i : Fin (n + 1), (∫ x in (0 : ℝ)..1,
        reactionHat r₁ r₂ uExp x * reluBasisFull b i x) * h i := by
    have hae : (fun x ↦ r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x) =ᵐ[μ₀]
        fun x ↦ ∑ i : Fin (n + 1), (reactionHat r₁ r₂ uExp x * reluBasisFull b i x) * h i := by
      filter_upwards [hu_val, hw_val] with x hvu hvw
      rw [hvu, hvw, reactionHat_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [iInt_congr_ae hae, iInt_eq, integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_mul_const, iInt_eq]
    · have hr_top : MemLp (reactionHat r₁ r₂ uExp) ⊤ μ₀ :=
        (memLp_top_mul hr₁ (memLp_top_pow hu_mem 3)).add (memLp_top_mul hr₂ hu_mem)
      exact ((memLp_top_mul hr_top (hbasis_mem i)).integrable le_top).mul_const _
  have hf_int : ∫ x in (0 : ℝ)..1, f x * V w x =
      ∑ i : Fin (n + 1), loadVecFull f b i * h i := by
    have hae : (fun x ↦ f x * V w x) =ᵐ[μ₀]
        fun x ↦ ∑ i : Fin (n + 1), (f x * reluBasisFull b i x) * h i := by
      filter_upwards [hw_val] with x hvw; rw [hvw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [iInt_congr_ae hae, iInt_eq, integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_mul_const, loadVecFull_apply, iInt_eq]
    · have h_ae_set : (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
        Ioo_ae_eq_Ioc.symm
      have h1 : IntegrableOn (fun x ↦ reluBasisFull b i x * f x) (Set.Ioc 0 1) volume :=
        (ii_top_mul (hbasis_mem i) hf).1
      have h2 : IntegrableOn (fun x ↦ reluBasisFull b i x * f x) (Set.Ioo 0 1) volume := by
        unfold IntegrableOn; rw [← Measure.restrict_congr_set h_ae_set]; exact h1
      exact (IntegrableOn.congr_fun h2 (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo).mul_const _
  have hsplit_all : ∫ x in (0 : ℝ)..1, (a x * G u x * G w x +
        r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x) =
      (∫ x in (0 : ℝ)..1, a x * G u x * G w x) +
        ∫ x in (0 : ℝ)..1, (r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x) := by
    have i1 : IntervalIntegrable (fun x ↦ a x * G u x * G w x) volume 0 1 := by
      simpa only [mul_assoc] using ii_grad_mul ha u w
    have i2a : IntervalIntegrable (fun x ↦ r₁ x * (V u x) ^ 3 * V w x) volume 0 1 := by
      simpa only [mul_assoc] using ii_val_mul hr₁
        (memLp_top_mul (memLp_top_pow (memLp_value_top u) 3) (memLp_value_top w))
    have i2b : IntervalIntegrable (fun x ↦ r₂ x * V u x * V w x) volume 0 1 := by
      simpa only [mul_assoc] using ii_val_mul hr₂
        (memLp_top_mul (memLp_value_top u) (memLp_value_top w))
    rw [← intervalIntegral.integral_add i1 (i2a.add i2b)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  simp only [ritzLinearForm_def, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, gradC_apply]
  rw [hsplit_all, hgrad_int, hreact_int, hf_int, hw_right, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ritzParamObj_c_rem_bound {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀) (hr₂ : MemLp r₂ ⊤ μ₀)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (h : Fin (n + 1) → ℝ) (hh1 : ‖h‖ ≤ 1) :
    let u : H1Unit := paramReLU α c b
    let K : ℝ := (n + 1 : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖ha.toLp a‖ +
      (3 / 2 : ℝ) * ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ ^ 2 +
      ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * (n + 1 : ℝ) +
      (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 2 + (1 / 2 : ℝ) * ‖hr₂.toLp r₂‖)
    ‖ritzParamObj a r₁ r₂ f α β (c + h) b - ritzParamObj a r₁ r₂ f α β c b -
      (∑ i : Fin (n + 1), gradC a r₁ r₂ f α β c b i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) h‖ ≤
      K * ‖h‖ ^ 2 := by
  intro u K
  let V (z : H1Unit) := TauCeti.W1p.value z; let G (z : H1Unit) := TauCeti.W1p.gradient z
  let w : H1Unit := paramReLU 0 h b
  have huw : paramReLU α (c + h) b = u + w := paramReLU_add α c h b
  have hw_val : (V w : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ i : Fin (n + 1), h i * reluBasisFull b i x := by
    filter_upwards [value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 0 h)] with x hx
    dsimp only [V, w]; rw [paramReLU_def, hx, reluExpansion_mkCoeffVec_zero]
  have hw_grad : (G w : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ ∑ i : Fin (n + 1), h i * heavisideFull b i x :=
    gradient_paramReLU_ae_eq hb 0 h
  have hr_lin : ritzLinearForm f β (u + w) - ritzLinearForm f β u = ritzLinearForm f β w := by
    rw [ritzLinearForm_def, ritzLinearForm_def, ritzLinearForm_def, h1Right_add]
    have hf_int : ∀ z : H1Unit, IntervalIntegrable (fun x ↦ f x * V z x) volume 0 1 := fun z ↦ by
      simpa only [mul_comm] using ii_top_mul (memLp_value_top z) hf
    have heq : ∫ x in (0 : ℝ)..1, f x * V (u + w) x =
        (∫ x in (0 : ℝ)..1, f x * V u x) + ∫ x in (0 : ℝ)..1, f x * V w x := by
      rw [← intervalIntegral.integral_add (hf_int u) (hf_int w)]
      exact iInt_congr_ae ((value_add_ae' u w).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)
    linarith
  let gR (x : ℝ) : ℝ := (1 / 2 : ℝ) * a x * (G w x) ^ 2 +
    (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2 +
    r₁ x * V u x * (V w x) ^ 3 + (1 / 4 : ℝ) * r₁ x * (V w x) ^ 4 +
    (1 / 2 : ℝ) * r₂ x * (V w x) ^ 2
  have hrem_eq : ritzParamObj a r₁ r₂ f α β (c + h) b - ritzParamObj a r₁ r₂ f α β c b -
      (∑ i : Fin (n + 1), gradC a r₁ r₂ f α β c b i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) h =
      ∫ x in (0 : ℝ)..1, gR x := by
    rw [ritzParamObj_def, ritzParamObj_def, huw,
      ← ritzParamObj_c_linear_part ha hr₁ hr₂ hf α β c hb h,
      ritzFunctional_def, ritzFunctional_def]
    have hdiff1 : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (G (u + w) x) ^ 2 +
          (1 / 2 : ℝ) * r₁ x * (V (u + w) x) ^ 4 + r₂ x * (V (u + w) x) ^ 2)) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (G u x) ^ 2 +
          (1 / 2 : ℝ) * r₁ x * (V u x) ^ 4 + r₂ x * (V u x) ^ 2)) -
        (∫ x in (0 : ℝ)..1, (a x * G u x * G w x +
          r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x)) =
        ∫ x in (0 : ℝ)..1, gR x := by
      have iE1 := ii_ritzEnergy ha hr₁ hr₂ (u + w)
      have iE2 := ii_ritzEnergy ha hr₁ hr₂ u
      have iP := ii_ritzPair ha hr₁ hr₂ u w
      rw [← mul_sub, ← intervalIntegral.integral_sub iE1 iE2,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((iE1.sub iE2).const_mul (1 / 2 : ℝ)) iP]
      exact iInt_congr_ae <| (gradient_add_ae u w).mp <| (value_add_ae' u w).mono fun x hv' hg ↦ by
        dsimp only [gR, V, G] at hv' hg ⊢; rw [hg, hv']; ring
    linarith
  have hae_gR : ∀ᵐ x ∂μ₀, |gR x| ≤ K * ‖h‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_val, hw_grad,
      ha.coeFn_toLp, Lp.ae_norm_le_norm_top (ha.toLp a),
      hr₁.coeFn_toLp, Lp.ae_norm_le_norm_top (hr₁.toLp r₁),
      hr₂.coeFn_toLp, Lp.ae_norm_le_norm_top (hr₂.toLp r₂),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u]
      with x hxIoo hvw hgw hax hale hr1x hr1le hr2x hr2le hvux
    have ha_le : |a x| ≤ ‖ha.toLp a‖ := by simpa [hax, Real.norm_eq_abs] using hale
    have hr1_le : |r₁ x| ≤ ‖hr₁.toLp r₁‖ := by simpa [hr1x, Real.norm_eq_abs] using hr1le
    have hr2_le : |r₂ x| ≤ ‖hr₂.toLp r₂‖ := by simpa [hr2x, Real.norm_eq_abs] using hr2le
    have hvu_le : |V u x| ≤ ‖h1Rep u‖ := by
      dsimp only [V]; rw [hvux, ← h1Rep_def]; exact (h1Rep u).norm_coe_le_norm _
    have hvw_le : |V w x| ≤ (n + 1 : ℝ) * ‖h‖ := by
      dsimp only [V] at hvw ⊢; rw [hvw]
      calc |∑ i : Fin (n + 1), h i * reluBasisFull b i x|
          ≤ ∑ i : Fin (n + 1), |h i * reluBasisFull b i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (n + 1), ‖h‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (reluBasisFull_nonneg b i x)]
            exact (mul_le_mul_of_nonneg_left (reluBasisFull_le_one hb i
              (Set.Ioo_subset_Icc_self hxIoo)) (abs_nonneg _)).trans
              (by simpa using norm_le_pi_norm h i)
        _ = (n + 1 : ℝ) * ‖h‖ := by simp [Nat.cast_add]
    have hgw_le : |G w x| ≤ (n + 1 : ℝ) * ‖h‖ := by
      dsimp only [G] at hgw ⊢; rw [hgw]
      calc |∑ i : Fin (n + 1), h i * heavisideFull b i x|
          ≤ ∑ i : Fin (n + 1), |h i * heavisideFull b i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (n + 1), ‖h‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (heavisideFull_nonneg b i x)]
            exact (mul_le_mul_of_nonneg_left (heavisideFull_le_one b i x) (abs_nonneg _)).trans
              (by simpa using norm_le_pi_norm h i)
        _ = (n + 1 : ℝ) * ‖h‖ := by simp [Nat.cast_add]
    have hh_nn : 0 ≤ (n + 1 : ℝ) * ‖h‖ := by positivity
    have hpow3 : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    have hpow4 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    dsimp only [gR]
    calc |((1 / 2 : ℝ) * a x * (G w x) ^ 2 +
          (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2 +
          r₁ x * V u x * (V w x) ^ 3 + (1 / 4 : ℝ) * r₁ x * (V w x) ^ 4 +
          (1 / 2 : ℝ) * r₂ x * (V w x) ^ 2)|
        ≤ (1 / 2 : ℝ) * |a x| * |G w x| ^ 2 +
            (3 / 2 : ℝ) * |r₁ x| * |V u x| ^ 2 * |V w x| ^ 2 +
            |r₁ x| * |V u x| * |V w x| ^ 3 + (1 / 4 : ℝ) * |r₁ x| * |V w x| ^ 4 +
            (1 / 2 : ℝ) * |r₂ x| * |V w x| ^ 2 := by
          have h1 := abs_add_le ((1 / 2 : ℝ) * a x * (G w x) ^ 2 +
            (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2 +
            r₁ x * V u x * (V w x) ^ 3 + (1 / 4 : ℝ) * r₁ x * (V w x) ^ 4)
            ((1 / 2 : ℝ) * r₂ x * (V w x) ^ 2)
          have h2 := abs_add_le ((1 / 2 : ℝ) * a x * (G w x) ^ 2 +
            (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2 +
            r₁ x * V u x * (V w x) ^ 3) ((1 / 4 : ℝ) * r₁ x * (V w x) ^ 4)
          have h3 := abs_add_le ((1 / 2 : ℝ) * a x * (G w x) ^ 2 +
            (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2) (r₁ x * V u x * (V w x) ^ 3)
          have h4 := abs_add_le ((1 / 2 : ℝ) * a x * (G w x) ^ 2)
            ((3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2)
          simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1 h2 h3 h4
          linarith
      _ ≤ (1 / 2 : ℝ) * ‖ha.toLp a‖ * ((n + 1 : ℝ) * ‖h‖) ^ 2 +
            (3 / 2 : ℝ) * ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ ^ 2 * ((n + 1 : ℝ) * ‖h‖) ^ 2 +
            ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * ((n + 1 : ℝ) * ‖h‖) ^ 3 +
            (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * ((n + 1 : ℝ) * ‖h‖) ^ 4 +
            (1 / 2 : ℝ) * ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * ‖h‖) ^ 2 := by
          have t1 : (1 / 2 : ℝ) * |a x| * |G w x| ^ 2 ≤
              (1 / 2 : ℝ) * ‖ha.toLp a‖ * ((n + 1 : ℝ) * ‖h‖) ^ 2 := by gcongr
          have t2 : (3 / 2 : ℝ) * |r₁ x| * |V u x| ^ 2 * |V w x| ^ 2 ≤
              (3 / 2 : ℝ) * ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ ^ 2 * ((n + 1 : ℝ) * ‖h‖) ^ 2 := by gcongr
          have t3 : |r₁ x| * |V u x| * |V w x| ^ 3 ≤
              ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * ((n + 1 : ℝ) * ‖h‖) ^ 3 := by gcongr
          have t4 : (1 / 4 : ℝ) * |r₁ x| * |V w x| ^ 4 ≤
              (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * ((n + 1 : ℝ) * ‖h‖) ^ 4 := by gcongr
          have t5 : (1 / 2 : ℝ) * |r₂ x| * |V w x| ^ 2 ≤
              (1 / 2 : ℝ) * ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * ‖h‖) ^ 2 := by gcongr
          linarith
      _ ≤ K * ‖h‖ ^ 2 := by
          have hK1 : ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * (n + 1 : ℝ) ^ 3 * ‖h‖ ^ 3 ≤
              ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * (n + 1 : ℝ) ^ 3 * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hpow3 (by positivity)
          have hK2 : (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 4 * ‖h‖ ^ 4 ≤
              (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 4 * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
          dsimp only [K]; nlinarith
  have hgR_int : Integrable gR μ₀ := by
    have h_ii := ((ii_ritzEnergy ha hr₁ hr₂ (u + w)).sub
      (ii_ritzEnergy ha hr₁ hr₂ u)).const_mul (1 / 2 : ℝ) |>.sub
      (ii_ritzPair ha hr₁ hr₂ u w)
    have h_ioc : Integrable (fun x : ℝ ↦
        1 / 2 * (a x * G (u + w) x ^ 2 + 1 / 2 * r₁ x * V (u + w) x ^ 4 + r₂ x * V (u + w) x ^ 2 -
          (a x * G u x ^ 2 + 1 / 2 * r₁ x * V u x ^ 4 + r₂ x * V u x ^ 2)) -
        (a x * G u x * G w x + r₁ x * V u x ^ 3 * V w x + r₂ x * V u x * V w x))
        (volume.restrict (Set.Ioc 0 1)) := h_ii.1
    have h_ae_set : (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
      Ioo_ae_eq_Ioc.symm
    have h_ioo : IntegrableOn (fun x : ℝ ↦
        1 / 2 * (a x * G (u + w) x ^ 2 + 1 / 2 * r₁ x * V (u + w) x ^ 4 + r₂ x * V (u + w) x ^ 2 -
          (a x * G u x ^ 2 + 1 / 2 * r₁ x * V u x ^ 4 + r₂ x * V u x ^ 2)) -
        (a x * G u x * G w x + r₁ x * V u x ^ 3 * V w x + r₂ x * V u x * V w x))
        (Set.Ioo 0 1) volume := by
      unfold IntegrableOn; rw [← Measure.restrict_congr_set h_ae_set]; exact h_ioc
    exact Integrable.congr h_ioo <|
      (gradient_add_ae u w).mp <| (value_add_ae' u w).mono fun x hv' hg ↦ by
        dsimp only [gR, V, G] at hv' hg ⊢; rw [hg, hv']; ring
  rw [hrem_eq, Real.norm_eq_abs, iInt_eq]
  calc |∫ x, gR x ∂μ₀| ≤ ∫ x, |gR x| ∂μ₀ := abs_integral_le_integral_abs
    _ ≤ ∫ _, K * ‖h‖ ^ 2 ∂μ₀ :=
        integral_mono_ae hgR_int.norm (integrable_const _) hae_gR
    _ = K * ‖h‖ ^ 2 := by simp [μ₀]

/-- Fréchet derivative of `c ↦ ritzParamObj a r₁ r₂ f α β c b` with respect to the linear
weights `c : Fin (n + 1) → ℝ`, given by `gradC a r₁ r₂ f α β c b`. -/
theorem hasFDerivAt_ritzParamObj_c {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    HasFDerivAt (fun c' ↦ ritzParamObj a r₁ r₂ f α β c' b)
      (∑ i : Fin (n + 1), gradC a r₁ r₂ f α β c b i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) c := by
  let u : H1Unit := paramReLU α c b
  let K : ℝ := (n + 1 : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖ha.toLp a‖ +
    (3 / 2 : ℝ) * ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ ^ 2 +
    ‖hr₁.toLp r₁‖ * ‖h1Rep u‖ * (n + 1 : ℝ) +
    (1 / 4 : ℝ) * ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 2 + (1 / 2 : ℝ) * ‖hr₂.toLp r₂‖)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hK1_pos : 0 < K + 1 := add_pos_of_nonneg_of_pos hK_nn zero_lt_one
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds c (lt_min zero_lt_one (div_pos hε hK1_pos))] with c' hc'
  have hdist : ‖c' - c‖ < min 1 (ε / (K + 1)) := by simpa [dist_eq_norm] using hc'
  have hc'_eq : c' = c + (c' - c) := (add_sub_cancel c c').symm
  rw [hc'_eq, add_sub_cancel_left]
  refine (ritzParamObj_c_rem_bound ha hr₁ hr₂ hf α β c hb (c' - c)
    ((le_of_lt hdist).trans (min_le_left _ _))).trans ?_
  have hle2 : ‖c' - c‖ ≤ ε / (K + 1) := (le_of_lt hdist).trans (min_le_right _ _)
  have hne : K + 1 ≠ 0 := ne_of_gt hK1_pos
  have hmul : K * ‖c' - c‖ ≤ (K + 1) * (ε / (K + 1)) :=
    mul_le_mul (by linarith) hle2 (norm_nonneg _) (le_of_lt hK1_pos)
  calc K * ‖c' - c‖ ^ 2 = (K * ‖c' - c‖) * ‖c' - c‖ := by ring
    _ ≤ ((K + 1) * (ε / (K + 1))) * ‖c' - c‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = ε * ‖c' - c‖ := by field_simp [hne]

/-- Partial derivative of `ritzParamObj a r₁ r₂ f α β c b` with respect to the `i`-th linear
weight `c i`. -/
theorem hasDerivAt_ritzParamObj_coordC {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (i : Fin (n + 1)) :
    HasDerivAt (fun t ↦ ritzParamObj a r₁ r₂ f α β (Function.update c i t) b)
      (gradC a r₁ r₂ f α β c b i) (c i) := by
  have hupd : (fun t : ℝ ↦ Function.update c i t) =
      fun t : ℝ ↦ c + (t - c i) • Pi.single i (1 : ℝ) := by
    ext t k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hcurve : HasDerivAt (fun t : ℝ ↦ Function.update c i t) (Pi.single i (1 : ℝ)) (c i) := by
    rw [hupd]
    simpa using
      (((hasDerivAt_id (c i)).sub_const (c i)).smul_const (Pi.single i (1 : ℝ))).const_add c
  have hupd0 : Function.update c i (c i) = c := Function.update_eq_self i c
  have hf_at : HasFDerivAt (fun c' ↦ ritzParamObj a r₁ r₂ f α β c' b)
      (∑ k : Fin (n + 1), gradC a r₁ r₂ f α β c b k •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k))
      (Function.update c i (c i)) := by
    rw [hupd0]; exact hasFDerivAt_ritzParamObj_c ha hr₁ hr₂ hf α β c hb
  have hcomp := hf_at.comp_hasDerivAt (c i) hcurve
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

end Papers.arxiv_2610_17553
