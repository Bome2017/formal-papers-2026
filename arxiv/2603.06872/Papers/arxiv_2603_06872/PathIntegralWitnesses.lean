module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2603_06872.PathIntegralKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Combined Characteristic Kernels, Collocation Surrogates, Duffing Saddle, and Nonlinear Witnesses

Formalization under standard Lean axioms of combined unstable-and-stable characteristic kernels,
rank-one collocation surrogates, midpoint Euler path-integral quadrature, Duffing oscillator
hyperbolic equilibrium analysis, a globally Lipschitz 2D nonlinear hyperbolic saddle witness, a
two-sided flow-invariant compact-domain counterexample, and a coupled hyperbolic-saddle cross-kernel
counterexample for `arXiv:2603.06872v1` (`namespace Papers.arxiv_2603_06872`).

## Source correspondence and errata

* `main_koopman.tex` (`arXiv:2603.06872v1`, lines 1565–1783): combined kernels, collocation
  surrogates, midpoint
  Euler quadrature, and Duffing oscillator equilibrium analysis.
* Line 1582: `crossCharKernel` (`ξ_+(x) ξ_-(y)`) fails symmetry and `Matrix.PosSemidef`, including
  for the genuine unstable and stable characteristic coordinates of `saddleLin` on
  `Metric.closedBall 0 1` (`saddleLin_coupled_crossCharKernel_counterexample`).
* `\label{thm:char-kernel}` (lines 1341 & 1349) and `\label{thm:truncated-characteristic-kernel}`
  (lines 1446 & 1454–1456): `paperCharCoord` and `paperTruncCharCoord` (`T = 1`) fail the stated
  Koopman PDE and residual identities on `saddle2d`
  (`saddle2d_paperCharCoord_not_koopman_eigenfunction`) and on the flow-invariant compact domain
  `compactCubicDomain = [-1 / 2, 1 / 2]` (`compactCubicDomain_paperCharCoord_counterexample`).
* Stable-mode remark (lines 1552 vs 1558): `+∫_{-∞}^0 e^{-lam * s} w(f_nl(φ_s(x))) ds` (`lam < 0`)
  fails the Koopman PDE on `saddle2d` (`saddle2d_stable_remark_sign_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open Dynamics.Semigroup Filter InnerProductSpace MeasureTheory RKHS Set Topology
open scoped BigOperators InnerProductSpace Interval NNReal

private lemma hasDerivAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt g g' x := by
  rw [← hd]; exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hfg t).symm)
private lemma hasFDerivAt_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hfg : ∀ y, f y = g y) (hd : f' = g') : HasFDerivAt g g' x := by
  rw [← hd]; exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (hfg y).symm)
private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by refine PiLp.ext ?_; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩

/-! ### 1. Combined Kernels, Cross-Kernel Refutation, Collocation, and Midpoint Quadrature -/
section CombinedAndCollocation

/-- Combined unstable-and-stable kernel `rankOneKernel ξPlus + rankOneKernel ξMinus`. -/
def combinedCharKernel {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) : ℝ :=
  rankOneKernel ξPlus x y + rankOneKernel ξMinus x y
theorem combinedCharKernel_def {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) :
    combinedCharKernel ξPlus ξMinus x y =
      rankOneKernel ξPlus x y + rankOneKernel ξMinus x y := by rfl
@[simp, grind =] theorem combinedCharKernel_apply {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) :
    combinedCharKernel ξPlus ξMinus x y =
      rankOneKernel ξPlus x y + rankOneKernel ξMinus x y := by rfl
theorem combinedCharKernel_symm {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) :
    combinedCharKernel ξPlus ξMinus x y = combinedCharKernel ξPlus ξMinus y x := by
  rw [combinedCharKernel_def, combinedCharKernel_def, rankOneKernel_symm ξPlus x y,
    rankOneKernel_symm ξMinus x y]
theorem posSemidef_combinedCharKernel {X : Type*} (ξPlus ξMinus : X → ℝ) :
    Matrix.PosSemidef (combinedCharKernel ξPlus ξMinus) :=
  (posSemidef_rankOneKernel ξPlus).add (posSemidef_rankOneKernel ξMinus)
theorem continuous_combinedCharKernel {X : Type*} [TopologicalSpace X] {ξPlus ξMinus : X → ℝ}
    (hPlus : Continuous ξPlus) (hMinus : Continuous ξMinus) :
    Continuous (Function.uncurry (combinedCharKernel ξPlus ξMinus)) :=
  (continuous_rankOneKernel hPlus).add (continuous_rankOneKernel hMinus)
theorem combinedCharKernel_eq_linearKernel {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) :
    combinedCharKernel ξPlus ξMinus x y =
      linearKernel (!₂[ξPlus x, ξMinus x] : EuclideanSpace ℝ (Fin 2)) !₂[ξPlus y, ξMinus y] := by
  rw [combinedCharKernel_def, rankOneKernel_real_apply, rankOneKernel_real_apply,
    linearKernel_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Cross-product kernel formula `crossCharKernel ξPlus ξMinus x y = ξPlus x * ξMinus y`. -/
def crossCharKernel {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) : ℝ := ξPlus x * ξMinus y
@[simp, grind =] theorem crossCharKernel_apply {X : Type*} (ξPlus ξMinus : X → ℝ) (x y : X) :
    crossCharKernel ξPlus ξMinus x y = ξPlus x * ξMinus y := by rfl
/-- Refutation of `crossCharKernel`: asymmetric for `(x + 1, y - 1)` and non-PSD for `(x, -y)`. -/
theorem crossCharKernel_not_symm_and_not_posSemidef :
    let K_asym := crossCharKernel (fun x : ℝ ↦ x + 1) (fun y : ℝ ↦ y - 1)
    let K_neg := crossCharKernel (fun x : ℝ ↦ x) (fun y : ℝ ↦ -y)
    let pts : Fin 2 → ℝ := ![0, 1]; let c : Fin 2 → ℝ := ![1, 1]
    K_asym 1 0 = -2 ∧ K_asym 0 1 = 0 ∧ K_asym 1 0 ≠ K_asym 0 1 ∧
      K_neg 1 (-1) = 1 ∧ K_neg (-1) 1 = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, c i * c j * K_neg (pts i) (pts j)) = -1 ∧
      ¬ Matrix.PosSemidef K_neg := by
  intro K_asym K_neg pts c
  refine ⟨by norm_num [K_asym], by norm_num [K_asym], by norm_num [K_asym], by norm_num [K_neg],
    by norm_num [K_neg], by simp [Fin.sum_univ_two, K_neg, pts, c], fun hpsd ↦ ?_⟩
  have hnn := (TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mp hpsd).2 pts c
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, K_neg,
    crossCharKernel_apply, pts, c] at hnn; linarith

/-- Scalar collocation weight `collocationCoeff ξ pts α = ∑ j, α j * ξ (pts j)`. -/
def collocationCoeff {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X) (α : ι → ℝ) : ℝ :=
  ∑ j : ι, α j * ξ (pts j)
theorem collocationCoeff_def {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X) (α : ι → ℝ) :
    collocationCoeff ξ pts α = ∑ j : ι, α j * ξ (pts j) := by rfl
@[simp, grind =] theorem collocationCoeff_apply {ι X : Type*} [Fintype ι] (ξ : X → ℝ)
    (pts : ι → X) (α : ι → ℝ) : collocationCoeff ξ pts α = ∑ j : ι, α j * ξ (pts j) := by rfl
/-- Rank-one kernel collocation surrogate `∑ j, α j * rankOneKernel ξ x (pts j)`. -/
def collocationSurrogate {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X) (α : ι → ℝ)
    (x : X) : ℝ := ∑ j : ι, α j * rankOneKernel ξ x (pts j)
theorem collocationSurrogate_def {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X) (α : ι → ℝ)
    (x : X) : collocationSurrogate ξ pts α x = ∑ j : ι, α j * rankOneKernel ξ x (pts j) := by rfl
@[simp, grind =] theorem collocationSurrogate_apply {ι X : Type*} [Fintype ι] (ξ : X → ℝ)
    (pts : ι → X) (α : ι → ℝ) (x : X) :
    collocationSurrogate ξ pts α x = ∑ j : ι, α j * rankOneKernel ξ x (pts j) := by rfl
theorem collocationSurrogate_eq_mul {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X)
    (α : ι → ℝ) (x : X) : collocationSurrogate ξ pts α x = collocationCoeff ξ pts α * ξ x := by
  rw [collocationSurrogate_def, collocationCoeff_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rankOneKernel_real_apply]; ring
theorem collocationSurrogate_pde {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {ξ : E → ℝ} {lam : ℝ} {x : E} (pts : ι → E) (α : ι → ℝ)
    (hdiff : DifferentiableAt ℝ ξ x) (hpde : fderiv ℝ ξ x (F x) = lam * ξ x) :
    fderiv ℝ (collocationSurrogate ξ pts α) x (F x) = lam * collocationSurrogate ξ pts α x := by
  have heq : collocationSurrogate ξ pts α = fun y ↦ collocationCoeff ξ pts α * ξ y :=
    funext (collocationSurrogate_eq_mul ξ pts α)
  rw [heq, (hdiff.hasFDerivAt.const_mul (collocationCoeff ξ pts α)).fderiv,
    smul_apply, smul_eq_mul, hpde]; ring
theorem collocationSurrogate_unique_of_fderiv_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : E →L[ℝ] ℝ} {ξ : E → ℝ} (hw : w ≠ 0) (hξ0 : HasFDerivAt ξ w 0)
    (pts : ι → E) (α : ι → ℝ) :
    (fderiv ℝ (collocationSurrogate ξ pts α) 0 = w ↔ collocationCoeff ξ pts α = 1) ∧
      (fderiv ℝ (collocationSurrogate ξ pts α) 0 = w →
        ∀ x : E, collocationSurrogate ξ pts α x = ξ x) := by
  have hd : fderiv ℝ (collocationSurrogate ξ pts α) 0 = collocationCoeff ξ pts α • w :=
    (funext (collocationSurrogate_eq_mul ξ pts α)) ▸
      (hξ0.const_mul (collocationCoeff ξ pts α)).fderiv
  have hiff : fderiv ℝ (collocationSurrogate ξ pts α) 0 = w ↔ collocationCoeff ξ pts α = 1 := by
    rw [hd]; refine ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hw),
      fun hc ↦ by rw [hc, one_smul]⟩
    rw [sub_smul, one_smul, h, sub_self]
  exact ⟨hiff, fun h x ↦ by rw [collocationSurrogate_eq_mul, hiff.mp h, one_mul]⟩

/-- Explicit Euler step `eulerStep F Δt y = y + Δt • F y` on `E`. -/
def eulerStep {E : Type*} [Add E] [SMul ℝ E] (F : E → E) (Δt : ℝ) (y : E) : E := y + Δt • F y
@[simp, grind =] theorem eulerStep_apply {E : Type*} [Add E] [SMul ℝ E] (F : E → E) (Δt : ℝ)
    (y : E) : eulerStep F Δt y = y + Δt • F y := by rfl
/-- `M`-step midpoint Euler backward path-integral quadrature over `[-M * Δt, 0]`. -/
def midpointPathQuadrature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E →L[ℝ] ℝ) (fnl F : E → E) (lam Δt : ℝ) (M : ℕ) (x : E) : ℝ :=
  w x + ∑ k ∈ Finset.range M, Δt * Real.exp (-lam * (-(k : ℝ) * Δt - Δt / 2)) *
    w (fnl ((2 : ℝ)⁻¹ • ((eulerStep F Δt)^[k] x + (eulerStep F Δt)^[k + 1] x)))
@[simp, grind =] theorem midpointPathQuadrature_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : E →L[ℝ] ℝ) (fnl F : E → E) (lam Δt : ℝ) (M : ℕ) (x : E) :
    midpointPathQuadrature w fnl F lam Δt M x = w x + ∑ k ∈ Finset.range M,
      Δt * Real.exp (-lam * (-(k : ℝ) * Δt - Δt / 2)) *
        w (fnl ((2 : ℝ)⁻¹ • ((eulerStep F Δt)^[k] x + (eulerStep F Δt)^[k + 1] x))) := by rfl
theorem midpointPathQuadrature_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E →L[ℝ] ℝ) (fnl F : E → E) (lam Δt : ℝ) (x : E) :
    midpointPathQuadrature w fnl F lam Δt 0 x = w x := by simp
theorem midpointPathQuadrature_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E →L[ℝ] ℝ) (fnl F : E → E) (lam Δt : ℝ) (x : E) :
    midpointPathQuadrature w fnl F lam Δt 1 x =
      w x + Δt * Real.exp (-lam * (-Δt / 2)) * w (fnl ((2 : ℝ)⁻¹ • (x + (x + Δt • F x)))) := by
  rw [midpointPathQuadrature_apply, Finset.sum_range_one]; simp [neg_div]
end CombinedAndCollocation

/-! ### 2. Duffing Oscillator Hyperbolic Equilibrium Analysis -/

section DuffingEquilibrium
/-- Autonomous Duffing oscillator `duffingVec δ β α x = (x₁, -δ x₁ - x₀ (β + α x₀²))`. -/
def duffingVec (δ β α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 1, -δ * x 1 - x 0 * (β + α * (x 0) ^ 2)]
theorem duffingVec_def (δ β α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingVec δ β α x = !₂[x 1, -δ * x 1 - x 0 * (β + α * (x 0) ^ 2)] := by rfl
@[simp, grind =] theorem duffingVec_apply (δ β α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingVec δ β α x = !₂[x 1, -δ * x 1 - x 0 * (β + α * (x 0) ^ 2)] := by rfl
theorem duffingVec_zero (δ β α : ℝ) : duffingVec δ β α 0 = 0 := by refine ext_fin2 ?_ ?_ <;> simp

/-- Linearization operator `EDuffing v = (v₁, v₀ - (1 / 2) v₁)` of `duffingVec (1 / 2) (-1) 1`. -/
def EDuffing : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) 1) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2) -
        (1 / 2 : ℝ) • EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single (1 : Fin 2) 1)
@[simp, grind =] theorem EDuffing_apply (v : EuclideanSpace ℝ (Fin 2)) :
    EDuffing v = !₂[v 1, v 0 - (1 / 2) * v 1] := by
  refine ext_fin2 ?_ ?_ <;> simp [EDuffing, EuclideanSpace.single]
theorem duffingVec_sub_EDuffing (x : EuclideanSpace ℝ (Fin 2)) :
    duffingVec (1 / 2) (-1) 1 x - EDuffing x = !₂[0, -(x 0) ^ 3] := by
  refine ext_fin2 ?_ ?_ <;> simp only [PiLp.sub_apply, duffingVec_apply, EDuffing_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
theorem hasFDerivAt_duffingVec_zero : HasFDerivAt (duffingVec (1 / 2) (-1) 1) EDuffing 0 := by
  have hcub : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 3))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
    hasFDerivAt_congr (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)).pow 3).neg
      (fun _ ↦ rfl) (by ext v; simp)
  refine hasFDerivAt_congr
    (EDuffing.hasFDerivAt.add (hcub.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
    (fun x ↦ ?_) (by ext v; simp)
  refine ext_fin2 ?_ ?_ <;> simp [EuclideanSpace.single]; ring
theorem fderiv_duffingVec_zero : fderiv ℝ (duffingVec (1 / 2) (-1) 1) 0 = EDuffing :=
  hasFDerivAt_duffingVec_zero.fderiv

/-- Unstable eigenvalue `(-1 + √17) / 4 > 0` of `EDuffing`. -/
def lamPlusDuffing : ℝ := (-1 + Real.sqrt 17) / 4
theorem lamPlusDuffing_def : lamPlusDuffing = (-1 + Real.sqrt 17) / 4 := by rfl
/-- Stable eigenvalue `(-1 - √17) / 4 < 0` of `EDuffing`. -/
def lamMinusDuffing : ℝ := (-1 - Real.sqrt 17) / 4
theorem lamMinusDuffing_def : lamMinusDuffing = (-1 - Real.sqrt 17) / 4 := by rfl
/-- Unstable left eigenvector `wPlusDuffing = proj 0 + lamPlusDuffing • proj 1` of `EDuffing`. -/
def wPlusDuffing : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + lamPlusDuffing • EuclideanSpace.proj 1
@[simp, grind =] theorem wPlusDuffing_apply (v : EuclideanSpace ℝ (Fin 2)) :
    wPlusDuffing v = v 0 + lamPlusDuffing * v 1 := by simp [wPlusDuffing]
/-- Stable left eigenvector `wMinusDuffing = proj 0 + lamMinusDuffing • proj 1` of `EDuffing`. -/
def wMinusDuffing : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + lamMinusDuffing • EuclideanSpace.proj 1
@[simp, grind =] theorem wMinusDuffing_apply (v : EuclideanSpace ℝ (Fin 2)) :
    wMinusDuffing v = v 0 + lamMinusDuffing * v 1 := by simp [wMinusDuffing]

/-- Hyperbolic equilibrium and left-eigenvector structure of `duffingVec (1 / 2) (-1) 1` at `0`. -/
theorem duffing_hyperbolic_eigenstructure :
    duffingVec (1 / 2) (-1) 1 0 = 0 ∧ fderiv ℝ (duffingVec (1 / 2) (-1) 1) 0 = EDuffing ∧
      0 < lamPlusDuffing ∧ lamMinusDuffing < 0 ∧ wPlusDuffing ≠ 0 ∧ wMinusDuffing ≠ 0 ∧
      wPlusDuffing.comp EDuffing = lamPlusDuffing • wPlusDuffing ∧
      wMinusDuffing.comp EDuffing = lamMinusDuffing • wMinusDuffing := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hgt4 : 4 < Real.sqrt 17 := by nlinarith [hsq, Real.sqrt_nonneg 17]
  have hP_quad : 1 - (1 / 2 : ℝ) * lamPlusDuffing = lamPlusDuffing ^ 2 := by
    rw [lamPlusDuffing_def]; ring_nf; rw [hsq]; ring
  have hM_quad : 1 - (1 / 2 : ℝ) * lamMinusDuffing = lamMinusDuffing ^ 2 := by
    rw [lamMinusDuffing_def]; ring_nf; rw [hsq]; ring
  refine ⟨duffingVec_zero _ _ _, fderiv_duffingVec_zero,
    by rw [lamPlusDuffing_def]; linarith, by rw [lamMinusDuffing_def]; linarith,
    fun h ↦ by have h1 := DFunLike.congr_fun h (!₂[1, 0]); simp at h1,
    fun h ↦ by have h1 := DFunLike.congr_fun h (!₂[1, 0]); simp at h1, ?_, ?_⟩
  · ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      EDuffing_apply, wPlusDuffing_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 1) * hP_quad
  · ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      EDuffing_apply, wMinusDuffing_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 1) * hM_quad
end DuffingEquilibrium

/-! ### 3. Nonlinear 2D Saddle Witness and Genuine-Carrier Errata Counterexamples -/

section Saddle2dWitnessAndCounterexamples
/-- Smooth 2D nonlinear hyperbolic saddle `saddle2d x = (-x₀ + (1 - cos x₁), 2 x₁ + sin² x₁)`. -/
def saddle2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 0 + (1 - Real.cos (x 1)), 2 * x 1 + Real.sin (x 1) ^ 2]
@[simp, grind =] theorem saddle2d_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddle2d x = !₂[-x 0 + (1 - Real.cos (x 1)), 2 * x 1 + Real.sin (x 1) ^ 2] := by rfl
/-- Linearization `ESaddle2d = diag(-1, 2)` of `saddle2d` at `0`. -/
def ESaddle2d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-1 : ℝ) • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
@[simp, grind =] theorem ESaddle2d_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ESaddle2d x = !₂[-x 0, 2 * x 1] := by
  refine ext_fin2 ?_ ?_ <;> simp [ESaddle2d, EuclideanSpace.single]
/-- Purely nonlinear bounded part `fnlSaddle2d x = (1 - cos x₁, sin² x₁)` of `saddle2d`. -/
def fnlSaddle2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - Real.cos (x 1), Real.sin (x 1) ^ 2]
@[simp, grind =] theorem fnlSaddle2d_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fnlSaddle2d x = !₂[1 - Real.cos (x 1), Real.sin (x 1) ^ 2] := by rfl

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Equilibrium, nonlinear decomposition, bound `‖fnlSaddle2d x‖ ≤ 3`, and Jacobian at `0`. -/
theorem saddle2d_linearization_and_bound :
    saddle2d 0 = 0 ∧ fnlSaddle2d 0 = 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), fnlSaddle2d y = saddle2d y - ESaddle2d y) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖fnlSaddle2d x‖ ≤ 3) ∧
      fderiv ℝ saddle2d 0 = ESaddle2d := by
  have hfnl_eq : ∀ y : R2, fnlSaddle2d y = saddle2d y - ESaddle2d y :=
    fun y ↦ by refine ext_fin2 ?_ ?_ <;> simp
  have hnorm : ∀ x : R2, ‖fnlSaddle2d x‖ ≤ 3 := fun x ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [fnlSaddle2d_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_le_sqrt (by
      nlinarith [Real.cos_le_one (x 1), Real.neg_one_le_cos (x 1),
        Real.sin_sq_le_one (x 1), sq_nonneg (Real.sin (x 1))])
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)
  have hd0 : HasFDerivAt (fun x : R2 ↦ 1 - Real.cos (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x))
      (0 : R2 →L[ℝ] ℝ) 0 := hasFDerivAt_congr ((hasFDerivAt_const (1 : ℝ) (0 : R2)).sub
    ((Real.hasDerivAt_cos 0).comp_hasFDerivAt 0 hp1)) (fun _ ↦ rfl) (by ext v; simp)
  have hd1 : HasFDerivAt (fun x : R2 ↦ Real.sin (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ 2)
      (0 : R2 →L[ℝ] ℝ) 0 := hasFDerivAt_congr (((Real.hasDerivAt_sin 0).comp_hasFDerivAt 0 hp1).pow
    2) (fun _ ↦ rfl) (by ext v; simp)
  have hd_fnl : HasFDerivAt fnlSaddle2d (0 : R2 →L[ℝ] R2) 0 := hasFDerivAt_congr
    ((hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
    (fun x ↦ by refine ext_fin2 ?_ ?_ <;> simp [EuclideanSpace.single]) (by ext v; simp)
  have hd_sad : HasFDerivAt saddle2d ESaddle2d 0 := hasFDerivAt_congr
    (ESaddle2d.hasFDerivAt.add hd_fnl) (fun y ↦ by rw [Pi.add_apply, hfnl_eq]; abel)
    (by ext v; simp)
  exact ⟨by refine ext_fin2 ?_ ?_ <;> simp, by refine ext_fin2 ?_ ?_ <;> simp,
    hfnl_eq, hnorm, hd_sad.fderiv⟩

/-- Global Lipschitz regularity `LipschitzWith 5 saddle2d` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_saddle2d : LipschitzWith 5 saddle2d := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hcos : |Real.cos (y 1) - Real.cos (x 1)| ≤ |x 1 - y 1| := by
    rw [abs_sub_comm (Real.cos (y 1))]
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 1) (y 1)
  have hsin : |Real.sin (x 1) - Real.sin (y 1)| ≤ |x 1 - y 1| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x 1) (y 1)
  have hd0 : |(saddle2d x - saddle2d y) 0| ≤ 2 * ‖x - y‖ := by
    rw [show (saddle2d x - saddle2d y) 0 = -(x 0 - y 0) + (Real.cos (y 1) - Real.cos (x 1)) by
      simp [saddle2d_apply]; ring]
    exact (abs_add_le _ _).trans (by linarith [abs_neg (x 0 - y 0), hc0, hcos.trans hc1])
  have hd1 : |(saddle2d x - saddle2d y) 1| ≤ 4 * ‖x - y‖ := by
    let sSum := Real.sin (x 1) + Real.sin (y 1); let sDiff := Real.sin (x 1) - Real.sin (y 1)
    have hsum_sin : |sSum| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (x 1), Real.abs_sin_le_one (y 1)])
    rw [show (saddle2d x - saddle2d y) 1 = 2 * (x 1 - y 1) + sSum * sDiff by
      simp [saddle2d_apply, sSum, sDiff]; ring]
    calc |2 * (x 1 - y 1) + sSum * sDiff|
        ≤ 2 * |x 1 - y 1| + |sSum| * |sDiff| := by
          have h := abs_add_le (2 * (x 1 - y 1)) (sSum * sDiff)
          rwa [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul] at h
      _ ≤ 2 * ‖x - y‖ + 2 * ‖x - y‖ := add_le_add (mul_le_mul_of_nonneg_left hc1 zero_le_two)
          (mul_le_mul hsum_sin (hsin.trans hc1) (abs_nonneg _) zero_le_two)
      _ = 4 * ‖x - y‖ := by ring
  rw [← Real.sqrt_sq (norm_nonneg (saddle2d x - saddle2d y)),
    ← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (norm_nonneg (x - y))),
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]; refine Real.sqrt_le_sqrt ?_
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hd0 2, pow_le_pow_left₀ (abs_nonneg _) hd1 2,
    sq_nonneg ‖x - y‖]

/-- Global two-sided flow `flowSaddle2d := globalFlow saddle2d lipschitzWith_saddle2d` on `ℝ²`. -/
def flowSaddle2d (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  globalFlow saddle2d lipschitzWith_saddle2d t x
@[simp, grind =] theorem flowSaddle2d_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flowSaddle2d t x = globalFlow saddle2d lipschitzWith_saddle2d t x := by rfl
theorem continuous_flowSaddle2d : Continuous (Function.uncurry flowSaddle2d) :=
  (ODE.continuous_globalSolution saddle2d lipschitzWith_saddle2d).congr fun ⟨_, _⟩ ↦ rfl

private lemma flowSaddle2d_zero (x : R2) : flowSaddle2d 0 x = x :=
  globalFlow_zero saddle2d lipschitzWith_saddle2d x
private lemma flowSaddle2d_add (s t : ℝ) (x : R2) :
    flowSaddle2d (s + t) x = flowSaddle2d s (flowSaddle2d t x) :=
  globalFlow_add saddle2d lipschitzWith_saddle2d s t x
private lemma hasDerivAt_flowSaddle2d (x : R2) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ flowSaddle2d r x) (saddle2d (flowSaddle2d t x)) t :=
  hasDerivAt_globalFlow saddle2d lipschitzWith_saddle2d x t
private lemma continuous_fnlSaddle2d : Continuous fnlSaddle2d :=
  (funext saddle2d_linearization_and_bound.2.2.1) ▸
    (lipschitzWith_saddle2d.continuous.sub ESaddle2d.continuous)
private lemma w1_eig_ESaddle2d : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ESaddle2d =
    (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by ext v; simp
private lemma w0_eig_ESaddle2d : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp ESaddle2d =
    (-1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by ext v; simp
private lemma abs_proj1_fnlSaddle2d_le (y : R2) :
    |EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (fnlSaddle2d y)| ≤ 1 := by
  have h : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (fnlSaddle2d y) = Real.sin (y 1) ^ 2 := by
    simp [fnlSaddle2d_apply]
  rw [h, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one (y 1)
private lemma abs_proj0_fnlSaddle2d_le (y : R2) :
    |EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (fnlSaddle2d y)| ≤ 2 := by
  have h : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (fnlSaddle2d y) = 1 - Real.cos (y 1) := by
    simp [fnlSaddle2d_apply]
  rw [h, abs_of_nonneg (by linarith [Real.cos_le_one (y 1)])]; linarith [Real.neg_one_le_cos (y 1)]
private lemma cont_proj1_orbit (x : R2) : Continuous (fun s : ℝ ↦
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (fnlSaddle2d (flowSaddle2d s x))) :=
  (EuclideanSpace.proj 1).continuous.comp (continuous_fnlSaddle2d.comp
    (continuous_globalFlow_apply saddle2d lipschitzWith_saddle2d x))
private lemma cont_proj0_orbit (x : R2) : Continuous (fun s : ℝ ↦
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (fnlSaddle2d (flowSaddle2d s x))) :=
  (EuclideanSpace.proj 0).continuous.comp (continuous_fnlSaddle2d.comp
    (continuous_globalFlow_apply saddle2d lipschitzWith_saddle2d x))

private lemma not_isKoopmanGenEigenfunction_of_hasDerivAt_ne {E : Type*} {φ : ℝ → E → E}
    {ξ : E → ℝ} {lam d : ℝ} {x : E} (hd : HasDerivAt (fun t : ℝ ↦ ξ (φ t x)) d 0)
    (hne : d ≠ lam * ξ x) : ¬ IsKoopmanGenEigenfunction φ ξ lam := fun hgen ↦
  hne (((hd.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (((isKoopmanGenEigenfunction_iff_forall.mp hgen) x).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))))

private lemma integrableOn_and_integral_exp_mul_Iic {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (c * s)) (Iic (0 : ℝ)) ∧
      ∫ s in Iic (0 : ℝ), Real.exp (c * s) = 1 / c := by
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (c * s)) (Iic (0 : ℝ)) :=
    (integrableOn_paperCharCoord (w := ContinuousLinearMap.id ℝ ℝ) (fnl := fun _ : ℝ ↦ (1 : ℝ))
      (φ := fun _ x ↦ x) (M := 1) (x := 0) hc continuousOn_const
      (fun _ _ ↦ by simp)).congr_fun (fun _ _ ↦ by simp) measurableSet_Iic
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) / c
  have hderiv : ∀ s ∈ Iic (0 : ℝ), HasDerivAt g (Real.exp (c * s)) s := fun s _ ↦ hasDerivAt_congr
    (((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c)
    (fun _ ↦ rfl) (by field_simp [hc.ne'])
  have htend : Tendsto g atBot (𝓝 0) := by
    have ht := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).div_const c
    rw [zero_div] at ht; exact ht.congr fun _ ↦ rfl
  have hval := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [g, mul_zero, Real.exp_zero, sub_zero] at hval; exact ⟨hint, hval⟩

private lemma paperCharCoord_and_trunc_ne_of_exp_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ} {fnl : E → E}
    {φ : ℝ → E → E} {C r : ℝ} {x : E} (hr : 0 < r) (hC : 0 ≤ C)
    (hw : w.comp E_lin = (2 : ℝ) • w) (hfnl : ∀ y, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t, HasDerivAt (fun u ↦ φ u x) (F (φ t x)) t)
    (hcont : Continuous (fun s ↦ w (fnl (φ s x))))
    (hbd : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ C * Real.exp (r * s))
    (hgap : 2 * (C / (2 + r)) < |w (fnl x)|) :
    deriv (fun t ↦ paperCharCoord w fnl φ 2 (φ t x)) 0 ≠ 2 * paperCharCoord w fnl φ 2 x ∧
      ¬ IsKoopmanGenEigenfunction φ (paperCharCoord w fnl φ 2) 2 ∧
      deriv (fun t ↦ paperTruncCharCoord w fnl φ 2 1 (φ t x)) 0 ≠
        2 * paperTruncCharCoord w fnl φ 2 1 x - Real.exp (-2 * 1) * w (fnl (φ (-1) x)) := by
  have hint := integrableOn_paperCharCoord (M := C) two_pos hcont.continuousOn fun s hs ↦
    (hbd s hs).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hs)))
  obtain ⟨hint_r, hval_r⟩ := integrableOn_and_integral_exp_mul_Iic (by linarith : (0 : ℝ) < 2 + r)
  have hfg : ∀ s ≤ (0 : ℝ), |Real.exp (2 * s) * w (fnl (φ s x))| ≤ C * Real.exp ((2 + r) * s) :=
    fun s hs ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hbd s hs) (Real.exp_pos _).le).trans_eq
        (by rw [← mul_left_comm, ← Real.exp_add, show 2 * s + r * s = (2 + r) * s by ring])
  have hIp : |∫ s in Iic (0 : ℝ), Real.exp (2 * s) * w (fnl (φ s x))| ≤ C / (2 + r) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hint_r.const_mul C)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hfg s hs
    · rw [integral_const_mul, hval_r]; ring
  have hIt : |∫ s in Icc (-1 : ℝ) 0, Real.exp (2 * s) * w (fnl (φ s x))| ≤ C / (2 + r) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hint_r.mono_set Icc_subset_Iic_self).const_mul C)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hfg s hs.2
    · exact (setIntegral_mono_set (hint_r.const_mul C)
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ (hs : _ ∈ Icc (-1 : ℝ) 0) ↦ hs.2)).trans_eq
        (by rw [integral_const_mul, hval_r]; ring)
  have hne_aux {J : ℝ} (hJ : |J| ≤ C / (2 + r)) : 2 * (w (fnl x) - 2 * J) ≠ 0 := by
    intro h0; rcases abs_cases (w (fnl x)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases J with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hd_p := hasDerivAt_paperCharCoord_orbit hw hfnl hφ0 hφ_add hφ_ode hint hcont
  have hd_t := hasDerivAt_paperTruncCharCoord_orbit (T := 1) zero_le_one hw hfnl hφ0 hφ_add hφ_ode
    hcont
  have hp_ne : 2 * paperCharCoord w fnl φ 2 x +
      2 * (w (fnl x) - 2 * ∫ s in Iic (0 : ℝ), Real.exp (2 * s) * w (fnl (φ s x))) ≠
      2 * paperCharCoord w fnl φ 2 x := fun h ↦ hne_aux hIp (add_eq_left.mp h)
  have ht_ne : 2 * paperTruncCharCoord w fnl φ 2 1 x -
      Real.exp (-2 * (1 : ℝ)) * w (fnl (φ (-1) x)) +
      2 * (w (fnl x) - 2 * ∫ s in Icc (-1 : ℝ) 0, Real.exp (2 * s) * w (fnl (φ s x))) ≠
      2 * paperTruncCharCoord w fnl φ 2 1 x - Real.exp (-2 * 1) * w (fnl (φ (-1) x)) :=
    fun h ↦ hne_aux hIt (add_eq_left.mp h)
  exact ⟨by rw [hd_p.deriv]; exact hp_ne, not_isKoopmanGenEigenfunction_of_hasDerivAt_ne hd_p hp_ne,
    by rw [hd_t.deriv]; exact ht_ne⟩

private lemma setIntegral_Ioi_pos_of_pos_zero {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ))) (hg_nn : ∀ t ≥ (0 : ℝ), 0 ≤ g t) (hg0 : 0 < g 0) :
    0 < ∫ t in Ioi (0 : ℝ), g t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2) (half_pos hg0)
  let r : ℝ := δ / 2; have hr_pos : 0 < r := half_pos hδ_pos
  have hlo : ∀ t ∈ Ioc (0 : ℝ) r, g 0 / 2 ≤ g t := fun t ht ↦ by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt (half_lt_self hδ_pos)
    linarith [(abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hδ hdist)).2]
  have hc_val : ∫ _ in Ioc (0 : ℝ) r, g 0 / 2 = r * (g 0 / 2) := by
    simp [Real.volume_real_Ioc, max_eq_left hr_pos.le]
  have h1 : r * (g 0 / 2) ≤ ∫ t in Ioc (0 : ℝ) r, g t := by
    rw [← hc_val]; exact setIntegral_mono_on (integrableOn_const (by simp))
      (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hlo
  have h2 : ∫ t in Ioc (0 : ℝ) r, g t ≤ ∫ t in Ioi (0 : ℝ), g t :=
    setIntegral_mono_set hg_int ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hg_nn t ht.le)
      (Filter.Eventually.of_forall fun _ (ht : _ ∈ Ioc (0 : ℝ) r) ↦ ht.1)
  exact (mul_pos hr_pos (half_pos hg0)).trans_le (h1.trans h2)

private lemma proj0_pi_div_six_pos_and_integral :
    let w : R2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let x : R2 := !₂[0, Real.pi / 6]
    0 < w (fnlSaddle2d x) ∧
      0 < ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * w (fnlSaddle2d (flowSaddle2d (-t) x)) := by
  intro w x
  have hw_pos : 0 < w (fnlSaddle2d x) := by
    have hval : w (fnlSaddle2d x) = 1 - Real.sqrt 3 / 2 := by
      simp [w, x, fnlSaddle2d_apply, Real.cos_pi_div_six]
    rw [hval]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-1 * t) * w (fnlSaddle2d (flowSaddle2d (-t) x))
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((cont_proj0_orbit x).comp continuous_neg)).congr fun _ ↦ rfl
  have hint_ioi : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrableOn_unstableCharCoord zero_lt_one
      ((cont_proj0_orbit x).comp continuous_neg).continuousOn
      fun t _ ↦ abs_proj0_fnlSaddle2d_le (flowSaddle2d (-t) x)).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Ioi
  have hg_nn : ∀ t ≥ (0 : ℝ), 0 ≤ g t := fun t _ ↦ by
    dsimp only [g]
    have hw_t : w (fnlSaddle2d (flowSaddle2d (-t) x)) = 1 - Real.cos (flowSaddle2d (-t) x 1) := by
      simp [w, fnlSaddle2d_apply]
    exact mul_nonneg (Real.exp_pos _).le
      (by rw [hw_t]; linarith [Real.cos_le_one (flowSaddle2d (-t) x 1)])
  have hg0 : 0 < g 0 := by
    dsimp only [g]; rw [mul_zero, neg_zero, Real.exp_zero, one_mul, flowSaddle2d_zero]; exact hw_pos
  exact ⟨hw_pos, setIntegral_Ioi_pos_of_pos_zero hg_cont hint_ioi hg_nn hg0⟩

/-- Complete intended-domain instantiation on the 2D nonlinear hyperbolic saddle `saddle2d`. -/
theorem saddle2d_pathIntegral_witness :
    let wPlus : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let wMinus : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let ξPlus := unstableCharCoord wPlus fnlSaddle2d flowSaddle2d 2
    let ξMinus := stableCharCoord wMinus fnlSaddle2d flowSaddle2d (-1)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsKoopmanGenEigenfunction flowSaddle2d ξPlus 2 ∧
      IsKoopmanGenEigenfunction flowSaddle2d ξMinus (-1) ∧
      TendstoUniformlyOn (fun T x ↦ unstableTruncCharCoord wPlus fnlSaddle2d flowSaddle2d 2 T x)
        ξPlus atTop Ω ∧
      TendstoUniformlyOn (fun T x ↦ stableTruncCharCoord wMinus fnlSaddle2d flowSaddle2d (-1) T x)
        ξMinus atTop Ω ∧
      ξPlus ≠ wPlus ∧ ξMinus ≠ wMinus := by
  intro wPlus wMinus ξPlus ξMinus Ω
  have hintP (x : R2) := integrableOn_unstableCharCoord two_pos (cont_proj1_orbit x).continuousOn
    fun s _ ↦ abs_proj1_fnlSaddle2d_le (flowSaddle2d s x)
  have hintM (x : R2) := integrableOn_stableCharCoord_Iic (by norm_num : (-1 : ℝ) < 0)
    (cont_proj0_orbit x).continuousOn fun s _ ↦ abs_proj0_fnlSaddle2d_le (flowSaddle2d s x)
  let p : R2 := !₂[0, Real.pi / 2]
  have hneP : ξPlus ≠ wPlus := fun heq ↦ by
    have hval := congrArg (fun f : R2 → ℝ ↦ f p) heq
    have hpos :
        0 < ∫ s in Ioi (0 : ℝ), Real.exp (-2 * s) * wPlus (fnlSaddle2d (flowSaddle2d s p)) :=
      setIntegral_Ioi_pos_of_pos_zero
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (cont_proj1_orbit p))
        (hintP p) (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (by
          have hw_s : wPlus (fnlSaddle2d (flowSaddle2d s p)) =
              Real.sin (flowSaddle2d s p 1) ^ 2 := by simp [wPlus]
          rw [hw_s]; exact sq_nonneg _))
        (by rw [mul_zero, Real.exp_zero, one_mul, flowSaddle2d_zero]; simp [wPlus, p])
    simp only [ξPlus, unstableCharCoord_apply] at hval; linarith
  have hneM : ξMinus ≠ wMinus := fun heq ↦ by
    have hval := congrArg (fun f : R2 → ℝ ↦ f (!₂[0, Real.pi / 6])) heq
    simp only [ξMinus, stableCharCoord_apply] at hval
    linarith [proj0_pi_div_six_pos_and_integral.2]
  exact ⟨isKoopmanGenEigenfunction_unstableCharCoord (φ := flowSaddle2d) w1_eig_ESaddle2d
      saddle2d_linearization_and_bound.2.2.1 flowSaddle2d_zero flowSaddle2d_add
      (fun t x ↦ hasDerivAt_flowSaddle2d x t) hintP,
    isKoopmanGenEigenfunction_stableCharCoord (φ := flowSaddle2d) w0_eig_ESaddle2d
      saddle2d_linearization_and_bound.2.2.1 flowSaddle2d_zero flowSaddle2d_add
      (fun t x ↦ hasDerivAt_flowSaddle2d x t) hintM cont_proj0_orbit,
    tendstoUniformlyOn_unstableTruncCharCoord (Ω := Ω) two_pos
      (fun x _ ↦ (cont_proj1_orbit x).continuousOn)
      (fun x _ s _ ↦ abs_proj1_fnlSaddle2d_le (flowSaddle2d s x)),
    tendstoUniformlyOn_stableTruncCharCoord (Ω := Ω) (by norm_num : (-1 : ℝ) < 0)
      (fun x _ ↦ (cont_proj0_orbit x).continuousOn)
      (fun x _ s _ ↦ abs_proj0_fnlSaddle2d_le (flowSaddle2d s x)), hneP, hneM⟩

private lemma flowSaddle2d_pi_div_six_bound :
    let x : R2 := !₂[0, Real.pi / 6]
    x ∈ Metric.closedBall (0 : R2) 1 ∧
      ∀ s ≤ (0 : ℝ), Real.sin (flowSaddle2d s x 1) ^ 2 ≤ (4 / 9 : ℝ) * Real.exp (4 * s) := by
  intro x
  have hx_mem : x ∈ Metric.closedBall (0 : R2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hx0 : x 0 = 0 := by simp [x]
    have hx1 : x 1 = Real.pi / 6 := by simp [x]
    rw [hx0, hx1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, Real.pi_le_four])
  let y : ℝ → ℝ := fun t ↦ flowSaddle2d t x 1
  have hy0 : y 0 = Real.pi / 6 := by simp [y, x]
  have hy_cont : Continuous y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_globalFlow_apply saddle2d lipschitzWith_saddle2d x)
  have hy_deriv (t : ℝ) : HasDerivAt y (2 * y t + Real.sin (y t) ^ 2) t :=
    hasDerivAt_congr ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_flowSaddle2d x t)) (fun _ ↦ rfl) (by simp [y])
  have hy_ne_zero (t₀ : ℝ) : y t₀ ≠ 0 := fun hy_t0 ↦ by
    let z₀ := flowSaddle2d t₀ x; let γ : ℝ → R2 := fun r ↦ !₂[z₀ 0 * Real.exp (-r), 0]
    have hγ_ode (r : ℝ) : HasDerivAt γ (saddle2d (γ r)) r := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ z₀ 0 * Real.exp (-s)) (-(z₀ 0 * Real.exp (-r))) r :=
        hasDerivAt_congr (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).const_mul (z₀ 0))
          (fun _ ↦ rfl) (by ring)
      refine hasDerivAt_congr (hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
        (fun _ ↦ by refine ext_fin2 ?_ ?_ <;> simp [γ, EuclideanSpace.single])
        (by refine ext_fin2 ?_ ?_ <;> simp [γ, EuclideanSpace.single])
    have hγ0 : γ 0 = z₀ := by
      refine ext_fin2 (by simp [γ]) ?_; have hz1 : z₀ 1 = 0 := hy_t0; simp [γ, hz1]
    have hsol := ODE.eq_globalSolution saddle2d lipschitzWith_saddle2d hγ_ode; rw [hγ0] at hsol
    have hback := congrArg (fun v : R2 ↦ v 1) (congrFun hsol (-t₀))
    change γ (-t₀) 1 = globalFlow saddle2d lipschitzWith_saddle2d (-t₀)
      (globalFlow saddle2d lipschitzWith_saddle2d t₀ x) 1 at hback
    rw [globalFlow_neg_apply saddle2d lipschitzWith_saddle2d t₀ x] at hback
    exact (by simp [x] : x 1 ≠ 0) (hback.symm.trans (by simp [γ]))
  have hy_pos (t : ℝ) : 0 < y t := by
    by_contra! hle; have hy0_pos : 0 < y 0 := by rw [hy0]; positivity
    obtain ⟨s, _, hs0⟩ :=
      intermediate_value_uIcc hy_cont.continuousOn (Icc_subset_uIcc ⟨hle, hy0_pos.le⟩)
    exact hy_ne_zero s hs0
  let g : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) * y t
  have hg_deriv (t : ℝ) : HasDerivAt g (Real.exp (-2 * t) * Real.sin (y t) ^ 2) t := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t :=
      hasDerivAt_congr ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2)))
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_congr (hexp.mul (hy_deriv t)) (fun _ ↦ rfl) (by ring)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt)
    fun t ↦ by rw [(hg_deriv t).deriv]; exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine ⟨hx_mem, fun s hs ↦ ?_⟩
  have hg_le : Real.exp (-2 * s) * y s ≤ 2 / 3 := by
    have h1 := hg_mono hs; simp only [g, mul_zero, Real.exp_zero, one_mul, hy0] at h1
    linarith [Real.pi_le_four]
  have hy_le : y s ≤ (2 / 3 : ℝ) * Real.exp (2 * s) := by
    have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (2 * s)).le
    have hlhs : Real.exp (2 * s) * (Real.exp (-2 * s) * y s) = y s := by
      rw [← mul_assoc, ← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hsin_le : |Real.sin (y s)| ≤ (2 / 3 : ℝ) * Real.exp (2 * s) := by
    have hlip : |Real.sin (y s)| ≤ |y s| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (y s) 0
    rw [abs_of_pos (hy_pos s)] at hlip; exact hlip.trans hy_le
  calc Real.sin (y s) ^ 2 = |Real.sin (y s)| ^ 2 := (sq_abs _).symm
    _ ≤ ((2 / 3 : ℝ) * Real.exp (2 * s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    _ = (4 / 9 : ℝ) * Real.exp (4 * s) := by
        rw [mul_pow, sq (Real.exp (2 * s)), ← Real.exp_add, show 2 * s + 2 * s = 4 * s by ring]
        norm_num

/-- Genuine-carrier counterexample on `saddle2d` inside `Metric.closedBall 0 1`
(`x = !₂[0, π / 6]`, `lam = 2 > 0`, `w = proj 1`). -/
theorem saddle2d_paperCharCoord_not_koopman_eigenfunction :
    let w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 6]
    let ξPaper := paperCharCoord w fnlSaddle2d flowSaddle2d 2
    let ξTrunc := paperTruncCharCoord w fnlSaddle2d flowSaddle2d 2 1
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      deriv (fun t : ℝ ↦ ξPaper (flowSaddle2d t x)) 0 ≠ 2 * ξPaper x ∧
      ¬ IsKoopmanGenEigenfunction flowSaddle2d ξPaper 2 ∧
      deriv (fun t : ℝ ↦ ξTrunc (flowSaddle2d t x)) 0 ≠
        2 * ξTrunc x - Real.exp (-2 * 1) * w (fnlSaddle2d (flowSaddle2d (-1) x)) := by
  intro w x ξPaper ξTrunc
  obtain ⟨hx_mem, hsin_sq_le⟩ := flowSaddle2d_pi_div_six_bound
  have hw_x : |w (fnlSaddle2d x)| = 1 / 4 := by
    have hx1 : x 1 = Real.pi / 6 := by simp [x]
    simp [w, hx1, Real.sin_pi_div_six]; norm_num
  exact ⟨hx_mem, paperCharCoord_and_trunc_ne_of_exp_bound (C := 4 / 9) (r := 4) (by norm_num)
    (by norm_num) w1_eig_ESaddle2d saddle2d_linearization_and_bound.2.2.1 (flowSaddle2d_zero x)
    (fun s t ↦ flowSaddle2d_add s t x) (hasDerivAt_flowSaddle2d x) (cont_proj1_orbit x)
    (fun s hs ↦ by
      have hw_s : w (fnlSaddle2d (flowSaddle2d s x)) = Real.sin (flowSaddle2d s x 1) ^ 2 := by
        simp [w, fnlSaddle2d_apply]
      rw [hw_s, abs_of_nonneg (sq_nonneg _)]; exact hsin_sq_le s hs)
    (by rw [hw_x]; norm_num)⟩

/-- Orbit-derivative identity for `+∫ s in Iic 0, exp (-lam * s) * w (fnl (φ s x))` along `φ`. -/
theorem hasDerivAt_stablePlusCoord_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ}
    {x : E} (hw : w.comp E_lin = lam • w) (hfnl : ∀ y : E, fnl y = F y - E_lin y)
    (hφ0 : φ 0 x = x) (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ paperCharCoord w fnl φ (-lam) (φ t x))
      (lam * paperCharCoord w fnl φ (-lam) x + 2 * w (fnl x)) 0 := by
  have hsum : (fun t : ℝ ↦ paperCharCoord w fnl φ (-lam) (φ t x)) =
      fun t : ℝ ↦ 2 * w (φ t x) - stableCharCoord w fnl φ lam (φ t x) := funext fun t ↦ by
    rw [paperCharCoord_apply, stableCharCoord_eq_Iic]; ring
  have hwE : w (E_lin x) = lam * w x := by simpa [smul_eq_mul] using DFunLike.congr_fun hw x
  have hwφ : HasDerivAt (fun t : ℝ ↦ 2 * w (φ t x)) (2 * (lam * w x + w (fnl x))) 0 :=
    hasDerivAt_congr ((w.hasFDerivAt.comp_hasDerivAt 0 (hφ_ode 0)).const_mul 2) (fun _ ↦ rfl)
      (by rw [hφ0, show F x = E_lin x + fnl x by rw [hfnl]; abel, map_add, hwE])
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * stableCharCoord w fnl φ lam x)
      (lam * stableCharCoord w fnl φ lam x) 0 :=
    hasDerivAt_congr (((Real.hasDerivAt_exp (lam * (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul lam)).mul_const (stableCharCoord w fnl φ lam x))
      (fun _ ↦ rfl) (by simp)
  have hst := hasDerivAt_congr hexp
    (fun t ↦ (stableCharCoord_koopman_orbit hw hfnl hφ0 hφ_add hφ_ode hint hcont t).symm) rfl
  refine hasDerivAt_congr (hwφ.sub hst) (fun t ↦ (congrFun hsum t).symm) ?_
  rw [paperCharCoord_apply, stableCharCoord_eq_Iic]; ring

/-- Genuine-carrier sign counterexample on `saddle2d` inside `Metric.closedBall 0 1`
(`x = !₂[0, π / 6]`, `lam = -1 < 0`, `w = proj 0`) for `+∫_{-∞}^0` vs `stableCharCoord`. -/
theorem saddle2d_stable_remark_sign_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 6]
    let ξPlusSign := paperCharCoord w fnlSaddle2d flowSaddle2d (-(-1))
    let ξStable := stableCharCoord w fnlSaddle2d flowSaddle2d (-1)
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ ξPlusSign x ≠ ξStable x ∧
      deriv (fun t : ℝ ↦ ξPlusSign (flowSaddle2d t x)) 0 ≠ (-1) * ξPlusSign x ∧
      ¬ IsKoopmanGenEigenfunction flowSaddle2d ξPlusSign (-1) ∧
      IsKoopmanGenEigenfunction flowSaddle2d ξStable (-1) := by
  intro w x ξPlusSign ξStable
  obtain ⟨hx_mem, _⟩ := flowSaddle2d_pi_div_six_bound
  obtain ⟨hw_pos, hI_pos⟩ := proj0_pi_div_six_pos_and_integral
  have hint := integrableOn_stableCharCoord_Iic (by norm_num : (-1 : ℝ) < 0)
    (cont_proj0_orbit x).continuousOn fun s _ ↦ abs_proj0_fnlSaddle2d_le (flowSaddle2d s x)
  have hsum : ξPlusSign x + ξStable x = 2 * w x := by
    simp only [ξPlusSign, ξStable, paperCharCoord_apply, stableCharCoord_eq_Iic]; ring
  have hd_plus := hasDerivAt_stablePlusCoord_orbit (φ := flowSaddle2d) w0_eig_ESaddle2d
    saddle2d_linearization_and_bound.2.2.1 (flowSaddle2d_zero x)
    (fun s t ↦ flowSaddle2d_add s t x) (hasDerivAt_flowSaddle2d x) hint (cont_proj0_orbit x)
  refine ⟨hx_mem,
    by linarith [hsum, stableCharCoord_apply w fnlSaddle2d flowSaddle2d (-1) x, hI_pos], ?_,
    not_isKoopmanGenEigenfunction_of_hasDerivAt_ne hd_plus (by linarith),
    saddle2d_pathIntegral_witness.2.1⟩
  change deriv (fun t : ℝ ↦ paperCharCoord w fnlSaddle2d flowSaddle2d (-(-1))
    (flowSaddle2d t x)) 0 ≠ (-1) * paperCharCoord w fnlSaddle2d flowSaddle2d (-(-1)) x
  rw [hd_plus.deriv]; linarith
end Saddle2dWitnessAndCounterexamples

/-! ### 4. Flow-Invariant Compact-Domain Counterexample and Coupled Saddle Cross-Kernel -/

section InvariantCompactAndCoupledCross
/-- Compact interval `compactCubicDomain = [-1 / 2, 1 / 2]` invariant under `flowCubicInv`. -/
def compactCubicDomain : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
/-- Smooth cubic vector field `cubicInvVec x = 2 x - 8 x³` tangent to `±1 / 2`. -/
def cubicInvVec (x : ℝ) : ℝ := 2 * x - 8 * x ^ 3
@[simp, grind =] theorem cubicInvVec_apply (x : ℝ) : cubicInvVec x = 2 * x - 8 * x ^ 3 := by rfl
/-- Nonlinear cubic remainder `fnlCubicInv x = -8 x³` of `cubicInvVec` (`E_lin = 2 • id`). -/
def fnlCubicInv (x : ℝ) : ℝ := -8 * x ^ 3
@[simp, grind =] theorem fnlCubicInv_apply (x : ℝ) : fnlCubicInv x = -8 * x ^ 3 := by rfl
/-- Explicit global smooth Bernoulli flow of `cubicInvVec` on `compactCubicDomain`. -/
def flowCubicInv (s x : ℝ) : ℝ :=
  x * Real.exp (2 * s) / Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s))
@[simp, grind =] theorem flowCubicInv_apply (s x : ℝ) : flowCubicInv s x =
    x * Real.exp (2 * s) / Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s)) := by rfl

private lemma cubicRadicand_pos (s : ℝ) {x : ℝ} (hx : x ∈ compactCubicDomain) :
    0 < 1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s) := by
  have h1x : 0 ≤ 1 - 4 * x ^ 2 := by nlinarith [hx.1, hx.2]
  have hm : 0 < min 1 (Real.exp (4 * s)) := lt_min zero_lt_one (Real.exp_pos _)
  nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left 1 (Real.exp (4 * s)))) h1x,
    mul_nonneg (sub_nonneg.mpr (min_le_right 1 (Real.exp (4 * s)))) (sq_nonneg x)]
private lemma flowCubicInv_sq (s : ℝ) {x : ℝ} (hx : x ∈ compactCubicDomain) :
    flowCubicInv s x ^ 2 =
      x ^ 2 * Real.exp (4 * s) / (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s)) := by
  rw [flowCubicInv_apply, div_pow, mul_pow, Real.sq_sqrt (cubicRadicand_pos s hx).le,
    sq (Real.exp (2 * s)), ← Real.exp_add, show 2 * s + 2 * s = 4 * s by ring]

/-- Two-sided compact invariance, group property, and ODE identity of `flowCubicInv` on
`compactCubicDomain = [-1 / 2, 1 / 2]`. -/
theorem flowCubicInv_compact_invariant_flow :
    IsCompact compactCubicDomain ∧
      (∀ s : ℝ, ∀ x ∈ compactCubicDomain, flowCubicInv s x ∈ compactCubicDomain) ∧
      (∀ x ∈ compactCubicDomain, flowCubicInv 0 x = x) ∧
      (∀ s t : ℝ, ∀ x ∈ compactCubicDomain,
        flowCubicInv (s + t) x = flowCubicInv s (flowCubicInv t x)) ∧
      (∀ t : ℝ, ∀ x ∈ compactCubicDomain,
        HasDerivAt (fun r : ℝ ↦ flowCubicInv r x) (cubicInvVec (flowCubicInv t x)) t) := by
  have hinv : ∀ s : ℝ, ∀ x ∈ compactCubicDomain, flowCubicInv s x ∈ compactCubicDomain :=
    fun s x hx ↦ by
      have h4 : 4 * flowCubicInv s x ^ 2 ≤ 1 := by
        rw [flowCubicInv_sq s hx, mul_div_assoc', div_le_one (cubicRadicand_pos s hx)]
        nlinarith [hx.1, hx.2]
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨isCompact_Icc, hinv, fun x _ ↦ by
    rw [flowCubicInv_apply, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, sub_add_cancel,
      Real.sqrt_one, div_one], fun s t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · let y := flowCubicInv t x
    have hDt := cubicRadicand_pos t hx; have hDst := cubicRadicand_pos (s + t) hx
    have hrad : 1 - 4 * y ^ 2 + 4 * y ^ 2 * Real.exp (4 * s) =
        (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * (s + t))) /
          (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * t)) := by
      dsimp only [y]; rw [flowCubicInv_sq t hx, show 4 * (s + t) = 4 * t + 4 * s by ring,
        Real.exp_add]; field_simp [hDt.ne']; ring
    change flowCubicInv (s + t) x = flowCubicInv s y
    rw [flowCubicInv_apply s y, hrad, Real.sqrt_div hDst.le]
    dsimp only [y]; rw [flowCubicInv_apply, flowCubicInv_apply,
      show 2 * (s + t) = 2 * t + 2 * s by ring, Real.exp_add]
    set st := Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * t))
    set sst := Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * (s + t)))
    have hst : st ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
    have hsst : sst ≠ 0 := (Real.sqrt_pos.mpr hDst).ne'
    field_simp [hst, hsst]
  · have hDt := cubicRadicand_pos t hx
    have hu : HasDerivAt (fun r : ℝ ↦ x * Real.exp (2 * r)) (2 * x * Real.exp (2 * t)) t :=
      hasDerivAt_congr (((Real.hasDerivAt_exp (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).const_mul x) (fun _ ↦ rfl) (by ring)
    have hv : HasDerivAt (fun r : ℝ ↦ 1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * r))
        (16 * x ^ 2 * Real.exp (4 * t)) t :=
      hasDerivAt_congr ((hasDerivAt_const t (1 - 4 * x ^ 2)).add
        (((Real.hasDerivAt_exp (4 * t)).comp t
          ((hasDerivAt_id t).const_mul 4)).const_mul (4 * x ^ 2))) (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_congr (hu.div (hv.sqrt hDt.ne') (Real.sqrt_pos.mpr hDt).ne') (fun _ ↦ rfl) ?_
    rw [cubicInvVec_apply, flowCubicInv_apply]
    set sv := Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * t))
    have hsv : sv ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
    have he4 : Real.exp (t * 4) = Real.exp (2 * t) ^ 2 := by
      rw [sq, ← Real.exp_add, show 2 * t + 2 * t = t * 4 by ring]
    field_simp [hsv]
    linear_combination -16 * x ^ 3 * he4

/-- Refutation of `paperCharCoord` and `paperTruncCharCoord` (`T = 1`) on the two-sided
flow-invariant compact domain `compactCubicDomain = [-1 / 2, 1 / 2]` at `x = 1 / 4`. -/
theorem compactCubicDomain_paperCharCoord_counterexample :
    let w : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let x : ℝ := 1 / 4
    let ξPaper := paperCharCoord w fnlCubicInv flowCubicInv 2
    let ξTrunc := paperTruncCharCoord w fnlCubicInv flowCubicInv 2 1
    IsCompact compactCubicDomain ∧ x ∈ compactCubicDomain ∧
      (∀ s : ℝ, ∀ y ∈ compactCubicDomain, flowCubicInv s y ∈ compactCubicDomain) ∧
      deriv (fun t : ℝ ↦ ξPaper (flowCubicInv t x)) 0 ≠ 2 * ξPaper x ∧
      ¬ IsKoopmanGenEigenfunction flowCubicInv ξPaper 2 ∧
      deriv (fun t : ℝ ↦ ξTrunc (flowCubicInv t x)) 0 ≠
        2 * ξTrunc x - Real.exp (-2 * 1) * w (fnlCubicInv (flowCubicInv (-1) x)) := by
  intro w x ξPaper ξTrunc
  obtain ⟨hcomp, hinv, h0, hadd, hode⟩ := flowCubicInv_compact_invariant_flow
  have hx : x ∈ compactCubicDomain := ⟨by norm_num [x], by norm_num [x]⟩
  have hcont : Continuous (fun s : ℝ ↦ w (fnlCubicInv (flowCubicInv s x))) := by
    have hrad : Continuous (fun s : ℝ ↦ 1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s)) :=
      continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))
    have hφc : Continuous (fun s : ℝ ↦ flowCubicInv s x) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
        hrad.sqrt fun s ↦ (Real.sqrt_pos.mpr (cubicRadicand_pos s hx)).ne'
    exact w.continuous.comp ((continuous_const.mul (hφc.pow 3)).congr fun _ ↦ rfl)
  have hfnl_bd (s : ℝ) :
      |w (fnlCubicInv (flowCubicInv s x))| ≤ (8 / 27 : ℝ) * Real.exp (6 * s) := by
    have hrad_ge : (3 / 4 : ℝ) ^ 2 ≤ 1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s) := by
      have he : 0 ≤ Real.exp (4 * s) := (Real.exp_pos _).le; norm_num [x]; linarith
    have hsq_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - 4 * x ^ 2 + 4 * x ^ 2 * Real.exp (4 * s)) := by
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] using Real.sqrt_le_sqrt hrad_ge
    have hφ_nn : 0 ≤ flowCubicInv s x := div_nonneg
      (mul_nonneg (by norm_num [x]) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    have hφ_le : flowCubicInv s x ≤ (1 / 3 : ℝ) * Real.exp (2 * s) := by
      rw [flowCubicInv_apply, div_le_iff₀ (Real.sqrt_pos.mpr (cubicRadicand_pos s hx))]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (Real.exp_pos (2 * s)).le)
      dsimp only [x] at hmul ⊢; linarith
    calc |w (fnlCubicInv (flowCubicInv s x))|
        = 8 * flowCubicInv s x ^ 3 := by
          simp only [w, ContinuousLinearMap.id_apply, fnlCubicInv_apply, neg_mul, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow, abs_of_nonneg hφ_nn]
      _ ≤ 8 * ((1 / 3 : ℝ) * Real.exp (2 * s)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ_nn hφ_le 3) (by norm_num)
      _ = (8 / 27 : ℝ) * Real.exp (6 * s) := by
          rw [mul_pow, pow_three (Real.exp (2 * s)), ← Real.exp_add, ← Real.exp_add,
            show 2 * s + (2 * s + 2 * s) = 6 * s by ring]; ring
  have hw_x : |w (fnlCubicInv x)| = 1 / 8 := by norm_num [w, x, fnlCubicInv_apply]
  exact ⟨hcomp, hx, hinv, paperCharCoord_and_trunc_ne_of_exp_bound (C := 8 / 27) (r := 6)
    (by norm_num) (by norm_num) (E_lin := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp [w]) (fun y ↦ by simp [cubicInvVec_apply, fnlCubicInv_apply]) (h0 x hx)
    (fun s t ↦ hadd s t x hx) (fun t ↦ hode t x hx) hcont (fun s _ ↦ hfnl_bd s)
    (by rw [hw_x]; norm_num)⟩

/-- Coupled 2D linear hyperbolic saddle `saddleLin x = (x₀, -x₁)` with `λ_+ = 1`, `λ_- = -1`. -/
def saddleLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
@[simp, grind =] theorem saddleLin_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddleLin x = !₂[x 0, -x 1] := by
  refine ext_fin2 ?_ ?_ <;> simp [saddleLin, EuclideanSpace.single]
/-- Exact two-sided flow `flowSaddleLin t x = (e^t x₀, e^{-t} x₁)` of `saddleLin`. -/
def flowSaddleLin (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp t * x 0, Real.exp (-t) * x 1]
@[simp, grind =] theorem flowSaddleLin_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flowSaddleLin t x = !₂[Real.exp t * x 0, Real.exp (-t) * x 1] := by rfl

/-- Coupled hyperbolic-saddle counterexample to `crossCharKernel`: for `saddleLin`, the genuine
unstable and stable characteristic coordinates `ξ_+` (`λ_+ = 1 > 0`) and `ξ_-` (`λ_- = -1 < 0`)
equal `x₀` and `x₁`, and on `Ω = Metric.closedBall 0 1`, `K_cross(x, y) = ξ_+(x) ξ_-(y)` fails both
symmetry (`K_cross(e₀, e₁) = 1 ≠ 0 = K_cross(e₁, e₀)`) and `Matrix.PosSemidef`
(`K_cross((1/2, -1/2), (1/2, -1/2)) = -1/4 < 0`). -/
theorem saddleLin_coupled_crossCharKernel_counterexample :
    let ξPlus := unstableCharCoord (EuclideanSpace.proj 0) 0 flowSaddleLin 1
    let ξMinus := stableCharCoord (EuclideanSpace.proj 1) 0 flowSaddleLin (-1)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let K_cross : Ω → Ω → ℝ := crossCharKernel (fun z : Ω ↦ ξPlus z.1) (fun z : Ω ↦ ξMinus z.1)
    (∀ x : EuclideanSpace ℝ (Fin 2), flowSaddleLin 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        flowSaddleLin (s + t) x = flowSaddleLin s (flowSaddleLin t x)) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        HasDerivAt (fun r : ℝ ↦ flowSaddleLin r x) (saddleLin (flowSaddleLin t x)) t) ∧
      ξPlus = (fun x ↦ x 0) ∧ ξMinus = (fun x ↦ x 1) ∧
      IsKoopmanGenEigenfunction flowSaddleLin ξPlus 1 ∧
      IsKoopmanGenEigenfunction flowSaddleLin ξMinus (-1) ∧
      (∃ e₀ e₁ : Ω, e₀.1 = !₂[1, 0] ∧ e₁.1 = !₂[0, 1] ∧
        K_cross e₀ e₁ = 1 ∧ K_cross e₁ e₀ = 0 ∧ K_cross e₀ e₁ ≠ K_cross e₁ e₀) ∧
      ¬ (∀ x y : Ω, K_cross x y = K_cross y x) ∧
      (∃ q : Ω, q.1 = !₂[1 / 2, -1 / 2] ∧ K_cross q q = -1 / 4) ∧ ¬ Matrix.PosSemidef K_cross := by
  intro ξPlus ξMinus Ω K_cross
  have h0 : ∀ x : R2, flowSaddleLin 0 x = x := fun _ ↦ by refine ext_fin2 ?_ ?_ <;> simp
  have hadd : ∀ s t : ℝ, ∀ x : R2,
      flowSaddleLin (s + t) x = flowSaddleLin s (flowSaddleLin t x) := fun _ _ _ ↦ by
    refine ext_fin2 ?_ ?_ <;> simp [Real.exp_add] <;> ring
  have hode : ∀ t : ℝ, ∀ x : R2,
      HasDerivAt (fun r : ℝ ↦ flowSaddleLin r x) (saddleLin (flowSaddleLin t x)) t := fun t x ↦ by
    have hd0 := ((Real.hasDerivAt_exp t).mul_const (x 0)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hd1 := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (x 1)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    refine hasDerivAt_congr (hd0.add hd1)
      (fun _ ↦ by refine ext_fin2 ?_ ?_ <;> simp [EuclideanSpace.single])
      (by refine ext_fin2 ?_ ?_ <;> simp [EuclideanSpace.single])
  have hP : ξPlus = fun x ↦ x 0 := by ext x; simp [ξPlus]
  have hM : ξMinus = fun x ↦ x 1 := by ext x; simp [ξMinus]
  have hmem (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1) : (!₂[a, b] : R2) ∈ Ω := by
    let v : R2 := !₂[a, b]
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg v),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← Real.sqrt_one]
    have hv0 : v 0 = a := by simp [v]
    have hv1 : v 1 = b := by simp [v]
    rw [hv0, hv1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; exact Real.sqrt_le_sqrt hab
  let e₀ : Ω := ⟨!₂[1, 0], hmem 1 0 (by norm_num)⟩
  let e₁ : Ω := ⟨!₂[0, 1], hmem 0 1 (by norm_num)⟩
  let q : Ω := ⟨!₂[1 / 2, -1 / 2], hmem (1 / 2) (-1 / 2) (by norm_num)⟩
  have h01 : K_cross e₀ e₁ = 1 := by simp [K_cross, hP, hM, e₀, e₁]
  have h10 : K_cross e₁ e₀ = 0 := by simp [K_cross, hP, hM, e₀, e₁]
  have hqq : K_cross q q = -1 / 4 := by simp [K_cross, hP, hM, q]; norm_num
  refine ⟨h0, hadd, hode, hP, hM,
    isKoopmanGenEigenfunction_unstableCharCoord (F := saddleLin) (E_lin := saddleLin)
      (by ext v; simp) (fun _ ↦ by simp) h0 hadd hode (fun _ ↦ by simp),
    isKoopmanGenEigenfunction_stableCharCoord (F := saddleLin) (E_lin := saddleLin)
      (by ext v; simp) (fun _ ↦ by simp) h0 hadd hode (fun _ ↦ by simp)
      (fun _ ↦ continuous_const),
    ⟨e₀, e₁, rfl, rfl, h01, h10, by linarith⟩,
    fun hsym ↦ by linarith [hsym e₀ e₁],
    ⟨q, rfl, hqq⟩, fun hpsd ↦ ?_⟩
  have h1 := (TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mp hpsd).2 (![q] : Fin 1 → Ω) ![1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, star_trivial, one_mul, mul_one, hqq] at h1
  linarith
end InvariantCompactAndCoupledCross
end Papers.arxiv_2603_06872
