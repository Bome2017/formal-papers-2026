/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping
   Zhang, "Generalized Transferable Neural Networks for Steady-State Partial Differential
   Equations", arXiv:2604.03020v1, https://arxiv.org/abs/2604.03020v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2604_03020.Defs
public import Papers.arxiv_2604_03020.Domains
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Steady-State PDEs, Picard Schemes, and Source Discrepancies

This module defines coordinate directional derivatives and Euclidean divergence on
`EuclideanSpace ℝ (Fin d)` alongside Mathlib's canonical Laplacian `Δ` and gradient `∇`, verifies
every analytical benchmark PDE and `IsSteadyPDESol` boundary-value problem in Section 4 of
`arXiv:2604.03020` on the domains of `Domains.lean`, proves Picard fixed-point equivalences, and
establishes concrete counterexamples and sharp repairs for the compiled-source discrepancies.

## Source correspondence

`GTransNet.tex` (`arXiv:2604.03020v1`, Sections 2 and 4):
- Section 4.1 `(S1)`–`(S3)` and Picard linearization: `uS1`, `fS1`, `poissonS1_eq`,
  `isSteadyPDESol_S1`, `uS2`, `fS2`, `poissonS2_eq`, `isSteadyPDESol_S2`, `uNS`, `vNS`, `pNS`,
  `velNS`, `divEuclid_velNS_eq`, `navierStokesS3_momentumX`, `navierStokesS3_momentumY`,
  `isSteadyPDESol_navierStokesS3_momentumX`, `isSteadyPDESol_navierStokesS3_momentumY`,
  `nsPicardMomentumX_fixed_point`, `nsPicardMomentumY_fixed_point`.
- Section 4.2.1 Cases 1–3: `uPoisson1`, `fPoisson1`, `poissonCase1_eq`,
  `isSteadyPDESol_poissonCase1`, `uPoisson2`, `fPoisson2`, `poissonCase2_eq`,
  `isSteadyPDESol_poissonCase2`, `uPoisson3`, `fPoisson3`, `poissonCase3_eq`,
  `isSteadyPDESol_poissonCase3`.
- Section 4.2.2 Helmholtz `\eqref{eq:Helmholtz}`: `helmholtzWaveNumber`, `uHelmholtz`,
  `helmholtz_eq`, `isSteadyPDESol_helmholtz`.
- Section 4.2.3 Multiscale elliptic `\eqref{eq:multiscale}`: `coeffA`, `uMultiscale`,
  `coeffA_pos`, `multiscale_eq`, `isSteadyPDESol_multiscale`.
- Section 4.2.4 Steady-state Allen-Cahn `\eqref{eq:allen_cahn}` and stabilized Picard scheme:
  `uAllenCahn`, `fAllenCahn`, `allenCahn_eq`, `isSteadyPDESol_allenCahn`,
  `allenCahn_picard_fixed_point`.

## Formalization notes

1. **Un-rooted penalty weights in `\eqref{eq:ls}`**: Squaring
   `[λ₁ F_pde; λ₂ F_bdy] α - [λ₁ f; λ₂ g]` produces weights `λ₁², λ₂²` rather than `λ₁, λ₂` in
   `\eqref{eq:optim_SN-o}` when `λ_i ≠ 1`; see `residualLoss_vs_unrooted_ls_counterexample`
   (sharp weights use `√λ₁, √λ₂`).
2. **Missing `τ ≥ 0` hypothesis in `thm:uniform_neuron`**: For `τ = -1 < 0`, `y = 0` satisfies
   `‖y‖ ≤ 1 - τ`, yet `D_M(0) = 0 ≠ -1 = τ` for every `M ≥ 1` and parameter realization; see
   `neuronDensity_neg_threshold_counterexample`.
3. **Non-solenoidal velocity field in `(S3)`**: `div(u, v) = (1 - π) e^x sin(π y)` does not
   vanish at `(0.5, 0.5) ∈ Ω₁`; scaling `u` by `π` (`uNSRepaired`, `velNSRepaired`) restores
   `div(u, v) = 0`; see `not_divEuclid_velNS_zero` and `divEuclid_velNS_repaired`.
-/

public section

namespace Papers.arxiv_2604_03020

noncomputable section

open scoped InnerProductSpace Laplacian Gradient

/-! ### Coordinate Directional Derivatives, Divergence, and Euclidean Laplacian -/

section DifferentialOperators

/-- Coordinate directional derivative `∂u/∂xᵢ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def coordDeriv {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

@[simp] lemma coordDeriv_apply {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

/-- Euclidean divergence `∇ · F = ∑ i, ∂Fᵢ/∂xᵢ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def divEuclid {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, coordDeriv i (fun y ↦ F y i) x

@[simp] lemma divEuclid_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divEuclid F x = ∑ i : Fin d, coordDeriv i (fun y ↦ F y i) x := rfl

/-- On `EuclideanSpace ℝ (Fin d)`, Mathlib's canonical Laplacian `Δ u x` equals the sum of
second coordinate directional derivatives `∑ i, coordDeriv i (coordDeriv i u) x`. -/
theorem laplacian_euclideanSpace_eq_sum_coordDeriv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    Δ u x = ∑ i : Fin d, coordDeriv i (coordDeriv i u) x := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coordDeriv_apply, EuclideanSpace.basisFun_apply]
  rfl

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

private lemma contDiff_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fun x ↦ c * f x) :=
  ContDiff.mul contDiff_const hf

private lemma differentiable_fderiv_of_contDiff {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

private lemma hasDerivAt_congr_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) (hd : f' = g') :
    HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  subst heq; subst hd; exact hf

private lemma coordDeriv_eq_of_hasDerivAt {d : ℕ} {i : Fin d}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hg : DifferentiableAt ℝ g x)
    (hslice : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1)) c 0) :
    coordDeriv i g x = c := by
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single i 1
  have hφ0 : φ 0 = x := by simp [φ]
  have hφ : HasDerivAt φ (EuclideanSpace.single i 1) 0 := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add x
  have hg0 : DifferentiableAt ℝ g (φ 0) := by rwa [hφ0]
  have hcomp : HasDerivAt (g ∘ φ) (fderiv ℝ g (φ 0) (EuclideanSpace.single i 1)) 0 :=
    hg0.hasFDerivAt.comp_hasDerivAt 0 hφ
  rw [hφ0] at hcomp
  exact hcomp.unique hslice

private lemma second_coordDeriv_eq_of_hasDerivAt {d : ℕ} {i : Fin d}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (u₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hu : ContDiff ℝ 2 u)
    (h1 : ∀ y, HasDerivAt (fun t : ℝ ↦ u (y + t • EuclideanSpace.single i 1)) (u₁ y) 0)
    (h2 : HasDerivAt (fun t : ℝ ↦ u₁ (x + t • EuclideanSpace.single i 1)) c 0) :
    coordDeriv i (coordDeriv i u) x = c := by
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu₁ : coordDeriv i u = u₁ := funext fun y ↦ coordDeriv_eq_of_hasDerivAt (hdu y) (h1 y)
  have hdu₁ : Differentiable ℝ (coordDeriv i u) :=
    (differentiable_fderiv_of_contDiff hu).clm_apply (differentiable_const _)
  rw [hu₁] at hdu₁ ⊢
  exact coordDeriv_eq_of_hasDerivAt (hdu₁ x) h2

private lemma hasDerivAt_sin_mul_at_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * (b + t))) (a * Real.cos (a * b)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * (b + t)) a 0 :=
    hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add b).const_mul a) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_congr_fun ((Real.hasDerivAt_sin (a * (b + 0))).comp 0 h1)
    (fun _ ↦ rfl) (by simp; ring)

private lemma hasDerivAt_cos_mul_at_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * (b + t))) (-a * Real.sin (a * b)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * (b + t)) a 0 :=
    hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add b).const_mul a) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_congr_fun ((Real.hasDerivAt_cos (a * (b + 0))).comp 0 h1)
    (fun _ ↦ rfl) (by simp; ring)

private lemma hasDerivAt_exp_add_at_zero (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (b + t)) (Real.exp b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ b + t) 1 0 :=
    hasDerivAt_congr_fun ((hasDerivAt_id (0 : ℝ)).const_add b) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_congr_fun ((Real.hasDerivAt_exp (b + 0)).comp 0 h1) (fun _ ↦ rfl) (by simp)

private lemma hasDerivAt_exp_sub_at_zero (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (b - t)) (-Real.exp b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) 0 :=
    hasDerivAt_congr_fun ((hasDerivAt_id (0 : ℝ)).const_sub b) (fun t ↦ by simp) (by ring)
  exact hasDerivAt_congr_fun ((Real.hasDerivAt_exp (b - 0)).comp 0 h1) (fun _ ↦ rfl) (by simp)

end DifferentialOperators

/-! ### Smooth Benchmark PDEs (`(S1)`, `(S2)`, `(S3)`) and Picard Linearization -/

section SmoothBenchmarks

open Real

/-- Exact solution `u(x) = sin(2π x₀) sin(2π x₁) + e^{-x₀ - x₁}` for `(S1)`. -/
def uS1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sin (2 * π * x 0) * sin (2 * π * x 1) + exp (-x 0 - x 1)

/-- Source term `f(x) = 8π² sin(2π x₀) sin(2π x₁) - 2 e^{-x₀ - x₁}` for `(S1)`. -/
def fS1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  8 * π ^ 2 * sin (2 * π * x 0) * sin (2 * π * x 1) - 2 * exp (-x 0 - x 1)

private lemma contDiff_uS1 : ContDiff ℝ 2 uS1 :=
  ContDiff.add
    (ContDiff.mul
      (Real.contDiff_sin.comp (contDiff_const_mul (2 * π) (contDiff_coord 0)))
      (Real.contDiff_sin.comp (contDiff_const_mul (2 * π) (contDiff_coord 1))))
    (Real.contDiff_exp.comp (ContDiff.sub (ContDiff.neg (contDiff_coord 0)) (contDiff_coord 1)))

/-- Verification that `uS1` satisfies `-Δ uS1 = fS1` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem poissonS1_eq (x : EuclideanSpace ℝ (Fin 2)) : -Δ uS1 x = fS1 x := by
  have hxx : coordDeriv 0 (coordDeriv 0 uS1) x =
      -4 * π ^ 2 * sin (2 * π * x 0) * sin (2 * π * x 1) + exp (-x 0 - x 1) := by
    refine second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ 2 * π * cos (2 * π * y 0) * sin (2 * π * y 1) - exp (-y 0 - y 1))
      contDiff_uS1 (fun y ↦ ?_) ?_
    · exact hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero (2 * π) (y 0)).mul_const (sin (2 * π * y 1))).add
          (hasDerivAt_exp_sub_at_zero (-y 0 - y 1)))
        (fun t ↦ by simp [uS1, PiLp.add_apply, PiLp.smul_apply]; ring_nf) (by ring)
    · exact hasDerivAt_congr_fun
        ((((hasDerivAt_cos_mul_at_zero (2 * π) (x 0)).const_mul (2 * π)).mul_const
          (sin (2 * π * x 1))).sub (hasDerivAt_exp_sub_at_zero (-x 0 - x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]; ring_nf) (by ring)
  have hyy : coordDeriv 1 (coordDeriv 1 uS1) x =
      -4 * π ^ 2 * sin (2 * π * x 0) * sin (2 * π * x 1) + exp (-x 0 - x 1) := by
    refine second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ 2 * π * sin (2 * π * y 0) * cos (2 * π * y 1) - exp (-y 0 - y 1))
      contDiff_uS1 (fun y ↦ ?_) ?_
    · exact hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero (2 * π) (y 1)).const_mul (sin (2 * π * y 0))).add
          (hasDerivAt_exp_sub_at_zero (-y 0 - y 1)))
        (fun t ↦ by simp [uS1, PiLp.add_apply, PiLp.smul_apply]; ring_nf) (by ring)
    · exact hasDerivAt_congr_fun
        (((hasDerivAt_cos_mul_at_zero (2 * π) (x 1)).const_mul (2 * π * sin (2 * π * x 0))).sub
          (hasDerivAt_exp_sub_at_zero (-x 0 - x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]; ring_nf) (by ring)
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff contDiff_uS1 x),
    Fin.sum_univ_two, hxx, hyy, fS1]
  ring

/-- Classical Dirichlet boundary-value solution certificate for `(S1)` on `shiftedSquareDomain`. -/
theorem isSteadyPDESol_S1 :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 2) → ℝ) y ↦ -Δ u y) (fun u y ↦ u y)
      fS1 uS1 shiftedSquareDomain uS1 :=
  ⟨fun x _ ↦ poissonS1_eq x, fun _ _ ↦ rfl⟩

/-- Exact solution `u(x) = sin(π x₀) sin(π x₁) sin(π x₂)` for `(S2)`. -/
def uS2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sin (π * x 0) * sin (π * x 1) * sin (π * x 2)

/-- Source term `f(x) = 3π² u(x)` for `(S2)`. -/
def fS2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 * π ^ 2 * uS2 x

private lemma contDiff_uS2 : ContDiff ℝ 2 uS2 :=
  ContDiff.mul
    (ContDiff.mul
      (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 0)))
      (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 1))))
    (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 2)))

private lemma second_coordDeriv_uS2 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordDeriv i (coordDeriv i uS2) x = -π ^ 2 * uS2 x := by
  fin_cases i
  · refine second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ π * cos (π * y 0) * sin (π * y 1) * sin (π * y 2)) contDiff_uS2
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero π (y 0)).mul_const (sin (π * y 1))).mul_const
          (sin (π * y 2)))
        (fun t ↦ by simp [uS2, PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((((hasDerivAt_cos_mul_at_zero π (x 0)).const_mul π).mul_const (sin (π * x 1))).mul_const
          (sin (π * x 2)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by dsimp [uS2]; ring))
  · refine second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ π * sin (π * y 0) * cos (π * y 1) * sin (π * y 2)) contDiff_uS2
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero π (y 1)).const_mul (sin (π * y 0))).mul_const
          (sin (π * y 2)))
        (fun t ↦ by simp [uS2, PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((((hasDerivAt_cos_mul_at_zero π (x 1)).const_mul (π * sin (π * x 0))).mul_const
          (sin (π * x 2))))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by dsimp [uS2]; ring))
  · refine second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ π * sin (π * y 0) * sin (π * y 1) * cos (π * y 2)) contDiff_uS2
      (fun y ↦ hasDerivAt_congr_fun
        ((hasDerivAt_sin_mul_at_zero π (y 2)).const_mul (sin (π * y 0) * sin (π * y 1)))
        (fun t ↦ by simp [uS2, PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((hasDerivAt_cos_mul_at_zero π (x 2)).const_mul (π * sin (π * x 0) * sin (π * x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by dsimp [uS2]; ring))

/-- Verification that `uS2` satisfies `-Δ uS2 = fS2` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem poissonS2_eq (x : EuclideanSpace ℝ (Fin 3)) : -Δ uS2 x = fS2 x := by
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff contDiff_uS2 x),
    Fin.sum_univ_three, second_coordDeriv_uS2 0, second_coordDeriv_uS2 1,
    second_coordDeriv_uS2 2, fS2]
  ring

/-- Classical Dirichlet boundary-value solution certificate for `(S2)` on `ball3Domain`. -/
theorem isSteadyPDESol_S2 :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 3) → ℝ) y ↦ -Δ u y) (fun u y ↦ u y)
      fS2 uS2 ball3Domain uS2 :=
  ⟨fun x _ ↦ poissonS2_eq x, fun _ _ ↦ rfl⟩

/-- Horizontal velocity component `u(x) = e^{x₀} sin(π x₁)` in `(S3)`. -/
def uNS (x : EuclideanSpace ℝ (Fin 2)) : ℝ := exp (x 0) * sin (π * x 1)

/-- Vertical velocity component `v(x) = e^{x₀} cos(π x₁)` in `(S3)`. -/
def vNS (x : EuclideanSpace ℝ (Fin 2)) : ℝ := exp (x 0) * cos (π * x 1)

/-- Pressure field `p(x) = sin(0.5π x₀) cos(0.5π x₁)` in `(S3)`. -/
def pNS (x : EuclideanSpace ℝ (Fin 2)) : ℝ := sin (0.5 * π * x 0) * cos (0.5 * π * x 1)

/-- Planar velocity vector field `u = (uNS, vNS)` in `(S3)`. -/
def velNS (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![uNS x, vNS x]

private lemma contDiff_uNS : ContDiff ℝ 2 uNS :=
  ContDiff.mul (Real.contDiff_exp.comp (contDiff_coord 0))
    (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 1)))

private lemma contDiff_vNS : ContDiff ℝ 2 vNS :=
  ContDiff.mul (Real.contDiff_exp.comp (contDiff_coord 0))
    (Real.contDiff_cos.comp (contDiff_const_mul π (contDiff_coord 1)))

private lemma contDiff_pNS : ContDiff ℝ 2 pNS :=
  ContDiff.mul (Real.contDiff_sin.comp (contDiff_const_mul (0.5 * π) (contDiff_coord 0)))
    (Real.contDiff_cos.comp (contDiff_const_mul (0.5 * π) (contDiff_coord 1)))

/-- First component of the steady-state Navier-Stokes momentum operator
`-ν Δu + u ∂₀u + v ∂₁u + ∂₀p`. -/
def nsMomentumX (ν : ℝ) (u v p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ν * Δ u x + u x * coordDeriv 0 u x + v x * coordDeriv 1 u x + coordDeriv 0 p x

/-- Second component of the steady-state Navier-Stokes momentum operator
`-ν Δv + u ∂₀v + v ∂₁v + ∂₁p`. -/
def nsMomentumY (ν : ℝ) (u v p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ν * Δ v x + u x * coordDeriv 0 v x + v x * coordDeriv 1 v x + coordDeriv 1 p x

/-- First component of the Picard-linearized Navier-Stokes momentum operator. -/
def nsPicardMomentumX (ν : ℝ) (uPrev vPrev uNext pNext : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ν * Δ uNext x + coordDeriv 0 pNext x + uPrev x * coordDeriv 0 uNext x +
    vPrev x * coordDeriv 1 uNext x

/-- Second component of the Picard-linearized Navier-Stokes momentum operator. -/
def nsPicardMomentumY (ν : ℝ) (uPrev vPrev vNext pNext : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ν * Δ vNext x + coordDeriv 1 pNext x + uPrev x * coordDeriv 0 vNext x +
    vPrev x * coordDeriv 1 vNext x

/-- Fixed-point consistency of the first Navier-Stokes Picard momentum operator. -/
theorem nsPicardMomentumX_fixed_point (ν : ℝ) (u v p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nsPicardMomentumX ν u v u p x = nsMomentumX ν u v p x := by
  rw [nsPicardMomentumX, nsMomentumX]; ring

/-- Fixed-point consistency of the second Navier-Stokes Picard momentum operator. -/
theorem nsPicardMomentumY_fixed_point (ν : ℝ) (u v p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nsPicardMomentumY ν u v v p x = nsMomentumY ν u v p x := by
  rw [nsPicardMomentumY, nsMomentumY]; ring

private lemma coordDeriv0_uNS (x : EuclideanSpace ℝ (Fin 2)) : coordDeriv 0 uNS x = uNS x :=
  coordDeriv_eq_of_hasDerivAt (contDiff_uNS.differentiable (by norm_num) x)
    (hasDerivAt_congr_fun ((hasDerivAt_exp_add_at_zero (x 0)).mul_const (sin (π * x 1)))
      (fun t ↦ by simp [uNS, PiLp.add_apply, PiLp.smul_apply]) rfl)

private lemma coordDeriv1_uNS (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 1 uNS x = π * exp (x 0) * cos (π * x 1) :=
  coordDeriv_eq_of_hasDerivAt (contDiff_uNS.differentiable (by norm_num) x)
    (hasDerivAt_congr_fun ((hasDerivAt_sin_mul_at_zero π (x 1)).const_mul (exp (x 0)))
      (fun t ↦ by simp [uNS, PiLp.add_apply, PiLp.smul_apply]) (by ring))

private lemma coordDeriv0_vNS (x : EuclideanSpace ℝ (Fin 2)) : coordDeriv 0 vNS x = vNS x :=
  coordDeriv_eq_of_hasDerivAt (contDiff_vNS.differentiable (by norm_num) x)
    (hasDerivAt_congr_fun ((hasDerivAt_exp_add_at_zero (x 0)).mul_const (cos (π * x 1)))
      (fun t ↦ by simp [vNS, PiLp.add_apply, PiLp.smul_apply]) rfl)

private lemma coordDeriv1_vNS (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 1 vNS x = -π * exp (x 0) * sin (π * x 1) :=
  coordDeriv_eq_of_hasDerivAt (contDiff_vNS.differentiable (by norm_num) x)
    (hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero π (x 1)).const_mul (exp (x 0)))
      (fun t ↦ by simp [vNS, PiLp.add_apply, PiLp.smul_apply]) (by ring))

/-- Exact first momentum forcing term `f₁(x)` for `(S3)` at viscosity `ν = 0.1`. -/
def fNS1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -0.1 * (1 - π ^ 2) * exp (x 0) * sin (π * x 1) +
    exp (x 0) ^ 2 * (sin (π * x 1) ^ 2 + π * cos (π * x 1) ^ 2) +
    0.5 * π * cos (0.5 * π * x 0) * cos (0.5 * π * x 1)

/-- Exact second momentum forcing term `f₂(x)` for `(S3)` at viscosity `ν = 0.1`. -/
def fNS2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -0.1 * (1 - π ^ 2) * exp (x 0) * cos (π * x 1) +
    (1 - π) * exp (x 0) ^ 2 * sin (π * x 1) * cos (π * x 1) -
    0.5 * π * sin (0.5 * π * x 0) * sin (0.5 * π * x 1)

/-- Exact first momentum identity for `(S3)` at viscosity `ν = 0.1`. -/
theorem navierStokesS3_momentumX (x : EuclideanSpace ℝ (Fin 2)) :
    nsMomentumX 0.1 uNS vNS pNS x = fNS1 x := by
  have hxx : coordDeriv 0 (coordDeriv 0 uNS) x = uNS x := by
    rw [funext coordDeriv0_uNS, coordDeriv0_uNS]
  have hyy : coordDeriv 1 (coordDeriv 1 uNS) x = -π ^ 2 * exp (x 0) * sin (π * x 1) := by
    rw [funext coordDeriv1_uNS]
    have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        π * exp (y 0) * cos (π * y 1)) :=
      ContDiff.mul (contDiff_const_mul π (Real.contDiff_exp.comp (contDiff_coord 0)))
        (Real.contDiff_cos.comp (contDiff_const_mul π (contDiff_coord 1)))
    exact coordDeriv_eq_of_hasDerivAt (hcd.differentiable (by norm_num) x)
      (hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero π (x 1)).const_mul (π * exp (x 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hpx : coordDeriv 0 pNS x = 0.5 * π * cos (0.5 * π * x 0) * cos (0.5 * π * x 1) :=
    coordDeriv_eq_of_hasDerivAt (contDiff_pNS.differentiable (by norm_num) x)
      (hasDerivAt_congr_fun
        ((hasDerivAt_sin_mul_at_zero (0.5 * π) (x 0)).mul_const (cos (0.5 * π * x 1)))
        (fun t ↦ by simp [pNS, PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [nsMomentumX,
    laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff contDiff_uNS x),
    Fin.sum_univ_two, hxx, hyy, coordDeriv0_uNS, coordDeriv1_uNS, hpx, uNS, vNS, fNS1]
  ring

/-- Classical Dirichlet solution certificate for the first momentum component of `(S3)` on
`unitSquareDomain`. -/
theorem isSteadyPDESol_navierStokesS3_momentumX :
    IsSteadyPDESol (fun u y ↦ nsMomentumX 0.1 u vNS pNS y) (fun u y ↦ u y)
      fNS1 uNS unitSquareDomain uNS :=
  ⟨fun x _ ↦ navierStokesS3_momentumX x, fun _ _ ↦ rfl⟩

/-- Exact second momentum identity for `(S3)` at viscosity `ν = 0.1`. -/
theorem navierStokesS3_momentumY (x : EuclideanSpace ℝ (Fin 2)) :
    nsMomentumY 0.1 uNS vNS pNS x = fNS2 x := by
  have hxx : coordDeriv 0 (coordDeriv 0 vNS) x = vNS x := by
    rw [funext coordDeriv0_vNS, coordDeriv0_vNS]
  have hyy : coordDeriv 1 (coordDeriv 1 vNS) x = -π ^ 2 * exp (x 0) * cos (π * x 1) := by
    rw [funext coordDeriv1_vNS]
    have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -π * exp (y 0) * sin (π * y 1)) :=
      ContDiff.mul (contDiff_const_mul (-π) (Real.contDiff_exp.comp (contDiff_coord 0)))
        (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 1)))
    exact coordDeriv_eq_of_hasDerivAt (hcd.differentiable (by norm_num) x)
      (hasDerivAt_congr_fun ((hasDerivAt_sin_mul_at_zero π (x 1)).const_mul (-π * exp (x 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hpy : coordDeriv 1 pNS x = -0.5 * π * sin (0.5 * π * x 0) * sin (0.5 * π * x 1) :=
    coordDeriv_eq_of_hasDerivAt (contDiff_pNS.differentiable (by norm_num) x)
      (hasDerivAt_congr_fun
        ((hasDerivAt_cos_mul_at_zero (0.5 * π) (x 1)).const_mul (sin (0.5 * π * x 0)))
        (fun t ↦ by simp [pNS, PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [nsMomentumY,
    laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff contDiff_vNS x),
    Fin.sum_univ_two, hxx, hyy, coordDeriv0_vNS, coordDeriv1_vNS, hpy, uNS, vNS, fNS2]
  ring

/-- Classical Dirichlet solution certificate for the second momentum component of `(S3)` on
`unitSquareDomain`. -/
theorem isSteadyPDESol_navierStokesS3_momentumY :
    IsSteadyPDESol (fun v y ↦ nsMomentumY 0.1 uNS v pNS y) (fun v y ↦ v y)
      fNS2 vNS unitSquareDomain vNS :=
  ⟨fun x _ ↦ navierStokesS3_momentumY x, fun _ _ ↦ rfl⟩

/-- Exact Euclidean divergence `∇ · velNS(x) = (1 - π) e^{x₀} sin(π x₁)`. -/
theorem divEuclid_velNS_eq (x : EuclideanSpace ℝ (Fin 2)) :
    divEuclid velNS x = (1 - π) * exp (x 0) * sin (π * x 1) := by
  rw [divEuclid_apply, Fin.sum_univ_two]
  have h0 : (fun y ↦ velNS y 0) = uNS := rfl
  have h1 : (fun y ↦ velNS y 1) = vNS := rfl
  rw [h0, h1, coordDeriv0_uNS, coordDeriv1_vNS, uNS]
  ring

/-- Erratum counterexample: `velNS` is not divergence-free at `(0.5, 0.5) ∈ unitSquareDomain`. -/
theorem not_divEuclid_velNS_zero :
    WithLp.toLp 2 ![(0.5 : ℝ), 0.5] ∈ unitSquareDomain ∧
      divEuclid velNS (WithLp.toLp 2 ![(0.5 : ℝ), 0.5]) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [mem_unitSquareDomain_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
    norm_num
  · rw [divEuclid_velNS_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi : (1 - π) ≠ 0 := by linarith [Real.two_le_pi]
    have hsin : sin (π * 0.5) = 1 := by
      have : π * 0.5 = π / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    rw [hsin, mul_one]
    exact mul_ne_zero hpi (exp_ne_zero 0.5)

/-- Corrected horizontal velocity `u(x) = π e^{x₀} sin(π x₁)` restoring `∇ · u = 0`. -/
def uNSRepaired (x : EuclideanSpace ℝ (Fin 2)) : ℝ := π * exp (x 0) * sin (π * x 1)

/-- Repaired divergence-free velocity vector field `velNSRepaired = (uNSRepaired, vNS)`. -/
def velNSRepaired (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![uNSRepaired x, vNS x]

/-- The repaired velocity field `velNSRepaired` is divergence-free everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem divEuclid_velNS_repaired (x : EuclideanSpace ℝ (Fin 2)) :
    divEuclid velNSRepaired x = 0 := by
  rw [divEuclid_apply, Fin.sum_univ_two]
  have h0 : (fun y ↦ velNSRepaired y 0) = uNSRepaired := rfl
  have h1 : (fun y ↦ velNSRepaired y 1) = vNS := rfl
  have hcd : ContDiff ℝ 2 uNSRepaired :=
    ContDiff.mul (contDiff_const_mul π (Real.contDiff_exp.comp (contDiff_coord 0)))
      (Real.contDiff_sin.comp (contDiff_const_mul π (contDiff_coord 1)))
  have hux : coordDeriv 0 uNSRepaired x = π * exp (x 0) * sin (π * x 1) :=
    coordDeriv_eq_of_hasDerivAt (hcd.differentiable (by norm_num) x)
      (hasDerivAt_congr_fun
        (((hasDerivAt_exp_add_at_zero (x 0)).const_mul π).mul_const (sin (π * x 1)))
        (fun t ↦ by simp [uNSRepaired, PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [h0, h1, hux, coordDeriv1_vNS]
  ring

end SmoothBenchmarks

/-! ### High-Frequency and Multiscale Benchmark PDEs -/

section HighFrequencyBenchmarks

open Real

private lemma laplacian_sin_sin (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ sin (a * y 0) * sin (b * y 1)) x =
      -(a ^ 2 + b ^ 2) * (sin (a * x 0) * sin (b * x 1)) := by
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ sin (a * y 0) * sin (b * y 1)) :=
    ContDiff.mul (Real.contDiff_sin.comp (contDiff_const_mul a (contDiff_coord 0)))
      (Real.contDiff_sin.comp (contDiff_const_mul b (contDiff_coord 1)))
  have hx0 : coordDeriv 0 (coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      sin (a * y 0) * sin (b * y 1))) x = -a ^ 2 * (sin (a * x 0) * sin (b * x 1)) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ a * cos (a * y 0) * sin (b * y 1)) hcd
      (fun y ↦ hasDerivAt_congr_fun ((hasDerivAt_sin_mul_at_zero a (y 0)).mul_const (sin (b * y 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        (((hasDerivAt_cos_mul_at_zero a (x 0)).const_mul a).mul_const (sin (b * x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hx1 : coordDeriv 1 (coordDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      sin (a * y 0) * sin (b * y 1))) x = -b ^ 2 * (sin (a * x 0) * sin (b * x 1)) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ b * sin (a * y 0) * cos (b * y 1)) hcd
      (fun y ↦ hasDerivAt_congr_fun ((hasDerivAt_sin_mul_at_zero b (y 1)).const_mul (sin (a * y 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((hasDerivAt_cos_mul_at_zero b (x 1)).const_mul (b * sin (a * x 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff hcd x),
    Fin.sum_univ_two, hx0, hx1]
  ring

private lemma laplacian_cos_cos (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ cos (a * y 0) * cos (b * y 1)) x =
      -(a ^ 2 + b ^ 2) * (cos (a * x 0) * cos (b * x 1)) := by
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ cos (a * y 0) * cos (b * y 1)) :=
    ContDiff.mul (Real.contDiff_cos.comp (contDiff_const_mul a (contDiff_coord 0)))
      (Real.contDiff_cos.comp (contDiff_const_mul b (contDiff_coord 1)))
  have hx0 : coordDeriv 0 (coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cos (a * y 0) * cos (b * y 1))) x = -a ^ 2 * (cos (a * x 0) * cos (b * x 1)) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ -a * sin (a * y 0) * cos (b * y 1)) hcd
      (fun y ↦ hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero a (y 0)).mul_const (cos (b * y 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero a (x 0)).const_mul (-a)).mul_const (cos (b * x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hx1 : coordDeriv 1 (coordDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cos (a * y 0) * cos (b * y 1))) x = -b ^ 2 * (cos (a * x 0) * cos (b * x 1)) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ -b * cos (a * y 0) * sin (b * y 1)) hcd
      (fun y ↦ hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero b (y 1)).const_mul (cos (a * y 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((hasDerivAt_sin_mul_at_zero b (x 1)).const_mul (-b * cos (a * x 0)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv (differentiable_fderiv_of_contDiff hcd x),
    Fin.sum_univ_two, hx0, hx1]
  ring

/-- High-frequency Poisson solution `u(x) = sin(2π x₀) sin(30π x₁)` on `kiteDomain`. -/
def uPoisson1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := sin (2 * π * x 0) * sin (30 * π * x 1)

/-- Source term `f(x) = 904π² uPoisson1(x)` for Poisson Case 1. -/
def fPoisson1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 904 * π ^ 2 * uPoisson1 x

/-- Verification `-Δ uPoisson1 = 904π² uPoisson1`. -/
theorem poissonCase1_eq (x : EuclideanSpace ℝ (Fin 2)) : -Δ uPoisson1 x = fPoisson1 x := by
  change -Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ sin (2 * π * y 0) * sin (30 * π * y 1)) x = _
  rw [laplacian_sin_sin, fPoisson1, uPoisson1]; ring

/-- Classical Dirichlet solution certificate for Poisson Case 1 on `kiteDomain`. -/
theorem isSteadyPDESol_poissonCase1 :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 2) → ℝ) y ↦ -Δ u y) (fun u y ↦ u y)
      fPoisson1 uPoisson1 kiteDomain uPoisson1 :=
  ⟨fun x _ ↦ poissonCase1_eq x, fun _ _ ↦ rfl⟩

/-- High-frequency Poisson solution `u(x) = cos(100 x₀) cos(100 x₁)` on `lShapedDomain`. -/
def uPoisson2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := cos (100 * x 0) * cos (100 * x 1)

/-- Source term `f(x) = 20000 uPoisson2(x)` for Poisson Case 2. -/
def fPoisson2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 20000 * uPoisson2 x

/-- Verification `-Δ uPoisson2 = 20000 uPoisson2`. -/
theorem poissonCase2_eq (x : EuclideanSpace ℝ (Fin 2)) : -Δ uPoisson2 x = fPoisson2 x := by
  change -Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ cos (100 * y 0) * cos (100 * y 1)) x = _
  rw [laplacian_cos_cos, fPoisson2, uPoisson2]; ring

/-- Classical Dirichlet solution certificate for Poisson Case 2 on `lShapedDomain`. -/
theorem isSteadyPDESol_poissonCase2 :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 2) → ℝ) y ↦ -Δ u y) (fun u y ↦ u y)
      fPoisson2 uPoisson2 lShapedDomain uPoisson2 :=
  ⟨fun x _ ↦ poissonCase2_eq x, fun _ _ ↦ rfl⟩

/-- High-frequency 3D Poisson solution `u(x) = sin(2 x₀) + cos(10 x₁) + sin(36 x₂)` on
`ball3Domain`. -/
def uPoisson3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sin (2 * x 0) + cos (10 * x 1) + sin (36 * x 2)

/-- Source term `f(x) = 4 sin(2 x₀) + 100 cos(10 x₁) + 1296 sin(36 x₂)` for Poisson Case 3. -/
def fPoisson3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * sin (2 * x 0) + 100 * cos (10 * x 1) + 1296 * sin (36 * x 2)

private lemma contDiff_uPoisson3 : ContDiff ℝ 2 uPoisson3 :=
  ContDiff.add
    (ContDiff.add (Real.contDiff_sin.comp (contDiff_const_mul (2 : ℝ) (contDiff_coord 0)))
      (Real.contDiff_cos.comp (contDiff_const_mul (10 : ℝ) (contDiff_coord 1))))
    (Real.contDiff_sin.comp (contDiff_const_mul (36 : ℝ) (contDiff_coord 2)))

/-- Verification `-Δ uPoisson3 = fPoisson3` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem poissonCase3_eq (x : EuclideanSpace ℝ (Fin 3)) : -Δ uPoisson3 x = fPoisson3 x := by
  have hx0 : coordDeriv 0 (coordDeriv 0 uPoisson3) x = -4 * sin (2 * x 0) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ 2 * cos (2 * y 0)) contDiff_uPoisson3
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_sin_mul_at_zero 2 (y 0)).add_const (cos (10 * y 1))).add_const
          (sin (36 * y 2)))
        (fun t ↦ by simp [uPoisson3, PiLp.add_apply, PiLp.smul_apply]) rfl)
      (hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero 2 (x 0)).const_mul 2)
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hx1 : coordDeriv 1 (coordDeriv 1 uPoisson3) x = -100 * cos (10 * x 1) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ -10 * sin (10 * y 1)) contDiff_uPoisson3
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_cos_mul_at_zero 10 (y 1)).const_add (sin (2 * y 0))).add_const
          (sin (36 * y 2)))
        (fun t ↦ by simp [uPoisson3, PiLp.add_apply, PiLp.smul_apply]) rfl)
      (hasDerivAt_congr_fun ((hasDerivAt_sin_mul_at_zero 10 (x 1)).const_mul (-10))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  have hx2 : coordDeriv 2 (coordDeriv 2 uPoisson3) x = -1296 * sin (36 * x 2) :=
    second_coordDeriv_eq_of_hasDerivAt (fun y ↦ 36 * cos (36 * y 2)) contDiff_uPoisson3
      (fun y ↦ hasDerivAt_congr_fun
        ((hasDerivAt_sin_mul_at_zero 36 (y 2)).const_add (sin (2 * y 0) + cos (10 * y 1)))
        (fun t ↦ by simp [uPoisson3, PiLp.add_apply, PiLp.smul_apply]) rfl)
      (hasDerivAt_congr_fun ((hasDerivAt_cos_mul_at_zero 36 (x 2)).const_mul 36)
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv
    (differentiable_fderiv_of_contDiff contDiff_uPoisson3 x),
    Fin.sum_univ_three, hx0, hx1, hx2, fPoisson3]
  ring

/-- Classical Dirichlet solution certificate for Poisson Case 3 on `ball3Domain`. -/
theorem isSteadyPDESol_poissonCase3 :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 3) → ℝ) y ↦ -Δ u y) (fun u y ↦ u y)
      fPoisson3 uPoisson3 ball3Domain uPoisson3 :=
  ⟨fun x _ ↦ poissonCase3_eq x, fun _ _ ↦ rfl⟩

/-- Helmholtz wave number `k = 2π ν / c` for frequency `ν` and wave speed `c`. -/
def helmholtzWaveNumber (ν c : ℝ) : ℝ := 2 * π * ν / c

/-- Exact Helmholtz solution `u(x) = sin((k / √2) x₀) sin((k / √2) x₁)`. -/
def uHelmholtz (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sin (k / √2 * x 0) * sin (k / √2 * x 1)

/-- Verification `-Δ uHelmholtz - k² uHelmholtz = 0` for every real wave number `k`. -/
theorem helmholtz_eq (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (uHelmholtz k) x - k ^ 2 * uHelmholtz k x = 0 := by
  have hsq : (k / √2) ^ 2 + (k / √2) ^ 2 = k ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  change -Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ sin (k / √2 * y 0) * sin (k / √2 * y 1)) x -
    k ^ 2 * uHelmholtz k x = 0
  rw [laplacian_sin_sin, uHelmholtz]
  linear_combination (sin (k / √2 * x 0) * sin (k / √2 * x 1)) * hsq

/-- Classical Dirichlet solution certificate for the Helmholtz problem on `flowerDomain`. -/
theorem isSteadyPDESol_helmholtz (k : ℝ) :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 2) → ℝ) y ↦ -Δ u y - k ^ 2 * u y)
      (fun u y ↦ u y) (fun _ ↦ 0) (uHelmholtz k) flowerDomain (uHelmholtz k) :=
  ⟨fun x _ ↦ helmholtz_eq k x, fun _ _ ↦ rfl⟩

/-- Oscillatory diffusion coefficient `A^ε(x) = (4 + cos(2π ‖x‖² / ε))⁻¹`. -/
def coeffA (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 + cos (2 * π * ‖x‖ ^ 2 / ε))⁻¹

/-- Analytical multiscale solution `u(x)` for scale separation parameter `ε`. -/
def uMultiscale (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4) * (‖x‖ ^ 2) ^ 2 +
    (ε / (16 * π)) * ‖x‖ ^ 2 * sin (2 * π * ‖x‖ ^ 2 / ε) +
    (ε ^ 2 / (32 * π ^ 2)) * cos (2 * π * ‖x‖ ^ 2 / ε)

/-- Uniform positivity (ellipticity) of `coeffA ε` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem coeffA_pos (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 < coeffA ε x := by
  rw [coeffA, inv_pos]; linarith [Real.neg_one_le_cos (2 * π * ‖x‖ ^ 2 / ε)]

private lemma hasDerivAt_radialMultiscale {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 4) * r ^ 2 +
      (ε / (16 * π)) * r * sin (2 * π * r / ε) +
      (ε ^ 2 / (32 * π ^ 2)) * cos (2 * π * r / ε))
      ((1 / 8) * s * (4 + cos (2 * π * s / ε))) s := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hdθ : HasDerivAt (fun r : ℝ ↦ 2 * π * r / ε) (2 * π / ε) s :=
    hasDerivAt_congr_fun (((hasDerivAt_id s).const_mul (2 * π)).div_const ε) (fun _ ↦ rfl) (by ring)
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 4) * r ^ 2) ((1 / 2) * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul (1 / 4 : ℝ)) using 1; ring
  have h2 : HasDerivAt (fun r : ℝ ↦ (ε / (16 * π)) * r * sin (2 * π * r / ε))
      ((ε / (16 * π)) * sin (2 * π * s / ε) + (1 / 8) * s * cos (2 * π * s / ε)) s := by
    have hp : HasDerivAt (fun r : ℝ ↦ (ε / (16 * π)) * r) (ε / (16 * π)) s := by
      simpa using ((hasDerivAt_id s).const_mul (ε / (16 * π)))
    have hs : HasDerivAt (fun r : ℝ ↦ sin (2 * π * r / ε))
        (cos (2 * π * s / ε) * (2 * π / ε)) s :=
      hasDerivAt_congr_fun ((Real.hasDerivAt_sin (2 * π * s / ε)).comp s hdθ) (fun _ ↦ rfl) rfl
    convert hp.mul hs using 1; field_simp [hε, hpi]; ring
  have h3 : HasDerivAt (fun r : ℝ ↦ (ε ^ 2 / (32 * π ^ 2)) * cos (2 * π * r / ε))
      (-(ε / (16 * π)) * sin (2 * π * s / ε)) s := by
    have hc : HasDerivAt (fun r : ℝ ↦ cos (2 * π * r / ε))
        (-sin (2 * π * s / ε) * (2 * π / ε)) s :=
      hasDerivAt_congr_fun ((Real.hasDerivAt_cos (2 * π * s / ε)).comp s hdθ) (fun _ ↦ rfl) rfl
    convert hc.const_mul (ε ^ 2 / (32 * π ^ 2)) using 1; field_simp [hε, hpi]; ring
  exact hasDerivAt_congr_fun ((h1.add h2).add h3) (fun _ ↦ rfl) (by ring)

private lemma gradient_uMultiscale {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (uMultiscale ε) x = ((1 / 4) * ‖x‖ ^ 2 * (4 + cos (2 * π * ‖x‖ ^ 2 / ε))) • x := by
  have hcomp : HasFDerivAt (uMultiscale ε)
      (((1 / 8) * ‖x‖ ^ 2 * (4 + cos (2 * π * ‖x‖ ^ 2 / ε))) • (2 • innerSL ℝ x)) x := by
    convert ((hasDerivAt_radialMultiscale hε (‖x‖ ^ 2)).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt) using 1
    rfl
  rw [gradient, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Verification `-∇ · (A^ε ∇ uMultiscale) = -‖x‖²` for all `ε ≠ 0`. -/
theorem multiscale_eq {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    -divEuclid (fun y ↦ coeffA ε y • ∇ (uMultiscale ε) y) x = -‖x‖ ^ 2 := by
  have hflux : (fun y ↦ coeffA ε y • ∇ (uMultiscale ε) y) =
      fun y ↦ ((1 / 4 : ℝ) * ‖y‖ ^ 2) • y := by
    ext y i
    have hden : 4 + cos (2 * π * ‖y‖ ^ 2 / ε) ≠ 0 := by
      linarith [Real.neg_one_le_cos (2 * π * ‖y‖ ^ 2 / ε)]
    rw [gradient_uMultiscale hε y, coeffA, smul_smul]
    refine congrArg (fun c : ℝ ↦ (c • y) i) ?_
    calc (4 + cos (2 * π * ‖y‖ ^ 2 / ε))⁻¹ *
          ((1 / 4) * ‖y‖ ^ 2 * (4 + cos (2 * π * ‖y‖ ^ 2 / ε)))
        = ((1 / 4) * ‖y‖ ^ 2) *
            ((4 + cos (2 * π * ‖y‖ ^ 2 / ε))⁻¹ * (4 + cos (2 * π * ‖y‖ ^ 2 / ε))) := by ring
      _ = (1 / 4) * ‖y‖ ^ 2 := by rw [inv_mul_cancel₀ hden, mul_one]
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hdiff : ∀ i : Fin 2, ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) * y i) := fun i ↦
    ContDiff.mul (contDiff_const_mul (1 / 4 : ℝ)
      (ContDiff.add (ContDiff.pow (contDiff_coord 0) 2) (ContDiff.pow (contDiff_coord 1) 2)))
      (contDiff_coord i)
  have hd0 : coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 4 : ℝ) * ‖y‖ ^ 2) * y 0) x = (1 / 4) * (3 * x 0 ^ 2 + x 1 ^ 2) := by
    rw [(funext fun y ↦ by rw [hnorm] :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 / 4 : ℝ) * ‖y‖ ^ 2) * y 0) =
        fun y ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) * y 0)]
    refine coordDeriv_eq_of_hasDerivAt ((hdiff 0).differentiable (by norm_num) x) ?_
    have hp : HasDerivAt (fun t : ℝ ↦ (x 0 + t) ^ 2 + x 1 ^ 2) (2 * x 0) 0 := by
      simpa using (hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2)
        (fun _ ↦ rfl) (by simp)).add_const (x 1 ^ 2)
    have hid : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    exact hasDerivAt_congr_fun ((hp.const_mul (1 / 4 : ℝ)).mul hid)
      (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring)
  have hd1 : coordDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 4 : ℝ) * ‖y‖ ^ 2) * y 1) x = (1 / 4) * (x 0 ^ 2 + 3 * x 1 ^ 2) := by
    rw [(funext fun y ↦ by rw [hnorm] :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 / 4 : ℝ) * ‖y‖ ^ 2) * y 1) =
        fun y ↦ (1 / 4 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) * y 1)]
    refine coordDeriv_eq_of_hasDerivAt ((hdiff 1).differentiable (by norm_num) x) ?_
    have hp : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + (x 1 + t) ^ 2) (2 * x 1) 0 := by
      simpa using (hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2)
        (fun _ ↦ rfl) (by simp)).const_add (x 0 ^ 2)
    have hid : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    exact hasDerivAt_congr_fun ((hp.const_mul (1 / 4 : ℝ)).mul hid)
      (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring)
  rw [hflux, divEuclid_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hd0, hd1, hnorm]
  ring

/-- Classical Dirichlet solution certificate for the multiscale elliptic problem on
`unitSquareDomain`. -/
theorem isSteadyPDESol_multiscale {ε : ℝ} (hε : ε ≠ 0) :
    IsSteadyPDESol (fun u y ↦ -divEuclid (fun z ↦ coeffA ε z • ∇ u z) y) (fun u y ↦ u y)
      (fun y ↦ -‖y‖ ^ 2) (uMultiscale ε) unitSquareDomain (uMultiscale ε) :=
  ⟨fun x _ ↦ multiscale_eq hε x, fun _ _ ↦ rfl⟩

private def acFactor (t : ℝ) : ℝ := cos (36 * t * (1 - t))

private def acSecondDeriv (t : ℝ) : ℝ :=
  72 * sin (36 * t * (1 - t)) - (36 * (1 - 2 * t)) ^ 2 * cos (36 * t * (1 - t))

private lemma hasDerivAt_acInner (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 36 * (t + s) * (1 - (t + s))) (36 * (1 - 2 * t)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 36 * (t + s)) 36 0 :=
    hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add t).const_mul 36)
      (fun _ ↦ rfl) (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (t + s)) (-1) 0 :=
    hasDerivAt_congr_fun (((hasDerivAt_id (0 : ℝ)).const_add t).const_sub 1)
      (fun s ↦ by simp) (by ring)
  exact hasDerivAt_congr_fun (h1.mul h2) (fun _ ↦ rfl) (by simp; ring)

private lemma hasDerivAt_acFactor (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ acFactor (t + s)) (-36 * (1 - 2 * t) * sin (36 * t * (1 - t))) 0 :=
  hasDerivAt_congr_fun
    ((Real.hasDerivAt_cos (36 * (t + 0) * (1 - (t + 0)))).comp 0 (hasDerivAt_acInner t))
    (fun _ ↦ rfl) (by simp; ring)

private lemma hasDerivAt_acFirstDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -36 * (1 - 2 * (t + s)) * sin (36 * (t + s) * (1 - (t + s))))
      (acSecondDeriv t) 0 := by
  have ha1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (t + s)) (-2) 0 :=
    hasDerivAt_congr_fun ((((hasDerivAt_id (0 : ℝ)).const_add t).const_mul 2).const_sub 1)
      (fun s ↦ by simp) (by ring)
  have ha : HasDerivAt (fun s : ℝ ↦ -36 * (1 - 2 * (t + s))) 72 0 :=
    hasDerivAt_congr_fun (ha1.const_mul (-36 : ℝ)) (fun _ ↦ rfl) (by ring)
  have hb := (Real.hasDerivAt_sin (36 * (t + 0) * (1 - (t + 0)))).comp 0 (hasDerivAt_acInner t)
  exact hasDerivAt_congr_fun (ha.mul hb) (fun _ ↦ rfl) (by dsimp [acSecondDeriv]; simp; ring)

/-- Analytical solution `u(x) = cos(36 x₀(1-x₀)) cos(36 x₁(1-x₁)) cos(36 x₂(1-x₂))` for the 3D
steady-state Allen-Cahn problem on `box3Domain`. -/
def uAllenCahn (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cos (36 * x 0 * (1 - x 0)) * cos (36 * x 1 * (1 - x 1)) * cos (36 * x 2 * (1 - x 2))

/-- Exact source term `f = -Δ uAllenCahn + (1 / 0.05²) (uAllenCahn³ - uAllenCahn)`. -/
def fAllenCahn (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(acSecondDeriv (x 0) * acFactor (x 1) * acFactor (x 2) +
      acFactor (x 0) * acSecondDeriv (x 1) * acFactor (x 2) +
      acFactor (x 0) * acFactor (x 1) * acSecondDeriv (x 2)) +
    (1 / 0.05 ^ 2) * (uAllenCahn x ^ 3 - uAllenCahn x)

private def acFactor3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := cos (36 * x i * (1 - x i))

private lemma contDiff_acFactor3 (i : Fin 3) : ContDiff ℝ 2 (acFactor3 i) :=
  Real.contDiff_cos.comp
    (ContDiff.mul (contDiff_const_mul (36 : ℝ) (contDiff_coord i))
      (ContDiff.sub contDiff_const (contDiff_coord i)))

private lemma contDiff_uAllenCahn : ContDiff ℝ 2 uAllenCahn :=
  ContDiff.mul (ContDiff.mul (contDiff_acFactor3 0) (contDiff_acFactor3 1)) (contDiff_acFactor3 2)

/-- Verification `-Δ uAllenCahn + (1 / 0.05²) (uAllenCahn³ - uAllenCahn) = fAllenCahn`. -/
theorem allenCahn_eq (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ uAllenCahn x + (1 / 0.05 ^ 2) * (uAllenCahn x ^ 3 - uAllenCahn x) = fAllenCahn x := by
  have hx0 : coordDeriv 0 (coordDeriv 0 uAllenCahn) x =
      acSecondDeriv (x 0) * acFactor (x 1) * acFactor (x 2) :=
    second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ (-36 * (1 - 2 * y 0) * sin (36 * y 0 * (1 - y 0))) *
        acFactor (y 1) * acFactor (y 2)) contDiff_uAllenCahn
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_acFactor (y 0)).mul_const (acFactor (y 1))).mul_const (acFactor (y 2)))
        (fun t ↦ by simp [uAllenCahn, acFactor, PiLp.add_apply, PiLp.smul_apply]) rfl)
      (hasDerivAt_congr_fun
        (((hasDerivAt_acFirstDeriv (x 0)).mul_const (acFactor (x 1))).mul_const (acFactor (x 2)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) rfl)
  have hx1 : coordDeriv 1 (coordDeriv 1 uAllenCahn) x =
      acFactor (x 0) * acSecondDeriv (x 1) * acFactor (x 2) :=
    second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ acFactor (y 0) *
        (-36 * (1 - 2 * y 1) * sin (36 * y 1 * (1 - y 1))) * acFactor (y 2)) contDiff_uAllenCahn
      (fun y ↦ hasDerivAt_congr_fun
        (((hasDerivAt_acFactor (y 1)).const_mul (acFactor (y 0))).mul_const (acFactor (y 2)))
        (fun t ↦ by simp [uAllenCahn, acFactor, PiLp.add_apply, PiLp.smul_apply]) rfl)
      (hasDerivAt_congr_fun
        (((hasDerivAt_acFirstDeriv (x 1)).const_mul (acFactor (x 0))).mul_const (acFactor (x 2)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) rfl)
  have hx2 : coordDeriv 2 (coordDeriv 2 uAllenCahn) x =
      acFactor (x 0) * acFactor (x 1) * acSecondDeriv (x 2) :=
    second_coordDeriv_eq_of_hasDerivAt
      (fun y ↦ acFactor (y 0) * acFactor (y 1) *
        (-36 * (1 - 2 * y 2) * sin (36 * y 2 * (1 - y 2)))) contDiff_uAllenCahn
      (fun y ↦ hasDerivAt_congr_fun
        ((hasDerivAt_acFactor (y 2)).const_mul (acFactor (y 0) * acFactor (y 1)))
        (fun t ↦ by simp [uAllenCahn, acFactor, PiLp.add_apply, PiLp.smul_apply]) (by ring))
      (hasDerivAt_congr_fun
        ((hasDerivAt_acFirstDeriv (x 2)).const_mul (acFactor (x 0) * acFactor (x 1)))
        (fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) (by ring))
  rw [laplacian_euclideanSpace_eq_sum_coordDeriv
    (differentiable_fderiv_of_contDiff contDiff_uAllenCahn x),
    Fin.sum_univ_three, hx0, hx1, hx2, fAllenCahn]

/-- Classical solution certificate for the 3D steady-state Allen-Cahn problem on `box3Domain`. -/
theorem isSteadyPDESol_allenCahn :
    IsSteadyPDESol (fun (u : EuclideanSpace ℝ (Fin 3) → ℝ) y ↦
      -Δ u y + (1 / (0.05 : ℝ) ^ 2) * (u y ^ 3 - u y))
      (fun u y ↦ u y) fAllenCahn uAllenCahn box3Domain uAllenCahn :=
  ⟨fun x _ ↦ allenCahn_eq x, fun _ _ ↦ rfl⟩

/-- Stabilized Picard fixed-point consistency for the steady-state Allen-Cahn equation with
stabilization parameter `S = 2` and interface width parameter `ε_ac = 0.05`. -/
theorem allenCahn_picard_fixed_point (u f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ u x + ((2 : ℝ) / 0.05 ^ 2) * u x =
        f x - (1 / 0.05 ^ 2) * (u x ^ 3 - (1 + (2 : ℝ)) * u x) ↔
      -Δ u x + (1 / 0.05 ^ 2) * (u x ^ 3 - u x) = f x := by
  constructor <;> intro h <;> linarith

end HighFrequencyBenchmarks

/-! ### Compiled-Source Discrepancy Counterexamples -/

section SourceErrata

/-- Concrete 2-point collocation problem with `λ₁ = 4`, `λ₂ = 1`, `M = 1` proving that the unique
minimizer of `residualLoss` (`α = 4/5`) strictly differs from the unique minimizer of the
un-rooted least-squares system `[λ₁ F_pde; λ₂ F_bdy] α = [λ₁ f; λ₂ g]` (`α = 16/17`), whereas
root-weighted `[√λ₁ F_pde; √λ₂ F_bdy]` matches `residualLoss` identically. -/
theorem residualLoss_vs_unrooted_ls_counterexample :
    ∃ (L B : (ℝ → ℝ) → ℝ → ℝ) (f g : ℝ → ℝ) (grid : CollocationGrid ℝ 1 1)
      (basis : Fin 1 → ℝ → ℝ) (αLoss αLs : Fin 1 → ℝ),
      αLoss 0 = 4 / 5 ∧ αLs 0 = 16 / 17 ∧ αLoss 0 ≠ αLs 0 ∧
      (∀ α : Fin 1 → ℝ,
        residualLoss L B f g grid 4 1 (fun x ↦ αLoss 0 * basis 0 x) ≤
          residualLoss L B f g grid 4 1 (fun x ↦ α 0 * basis 0 x)) ∧
      (∀ α : Fin 1 → ℝ,
        ‖WithLp.toLp 2 ((weightedLsMatrix 4 1 L B grid basis).mulVec αLs) -
            weightedLsRhs 4 1 f g grid‖ ^ 2 ≤
          ‖WithLp.toLp 2 ((weightedLsMatrix 4 1 L B grid basis).mulVec α) -
            weightedLsRhs 4 1 f g grid‖ ^ 2) ∧
      (∀ α : Fin 1 → ℝ,
        ‖WithLp.toLp 2 ((weightedLsMatrix (√4) (√1) L B grid basis).mulVec α) -
            weightedLsRhs (√4) (√1) f g grid‖ ^ 2 =
          residualLoss L B f g grid 4 1 (fun x ↦ α 0 * basis 0 x)) := by
  let L : (ℝ → ℝ) → ℝ → ℝ := fun u x ↦ u x
  let B : (ℝ → ℝ) → ℝ → ℝ := fun u x ↦ u x
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  let grid : CollocationGrid ℝ 1 1 := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
  let basis : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let αLoss : Fin 1 → ℝ := fun _ ↦ 4 / 5
  let αLs : Fin 1 → ℝ := fun _ ↦ 16 / 17
  refine ⟨L, B, f, g, grid, basis, αLoss, αLs, rfl, rfl, by norm_num, ?_, ?_, ?_⟩
  · intro α
    simp only [residualLoss_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      L, B, f, g, grid, basis, αLoss]
    nlinarith [sq_nonneg (α 0 - 4 / 5)]
  · intro α
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, Matrix.mulVec, dotProduct, weightedLsMatrix_inl, weightedLsMatrix_inr,
      weightedLsRhs_inl, weightedLsRhs_inr, Real.norm_eq_abs, sq_abs, L, B, f, g, grid, basis, αLs]
    nlinarith [sq_nonneg (α 0 - 16 / 17)]
  · intro α
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have h4 : √(4 : ℝ) ^ 2 = 4 := Real.sq_sqrt (by norm_num)
    have h1 : √(1 : ℝ) ^ 2 = 1 := Real.sq_sqrt (by norm_num)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, Matrix.mulVec, dotProduct, weightedLsMatrix_inl, weightedLsMatrix_inr,
      weightedLsRhs_inl, weightedLsRhs_inr, residualLoss_def, Real.norm_eq_abs, sq_abs,
      L, B, f, g, grid, basis]
    calc (√4 * 1 * α 0 - √4 * 1) ^ 2 + (√1 * 1 * α 0 - √1 * 0) ^ 2
        = √4 ^ 2 * (α 0 * 1 - 1) ^ 2 + √1 ^ 2 * (α 0 * 1 - 0) ^ 2 := by ring
      _ = 4 * (α 0 * 1 - 1) ^ 2 + 1 * (α 0 * 1 - 0) ^ 2 := by rw [h4, h1]

/-- Counterexample showing `E[D_M(y)] = τ` cannot hold when `τ < 0`: for `τ = -1`, the origin
`y = 0 ∈ B₁(0)` satisfies `‖y‖ ≤ 1 - τ`, yet `neuronDensity M a r (-1) 0 = 0 ≠ -1 = τ` for
every `M ≥ 1` and every parameter choice `(a, r)`. -/
theorem neuronDensity_neg_threshold_counterexample {d M : ℕ}
    (a : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : Fin M → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 1 ∧
      ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 - (-1 : ℝ) ∧
      neuronDensity M a r (-1) 0 = 0 ∧
      neuronDensity M a r (-1) 0 ≠ -1 := by
  have hzero : neuronDensity M a r (-1) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [neuronDensity_def]
    have hsum :
        (∑ m : Fin M, if hyperplaneDist (a m) (r m) (0 : EuclideanSpace ℝ (Fin d)) < -1
          then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hyperplaneDist_eq_abs_inner_sub]
      have hnonneg : (0 : ℝ) ≤ |⟪(a m : EuclideanSpace ℝ (Fin d)), 0⟫_ℝ - r m| := abs_nonneg _
      exact ite_eq_right_iff.mpr (fun hlt ↦ by linarith)
    rw [hsum, mul_zero]
  refine ⟨Metric.mem_ball_self zero_lt_one, by simp, hzero, ?_⟩
  rw [hzero]; norm_num

end SourceErrata

end

end Papers.arxiv_2604_03020
