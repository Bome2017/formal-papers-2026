module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2607_17645.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearization and Characteristic Equations for Polar and Cartesian Coordinates

This module formalizes the linearization of the reduced macroscopic delay differential system
around an arbitrary equilibrium, the derivation of the 2 × 2 characteristic matrix and
determinant via the exponential ansatz, and the explicit characteristic factorizations for
type 1 (unit-circle) and type 2 (real-interval) equilibria, including the Cartesian
linearization valid at `z⋆ = 0`. All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.polarSynapticCurrentRhoDeriv`,
  `Papers.arxiv_2607_17645.polarSynapticCurrentPhiDeriv`,
  `Papers.arxiv_2607_17645.hasDerivAt_polarSynapticCurrent_rho`,
  `Papers.arxiv_2607_17645.hasDerivAt_polarSynapticCurrent_phi`: partial derivatives of the
  polar synaptic current.
* `Papers.arxiv_2607_17645.polarLinMatrixA`, `Papers.arxiv_2607_17645.polarLinMatrixB`,
  `Papers.arxiv_2607_17645.hasFDerivAt_polarRHS`,
  `Papers.arxiv_2607_17645.hasFDerivAt_polarRHS_state`,
  `Papers.arxiv_2607_17645.hasFDerivAt_polarRHS_delayed`: Jacobian matrices of the polar
  reduced system and their Fréchet-derivative justification.
* `Papers.arxiv_2607_17645.polarCharMatrix`, `Papers.arxiv_2607_17645.polarCharDet`,
  `Papers.arxiv_2607_17645.exists_polarCharMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2607_17645.exists_exp_ansatz_polar_iff`: characteristic matrix, determinant, and
  exponential-ansatz equivalence.
* `Papers.arxiv_2607_17645.s1Root`, `Papers.arxiv_2607_17645.polarLinMatrixA_type1`,
  `Papers.arxiv_2607_17645.polarCharDet_type1_eq`,
  `Papers.arxiv_2607_17645.polarCharDet_type1_eq_zero_iff`: type 1 linearization and
  characteristic determinant factorization.
* `Papers.arxiv_2607_17645.polarLinMatrixA_realAxis`,
  `Papers.arxiv_2607_17645.polarLinMatrixB_realAxis`,
  `Papers.arxiv_2607_17645.polarCharDet_type2_eq`: type 2 polar linearization and characteristic
  determinant identity for `z⋆ ≠ 0`.
* `Papers.arxiv_2607_17645.cartesianLinMatrixA`,
  `Papers.arxiv_2607_17645.cartesianLinMatrixB`,
  `Papers.arxiv_2607_17645.hasFDerivAt_cartesianRHS`,
  `Papers.arxiv_2607_17645.cartesianCharMatrix`,
  `Papers.arxiv_2607_17645.cartesianCharDet`,
  `Papers.arxiv_2607_17645.cartesianCharDet_type2_eq`: Cartesian linearization valid for all
  `z⋆ ∈ (-1, 1)`, including `z⋆ = 0`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 3.2,
  Section 4,
  Section 5 (`\label{sec:stability.type2}`,
  Cartesian linearization remark at `z⋆ = 0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17645

open Matrix MeasureTheory Set
open scoped Complex

/-! ### Private helpers for 2D Fréchet derivatives and exponential ansatz -/

private abbrev coordProj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private abbrev fstCoord (i : Fin 2) : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (coordProj i).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

private abbrev sndCoord (i : Fin 2) : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (coordProj i).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

private lemma hasFDerivAt_fin2_of_entries {f₀ f₁ : (Fin 2 → ℝ) → ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ}
    (h₀ : HasFDerivAt f₀ (M 0 0 • coordProj 0 + M 0 1 • coordProj 1) x)
    (h₁ : HasFDerivAt f₁ (M 1 0 • coordProj 0 + M 1 1 • coordProj 1) x) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ ![f₀ v, f₁ v])
      (Matrix.toLin' M).toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · exact h₀.congr_fderiv (by
      ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · exact h₁.congr_fderiv (by
      ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

private lemma hasFDerivAt_prod_fin2_of_entries
    {f₀ f₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {x y : Fin 2 → ℝ}
    (h₀ : HasFDerivAt f₀
      (A 0 0 • fstCoord 0 + A 0 1 • fstCoord 1 +
        B 0 0 • sndCoord 0 + B 0 1 • sndCoord 1) (x, y))
    (h₁ : HasFDerivAt f₁
      (A 1 0 • fstCoord 0 + A 1 1 • fstCoord 1 +
        B 1 0 • sndCoord 0 + B 1 1 • sndCoord 1) (x, y)) :
    HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ![f₀ p, f₁ p])
      ((Matrix.toLin' A).toContinuousLinearMap.coprod
        (Matrix.toLin' B).toContinuousLinearMap) (x, y) := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · exact h₀.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
  · exact h₁.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)

private lemma hasFDerivAt_div_const_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (c : ℝ) :
    HasFDerivAt (fun v ↦ f v / c) (c⁻¹ • f') x := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma laplaceStieltjes_kernel_of_nonneg {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℂ) :
    laplaceStieltjes (l τ) s = laplaceStieltjes μ ((τ : ℂ) * s) := by
  rcases hτ.eq_or_lt with rfl | hτpos
  · rw [h.laplaceStieltjes_kernel_zero, Complex.ofReal_zero, zero_mul, h.laplaceStieltjes_zero]
  · exact h.laplaceStieltjes_kernel hτpos s

private lemma exp_sub_factor (s : ℂ) (t u : ℝ) :
    Complex.exp (s * ((t - u : ℝ) : ℂ)) =
      Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (u : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integrable_exp_ansatz {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {τ : ℝ} (hτ : 0 ≤ τ) {s : ℂ}
    (hs : -σ < ((τ : ℂ) * s).re) (v : Fin 2 → ℂ) (t : ℝ) :
    Integrable (fun u : ℝ ↦ Complex.exp (s * ((t - u : ℝ) : ℂ)) • v) (l τ) := by
  have heq : (fun u : ℝ ↦ Complex.exp (s * ((t - u : ℝ) : ℂ)) • v) =
      fun u : ℝ ↦ (Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (u : ℂ))) • v := by
    ext u
    rw [exp_sub_factor]
  rw [heq]
  rcases hτ.eq_or_lt with rfl | hτpos
  · rw [h.kernel_zero]
    exact integrable_dirac (by simp)
  · rw [h.kernel_map hτpos]
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    have hcomp :
        ((fun u : ℝ ↦ (Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (u : ℂ))) • v) ∘
          fun u : ℝ ↦ τ * u) =
        fun u : ℝ ↦ (Complex.exp (s * (t : ℂ)) *
          Complex.exp (-((τ : ℂ) * s) * (u : ℂ))) • v := by
      ext u
      simp only [Function.comp_apply]
      have harg : -s * ((τ * u : ℝ) : ℂ) = -((τ : ℂ) * s) * (u : ℂ) := by
        push_cast
        ring
      rw [harg]
    rw [hcomp]
    exact ((h.integrable_cexp_neg_mul hs).const_mul (Complex.exp (s * (t : ℂ)))).smul_const v

private lemma exp_ansatz_dde_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {τ : ℝ} (hτ : 0 ≤ τ) {s : ℂ}
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℂ) :
    (∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ)) • v)
        ((A.map (algebraMap ℝ ℂ)).mulVec (Complex.exp (s * (t : ℂ)) • v) +
          (B.map (algebraMap ℝ ℂ)).mulVec
            (∫ u, Complex.exp (s * ((t - u : ℝ) : ℂ)) • v ∂(l τ))) t) ↔
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map (algebraMap ℝ ℂ) -
        laplaceStieltjes μ ((τ : ℂ) * s) • B.map (algebraMap ℝ ℂ)).mulVec v = 0 := by
  have hint : ∀ t : ℝ,
      (∫ u, Complex.exp (s * ((t - u : ℝ) : ℂ)) • v ∂(l τ)) =
        (Complex.exp (s * (t : ℂ)) * laplaceStieltjes μ ((τ : ℂ) * s)) • v := by
    intro t
    have heq : (fun u : ℝ ↦ Complex.exp (s * ((t - u : ℝ) : ℂ)) • v) =
        fun u : ℝ ↦ (Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (u : ℂ))) • v := by
      ext u
      rw [exp_sub_factor]
    rw [heq, integral_smul_const, integral_const_mul, ← laplaceStieltjes_apply,
      laplaceStieltjes_kernel_of_nonneg h hτ s]
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ)) • v)
        ((Complex.exp (s * (t : ℂ)) * s) • v) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ s * (r : ℂ)) s t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul s
    exact h1.cexp.smul_const v
  have hmul : ∀ t : ℝ,
      (Complex.exp (s * (t : ℂ)) * s) • v -
        ((A.map (algebraMap ℝ ℂ)).mulVec (Complex.exp (s * (t : ℂ)) • v) +
          (B.map (algebraMap ℝ ℂ)).mulVec
            ((Complex.exp (s * (t : ℂ)) * laplaceStieltjes μ ((τ : ℂ) * s)) • v)) =
      Complex.exp (s * (t : ℂ)) •
        ((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map (algebraMap ℝ ℂ) -
          laplaceStieltjes μ ((τ : ℂ) * s) • B.map (algebraMap ℝ ℂ)).mulVec v) := by
    intro t
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  constructor
  · intro hsol
    have heq0 := (hderiv 0).unique (hsol 0)
    rw [hint 0] at heq0
    have h0 := hmul 0
    rw [heq0, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
    exact h0.symm
  · intro hv t
    rw [hint t]
    have hsub := hmul t
    rw [hv, smul_zero] at hsub
    rw [← sub_eq_zero.mp hsub]
    exact hderiv t

/-! ### Partial derivatives of the polar synaptic current and polar linearization -/

/-- Radial partial derivative `I_ρ^\star = -2 cos φ + ρ cos (2 φ)` of `polarSynapticCurrent`. -/
noncomputable def polarSynapticCurrentRhoDeriv (ρ φ : ℝ) : ℝ :=
  -2 * Real.cos φ + ρ * Real.cos (2 * φ)

lemma polarSynapticCurrentRhoDeriv_def :
    polarSynapticCurrentRhoDeriv = fun ρ φ ↦ -2 * Real.cos φ + ρ * Real.cos (2 * φ) := by
  rfl

@[simp]
lemma polarSynapticCurrentRhoDeriv_apply (ρ φ : ℝ) :
    polarSynapticCurrentRhoDeriv ρ φ = -2 * Real.cos φ + ρ * Real.cos (2 * φ) := by
  rfl

/-- Angular partial derivative `I_φ^\star = 2 ρ sin φ - ρ² sin (2 φ)` of `polarSynapticCurrent`.
-/
noncomputable def polarSynapticCurrentPhiDeriv (ρ φ : ℝ) : ℝ :=
  2 * ρ * Real.sin φ - ρ ^ 2 * Real.sin (2 * φ)

lemma polarSynapticCurrentPhiDeriv_def :
    polarSynapticCurrentPhiDeriv = fun ρ φ ↦ 2 * ρ * Real.sin φ - ρ ^ 2 * Real.sin (2 * φ) := by
  rfl

@[simp]
lemma polarSynapticCurrentPhiDeriv_apply (ρ φ : ℝ) :
    polarSynapticCurrentPhiDeriv ρ φ = 2 * ρ * Real.sin φ - ρ ^ 2 * Real.sin (2 * φ) := by
  rfl

/-- Radial derivative of `polarSynapticCurrent` with respect to `ρ`. -/
theorem hasDerivAt_polarSynapticCurrent_rho (ρ φ : ℝ) :
    HasDerivAt (fun r ↦ polarSynapticCurrent r φ) (polarSynapticCurrentRhoDeriv ρ φ) ρ := by
  simp only [polarSynapticCurrent_apply, polarSynapticCurrentRhoDeriv_apply]
  have h1 : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) - 2 * r * Real.cos φ) (-2 * Real.cos φ) ρ := by
    have hmul : HasDerivAt (fun r : ℝ ↦ 2 * r * Real.cos φ) (2 * Real.cos φ) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul (2 : ℝ)).mul_const (Real.cos φ)
    exact ((hasDerivAt_const ρ (3 / 2 : ℝ)).fun_sub hmul).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * Real.cos (2 * φ) / 2)
      (ρ * Real.cos (2 * φ)) ρ := by
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    exact ((hpow.mul_const (Real.cos (2 * φ))).div_const (2 : ℝ)).congr_deriv (by ring)
  exact h1.fun_add h2

/-- Angular derivative of `polarSynapticCurrent` with respect to `φ`. -/
theorem hasDerivAt_polarSynapticCurrent_phi (ρ φ : ℝ) :
    HasDerivAt (fun θ ↦ polarSynapticCurrent ρ θ) (polarSynapticCurrentPhiDeriv ρ φ) φ := by
  simp only [polarSynapticCurrent_apply, polarSynapticCurrentPhiDeriv_apply]
  have h1 : HasDerivAt (fun θ : ℝ ↦ (3 / 2 : ℝ) - 2 * ρ * Real.cos θ)
      (2 * ρ * Real.sin φ) φ := by
    have hc := (Real.hasDerivAt_cos φ).const_mul (2 * ρ)
    exact ((hasDerivAt_const φ (3 / 2 : ℝ)).fun_sub hc).congr_deriv (by ring)
  have h2 : HasDerivAt (fun θ : ℝ ↦ ρ ^ 2 * Real.cos (2 * θ) / 2)
      (-(ρ ^ 2 * Real.sin (2 * φ))) φ := by
    have h2t : HasDerivAt (fun θ : ℝ ↦ 2 * θ) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
    have hc2 := (Real.hasDerivAt_cos (2 * φ)).comp φ h2t
    exact ((hc2.const_mul (ρ ^ 2)).div_const (2 : ℝ)).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Total Fréchet derivative of `(ρ, φ) ↦ polarSynapticCurrent ρ φ` on `Fin 2 → ℝ`. -/
theorem hasFDerivAt_polarSynapticCurrent (ρ φ : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ polarSynapticCurrent (x 0) (x 1))
      (polarSynapticCurrentRhoDeriv ρ φ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        polarSynapticCurrentPhiDeriv ρ φ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
      ![ρ, φ] := by
  simp only [polarSynapticCurrent_apply, polarSynapticCurrentRhoDeriv_apply,
    polarSynapticCurrentPhiDeriv_apply]
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (coordProj 0) ![ρ, φ] :=
    (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) (coordProj 1) ![ρ, φ] :=
    (coordProj 1).hasFDerivAt
  have hcos := (Real.hasDerivAt_cos φ).comp_hasFDerivAt ![ρ, φ] h1
  have hcos2 := (Real.hasDerivAt_cos (2 * φ)).comp_hasFDerivAt ![ρ, φ] (h1.const_mul (2 : ℝ))
  have hsq := (hasDerivAt_pow 2 ρ).comp_hasFDerivAt ![ρ, φ] h0
  have hterm1 := (h0.const_mul (2 : ℝ)).fun_mul hcos
  have hterm2 := hasFDerivAt_div_const_real (hsq.fun_mul hcos2) 2
  exact (((hasFDerivAt_const (3 / 2 : ℝ) ![ρ, φ]).fun_sub hterm1).fun_add hterm2).congr_fderiv
    (by ext v; simp; ring)

/-- Instantaneous Jacobian matrix `A` of the polar reduced system at `(ρ, φ)`. -/
noncomputable def polarLinMatrixA (η κ ρ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := η + κ * polarSynapticCurrent ρ φ - 1
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c * (-(ρ * Real.sin φ))
    | 0, 1 => c * ((1 - ρ ^ 2) / 2 * Real.cos φ)
    | 1, 0 => c * ((ρ ^ 2 - 1) / (2 * ρ ^ 2) * Real.cos φ)
    | 1, 1 => c * (-((1 + ρ ^ 2) / (2 * ρ) * Real.sin φ))

lemma polarLinMatrixA_def (η κ ρ φ : ℝ) :
    polarLinMatrixA η κ ρ φ =
      let c := η + κ * polarSynapticCurrent ρ φ - 1
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => c * (-(ρ * Real.sin φ))
        | 0, 1 => c * ((1 - ρ ^ 2) / 2 * Real.cos φ)
        | 1, 0 => c * ((ρ ^ 2 - 1) / (2 * ρ ^ 2) * Real.cos φ)
        | 1, 1 => c * (-((1 + ρ ^ 2) / (2 * ρ) * Real.sin φ)) := by
  rfl

@[simp]
lemma polarLinMatrixA_zero_zero (η κ ρ φ : ℝ) :
    polarLinMatrixA η κ ρ φ 0 0 =
      (η + κ * polarSynapticCurrent ρ φ - 1) * (-(ρ * Real.sin φ)) := by
  rfl

@[simp]
lemma polarLinMatrixA_zero_one (η κ ρ φ : ℝ) :
    polarLinMatrixA η κ ρ φ 0 1 =
      (η + κ * polarSynapticCurrent ρ φ - 1) * ((1 - ρ ^ 2) / 2 * Real.cos φ) := by
  rfl

@[simp]
lemma polarLinMatrixA_one_zero (η κ ρ φ : ℝ) :
    polarLinMatrixA η κ ρ φ 1 0 =
      (η + κ * polarSynapticCurrent ρ φ - 1) * ((ρ ^ 2 - 1) / (2 * ρ ^ 2) * Real.cos φ) := by
  rfl

@[simp]
lemma polarLinMatrixA_one_one (η κ ρ φ : ℝ) :
    polarLinMatrixA η κ ρ φ 1 1 =
      (η + κ * polarSynapticCurrent ρ φ - 1) * (-((1 + ρ ^ 2) / (2 * ρ) * Real.sin φ)) := by
  rfl

/-- Delayed Jacobian matrix `B` of the polar reduced system at `(ρ, φ)`. -/
noncomputable def polarLinMatrixB (κ ρ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r0 := (1 - ρ ^ 2) / 2 * Real.sin φ
  let r1 := 1 + (1 + ρ ^ 2) / (2 * ρ) * Real.cos φ
  let dρ := polarSynapticCurrentRhoDeriv ρ φ
  let dφ := polarSynapticCurrentPhiDeriv ρ φ
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => κ * (r0 * dρ)
    | 0, 1 => κ * (r0 * dφ)
    | 1, 0 => κ * (r1 * dρ)
    | 1, 1 => κ * (r1 * dφ)

lemma polarLinMatrixB_def (κ ρ φ : ℝ) :
    polarLinMatrixB κ ρ φ =
      let r0 := (1 - ρ ^ 2) / 2 * Real.sin φ
      let r1 := 1 + (1 + ρ ^ 2) / (2 * ρ) * Real.cos φ
      let dρ := polarSynapticCurrentRhoDeriv ρ φ
      let dφ := polarSynapticCurrentPhiDeriv ρ φ
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => κ * (r0 * dρ)
        | 0, 1 => κ * (r0 * dφ)
        | 1, 0 => κ * (r1 * dρ)
        | 1, 1 => κ * (r1 * dφ) := by
  rfl

@[simp]
lemma polarLinMatrixB_zero_zero (κ ρ φ : ℝ) :
    polarLinMatrixB κ ρ φ 0 0 =
      κ * ((1 - ρ ^ 2) / 2 * Real.sin φ * polarSynapticCurrentRhoDeriv ρ φ) := by
  rfl

@[simp]
lemma polarLinMatrixB_zero_one (κ ρ φ : ℝ) :
    polarLinMatrixB κ ρ φ 0 1 =
      κ * ((1 - ρ ^ 2) / 2 * Real.sin φ * polarSynapticCurrentPhiDeriv ρ φ) := by
  rfl

@[simp]
lemma polarLinMatrixB_one_zero (κ ρ φ : ℝ) :
    polarLinMatrixB κ ρ φ 1 0 =
      κ * ((1 + (1 + ρ ^ 2) / (2 * ρ) * Real.cos φ) *
        polarSynapticCurrentRhoDeriv ρ φ) := by
  rfl

@[simp]
lemma polarLinMatrixB_one_one (κ ρ φ : ℝ) :
    polarLinMatrixB κ ρ φ 1 1 =
      κ * ((1 + (1 + ρ ^ 2) / (2 * ρ) * Real.cos φ) *
        polarSynapticCurrentPhiDeriv ρ φ) := by
  rfl

/-- Joint Fréchet derivative of the polar reduced vector field with respect to instantaneous and
delayed states `(x, y)` at `(![ρ, φ], ![ρ, φ])` (`ρ ≠ 0`). -/
theorem hasFDerivAt_polarRHS (η κ ρ φ : ℝ) (hρ : ρ ≠ 0) :
    HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ![polarRhoRHS η κ (p.1 0) (p.1 1) (polarSynapticCurrent (p.2 0) (p.2 1)),
          polarPhiRHS η κ (p.1 0) (p.1 1) (polarSynapticCurrent (p.2 0) (p.2 1))])
      ((Matrix.toLin' (polarLinMatrixA η κ ρ φ)).toContinuousLinearMap.coprod
        (Matrix.toLin' (polarLinMatrixB κ ρ φ)).toContinuousLinearMap)
      (![ρ, φ], ![ρ, φ]) := by
  have hx0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) (fstCoord 0)
      (![ρ, φ], ![ρ, φ]) := (fstCoord 0).hasFDerivAt
  have hx1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) (fstCoord 1)
      (![ρ, φ], ![ρ, φ]) := (fstCoord 1).hasFDerivAt
  have hI := (hasFDerivAt_polarSynapticCurrent ρ φ).comp (![ρ, φ], ![ρ, φ])
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (![ρ, φ], ![ρ, φ])))
  have hc := ((hasFDerivAt_const η _).fun_add (hI.const_mul κ)).sub_const (1 : ℝ)
  have hρ_sq := (hasDerivAt_pow 2 ρ).comp_hasFDerivAt (![ρ, φ], ![ρ, φ]) hx0
  have hsin := (Real.hasDerivAt_sin φ).comp_hasFDerivAt (![ρ, φ], ![ρ, φ]) hx1
  have hcos := (Real.hasDerivAt_cos φ).comp_hasFDerivAt (![ρ, φ], ![ρ, φ]) hx1
  have h0 : HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        polarRhoRHS η κ (p.1 0) (p.1 1) (polarSynapticCurrent (p.2 0) (p.2 1)))
      (polarLinMatrixA η κ ρ φ 0 0 • fstCoord 0 + polarLinMatrixA η κ ρ φ 0 1 • fstCoord 1 +
        polarLinMatrixB κ ρ φ 0 0 • sndCoord 0 + polarLinMatrixB κ ρ φ 0 1 • sndCoord 1)
      (![ρ, φ], ![ρ, φ]) := by
    have hfrac := hasFDerivAt_div_const_real ((hasFDerivAt_const (1 : ℝ) _).fun_sub hρ_sq) 2
    simpa only [polarRhoRHS_apply, Function.comp_apply] using
      ((hfrac.fun_mul hc).fun_mul hsin).congr_fderiv (by
        apply ContinuousLinearMap.ext
        rintro ⟨u, v⟩
        simp [polarLinMatrixA_zero_zero, polarLinMatrixA_zero_one,
          polarLinMatrixB_zero_zero, polarLinMatrixB_zero_one]
        ring)
  have h1 : HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        polarPhiRHS η κ (p.1 0) (p.1 1) (polarSynapticCurrent (p.2 0) (p.2 1)))
      (polarLinMatrixA η κ ρ φ 1 0 • fstCoord 0 + polarLinMatrixA η κ ρ φ 1 1 • fstCoord 1 +
        polarLinMatrixB κ ρ φ 1 0 • sndCoord 0 + polarLinMatrixB κ ρ φ 1 1 • sndCoord 1)
      (![ρ, φ], ![ρ, φ]) := by
    have hrat1d : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) / (2 * r))
        ((ρ ^ 2 - 1) / (2 * ρ ^ 2)) ρ := by
      have hnum : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_pow 2 ρ)
      have hden : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 ρ := by
        simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
      exact (hnum.fun_div hden (mul_ne_zero two_ne_zero hρ)).congr_deriv (by
        field_simp [hρ]; ring)
    have hrat := hrat1d.comp_hasFDerivAt (![ρ, φ], ![ρ, φ]) hx0
    simpa only [polarPhiRHS_apply, Function.comp_apply] using
      ((hc.fun_mul ((hrat.fun_mul hcos).add_const (1 : ℝ))).add_const (2 : ℝ)).congr_fderiv (by
        apply ContinuousLinearMap.ext
        rintro ⟨u, v⟩
        simp [polarLinMatrixA_one_zero, polarLinMatrixA_one_one,
          polarLinMatrixB_one_zero, polarLinMatrixB_one_one]
        ring)
  exact hasFDerivAt_prod_fin2_of_entries h0 h1

/-- State-variable Fréchet derivative of the polar reduced vector field at `![ρ, φ]` (`ρ ≠ 0`)
equals `polarLinMatrixA η κ ρ φ`. -/
theorem hasFDerivAt_polarRHS_state (η κ ρ φ : ℝ) (hρ : ρ ≠ 0) :
    HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ![polarRhoRHS η κ (x 0) (x 1) (polarSynapticCurrent ρ φ),
          polarPhiRHS η κ (x 0) (x 1) (polarSynapticCurrent ρ φ)])
      (Matrix.toLin' (polarLinMatrixA η κ ρ φ)).toContinuousLinearMap ![ρ, φ] := by
  have hin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x, ![ρ, φ]))
      (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) ![ρ, φ] :=
    (hasFDerivAt_id ![ρ, φ]).prodMk (hasFDerivAt_const ![ρ, φ] ![ρ, φ])
  have hcomp := HasFDerivAt.comp (f := fun x : Fin 2 → ℝ ↦ (x, ![ρ, φ])) ![ρ, φ]
    (hasFDerivAt_polarRHS η κ ρ φ hρ) hin
  exact hcomp.congr_fderiv (by ext v i; simp)

/-- Delayed-variable Fréchet derivative of the polar reduced vector field at `![ρ, φ]` equals
`polarLinMatrixB κ ρ φ`. -/
theorem hasFDerivAt_polarRHS_delayed (η κ ρ φ : ℝ) :
    HasFDerivAt
      (fun y : Fin 2 → ℝ ↦
        ![polarRhoRHS η κ ρ φ (polarSynapticCurrent (y 0) (y 1)),
          polarPhiRHS η κ ρ φ (polarSynapticCurrent (y 0) (y 1))])
      (Matrix.toLin' (polarLinMatrixB κ ρ φ)).toContinuousLinearMap ![ρ, φ] := by
  have hI := hasFDerivAt_polarSynapticCurrent ρ φ
  have hc := ((hasFDerivAt_const η ![ρ, φ]).fun_add (hI.const_mul κ)).sub_const (1 : ℝ)
  have h0 : HasFDerivAt
      (fun y : Fin 2 → ℝ ↦ polarRhoRHS η κ ρ φ (polarSynapticCurrent (y 0) (y 1)))
      (polarLinMatrixB κ ρ φ 0 0 • coordProj 0 + polarLinMatrixB κ ρ φ 0 1 • coordProj 1)
      ![ρ, φ] := by
    simpa only [polarRhoRHS_apply] using
      ((hc.const_mul ((1 - ρ ^ 2) / 2)).mul_const (Real.sin φ)).congr_fderiv (by
        ext v; simp [polarLinMatrixB_zero_zero, polarLinMatrixB_zero_one]; ring)
  have h1 : HasFDerivAt
      (fun y : Fin 2 → ℝ ↦ polarPhiRHS η κ ρ φ (polarSynapticCurrent (y 0) (y 1)))
      (polarLinMatrixB κ ρ φ 1 0 • coordProj 0 + polarLinMatrixB κ ρ φ 1 1 • coordProj 1)
      ![ρ, φ] := by
    simpa only [polarPhiRHS_apply] using
      ((hc.mul_const ((1 + ρ ^ 2) / (2 * ρ) * Real.cos φ + 1)).add_const (2 : ℝ)).congr_fderiv (by
        ext v; simp [polarLinMatrixB_one_zero, polarLinMatrixB_one_one]; ring)
  exact hasFDerivAt_fin2_of_entries h0 h1

/-- The top row of `polarLinMatrixB` vanishes whenever `ρ = 1` or `sin φ = 0`. -/
theorem polarLinMatrixB_zero_row_eq_zero {κ ρ φ : ℝ} (h : ρ = 1 ∨ Real.sin φ = 0) (j : Fin 2) :
    polarLinMatrixB κ ρ φ 0 j = 0 := by
  fin_cases j
  · rcases h with rfl | hsin
    · simp
    · simp [hsin]
  · rcases h with rfl | hsin
    · simp
    · simp [hsin]

/-- Simplified rank-one form of `polarLinMatrixB` when `ρ = 1` or `sin φ = 0`. -/
theorem polarLinMatrixB_eq_of_unit_or_real {κ ρ φ : ℝ} (h : ρ = 1 ∨ Real.sin φ = 0) :
    polarLinMatrixB κ ρ φ =
      (κ * (1 + (1 + ρ ^ 2) / (2 * ρ) * Real.cos φ)) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, _ => (0 : ℝ)
          | 1, 0 => polarSynapticCurrentRhoDeriv ρ φ
          | 1, 1 => polarSynapticCurrentPhiDeriv ρ φ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using polarLinMatrixB_zero_row_eq_zero (κ := κ) h 0
  · simpa using polarLinMatrixB_zero_row_eq_zero (κ := κ) h 1
  · simp [mul_assoc]
  · simp [mul_assoc]

/-! ### Characteristic matrix, determinant, and exponential ansatz -/

/-- The 2 × 2 complex characteristic matrix `s I₂ - A - Lval B` in polar coordinates. -/
noncomputable def polarCharMatrix (η κ ρ φ : ℝ) (Lval s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  s • 1 - (polarLinMatrixA η κ ρ φ).map (algebraMap ℝ ℂ) -
    Lval • (polarLinMatrixB κ ρ φ).map (algebraMap ℝ ℂ)

lemma polarCharMatrix_def (η κ ρ φ : ℝ) (Lval s : ℂ) :
    polarCharMatrix η κ ρ φ Lval s =
      s • 1 - (polarLinMatrixA η κ ρ φ).map (algebraMap ℝ ℂ) -
        Lval • (polarLinMatrixB κ ρ φ).map (algebraMap ℝ ℂ) := by
  rfl

/-- Characteristic determinant `det (s I₂ - A - L(τ s) B)` in polar coordinates. -/
noncomputable def polarCharDet (η κ ρ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) : ℂ :=
  (polarCharMatrix η κ ρ φ (L ((τ : ℂ) * s)) s).det

lemma polarCharDet_def (η κ ρ φ : ℝ) (L : ℂ → ℂ) :
    polarCharDet η κ ρ φ L =
      fun (s : ℂ) (τ : ℝ) ↦ (polarCharMatrix η κ ρ φ (L ((τ : ℂ) * s)) s).det := by
  rfl

@[simp]
lemma polarCharDet_apply (η κ ρ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    polarCharDet η κ ρ φ L s τ =
      (polarCharMatrix η κ ρ φ (L ((τ : ℂ) * s)) s).det := by
  rfl

/-- Nontrivial kernel vectors of `polarCharMatrix` exist iff its determinant vanishes. -/
theorem exists_polarCharMatrix_mulVec_eq_zero_iff (η κ ρ φ : ℝ) (Lval s : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (polarCharMatrix η κ ρ φ Lval s).mulVec v = 0) ↔
      (polarCharMatrix η κ ρ φ Lval s).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Exponential-ansatz eigenvector characterization for `polarCharDet`. -/
theorem exists_polarCharDet_eigenvector_iff (η κ ρ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (polarCharMatrix η κ ρ φ (L ((τ : ℂ) * s)) s).mulVec v = 0) ↔
      polarCharDet η κ ρ φ L s τ = 0 :=
  exists_polarCharMatrix_mulVec_eq_zero_iff η κ ρ φ (L ((τ : ℂ) * s)) s

/-- For an admissible delay kernel family, a nonzero exponential mode `t ↦ e^{s t} v` solves the
linearized polar DDE `x'(t) = A x(t) + B (l_τ * x)(t)` (with convergent delay integral) if and
only if `polarCharDet η κ ρ φ (laplaceStieltjes μ) s τ = 0`. -/
theorem exists_exp_ansatz_polar_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {τ : ℝ} (hτ : 0 ≤ τ)
    (η κ ρ φ : ℝ) {s : ℂ} (hs : -σ < ((τ : ℂ) * s).re) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (∀ t : ℝ, Integrable (fun u : ℝ ↦ Complex.exp (s * ((t - u : ℝ) : ℂ)) • v) (l τ)) ∧
        ∀ t : ℝ,
          HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ)) • v)
            (((polarLinMatrixA η κ ρ φ).map (algebraMap ℝ ℂ)).mulVec
                (Complex.exp (s * (t : ℂ)) • v) +
              ((polarLinMatrixB κ ρ φ).map (algebraMap ℝ ℂ)).mulVec
                (∫ u, Complex.exp (s * ((t - u : ℝ) : ℂ)) • v ∂(l τ))) t) ↔
      polarCharDet η κ ρ φ (laplaceStieltjes μ) s τ = 0 := by
  rw [← exists_polarCharDet_eigenvector_iff]
  constructor
  · rintro ⟨v, hv, _, hsol⟩
    exact ⟨v, hv, (exp_ansatz_dde_iff h hτ _ _ v).mp hsol⟩
  · rintro ⟨v, hv, hmv⟩
    exact ⟨v, hv, integrable_exp_ansatz h hτ hs v, (exp_ansatz_dde_iff h hτ _ _ v).mpr hmv⟩

/-! ### Type 1 linearization and characteristic factorization -/

/-- The delay-independent radial eigenvalue `s₁(φ⋆) = 2 tan (φ⋆ / 2)` of a type 1 equilibrium. -/
noncomputable def s1Root (φ : ℝ) : ℝ :=
  2 * Real.tan (φ / 2)

lemma s1Root_def : s1Root = fun φ ↦ 2 * Real.tan (φ / 2) := by
  rfl

@[simp]
lemma s1Root_apply (φ : ℝ) : s1Root φ = 2 * Real.tan (φ / 2) := by
  rfl

/-- Relation `s₁(φ) = -a₁(φ)` between the radial root and the type 1 coefficient. -/
theorem s1Root_eq_neg_a1Coeff (φ : ℝ) : s1Root φ = -a1Coeff φ := by
  simp only [s1Root_apply, a1Coeff_apply]
  ring

private lemma one_add_cos_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos φ := by
  have hcos_half : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul (φ / 2)
  nlinarith

/-- At a type 1 equilibrium, `η + κ I⋆ - 1 = -2 / (1 + cos φ⋆)`. -/
theorem type1_coeff_eq {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ) :
    η + κ * polarSynapticCurrent 1 φ - 1 = -2 / (1 + Real.cos φ) := by
  have hφ := (isType1Equilibrium_iff η κ φ).mp h
  have h1cos : 1 + Real.cos φ ≠ 0 := (one_add_cos_pos_of_mem_Ioo hφ.1).ne'
  have hFn := (isType1Equilibrium_iff_type1EquilFn hφ.1 hφ.2.1).mp h
  rw [type1EquilFn_apply] at hFn
  rw [polarSynapticCurrent_unitCircle, ← hFn]
  field_simp [h1cos]
  ring

/-- At a type 1 equilibrium, the angular polar vector field vanishes at `(1, φ⋆)`. -/
theorem polarPhiRHS_type1_eq_zero {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ) :
    polarPhiRHS η κ 1 φ (polarSynapticCurrent 1 φ) = 0 := by
  have hφ := (isType1Equilibrium_iff η κ φ).mp h
  have h1cos : 1 + Real.cos φ ≠ 0 := (one_add_cos_pos_of_mem_Ioo hφ.1).ne'
  rw [polarPhiRHS_apply, type1_coeff_eq h]
  field_simp [h1cos]
  ring

/-- At a type 1 equilibrium, `-(η + κ I⋆ - 1) sin φ⋆ = s₁(φ⋆) = 2 tan (φ⋆ / 2)`. -/
theorem type1_neg_coeff_mul_sin_eq_s1Root {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ) :
    -(η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ = s1Root φ := by
  have hφ := (isType1Equilibrium_iff η κ φ).mp h
  have hcos_half : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1.1], by linarith [hφ.1.2]⟩).ne'
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (φ / 2)
  have hcos : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul (φ / 2)
    linarith
  rw [type1_coeff_eq h, s1Root_apply, Real.tan_eq_sin_div_cos, hsin, hcos]
  field_simp [hcos_half]

/-- On the unit circle `ρ = 1`, `polarLinMatrixA` is a scalar multiple of the identity matrix. -/
theorem polarLinMatrixA_unitCircle (η κ φ : ℝ) :
    polarLinMatrixA η κ 1 φ =
      (-(η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At a type 1 equilibrium, `polarLinMatrixA η κ 1 φ = s₁(φ⋆) I₂`. -/
theorem polarLinMatrixA_type1 {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ) :
    polarLinMatrixA η κ 1 φ = s1Root φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [polarLinMatrixA_unitCircle, type1_neg_coeff_mul_sin_eq_s1Root h]

/-- Trigonometric identity `(1 + cos φ)(2 sin φ - sin (2 φ)) = 2 sin³ φ`. -/
theorem one_add_cos_mul_two_sin_sub_sin_two_mul (φ : ℝ) :
    (1 + Real.cos φ) * (2 * Real.sin φ - Real.sin (2 * φ)) = 2 * Real.sin φ ^ 3 := by
  rw [Real.sin_two_mul]
  linear_combination -2 * Real.sin φ * Real.sin_sq_add_cos_sq φ

/-- Simplified form of `polarLinMatrixB` on the unit circle `ρ = 1`. -/
theorem polarLinMatrixB_unitCircle (κ φ : ℝ) :
    polarLinMatrixB κ 1 φ =
      (κ * (1 + Real.cos φ)) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, _ => (0 : ℝ)
          | 1, 0 => -2 * Real.cos φ + Real.cos (2 * φ)
          | 1, 1 => 2 * Real.sin φ - Real.sin (2 * φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- On the unit circle, the `(1, 1)` entry of `polarLinMatrixB` equals `b₁(κ, φ)`. -/
theorem polarLinMatrixB_unitCircle_one_one (κ φ : ℝ) :
    polarLinMatrixB κ 1 φ 1 1 = b1Coeff κ φ := by
  rw [polarLinMatrixB_one_one, polarSynapticCurrentPhiDeriv_apply, b1Coeff_apply]
  have h1 : 1 + (1 + (1 : ℝ) ^ 2) / (2 * 1) * Real.cos φ = 1 + Real.cos φ := by ring
  have h2 : 2 * 1 * Real.sin φ - 1 ^ 2 * Real.sin (2 * φ) =
      2 * Real.sin φ - Real.sin (2 * φ) := by ring
  rw [h1, h2, one_add_cos_mul_two_sin_sub_sin_two_mul]
  ring

/-- Factorization of the polar characteristic determinant on the unit circle `ρ = 1`. -/
theorem polarCharDet_unitCircle (η κ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    polarCharDet η κ 1 φ L s τ =
      (s + (((η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ : ℝ) : ℂ)) *
        (s + (((η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ : ℝ) : ℂ) -
          (b1Coeff κ φ : ℂ) * L ((τ : ℂ) * s)) := by
  rw [polarCharDet_apply, Matrix.det_fin_two]
  simp only [polarCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, mul_one, mul_zero, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
    polarLinMatrixA_zero_zero, polarLinMatrixA_zero_one, polarLinMatrixA_one_one,
    polarLinMatrixB_zero_one, polarLinMatrixB_zero_zero]
  rw [polarLinMatrixB_unitCircle_one_one]
  simp only [Complex.coe_algebraMap, one_pow, sub_self, zero_div, zero_mul, mul_zero,
    Complex.ofReal_zero, sub_zero]
  have hA00 : (η + κ * polarSynapticCurrent 1 φ - 1) * -(1 * Real.sin φ) =
      -((η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ) := by ring
  have hA11 : (η + κ * polarSynapticCurrent 1 φ - 1) * -((1 + 1) / 2 * Real.sin φ) =
      -((η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ) := by ring
  rw [hA00, hA11, Complex.ofReal_neg]
  ring

/-- Characteristic determinant factorization at a type 1 equilibrium:
`polarCharDet η κ 1 φ L s τ = (s - s₁(φ⋆)) Δ₁(s, τ)`. -/
theorem polarCharDet_type1_eq {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ)
    (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    polarCharDet η κ 1 φ L s τ = (s - (s1Root φ : ℂ)) * type1CharDelta κ φ L s τ := by
  rw [polarCharDet_unitCircle, type1CharDelta_apply]
  have hs1 : (η + κ * polarSynapticCurrent 1 φ - 1) * Real.sin φ = -s1Root φ := by
    linarith [type1_neg_coeff_mul_sin_eq_s1Root h]
  rw [hs1, Complex.ofReal_neg, s1Root_eq_neg_a1Coeff, Complex.ofReal_neg]
  ring

/-- Root characterization at a type 1 equilibrium: `s` is a characteristic root iff `s = s₁(φ⋆)`
or `Δ₁(s, τ) = 0`. -/
theorem polarCharDet_type1_eq_zero_iff {η κ φ : ℝ} (h : IsType1Equilibrium η κ φ)
    (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    polarCharDet η κ 1 φ L s τ = 0 ↔ s = (s1Root φ : ℂ) ∨ type1CharDelta κ φ L s τ = 0 := by
  rw [polarCharDet_type1_eq h, mul_eq_zero, sub_eq_zero]

/-! ### Type 2 polar linearization and characteristic factorization -/

/-- Polar-to-real identity `|z| cos φ = z` for `φ = if 0 < z then 0 else π`. -/
theorem abs_mul_cos_realAxis (z : ℝ) :
    |z| * Real.cos (if 0 < z then 0 else Real.pi) = z := by
  split_ifs with hz
  · rw [abs_of_pos hz, Real.cos_zero, mul_one]
  · rw [abs_of_nonpos (not_lt.mp hz), Real.cos_pi]
    ring

/-- Polar-coordinate sine vanishes on the real axis (`φ = if 0 < z then 0 else π`). -/
theorem sin_realAxis (z : ℝ) :
    Real.sin (if 0 < z then 0 else Real.pi) = 0 := by
  split_ifs <;> simp

/-- Polar form `|z| exp (i φ) = z` for any real `z` with `φ = if 0 < z then 0 else π`. -/
theorem polar_eq_ofReal (z : ℝ) :
    ((|z| : ℝ) : ℂ) * Complex.exp (Complex.I * ((if 0 < z then 0 else Real.pi : ℝ) : ℂ)) =
      (z : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    sin_realAxis, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul,
    abs_mul_cos_realAxis]

/-- Polar synaptic current on the real axis agrees with `reducedSynapticCurrent (z : ℂ)`. -/
theorem polarSynapticCurrent_realAxis (z : ℝ) :
    polarSynapticCurrent |z| (if 0 < z then 0 else Real.pi) =
      reducedSynapticCurrent (z : ℂ) := by
  rw [← reducedSynapticCurrent_polar, polar_eq_ofReal]

private lemma cos_realAxis_eq_div {z : ℝ} (hz : z ≠ 0) :
    Real.cos (if 0 < z then 0 else Real.pi) = z / |z| := by
  rw [eq_div_iff (abs_ne_zero.mpr hz), mul_comm, abs_mul_cos_realAxis]

private lemma cos_two_mul_realAxis (z : ℝ) :
    Real.cos (2 * (if 0 < z then 0 else Real.pi)) = 1 := by
  split_ifs <;> simp

private lemma sin_two_mul_realAxis (z : ℝ) :
    Real.sin (2 * (if 0 < z then 0 else Real.pi)) = 0 := by
  split_ifs <;> simp

/-- Simplified polar matrix `A` on the real axis for any nonzero `z ∈ ℝ`. -/
theorem polarLinMatrixA_realAxis (η κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    polarLinMatrixA η κ |z| (if 0 < z then 0 else Real.pi) =
      ((η + κ * reducedSynapticCurrent (z : ℂ) - 1) * ((z ^ 2 - 1) / (2 * z * |z|))) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => (0 : ℝ)
          | 0, 1 => -(z ^ 2)
          | 1, 0 => 1
          | 1, 1 => 0 := by
  have habs : |z| ≠ 0 := abs_ne_zero.mpr hz
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sin_realAxis]
  · change polarLinMatrixA η κ |z| _ 0 1 = _
    simp only [polarLinMatrixA_zero_one, polarSynapticCurrent_realAxis, cos_realAxis_eq_div hz,
      hsq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hz, habs]
    ring
  · change polarLinMatrixA η κ |z| _ 1 0 = _
    simp only [polarLinMatrixA_one_zero, polarSynapticCurrent_realAxis, cos_realAxis_eq_div hz,
      hsq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hz, habs]
  · simp [sin_realAxis]

/-- Simplified polar matrix `B` on the real axis for any nonzero `z ∈ ℝ`. -/
theorem polarLinMatrixB_realAxis (κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    polarLinMatrixB κ |z| (if 0 < z then 0 else Real.pi) =
      (κ * ((1 + z) ^ 2 / (2 * |z|)) * (z - 2)) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 1, 0 => (1 : ℝ)
          | _, _ => 0 := by
  have habs : |z| ≠ 0 := abs_ne_zero.mpr hz
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sin_realAxis]
  · simp [sin_realAxis]
  · change polarLinMatrixB κ |z| (if 0 < z then 0 else Real.pi) 1 0 =
      (κ * ((1 + z) ^ 2 / (2 * |z|)) * (z - 2)) * 1
    simp only [polarLinMatrixB_one_zero, polarSynapticCurrentRhoDeriv_apply,
      cos_realAxis_eq_div hz, cos_two_mul_realAxis, hsq, mul_one]
    field_simp [habs]
    rw [hsq]
    ring
  · change polarLinMatrixB κ |z| (if 0 < z then 0 else Real.pi) 1 1 =
      (κ * ((1 + z) ^ 2 / (2 * |z|)) * (z - 2)) * 0
    rw [polarLinMatrixB_one_one, polarSynapticCurrentPhiDeriv_apply, sin_realAxis,
      sin_two_mul_realAxis]
    ring

/-- At any type 2 equilibrium `z ∈ (-1, 1)`, `η + κ I⋆ - 1 = -4 z / (1 + z)²`. -/
theorem type2_coeff_eq {η κ z : ℝ} (h : IsType2Equilibrium η κ z) :
    η + κ * reducedSynapticCurrent (z : ℂ) - 1 = -4 * z / (1 + z) ^ 2 := by
  have hz := (isType2Equilibrium_iff η κ z).mp h
  have h1z : 1 + z ≠ 0 := by linarith [hz.1.1]
  have hFn := (isType2Equilibrium_iff_type2EquilFn hz.1).mp h
  rw [type2EquilFn_apply] at hFn
  rw [reducedSynapticCurrent_ofReal, ← hFn]
  field_simp [h1z]
  ring

/-- At any nonzero type 2 equilibrium `z ∈ (-1, 1) \ {0}`, the polar characteristic determinant
equals `Δ₂(s, τ) = s² + a₂(z) - b₂(κ, z) L(τ s)`. -/
theorem polarCharDet_type2_eq {η κ z : ℝ} (h : IsType2Equilibrium η κ z) (hz : z ≠ 0)
    (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    polarCharDet η κ |z| (if 0 < z then 0 else Real.pi) L s τ =
      type2CharDelta κ z L s τ := by
  have hzI := ((isType2Equilibrium_iff η κ z).mp h).1
  have h1z : 1 + z ≠ 0 := by linarith [hzI.1]
  have habs : |z| ≠ 0 := abs_ne_zero.mpr hz
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  rw [polarCharDet_apply, polarCharMatrix_def, polarLinMatrixA_realAxis η κ hz,
    polarLinMatrixB_realAxis κ hz, Matrix.det_fin_two, type2CharDelta_apply,
    a2Coeff_apply, b2Coeff_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Complex.coe_algebraMap]
  rw [type2_coeff_eq h]
  have hdet_a :
      -((-4 * z / (1 + z) ^ 2 * ((z ^ 2 - 1) / (2 * z * |z|)) * -(z ^ 2)) *
        (-4 * z / (1 + z) ^ 2 * ((z ^ 2 - 1) / (2 * z * |z|)))) =
        4 * ((1 - z) / (1 + z)) ^ 2 := by
    field_simp [hz, h1z, habs]
    rw [hsq]
    ring
  have hdet_b :
      (-4 * z / (1 + z) ^ 2 * ((z ^ 2 - 1) / (2 * z * |z|)) * -(z ^ 2)) *
        (κ * ((1 + z) ^ 2 / (2 * |z|)) * (z - 2)) =
        κ * (1 - z ^ 2) * (2 - z) := by
    field_simp [hz, h1z, habs]
    rw [hsq]
    ring
  have hdet_aC := congrArg (fun r : ℝ ↦ (r : ℂ)) hdet_a
  have hdet_bC := congrArg (fun r : ℝ ↦ (r : ℂ)) hdet_b
  push_cast at hdet_aC hdet_bC ⊢
  linear_combination hdet_aC - L ((τ : ℂ) * s) * hdet_bC

/-! ### Cartesian linearization valid for all `z⋆ ∈ (-1, 1)` including `z⋆ = 0` -/

/-- Instantaneous Cartesian Jacobian matrix `A_cart` of the real-plane form of `reducedComplexRHS`
at a real state `(z, 0)`. -/
noncomputable def cartesianLinMatrixA (η κ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := (η + κ * reducedSynapticCurrent (z : ℂ) + 1) +
    (η + κ * reducedSynapticCurrent (z : ℂ) - 1) * z
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -c
    | 1, 0 => c
    | 1, 1 => 0

lemma cartesianLinMatrixA_def (η κ z : ℝ) :
    cartesianLinMatrixA η κ z =
      let c := (η + κ * reducedSynapticCurrent (z : ℂ) + 1) +
        (η + κ * reducedSynapticCurrent (z : ℂ) - 1) * z
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -c
        | 1, 0 => c
        | 1, 1 => 0 := by
  rfl

@[simp]
lemma cartesianLinMatrixA_zero_zero (η κ z : ℝ) :
    cartesianLinMatrixA η κ z 0 0 = 0 := by
  rfl

@[simp]
lemma cartesianLinMatrixA_zero_one (η κ z : ℝ) :
    cartesianLinMatrixA η κ z 0 1 =
      -((η + κ * reducedSynapticCurrent (z : ℂ) + 1) +
        (η + κ * reducedSynapticCurrent (z : ℂ) - 1) * z) := by
  rfl

@[simp]
lemma cartesianLinMatrixA_one_zero (η κ z : ℝ) :
    cartesianLinMatrixA η κ z 1 0 =
      (η + κ * reducedSynapticCurrent (z : ℂ) + 1) +
        (η + κ * reducedSynapticCurrent (z : ℂ) - 1) * z := by
  rfl

@[simp]
lemma cartesianLinMatrixA_one_one (η κ z : ℝ) :
    cartesianLinMatrixA η κ z 1 1 = 0 := by
  rfl

/-- Delayed Cartesian Jacobian matrix `B_cart` of the real-plane form of `reducedComplexRHS` at a
real state `(z, 0)` (regular at `z = 0`). -/
noncomputable def cartesianLinMatrixB (κ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 => κ * (1 + z) ^ 2 * (z - 2) / 2
    | _, _ => 0

lemma cartesianLinMatrixB_def (κ z : ℝ) :
    cartesianLinMatrixB κ z =
      Matrix.of fun i j ↦
        match i, j with
        | 1, 0 => κ * (1 + z) ^ 2 * (z - 2) / 2
        | _, _ => 0 := by
  rfl

@[simp]
lemma cartesianLinMatrixB_zero_zero (κ z : ℝ) :
    cartesianLinMatrixB κ z 0 0 = 0 := by
  rfl

@[simp]
lemma cartesianLinMatrixB_zero_one (κ z : ℝ) :
    cartesianLinMatrixB κ z 0 1 = 0 := by
  rfl

@[simp]
lemma cartesianLinMatrixB_one_zero (κ z : ℝ) :
    cartesianLinMatrixB κ z 1 0 = κ * (1 + z) ^ 2 * (z - 2) / 2 := by
  rfl

@[simp]
lemma cartesianLinMatrixB_one_one (κ z : ℝ) :
    cartesianLinMatrixB κ z 1 1 = 0 := by
  rfl

private lemma reducedComplexRHS_re_cartesian (η κ x y Ival : ℝ) :
    (reducedComplexRHS η κ ((x : ℂ) + (y : ℂ) * Complex.I) Ival).re =
      -((η + κ * Ival + 1) + (η + κ * Ival - 1) * x) * y := by
  simp only [reducedComplexRHS_apply, sq, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.add_im,
    Complex.mul_im, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

private lemma reducedComplexRHS_im_cartesian (η κ x y Ival : ℝ) :
    (reducedComplexRHS η κ ((x : ℂ) + (y : ℂ) * Complex.I) Ival).im =
      (η + κ * Ival + 1) * x + (η + κ * Ival - 1) * (1 + x ^ 2 - y ^ 2) / 2 := by
  simp only [reducedComplexRHS_apply, sq, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.add_im,
    Complex.mul_im, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

private lemma reducedSynapticCurrent_cartesian (x y : ℝ) :
    reducedSynapticCurrent ((x : ℂ) + (y : ℂ) * Complex.I) =
      3 / 2 - 2 * x + (x ^ 2 - y ^ 2) / 2 := by
  simp [reducedSynapticCurrent_apply]

/-- Joint Fréchet derivative of the real-plane vector field associated with `reducedComplexRHS`
with respect to instantaneous and delayed states `(x, y)` at `(![z, 0], ![z, 0])` for any
`z ∈ ℝ` (including `z = 0`). -/
theorem hasFDerivAt_cartesianRHS (η κ z : ℝ) :
    HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ![(reducedComplexRHS η κ ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)
              (reducedSynapticCurrent ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))).re,
          (reducedComplexRHS η κ ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)
              (reducedSynapticCurrent ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))).im])
      ((Matrix.toLin' (cartesianLinMatrixA η κ z)).toContinuousLinearMap.coprod
        (Matrix.toLin' (cartesianLinMatrixB κ z)).toContinuousLinearMap)
      (![z, 0], ![z, 0]) := by
  have hx0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) (fstCoord 0)
      (![z, 0], ![z, 0]) := (fstCoord 0).hasFDerivAt
  have hx1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) (fstCoord 1)
      (![z, 0], ![z, 0]) := (fstCoord 1).hasFDerivAt
  have hy0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) (sndCoord 0)
      (![z, 0], ![z, 0]) := (sndCoord 0).hasFDerivAt
  have hy1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) (sndCoord 1)
      (![z, 0], ![z, 0]) := (sndCoord 1).hasFDerivAt
  have hy0_sq := (hasDerivAt_pow 2 z).comp_hasFDerivAt (![z, 0], ![z, 0]) hy0
  have hy1_sq := (hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (![z, 0], ![z, 0]) hy1
  have hI : HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        reducedSynapticCurrent ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))
      ((z - 2) • sndCoord 0) (![z, 0], ![z, 0]) := by
    have h := ((hasFDerivAt_const (3 / 2 : ℝ) (![z, 0], ![z, 0])).fun_sub
      (hy0.const_mul (2 : ℝ))).fun_add (hasFDerivAt_div_const_real (hy0_sq.fun_sub hy1_sq) 2)
    simpa only [reducedSynapticCurrent_cartesian, Function.comp_apply] using h.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring)
  have hup := ((hasFDerivAt_const η _).fun_add (hI.const_mul κ)).add_const (1 : ℝ)
  have hdn := ((hasFDerivAt_const η _).fun_add (hI.const_mul κ)).sub_const (1 : ℝ)
  have h0 : HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (reducedComplexRHS η κ ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)
          (reducedSynapticCurrent ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))).re)
      (cartesianLinMatrixA η κ z 0 0 • fstCoord 0 + cartesianLinMatrixA η κ z 0 1 • fstCoord 1 +
        cartesianLinMatrixB κ z 0 0 • sndCoord 0 + cartesianLinMatrixB κ z 0 1 • sndCoord 1)
      (![z, 0], ![z, 0]) := by
    have h := ((hup.fun_add (hdn.fun_mul hx0)).fun_neg).fun_mul hx1
    simpa only [reducedComplexRHS_re_cartesian] using h.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [cartesianLinMatrixA_zero_zero, cartesianLinMatrixA_zero_one,
        cartesianLinMatrixB_zero_zero, cartesianLinMatrixB_zero_one])
  have h1 : HasFDerivAt
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (reducedComplexRHS η κ ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)
          (reducedSynapticCurrent ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))).im)
      (cartesianLinMatrixA η κ z 1 0 • fstCoord 0 + cartesianLinMatrixA η κ z 1 1 • fstCoord 1 +
        cartesianLinMatrixB κ z 1 0 • sndCoord 0 + cartesianLinMatrixB κ z 1 1 • sndCoord 1)
      (![z, 0], ![z, 0]) := by
    have hx0_sq := (hasDerivAt_pow 2 z).comp_hasFDerivAt (![z, 0], ![z, 0]) hx0
    have hx1_sq := (hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (![z, 0], ![z, 0]) hx1
    have h := (hup.fun_mul hx0).fun_add (hasFDerivAt_div_const_real
      (hdn.fun_mul (((hasFDerivAt_const (1 : ℝ) _).fun_add hx0_sq).fun_sub hx1_sq)) 2)
    simpa only [reducedComplexRHS_im_cartesian, Function.comp_apply] using h.congr_fderiv (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [cartesianLinMatrixA_one_zero, cartesianLinMatrixA_one_one,
        cartesianLinMatrixB_one_zero, cartesianLinMatrixB_one_one]
      ring)
  exact hasFDerivAt_prod_fin2_of_entries h0 h1

/-- State-variable Cartesian Fréchet derivative of `reducedComplexRHS` at `![z, 0]`. -/
theorem hasFDerivAt_cartesianRHS_state (η κ z : ℝ) :
    HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ![(reducedComplexRHS η κ ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
              (reducedSynapticCurrent (z : ℂ))).re,
          (reducedComplexRHS η κ ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
              (reducedSynapticCurrent (z : ℂ))).im])
      (Matrix.toLin' (cartesianLinMatrixA η κ z)).toContinuousLinearMap ![z, 0] := by
  have hin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x, ![z, 0]))
      (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) ![z, 0] :=
    (hasFDerivAt_id ![z, 0]).prodMk (hasFDerivAt_const ![z, 0] ![z, 0])
  have hcomp := HasFDerivAt.comp (f := fun x : Fin 2 → ℝ ↦ (x, ![z, 0])) ![z, 0]
    (hasFDerivAt_cartesianRHS η κ z) hin
  simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.ofReal_zero, zero_mul, add_zero] using
    hcomp.congr_fderiv (by ext v i; simp)

/-- Delayed-variable Cartesian Fréchet derivative of `reducedComplexRHS` at `![z, 0]`. -/
theorem hasFDerivAt_cartesianRHS_delayed (η κ z : ℝ) :
    HasFDerivAt
      (fun y : Fin 2 → ℝ ↦
        ![(reducedComplexRHS η κ (z : ℂ)
              (reducedSynapticCurrent ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I))).re,
          (reducedComplexRHS η κ (z : ℂ)
              (reducedSynapticCurrent ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I))).im])
      (Matrix.toLin' (cartesianLinMatrixB κ z)).toContinuousLinearMap ![z, 0] := by
  have hin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (![z, 0], y))
      (ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) ![z, 0] :=
    (hasFDerivAt_const ![z, 0] ![z, 0]).prodMk (hasFDerivAt_id ![z, 0])
  have hcomp := (hasFDerivAt_cartesianRHS η κ z).comp ![z, 0] hin
  simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.ofReal_zero, zero_mul, add_zero] using
    hcomp.congr_fderiv (by ext v i; simp)

/-- The 2 × 2 complex characteristic matrix `s I₂ - A_cart - Lval B_cart` in Cartesian
coordinates. -/
noncomputable def cartesianCharMatrix (η κ z : ℝ) (Lval s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  s • 1 - (cartesianLinMatrixA η κ z).map (algebraMap ℝ ℂ) -
    Lval • (cartesianLinMatrixB κ z).map (algebraMap ℝ ℂ)

lemma cartesianCharMatrix_def (η κ z : ℝ) (Lval s : ℂ) :
    cartesianCharMatrix η κ z Lval s =
      s • 1 - (cartesianLinMatrixA η κ z).map (algebraMap ℝ ℂ) -
        Lval • (cartesianLinMatrixB κ z).map (algebraMap ℝ ℂ) := by
  rfl

/-- Characteristic determinant `det (s I₂ - A_cart - L(τ s) B_cart)` in Cartesian coordinates. -/
noncomputable def cartesianCharDet (η κ z : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) : ℂ :=
  (cartesianCharMatrix η κ z (L ((τ : ℂ) * s)) s).det

lemma cartesianCharDet_def (η κ z : ℝ) (L : ℂ → ℂ) :
    cartesianCharDet η κ z L =
      fun (s : ℂ) (τ : ℝ) ↦ (cartesianCharMatrix η κ z (L ((τ : ℂ) * s)) s).det := by
  rfl

@[simp]
lemma cartesianCharDet_apply (η κ z : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    cartesianCharDet η κ z L s τ =
      (cartesianCharMatrix η κ z (L ((τ : ℂ) * s)) s).det := by
  rfl

/-- Exponential-ansatz eigenvector characterization for `cartesianCharDet`. -/
theorem exists_cartesianCharDet_eigenvector_iff (η κ z : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (cartesianCharMatrix η κ z (L ((τ : ℂ) * s)) s).mulVec v = 0) ↔
      cartesianCharDet η κ z L s τ = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- For an admissible delay kernel family, a nonzero exponential mode `t ↦ e^{s t} v` solves the
linearized Cartesian DDE `x'(t) = A_cart x(t) + B_cart (l_τ * x)(t)` (with convergent delay
integral) if and only if `cartesianCharDet η κ z (laplaceStieltjes μ) s τ = 0`. -/
theorem exists_exp_ansatz_cartesian_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {τ : ℝ} (hτ : 0 ≤ τ)
    (η κ z : ℝ) {s : ℂ} (hs : -σ < ((τ : ℂ) * s).re) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (∀ t : ℝ, Integrable (fun u : ℝ ↦ Complex.exp (s * ((t - u : ℝ) : ℂ)) • v) (l τ)) ∧
        ∀ t : ℝ,
          HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ)) • v)
            (((cartesianLinMatrixA η κ z).map (algebraMap ℝ ℂ)).mulVec
                (Complex.exp (s * (t : ℂ)) • v) +
              ((cartesianLinMatrixB κ z).map (algebraMap ℝ ℂ)).mulVec
                (∫ u, Complex.exp (s * ((t - u : ℝ) : ℂ)) • v ∂(l τ))) t) ↔
      cartesianCharDet η κ z (laplaceStieltjes μ) s τ = 0 := by
  rw [← exists_cartesianCharDet_eigenvector_iff]
  constructor
  · rintro ⟨v, hv, _, hsol⟩
    exact ⟨v, hv, (exp_ansatz_dde_iff h hτ _ _ v).mp hsol⟩
  · rintro ⟨v, hv, hmv⟩
    exact ⟨v, hv, integrable_exp_ansatz h hτ hs v, (exp_ansatz_dde_iff h hτ _ _ v).mpr hmv⟩

/-- At any type 2 equilibrium `z ∈ (-1, 1)` (including `z = 0`), the off-diagonal coefficient of
`cartesianLinMatrixA` simplifies to `2 (1 - z) / (1 + z)`. -/
theorem cartesianLinMatrixA_type2_one_zero {η κ z : ℝ} (h : IsType2Equilibrium η κ z) :
    cartesianLinMatrixA η κ z 1 0 = 2 * (1 - z) / (1 + z) := by
  have hzI := ((isType2Equilibrium_iff η κ z).mp h).1
  have h1z : 1 + z ≠ 0 := by linarith [hzI.1]
  have hc := type2_coeff_eq h
  rw [cartesianLinMatrixA_one_zero]
  have hsum : η + κ * reducedSynapticCurrent (z : ℂ) + 1 =
      (η + κ * reducedSynapticCurrent (z : ℂ) - 1) + 2 := by ring
  rw [hsum, hc]
  field_simp [h1z]
  ring

/-- At any type 2 equilibrium `z ∈ (-1, 1)` (including `z = 0`), the Cartesian characteristic
determinant equals `Δ₂(s, τ) = s² + a₂(z) - b₂(κ, z) L(τ s)`. -/
theorem cartesianCharDet_type2_eq {η κ z : ℝ} (h : IsType2Equilibrium η κ z)
    (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    cartesianCharDet η κ z L s τ = type2CharDelta κ z L s τ := by
  have hzI := ((isType2Equilibrium_iff η κ z).mp h).1
  have h1z : 1 + z ≠ 0 := by linarith [hzI.1]
  have hc10 := cartesianLinMatrixA_type2_one_zero h
  have hc01 : cartesianLinMatrixA η κ z 0 1 = -(2 * (1 - z) / (1 + z)) := by
    rw [cartesianLinMatrixA_zero_one, ← cartesianLinMatrixA_one_zero, hc10]
  rw [cartesianCharDet_apply, cartesianCharMatrix_def, Matrix.det_fin_two, type2CharDelta_apply,
    a2Coeff_apply, b2Coeff_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, mul_one, mul_zero, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Complex.coe_algebraMap,
    cartesianLinMatrixA_zero_zero, cartesianLinMatrixA_one_one,
    cartesianLinMatrixB_zero_zero, cartesianLinMatrixB_zero_one,
    cartesianLinMatrixB_one_zero, cartesianLinMatrixB_one_one]
  rw [hc01, hc10]
  have hdet_a : (2 * (1 - z) / (1 + z)) ^ 2 = 4 * ((1 - z) / (1 + z)) ^ 2 := by
    field_simp [h1z]
    ring
  have hdet_b : -(2 * (1 - z) / (1 + z)) * (κ * (1 + z) ^ 2 * (z - 2) / 2) =
      κ * (1 - z ^ 2) * (2 - z) := by
    field_simp [h1z]
    ring
  have hdet_aC := congrArg (fun r : ℝ ↦ (r : ℂ)) hdet_a
  have hdet_bC := congrArg (fun r : ℝ ↦ (r : ℂ)) hdet_b
  push_cast at hdet_aC hdet_bC ⊢
  linear_combination hdet_aC - L ((τ : ℂ) * s) * hdet_bC

/-- Explicit Cartesian characteristic determinant at the origin `z⋆ = 0`. -/
theorem cartesianCharDet_type2_zero {η κ : ℝ} (h : IsType2Equilibrium η κ 0)
    (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    cartesianCharDet η κ 0 L s τ = s ^ 2 + 4 - (2 * κ : ℂ) * L ((τ : ℂ) * s) := by
  rw [cartesianCharDet_type2_eq h, type2CharDelta_apply, a2Coeff_apply, b2Coeff_apply]
  push_cast
  ring

end Papers.arxiv_2607_17645
