module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases

/-!
# Gradient Estimation and Difference Dynamics for Discrete-Time Multivariable Extremum Seeking

Formalizes shift operators, quadratic static map, dither/demodulator signals, repaired
non-resonance condition, exact gradient-estimate expansion, uniform bounds, Cesàro zero-mean
averaging, and difference dynamics (`TAC2026ROKA_v1.tex`, `arXiv:2607.25223v1`).

## Main declarations
- Shift/map: `shiftForward`, `shiftBackward`, `sampleSignal`, `quadMap`, `quadMap_eq_double_sum`,
  `strictConvexOn_quadMap_of_posDef`, `strictConcaveOn_quadMap_of_neg_posDef`.
- Signals/frequencies: `gainMatrix`, `ditherVec`, `demodVec`, `probingFreq`, `IsNonResonantFreq`,
  `isNonResonantFreq_seven_five`, `source_assumption1_unsatisfiable`.
- Expansion & bounds: `gradEst`, `deltaHessian`, `timeVaryingHessian`, `perturbationVec`,
  `gradEst_eq_expansion`, `gradEst_apply_eq_expansion`,
  `perturbationVec_source_sign_counterexample`, `demodDiff`, `deltaHessianDiff`,
  `perturbationDiff`, `nonAliasing_of_pos_lt_pi`, `norm_*_le`, `*_cesaro_bound`,
  `tendstoUniformly_*_cesaro`.
- Difference dynamics: `gradEst_step_eq`, `controlInput_eq_sub_error`, `controlInput_eq_expansion`,
  `gradEst_step_closedLoop`, `thetaTilde_step_closedLoop`.

## Formalization Notes
1. Assumption 1 (`eq:omega_iNotIn`): unguarded indices unsatisfiable (`n ≥ 1`,
   `source_assumption1_unsatisfiable`); `IsNonResonantFreq` adds `i ≠ j`, `j ≠ k`, `ω'_i ≠ 0`.
2. Perturbation (`eq:Delta_i_20250222_1`): prints `-(1/4)` vs `+(1/4)` on
   `sin((ω_i - ω_j + ω_l) h k)` (`perturbationVec_source_sign_counterexample`).
3. Difference equations (`eq:hatG_20260313_4`, `eq:hatG_20260318_1`): `M̃[k] θ̃[k]` is ill-typed;
   `eq:hatG_20260313_3` gives `ΔH̃*[k] θ̃[k]` (`deltaHessianDiff`).
4. Index bound typo in `eq:y_v3`: printed `N` for `n`; formalized over `Fin n`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25223

open Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### Shift operators and sampling (`def:shiftOperator`) -/

section ShiftOperators
variable {α : Type*}

/-- Forward shift operator `q` acting on `ℤ → α`: `(q f)[k] = f[k + 1]`. -/
def shiftForward (f : ℤ → α) (k : ℤ) : α := f (k + 1)
/-- Definitional unfolding of `shiftForward`. -/
theorem shiftForward_def (f : ℤ → α) : shiftForward f = fun k ↦ f (k + 1) := rfl
@[simp, grind =] theorem shiftForward_apply (f : ℤ → α) (k : ℤ) :
    shiftForward f k = f (k + 1) := rfl
/-- Backward shift operator `q⁻¹` acting on `ℤ → α`: `(q⁻¹ f)[k] = f[k - 1]`. -/
def shiftBackward (f : ℤ → α) (k : ℤ) : α := f (k - 1)
/-- Definitional unfolding of `shiftBackward`. -/
theorem shiftBackward_def (f : ℤ → α) : shiftBackward f = fun k ↦ f (k - 1) := rfl
@[simp, grind =] theorem shiftBackward_apply (f : ℤ → α) (k : ℤ) :
    shiftBackward f k = f (k - 1) := rfl
/-- Uniform sampling of `fₐ : ℝ → α` with period `h`: `f[k] = fₐ(k h)`. -/
def sampleSignal (fₐ : ℝ → α) (h : ℝ) (k : ℤ) : α := fₐ ((k : ℝ) * h)
/-- Definitional unfolding of `sampleSignal`. -/
theorem sampleSignal_def (fₐ : ℝ → α) (h : ℝ) :
    sampleSignal fₐ h = fun k : ℤ ↦ fₐ ((k : ℝ) * h) := rfl
@[simp, grind =] theorem sampleSignal_apply (fₐ : ℝ → α) (h : ℝ) (k : ℤ) :
    sampleSignal fₐ h k = fₐ ((k : ℝ) * h) := rfl
@[simp, grind =] theorem shiftForward_shiftBackward (f : ℤ → α) :
    shiftForward (shiftBackward f) = f := by ext k; simp
@[simp, grind =] theorem shiftBackward_shiftForward (f : ℤ → α) :
    shiftBackward (shiftForward f) = f := by ext k; simp
/-- Forward shift of a sampled continuous-time signal advances time by `h`. -/
theorem shiftForward_sampleSignal (fₐ : ℝ → α) (h : ℝ) (k : ℤ) :
    shiftForward (sampleSignal fₐ h) k = fₐ ((k : ℝ) * h + h) := by simp [add_mul]
/-- Backward shift of a sampled continuous-time signal delays time by `h`. -/
theorem shiftBackward_sampleSignal (fₐ : ℝ → α) (h : ℝ) (k : ℤ) :
    shiftBackward (sampleSignal fₐ h) k = fₐ ((k : ℝ) * h - h) := by simp [sub_mul]

end ShiftOperators

/-! ### Quadratic static map (`eq:y_v2`, `eq:y_v3`) -/

section QuadraticMap
variable {n : ℕ}

/-- Unknown multivariable quadratic static map `Q(θ) = Q* + (1 / 2) (θ - θ*)ᵀ H* (θ - θ*)`. -/
noncomputable def quadMap (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar theta : EuclideanSpace ℝ (Fin n)) : ℝ := QStar + (1 / 2 : ℝ) *
  (WithLp.ofLp (theta - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (theta - thetaStar))
/-- Definitional unfolding of `quadMap`. -/
theorem quadMap_def (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar = fun theta : EuclideanSpace ℝ (Fin n) ↦ QStar + (1 / 2 : ℝ) *
      (WithLp.ofLp (theta - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (theta - thetaStar)) := rfl
@[simp, grind =] theorem quadMap_apply (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar theta = QStar + (1 / 2 : ℝ) *
      (WithLp.ofLp (theta - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (theta - thetaStar)) := rfl
/-- Inner-product representation of `quadMap` via `Matrix.toEuclideanCLM`. -/
theorem quadMap_eq_inner (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar theta = QStar + (1 / 2 : ℝ) *
      ⟪theta - thetaStar, Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (theta - thetaStar)⟫_ℝ := by
  rw [quadMap_apply, Matrix.inner_toEuclideanCLM]
/-- Double-sum component expansion of `quadMap`. -/
theorem quadMap_eq_double_sum (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar theta = QStar + (1 / 2 : ℝ) * ∑ l : Fin n, ∑ m : Fin n,
      HStar l m * (theta l - thetaStar l) * (theta m - thetaStar m) := by
  simp only [quadMap_apply, WithLp.ofLp_sub, dotProduct, Matrix.mulVec, Pi.sub_apply,
    Finset.mul_sum]; congr 2; ext l; congr 1; ext m; ring
@[grind =] theorem quadMap_self (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) : quadMap QStar HStar thetaStar thetaStar = QStar := by
  simp [quadMap_apply]

private lemma posDef_quad_pos {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < WithLp.ofLp x ⬝ᵥ HStar *ᵥ WithLp.ofLp x := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos (fun h ↦ hx (WithLp.ofLp_injective 2 h))
private lemma quadForm_convex_identity (HStar : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    a * (WithLp.ofLp u ⬝ᵥ HStar *ᵥ WithLp.ofLp u) + b * (WithLp.ofLp v ⬝ᵥ HStar *ᵥ WithLp.ofLp v) -
      (WithLp.ofLp (a • u + b • v) ⬝ᵥ HStar *ᵥ WithLp.ofLp (a • u + b • v)) =
      a * b * (WithLp.ofLp (u - v) ⬝ᵥ HStar *ᵥ WithLp.ofLp (u - v)) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  linear_combination (WithLp.ofLp u ⬝ᵥ HStar *ᵥ WithLp.ofLp u) *
      (by linear_combination -a * hab : a - a ^ 2 = a * b) +
    (WithLp.ofLp v ⬝ᵥ HStar *ᵥ WithLp.ofLp v) *
      (by linear_combination -b * hab : b - b ^ 2 = a * b)
/-- When `H*` is positive definite, `quadMap` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadMap_of_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef) (thetaStar : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (quadMap QStar HStar thetaStar) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hxy' : x - thetaStar - (y - thetaStar) ≠ 0 := by simpa [sub_ne_zero] using hxy
  have hid := quadForm_convex_identity HStar (x - thetaStar) (y - thetaStar) hab
  simp only [quadMap_apply, smul_eq_mul]
  rw [show (a • x + b • y) - thetaStar = a • (x - thetaStar) + b • (y - thetaStar) by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination thetaStar i * hab]
  linarith [mul_pos (mul_pos ha hb) (posDef_quad_pos hH hxy'),
    show a * QStar + b * QStar = QStar by linear_combination QStar * hab]
/-- When `H*` is positive definite, `quadMap` is convex on `Set.univ`. -/
theorem convexOn_quadMap_of_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef) (thetaStar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (quadMap QStar HStar thetaStar) :=
  (strictConvexOn_quadMap_of_posDef QStar hH thetaStar).convexOn
/-- When `H*` is positive definite, `thetaStar` is the strict global minimizer of `quadMap`. -/
theorem quadMap_self_lt_of_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef) {thetaStar theta : EuclideanSpace ℝ (Fin n)} (hθ : theta ≠ thetaStar) :
    quadMap QStar HStar thetaStar thetaStar < quadMap QStar HStar thetaStar theta := by
  have := posDef_quad_pos hH (sub_ne_zero.mpr hθ); simp only [quadMap_self, quadMap_apply]; linarith
/-- When `H*` is positive definite, `quadMap` achieves its global minimum at `thetaStar`. -/
theorem quadMap_self_le_of_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef) (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar thetaStar ≤ quadMap QStar HStar thetaStar theta :=
  (eq_or_ne theta thetaStar).elim (· ▸ le_rfl) fun h ↦ (quadMap_self_lt_of_posDef QStar hH h).le
/-- When `-H*` is positive definite (`H* < 0`), `quadMap` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_quadMap_of_neg_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : (-HStar).PosDef) (thetaStar : EuclideanSpace ℝ (Fin n)) :
    StrictConcaveOn ℝ Set.univ (quadMap QStar HStar thetaStar) := by
  have hneg : -quadMap QStar HStar thetaStar = quadMap (-QStar) (-HStar) thetaStar := by
    ext theta; simp [quadMap_apply, Matrix.neg_mulVec, dotProduct_neg]; ring
  rw [← neg_neg (quadMap QStar HStar thetaStar), hneg]
  exact (strictConvexOn_quadMap_of_posDef (-QStar) hH thetaStar).neg
/-- When `-H*` is positive definite, `quadMap` is concave on `Set.univ`. -/
theorem concaveOn_quadMap_of_neg_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : (-HStar).PosDef) (thetaStar : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (quadMap QStar HStar thetaStar) :=
  (strictConcaveOn_quadMap_of_neg_posDef QStar hH thetaStar).concaveOn
/-- When `-H*` is positive definite, `thetaStar` is the strict global maximizer of `quadMap`. -/
theorem quadMap_lt_self_of_neg_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : (-HStar).PosDef) {thetaStar theta : EuclideanSpace ℝ (Fin n)} (hθ : theta ≠ thetaStar) :
    quadMap QStar HStar thetaStar theta < quadMap QStar HStar thetaStar thetaStar := by
  have hlt := quadMap_self_lt_of_posDef (-QStar) hH hθ
  simp only [quadMap_self, quadMap_apply, Matrix.neg_mulVec, dotProduct_neg] at hlt
  simp only [quadMap_self, quadMap_apply]; linarith
/-- When `-H*` is positive definite, `quadMap` achieves its global maximum at `thetaStar`. -/
theorem quadMap_le_self_of_neg_posDef (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : (-HStar).PosDef) (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap QStar HStar thetaStar theta ≤ quadMap QStar HStar thetaStar thetaStar :=
  (eq_or_ne theta thetaStar).elim (· ▸ le_rfl) fun h ↦ (quadMap_lt_self_of_neg_posDef QStar hH h).le
end QuadraticMap

/-! ### Gain matrix, dither, demodulator, and non-resonant frequencies -/
section SignalsAndFrequencies
variable {n : ℕ}
/-- Diagonal feedback/adaptation gain matrix `K = diag(K₁, ..., Kₙ)`. -/
def gainMatrix (K : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal K
/-- Definitional unfolding of `gainMatrix`. -/
theorem gainMatrix_def (K : Fin n → ℝ) : gainMatrix K = Matrix.diagonal K := rfl
@[simp, grind =] theorem gainMatrix_apply (K : Fin n → ℝ) (i j : Fin n) :
    gainMatrix K i j = if i = j then K i else 0 := Matrix.diagonal_apply K i j
/-- `gainMatrix K` is symmetric. -/
theorem isSymm_gainMatrix (K : Fin n → ℝ) : (gainMatrix K).IsSymm := Matrix.isSymm_diagonal K
/-- Sinusoidal dither vector `S[k] = [a₁ sin(ω₁ h k), ..., aₙ sin(ωₙ h k)]ᵀ`. -/
noncomputable def ditherVec (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ a i * Real.sin (ω i * h * k)
/-- Definitional unfolding of `ditherVec`. -/
theorem ditherVec_def (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ditherVec a ω h k = WithLp.toLp 2 fun i ↦ a i * Real.sin (ω i * h * k) := rfl
@[simp, grind =] theorem ditherVec_apply (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) :
    ditherVec a ω h k i = a i * Real.sin (ω i * h * k) := rfl
/-- Uniform Euclidean norm bound on `ditherVec` (`‖S[k]‖ ≤ √(∑ i, a i ^ 2)`). -/
theorem norm_ditherVec_le (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ‖ditherVec a ω h k‖ ≤ Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [ditherVec_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have := Real.abs_sin_le_one (ω i * h * k)
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    nlinarith [abs_nonneg (Real.sin (ω i * h * k)), sq_abs (Real.sin (ω i * h * k))])
/-- Norm bound `‖S[k]‖ ≤ ‖a‖₂`. -/
theorem norm_ditherVec_le_norm (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ‖ditherVec a ω h k‖ ≤ ‖WithLp.toLp 2 a‖ := by
  simpa only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using norm_ditherVec_le a ω h k
/-- Demodulator vector `M[k] = 2 [sin(ω₁ h k) / a₁, ..., sin(ωₙ h k) / aₙ]ᵀ`. -/
noncomputable def demodVec (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.sin (ω i * h * k) / a i
/-- Definitional unfolding of `demodVec`. -/
theorem demodVec_def (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    demodVec a ω h k = WithLp.toLp 2 fun i ↦ 2 * Real.sin (ω i * h * k) / a i := rfl
@[simp, grind =] theorem demodVec_apply (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) :
    demodVec a ω h k i = 2 * Real.sin (ω i * h * k) / a i := rfl
/-- Probing frequencies `ωᵢ = ω'ᵢ ω` from rational multipliers `ω'ᵢ ∈ ℚ` and `ω₀ ∈ ℝ`. -/
def probingFreq (ω₀ : ℝ) (ω' : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (ω' i : ℝ) * ω₀
/-- Definitional unfolding of `probingFreq`. -/
theorem probingFreq_def (ω₀ : ℝ) (ω' : Fin n → ℚ) :
    probingFreq ω₀ ω' = fun i ↦ (ω' i : ℝ) * ω₀ := rfl
@[simp, grind =] theorem probingFreq_apply (ω₀ : ℝ) (ω' : Fin n → ℚ) (i : Fin n) :
    probingFreq ω₀ ω' i = (ω' i : ℝ) * ω₀ := rfl
/-- Repaired non-resonance condition for probing frequencies (Assumption 1), imposing explicit
distinctness `i ≠ j` and `j ≠ k` together with `ω' i ≠ 0`. -/
def IsNonResonantFreq (ω' : Fin n → ℝ) : Prop :=
  (∀ i, ω' i ≠ 0) ∧ (∀ i j, i ≠ j → ω' i ≠ ω' j) ∧
  (∀ i j k, j ≠ k → ω' i ≠ (ω' j + ω' k) / 2) ∧ (∀ i j k, ω' i ≠ ω' j + 2 * ω' k) ∧
  (∀ i k l, ω' i ≠ ω' k + ω' l ∧ ω' i ≠ ω' k - ω' l)
/-- Definitional unfolding of `IsNonResonantFreq`. -/
theorem isNonResonantFreq_def (ω' : Fin n → ℝ) :
    IsNonResonantFreq ω' = ((∀ i, ω' i ≠ 0) ∧ (∀ i j, i ≠ j → ω' i ≠ ω' j) ∧
      (∀ i j k, j ≠ k → ω' i ≠ (ω' j + ω' k) / 2) ∧ (∀ i j k, ω' i ≠ ω' j + 2 * ω' k) ∧
      (∀ i k l, ω' i ≠ ω' k + ω' l ∧ ω' i ≠ ω' k - ω' l)) := rfl
@[simp, grind =] theorem isNonResonantFreq_iff (ω' : Fin n → ℝ) :
    IsNonResonantFreq ω' ↔ (∀ i, ω' i ≠ 0) ∧ (∀ i j, i ≠ j → ω' i ≠ ω' j) ∧
      (∀ i j k, j ≠ k → ω' i ≠ (ω' j + ω' k) / 2) ∧ (∀ i j k, ω' i ≠ ω' j + 2 * ω' k) ∧
      (∀ i k l, ω' i ≠ ω' k + ω' l ∧ ω' i ≠ ω' k - ω' l) := Iff.rfl
/-- Non-resonance is invariant under nonzero scaling of all frequencies. -/
theorem isNonResonantFreq_mul_const_iff {c : ℝ} (hc : c ≠ 0) (ω' : Fin n → ℝ) :
    IsNonResonantFreq (fun i ↦ ω' i * c) ↔ IsNonResonantFreq ω' := by
  simp only [isNonResonantFreq_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun i ↦ left_ne_zero_of_mul (h1 i),
      fun i j hij h ↦ h2 i j hij (by rw [h]), fun i j k hjk h ↦ h3 i j k hjk (by rw [h]; ring),
      fun i j k h ↦ h4 i j k (by rw [h]; ring), fun i k l ↦
        ⟨fun h ↦ (h5 i k l).1 (by rw [h]; ring), fun h ↦ (h5 i k l).2 (by rw [h]; ring)⟩⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun i ↦ mul_ne_zero (h1 i) hc,
      fun i j hij h ↦ h2 i j hij (mul_right_cancel₀ hc h),
      fun i j k hjk h ↦ h3 i j k hjk (mul_right_cancel₀ hc (by linear_combination h)),
      fun i j k h ↦ h4 i j k (mul_right_cancel₀ hc (by linear_combination h)), fun i k l ↦
        ⟨fun h ↦ (h5 i k l).1 (mul_right_cancel₀ hc (by linear_combination h)),
         fun h ↦ (h5 i k l).2 (mul_right_cancel₀ hc (by linear_combination h))⟩⟩⟩
/-- Scaled rational frequencies `probingFreq ω₀ ω'` are non-resonant when `ω₀ ≠ 0`. -/
theorem isNonResonantFreq_probingFreq {ω₀ : ℝ} (hω : ω₀ ≠ 0) (ω' : Fin n → ℚ)
    (hres : IsNonResonantFreq (fun i ↦ (ω' i : ℝ))) : IsNonResonantFreq (probingFreq ω₀ ω') :=
  (isNonResonantFreq_mul_const_iff hω (fun i ↦ (ω' i : ℝ))).mpr hres
/-- Non-resonance forces `2 * ω' i ≠ 0` and `ω' i ± ω' l ≠ 0` for `l ≠ i`. -/
theorem isNonResonantFreq_sum_diff_ne_zero {ω' : Fin n → ℝ} (hres : IsNonResonantFreq ω') :
    (∀ i, 2 * ω' i ≠ 0) ∧ (∀ i l, l ≠ i → ω' i - ω' l ≠ 0) ∧
    (∀ i l, l ≠ i → ω' i + ω' l ≠ 0) :=
  ⟨fun i ↦ mul_ne_zero two_ne_zero (hres.1 i),
    fun i l hli h ↦ hres.2.1 i l hli.symm (sub_eq_zero.mp h),
    fun i l _ h ↦ hres.2.2.2.1 l i l (by linarith)⟩
/-- Concrete non-resonant frequency witness `ω' = [7, 5]ᵀ` from the Section V simulation. -/
theorem isNonResonantFreq_seven_five : IsNonResonantFreq (![7, 5] : Fin 2 → ℝ) := by
  simp only [isNonResonantFreq_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num,
    fun i j k hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hjk <;> norm_num,
    fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num,
    fun i k l ↦ by fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num⟩
/-- Unguarded source Assumption 1 (`∀ i j, ω' i ≠ ω' j`) is unsatisfiable when `0 < n`. -/
theorem source_assumption1_unsatisfiable (hn : 0 < n) (ω' : Fin n → ℝ) :
    ¬ (∀ i j : Fin n, ω' i ≠ ω' j) := fun h ↦ h ⟨0, hn⟩ ⟨0, hn⟩ rfl
end SignalsAndFrequencies

/-! ### Gradient estimate and exact algebraic expansion (`eq:Gi`--`eq:hatG_20240302_2`) -/

section GradientEstimate
variable {n : ℕ}

/-- Gradient estimate vector `Ĝ[k] = M[k] y[k]`, with `i`-th entry `(2 / aᵢ) sin(ωᵢ h k) y[k]`. -/
noncomputable def gradEst (a ω : Fin n → ℝ) (h y : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  y • demodVec a ω h k
/-- Definitional unfolding of `gradEst`. -/
theorem gradEst_def (a ω : Fin n → ℝ) (h y : ℝ) (k : ℤ) :
    gradEst a ω h y k = y • demodVec a ω h k := rfl
@[simp, grind =] theorem gradEst_apply (a ω : Fin n → ℝ) (h y : ℝ) (k : ℤ) (i : Fin n) :
    gradEst a ω h y k i = y * (2 * Real.sin (ω i * h * k) / a i) := rfl

/-- Zero-mean oscillatory Hessian perturbation matrix `ΔH*[k]`. -/
noncomputable def deltaHessian (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ)
    (k : ℤ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
  -HStar i j * Real.cos (2 * ω i * h * k) +
    ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k) -
    ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k)
/-- Definitional unfolding of `deltaHessian`. -/
theorem deltaHessian_def (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    deltaHessian HStar a ω h k = Matrix.of fun i j ↦ -HStar i j * Real.cos (2 * ω i * h * k) +
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k) -
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k) := rfl
@[simp, grind =] theorem deltaHessian_apply (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) (i j : Fin n) : deltaHessian HStar a ω h k i j =
      -HStar i j * Real.cos (2 * ω i * h * k) +
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k) -
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k) := rfl

/-- Time-varying Hessian `H*[k] = H* + ΔH*[k]`. -/
noncomputable def timeVaryingHessian (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : Matrix (Fin n) (Fin n) ℝ := HStar + deltaHessian HStar a ω h k
/-- Definitional unfolding of `timeVaryingHessian`. -/
theorem timeVaryingHessian_def (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ)
    (k : ℤ) : timeVaryingHessian HStar a ω h k = HStar + deltaHessian HStar a ω h k := rfl
@[simp, grind =] theorem timeVaryingHessian_apply (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i j : Fin n) :
    timeVaryingHessian HStar a ω h k i j = HStar i j + deltaHessian HStar a ω h k i j := rfl

/-- Repaired oscillatory perturbation vector `δ[k]`, using `+(1/4)` on the
`sin((ωᵢ - ωⱼ + ωₗ) h k)` double sum. -/
noncomputable def perturbationVec (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
  2 * QStar / a i * Real.sin (ω i * h * k) + (1 / 4 : ℝ) * ∑ j, ∑ l, HStar j l * (a j * a l / a i) *
    (Real.sin ((ω i + ω j - ω l) * h * k) + Real.sin ((ω i - ω j + ω l) * h * k) -
      Real.sin ((ω i + ω j + ω l) * h * k) - Real.sin ((ω i - ω j - ω l) * h * k))
/-- Definitional unfolding of `perturbationVec`. -/
theorem perturbationVec_def (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : perturbationVec QStar HStar a ω h k = WithLp.toLp 2 fun i ↦
      2 * QStar / a i * Real.sin (ω i * h * k) + (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a i) * (Real.sin ((ω i + ω j - ω l) * h * k) +
          Real.sin ((ω i - ω j + ω l) * h * k) - Real.sin ((ω i + ω j + ω l) * h * k) -
          Real.sin ((ω i - ω j - ω l) * h * k)) := rfl
@[simp, grind =] theorem perturbationVec_apply (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) : perturbationVec QStar HStar a ω h k i =
      2 * QStar / a i * Real.sin (ω i * h * k) + (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a i) * (Real.sin ((ω i + ω j - ω l) * h * k) +
          Real.sin ((ω i - ω j + ω l) * h * k) - Real.sin ((ω i + ω j + ω l) * h * k) -
          Real.sin ((ω i - ω j - ω l) * h * k)) := rfl

private lemma symm_dotProduct_mulVec {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

private lemma two_sin_sq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
  rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq x]; ring
private lemma two_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring
private lemma three_sin_mul (x y z : ℝ) : Real.sin x * Real.sin y * Real.sin z =
    (1 / 4 : ℝ) * (Real.sin (x + y - z) + Real.sin (x - y + z) -
      Real.sin (x + y + z) - Real.sin (x - y - z)) := by
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]; ring

/-- Componentwise algebraic expansion of `Ĝᵢ[k]` for a quadratic static map with symmetric
Hessian `H*` and `aᵢ ≠ 0`. -/
theorem gradEst_apply_eq_expansion (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) :
    gradEst a ω h (quadMap QStar HStar thetaStar (thetaHat + ditherVec a ω h k)) k i =
      Real.sin (ω i * h * k) / a i *
        (WithLp.ofLp (thetaHat - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (thetaHat - thetaStar)) +
      ∑ j : Fin n, timeVaryingHessian HStar a ω h k i j * (thetaHat j - thetaStar j) +
      perturbationVec QStar HStar a ω h k i := by
  set t := thetaHat - thetaStar; set s : Fin n → ℝ := fun r ↦ a r * Real.sin (ω r * h * k)
  have hy : quadMap QStar HStar thetaStar (thetaHat + ditherVec a ω h k) =
      QStar + (1 / 2 : ℝ) * (WithLp.ofLp t ⬝ᵥ HStar *ᵥ WithLp.ofLp t) +
      ∑ j, ∑ l, HStar l j * s l * t j + (1 / 2 : ℝ) * ∑ j, ∑ l, HStar j l * s j * s l := by
    rw [quadMap_eq_double_sum, show ∑ l, ∑ m, HStar l m *
        ((thetaHat + ditherVec a ω h k) l - thetaStar l) *
        ((thetaHat + ditherVec a ω h k) m - thetaStar m) = (∑ l, ∑ m, HStar l m * t l * t m) +
        (∑ l, ∑ m, HStar l m * t l * s m) + (∑ l, ∑ m, HStar l m * s l * t m) +
        (∑ l, ∑ m, HStar l m * s l * s m) by
      simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ by
          simp only [t, s, PiLp.add_apply, PiLp.sub_apply, ditherVec_apply]; ring,
      show ∑ l, ∑ m, HStar l m * t l * t m = WithLp.ofLp t ⬝ᵥ HStar *ᵥ WithLp.ofLp t by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring,
      show ∑ l, ∑ m, HStar l m * t l * s m = ∑ j, ∑ l, HStar l j * s l * t j from
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hH.apply l m]; ring,
      show ∑ l, ∑ m, HStar l m * s l * t m = ∑ j, ∑ l, HStar l j * s l * t j from Finset.sum_comm]
    ring
  have hlin : (∑ j, ∑ l, HStar l j * s l * t j) * (2 * Real.sin (ω i * h * k) / a i) =
      ∑ j : Fin n, timeVaryingHessian HStar a ω h k i j * t j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ l, HStar l j * s l * t j) * (2 * Real.sin (ω i * h * k) / a i) =
        (∑ l, HStar l j * s l * (2 * Real.sin (ω i * h * k) / a i)) * t j by
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    congr 1; rw [timeVaryingHessian_apply, deltaHessian_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      show HStar i j * s i * (2 * Real.sin (ω i * h * k) / a i) =
        HStar i j - HStar i j * Real.cos (2 * ω i * h * k) by
        dsimp only [s]; rw [show HStar i j * (a i * Real.sin (ω i * h * k)) *
            (2 * Real.sin (ω i * h * k) / a i) =
          HStar i j * (a i / a i) * (2 * Real.sin (ω i * h * k) ^ 2) by ring, div_self (ha i),
          two_sin_sq, show 2 * (ω i * h * k) = 2 * ω i * h * k by ring]; ring,
      show ∑ l ∈ Finset.univ.erase i, HStar l j * s l * (2 * Real.sin (ω i * h * k) / a i) =
        ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k) -
        ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k) by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [s]; rw [show HStar l j * (a l * Real.sin (ω l * h * k)) *
            (2 * Real.sin (ω i * h * k) / a i) = HStar l j * (a l / a i) *
          (2 * Real.sin (ω i * h * k) * Real.sin (ω l * h * k)) by ring, two_sin_mul_sin,
          show ω i * h * k - ω l * h * k = (ω i - ω l) * h * k by ring,
          show ω i * h * k + ω l * h * k = (ω i + ω l) * h * k by ring]; ring]; ring
  have hpert : (QStar + (1 / 2 : ℝ) * ∑ j, ∑ l, HStar j l * s j * s l) *
      (2 * Real.sin (ω i * h * k) / a i) = perturbationVec QStar HStar a ω h k i := by
    rw [perturbationVec_apply, add_mul]; refine congrArg₂ (· + ·) (by ring) ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [s]; rw [show (1 / 2 : ℝ) * (HStar j l * (a j * Real.sin (ω j * h * k)) *
        (a l * Real.sin (ω l * h * k)) * (2 * Real.sin (ω i * h * k) / a i)) =
      HStar j l * (a j * a l / a i) *
        (Real.sin (ω i * h * k) * Real.sin (ω j * h * k) * Real.sin (ω l * h * k)) by ring,
      three_sin_mul, show ω i * h * k + ω j * h * k - ω l * h * k = (ω i + ω j - ω l) * h * k by
        ring, show ω i * h * k - ω j * h * k + ω l * h * k = (ω i - ω j + ω l) * h * k by ring,
      show ω i * h * k + ω j * h * k + ω l * h * k = (ω i + ω j + ω l) * h * k by ring,
      show ω i * h * k - ω j * h * k - ω l * h * k = (ω i - ω j - ω l) * h * k by ring]; ring
  rw [gradEst_apply, hy, show (QStar + 1 / 2 * (WithLp.ofLp t ⬝ᵥ HStar *ᵥ WithLp.ofLp t) +
        ∑ j, ∑ l, HStar l j * s l * t j + 1 / 2 * ∑ j, ∑ l, HStar j l * s j * s l) *
        (2 * Real.sin (ω i * h * k) / a i) =
      1 / 2 * (WithLp.ofLp t ⬝ᵥ HStar *ᵥ WithLp.ofLp t) * (2 * Real.sin (ω i * h * k) / a i) +
      (∑ j, ∑ l, HStar l j * s l * t j) * (2 * Real.sin (ω i * h * k) / a i) +
      (QStar + 1 / 2 * ∑ j, ∑ l, HStar j l * s j * s l) * (2 * Real.sin (ω i * h * k) / a i) by
    ring, hlin, hpert]
  simp only [t, PiLp.sub_apply]; ring
/-- Vector algebraic expansion of the gradient estimate `Ĝ[k]` in `EuclideanSpace ℝ (Fin n)`. -/
theorem gradEst_eq_expansion (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    gradEst a ω h (quadMap QStar HStar thetaStar (thetaHat + ditherVec a ω h k)) k =
      ((1 / 2 : ℝ) * (WithLp.ofLp (thetaHat - thetaStar) ⬝ᵥ
        HStar *ᵥ WithLp.ofLp (thetaHat - thetaStar))) • demodVec a ω h k +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (timeVaryingHessian HStar a ω h k) (thetaHat - thetaStar) +
      perturbationVec QStar HStar a ω h k := by
  ext i; have hcomp := gradEst_apply_eq_expansion QStar hH thetaStar thetaHat ha ω h k i
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (timeVaryingHessian HStar a ω h k)
      (thetaHat - thetaStar)) i =
      ∑ j : Fin n, timeVaryingHessian HStar a ω h k i j * (thetaHat j - thetaStar j) := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (Matrix.ofLp_toEuclideanCLM
      (timeVaryingHessian HStar a ω h k) (thetaHat - thetaStar)) i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, demodVec_apply]; rw [hmul, hcomp]; ring
/-- Counterexample refuting the minus sign printed in `eq:Delta_i_20250222_1` at `n = 1`. -/
theorem perturbationVec_source_sign_counterexample :
    let a : Fin 1 → ℝ := ![1]; let ω : Fin 1 → ℝ := ![1]
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let h : ℝ := Real.pi / 2; let k : ℤ := 1
    gradEst a ω h (quadMap 0 HStar 0 (0 + ditherVec a ω h k)) k 0 ≠
      (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 + ω j - ω l) * h * k) -
      (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 - ω j + ω l) * h * k) -
      (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 + ω j + ω l) * h * k) -
      (1 / 4 : ℝ) * ∑ j, ∑ l,
        HStar j l * (a j * a l / a 0) * Real.sin ((ω 0 - ω j - ω l) * h * k) := by
  simp only [gradEst_apply, quadMap_apply, Matrix.of_apply, ditherVec_apply, Fin.sum_univ_one,
    Fin.isValue, Matrix.cons_val_zero, sub_zero, zero_add, dotProduct, Matrix.mulVec, one_mul,
    mul_one, Int.cast_one]
  norm_num [show (1 + 1 + 1 : ℝ) * (Real.pi / 2) = 3 * (Real.pi / 2) by ring,
    show (1 - 1 - 1 : ℝ) * (Real.pi / 2) = -(Real.pi / 2) by ring, Real.sin_pi_div_two,
    show Real.sin (3 * (Real.pi / 2)) = -1 by
      rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]]

end GradientEstimate

/-! ### Forward differences, uniform bounds, and uniform-in-offset Cesàro zero-mean -/

section AveragingProperties
variable {n : ℕ}

/-- Forward difference `M̃[k] = M[k + 1] - M[k]` of the demodulator vector. -/
noncomputable def demodDiff (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  demodVec a ω h (k + 1) - demodVec a ω h k
/-- Definitional unfolding of `demodDiff`. -/
theorem demodDiff_def (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    demodDiff a ω h k = demodVec a ω h (k + 1) - demodVec a ω h k := rfl
@[simp, grind =] theorem demodDiff_apply (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) :
    demodDiff a ω h k i = demodVec a ω h (k + 1) i - demodVec a ω h k i := rfl
/-- `demodDiff` expressed using `shiftForward`. -/
theorem demodDiff_eq_shiftForward (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    demodDiff a ω h k = shiftForward (demodVec a ω h) k - demodVec a ω h k := rfl
/-- Forward difference `ΔH̃*[k] = ΔH*[k + 1] - ΔH*[k]` of the oscillatory Hessian perturbation. -/
noncomputable def deltaHessianDiff (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  deltaHessian HStar a ω h (k + 1) - deltaHessian HStar a ω h k
/-- Definitional unfolding of `deltaHessianDiff`. -/
theorem deltaHessianDiff_def (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ)
    (k : ℤ) : deltaHessianDiff HStar a ω h k =
      deltaHessian HStar a ω h (k + 1) - deltaHessian HStar a ω h k := rfl
@[simp, grind =] theorem deltaHessianDiff_apply (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i j : Fin n) : deltaHessianDiff HStar a ω h k i j =
      deltaHessian HStar a ω h (k + 1) i j - deltaHessian HStar a ω h k i j := rfl
/-- `deltaHessianDiff` expressed using `shiftForward`. -/
theorem deltaHessianDiff_eq_shiftForward (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : deltaHessianDiff HStar a ω h k =
      shiftForward (deltaHessian HStar a ω h) k - deltaHessian HStar a ω h k := rfl
/-- Forward difference `δ̃[k] = δ[k + 1] - δ[k]` of the perturbation vector. -/
noncomputable def perturbationDiff (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  perturbationVec QStar HStar a ω h (k + 1) - perturbationVec QStar HStar a ω h k
/-- Definitional unfolding of `perturbationDiff`. -/
theorem perturbationDiff_def (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) (k : ℤ) : perturbationDiff QStar HStar a ω h k =
      perturbationVec QStar HStar a ω h (k + 1) - perturbationVec QStar HStar a ω h k := rfl
@[simp, grind =] theorem perturbationDiff_apply (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) (i : Fin n) : perturbationDiff QStar HStar a ω h k i =
      perturbationVec QStar HStar a ω h (k + 1) i - perturbationVec QStar HStar a ω h k i := rfl
/-- `perturbationDiff` expressed using `shiftForward`. -/
theorem perturbationDiff_eq_shiftForward (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) : perturbationDiff QStar HStar a ω h k =
      shiftForward (perturbationVec QStar HStar a ω h) k -
        perturbationVec QStar HStar a ω h k := rfl

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [Real.norm_eq_abs] using norm_sub_le a b
private lemma abs_sub4_le (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_sub_le_add (a + b - c) d, abs_sub_le_add (a + b) c, abs_add_le a b]
private lemma abs_sin4_le (a b c d : ℝ) :
    |Real.sin a + Real.sin b - Real.sin c - Real.sin d| ≤ 4 :=
  (abs_sub4_le _ _ _ _).trans <| by
    linarith [Real.abs_sin_le_one a, Real.abs_sin_le_one b,
      Real.abs_sin_le_one c, Real.abs_sin_le_one d]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 := Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have h2 := hf a (Finset.mem_insert_self a s)
    nlinarith [ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private lemma norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ (Fin n)) {B : Fin n → ℝ}
    (hv : ∀ i, |v i| ≤ B i) : ‖v‖ ≤ ∑ i : Fin n, B i := by
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B i := fun i _ ↦ (abs_nonneg _).trans (hv i)
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg hB, (Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (v i)) (hB i (Finset.mem_univ i))).mpr (hv i)).trans
    (sum_sq_le_sq_sum Finset.univ hB)⟩

private lemma l2_opNorm_le_of_entry_abs_le {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) : ‖A‖ ≤ (n : ℝ) * M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i, (∑ j, A i j * x j) ^ 2
      ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    _ ≤ ∑ _i : Fin n, ((n : ℝ) * M ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        exact (Finset.sum_le_sum fun j _ ↦ by simpa [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (A i j)) hM).mpr (hA i j)).trans (by simp [nsmul_eq_mul])
    _ = ((n : ℝ) * M * ‖x‖) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- Uniform Euclidean norm bound on `demodVec`. -/
theorem norm_demodVec_le (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ‖demodVec a ω h k‖ ≤ Real.sqrt (∑ i : Fin n, (2 / a i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [demodVec_apply, Real.norm_eq_abs, sq_abs]
  have := Real.abs_sin_le_one (ω i * h * k)
  rw [show (2 * Real.sin (ω i * h * k) / a i) ^ 2 = (2 / a i) ^ 2 * Real.sin (ω i * h * k) ^ 2 by
    ring]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    nlinarith [abs_nonneg (Real.sin (ω i * h * k)), sq_abs (Real.sin (ω i * h * k))])
/-- Uniform Euclidean norm bound on `demodDiff`. -/
theorem norm_demodDiff_le (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ‖demodDiff a ω h k‖ ≤ 2 * Real.sqrt (∑ i : Fin n, (2 / a i) ^ 2) :=
  (norm_sub_le _ _).trans (by linarith [norm_demodVec_le a ω h (k + 1), norm_demodVec_le a ω h k])
/-- Uniform `L2Operator` norm boundedness of `deltaHessian`. -/
theorem norm_deltaHessian_le (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ k : ℤ, ‖deltaHessian HStar a ω h k‖ ≤ C := by
  let g (r s : Fin n) := |HStar r s| + 2 * ∑ l, |HStar l s * (a l / a r)|
  let M : ℝ := ∑ r, ∑ s, g r s
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by positivity
  refine ⟨(n : ℝ) * M, by positivity, fun k ↦ l2_opNorm_le_of_entry_abs_le hM fun i j ↦ ?_⟩
  have hcos : ∀ φ : Fin n → ℝ, |∑ l ∈ Finset.univ.erase i,
      HStar l j * (a l / a i) * Real.cos (φ l)| ≤ ∑ l, |HStar l j * (a l / a i)| := fun φ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        (fun _ _ _ ↦ abs_nonneg _)))
  have hloc : |deltaHessian HStar a ω h k i j| ≤ g i j := by
    rw [deltaHessian_apply]; dsimp only [g]
    linarith [abs_sub_le_add (-HStar i j * Real.cos (2 * ω i * h * k) +
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k)),
      abs_add_le (-HStar i j * Real.cos (2 * ω i * h * k))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k)),
      show |-HStar i j * Real.cos (2 * ω i * h * k)| ≤ |HStar i j| by
        rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _),
      hcos (fun l ↦ (ω i - ω l) * h * k), hcos (fun l ↦ (ω i + ω l) * h * k)]
  exact hloc.trans ((Finset.single_le_sum (f := g i) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ s, g r s)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)))
/-- Uniform `L2Operator` norm boundedness of `deltaHessianDiff`. -/
theorem norm_deltaHessianDiff_le (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ k : ℤ, ‖deltaHessianDiff HStar a ω h k‖ ≤ C := by
  obtain ⟨C, _, hb⟩ := norm_deltaHessian_le HStar a ω h
  exact ⟨2 * C, by linarith [hb 0, norm_nonneg (deltaHessian HStar a ω h 0)],
    fun k ↦ (norm_sub_le _ _).trans (by linarith [hb (k + 1), hb k])⟩
/-- Uniform Euclidean norm boundedness of `perturbationVec`. -/
theorem norm_perturbationVec_le (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ k : ℤ, ‖perturbationVec QStar HStar a ω h k‖ ≤ C := by
  let B : Fin n → ℝ := fun i ↦ |2 * QStar / a i| + ∑ j, ∑ l, |HStar j l * (a j * a l / a i)|
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ by positivity, fun k ↦
    norm_euclidean_le_sum_abs _ fun i ↦ ?_⟩
  rw [perturbationVec_apply]; dsimp only [B]
  have h1 : |2 * QStar / a i * Real.sin (ω i * h * k)| ≤ |2 * QStar / a i| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hs : |∑ j, ∑ l, HStar j l * (a j * a l / a i) *
      (Real.sin ((ω i + ω j - ω l) * h * k) + Real.sin ((ω i - ω j + ω l) * h * k) -
       Real.sin ((ω i + ω j + ω l) * h * k) - Real.sin ((ω i - ω j - ω l) * h * k))| ≤
      4 * ∑ j, ∑ l, |HStar j l * (a j * a l / a i)| := by
    simpa only [Finset.mul_sum] using (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (abs_sin4_le _ _ _ _) (abs_nonneg _)))
  linarith
/-- Uniform Euclidean norm boundedness of `perturbationDiff`. -/
theorem norm_perturbationDiff_le (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ k : ℤ, ‖perturbationDiff QStar HStar a ω h k‖ ≤ C := by
  obtain ⟨C, _, hb⟩ := norm_perturbationVec_le QStar HStar a ω h
  exact ⟨2 * C, by linarith [hb 0, norm_nonneg (perturbationVec QStar HStar a ω h 0)],
    fun k ↦ (norm_sub_le _ _).trans (by linarith [hb (k + 1), hb k])⟩
/-- Positivity, pairwise distinctness, and `ωᵢ h < π` imply discrete non-aliasing. -/
theorem nonAliasing_of_pos_lt_pi {ω : Fin n → ℝ} {h : ℝ} (hh : 0 < h) (hω : ∀ i, 0 < ω i)
    (hdist : ∀ i j, i ≠ j → ω i ≠ ω j) (hlt : ∀ i, ω i * h < Real.pi) :
    (∀ i (m : ℤ), 2 * ω i * h ≠ m * (2 * Real.pi)) ∧
    (∀ i l, l ≠ i → ∀ m : ℤ, (ω i - ω l) * h ≠ m * (2 * Real.pi)) ∧
    (∀ i l, l ≠ i → ∀ m : ℤ, (ω i + ω l) * h ≠ m * (2 * Real.pi)) := by
  have no2pi : ∀ {x : ℝ}, x ≠ 0 → |x| < 2 * Real.pi → ∀ m : ℤ, x ≠ m * (2 * Real.pi) := by
    intro x hx hbx m hm
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith [Real.pi_pos, neg_lt_of_abs_lt hbx]
    · simp only [Int.cast_zero, zero_mul] at hm; exact hx hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [Real.pi_pos, lt_of_abs_lt hbx]
  refine ⟨fun i m ↦ no2pi (by positivity [hω i])
      (by rw [abs_of_pos (by positivity [hω i])]; linarith [hlt i]) m,
    fun i l hli m ↦ no2pi (mul_ne_zero (sub_ne_zero.mpr (hdist i l hli.symm)) hh.ne')
      (abs_lt.mpr ⟨by have := mul_pos (hω i) hh; linarith [Real.pi_pos, hlt l],
        by have := mul_pos (hω l) hh; linarith [Real.pi_pos, hlt i]⟩) m,
    fun i l _ m ↦ no2pi (mul_pos (add_pos (hω i) (hω l)) hh).ne'
      (by rw [abs_of_pos (mul_pos (add_pos (hω i) (hω l)) hh)]; linarith [hlt i, hlt l]) m⟩
private lemma abs_sum_range_sin_mul_le (θ : ℝ) (s : ℤ) (N : ℕ) :
    |∑ r ∈ Finset.range N, Real.sin (θ * ((s + r : ℤ) : ℝ))| ≤ (|Real.sin (θ / 2)|)⁻¹ := by
  by_cases hs : Real.sin (θ / 2) = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs; have hθ : θ = m * (2 * Real.pi) := by linarith
    have hz : ∀ r : ℕ, Real.sin (θ * ((s + r : ℤ) : ℝ)) = 0 := fun r ↦ by
      rw [hθ, show (m : ℝ) * (2 * Real.pi) * ((s + r : ℤ) : ℝ) =
        ((2 * (m * (s + r)) : ℤ) : ℝ) * Real.pi by push_cast; ring]; exact Real.sin_int_mul_pi _
    simp_rw [hz]; simp [hs]
  · have hθ : ∀ m : ℤ, θ ≠ m * (2 * Real.pi) := fun m hm ↦ hs <| by
      rw [hm, show (m : ℝ) * (2 * Real.pi) / 2 = m * Real.pi by ring]; exact Real.sin_int_mul_pi m
    simp_rw [show ∀ r : ℕ, θ * ((s + r : ℤ) : ℝ) = θ * r + θ * s by intro r; push_cast; ring]
    rw [Real.sum_sin N hθ (θ * s), abs_div, abs_mul, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _))
private lemma abs_sum_range_cos_mul_le {θ : ℝ} (hθ : ∀ m : ℤ, θ ≠ m * (2 * Real.pi))
    (s : ℤ) (N : ℕ) :
    |∑ r ∈ Finset.range N, Real.cos (θ * ((s + r : ℤ) : ℝ))| ≤ (|Real.sin (θ / 2)|)⁻¹ := by
  simp_rw [show ∀ r : ℕ, θ * ((s + r : ℤ) : ℝ) = θ * r + θ * s by intro r; push_cast; ring]
  rw [Real.sum_cos N hθ (θ * s), abs_div, abs_mul, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _))
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_cos_le_one _))
private lemma abs_erase_cos_cesaro_le (HStar : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (i j : Fin n) (s : ℤ) (N : ℕ) (ψ : Fin n → ℝ)
    (hψ : ∀ l ∈ Finset.univ.erase i, ∀ m : ℤ, ψ l ≠ m * (2 * Real.pi)) :
    |∑ r ∈ Finset.range N, ∑ l ∈ Finset.univ.erase i,
        HStar l j * (a l / a i) * Real.cos (ψ l * ((s + r : ℤ) : ℝ))| ≤
      ∑ l ∈ Finset.univ.erase i, |HStar l j * (a l / a i)| * (|Real.sin (ψ l / 2)|)⁻¹ := by
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  rw [← Finset.mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sum_range_cos_mul_le (hψ l hl) s N) (abs_nonneg _)
private lemma tendstoUniformly_cesaro_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℤ → E} {C : ℝ} (hF : ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, F (s + r)‖ ≤ C / N) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦ ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, F (s + r))
      (fun _ ↦ 0) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN s ↦ ?_⟩
  have hNp : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_right N₀ 1).trans hN)
  have hNg : C / ε < N := lt_of_lt_of_le hN₀ (by exact_mod_cast (le_max_left N₀ 1).trans hN)
  rw [dist_zero_left]; refine (hF s N hNp).trans_lt ?_
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hNp)]; rw [div_lt_iff₀ hε] at hNg; linarith
/-- Reindexing identity between `∑ k ∈ Ioc s (s + N), F k` and `∑ r ∈ range N, F (s + 1 + r)`. -/
theorem sum_Ioc_add_nat_eq_sum_range {E : Type*} [AddCommMonoid E] (F : ℤ → E) (s : ℤ)
    (N : ℕ) : ∑ k ∈ Finset.Ioc s (s + N), F k = ∑ r ∈ Finset.range N, F (s + 1 + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Ioc s (s + ((N + 1 : ℕ) : ℤ)) =
        insert (s + 1 + (N : ℤ)) (Finset.Ioc s (s + (N : ℤ))) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and, not_le]; intro _; omega),
      ih, Finset.sum_range_succ, add_comm]
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `demodVec`. -/
theorem demodVec_cesaro_bound (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, demodVec a ω h (s + r)‖ ≤ C / N := by
  let B : Fin n → ℝ := fun i ↦ |2 / a i| * (|Real.sin (ω i * h / 2)|)⁻¹
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ by positivity, fun s N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (norm_euclidean_le_sum_abs _ fun i ↦ ?_) hNp.le
  rw [WithLp.ofLp_sum, Finset.sum_apply, show ∑ r ∈ Finset.range N, demodVec a ω h (s + r) i =
      (2 / a i) * ∑ r ∈ Finset.range N, Real.sin (ω i * h * ((s + r : ℤ) : ℝ)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp only [demodVec_apply]; ring]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sum_range_sin_mul_le (ω i * h) s N) (abs_nonneg _)
/-- Uniform-in-offset Cesàro zero-mean convergence of `demodVec`. -/
theorem tendstoUniformly_demodVec_cesaro (a ω : Fin n → ℝ) (h : ℝ) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, demodVec a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound (demodVec_cesaro_bound a ω h).choose_spec.2
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `deltaHessian` under discrete non-aliasing. -/
theorem deltaHessian_cesaro_bound (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ) (h : ℝ)
    (h2 : ∀ i (m : ℤ), 2 * ω i * h ≠ m * (2 * Real.pi))
    (hsub : ∀ i l, l ≠ i → ∀ m : ℤ, (ω i - ω l) * h ≠ m * (2 * Real.pi))
    (hadd : ∀ i l, l ≠ i → ∀ m : ℤ, (ω i + ω l) * h ≠ m * (2 * Real.pi)) :
    ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, deltaHessian HStar a ω h (s + r)‖ ≤ C / N := by
  let g (i j : Fin n) := |HStar i j| * (|Real.sin (2 * ω i * h / 2)|)⁻¹ +
    ∑ l ∈ Finset.univ.erase i, |HStar l j * (a l / a i)| *
      ((|Real.sin ((ω i - ω l) * h / 2)|)⁻¹ + (|Real.sin ((ω i + ω l) * h / 2)|)⁻¹)
  let M : ℝ := ∑ i, ∑ j, g i j
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨(n : ℝ) * M, by positivity, fun s N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (l2_opNorm_le_of_entry_abs_le hM fun i j ↦ ?_) hNp.le
  let S0 := -HStar i j * ∑ r ∈ Finset.range N, Real.cos (2 * ω i * h * ((s + r : ℤ) : ℝ))
  let Ssub := ∑ r ∈ Finset.range N, ∑ l ∈ Finset.univ.erase i,
    HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * ((s + r : ℤ) : ℝ))
  let Sadd := ∑ r ∈ Finset.range N, ∑ l ∈ Finset.univ.erase i,
    HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * ((s + r : ℤ) : ℝ))
  have hloc : |(∑ r ∈ Finset.range N, deltaHessian HStar a ω h (s + r)) i j| ≤ g i j := by
    rw [show (∑ r ∈ Finset.range N, deltaHessian HStar a ω h (s + r)) i j = S0 + Ssub - Sadd by
      simp only [Matrix.sum_apply, deltaHessian_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum, S0, Ssub, Sadd]]
    dsimp only [g]; simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [abs_sub_le_add (S0 + Ssub) Sadd, abs_add_le S0 Ssub,
      show |S0| ≤ |HStar i j| * (|Real.sin (2 * ω i * h / 2)|)⁻¹ by
        dsimp only [S0]; rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (abs_sum_range_cos_mul_le (h2 i) s N) (abs_nonneg _),
      abs_erase_cos_cesaro_le HStar a i j s N (fun l ↦ (ω i - ω l) * h)
        (fun l hl ↦ hsub i l (Finset.ne_of_mem_erase hl)),
      abs_erase_cos_cesaro_le HStar a i j s N (fun l ↦ (ω i + ω l) * h)
        (fun l hl ↦ hadd i l (Finset.ne_of_mem_erase hl))]
  exact hloc.trans ((Finset.single_le_sum (f := g i) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i' ↦ ∑ j', g i' j')
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)))
/-- Uniform-in-offset Cesàro zero-mean convergence of `deltaHessian` in `L2Operator` norm. -/
theorem tendstoUniformly_deltaHessian_cesaro (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (h2 : ∀ i (m : ℤ), 2 * ω i * h ≠ m * (2 * Real.pi))
    (hsub : ∀ i l, l ≠ i → ∀ m : ℤ, (ω i - ω l) * h ≠ m * (2 * Real.pi))
    (hadd : ∀ i l, l ≠ i → ∀ m : ℤ, (ω i + ω l) * h ≠ m * (2 * Real.pi)) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, deltaHessian HStar a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound
    (deltaHessian_cesaro_bound HStar a ω h h2 hsub hadd).choose_spec.2
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `perturbationVec`. -/
theorem perturbationVec_cesaro_bound (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, perturbationVec QStar HStar a ω h (s + r)‖ ≤ C / N := by
  let B : Fin n → ℝ := fun i ↦ |2 * QStar / a i| * (|Real.sin (ω i * h / 2)|)⁻¹ +
    (1 / 4 : ℝ) * ∑ j, ∑ l, |HStar j l * (a j * a l / a i)| *
      ((|Real.sin ((ω i + ω j - ω l) * h / 2)|)⁻¹ + (|Real.sin ((ω i - ω j + ω l) * h / 2)|)⁻¹ +
       (|Real.sin ((ω i + ω j + ω l) * h / 2)|)⁻¹ + (|Real.sin ((ω i - ω j - ω l) * h / 2)|)⁻¹)
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ by positivity, fun s N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (norm_euclidean_le_sum_abs _ fun i ↦ ?_) hNp.le
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [perturbationVec_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]; dsimp only [B]
  have h1 : |(2 * QStar / a i) *
      ∑ r ∈ Finset.range N, Real.sin (ω i * h * ((s + r : ℤ) : ℝ))| ≤
      |2 * QStar / a i| * (|Real.sin (ω i * h / 2)|)⁻¹ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_range_sin_mul_le (ω i * h) s N) (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; refine mul_le_mul_of_nonneg_left ?_ (by
    norm_num)
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub4_le _ _ _ _).trans ?_) (abs_nonneg _)
  linarith [abs_sum_range_sin_mul_le ((ω i + ω j - ω l) * h) s N,
    abs_sum_range_sin_mul_le ((ω i - ω j + ω l) * h) s N,
    abs_sum_range_sin_mul_le ((ω i + ω j + ω l) * h) s N,
    abs_sum_range_sin_mul_le ((ω i - ω j - ω l) * h) s N]
/-- Uniform-in-offset Cesàro zero-mean convergence of `perturbationVec`. -/
theorem tendstoUniformly_perturbationVec_cesaro (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, perturbationVec QStar HStar a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound (perturbationVec_cesaro_bound QStar HStar a ω h).choose_spec.2
private lemma cesaro_diff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℤ → E} {B : ℝ} (hF : ∀ k : ℤ, ‖F k‖ ≤ B) :
    ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, (F (s + r + 1) - F (s + r))‖ ≤ C / N := by
  refine ⟨2 * B, by linarith [(norm_nonneg _).trans (hF 0)], fun s N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htel : ∑ r ∈ Finset.range N, (F (s + r + 1) - F (s + r)) = F (s + N) - F s := by
    simp_rw [show ∀ r : ℕ, F (s + r + 1) = F (s + ((r + 1 : ℕ) : ℤ)) by intro r; push_cast; ring_nf]
    simpa using Finset.sum_range_sub (fun r : ℕ ↦ F (s + r)) N
  rw [htel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hF (s + N), hF s])) hNp.le
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `demodDiff` via telescoping. -/
theorem demodDiff_cesaro_bound (a ω : Fin n → ℝ) (h : ℝ) :
    ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, demodDiff a ω h (s + r)‖ ≤ C / N := by
  simpa [demodDiff_def, add_assoc] using cesaro_diff_bound (norm_demodVec_le a ω h)
/-- Uniform-in-offset Cesàro zero-mean convergence of `demodDiff`. -/
theorem tendstoUniformly_demodDiff_cesaro (a ω : Fin n → ℝ) (h : ℝ) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, demodDiff a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound (demodDiff_cesaro_bound a ω h).choose_spec.2
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `deltaHessianDiff` via telescoping. -/
theorem deltaHessianDiff_cesaro_bound (HStar : Matrix (Fin n) (Fin n) ℝ) (a ω : Fin n → ℝ)
    (h : ℝ) : ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, deltaHessianDiff HStar a ω h (s + r)‖ ≤ C / N := by
  simpa [deltaHessianDiff_def, add_assoc] using
    cesaro_diff_bound (norm_deltaHessian_le HStar a ω h).choose_spec.2
/-- Uniform-in-offset Cesàro zero-mean convergence of `deltaHessianDiff` in `L2Operator` norm. -/
theorem tendstoUniformly_deltaHessianDiff_cesaro (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, deltaHessianDiff HStar a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound (deltaHessianDiff_cesaro_bound HStar a ω h).choose_spec.2
/-- Uniform-in-offset `O(1 / N)` Cesàro bound for `perturbationDiff` via telescoping. -/
theorem perturbationDiff_cesaro_bound (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) : ∃ C ≥ 0, ∀ (s : ℤ) (N : ℕ), 0 < N →
      ‖((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, perturbationDiff QStar HStar a ω h (s + r)‖ ≤ C / N := by
  simpa [perturbationDiff_def, add_assoc] using
    cesaro_diff_bound (norm_perturbationVec_le QStar HStar a ω h).choose_spec.2
/-- Uniform-in-offset Cesàro zero-mean convergence of `perturbationDiff`. -/
theorem tendstoUniformly_perturbationDiff_cesaro (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) :
    TendstoUniformly (fun (N : ℕ) (s : ℤ) ↦
        ((N : ℝ)⁻¹) • ∑ r ∈ Finset.range N, perturbationDiff QStar HStar a ω h (s + r))
      (fun _ ↦ 0) Filter.atTop :=
  tendstoUniformly_cesaro_of_bound (perturbationDiff_cesaro_bound QStar HStar a ω h).choose_spec.2
end AveragingProperties

/-! ### Difference dynamics (`eq:hatG_20260313_4`, `eq:hatG_20260318_1`,
`eq:tildeThetaK+1_20260318_1`) -/

section DifferenceDynamics
variable {n : ℕ}

private lemma toEuclideanCLM_mul_apply (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) := by simp [map_mul]

private lemma quad_add_smul_symm {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    WithLp.ofLp (x + h • y) ⬝ᵥ HStar *ᵥ WithLp.ofLp (x + h • y) =
      (WithLp.ofLp x ⬝ᵥ HStar *ᵥ WithLp.ofLp x) +
      h ^ 2 * (WithLp.ofLp y ⬝ᵥ HStar *ᵥ WithLp.ofLp y) +
      2 * h * (WithLp.ofLp x ⬝ᵥ HStar *ᵥ WithLp.ofLp y) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    symm_dotProduct_mulVec hH (WithLp.ofLp y) (WithLp.ofLp x)]; ring

private lemma quad_mulVec_sandwich (K H : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : (K *ᵥ WithLp.ofLp v) ⬝ᵥ H *ᵥ (K *ᵥ WithLp.ofLp w) =
      WithLp.ofLp v ⬝ᵥ (Kᵀ * H * K) *ᵥ WithLp.ofLp w := by
  symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Repaired exact single-step difference dynamics of `Ĝ[k]` (`eq:hatG_20260313_4`), using
`deltaHessianDiff HStar a ω h k` (`ΔH̃*[k]`) in place of the misprinted `M̃[k]` on `θ̃[k]`. -/
theorem gradEst_step_eq (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (ω : Fin n → ℝ)
    (h : ℝ) (thetaTilde u : ℤ → EuclideanSpace ℝ (Fin n)) (k : ℤ)
    (hstep : thetaTilde (k + 1) = thetaTilde k + h • u k) :
    let G := fun j ↦
      gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde j + ditherVec a ω h j)) j
    G (k + 1) = G k + ((1 / 2 : ℝ) * (WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (thetaTilde k))) • demodDiff a ω h k + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (u k) ⬝ᵥ HStar *ᵥ WithLp.ofLp (u k))) •
        (demodVec a ω h k + demodDiff a ω h k) + (h * (WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (u k))) • (demodVec a ω h k + demodDiff a ω h k) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h k) (thetaTilde k) +
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar + deltaHessian HStar a ω h k +
        deltaHessianDiff HStar a ω h k) (u k) + perturbationDiff QStar HStar a ω h k := by
  intro G
  have hGk := gradEst_eq_expansion QStar hH thetaStar (thetaStar + thetaTilde k) ha ω h k
  have hGk1 :=
    gradEst_eq_expansion QStar hH thetaStar (thetaStar + thetaTilde (k + 1)) ha ω h (k + 1)
  rw [add_sub_cancel_left, timeVaryingHessian_def] at hGk hGk1; conv_rhs at hGk1 => rw [hstep]
  change G (k + 1) = _ at hGk1; change G k = _ at hGk
  rw [hGk1, hGk, quad_add_smul_symm hH, show demodVec a ω h (k + 1) = demodVec a ω h k +
      demodDiff a ω h k by simp [demodDiff_def], show deltaHessian HStar a ω h (k + 1) =
      deltaHessian HStar a ω h k + deltaHessianDiff HStar a ω h k by simp [deltaHessianDiff_def],
    show perturbationVec QStar HStar a ω h (k + 1) = perturbationVec QStar HStar a ω h k +
      perturbationDiff QStar HStar a ω h k by simp [perturbationDiff_def]]
  simp only [map_add, map_smul, add_apply, smul_add]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Event-triggered control input identity `u[k] = -K Ĝ[k] - K e[k]` (`eq:u_20250602_v2`) from
held input `u[k] = -K gHeld` and measurement error `e[k] = gHeld - Ĝ[k]`. -/
theorem controlInput_eq_sub_error (K : Matrix (Fin n) (Fin n) ℝ)
    (g gHeld : EuclideanSpace ℝ (Fin n)) : -Matrix.toEuclideanCLM (𝕜 := ℝ) K gHeld =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K g - Matrix.toEuclideanCLM (𝕜 := ℝ) K (gHeld - g) := by
  rw [map_sub]; abel
/-- Expanded event-triggered control law `u[k]` (`eq:u_20250602_v3`). -/
theorem controlInput_eq_expansion (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (ω : Fin n → ℝ)
    (h : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (thetaTilde u e : ℤ → EuclideanSpace ℝ (Fin n))
    (k : ℤ) (hu : u k = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde k + ditherVec a ω h k))
        k) - Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) :
    u k = -((1 / 2 : ℝ) * (WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ WithLp.ofLp (thetaTilde k))) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h k)) (thetaTilde k) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω h k) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k) := by
  have hGk := gradEst_eq_expansion QStar hH thetaStar (thetaStar + thetaTilde k) ha ω h k
  rw [add_sub_cancel_left, timeVaryingHessian_def] at hGk; rw [hu, hGk]
  simp only [map_add, map_smul, toEuclideanCLM_mul_apply, neg_smul]; abel
/-- Repaired closed-loop difference equation for the gradient estimate `Ĝ[k + 1]`
(`eq:hatG_20260318_1`), using `deltaHessianDiff HStar a ω h k` (`ΔH̃*[k]`) in place of `M̃[k]`. -/
theorem gradEst_step_closedLoop (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (ω : Fin n → ℝ)
    (h : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (thetaTilde u e : ℤ → EuclideanSpace ℝ (Fin n))
    (k : ℤ) (hstep : thetaTilde (k + 1) = thetaTilde k + h • u k)
    (hu : u k = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde k + ditherVec a ω h k))
        k) - Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) :
    let G := fun j ↦
      gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde j + ditherVec a ω h j)) j
    G (k + 1) = G k + ((1 / 2 : ℝ) * (WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (thetaTilde k))) • demodDiff a ω h k + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (G k))) •
        (demodVec a ω h k + demodDiff a ω h k) + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (e k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h k + demodDiff a ω h k) + (h ^ 2 *
        (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h k + demodDiff a ω h k) - (h *
        (WithLp.ofLp (thetaTilde k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (G k))) •
        (demodVec a ω h k + demodDiff a ω h k) - (h *
        (WithLp.ofLp (thetaTilde k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h k + demodDiff a ω h k) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h k) (thetaTilde k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h k +
        deltaHessianDiff HStar a ω h k) * K) (G k) - h • Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((HStar + deltaHessian HStar a ω h k + deltaHessianDiff HStar a ω h k) * K) (e k) +
      perturbationDiff QStar HStar a ω h k := by
  intro G; have hbase := gradEst_step_eq QStar hH thetaStar ha ω h thetaTilde u k hstep
  dsimp only at hbase; change G (k + 1) = _ at hbase; rw [hbase, hu]
  have hsymmK : (Kᵀ * HStar * K).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  rw [show WithLp.ofLp (-Matrix.toEuclideanCLM (𝕜 := ℝ) K (G k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) ⬝ᵥ HStar *ᵥ WithLp.ofLp
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) K (G k) - Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) =
      (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (G k)) +
      (WithLp.ofLp (e k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k)) +
      2 * (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k)) by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_sub,
      Matrix.mulVec_neg, dotProduct_sub, sub_dotProduct, dotProduct_neg, neg_dotProduct,
      quad_mulVec_sandwich, symm_dotProduct_mulVec hsymmK (WithLp.ofLp (e k)) (WithLp.ofLp (G k))]
    ring, show WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ WithLp.ofLp
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) K (G k) - Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) =
      -(WithLp.ofLp (thetaTilde k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (G k)) -
      (WithLp.ofLp (thetaTilde k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (e k)) by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_sub,
      Matrix.mulVec_neg, dotProduct_sub, dotProduct_neg, ← Matrix.mulVec_mulVec]]
  simp only [map_sub, map_neg, toEuclideanCLM_mul_apply]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Closed-loop difference equation for the parameter estimation error `θ̃[k + 1]`
(`eq:tildeThetaK+1_20260318_1`). -/
theorem thetaTilde_step_closedLoop (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (ω : Fin n → ℝ) (h : ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaTilde u e : ℤ → EuclideanSpace ℝ (Fin n)) (k : ℤ)
    (hstep : thetaTilde (k + 1) = thetaTilde k + h • u k)
    (hu : u k = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω h (quadMap QStar HStar thetaStar (thetaStar + thetaTilde k + ditherVec a ω h k))
        k) - Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k)) :
    thetaTilde (k + 1) = thetaTilde k - ((h / 2 : ℝ) * (WithLp.ofLp (thetaTilde k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (thetaTilde k))) • Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h k)) (thetaTilde k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω h k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k) := by
  rw [hstep, controlInput_eq_expansion QStar hH thetaStar ha ω h K thetaTilde u e k hu]
  simp only [smul_sub, smul_smul]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
end DifferenceDynamics
end Papers.arxiv_2607_25223
