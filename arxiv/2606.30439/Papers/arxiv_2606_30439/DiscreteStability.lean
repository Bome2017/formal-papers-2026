module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2606_30439.DiscretePositivity

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete-Time Spectral Stability, Local Linearization, and Global Matrix Comparison

Formalization of the `2 × 2` Jury spectral stability criterion, the linearization and comparison
matrices, local asymptotic stability of `(0, 0, 0)` under `0 < f'(0)`, and global asymptotic
stability via nonnegative matrix comparison for the forward-Euler discrete ethanol model of Manh
Tuan Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `forall_mem_spectrum_norm_lt_one_iff_jury_finTwo`, `isSchurStable_iff_jury_finTwo`: `2 × 2`
  real-matrix Jury spectral criterion `|tr Q| < 1 + det Q < 2`.
- `discreteLinearMatrix`, `discreteSubmatrix`, `trace_discreteSubmatrix`, `det_discreteSubmatrix`,
  `det_discreteSubmatrix_sub_one`, `one_sub_trace_add_det_discreteSubmatrix`,
  `one_add_trace_add_det_discreteSubmatrix`, `mem_spectrum_discreteLinearMatrix_iff`,
  `jury_discreteSubmatrix`, `forall_mem_spectrum_discreteLinearMatrix_norm_lt_one`,
  `isSchurStable_discreteLinearMatrix`, `discreteLinearMatrix_zero_mulVec_fixed`,
  `not_isSchurStable_discreteLinearMatrix_zero`: `3 × 3` Jacobian/comparison matrix and `2 × 2`
  blood-liver submatrix, spectral decomposition, Schur stability, and `r = 0` degeneracy.
- `hasFDerivAt_discreteEthanolStep_zero_pi`,
  `discreteEthanolStep_isLocallyAsymptoticallyStable_of_deriv_pos`: Fréchet derivative at `0` and
  local asymptotic stability when `0 < f'`.
- `discreteLinearMatrix_nonneg`, `discrete_iterate_le_pow_mulVec`,
  `discreteEthanolStep_tendsto_zero_of_min_pos`, `discreteEthanolStep_gas_of_min_pos`,
  `discreteEthanolStep_gas_orthant_of_global_bound_deriv_pos`: entrywise matrix comparison,
  convergence, and global asymptotic stability.

## Source correspondence

- Source: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`),
  Section 3, Theorem 3.2 (`\label{Theorem5}`, lines 487–542, `\eqref{LAS}`)
  and Theorem 3.3 (`\label{Theorem5new}`, lines 551–634, `\eqref{eq:DE8}`).

## Formalization Notes

- Theorem 3.2 (`\label{Theorem5}`, lines 487–542 of `arXiv:2606.30439`) uses
  `b * f'(0) * Δt ^ 2 > 0` without assuming `0 < f'(0)`; at `f'(0) = 0` (Table 1's fourth rate),
  the Jacobian at `0` has eigenvalue `1` (`discreteLinearMatrix_zero_mulVec_fixed`,
  `not_isSchurStable_discreteLinearMatrix_zero`). Formalized here under `0 < f'`.
- Lines 533 and 629 of `arXiv:2606.30439` print `1 + tr + det` with leading constant `1` instead
  of `4`; the exact identity is `4 * (1 - b * Δt - r * Δt) + 2 * r * Δt + b * r * Δt ^ 2`
  (`one_add_trace_add_det_discreteSubmatrix`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Real Set
open scoped Topology Matrix

namespace Papers.arxiv_2606_30439

/-! ## Jury / Allen `2 × 2` Spectral Stability Criterion -/

section JuryCriterion

/-- A complex scalar `μ` belongs to the spectrum of a real `2 × 2` matrix `Q` (complexified) if and
only if it solves the characteristic quadratic `μ ^ 2 - tr(Q) * μ + det(Q) = 0`. -/
private lemma mem_spectrum_map_ofReal_finTwo_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (Q.map Complex.ofRealHom) ↔
      μ ^ 2 - (Q.trace : ℂ) * μ + (Q.det : ℂ) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet :
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - Q.map Complex.ofRealHom).det =
        μ ^ 2 - (Q.trace : ℂ) * μ + (Q.det : ℂ) := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, mul_one, mul_zero, zero_sub, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte]
    push_cast
    ring
  rw [hdet]

/-- **`2 × 2` Jury spectral criterion**: a real `2 × 2` matrix `Q` satisfies
`|tr(Q)| < 1 + det(Q) < 2` if and only if every complex eigenvalue of `Q` has modulus strictly less
than `1`. -/
theorem forall_mem_spectrum_norm_lt_one_iff_jury_finTwo (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (|Q.trace| < 1 + Q.det ∧ 1 + Q.det < 2) ↔
      ∀ μ ∈ spectrum ℂ (Q.map Complex.ofRealHom), ‖μ‖ < 1 := by
  constructor
  · rintro ⟨htr, hdet⟩ μ hμ
    have h1 : 0 < 1 - Q.trace + Q.det := by linarith [(abs_lt.mp htr).2]
    have h2 : 0 < 1 + Q.trace + Q.det := by linarith [(abs_lt.mp htr).1]
    have hd : Q.det < 1 := by linarith
    have hpoly := (mem_spectrum_map_ofReal_finTwo_iff Q μ).mp hμ
    have hre : μ.re ^ 2 - μ.im ^ 2 - Q.trace * μ.re + Q.det = 0 := by
      have h := congr_arg Complex.re hpoly
      simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
      linarith
    have him : (2 * μ.re - Q.trace) * μ.im = 0 := by
      have h := congr_arg Complex.im hpoly
      simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
      linarith
    have hnsq_lt : Complex.normSq μ < 1 := by
      rw [Complex.normSq_apply]
      by_cases him0 : μ.im = 0
      · have hquad : μ.re ^ 2 - Q.trace * μ.re + Q.det = 0 := by rw [him0] at hre; linarith
        have hlt_one : μ.re < 1 := by
          by_contra! hge
          have hpos : 0 < μ.re * (1 - Q.trace + Q.det) := mul_pos (by linarith) h1
          nlinarith [hquad]
        have hgt_neg : -1 < μ.re := by
          by_contra! hle
          have hpos : 0 < (-μ.re) * (1 + Q.trace + Q.det) := mul_pos (by linarith) h2
          nlinarith [hquad]
        rw [him0]; nlinarith
      · have htr_eq : Q.trace = 2 * μ.re := by
          linarith [(mul_eq_zero.mp him).resolve_right him0]
        nlinarith
    have hsq : ‖μ‖ ^ 2 < 1 := by rwa [Complex.sq_norm]
    nlinarith [norm_nonneg μ]
  · intro hspec
    set Δ : ℝ := Q.trace ^ 2 - 4 * Q.det
    by_cases hΔ : 0 ≤ Δ
    · set s : ℝ := Real.sqrt Δ
      have hs : s ^ 2 = Q.trace ^ 2 - 4 * Q.det := Real.sq_sqrt hΔ
      set r₁ : ℝ := (Q.trace + s) / 2
      set r₂ : ℝ := (Q.trace - s) / 2
      have hsum : r₁ + r₂ = Q.trace := by dsimp only [r₁, r₂]; ring
      have hprod : r₁ * r₂ = Q.det := by dsimp only [r₁, r₂]; nlinarith [hs]
      have hroot : ∀ r : ℝ, r ^ 2 - Q.trace * r + Q.det = 0 → |r| < 1 := fun r hr ↦ by
        have hmem : (r : ℂ) ∈ spectrum ℂ (Q.map Complex.ofRealHom) :=
          (mem_spectrum_map_ofReal_finTwo_iff Q (r : ℂ)).mpr (by exact_mod_cast hr)
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hspec (r : ℂ) hmem
      have hr₁ : |r₁| < 1 := hroot r₁ (by rw [← hsum, ← hprod]; ring)
      have hr₂ : |r₂| < 1 := hroot r₂ (by rw [← hsum, ← hprod]; ring)
      have h1 : 0 < 1 - Q.trace + Q.det := by
        rw [show 1 - Q.trace + Q.det = (1 - r₁) * (1 - r₂) by rw [← hsum, ← hprod]; ring]
        exact mul_pos (by linarith [(abs_lt.mp hr₁).2]) (by linarith [(abs_lt.mp hr₂).2])
      have h2 : 0 < 1 + Q.trace + Q.det := by
        rw [show 1 + Q.trace + Q.det = (1 + r₁) * (1 + r₂) by rw [← hsum, ← hprod]; ring]
        exact mul_pos (by linarith [(abs_lt.mp hr₁).1]) (by linarith [(abs_lt.mp hr₂).1])
      have hdet : Q.det < 1 := by
        have habs : |r₁ * r₂| < 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂, hr₁, hr₂]
        exact hprod ▸ (le_abs_self _).trans_lt habs
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩
    · have hΔ_neg : Δ < 0 := lt_of_not_ge hΔ
      set s : ℝ := Real.sqrt (-Δ)
      have hs : s ^ 2 = 4 * Q.det - Q.trace ^ 2 := by
        have := Real.sq_sqrt (by linarith : 0 ≤ -Δ)
        dsimp only [s, Δ] at this ⊢; linarith
      let μ : ℂ := ⟨Q.trace / 2, s / 2⟩
      have hμ_mem : μ ∈ spectrum ℂ (Q.map Complex.ofRealHom) := by
        rw [mem_spectrum_map_ofReal_finTwo_iff]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, μ]; nlinarith [hs]
        · simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, μ]; ring
      have hμ_lt : ‖μ‖ < 1 := hspec μ hμ_mem
      have hnsq : Complex.normSq μ = Q.det := by
        simp only [Complex.normSq_apply, μ]; nlinarith [hs]
      have hdet : Q.det < 1 := by rw [← hnsq, ← Complex.sq_norm]; nlinarith [norm_nonneg μ, hμ_lt]
      have h1 : 0 < 1 - Q.trace + Q.det := by
        dsimp only [Δ] at hΔ_neg; nlinarith [sq_nonneg (Q.trace - 2)]
      have h2 : 0 < 1 + Q.trace + Q.det := by
        dsimp only [Δ] at hΔ_neg; nlinarith [sq_nonneg (Q.trace + 2)]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- **Jury Schur-stability criterion for `2 × 2` real matrices**: `Q.IsSchurStable` holds if and
only if `|tr(Q)| < 1 + det(Q) < 2`. -/
theorem isSchurStable_iff_jury_finTwo (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q.IsSchurStable ↔ |Q.trace| < 1 + Q.det ∧ 1 + Q.det < 2 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.trans
    (forall_mem_spectrum_norm_lt_one_iff_jury_finTwo Q).symm

end JuryCriterion

/-! ## Jacobian and Comparison Matrices, Spectrum, and Schur Stability -/

section LinearizationMatrix

/-- Three-compartment forward-Euler Jacobian / comparison matrix with effective hepatic elimination
rate `r`: rows `(1 - a*Δt, 0, 0)`, `(a*Δt, 1 - b*Δt, b*Δt)`, `(0, b*Δt, 1 - b*Δt - r*Δt)`. -/
def discreteLinearMatrix (a b Δt r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - a * Δt
    | 1, 0 => a * Δt
    | 1, 1 => 1 - b * Δt
    | 1, 2 => b * Δt
    | 2, 1 => b * Δt
    | 2, 2 => 1 - b * Δt - r * Δt
    | _, _ => 0

/-- Defining equality for `discreteLinearMatrix`. -/
theorem discreteLinearMatrix_def (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - a * Δt
        | 1, 0 => a * Δt
        | 1, 1 => 1 - b * Δt
        | 1, 2 => b * Δt
        | 2, 1 => b * Δt
        | 2, 2 => 1 - b * Δt - r * Δt
        | _, _ => 0 := rfl

@[simp, grind =] theorem discreteLinearMatrix_00 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 0 0 = 1 - a * Δt := rfl
@[simp, grind =] theorem discreteLinearMatrix_01 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 0 1 = 0 := rfl
@[simp, grind =] theorem discreteLinearMatrix_02 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 0 2 = 0 := rfl
@[simp, grind =] theorem discreteLinearMatrix_10 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 1 0 = a * Δt := rfl
@[simp, grind =] theorem discreteLinearMatrix_11 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 1 1 = 1 - b * Δt := rfl
@[simp, grind =] theorem discreteLinearMatrix_12 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 1 2 = b * Δt := rfl
@[simp, grind =] theorem discreteLinearMatrix_20 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 2 0 = 0 := rfl
@[simp, grind =] theorem discreteLinearMatrix_21 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 2 1 = b * Δt := rfl
@[simp, grind =] theorem discreteLinearMatrix_22 (a b Δt r : ℝ) :
    discreteLinearMatrix a b Δt r 2 2 = 1 - b * Δt - r * Δt := rfl

/-- Reduced `2 × 2` blood-liver submatrix of `discreteLinearMatrix a b Δt r`. -/
def discreteSubmatrix (b Δt r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - b * Δt
    | 0, 1 => b * Δt
    | 1, 0 => b * Δt
    | 1, 1 => 1 - b * Δt - r * Δt

/-- Defining equality for `discreteSubmatrix`. -/
theorem discreteSubmatrix_def (b Δt r : ℝ) :
    discreteSubmatrix b Δt r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - b * Δt
        | 0, 1 => b * Δt
        | 1, 0 => b * Δt
        | 1, 1 => 1 - b * Δt - r * Δt := rfl

@[simp, grind =] theorem discreteSubmatrix_00 (b Δt r : ℝ) :
    discreteSubmatrix b Δt r 0 0 = 1 - b * Δt := rfl
@[simp, grind =] theorem discreteSubmatrix_01 (b Δt r : ℝ) :
    discreteSubmatrix b Δt r 0 1 = b * Δt := rfl
@[simp, grind =] theorem discreteSubmatrix_10 (b Δt r : ℝ) :
    discreteSubmatrix b Δt r 1 0 = b * Δt := rfl
@[simp, grind =] theorem discreteSubmatrix_11 (b Δt r : ℝ) :
    discreteSubmatrix b Δt r 1 1 = 1 - b * Δt - r * Δt := rfl

/-- Exact trace of the `2 × 2` blood-liver submatrix `discreteSubmatrix b Δt r`. -/
theorem trace_discreteSubmatrix (b Δt r : ℝ) :
    (discreteSubmatrix b Δt r).trace = 2 - 2 * b * Δt - r * Δt := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.isValue, discreteSubmatrix_00,
    discreteSubmatrix_11]
  ring

/-- Exact determinant of the `2 × 2` blood-liver submatrix `discreteSubmatrix b Δt r`. -/
theorem det_discreteSubmatrix (b Δt r : ℝ) :
    (discreteSubmatrix b Δt r).det = 1 - 2 * b * Δt - r * Δt + b * r * Δt ^ 2 := by
  simp only [Matrix.det_fin_two, Fin.isValue, discreteSubmatrix_00, discreteSubmatrix_01,
    discreteSubmatrix_10, discreteSubmatrix_11]
  ring

/-- First Jury identity for `discreteSubmatrix b Δt r`:
`det(J₁) - 1 = -b * Δt - r * Δt - b * Δt * (1 - r * Δt)`. -/
theorem det_discreteSubmatrix_sub_one (b Δt r : ℝ) :
    (discreteSubmatrix b Δt r).det - 1 = -b * Δt - r * Δt - b * Δt * (1 - r * Δt) := by
  rw [det_discreteSubmatrix]; ring

/-- Second Jury identity for `discreteSubmatrix b Δt r`:
`1 - tr(J₁) + det(J₁) = b * r * Δt ^ 2`. -/
theorem one_sub_trace_add_det_discreteSubmatrix (b Δt r : ℝ) :
    1 - (discreteSubmatrix b Δt r).trace + (discreteSubmatrix b Δt r).det = b * r * Δt ^ 2 := by
  rw [trace_discreteSubmatrix, det_discreteSubmatrix]; ring

/-- Third Jury identity for `discreteSubmatrix b Δt r`:
`1 + tr(J₁) + det(J₁) = 4 * (1 - b * Δt - r * Δt) + 2 * r * Δt + b * r * Δt ^ 2`. -/
theorem one_add_trace_add_det_discreteSubmatrix (b Δt r : ℝ) :
    1 + (discreteSubmatrix b Δt r).trace + (discreteSubmatrix b Δt r).det =
      4 * (1 - b * Δt - r * Δt) + 2 * r * Δt + b * r * Δt ^ 2 := by
  rw [trace_discreteSubmatrix, det_discreteSubmatrix]; ring

/-- Block-triangular spectral decomposition of `discreteLinearMatrix a b Δt r`: its complex
eigenvalues are `1 - a * Δt` together with the eigenvalues of `discreteSubmatrix b Δt r`. -/
theorem mem_spectrum_discreteLinearMatrix_iff (a b Δt r : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((discreteLinearMatrix a b Δt r).map Complex.ofRealHom) ↔
      μ = ((1 - a * Δt : ℝ) : ℂ) ∨
        μ ∈ spectrum ℂ ((discreteSubmatrix b Δt r).map Complex.ofRealHom) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet :
      (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ -
          (discreteLinearMatrix a b Δt r).map Complex.ofRealHom).det =
        (μ - ((1 - a * Δt : ℝ) : ℂ)) *
          (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ -
            (discreteSubmatrix b Δt r).map Complex.ofRealHom).det := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_three, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, Fin.isValue, discreteLinearMatrix_00,
      discreteLinearMatrix_01, discreteLinearMatrix_02, discreteLinearMatrix_10,
      discreteLinearMatrix_11, discreteLinearMatrix_12, discreteLinearMatrix_20,
      discreteLinearMatrix_21, discreteLinearMatrix_22, discreteSubmatrix_00,
      discreteSubmatrix_01, discreteSubmatrix_10, discreteSubmatrix_11]
    norm_num
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero]

/-- Under `0 < b`, `0 < r`, `0 < Δt`, and `Δt ≤ 1 / (b + r)`, the `2 × 2` blood-liver submatrix
satisfies the Jury criterion `|tr(J₁)| < 1 + det(J₁) < 2`. -/
theorem jury_discreteSubmatrix {b Δt r : ℝ} (hb : 0 < b) (hr : 0 < r) (hΔt : 0 < Δt)
    (hΔt_le : Δt ≤ 1 / (b + r)) :
    |(discreteSubmatrix b Δt r).trace| < 1 + (discreteSubmatrix b Δt r).det ∧
      1 + (discreteSubmatrix b Δt r).det < 2 := by
  have hbr : (b + r) * Δt ≤ 1 := by linarith [(le_div_iff₀ (add_pos hb hr)).mp hΔt_le]
  have hbΔt : 0 < b * Δt := mul_pos hb hΔt
  have hrΔt : 0 < r * Δt := mul_pos hr hΔt
  have hdet_sub : (discreteSubmatrix b Δt r).det - 1 < 0 := by
    rw [det_discreteSubmatrix_sub_one]; nlinarith
  have hminus : 0 < 1 - (discreteSubmatrix b Δt r).trace + (discreteSubmatrix b Δt r).det := by
    rw [one_sub_trace_add_det_discreteSubmatrix]; positivity
  have hplus : 0 < 1 + (discreteSubmatrix b Δt r).trace + (discreteSubmatrix b Δt r).det := by
    rw [one_add_trace_add_det_discreteSubmatrix]
    have hquad : 0 < b * r * Δt ^ 2 := by positivity
    linarith
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every complex eigenvalue of `discreteLinearMatrix a b Δt r` lies strictly inside the open unit
disk whenever `0 < a`, `0 < b`, `0 < r`, `0 < Δt`, `Δt ≤ 1 / a`, and `Δt ≤ 1 / (b + r)`. -/
theorem forall_mem_spectrum_discreteLinearMatrix_norm_lt_one {a b Δt r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hΔt : 0 < Δt)
    (hΔt_a : Δt ≤ 1 / a) (hΔt_br : Δt ≤ 1 / (b + r)) :
    ∀ μ ∈ spectrum ℂ ((discreteLinearMatrix a b Δt r).map Complex.ofRealHom), ‖μ‖ < 1 := by
  intro μ hμ
  rcases (mem_spectrum_discreteLinearMatrix_iff a b Δt r μ).mp hμ with rfl | hsub
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have haΔt_le : a * Δt ≤ 1 := by linarith [(le_div_iff₀ ha).mp hΔt_a]
    have haΔt_pos : 0 < a * Δt := mul_pos ha hΔt
    rw [abs_of_nonneg (by linarith)]; linarith
  · exact (forall_mem_spectrum_norm_lt_one_iff_jury_finTwo (discreteSubmatrix b Δt r)).mp
      (jury_discreteSubmatrix hb hr hΔt hΔt_br) μ hsub

/-- Schur stability of `discreteLinearMatrix a b Δt r` whenever `0 < a`, `0 < b`, `0 < r`,
`0 < Δt`, `Δt ≤ 1 / a`, and `Δt ≤ 1 / (b + r)`. -/
theorem isSchurStable_discreteLinearMatrix {a b Δt r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hΔt : 0 < Δt)
    (hΔt_a : Δt ≤ 1 / a) (hΔt_br : Δt ≤ 1 / (b + r)) :
    (discreteLinearMatrix a b Δt r).IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr
    (forall_mem_spectrum_discreteLinearMatrix_norm_lt_one ha hb hr hΔt hΔt_a hΔt_br)

/-- At `r = 0`, the vector `![0, 1, 1]` is a fixed eigenvector (eigenvalue `1`) of
`discreteLinearMatrix a b Δt 0`. -/
theorem discreteLinearMatrix_zero_mulVec_fixed (a b Δt : ℝ) :
    discreteLinearMatrix a b Δt 0 *ᵥ ![0, 1, 1] = ![0, 1, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- At `r = 0`, `discreteLinearMatrix a b Δt 0` is never Schur stable (for any `a`, `b`, `Δt`),
because `1` lies in its spectrum. -/
theorem not_isSchurStable_discreteLinearMatrix_zero (a b Δt : ℝ) :
    ¬ (discreteLinearMatrix a b Δt 0).IsSchurStable := by
  intro hschur
  have h1_sub : (1 : ℂ) ∈ spectrum ℂ ((discreteSubmatrix b Δt 0).map Complex.ofRealHom) := by
    rw [mem_spectrum_map_ofReal_finTwo_iff]
    have hid : 1 - (discreteSubmatrix b Δt 0).trace + (discreteSubmatrix b Δt 0).det = 0 := by
      rw [one_sub_trace_add_det_discreteSubmatrix]; ring
    have h1c : ((1 - (discreteSubmatrix b Δt 0).trace +
        (discreteSubmatrix b Δt 0).det : ℝ) : ℂ) = 0 := by exact_mod_cast hid
    push_cast at h1c; linear_combination h1c
  have h1 : (1 : ℂ) ∈ spectrum ℂ ((discreteLinearMatrix a b Δt 0).map Complex.ofRealHom) :=
    (mem_spectrum_discreteLinearMatrix_iff a b Δt 0 1).mpr (Or.inr h1_sub)
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur 1 h1
  norm_num at hlt

end LinearizationMatrix

/-! ## Local Asymptotic Stability via Linearization -/

section LocalAsymptoticStability

/-- Fréchet derivative at `0` of `discreteEthanolStep a b Δt f` in `Fin 3 → ℝ` coordinates
(via `PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)`), given by
`discreteLinearMatrix a b Δt f'` whenever `HasDerivAt f f' 0`. -/
theorem hasFDerivAt_discreteEthanolStep_zero_pi (a b Δt : ℝ) {f : ℝ → ℝ} {f' : ℝ}
    (hdf : HasDerivAt f f' 0) :
    HasFDerivAt
      (fun u : Fin 3 → ℝ ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
          (discreteEthanolStep a b Δt f
            ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm u)))
      (Matrix.mulVecLin (discreteLinearMatrix a b Δt f')).toContinuousLinearMap 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.mulVecLin (discreteLinearMatrix a b Δt f')).toContinuousLinearMap
  let p : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun j ↦ ContinuousLinearMap.proj j
  have hL : L = ContinuousLinearMap.pi fun i ↦ (p i).comp L := by ext v i; rfl
  rw [show (Matrix.mulVecLin (discreteLinearMatrix a b Δt f')).toContinuousLinearMap =
    ContinuousLinearMap.pi fun i ↦ (p i).comp L from hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hd0 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 0 - a * Δt * u 0)
        (p 0 - (a * Δt) • p 0) 0 :=
      (p 0).hasFDerivAt.sub ((p 0).hasFDerivAt.const_mul (a * Δt))
    refine hd0.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_apply,
      smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
      discreteLinearMatrix_00, discreteLinearMatrix_01, discreteLinearMatrix_02, L, p]
    ring
  · have hd1 : HasFDerivAt
        (fun u : Fin 3 → ℝ ↦ u 1 + b * Δt * u 2 - b * Δt * u 1 + a * Δt * u 0)
        (((p 1 + (b * Δt) • p 2) - (b * Δt) • p 1) + (a * Δt) • p 0) 0 :=
      (((p 1).hasFDerivAt.add ((p 2).hasFDerivAt.const_mul (b * Δt))).sub
        ((p 1).hasFDerivAt.const_mul (b * Δt))).add ((p 0).hasFDerivAt.const_mul (a * Δt))
    refine hd1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      sub_apply, smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Fin.mk_one, discreteLinearMatrix_10, discreteLinearMatrix_11, discreteLinearMatrix_12, L, p]
    ring
  · have hd2 : HasFDerivAt
        (fun u : Fin 3 → ℝ ↦ u 2 + b * Δt * u 1 - b * Δt * u 2 - Δt * f (u 2))
        (((p 2 + (b * Δt) • p 1) - (b * Δt) • p 2) -
          Δt • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp (p 2))) 0 :=
      (((p 2).hasFDerivAt.add ((p 1).hasFDerivAt.const_mul (b * Δt))).sub
        ((p 2).hasFDerivAt.const_mul (b * Δt))).sub
        ((hdf.hasFDerivAt.comp (0 : Fin 3 → ℝ) (p 2).hasFDerivAt).const_mul Δt)
    refine hd2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, discreteLinearMatrix_20,
      discreteLinearMatrix_21, discreteLinearMatrix_22, L, p]
    ring

/-- Step-size transfer from `IsAdmissibleStepSize` to any rate `0 ≤ r ≤ quotientRateMax f f' S₀`. -/
private lemma le_inv_b_add_of_le_max {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt r : ℝ}
    (hb : 0 < b) (hr : 0 ≤ r) (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt)
    (hr_le : r ≤ quotientRateMax f f' S₀) : Δt ≤ 1 / (b + r) :=
  hΔt.le_inv_b_add_max.trans
    (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hb hr) (add_le_add le_rfl hr_le))

/-- **Discrete local asymptotic stability via linearization**: for `0 < a`, `0 < b`,
`IsMetabolismRate f`, `HasDerivAt f f' 0`, `0 < f'`, `0 ≤ S₀`, and
`IsAdmissibleStepSize a b f f' S₀ Δt`, the trivial equilibrium `0` of
`discreteEthanolStep a b Δt f` is locally asymptotically stable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem discreteEthanolStep_isLocallyAsymptoticallyStable_of_deriv_pos
    {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f) (hdf : HasDerivAt f f' 0)
    (hf' : 0 < f') (hS₀ : 0 ≤ S₀) (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteEthanolStep a b Δt f) 0 := by
  have hΔt_bf' := le_inv_b_add_of_le_max hb hf'.le hΔt
    (deriv_zero_mem_Icc_quotientRateMin_max hf hdf.hasDerivWithinAt hS₀).2
  have hschur := isSchurStable_discreteLinearMatrix ha hb hf' hΔt.pos hΔt.le_inv_a hΔt_bf'
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (discreteEthanolStep a b Δt f (e.symm u))
  have hg_fix : g 0 = 0 := by simp [g, discreteEthanolStep_zero_of_map_zero hf.map_zero]
  have hg_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0 :=
    Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hg_fix
      (hasFDerivAt_discreteEthanolStep_zero_pi a b Δt hdf) hschur
  have hconj : Function.Semiconj e.toHomeomorph (discreteEthanolStep a b Δt f) g := fun x ↦ by
    simp [g]
  exact (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e.toHomeomorph hconj).mp
    (by simpa [e] using hg_las)

end LocalAsymptoticStability

/-! ## Matrix Comparison and Global Asymptotic Stability -/

section GlobalAsymptoticStability

/-- Nonnegativity of `quotientRateMin f f' S₀` for `0 ≤ S₀`. -/
private lemma quotientRateMin_nonneg {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    0 ≤ quotientRateMin f f' S₀ := by
  rcases (isLeast_quotientRateMin hf hdf hS₀).1 with ⟨c, hc, hce⟩
  rw [← hce]
  exact quotientRate_nonneg hf hdf hc.1

/-- Entrywise nonnegativity of `discreteLinearMatrix a b Δt r` when `0 < a`, `0 < b`, `0 ≤ r`,
`0 < Δt`, `Δt ≤ 1 / a`, and `Δt ≤ 1 / (b + r)`. -/
theorem discreteLinearMatrix_nonneg {a b Δt r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hΔt : 0 < Δt) (hΔt_a : Δt ≤ 1 / a) (hΔt_br : Δt ≤ 1 / (b + r)) :
    ∀ i j, 0 ≤ discreteLinearMatrix a b Δt r i j := by
  have haΔt : a * Δt ≤ 1 := by linarith [(le_div_iff₀ ha).mp hΔt_a]
  have hbrΔt : (b + r) * Δt ≤ 1 := by
    linarith [(le_div_iff₀ (add_pos_of_pos_of_nonneg hb hr)).mp hΔt_br]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, discreteLinearMatrix_00, discreteLinearMatrix_01, discreteLinearMatrix_02,
    discreteLinearMatrix_10, discreteLinearMatrix_11, discreteLinearMatrix_12,
    discreteLinearMatrix_20, discreteLinearMatrix_21, discreteLinearMatrix_22] <;>
    nlinarith

/-- **Entrywise linear matrix comparison**: for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, and `IsAdmissibleStepSize a b f f' S₀ Δt`, along every
discrete orbit starting in `ethanolSublevel S₀`, each coordinate at step `n` is bounded above by
`(P ^ n *ᵥ x₀) i` where `P = discreteLinearMatrix a b Δt (quotientRateMin f f' S₀)`. -/
theorem discrete_iterate_le_pow_mulVec {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀)
    (n : ℕ) (i : Fin 3) :
    ((discreteEthanolStep a b Δt f)^[n] x₀) i ≤
      ((discreteLinearMatrix a b Δt (quotientRateMin f f' S₀) ^ n) *ᵥ (fun j ↦ x₀ j)) i := by
  have hS₀ : 0 ≤ S₀ := (totalEthanol_nonneg hx₀.1).trans hx₀.2
  set m : ℝ := quotientRateMin f f' S₀
  set P : Matrix (Fin 3) (Fin 3) ℝ := discreteLinearMatrix a b Δt m
  have hm_nn : 0 ≤ m := quotientRateMin_nonneg hf hdf hS₀
  have hP_nn : ∀ r c, 0 ≤ P r c := discreteLinearMatrix_nonneg ha hb hm_nn hΔt.pos hΔt.le_inv_a
    (le_inv_b_add_of_le_max hb hm_nn hΔt (quotientRateMin_le_quotientRateMax hf hdf hS₀))
  have hstep : ∀ x ∈ ethanolSublevel S₀, ∀ k : Fin 3,
      discreteEthanolStep a b Δt f x k ≤ (P *ᵥ (fun j ↦ x j)) k := by
    intro x hx k
    have hx2_mem : x 2 ∈ Set.Icc 0 S₀ := ethanolSublevel_subset_boxCube S₀ hx 2
    fin_cases k
    · change discreteEthanolStep a b Δt f x 0 ≤ (P *ᵥ (fun j ↦ x j)) 0
      rw [discreteEthanolStep_zero_eq_factor]
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · change discreteEthanolStep a b Δt f x 1 ≤ (P *ᵥ (fun j ↦ x j)) 1
      rw [discreteEthanolStep_one_eq_factor]
      simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        discreteLinearMatrix_10, discreteLinearMatrix_11, discreteLinearMatrix_12]
      linarith
    · change discreteEthanolStep a b Δt f x 2 ≤ (P *ᵥ (fun j ↦ x j)) 2
      rw [discreteEthanolStep_two_eq_quotientRate a b Δt hf.map_zero f' x]
      have hm_le : m ≤ quotientRate f f' (x 2) := quotientRateMin_le_quotientRate hf hdf hx2_mem
      have hmul : m * Δt * x 2 ≤ quotientRate f f' (x 2) * Δt * x 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le hΔt.pos.le) hx2_mem.1
      simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        discreteLinearMatrix_20, discreteLinearMatrix_21, discreteLinearMatrix_22, zero_mul,
        zero_add]
      linarith
  revert i
  induction n with
  | zero => intro i; simp [Matrix.one_mulVec]
  | succ k ih =>
    intro i
    have hxk : (discreteEthanolStep a b Δt f)^[k] x₀ ∈ ethanolSublevel S₀ :=
      discrete_iterate_mem_ethanolSublevel ha hb hf hdf hΔt hx₀ k
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    calc (discreteEthanolStep a b Δt f ((discreteEthanolStep a b Δt f)^[k] x₀)) i
        ≤ (P *ᵥ fun j ↦ ((discreteEthanolStep a b Δt f)^[k] x₀) j) i := hstep _ hxk i
      _ = ∑ j, P i j * ((discreteEthanolStep a b Δt f)^[k] x₀) j := rfl
      _ ≤ ∑ j, P i j * ((P ^ k) *ᵥ fun l ↦ x₀ l) j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hP_nn i j)
      _ = (P *ᵥ ((P ^ k) *ᵥ fun l ↦ x₀ l)) i := rfl

/-- Orbit convergence to `0` on `ethanolSublevel S₀` for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, `IsAdmissibleStepSize a b f f' S₀ Δt`, and
`0 < quotientRateMin f f' S₀`. -/
theorem discreteEthanolStep_tendsto_zero_of_min_pos {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀)
    (hm : 0 < quotientRateMin f f' S₀) :
    Tendsto (fun n : ℕ ↦ (discreteEthanolStep a b Δt f)^[n] x₀) atTop (𝓝 0) := by
  have hS₀ : 0 ≤ S₀ := (totalEthanol_nonneg hx₀.1).trans hx₀.2
  set m : ℝ := quotientRateMin f f' S₀
  set P : Matrix (Fin 3) (Fin 3) ℝ := discreteLinearMatrix a b Δt m
  have hP_lim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp <|
    isSchurStable_discreteLinearMatrix ha hb hm hΔt.pos hΔt.le_inv_a
      (le_inv_b_add_of_le_max hb hm.le hΔt (quotientRateMin_le_quotientRateMax hf hdf hS₀))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hcoord : Tendsto (fun n : ℕ ↦ e ((discreteEthanolStep a b Δt f)^[n] x₀)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M *ᵥ fun j ↦ x₀ j) i) := by
      fun_prop
    have hupper : Tendsto (fun n : ℕ ↦ ((P ^ n) *ᵥ fun j ↦ x₀ j) i) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hP_lim
    exact squeeze_zero
      (fun n ↦ ODE.mem_nonnegOrthant_iff.mp
        (discrete_iterate_mem_nonnegOrthant ha hb hf hdf hΔt hx₀ n) i)
      (fun n ↦ discrete_iterate_le_pow_mulVec ha hb hf hdf hΔt hx₀ n i)
      hupper
  simpa [Function.comp_def, e] using (e.symm.continuous.tendsto 0).comp hcoord

/-- **Matrix-comparison global asymptotic stability on `ethanolSublevel S₀`**: for `0 < a`,
`0 < b`, `IsMetabolismRate f`, `HasDerivAt f f' 0`, `0 ≤ S₀`,
`IsAdmissibleStepSize a b f f' S₀ Δt`, and `0 < quotientRateMin f f' S₀`, `0` is both locally
asymptotically stable on `EuclideanSpace ℝ (Fin 3)` and globally asymptotically stable in
`ethanolSublevel S₀`. -/
theorem discreteEthanolStep_gas_of_min_pos {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f) (hdf : HasDerivAt f f' 0)
    (hS₀ : 0 ≤ S₀) (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt)
    (hm : 0 < quotientRateMin f f' S₀) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteEthanolStep a b Δt f) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (discreteEthanolStep a b Δt f)
        (ethanolSublevel S₀) 0 := by
  have hf' : 0 < f' := (quotientRateMin_pos_iff hf hdf.hasDerivWithinAt hS₀).mp hm
  have hlas : Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteEthanolStep a b Δt f) 0 :=
    discreteEthanolStep_isLocallyAsymptoticallyStable_of_deriv_pos ha hb hf hdf hf' hS₀ hΔt
  exact ⟨hlas,
    hlas.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn (ethanolSublevel S₀),
    fun x hx ↦ discreteEthanolStep_tendsto_zero_of_min_pos ha hb hf hdf.hasDerivWithinAt hΔt hx hm⟩

/-- **Global-bound orthant GAS via matrix comparison**: for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivAt f f' 0`, and `0 < f'`, when `quotientRate f f'` is uniformly bounded above by `M` on
`[0, ∞)` and `0 < Δt ≤ min (1 / a) (1 / (b + M))`, the trivial equilibrium `0` is both locally
asymptotically stable on `EuclideanSpace ℝ (Fin 3)` and globally asymptotically stable on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem discreteEthanolStep_gas_orthant_of_global_bound_deriv_pos
    {a b : ℝ} {f : ℝ → ℝ} {f' M Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f) (hdf : HasDerivAt f f' 0)
    (hf' : 0 < f') (hM : ∀ C ≥ 0, quotientRate f f' C ≤ M)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + M))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteEthanolStep a b Δt f) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (discreteEthanolStep a b Δt f)
        (ODE.nonnegOrthant (Fin 3)) 0 := by
  have hΔt₀ : IsAdmissibleStepSize a b f f' 0 Δt :=
    isAdmissibleStepSize_of_global_bound hb hf hdf.hasDerivWithinAt le_rfl hM hΔt_pos hΔt_le
  have hlas : Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteEthanolStep a b Δt f) 0 :=
    discreteEthanolStep_isLocallyAsymptoticallyStable_of_deriv_pos ha hb hf hdf hf' le_rfl hΔt₀
  refine ⟨hlas,
    hlas.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn (ODE.nonnegOrthant (Fin 3)),
    fun x hx ↦ ?_⟩
  have hS₀ : 0 ≤ totalEthanol x := totalEthanol_nonneg hx
  have hΔt_x : IsAdmissibleStepSize a b f f' (totalEthanol x) Δt :=
    isAdmissibleStepSize_of_global_bound hb hf hdf.hasDerivWithinAt hS₀ hM hΔt_pos hΔt_le
  have hm_x : 0 < quotientRateMin f f' (totalEthanol x) :=
    (quotientRateMin_pos_iff hf hdf.hasDerivWithinAt hS₀).mpr hf'
  exact discreteEthanolStep_tendsto_zero_of_min_pos ha hb hf hdf.hasDerivWithinAt hΔt_x
    ⟨hx, le_rfl⟩ hm_x

end GlobalAsymptoticStability

end Papers.arxiv_2606_30439
