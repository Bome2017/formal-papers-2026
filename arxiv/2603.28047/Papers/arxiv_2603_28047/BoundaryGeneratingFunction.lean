module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_28047.Defs
public import Papers.arxiv_2603_28047.DensityAndNormalisation
public import Papers.arxiv_2603_28047.PositivityAndSpectrum

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# Evaluation at the Origin and Boundary Generating Function

Formalizes Section 4 (`\label{sec:boundary}`, Lemma `\label{lem:shadow}` and Lemma `\label{lem:gf}`)
of Oscar Peralta (`arXiv:2603.28047v1`): closed-form evaluation of the joint densities at the
origin `a_k = ν G₁^k 1`, positivity and uniform boundedness of `(a_k)_{k ≥ 1}`, the rational
generating function `A(z) = ∑_{k=1}^∞ a_k z^k`, analyticity on `({1, e^{iφ}, e^{-iφ}})ᶜ`, and
non-cancellation of the poles at `z = e^{±iφ}`.

## Main declarations

* `Papers.arxiv_2603_28047.boundaryMoment`: arrival-matrix moment `ν G₁^k 1` of a representation.
* `Papers.arxiv_2603_28047.originSeq`: boundary sequence `a_k = ν_ε G₁(φ)^k 1`.
* `Papers.arxiv_2603_28047.originSeq_formula`: closed form
  `a_k = 1 + ε (1, 0) (∑_{j=0}^{k-1} R_φ^j) 1₂`.
* `Papers.arxiv_2603_28047.originSeq_pos`, `Papers.arxiv_2603_28047.originSeq_bounded`:
  strict positivity and uniform boundedness of `(a_k)_{k ≥ 1}`.
* `Papers.arxiv_2603_28047.originGfRational`, `Papers.arxiv_2603_28047.originGfNum`,
  `Papers.arxiv_2603_28047.originGfDen`: explicit rational generating function
  `A(z) = (z / (1 - z)) (1 + ε (1 - z(cos φ + sin φ)) / (1 - 2z cos φ + z²))`.
* `Papers.arxiv_2603_28047.originGfRational_analyticOnNhd`: analyticity of `A` on
  `({1, e^{iφ}, e^{-iφ}})ᶜ`.
* `Papers.arxiv_2603_28047.hasSum_originSeq_eq_originGfRational`: power-series convergence on the
  open unit disk `‖z‖ < 1`.
* `Papers.arxiv_2603_28047.originGfRational_tendsto_top_exp_mul_I`,
  `Papers.arxiv_2603_28047.originGfRational_tendsto_top_exp_neg_mul_I`: non-cancelling poles at
  `z = e^{±iφ}`.

## Source correspondence

Corresponds to `RAPnotMAP_Final.tex` (`arXiv:2603.28047v1`),
Section 4:
* `\label{eq:shadow}`: `boundaryMoment`, `originSeq`.
* `\label{lem:shadow}`, `\label{eq:shadow-formula}`: `originSeq_formula`, `originSeq_pos`,
  `originSeq_bounded`.
* `\label{lem:gf}`, `\label{eq:gf-explicit}`: `originGfRational`, `originGfNum`, `originGfDen`,
  `exp_mul_I_ne_exp_neg_mul_I`, `originGf_quad_factor`, `originGfRational_analyticOnNhd`,
  `hasSum_originSeq_eq_originGfRational`, `originGfRational_eq_div_poly`,
  `originGfRational_continuousAt_of_ne`, `originGfRational_tendsto_top_exp_mul_I`,
  `originGfRational_tendsto_top_exp_neg_mul_I`.
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology
open Filter

public section

/-! ### 1. Boundary moment sequence at the origin (`\label{eq:shadow}` and `\label{lem:shadow}`) -/

/-- Arrival-matrix moment `ν G₁^k 1` of a finite-dimensional representation `(ν, G₀, G₁)`. -/
noncomputable abbrev boundaryMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (k : ℕ) : ℝ :=
  Matrix.momentSeq rep.init rep.arrivalRate k

theorem boundaryMoment_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (k : ℕ) :
    boundaryMoment rep k = rep.init ⬝ᵥ ((rep.arrivalRate ^ k) *ᵥ onesVec ι) :=
  Matrix.momentSeq_def rep.init rep.arrivalRate k

theorem boundaryMoment_eq_jointDensity_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (k : ℕ) :
    boundaryMoment rep k = jointDensity rep (0 : Fin k → ℝ) :=
  (jointDensity_zero_time rep k).symm

/-- Boundary sequence `a_k = ν_ε G₁(φ)^k 1` of the order-3 counterexample. -/
noncomputable def originSeq (φ ε : ℝ) (k : ℕ) : ℝ :=
  boundaryMoment (counterexampleRep φ ε) k

theorem originSeq_def (φ ε : ℝ) (k : ℕ) :
    originSeq φ ε k = boundaryMoment (counterexampleRep φ ε) k := by
  rw [originSeq]

theorem originSeq_eq_jointDensity_zero (φ ε : ℝ) (k : ℕ) :
    originSeq φ ε k = jointDensity (counterexampleRep φ ε) (0 : Fin k → ℝ) :=
  boundaryMoment_eq_jointDensity_zero (counterexampleRep φ ε) k

private theorem telescope_rotMat_sum (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Ico 1 k, ((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j)) +
      (2 : ℝ) • (rotMat φ ^ (k - 1)) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + ∑ j ∈ Finset.range k, rotMat φ ^ j := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero,
      Finset.range_one, Finset.sum_singleton]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  | succ k hk ih =>
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hrange : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), hrange, Finset.sum_insert (by simp)]
    have hksub : k + 1 - 1 = k := by omega
    rw [hksub]
    calc ((2 : ℝ) • rotMat φ ^ (k - 1) - rotMat φ ^ k) +
          (∑ j ∈ Finset.Ico 1 k, ((2 : ℝ) • rotMat φ ^ (j - 1) - rotMat φ ^ j)) +
          (2 : ℝ) • rotMat φ ^ k
        = ((∑ j ∈ Finset.Ico 1 k, ((2 : ℝ) • rotMat φ ^ (j - 1) - rotMat φ ^ j)) +
            (2 : ℝ) • rotMat φ ^ (k - 1)) + rotMat φ ^ k := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ∑ j ∈ Finset.range k, rotMat φ ^ j) + rotMat φ ^ k := by
          rw [ih]
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) + (rotMat φ ^ k + ∑ j ∈ Finset.range k, rotMat φ ^ j) := by
          abel

/-- **Lemma 6 (`\label{lem:shadow}`, Eq. `\eqref{eq:shadow-formula}`)** of `arXiv:2603.28047`:
for every `k ≥ 1`, `a_k = 1 + ε (1, 0) (∑_{j=0}^{k-1} R_φ^j) 1₂`. -/
theorem originSeq_formula (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    originSeq φ ε k =
      1 + ε * ((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0 := by
  rw [originSeq_eq_jointDensity_zero, jointDensity_counterexample φ ε hk (0 : Fin k → ℝ)]
  have hT : ∀ j : ℕ, prefixTime (0 : Fin k → ℝ) j = 0 := fun j ↦ by
    simp [prefixTime_def]
  simp only [hT, neg_zero, Real.exp_zero, one_mul, mul_one]
  have hsum :
      (∑ j ∈ Finset.Ico 1 k,
          (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
        2 * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0 =
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) + ∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ
        onesVec (Fin 2)) 0 := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.smul_mulVec, ← Finset.sum_apply,
      ← Matrix.sum_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec, telescope_rotMat_sum φ hk]
  rw [hsum, Matrix.add_mulVec, Pi.add_apply]
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0 = 1 := by simp
  rw [h10]
  ring

/-- Positivity part of **Lemma 6** of `arXiv:2603.28047`: for
`φ ∈ (0, π)` and `0 < ε < (M(φ) + 1)⁻¹`, `a_k > 0` for every `k ≥ 1`. -/
theorem originSeq_pos {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (positivityBound φ + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    0 < originSeq φ ε k := by
  rw [originSeq_eq_jointDensity_zero]
  exact jointDensity_counterexample_pos hφ0 hφπ hε0 hε_hi hk (fun _ ↦ le_rfl)

private noncomputable def planarComplex (v : Fin 2 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

private theorem planarComplex_rotMat (φ : ℝ) (v : Fin 2 → ℝ) :
    planarComplex (rotMat φ *ᵥ v) = Complex.exp ((φ : ℂ) * Complex.I) * planarComplex v := by
  simp only [planarComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat_apply_zero_zero,
    rotMat_apply_zero_one, rotMat_apply_one_zero, rotMat_apply_one_one, Complex.exp_ofReal_mul_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem planarComplex_rotMat_pow (φ : ℝ) (n : ℕ) (v : Fin 2 → ℝ) :
    planarComplex ((rotMat φ ^ n) *ᵥ v) =
      Complex.exp ((φ : ℂ) * Complex.I) ^ n * planarComplex v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, planarComplex_rotMat, ih, pow_succ']
    ring

private theorem geom_sum_rotMat_apply_zero_eq_re (φ : ℝ) (k : ℕ) :
    ((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0 =
      ((∑ j ∈ Finset.range k, Complex.exp ((φ : ℂ) * Complex.I) ^ j) *
        ((1 : ℂ) + Complex.I)).re := by
  have hsum :
      planarComplex ((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) =
        (∑ j ∈ Finset.range k, Complex.exp ((φ : ℂ) * Complex.I) ^ j) *
          ((1 : ℂ) + Complex.I) := by
    rw [Matrix.sum_mulVec]
    simp only [planarComplex, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [planarComplex] using planarComplex_rotMat_pow φ j (onesVec (Fin 2))
  rw [← hsum]
  simp [planarComplex]

private theorem exp_mul_I_ne_one {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  linarith

private theorem exp_neg_mul_I_ne_one {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    Complex.exp (-(φ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1] at him
  simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.one_im] at him
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  linarith

private theorem norm_one_sub_exp_I_eq {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 * Real.sin (φ / 2) := by
  have hhalf :
      (φ : ℂ) * Complex.I = ((φ / 2 : ℝ) : ℂ) * Complex.I + ((φ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hfactor :
      1 - Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, ← Complex.exp_add, ← hhalf]
  have hdiff :
      Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.sin (φ / 2) : ℝ) : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsin]

/-- Uniform boundedness part of **Lemma 6** of `arXiv:2603.28047`:
for `φ ∈ (0, π)`, `|a_k| ≤ 1 + |ε| √2 / sin(φ / 2)` for every `k ≥ 1`. -/
theorem originSeq_bounded {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    |originSeq φ ε k| ≤ 1 + |ε| * (Real.sqrt 2 / Real.sin (φ / 2)) := by
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have h1z : ‖1 - z‖ = 2 * Real.sin (φ / 2) := norm_one_sub_exp_I_eq hφ0 hφπ
  have hgeom : (∑ j ∈ Finset.range k, z ^ j) * (1 - z) = 1 - z ^ k := by
    calc (∑ j ∈ Finset.range k, z ^ j) * (1 - z)
        = -((∑ j ∈ Finset.range k, z ^ j) * (z - 1)) := by ring
      _ = -(z ^ k - 1) := by rw [geom_sum_mul]
      _ = 1 - z ^ k := by ring
  have hgeom_norm : ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ 1 / Real.sin (φ / 2) := by
    have hmul : ‖∑ j ∈ Finset.range k, z ^ j‖ * (2 * Real.sin (φ / 2)) ≤ 2 := by
      rw [← h1z, ← norm_mul, hgeom]
      calc ‖1 - z ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ k‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz_norm, one_pow]; norm_num
    rw [le_div_iff₀ hsin]
    linarith
  have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hrot_bound :
      |((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| ≤
        Real.sqrt 2 / Real.sin (φ / 2) := by
    rw [geom_sum_rotMat_apply_zero_eq_re]
    calc |((∑ j ∈ Finset.range k, z ^ j) * ((1 : ℂ) + Complex.I)).re|
        ≤ ‖(∑ j ∈ Finset.range k, z ^ j) * ((1 : ℂ) + Complex.I)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ j ∈ Finset.range k, z ^ j‖ * Real.sqrt 2 := by rw [norm_mul, h1I]
      _ ≤ (1 / Real.sin (φ / 2)) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hgeom_norm (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 / Real.sin (φ / 2) := by ring
  rw [originSeq_formula φ ε hk]
  calc |1 + ε * ((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0|
      ≤ |(1 : ℝ)| + |ε * ((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| :=
        abs_add_le _ _
    _ = 1 + |ε| * |((∑ j ∈ Finset.range k, rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| := by
        rw [abs_one, abs_mul]
    _ ≤ 1 + |ε| * (Real.sqrt 2 / Real.sin (φ / 2)) := by
        gcongr

/-! ### 2. Boundary generating function and non-cancelling poles -/

/-- Explicit rational generating function
`A(z) = (z / (1 - z)) (1 + ε (1 - z(cos φ + sin φ)) / (1 - 2z cos φ + z²))`. -/
noncomputable def originGfRational (φ ε : ℝ) (z : ℂ) : ℂ :=
  (z / (1 - z)) *
    (1 + (ε : ℂ) * (1 - z * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) /
      (1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2))

theorem originGfRational_def (φ ε : ℝ) (z : ℂ) :
    originGfRational φ ε z =
      (z / (1 - z)) *
        (1 + (ε : ℂ) * (1 - z * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) /
          (1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2)) := by
  rw [originGfRational]

/-- Numerator polynomial of `originGfRational φ ε`. -/
noncomputable def originGfNum (φ ε : ℝ) : Polynomial ℂ :=
  Polynomial.X *
    ((1 - Polynomial.C 2 * Polynomial.C (Real.cos φ : ℂ) * Polynomial.X + Polynomial.X ^ 2) +
      Polynomial.C (ε : ℂ) *
        (1 - Polynomial.X * Polynomial.C ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))))

/-- Denominator polynomial `(1 - X)(1 - 2 cos φ · X + X²)` of `originGfRational φ ε`. -/
noncomputable def originGfDen (φ : ℝ) : Polynomial ℂ :=
  (1 - Polynomial.X) *
    (1 - Polynomial.C 2 * Polynomial.C (Real.cos φ : ℂ) * Polynomial.X + Polynomial.X ^ 2)

theorem originGfDen_ne_zero (φ : ℝ) : originGfDen φ ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h
  simp [originGfDen] at h0

/-- For `φ ∈ (0, π)`, `e^{iφ} ≠ e^{-iφ}`. -/
theorem exp_mul_I_ne_exp_neg_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    Complex.exp ((φ : ℂ) * Complex.I) ≠ Complex.exp (-(φ : ℂ) * Complex.I) := by
  intro h
  have him := congrArg Complex.im h
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  linarith

/-- Quadratic factorisation `(1 - z e^{iφ})(1 - z e^{-iφ}) = 1 - 2z cos φ + z²`. -/
theorem originGf_quad_factor (φ : ℝ) (z : ℂ) :
    (1 - z * Complex.exp ((φ : ℂ) * Complex.I)) *
        (1 - z * Complex.exp (-(φ : ℂ) * Complex.I)) =
      1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2 := by
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  have hpyth : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  linear_combination z ^ 2 * hpyth

theorem originGfDen_eval_factor (φ : ℝ) (z : ℂ) :
    (originGfDen φ).eval z =
      (1 - z) *
        (1 - z * Complex.exp ((φ : ℂ) * Complex.I)) *
        (1 - z * Complex.exp (-(φ : ℂ) * Complex.I)) := by
  simp only [originGfDen, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow]
  rw [mul_assoc (1 - z), originGf_quad_factor]
  ring

theorem originGfRational_eq_div_poly {φ : ℝ} (ε : ℝ) {z : ℂ} (hz : (originGfDen φ).eval z ≠ 0) :
    originGfRational φ ε z = (originGfNum φ ε).eval z / (originGfDen φ).eval z := by
  have hz_parts :
      (1 - z) ≠ 0 ∧ (1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2) ≠ 0 := by
    simp only [originGfDen, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow] at hz
    rw [ne_eq, mul_eq_zero, not_or] at hz
    refine ⟨hz.1, ?_⟩
    convert hz.2 using 1
    ring
  rcases hz_parts with ⟨hz1, hz2⟩
  have hz2' : 1 - z * (Real.cos φ : ℂ) * 2 + z ^ 2 ≠ 0 := by
    convert hz2 using 1
    ring
  simp only [originGfRational, originGfNum, originGfDen, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_pow]
  field_simp [hz1, hz2']

/-- Analyticity part of **Lemma 7** of `arXiv:2603.28047v1`:
`originGfRational φ ε` is analytic on `({1, e^{iφ}, e^{-iφ}})ᶜ`. -/
theorem originGfRational_analyticOnNhd (φ ε : ℝ) :
    AnalyticOnNhd ℂ (originGfRational φ ε)
      ({(1 : ℂ), Complex.exp ((φ : ℂ) * Complex.I), Complex.exp (-(φ : ℂ) * Complex.I)} :
        Set ℂ)ᶜ := by
  rw [show originGfRational φ ε = fun z : ℂ ↦
      (z / (1 - z)) *
        (1 + (ε : ℂ) * (1 - z * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) /
          (1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2)) from funext (originGfRational_def φ ε)]
  intro z hz
  have hz1 : z ≠ 1 := fun h ↦ hz (Or.inl h)
  have hzp : z ≠ Complex.exp ((φ : ℂ) * Complex.I) := fun h ↦ hz (Or.inr (Or.inl h))
  have hzm : z ≠ Complex.exp (-(φ : ℂ) * Complex.I) := fun h ↦ hz (Or.inr (Or.inr h))
  have hden1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hexp_inv : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  have hf1 : 1 - z * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := fun h ↦ hzm <| by
    have hmul : z * Complex.exp ((φ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h).symm
    calc z = (z * Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp (-(φ : ℂ) * Complex.I) := by
          rw [mul_assoc, hexp_inv, mul_one]
      _ = Complex.exp (-(φ : ℂ) * Complex.I) := by rw [hmul, one_mul]
  have hf2 : 1 - z * Complex.exp (-(φ : ℂ) * Complex.I) ≠ 0 := fun h ↦ hzp <| by
    have hmul : z * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h).symm
    calc z = (z * Complex.exp (-(φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [mul_assoc, mul_comm (Complex.exp (-(φ : ℂ) * Complex.I)), hexp_inv, mul_one]
      _ = Complex.exp ((φ : ℂ) * Complex.I) := by rw [hmul, one_mul]
  have hden2 : 1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2 ≠ 0 := by
    rw [← originGf_quad_factor]
    exact mul_ne_zero hf1 hf2
  have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 - w)) z :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) hden1
  have hnum2 : AnalyticAt ℂ
      (fun w : ℂ ↦ (ε : ℂ) * (1 - w * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ)))) z :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  have hd2 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - 2 * w * (Real.cos φ : ℂ) + w ^ 2) z :=
    ((analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).add
      (analyticAt_id.pow 2))
  have ha2 : AnalyticAt ℂ
      (fun w : ℂ ↦ 1 + (ε : ℂ) * (1 - w * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) /
        (1 - 2 * w * (Real.cos φ : ℂ) + w ^ 2)) z :=
    analyticAt_const.add (hnum2.div hd2 hden2)
  exact ha1.mul ha2

private theorem originSeq_complex_decomp {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (ε : ℝ) (k : ℕ) :
    let w₁ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
    let w₂ : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
    let c₁ : ℂ := ((ε : ℂ) / 2) * ((1 : ℂ) + Complex.I) / (1 - w₁)
    let c₂ : ℂ := ((ε : ℂ) / 2) * ((1 : ℂ) - Complex.I) / (1 - w₂)
    (originSeq φ ε (k + 1) : ℂ) =
      (1 + c₁ + c₂) - c₁ * w₁ ^ (k + 1) - c₂ * w₂ ^ (k + 1) := by
  intro w₁ w₂ c₁ c₂
  have hw₁_ne : 1 - w₁ ≠ 0 := sub_ne_zero.mpr (exp_mul_I_ne_one hφ0 hφπ).symm
  have hw₂_ne : 1 - w₂ ≠ 0 := sub_ne_zero.mpr (exp_neg_mul_I_ne_one hφ0 hφπ).symm
  have hw₂_eq : w₂ = star w₁ := by
    have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show w₂ = Complex.exp (-(φ : ℂ) * Complex.I) from rfl,
      show w₁ = Complex.exp ((φ : ℂ) * Complex.I) from rfl, h1,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hgeom₁ : (∑ j ∈ Finset.range (k + 1), w₁ ^ j) = (1 - w₁ ^ (k + 1)) / (1 - w₁) := by
    rw [eq_div_iff hw₁_ne]
    calc (∑ j ∈ Finset.range (k + 1), w₁ ^ j) * (1 - w₁)
        = -((∑ j ∈ Finset.range (k + 1), w₁ ^ j) * (w₁ - 1)) := by ring
      _ = -(w₁ ^ (k + 1) - 1) := by rw [geom_sum_mul]
      _ = 1 - w₁ ^ (k + 1) := by ring
  have hgeom₂ : (∑ j ∈ Finset.range (k + 1), w₂ ^ j) = (1 - w₂ ^ (k + 1)) / (1 - w₂) := by
    rw [eq_div_iff hw₂_ne]
    calc (∑ j ∈ Finset.range (k + 1), w₂ ^ j) * (1 - w₂)
        = -((∑ j ∈ Finset.range (k + 1), w₂ ^ j) * (w₂ - 1)) := by ring
      _ = -(w₂ ^ (k + 1) - 1) := by rw [geom_sum_mul]
      _ = 1 - w₂ ^ (k + 1) := by ring
  set S : ℂ := (∑ j ∈ Finset.range (k + 1), w₁ ^ j) * ((1 : ℂ) + Complex.I)
  have hstarS :
      star S = (∑ j ∈ Finset.range (k + 1), w₂ ^ j) * ((1 : ℂ) - Complex.I) := by
    rw [show S = (∑ j ∈ Finset.range (k + 1), w₁ ^ j) * ((1 : ℂ) + Complex.I) from rfl,
      Complex.star_def, map_mul, map_sum, map_add, map_one, Complex.conj_I, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, ← Complex.star_def, ← hw₂_eq]
  have hre : ((S.re : ℝ) : ℂ) = (S + star S) / 2 := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  rw [originSeq_formula φ ε (Nat.succ_pos k), geom_sum_rotMat_apply_zero_eq_re]
  push_cast
  change (1 : ℂ) + (ε : ℂ) * ((S.re : ℝ) : ℂ) = _
  rw [hre, hstarS, show S = (∑ j ∈ Finset.range (k + 1), w₁ ^ j) * ((1 : ℂ) + Complex.I) from rfl,
    hgeom₁, hgeom₂]
  simp only [c₁, c₂]
  field_simp [hw₁_ne, hw₂_ne]
  ring

/-- **Lemma 7 (`\label{lem:gf}`, Eq. `\eqref{eq:gf-explicit}`)** of `arXiv:2603.28047v1`: on the
open unit disk `‖z‖ < 1`, the generating function `A(z) = ∑_{k=1}^∞ a_k z^k` converges to
`originGfRational φ ε z`. -/
theorem hasSum_originSeq_eq_originGfRational {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (ε : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (originSeq φ ε (k + 1) : ℂ) * z ^ (k + 1))
      (originGfRational φ ε z) := by
  set w₁ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set w₂ : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  set c₁ : ℂ := ((ε : ℂ) / 2) * ((1 : ℂ) + Complex.I) / (1 - w₁)
  set c₂ : ℂ := ((ε : ℂ) / 2) * ((1 : ℂ) - Complex.I) / (1 - w₂)
  have hw₁_norm : ‖w₁‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hw₂_norm : ‖w₂‖ = 1 := by
    have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp [w₂, h1]
  have hzw₁ : ‖w₁ * z‖ < 1 := by
    rw [norm_mul, hw₁_norm, one_mul]
    exact hz
  have hzw₂ : ‖w₂ * z‖ < 1 := by
    rw [norm_mul, hw₂_norm, one_mul]
    exact hz
  have hs0 : HasSum (fun k : ℕ ↦ (1 + c₁ + c₂) * z * z ^ k)
      ((1 + c₁ + c₂) * z * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hz).mul_left _
  have hs1 : HasSum (fun k : ℕ ↦ (c₁ * (w₁ * z)) * (w₁ * z) ^ k)
      ((c₁ * (w₁ * z)) * (1 - w₁ * z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hzw₁).mul_left _
  have hs2 : HasSum (fun k : ℕ ↦ (c₂ * (w₂ * z)) * (w₂ * z) ^ k)
      ((c₂ * (w₂ * z)) * (1 - w₂ * z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hzw₂).mul_left _
  have hterm :
      (fun k : ℕ ↦ (originSeq φ ε (k + 1) : ℂ) * z ^ (k + 1)) =
        fun k : ℕ ↦
          (1 + c₁ + c₂) * z * z ^ k -
            (c₁ * (w₁ * z)) * (w₁ * z) ^ k -
            (c₂ * (w₂ * z)) * (w₂ * z) ^ k := by
    ext k
    have hd := originSeq_complex_decomp hφ0 hφπ ε k
    dsimp only at hd
    rw [hd, mul_pow, mul_pow, pow_succ']
    ring
  rw [hterm]
  convert (hs0.sub hs1).sub hs2 using 1
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [norm_one (α := ℂ), h ▸ hz]
  have hzw₁_ne : 1 - w₁ * z ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by linarith [norm_one (α := ℂ), h ▸ hzw₁]
  have hzw₂_ne : 1 - w₂ * z ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by linarith [norm_one (α := ℂ), h ▸ hzw₂]
  have hw₁_ne : 1 - w₁ ≠ 0 := sub_ne_zero.mpr (exp_mul_I_ne_one hφ0 hφπ).symm
  have hw₂_ne : 1 - w₂ ≠ 0 := sub_ne_zero.mpr (exp_neg_mul_I_ne_one hφ0 hφπ).symm
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hprod :
      (1 - w₁ * z) * (1 - w₂ * z) = 1 - 2 * z * (Real.cos φ : ℂ) + z ^ 2 := by
    rw [mul_comm w₁ z, mul_comm w₂ z]
    exact originGf_quad_factor φ z
  have hfrac₁ :
      (1 - z)⁻¹ - w₁ * (1 - w₁ * z)⁻¹ = (1 - w₁) * ((1 - z)⁻¹ * (1 - w₁ * z)⁻¹) := by
    linear_combination -((1 - z)⁻¹ * inv_mul_cancel₀ hzw₁_ne) +
      w₁ * (1 - w₁ * z)⁻¹ * inv_mul_cancel₀ hz1
  have hfrac₂ :
      (1 - z)⁻¹ - w₂ * (1 - w₂ * z)⁻¹ = (1 - w₂) * ((1 - z)⁻¹ * (1 - w₂ * z)⁻¹) := by
    linear_combination -((1 - z)⁻¹ * inv_mul_cancel₀ hzw₂_ne) +
      w₂ * (1 - w₂ * z)⁻¹ * inv_mul_cancel₀ hz1
  have hdiff₁ :
      c₁ * z * (1 - z)⁻¹ - c₁ * (w₁ * z) * (1 - w₁ * z)⁻¹ =
        (z / (1 - z)) * (((ε : ℂ) / 2) * ((1 : ℂ) + Complex.I) / (1 - w₁ * z)) := by
    simp only [c₁, div_eq_mul_inv]
    calc (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) + Complex.I) * (1 - w₁)⁻¹) * z * (1 - z)⁻¹ -
          (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) + Complex.I) * (1 - w₁)⁻¹) * (w₁ * z) * (1 - w₁ * z)⁻¹
        = ((ε : ℂ) * 2⁻¹) * ((1 : ℂ) + Complex.I) * z * (1 - w₁)⁻¹ *
            ((1 - z)⁻¹ - w₁ * (1 - w₁ * z)⁻¹) := by ring
      _ = ((ε : ℂ) * 2⁻¹) * ((1 : ℂ) + Complex.I) * z *
            ((1 - w₁)⁻¹ * (1 - w₁)) * ((1 - z)⁻¹ * (1 - w₁ * z)⁻¹) := by
          rw [hfrac₁]; ring
      _ = z * (1 - z)⁻¹ * (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) + Complex.I) * (1 - w₁ * z)⁻¹) := by
          rw [inv_mul_cancel₀ hw₁_ne, mul_one]; ring
  have hdiff₂ :
      c₂ * z * (1 - z)⁻¹ - c₂ * (w₂ * z) * (1 - w₂ * z)⁻¹ =
        (z / (1 - z)) * (((ε : ℂ) / 2) * ((1 : ℂ) - Complex.I) / (1 - w₂ * z)) := by
    simp only [c₂, div_eq_mul_inv]
    calc (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) - Complex.I) * (1 - w₂)⁻¹) * z * (1 - z)⁻¹ -
          (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) - Complex.I) * (1 - w₂)⁻¹) * (w₂ * z) * (1 - w₂ * z)⁻¹
        = ((ε : ℂ) * 2⁻¹) * ((1 : ℂ) - Complex.I) * z * (1 - w₂)⁻¹ *
            ((1 - z)⁻¹ - w₂ * (1 - w₂ * z)⁻¹) := by ring
      _ = ((ε : ℂ) * 2⁻¹) * ((1 : ℂ) - Complex.I) * z *
            ((1 - w₂)⁻¹ * (1 - w₂)) * ((1 - z)⁻¹ * (1 - w₂ * z)⁻¹) := by
          rw [hfrac₂]; ring
      _ = z * (1 - z)⁻¹ * (((ε : ℂ) * 2⁻¹) * ((1 : ℂ) - Complex.I) * (1 - w₂ * z)⁻¹) := by
          rw [inv_mul_cancel₀ hw₂_ne, mul_one]; ring
  have hcross :
      ((ε : ℂ) / 2) * ((1 : ℂ) + Complex.I) * (1 - w₂ * z) +
          (1 - w₁ * z) * (((ε : ℂ) / 2) * ((1 : ℂ) - Complex.I)) =
        (ε : ℂ) * (1 - z * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) := by
    simp only [w₁, w₂, h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc originGfRational φ ε z
      = (z / (1 - z)) *
          (1 + (ε : ℂ) * (1 - z * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ))) /
            ((1 - w₁ * z) * (1 - w₂ * z))) := by
        rw [originGfRational_def, hprod]
    _ = (z / (1 - z)) *
          (1 + (((ε : ℂ) / 2) * ((1 : ℂ) + Complex.I) / (1 - w₁ * z) +
            ((ε : ℂ) / 2) * ((1 : ℂ) - Complex.I) / (1 - w₂ * z))) := by
        rw [div_add_div _ _ hzw₁_ne hzw₂_ne, hcross]
    _ = z * (1 - z)⁻¹ +
          (c₁ * z * (1 - z)⁻¹ - c₁ * (w₁ * z) * (1 - w₁ * z)⁻¹) +
          (c₂ * z * (1 - z)⁻¹ - c₂ * (w₂ * z) * (1 - w₂ * z)⁻¹) := by
        rw [hdiff₁, hdiff₂, div_eq_mul_inv]; ring
    _ = (1 + c₁ + c₂) * z * (1 - z)⁻¹ -
          c₁ * (w₁ * z) * (1 - w₁ * z)⁻¹ -
          c₂ * (w₂ * z) * (1 - w₂ * z)⁻¹ := by ring

/-- Away from `{1, e^{iφ}, e^{-iφ}}`, `originGfRational φ ε` is continuous. -/
theorem originGfRational_continuousAt_of_ne (φ ε : ℝ) {z : ℂ}
    (hz1 : z ≠ 1) (hzp : z ≠ Complex.exp ((φ : ℂ) * Complex.I))
    (hzm : z ≠ Complex.exp (-(φ : ℂ) * Complex.I)) :
    ContinuousAt (originGfRational φ ε) z := by
  refine (originGfRational_analyticOnNhd φ ε z ?_).continuousAt
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hz1, hzp, hzm⟩

private theorem numerator_factor_ne_zero_exp_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    1 - Complex.exp ((φ : ℂ) * Complex.I) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ)) ≠ 0 := by
  intro h
  have heq : Complex.exp ((φ : ℂ) * Complex.I) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ)) = 1 :=
    (sub_eq_zero.mp h).symm
  rw [Complex.exp_ofReal_mul_I] at heq
  have him : Real.sin φ * (Real.cos φ + Real.sin φ) = 0 := by
    have h1 := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_im] at h1
    linarith
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hcs : Real.cos φ + Real.sin φ = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · linarith
    · exact h0
  have hcsC : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) = 0 := by exact_mod_cast hcs
  rw [hcsC, mul_zero] at heq
  exact zero_ne_one heq

private theorem numerator_factor_ne_zero_exp_neg_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    1 - Complex.exp (-(φ : ℂ) * Complex.I) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ)) ≠ 0 := by
  intro h
  have heq :
      Complex.exp (-(φ : ℂ) * Complex.I) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ)) = 1 :=
    (sub_eq_zero.mp h).symm
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg] at heq
  have him : (-Real.sin φ) * (Real.cos φ + Real.sin φ) = 0 := by
    have h2 := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_im] at h2
    linarith
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hcs : Real.cos φ + Real.sin φ = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · linarith
    · exact h0
  have hcsC : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) = 0 := by exact_mod_cast hcs
  rw [hcsC, mul_zero] at heq
  exact zero_ne_one heq

private theorem originGfNum_ne_zero_exp_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    {ε : ℝ} (hε : ε ≠ 0) :
    (originGfNum φ ε).eval (Complex.exp ((φ : ℂ) * Complex.I)) ≠ 0 := by
  set z₀ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hquad : 1 - 2 * (Real.cos φ : ℂ) * z₀ + z₀ ^ 2 = 0 := by
    rw [show z₀ = Complex.exp ((φ : ℂ) * Complex.I) from rfl, Complex.exp_ofReal_mul_I]
    ring_nf
    simp only [Complex.I_sq]
    have hpyth : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    linear_combination -hpyth
  simp only [originGfNum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hquad,
    zero_add]
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) ?_)
  exact numerator_factor_ne_zero_exp_mul_I hφ0 hφπ

private theorem originGfNum_ne_zero_exp_neg_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    {ε : ℝ} (hε : ε ≠ 0) :
    (originGfNum φ ε).eval (Complex.exp (-(φ : ℂ) * Complex.I)) ≠ 0 := by
  set z₀ : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have h1 : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hquad : 1 - 2 * (Real.cos φ : ℂ) * z₀ + z₀ ^ 2 = 0 := by
    rw [show z₀ = Complex.exp (-(φ : ℂ) * Complex.I) from rfl, h1, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    have hpyth : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    linear_combination -hpyth
  simp only [originGfNum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hquad,
    zero_add]
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) ?_)
  exact numerator_factor_ne_zero_exp_neg_mul_I hφ0 hφπ

private theorem tendsto_norm_div_poly_atTop {N D : Polynomial ℂ} {z₀ : ℂ}
    (hD_ne : D ≠ 0) (hN0 : N.eval z₀ ≠ 0) (hD0 : D.eval z₀ = 0) :
    Tendsto (fun z : ℂ ↦ ‖N.eval z / D.eval z‖) (𝓝[≠] z₀) atTop := by
  have hev : ∀ᶠ z in 𝓝[≠] z₀, D.eval z ≠ 0 := by
    have hfin : (D.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hopen : IsOpen ((D.roots.toFinset : Set ℂ) \ {z₀})ᶜ :=
      (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
    have hmem : z₀ ∈ ((D.roots.toFinset : Set ℂ) \ {z₀})ᶜ := by simp
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with
      z hz1 hz2 hDz
    have hroot : z ∈ D.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hDz)
    exact hz1 ⟨hroot, hz2⟩
  have hnum : Tendsto (fun z : ℂ ↦ ‖N.eval z‖) (𝓝[≠] z₀) (𝓝 ‖N.eval z₀‖) :=
    ((Polynomial.continuous N).continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun z : ℂ ↦ ‖D.eval z‖) (𝓝[≠] z₀) (𝓝 0) := by
    rw [← norm_zero (E := ℂ), ← hD0]
    exact ((Polynomial.continuous D).continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ z in 𝓝[≠] z₀, 0 < ‖D.eval z‖ := by
    filter_upwards [hev] with z hz
    exact norm_pos_iff.mpr hz
  have hinv : Tendsto (fun z : ℂ ↦ (‖D.eval z‖)⁻¹) (𝓝[≠] z₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim
      hden_pos)
  have hprod : Tendsto (fun z : ℂ ↦ ‖N.eval z‖ * (‖D.eval z‖)⁻¹) (𝓝[≠] z₀) atTop :=
    Tendsto.pos_mul_atTop (norm_pos_iff.mpr hN0) hnum hinv
  refine hprod.congr fun z ↦ ?_
  rw [norm_div, div_eq_mul_inv]

private theorem eventually_originGfDen_ne_zero (φ : ℝ) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, (originGfDen φ).eval z ≠ 0 := by
  have hD_ne : originGfDen φ ≠ 0 := originGfDen_ne_zero φ
  have hfin : ((originGfDen φ).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hopen : IsOpen (((originGfDen φ).roots.toFinset : Set ℂ) \ {z₀})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : z₀ ∈ (((originGfDen φ).roots.toFinset : Set ℂ) \ {z₀})ᶜ := by simp
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz1 hz2
  intro hDz
  have hroot : z ∈ (originGfDen φ).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hDz)
  exact hz1 ⟨hroot, hz2⟩

/-- Non-cancellation of the pole at `z = e^{iφ}` in **Lemma 7** of
`arXiv:2603.28047v1`. -/
theorem originGfRational_tendsto_top_exp_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    {ε : ℝ} (hε : ε ≠ 0) :
    Tendsto (fun z : ℂ ↦ ‖originGfRational φ ε z‖)
      (𝓝[≠] (Complex.exp ((φ : ℂ) * Complex.I))) atTop := by
  set z₀ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hD0 : (originGfDen φ).eval z₀ = 0 := by
    rw [originGfDen_eval_factor]
    have h1 : -(φ : ℂ) * Complex.I = -((φ : ℂ) * Complex.I) := by ring
    simp [z₀, h1, ← Complex.exp_add]
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      ‖originGfRational φ ε z‖ = ‖(originGfNum φ ε).eval z / (originGfDen φ).eval z‖ :=
    (eventually_originGfDen_ne_zero φ z₀).mono fun _ hDz ↦ by
      rw [originGfRational_eq_div_poly ε hDz]
  exact (tendsto_norm_div_poly_atTop (originGfDen_ne_zero φ)
    (originGfNum_ne_zero_exp_mul_I hφ0 hφπ hε) hD0).congr' (hev.mono fun _ h ↦ h.symm)

/-- Non-cancellation of the pole at `z = e^{-iφ}` in **Lemma 7** of
`arXiv:2603.28047v1`. -/
theorem originGfRational_tendsto_top_exp_neg_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    {ε : ℝ} (hε : ε ≠ 0) :
    Tendsto (fun z : ℂ ↦ ‖originGfRational φ ε z‖)
      (𝓝[≠] (Complex.exp (-(φ : ℂ) * Complex.I))) atTop := by
  set z₀ : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have hD0 : (originGfDen φ).eval z₀ = 0 := by
    rw [originGfDen_eval_factor]
    have h1 : -(φ : ℂ) * Complex.I = -((φ : ℂ) * Complex.I) := by ring
    simp [z₀, h1, ← Complex.exp_add]
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      ‖originGfRational φ ε z‖ = ‖(originGfNum φ ε).eval z / (originGfDen φ).eval z‖ :=
    (eventually_originGfDen_ne_zero φ z₀).mono fun _ hDz ↦ by
      rw [originGfRational_eq_div_poly ε hDz]
  exact (tendsto_norm_div_poly_atTop (originGfDen_ne_zero φ)
    (originGfNum_ne_zero_exp_neg_mul_I hφ0 hφπ hε) hD0).congr' (hev.mono fun _ h ↦ h.symm)

end

end Papers.arxiv_2603_28047
