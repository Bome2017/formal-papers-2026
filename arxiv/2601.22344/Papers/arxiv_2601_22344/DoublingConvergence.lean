module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_22344.EckartYoung

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Doubling Convergence of Randomly Pivoted LU (Theorem 3)

This module formalizes the one-step Ky Fan descent inequality, Theorem 3
(`\label{theorem:doubling}`, Section 3.1 & Appendix A.1), the geometric singular-value decay
corollaries, asymptotic convergence as `k → ∞`, and a concrete full-rank `2 × 2` witness
(`doubling_bound_witness_fin_two`) for Gilles and Wilber, *Low-Rank Approximation by Randomly
Pivoted LU* (`arXiv:2601.22344v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- **One-step Ky Fan descent (Appendix A.1)**:
  `case2_gram_identity`, `case2_cond_exp_le`, `one_step_tailFrobSq_le`.
- **Theorem 3 and geometric singular-value decay**:
  `integral_rpluResidualPMF_frobNormSq_le`, `integral_rpluApproxPMF_frobNormSq_sub_le`,
  `integral_rpluApproxPMF_frobenius_norm_sub_sq_le`,
  `integral_rpluResidualPMF_frobNormSq_le_geom_of_two_le`,
  `integral_rpluResidualPMF_frobNormSq_le_geom`,
  `integral_rpluApproxPMF_frobNormSq_sub_le_geom_of_two_le`,
  `integral_rpluApproxPMF_frobNormSq_sub_le_geom`, `tendsto_geom_doubling_bound`,
  `tendsto_integral_rpluResidualPMF_frobNormSq`, `tendsto_integral_rpluApproxPMF_frobNormSq_sub`,
  `doubling_bound_witness_fin_two`.

## Source correspondence

- Theorem 3 (`\label{theorem:doubling}` / `\label{eq:doubling}`, `paper.tex`,
  lines 362–370, `arXiv:2601.22344v1`) and Appendix A.1 (`\label{sec:doubling_proof}`,
  lines 1081–1229): `case2_gram_identity`, `case2_cond_exp_le`, `one_step_tailFrobSq_le`,
  `integral_rpluResidualPMF_frobNormSq_le`, `integral_rpluApproxPMF_frobNormSq_sub_le`,
  `integral_rpluApproxPMF_frobenius_norm_sub_sq_le`.
- Geometric singular-value decay corollary (lines 371–378):
  `integral_rpluResidualPMF_frobNormSq_le_geom_of_two_le`,
  `integral_rpluResidualPMF_frobNormSq_le_geom`,
  `integral_rpluApproxPMF_frobNormSq_sub_le_geom_of_two_le`,
  `integral_rpluApproxPMF_frobNormSq_sub_le_geom`, `tendsto_geom_doubling_bound`,
  `tendsto_integral_rpluResidualPMF_frobNormSq`, `tendsto_integral_rpluApproxPMF_frobNormSq_sub`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on minor typographical adjustments
in Appendix A.1 (`paper.tex:1168–1180`, `arXiv:2601.22344v1`):
- `case2_gram_identity` retains the `(Complex.normSq (A r₁ c₁) * ‖P e₁‖ ^ 2)⁻¹` prefactor
  (witnessed by `case2_pre_printed_counterexample` in `EckartYoung.lean`).
- `case2_cond_exp_le` uses `Complex.normSq` for the complex-valued squared moduli
  (witnessed by `case2_exp_unconjugated_modulus_counterexample` in `EckartYoung.lean`).
-/

public section

noncomputable section

open Filter
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2601_22344

/-! ### 1. One-step Ky Fan descent -/

section OneStepKyFan

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_self_eq_normSq_sum
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℂ = ‖A.toEuclideanLin x‖ ^ 2 := by
  classical
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

private lemma norm_sq_toEuclideanLin_single (A : Matrix m n ℂ) (c : n) :
    ‖A.toEuclideanLin (EuclideanSpace.single c 1)‖ ^ 2 = ∑ i : m, Complex.normSq (A i c) := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Complex.normSq_eq_norm_sq]

private lemma re_inner_le_of_matrix_le {X Y : Matrix n n ℂ} (hXY : X ≤ Y)
    (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, X.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, Y.toEuclideanLin x⟫_ℂ := by
  have hnn := (Matrix.le_iff.mp hXY).re_dotProduct_nonneg x.ofLp
  have hid : star x.ofLp ⬝ᵥ ((Y - X) *ᵥ x.ofLp) =
      ⟪x, Y.toEuclideanLin x⟫_ℂ - ⟪x, X.toEuclideanLin x⟫_ℂ := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm (star x.ofLp),
      dotProduct_comm (star x.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
      ← EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rwa [hid, map_sub, sub_nonneg] at hnn

omit [DecidableEq n] in
private lemma re_trace_le_of_matrix_le {X Y : Matrix n n ℂ} (hXY : X ≤ Y) :
    (X.trace).re ≤ (Y.trace).re := by
  have htr := (Matrix.le_iff.mp hXY).trace_nonneg; rw [Complex.nonneg_iff] at htr
  simpa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr.1

private lemma inner_apply_rightSingular_span_orth
    (A : Matrix m n ℂ) (k : ℕ) {x y : EuclideanSpace ℂ n}
    (hx : x ∈ A.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < k})
    (hy : y ∈ (A.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < k})ᗮ) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_ℂ = 0 := by
  classical
  let v := A.toEuclideanLin.rightSingularBasis
  have hy' : y ∈ v.spanIndices {j | k ≤ (j : ℕ)} :=
    v.spanIndices_mono (fun j hj ↦ by simpa using hj) ((v.orthogonal_spanIndices _).le hy)
  have hAy : A.toEuclideanLin y = ∑ j, ⟪v j, y⟫_ℂ • A.toEuclideanLin (v j) := by
    conv_lhs => rw [← v.sum_repr' y]
    simp only [map_sum, map_smul]
  rw [hAy, inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right]
  by_cases hj : (j : ℕ) < k
  · have h0 := v.repr_eq_zero_of_mem_spanIndices hy' (i := j) (by simpa using hj)
    rw [show ⟪v j, y⟫_ℂ = 0 by simpa [OrthonormalBasis.repr_apply_apply] using h0, zero_mul]
  · have hrep : v.repr x j = 0 := v.repr_eq_zero_of_mem_spanIndices hx (i := j) (by simp [hj])
    have hin : ⟪A.toEuclideanLin x, A.toEuclideanLin (v j)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, A.toEuclideanLin.inner_apply_rightSingularBasis j x,
        ← OrthonormalBasis.repr_apply_apply, hrep, mul_zero, map_zero]
    rw [hin, mul_zero]

private lemma inner_apply_starProjection_self
    (A : Matrix m n ℂ) (k : ℕ) (x : EuclideanSpace ℂ n) :
    let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
    ⟪A.toEuclideanLin (V.starProjection x), A.toEuclideanLin x⟫_ℂ =
      ((‖A.toEuclideanLin (V.starProjection x)‖ ^ 2 : ℝ) : ℂ) := by
  intro v V
  have hdecomp : x = V.starProjection x + Vᗮ.starProjection x := by
    rw [V.starProjection_orthogonal_val, add_sub_cancel]
  nth_rw 2 [hdecomp]
  rw [map_add, inner_add_right, inner_apply_rightSingular_span_orth A k
    (V.starProjection_apply_mem x) (Vᗮ.starProjection_apply_mem x), add_zero,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private lemma norm_sq_apply_eq_add_starProjection
    (A : Matrix m n ℂ) (k : ℕ) (x : EuclideanSpace ℂ n) :
    let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
    ‖A.toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin (V.starProjection x)‖ ^ 2 +
        ‖A.toEuclideanLin (Vᗮ.starProjection x)‖ ^ 2 := by
  intro v V
  have hdecomp : x = V.starProjection x + Vᗮ.starProjection x := by
    rw [V.starProjection_orthogonal_val, add_sub_cancel]
  conv_lhs => rw [hdecomp]
  rw [map_add, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
    (inner_apply_rightSingular_span_orth A k (V.starProjection_apply_mem x)
      (Vᗮ.starProjection_apply_mem x)), ← sq, ← sq]

/-- Exact Case 2 Gram quadratic-form identity (`\label{eq:case2-pre}` with the missing
`(Complex.normSq (A r₁ c₁) * ‖P e₁‖ ^ 2)⁻¹` prefactor restored). -/
theorem case2_gram_identity (A : Matrix m n ℂ) (k : ℕ) {r₁ : m} {c₁ : n}
    (hr₁c₁ : A r₁ c₁ ≠ 0)
    (hP : (A.toEuclideanLin.rightSingularBasis.spanIndices
      {j | (j : ℕ) < k}).starProjection (EuclideanSpace.single c₁ (1 : ℂ)) ≠ 0) :
    let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
    let P := V.starProjection; let Pperp := Vᗮ.starProjection
    let e₁ : EuclideanSpace ℂ n := EuclideanSpace.single c₁ 1
    let g : EuclideanSpace ℂ n := ‖P e₁‖⁻¹ • P e₁
    ‖(luStep A r₁ c₁).toEuclideanLin g‖ ^ 2 =
      (Complex.normSq (A r₁ c₁) * ‖P e₁‖ ^ 2)⁻¹ *
        (‖A.toEuclideanLin (P e₁)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₁) r₁) +
          Complex.normSq (A.toEuclideanLin (P e₁) r₁) * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) := by
  intro v V P Pperp e₁ g
  have hPnorm : 0 < ‖P e₁‖ := norm_pos_iff.mpr hP
  have ha : 0 < Complex.normSq (A r₁ c₁) := Complex.normSq_pos.mpr hr₁c₁
  have hquad := luStep_gram_quadForm A r₁ c₁ g
  have hAg_norm : ‖A.toEuclideanLin g‖ ^ 2 = (‖P e₁‖ ^ 2)⁻¹ * ‖A.toEuclideanLin (P e₁)‖ ^ 2 := by
    rw [show g = ((‖P e₁‖⁻¹ : ℝ) : ℂ) • P e₁ from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm,
      map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hPnorm.le), mul_pow, inv_pow]
  have hAg_r : A.toEuclideanLin g r₁ = (‖P e₁‖ : ℂ)⁻¹ * A.toEuclideanLin (P e₁) r₁ := by
    rw [show g = ((‖P e₁‖⁻¹ : ℝ) : ℂ) • P e₁ from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm, map_smul]; simp
  have hAg_nsq : Complex.normSq (A.toEuclideanLin g r₁) =
      (‖P e₁‖ ^ 2)⁻¹ * Complex.normSq (A.toEuclideanLin (P e₁) r₁) := by
    rw [hAg_r, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← sq]
  have hinner : ⟪A.toEuclideanLin g, A.toEuclideanLin e₁⟫_ℂ =
      (‖P e₁‖ : ℂ)⁻¹ * ((‖A.toEuclideanLin (P e₁)‖ ^ 2 : ℝ) : ℂ) := by
    rw [show g = ((‖P e₁‖⁻¹ : ℝ) : ℂ) • P e₁ from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm, map_smul, inner_smul_left]
    simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
    exact congrArg (((‖P e₁‖ : ℝ) : ℂ)⁻¹ * ·) (inner_apply_starProjection_self A k e₁)
  have hre : Complex.re ((A r₁ c₁)⁻¹ * A.toEuclideanLin g r₁ *
      ⟪A.toEuclideanLin g, A.toEuclideanLin e₁⟫_ℂ) =
      (Complex.normSq (A r₁ c₁) * ‖P e₁‖ ^ 2)⁻¹ * ‖A.toEuclideanLin (P e₁)‖ ^ 2 *
        Complex.re (A r₁ c₁ * star (A.toEuclideanLin (P e₁) r₁)) := by
    rw [hAg_r, hinner]
    have hinv : (A r₁ c₁)⁻¹ = ((Complex.normSq (A r₁ c₁) : ℝ) : ℂ)⁻¹ * star (A r₁ c₁) := by
      have hnz : ((Complex.normSq (A r₁ c₁) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      apply mul_left_cancel₀ (a := A r₁ c₁) hr₁c₁
      rw [mul_inv_cancel₀ hr₁c₁, mul_left_comm, Complex.star_def, Complex.mul_conj,
        inv_mul_cancel₀ hnz]
    rw [hinv]
    have hrew : ((Complex.normSq (A r₁ c₁) : ℝ) : ℂ)⁻¹ * star (A r₁ c₁) *
        ((‖P e₁‖ : ℂ)⁻¹ * A.toEuclideanLin (P e₁) r₁) *
        ((‖P e₁‖ : ℂ)⁻¹ * ((‖A.toEuclideanLin (P e₁)‖ ^ 2 : ℝ) : ℂ)) =
        (((Complex.normSq (A r₁ c₁) * ‖P e₁‖ ^ 2)⁻¹ * ‖A.toEuclideanLin (P e₁)‖ ^ 2 : ℝ) : ℂ) *
          (star (A r₁ c₁) * A.toEuclideanLin (P e₁) r₁) := by push_cast; ring
    rw [hrew, Complex.re_ofReal_mul]; congr 1
    rw [← Complex.conj_re (star (A r₁ c₁) * A.toEuclideanLin (P e₁) r₁)]; simp
  have he₁_r : A.toEuclideanLin e₁ r₁ = A r₁ c₁ := by
    simp [e₁, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hPperp_r : A.toEuclideanLin (Pperp e₁) r₁ = A r₁ c₁ - A.toEuclideanLin (P e₁) r₁ := by
    rw [← he₁_r, show Pperp e₁ = e₁ - P e₁ from V.starProjection_orthogonal_val e₁, map_sub,
      PiLp.sub_apply]
  have hnormSq_sub : Complex.normSq (A.toEuclideanLin (Pperp e₁) r₁) =
      Complex.normSq (A r₁ c₁) - 2 * Complex.re (A r₁ c₁ * star (A.toEuclideanLin (P e₁) r₁)) +
        Complex.normSq (A.toEuclideanLin (P e₁) r₁) := by
    rw [hPperp_r, Complex.normSq_sub]; ring_nf
    rw [show Complex.re (A r₁ c₁ * (starRingEnd ℂ) (A.toEuclideanLin (P e₁) r₁)) =
      Complex.re (A r₁ c₁ * star (A.toEuclideanLin (P e₁) r₁)) from rfl]
  have hAe₁ : ‖A.toEuclideanLin e₁‖ ^ 2 =
      ‖A.toEuclideanLin (P e₁)‖ ^ 2 + ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2 :=
    norm_sq_apply_eq_add_starProjection A k e₁
  rw [hquad, hAg_norm, hre, hAg_nsq, hAe₁, hnormSq_sub]
  field_simp [ha.ne', hPnorm.ne']; ring

/-- Conditional expectation bound in Case 2: for a column `c₁` with
`A e₁ ≠ 0` and `P e₁ ≠ 0`, the conditional expectation over rows `i` of
`‖(luStep A i c₁).toEuclideanLin g‖ ^ 2` is at most
`2 * σ₀(A) ^ 2 * (‖A (P⊥ e₁)‖ ^ 2 / ‖A e₁‖ ^ 2)`. -/
theorem case2_cond_exp_le (A : Matrix m n ℂ) (k : ℕ) {c₁ : n}
    (hc₁ : A.toEuclideanLin (EuclideanSpace.single c₁ (1 : ℂ)) ≠ 0)
    (hP : (A.toEuclideanLin.rightSingularBasis.spanIndices
      {j | (j : ℕ) < k}).starProjection (EuclideanSpace.single c₁ (1 : ℂ)) ≠ 0) :
    let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
    let P := V.starProjection; let Pperp := Vᗮ.starProjection
    let e₁ : EuclideanSpace ℂ n := EuclideanSpace.single c₁ 1
    let g : EuclideanSpace ℂ n := ‖P e₁‖⁻¹ • P e₁
    ∑ i : m, (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
        ‖(luStep A i c₁).toEuclideanLin g‖ ^ 2 ≤
      2 * A.toEuclideanLin.singularValues 0 ^ 2 *
        (‖A.toEuclideanLin (Pperp e₁)‖ ^ 2 / ‖A.toEuclideanLin e₁‖ ^ 2) := by
  intro v V P Pperp e₁ g
  have hAe₁_pos : 0 < ‖A.toEuclideanLin e₁‖ := norm_pos_iff.mpr hc₁
  have hPe₁_pos : 0 < ‖P e₁‖ := norm_pos_iff.mpr hP
  have hterm (i : m) :
      (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          ‖(luStep A i c₁).toEuclideanLin g‖ ^ 2 ≤
        (‖A.toEuclideanLin e₁‖ ^ 2 * ‖P e₁‖ ^ 2)⁻¹ *
          (‖A.toEuclideanLin (P e₁)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₁) i) +
            Complex.normSq (A.toEuclideanLin (P e₁) i) * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) := by
    by_cases hi : A i c₁ = 0
    · simp only [hi, Complex.normSq_zero, zero_div, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (add_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
          (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)))
    · have hid := case2_gram_identity A k hi hP
      dsimp only [v, V, P, Pperp, e₁, g] at *
      rw [hid]; have ha_pos : 0 < Complex.normSq (A i c₁) := Complex.normSq_pos.mpr hi
      refine le_of_eq ?_; field_simp [ha_pos.ne', hAe₁_pos.ne', hPe₁_pos.ne']
  have hsum_le :
      ∑ i : m, (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          ‖(luStep A i c₁).toEuclideanLin g‖ ^ 2 ≤
        (‖A.toEuclideanLin e₁‖ ^ 2 * ‖P e₁‖ ^ 2)⁻¹ *
          ∑ i : m, (‖A.toEuclideanLin (P e₁)‖ ^ 2 *
              Complex.normSq (A.toEuclideanLin (Pperp e₁) i) +
            Complex.normSq (A.toEuclideanLin (P e₁) i) * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hnorm_sum (y : EuclideanSpace ℂ m) : ∑ i : m, Complex.normSq (y i) = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.normSq_eq_norm_sq (y i)
  have hsum_eq :
      ∑ i : m, (‖A.toEuclideanLin (P e₁)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₁) i) +
          Complex.normSq (A.toEuclideanLin (P e₁) i) * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) =
        2 * ‖A.toEuclideanLin (P e₁)‖ ^ 2 * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hnorm_sum, hnorm_sum]; ring
  have hσ₀ : ‖A.toEuclideanLin (P e₁)‖ ^ 2 ≤
      A.toEuclideanLin.singularValues 0 ^ 2 * ‖P e₁‖ ^ 2 := by
    have hbd := A.toEuclideanLin.norm_apply_le_singularValues_mul_norm (n := 0) (x := P e₁)
      (by simp)
    exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (by ring)
  refine hsum_le.trans ?_; rw [hsum_eq]
  have h1 : (‖A.toEuclideanLin e₁‖ ^ 2 * ‖P e₁‖ ^ 2)⁻¹ *
        (2 * ‖A.toEuclideanLin (P e₁)‖ ^ 2 * ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) ≤
      (‖A.toEuclideanLin e₁‖ ^ 2 * ‖P e₁‖ ^ 2)⁻¹ *
        (2 * (A.toEuclideanLin.singularValues 0 ^ 2 * ‖P e₁‖ ^ 2) *
          ‖A.toEuclideanLin (Pperp e₁)‖ ^ 2) := by gcongr
  refine h1.trans_eq ?_; field_simp [hAe₁_pos.ne', hPe₁_pos.ne']

private lemma case1_cond_exp_le (A : Matrix m n ℂ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k < Fintype.card n) {c₁ : n}
    (hc₁ : A.toEuclideanLin (EuclideanSpace.single c₁ (1 : ℂ)) ≠ 0)
    (hP : (A.toEuclideanLin.rightSingularBasis.spanIndices
      {j | (j : ℕ) < k}).starProjection (EuclideanSpace.single c₁ (1 : ℂ)) = 0) :
    let v := A.toEuclideanLin.rightSingularBasis
    let hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
    let v₀ := v ⟨0, hN ▸ lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkN.le)⟩
    let e₁ : EuclideanSpace ℂ n := EuclideanSpace.single c₁ 1
    ∑ i : m, (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
        ‖(luStep A i c₁).toEuclideanLin v₀‖ ^ 2 ≤
      2 * A.toEuclideanLin.singularValues 0 ^ 2 := by
  intro v hN v₀ e₁
  let V := v.spanIndices {j | (j : ℕ) < k}
  let idx₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) :=
    ⟨0, hN ▸ lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkN.le)⟩
  have hAe₁_pos : 0 < ‖A.toEuclideanLin e₁‖ := norm_pos_iff.mpr hc₁
  have hv₀_mem : v₀ ∈ V :=
    v.mem_spanIndices_of_mem (by simpa [idx₀] using Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hinner_ve : ⟪v₀, e₁⟫_ℂ = 0 := by
    rw [← V.starProjection_eq_self_iff.mpr hv₀_mem, V.inner_starProjection_left_eq_right, hP,
      inner_zero_right]
  have hinner_Ave : ⟪A.toEuclideanLin v₀, A.toEuclideanLin e₁⟫_ℂ = 0 := by
    change ⟪A.toEuclideanLin (v idx₀), A.toEuclideanLin e₁⟫_ℂ = 0
    rw [A.toEuclideanLin.inner_apply_rightSingularBasis idx₀ e₁, hinner_ve, mul_zero]
  have hAv₀_norm : ‖A.toEuclideanLin v₀‖ ^ 2 = A.toEuclideanLin.singularValues 0 ^ 2 := by
    change ‖A.toEuclideanLin (v idx₀)‖ ^ 2 = _
    rw [A.toEuclideanLin.norm_apply_rightSingularBasis idx₀]
  have hsum_Av₀ : ∑ i : m, Complex.normSq (A.toEuclideanLin v₀ i) =
      A.toEuclideanLin.singularValues 0 ^ 2 := by
    rw [← hAv₀_norm, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.normSq_eq_norm_sq (A.toEuclideanLin v₀ i)
  have hcol_sum : ∑ i : m, Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2 = 1 := by
    rw [← Finset.sum_div, ← norm_sq_toEuclideanLin_single A c₁,
      div_self (pow_ne_zero 2 hAe₁_pos.ne')]
  have hterm (i : m) :
      (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          ‖(luStep A i c₁).toEuclideanLin v₀‖ ^ 2 ≤
        (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          A.toEuclideanLin.singularValues 0 ^ 2 +
          Complex.normSq (A.toEuclideanLin v₀ i) := by
    have hq := luStep_gram_quadForm A i c₁ v₀
    rw [hAv₀_norm, hinner_Ave, mul_zero, Complex.zero_re, mul_zero, sub_zero] at hq
    rw [hq, mul_add]; gcongr
    by_cases hi : A i c₁ = 0
    · simp only [hi, Complex.normSq_zero, zero_div, zero_mul]; exact Complex.normSq_nonneg _
    · have ha_pos : 0 < Complex.normSq (A i c₁) := Complex.normSq_pos.mpr hi
      refine le_of_eq ?_
      change (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          ((Complex.normSq (A i c₁))⁻¹ * Complex.normSq (A.toEuclideanLin v₀ i) *
            ‖A.toEuclideanLin e₁‖ ^ 2) = _
      field_simp [ha_pos.ne', hAe₁_pos.ne']
  calc ∑ i : m, (Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
          ‖(luStep A i c₁).toEuclideanLin v₀‖ ^ 2
      ≤ ∑ i : m, ((Complex.normSq (A i c₁) / ‖A.toEuclideanLin e₁‖ ^ 2) *
            A.toEuclideanLin.singularValues 0 ^ 2 + Complex.normSq (A.toEuclideanLin v₀ i)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * A.toEuclideanLin.singularValues 0 ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcol_sum, one_mul, hsum_Av₀]; ring

private lemma one_step_tailFrobSq_le_zero (A : Matrix m n ℂ) :
    ∫ B, tailFrobSq B 0 ∂(rpluStepPMF A).toMeasure ≤ 4 * tailFrobSq A 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp_rw [tailFrobSq_zero]
  by_cases hA : A = 0
  · subst hA; rw [integral_rpluStepPMF_zero]; simp
  · have hLHS : ∫ B, frobNormSq B ∂(rpluStepPMF A).toMeasure =
        ((∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure).trace).re := by
      simp_rw [frobNormSq_eq_re_trace_gram, integral_rpluStepPMF hA]
      simp only [smul_eq_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle1 := re_trace_le_of_matrix_le (integral_rpluStepPMF_gram_le_two_phiMap A)
    have hle2 := re_trace_le_of_matrix_le
      (smul_le_smul_of_nonneg_left (phiMap_le_self (Matrix.posSemidef_conjTranspose_mul_self A))
        (by norm_num : (0 : ℝ) ≤ 2))
    have htr2 : (((2 : ℝ) • (Aᴴ * A)).trace).re = 2 * frobNormSq A := by
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, frobNormSq_eq_re_trace_gram]
    linarith [hLHS, hle1, hle2, htr2, frobNormSq_nonneg A]

private lemma one_step_tailFrobSq_le_of_rank_le (A : Matrix m n ℂ) {k : ℕ}
    (hrank : A.rank ≤ k) :
    ∫ B, tailFrobSq B (k - 1) ∂(rpluStepPMF A).toMeasure ≤ 4 * tailFrobSq A k := by
  rw [tailFrobSq_eq_zero_of_rank_le hrank, mul_zero]
  by_cases hA : A = 0
  · subst hA; rw [integral_rpluStepPMF_zero, tailFrobSq_zero_matrix]
  · rw [integral_rpluStepPMF hA]
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hij : A i j = 0
    · simp [hij]
    · have hB : (luStep A i j).rank ≤ k - 1 :=
        (rank_luStep_le_sub_one hij).trans (Nat.sub_le_sub_right hrank 1)
      rw [tailFrobSq_eq_zero_of_rank_le hB, smul_zero]

private lemma singularValues_zero_sq_le_frobNormSq {A : Matrix m n ℂ} (hA : A ≠ 0) :
    A.toEuclideanLin.singularValues 0 ^ 2 ≤ frobNormSq A := by
  have hm_pos : 0 < Fintype.card m := by
    by_contra h0; have : IsEmpty m := Fintype.card_eq_zero_iff.mp (by omega)
    exact hA (Matrix.ext fun i ↦ isEmptyElim i)
  have hn_pos : 0 < Fintype.card n := by
    by_contra h0; have : IsEmpty n := Fintype.card_eq_zero_iff.mp (by omega)
    exact hA (Matrix.ext fun _ j ↦ isEmptyElim j)
  let idx₀ : Fin (min (Fintype.card n) (Fintype.card m)) := ⟨0, lt_min hn_pos hm_pos⟩
  rw [← tailFrobSq_zero A, tailFrobSq_def]
  change (A.toEuclideanLin.singularValues (idx₀ : ℕ)) ^ 2 ≤ _
  exact Finset.single_le_sum (f := fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      (A.toEuclideanLin.singularValues j) ^ 2) (fun _ _ ↦ sq_nonneg _) (by simp)

omit [Fintype n] [DecidableEq n] in
private lemma matrix_real_smul_eq (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) r M).symm

/-- **One-step Ky Fan descent inequality**: for every `A : Matrix m n ℂ` and `k : ℕ`,
`∫ B, tailFrobSq B (k - 1) ∂(rpluStepPMF A).toMeasure ≤ 4 * tailFrobSq A k`. -/
theorem one_step_tailFrobSq_le (A : Matrix m n ℂ) (k : ℕ) :
    ∫ B, tailFrobSq B (k - 1) ∂(rpluStepPMF A).toMeasure ≤ 4 * tailFrobSq A k := by
  classical
  open scoped Matrix.Norms.Frobenius in
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using one_step_tailFrobSq_le_zero A
  by_cases hA : A = 0
  · subst hA; rw [integral_rpluStepPMF_zero, tailFrobSq_zero_matrix, tailFrobSq_zero_matrix,
      mul_zero]
  by_cases hkN : Fintype.card n ≤ k
  · exact one_step_tailFrobSq_le_of_rank_le A (A.rank_le_card_width.trans hkN)
  have hk_lt : k < Fintype.card n := Nat.lt_of_not_ge hkN
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
  let P := V.starProjection; let Pperp := Vᗮ.starProjection
  let e : n → EuclideanSpace ℂ n := fun c ↦ EuclideanSpace.single c 1
  let idx₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) := ⟨0, hN ▸ hk1.trans hk_lt⟩
  let g : n → EuclideanSpace ℂ n := fun c ↦
    if P (e c) = 0 then v idx₀ else ‖P (e c)‖⁻¹ • P (e c)
  have hg_mem (c : n) : g c ∈ V := by
    dsimp only [g]; split_ifs with hP
    · exact v.mem_spanIndices_of_mem (i := idx₀) (by simpa [idx₀] using hk1)
    · rw [show ‖P (e c)‖⁻¹ • P (e c) = ((‖P (e c)‖⁻¹ : ℝ) : ℂ) • P (e c) from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm]
      exact V.smul_mem _ (V.starProjection_apply_mem (e c))
  have hg_norm (c : n) : ‖g c‖ = 1 := by
    dsimp only [g]; split_ifs with hP
    · exact v.orthonormal.1 idx₀
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP)]
  let TailIdx := {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) // k ≤ (j : ℕ)}
  let u (c : n) : Unit ⊕ TailIdx → EuclideanSpace ℂ n := Sum.elim (fun _ ↦ g c) (fun j ↦ v j.1)
  have hu_orth (c : n) : Orthonormal ℂ (u c) := by
    rw [orthonormal_iff_ite]; intro a b
    rcases a with ⟨⟩ | j <;> rcases b with ⟨⟩ | l
    · simp [u, inner_self_eq_norm_sq_to_K, hg_norm c]
    · have hl_orth : v l.1 ∈ Vᗮ := by
        rw [v.orthogonal_spanIndices]; exact v.mem_spanIndices_of_mem (by simpa using l.2)
      simp [u, (Submodule.mem_orthogonal V (v l.1)).mp hl_orth (g c) (hg_mem c)]
    · have hj_orth : v j.1 ∈ Vᗮ := by
        rw [v.orthogonal_spanIndices]; exact v.mem_spanIndices_of_mem (by simpa using j.2)
      have h0 : ⟪v j.1, g c⟫_ℂ = 0 := by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal V (v j.1)).mp hj_orth (g c) (hg_mem c),
          map_zero]
      simp [u, h0]
    · simp only [u, Sum.elim_inr]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hne : j.1 ≠ l.1 := fun h ↦ hjl (Subtype.ext h)
        simp [hjl, orthonormal_iff_ite.mp v.orthonormal j.1 l.1, hne]
  have hTail_card : Fintype.card TailIdx = Fintype.card n - k := by
    rw [Fintype.card_subtype]
    have hcomp : Finset.univ.filter (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦
        k ≤ (j : ℕ)) =
        Finset.univ \ Finset.univ.filter (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦
          (j : ℕ) < k) := by ext j; simp [not_lt]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, Fin.card_filter_val_lt, hN, min_eq_right hk_lt.le]
  have hu_card : Fintype.card (Unit ⊕ TailIdx) = Fintype.card n - (k - 1) := by
    rw [Fintype.card_sum, Fintype.card_unit, hTail_card]; omega
  have hky (i : m) (c : n) :
      tailFrobSq (luStep A i c) (k - 1) ≤
        ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2 +
          ∑ j : TailIdx, ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2 := by
    simpa [u, Fintype.sum_sum_type] using
      tailFrobSq_le_sum_norm_apply_sq (luStep A i c) (k - 1) (hu_orth c) hu_card
  have hstep1 :
      ∫ B, tailFrobSq B (k - 1) ∂(rpluStepPMF A).toMeasure ≤
        (∑ c : n, ∑ i : m, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2) +
          ∑ j : TailIdx, ∑ i : m, ∑ c : n, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2 := by
    rw [integral_rpluStepPMF hA]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hky i c)
          (div_nonneg (Complex.normSq_nonneg (A i c)) (frobNormSq_nonneg A))
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hsum_le
    refine hsum_le.trans_eq ?_; congr 1
    · exact Finset.sum_comm
    · exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hgram_le : ∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure ≤ (2 : ℝ) • (Aᴴ * A) :=
    (integral_rpluStepPMF_gram_le_two_phiMap A).trans
      (smul_le_smul_of_nonneg_left (phiMap_le_self (Matrix.posSemidef_conjTranspose_mul_self A))
        (by norm_num : (0 : ℝ) ≤ 2))
  have htail_term :
      ∑ j : TailIdx, ∑ i : m, ∑ c : n, (Complex.normSq (A i c) / frobNormSq A) *
          ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2 ≤ 2 * tailFrobSq A k := by
    have hper_j (j : TailIdx) :
        ∑ i : m, ∑ c : n, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2 ≤
          2 * ‖A.toEuclideanLin (v j.1)‖ ^ 2 := by
      have hrew : ∑ i : m, ∑ c : n, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2 =
          RCLike.re ⟪v j.1, (∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure).toEuclideanLin
            (v j.1)⟫_ℂ := by
        rw [integral_rpluStepPMF hA]
        simp_rw [matrix_real_smul_eq, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, inner_sum, inner_smul_right, map_sum, ← Complex.coe_algebraMap]
        simp_rw [RCLike.re_ofReal_mul, inner_toEuclideanLin_self_eq_normSq_sum]
      rw [hrew]; refine (re_inner_le_of_matrix_le hgram_le (v j.1)).trans_eq ?_
      rw [matrix_real_smul_eq, map_smul, LinearMap.smul_apply, inner_smul_right,
        ← Complex.coe_algebraMap, RCLike.re_ofReal_mul, inner_toEuclideanLin_self_eq_normSq_sum]
    calc ∑ j : TailIdx, ∑ i : m, ∑ c : n, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (v j.1)‖ ^ 2
        ≤ ∑ j : TailIdx, 2 * ‖A.toEuclideanLin (v j.1)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hper_j j
      _ = 2 * tailFrobSq A k := by
          rw [← Finset.mul_sum, tailFrobSq_eq_sum_norm_rightSingularBasis]; congr 1
          exact (Finset.sum_subtype (Finset.univ.filter
              (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ k ≤ (j : ℕ)))
            (fun _ ↦ by simp) (fun j ↦ ‖A.toEuclideanLin (v j)‖ ^ 2)).symm
  have hpos_frob : 0 < frobNormSq A :=
    lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm ((frobNormSq_eq_zero_iff A).not.mpr hA))
  have hg_col (c : n) :
      ∑ i : m, (Complex.normSq (A i c) / frobNormSq A) *
          ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2 ≤
        (2 * A.toEuclideanLin.singularValues 0 ^ 2 / frobNormSq A) *
          ‖A.toEuclideanLin (Pperp (e c))‖ ^ 2 := by
    by_cases hc : A.toEuclideanLin (e c) = 0
    · have hzero : ∀ i : m, A i c = 0 := fun i ↦ by
        simpa [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
          Pi.single_apply] using congrFun (congrArg WithLp.ofLp hc) i
      simp only [hzero, Complex.normSq_zero, zero_div, zero_mul, Finset.sum_const_zero]
      positivity
    · have hAe_pos : 0 < ‖A.toEuclideanLin (e c)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
      have hfactor :
          ∑ i : m, (Complex.normSq (A i c) / frobNormSq A) *
              ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2 =
            (‖A.toEuclideanLin (e c)‖ ^ 2 / frobNormSq A) *
              ∑ i : m, (Complex.normSq (A i c) / ‖A.toEuclideanLin (e c)‖ ^ 2) *
                ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hAe_pos.ne', hpos_frob.ne']
      rw [hfactor]
      by_cases hP : P (e c) = 0
      · have hg_eq : g c = v idx₀ := by simp [g, hP]
        have hPperp_eq : Pperp (e c) = e c := by
          simp [Pperp, V.starProjection_orthogonal_val, show V.starProjection (e c) = 0 from hP]
        simp_rw [hg_eq]
        have hce := case1_cond_exp_le A (Nat.succ_le_of_lt hk1) hk_lt hc hP
        dsimp only at hce; rw [hPperp_eq]
        exact (mul_le_mul_of_nonneg_left hce (div_nonneg (sq_nonneg _) hpos_frob.le)).trans_eq
          (by ring)
      · have hg_eq : g c = ‖P (e c)‖⁻¹ • P (e c) := by simp [g, hP]
        simp_rw [hg_eq]; have hce := case2_cond_exp_le A k hc hP; dsimp only at hce
        calc (‖A.toEuclideanLin (e c)‖ ^ 2 / frobNormSq A) *
              ∑ i : m, (Complex.normSq (A i c) / ‖A.toEuclideanLin (e c)‖ ^ 2) *
                ‖(luStep A i c).toEuclideanLin (‖P (e c)‖⁻¹ • P (e c))‖ ^ 2
            ≤ (‖A.toEuclideanLin (e c)‖ ^ 2 / frobNormSq A) *
                (2 * A.toEuclideanLin.singularValues 0 ^ 2 *
                  (‖A.toEuclideanLin (Pperp (e c))‖ ^ 2 / ‖A.toEuclideanLin (e c)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hce (div_nonneg (sq_nonneg _) hpos_frob.le)
          _ = (2 * A.toEuclideanLin.singularValues 0 ^ 2 / frobNormSq A) *
                ‖A.toEuclideanLin (Pperp (e c))‖ ^ 2 := by field_simp [hAe_pos.ne', hpos_frob.ne']
  have hparseval : ∑ c : n, ‖A.toEuclideanLin (Pperp (e c))‖ ^ 2 = tailFrobSq A k := by
    let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := A.toEuclideanLin ∘ₗ Pperp.toLinearMap
    have hbasis : ∑ c : n, ‖T (EuclideanSpace.basisFun n ℂ c)‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)), ‖T (v j)‖ ^ 2 := by
      rw [← TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (EuclideanSpace.basisFun n ℂ) T,
        TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v T]
    simp_rw [EuclideanSpace.basisFun_apply n ℂ] at hbasis
    change ∑ c : n, ‖T (e c)‖ ^ 2 = _
    rw [hbasis, tailFrobSq_eq_sum_norm_rightSingularBasis]
    have hsplit (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
        ‖T (v j)‖ ^ 2 = if k ≤ (j : ℕ) then ‖A.toEuclideanLin (v j)‖ ^ 2 else 0 := by
      change ‖A.toEuclideanLin (Pperp (v j))‖ ^ 2 = _; split_ifs with hj
      · have hvj_mem : v j ∈ Vᗮ := by
          rw [v.orthogonal_spanIndices]; exact v.mem_spanIndices_of_mem (by simp [hj])
        rw [Submodule.starProjection_eq_self_iff.mpr hvj_mem]
      · have hvj_orth : v j ∈ Vᗮᗮ := by
          rw [Submodule.orthogonal_orthogonal]
          exact v.mem_spanIndices_of_mem (by simp [not_le.mp hj])
        rw [(Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr hvj_orth, map_zero,
          norm_zero, zero_pow two_ne_zero]
    simp_rw [hsplit, ← Finset.sum_filter]; rfl
  have hg_term :
      ∑ c : n, ∑ i : m, (Complex.normSq (A i c) / frobNormSq A) *
          ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2 ≤ 2 * tailFrobSq A k := by
    calc ∑ c : n, ∑ i : m, (Complex.normSq (A i c) / frobNormSq A) *
            ‖(luStep A i c).toEuclideanLin (g c)‖ ^ 2
        ≤ ∑ c : n, (2 * A.toEuclideanLin.singularValues 0 ^ 2 / frobNormSq A) *
            ‖A.toEuclideanLin (Pperp (e c))‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ hg_col c
      _ = (2 * A.toEuclideanLin.singularValues 0 ^ 2 / frobNormSq A) * tailFrobSq A k := by
          rw [← Finset.mul_sum, hparseval]
      _ ≤ 2 * tailFrobSq A k := by
          have hσ_le : 2 * A.toEuclideanLin.singularValues 0 ^ 2 / frobNormSq A ≤ 2 := by
            rw [div_le_iff₀ hpos_frob]; nlinarith [singularValues_zero_sq_le_frobNormSq hA]
          exact mul_le_mul_of_nonneg_right hσ_le (tailFrobSq_nonneg A k)
  linarith [hstep1, htail_term, hg_term]

end OneStepKyFan

/-! ### 2. Theorem 3, geometric singular-value decay, and non-vacuity witness -/

section Theorem1

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Theorem 3 (residual doubling bound)**: after `k` steps of RPLU, the expected squared
Frobenius norm of the residual satisfies `𝔼[‖A^{(k)}‖_F²] ≤ 4^k · tailFrobSq A k`. -/
theorem integral_rpluResidualPMF_frobNormSq_le (A : Matrix m n ℂ) (k : ℕ) :
    ∫ R, frobNormSq R ∂(rpluResidualPMF A k).toMeasure ≤ 4 ^ k * tailFrobSq A k := by
  induction k generalizing A with
  | zero =>
    rw [rpluResidualPMF_zero, pow_zero, one_mul, tailFrobSq_zero]
    have hpure : ∫ R, frobNormSq R ∂(PMF.pure A).toMeasure = frobNormSq A := by
      rw [PMF.integral_eq_tsum (PMF.pure A) frobNormSq
          (integrable_of_finite_support_pmf (PMF.pure A)
            (by rw [PMF.support_pure]; exact Set.finite_singleton _) _),
        tsum_eq_single A (fun B hB ↦ by simp [PMF.pure_apply_of_ne A B hB])]
      simp
    exact hpure.le
  | succ k ih =>
    rw [integral_rpluResidualPMF_succ_eq_step]
    have hint1 : MeasureTheory.Integrable
        (fun B ↦ ∫ C, frobNormSq C ∂(rpluResidualPMF B k).toMeasure) (rpluStepPMF A).toMeasure :=
      integrable_of_finite_support_pmf _ (finite_support_rpluStepPMF A) _
    have hint2 : MeasureTheory.Integrable
        (fun B ↦ (4 : ℝ) ^ k * tailFrobSq B k) (rpluStepPMF A).toMeasure :=
      integrable_of_finite_support_pmf _ (finite_support_rpluStepPMF A) _
    have hmono := MeasureTheory.integral_mono hint1 hint2 fun B ↦ ih B
    have hone := one_step_tailFrobSq_le A (k + 1); simp only [Nat.add_sub_cancel] at hone
    calc ∫ B, (∫ C, frobNormSq C ∂(rpluResidualPMF B k).toMeasure) ∂(rpluStepPMF A).toMeasure
        ≤ ∫ B, (4 : ℝ) ^ k * tailFrobSq B k ∂(rpluStepPMF A).toMeasure := hmono
      _ = 4 ^ k * ∫ B, tailFrobSq B k ∂(rpluStepPMF A).toMeasure :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 4 ^ k * (4 * tailFrobSq A (k + 1)) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = 4 ^ (k + 1) * tailFrobSq A (k + 1) := by ring

/-- **Theorem 3 (approximant doubling bound, `frobNormSq` form)**: after `k` steps of RPLU,
`𝔼[frobNormSq (A - Â^{(k)})] ≤ 4^k · tailFrobSq A k`. -/
theorem integral_rpluApproxPMF_frobNormSq_sub_le (A : Matrix m n ℂ) (k : ℕ) :
    ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A k).toMeasure ≤ 4 ^ k * tailFrobSq A k := by
  rw [integral_rpluApproxPMF_frobNormSq_sub]
  exact integral_rpluResidualPMF_frobNormSq_le A k

/-- **Theorem 3 (approximant doubling bound, Frobenius norm form)**: after `k` steps of RPLU,
`𝔼[‖A - Â^{(k)}‖_F²] ≤ 4^k · ‖A - A.truncatedSVD k‖_F²`. -/
theorem integral_rpluApproxPMF_frobenius_norm_sub_sq_le (A : Matrix m n ℂ) (k : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    ∫ Ahat, ‖A - Ahat‖ ^ 2 ∂(rpluApproxPMF A k).toMeasure ≤
      4 ^ k * ‖A - A.truncatedSVD k‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← tailFrobSq_eq_frobenius_norm_sub_truncatedSVD_sq]
  simp_rw [← frobNormSq_eq_frobenius_norm_sq]
  exact integral_rpluApproxPMF_frobNormSq_sub_le A k

private lemma tailFrobSq_le_geom_of_le (A : Matrix m n ℂ) {C ρ : ℝ} {k₀ k : ℕ}
    (hk : k₀ ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      k₀ ≤ (j : ℕ) → A.toEuclideanLin.singularValues j ≤ C * ρ ^ (j : ℕ)) :
    4 ^ k * tailFrobSq A k ≤ (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) := by
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  let p := min (Fintype.card n) (Fintype.card m)
  have hterm (j : Fin p) (hj : k ≤ (j : ℕ)) :
      A.toEuclideanLin.singularValues j ^ 2 ≤ C ^ 2 * (ρ ^ 2) ^ (j : ℕ) := by
    refine (pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _)
      (hσ j (hk.trans hj)) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul]
  have htail_le : tailFrobSq A k ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ k ≤ (j : ℕ)), C ^ 2 * (ρ ^ 2) ^ (j : ℕ) := by
    rw [tailFrobSq_def]; exact Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_filter.mp hj).2
  have hsum_Ico :
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ k ≤ (j : ℕ)), C ^ 2 * (ρ ^ 2) ^ (j : ℕ) =
        C ^ 2 * ∑ j ∈ Finset.Ico k p, (ρ ^ 2) ^ j := by
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_Ico] at hi
    exact ⟨⟨i, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, rfl⟩
  have hgeom : ∑ j ∈ Finset.Ico k p, (ρ ^ 2) ^ j ≤ (ρ ^ 2) ^ k / (1 - ρ ^ 2) := by
    by_cases hkp : k ≤ p
    · have hshift : ∑ j ∈ Finset.Ico k p, (ρ ^ 2) ^ j =
          (ρ ^ 2) ^ k * ∑ t ∈ Finset.range (p - k), (ρ ^ 2) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - k)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
          (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
          (fun t ht ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_range] at ht
          exact ⟨k + t, Finset.mem_Ico.mpr ⟨Nat.le_add_right k t, by omega⟩, by omega⟩
        · rw [Finset.mem_Ico] at hj; rw [← pow_add, Nat.add_sub_of_le hj.1]
      rw [hshift, geom_sum_eq hρ2_lt.ne]
      have hden' : ρ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hρ2_lt.ne
      have hgeom_eq : ((ρ ^ 2) ^ (p - k) - 1) / (ρ ^ 2 - 1) =
          (1 - (ρ ^ 2) ^ (p - k)) / (1 - ρ ^ 2) := by field_simp [hden_pos.ne', hden']; ring
      have hnum : ((ρ ^ 2) ^ (p - k) - 1) / (ρ ^ 2 - 1) ≤ 1 / (1 - ρ ^ 2) := by
        rw [hgeom_eq]; gcongr; linarith [pow_nonneg hρ2_nn (p - k)]
      exact (mul_le_mul_of_nonneg_left hnum (pow_nonneg hρ2_nn k)).trans_eq (by ring)
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (pow_nonneg hρ2_nn k) hden_pos.le
  calc 4 ^ k * tailFrobSq A k
      ≤ 4 ^ k * (C ^ 2 * ((ρ ^ 2) ^ k / (1 - ρ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (htail_le.trans ?_) (by positivity)
        rw [hsum_Ico]; exact mul_le_mul_of_nonneg_left hgeom (sq_nonneg C)
    _ = (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) := by
        rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
          show (ρ ^ 2) ^ k = ρ ^ (2 * k) by rw [← pow_mul, mul_comm 2 k], mul_pow]
        ring

/-- **Geometric decay rate corollary** (for `2 ≤ k`): if `σ_j(A) ≤ C · ρ ^ j` for all `j ≥ 2`
with `0 ≤ ρ < 1`, then `𝔼[‖A^{(k)}‖_F²] ≤ (C² / (1 - ρ²)) · (2ρ)^{2k}`. -/
theorem integral_rpluResidualPMF_frobNormSq_le_geom_of_two_le
    (A : Matrix m n ℂ) {C ρ : ℝ} {k : ℕ} (hk : 2 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      2 ≤ (j : ℕ) → A.toEuclideanLin.singularValues j ≤ C * ρ ^ (j : ℕ)) :
    ∫ R, frobNormSq R ∂(rpluResidualPMF A k).toMeasure ≤
      (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) :=
  (integral_rpluResidualPMF_frobNormSq_le A k).trans (tailFrobSq_le_geom_of_le A hk hρ0 hρ1 hσ)

/-- **Geometric decay rate corollary** (for all `k : ℕ`): if `σ_j(A) ≤ C · ρ ^ j` for all `j`
with `0 ≤ ρ < 1`, then `𝔼[‖A^{(k)}‖_F²] ≤ (C² / (1 - ρ²)) · (2ρ)^{2k}`. -/
theorem integral_rpluResidualPMF_frobNormSq_le_geom
    (A : Matrix m n ℂ) {C ρ : ℝ} (k : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      A.toEuclideanLin.singularValues j ≤ C * ρ ^ (j : ℕ)) :
    ∫ R, frobNormSq R ∂(rpluResidualPMF A k).toMeasure ≤
      (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) :=
  (integral_rpluResidualPMF_frobNormSq_le A k).trans
    (tailFrobSq_le_geom_of_le A (Nat.zero_le k) hρ0 hρ1 fun j _ ↦ hσ j)

/-- **Geometric decay rate corollary for the approximant** (for `2 ≤ k`): if `σ_j(A) ≤ C · ρ ^ j`
for all `j ≥ 2` with `0 ≤ ρ < 1`, then `𝔼[‖A - Â^{(k)}‖_F²] ≤ (C² / (1 - ρ²)) · (2ρ)^{2k}`. -/
theorem integral_rpluApproxPMF_frobNormSq_sub_le_geom_of_two_le
    (A : Matrix m n ℂ) {C ρ : ℝ} {k : ℕ} (hk : 2 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      2 ≤ (j : ℕ) → A.toEuclideanLin.singularValues j ≤ C * ρ ^ (j : ℕ)) :
    ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A k).toMeasure ≤
      (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) := by
  rw [integral_rpluApproxPMF_frobNormSq_sub]
  exact integral_rpluResidualPMF_frobNormSq_le_geom_of_two_le A hk hρ0 hρ1 hσ

/-- **Geometric decay rate corollary for the approximant** (for all `k : ℕ`): if
`σ_j(A) ≤ C · ρ ^ j` for all `j` with `0 ≤ ρ < 1`, then
`𝔼[‖A - Â^{(k)}‖_F²] ≤ (C² / (1 - ρ²)) · (2ρ)^{2k}`. -/
theorem integral_rpluApproxPMF_frobNormSq_sub_le_geom
    (A : Matrix m n ℂ) {C ρ : ℝ} (k : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hσ : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      A.toEuclideanLin.singularValues j ≤ C * ρ ^ (j : ℕ)) :
    ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A k).toMeasure ≤
      (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k) := by
  rw [integral_rpluApproxPMF_frobNormSq_sub]
  exact integral_rpluResidualPMF_frobNormSq_le_geom A k hρ0 hρ1 hσ

/-- For `0 ≤ ρ < 1 / 2`, the geometric doubling bound `(C² / (1 - ρ²)) · (2ρ)^{2k}` converges
to `0` as `k → ∞`. -/
theorem tendsto_geom_doubling_bound (C : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) :
    Tendsto (fun k : ℕ ↦ (C ^ 2 / (1 - ρ ^ 2)) * (2 * ρ) ^ (2 * k)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ((2 * ρ) ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
  simpa [pow_mul, mul_zero] using (tendsto_const_nhds.mul hpow :
    Tendsto (fun k : ℕ ↦ (C ^ 2 / (1 - ρ ^ 2)) * ((2 * ρ) ^ 2) ^ k) atTop
      (𝓝 ((C ^ 2 / (1 - ρ ^ 2)) * 0)))

omit [DecidableEq n] in
/-- The expected squared Frobenius norm of the `k`-step residual `rpluResidualPMF A k` converges
to `0` as `k → ∞`. -/
theorem tendsto_integral_rpluResidualPMF_frobNormSq (A : Matrix m n ℂ) :
    Tendsto (fun k : ℕ ↦ ∫ R, frobNormSq R ∂(rpluResidualPMF A k).toMeasure) atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun k ↦ MeasureTheory.integral_nonneg fun R ↦ frobNormSq_nonneg R) ?_
  rw [eventually_atTop]; refine ⟨min (Fintype.card n) (Fintype.card m), fun k hk ↦ ?_⟩
  simpa [tailFrobSq_eq_zero_of_card_le A hk] using integral_rpluResidualPMF_frobNormSq_le A k

omit [DecidableEq n] in
/-- The expected squared Frobenius approximation error `𝔼[frobNormSq (A - Â^{(k)})]` converges
to `0` as `k → ∞`. -/
theorem tendsto_integral_rpluApproxPMF_frobNormSq_sub (A : Matrix m n ℂ) :
    Tendsto (fun k : ℕ ↦ ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A k).toMeasure)
      atTop (𝓝 0) := by
  simpa only [integral_rpluApproxPMF_frobNormSq_sub] using
    tendsto_integral_rpluResidualPMF_frobNormSq A

/-- Concrete full-rank `2 × 2` witness `A = ![![2, 1], ![1, 2]]` at `k = 1` jointly instantiating
Theorem 3 (`integral_rpluResidualPMF_frobNormSq_le`, `integral_rpluApproxPMF_frobNormSq_sub_le`)
and the geometric decay bound (`integral_rpluResidualPMF_frobNormSq_le_geom` with `C = 3` and
`ρ = 1 / 3 < 1 / 2`): `tailFrobSq A 1 = 1`, `𝔼[‖A^{(1)}‖_F²] = 𝔼[‖A - Â^{(1)}‖_F²] = 18 / 5`
(strictly between `1` and `4 ^ 1 * tailFrobSq A 1 = 4`), and `σ_0(A) = 3`, `σ_1(A) = 1`. -/
theorem doubling_bound_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
    tailFrobSq A 1 = 1 ∧
      ∫ R, frobNormSq R ∂(rpluResidualPMF A 1).toMeasure = 18 / 5 ∧
      ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A 1).toMeasure = 18 / 5 ∧
      (∀ j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
        A.toEuclideanLin.singularValues j ≤ 3 * (1 / 3 : ℝ) ^ (j : ℕ)) := by
  intro A
  have hfrob : frobNormSq A = 10 := by simp [frobNormSq_def, Fin.sum_univ_two, A]; norm_num
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, frobNormSq_zero] at hfrob; norm_num at hfrob
  have htail_le : tailFrobSq A 1 ≤ 1 := by
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec (fun _ ↦ (3 / 2 : ℂ)) (fun _ ↦ 1)
    have hsub : frobNormSq (A - B) = 1 := by
      simp [frobNormSq_def, Fin.sum_univ_two, A, B, Matrix.vecMulVec_apply]; norm_num
    exact (tailFrobSq_le_frobNormSq_sub_of_rank_le A (Matrix.rank_vecMulVec_le _ _)).trans_eq hsub
  have hσ₀_sq_le : A.toEuclideanLin.singularValues 0 ^ 2 ≤ 9 := by
    have hN : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    let idx₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) := ⟨0, by omega⟩
    let v₀ := A.toEuclideanLin.rightSingularBasis idx₀
    have hv₀_norm : Complex.normSq (v₀ 0) + Complex.normSq (v₀ 1) = 1 := by
      have h1 : ‖v₀‖ ^ 2 = 1 := by rw [A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx₀]; simp
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq] at h1
    have hAv₀ : A.toEuclideanLin.singularValues 0 ^ 2 =
        Complex.normSq (2 * v₀ 0 + v₀ 1) + Complex.normSq (v₀ 0 + 2 * v₀ 1) := by
      have h := congrArg (· ^ 2) (A.toEuclideanLin.norm_apply_rightSingularBasis idx₀)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq] at h
      simpa [idx₀, v₀, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using h.symm
    have hid : 9 * (Complex.normSq (v₀ 0) + Complex.normSq (v₀ 1)) -
        (Complex.normSq (2 * v₀ 0 + v₀ 1) + Complex.normSq (v₀ 0 + 2 * v₀ 1)) =
        4 * Complex.normSq (v₀ 0 - v₀ 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    linarith [Complex.normSq_nonneg (v₀ 0 - v₀ 1), hv₀_norm, hAv₀, hid]
  have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
  have htail0 : A.toEuclideanLin.singularValues 0 ^ 2 + A.toEuclideanLin.singularValues 1 ^ 2 =
      10 := by
    have h0 := tailFrobSq_zero A
    rw [hfrob, tailFrobSq_def, Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _),
      ← (finCongr hcard).symm.sum_comp] at h0
    simpa [Fin.sum_univ_two] using h0
  have htail1_eq : tailFrobSq A 1 = A.toEuclideanLin.singularValues 1 ^ 2 := by
    rw [tailFrobSq_def, Finset.sum_filter, ← (finCongr hcard).symm.sum_comp]
    simp [Fin.sum_univ_two]
  have htail1 : tailFrobSq A 1 = 1 := by linarith [htail_le, hσ₀_sq_le, htail0, htail1_eq]
  have hσ₀ : A.toEuclideanLin.singularValues 0 = 3 := by
    nlinarith [A.toEuclideanLin.singularValues_nonneg 0, htail0, htail1_eq, htail1]
  have hσ₁ : A.toEuclideanLin.singularValues 1 = 1 := by
    nlinarith [A.toEuclideanLin.singularValues_nonneg 1, htail1_eq, htail1]
  have hexp : ∫ R, frobNormSq R ∂(rpluResidualPMF A 1).toMeasure = 18 / 5 := by
    rw [rpluResidualPMF_one, integral_rpluStepPMF hA_ne, hfrob]
    simp only [Fin.sum_univ_two, smul_eq_mul, frobNormSq_def, luStep_apply, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨htail1, hexp, by rw [integral_rpluApproxPMF_frobNormSq_sub, hexp], fun j ↦ ?_⟩
  have hj : (j : ℕ) < 2 := by simpa using j.isLt
  interval_cases hval : (j : ℕ)
  · rw [hσ₀]; norm_num
  · rw [hσ₁]; norm_num
end Theorem1
end Papers.arxiv_2601_22344
end
