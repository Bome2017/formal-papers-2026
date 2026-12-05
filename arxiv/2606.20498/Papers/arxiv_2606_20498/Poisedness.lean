module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2606_20498.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-Poisedness, Full Linearity, and Pivoted Vandermonde Bounds

Formalization of polynomial interpolation poisedness, Euclidean-ball Markov bounds for quadratic
models, Lagrange interpolation error bounds, canonical simplex poisedness, and LU partial-pivoting
Vandermonde poisedness on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. Non-strict and strict trust-region full linearity (`IsFullyLinearOnBall`,
   `IsStrictlyFullyLinearOnBall`), monotonicity in error constants, strictening by positive slack,
   and immediate gradient and value bounds at the trust-region center.
2. Self-contained Euclidean-ball Markov inequalities bounding `|p.c|`, `‖p.g‖`, `‖hessCLM p.H‖`,
   and `‖gradient p.eval (p.xc + s)‖` from a uniform closed-ball bound `|p.eval x| ≤ Λ`, proved
   via quadratic step differences and symmetric operator polarization.
3. `Λ`-poised Lagrange quadratic bases (`IsLambdaPoisedBasis`, `IsLambdaPoised`), the Lagrange
   interpolant `lagrangeInterpPoly`, and the full-linearity and uniform Hessian-norm theorem
   `isFullyLinearOnBall_lagrangeInterpPoly` for smooth objectives with Lipschitz gradients,
   together with `ContDiff ℝ 2` / bounded-`gradHessian` bridges.
4. Canonical `(n + 1)`-point coordinate-simplex `(1 + n)`-poised Lagrange basis (`simplexPoints`,
   `simplexLagrangeBasis`, `isLambdaPoisedBasis_simplex`).
5. Scaled and shifted quadratic monomial basis (`QuadMonomialIdx`, `quadMonomialPoly`) of
   cardinality `(n + 1) * (n + 2) / 2`, scaled Vandermonde matrix `scaledVandermonde`, and
   the LU partial-pivoting poisedness theorem `isLambdaPoised_of_hasLUPartialPivotBound` yielding
   explicit poisedness constants `luPoisedDimConst m τ` and `luPoisedConst n τ`.

## Main declarations

- **Full linearity on trust-region balls**: `IsFullyLinearOnBall`, `IsStrictlyFullyLinearOnBall`,
  `IsFullyLinearOnBall.mono`, `IsFullyLinearOnBall.to_strict`,
  `norm_gradient_sub_g_le_of_isFullyLinearOnBall`, `abs_f_xc_sub_c_le_of_isFullyLinearOnBall`.
- **Euclidean-ball Markov bounds**: `abs_c_le_of_ball_bound`, `norm_g_le_of_ball_bound`,
  `opNorm_hessCLM_le_of_ball_bound`, `norm_gradient_le_of_ball_bound`.
- **`Λ`-poisedness & Lagrange interpolation**: `IsLambdaPoisedBasis`, `IsLambdaPoised`,
  `lagrangeInterpPoly`, `eval_lagrangeInterpPoly`, `gradient_eval_lagrangeInterpPoly`,
  `eval_lagrangeInterpPoly_sample`, `isFullyLinearOnBall_lagrangeInterpPoly`,
  `lipschitzWith_gradient_of_norm_gradHessian_le`, `lipschitzWith_gradient_of_contDiff_two`.
- **Canonical simplex poised set**: `simplexPoints`, `simplexLagrangeBasis`,
  `isLambdaPoisedBasis_simplex`, `isLambdaPoised_simplexPoints`.
- **Scaled Vandermonde & LU partial pivoting**: `QuadMonomialIdx`, `card_quadMonomialIdx`,
  `quadMonomialPoly`, `scaledVandermonde`, `HasLUPartialPivotBound`, `luPoisedDimConst`,
  `luPoisedConst`, `isLambdaPoised_of_hasLUPartialPivotBound`,
  `isLambdaPoised_luPoisedConst_of_hasLUPartialPivotBound`.

## Source correspondence

- `article.tex`:
  -  (lines 384–393): `IsFullyLinearOnBall`,
    `IsStrictlyFullyLinearOnBall`, `IsFullyLinearOnBall.to_strict`,
    `norm_gradient_sub_g_le_of_isFullyLinearOnBall`, `abs_f_xc_sub_c_le_of_isFullyLinearOnBall`.
  -  (lines 395–396): `abs_c_le_of_ball_bound`,
    `norm_g_le_of_ball_bound`, `opNorm_hessCLM_le_of_ball_bound`,
    `norm_gradient_le_of_ball_bound`, `IsLambdaPoisedBasis`, `IsLambdaPoised`,
    `lagrangeInterpPoly`, `isFullyLinearOnBall_lagrangeInterpPoly`, `simplexPoints`,
    `simplexLagrangeBasis`, `isLambdaPoisedBasis_simplex`.
  -  (lines 88, 100),  (line 398):
    `lipschitzWith_gradient_of_norm_gradHessian_le`, `QuadMonomialIdx`, `card_quadMonomialIdx`,
    `quadMonomialPoly`, `scaledVandermonde`, `HasLUPartialPivotBound`, `luPoisedDimConst`,
    `luPoisedConst`, `isLambdaPoised_of_hasLUPartialPivotBound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_20498

/-! ### Full Linearity of Quadratic Trust-Region Models -/

/-- Full linearity of a centered quadratic model `q` for `f` on the closed trust-region ball of
radius `R` around `q.xc`: gradient error bounded by `κeg * R` and function-value error bounded by
`κef * R ^ 2` for every displacement `s` with `‖s‖ ≤ R`. -/
def IsFullyLinearOnBall {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (R κef κeg : ℝ) : Prop :=
  ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
    ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ ≤ κeg * R ∧
      |f (q.xc + s) - q.eval (q.xc + s)| ≤ κef * R ^ 2

lemma isFullyLinearOnBall_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (R κef κeg : ℝ) :
    IsFullyLinearOnBall f q R κef κeg =
      ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
        ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ ≤ κeg * R ∧
          |f (q.xc + s) - q.eval (q.xc + s)| ≤ κef * R ^ 2 := rfl

@[simp, grind =]
lemma isFullyLinearOnBall_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg : ℝ} :
    IsFullyLinearOnBall f q R κef κeg ↔
      ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
        ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ ≤ κeg * R ∧
          |f (q.xc + s) - q.eval (q.xc + s)| ≤ κef * R ^ 2 := Iff.rfl

/-- Reformulation of `IsFullyLinearOnBall` directly over points `x ∈ Metric.closedBall q.xc R`. -/
lemma isFullyLinearOnBall_iff_closedBall {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg : ℝ} :
    IsFullyLinearOnBall f q R κef κeg ↔
      ∀ x ∈ Metric.closedBall q.xc R,
        ‖gradient f x - gradient q.eval x‖ ≤ κeg * R ∧
          |f x - q.eval x| ≤ κef * R ^ 2 := by
  refine ⟨fun h x hx ↦ ?_, fun h s hs ↦ ?_⟩
  · simpa only [add_sub_cancel] using h (x - q.xc) (mem_closedBall_iff_norm.mp hx)
  · exact h (q.xc + s) (by rwa [mem_closedBall_iff_norm, add_sub_cancel_left])

/-- Strict full linearity of a centered quadratic model `q` for `f` on the closed trust-region
ball of radius `R` around `q.xc`, with strict inequalities `< κeg * R` and `< κef * R ^ 2`. -/
def IsStrictlyFullyLinearOnBall {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (R κef κeg : ℝ) : Prop :=
  ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
    ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ < κeg * R ∧
      |f (q.xc + s) - q.eval (q.xc + s)| < κef * R ^ 2

lemma isStrictlyFullyLinearOnBall_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (R κef κeg : ℝ) :
    IsStrictlyFullyLinearOnBall f q R κef κeg =
      ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
        ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ < κeg * R ∧
          |f (q.xc + s) - q.eval (q.xc + s)| < κef * R ^ 2 := rfl

@[simp, grind =]
lemma isStrictlyFullyLinearOnBall_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg : ℝ} :
    IsStrictlyFullyLinearOnBall f q R κef κeg ↔
      ∀ s : EuclideanSpace ℝ (Fin n), ‖s‖ ≤ R →
        ‖gradient f (q.xc + s) - gradient q.eval (q.xc + s)‖ < κeg * R ∧
          |f (q.xc + s) - q.eval (q.xc + s)| < κef * R ^ 2 := Iff.rfl

/-- Strict full linearity implies non-strict full linearity with the same constants. -/
theorem IsStrictlyFullyLinearOnBall.isFullyLinearOnBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {q : CenteredQuadPoly n} {R κef κeg : ℝ}
    (h : IsStrictlyFullyLinearOnBall f q R κef κeg) :
    IsFullyLinearOnBall f q R κef κeg :=
  fun s hs ↦ ⟨(h s hs).1.le, (h s hs).2.le⟩

/-- Monotonicity of `IsFullyLinearOnBall` under enlarging `(κef, κeg)`. -/
theorem IsFullyLinearOnBall.mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg κef' κeg' : ℝ}
    (h : IsFullyLinearOnBall f q R κef κeg) (hef : κef ≤ κef') (heg : κeg ≤ κeg') :
    IsFullyLinearOnBall f q R κef' κeg' := by
  intro s hs
  obtain ⟨hg, hf⟩ := h s hs
  exact ⟨hg.trans (mul_le_mul_of_nonneg_right heg ((norm_nonneg s).trans hs)),
    hf.trans (mul_le_mul_of_nonneg_right hef (sq_nonneg R))⟩

/-- Monotonicity of `IsStrictlyFullyLinearOnBall` under enlarging `(κef, κeg)`. -/
theorem IsStrictlyFullyLinearOnBall.mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg κef' κeg' : ℝ}
    (h : IsStrictlyFullyLinearOnBall f q R κef κeg) (hef : κef ≤ κef') (heg : κeg ≤ κeg') :
    IsStrictlyFullyLinearOnBall f q R κef' κeg' := by
  intro s hs
  obtain ⟨hg, hf⟩ := h s hs
  exact ⟨hg.trans_le (mul_le_mul_of_nonneg_right heg ((norm_nonneg s).trans hs)),
    hf.trans_le (mul_le_mul_of_nonneg_right hef (sq_nonneg R))⟩

/-- Adding any positive slack `0 < δ` to `(κef, κeg)` upgrades non-strict full linearity on a
positive-radius ball `0 < R` to `IsStrictlyFullyLinearOnBall`. -/
theorem IsFullyLinearOnBall.to_strict {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : CenteredQuadPoly n} {R κef κeg : ℝ}
    (h : IsFullyLinearOnBall f q R κef κeg) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    IsStrictlyFullyLinearOnBall f q R (κef + δ) (κeg + δ) := by
  intro s hs
  obtain ⟨hg, hf⟩ := h s hs
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  exact ⟨by nlinarith, by nlinarith⟩

/-- Evaluating `IsFullyLinearOnBall` at `s = 0` bounds the center gradient discrepancy
`‖gradient f q.xc - q.g‖ ≤ κeg * R`. -/
theorem norm_gradient_sub_g_le_of_isFullyLinearOnBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {q : CenteredQuadPoly n} {R κef κeg : ℝ}
    (hR : 0 ≤ R) (h : IsFullyLinearOnBall f q R κef κeg) :
    ‖gradient f q.xc - q.g‖ ≤ κeg * R := by
  simpa only [add_zero, CenteredQuadPoly.gradient_eval, sub_self, map_zero] using
    (h 0 (by simpa only [norm_zero] using hR)).1

/-- Evaluating `IsFullyLinearOnBall` at `s = 0` bounds the center value discrepancy
`|f q.xc - q.c| ≤ κef * R ^ 2`. -/
theorem abs_f_xc_sub_c_le_of_isFullyLinearOnBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {q : CenteredQuadPoly n} {R κef κeg : ℝ}
    (hR : 0 ≤ R) (h : IsFullyLinearOnBall f q R κef κeg) :
    |f q.xc - q.c| ≤ κef * R ^ 2 := by
  simpa only [add_zero, CenteredQuadPoly.eval_xc] using
    (h 0 (by simpa only [norm_zero] using hR)).2

/-! ### Euclidean-Ball Markov Bounds for Centered Quadratic Polynomials -/

/-- Polarization bound for a symmetric continuous linear operator on a real inner product space:
if `|⟪u, T u⟫_ℝ| ≤ C` on the closed unit ball (`0 ≤ C`), then `‖T‖ ≤ C`. -/
private lemma opNorm_le_of_abs_inner_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C) (hquad : ∀ u : E, ‖u‖ ≤ 1 → |⟪u, T u⟫_ℝ| ≤ C) :
    ‖T‖ ≤ C := by
  have hhom : ∀ w : E, |⟪w, T w⟫_ℝ| ≤ C * ‖w‖ ^ 2 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : E := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hw_eq : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      have heq : ⟪w, T w⟫_ℝ = ‖w‖ ^ 2 * ⟪u, T u⟫_ℝ := by
        conv_lhs => rw [hw_eq]
        rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖), mul_comm]
      exact mul_le_mul_of_nonneg_right (hquad u hu_norm) (sq_nonneg ‖w‖)
  have hbilin : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |⟪u, T v⟫_ℝ| ≤ C := fun u v hu hv ↦ by
    have hsym : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by
      have hvu : ⟪T v, u⟫_ℝ = ⟪v, T u⟫_ℝ := hT v u
      rw [← hvu, real_inner_comm]
    have hpol : ⟪u + v, T (u + v)⟫_ℝ - ⟪u - v, T (u - v)⟫_ℝ = 4 * ⟪u, T v⟫_ℝ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, hsym]; ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]; ring
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have h4 : (4 : ℝ) * |⟪u, T v⟫_ℝ| = |4 * ⟪u, T v⟫_ℝ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsum_le : 4 * |⟪u, T v⟫_ℝ| ≤ 4 * C := by
      calc 4 * |⟪u, T v⟫_ℝ| = |4 * ⟪u, T v⟫_ℝ| := h4
        _ = |⟪u + v, T (u + v)⟫_ℝ - ⟪u - v, T (u - v)⟫_ℝ| := by rw [hpol]
        _ ≤ |⟪u + v, T (u + v)⟫_ℝ| + |⟪u - v, T (u - v)⟫_ℝ| := abs_sub _ _
        _ ≤ C * ‖u + v‖ ^ 2 + C * ‖u - v‖ ^ 2 := add_le_add (hhom (u + v)) (hhom (u - v))
        _ = C * (2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) := by rw [← mul_add, hpar]
        _ ≤ 4 * C := by nlinarith
    linarith
  refine ContinuousLinearMap.opNorm_le_bound T hC fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hTx : T x = 0
    · rw [hTx, norm_zero]; exact mul_nonneg hC (norm_nonneg x)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let v : E := ‖x‖⁻¹ • x
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hTv_pos : 0 < ‖T v‖ := norm_pos_iff.mpr
        (by rw [map_smul]; exact smul_ne_zero (inv_ne_zero hx_pos.ne') hTx)
      let u : E := ‖T v‖⁻¹ • T v
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTv_pos.le),
          inv_mul_cancel₀ hTv_pos.ne']
      have h_uv := hbilin u v hu_norm hv_norm
      have h_inner : ⟪u, T v⟫_ℝ = ‖T v‖ := by
        simp only [u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hTv_pos.ne']
      have hTv_norm : ‖T v‖ = ‖x‖⁻¹ * ‖T x‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      rw [h_inner, abs_of_nonneg hTv_pos.le, hTv_norm] at h_uv
      have hmul := mul_le_mul_of_nonneg_right h_uv hx_pos.le
      have hlhs : ‖x‖⁻¹ * ‖T x‖ * ‖x‖ = ‖T x‖ := by field_simp [hx_pos.ne']
      rwa [hlhs] at hmul

/-- Constant-term Markov bound: if `|p.eval x| ≤ Λ` on `Metric.closedBall p.xc R` (`0 ≤ R`), then
`|p.c| ≤ Λ`. -/
theorem abs_c_le_of_ball_bound {n : ℕ} (p : CenteredQuadPoly n) {R Λ : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ x ∈ Metric.closedBall p.xc R, |p.eval x| ≤ Λ) :
    |p.c| ≤ Λ := by
  simpa only [CenteredQuadPoly.eval_xc] using hbound p.xc (Metric.mem_closedBall_self hR)

/-- Linear-term Markov bound: if `|p.eval x| ≤ Λ` on `Metric.closedBall p.xc R` (`0 < R`), then
`‖p.g‖ ≤ Λ / R`. -/
theorem norm_g_le_of_ball_bound {n : ℕ} (p : CenteredQuadPoly n) {R Λ : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ Metric.closedBall p.xc R, |p.eval x| ≤ Λ) :
    ‖p.g‖ ≤ Λ / R := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (abs_c_le_of_ball_bound p hR.le hbound)
  by_cases hg : p.g = 0
  · rw [hg, norm_zero]; exact div_nonneg hΛ hR.le
  · have hg_pos : 0 < ‖p.g‖ := norm_pos_iff.mpr hg
    let s : EuclideanSpace ℝ (Fin n) := (R / ‖p.g‖) • p.g
    have hs_norm : ‖s‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hg_pos.le),
        div_mul_cancel₀ R hg_pos.ne']
    have hmem_pos : p.xc + s ∈ Metric.closedBall p.xc R := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, hs_norm]
    have hmem_neg : p.xc + (-s) ∈ Metric.closedBall p.xc R := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_neg, hs_norm]
    have hdiff : p.eval (p.xc + s) - p.eval (p.xc + (-s)) = 2 * R * ‖p.g‖ := by
      rw [p.eval_add_step, p.eval_add_step, map_neg, inner_neg_right, inner_neg_left,
        inner_neg_right]
      have hgs : ⟪p.g, s⟫_ℝ = R * ‖p.g‖ := by
        simp only [s, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hg_pos.ne']
      linarith
    have hle_pos : p.eval (p.xc + s) ≤ Λ := (le_abs_self _).trans (hbound _ hmem_pos)
    have hle_neg : -p.eval (p.xc + (-s)) ≤ Λ := (neg_le_abs _).trans (hbound _ hmem_neg)
    rw [le_div_iff₀ hR]; linarith

/-- Quadratic-term Markov bound: if `|p.eval x| ≤ Λ` on `Metric.closedBall p.xc R` (`0 < R`), then
`‖hessCLM p.H‖ ≤ 4 * Λ / R ^ 2`. -/
theorem opNorm_hessCLM_le_of_ball_bound {n : ℕ} (p : CenteredQuadPoly n) {R Λ : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ Metric.closedBall p.xc R, |p.eval x| ≤ Λ) :
    ‖hessCLM p.H‖ ≤ 4 * Λ / R ^ 2 := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (abs_c_le_of_ball_bound p hR.le hbound)
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  refine opNorm_le_of_abs_inner_self_le p.isSymmetric_hessCLM (by positivity) fun u hu ↦ ?_
  let s : EuclideanSpace ℝ (Fin n) := R • u
  have hs_norm : ‖s‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith [norm_nonneg u]
  have hmem_pos : p.xc + s ∈ Metric.closedBall p.xc R := by
    rwa [mem_closedBall_iff_norm, add_sub_cancel_left]
  have hmem_neg : p.xc + (-s) ∈ Metric.closedBall p.xc R := by
    rwa [mem_closedBall_iff_norm, add_sub_cancel_left, norm_neg]
  have hsec : p.eval (p.xc + s) + p.eval (p.xc + (-s)) - 2 * p.c =
      R ^ 2 * ⟪u, hessCLM p.H u⟫_ℝ := by
    rw [p.eval_add_step, p.eval_add_step, map_neg, inner_neg_right, inner_neg_left,
      inner_neg_right]
    simp only [s, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have habs : R ^ 2 * |⟪u, hessCLM p.H u⟫_ℝ| ≤ 4 * Λ := by
    calc R ^ 2 * |⟪u, hessCLM p.H u⟫_ℝ|
        = |R ^ 2 * ⟪u, hessCLM p.H u⟫_ℝ| := by rw [abs_mul, abs_of_pos hR2]
      _ = |(p.eval (p.xc + s) + p.eval (p.xc + (-s))) - 2 * p.c| := by rw [← hsec]
      _ ≤ |p.eval (p.xc + s) + p.eval (p.xc + (-s))| + |2 * p.c| := abs_sub _ _
      _ ≤ |p.eval (p.xc + s)| + |p.eval (p.xc + (-s))| + 2 * |p.c| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_add_le (p.eval (p.xc + s)) (p.eval (p.xc + (-s)))]
      _ ≤ 4 * Λ := by
          linarith [hbound _ hmem_pos, hbound _ hmem_neg, abs_c_le_of_ball_bound p hR.le hbound]
  rw [le_div_iff₀ hR2]; linarith

/-- Gradient Markov bound on the closed trust-region ball: if `|p.eval x| ≤ Λ` on
`Metric.closedBall p.xc R` (`0 < R`), then `‖gradient p.eval (p.xc + s)‖ ≤ 5 * Λ / R` for every
step `‖s‖ ≤ R`. -/
theorem norm_gradient_le_of_ball_bound {n : ℕ} (p : CenteredQuadPoly n) {R Λ : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ Metric.closedBall p.xc R, |p.eval x| ≤ Λ)
    {s : EuclideanSpace ℝ (Fin n)} (hs : ‖s‖ ≤ R) :
    ‖gradient p.eval (p.xc + s)‖ ≤ 5 * Λ / R := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (abs_c_le_of_ball_bound p hR.le hbound)
  have hg_le := norm_g_le_of_ball_bound p hR hbound
  have hH_le := opNorm_hessCLM_le_of_ball_bound p hR hbound
  rw [CenteredQuadPoly.gradient_eval, add_sub_cancel_left]
  calc ‖p.g + hessCLM p.H s‖ ≤ ‖p.g‖ + ‖hessCLM p.H s‖ := norm_add_le _ _
    _ ≤ ‖p.g‖ + ‖hessCLM p.H‖ * ‖s‖ := add_le_add_right ((hessCLM p.H).le_opNorm s) ‖p.g‖
    _ ≤ Λ / R + (4 * Λ / R ^ 2) * R :=
        add_le_add hg_le (mul_le_mul hH_le hs (norm_nonneg s) (by positivity))
    _ = 5 * Λ / R := by field_simp [hR.ne']; ring

/-! ### `Λ`-Poised Lagrange Bases and Full Linearity of Quadratic Interpolants -/

/-- `l : Fin m → CenteredQuadPoly n` is a `Λ`-poised Lagrange quadratic interpolation basis for
the sample set `X : Fin m → EuclideanSpace ℝ (Fin n)` on `Metric.closedBall xc R`: all basis
polynomials share center `xc`, all points `X i` lie in `Metric.closedBall xc R`, `l` satisfies the
Kronecker delta interpolation identity, reproduces all affine functions, and satisfies
`|(l i).eval x| ≤ Λ` across `Metric.closedBall xc R`. -/
def IsLambdaPoisedBasis {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R Λ : ℝ) (l : Fin m → CenteredQuadPoly n) : Prop :=
  (∀ i, (l i).xc = xc) ∧
    (∀ i, X i ∈ Metric.closedBall xc R) ∧
    (∀ i j, (l i).eval (X j) = if i = j then 1 else 0) ∧
    (∀ (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)),
      a + ⟪b, x - xc⟫_ℝ = ∑ i, (a + ⟪b, X i - xc⟫_ℝ) * (l i).eval x) ∧
    (∀ i, ∀ x ∈ Metric.closedBall xc R, |(l i).eval x| ≤ Λ)

lemma isLambdaPoisedBasis_def {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R Λ : ℝ) (l : Fin m → CenteredQuadPoly n) :
    IsLambdaPoisedBasis X xc R Λ l =
      ((∀ i, (l i).xc = xc) ∧
        (∀ i, X i ∈ Metric.closedBall xc R) ∧
        (∀ i j, (l i).eval (X j) = if i = j then 1 else 0) ∧
        (∀ (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)),
          a + ⟪b, x - xc⟫_ℝ = ∑ i, (a + ⟪b, X i - xc⟫_ℝ) * (l i).eval x) ∧
        (∀ i, ∀ x ∈ Metric.closedBall xc R, |(l i).eval x| ≤ Λ)) := rfl

@[simp, grind =]
lemma isLambdaPoisedBasis_iff {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} {l : Fin m → CenteredQuadPoly n} :
    IsLambdaPoisedBasis X xc R Λ l ↔
      (∀ i, (l i).xc = xc) ∧
        (∀ i, X i ∈ Metric.closedBall xc R) ∧
        (∀ i j, (l i).eval (X j) = if i = j then 1 else 0) ∧
        (∀ (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)),
          a + ⟪b, x - xc⟫_ℝ = ∑ i, (a + ⟪b, X i - xc⟫_ℝ) * (l i).eval x) ∧
        (∀ i, ∀ x ∈ Metric.closedBall xc R, |(l i).eval x| ≤ Λ) := Iff.rfl

/-- Sample set `X` is `Λ`-poised on `Metric.closedBall xc R` if it admits a `Λ`-poised Lagrange
quadratic basis `l`. -/
def IsLambdaPoised {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R Λ : ℝ) : Prop :=
  ∃ l : Fin m → CenteredQuadPoly n, IsLambdaPoisedBasis X xc R Λ l

lemma isLambdaPoised_def {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R Λ : ℝ) :
    IsLambdaPoised X xc R Λ =
      ∃ l : Fin m → CenteredQuadPoly n, IsLambdaPoisedBasis X xc R Λ l := rfl

@[simp, grind =]
lemma isLambdaPoised_iff {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} :
    IsLambdaPoised X xc R Λ ↔
      ∃ l : Fin m → CenteredQuadPoly n, IsLambdaPoisedBasis X xc R Λ l := Iff.rfl

/-- Any `Λ`-poised basis has at least one sample point (`0 < m`) by constant reproduction
`1 = ∑ l_i`. -/
theorem IsLambdaPoisedBasis.card_pos {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} {l : Fin m → CenteredQuadPoly n}
    (hl : IsLambdaPoisedBasis X xc R Λ l) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  have h1 := hl.2.2.2.1 1 0 xc
  simp at h1

/-- Any `Λ`-poised basis satisfies `1 ≤ Λ`, since `|(l 0).eval (X 0)| = 1` with `X 0` in the
ball. -/
theorem IsLambdaPoisedBasis.one_le_lambda {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} {l : Fin m → CenteredQuadPoly n}
    (hl : IsLambdaPoisedBasis X xc R Λ l) : 1 ≤ Λ := by
  let i₀ : Fin m := ⟨0, hl.card_pos⟩
  have hbound := hl.2.2.2.2 i₀ (X i₀) (hl.2.1 i₀)
  rw [hl.2.2.1 i₀ i₀] at hbound
  simpa using hbound

/-- Monotonicity of `IsLambdaPoisedBasis` in the bound `Λ ≤ Λ'`. -/
theorem IsLambdaPoisedBasis.mono {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ Λ' : ℝ} {l : Fin m → CenteredQuadPoly n}
    (hl : IsLambdaPoisedBasis X xc R Λ l) (hΛ : Λ ≤ Λ') :
    IsLambdaPoisedBasis X xc R Λ' l :=
  ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, fun i x hx ↦ (hl.2.2.2.2 i x hx).trans hΛ⟩

/-- Monotonicity of `IsLambdaPoised` in the bound `Λ ≤ Λ'`. -/
theorem IsLambdaPoised.mono {n m : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ Λ' : ℝ}
    (h : IsLambdaPoised X xc R Λ) (hΛ : Λ ≤ Λ') :
    IsLambdaPoised X xc R Λ' := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, hl.mono hΛ⟩

private lemma hessCLM_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) ℝ) :
    hessCLM (∑ i ∈ s, M i) = ∑ i ∈ s, hessCLM (M i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hessCLM_add, ih]

/-- Weighted linear combination `∑ i, w i * (l i).eval` of centered quadratic polynomials sharing
center `xc`. -/
noncomputable def weightedComboPoly {n m : ℕ} (w : Fin m → ℝ)
    (xc : EuclideanSpace ℝ (Fin n)) (l : Fin m → CenteredQuadPoly n) : CenteredQuadPoly n where
  xc := xc
  c := ∑ i, w i * (l i).c
  g := ∑ i, w i • (l i).g
  H := ∑ i, w i • (l i).H
  hSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (l i).hSymm.eq]

lemma eval_weightedComboPoly {n m : ℕ} (w : Fin m → ℝ)
    (xc : EuclideanSpace ℝ (Fin n)) (l : Fin m → CenteredQuadPoly n)
    (hc : ∀ i, (l i).xc = xc) (x : EuclideanSpace ℝ (Fin n)) :
    (weightedComboPoly w xc l).eval x = ∑ i, w i * (l i).eval x := by
  have hsub := (weightedComboPoly w xc l).eval_sub_xc x
  have hxc : (weightedComboPoly w xc l).xc = xc := rfl
  have hc0 : (weightedComboPoly w xc l).c = ∑ i, w i * (l i).c := rfl
  have hg0 : (weightedComboPoly w xc l).g = ∑ i, w i • (l i).g := rfl
  have hH0 : (weightedComboPoly w xc l).H = ∑ i, w i • (l i).H := rfl
  rw [hxc, hc0, hg0, hH0, hessCLM_sum, FunLike.coe_sum, Finset.sum_apply,
    sum_inner, inner_sum] at hsub
  have hlhs : (weightedComboPoly w xc l).eval x =
      (∑ i, w i * (l i).c) +
        ((∑ i, ⟪w i • (l i).g, x - xc⟫_ℝ) +
          (1 / 2 : ℝ) * ∑ i, ⟪x - xc, hessCLM (w i • (l i).H) (x - xc)⟫_ℝ) := by linarith
  rw [hlhs, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (l i).eval x =
      (l i).c + ⟪(l i).g, x - xc⟫_ℝ + (1 / 2 : ℝ) * ⟪x - xc, hessCLM (l i).H (x - xc)⟫_ℝ := by
    have h0 := (l i).eval_sub_xc x; rw [hc i] at h0; linarith
  rw [hi, hessCLM_smul, smul_apply, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

/-- Centered quadratic Lagrange interpolant `∑ i, f (X i) * (l i).eval x` formed from a family
`l : Fin m → CenteredQuadPoly n` with center `xc`. -/
noncomputable def lagrangeInterpPoly {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) : CenteredQuadPoly n :=
  weightedComboPoly (fun i ↦ f (X i)) xc l

@[simp, grind =]
lemma lagrangeInterpPoly_xc {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) : (lagrangeInterpPoly f X xc l).xc = xc := rfl

@[simp, grind =]
lemma lagrangeInterpPoly_c {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) :
    (lagrangeInterpPoly f X xc l).c = ∑ i, f (X i) * (l i).c := rfl

@[simp, grind =]
lemma lagrangeInterpPoly_g {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) :
    (lagrangeInterpPoly f X xc l).g = ∑ i, f (X i) • (l i).g := rfl

@[simp, grind =]
lemma lagrangeInterpPoly_H {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) :
    (lagrangeInterpPoly f X xc l).H = ∑ i, f (X i) • (l i).H := rfl

/-- Pointwise evaluation formula
`(lagrangeInterpPoly f X xc l).eval x = ∑ i, f (X i) * (l i).eval x` when every basis polynomial
`l i` has center `xc`. -/
theorem eval_lagrangeInterpPoly {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) (hc : ∀ i, (l i).xc = xc)
    (x : EuclideanSpace ℝ (Fin n)) :
    (lagrangeInterpPoly f X xc l).eval x = ∑ i, f (X i) * (l i).eval x :=
  eval_weightedComboPoly (fun i ↦ f (X i)) xc l hc x

/-- Gradient expansion `gradient (lagrangeInterpPoly f X xc l).eval x = ∑ i, f (X i) • ∇ (l i) x`
when every basis polynomial `l i` has center `xc`. -/
theorem gradient_eval_lagrangeInterpPoly {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) (hc : ∀ i, (l i).xc = xc)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (lagrangeInterpPoly f X xc l).eval x =
      ∑ i, f (X i) • gradient (l i).eval x := by
  rw [CenteredQuadPoly.gradient_eval, lagrangeInterpPoly_xc, lagrangeInterpPoly_g,
    lagrangeInterpPoly_H, hessCLM_sum, FunLike.coe_sum, Finset.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [CenteredQuadPoly.gradient_eval, hc i, hessCLM_smul, smul_apply, smul_add]

/-- Exact interpolation `(lagrangeInterpPoly f X xc l).eval (X j) = f (X j)` under the Kronecker
delta property of `l`. -/
theorem eval_lagrangeInterpPoly_sample {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) (hc : ∀ i, (l i).xc = xc)
    (hkr : ∀ i j, (l i).eval (X j) = if i = j then 1 else 0) (j : Fin m) :
    (lagrangeInterpPoly f X xc l).eval (X j) = f (X j) := by
  rw [eval_lagrangeInterpPoly f X xc l hc]; simp [hkr]

/-- When the trust-region center `xc` belongs to the interpolation set (`∃ j, X j = xc`), the
constant term of `lagrangeInterpPoly f X xc l` equals `f xc`. -/
theorem lagrangeInterpPoly_c_eq_of_mem {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xc : EuclideanSpace ℝ (Fin n))
    (l : Fin m → CenteredQuadPoly n) (hc : ∀ i, (l i).xc = xc)
    (hkr : ∀ i j, (l i).eval (X j) = if i = j then 1 else 0) (hxc : ∃ j, X j = xc) :
    (lagrangeInterpPoly f X xc l).c = f xc := by
  obtain ⟨j, hj⟩ := hxc
  calc (lagrangeInterpPoly f X xc l).c
      = (lagrangeInterpPoly f X xc l).eval xc := (lagrangeInterpPoly f X xc l).eval_xc.symm
    _ = (lagrangeInterpPoly f X xc l).eval (X j) := congr_arg _ hj.symm
    _ = f (X j) := eval_lagrangeInterpPoly_sample f X xc l hc hkr j
    _ = f xc := congr_arg f hj

/-- First-order Taylor remainder bound for a differentiable scalar function with `L`-Lipschitz
gradient: `|f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem abs_sub_firstOrderTaylor_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin n) := y - x
  let r : ℝ → ℝ := fun t ↦ f (x + t • p) - f x - t * ⟪gradient f x, p⟫_ℝ
  let r' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • p) - gradient f x, p⟫_ℝ
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
    have hf_d : HasDerivAt (fun τ : ℝ ↦ f (x + τ • p)) ⟪gradient f (x + t • p), p⟫_ℝ t := by
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f (x + t • p)))
          (x + t • p) := (hf_diff (x + t • p)).hasGradientAt.hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        HasFDerivAt.comp_hasDerivAt t hfd hline
    have hlin_d : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, p⟫_ℝ) ⟪gradient f x, p⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradient f x, p⟫_ℝ
    exact ((hf_d.sub_const (f x)).sub hlin_d).congr_deriv (inner_sub_left _ _ _).symm
  let B : ℝ → ℝ := fun t ↦ ((L : ℝ) / 2) * ‖p‖ ^ 2 * (t * t)
  let B' : ℝ → ℝ := fun t ↦ (L : ℝ) * ‖p‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ * τ) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    exact (hsq.const_mul (((L : ℝ) / 2) * ‖p‖ ^ 2)).congr_deriv (by simp only [B']; ring)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := fun t ht ↦ by
    have hdist := hf_lip.dist_le_mul (x + t • p) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1] at hdist
    calc ‖r' t‖ = |⟪gradient f (x + t • p) - gradient f x, p⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖gradient f (x + t • p) - gradient f x‖ * ‖p‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * (t * ‖p‖)) * ‖p‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg p)
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hr_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hr_deriv t).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hr1 : r 1 = f y - (f x + ⟪gradient f x, y - x⟫_ℝ) := by
    simp only [r, p, one_smul, one_mul, add_sub_cancel]; ring
  have hB1 : B 1 = ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by simp [B, p]
  rwa [Real.norm_eq_abs, hr1, hB1] at hres

/-- **Poisedness implies full linearity and uniform Hessian boundedness**: if `l` is a `Λ`-poised
Lagrange basis for `X` on `Metric.closedBall xc R` (`0 < R`) and `f` is differentiable with
`L`-Lipschitz gradient, then `lagrangeInterpPoly f X xc l` is fully linear on
`Metric.closedBall xc R` with `κef = 2 * m * Λ * L`, `κeg = 10 * m * Λ * L`, and has Hessian
operator norm bounded uniformly by `2 * m * Λ * L` independently of `R`. -/
theorem isFullyLinearOnBall_lagrangeInterpPoly {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} {l : Fin m → CenteredQuadPoly n} {L : ℝ≥0}
    (hR : 0 < R) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hl : IsLambdaPoisedBasis X xc R Λ l) :
    IsFullyLinearOnBall f (lagrangeInterpPoly f X xc l) R
        (2 * (m : ℝ) * Λ * (L : ℝ)) (10 * (m : ℝ) * Λ * (L : ℝ)) ∧
      ‖hessCLM (lagrangeInterpPoly f X xc l).H‖ ≤ 2 * (m : ℝ) * Λ * (L : ℝ) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans hl.one_le_lambda
  have hball_l : ∀ i, ∀ y ∈ Metric.closedBall (l i).xc R, |(l i).eval y| ≤ Λ := by
    intro i y hy; rw [hl.1 i] at hy; exact hl.2.2.2.2 i y hy
  have hsym0 : ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := fun _ _ ↦ by simp
  constructor
  · intro s hs
    set x : EuclideanSpace ℝ (Fin n) := xc + s
    have hx_mem : x ∈ Metric.closedBall xc R := by
      rwa [mem_closedBall_iff_norm, add_sub_cancel_left]
    let px : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f x + ⟪gradient f x, y - x⟫_ℝ
    have hpx_eq : px = (lagrangeInterpPoly px X xc l).eval := by
      ext y
      rw [eval_lagrangeInterpPoly px X xc l hl.1 y]
      have hy : px y = (f x + ⟪gradient f x, xc - x⟫_ℝ) + ⟪gradient f x, y - xc⟫_ℝ := by
        have hsub : y - x = (xc - x) + (y - xc) := by abel
        simp only [px]; rw [hsub, inner_add_right]; ring
      rw [hy, hl.2.2.2.1 (f x + ⟪gradient f x, xc - x⟫_ℝ) (gradient f x) y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (f x + ⟪gradient f x, xc - x⟫_ℝ) + ⟪gradient f x, X i - xc⟫_ℝ = px (X i) := by
        have hsub : X i - x = (xc - x) + (X i - xc) := by abel
        simp only [px]; rw [hsub, inner_add_right]; ring
      rw [hi]
    have hpx_qm : px = Optimization.quadraticModel (f x) (gradient f x) 0 x :=
      funext fun y ↦ (Optimization.quadraticModel_zero_operator (f x) (gradient f x) x y).symm
    have hgrad_px : gradient px x = gradient f x := by
      rw [hpx_qm, Optimization.gradient_quadraticModel (f x) (gradient f x) hsym0 x x,
        sub_self, map_zero, add_zero]
    have hrem_i : ∀ i : Fin m, |f (X i) - px (X i)| ≤ 2 * (L : ℝ) * R ^ 2 := fun i ↦ by
      have hXi : ‖X i - xc‖ ≤ R := mem_closedBall_iff_norm.mp (hl.2.1 i)
      have hXi_dist : ‖X i - x‖ ≤ 2 * R := by
        have hsub : X i - x = (X i - xc) - s := by simp only [x]; abel
        calc ‖X i - x‖ = ‖(X i - xc) - s‖ := by rw [hsub]
          _ ≤ ‖X i - xc‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
      have hsq : ‖X i - x‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (X i - x)]
      calc |f (X i) - px (X i)|
          ≤ ((L : ℝ) / 2) * ‖X i - x‖ ^ 2 := abs_sub_firstOrderTaylor_le hf_diff hf_lip x (X i)
        _ ≤ ((L : ℝ) / 2) * (4 * R ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg L.coe_nonneg zero_le_two)
        _ = 2 * (L : ℝ) * R ^ 2 := by ring
    rw [lagrangeInterpPoly_xc]
    refine ⟨?_, ?_⟩
    · rw [← hgrad_px, hpx_eq, gradient_eval_lagrangeInterpPoly px X xc l hl.1 x,
        gradient_eval_lagrangeInterpPoly f X xc l hl.1 x, ← Finset.sum_sub_distrib]
      calc ‖∑ i, (px (X i) • gradient (l i).eval x - f (X i) • gradient (l i).eval x)‖
          ≤ ∑ i, ‖px (X i) • gradient (l i).eval x - f (X i) • gradient (l i).eval x‖ :=
            norm_sum_le _ _
        _ = ∑ i, |f (X i) - px (X i)| * ‖gradient (l i).eval x‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs,
              abs_sub_comm]
        _ ≤ ∑ _i : Fin m, (2 * (L : ℝ) * R ^ 2) * (5 * Λ / R) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hgi := norm_gradient_le_of_ball_bound (l i) hR (hball_l i) hs
            rw [hl.1 i] at hgi
            exact mul_le_mul (hrem_i i) hgi (norm_nonneg _) (by positivity)
        _ = 10 * (m : ℝ) * Λ * (L : ℝ) * R := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hR.ne']; ring
    · have hfx : f x = px x := by simp [px]
      rw [hfx, hpx_eq, eval_lagrangeInterpPoly px X xc l hl.1 x,
        eval_lagrangeInterpPoly f X xc l hl.1 x, ← Finset.sum_sub_distrib]
      calc |∑ i, (px (X i) * (l i).eval x - f (X i) * (l i).eval x)|
          ≤ ∑ i, |px (X i) * (l i).eval x - f (X i) * (l i).eval x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |f (X i) - px (X i)| * |(l i).eval x| :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul, abs_sub_comm]
        _ ≤ ∑ _i : Fin m, (2 * (L : ℝ) * R ^ 2) * Λ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hrem_i i) (hl.2.2.2.2 i x hx_mem) (abs_nonneg _) (by positivity)
        _ = 2 * (m : ℝ) * Λ * (L : ℝ) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  · let p0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f xc + ⟪gradient f xc, y - xc⟫_ℝ
    have hp0_eq : p0 = (lagrangeInterpPoly p0 X xc l).eval :=
      funext fun y ↦ by
        rw [eval_lagrangeInterpPoly p0 X xc l hl.1 y]; exact hl.2.2.2.1 (f xc) (gradient f xc) y
    have hp0_qm : p0 = Optimization.quadraticModel (f xc) (gradient f xc) 0 xc :=
      funext fun y ↦ (Optimization.quadraticModel_zero_operator (f xc) (gradient f xc) xc y).symm
    have hH0 : hessCLM (lagrangeInterpPoly p0 X xc l).H = 0 := by
      let q0 := lagrangeInterpPoly p0 X xc l
      have h1 : Optimization.gradHessian p0 xc = 0 := by
        rw [hp0_qm, Optimization.gradHessian_quadraticModel (f xc) (gradient f xc) hsym0 xc xc]
      have h2 : Optimization.gradHessian q0.eval xc = hessCLM q0.H := by
        rw [funext q0.eval_def,
          Optimization.gradHessian_quadraticModel q0.c q0.g q0.isSymmetric_hessCLM q0.xc xc]
      rw [← h2, ← hp0_eq, h1]
    have hH_diff : hessCLM (lagrangeInterpPoly f X xc l).H =
        ∑ i, (f (X i) - p0 (X i)) • hessCLM (l i).H := by
      calc hessCLM (lagrangeInterpPoly f X xc l).H
          = hessCLM (lagrangeInterpPoly f X xc l).H -
              hessCLM (lagrangeInterpPoly p0 X xc l).H := by rw [hH0, sub_zero]
        _ = ∑ i, (f (X i) - p0 (X i)) • hessCLM (l i).H := by
            rw [lagrangeInterpPoly_H, lagrangeInterpPoly_H, hessCLM_sum, hessCLM_sum,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hessCLM_smul, hessCLM_smul, ← sub_smul]
    rw [hH_diff]
    calc ‖∑ i, (f (X i) - p0 (X i)) • hessCLM (l i).H‖
        ≤ ∑ i, ‖(f (X i) - p0 (X i)) • hessCLM (l i).H‖ := norm_sum_le _ _
      _ = ∑ i, |f (X i) - p0 (X i)| * ‖hessCLM (l i).H‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, (((L : ℝ) / 2) * R ^ 2) * (4 * Λ / R ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hXi : ‖X i - xc‖ ≤ R := mem_closedBall_iff_norm.mp (hl.2.1 i)
          have hr0 : |f (X i) - p0 (X i)| ≤ ((L : ℝ) / 2) * R ^ 2 :=
            (abs_sub_firstOrderTaylor_le hf_diff hf_lip xc (X i)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXi 2)
                (div_nonneg L.coe_nonneg zero_le_two))
          exact mul_le_mul hr0 (opNorm_hessCLM_le_of_ball_bound (l i) hR (hball_l i))
            (norm_nonneg _) (by positivity)
      _ = 2 * (m : ℝ) * Λ * (L : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [(sq_pos_of_pos hR).ne']; ring

/-- Existential poisedness-to-full-linearity corollary: if `X` is `Λ`-poised on
`Metric.closedBall xc R` (`0 < R`) and `f` has `L`-Lipschitz gradient, there exists a centered
quadratic interpolant `q` of `f` on `X` around `xc` that is `(2 * m * Λ * L, 10 * m * Λ * L)`-fully
linear on `Metric.closedBall xc R` with `‖hessCLM q.H‖ ≤ 2 * m * Λ * L`. -/
theorem exists_fullyLinearOnBall_of_isLambdaPoised {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {R Λ : ℝ} {L : ℝ≥0}
    (hR : 0 < R) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hpoised : IsLambdaPoised X xc R Λ) :
    ∃ q : CenteredQuadPoly n,
      q.xc = xc ∧
        (∀ j, q.eval (X j) = f (X j)) ∧
        IsFullyLinearOnBall f q R (2 * (m : ℝ) * Λ * (L : ℝ)) (10 * (m : ℝ) * Λ * (L : ℝ)) ∧
        ‖hessCLM q.H‖ ≤ 2 * (m : ℝ) * Λ * (L : ℝ) := by
  obtain ⟨l, hl⟩ := hpoised
  obtain ⟨hfl, hH⟩ := isFullyLinearOnBall_lagrangeInterpPoly hR hf_diff hf_lip hl
  exact ⟨lagrangeInterpPoly f X xc l, lagrangeInterpPoly_xc f X xc l,
    eval_lagrangeInterpPoly_sample f X xc l hl.1 hl.2.2.1, hfl, hH⟩

/-- Global `gradient` Lipschitzness from a uniform operator-norm bound on
`Optimization.gradHessian`: if `gradient f` is differentiable and `‖Optimization.gradHessian f x‖`
is bounded by `M` everywhere, then `gradient f` is `(Real.toNNReal M)`-Lipschitz. -/
theorem lipschitzWith_gradient_of_norm_gradHessian_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hgrad_diff : Differentiable ℝ (gradient f))
    (hH : ∀ x, ‖Optimization.gradHessian f x‖ ≤ M) :
    LipschitzWith (Real.toNNReal M) (gradient f) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hH 0)
  refine lipschitzWith_of_nnNorm_fderiv_le hgrad_diff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM, ← Optimization.gradHessian_def]
  exact hH x

/-- Twice continuously differentiable (`ContDiff ℝ 2`) version of
`lipschitzWith_gradient_of_norm_gradHessian_le`. -/
theorem lipschitzWith_gradient_of_contDiff_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hH : ∀ x, ‖Optimization.gradHessian f x‖ ≤ M) :
    Differentiable ℝ f ∧ LipschitzWith (Real.toNNReal M) (gradient f) := by
  have hf_succ : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hiff := contDiff_succ_iff_fderiv.mp hf_succ
  have hfderiv : Differentiable ℝ (fderiv ℝ f) := hiff.2.2.differentiable_one
  have hgrad : Differentiable ℝ (gradient f) :=
    fun x ↦ Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfderiv x)
  exact ⟨hiff.1, lipschitzWith_gradient_of_norm_gradHessian_le hgrad hH⟩

/-! ### Canonical Coordinate-Simplex `(1 + n)`-Poised Set -/

private lemma abs_coord_sub_le_norm {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |u.ofLp i| ≤ ‖u‖ := by
  have hsq : |u.ofLp i| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j ↦ (u.ofLp j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [abs_nonneg (u.ofLp i), norm_nonneg u]

/-- Canonical `(n + 1)`-point coordinate simplex `{xc, xc + R e₀, ..., xc + R e_{n-1}}` inside
`Metric.closedBall xc R`. -/
noncomputable def simplexPoints {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cases xc (fun i ↦ xc + R • EuclideanSpace.single i 1)

@[simp, grind =]
lemma simplexPoints_zero {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    simplexPoints xc R 0 = xc := by simp [simplexPoints]

@[simp, grind =]
lemma simplexPoints_succ {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) (i : Fin n) :
    simplexPoints xc R i.succ = xc + R • EuclideanSpace.single i 1 := by simp [simplexPoints]

/-- Affine Lagrange basis polynomials for `simplexPoints xc R`: index `0` evaluates to
`1 - ∑ k, (x_k - xc_k) / R` and index `i.succ` evaluates to `(x_i - xc_i) / R`, all with zero
Hessian. -/
noncomputable def simplexLagrangeBasis {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Fin (n + 1) → CenteredQuadPoly n :=
  Fin.cases
    { xc := xc, c := 1, g := WithLp.toLp 2 (fun _ ↦ -R⁻¹), H := 0, hSymm := Matrix.isSymm_zero }
    (fun i ↦
      { xc := xc, c := 0, g := R⁻¹ • EuclideanSpace.single i 1, H := 0,
        hSymm := Matrix.isSymm_zero })

@[simp, grind =]
lemma simplexLagrangeBasis_xc {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (j : Fin (n + 1)) : (simplexLagrangeBasis xc R j).xc = xc :=
  Fin.cases rfl (fun _ ↦ rfl) j

@[simp, grind =]
lemma simplexLagrangeBasis_H {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (j : Fin (n + 1)) : (simplexLagrangeBasis xc R j).H = 0 :=
  Fin.cases rfl (fun _ ↦ rfl) j

lemma eval_simplexLagrangeBasis_zero {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (simplexLagrangeBasis xc R 0).eval x = 1 - ∑ k : Fin n, (x - xc).ofLp k / R := by
  have h := (simplexLagrangeBasis xc R 0).eval_sub_xc x
  have hc : (simplexLagrangeBasis xc R 0).c = 1 := rfl
  have hxc : (simplexLagrangeBasis xc R 0).xc = xc := rfl
  have hg : (simplexLagrangeBasis xc R 0).g = WithLp.toLp 2 (fun _ ↦ -R⁻¹) := rfl
  rw [hc, hxc, hg, simplexLagrangeBasis_H, hessCLM_zero, zero_apply,
    inner_zero_right, mul_zero, add_zero] at h
  have hinner : ⟪(WithLp.toLp 2 (fun _ : Fin n ↦ -R⁻¹) : EuclideanSpace ℝ (Fin n)), x - xc⟫_ℝ =
      -∑ k : Fin n, (x - xc).ofLp k / R := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    change (x - xc).ofLp k * (-R⁻¹) = -((x - xc).ofLp k / R); ring
  linarith

lemma eval_simplexLagrangeBasis_succ {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (simplexLagrangeBasis xc R i.succ).eval x = (x - xc).ofLp i / R := by
  have h := (simplexLagrangeBasis xc R i.succ).eval_sub_xc x
  have hc : (simplexLagrangeBasis xc R i.succ).c = 0 := rfl
  have hxc : (simplexLagrangeBasis xc R i.succ).xc = xc := rfl
  have hg : (simplexLagrangeBasis xc R i.succ).g = R⁻¹ • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [hc, hxc, hg, simplexLagrangeBasis_H, hessCLM_zero, zero_apply,
    inner_zero_right, mul_zero, add_zero, sub_zero] at h
  rw [h, inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change R⁻¹ * (x - xc).ofLp i = (x - xc).ofLp i / R; ring

/-- **Coordinate-simplex `(1 + n)`-poisedness**: for any `0 < R`, `simplexPoints xc R` is
`(1 + n)`-poised on `Metric.closedBall xc R` with explicit Lagrange basis
`simplexLagrangeBasis xc R`. -/
theorem isLambdaPoisedBasis_simplex {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    IsLambdaPoisedBasis (simplexPoints xc R) xc R (1 + (n : ℝ))
      (simplexLagrangeBasis xc R) := by
  refine ⟨simplexLagrangeBasis_xc xc R, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases (by rw [simplexPoints_zero]; exact Metric.mem_closedBall_self hR.le)
      (fun i ↦ ?_) j
    rw [simplexPoints_succ, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le]
    have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 i
    rw [hnorm1, mul_one]
  · intro i j
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · refine Fin.cases (by rw [simplexPoints_zero, eval_simplexLagrangeBasis_zero, sub_self]; simp)
        (fun l ↦ ?_) j
      rw [simplexPoints_succ, eval_simplexLagrangeBasis_zero, add_sub_cancel_left]
      have hterm : ∀ m : Fin n,
          (R • EuclideanSpace.single l (1 : ℝ)).ofLp m / R = if m = l then 1 else 0 := fun m ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs
        · exact mul_div_cancel_left₀ 1 hR.ne'
        · simp
      have hsum : ∑ m : Fin n, (R • EuclideanSpace.single l (1 : ℝ)).ofLp m / R = 1 := by
        simp_rw [hterm]; simp
      rw [hsum, sub_self]; simp [(Fin.succ_ne_zero l).symm]
    · refine Fin.cases
        (by rw [simplexPoints_zero, eval_simplexLagrangeBasis_succ, sub_self]
            simp [Fin.succ_ne_zero k]) (fun l ↦ ?_) j
      rw [simplexPoints_succ, eval_simplexLagrangeBasis_succ, add_sub_cancel_left,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hkl : k = l
      · subst hkl; simp [hR.ne']
      · simp [hkl, Fin.succ_inj]
  · intro a b x
    rw [Fin.sum_univ_succ, simplexPoints_zero, sub_self, inner_zero_right, add_zero,
      eval_simplexLagrangeBasis_zero]
    have hsucc_sum :
        ∑ i : Fin n, (a + ⟪b, simplexPoints xc R i.succ - xc⟫_ℝ) *
          (simplexLagrangeBasis xc R i.succ).eval x =
        a * (∑ i : Fin n, (x - xc).ofLp i / R) + ⟪b, x - xc⟫_ℝ := by
      have hinner_bx : ⟪b, x - xc⟫_ℝ = ∑ i : Fin n, b.ofLp i * (x - xc).ofLp i := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner_bx, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [simplexPoints_succ, add_sub_cancel_left, eval_simplexLagrangeBasis_succ,
        inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul]
      change (a + R * b.ofLp i) * ((x - xc).ofLp i / R) =
        a * ((x - xc).ofLp i / R) + b.ofLp i * (x - xc).ofLp i
      field_simp [hR.ne']
    rw [hsucc_sum]; ring
  · intro j x hx
    have hnorm : ‖x - xc‖ ≤ R := mem_closedBall_iff_norm.mp hx
    have hcoord : ∀ k : Fin n, |(x - xc).ofLp k / R| ≤ 1 := fun k ↦ by
      rw [abs_div, abs_of_pos hR, div_le_one hR]
      exact (abs_coord_sub_le_norm (x - xc) k).trans hnorm
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [eval_simplexLagrangeBasis_zero]
      have hsum_abs : |∑ k : Fin n, (x - xc).ofLp k / R| ≤ (n : ℝ) := by
        calc |∑ k : Fin n, (x - xc).ofLp k / R|
            ≤ ∑ k : Fin n, |(x - xc).ofLp k / R| :=
              Finset.abs_sum_le_sum_abs (fun k : Fin n ↦ (x - xc).ofLp k / R) Finset.univ
          _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hcoord k
          _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hsub := abs_sub (1 : ℝ) (∑ k : Fin n, (x - xc).ofLp k / R)
      rw [abs_one] at hsub
      linarith
    · rw [eval_simplexLagrangeBasis_succ]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [hcoord i]

/-- Existential poisedness corollary: `simplexPoints xc R` is `(1 + n)`-poised for every `0 < R`. -/
theorem isLambdaPoised_simplexPoints {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    IsLambdaPoised (simplexPoints xc R) xc R (1 + (n : ℝ)) :=
  ⟨simplexLagrangeBasis xc R, isLambdaPoisedBasis_simplex xc hR⟩

/-! ### Scaled Quadratic Vandermonde Matrix and LU Partial-Pivoting Poisedness -/

/-- Index type for the monomials up to quadratic order in `n` variables: the constant monomial
`Sum.inl ()`, the `n` linear monomials `Sum.inr (Sum.inl i)`, and the `n * (n + 1) / 2`
upper-triangular quadratic monomials `Sum.inr (Sum.inr ⟨(i, j), hij⟩)` with `i ≤ j`. -/
abbrev QuadMonomialIdx (n : ℕ) : Type :=
  Unit ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 ≤ p.2}

private lemma card_upperTriPairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) := by
  let U : Finset (Fin n × Fin n) := Finset.univ
  have hpart : U.card =
      (U.filter (fun p ↦ p.1 ≤ p.2)).card + (U.filter (fun p ↦ p.2 < p.1)).card := by
    have hnot : U.filter (fun p ↦ ¬ p.1 ≤ p.2) = U.filter (fun p ↦ p.2 < p.1) := by
      ext p; simp [not_le]
    rw [← hnot, (Finset.card_filter_add_card_filter_not (s := U) (p := fun p ↦ p.1 ≤ p.2)).symm]
  have hswap : (U.filter (fun p ↦ p.2 < p.1)).card = (U.filter (fun p ↦ p.1 < p.2)).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [U] using hp)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [U] using hp, rfl⟩)
  have hdiag : (U.filter (fun p ↦ p.1 = p.2)).card = n := by
    change ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ |>.filter (fun p ↦ p.1 = p.2)).card = n
    rw [← Finset.diag_eq_filter, Finset.diag_card, Finset.card_fin]
  have hunion : U.filter (fun p ↦ p.1 < p.2) ∪ U.filter (fun p ↦ p.1 = p.2) =
      U.filter (fun p ↦ p.1 ≤ p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, le_iff_lt_or_eq, and_or_left]
  have hdisj : Disjoint (U.filter (fun p ↦ p.1 < p.2)) (U.filter (fun p ↦ p.1 = p.2)) :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ absurd heq (ne_of_lt hlt)
  have hlt_le : (U.filter (fun p ↦ p.1 < p.2)).card + (U.filter (fun p ↦ p.1 = p.2)).card =
      (U.filter (fun p ↦ p.1 ≤ p.2)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv : U.card = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsub_eq : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} =
      (U.filter (fun p ↦ p.1 ≤ p.2)).card := Fintype.card_of_subtype _ (fun _ ↦ by simp [U])
  have h2 : 2 * (U.filter (fun p ↦ p.1 ≤ p.2)).card = n * n + n := by
    linarith [hpart, hswap, hdiag, hlt_le, huniv]
  rw [hsub_eq, h2, Nat.mul_add, mul_one]

/-- The space of quadratic monomials in `n` variables has dimension `(n + 1) * (n + 2) / 2`. -/
theorem card_quadMonomialIdx (n : ℕ) :
    Fintype.card (QuadMonomialIdx n) = (n + 1) * (n + 2) / 2 := by
  have h2 := card_upperTriPairs n
  have hsum2 : 2 * Fintype.card (QuadMonomialIdx n) = (n + 1) * (n + 2) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; linarith
  rw [← hsum2, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Symmetrized rank-one / rank-two Hessian matrix for the quadratic monomial `(i, j)`. -/
noncomputable def quadMonomialMatrix {n : ℕ} (R : ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  if i = j then
    Matrix.of (fun r s ↦ if r = i ∧ s = i then R ^ (-2 : ℤ) else 0)
  else
    Matrix.of (fun r s ↦ if (r = i ∧ s = j) ∨ (r = j ∧ s = i) then R ^ (-2 : ℤ) else 0)

lemma isSymm_quadMonomialMatrix {n : ℕ} (R : ℝ) (i j : Fin n) :
    (quadMonomialMatrix R i j).IsSymm := by
  ext r s
  simp only [quadMonomialMatrix, Matrix.transpose_apply]
  split_ifs with hij <;> simp [and_comm, or_comm]

/-- Scaled and shifted quadratic monomial basis centered at `xc` with trust-region radius `R`:
evaluates to `1`, `((x - xc)_i) / R`, `(1 / 2) * (((x - xc)_i) / R) ^ 2` when `i = j`, and
`(((x - xc)_i) / R) * (((x - xc)_j) / R)` when `i < j`. -/
noncomputable def quadMonomialPoly {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    QuadMonomialIdx n → CenteredQuadPoly n
  | Sum.inl () =>
      { xc := xc, c := 1, g := 0, H := 0, hSymm := Matrix.isSymm_zero }
  | Sum.inr (Sum.inl i) =>
      { xc := xc, c := 0, g := R⁻¹ • EuclideanSpace.single i 1, H := 0,
        hSymm := Matrix.isSymm_zero }
  | Sum.inr (Sum.inr p) =>
      { xc := xc, c := 0, g := 0, H := quadMonomialMatrix R p.1.1 p.1.2,
        hSymm := isSymm_quadMonomialMatrix R p.1.1 p.1.2 }

@[simp, grind =]
lemma quadMonomialPoly_xc {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (α : QuadMonomialIdx n) : (quadMonomialPoly xc R α).xc = xc := by
  rcases α with ⟨⟩ | i | p <;> rfl

@[simp, grind =]
lemma eval_quadMonomialPoly_const {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (quadMonomialPoly xc R (Sum.inl ())).eval x = 1 := by
  have h := (quadMonomialPoly xc R (Sum.inl ())).eval_sub_xc x
  have hc : (quadMonomialPoly xc R (Sum.inl ())).c = 1 := rfl
  have hg : (quadMonomialPoly xc R (Sum.inl ())).g = 0 := rfl
  have hH : (quadMonomialPoly xc R (Sum.inl ())).H = 0 := rfl
  rw [hc, hg, hH, quadMonomialPoly_xc, inner_zero_left, hessCLM_zero,
    zero_apply, inner_zero_right, mul_zero, add_zero] at h
  linarith

@[simp, grind =]
lemma eval_quadMonomialPoly_linear {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (quadMonomialPoly xc R (Sum.inr (Sum.inl i))).eval x = (x - xc).ofLp i / R := by
  have h := (quadMonomialPoly xc R (Sum.inr (Sum.inl i))).eval_sub_xc x
  have hc : (quadMonomialPoly xc R (Sum.inr (Sum.inl i))).c = 0 := rfl
  have hg : (quadMonomialPoly xc R (Sum.inr (Sum.inl i))).g =
      R⁻¹ • EuclideanSpace.single i (1 : ℝ) := rfl
  have hH : (quadMonomialPoly xc R (Sum.inr (Sum.inl i))).H = 0 := rfl
  rw [hc, hg, hH, quadMonomialPoly_xc, hessCLM_zero, zero_apply,
    inner_zero_right, mul_zero, add_zero, sub_zero] at h
  rw [h, inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change R⁻¹ * (x - xc).ofLp i = (x - xc).ofLp i / R; ring

lemma eval_quadMonomialPoly_quad {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (p : {q : Fin n × Fin n // q.1 ≤ q.2}) (x : EuclideanSpace ℝ (Fin n)) :
    (quadMonomialPoly xc R (Sum.inr (Sum.inr p))).eval x =
      if p.1.1 = p.1.2 then
        (1 / 2 : ℝ) * ((x - xc).ofLp p.1.1 / R) ^ 2
      else
        ((x - xc).ofLp p.1.1 / R) * ((x - xc).ofLp p.1.2 / R) := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  have h := (quadMonomialPoly xc R (Sum.inr (Sum.inr ⟨(i, j), hij⟩))).eval_sub_xc x
  have hc : (quadMonomialPoly xc R (Sum.inr (Sum.inr ⟨(i, j), hij⟩))).c = 0 := rfl
  have hg : (quadMonomialPoly xc R (Sum.inr (Sum.inr ⟨(i, j), hij⟩))).g = 0 := rfl
  have hH : (quadMonomialPoly xc R (Sum.inr (Sum.inr ⟨(i, j), hij⟩))).H =
      quadMonomialMatrix R i j := rfl
  rw [hc, hg, hH, quadMonomialPoly_xc, inner_zero_left, zero_add, sub_zero] at h
  rw [h, inner_hessCLM_eq]
  set u := x - xc
  have hzpow : R ^ (-2 : ℤ) = (R⁻¹) ^ 2 := by rw [zpow_neg, zpow_two, sq, mul_inv]
  by_cases heq : i = j
  · subst heq
    simp only [ite_true, quadMonomialMatrix, Matrix.of_apply, hzpow]
    have hsum : ∑ r : Fin n, ∑ s : Fin n,
        u.ofLp r * (if r = i ∧ s = i then (R⁻¹) ^ 2 else 0) * u.ofLp s =
        u.ofLp i * (R⁻¹) ^ 2 * u.ofLp i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i (fun s _ hs ↦ by simp [hs])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, div_eq_mul_inv]; ring
  · simp only [heq, ite_false, quadMonomialMatrix, Matrix.of_apply, hzpow]
    have hji : j ≠ i := Ne.symm heq
    have hsum : ∑ r : Fin n, ∑ s : Fin n,
        u.ofLp r * (if r = i ∧ s = j ∨ r = j ∧ s = i then (R⁻¹) ^ 2 else 0) * u.ofLp s =
        2 * (u.ofLp i * u.ofLp j * (R⁻¹) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
      · rw [Finset.sum_pair heq]
        have hrow_i : ∑ s : Fin n,
            u.ofLp i * (if i = i ∧ s = j ∨ i = j ∧ s = i then (R⁻¹) ^ 2 else 0) * u.ofLp s =
            u.ofLp i * (R⁻¹) ^ 2 * u.ofLp j := by
          rw [Finset.sum_eq_single j (fun s _ hs ↦ by simp [heq, hs])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [heq]
        have hrow_j : ∑ s : Fin n,
            u.ofLp j * (if j = i ∧ s = j ∨ j = j ∧ s = i then (R⁻¹) ^ 2 else 0) * u.ofLp s =
            u.ofLp j * (R⁻¹) ^ 2 * u.ofLp i := by
          rw [Finset.sum_eq_single i (fun s _ hs ↦ by simp [hji, hs])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [hji]
        rw [hrow_i, hrow_j]; ring
      · intro r _ hr
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hr.1, hr.2]
    rw [hsum, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Every scaled and shifted quadratic monomial has absolute value at most `1` on
`Metric.closedBall xc R` (`0 < R`). -/
theorem abs_eval_quadMonomialPoly_le_one {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) (α : QuadMonomialIdx n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xc R) :
    |(quadMonomialPoly xc R α).eval x| ≤ 1 := by
  have hnorm : ‖x - xc‖ ≤ R := mem_closedBall_iff_norm.mp hx
  have hcoord : ∀ k : Fin n, |(x - xc).ofLp k / R| ≤ 1 := fun k ↦ by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact (abs_coord_sub_le_norm (x - xc) k).trans hnorm
  rcases α with ⟨⟩ | i | p
  · rw [eval_quadMonomialPoly_const, abs_one]
  · rw [eval_quadMonomialPoly_linear]; exact hcoord i
  · rw [eval_quadMonomialPoly_quad]
    split_ifs with heq
    · rw [abs_of_nonneg (by positivity), ← sq_abs]
      nlinarith [hcoord p.1.1, abs_nonneg ((x - xc).ofLp p.1.1 / R)]
    · rw [abs_mul]
      exact (mul_le_mul (hcoord p.1.1) (hcoord p.1.2) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1)

/-- Scaled and shifted Vandermonde matrix `V_{i, j} = φ_{cols j}((X_i - xc) / R)` on a sample set
`X : Fin m → EuclideanSpace ℝ (Fin n)` with selected monomial columns
`cols : Fin m ↪ QuadMonomialIdx n`. -/
noncomputable def scaledVandermonde {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (cols : Fin m ↪ QuadMonomialIdx n) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ (quadMonomialPoly xc R (cols j)).eval (X i)

lemma scaledVandermonde_def {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (cols : Fin m ↪ QuadMonomialIdx n) :
    scaledVandermonde xc R X cols =
      fun i j ↦ (quadMonomialPoly xc R (cols j)).eval (X i) := rfl

@[simp, grind =]
lemma scaledVandermonde_apply {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (cols : Fin m ↪ QuadMonomialIdx n)
    (i j : Fin m) :
    scaledVandermonde xc R X cols i j = (quadMonomialPoly xc R (cols j)).eval (X i) := rfl

/-- Any subset of quadratic monomials embedded by `cols : Fin m ↪ QuadMonomialIdx n` has size
`m ≤ (n + 1) * (n + 2) / 2`. -/
theorem card_le_of_embedding_quadMonomialIdx {n m : ℕ} (cols : Fin m ↪ QuadMonomialIdx n) :
    m ≤ (n + 1) * (n + 2) / 2 := by
  have hle := Fintype.card_le_of_embedding cols
  rwa [Fintype.card_fin, card_quadMonomialIdx] at hle

/-- Entrywise bound `|scaledVandermonde xc R X cols i j| ≤ 1` when all points `X i` lie in
`Metric.closedBall xc R` (`0 < R`). -/
theorem abs_scaledVandermonde_le_one {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) {X : Fin m → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, X i ∈ Metric.closedBall xc R) (cols : Fin m ↪ QuadMonomialIdx n)
    (i j : Fin m) :
    |scaledVandermonde xc R X cols i j| ≤ 1 :=
  abs_eval_quadMonomialPoly_le_one xc hR (cols j) (hX i)

/-- `HasLUPartialPivotBound V τ` states that `V` admits an LU factorization with partial row
pivoting `P` whose unit lower-triangular factor `L` has bounded multipliers `|L i j| ≤ 1` and
whose upper-triangular factor `U` has all pivot magnitudes `|U i i| ≥ τ`. -/
def HasLUPartialPivotBound {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) : Prop :=
  ∃ (P : Equiv.Perm (Fin m)) (L U : Matrix (Fin m) (Fin m) ℝ),
    (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i j, |L i j| ≤ 1) ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i, τ ≤ |U i i|) ∧
      Matrix.of (fun i j ↦ V (P i) j) = L * U

lemma hasLUPartialPivotBound_def {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) :
    HasLUPartialPivotBound V τ =
      ∃ (P : Equiv.Perm (Fin m)) (L U : Matrix (Fin m) (Fin m) ℝ),
        (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i j, |L i j| ≤ 1) ∧
          (∀ i j, j < i → U i j = 0) ∧ (∀ i, τ ≤ |U i i|) ∧
          Matrix.of (fun i j ↦ V (P i) j) = L * U := rfl

@[simp, grind =]
lemma hasLUPartialPivotBound_iff {m : ℕ} {V : Matrix (Fin m) (Fin m) ℝ} {τ : ℝ} :
    HasLUPartialPivotBound V τ ↔
      ∃ (P : Equiv.Perm (Fin m)) (L U : Matrix (Fin m) (Fin m) ℝ),
        (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i j, |L i j| ≤ 1) ∧
          (∀ i j, j < i → U i j = 0) ∧ (∀ i, τ ≤ |U i i|) ∧
          Matrix.of (fun i j ↦ V (P i) j) = L * U := Iff.rfl

/-- Discrete Grönwall bound for finite prefix sums: if `a k ≤ C + M * ∑_{r < k} a r` for all
`k < m` (`0 ≤ M`), then `a k ≤ C * (1 + M) ^ k` for all `k < m`. -/
private lemma prefix_gronwall_bound {m : ℕ} {a : ℕ → ℝ} {C M : ℝ}
    (hM : 0 ≤ M) (hstep : ∀ k < m, a k ≤ C + M * ∑ r ∈ Finset.range k, a r) :
    ∀ k < m, a k ≤ C * (1 + M) ^ k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsum_pow : (∑ r ∈ Finset.range k, (1 + M) ^ r) * M + 1 = (1 + M) ^ k := by
      clear ih hk hstep
      induction k with
      | zero => simp
      | succ d ihd => rw [Finset.sum_range_succ, add_mul, add_right_comm, ihd, pow_succ]; ring
    calc a k ≤ C + M * ∑ r ∈ Finset.range k, a r := hstep k hk
      _ ≤ C + M * ∑ r ∈ Finset.range k, C * (1 + M) ^ r := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hM) C
          exact Finset.sum_le_sum fun r hr ↦
            ih r (Finset.mem_range.mp hr) ((Finset.mem_range.mp hr).trans hk)
      _ = C * ((∑ r ∈ Finset.range k, (1 + M) ^ r) * M + 1) := by rw [← Finset.mul_sum]; ring
      _ = C * (1 + M) ^ k := by rw [hsum_pow]

/-- Backward-substitution invertibility and entrywise inverse bound for an upper-triangular
matrix `U` with `0 < τ ≤ |U i i|` and `|U i j| ≤ B`. -/
private lemma exists_inv_of_upperTriangular {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hup : ∀ i j, j < i → U i j = 0) (hpiv : ∀ i, τ ≤ |U i i|)
    (hle : ∀ i j, |U i j| ≤ B) :
    ∃ Uinv : Matrix (Fin m) (Fin m) ℝ,
      Uinv * U = 1 ∧ U * Uinv = 1 ∧ ∀ i j, |Uinv i j| ≤ τ⁻¹ * (1 + B / τ) ^ m := by
  have hdiag_ne : ∀ i : Fin m, U i i ≠ 0 := fun i h0 ↦ by
    have hp := hpiv i; rw [h0, abs_zero] at hp; linarith
  have hker : ∀ v : Fin m → ℝ, U.vecMul v = 0 → v = 0 := fun v hv ↦ by
    have h0 : ∀ k (hk : k < m), v ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hcol := congr_fun hv ⟨k, hk⟩
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single ⟨k, hk⟩] at hcol
        · exact (mul_eq_zero.mp hcol).resolve_right (hdiag_ne ⟨k, hk⟩)
        · intro i _ hik
          rcases lt_trichotomy i.1 k with hilt | hieq | higt
          · rw [ih i.1 hilt i.2, zero_mul]
          · exact absurd (Fin.ext hieq) hik
          · rw [hup i ⟨k, hk⟩ higt, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    ext ⟨k, hk⟩; exact h0 k hk
  have hinj : Function.Injective U.vecMul := fun u w huw ↦
    sub_eq_zero.mp (hker (u - w) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr huw))
  have hdet : IsUnit U.det :=
    (Matrix.isUnit_iff_isUnit_det U).mp (Matrix.vecMul_injective_iff_isUnit.mp hinj)
  refine ⟨U⁻¹, Matrix.nonsing_inv_mul U hdet, Matrix.mul_nonsing_inv U hdet, fun i j ↦ ?_⟩
  have hmul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hdet
  let a : ℕ → ℝ := fun k ↦ if hk : k < m then |U⁻¹ i ⟨k, hk⟩| else 0
  have ha_bound : ∀ k < m, a k ≤ τ⁻¹ * (1 + B / τ) ^ k := by
    refine prefix_gronwall_bound (div_nonneg hB hτ.le) fun k hk ↦ ?_
    let jk : Fin m := ⟨k, hk⟩
    have hentry := congr_fun (congr_fun hmul i) jk
    rw [Matrix.mul_apply] at hentry
    let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r < jk)
    have hsplit : U⁻¹ i jk * U jk jk + ∑ r ∈ S, U⁻¹ i r * U r jk =
        (1 : Matrix (Fin m) (Fin m) ℝ) i jk := by
      rw [← hentry]
      have hsub : insert jk S ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert]
        exact fun hmem ↦ lt_irrefl jk (Finset.mem_filter.mp hmem).2
      · intro r _ hnot
        rw [Finset.mem_insert, Finset.mem_filter, not_or] at hnot
        have hlt : jk < r := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot.2 ⟨Finset.mem_univ r, hlt⟩)
          (Ne.symm hnot.1)
        rw [hup r jk hlt, mul_zero]
    have hone : |(1 : Matrix (Fin m) (Fin m) ℝ) i jk| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> norm_num
    have hprod_eq : U⁻¹ i jk * U jk jk = (1 : Matrix (Fin m) (Fin m) ℝ) i jk -
        ∑ r ∈ S, U⁻¹ i r * U r jk := by linarith
    have hsum_le : ∑ r ∈ S, |U⁻¹ i r * U r jk| ≤ ∑ r ∈ S, |U⁻¹ i r| * B :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle r jk) (abs_nonneg _)
    have habs_prod : |U⁻¹ i jk| * τ ≤ 1 + B * ∑ r ∈ S, |U⁻¹ i r| := by
      calc |U⁻¹ i jk| * τ ≤ |U⁻¹ i jk| * |U jk jk| :=
            mul_le_mul_of_nonneg_left (hpiv jk) (abs_nonneg _)
        _ = |U⁻¹ i jk * U jk jk| := (abs_mul _ _).symm
        _ ≤ |(1 : Matrix (Fin m) (Fin m) ℝ) i jk| + |∑ r ∈ S, U⁻¹ i r * U r jk| := by
            rw [hprod_eq]; exact abs_sub _ _
        _ ≤ 1 + ∑ r ∈ S, |U⁻¹ i r * U r jk| :=
            add_le_add hone (Finset.abs_sum_le_sum_abs (fun r ↦ U⁻¹ i r * U r jk) S)
        _ ≤ 1 + ∑ r ∈ S, |U⁻¹ i r| * B := add_le_add_right hsum_le 1
        _ = 1 + B * ∑ r ∈ S, |U⁻¹ i r| := by
            rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsum_eq : (∑ r ∈ S, |U⁻¹ i r|) = ∑ r ∈ Finset.range k, a r := by
      refine Finset.sum_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h12 ↦ Fin.ext h12) ?_
        (fun r _ ↦ by simp [a, r.2])
      · intro r hr
        have hlt : r < jk := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr hlt
      · intro d hd
        have hdk : d < k := Finset.mem_range.mp hd
        refine ⟨⟨d, hdk.trans hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hdk
    rw [hsum_eq] at habs_prod
    simp only [a, hk, dite_true]
    calc |U⁻¹ i jk| ≤ (1 + B * ∑ r ∈ Finset.range k, a r) / τ := (le_div_iff₀ hτ).mpr habs_prod
      _ = τ⁻¹ + (B / τ) * ∑ r ∈ Finset.range k, a r := by field_simp [hτ.ne']
  have hj := ha_bound j.1 j.2
  simp only [a, j.2, dite_true] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg hB hτ.le)) j.2.le)
    (inv_nonneg.mpr hτ.le))

/-- Forward-substitution invertibility and entrywise `2 ^ m` inverse bound for a unit
lower-triangular matrix `L` with `|L i j| ≤ 1`, obtained by transposing to
`exists_inv_of_upperTriangular`. -/
private lemma exists_leftInv_of_unitLowerTriangular {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ i, L i i = 1) (hlow : ∀ i j, i < j → L i j = 0)
    (hle : ∀ i j, |L i j| ≤ 1) :
    ∃ Linv : Matrix (Fin m) (Fin m) ℝ,
      Linv * L = 1 ∧ L * Linv = 1 ∧ ∀ i j, |Linv i j| ≤ (2 : ℝ) ^ m := by
  obtain ⟨Tinv, hT1, hT2, hTle⟩ := exists_inv_of_upperTriangular Lᵀ zero_lt_one zero_le_one
    (fun i j hji ↦ hlow j i hji) (fun i ↦ by rw [Matrix.transpose_apply, hdiag i, abs_one])
    (fun i j ↦ hle j i)
  refine ⟨Tinvᵀ, ?_, ?_, fun i j ↦ ?_⟩
  · rw [← Matrix.transpose_transpose L, ← Matrix.transpose_mul, hT2, Matrix.transpose_one]
  · rw [← Matrix.transpose_transpose L, ← Matrix.transpose_mul, hT1, Matrix.transpose_one]
  · simpa only [Matrix.transpose_apply, inv_one, div_one, one_mul,
      show (1 + 1 : ℝ) = 2 by norm_num] using hTle j i

/-- Explicit poisedness constant `Λ(m, τ)` for an `m`-point LU partial-pivoted scaled quadratic
Vandermonde system with pivot threshold `τ > 0`. -/
noncomputable def luPoisedDimConst (m : ℕ) (τ : ℝ) : ℝ :=
  ((m : ℝ) ^ 2 * (2 : ℝ) ^ m / τ) * (1 + (m : ℝ) * (2 : ℝ) ^ m / τ) ^ m

lemma luPoisedDimConst_def (m : ℕ) (τ : ℝ) :
    luPoisedDimConst m τ =
      ((m : ℝ) ^ 2 * (2 : ℝ) ^ m / τ) * (1 + (m : ℝ) * (2 : ℝ) ^ m / τ) ^ m := rfl

/-- Dimension-only poisedness constant `Λ(n, τ) := luPoisedDimConst ((n + 1) * (n + 2) / 2) τ`,
bounding `luPoisedDimConst m τ` uniformly across all `1 ≤ m ≤ (n + 1) * (n + 2) / 2`. -/
noncomputable def luPoisedConst (n : ℕ) (τ : ℝ) : ℝ :=
  luPoisedDimConst ((n + 1) * (n + 2) / 2) τ

lemma luPoisedConst_def (n : ℕ) (τ : ℝ) :
    luPoisedConst n τ = luPoisedDimConst ((n + 1) * (n + 2) / 2) τ := rfl

/-- Monotonicity of `luPoisedDimConst m τ` in the interpolation set size `m` for `0 < τ`. -/
theorem luPoisedDimConst_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {τ : ℝ} (hτ : 0 < τ) :
    luPoisedDimConst m₁ τ ≤ luPoisedDimConst m₂ τ := by
  rw [luPoisedDimConst_def, luPoisedDimConst_def]
  have hm_cast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hpow2 : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
  have hfac1 : (m₁ : ℝ) ^ 2 * (2 : ℝ) ^ m₁ / τ ≤ (m₂ : ℝ) ^ 2 * (2 : ℝ) ^ m₂ / τ :=
    div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg m₁) hm_cast 2)
      hpow2 (by positivity) (by positivity)) hτ.le
  have hinner : 1 + (m₁ : ℝ) * (2 : ℝ) ^ m₁ / τ ≤ 1 + (m₂ : ℝ) * (2 : ℝ) ^ m₂ / τ :=
    add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul hm_cast hpow2 (by positivity) (Nat.cast_nonneg m₂)) hτ.le) 1
  have hfac2 : (1 + (m₁ : ℝ) * (2 : ℝ) ^ m₁ / τ) ^ m₁ ≤
      (1 + (m₂ : ℝ) * (2 : ℝ) ^ m₂ / τ) ^ m₂ :=
    (pow_le_pow_left₀ (by positivity) hinner m₁).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hm)
  exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)

/-- Positivity of `luPoisedConst n τ` for every dimension `n` and pivot threshold `0 < τ`. -/
theorem luPoisedConst_pos (n : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < luPoisedConst n τ := by
  rw [luPoisedConst_def, ← card_quadMonomialIdx, luPoisedDimConst_def]
  have hne : Nonempty (QuadMonomialIdx n) := ⟨Sum.inl ()⟩
  have hd_pos : 0 < Fintype.card (QuadMonomialIdx n) := Fintype.card_pos
  have hd_cast : (0 : ℝ) < (Fintype.card (QuadMonomialIdx n) : ℝ) := Nat.cast_pos.mpr hd_pos
  positivity

/-- **LU partial-pivoting Vandermonde poisedness theorem**: if `X` lies in
`Metric.closedBall xc R` (`0 < R`), `cols` covers the constant and all `n` linear monomials, and
`scaledVandermonde xc R X cols` admits a partial-pivoted LU factorization with all pivot
magnitudes `≥ τ > 0`, then `X` is `luPoisedDimConst m τ`-poised on `Metric.closedBall xc R`. -/
theorem isLambdaPoised_of_hasLUPartialPivotBound {n m : ℕ}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {xc : EuclideanSpace ℝ (Fin n)} {R τ : ℝ}
    {cols : Fin m ↪ QuadMonomialIdx n} (hR : 0 < R) (hτ : 0 < τ)
    (hX : ∀ i, X i ∈ Metric.closedBall xc R) (hconst : ∃ j, cols j = Sum.inl ())
    (hlin : ∀ d : Fin n, ∃ j, cols j = Sum.inr (Sum.inl d))
    (hlu : HasLUPartialPivotBound (scaledVandermonde xc R X cols) τ) :
    IsLambdaPoised X xc R (luPoisedDimConst m τ) := by
  obtain ⟨P, L, U, hL_diag, hL_low, hL_le, hU_up, hU_piv, hPV⟩ := hlu
  set V := scaledVandermonde xc R X cols with hV_def
  set PV : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j ↦ V (P i) j)
  obtain ⟨Linv, hLinv_mul, _, hLinv_le⟩ :=
    exists_leftInv_of_unitLowerTriangular L hL_diag hL_low hL_le
  have hU_eq : U = Linv * PV := by
    rw [← Matrix.one_mul U, ← hLinv_mul, Matrix.mul_assoc, hPV]
  have hPV_le : ∀ i j, |PV i j| ≤ 1 := fun i j ↦
    abs_scaledVandermonde_le_one xc hR hX cols (P i) j
  set B : ℝ := (m : ℝ) * (2 : ℝ) ^ m
  have hU_le : ∀ i j, |U i j| ≤ B := fun i j ↦ by
    rw [hU_eq, Matrix.mul_apply]
    calc |∑ k : Fin m, Linv i k * PV k j|
        ≤ ∑ k : Fin m, |Linv i k * PV k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, (2 : ℝ) ^ m * 1 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hLinv_le i k) (hPV_le k j) (abs_nonneg _) (by positivity)
      _ = B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; simp only [B]; ring
  obtain ⟨Uinv, hUinv_mul, _, hUinv_le⟩ :=
    exists_inv_of_upperTriangular U hτ (by positivity) hU_up hU_piv hU_le
  let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun r i ↦ (Uinv * Linv) r (P.symm i))
  have hWV : W * V = 1 := by
    have hWP : W * V = (Uinv * Linv) * PV := by
      ext r s
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine (Equiv.sum_comp P fun i ↦ W r i * V i s).symm.trans ?_
      exact Finset.sum_congr rfl fun k _ ↦ by simp [W, PV]
    rw [hWP, Matrix.mul_assoc, hPV, ← Matrix.mul_assoc Linv L U, hLinv_mul, Matrix.one_mul,
      hUinv_mul]
  have hVW : V * W = 1 := by
    have hdet : IsUnit W.det := Matrix.isUnit_det_of_right_inverse hWV
    have hinv_eq : W⁻¹ = V := by
      rw [← Matrix.mul_one W⁻¹, ← hWV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul W hdet,
        Matrix.one_mul]
    rw [← hinv_eq]; exact Matrix.nonsing_inv_mul W hdet
  have hW_le : ∀ r i : Fin m, |W r i| ≤ ((m : ℝ) * (2 : ℝ) ^ m / τ) * (1 + B / τ) ^ m := by
    intro r i; simp only [W, Matrix.of_apply, Matrix.mul_apply]
    calc |∑ k : Fin m, Uinv r k * Linv k (P.symm i)|
        ≤ ∑ k : Fin m, |Uinv r k * Linv k (P.symm i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, (τ⁻¹ * (1 + B / τ) ^ m) * (2 : ℝ) ^ m := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hUinv_le r k) (hLinv_le k (P.symm i)) (abs_nonneg _) (by positivity)
      _ = ((m : ℝ) * (2 : ℝ) ^ m / τ) * (1 + B / τ) ^ m := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hτ.ne']
  let φ : Fin m → CenteredQuadPoly n := fun r ↦ quadMonomialPoly xc R (cols r)
  have hφ_xc : ∀ r, (φ r).xc = xc := fun r ↦ quadMonomialPoly_xc xc R (cols r)
  let l : Fin m → CenteredQuadPoly n := fun i ↦ weightedComboPoly (fun r ↦ W r i) xc φ
  have hl_eval : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
      (l i).eval x = ∑ r : Fin m, W r i * (φ r).eval x :=
    fun i x ↦ eval_weightedComboPoly (fun r ↦ W r i) xc φ hφ_xc x
  have hreprod_col : ∀ (r : Fin m) (x : EuclideanSpace ℝ (Fin n)),
      (φ r).eval x = ∑ i : Fin m, V i r * (l i).eval x := fun r x ↦ by
    simp_rw [hl_eval _ x]
    have hcomm : ∑ i : Fin m, V i r * ∑ s : Fin m, W s i * (φ s).eval x =
        ∑ s : Fin m, (∑ i : Fin m, W s i * V i r) * (φ s).eval x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hdelta : ∀ s : Fin m, ∑ i : Fin m, W s i * V i r = if s = r then 1 else 0 := fun s ↦ by
      have hentry := congr_fun (congr_fun hWV s) r
      rwa [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [hcomm]; simp [hdelta]
  refine ⟨l, fun _ ↦ rfl, hX, ?_, ?_, ?_⟩
  · intro i j; rw [hl_eval i (X j)]
    have hji : ∑ r : Fin m, W r i * (φ r).eval (X j) = (V * W) j i := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hji, hVW, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro a b x
    obtain ⟨j0, hj0⟩ := hconst
    choose jd hjd using hlin
    have hconst_rep : (1 : ℝ) = ∑ i : Fin m, (l i).eval x := by
      have h0 := hreprod_col j0 x
      simp only [φ, hj0, eval_quadMonomialPoly_const] at h0
      refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hV_def, scaledVandermonde_apply, hj0, eval_quadMonomialPoly_const, one_mul]
    have hlin_rep : ∀ d : Fin n,
        (x - xc).ofLp d / R = ∑ i : Fin m, ((X i - xc).ofLp d / R) * (l i).eval x := fun d ↦ by
      have hd := hreprod_col (jd d) x
      simp only [φ, hjd d, eval_quadMonomialPoly_linear] at hd
      exact hd.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [hV_def, scaledVandermonde_apply, hjd d, eval_quadMonomialPoly_linear])
    have hinner_bx : ⟪b, x - xc⟫_ℝ = ∑ i : Fin m, ⟪b, X i - xc⟫_ℝ * (l i).eval x := by
      have hlhs : ⟪b, x - xc⟫_ℝ = ∑ d : Fin n, (R * b.ofLp d) * ((x - xc).ofLp d / R) := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [RCLike.inner_apply, conj_trivial]; field_simp [hR.ne']
      rw [hlhs]; simp_rw [hlin_rep, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hassoc : ∑ d : Fin n, R * b.ofLp d * ((X i - xc).ofLp d / R * (l i).eval x) =
          (∑ d : Fin n, R * b.ofLp d * ((X i - xc).ofLp d / R)) * (l i).eval x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ ↦ (mul_assoc _ _ _).symm
      rw [hassoc, PiLp.inner_apply]; congr 1
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [RCLike.inner_apply, conj_trivial]; field_simp [hR.ne']
    calc a + ⟪b, x - xc⟫_ℝ
        = a * (∑ i : Fin m, (l i).eval x) + ∑ i : Fin m, ⟪b, X i - xc⟫_ℝ * (l i).eval x := by
          rw [← hconst_rep, mul_one, hinner_bx]
      _ = ∑ i : Fin m, (a + ⟪b, X i - xc⟫_ℝ) * (l i).eval x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm
  · intro i x hx; rw [hl_eval i x]
    calc |∑ r : Fin m, W r i * (φ r).eval x|
        ≤ ∑ r : Fin m, |W r i * (φ r).eval x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin m, (((m : ℝ) * (2 : ℝ) ^ m / τ) * (1 + B / τ) ^ m) * 1 :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hW_le r i) (abs_eval_quadMonomialPoly_le_one xc hR (cols r) hx)
              (abs_nonneg _) (by positivity)
      _ = luPoisedDimConst m τ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, luPoisedDimConst_def]
          simp only [B]; ring

/-- **Dimension-only LU partial-pivoting poisedness theorem**: under the hypotheses of
`isLambdaPoised_of_hasLUPartialPivotBound`, `X` is `luPoisedConst n τ`-poised with poisedness
constant depending solely on the ambient dimension `n` and the pivot threshold `τ`. -/
theorem isLambdaPoised_luPoisedConst_of_hasLUPartialPivotBound {n m : ℕ}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {xc : EuclideanSpace ℝ (Fin n)} {R τ : ℝ}
    {cols : Fin m ↪ QuadMonomialIdx n} (hR : 0 < R) (hτ : 0 < τ)
    (hX : ∀ i, X i ∈ Metric.closedBall xc R) (hconst : ∃ j, cols j = Sum.inl ())
    (hlin : ∀ d : Fin n, ∃ j, cols j = Sum.inr (Sum.inl d))
    (hlu : HasLUPartialPivotBound (scaledVandermonde xc R X cols) τ) :
    IsLambdaPoised X xc R (luPoisedConst n τ) :=
  (isLambdaPoised_of_hasLUPartialPivotBound hR hτ hX hconst hlin hlu).mono
    (luPoisedDimConst_mono (card_le_of_embedding_quadMonomialIdx cols) hτ)

end Papers.arxiv_2606_20498
