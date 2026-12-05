module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianing He, Qiao-Li Dong, "Convergence rate
   of the Halpern iterations with possibly distinct anchor and initial guess", arXiv:2606.05630,
   https://arxiv.org/abs/2606.05630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_05630/README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_05630.Preliminaries

/-!
# General Halpern Iterations with Predetermined Anchoring Parameters

This module formalizes under standard Lean axioms Section 3.1 ("Convergence rates of general
Halpern iterations with predetermined anchoring parameters") of Jianing He and Qiao-Li Dong,
*"Convergence rate of the Halpern iterations with possibly distinct anchor and initial guess"*
(`arXiv:2606.05630`).

We establish tight fixed-point residual bounds for two general Halpern iteration schemes with
predetermined step weights on real inner product spaces:
1. The general Halpern scheme $x^k = \frac{1}{k+1} u + \frac{k}{k+1} T(x^{k-1})$ with arbitrary
   anchor $u$ and initial guess $x_0$, satisfying
   $\|x^k - T(x^k)\| \le \frac{2}{k+1}(\|u - x_0\| + \|u - x^*\|)$, proved via nonexpansive
   coupling with Lieder's same-anchor Halpern sequence and shown tight on the planar
   $\pi$-rotation $-I$ on $\mathbb{R}^2$.
2. The extrapolated-anchor Halpern scheme $x^k = \frac{1}{k+3} u + \frac{k+2}{k+3} T(x^{k-1})$
   with $u = 2 x_0 - T(x_0)$, achieving the sharper rate
   $\|x^k - T(x^k)\| \le \frac{2}{k+3} \|u - x^*\|$ and shown tight on $\mathbb{R}^2$ for every
   nonzero initial point $x_0$.

## Main declarations

- **Predetermined Halpern scheme ($1/(k+1)$ weights)**:
  `predeterminedHalpernIter`, `predeterminedHalpernIter_def`, `predeterminedHalpernIter_zero`,
  `predeterminedHalpernIter_succ`, `predeterminedHalpernIter_apply_of_pos`,
  `predeterminedHalpernIter_same_anchor_eq_halpernIter`,
  `norm_predeterminedHalpernIter_sub_same_anchor_le`.
- **Convergence rate for distinct anchor and initial guess**:
  `norm_sub_predeterminedHalpernIter_le`, `norm_sub_predeterminedHalpernIter_le_infDist`,
  `norm_sub_predeterminedHalpernIter_same_anchor_le`.
- **Planar $\pi$-rotation example and rate tightness**:
  `planarPiRotation`, `planarPiRotation_def`, `planarPiRotation_apply`,
  `planarPiRotation_toLp`, `planarPiRotation_eq_toLp_mulVec`,
  `planarPiRotation_toLp_eq_mulVec`, `lipschitzWith_one_planarPiRotation`,
  `norm_planarPiRotation`, `planarPiRotation_sq`, `fixedPoints_planarPiRotation`,
  `zero_mem_fixedPoints_planarPiRotation`, `exampleAnchor`, `exampleAnchor_def`,
  `exampleInit`, `exampleInit_def`, `norm_exampleAnchor`, `norm_exampleInit`,
  `norm_exampleAnchor_sub_exampleInit`, `exampleAnchor_ne_exampleInit`,
  `predeterminedHalpernIter_continuousLinearMap_eq`,
  `predeterminedHalpernIter_sub_continuousLinearMap_eq`,
  `predeterminedHalpernIter_planarPiRotation_eq`,
  `predeterminedHalpernIter_sub_planarPiRotation_eq`,
  `two_div_le_norm_sub_predeterminedHalpernIter_example`,
  `norm_sub_predeterminedHalpernIter_example_le_four_div`,
  `norm_sub_predeterminedHalpernIter_example_le_six_div`,
  `norm_sub_predeterminedHalpernIter_example_two_mul`,
  `exists_predeterminedHalpernIter_rate_tight`.
- **Extrapolated-anchor Halpern scheme ($u = 2 x_0 - T(x_0)$, $1/(k+3)$ weights)**:
  `extrapolatedAnchor`, `extrapolatedAnchor_def`, `extrapolatedAnchor_apply`,
  `extrapolatedAnchor_sub_self`, `extrapolatedHalpernIter`, `extrapolatedHalpernIter_def`,
  `extrapolatedHalpernIter_zero`, `extrapolatedHalpernIter_succ`,
  `extrapolatedHalpernIter_apply_of_pos`, `extrapolatedHalpernIter_inner_nonpos`,
  `norm_sub_extrapolatedHalpernIter_le_anchor`, `norm_sub_extrapolatedHalpernIter_le`,
  `norm_sub_extrapolatedHalpernIter_le_infDist`.
- **Tightness and rate comparison for extrapolated anchor**:
  `extrapolatedHalpernIter_continuousLinearMap_eq`,
  `extrapolatedHalpernIter_sub_continuousLinearMap_eq`,
  `extrapolatedAnchor_planarPiRotation`, `extrapolatedHalpernIter_planarPiRotation_eq`,
  `extrapolatedHalpernIter_sub_planarPiRotation_eq`,
  `norm_sub_extrapolatedHalpernIter_planarPiRotation_two_mul`,
  `norm_extrapolatedAnchor_planarPiRotation_sub_zero_pos`,
  `exists_extrapolatedHalpernIter_rate_tight`,
  `norm_sub_predeterminedHalpernIter_extrapolatedAnchor_le`,
  `extrapolated_bound_lt_predetermined_bound`,
  `extrapolated_bound_lt_predetermined_bound_iff`.

## Source correspondence

Anchored to `Halpern.tex` (`arXiv:2606.05630`, Section 3.1):
- Equation  and :
  `predeterminedHalpernIter`, `predeterminedHalpernIter_def`, `predeterminedHalpernIter_zero`,
  `predeterminedHalpernIter_succ`, `predeterminedHalpernIter_apply_of_pos`,
  `predeterminedHalpernIter_same_anchor_eq_halpernIter`.
- Equation : `norm_predeterminedHalpernIter_sub_same_anchor_le`.
- Theorem 3.1 (, Equation ):
  `norm_sub_predeterminedHalpernIter_le`, `norm_sub_predeterminedHalpernIter_le_infDist`.
- Remark 3.1 (recovering Equation  at $u = x^0$):
  `norm_sub_predeterminedHalpernIter_same_anchor_le`.
- Example 3.1 (, Equations , ,
  ):
  `planarPiRotation`, `planarPiRotation_toLp`, `planarPiRotation_eq_toLp_mulVec`,
  `planarPiRotation_toLp_eq_mulVec`, `lipschitzWith_one_planarPiRotation`,
  `norm_planarPiRotation`, `planarPiRotation_sq`, `fixedPoints_planarPiRotation`,
  `exampleAnchor`, `exampleInit`, `predeterminedHalpernIter_continuousLinearMap_eq`,
  `predeterminedHalpernIter_sub_continuousLinearMap_eq`,
  `two_div_le_norm_sub_predeterminedHalpernIter_example`,
  `norm_sub_predeterminedHalpernIter_example_le_four_div`,
  `norm_sub_predeterminedHalpernIter_example_le_six_div`,
  `norm_sub_predeterminedHalpernIter_example_two_mul`,
  `exists_predeterminedHalpernIter_rate_tight`.
- Equation :
  `extrapolatedAnchor`, `extrapolatedHalpernIter`, `extrapolatedHalpernIter_apply_of_pos`.
- Theorem 3.2 (, Equations , ,
  ):
  `extrapolatedHalpernIter_inner_nonpos`, `norm_sub_extrapolatedHalpernIter_le_anchor`,
  `norm_sub_extrapolatedHalpernIter_le`, `norm_sub_extrapolatedHalpernIter_le_infDist`,
  `extrapolatedHalpernIter_continuousLinearMap_eq`,
  `extrapolatedHalpernIter_sub_continuousLinearMap_eq`,
  `norm_sub_extrapolatedHalpernIter_planarPiRotation_two_mul`,
  `exists_extrapolatedHalpernIter_rate_tight`.
- Remark 3.2 (Equation  and strict rate comparison):
  `norm_sub_predeterminedHalpernIter_extrapolatedAnchor_le`,
  `extrapolated_bound_lt_predetermined_bound`,
  `extrapolated_bound_lt_predetermined_bound_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_05630

/-! ### Predetermined-Parameter General Halpern Scheme -/

section PredeterminedVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General Halpern iteration with predetermined anchoring weights $\lambda_k = \frac{1}{k + 1}$,
anchor $u \in E$, and initial guess $x_0 \in E$, satisfying $x^0 = x_0$ and
$x^k = \frac{1}{k + 1} u + \frac{k}{k + 1} T(x^{k - 1})$ for all $k \ge 1$. -/
noncomputable def predeterminedHalpernIter (T : E → E) (u x₀ : E) : ℕ → E :=
  generalHalpernIter T (fun k ↦ 1 / ((k : ℝ) + 1)) u x₀

/-- Definitional unfolding of `predeterminedHalpernIter` via `generalHalpernIter`. -/
theorem predeterminedHalpernIter_def (T : E → E) (u x₀ : E) :
    predeterminedHalpernIter T u x₀ =
      generalHalpernIter T (fun k ↦ 1 / ((k : ℝ) + 1)) u x₀ :=
  rfl

/-- Initial value $x^0 = x_0$ of `predeterminedHalpernIter`. -/
@[simp, grind =]
theorem predeterminedHalpernIter_zero (T : E → E) (u x₀ : E) :
    predeterminedHalpernIter T u x₀ 0 = x₀ := by
  rw [predeterminedHalpernIter_def, generalHalpernIter_zero]

/-- One-step recursion of `predeterminedHalpernIter` at $k + 1$. -/
@[simp, grind =]
theorem predeterminedHalpernIter_succ (T : E → E) (u x₀ : E) (k : ℕ) :
    predeterminedHalpernIter T u x₀ (k + 1) =
      (1 / ((k : ℝ) + 2)) • u +
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T (predeterminedHalpernIter T u x₀ k) := by
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [predeterminedHalpernIter_def, generalHalpernIter_succ, ← predeterminedHalpernIter_def]
  have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2) := by push_cast; ring
  have h2 : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp [hk2]
    ring
  rw [h1, h2]

/-- Positive-index recursion formula $x^k = \frac{1}{k + 1} u + \frac{k}{k + 1} T(x^{k - 1})$ for
all $k \ge 1$. -/
theorem predeterminedHalpernIter_apply_of_pos (T : E → E) (u x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    predeterminedHalpernIter T u x₀ k =
      (1 / ((k : ℝ) + 1)) • u +
        ((k : ℝ) / ((k : ℝ) + 1)) • T (predeterminedHalpernIter T u x₀ (k - 1)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [predeterminedHalpernIter_def, generalHalpernIter_apply_of_pos T _ u x₀ hk,
    ← predeterminedHalpernIter_def]
  have h2 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp [hk1]
    ring
  rw [h2]

/-- When the initial guess coincides with the anchor ($x_0 = u$), `predeterminedHalpernIter`
coincides pointwise with `MonotoneOperator.halpernIter`. -/
theorem predeterminedHalpernIter_same_anchor_eq_halpernIter (T : E → E) (u : E) (k : ℕ) :
    predeterminedHalpernIter T u u k = MonotoneOperator.halpernIter T u k := by
  induction k with
  | zero => rw [predeterminedHalpernIter_zero, MonotoneOperator.halpernIter_zero]
  | succ m ih =>
    rw [predeterminedHalpernIter_succ, MonotoneOperator.halpernIter_succ, ih, add_comm]

end PredeterminedVectorSpace

private lemma sum_range_iterate_sub {E : Type*} [AddCommGroup E] (f : E → E) (v : E) :
    ∀ k : ℕ,
      (∑ j ∈ Finset.range k, (f^[j]) v) - (∑ j ∈ Finset.range k, (f^[j + 1]) v) =
        v - (f^[k]) v
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm,
      sum_range_iterate_sub f v k]
    abel

section PredeterminedNormed

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Nonexpansive coupling bound between `predeterminedHalpernIter` starting from $x_0$ and the
same-anchor sequence starting from $u$: if $T : H \to H$ is $1$-Lipschitz, then
$\|x^k - y^k\| \le \frac{1}{k + 1} \|x_0 - u\|$ for all $k \in \mathbb{N}$. -/
theorem norm_predeterminedHalpernIter_sub_same_anchor_le {T : H → H} (hT : LipschitzWith 1 T)
    (u x₀ : H) (k : ℕ) :
    ‖predeterminedHalpernIter T u x₀ k - predeterminedHalpernIter T u u k‖ ≤
      (1 / ((k : ℝ) + 1)) * ‖x₀ - u‖ := by
  induction k with
  | zero =>
    rw [predeterminedHalpernIter_zero, predeterminedHalpernIter_zero]
    simp
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hcoeff : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have hdiff :
        predeterminedHalpernIter T u x₀ (m + 1) - predeterminedHalpernIter T u u (m + 1) =
          (((m : ℝ) + 1) / ((m : ℝ) + 2)) •
            (T (predeterminedHalpernIter T u x₀ m) - T (predeterminedHalpernIter T u u m)) := by
      rw [predeterminedHalpernIter_succ, predeterminedHalpernIter_succ, smul_sub]
      abel
    have hlip :
        ‖T (predeterminedHalpernIter T u x₀ m) - T (predeterminedHalpernIter T u u m)‖ ≤
          ‖predeterminedHalpernIter T u x₀ m - predeterminedHalpernIter T u u m‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        hT.dist_le_mul (predeterminedHalpernIter T u x₀ m) (predeterminedHalpernIter T u u m)
    calc ‖predeterminedHalpernIter T u x₀ (m + 1) - predeterminedHalpernIter T u u (m + 1)‖
        = (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
            ‖T (predeterminedHalpernIter T u x₀ m) -
              T (predeterminedHalpernIter T u u m)‖ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff]
      _ ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) * ((1 / ((m : ℝ) + 1)) * ‖x₀ - u‖) :=
          mul_le_mul_of_nonneg_left (hlip.trans ih) hcoeff
      _ = (1 / (((m + 1 : ℕ) : ℝ) + 1)) * ‖x₀ - u‖ := by
          push_cast
          field_simp [hm1.ne', hm2.ne']
          ring

/-- Closed-form iterate expansion of `predeterminedHalpernIter` for a continuous linear operator
$L : H \to H$:
$x^k = \frac{1}{k + 1} \left(\sum_{j=0}^{k-1} L^j(u) + L^k(x_0)\right)$ for all
$k \in \mathbb{N}$. -/
theorem predeterminedHalpernIter_continuousLinearMap_eq (L : H →L[ℝ] H) (u x₀ : H) (k : ℕ) :
    predeterminedHalpernIter L u x₀ k =
      (1 / ((k : ℝ) + 1)) •
        ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) + ((L : H → H)^[k]) x₀) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hmul : (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 2) := by
      field_simp [hm1, hm2]
    have hLsum :
        L (∑ j ∈ Finset.range m, ((L : H → H)^[j]) u) =
          ∑ j ∈ Finset.range m, ((L : H → H)^[j + 1]) u := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (Function.iterate_succ_apply' (L : H → H) j u).symm
    have hLx0 : L (((L : H → H)^[m]) x₀) = ((L : H → H)^[m + 1]) x₀ :=
      (Function.iterate_succ_apply' (L : H → H) m x₀).symm
    have hrange :
        u + ∑ j ∈ Finset.range m, ((L : H → H)^[j + 1]) u =
          ∑ j ∈ Finset.range (m + 1), ((L : H → H)^[j]) u := by
      rw [Finset.sum_range_succ' (fun j ↦ ((L : H → H)^[j]) u) m, Function.iterate_zero_apply,
        add_comm]
    rw [predeterminedHalpernIter_succ, ih, map_smul, map_add, hLsum, hLx0, smul_smul, hmul,
      ← smul_add, ← add_assoc, hrange]
    have hcast : ((m : ℝ) + 2) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]

/-- Closed-form fixed-point residual formula for `predeterminedHalpernIter` under a continuous
linear operator $L$:
$x^k - L(x^k) = \frac{1}{k + 1}(u - L^k(u) + L^k(x_0) - L^{k+1}(x_0))$ for all
$k \in \mathbb{N}$. -/
theorem predeterminedHalpernIter_sub_continuousLinearMap_eq (L : H →L[ℝ] H) (u x₀ : H) (k : ℕ) :
    predeterminedHalpernIter L u x₀ k - L (predeterminedHalpernIter L u x₀ k) =
      (1 / ((k : ℝ) + 1)) •
        (u - ((L : H → H)^[k]) u + ((L : H → H)^[k]) x₀ - ((L : H → H)^[k + 1]) x₀) := by
  have hLsum :
      L (∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) =
        ∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' (L : H → H) j u).symm
  have hLx0 : L (((L : H → H)^[k]) x₀) = ((L : H → H)^[k + 1]) x₀ :=
    (Function.iterate_succ_apply' (L : H → H) k x₀).symm
  rw [predeterminedHalpernIter_continuousLinearMap_eq, map_smul, map_add, hLsum, hLx0, ← smul_sub]
  congr 1
  have htel := sum_range_iterate_sub (L : H → H) u k
  calc ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) + ((L : H → H)^[k]) x₀) -
          ((∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u) + ((L : H → H)^[k + 1]) x₀)
      = ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) -
          (∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u)) +
          ((L : H → H)^[k]) x₀ - ((L : H → H)^[k + 1]) x₀ := by abel
    _ = u - ((L : H → H)^[k]) u + ((L : H → H)^[k]) x₀ - ((L : H → H)^[k + 1]) x₀ := by
          rw [htel]

end PredeterminedNormed

section PredeterminedHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Convergence rate of the general Halpern iteration with predetermined weights**: if
$T : H \to H$ is nonexpansive (`LipschitzWith 1 T`) and $x^* \in \mathrm{Fix}(T)$, then for all
$u, x_0 \in H$ and $k \in \mathbb{N}$,
$$\|x^k - T(x^k)\| \le \frac{2}{k + 1}\left(\|u - x_0\| + \|u - x^*\|\right).$$ -/
theorem norm_sub_predeterminedHalpernIter_le {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (u x₀ : H) (k : ℕ) :
    ‖predeterminedHalpernIter T u x₀ k - T (predeterminedHalpernIter T u x₀ k)‖ ≤
      (2 / ((k : ℝ) + 1)) * (‖u - x₀‖ + ‖u - xStar‖) := by
  let xk := predeterminedHalpernIter T u x₀ k
  let yk := predeterminedHalpernIter T u u k
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hy_rate : ‖yk - T yk‖ ≤ 2 * ‖u - xStar‖ / ((k : ℝ) + 1) := by
    dsimp only [yk]
    rw [predeterminedHalpernIter_same_anchor_eq_halpernIter]
    exact MonotoneOperator.norm_sub_halpernIter_le hT hxStar u k
  have hxy : ‖xk - yk‖ ≤ (1 / ((k : ℝ) + 1)) * ‖x₀ - u‖ :=
    norm_predeterminedHalpernIter_sub_same_anchor_le hT u x₀ k
  have hTyx : ‖T yk - T xk‖ ≤ ‖xk - yk‖ := by
    rw [norm_sub_rev (T yk) (T xk), ← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul xk yk
  have hsplit : xk - T xk = (xk - yk) + (yk - T yk) + (T yk - T xk) := by abel
  calc ‖xk - T xk‖
      ≤ ‖xk - yk‖ + ‖yk - T yk‖ + ‖T yk - T xk‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 * ‖xk - yk‖ + ‖yk - T yk‖ := by linarith
    _ ≤ 2 * ((1 / ((k : ℝ) + 1)) * ‖x₀ - u‖) + 2 * ‖u - xStar‖ / ((k : ℝ) + 1) := by
        linarith
    _ = (2 / ((k : ℝ) + 1)) * (‖u - x₀‖ + ‖u - xStar‖) := by
        rw [norm_sub_rev x₀ u]
        field_simp [hk1]

/-- Infimal-distance form of the predetermined-weight general Halpern residual bound when
$\mathrm{Fix}(T)$ is nonempty:
$$\|x^k - T(x^k)\| \le
  \frac{2}{k + 1}\left(\|u - x_0\| + \mathrm{dist}(u, \mathrm{Fix}(T))\right).$$ -/
theorem norm_sub_predeterminedHalpernIter_le_infDist {T : H → H} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (u x₀ : H) (k : ℕ) :
    ‖predeterminedHalpernIter T u x₀ k - T (predeterminedHalpernIter T u x₀ k)‖ ≤
      (2 / ((k : ℝ) + 1)) * (‖u - x₀‖ + Metric.infDist u (Function.fixedPoints T)) := by
  let xk := predeterminedHalpernIter T u x₀ k
  let yk := predeterminedHalpernIter T u u k
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hy_rate : ‖yk - T yk‖ ≤ 2 * Metric.infDist u (Function.fixedPoints T) / ((k : ℝ) + 1) := by
    dsimp only [yk]
    rw [predeterminedHalpernIter_same_anchor_eq_halpernIter]
    exact MonotoneOperator.norm_sub_halpernIter_le_div_infDist hT hFix u k
  have hxy : ‖xk - yk‖ ≤ (1 / ((k : ℝ) + 1)) * ‖x₀ - u‖ :=
    norm_predeterminedHalpernIter_sub_same_anchor_le hT u x₀ k
  have hTyx : ‖T yk - T xk‖ ≤ ‖xk - yk‖ := by
    rw [norm_sub_rev (T yk) (T xk), ← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul xk yk
  have hsplit : xk - T xk = (xk - yk) + (yk - T yk) + (T yk - T xk) := by abel
  calc ‖xk - T xk‖
      ≤ ‖xk - yk‖ + ‖yk - T yk‖ + ‖T yk - T xk‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 * ‖xk - yk‖ + ‖yk - T yk‖ := by linarith
    _ ≤ 2 * ((1 / ((k : ℝ) + 1)) * ‖x₀ - u‖) +
          2 * Metric.infDist u (Function.fixedPoints T) / ((k : ℝ) + 1) := by linarith
    _ = (2 / ((k : ℝ) + 1)) * (‖u - x₀‖ + Metric.infDist u (Function.fixedPoints T)) := by
        rw [norm_sub_rev x₀ u]
        field_simp [hk1]

/-- Same-anchor specialization ($u = x_0$) of `norm_sub_predeterminedHalpernIter_le`, recovering
Lieder's classical $2 \|x_0 - x^*\| / (k + 1)$ bound. -/
theorem norm_sub_predeterminedHalpernIter_same_anchor_le {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (x₀ : H) (k : ℕ) :
    ‖predeterminedHalpernIter T x₀ x₀ k - T (predeterminedHalpernIter T x₀ x₀ k)‖ ≤
      (2 / ((k : ℝ) + 1)) * ‖x₀ - xStar‖ := by
  simpa only [sub_self, norm_zero, zero_add] using
    norm_sub_predeterminedHalpernIter_le hT hxStar x₀ x₀ k

end PredeterminedHilbert

/-! ### Planar $\pi$-Rotation Example and Rate Tightness -/

section PlanarExample

/-- Counterclockwise $\pi$-rotation centered at the origin on the Euclidean plane $\mathbb{R}^2$,
acting as $-I$. -/
def planarPiRotation : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `planarPiRotation` as `-ContinuousLinearMap.id`. -/
theorem planarPiRotation_def :
    planarPiRotation = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- Pointwise evaluation `planarPiRotation x = -x`. -/
@[simp, grind =]
theorem planarPiRotation_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiRotation x = -x :=
  rfl

/-- Coordinate action of `planarPiRotation` on `WithLp.toLp 2 ![ξ, η]`. -/
theorem planarPiRotation_toLp (ξ η : ℝ) :
    planarPiRotation (WithLp.toLp 2 ![ξ, η]) = WithLp.toLp 2 ![-ξ, -η] := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp

/-- Matrix-vector product representation of `planarPiRotation` via
$\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ on $\mathbb{R}^2$. -/
theorem planarPiRotation_eq_toLp_mulVec (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiRotation x =
      WithLp.toLp 2 (Matrix.mulVec (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]) x.ofLp) := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinate matrix-vector product representation of `planarPiRotation` on
`WithLp.toLp 2 ![ξ, η]`. -/
theorem planarPiRotation_toLp_eq_mulVec (ξ η : ℝ) :
    planarPiRotation (WithLp.toLp 2 ![ξ, η]) =
      WithLp.toLp 2 (Matrix.mulVec (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]) ![ξ, η]) :=
  planarPiRotation_eq_toLp_mulVec (WithLp.toLp 2 ![ξ, η])

/-- `planarPiRotation` is $1$-Lipschitz (nonexpansive) on $\mathbb{R}^2$. -/
theorem lipschitzWith_one_planarPiRotation : LipschitzWith 1 planarPiRotation :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simp only [planarPiRotation_apply, dist_eq_norm, NNReal.coe_one, one_mul, neg_sub_neg,
      norm_sub_rev, le_rfl]

/-- `planarPiRotation` is norm-preserving: $\|T(x)\| = \|x\|$ for all $x \in \mathbb{R}^2$. -/
theorem norm_planarPiRotation (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarPiRotation x‖ = ‖x‖ := by
  rw [planarPiRotation_apply, norm_neg]

/-- `planarPiRotation` is an involution: $T(T(x)) = x$ for all $x \in \mathbb{R}^2$. -/
theorem planarPiRotation_sq (x : EuclideanSpace ℝ (Fin 2)) :
    planarPiRotation (planarPiRotation x) = x := by
  rw [planarPiRotation_apply, planarPiRotation_apply, neg_neg]

private lemma planarPiRotation_iterate_norm (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) x‖ = ‖x‖ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', norm_planarPiRotation, ih]

private lemma planarPiRotation_iterate_two_mul (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[2 * k]) x = x := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [hstep, Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_one,
      planarPiRotation_sq, ih]

/-- The origin $0 \in \mathbb{R}^2$ is the unique fixed point of `planarPiRotation`. -/
theorem fixedPoints_planarPiRotation :
    Function.fixedPoints planarPiRotation = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, planarPiRotation_apply,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The origin belongs to `Function.fixedPoints planarPiRotation`. -/
theorem zero_mem_fixedPoints_planarPiRotation :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints planarPiRotation := by
  rw [fixedPoints_planarPiRotation]
  exact Set.mem_singleton 0

/-- Benchmark anchor vector $u = (1, 0)^\top \in \mathbb{R}^2$ for `planarPiRotation`. -/
def exampleAnchor : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Definitional unfolding of `exampleAnchor`. -/
theorem exampleAnchor_def : exampleAnchor = WithLp.toLp 2 ![(1 : ℝ), 0] :=
  rfl

/-- Benchmark initial guess $x_0 = (2, 0)^\top \in \mathbb{R}^2$ for `planarPiRotation`. -/
def exampleInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(2 : ℝ), 0]

/-- Definitional unfolding of `exampleInit`. -/
theorem exampleInit_def : exampleInit = WithLp.toLp 2 ![(2 : ℝ), 0] :=
  rfl

private lemma exampleInit_eq_two_smul : exampleInit = (2 : ℝ) • exampleAnchor := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [exampleInit_def, exampleAnchor_def]

/-- Euclidean norm $\|u\| = 1$ of `exampleAnchor`. -/
theorem norm_exampleAnchor : ‖exampleAnchor‖ = 1 := by
  have hsq : ‖exampleAnchor‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [exampleAnchor_def]
  nlinarith [norm_nonneg exampleAnchor]

/-- Euclidean norm $\|x_0\| = 2$ of `exampleInit`. -/
theorem norm_exampleInit : ‖exampleInit‖ = 2 := by
  rw [exampleInit_eq_two_smul, norm_smul, Real.norm_ofNat, norm_exampleAnchor, mul_one]

/-- Anchor-to-initial distance $\|u - x_0\| = 1$ between `exampleAnchor` and `exampleInit`. -/
theorem norm_exampleAnchor_sub_exampleInit : ‖exampleAnchor - exampleInit‖ = 1 := by
  have hsub : exampleAnchor - exampleInit = -exampleAnchor := by
    rw [exampleInit_eq_two_smul, two_smul]
    abel
  rw [hsub, norm_neg, norm_exampleAnchor]

/-- `exampleAnchor` and `exampleInit` are distinct vectors in $\mathbb{R}^2$. -/
theorem exampleAnchor_ne_exampleInit : exampleAnchor ≠ exampleInit := by
  intro h
  have h0 : ‖exampleAnchor - exampleInit‖ = 0 := by rw [h, sub_self, norm_zero]
  linarith [norm_exampleAnchor_sub_exampleInit]

/-- Closed-form iterate sum for `predeterminedHalpernIter` applied to `planarPiRotation`. -/
theorem predeterminedHalpernIter_planarPiRotation_eq
    (u x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    predeterminedHalpernIter planarPiRotation u x₀ k =
      (1 / ((k : ℝ) + 1)) •
        ((∑ j ∈ Finset.range k,
            ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[j]) u) +
          ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) x₀) :=
  predeterminedHalpernIter_continuousLinearMap_eq planarPiRotation u x₀ k

/-- Closed-form fixed-point residual formula for `predeterminedHalpernIter` applied to
`planarPiRotation`. -/
theorem predeterminedHalpernIter_sub_planarPiRotation_eq
    (u x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    predeterminedHalpernIter planarPiRotation u x₀ k -
        planarPiRotation (predeterminedHalpernIter planarPiRotation u x₀ k) =
      (1 / ((k : ℝ) + 1)) •
        (u -
          ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) u +
          ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) x₀ -
          ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k + 1])
            x₀) :=
  predeterminedHalpernIter_sub_continuousLinearMap_eq planarPiRotation u x₀ k

/-- Sublinear lower bound $\frac{2}{k + 1} \le \|x^k - T(x^k)\|$ for all $k \in \mathbb{N}$ on the
planar $\pi$-rotation benchmark with $u = (1, 0)^\top$ and $x_0 = (2, 0)^\top$. -/
theorem two_div_le_norm_sub_predeterminedHalpernIter_example (k : ℕ) :
    2 / ((k : ℝ) + 1) ≤
      ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k -
        planarPiRotation
          (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k)‖ := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarPiRotation
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hx0_term :
      (f^[k]) exampleInit - (f^[k + 1]) exampleInit =
        (f^[k]) (exampleInit - planarPiRotation exampleInit) := by
    have hiter :
        ∀ n (v w : EuclideanSpace ℝ (Fin 2)), (f^[n]) (v - w) = (f^[n]) v - (f^[n]) w := by
      intro n
      induction n with
      | zero => intro v w; rfl
      | succ m ih =>
        intro v w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih v w]
        dsimp only [f]
        rw [map_sub]
    rw [Function.iterate_succ_apply f k exampleInit, ← hiter k exampleInit (f exampleInit)]
  have hnorm_a : ‖(f^[k]) (exampleInit - planarPiRotation exampleInit)‖ = 4 := by
    dsimp only [f]
    rw [planarPiRotation_iterate_norm, planarPiRotation_apply, sub_neg_eq_add,
      ← two_smul ℝ exampleInit, norm_smul, Real.norm_ofNat, norm_exampleInit]
    norm_num
  have hnorm_b : ‖exampleAnchor - (f^[k]) exampleAnchor‖ ≤ 2 := by
    calc ‖exampleAnchor - (f^[k]) exampleAnchor‖
        ≤ ‖exampleAnchor‖ + ‖(f^[k]) exampleAnchor‖ := norm_sub_le _ _
      _ = ‖exampleAnchor‖ + ‖exampleAnchor‖ := by
          dsimp only [f]
          rw [planarPiRotation_iterate_norm]
      _ = 2 := by rw [norm_exampleAnchor]; norm_num
  have hrev :
      2 ≤ ‖exampleAnchor - (f^[k]) exampleAnchor + (f^[k]) exampleInit -
          (f^[k + 1]) exampleInit‖ := by
    have hrew :
        exampleAnchor - (f^[k]) exampleAnchor + (f^[k]) exampleInit -
            (f^[k + 1]) exampleInit =
          (f^[k]) (exampleInit - planarPiRotation exampleInit) -
            ((f^[k]) exampleAnchor - exampleAnchor) := by
      rw [← hx0_term]
      abel
    have htri :=
      norm_sub_norm_le ((f^[k]) (exampleInit - planarPiRotation exampleInit))
        ((f^[k]) exampleAnchor - exampleAnchor)
    rw [norm_sub_rev ((f^[k]) exampleAnchor) exampleAnchor, hnorm_a] at htri
    rw [hrew]
    linarith
  rw [predeterminedHalpernIter_sub_planarPiRotation_eq, norm_smul, Real.norm_of_nonneg hpos]
  calc 2 / ((k : ℝ) + 1)
      = (1 / ((k : ℝ) + 1)) * 2 := by ring
    _ ≤ (1 / ((k : ℝ) + 1)) *
          ‖exampleAnchor - (f^[k]) exampleAnchor + (f^[k]) exampleInit -
            (f^[k + 1]) exampleInit‖ :=
        mul_le_mul_of_nonneg_left hrev hpos

/-- Upper bound $\|x^k - T(x^k)\| \le \frac{4}{k + 1}$ for all $k \in \mathbb{N}$ on the planar
$\pi$-rotation benchmark with $u = (1, 0)^\top$ and $x_0 = (2, 0)^\top$. -/
theorem norm_sub_predeterminedHalpernIter_example_le_four_div (k : ℕ) :
    ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k -
        planarPiRotation
          (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k)‖ ≤
      4 / ((k : ℝ) + 1) := by
  have hrate := norm_sub_predeterminedHalpernIter_le lipschitzWith_one_planarPiRotation
    zero_mem_fixedPoints_planarPiRotation exampleAnchor exampleInit k
  rw [norm_exampleAnchor_sub_exampleInit, sub_zero, norm_exampleAnchor] at hrate
  have h4 : (2 / ((k : ℝ) + 1)) * (1 + 1) = 4 / ((k : ℝ) + 1) := by ring
  linarith

/-- Same-order sublinear upper bound $\|x^k - T(x^k)\| \le \frac{6}{k + 1}$ for all
$k \in \mathbb{N}$ on the planar $\pi$-rotation benchmark. -/
theorem norm_sub_predeterminedHalpernIter_example_le_six_div (k : ℕ) :
    ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k -
        planarPiRotation
          (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit k)‖ ≤
      6 / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine (norm_sub_predeterminedHalpernIter_example_le_four_div k).trans ?_
  exact div_le_div_of_nonneg_right (by norm_num) hk1.le

/-- Exact residual evaluation at even steps $2k$ on the planar $\pi$-rotation benchmark, matching
both $\frac{4}{2k + 1}$ and the upper bound
$\frac{2}{2k + 1}(\|u - x_0\| + \|u - 0\|)$ with equality. -/
theorem norm_sub_predeterminedHalpernIter_example_two_mul (k : ℕ) :
    ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k) -
        planarPiRotation
          (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k))‖ =
      4 / (2 * (k : ℝ) + 1) ∧
    ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k) -
        planarPiRotation
          (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k))‖ =
      (2 / (((2 * k : ℕ) : ℝ) + 1)) *
        (‖exampleAnchor - exampleInit‖ +
          ‖exampleAnchor - (0 : EuclideanSpace ℝ (Fin 2))‖) := by
  have hpos : 0 ≤ 1 / (((2 * k : ℕ) : ℝ) + 1) := by positivity
  have h2k1 :
      ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[2 * k + 1])
        exampleInit = -exampleInit := by
    rw [Function.iterate_succ_apply', planarPiRotation_iterate_two_mul, planarPiRotation_apply]
  have heval :
      ‖predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k) -
          planarPiRotation
            (predeterminedHalpernIter planarPiRotation exampleAnchor exampleInit (2 * k))‖ =
        4 / (2 * (k : ℝ) + 1) := by
    rw [predeterminedHalpernIter_sub_planarPiRotation_eq, planarPiRotation_iterate_two_mul,
      planarPiRotation_iterate_two_mul, h2k1, sub_self, zero_add, sub_neg_eq_add,
      ← two_smul ℝ exampleInit, norm_smul, Real.norm_of_nonneg hpos, norm_smul,
      Real.norm_ofNat, norm_exampleInit]
    push_cast
    ring
  refine ⟨heval, ?_⟩
  rw [heval, norm_exampleAnchor_sub_exampleInit, sub_zero, norm_exampleAnchor]
  push_cast
  ring

/-- **Tightness of the predetermined-weight general Halpern rate**: there exist a nonexpansive
operator $T$ on $\mathbb{R}^2$, a fixed point $x^* \in \mathrm{Fix}(T)$, and distinct points
$u \neq x_0$ with $\|u - x_0\| + \|u - x^*\| > 0$ attaining equality
$\|x^{2k} - T(x^{2k})\| = \frac{2}{2k + 1}(\|u - x_0\| + \|u - x^*\|)$ for all $k \in \mathbb{N}$.
-/
theorem exists_predeterminedHalpernIter_rate_tight :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u x₀ xStar : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 1 T ∧ xStar ∈ Function.fixedPoints T ∧
        u ≠ x₀ ∧ 0 < ‖u - x₀‖ + ‖u - xStar‖ ∧
        ∀ k : ℕ,
          ‖predeterminedHalpernIter T u x₀ (2 * k) -
              T (predeterminedHalpernIter T u x₀ (2 * k))‖ =
            (2 / (((2 * k : ℕ) : ℝ) + 1)) * (‖u - x₀‖ + ‖u - xStar‖) := by
  refine ⟨planarPiRotation, exampleAnchor, exampleInit, 0,
    lipschitzWith_one_planarPiRotation, zero_mem_fixedPoints_planarPiRotation,
    exampleAnchor_ne_exampleInit, ?_,
    fun k ↦ (norm_sub_predeterminedHalpernIter_example_two_mul k).2⟩
  rw [norm_exampleAnchor_sub_exampleInit, sub_zero, norm_exampleAnchor]
  norm_num

end PlanarExample

/-! ### Extrapolated-Anchor Halpern Scheme ($u = 2 x_0 - T(x_0)$) -/

section ExtrapolatedVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolated anchor $u = 2 x_0 - T(x_0)$ associated with an operator $T : E \to E$ and initial
guess $x_0 \in E$. -/
def extrapolatedAnchor (T : E → E) (x₀ : E) : E :=
  (2 : ℝ) • x₀ - T x₀

/-- Definitional unfolding of `extrapolatedAnchor`. -/
theorem extrapolatedAnchor_def (T : E → E) :
    extrapolatedAnchor T = fun x₀ ↦ (2 : ℝ) • x₀ - T x₀ :=
  rfl

/-- Pointwise evaluation `extrapolatedAnchor T x₀ = (2 : ℝ) • x₀ - T x₀`. -/
@[simp, grind =]
theorem extrapolatedAnchor_apply (T : E → E) (x₀ : E) :
    extrapolatedAnchor T x₀ = (2 : ℝ) • x₀ - T x₀ :=
  rfl

/-- Anchor-to-initial displacement identity $(2 x_0 - T(x_0)) - x_0 = x_0 - T(x_0)$. -/
theorem extrapolatedAnchor_sub_self (T : E → E) (x₀ : E) :
    extrapolatedAnchor T x₀ - x₀ = x₀ - T x₀ := by
  rw [extrapolatedAnchor_apply, two_smul]
  abel

/-- General Halpern iteration with extrapolated anchor $u = 2 x_0 - T(x_0)$ and anchoring weights
$\lambda_k = \frac{1}{k + 3}$, satisfying $x^0 = x_0$ and
$x^k = \frac{1}{k + 3} u + \frac{k + 2}{k + 3} T(x^{k - 1})$ for all $k \ge 1$. -/
noncomputable def extrapolatedHalpernIter (T : E → E) (x₀ : E) : ℕ → E :=
  generalHalpernIter T (fun k ↦ 1 / ((k : ℝ) + 3)) (extrapolatedAnchor T x₀) x₀

/-- Definitional unfolding of `extrapolatedHalpernIter` via `generalHalpernIter`. -/
theorem extrapolatedHalpernIter_def (T : E → E) (x₀ : E) :
    extrapolatedHalpernIter T x₀ =
      generalHalpernIter T (fun k ↦ 1 / ((k : ℝ) + 3)) (extrapolatedAnchor T x₀) x₀ :=
  rfl

/-- Initial value $x^0 = x_0$ of `extrapolatedHalpernIter`. -/
@[simp, grind =]
theorem extrapolatedHalpernIter_zero (T : E → E) (x₀ : E) :
    extrapolatedHalpernIter T x₀ 0 = x₀ := by
  rw [extrapolatedHalpernIter_def, generalHalpernIter_zero]

/-- One-step recursion of `extrapolatedHalpernIter` at $k + 1$. -/
@[simp, grind =]
theorem extrapolatedHalpernIter_succ (T : E → E) (x₀ : E) (k : ℕ) :
    extrapolatedHalpernIter T x₀ (k + 1) =
      (1 / ((k : ℝ) + 4)) • extrapolatedAnchor T x₀ +
        (((k : ℝ) + 3) / ((k : ℝ) + 4)) • T (extrapolatedHalpernIter T x₀ k) := by
  have hk4 : ((k : ℝ) + 4) ≠ 0 := by positivity
  rw [extrapolatedHalpernIter_def, generalHalpernIter_succ, ← extrapolatedHalpernIter_def]
  have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 3) = 1 / ((k : ℝ) + 4) := by push_cast; ring
  have h2 : 1 - 1 / ((k : ℝ) + 4) = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
    field_simp [hk4]
    ring
  rw [h1, h2]

/-- Positive-index recursion formula $x^k = \frac{1}{k + 3} u + \frac{k + 2}{k + 3} T(x^{k - 1})$
for all $k \ge 1$, where $u = 2 x_0 - T(x_0)$. -/
theorem extrapolatedHalpernIter_apply_of_pos (T : E → E) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    extrapolatedHalpernIter T x₀ k =
      (1 / ((k : ℝ) + 3)) • extrapolatedAnchor T x₀ +
        (((k : ℝ) + 2) / ((k : ℝ) + 3)) • T (extrapolatedHalpernIter T x₀ (k - 1)) := by
  have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  rw [extrapolatedHalpernIter_def, generalHalpernIter_apply_of_pos T _ _ x₀ hk,
    ← extrapolatedHalpernIter_def]
  have h2 : 1 - 1 / ((k : ℝ) + 3) = ((k : ℝ) + 2) / ((k : ℝ) + 3) := by
    field_simp [hk3]
    ring
  rw [h2]

end ExtrapolatedVectorSpace

section ExtrapolatedNormed

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Closed-form iterate expansion of `extrapolatedHalpernIter` for a continuous linear operator
$L : H \to H$:
$x^k = \frac{1}{k + 3}\left(\sum_{j=0}^{k-1} L^j(u) + 3 L^k(x_0)\right)$ for all
$k \in \mathbb{N}$, where $u = 2 x_0 - L(x_0)$. -/
theorem extrapolatedHalpernIter_continuousLinearMap_eq (L : H →L[ℝ] H) (x₀ : H) (k : ℕ) :
    extrapolatedHalpernIter L x₀ k =
      (1 / ((k : ℝ) + 3)) •
        ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) (extrapolatedAnchor L x₀)) +
          (3 : ℝ) • ((L : H → H)^[k]) x₀) := by
  let u := extrapolatedAnchor L x₀
  induction k with
  | zero =>
    rw [extrapolatedHalpernIter_zero, Finset.range_zero, Finset.sum_empty, zero_add,
      Function.iterate_zero_apply, smul_smul]
    norm_num
  | succ m ih =>
    have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
    have hm4 : ((m : ℝ) + 4) ≠ 0 := by positivity
    have hmul : (((m : ℝ) + 3) / ((m : ℝ) + 4)) * (1 / ((m : ℝ) + 3)) = 1 / ((m : ℝ) + 4) := by
      field_simp [hm3, hm4]
    have hLsum :
        L (∑ j ∈ Finset.range m, ((L : H → H)^[j]) u) =
          ∑ j ∈ Finset.range m, ((L : H → H)^[j + 1]) u := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' (L : H → H) j u).symm
    have hLx0 : L (((L : H → H)^[m]) x₀) = ((L : H → H)^[m + 1]) x₀ :=
      (Function.iterate_succ_apply' (L : H → H) m x₀).symm
    have hrange :
        u + ∑ j ∈ Finset.range m, ((L : H → H)^[j + 1]) u =
          ∑ j ∈ Finset.range (m + 1), ((L : H → H)^[j]) u := by
      rw [Finset.sum_range_succ' (fun j ↦ ((L : H → H)^[j]) u) m, Function.iterate_zero_apply,
        add_comm]
    change extrapolatedHalpernIter L x₀ (m + 1) =
      (1 / (((m + 1 : ℕ) : ℝ) + 3)) •
        ((∑ j ∈ Finset.range (m + 1), ((L : H → H)^[j]) u) + (3 : ℝ) • ((L : H → H)^[m + 1]) x₀)
    rw [extrapolatedHalpernIter_succ, ih, map_smul, map_add, map_smul, hLsum, hLx0, smul_smul,
      hmul]
    change (1 / ((m : ℝ) + 4)) • u +
        (1 / ((m : ℝ) + 4)) •
          ((∑ j ∈ Finset.range m, ((L : H → H)^[j + 1]) u) +
            (3 : ℝ) • ((L : H → H)^[m + 1]) x₀) = _
    rw [← smul_add, ← add_assoc, hrange]
    have hcast : ((m : ℝ) + 4) = ((m + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    rw [hcast]

/-- Closed-form fixed-point residual formula for `extrapolatedHalpernIter` under a continuous
linear operator $L$:
$x^k - L(x^k) = \frac{1}{k + 3}\left(u - L^k(u) + 3(L^k(x_0) - L^{k+1}(x_0))\right)$ for all
$k \in \mathbb{N}$. -/
theorem extrapolatedHalpernIter_sub_continuousLinearMap_eq (L : H →L[ℝ] H) (x₀ : H) (k : ℕ) :
    extrapolatedHalpernIter L x₀ k - L (extrapolatedHalpernIter L x₀ k) =
      (1 / ((k : ℝ) + 3)) •
        (extrapolatedAnchor L x₀ - ((L : H → H)^[k]) (extrapolatedAnchor L x₀) +
          (3 : ℝ) • (((L : H → H)^[k]) x₀ - ((L : H → H)^[k + 1]) x₀)) := by
  let u := extrapolatedAnchor L x₀
  have hLsum :
      L (∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) =
        ∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' (L : H → H) j u).symm
  have hLx0 : L (((L : H → H)^[k]) x₀) = ((L : H → H)^[k + 1]) x₀ :=
    (Function.iterate_succ_apply' (L : H → H) k x₀).symm
  rw [extrapolatedHalpernIter_continuousLinearMap_eq, map_smul, map_add, map_smul, hLsum, hLx0,
    ← smul_sub]
  congr 1
  have htel := sum_range_iterate_sub (L : H → H) u k
  change ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) + (3 : ℝ) • ((L : H → H)^[k]) x₀) -
      ((∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u) + (3 : ℝ) • ((L : H → H)^[k + 1]) x₀) =
    u - ((L : H → H)^[k]) u + (3 : ℝ) • (((L : H → H)^[k]) x₀ - ((L : H → H)^[k + 1]) x₀)
  rw [smul_sub]
  calc ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) + (3 : ℝ) • ((L : H → H)^[k]) x₀) -
          ((∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u) + (3 : ℝ) • ((L : H → H)^[k + 1]) x₀)
      = ((∑ j ∈ Finset.range k, ((L : H → H)^[j]) u) -
          (∑ j ∈ Finset.range k, ((L : H → H)^[j + 1]) u)) +
          ((3 : ℝ) • ((L : H → H)^[k]) x₀ - (3 : ℝ) • ((L : H → H)^[k + 1]) x₀) := by abel
    _ = u - ((L : H → H)^[k]) u +
          ((3 : ℝ) • ((L : H → H)^[k]) x₀ - (3 : ℝ) • ((L : H → H)^[k + 1]) x₀) := by rw [htel]

end ExtrapolatedNormed

section ExtrapolatedHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Key inductive inner-product inequality for `extrapolatedHalpernIter` ($u = 2 x_0 - T(x_0)$):
for any nonexpansive mapping $T : H \to H$ and all $k \in \mathbb{N}$,
$$\|x^k - T(x^k)\|^2 + \frac{2}{k + 2}\langle x^k - u, x^k - T(x^k) \rangle \le 0.$$ -/
theorem extrapolatedHalpernIter_inner_nonpos {T : H → H} (hT : LipschitzWith 1 T)
    (x₀ : H) (k : ℕ) :
    ‖extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)‖ ^ 2 +
      (2 / ((k : ℝ) + 2)) *
        ⟪extrapolatedHalpernIter T x₀ k - extrapolatedAnchor T x₀,
          extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)⟫_ℝ ≤ 0 := by
  induction k with
  | zero =>
    rw [extrapolatedHalpernIter_zero]
    have hsub : x₀ - extrapolatedAnchor T x₀ = -(x₀ - T x₀) := by
      rw [extrapolatedAnchor_apply, two_smul]
      abel
    rw [hsub, inner_neg_left, real_inner_self_eq_norm_sq]
    norm_num
  | succ m ih =>
    let u := extrapolatedAnchor T x₀
    let x := extrapolatedHalpernIter T x₀ m
    let x' := extrapolatedHalpernIter T x₀ (m + 1)
    let c : ℝ := (m : ℝ) + 3
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hc : 0 < c := by positivity
    have hc1 : 0 < c + 1 := by positivity
    have hc1_eq : c + 1 = (m : ℝ) + 4 := by dsimp only [c]; ring
    have hc_sub_eq : c - 1 = (m : ℝ) + 2 := by dsimp only [c]; ring
    have hx' : x' = (1 / (c + 1)) • u + (c / (c + 1)) • T x := by
      dsimp only [x', x, u]
      rw [extrapolatedHalpernIter_succ, ← hc1_eq]
    have hcoeff1 : c / (c + 1) = 1 - 1 / (c + 1) := by field_simp [hc1.ne']; ring
    have hcoeff2 : 1 / (c + 1) = 1 - c / (c + 1) := by field_simp [hc1.ne']; ring
    have hstep : x' - x = (1 / (c + 1)) • (u - T x) + (T x - x) := by
      rw [hx', hcoeff1]
      module
    have hx'_u : x' - u = (c / (c + 1)) • (T x - u) := by
      rw [hx', hcoeff2]
      module
    have hscale_u : (1 / c) • (x' - u) = (1 / (c + 1)) • (T x - u) := by
      rw [hx'_u, smul_smul,
        show (1 / c) * (c / (c + 1)) = 1 / (c + 1) by field_simp [hc.ne', hc1.ne']]
    have hTx_x' : T x - x' = (1 / c) • (x' - u) := by
      rw [hscale_u, hx', hcoeff2]
      module
    have hTx_step : T x - T x' = (1 / c) • (x' - u) + (x' - T x') := by
      calc T x - T x' = (T x - x') + (x' - T x') := by abel
        _ = (1 / c) • (x' - u) + (x' - T x') := by rw [hTx_x']
    have hnorm_cancel : (1 / c) ^ 2 * ‖x' - u‖ ^ 2 = (1 / (c + 1)) ^ 2 * ‖u - T x‖ ^ 2 := by
      have hcongr := congrArg (fun v ↦ ‖v‖ ^ 2) hscale_u
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / c),
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (c + 1)), mul_pow, mul_pow,
        norm_sub_rev (T x) u] at hcongr
      exact hcongr
    have hinner_split :
        ⟪u - T x, T x - x⟫_ℝ = ⟪x - u, x - T x⟫_ℝ - ‖x - T x‖ ^ 2 := by
      have huTx : u - T x = (x - T x) - (x - u) := by abel
      have hTxx : T x - x = -(x - T x) := by abel
      rw [huTx, hTxx, inner_sub_left, inner_neg_right, inner_neg_right,
        real_inner_self_eq_norm_sq]
      ring
    have hx'_x_sq :
        ‖x' - x‖ ^ 2 =
          (1 / (c + 1)) ^ 2 * ‖u - T x‖ ^ 2 +
            ((c - 1) / (c + 1)) * ‖x - T x‖ ^ 2 +
            (2 / (c + 1)) * ⟪x - u, x - T x⟫_ℝ := by
      rw [hstep, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (c + 1)), mul_pow,
        real_inner_smul_left, hinner_split, norm_sub_rev (T x) x]
      field_simp [hc1.ne']
      ring
    have hTx_sq :
        ‖T x - T x'‖ ^ 2 =
          (1 / c) ^ 2 * ‖x' - u‖ ^ 2 +
            (2 / c) * ⟪x' - u, x' - T x'⟫_ℝ +
            ‖x' - T x'‖ ^ 2 := by
      rw [hTx_step, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / c),
        mul_pow, real_inner_smul_left]
      ring
    have hlip_sq : ‖T x - T x'‖ ^ 2 ≤ ‖x' - x‖ ^ 2 := by
      have hlip : ‖T x - T x'‖ ≤ ‖x' - x‖ := by
        rw [norm_sub_rev x' x, ← dist_eq_norm, ← dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul x x'
      exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hrec :
        ‖x' - T x'‖ ^ 2 + (2 / c) * ⟪x' - u, x' - T x'⟫_ℝ ≤
          ((c - 1) / (c + 1)) * ‖x - T x‖ ^ 2 + (2 / (c + 1)) * ⟪x - u, x - T x⟫_ℝ := by
      linarith [hlip_sq, hTx_sq, hx'_x_sq, hnorm_cancel]
    have hscaled_ih :
        ((c - 1) / (c + 1)) * ‖x - T x‖ ^ 2 + (2 / (c + 1)) * ⟪x - u, x - T x⟫_ℝ ≤ 0 := by
      have hfac :
          ((c - 1) / (c + 1)) * ‖x - T x‖ ^ 2 + (2 / (c + 1)) * ⟪x - u, x - T x⟫_ℝ =
            ((c - 1) / (c + 1)) *
              (‖x - T x‖ ^ 2 + (2 / ((m : ℝ) + 2)) * ⟪x - u, x - T x⟫_ℝ) := by
        rw [← hc_sub_eq]
        have hne : c - 1 ≠ 0 := by rw [hc_sub_eq]; exact hm2.ne'
        field_simp [hc1.ne', hne]
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (by rw [hc_sub_eq]; exact hm2.le) hc1.le) ih
    have hcast : (((m + 1 : ℕ) : ℝ) + 2) = c := by dsimp only [c]; push_cast; ring
    change ‖x' - T x'‖ ^ 2 + (2 / (((m + 1 : ℕ) : ℝ) + 2)) * ⟪x' - u, x' - T x'⟫_ℝ ≤ 0
    rw [hcast]
    exact hrec.trans hscaled_ih

/-- Anchor-distance residual bound $\|x^k - T(x^k)\| \le \frac{2}{k + 2} \|x^k - u\|$ for
`extrapolatedHalpernIter` ($u = 2 x_0 - T(x_0)$) under `LipschitzWith 1 T`. -/
theorem norm_sub_extrapolatedHalpernIter_le_anchor {T : H → H} (hT : LipschitzWith 1 T)
    (x₀ : H) (k : ℕ) :
    ‖extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)‖ ≤
      (2 / ((k : ℝ) + 2)) * ‖extrapolatedHalpernIter T x₀ k - extrapolatedAnchor T x₀‖ := by
  let d := extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)
  let w := extrapolatedHalpernIter T x₀ k - extrapolatedAnchor T x₀
  have hpos : (0 : ℝ) < 2 / ((k : ℝ) + 2) := by positivity
  have hin := extrapolatedHalpernIter_inner_nonpos hT x₀ k
  change ‖d‖ ^ 2 + (2 / ((k : ℝ) + 2)) * ⟪w, d⟫_ℝ ≤ 0 at hin
  have hcs : -⟪w, d⟫_ℝ ≤ ‖w‖ * ‖d‖ := by
    rw [← inner_neg_left, ← norm_neg w]
    exact real_inner_le_norm (-w) d
  have hquad : ‖d‖ ^ 2 ≤ ((2 / ((k : ℝ) + 2)) * ‖w‖) * ‖d‖ := by
    have hmul := mul_le_mul_of_nonneg_left hcs hpos.le
    linarith
  by_cases hd : ‖d‖ = 0
  · change ‖d‖ ≤ (2 / ((k : ℝ) + 2)) * ‖w‖
    rw [hd]
    exact mul_nonneg hpos.le (norm_nonneg w)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
    exact le_of_mul_le_mul_right (by linarith [hquad]) hd_pos

/-- **Convergence rate of the extrapolated-anchor Halpern iteration**: if $T : H \to H$ is
nonexpansive (`LipschitzWith 1 T`) and $x^* \in \mathrm{Fix}(T)$, then for all $x_0 \in H$ and
$k \in \mathbb{N}$, with $u = 2 x_0 - T(x_0)$,
$$\|x^k - T(x^k)\| \le \frac{2}{k + 3} \|u - x^*\|.$$ -/
theorem norm_sub_extrapolatedHalpernIter_le {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (x₀ : H) (k : ℕ) :
    ‖extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)‖ ≤
      (2 / ((k : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ := by
  let u := extrapolatedAnchor T x₀
  let xk := extrapolatedHalpernIter T x₀ k
  let a := xk - T xk
  let b := xk - u
  let c := T xk - xStar
  let φ : ℝ := (k : ℝ) + 2
  have hφ_gt : -1 < φ := by dsimp only [φ]; linarith
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hφ1_eq : φ + 1 = (k : ℝ) + 3 := by dsimp only [φ]; ring
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hac : a + c = xk - xStar := by dsimp only [a, c]; abel
  have hacb : a + c - b = u - xStar := by dsimp only [a, b, c]; abel
  have hid := quad_inner_completion_identity a b c hφ_gt
  rw [hacb, hac, hφ1_eq] at hid
  have hin : φ * ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ ≤ 0 := by
    have h0 := mul_nonpos_of_nonneg_of_nonpos hφ_pos.le
      (extrapolatedHalpernIter_inner_nonpos hT x₀ k)
    change φ * (‖a‖ ^ 2 + (2 / φ) * ⟪b, a⟫_ℝ) ≤ 0 at h0
    have hexp : φ * (‖a‖ ^ 2 + (2 / φ) * ⟪b, a⟫_ℝ) = φ * ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ := by
      rw [real_inner_comm a b]
      field_simp [hφ_pos.ne']
    linarith
  have hfix_sq : ‖c‖ ^ 2 - ‖xk - xStar‖ ^ 2 ≤ 0 := by
    have hlip : ‖c‖ ≤ ‖xk - xStar‖ := by
      dsimp only [c]
      nth_rw 1 [← hxStar.eq]
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul xk xStar
    linarith [pow_le_pow_left₀ (norm_nonneg c) hlip 2]
  have hrem_nonneg : 0 ≤ (2 / ((k : ℝ) + 3)) * ‖u - xStar - (((k : ℝ) + 3) / 2) • a‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hmain : (((k : ℝ) + 3) / 2) * ‖a‖ ^ 2 ≤ (2 / ((k : ℝ) + 3)) * ‖u - xStar‖ ^ 2 := by
    linarith [hid, hin, hfix_sq, hrem_nonneg]
  have hsq : ‖a‖ ^ 2 ≤ ((2 / ((k : ℝ) + 3)) * ‖u - xStar‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 / ((k : ℝ) + 3))
    have hlhs : (2 / ((k : ℝ) + 3)) * ((((k : ℝ) + 3) / 2) * ‖a‖ ^ 2) = ‖a‖ ^ 2 := by
      field_simp [hk3.ne']
    have hrhs :
        (2 / ((k : ℝ) + 3)) * ((2 / ((k : ℝ) + 3)) * ‖u - xStar‖ ^ 2) =
          ((2 / ((k : ℝ) + 3)) * ‖u - xStar‖) ^ 2 := by ring
    linarith
  have hrhs_nonneg : 0 ≤ (2 / ((k : ℝ) + 3)) * ‖u - xStar‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  change ‖a‖ ≤ (2 / ((k : ℝ) + 3)) * ‖u - xStar‖
  nlinarith [norm_nonneg a, hrhs_nonneg]

/-- Infimal-distance form of the extrapolated-anchor Halpern residual rate when $\mathrm{Fix}(T)$
is nonempty:
$$\|x^k - T(x^k)\| \le \frac{2}{k + 3} \mathrm{dist}(2 x_0 - T(x_0), \mathrm{Fix}(T)).$$ -/
theorem norm_sub_extrapolatedHalpernIter_le_infDist {T : H → H} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (x₀ : H) (k : ℕ) :
    ‖extrapolatedHalpernIter T x₀ k - T (extrapolatedHalpernIter T x₀ k)‖ ≤
      (2 / ((k : ℝ) + 3)) *
        Metric.infDist (extrapolatedAnchor T x₀) (Function.fixedPoints T) := by
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hpos : (0 : ℝ) < 2 / ((k : ℝ) + 3) := by positivity
  rw [← div_le_iff₀' hpos]
  refine (Metric.le_infDist hFix).mpr fun xStar hxStar ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hpos]
  exact norm_sub_extrapolatedHalpernIter_le hT hxStar x₀ k

/-- Residual bound when applying `predeterminedHalpernIter` ($1 / (k + 1)$ weights) with the
extrapolated anchor $u = 2 x_0 - T(x_0)$:
$$\|x^k - T(x^k)\| \le \frac{2}{k + 1}\left(\|x_0 - T(x_0)\| + \|u - x^*\|\right).$$ -/
theorem norm_sub_predeterminedHalpernIter_extrapolatedAnchor_le {T : H → H}
    (hT : LipschitzWith 1 T) {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T)
    (x₀ : H) (k : ℕ) :
    ‖predeterminedHalpernIter T (extrapolatedAnchor T x₀) x₀ k -
        T (predeterminedHalpernIter T (extrapolatedAnchor T x₀) x₀ k)‖ ≤
      (2 / ((k : ℝ) + 1)) * (‖x₀ - T x₀‖ + ‖extrapolatedAnchor T x₀ - xStar‖) := by
  have hrate := norm_sub_predeterminedHalpernIter_le hT hxStar (extrapolatedAnchor T x₀) x₀ k
  rwa [extrapolatedAnchor_sub_self] at hrate

end ExtrapolatedHilbert

/-! ### Rate Comparison and Planar Tightness for Extrapolated Anchor -/

section ExtrapolatedComparison

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Strict improvement of the $1 / (k + 3)$ extrapolated-anchor rate bound over the $1 / (k + 1)$
bound whenever $x_0 \notin \mathrm{Fix}(T)$ or $2 x_0 - T(x_0) \neq x^*$. -/
theorem extrapolated_bound_lt_predetermined_bound {T : H → H} {x₀ xStar : H}
    (hne : x₀ ∉ Function.fixedPoints T ∨ extrapolatedAnchor T x₀ ≠ xStar) (k : ℕ) :
    (2 / ((k : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ <
      (2 / ((k : ℝ) + 1)) * (‖x₀ - T x₀‖ + ‖extrapolatedAnchor T x₀ - xStar‖) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hdiv_lt : 2 / ((k : ℝ) + 3) < 2 / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_left two_pos hk1 (by linarith)
  rcases hne with hx0 | hu
  · have hx0_sub : x₀ - T x₀ ≠ 0 := fun h0 ↦ hx0 (sub_eq_zero.mp h0).symm
    have hnorm_pos : 0 < ‖x₀ - T x₀‖ := norm_pos_iff.mpr hx0_sub
    have hle :
        (2 / ((k : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ ≤
          (2 / ((k : ℝ) + 1)) * ‖extrapolatedAnchor T x₀ - xStar‖ :=
      mul_le_mul_of_nonneg_right hdiv_lt.le (norm_nonneg _)
    have hlt :
        (2 / ((k : ℝ) + 1)) * ‖extrapolatedAnchor T x₀ - xStar‖ <
          (2 / ((k : ℝ) + 1)) * (‖x₀ - T x₀‖ + ‖extrapolatedAnchor T x₀ - xStar‖) := by
      have hpos_term : 0 < (2 / ((k : ℝ) + 1)) * ‖x₀ - T x₀‖ :=
        mul_pos (div_pos two_pos hk1) hnorm_pos
      linarith
    exact hle.trans_lt hlt
  · have hu_pos : 0 < ‖extrapolatedAnchor T x₀ - xStar‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    have hlt :
        (2 / ((k : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ <
          (2 / ((k : ℝ) + 1)) * ‖extrapolatedAnchor T x₀ - xStar‖ :=
      mul_lt_mul_of_pos_right hdiv_lt hu_pos
    have hle :
        (2 / ((k : ℝ) + 1)) * ‖extrapolatedAnchor T x₀ - xStar‖ ≤
          (2 / ((k : ℝ) + 1)) * (‖x₀ - T x₀‖ + ‖extrapolatedAnchor T x₀ - xStar‖) := by
      have hnonneg : 0 ≤ (2 / ((k : ℝ) + 1)) * ‖x₀ - T x₀‖ :=
        mul_nonneg (div_nonneg zero_le_two hk1.le) (norm_nonneg _)
      linarith
    exact hlt.trans_le hle

/-- Necessary and sufficient condition for strict inequality between the extrapolated-anchor
$1 / (k + 3)$ rate bound and the $1 / (k + 1)$ rate bound. -/
theorem extrapolated_bound_lt_predetermined_bound_iff {T : H → H} (x₀ xStar : H) (k : ℕ) :
    (2 / ((k : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ <
      (2 / ((k : ℝ) + 1)) * (‖x₀ - T x₀‖ + ‖extrapolatedAnchor T x₀ - xStar‖) ↔
    x₀ ∉ Function.fixedPoints T ∨ extrapolatedAnchor T x₀ ≠ xStar := by
  refine ⟨fun hlt ↦ ?_, fun hne ↦ extrapolated_bound_lt_predetermined_bound hne k⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hx0, hu⟩ := hnot
  have hx0' : T x₀ = x₀ := hx0
  rw [hu, sub_self, norm_zero, mul_zero, hx0', sub_self, norm_zero, add_zero, mul_zero] at hlt
  exact lt_irrefl 0 hlt

end ExtrapolatedComparison

section ExtrapolatedTightness

/-- On `planarPiRotation`, the extrapolated anchor satisfies $2 x_0 - (-x_0) = 3 x_0$. -/
theorem extrapolatedAnchor_planarPiRotation (x₀ : EuclideanSpace ℝ (Fin 2)) :
    extrapolatedAnchor planarPiRotation x₀ = (3 : ℝ) • x₀ := by
  rw [extrapolatedAnchor_apply, planarPiRotation_apply, sub_neg_eq_add]
  module

/-- Closed-form iterate sum for `extrapolatedHalpernIter` applied to `planarPiRotation`. -/
theorem extrapolatedHalpernIter_planarPiRotation_eq (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    extrapolatedHalpernIter planarPiRotation x₀ k =
      (1 / ((k : ℝ) + 3)) •
        ((∑ j ∈ Finset.range k,
            ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[j])
              (extrapolatedAnchor planarPiRotation x₀)) +
          (3 : ℝ) •
            ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) x₀) :=
  extrapolatedHalpernIter_continuousLinearMap_eq planarPiRotation x₀ k

/-- Closed-form fixed-point residual formula for `extrapolatedHalpernIter` applied to
`planarPiRotation`. -/
theorem extrapolatedHalpernIter_sub_planarPiRotation_eq (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    extrapolatedHalpernIter planarPiRotation x₀ k -
        planarPiRotation (extrapolatedHalpernIter planarPiRotation x₀ k) =
      (1 / ((k : ℝ) + 3)) •
        (extrapolatedAnchor planarPiRotation x₀ -
          ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k])
            (extrapolatedAnchor planarPiRotation x₀) +
          (3 : ℝ) •
            (((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k]) x₀ -
              ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k + 1])
                x₀)) :=
  extrapolatedHalpernIter_sub_continuousLinearMap_eq planarPiRotation x₀ k

/-- Exact residual evaluation at even steps $2k$ for `extrapolatedHalpernIter` on
`planarPiRotation` from any initial guess $x_0 \in \mathbb{R}^2$:
$$\|x^{2k} - T(x^{2k})\| = \frac{6}{2k + 3} \|x_0\| = \frac{2}{2k + 3} \|u - 0\|.$$ -/
theorem norm_sub_extrapolatedHalpernIter_planarPiRotation_two_mul
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖extrapolatedHalpernIter planarPiRotation x₀ (2 * k) -
        planarPiRotation (extrapolatedHalpernIter planarPiRotation x₀ (2 * k))‖ =
      (6 / (2 * (k : ℝ) + 3)) * ‖x₀‖ ∧
    ‖extrapolatedHalpernIter planarPiRotation x₀ (2 * k) -
        planarPiRotation (extrapolatedHalpernIter planarPiRotation x₀ (2 * k))‖ =
      (2 / (((2 * k : ℕ) : ℝ) + 3)) *
        ‖extrapolatedAnchor planarPiRotation x₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ := by
  have hpos : 0 ≤ 1 / (((2 * k : ℕ) : ℝ) + 3) := by positivity
  have h2k1 :
      ((planarPiRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[2 * k + 1]) x₀ =
        -x₀ := by
    rw [Function.iterate_succ_apply', planarPiRotation_iterate_two_mul, planarPiRotation_apply]
  have heval :
      ‖extrapolatedHalpernIter planarPiRotation x₀ (2 * k) -
          planarPiRotation (extrapolatedHalpernIter planarPiRotation x₀ (2 * k))‖ =
        (6 / (2 * (k : ℝ) + 3)) * ‖x₀‖ := by
    rw [extrapolatedHalpernIter_sub_planarPiRotation_eq, planarPiRotation_iterate_two_mul,
      planarPiRotation_iterate_two_mul, h2k1, sub_self, zero_add, sub_neg_eq_add,
      ← two_smul ℝ x₀, norm_smul, Real.norm_of_nonneg hpos, smul_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 * 2)]
    push_cast
    ring
  refine ⟨heval, ?_⟩
  rw [heval, sub_zero, extrapolatedAnchor_planarPiRotation, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  ring

/-- Nondegeneracy of the extrapolated anchor distance $\|u - 0\| > 0$ on `planarPiRotation`
whenever $x_0 \neq 0$. -/
theorem norm_extrapolatedAnchor_planarPiRotation_sub_zero_pos
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    0 < ‖extrapolatedAnchor planarPiRotation x₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [sub_zero, extrapolatedAnchor_planarPiRotation, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr hx₀)

/-- **Tightness of the extrapolated-anchor Halpern rate**: on $\mathbb{R}^2$, `planarPiRotation`
has unique fixed point $x^* = 0$ and for every nonzero initial guess $x_0 \neq 0$,
$\|u - x^*\| > 0$ and $\|x^{2k} - T(x^{2k})\| = \frac{2}{2k + 3} \|u - x^*\|$ for all
$k \in \mathbb{N}$. -/
theorem exists_extrapolatedHalpernIter_rate_tight :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 1 T ∧ xStar ∈ Function.fixedPoints T ∧
        (∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
          0 < ‖extrapolatedAnchor T x₀ - xStar‖ ∧
            ∀ k : ℕ,
              ‖extrapolatedHalpernIter T x₀ (2 * k) -
                  T (extrapolatedHalpernIter T x₀ (2 * k))‖ =
                (2 / (((2 * k : ℕ) : ℝ) + 3)) * ‖extrapolatedAnchor T x₀ - xStar‖ := by
  refine ⟨planarPiRotation, 0, lipschitzWith_one_planarPiRotation,
    zero_mem_fixedPoints_planarPiRotation,
    ⟨exampleAnchor, fun h ↦ by linarith [norm_exampleAnchor, norm_eq_zero.mpr h]⟩,
    fun x₀ hx₀ ↦ ⟨norm_extrapolatedAnchor_planarPiRotation_sub_zero_pos hx₀,
      fun k ↦ (norm_sub_extrapolatedHalpernIter_planarPiRotation_two_mul x₀ k).2⟩⟩

end ExtrapolatedTightness

end Papers.arxiv_2606_05630
