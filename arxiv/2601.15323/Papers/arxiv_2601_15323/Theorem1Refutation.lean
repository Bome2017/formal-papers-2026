module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.Counterexamples
public import Papers.arxiv_2601_15323.ScalarCounterexamples
public import Papers.arxiv_2601_15323.ScalarOrderSixStages

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Literal Refutations and Non-Vacuity Witnesses for Section 3, Theorem 1

Formalizes the literal refutations of the two false claims in Section 3, Theorem 1
(`ARTICULO_YORMAN__CARLOSARXIV.tex:166-171` and `345-350`,
`arXiv:2601.15323v1`) retaining all standing and local smoothness, root, and Jacobian
invertibility hypotheses on a ball around `α`:

* `counterexample2DMap_fderiv_isUnit_ball`: invertibility of `fderiv ℝ counterexample2DMap x` on
  `Metric.ball 0 (1 / 4)`.
* `not_local_orderSix_counterexample2D`: for every `δ > 0`, `counterexample2DMap` admits initial
  points in `Metric.ball 0 δ` whose iterates converge to `0` without order `6`.
* `refutation_theorem1_multivariate_orderSix`: formal refutation of unconditioned multivariate
  order-6 convergence in Section 3, Theorem 1.
* `theorem1_hypotheses_nonvacuous`: standing-hypothesis non-vacuity witness for Theorem 1.
* `not_local_paperStated_counterexample1DCubic` and `refutation_theorem1_scalar_errorEquation`:
  formal refutation of the stated 6th-order error-equation formula in Section 3, Theorem 1.
-/

@[expose] public section

open scoped Topology
open Filter Set

namespace Papers.arxiv_2601_15323

noncomputable section

private lemma mat2CLM_isUnit_of_det_ne_zero {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    IsUnit (mat2CLM a b c d) := by
  let invM := mat2CLM (d / (a * d - b * c)) (-b / (a * d - b * c))
    (-c / (a * d - b * c)) (a / (a * d - b * c))
  have h1 : (mat2CLM a b c d).comp invM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [mat2CLM_comp, ← mat2CLM_id]
    congr 1
    · rw [show a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) =
        (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]
    · rw [show a * (-b / (a * d - b * c)) + b * (a / (a * d - b * c)) = 0 by ring]
    · rw [show c * (d / (a * d - b * c)) + d * (-c / (a * d - b * c)) = 0 by ring]
    · rw [show c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c)) =
        (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]
  have h2 : invM.comp (mat2CLM a b c d) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [mat2CLM_comp, ← mat2CLM_id]
    congr 1
    · rw [show d / (a * d - b * c) * a + -b / (a * d - b * c) * c =
        (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]
    · rw [show d / (a * d - b * c) * b + -b / (a * d - b * c) * d = 0 by ring]
    · rw [show -c / (a * d - b * c) * a + a / (a * d - b * c) * c = 0 by ring]
    · rw [show -c / (a * d - b * c) * b + a / (a * d - b * c) * d =
        (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]
  exact isUnit_iff_isInvertible.mpr (.of_inverse h1 h2)

/-- On the open ball `Metric.ball 0 (1 / 4)`, `fderiv ℝ counterexample2DMap x` is everywhere
invertible (`IsUnit`). -/
theorem counterexample2DMap_fderiv_isUnit_ball :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      IsUnit (fderiv ℝ counterexample2DMap x) := by
  intro x hx
  rw [counterexample2DMap_fderiv]
  refine mat2CLM_isUnit_of_det_ne_zero ?_
  have hx_norm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h0 : |x 0| < 1 / 4 := (abs_coord_le_norm2 x 0).trans_lt hx_norm
  have h1 : |x 1| < 1 / 4 := (abs_coord_le_norm2 x 1).trans_lt hx_norm
  have h1_lo : -(1 / 4 : ℝ) < x 1 := (abs_lt.mp h1).1
  have h0_sq : (x 0) ^ 2 < 1 / 16 := by
    have : |x 0| ^ 2 < (1 / 4 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h0 (abs_nonneg _) (by norm_num)
    rw [sq_abs] at this; linarith
  linarith

/-- For every radius `δ > 0`, there exists an initial point `x₀ ∈ Metric.ball 0 δ` for which
`threePointIter counterexample2DMap x₀` converges to `0` yet does not converge of order `6`. -/
theorem not_local_orderSix_counterexample2D :
    ¬ (∃ δ > 0, ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
      ConvergesOfOrder (threePointIter counterexample2DMap x₀) 0 6) := by
  rintro ⟨δ, hδ, hord⟩
  obtain ⟨x₀, hlim, hnot6⟩ := exists_not_convergesOfOrder_six_counterexample2D
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hδ))
  have hshift : ∀ k : ℕ,
      threePointIter counterexample2DMap (threePointIter counterexample2DMap x₀ m) k =
        threePointIter counterexample2DMap x₀ (k + m) := by
    intro k
    simp only [threePointIter_def, fixedPointIter_def, ← Function.iterate_add_apply, Nat.add_comm]
  obtain ⟨_, M, hM, k₀, hk₀⟩ := hord (threePointIter counterexample2DMap x₀ m) (hm m le_rfl)
  apply hnot6
  refine ⟨hlim, M, hM, k₀ + m, fun j hj ↦ ?_⟩
  have hk := hk₀ (j - m) (by omega)
  have hj_eq : j - m + m = j := Nat.sub_add_cancel (by omega)
  have hj1_eq : j - m + 1 + m = j + 1 := by omega
  simpa only [hshift, hj_eq, hj1_eq] using hk

/-- Formal refutation of the unconditioned multivariate order-6 convergence claim in Section 3,
Theorem 1 (`ARTICULO_YORMAN__CARLOSARXIV.tex:166-171`,
`arXiv:2601.15323v1`) under all standing and local smoothness, root, and Jacobian invertibility
hypotheses on a ball around `α`. -/
theorem refutation_theorem1_multivariate_orderSix :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen D → ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ⊤ F → ∀ (α : EuclideanSpace ℝ (Fin n)), α ∈ D →
      F α = 0 → ∀ (r : ℝ), 0 < r → Metric.ball α r ⊆ D →
      ContinuousOn (fderiv ℝ F) (Metric.ball α r) →
      (∀ x ∈ Metric.ball α r, IsUnit (fderiv ℝ F x)) →
      ∃ δ > 0, δ ≤ r ∧
        ∀ x₀ ∈ Metric.ball α δ, ConvergesOfOrder (threePointIter F x₀) α 6) := by
  intro hthm
  obtain ⟨δ, hδ, _, hord⟩ := hthm 2 Set.univ isOpen_univ counterexample2DMap
    counterexample2DMap_smooth 0 (mem_univ 0) counterexample2DMap_root (1 / 4) (by norm_num)
    (subset_univ _) (counterexample2DMap_smooth.continuous_fderiv (by simp)).continuousOn
    counterexample2DMap_fderiv_isUnit_ball
  exact not_local_orderSix_counterexample2D ⟨δ, hδ, hord⟩

/-- Standing-hypothesis non-vacuity witness showing that the hypotheses of
`refutation_theorem1_multivariate_orderSix` are jointly inhabited on `EuclideanSpace ℝ (Fin 2)`. -/
theorem theorem1_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n) (D : Set (EuclideanSpace ℝ (Fin n)))
      (_ : IsOpen D) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (_ : ContDiff ℝ ⊤ F) (α : EuclideanSpace ℝ (Fin n)) (_ : α ∈ D)
      (_ : F α = 0) (r : ℝ) (_ : 0 < r) (_ : Metric.ball α r ⊆ D)
      (_ : ContinuousOn (fderiv ℝ F) (Metric.ball α r)),
      ∀ x ∈ Metric.ball α r, IsUnit (fderiv ℝ F x) :=
  ⟨2, inferInstance, Set.univ, isOpen_univ, counterexample2DMap, counterexample2DMap_smooth, 0,
    mem_univ 0, counterexample2DMap_root, 1 / 4, by norm_num, subset_univ _,
    (counterexample2DMap_smooth.continuous_fderiv (by simp)).continuousOn,
    counterexample2DMap_fderiv_isUnit_ball⟩

private lemma deriv_counterexample1DCubic' (x : ℝ) :
    deriv counterexample1DCubic x = 1 + 3 * x ^ 2 := by
  have hd := (hasDerivAt_id x).add (hasDerivAt_pow 3 x)
  rw [show counterexample1DCubic = id + fun z : ℝ ↦ z ^ 3 from rfl, hd.deriv]; ring

private lemma scalarTaylorCoeff_counterexample1DCubic :
    scalarTaylorCoeff 2 counterexample1DCubic 0 = 0 ∧
      scalarTaylorCoeff 3 counterexample1DCubic 0 = 1 ∧
      scalarTaylorCoeff 4 counterexample1DCubic 0 = 0 := by
  have hd1 : iteratedDeriv 1 counterexample1DCubic = fun x : ℝ ↦ 1 + 3 * x ^ 2 := by
    rw [iteratedDeriv_one]
    exact funext deriv_counterexample1DCubic'
  have hd2 : iteratedDeriv 2 counterexample1DCubic = fun x : ℝ ↦ 6 * x := by
    rw [iteratedDeriv_succ, hd1]
    ext x
    have h : HasDerivAt (fun z : ℝ ↦ 1 + 3 * z ^ 2) (0 + 3 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).const_mul 3)
    rw [h.deriv]; ring
  have hd3 : iteratedDeriv 3 counterexample1DCubic = fun _ : ℝ ↦ (6 : ℝ) := by
    rw [iteratedDeriv_succ, hd2]
    ext x
    have h : HasDerivAt (fun z : ℝ ↦ 6 * z) (6 * 1) x := (hasDerivAt_id x).const_mul 6
    rw [h.deriv]; ring
  have hd4 : iteratedDeriv 4 counterexample1DCubic = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [iteratedDeriv_succ, hd3]
    ext x
    exact (hasDerivAt_const x (6 : ℝ)).deriv
  simp only [scalarTaylorCoeff_def, hd2, hd3, hd4, deriv_counterexample1DCubic']
  norm_num

/-- For every radius `δ > 0`, there exists `x₀ ∈ Metric.ball (0 : ℝ) δ` whose scalar
Parhi--Gupta iteration for `f(x) = x + x^3` fails the 6th-order error equation with the paper's
stated coefficient `paperStatedScalarCoeff6`. -/
theorem not_local_paperStated_counterexample1DCubic :
    ¬ (∃ δ > 0, ∀ x₀ ∈ Metric.ball (0 : ℝ) δ,
      HasErrorEquation (scalarParhiGuptaIter counterexample1DCubic x₀) 0 6
        ((paperStatedScalarCoeff6 (scalarTaylorCoeff 2 counterexample1DCubic 0)
          (scalarTaylorCoeff 3 counterexample1DCubic 0)
          (scalarTaylorCoeff 4 counterexample1DCubic 0)) •
          ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ)) := by
  rintro ⟨δ, hδ, herr⟩
  obtain ⟨h2, h3, h4⟩ := scalarTaylorCoeff_counterexample1DCubic
  rw [h2, h3, h4] at herr
  have hlim : Tendsto (scalarParhiGuptaIter counterexample1DCubic (1 / 8)) atTop (𝓝 0) :=
    hasErrorEquation_six_zero_counterexample1DCubic.1
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hδ))
  have hshift : ∀ k : ℕ,
      scalarParhiGuptaIter counterexample1DCubic
          (scalarParhiGuptaIter counterexample1DCubic (1 / 8) m) k =
        scalarParhiGuptaIter counterexample1DCubic (1 / 8) (k + m) := by
    intro k
    simp only [scalarParhiGuptaIter_def, fixedPointIter_def, ← Function.iterate_add_apply,
      Nat.add_comm]
  obtain ⟨_, hbigo⟩ := herr (scalarParhiGuptaIter counterexample1DCubic (1 / 8) m) (hm m le_rfl)
  apply not_hasErrorEquation_paperStated_counterexample1DCubic
  refine ⟨hlim, ?_⟩
  obtain ⟨C, hC⟩ := hbigo.bound
  obtain ⟨K, hK⟩ := eventually_atTop.mp hC
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨K + m, fun j hj ↦ ?_⟩)
  have hKj := hK (j - m) (by omega)
  have hj_eq : j - m + m = j := Nat.sub_add_cancel (by omega)
  have hj1_eq : j - m + 1 + m = j + 1 := by omega
  simpa only [approxError_apply, sub_zero, hshift, hj_eq, hj1_eq] using hKj

/-- Formal refutation of the stated 6th-order error-equation formula in Section 3, Theorem 1
(`ARTICULO_YORMAN__CARLOSARXIV.tex:169` and `350`,
`arXiv:2601.15323v1`) under all standing and local smoothness, root, and non-vanishing
derivative hypotheses on a ball around `α`. -/
theorem refutation_theorem1_scalar_errorEquation :
    ¬ (∀ (D : Set ℝ), IsOpen D → ∀ (f : ℝ → ℝ), ContDiff ℝ ⊤ f →
      ∀ (α : ℝ), α ∈ D → f α = 0 → ∀ (r : ℝ), 0 < r → Metric.ball α r ⊆ D →
      ContinuousOn (deriv f) (Metric.ball α r) →
      (∀ x ∈ Metric.ball α r, deriv f x ≠ 0) →
      ∃ δ > 0, δ ≤ r ∧
        ∀ x₀ ∈ Metric.ball α δ,
          HasErrorEquation (scalarParhiGuptaIter f x₀) α 6
            ((paperStatedScalarCoeff6 (scalarTaylorCoeff 2 f α)
              (scalarTaylorCoeff 3 f α) (scalarTaylorCoeff 4 f α)) •
              ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ)) := by
  intro hthm
  have hsmooth : ContDiff ℝ ⊤ counterexample1DCubic :=
    contDiff_id.add (contDiff_id.pow 3)
  obtain ⟨δ, hδ, _, herr⟩ := hthm Set.univ isOpen_univ counterexample1DCubic hsmooth 0
    (mem_univ 0) (by rw [counterexample1DCubic_def]; norm_num) 1 zero_lt_one (subset_univ _)
    (hsmooth.continuous_deriv (by simp)).continuousOn
    (fun x _ ↦ by rw [deriv_counterexample1DCubic']; positivity)
  exact not_local_paperStated_counterexample1DCubic ⟨δ, hδ, herr⟩

end
end Papers.arxiv_2601_15323
