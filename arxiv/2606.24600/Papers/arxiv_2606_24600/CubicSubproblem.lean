module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Cubic-Regularized Newton Subproblem Optimality and Spectral Characterization

Formalization of global existence, first- and second-order necessary optimality conditions,
and the spectral closed-form characterization of global minimizers for the cubic-regularized
Newton subproblem
`m(d) = ⟪gVec, d⟫ + (1/2) ⟪H d, d⟫ + (σ/6) ‖d‖³`
on a finite-dimensional real inner product space `V` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_24600.exists_isCubicSubproblemMin`: global minimizer existence for `σ > 0`.
* `Papers.arxiv_2606_24600.cubicSubproblem_firstOrder`: first-order stationarity condition
  `gVec + (H + ((σ / 2) * ‖dStar‖) • id) dStar = 0`.
* `Papers.arxiv_2606_24600.cubicSubproblem_secondOrder`: second-order necessary condition
  `H + ((σ / 2) * ‖dStar‖) • id ≽ 0` (Proposition 2).
* `Papers.arxiv_2606_24600.cubicPseudoInvNeg`,
  `Papers.arxiv_2606_24600.cubicShiftedEquiv`: minimum-norm pseudoinverse action
  `-(H + μ I)† gVec` and invertible shifted operator `H + μ I` in an eigenbasis of `H`.
* `Papers.arxiv_2606_24600.cubicSubproblem_minEigenvalue_le`,
  `Papers.arxiv_2606_24600.cubicSubproblem_nondegenerate`,
  `Papers.arxiv_2606_24600.cubicSubproblem_hardCase`,
  `Papers.arxiv_2606_24600.cubicSubproblem_solution`: eigenvalue lower bound `λStar ≥ -λ₁`,
  non-degenerate unique solution, and simple-eigenvalue hard-case characterization
  (Proposition 1).
* `Papers.arxiv_2606_24600.errata_cubic_solution_nonsimple_eigenvalue`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` showing that when the smallest eigenvalue `λ₁` is not simple, a
  global minimizer in the hard case `λStar = -λ₁` need not lie in `span {v₁}` for an arbitrary
  `λ₁`-eigenvector `v₁`.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`):

* `\eqref{prob:cubic_newton_sub}`, `\label{eq:cubic-sol}`:
  `exists_isCubicSubproblemMin`, `cubicSubproblem_firstOrder`, `cubicSubproblem_solution`.
* Proposition 2: `cubicSubproblem_secondOrder`.

## Formalization Notes

* In Proposition 1 (`\label{thm:cubic_solution}`, lines 400–425), the hard-case formula
  `d* = -(H + λ* I)† g + α v₁` for any eigenvector `v₁` associated with the smallest eigenvalue
  `λ₁` omits the hypothesis that `λ₁` is simple (multiplicity `1`); see
  `errata_cubic_solution_nonsimple_eigenvalue`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_24600

/-! ### Existence of a Global Minimizer -/

section Existence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem continuous_cubicSubproblemObj (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) :
    Continuous (cubicSubproblemObj gVec H σ) := by
  have h1 : Continuous fun d : V ↦ ⟪gVec, d⟫_ℝ := continuous_const.inner continuous_id
  have h2 : Continuous fun d : V ↦ (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ :=
    continuous_const.mul (H.continuous.inner continuous_id)
  have h3 : Continuous fun d : V ↦ (σ / 6 : ℝ) * ‖d‖ ^ 3 :=
    continuous_const.mul (continuous_norm.pow 3)
  have heq : cubicSubproblemObj gVec H σ =
      fun d ↦ ⟪gVec, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ + (σ / 6 : ℝ) * ‖d‖ ^ 3 := by
    ext d
    exact cubicSubproblemObj_def gVec H σ d
  rw [heq]
  exact (h1.add h2).add h3

private theorem cubicSubproblemObj_lower_bound (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) (d : V) :
    (σ / 6 : ℝ) * ‖d‖ ^ 3 - (1 / 2 : ℝ) * ‖H‖ * ‖d‖ ^ 2 - ‖gVec‖ * ‖d‖ ≤
      cubicSubproblemObj gVec H σ d := by
  rw [cubicSubproblemObj_def]
  have h1 : -‖gVec‖ * ‖d‖ ≤ ⟪gVec, d⟫_ℝ := by
    have habs : |⟪gVec, d⟫_ℝ| ≤ ‖gVec‖ * ‖d‖ := abs_real_inner_le_norm gVec d
    linarith [(abs_le.mp habs).1]
  have h2 : -(‖H‖ * ‖d‖ ^ 2) ≤ ⟪H d, d⟫_ℝ := by
    have habs : |⟪H d, d⟫_ℝ| ≤ ‖H d‖ * ‖d‖ := abs_real_inner_le_norm (H d) d
    have hnorm : ‖H d‖ * ‖d‖ ≤ ‖H‖ * ‖d‖ ^ 2 := by
      calc
        ‖H d‖ * ‖d‖ ≤ (‖H‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (H.le_opNorm d) (norm_nonneg d)
        _ = ‖H‖ * ‖d‖ ^ 2 := by ring
    linarith [(abs_le.mp habs).1]
  linarith

private theorem cubicSubproblemObj_zero (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) :
    cubicSubproblemObj gVec H σ 0 = 0 := by
  simp [cubicSubproblemObj_def]

/-- When `σ > 0`, the cubic-regularized Newton subproblem `cubicSubproblemObj gVec H σ` attains
a global minimum on any finite-dimensional real inner product space `V`. -/
theorem exists_isCubicSubproblemMin [FiniteDimensional ℝ V]
    (gVec : V) (H : V →L[ℝ] V) {σ : ℝ} (hσ : 0 < σ) :
    ∃ dStar : V, IsCubicSubproblemMin gVec H σ dStar := by
  let R : ℝ := max 1 ((6 / σ) * ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1))
  have hR_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  have h0_mem : (0 : V) ∈ Metric.closedBall (0 : V) R := by
    simp [hR_pos.le]
  have hcomp : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall 0 R
  obtain ⟨dStar, _, hdStar_min⟩ :=
    hcomp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_cubicSubproblemObj gVec H σ).continuousOn
  refine ⟨dStar, fun d ↦ ?_⟩
  by_cases hd : d ∈ Metric.closedBall (0 : V) R
  · exact hdStar_min hd
  · have hnorm_gt : R < ‖d‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hd
    have hnorm_ge_one : 1 ≤ ‖d‖ := hR_one.trans hnorm_gt.le
    have hnorm_sq : ‖d‖ ≤ ‖d‖ ^ 2 := by nlinarith
    have hnorm_ge_bound : (6 / σ) * ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1) ≤ ‖d‖ :=
      (le_max_right _ _).trans hnorm_gt.le
    have hsig_ge : (1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1 ≤ (σ / 6) * ‖d‖ := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_ge_bound hσ.le
      have hcancel : σ * ((6 / σ) * ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1)) =
          6 * ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1) := by
        field_simp [hσ.ne']
      linarith
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := by positivity
    have hcube : ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1) * ‖d‖ ^ 2 ≤ (σ / 6) * ‖d‖ ^ 3 := by
      calc
        ((1 / 2 : ℝ) * ‖H‖ + ‖gVec‖ + 1) * ‖d‖ ^ 2 ≤ ((σ / 6) * ‖d‖) * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsig_ge hd_sq_pos.le
        _ = (σ / 6) * ‖d‖ ^ 3 := by ring
    have hlow := cubicSubproblemObj_lower_bound gVec H σ d
    have h0_le : cubicSubproblemObj gVec H σ 0 ≤ cubicSubproblemObj gVec H σ d := by
      rw [cubicSubproblemObj_zero]
      nlinarith [norm_nonneg H, norm_nonneg gVec]
    exact (hdStar_min h0_mem).trans h0_le

end Existence

/-! ### First- and Second-Order Necessary Optimality Conditions -/

section NecessaryConditions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem cubic_quad_expand (gVec : V) {H : V →L[ℝ] V}
    (hH : LinearMap.IsSymmetric H.toLinearMap) (d v : V) (t : ℝ) :
    ⟪gVec, d + t • v⟫_ℝ + (1 / 2 : ℝ) * ⟪H (d + t • v), d + t • v⟫_ℝ =
      (⟪gVec, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ) +
        t * ⟪gVec + H d, v⟫_ℝ + (t ^ 2 / 2 : ℝ) * ⟪H v, v⟫_ℝ := by
  have hsym : ⟪H v, d⟫_ℝ = ⟪H d, v⟫_ℝ :=
    (hH v d).trans (real_inner_comm v (H d)).symm
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym]
  ring

private theorem norm_add_smul_sq (d v : V) (t : ℝ) :
    ‖d + t • v‖ ^ 2 = ‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
  have habs : (|t| * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  linarith

private theorem hasDerivAt_abs_cube_zero :
    HasDerivAt (fun t : ℝ ↦ |t| ^ 3) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ |t| ^ 2 := continuous_abs.pow 2
    have h0 : ContinuousAt (fun t : ℝ ↦ |t| ^ 2) 0 := hcont.continuousAt
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ 2) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ 2)) := h0.tendsto
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim)
  intro t
  by_cases ht : t = 0
  · simp [ht]
  · simp only [zero_add, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_abs]
    have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
    have heq : |t|⁻¹ * |t| ^ 3 = |t| ^ 2 := by
      field_simp [habs_ne]
    exact le_of_eq heq

private theorem hasDerivAt_cubic_term (σ : ℝ) (d v : V) :
    HasDerivAt (fun t : ℝ ↦ (σ / 6 : ℝ) * ‖d + t • v‖ ^ 3)
      (⟪((σ / 2 : ℝ) * ‖d‖) • d, v⟫_ℝ) 0 := by
  by_cases hd : d = 0
  · subst hd
    have hfun : (fun t : ℝ ↦ (σ / 6 : ℝ) * ‖(0 : V) + t • v‖ ^ 3) =
        fun t : ℝ ↦ ((σ / 6 : ℝ) * ‖v‖ ^ 3) * |t| ^ 3 := by
      ext t
      simp only [zero_add, norm_smul, Real.norm_eq_abs, mul_pow]
      ring
    rw [hfun]
    simpa using hasDerivAt_abs_cube_zero.const_mul ((σ / 6 : ℝ) * ‖v‖ ^ 3)
  · let q : ℝ → ℝ := fun t ↦ ‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2
    have hq_eq : ∀ t : ℝ, (q t) ^ ((3 : ℝ) / 2) = ‖d + t • v‖ ^ 3 := by
      intro t
      have hsq : q t = ‖d + t • v‖ ^ 2 := (norm_add_smul_sq d v t).symm
      rw [hsq, ← Real.rpow_natCast ‖d + t • v‖ 2, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_natCast ‖d + t • v‖ 3]
      norm_num
    have hq_deriv : HasDerivAt q (2 * ⟪d, v⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ) (2 * ⟪d, v⟫_ℝ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const ⟪d, v⟫_ℝ).const_add (‖d‖ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖v‖ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))
      have hadd : HasDerivAt (fun t : ℝ ↦ (‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ) + t ^ 2 * ‖v‖ ^ 2)
          (2 * ⟪d, v⟫_ℝ + 0) 0 := h1.add h2
      simpa only [add_zero] using hadd
    have hq0_pos : 0 < q 0 := by
      have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
      simpa [q] using sq_pos_of_pos hnd
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2))
        (((3 : ℝ) / 2) * (q 0) ^ ((3 : ℝ) / 2 - 1)) (q 0) :=
      Real.hasDerivAt_rpow_const (Or.inl hq0_pos.ne')
    have hcomp := (hrpow.comp (0 : ℝ) hq_deriv).const_mul (σ / 6 : ℝ)
    have hfun : (fun y : ℝ ↦ (σ / 6 : ℝ) * ((fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) ∘ q) y) =
        fun t : ℝ ↦ (σ / 6 : ℝ) * ‖d + t • v‖ ^ 3 := by
      ext t
      simp [Function.comp_apply, hq_eq t]
    rw [hfun] at hcomp
    have hq0_half : (q 0) ^ ((3 : ℝ) / 2 - 1) = ‖d‖ := by
      have hq0_val : q 0 = ‖d‖ ^ 2 := by simp [q]
      rw [hq0_val, ← Real.rpow_natCast ‖d‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hval : (σ / 6 : ℝ) * (((3 : ℝ) / 2) * (q 0) ^ ((3 : ℝ) / 2 - 1) * (2 * ⟪d, v⟫_ℝ)) =
        ⟪((σ / 2 : ℝ) * ‖d‖) • d, v⟫_ℝ := by
      rw [hq0_half, inner_smul_left, RCLike.conj_to_real]
      ring
    rwa [hval] at hcomp

/-- **First-order necessary optimality condition**:
at any global minimizer `dStar` of `cubicSubproblemObj gVec H σ` with symmetric `H`,
`gVec + (H + ((σ / 2) * ‖dStar‖) • id) dStar = 0`. -/
theorem cubicSubproblem_firstOrder {gVec : V} {H : V →L[ℝ] V}
    (hH : LinearMap.IsSymmetric H.toLinearMap) {σ : ℝ}
    {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar) :
    gVec + (H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) dStar = 0 := by
  let w : V := gVec + (H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) dStar
  suffices hinner : ∀ v : V, ⟪w, v⟫_ℝ = 0 by
    exact inner_self_eq_zero.mp (hinner w)
  intro v
  let φ : ℝ → ℝ := fun t ↦ cubicSubproblemObj gVec H σ (dStar + t • v)
  have hquad_deriv : HasDerivAt
      (fun t : ℝ ↦ ⟪gVec, dStar + t • v⟫_ℝ + (1 / 2 : ℝ) * ⟪H (dStar + t • v), dStar + t • v⟫_ℝ)
      ⟪gVec + H dStar, v⟫_ℝ 0 := by
    have hfun : (fun t : ℝ ↦
        ⟪gVec, dStar + t • v⟫_ℝ + (1 / 2 : ℝ) * ⟪H (dStar + t • v), dStar + t • v⟫_ℝ) =
        fun t : ℝ ↦ (⟪gVec, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪H dStar, dStar⟫_ℝ) +
          t * ⟪gVec + H dStar, v⟫_ℝ + (t ^ 2 / 2 : ℝ) * ⟪H v, v⟫_ℝ := by
      ext t
      exact cubic_quad_expand gVec hH dStar v t
    rw [hfun]
    let c0 : ℝ := ⟪gVec, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪H dStar, dStar⟫_ℝ
    have h1 : HasDerivAt (fun t : ℝ ↦ c0 + t * ⟪gVec + H dStar, v⟫_ℝ)
        ⟪gVec + H dStar, v⟫_ℝ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gVec + H dStar, v⟫_ℝ).const_add c0
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2 : ℝ) * ⟪H v, v⟫_ℝ) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const ⟪H v, v⟫_ℝ)
    have hadd : HasDerivAt (fun t : ℝ ↦
        (c0 + t * ⟪gVec + H dStar, v⟫_ℝ) + (t ^ 2 / 2 : ℝ) * ⟪H v, v⟫_ℝ)
        (⟪gVec + H dStar, v⟫_ℝ + 0) 0 := h1.add h2
    simpa only [c0, add_zero] using hadd
  have hφ_deriv : HasDerivAt φ ⟪w, v⟫_ℝ 0 := by
    have hsum := hquad_deriv.add (hasDerivAt_cubic_term σ dStar v)
    have heq : ⟪gVec + H dStar, v⟫_ℝ + ⟪((σ / 2 : ℝ) * ‖dStar‖) • dStar, v⟫_ℝ = ⟪w, v⟫_ℝ := by
      simp only [w, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_left, add_assoc]
    rwa [heq] at hsum
  have hloc : IsLocalMin φ 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (dStar + t • v)
  exact hloc.hasDerivAt_eq_zero hφ_deriv

private theorem cubicSubproblemObj_sub_of_firstOrder {gVec : V} {H : V →L[ℝ] V}
    (hH : LinearMap.IsSymmetric H.toLinearMap) (σ : ℝ) {dStar : V}
    (hfo : gVec + (H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) dStar = 0)
    (d : V) :
    cubicSubproblemObj gVec H σ d - cubicSubproblemObj gVec H σ dStar =
      (1 / 2 : ℝ) *
        ⟪(H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) (d - dStar), d - dStar⟫_ℝ +
      (σ / 12 : ℝ) * (‖d‖ - ‖dStar‖) ^ 2 * (2 * ‖d‖ + ‖dStar‖) := by
  set lam : ℝ := (σ / 2 : ℝ) * ‖dStar‖
  let A : V →L[ℝ] V := H + lam • ContinuousLinearMap.id ℝ V
  have hg : gVec = -A dStar := eq_neg_of_add_eq_zero_left hfo
  have hA_sym : ⟪A dStar, d⟫_ℝ = ⟪A d, dStar⟫_ℝ := by
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hHsym : ⟪H dStar, d⟫_ℝ = ⟪H d, dStar⟫_ℝ :=
      (hH dStar d).trans (real_inner_comm dStar (H d)).symm
    rw [hHsym, real_inner_comm dStar d]
  have hquad_A :
      (1 / 2 : ℝ) * ⟪A (d - dStar), d - dStar⟫_ℝ =
        (1 / 2 : ℝ) * ⟪A d, d⟫_ℝ - ⟪A dStar, d⟫_ℝ + (1 / 2 : ℝ) * ⟪A dStar, dStar⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hA_sym]
    ring
  have hAd : ⟪A d, d⟫_ℝ = ⟪H d, d⟫_ℝ + lam * ‖d‖ ^ 2 := by
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hAdStar : ⟪A dStar, dStar⟫_ℝ = ⟪H dStar, dStar⟫_ℝ + lam * ‖dStar‖ ^ 2 := by
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [cubicSubproblemObj_def, cubicSubproblemObj_def, hg, inner_neg_left, inner_neg_left,
    hquad_A, hAd, hAdStar]
  dsimp only [lam]
  ring

private theorem tendsto_orth_cubic_rem (σ : ℝ) (hσ : 0 ≤ σ) {dStar u : V}
    (horth : ⟪dStar, u⟫_ℝ = 0) :
    Tendsto
      (fun t : ℝ ↦ (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
        (2 * ‖dStar + t • u‖ + ‖dStar‖))
      (𝓝[≠] 0) (𝓝 0) := by
  by_cases hd0 : dStar = 0
  · subst hd0
    have hcont : Continuous fun t : ℝ ↦ (σ / 6 : ℝ) * ‖u‖ ^ 2 * (2 * |t| * ‖u‖) := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ (σ / 6 : ℝ) * ‖u‖ ^ 2 * (2 * |t| * ‖u‖))
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (σ / 6 : ℝ) * ‖u‖ ^ 2 * (2 * |t| * ‖u‖))
          (𝓝 0) (𝓝 ((σ / 6 : ℝ) * ‖u‖ ^ 2 * (2 * |(0 : ℝ)| * ‖u‖))) :=
        hcont.continuousAt.tendsto
      simp only [abs_zero, mul_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, norm_zero, sub_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [ht]
  · have hd_pos : 0 < ‖dStar‖ := norm_pos_iff.mpr hd0
    let dom : ℝ → ℝ := fun t ↦
      (σ / 6 : ℝ) * (t ^ 2 * (‖u‖ ^ 4 / ‖dStar‖ ^ 2)) * (2 * ‖dStar + t • u‖ + ‖dStar‖)
    have hdom_cont : Continuous dom := by
      dsimp only [dom]
      fun_prop
    have hdom_lim : Tendsto dom (𝓝[≠] 0) (𝓝 0) := by
      have h0 := hdom_cont.continuousAt.tendsto (x := (0 : ℝ))
      simp only [dom, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom_lim)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hnonneg : 0 ≤ (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
        (2 * ‖dStar + t • u‖ + ‖dStar‖) := by
      have h1 : 0 ≤ ‖dStar + t • u‖ := norm_nonneg _
      have h2 : 0 ≤ ‖dStar‖ := norm_nonneg _
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsq_diff : (‖dStar + t • u‖ - ‖dStar‖) * (‖dStar + t • u‖ + ‖dStar‖) =
        t ^ 2 * ‖u‖ ^ 2 := by
      have hnorm_sq := norm_add_smul_sq dStar u t
      rw [horth] at hnorm_sq
      nlinarith
    have hsum_ge : ‖dStar‖ ≤ ‖dStar + t • u‖ + ‖dStar‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    have hquot_le : (‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2 ≤
        t ^ 2 * (‖u‖ ^ 4 / ‖dStar‖ ^ 2) := by
      have hprod_le : (‖dStar + t • u‖ - ‖dStar‖) ^ 2 * ‖dStar‖ ^ 2 ≤ t ^ 4 * ‖u‖ ^ 4 := by
        calc
          (‖dStar + t • u‖ - ‖dStar‖) ^ 2 * ‖dStar‖ ^ 2
              ≤ (‖dStar + t • u‖ - ‖dStar‖) ^ 2 * (‖dStar + t • u‖ + ‖dStar‖) ^ 2 := by
            gcongr
          _ = ((‖dStar + t • u‖ - ‖dStar‖) * (‖dStar + t • u‖ + ‖dStar‖)) ^ 2 := by ring
          _ = (t ^ 2 * ‖u‖ ^ 2) ^ 2 := by rw [hsq_diff]
          _ = t ^ 4 * ‖u‖ ^ 4 := by ring
      have hd_sq_pos : 0 < ‖dStar‖ ^ 2 := sq_pos_of_pos hd_pos
      rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
      refine le_of_mul_le_mul_right ?_ hd_sq_pos
      calc
        (‖dStar + t • u‖ - ‖dStar‖) ^ 2 * ‖dStar‖ ^ 2 ≤ t ^ 4 * ‖u‖ ^ 4 := hprod_le
        _ = t ^ 2 * (‖u‖ ^ 4 / ‖dStar‖ ^ 2) * t ^ 2 * ‖dStar‖ ^ 2 := by
          field_simp [hd_pos.ne']
    have hfac1 : 0 ≤ σ / 6 := by positivity
    have hfac2 : 0 ≤ 2 * ‖dStar + t • u‖ + ‖dStar‖ := by
      have h1 : 0 ≤ ‖dStar + t • u‖ := norm_nonneg _
      have h2 : 0 ≤ ‖dStar‖ := norm_nonneg _
      linarith
    dsimp only [dom]
    gcongr

/-- **Second-order necessary optimality condition (Proposition 2)**:
at any global minimizer `dStar` of `cubicSubproblemObj gVec H σ` with symmetric `H` and `σ ≥ 0`,
the shifted Hessian `H + ((σ / 2) * ‖dStar‖) • id` is positive semidefinite. -/
theorem cubicSubproblem_secondOrder {gVec : V} {H : V →L[ℝ] V}
    (hH : LinearMap.IsSymmetric H.toLinearMap) {σ : ℝ} (hσ : 0 ≤ σ)
    {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar) (u : V) :
    0 ≤ ⟪(H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) u, u⟫_ℝ := by
  have hfo := cubicSubproblem_firstOrder hH hmin
  set lam : ℝ := (σ / 2 : ℝ) * ‖dStar‖
  let A : V →L[ℝ] V := H + lam • ContinuousLinearMap.id ℝ V
  by_cases horth : ⟪dStar, u⟫_ℝ = 0
  · have hbound : ∀ t : ℝ, t ≠ 0 →
        0 ≤ ⟪A u, u⟫_ℝ + (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
          (2 * ‖dStar + t • u‖ + ‖dStar‖) := by
      intro t ht
      have hsub := cubicSubproblemObj_sub_of_firstOrder hH σ hfo (dStar + t • u)
      have hge : 0 ≤ cubicSubproblemObj gVec H σ (dStar + t • u) -
          cubicSubproblemObj gVec H σ dStar := sub_nonneg.mpr (hmin (dStar + t • u))
      have hdiff : dStar + t • u - dStar = t • u := add_sub_cancel_left dStar (t • u)
      rw [hdiff, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsub
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hmul : 0 ≤ t ^ 2 * (⟪A u, u⟫_ℝ +
          (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
            (2 * ‖dStar + t • u‖ + ‖dStar‖)) := by
        have hrew : t ^ 2 * (⟪A u, u⟫_ℝ +
            (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
              (2 * ‖dStar + t • u‖ + ‖dStar‖)) =
            2 * ((1 / 2 : ℝ) * (t * (t * ⟪A u, u⟫_ℝ)) +
              (σ / 12 : ℝ) * (‖dStar + t • u‖ - ‖dStar‖) ^ 2 *
                (2 * ‖dStar + t • u‖ + ‖dStar‖)) := by
          field_simp [ht]
          ring
        rw [hrew]
        linarith
      exact nonneg_of_mul_nonneg_right hmul ht2
    have hlim : Tendsto
        (fun t : ℝ ↦ ⟪A u, u⟫_ℝ + (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
          (2 * ‖dStar + t • u‖ + ‖dStar‖))
        (𝓝[≠] 0) (𝓝 ⟪A u, u⟫_ℝ) := by
      simpa using (tendsto_orth_cubic_rem σ hσ horth).const_add ⟪A u, u⟫_ℝ
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        0 ≤ ⟪A u, u⟫_ℝ + (σ / 6 : ℝ) * ((‖dStar + t • u‖ - ‖dStar‖) ^ 2 / t ^ 2) *
          (2 * ‖dStar + t • u‖ + ‖dStar‖) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht
    exact ge_of_tendsto hlim hev
  · have hu_ne : u ≠ 0 := by
      intro hu0
      subst hu0
      simp at horth
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)).ne'
    let α : ℝ := (2 * ⟪dStar, u⟫_ℝ) / ‖u‖ ^ 2
    have hα_ne : α ≠ 0 := by
      dsimp only [α]
      positivity
    let d : V := dStar - α • u
    have hnorm_sq : ‖d‖ ^ 2 = ‖dStar‖ ^ 2 := by
      dsimp only [d]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
      have habs : (|α| * ‖u‖) ^ 2 = α ^ 2 * ‖u‖ ^ 2 := by rw [mul_pow, sq_abs]
      rw [habs]
      dsimp only [α]
      field_simp [hu_sq_ne]
      ring
    have hnorm_eq : ‖d‖ = ‖dStar‖ :=
      (sq_eq_sq₀ (norm_nonneg d) (norm_nonneg dStar)).mp hnorm_sq
    have hsub := cubicSubproblemObj_sub_of_firstOrder hH σ hfo d
    have hge : 0 ≤ cubicSubproblemObj gVec H σ d - cubicSubproblemObj gVec H σ dStar :=
      sub_nonneg.mpr (hmin d)
    have hdiff : d - dStar = -(α • u) := by
      dsimp only [d]
      abel
    rw [hdiff, hnorm_eq, sub_self, map_neg, map_smul, inner_neg_left, inner_neg_right,
      neg_neg, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsub
    have hpos_coeff : 0 < (1 / 2 : ℝ) * α ^ 2 := by positivity
    have hmul : 0 ≤ ((1 / 2 : ℝ) * α ^ 2) * ⟪A u, u⟫_ℝ := by linarith
    exact nonneg_of_mul_nonneg_right hmul hpos_coeff

end NecessaryConditions

/-! ### Spectral Characterization (Proposition 1) -/

section SpectralCharacterization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem shifted_eigenvectorBasis_repr {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) (μ : ℝ) (x : V) (i : Fin m) :
    (hH.eigenvectorBasis hn).repr ((H + μ • ContinuousLinearMap.id ℝ V) x) i =
      (hH.eigenvalues hn i + μ) * (hH.eigenvectorBasis hn).repr x i := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have heig : (hH.eigenvectorBasis hn).repr (H x) i =
      hH.eigenvalues hn i * (hH.eigenvectorBasis hn).repr x i :=
    hH.eigenvectorBasis_apply_self_apply hn x i
  rw [heig]
  ring

/-- Minimum-norm pseudoinverse action `-(H + μ I)† gVec` constructed in the orthonormal
eigenbasis `hH.eigenvectorBasis hn` by dividing coordinates with `eigenvalues i + μ ≠ 0` by
`eigenvalues i + μ` and zeroing coordinates with `eigenvalues i + μ = 0`. -/
@[expose] def cubicPseudoInvNeg {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) (μ : ℝ) (gVec : V) : V :=
  (hH.eigenvectorBasis hn).repr.symm
    (WithLp.toLp 2 fun i : Fin m ↦
      if hH.eigenvalues hn i + μ = 0 then 0
      else -((hH.eigenvectorBasis hn).repr gVec i / (hH.eigenvalues hn i + μ)))

/-- Defining formula for `cubicPseudoInvNeg`. -/
theorem cubicPseudoInvNeg_def {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) (μ : ℝ) (gVec : V) :
    cubicPseudoInvNeg hn hH μ gVec =
      (hH.eigenvectorBasis hn).repr.symm
        (WithLp.toLp 2 fun i : Fin m ↦
          if hH.eigenvalues hn i + μ = 0 then 0
          else -((hH.eigenvectorBasis hn).repr gVec i / (hH.eigenvalues hn i + μ))) := rfl

/-- Coordinate representation of `cubicPseudoInvNeg` in `hH.eigenvectorBasis hn`. -/
@[simp]
theorem cubicPseudoInvNeg_repr {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) (μ : ℝ) (gVec : V) (i : Fin m) :
    (hH.eigenvectorBasis hn).repr (cubicPseudoInvNeg hn hH μ gVec) i =
      if hH.eigenvalues hn i + μ = 0 then 0
      else -((hH.eigenvectorBasis hn).repr gVec i / (hH.eigenvalues hn i + μ)) := by
  simp [cubicPseudoInvNeg_def]

/-- When `hH.eigenvalues hn i + μ ≠ 0` for all `i : Fin m`, the shifted symmetric operator
`H + μ • id` is bijective on `V`. -/
theorem shifted_bijective_of_eigenvalues_add_ne_zero {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) {μ : ℝ}
    (hreg : ∀ i : Fin m, hH.eigenvalues hn i + μ ≠ 0) :
    Function.Bijective (H + μ • ContinuousLinearMap.id ℝ V) := by
  let b := hH.eigenvectorBasis hn
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ b.repr.symm (WithLp.toLp 2 fun i ↦ b.repr y i / (hH.eigenvalues hn i + μ)),
      fun x ↦ ?_, fun y ↦ ?_⟩
  · apply (hH.eigenvectorBasis hn).repr.injective
    ext i
    simp only [b, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
      shifted_eigenvectorBasis_repr hn hH μ x i]
    exact mul_div_cancel_left₀ _ (hreg i)
  · apply (hH.eigenvectorBasis hn).repr.injective
    ext i
    simp only [b, shifted_eigenvectorBasis_repr hn hH μ _ i,
      LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    exact mul_div_cancel₀ _ (hreg i)

/-- Continuous linear equivalence `V ≃L[ℝ] V` induced by `H + μ I` when
`hH.eigenvalues hn i + μ ≠ 0` for every index `i : Fin m`. -/
@[expose] def cubicShiftedEquiv {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) {μ : ℝ}
    (hreg : ∀ i : Fin m, hH.eigenvalues hn i + μ ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (H + μ • ContinuousLinearMap.id ℝ V).toLinearMap
    (shifted_bijective_of_eigenvalues_add_ne_zero hn hH hreg)).toContinuousLinearEquiv

/-- Defining formula for `cubicShiftedEquiv`. -/
theorem cubicShiftedEquiv_def {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) {μ : ℝ}
    (hreg : ∀ i : Fin m, hH.eigenvalues hn i + μ ≠ 0) :
    cubicShiftedEquiv hn hH hreg =
      (LinearEquiv.ofBijective (H + μ • ContinuousLinearMap.id ℝ V).toLinearMap
        (shifted_bijective_of_eigenvalues_add_ne_zero hn hH hreg)).toContinuousLinearEquiv := rfl

/-- Evaluation of `cubicShiftedEquiv` at `x : V`. -/
@[simp]
theorem cubicShiftedEquiv_apply {m : ℕ} (hn : Module.finrank ℝ V = m)
    {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) {μ : ℝ}
    (hreg : ∀ i : Fin m, hH.eigenvalues hn i + μ ≠ 0) (x : V) :
    cubicShiftedEquiv hn hH hreg x = (H + μ • ContinuousLinearMap.id ℝ V) x := rfl

/-- **Smallest-eigenvalue lower bound (Proposition 1)**:
for any global minimizer `dStar`, the smallest eigenvalue `λ₁ = hH.eigenvalues hn ⟨m - 1, hm⟩`
satisfies `-((σ / 2) * ‖dStar‖) ≤ λ₁`. -/
theorem cubicSubproblem_minEigenvalue_le {m : ℕ} (hn : Module.finrank ℝ V = m) (hm : m - 1 < m)
    {gVec : V} {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap)
    {σ : ℝ} (hσ : 0 ≤ σ) {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar) :
    -((σ / 2 : ℝ) * ‖dStar‖) ≤ hH.eigenvalues hn ⟨m - 1, hm⟩ := by
  let idx : Fin m := ⟨m - 1, hm⟩
  let v : V := hH.eigenvectorBasis hn idx
  have hso := cubicSubproblem_secondOrder hH hσ hmin v
  have hv_eig : H v = hH.eigenvalues hn idx • v := hH.apply_eigenvectorBasis hn idx
  have hv_norm : ‖v‖ = 1 := (hH.eigenvectorBasis hn).orthonormal.1 idx
  have hinner : ⟪(H + ((σ / 2 : ℝ) * ‖dStar‖) • ContinuousLinearMap.id ℝ V) v, v⟫_ℝ =
      hH.eigenvalues hn idx + (σ / 2 : ℝ) * ‖dStar‖ := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hv_eig,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one]
  linarith

/-- When `-λ₁ < μ` where `λ₁ = hH.eigenvalues hn ⟨m - 1, hm⟩` is the smallest eigenvalue of `H`,
every shifted eigenvalue `hH.eigenvalues hn i + μ` is nonzero. -/
theorem shifted_eigenvalues_ne_zero_of_min_lt {m : ℕ} (hn : Module.finrank ℝ V = m)
    (hm : m - 1 < m) {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap) {μ : ℝ}
    (hlt : -hH.eigenvalues hn ⟨m - 1, hm⟩ < μ) (i : Fin m) :
    hH.eigenvalues hn i + μ ≠ 0 := by
  have hi_le : i ≤ ⟨m - 1, hm⟩ := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)
  have heig_ge : hH.eigenvalues hn ⟨m - 1, hm⟩ ≤ hH.eigenvalues hn i :=
    hH.eigenvalues_antitone hn hi_le
  linarith

/-- **Non-degenerate case of Proposition 1**:
when `-λ₁ < (σ / 2) * ‖dStar‖`, the operator `H + ((σ / 2) * ‖dStar‖) • id` is bijective and
`dStar` equals the unique solution `-(e.symm gVec)` (as well as `cubicPseudoInvNeg`). -/
theorem cubicSubproblem_nondegenerate {m : ℕ} (hn : Module.finrank ℝ V = m) (hm : m - 1 < m)
    {gVec : V} {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap)
    {σ : ℝ} {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar)
    (hlt : -hH.eigenvalues hn ⟨m - 1, hm⟩ < (σ / 2 : ℝ) * ‖dStar‖) :
    let lamStar := (σ / 2 : ℝ) * ‖dStar‖
    let hreg := shifted_eigenvalues_ne_zero_of_min_lt hn hm hH hlt
    Function.Bijective (H + lamStar • ContinuousLinearMap.id ℝ V) ∧
      dStar = -(cubicShiftedEquiv hn hH hreg).symm gVec ∧
      dStar = cubicPseudoInvNeg hn hH lamStar gVec := by
  intro lamStar hreg
  have hfo := cubicSubproblem_firstOrder hH hmin
  have hAx : (H + lamStar • ContinuousLinearMap.id ℝ V) dStar = -gVec :=
    eq_neg_of_add_eq_zero_right hfo
  refine ⟨shifted_bijective_of_eigenvalues_add_ne_zero hn hH hreg, ?_, ?_⟩
  · apply (cubicShiftedEquiv hn hH hreg).injective
    rw [cubicShiftedEquiv_apply, map_neg, ContinuousLinearEquiv.apply_symm_apply, hAx]
  · apply (hH.eigenvectorBasis hn).repr.injective
    ext i
    have hcoord : (hH.eigenvectorBasis hn).repr
        ((H + lamStar • ContinuousLinearMap.id ℝ V) dStar) i =
        -(hH.eigenvectorBasis hn).repr gVec i := by
      simp [hAx]
    rw [shifted_eigenvectorBasis_repr hn hH lamStar dStar i, mul_comm] at hcoord
    rw [show ((hH.eigenvectorBasis hn).repr (cubicPseudoInvNeg hn hH lamStar gVec)).ofLp i =
        (hH.eigenvectorBasis hn).repr (cubicPseudoInvNeg hn hH lamStar gVec) i from rfl,
      cubicPseudoInvNeg_repr]
    split_ifs with h0
    · exact absurd h0 (hreg i)
    · rw [← neg_div]
      exact eq_div_of_mul_eq (hreg i) hcoord

/-- **Hard case of Proposition 1**:
when `(σ / 2) * ‖dStar‖ = -λ₁` and `λ₁` is a simple eigenvalue
(`Module.finrank ℝ (Module.End.eigenspace H.toLinearMap λ₁) = 1`), for any nonzero
eigenvector `v₁ ≠ 0` with `H v₁ = λ₁ • v₁`, there exists `α : ℝ` such that
`dStar = cubicPseudoInvNeg hn hH lamStar gVec + α • v₁`,
`‖cubicPseudoInvNeg hn hH lamStar gVec + α • v₁‖ = lamStar / (σ / 2)`, and the roots `t : ℝ` of
`‖cubicPseudoInvNeg hn hH lamStar gVec + t • v₁‖ = lamStar / (σ / 2)` are `t = α ∨ t = -α`
(two distinct roots when `‖cubicPseudoInvNeg ...‖ < ‖dStar‖`, and unique root `0` when equal). -/
theorem cubicSubproblem_hardCase {m : ℕ} (hn : Module.finrank ℝ V = m) (hm : m - 1 < m)
    {gVec : V} {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap)
    {σ : ℝ} (hσ : 0 < σ) {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar)
    (hhard : (σ / 2 : ℝ) * ‖dStar‖ = -hH.eigenvalues hn ⟨m - 1, hm⟩)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace H.toLinearMap (hH.eigenvalues hn ⟨m - 1, hm⟩)) = 1)
    {v₁ : V} (hv₁ : H v₁ = hH.eigenvalues hn ⟨m - 1, hm⟩ • v₁) (hv₁_ne : v₁ ≠ 0) :
    let lamStar := (σ / 2 : ℝ) * ‖dStar‖
    let p := cubicPseudoInvNeg hn hH lamStar gVec
    ∃ α : ℝ,
      dStar = p + α • v₁ ∧
      ‖p + α • v₁‖ = lamStar / (σ / 2 : ℝ) ∧
      (∀ t : ℝ, ‖p + t • v₁‖ = lamStar / (σ / 2 : ℝ) ↔ t = α ∨ t = -α) ∧
      ‖p‖ ≤ ‖dStar‖ ∧
      (‖p‖ < ‖dStar‖ → α ≠ -α) ∧
      (‖p‖ = ‖dStar‖ → α = 0) := by
  intro lamStar p
  let lam1 := hH.eigenvalues hn ⟨m - 1, hm⟩
  set b := hH.eigenvectorBasis hn
  have hfo := cubicSubproblem_firstOrder hH hmin
  have hAx : (H + lamStar • ContinuousLinearMap.id ℝ V) dStar = -gVec :=
    eq_neg_of_add_eq_zero_right hfo
  let w : V := dStar - p
  have hw_coord : ∀ i : Fin m, hH.eigenvalues hn i ≠ lam1 → b.repr w i = 0 := by
    intro i hi
    have hne0 : hH.eigenvalues hn i + lamStar ≠ 0 := by
      intro h0
      apply hi
      dsimp only [lamStar, lam1] at h0
      linarith [hhard]
    have hcoord : b.repr ((H + lamStar • ContinuousLinearMap.id ℝ V) dStar) i = -b.repr gVec i := by
      simp [hAx]
    rw [shifted_eigenvectorBasis_repr hn hH lamStar dStar i, mul_comm] at hcoord
    have hd_i : b.repr dStar i = -(b.repr gVec i / (hH.eigenvalues hn i + lamStar)) := by
      rw [← neg_div]
      exact eq_div_of_mul_eq hne0 hcoord
    have hw_i : (b.repr w).ofLp i = (b.repr dStar).ofLp i - (b.repr p).ofLp i := by
      simp [w, map_sub]
    rw [hw_i, show (b.repr dStar).ofLp i = b.repr dStar i from rfl,
      show (b.repr p).ofLp i = b.repr p i from rfl, hd_i, cubicPseudoInvNeg_repr]
    split_ifs with h0
    · exact absurd h0 hne0
    · ring
  have hw_eig : w ∈ Module.End.eigenspace H.toLinearMap lam1 := by
    rw [← b.sum_repr w]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : hH.eigenvalues hn i = lam1
    · refine Submodule.smul_mem _ _ ?_
      rw [Module.End.mem_eigenspace_iff, ← hi]
      exact hH.apply_eigenvectorBasis hn i
    · rw [hw_coord i hi, zero_smul]
      exact Submodule.zero_mem _
  let u₁ : Module.End.eigenspace H.toLinearMap lam1 :=
    ⟨v₁, Module.End.mem_eigenspace_iff.mpr hv₁⟩
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    exact hv₁_ne (congr_arg Subtype.val h0)
  obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' u₁ hu₁_ne).mp hsimple ⟨w, hw_eig⟩
  have hw_eq : dStar - p = α • v₁ := congr_arg Subtype.val hα.symm
  have hdStar_eq : dStar = p + α • v₁ := (eq_add_of_sub_eq hw_eq).trans (add_comm _ _)
  have horth_pv₁ : ⟪p, v₁⟫_ℝ = 0 := by
    rw [← b.repr.inner_map_map p v₁, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : hH.eigenvalues hn i = lam1
    · have hzero : hH.eigenvalues hn i + lamStar = 0 := by
        dsimp only [lamStar, lam1]
        linarith [hhard]
      have hp_i : (b.repr p).ofLp i = 0 := by
        rw [show (b.repr p).ofLp i = b.repr p i from rfl, cubicPseudoInvNeg_repr]
        split_ifs
        rfl
      simp [hp_i]
    · have hbi_orth : (b.repr v₁).ofLp i = 0 := by
        have hv1_i : (b.repr v₁).ofLp i = ⟪b i, v₁⟫_ℝ := b.repr_apply_apply v₁ i
        have hbi : H (b i) = hH.eigenvalues hn i • b i := hH.apply_eigenvectorBasis hn i
        have hsym_eig : hH.eigenvalues hn i * ⟪b i, v₁⟫_ℝ = lam1 * ⟪b i, v₁⟫_ℝ := by
          calc
            hH.eigenvalues hn i * ⟪b i, v₁⟫_ℝ
                = ⟪hH.eigenvalues hn i • b i, v₁⟫_ℝ := by
                  rw [inner_smul_left, RCLike.conj_to_real]
            _ = ⟪H (b i), v₁⟫_ℝ := by rw [hbi]
            _ = ⟪b i, H v₁⟫_ℝ := hH (b i) v₁
            _ = ⟪b i, lam1 • v₁⟫_ℝ := by rw [hv₁]
            _ = lam1 * ⟪b i, v₁⟫_ℝ := inner_smul_right _ _ _
        have hmul0 : (hH.eigenvalues hn i - lam1) * ⟪b i, v₁⟫_ℝ = 0 := by linarith
        have hinner0 : ⟪b i, v₁⟫_ℝ = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hi)
        exact hv1_i.trans hinner0
      simp [hbi_orth]
  have hnorm_formula : ∀ t : ℝ, ‖p + t • v₁‖ ^ 2 = ‖p‖ ^ 2 + t ^ 2 * ‖v₁‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, horth_pv₁]
    have habs : (|t| * ‖v₁‖) ^ 2 = t ^ 2 * ‖v₁‖ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have hhalf_pos : 0 < σ / 2 := half_pos hσ
  have hnorm_dStar : ‖dStar‖ = lamStar / (σ / 2 : ℝ) := by
    dsimp only [lamStar]
    field_simp [hhalf_pos.ne']
  have hv₁_sq_pos : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁_ne)
  have hdStar_sq : ‖dStar‖ ^ 2 = ‖p‖ ^ 2 + α ^ 2 * ‖v₁‖ ^ 2 := by
    rw [hdStar_eq, hnorm_formula α]
  refine ⟨α, hdStar_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdStar_eq, hnorm_dStar]
  · intro t
    rw [← hnorm_dStar, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      hnorm_formula t, hdStar_sq]
    constructor
    · intro heq
      have htsq : t ^ 2 = α ^ 2 :=
        mul_right_cancel₀ hv₁_sq_pos.ne' (by linarith)
      exact sq_eq_sq_iff_eq_or_eq_neg.mp htsq
    · rintro (rfl | rfl) <;> ring
  · have hsq_le : ‖p‖ ^ 2 ≤ ‖dStar‖ ^ 2 := by
      have : 0 ≤ α ^ 2 * ‖v₁‖ ^ 2 := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg p) (norm_nonneg dStar)).mp hsq_le
  · intro hp_lt hneg
    have hα0 : α = 0 := by linarith
    rw [hα0, zero_pow two_ne_zero, zero_mul, add_zero] at hdStar_sq
    have heq : ‖dStar‖ = ‖p‖ :=
      (sq_eq_sq₀ (norm_nonneg dStar) (norm_nonneg p)).mp hdStar_sq
    linarith
  · intro hp_eq
    have hmul0 : α ^ 2 * ‖v₁‖ ^ 2 = 0 := by
      rw [hp_eq] at hdStar_sq
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right hv₁_sq_pos.ne')

/-- **Spectral closed-form characterization of global minimizers (Proposition 1)**:
combines the eigenvalue lower bound `-((σ / 2) * ‖dStar‖) ≤ λ₁`, first-order system
`(H + ((σ / 2) * ‖dStar‖) • id) dStar = -gVec`, non-degenerate unique solution, and
simple-eigenvalue hard-case characterization. -/
theorem cubicSubproblem_solution {m : ℕ} (hn : Module.finrank ℝ V = m) (hm : m - 1 < m)
    {gVec : V} {H : V →L[ℝ] V} (hH : LinearMap.IsSymmetric H.toLinearMap)
    {σ : ℝ} (hσ : 0 < σ) {dStar : V} (hmin : IsCubicSubproblemMin gVec H σ dStar) :
    let lam1 := hH.eigenvalues hn ⟨m - 1, hm⟩;
    let lamStar := (σ / 2 : ℝ) * ‖dStar‖;
    -lamStar ≤ lam1 ∧
      (H + lamStar • ContinuousLinearMap.id ℝ V) dStar = -gVec ∧
      ((hlt : -lam1 < lamStar) →
        Function.Bijective (H + lamStar • ContinuousLinearMap.id ℝ V) ∧
          dStar =
            -(cubicShiftedEquiv hn hH
              (shifted_eigenvalues_ne_zero_of_min_lt hn hm hH hlt)).symm gVec) ∧
      (lamStar = -lam1 →
        Module.finrank ℝ (Module.End.eigenspace H.toLinearMap lam1) = 1 →
        ∀ v₁ : V, H v₁ = lam1 • v₁ → v₁ ≠ 0 →
          ∃ α : ℝ,
            dStar = cubicPseudoInvNeg hn hH lamStar gVec + α • v₁ ∧
            ‖cubicPseudoInvNeg hn hH lamStar gVec + α • v₁‖ = lamStar / (σ / 2 : ℝ)) := by
  intro lam1 lamStar
  refine ⟨cubicSubproblem_minEigenvalue_le hn hm hH hσ.le hmin,
    eq_neg_of_add_eq_zero_right (cubicSubproblem_firstOrder hH hmin), ?_, ?_⟩
  · intro hlt
    obtain ⟨hbij, hsol, _⟩ := cubicSubproblem_nondegenerate hn hm hH hmin hlt
    exact ⟨hbij, hsol⟩
  · intro hhard hsimple v₁ hv₁ hv₁_ne
    obtain ⟨α, hsol, hnorm, _, _, _, _⟩ :=
      cubicSubproblem_hardCase hn hm hH hσ hmin hhard hsimple hv₁ hv₁_ne
    exact ⟨α, hsol, hnorm⟩

end SpectralCharacterization

/-! ### Errata Counterexample for Non-Simple Smallest Eigenvalue -/

section Errata

/-- **Counterexample to the unguarded hard-case eigenvector claim in Proposition 1**: on
`EuclideanSpace ℝ (Fin 2)` with `H = -id`, `gVec = 0`, and
`σ = 2`, the smallest eigenvalue `λ₁ = -1` has multiplicity `2`; `dStar = e₁` is a global
minimizer in the hard case `(2 / 2) * ‖dStar‖ = 1 = -(-1)`, `v₁ = e₀` is a nonzero eigenvector
with `H v₁ = (-1) • v₁`, and `-(H + I)† 0 = 0`, yet `dStar ≠ 0 + α • v₁` for all `α : ℝ`. -/
theorem errata_cubic_solution_nonsimple_eigenvalue :
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let dStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsCubicSubproblemMin 0 H 2 dStar ∧
      H v₁ = (-1 : ℝ) • v₁ ∧
      v₁ ≠ 0 ∧
      (2 / 2 : ℝ) * ‖dStar‖ = -(-1 : ℝ) ∧
      ∀ α : ℝ, dStar ≠ 0 + α • v₁ := by
  intro H v₁ dStar
  have hdStar_norm : ‖dStar‖ = 1 := by
    simp [dStar]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [cubicSubproblemObj_def, cubicSubproblemObj_def]
    have hdStar_val : ⟪(0 : EuclideanSpace ℝ (Fin 2)), dStar⟫_ℝ +
        (1 / 2 : ℝ) * ⟪H dStar, dStar⟫_ℝ + (2 / 6 : ℝ) * ‖dStar‖ ^ 3 = -(1 / 6 : ℝ) := by
      simp only [H, neg_apply, ContinuousLinearMap.id_apply, inner_zero_left, inner_neg_left,
        real_inner_self_eq_norm_sq, hdStar_norm]
      norm_num
    have hd_val : ⟪(0 : EuclideanSpace ℝ (Fin 2)), d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ + (2 / 6 : ℝ) * ‖d‖ ^ 3 =
        -(1 / 2 : ℝ) * ‖d‖ ^ 2 + (1 / 3 : ℝ) * ‖d‖ ^ 3 := by
      simp only [H, neg_apply, ContinuousLinearMap.id_apply, inner_zero_left, inner_neg_left,
        real_inner_self_eq_norm_sq]
      ring
    rw [hdStar_val, hd_val]
    have hpoly : 0 ≤ (‖d‖ - 1) ^ 2 * (2 * ‖d‖ + 1) := by
      have : 0 ≤ ‖d‖ := norm_nonneg d
      positivity
    linarith [show (‖d‖ - 1) ^ 2 * (2 * ‖d‖ + 1) = 2 * ‖d‖ ^ 3 - 3 * ‖d‖ ^ 2 + 1 by ring]
  · simp [H]
  · intro hv0
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hv0
    simp [v₁] at h0
  · rw [hdStar_norm]
    norm_num
  · intro α hα
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hα
    simp [dStar, v₁] at h1

end Errata

end Papers.arxiv_2606_24600
