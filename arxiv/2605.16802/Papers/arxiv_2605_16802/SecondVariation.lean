module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16802.PenalizedDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second Variation of Penalized Distance and Gromov's Mean Curvature Theorem

This module formalizes under standard Lean axioms the second-variation distance Hessian
computation (`prodSubmanifoldHessian_dist_eq`), the quadratic remainder bounds
(`dist_hessian_remainder_nonneg`, `dist_hessian_remainder_le_mul_sq`,
`dist_hessian_remainder_bounds`, `(1.7)`), the square-root distance Hessian upper bound
(`prodSubmanifoldHessian_sqrt_dist_le`, `(1.10)`), and the summed mean-curvature inequality
(`sum_meanCurvature_le_of_isMinOn`, `(1.13)`) of `arXiv:2605.16802` (`MC.tex`, Section 1), and then
completes the proof of the main theorem (`inf_meanCurvature_eq_zero`): for any connected unbounded
`C^2` mean-convex domain `X ⊆ ℝⁿ` with disconnected boundary `frontier X`, the infimum of the
mean curvature on every connected boundary component `S ⊂ frontier X` is `0`.

## Main declarations

* `Papers.arxiv_2605_16802.prodSubmanifoldHessian_dist_eq`:
  product submanifold Hessian formula for Euclidean distance `dist p q`.
* `Papers.arxiv_2605_16802.dist_hessian_remainder_nonneg`,
  `Papers.arxiv_2605_16802.dist_hessian_remainder_le_mul_sq`,
  `Papers.arxiv_2605_16802.dist_hessian_remainder_bounds`:
  nonnegativity and `C ^ 2 * ε ^ 2` upper bound on the quadratic distance-Hessian remainder `Q`.
* `Papers.arxiv_2605_16802.prodSubmanifoldHessian_sqrt_dist_le`:
  product submanifold Hessian upper bound for `√(dist p q)`.
* `Papers.arxiv_2605_16802.sum_meanCurvature_le_of_isMinOn`:
  summed second-variation mean-curvature upper bound along minimizing pairs.
* `Papers.arxiv_2605_16802.not_exists_pos_le_meanCurvature`:
  contradiction from a uniform positive lower bound `0 < c ≤ H` on a connected component `S`.
* `Papers.arxiv_2605_16802.inf_meanCurvature_eq_zero`:
  main theorem — `sInf (meanCurvature X '' S) = 0` for every connected component `S ⊆ frontier X`.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 0 and Section 1 (`\label{lem:Hessofr}`,
  `\eqref{eq:KEY01}` (`(1.7)`), `\eqref{eq:temp02}` (`(1.8)`), `\eqref{eq:temp03}` (`(1.9)`),
  `\eqref{eq:H01}` (`(1.10)`), `\eqref{eq:H02}` (`(1.11)`), `\eqref{eq:H03}` (`(1.12)`), and
  `\eqref{eq:Main}` (`(1.13)`)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Filter Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

private lemma hasFDerivAt_dist_prod {n : ℕ} {x y : Euc[n]} (hne : x ≠ y) :
    HasFDerivAt (fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2)
      ((innerSL ℝ (-unitVec x y)).comp (ContinuousLinearMap.fst ℝ Euc[n] Euc[n]) +
        (innerSL ℝ (unitVec x y)).comp (ContinuousLinearMap.snd ℝ Euc[n] Euc[n])) (x, y) := by
  have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : HasFDerivAt (fun p : Euc[n] × Euc[n] ↦ ‖p.1 - p.2‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.fst ℝ Euc[n] Euc[n] -
          ContinuousLinearMap.snd ℝ Euc[n] Euc[n])) (x, y) := by
    have hdiff : HasFDerivAt (fun p : Euc[n] × Euc[n] ↦ p.1 - p.2)
        (ContinuousLinearMap.fst ℝ Euc[n] Euc[n] -
          ContinuousLinearMap.snd ℝ Euc[n] Euc[n]) (x, y) :=
      (ContinuousLinearMap.fst ℝ Euc[n] Euc[n]).hasFDerivAt.sub
        (ContinuousLinearMap.snd ℝ Euc[n] Euc[n]).hasFDerivAt
    have h1 := hdiff.norm_sq
    refine h1.congr_fderiv ?_
    ext p
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
        smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, sub_zero]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
        smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, zero_sub,
        inner_neg_right]
  have h1 := hsq.sqrt (pow_ne_zero 2 hR_pos.ne')
  have heq : (fun p : Euc[n] × Euc[n] ↦ √(‖p.1 - p.2‖ ^ 2)) = fun p ↦ dist p.1 p.2 := by
    ext p; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext p
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), unitVec_def,
      sub_zero, inner_zero_right, add_zero]
    have heq_norm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hxy : x - y = -(y - x) := (neg_sub y x).symm
    rw [heq_norm, hxy, inner_neg_left, inner_neg_left, real_inner_smul_left]
    field_simp [hR_pos.ne']
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), unitVec_def,
      zero_sub, inner_zero_right, zero_add, inner_neg_right]
    have heq_norm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hxy : x - y = -(y - x) := (neg_sub y x).symm
    rw [heq_norm, hxy, inner_neg_left, real_inner_smul_left]
    field_simp [hR_pos.ne']

/-- Formula for the product submanifold Hessian of Euclidean distance `r(p, q) = dist p q` along
`frontier X × frontier X`: for distinct boundary points `x ≠ y` and tangent vectors
`v ∈ tangentSpace X x`, `w ∈ tangentSpace X y`,
`prodSubmanifoldHessian X (fun p ↦ dist p.1 p.2) x y (v, w) (v, w) = Q - a * h(v, v) - b * h(w, w)`,
where `Q = (‖v - w‖² - ⟪v - w, unitVec x y⟫²) / dist x y`,
`a = ⟪unitVec x y, -outwardUnitNormal X x⟫`, and `b = ⟪unitVec y x, -outwardUnitNormal X y⟫`. -/
theorem prodSubmanifoldHessian_dist_eq {n : ℕ} {X : Set Euc[n]} {x y v w : Euc[n]}
    (hne : x ≠ y) (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y) :
    prodSubmanifoldHessian X (fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2) x y (v, w) (v, w) =
      (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y -
        ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
        ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hR_norm : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  let r : Euc[n] × Euc[n] → ℝ := fun p ↦ dist p.1 p.2
  have hr_at : ContDiffAt ℝ 2 r (x, y) := contDiffAt_dist_prod hne
  have hfd_left : fderiv ℝ (fun p ↦ r (p, y)) x (outwardUnitNormal X x) =
      ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ := by
    have h1 : HasFDerivAt (fun p : Euc[n] ↦ (p, y))
        ((ContinuousLinearMap.id ℝ Euc[n]).prod (0 : Euc[n] →L[ℝ] Euc[n])) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have h := (hasFDerivAt_dist_prod hne).comp x h1
    change fderiv ℝ ((fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2) ∘ fun p ↦ (p, y)) x
      (outwardUnitNormal X x) = _
    rw [h.fderiv]
    simp [inner_neg_right, real_inner_comm]
  have hfd_right : fderiv ℝ (fun q ↦ r (x, q)) y (outwardUnitNormal X y) =
      ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ := by
    have h1 : HasFDerivAt (fun q : Euc[n] ↦ (x, q))
        ((0 : Euc[n] →L[ℝ] Euc[n]).prod (ContinuousLinearMap.id ℝ Euc[n])) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have h := (hasFDerivAt_dist_prod hne).comp y h1
    change fderiv ℝ ((fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2) ∘ fun q ↦ (x, q)) y
      (outwardUnitNormal X y) = _
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_zero_right, zero_add]
    rw [unitVec_symm x y, inner_neg_left, inner_neg_right, real_inner_comm, neg_neg]
  have hsecond : fderiv ℝ (fderiv ℝ r) (x, y) (v, w) (v, w) =
      (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y := by
    let γ : ℝ → Euc[n] × Euc[n] := fun t ↦ (x + t • v, y + t • w)
    have hγ0 : γ 0 = (x, y) := by simp [γ]
    have hγ' : ∀ t : ℝ, HasDerivAt γ (v, w) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have h2 : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add y
      exact h1.prodMk h2
    let f : ℝ → ℝ := fun t ↦ √(‖(x - y) + t • (v - w)‖ ^ 2)
    have hf_eq : r ∘ γ = f := by
      ext t
      have hsub : (x + t • v) - (y + t • w) = (x - y) + t • (v - w) := by module
      simp only [Function.comp_apply, r, γ, dist_eq_norm, hsub, f, Real.sqrt_sq (norm_nonneg _)]
    have h_f0 : deriv (deriv f) 0 = fderiv ℝ (fderiv ℝ r) (x, y) (v, w) (v, w) := by
      have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ),
          deriv (r ∘ γ) t = (fderiv ℝ r (γ t)) (v, w) := by
        have hdiff_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ r p :=
          (hr_at.eventually (by norm_num)).mp
            (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by norm_num))
        filter_upwards [(hγ' 0).continuousAt.eventually (hγ0 ▸ hdiff_ev)] with t ht
        exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ' t)).deriv
      have hd2 : HasDerivAt (fun t ↦ (fderiv ℝ r (γ t)) (v, w))
          (fderiv ℝ (fderiv ℝ r) (x, y) (v, w) (v, w)) 0 := by
        have hfd2 : HasFDerivAt (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) (x, y)) (γ 0) :=
          hγ0.symm ▸ ((hr_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        exact ((hfd2.comp_hasDerivAt 0 (hγ' 0)).clm_apply (hasDerivAt_const 0 (v, w))).congr_deriv
          (by simp)
      have heq_f : deriv f = deriv (r ∘ γ) := by rw [hf_eq]
      rw [heq_f, (hd2.congr_of_eventuallyEq hd1).deriv]
    rw [← h_f0]
    let g : ℝ → ℝ := fun t ↦ ‖(x - y) + t • (v - w)‖ ^ 2
    have hg0 : g 0 = dist x y ^ 2 := by simp [g, dist_eq_norm]
    have hg_eq : ∀ t : ℝ, g t = ‖x - y‖ ^ 2 + 2 * t * ⟪x - y, v - w⟫_ℝ + t ^ 2 * ‖v - w‖ ^ 2 :=
      fun t ↦ by
        dsimp [g]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    have hg_d : ∀ t : ℝ, HasDerivAt g (2 * ⟪x - y, v - w⟫_ℝ + 2 * t * ‖v - w‖ ^ 2) t := fun t ↦ by
      have hg_fun : g = fun s ↦ ‖x - y‖ ^ 2 + 2 * s * ⟪x - y, v - w⟫_ℝ + s ^ 2 * ‖v - w‖ ^ 2 :=
        funext hg_eq
      rw [hg_fun]
      have h1 := ((hasDerivAt_const t (‖x - y‖ ^ 2)).add
        (((hasDerivAt_id t).const_mul 2).mul_const ⟪x - y, v - w⟫_ℝ)).add
        ((hasDerivAt_pow 2 t).mul_const (‖v - w‖ ^ 2))
      refine h1.congr_deriv ?_
      simp
    have hg_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t := by
      have hg_cont : Continuous g := by
        rw [show g = fun s ↦ ‖x - y‖ ^ 2 + 2 * s * ⟪x - y, v - w⟫_ℝ + s ^ 2 * ‖v - w‖ ^ 2
          from funext hg_eq]
        fun_prop
      exact hg_cont.continuousAt.eventually (Ioi_mem_nhds (by rw [hg0]; positivity))
    have hf_d_ev : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t ↦
        (⟪x - y, v - w⟫_ℝ + t * ‖v - w‖ ^ 2) / √(g t) := by
      filter_upwards [hg_pos_ev] with t hgt
      have hd_sqrt := (hg_d t).sqrt hgt.ne'
      change deriv (fun s ↦ √(g s)) t = _
      rw [hd_sqrt.deriv]
      ring
    have hq_d : HasDerivAt (fun t ↦ (⟪x - y, v - w⟫_ℝ + t * ‖v - w‖ ^ 2) / √(g t))
        ((‖v - w‖ ^ 2 * √(g 0) -
            (⟪x - y, v - w⟫_ℝ + 0 * ‖v - w‖ ^ 2) * (⟪x - y, v - w⟫_ℝ / √(g 0))) /
          (√(g 0)) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ ⟪x - y, v - w⟫_ℝ + t * ‖v - w‖ ^ 2) (‖v - w‖ ^ 2) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (‖v - w‖ ^ 2)).const_add ⟪x - y, v - w⟫_ℝ
        exact h.congr_deriv (by simp)
      have hden : HasDerivAt (fun t : ℝ ↦ √(g t))
          ((2 * ⟪x - y, v - w⟫_ℝ + 2 * 0 * ‖v - w‖ ^ 2) / (2 * √(g 0))) 0 :=
        (hg_d 0).sqrt (by rw [hg0]; positivity)
      have hden' : HasDerivAt (fun t : ℝ ↦ √(g t)) (⟪x - y, v - w⟫_ℝ / √(g 0)) 0 := by
        refine hden.congr_deriv ?_; ring
      exact hnum.div hden' (Real.sqrt_pos.mpr (by rw [hg0]; positivity)).ne'
    rw [(hq_d.congr_of_eventuallyEq hf_d_ev).deriv, hg0, Real.sqrt_sq hR_pos.le]
    have hinner_sq : ⟪x - y, v - w⟫_ℝ ^ 2 = (dist x y) ^ 2 * ⟪v - w, unitVec x y⟫_ℝ ^ 2 := by
      have h1 : x - y = -dist x y • unitVec x y := by
        simp only [unitVec_def, hR_norm]
        have hne_R : dist x y ≠ 0 := hR_pos.ne'
        rw [smul_smul, neg_mul, mul_inv_cancel₀ hne_R, neg_one_smul, neg_sub]
      rw [h1, neg_smul, inner_neg_left, real_inner_smul_left, real_inner_comm (unitVec x y)]
      ring
    have hsq_split : (⟪x - y, v - w⟫_ℝ + 0 * ‖v - w‖ ^ 2) * (⟪x - y, v - w⟫_ℝ / dist x y) =
        ⟪x - y, v - w⟫_ℝ ^ 2 / dist x y := by ring
    rw [hsq_split, hinner_sq]
    field_simp [hR_pos.ne']
  rw [prodSubmanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hv,
    tangentialProj_eq_self_of_mem_tangentSpace hw, hsecond, hfd_left, hfd_right]
  ring

/-- Nonnegativity of the quadratic remainder term in the Euclidean distance Hessian: for
distinct points `x ≠ y` in `ℝⁿ` and any vectors `v, w ∈ ℝⁿ`,
`0 ≤ (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y`. -/
theorem dist_hessian_remainder_nonneg {n : ℕ} {x y v w : Euc[n]} (hne : x ≠ y) :
    0 ≤ (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hcs : ⟪v - w, unitVec x y⟫_ℝ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    calc ⟪v - w, unitVec x y⟫_ℝ ^ 2 = |⟪v - w, unitVec x y⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v - w‖ * ‖unitVec x y‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖v - w‖ ^ 2 := by rw [norm_unitVec hne, mul_one]
  exact div_nonneg (sub_nonneg.mpr hcs) hR_pos.le

/-- Upper bound on the quadratic remainder term in the Euclidean distance Hessian: for distinct
points `x ≠ y` in `ℝⁿ` and vectors `v, w ∈ ℝⁿ` satisfying `‖v - w‖ ≤ C * ε * √(dist x y)`,
`(‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y ≤ C ^ 2 * ε ^ 2`. -/
theorem dist_hessian_remainder_le_mul_sq {n : ℕ} {x y v w : Euc[n]} {C ε : ℝ}
    (hne : x ≠ y) (hvw : ‖v - w‖ ≤ C * ε * √(dist x y)) :
    (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y ≤ C ^ 2 * ε ^ 2 := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hnum : ‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2 ≤ (C * ε * √(dist x y)) ^ 2 := by
    have hsq : ‖v - w‖ ^ 2 ≤ (C * ε * √(dist x y)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvw 2
    linarith [sq_nonneg ⟪v - w, unitVec x y⟫_ℝ]
  calc (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y
      ≤ (C * ε * √(dist x y)) ^ 2 / dist x y :=
        div_le_div_of_nonneg_right hnum hR_pos.le
    _ = C ^ 2 * ε ^ 2 * (√(dist x y) ^ 2) / dist x y := by ring
    _ = C ^ 2 * ε ^ 2 * dist x y / dist x y := by rw [Real.sq_sqrt hR_pos.le]
    _ = C ^ 2 * ε ^ 2 := mul_div_cancel_right₀ _ hR_pos.ne'

/-- Two-sided bounds on the quadratic remainder term in the Euclidean distance Hessian: for
distinct points `x ≠ y` in `ℝⁿ` and vectors `v, w ∈ ℝⁿ` satisfying
`‖v - w‖ ≤ C * ε * √(dist x y)`, the quantity
`(‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y` lies in `[0, C ^ 2 * ε ^ 2]`. -/
theorem dist_hessian_remainder_bounds {n : ℕ} {x y v w : Euc[n]} {C ε : ℝ}
    (hne : x ≠ y) (hvw : ‖v - w‖ ≤ C * ε * √(dist x y)) :
    0 ≤ (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y ∧
      (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y ≤ C ^ 2 * ε ^ 2 :=
  ⟨dist_hessian_remainder_nonneg hne, dist_hessian_remainder_le_mul_sq hne hvw⟩

/-- Upper bound on the product submanifold Hessian of `√(dist p.1 p.2)` along
`frontier X × frontier X`: for distinct points `x ≠ y` and tangent vectors
`v ∈ tangentSpace X x`, `w ∈ tangentSpace X y`, discarding the nonpositive radial square term gives
`prodSubmanifoldHessian X (fun p ↦ √(dist p.1 p.2)) x y (v, w) (v, w) ≤`
`(2 * √(dist x y))⁻¹ * (Q - a * h(v, v) - b * h(w, w))`, where
`Q = (‖v - w‖² - ⟪v - w, unitVec x y⟫²) / dist x y`, `a = ⟪unitVec x y, -outwardUnitNormal X x⟫`,
and `b = ⟪unitVec y x, -outwardUnitNormal X y⟫`. -/
theorem prodSubmanifoldHessian_sqrt_dist_le {n : ℕ} {X : Set Euc[n]} {x y v w : Euc[n]}
    (hne : x ≠ y) (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y) :
    prodSubmanifoldHessian X (fun p : Euc[n] × Euc[n] ↦ √(dist p.1 p.2)) x y (v, w) (v, w) ≤
      (2 * √(dist x y))⁻¹ *
        ((‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y -
          ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
          ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  let r : Euc[n] × Euc[n] → ℝ := fun p ↦ dist p.1 p.2
  have hr_at : ContDiffAt ℝ 2 r (x, y) := contDiffAt_dist_prod hne
  have hr_diff : DifferentiableAt ℝ r (x, y) := hr_at.differentiableAt (by norm_num)
  have hdr_at : DifferentiableAt ℝ (fderiv ℝ r) (x, y) :=
    ((hr_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hfd_sqrt : fderiv ℝ (fun p ↦ √(r p)) =ᶠ[𝓝 (x, y)]
      fun p ↦ (2 * √(r p))⁻¹ • fderiv ℝ r p := by
    have hr_pos_ev : ∀ᶠ p in 𝓝 (x, y), 0 < r p :=
      hr_diff.continuousAt.eventually (Ioi_mem_nhds hR_pos)
    filter_upwards [hr_pos_ev, hr_at.eventually (by norm_num)] with p hp hpr
    have h1 : HasFDerivAt (fun q ↦ √(r q)) ((2 * √(r p))⁻¹ • fderiv ℝ r p) p := by
      simpa [one_div] using ((hpr.differentiableAt (by norm_num)).hasFDerivAt).sqrt hp.ne'
    exact h1.fderiv
  have h2_eq : fderiv ℝ (fderiv ℝ (fun p ↦ √(r p))) (x, y) (v, w) (v, w) =
      (2 * √(dist x y))⁻¹ * fderiv ℝ (fderiv ℝ r) (x, y) (v, w) (v, w) -
        (4 * (dist x y) ^ ((3 : ℝ) / 2))⁻¹ * (fderiv ℝ r (x, y) (v, w)) ^ 2 := by
    rw [hfd_sqrt.fderiv_eq]
    have hinv_d : HasFDerivAt (fun p ↦ (2 * √(r p))⁻¹)
        (-((2 * √(r (x, y))) ^ 2)⁻¹ • ((√(r (x, y)))⁻¹ • fderiv ℝ r (x, y))) (x, y) := by
      have hsq : HasFDerivAt (fun p ↦ √(r p)) ((2 * √(r (x, y)))⁻¹ • fderiv ℝ r (x, y)) (x, y) := by
        simpa [one_div] using hr_diff.hasFDerivAt.sqrt hR_pos.ne'
      have h2 := hsq.const_mul (2 : ℝ)
      have h3 := (hasFDerivAt_inv (𝕜 := ℝ) (by positivity : 2 * √(r (x, y)) ≠ 0)).comp (x, y) h2
      refine h3.congr_fderiv ?_
      ext u
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
        have hsq_pos : √(r (x, y)) ≠ 0 := Real.sqrt_ne_zero'.mpr hR_pos
        field_simp [hsq_pos]
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
        have hsq_pos : √(r (x, y)) ≠ 0 := Real.sqrt_ne_zero'.mpr hR_pos
        field_simp [hsq_pos]
    have hsmul := hinv_d.smul hdr_at.hasFDerivAt
    have hsmul_eq : (fun p ↦ (2 * √(r p))⁻¹ • fderiv ℝ r p) =
        ((fun p ↦ (2 * √(r p))⁻¹) • fderiv ℝ r) := rfl
    rw [hsmul_eq, hsmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hpow : (dist x y) ^ ((3 : ℝ) / 2) = dist x y * √(dist x y) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hR_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    change (2 * √(r (x, y)))⁻¹ * ((fderiv ℝ (fderiv ℝ r) (x, y)) (v, w)) (v, w) +
        -((2 * √(r (x, y))) ^ 2)⁻¹ * ((√(r (x, y)))⁻¹ * (fderiv ℝ r (x, y)) (v, w)) *
          (fderiv ℝ r (x, y)) (v, w) = _
    rw [hpow]
    have hreq : r (x, y) = dist x y := rfl
    rw [hreq]
    have hsq_pos' : √(dist x y) ≠ 0 := Real.sqrt_ne_zero'.mpr hR_pos
    field_simp [hR_pos.ne', hsq_pos']
    rw [Real.sq_sqrt hR_pos.le]
    ring
  have h1_left : fderiv ℝ (fun p ↦ √(r (p, y))) x (outwardUnitNormal X x) =
      (2 * √(dist x y))⁻¹ * fderiv ℝ (fun p ↦ r (p, y)) x (outwardUnitNormal X x) := by
    have hrp : DifferentiableAt ℝ (fun p ↦ r (p, y)) x :=
      DifferentiableAt.comp x (g := r) hr_diff
        (differentiableAt_id.prodMk (differentiableAt_const y))
    have h1 := hrp.hasFDerivAt.sqrt hR_pos.ne'
    change fderiv ℝ (fun p ↦ √(r (p, y))) x (outwardUnitNormal X x) = _
    rw [h1.fderiv]
    simp only [smul_apply, smul_eq_mul, one_div]
    rfl
  have h1_right : fderiv ℝ (fun q ↦ √(r (x, q))) y (outwardUnitNormal X y) =
      (2 * √(dist x y))⁻¹ * fderiv ℝ (fun q ↦ r (x, q)) y (outwardUnitNormal X y) := by
    have hrq : DifferentiableAt ℝ (fun q ↦ r (x, q)) y :=
      DifferentiableAt.comp y (g := r) hr_diff
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have h1 := hrq.hasFDerivAt.sqrt hR_pos.ne'
    change fderiv ℝ (fun q ↦ √(r (x, q))) y (outwardUnitNormal X y) = _
    rw [h1.fderiv]
    simp only [smul_apply, smul_eq_mul, one_div]
    rfl
  rw [prodSubmanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hv,
    tangentialProj_eq_self_of_mem_tangentSpace hw, h2_eq, h1_left, h1_right,
    ← prodSubmanifoldHessian_dist_eq hne hv hw, prodSubmanifoldHessian_def,
    tangentialProj_eq_self_of_mem_tangentSpace hv,
    tangentialProj_eq_self_of_mem_tangentSpace hw]
  have hnonneg : 0 ≤ (4 * (dist x y) ^ ((3 : ℝ) / 2))⁻¹ * (fderiv ℝ r (x, y) (v, w)) ^ 2 := by
    positivity
  linarith

private lemma deriv_deriv_penaltyPhi_line {n : ℕ} (z u : Euc[n]) :
    deriv (deriv (fun t : ℝ ↦ penaltyPhi (z + t • u))) 0 =
      fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) z u u := by
  let σ : ℝ → Euc[n] := fun t ↦ z + t • u
  have hσ0 : σ 0 = z := by simp [σ]
  have hσ' : ∀ t : ℝ, HasDerivAt σ u t := fun t ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s • u) ((1 : ℝ) • u) t :=
      (hasDerivAt_id t).smul_const u
    simpa [σ] using h.const_add z
  have h1 : deriv (penaltyPhi ∘ σ) = fun t ↦ (fderiv ℝ (penaltyPhi (n := n)) (σ t)) u :=
    funext fun t ↦
      (((contDiff_penaltyPhi.differentiable (by simp) (σ t)).hasFDerivAt).comp_hasDerivAt
        t (hσ' t)).deriv
  have h2 : HasDerivAt (fun t ↦ (fderiv ℝ (penaltyPhi (n := n)) (σ t)) u)
      (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) z u u) 0 := by
    have hfd2 : HasFDerivAt (fderiv ℝ (penaltyPhi (n := n)))
        (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) z) (σ 0) := by
      rw [hσ0]
      exact ((contDiff_penaltyPhi.fderiv_right (by norm_num)).differentiable
        one_ne_zero z).hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ (penaltyPhi (n := n)) (σ t))
        (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) z u) 0 :=
      hfd2.comp_hasDerivAt 0 (hσ' 0)
    simpa using hcomp.clm_apply (hasDerivAt_const 0 u)
  have hcomp_eq : (fun t : ℝ ↦ penaltyPhi (z + t • u)) = penaltyPhi ∘ σ := rfl
  rw [hcomp_eq, h1, h2.deriv]

private lemma fderiv_fderiv_add_penaltyPhi {n : ℕ} (ε : ℝ) (x y v w : Euc[n]) :
    fderiv ℝ (fderiv ℝ (fun p : Euc[n] × Euc[n] ↦ ε * (penaltyPhi p.1 + penaltyPhi p.2)))
        (x, y) (v, w) (v, w) =
      ε * (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) x v v +
        fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) y w w) := by
  let G : Euc[n] × Euc[n] → ℝ := fun p ↦ ε * (penaltyPhi p.1 + penaltyPhi p.2)
  have hG_cd : ContDiff ℝ 2 G :=
    (contDiff_const.mul ((contDiff_penaltyPhi.comp contDiff_fst).add
      (contDiff_penaltyPhi.comp contDiff_snd))).of_le (by simp)
  let γ : ℝ → Euc[n] × Euc[n] := fun t ↦ (x + t • v, y + t • w)
  have hγ0 : γ 0 = (x, y) := by simp [γ]
  have hγ' : ∀ t : ℝ, HasDerivAt γ (v, w) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    exact h1.prodMk h2
  have hd1 : ∀ t : ℝ, deriv (G ∘ γ) t = (fderiv ℝ G (γ t)) (v, w) := fun t ↦
    (((hG_cd.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ' t)).deriv
  have hd2 : HasDerivAt (fun t ↦ (fderiv ℝ G (γ t)) (v, w))
      (fderiv ℝ (fderiv ℝ G) (x, y) (v, w) (v, w)) 0 := by
    have hfd2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (x, y)) (γ 0) := by
      rw [hγ0]
      exact ((hG_cd.fderiv_right (by norm_num)).differentiable one_ne_zero (x, y)).hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ G (γ t)) (fderiv ℝ (fderiv ℝ G) (x, y) (v, w)) 0 :=
      hfd2.comp_hasDerivAt 0 (hγ' 0)
    simpa using hcomp.clm_apply (hasDerivAt_const 0 (v, w))
  have h_eq1 : deriv (deriv (G ∘ γ)) 0 = fderiv ℝ (fderiv ℝ G) (x, y) (v, w) (v, w) := by
    rw [show deriv (G ∘ γ) = fun t ↦ (fderiv ℝ G (γ t)) (v, w) from funext hd1]
    exact hd2.deriv
  let ψ₁ : ℝ → ℝ := fun t ↦ penaltyPhi (x + t • v)
  let ψ₂ : ℝ → ℝ := fun t ↦ penaltyPhi (y + t • w)
  have hψ1_cd : ContDiff ℝ ∞ ψ₁ :=
    contDiff_penaltyPhi.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hψ2_cd : ContDiff ℝ ∞ ψ₂ :=
    contDiff_penaltyPhi.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd1' : deriv (G ∘ γ) = fun t ↦ ε * (deriv ψ₁ t + deriv ψ₂ t) := by
    ext t
    have hdψ1 : HasDerivAt ψ₁ (deriv ψ₁ t) t :=
      (hψ1_cd.differentiable (by simp) t).hasDerivAt
    have hdψ2 : HasDerivAt ψ₂ (deriv ψ₂ t) t :=
      (hψ2_cd.differentiable (by simp) t).hasDerivAt
    have hsum_d : HasDerivAt (fun s ↦ ψ₁ s + ψ₂ s) (deriv ψ₁ t + deriv ψ₂ t) t :=
      hdψ1.add hdψ2
    exact (hsum_d.const_mul ε).deriv
  have hψ1'_cd : ContDiff ℝ ∞ (deriv ψ₁) := by
    have hσ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have heq : deriv ψ₁ = fun t ↦ (fderiv ℝ (penaltyPhi (n := n)) (x + t • v)) v :=
      funext fun t ↦
        ((contDiff_penaltyPhi.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
          t (hσ' t)).deriv
    rw [heq]
    exact ((contDiff_penaltyPhi.fderiv_right (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).clm_apply contDiff_const
  have hψ2'_cd : ContDiff ℝ ∞ (deriv ψ₂) := by
    have hσ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • w) w t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    have heq : deriv ψ₂ = fun t ↦ (fderiv ℝ (penaltyPhi (n := n)) (y + t • w)) w :=
      funext fun t ↦
        ((contDiff_penaltyPhi.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
          t (hσ' t)).deriv
    rw [heq]
    exact ((contDiff_penaltyPhi.fderiv_right (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).clm_apply contDiff_const
  have h_eq2 : deriv (deriv (G ∘ γ)) 0 = ε * (deriv (deriv ψ₁) 0 + deriv (deriv ψ₂) 0) := by
    rw [hd1']
    have hdψ1' : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) 0) 0 :=
      (hψ1'_cd.differentiable (by simp) 0).hasDerivAt
    have hdψ2' : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) 0) 0 :=
      (hψ2'_cd.differentiable (by simp) 0).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ deriv ψ₁ s + deriv ψ₂ s)
        (deriv (deriv ψ₁) 0 + deriv (deriv ψ₂) 0) 0 := hdψ1'.add hdψ2'
    exact (h2.const_mul ε).deriv
  have hres : fderiv ℝ (fderiv ℝ G) (x, y) (v, w) (v, w) =
      ε * (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) x v v +
        fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) y w w) := by
    rw [← h_eq1, h_eq2, deriv_deriv_penaltyPhi_line x v, deriv_deriv_penaltyPhi_line y w]
  exact hres

private lemma fderiv_penalizedDist_left {n : ℕ} (X : Set Euc[n]) {x y : Euc[n]}
    (hne : x ≠ y) (ε : ℝ) :
    fderiv ℝ (fun p ↦ penalizedDist ε p y) x (outwardUnitNormal X x) =
      fderiv ℝ (fun p ↦ √(dist p y)) x (outwardUnitNormal X x) +
        ε * fderiv ℝ (penaltyPhi (n := n)) x (outwardUnitNormal X x) := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hpair : HasFDerivAt (fun p : Euc[n] ↦ (p, y))
      ((ContinuousLinearMap.id ℝ Euc[n]).prod (0 : Euc[n] →L[ℝ] Euc[n])) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hdist_x := (hasFDerivAt_dist_prod hne).comp x hpair
  have hd1 := hdist_x.sqrt hR_pos.ne'
  have hd2 : HasFDerivAt (fun p ↦ ε * (penaltyPhi p + penaltyPhi y))
      (ε • ((penaltyPhi x)⁻¹ • innerSL ℝ x)) x :=
    ((hasFDerivAt_penaltyPhi x).add_const (penaltyPhi y)).const_smul ε
  have htot := (hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ penalizedDist_def ε p y)
  change (fderiv ℝ (fun p ↦ penalizedDist ε p y) x) (outwardUnitNormal X x) =
    (fderiv ℝ (fun p ↦ √(((fun q : Euc[n] × Euc[n] ↦ dist q.1 q.2) ∘ fun q ↦ (q, y)) p)) x)
      (outwardUnitNormal X x) + ε * (fderiv ℝ (penaltyPhi (n := n)) x) (outwardUnitNormal X x)
  rw [htot.fderiv, hd1.fderiv, (hasFDerivAt_penaltyPhi x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma fderiv_penalizedDist_right {n : ℕ} (X : Set Euc[n]) {x y : Euc[n]}
    (hne : x ≠ y) (ε : ℝ) :
    fderiv ℝ (fun q ↦ penalizedDist ε x q) y (outwardUnitNormal X y) =
      fderiv ℝ (fun q ↦ √(dist x q)) y (outwardUnitNormal X y) +
        ε * fderiv ℝ (penaltyPhi (n := n)) y (outwardUnitNormal X y) := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hpair : HasFDerivAt (fun q : Euc[n] ↦ (x, q))
      ((0 : Euc[n] →L[ℝ] Euc[n]).prod (ContinuousLinearMap.id ℝ Euc[n])) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hdist_y := (hasFDerivAt_dist_prod hne).comp y hpair
  have hd1 := hdist_y.sqrt hR_pos.ne'
  have hd2 : HasFDerivAt (fun q ↦ ε * (penaltyPhi x + penaltyPhi q))
      (ε • ((penaltyPhi y)⁻¹ • innerSL ℝ y)) y :=
    ((hasFDerivAt_penaltyPhi y).const_add (penaltyPhi x)).const_smul ε
  have htot := (hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ penalizedDist_def ε x q)
  change (fderiv ℝ (fun q ↦ penalizedDist ε x q) y) (outwardUnitNormal X y) =
    (fderiv ℝ (fun q ↦ √(((fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2) ∘ Prod.mk x) q)) y)
      (outwardUnitNormal X y) + ε * (fderiv ℝ (penaltyPhi (n := n)) y) (outwardUnitNormal X y)
  rw [htot.fderiv, hd1.fderiv, (hasFDerivAt_penaltyPhi y).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma prodSubmanifoldHessian_penalizedDist_eq {n : ℕ} {X : Set Euc[n]}
    {x y v w : Euc[n]} (ε : ℝ) (hne : x ≠ y)
    (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y) :
    prodSubmanifoldHessian X (fun p ↦ penalizedDist ε p.1 p.2) x y (v, w) (v, w) =
      prodSubmanifoldHessian X (fun p ↦ √(dist p.1 p.2)) x y (v, w) (v, w) +
        ε * (submanifoldHessian X (penaltyPhi (n := n)) x v v +
          submanifoldHessian X (penaltyPhi (n := n)) y w w) := by
  have hR_pos : 0 < dist x y := dist_pos.mpr hne
  have hsqrt_at : ContDiffAt ℝ 2 (fun p : Euc[n] × Euc[n] ↦ √(dist p.1 p.2)) (x, y) :=
    (Real.contDiffAt_sqrt hR_pos.ne').comp (x, y) (contDiffAt_dist_prod hne)
  have hphi_raw : ContDiffAt ℝ ∞ (fun p : Euc[n] × Euc[n] ↦
      ε * (penaltyPhi p.1 + penaltyPhi p.2)) (x, y) :=
    contDiffAt_const.mul ((contDiff_penaltyPhi.contDiffAt.comp (x, y) contDiffAt_fst).add
      (contDiff_penaltyPhi.contDiffAt.comp (x, y) contDiffAt_snd))
  have hphi_at : ContDiffAt ℝ 2 (fun p : Euc[n] × Euc[n] ↦
      ε * (penaltyPhi p.1 + penaltyPhi p.2)) (x, y) := hphi_raw.of_le (by simp)
  have hF_eq : (fun p : Euc[n] × Euc[n] ↦ penalizedDist ε p.1 p.2) =
      fun p : Euc[n] × Euc[n] ↦ √(dist p.1 p.2) + ε * (penaltyPhi p.1 + penaltyPhi p.2) := by
    ext p; exact penalizedDist_def ε p.1 p.2
  have hdf_sr :
      DifferentiableAt ℝ (fderiv ℝ (fun p : Euc[n] × Euc[n] ↦ √(dist p.1 p.2))) (x, y) :=
    (hsqrt_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdf_ph : DifferentiableAt ℝ
      (fderiv ℝ (fun p : Euc[n] × Euc[n] ↦ ε * (penaltyPhi p.1 + penaltyPhi p.2))) (x, y) :=
    (hphi_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfd_add : fderiv ℝ (fun p ↦ penalizedDist ε p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ fderiv ℝ (fun q ↦ √(dist q.1 q.2)) p +
        fderiv ℝ (fun q ↦ ε * (penaltyPhi q.1 + penaltyPhi q.2)) p := by
    filter_upwards [hsqrt_at.eventually (by norm_num), hphi_at.eventually (by norm_num)]
      with p hp1 hp2
    have hsum_fd := (hp1.differentiableAt (by norm_num)).hasFDerivAt.add
      (hp2.differentiableAt (by norm_num)).hasFDerivAt
    have hpf : (fun q : Euc[n] × Euc[n] ↦ penalizedDist ε q.1 q.2) =
        ((fun q ↦ √(dist q.1 q.2)) + fun q ↦ ε * (penaltyPhi q.1 + penaltyPhi q.2)) := hF_eq
    rw [hpf]
    exact hsum_fd.fderiv
  have h2_add_all :
      fderiv ℝ (fderiv ℝ (fun p ↦ penalizedDist ε p.1 p.2)) (x, y) =
      fderiv ℝ (fderiv ℝ (fun p ↦ √(dist p.1 p.2))) (x, y) +
        fderiv ℝ (fderiv ℝ (fun p ↦ ε * (penaltyPhi p.1 + penaltyPhi p.2))) (x, y) := by
    rw [hfd_add.fderiv_eq]
    exact (hdf_sr.hasFDerivAt.add hdf_ph.hasFDerivAt).fderiv
  have h2_add :
      fderiv ℝ (fderiv ℝ (fun p ↦ penalizedDist ε p.1 p.2)) (x, y) (v, w) (v, w) =
      fderiv ℝ (fderiv ℝ (fun p ↦ √(dist p.1 p.2))) (x, y) (v, w) (v, w) +
        fderiv ℝ (fderiv ℝ (fun p ↦ ε * (penaltyPhi p.1 + penaltyPhi p.2)))
          (x, y) (v, w) (v, w) := by
    rw [h2_add_all]; rfl
  rw [prodSubmanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hv,
    tangentialProj_eq_self_of_mem_tangentSpace hw, h2_add, fderiv_fderiv_add_penaltyPhi ε x y v w,
    fderiv_penalizedDist_left X hne ε, fderiv_penalizedDist_right X hne ε,
    prodSubmanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hv,
    tangentialProj_eq_self_of_mem_tangentSpace hw,
    submanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hv,
    submanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hw]
  ring

private lemma prodSubmanifoldHessian_penalizedDist_unit_le {n : ℕ} {X : Set Euc[n]}
    {x y v w : Euc[n]} {ε : ℝ} (hne : x ≠ y) (hε : 0 ≤ ε)
    (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y)
    (hv_norm : ‖v‖ = 1) (hw_norm : ‖w‖ = 1)
    (hvw : ‖v - w‖ ≤ 32 * ε * √(dist x y)) :
    prodSubmanifoldHessian X (fun p ↦ penalizedDist ε p.1 p.2) x y (v, w) (v, w) ≤
      (2 * √(dist x y))⁻¹ *
        (1024 * ε ^ 2 -
          ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
          ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) +
      ε * (2 -
        ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
        ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) := by
  rw [prodSubmanifoldHessian_penalizedDist_eq ε hne hv hw,
    submanifoldHessian_eq_hessian_sub_inner_grad
      (contDiff_penaltyPhi.differentiable (by simp) x) hv hv,
    submanifoldHessian_eq_hessian_sub_inner_grad
      (contDiff_penaltyPhi.differentiable (by simp) y) hw hw]
  have hsqrt := prodSubmanifoldHessian_sqrt_dist_le hne hv hw
  have hQ : (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y ≤ 1024 * ε ^ 2 := by
    calc (‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y
        ≤ (32 : ℝ) ^ 2 * ε ^ 2 := dist_hessian_remainder_le_mul_sq hne hvw
      _ = 1024 * ε ^ 2 := by ring
  have hhx : fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) x v v ≤ 1 := by
    have h1 := (abs_le.mp (abs_fderiv_fderiv_penaltyPhi_diag_le x v)).2
    rwa [hv_norm, one_pow] at h1
  have hhy : fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) y w w ≤ 1 := by
    have h1 := (abs_le.mp (abs_fderiv_fderiv_penaltyPhi_diag_le y w)).2
    rwa [hw_norm, one_pow] at h1
  have hinv_nn : 0 ≤ (2 * √(dist x y))⁻¹ := by positivity
  have h1 : (2 * √(dist x y))⁻¹ *
        ((‖v - w‖ ^ 2 - ⟪v - w, unitVec x y⟫_ℝ ^ 2) / dist x y -
          ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
          ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) ≤
      (2 * √(dist x y))⁻¹ *
        (1024 * ε ^ 2 -
          ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
          ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) :=
    mul_le_mul_of_nonneg_left (by linarith) hinv_nn
  have h2 : ε * (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) x v v -
        secondFundForm X x v v * ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ +
        (fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) y w w -
          secondFundForm X y w w * ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ)) ≤
      ε * (2 -
        ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ * secondFundForm X x v v -
        ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ * secondFundForm X y w w) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

/-- Main summed second-variation curvature inequality:
Let `(x, y) ∈ S × (frontier X \ S)` minimize `penalizedDist ε` with `0 < ε`, `dist x y ≤ R₀`,
`2 * ε * √R₀ ≤ 1 / 4`, and `openSegment ℝ x y ⊆ X`. Let `a = ⟪unitVec x y, -outwardUnitNormal X x⟫`
and `b = ⟪unitVec y x, -outwardUnitNormal X y⟫`. Then
`(a + 2 * ε * √(dist x y) * ⟪gradient penaltyPhi x, outwardUnitNormal X x⟫) * meanCurvature X x +`
`(b + 2 * ε * √(dist x y) * ⟪gradient penaltyPhi y, outwardUnitNormal X y⟫) * meanCurvature X y`
is bounded above by `((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀)`. -/
theorem sum_meanCurvature_le_of_isMinOn {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε R₀ : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S)
    (hε : 0 < ε) (hdist_le : dist x y ≤ R₀) (hsmall : 2 * ε * √R₀ ≤ 1 / 4)
    (hseg : openSegment ℝ x y ⊆ X)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q) :
    let a := ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ
    let b := ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ
    (a + 2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ) *
        meanCurvature X x +
      (b + 2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ) *
        meanCurvature X y ≤
      ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀) := by
  intro a b
  have hne : x ≠ y := fun h ↦ by subst h; exact hy.2 hx
  have hsqrt_le : √(dist x y) ≤ √R₀ := Real.sqrt_le_sqrt hdist_le
  have hu_norm : ‖unitVec x y‖ = 1 := norm_unitVec hne
  let δ₀ : ℝ := 2 * ε * √(dist x y)
  have hδ₀_nonneg : 0 ≤ δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 4 := by
    have h1 : δ₀ ≤ 2 * ε * √R₀ := by dsimp [δ₀]; gcongr
    linarith
  have halign := normal_alignment_bounds hX hS hx hy hε.le hseg hmin (by linarith)
  have hclose_fn : ∀ {ν u : Euc[n]}, ‖ν‖ = 1 → ‖u‖ = 1 →
      √(1 - δ₀ ^ 2) ≤ ⟪u, -ν⟫_ℝ → ‖-ν - u‖ ≤ 2 * δ₀ := fun {ν u} hν hu hge ↦ by
    have hsq : ‖-ν - u‖ ^ 2 = 2 - 2 * ⟪u, -ν⟫_ℝ := by
      rw [norm_sub_sq_real, norm_neg, hν, hu, one_pow, real_inner_comm]; ring
    have h0 : 0 ≤ √(1 - δ₀ ^ 2) := Real.sqrt_nonneg _
    have hsq_inn : 1 - δ₀ ^ 2 ≤ ⟪u, -ν⟫_ℝ ^ 2 := by
      rw [← Real.sq_sqrt (by nlinarith : 0 ≤ 1 - δ₀ ^ 2)]
      exact pow_le_pow_left₀ h0 hge 2
    have h1_sub : 1 - ⟪u, -ν⟫_ℝ ≤ δ₀ ^ 2 := by nlinarith
    have hsq_le : ‖-ν - u‖ ^ 2 ≤ (2 * δ₀) ^ 2 := by linarith [sq_nonneg δ₀]
    nlinarith [norm_nonneg (-ν - u)]
  have hx_close : ‖-outwardUnitNormal X x - unitVec x y‖ ≤ 2 * δ₀ :=
    hclose_fn (norm_outwardUnitNormal hX (hS.subset_frontier hx)) hu_norm halign.1
  have hy_close : ‖outwardUnitNormal X y - unitVec x y‖ ≤ 2 * δ₀ := by
    have hy_ge : √(1 - δ₀ ^ 2) ≤ ⟪-unitVec x y, -outwardUnitNormal X y⟫_ℝ := by
      rw [← unitVec_symm x y]; exact halign.2.2.1
    have hy1 := hclose_fn (norm_outwardUnitNormal hX hy.1)
      (by rw [norm_neg]; exact hu_norm) hy_ge
    have heq : outwardUnitNormal X y - unitVec x y =
        -(-outwardUnitNormal X y - (-unitVec x y)) := by abel
    rw [heq, norm_neg]
    exact hy1
  rcases exists_matched_orthonormalBasis hX (hS.subset_frontier hx) hy.1 hu_norm
      hx_close hy_close (by linarith) with ⟨b₁, b₂, hb_close⟩
  have hterm : ∀ i : Fin (n - 1),
      0 ≤ (2 * √(dist x y))⁻¹ *
        (1024 * ε ^ 2 - a * secondFundForm X x (b₁ i) (b₁ i) -
          b * secondFundForm X y (b₂ i) (b₂ i)) +
        ε * (2 -
          ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ *
            secondFundForm X x (b₁ i) (b₁ i) -
          ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ *
            secondFundForm X y (b₂ i) (b₂ i)) := fun i ↦ by
    have hnn := prodSubmanifoldHessian_nonneg_of_isMinOn hX hS hx hy
      (contDiffAt_penalizedDist ε hne) hmin (b₁ i).2 (b₂ i).2
    have hbd : ‖(b₁ i : Euc[n]) - (b₂ i : Euc[n])‖ ≤ 32 * ε * √(dist x y) := by
      have h1 := hb_close i
      dsimp [δ₀] at h1
      linarith
    have hle := prodSubmanifoldHessian_penalizedDist_unit_le (X := X) hne hε.le (b₁ i).2 (b₂ i).2
      (b₁.orthonormal.1 i) (b₂.orthonormal.1 i) hbd
    exact hnn.trans hle
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hterm i
  have hHx_sum : (∑ i : Fin (n - 1), secondFundForm X x (b₁ i) (b₁ i)) = meanCurvature X x :=
    (meanCurvature_eq_sum_orthonormalBasis (hS.subset_frontier hx) b₁).symm
  have hHy_sum : (∑ i : Fin (n - 1), secondFundForm X y (b₂ i) (b₂ i)) = meanCurvature X y :=
    (meanCurvature_eq_sum_orthonormalBasis hy.1 b₂).symm
  have hsum_eq : ∑ i : Fin (n - 1), ((2 * √(dist x y))⁻¹ *
        (1024 * ε ^ 2 - a * secondFundForm X x (b₁ i) (b₁ i) -
          b * secondFundForm X y (b₂ i) (b₂ i)) +
        ε * (2 -
          ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ *
            secondFundForm X x (b₁ i) (b₁ i) -
          ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ *
            secondFundForm X y (b₂ i) (b₂ i))) =
      (2 * √(dist x y))⁻¹ *
        (((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2) - a * meanCurvature X x - b * meanCurvature X y) +
      ε * (2 * ((n - 1 : ℕ) : ℝ) -
        ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ * meanCurvature X x -
        ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ * meanCurvature X y) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hHx_sum, hHy_sum]
    ring
  rw [hsum_eq] at hsum
  have h2sq_pos : 0 < 2 * √(dist x y) := mul_pos zero_lt_two (Real.sqrt_pos.mpr (dist_pos.mpr hne))
  have hmul := mul_nonneg h2sq_pos.le hsum
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h2sq_pos.ne', one_mul] at hmul
  have h1 : (a + 2 * ε * √(dist x y) *
        ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ) * meanCurvature X x +
      (b + 2 * ε * √(dist x y) *
        ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ) * meanCurvature X y ≤
      ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √(dist x y)) := by linarith
  have h2 : ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √(dist x y)) ≤
      ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀) := by gcongr
  exact h1.trans h2

/-! ### Main Theorem -/

/-- No connected component `S` of the boundary `frontier X` of a connected unbounded `C^2`
mean-convex domain `X ⊆ ℝⁿ` with disconnected boundary can have mean curvature uniformly bounded
away from zero: there is no `c > 0` with `∀ p ∈ S, c ≤ meanCurvature X p`. -/
theorem not_exists_pos_le_meanCurvature {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hmc : IsMeanConvex X)
    (hconn : IsConnected X) (hunb : ¬ Bornology.IsBounded X)
    (hdisc : ¬ IsPreconnected (frontier X)) (hS : IsBoundaryComponent X S) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ meanCurvature X p := by
  rintro ⟨c, hc_pos, hc_le⟩
  have hn : 2 ≤ n := two_le_dim_of_unbounded_disconnected_frontier hX.isOpen hconn hunb hdisc
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hx₀_mem : S.Nonempty := hS.nonempty
  have hy₀_mem : (frontier X \ S).Nonempty :=
    hS.nonempty_diff_of_not_isPreconnected hdisc
  rcases hx₀_mem with ⟨x₀, hx₀⟩
  rcases hy₀_mem with ⟨y₀, hy₀⟩
  let R₀ : ℝ := max ((penalizedDist 1 x₀ y₀) ^ 2) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ :=
    min 1 (min (1 / (8 * √R₀)) (c / (8 * ((n - 1 : ℕ) : ℝ) * (1024 + 4 * √R₀))))
  have hε_pos : 0 < ε := by
    have h1 : 0 < 1 / (8 * √R₀) := by positivity
    have h2 : 0 < c / (8 * ((n - 1 : ℕ) : ℝ) * (1024 + 4 * √R₀)) := by positivity
    exact lt_min zero_lt_one (lt_min h1 h2)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_lt_nonTouch : ε < 1 / (2 * √R₀) := by
    have h1 : ε ≤ 1 / (8 * √R₀) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (8 * √R₀) < 1 / (2 * √R₀) := by
      have hsq : 0 < √R₀ := Real.sqrt_pos.mpr hR₀_pos
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    exact h1.trans_lt h2
  have hsmall : 2 * ε * √R₀ ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (8 * √R₀) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq_ne : √R₀ ≠ 0 := (Real.sqrt_pos.mpr hR₀_pos).ne'
    calc 2 * ε * √R₀ ≤ 2 * (1 / (8 * √R₀)) * √R₀ := by gcongr
      _ = 1 / 4 := by field_simp [hsq_ne]; norm_num
  rcases exists_isMinOn_penalizedDist hX hS hx₀ hy₀ hε_pos with
    ⟨x, hx, y, hy, hmin, -⟩
  have hdist_le : dist x y ≤ R₀ :=
    (dist_le_uniform_of_isMinOn hε_pos.le hε_le1 hmin hx₀ hy₀).trans (le_max_left _ _)
  have hdisj : Disjoint (openSegment ℝ x y) (frontier X) :=
    openSegment_disjoint_frontier_of_isMinOn hε_pos hR₀_pos hdist_le hε_lt_nonTouch hmin hx hy
  have hseg : openSegment ℝ x y ⊆ X :=
    openSegment_subset_of_disjoint_frontier hX hconn hS hx hy hdisj
  have halign := normal_alignment_bounds hX hS hx hy hε_pos.le hseg hmin (by
    have h1 : √(dist x y) ≤ √R₀ := Real.sqrt_le_sqrt hdist_le
    have h2 : 2 * ε * √(dist x y) ≤ 2 * ε * √R₀ := by gcongr
    linarith)
  have hcurv := sum_meanCurvature_le_of_isMinOn hX hS hx hy hε_pos hdist_le hsmall hseg hmin
  dsimp only at hcurv
  have hsqrt_le : √(dist x y) ≤ √R₀ := Real.sqrt_le_sqrt hdist_le
  have h2εR : 2 * ε * √(dist x y) ≤ 1 / 4 := by
    have h1 : 2 * ε * √(dist x y) ≤ 2 * ε * √R₀ := by gcongr
    linarith
  have ha_ge : 1 / 2 ≤ ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ := by
    have h1 : √(1 - (1 / 4 : ℝ) ^ 2) ≤ √(1 - (2 * ε * √(dist x y)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h0 : 0 ≤ 2 * ε * √(dist x y) := by positivity
      nlinarith
    have h2 : (1 / 2 : ℝ) ≤ √(1 - (1 / 4 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Real.sqrt_le_sqrt
      norm_num
    linarith [halign.1]
  have hb_ge : 1 / 2 ≤ ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ := by
    have h1 : √(1 - (1 / 4 : ℝ) ^ 2) ≤ √(1 - (2 * ε * √(dist x y)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h0 : 0 ≤ 2 * ε * √(dist x y) := by positivity
      nlinarith
    have h2 : (1 / 2 : ℝ) ≤ √(1 - (1 / 4 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Real.sqrt_le_sqrt
      norm_num
    linarith [halign.2.2.1]
  have hgrad_x : |⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ| ≤ 1 := by
    calc |⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ|
        ≤ ‖gradient (penaltyPhi (n := n)) x‖ * ‖outwardUnitNormal X x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_gradient_penaltyPhi_le_one x)
          (le_of_eq (norm_outwardUnitNormal hX (hS.subset_frontier hx)))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hgrad_y : |⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ| ≤ 1 := by
    calc |⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ|
        ≤ ‖gradient (penaltyPhi (n := n)) y‖ * ‖outwardUnitNormal X y‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_gradient_penaltyPhi_le_one y)
          (le_of_eq (norm_outwardUnitNormal hX hy.1))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hca : 1 / 4 ≤ ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ +
      2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ := by
    have h1 := (abs_le.mp hgrad_x).1
    have h2 : -(1 / 4 : ℝ) ≤ 2 * ε * √(dist x y) *
        ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ := by
      nlinarith [show 0 ≤ 2 * ε * √(dist x y) from by positivity]
    linarith
  have hcb : 1 / 4 ≤ ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ +
      2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ := by
    have h1 := (abs_le.mp hgrad_y).1
    have h2 : -(1 / 4 : ℝ) ≤ 2 * ε * √(dist x y) *
        ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ := by
      nlinarith [show 0 ≤ 2 * ε * √(dist x y) from by positivity]
    linarith
  have hHx : c ≤ meanCurvature X x := hc_le x hx
  have hHy : 0 ≤ meanCurvature X y := (isMeanConvex_iff.mp hmc) y hy.1
  have hterm_x : (1 / 4 : ℝ) * c ≤ (⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ +
      2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) x, outwardUnitNormal X x⟫_ℝ) *
      meanCurvature X x := by
    have hHx_pos : 0 ≤ meanCurvature X x := hc_pos.le.trans hHx
    calc (1 / 4 : ℝ) * c ≤ (1 / 4 : ℝ) * meanCurvature X x := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hca hHx_pos
  have hterm_y : 0 ≤ (⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ +
      2 * ε * √(dist x y) * ⟪gradient (penaltyPhi (n := n)) y, outwardUnitNormal X y⟫_ℝ) *
      meanCurvature X y :=
    mul_nonneg (by linarith) hHy
  have hrhs_lt : ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀) < c / 4 := by
    have hε_bound : ε ≤ c / (8 * ((n - 1 : ℕ) : ℝ) * (1024 + 4 * √R₀)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hεsq_le : ε ^ 2 ≤ ε := by nlinarith [hε_pos.le, hε_le1]
    have h_sub : 1024 * ε ^ 2 + 4 * ε * √R₀ ≤ (1024 + 4 * √R₀) * ε := by
      nlinarith [Real.sqrt_nonneg R₀]
    have hle_c8 : ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀) ≤ c / 8 := by
      calc ((n - 1 : ℕ) : ℝ) * (1024 * ε ^ 2 + 4 * ε * √R₀)
          ≤ ((n - 1 : ℕ) : ℝ) * ((1024 + 4 * √R₀) * ε) :=
            mul_le_mul_of_nonneg_left h_sub hn1_pos.le
        _ ≤ ((n - 1 : ℕ) : ℝ) *
              ((1024 + 4 * √R₀) * (c / (8 * ((n - 1 : ℕ) : ℝ) * (1024 + 4 * √R₀)))) := by
            gcongr
        _ = c / 8 := by
            have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
            have hr1 : 1024 + 4 * √R₀ ≠ 0 := by positivity
            field_simp [hn1_ne, hr1]
    linarith
  linarith

/-- Let `X ⊆ ℝⁿ` be a connected unbounded domain with `C^2` smooth boundary (`HasC2Boundary X`).
Assume `X` is mean convex (`IsMeanConvex X`). If `frontier X` is disconnected
(`¬ IsPreconnected (frontier X)`), then for every connected component `S` of `frontier X`
(`IsBoundaryComponent X S`), the infimum of the mean curvature on `S` is `0`:
`sInf (meanCurvature X '' S) = 0`. -/
theorem inf_meanCurvature_eq_zero {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hmc : IsMeanConvex X)
    (hconn : IsConnected X) (hunb : ¬ Bornology.IsBounded X)
    (hdisc : ¬ IsPreconnected (frontier X)) (hS : IsBoundaryComponent X S) :
    sInf (meanCurvature X '' S) = 0 := by
  have himg_ne : (meanCurvature X '' S).Nonempty := hS.nonempty.image (meanCurvature X)
  have himg_nonneg : ∀ y ∈ meanCurvature X '' S, 0 ≤ y := by
    rintro _ ⟨p, hp, rfl⟩
    exact (isMeanConvex_iff.mp hmc) p (hS.subset_frontier hp)
  have hle : sInf (meanCurvature X '' S) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    exact not_exists_pos_le_meanCurvature hX hmc hconn hunb hdisc hS
      ⟨sInf (meanCurvature X '' S), hlt, fun p hp ↦
        csInf_le ⟨0, himg_nonneg⟩ (mem_image_of_mem (meanCurvature X) hp)⟩
  have hge : 0 ≤ sInf (meanCurvature X '' S) := Real.sInf_nonneg himg_nonneg
  exact le_antisymm hle hge

end Papers.arxiv_2605_16802
