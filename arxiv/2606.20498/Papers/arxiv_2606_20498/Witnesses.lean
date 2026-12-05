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

public import Papers.arxiv_2606_20498.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Intended-Domain Inhabitation Witnesses for CLUSTER-Conn

Constructive joint inhabitation witness demonstrating that the outer CLUSTER-Conn iteration
predicate `IsClusterConnIterSeq` and all hypotheses and conclusions of the global first-order
convergence theorem `IsClusterConnIterSeq.tendsto_norm_gradient_zero` are jointly inhabited on a
non-degenerate two-dimensional coupled smooth objective `coupledWitnessObj2D` with a nontrivial
two-cluster partition `coordClusterPartition 2` (`{{0}, {1}}`).

## Main declarations

- `witnessScalarPot`: smooth strictly positive scalar potential `φ(t) = (√(1 + t²) - t) / 2`.
- `coupledWitnessObj2D`: two-dimensional coupled differentiable objective
  `f(x₀, x₁) = φ(x₀ + x₁) + φ(x₀ - x₁)` on `EuclideanSpace ℝ (Fin 2)`.
- `exists_isClusterConnIterSeq_witness`: explicit joint inhabitation of `IsClusterConnIterSeq`
  and all hypotheses and conclusions of `IsClusterConnIterSeq.tendsto_norm_gradient_zero`.

## Source correspondence

- `article.tex`, Appendix D
  (lines 377–419): joint consistency of the global convergence hypotheses on a coupled
  multi-cluster smooth objective.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_20498

/-! ### Smooth Coupled Two-Dimensional Witness Objective -/

/-- Smooth scalar potential `φ(t) = (√(1 + t²) - t) / 2`, which is strictly positive, convex,
has strictly negative derivative `φ'(t) = (t / √(1 + t²) - 1) / 2 < 0` everywhere, and
`1 / 2`-Lipschitz derivative `0 < φ''(t) ≤ 1 / 2`. -/
noncomputable def witnessScalarPot (t : ℝ) : ℝ :=
  (Real.sqrt (1 + t ^ 2) - t) / 2

private lemma witnessScalarPot_nonneg (t : ℝ) : 0 ≤ witnessScalarPot t := by
  dsimp only [witnessScalarPot]
  have h1 : t ≤ Real.sqrt (1 + t ^ 2) := by
    calc t ≤ |t| := le_abs_self t
      _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma hasDerivAt_witnessScalarPot (t : ℝ) :
    HasDerivAt witnessScalarPot ((t / Real.sqrt (1 + t ^ 2) - 1) / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hne : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t := HasDerivAt.sqrt h1 hne
  have h2' : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    convert h2 using 1
    field_simp
  exact (h2'.sub (hasDerivAt_id t)).div_const 2

private lemma deriv_witnessScalarPot_neg (t : ℝ) : deriv witnessScalarPot t < 0 := by
  rw [(hasDerivAt_witnessScalarPot t).deriv]
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : t < Real.sqrt (1 + t ^ 2) := by
    rcases le_or_gt t 0 with ht | ht
    · exact lt_of_le_of_lt ht hpos
    · calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
        _ < Real.sqrt (1 + t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have hdiv : t / Real.sqrt (1 + t ^ 2) < 1 := (div_lt_one hpos).mpr hlt
  linarith

private lemma lipschitzWith_deriv_witnessScalarPot :
    LipschitzWith (1 / 2) (deriv witnessScalarPot) := by
  have hderiv_eq : deriv witnessScalarPot = fun r : ℝ ↦ (r / Real.sqrt (1 + r ^ 2) - 1) / 2 := by
    ext r; exact (hasDerivAt_witnessScalarPot r).deriv
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [hderiv_eq]
    have hsq : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
        ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t := HasDerivAt.sqrt hsq (by positivity)
    have hne_rt : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    exact (((hasDerivAt_id t).div hrt hne_rt).sub_const 1).div_const 2 |>.differentiableAt
  · have hd2 : HasDerivAt (deriv witnessScalarPot)
        (1 / (2 * (1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
      rw [hderiv_eq]
      have hsq : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
          ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t := HasDerivAt.sqrt hsq (by positivity)
      have hne_rt : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have hsub := (((hasDerivAt_id t).div hrt hne_rt).sub_const 1).div_const 2
      have hrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hval : ((1 * Real.sqrt (1 + t ^ 2) -
            t * (2 * t / (2 * Real.sqrt (1 + t ^ 2)))) / Real.sqrt (1 + t ^ 2) ^ 2) / 2 =
          1 / (2 * (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
        field_simp
        nlinarith [hrt_sq]
      exact hval ▸ hsub
    rw [hd2.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    push_cast
    have hge1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    have hrt_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by simpa using Real.sqrt_le_sqrt hge1
    have hpos_d : 0 < 2 * (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by positivity
    rw [abs_of_pos (div_pos zero_lt_one hpos_d), div_le_div_iff₀ hpos_d zero_lt_two]
    nlinarith

/-- Two-dimensional coupled smooth objective
`f(x₀, x₁) = φ(x₀ + x₁) + φ(x₀ - x₁)` on `EuclideanSpace ℝ (Fin 2)`. It is strictly positive,
differentiable with globally `4`-Lipschitz gradient, coupled across both coordinates, and
satisfies `gradient f y ≠ 0` everywhere. -/
noncomputable def coupledWitnessObj2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  witnessScalarPot (x.ofLp 0 + x.ofLp 1) + witnessScalarPot (x.ofLp 0 - x.ofLp 1)

private lemma coupledWitnessObj2D_bddBelow : BddBelow (Set.range coupledWitnessObj2D) :=
  ⟨0, by
    rintro _ ⟨x, rfl⟩
    exact add_nonneg (witnessScalarPot_nonneg _) (witnessScalarPot_nonneg _)⟩

private lemma abs_ofLp_le_norm (w : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |w.ofLp j| ≤ ‖w‖ := by
  have hsum : ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  have hsq : |w.ofLp j| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [sq_abs, hsum]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  nlinarith [abs_nonneg (w.ofLp j), norm_nonneg w]

private lemma hasGradientAt_coupledWitnessObj2D (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt coupledWitnessObj2D
      (WithLp.toLp 2
        ![deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1),
          deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)]) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
    ![deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1),
      deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)]
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 + x.ofLp 1)
      (proj0 + proj1) y := proj0.hasFDerivAt.add proj1.hasFDerivAt
  have hm_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 - x.ofLp 1)
      (proj0 - proj1) y := proj0.hasFDerivAt.sub proj1.hasFDerivAt
  have hp := (hasDerivAt_witnessScalarPot (y.ofLp 0 + y.ofLp 1)).comp_hasFDerivAt y hp_lin
  have hm := (hasDerivAt_witnessScalarPot (y.ofLp 0 - y.ofLp 1)).comp_hasFDerivAt y hm_lin
  refine (hp.add hm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [proj0, proj1, InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), PiLp.inner_apply,
    Fin.sum_univ_two, (hasDerivAt_witnessScalarPot _).deriv]
  ring

private lemma coupledWitnessObj2D_differentiable : Differentiable ℝ coupledWitnessObj2D :=
  fun y ↦ (hasGradientAt_coupledWitnessObj2D y).differentiableAt

private lemma gradient_coupledWitnessObj2D_eq (y : EuclideanSpace ℝ (Fin 2)) :
    gradient coupledWitnessObj2D y =
      WithLp.toLp 2
        ![deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1),
          deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)] :=
  (hasGradientAt_coupledWitnessObj2D y).gradient

private lemma norm_gradient_coupledWitnessObj2D_pos (y : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖gradient coupledWitnessObj2D y‖ := by
  have h0_le : |(gradient coupledWitnessObj2D y).ofLp 0| ≤
      ‖gradient coupledWitnessObj2D y‖ := abs_ofLp_le_norm _ 0
  rw [gradient_coupledWitnessObj2D_eq] at h0_le ⊢
  simp only [Matrix.cons_val_zero] at h0_le
  have hneg : deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
      deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1) < 0 := by
    linarith [deriv_witnessScalarPot_neg (y.ofLp 0 + y.ofLp 1),
      deriv_witnessScalarPot_neg (y.ofLp 0 - y.ofLp 1)]
  rw [abs_of_neg hneg] at h0_le
  linarith

private lemma lipschitzWith_gradient_coupledWitnessObj2D :
    LipschitzWith 4 (gradient coupledWitnessObj2D) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hsq : ‖gradient coupledWitnessObj2D x - gradient coupledWitnessObj2D y‖ ^ 2 ≤
      ((4 : ℝ≥0) * ‖x - y‖) ^ 2 := by
    have hsum : ‖gradient coupledWitnessObj2D x - gradient coupledWitnessObj2D y‖ ^ 2 =
        ∑ j : Fin 2,
          ((gradient coupledWitnessObj2D x - gradient coupledWitnessObj2D y).ofLp j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]
    rw [hsum, Fin.sum_univ_two, gradient_coupledWitnessObj2D_eq, gradient_coupledWitnessObj2D_eq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlip_p : |deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
        deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1)| ≤
        (1 / 2 : ℝ) * |(x.ofLp 0 + x.ofLp 1) - (y.ofLp 0 + y.ofLp 1)| := by
      have h1 := lipschitzWith_deriv_witnessScalarPot.dist_le_mul
        (x.ofLp 0 + x.ofLp 1) (y.ofLp 0 + y.ofLp 1)
      rw [Real.dist_eq, Real.dist_eq] at h1
      norm_num at h1
      exact h1
    have hlip_m : |deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1) -
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)| ≤
        (1 / 2 : ℝ) * |(x.ofLp 0 - x.ofLp 1) - (y.ofLp 0 - y.ofLp 1)| := by
      have h1 := lipschitzWith_deriv_witnessScalarPot.dist_le_mul
        (x.ofLp 0 - x.ofLp 1) (y.ofLp 0 - y.ofLp 1)
      rw [Real.dist_eq, Real.dist_eq] at h1
      norm_num at h1
      exact h1
    have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 0
    have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 1
    have hp_abs : |(x.ofLp 0 + x.ofLp 1) - (y.ofLp 0 + y.ofLp 1)| ≤ 2 * ‖x - y‖ := by
      have heq : (x.ofLp 0 + x.ofLp 1) - (y.ofLp 0 + y.ofLp 1) =
          (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith)
    have hm_abs : |(x.ofLp 0 - x.ofLp 1) - (y.ofLp 0 - y.ofLp 1)| ≤ 2 * ‖x - y‖ := by
      have heq : (x.ofLp 0 - x.ofLp 1) - (y.ofLp 0 - y.ofLp 1) =
          (x.ofLp 0 - y.ofLp 0) - (x.ofLp 1 - y.ofLp 1) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    have hc0 : |(deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) +
        deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
        (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1))| ≤ 2 * ‖x - y‖ := by
      have heq : (deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) +
          deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
          (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
          deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)) =
          (deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1)) +
          (deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith)
    have hc1 : |(deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
        deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
        (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1))| ≤ 2 * ‖x - y‖ := by
      have heq : (deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
          deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
          (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
          deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)) =
          (deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1)) -
          (deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1) -
            deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1)) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    have hb0 : ((deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) +
        deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
        (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) +
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1))) ^ 2 ≤ (2 * ‖x - y‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg (x - y)))]; exact hc0)
    have hb1 : ((deriv witnessScalarPot (x.ofLp 0 + x.ofLp 1) -
        deriv witnessScalarPot (x.ofLp 0 - x.ofLp 1)) -
        (deriv witnessScalarPot (y.ofLp 0 + y.ofLp 1) -
        deriv witnessScalarPot (y.ofLp 0 - y.ofLp 1))) ^ 2 ≤ (2 * ‖x - y‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg (x - y)))]; exact hc1)
    norm_num
    nlinarith [norm_nonneg (x - y)]
  norm_num at hsq ⊢
  nlinarith [norm_nonneg (gradient coupledWitnessObj2D x - gradient coupledWitnessObj2D y),
    norm_nonneg (x - y)]

private lemma firstOrderModel_isFullyLinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ≥0} {κef κeg R : ℝ} (hR : 0 ≤ R) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith L (gradient f)) (hL_ef : (L : ℝ) ≤ κef) (hL_eg : (L : ℝ) ≤ κeg)
    (xc : EuclideanSpace ℝ (Fin n)) :
    IsFullyLinearOnBall f
      { xc := xc, c := f xc, g := gradient f xc, H := 0, hSymm := Matrix.isSymm_zero }
      R κef κeg := by
  let q : CenteredQuadPoly n :=
    { xc := xc, c := f xc, g := gradient f xc, H := 0, hSymm := Matrix.isSymm_zero }
  intro s hs
  have hgrad_q : gradient q.eval (xc + s) = gradient f xc := by
    rw [CenteredQuadPoly.gradient_eval]
    simp [q]
  have hgrad_err : ‖gradient f (xc + s) - gradient q.eval (xc + s)‖ ≤ κeg * R := by
    rw [hgrad_q]
    have hlip := hf_lip.dist_le_mul (xc + s) xc
    rw [dist_self_add_left] at hlip
    exact hlip.trans ((mul_le_mul_of_nonneg_left hs L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right hL_eg hR))
  refine ⟨hgrad_err, ?_⟩
  let errFn : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f y - q.eval y
  have herr_diff : ∀ y ∈ Metric.closedBall xc R, DifferentiableAt ℝ errFn y := fun y _ ↦
    (hf_diff y).sub (q.differentiable_eval y)
  have herr_norm : ∀ y ∈ Metric.closedBall xc R, ‖fderiv ℝ errFn y‖ ≤ (L : ℝ) * R := by
    intro y hy
    have hfderiv_eq : fderiv ℝ errFn y =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient f y - gradient f xc) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hfd1 : fderiv ℝ errFn y v = fderiv ℝ f y v - fderiv ℝ q.eval y v := by
        have hsub := fderiv_sub (hf_diff y) (q.differentiable_eval y)
        exact congrArg (fun L_clm ↦ L_clm v) hsub
      have hgrad_qy : gradient q.eval y = gradient f xc := by
        rw [CenteredQuadPoly.gradient_eval]
        simp [q]
      have hfq : fderiv ℝ q.eval y v = inner ℝ (gradient f xc) v := by
        rw [← toDual_gradient (f := q.eval) (x := y),
          InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hgrad_qy]
      rw [hfd1, InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), inner_sub_left,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hfq]
    rw [hfderiv_eq, LinearIsometryEquiv.norm_map]
    have hlip := hf_lip.dist_le_mul y xc
    rw [dist_eq_norm_sub] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) L.coe_nonneg)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le herr_diff herr_norm
    (convex_closedBall xc R) (Metric.mem_closedBall_self hR)
    (by rwa [mem_closedBall_iff_norm, add_sub_cancel_left])
  have herr_xc : errFn xc = 0 := by
    dsimp only [errFn]
    rw [CenteredQuadPoly.eval_def]
    simp [q]
  rw [herr_xc, sub_zero, Real.norm_eq_abs] at hmv
  calc |f (xc + s) - q.eval (xc + s)|
      ≤ (L : ℝ) * R * ‖(xc + s) - xc‖ := hmv
    _ ≤ (L : ℝ) * R * R := by
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (L : ℝ) * R ^ 2 := by ring
    _ ≤ κef * R ^ 2 := mul_le_mul_of_nonneg_right hL_ef (sq_nonneg R)

/-! ### Joint Inhabitation of Global Convergence Hypotheses -/

/-- **Intended-domain inhabitation witness**: on `EuclideanSpace ℝ (Fin 2)` with the two-cluster
partition `coordClusterPartition 2` and the coupled smooth objective `coupledWitnessObj2D`,
there exist genuine non-degenerate outer CLUSTER-Conn iterate sequences `(x, R, Rcrit, m, X, xPot,
qCrit)` satisfying `IsClusterConnIterSeq` together with all hypotheses and conclusions of
`IsClusterConnIterSeq.tendsto_norm_gradient_zero`. -/
theorem exists_isClusterConnIterSeq_witness :
    ∃ (κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ) (L : ℝ≥0)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (R Rcrit : ℕ → ℝ)
      (m : ℕ → ℕ) (X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin 2))
      (xPot : ℕ → EuclideanSpace ℝ (Fin 2)) (qCrit : ℕ → CenteredQuadPoly 2),
      0 < τ ∧ 1 ≤ M_H ∧ 0 < εc ∧ 0 < μ ∧ 0 < a ∧ a ≤ 1 ∧
      0 < κ₃ ∧ κ₃ ≤ 1 ∧ 0 < η₁ ∧ η₁ < 1 ∧ 0 < rShrink ∧ rShrink < 1 ∧
      0 < γ₁ ∧ γ₁ < 1 ∧ 1 ≤ γ₂ ∧ 0 < κef ∧ 0 < κeg ∧
      Differentiable ℝ coupledWitnessObj2D ∧
      LipschitzWith L (gradient coupledWitnessObj2D) ∧
      2 * (quadMaxInterpSize 2 : ℝ) * luPoisedConst 2 τ * ((L : ℝ) + M_H) ≤ κef ∧
      10 * (quadMaxInterpSize 2 : ℝ) * luPoisedConst 2 τ * ((L : ℝ) + M_H) ≤ κeg ∧
      BddBelow (Set.range coupledWitnessObj2D) ∧
      IsClusterConnIterSeq coupledWitnessObj2D (coordClusterPartition 2)
        κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg x R Rcrit m X xPot qCrit ∧
      Tendsto (fun k ↦ ‖gradient coupledWitnessObj2D (x k)‖) atTop (nhds 0) := by
  classical
  let κ₁ : ℝ := 1 / 100
  let κ₂ : ℝ := 1 / 10
  let τ : ℝ := 1 / 10
  let M_H : ℝ := 4
  let εc : ℝ := 1
  let μ : ℝ := 1
  let a : ℝ := 1
  let κ₃ : ℝ := 1 / 100
  let η₁ : ℝ := 1 / 2
  let γ₁ : ℝ := 1 / 2
  let γ₂ : ℝ := 1
  let L : ℝ≥0 := 4
  let κef : ℝ := 2 * (quadMaxInterpSize 2 : ℝ) * luPoisedConst 2 τ * ((L : ℝ) + M_H)
  let κeg : ℝ := 10 * (quadMaxInterpSize 2 : ℝ) * luPoisedConst 2 τ * ((L : ℝ) + M_H)
  have hτ : 0 < τ := by dsimp only [τ]; norm_num
  have hlu_one : (1 : ℝ) ≤ luPoisedConst 2 τ := by
    rw [luPoisedConst_def, luPoisedDimConst_def]
    dsimp only [τ]
    norm_num
  have hquad_one : (1 : ℝ) ≤ (quadMaxInterpSize 2 : ℝ) := by
    exact_mod_cast (show 1 ≤ quadMaxInterpSize 2 by decide)
  have hκef_ge : 8 ≤ κef := by
    dsimp only [κef, L, M_H]
    push_cast
    nlinarith
  have hκeg_ge : 40 ≤ κeg := by
    dsimp only [κeg, L, M_H]
    push_cast
    nlinarith
  let rShrink : ℝ := 1 / (2 * κeg)
  have hr : 0 < rShrink := by dsimp only [rShrink]; positivity
  have hr_lt : rShrink < 1 := by
    dsimp only [rShrink]
    rw [div_lt_one (by linarith)]
    linarith
  let nextState : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun st ↦
    let xk := st.1
    let Rk := st.2
    let Rcritk := min Rk (‖gradient coupledWitnessObj2D xk‖ / (2 * κeg))
    let qCritk : CenteredQuadPoly 2 :=
      { xc := xk, c := coupledWitnessObj2D xk, g := gradient coupledWitnessObj2D xk,
        H := 0, hSymm := Matrix.isSymm_zero }
    let Xk : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xk
    let step := clusterConnStep coupledWitnessObj2D (coordClusterPartition 2) Rcritk xk xk Xk qCritk
      κ₁ κ₂ τ M_H εc μ a κ₃
    let pred := step.qFinal.eval xk - step.qFinal.eval step.xNew
    let ared := coupledWitnessObj2D xk - coupledWitnessObj2D step.xNew
    if 0 < pred ∧ η₁ * pred ≤ ared then (step.xNew, Rcritk) else (xk, γ₁ * Rcritk)
  let seqState : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Nat.rec (0, 1) (fun _ prev ↦ nextState prev)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seqState k).1
  let R : ℕ → ℝ := fun k ↦ (seqState k).2
  let Rcrit : ℕ → ℝ := fun k ↦ min (R k) (‖gradient coupledWitnessObj2D (x k)‖ / (2 * κeg))
  let m : ℕ → ℕ := fun _ ↦ 1
  let X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ x k
  let xPot : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ x k
  let qCrit : ℕ → CenteredQuadPoly 2 := fun k ↦
    { xc := x k, c := coupledWitnessObj2D (x k), g := gradient coupledWitnessObj2D (x k),
      H := 0, hSymm := Matrix.isSymm_zero }
  have hR_pos : ∀ k : ℕ, 0 < R k := by
    intro k
    induction k with
    | zero => norm_num [R, seqState]
    | succ k ih =>
      have hg_pos := norm_gradient_coupledWitnessObj2D_pos (x k)
      have hrcrit_pos : 0 < Rcrit k := lt_min ih (div_pos hg_pos (by linarith))
      dsimp only [R, seqState, nextState]
      split_ifs
      · exact hrcrit_pos
      · exact mul_pos (by dsimp only [γ₁]; norm_num) hrcrit_pos
  have hseq : IsClusterConnIterSeq coupledWitnessObj2D (coordClusterPartition 2)
      κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg x R Rcrit m X xPot qCrit := by
    intro k
    have hRk_pos := hR_pos k
    have hg_pos := norm_gradient_coupledWitnessObj2D_pos (x k)
    have hrcrit_pos : 0 < Rcrit k := lt_min hRk_pos (div_pos hg_pos (by linarith))
    have hrcrit_le : Rcrit k ≤ R k := min_le_left _ _
    have hrcrit_ge :
        min (R k) (rShrink * μ * (‖gradient coupledWitnessObj2D (x k)‖ - κeg * R k)) ≤
          Rcrit k := by
      refine min_le_min le_rfl ?_
      dsimp only [rShrink, μ]
      have hsub : ‖gradient coupledWitnessObj2D (x k)‖ - κeg * R k ≤
          ‖gradient coupledWitnessObj2D (x k)‖ := by
        nlinarith [hκeg_ge, hRk_pos]
      calc 1 / (2 * κeg) * 1 * (‖gradient coupledWitnessObj2D (x k)‖ - κeg * R k)
          ≤ 1 / (2 * κeg) * 1 * ‖gradient coupledWitnessObj2D (x k)‖ :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = ‖gradient coupledWitnessObj2D (x k)‖ / (2 * κeg) := by ring
    have hfl_k : IsFullyLinearOnBall coupledWitnessObj2D (qCrit k) (Rcrit k) κef κeg :=
      firstOrderModel_isFullyLinear hrcrit_pos.le coupledWitnessObj2D_differentiable
        lipschitzWith_gradient_coupledWitnessObj2D
        (by norm_num [L]; linarith)
        (by norm_num [L]; linarith) (x k)
    have hgrad_cond : min εc (μ⁻¹ * Rcrit k) ≤ ‖(qCrit k).g‖ := by
      refine (min_le_right _ _).trans ?_
      dsimp only [εc, μ, qCrit, Rcrit]
      rw [inv_one, one_mul]
      calc min (R k) (‖gradient coupledWitnessObj2D (x k)‖ / (2 * κeg))
          ≤ ‖gradient coupledWitnessObj2D (x k)‖ / (2 * κeg) := min_le_right _ _
        _ ≤ ‖gradient coupledWitnessObj2D (x k)‖ :=
            div_le_self hg_pos.le (by linarith)
    refine ⟨rfl, hRk_pos, hrcrit_pos, hrcrit_le, hrcrit_ge,
      fun _ ↦ Metric.mem_closedBall_self hrcrit_pos.le,
      fun _ ↦ by dsimp only [X]; rw [CenteredQuadPoly.eval_def]; simp [qCrit],
      by
        change ‖hessCLM (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M_H
        rw [hessCLM_zero, norm_zero]
        norm_num [M_H],
      hfl_k, hgrad_cond, Metric.mem_closedBall_self hrcrit_pos.le, ?_⟩
    dsimp only [x, R, seqState, nextState]
    split_ifs with hacc
    · refine ⟨rfl, le_rfl, ?_⟩
      dsimp only [γ₂]
      linarith
    · exact ⟨rfl, mul_pos (by dsimp only [γ₁]; norm_num) hrcrit_pos, le_rfl⟩
  refine ⟨κ₁, κ₂, τ, M_H, εc, μ, a, κ₃, η₁, rShrink, γ₁, γ₂, κef, κeg, L,
    x, R, Rcrit, m, X, xPot, qCrit,
    hτ, by norm_num [M_H], by norm_num [εc], by norm_num [μ], by norm_num [a], by norm_num [a],
    by norm_num [κ₃], by norm_num [κ₃], by norm_num [η₁], by norm_num [η₁], hr, hr_lt,
    by norm_num [γ₁], by norm_num [γ₁], by norm_num [γ₂], by linarith, by linarith,
    coupledWitnessObj2D_differentiable, lipschitzWith_gradient_coupledWitnessObj2D,
    le_rfl, le_rfl, coupledWitnessObj2D_bddBelow, hseq, ?_⟩
  exact IsClusterConnIterSeq.tendsto_norm_gradient_zero hseq hτ (by norm_num [M_H])
    (by norm_num [εc]) (by norm_num [μ]) (by norm_num [a]) (by norm_num [a])
    (by norm_num [κ₃]) (by norm_num [κ₃]) (by norm_num [η₁]) (by norm_num [η₁])
    hr (by norm_num [γ₁]) (by norm_num [γ₁]) (by norm_num [γ₂])
    (by linarith) (by linarith) coupledWitnessObj2D_differentiable
    lipschitzWith_gradient_coupledWitnessObj2D le_rfl le_rfl coupledWitnessObj2D_bddBelow

end Papers.arxiv_2606_20498
