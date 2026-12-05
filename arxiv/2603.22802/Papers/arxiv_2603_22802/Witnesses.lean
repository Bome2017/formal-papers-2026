module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22802.ModifiedStability
public import Papers.arxiv_2603_22802.NonsmoothLaSalle

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2603.22802`)

Concrete 1D and 2D intended-domain non-vacuity witnesses on `EuclideanSpace ℝ (Fin 1)` and
`EuclideanSpace ℝ (Fin 2)` for the nonsmooth LaSalle and modified fixed-time stability theorems of
Kunal Garg, *"Equivalence of Finite- and Fixed-time Stability to Asymptotic Stability"*
(`arXiv:2603.22802`), built on `Papers.arxiv_2603_22802.NonsmoothLaSalle` and
`Papers.arxiv_2603_22802.ModifiedStability` under standard Lean axioms:

- **Theorem 2 (`\label{thm: FTS LaSalle}`, `witness_thm2_lasalle`)**: on `EuclideanSpace ℝ (Fin 1)`,
  the two-power modified field `g = normPowerField (-id) (1 / 2) (-1 / 2)` with quadratic Lyapunov
  function $V(x) = \frac{1}{2} \|x\|^2$ and comparison rate
  $\phi(r) = \mathrm{sgn}(r)(|r|^{3/4} + |r|^{5/4})$ satisfies all hypotheses and both finite- and
  fixed-time convergence conclusions of `exists_invariant_and_finiteTime_convergence_lasalle`
  with $T_M = 8$ and $V(x_0) > 0$.
- **Theorem 3 (`\label{thm: FxTS LaSalle second order}`, `witness_thm3_second_order_lasalle`)**: on
  `EuclideanSpace ℝ (Fin 1)`, the same system `g = normPowerField (-id) (1 / 2) (-1 / 2)` and
  $V(x) = \frac{1}{2}\|x\|^2$ satisfy $L_g V(x) = -(\|x\|^{3/2} + \|x\|^{5/2}) \in C^1$ and
  $L_g(L_g V)(x) \ge \frac{1}{4}((-L_g V(x))^{2/3} + (-L_g V(x))^{6/5})$, verifying all
  hypotheses and both finite- and fixed-time convergence conclusions of
  `exists_invariant_and_finiteTime_convergence_second_order_lasalle` with $T_M = 32$.
- **Theorem 4 (`\label{thm: FxTS second order}`, `witness_thm4_case_i`)**: the explicit
  non-gradient rotational cubic-damped vector field `thm4WitnessField`
  $f(x_1, x_2) = (-(x_1 + x_1^3 - x_2), -(x_2 + x_2^3 + x_1))$ satisfies
  `not_isGradientField_thm4WitnessField` and all hypotheses of
  `gas_and_normPower_isFixedTimeStable` with $\lambda_0 = 2$.
- **Theorem 5 (`\label{thm: FxTS second order gradient field}`, `witness_thm5_gradient_field`)**:
  the explicit negative gradient field `thm5WitnessField` $f(x_1, x_2) = (-x_1, -2 x_2)$ of
  $U(x_1, x_2) = \frac{1}{2}(x_1^2 + 2 x_2^2)$ satisfies all hypotheses of
  `piecewiseNorm_gradient_isFixedTimeStable` with $\lambda_0 = 1$.
-/

public section

namespace Papers.arxiv_2603_22802

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace Matrix

section Helpers

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma eigenvalues₀_last_ge_of_inner_ge {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {lam₀ : ℝ}
    (hquad : ∀ v : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin A v))
    (hH : A.IsHermitian) :
    lam₀ ≤ hH.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let k : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have h1 := hquad (b k)
  rw [hT.apply_eigenvectorBasis finrank_euclideanSpace k, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 k] at h1
  simp only [one_pow, mul_one] at h1; exact h1

private lemma fin2_vec_eq (f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ y, f₁ y]) = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
      fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ if i = 0 then f₀ y else f₁ y := by
  ext y i; fin_cases i <;> simp

private lemma hasFDerivAt_fin2_vec {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {df₀ df₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : HasFDerivAt f₀ df₀ x) (hf₁ : HasFDerivAt f₁ df₁ x) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h0 : ∀ v, df₀ v = M 0 0 * v 0 + M 0 1 * v 1)
    (h1 : ∀ v, df₁ v = M 1 0 * v 0 + M 1 1 * v 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ y, f₁ y])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) M) x := by
  let df := ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then df₀ else df₁
  have hpi : HasFDerivAt
      (fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ if i = 0 then f₀ y else f₁ y) df x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [simpa [df] using hf₀; simpa [df] using hf₁]
  rw [fin2_vec_eq]
  refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x
    hpi).congr_fderiv ?_
  ext v i
  have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) M) v = Matrix.toEuclideanLin M v :=
    LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M) v
  rw [hclm]
  fin_cases i <;> simp [df, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, h0 v, h1 v]

private lemma contDiff_fin2_vec {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hf₁ : ContDiff ℝ 1 f₁) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ y, f₁ y]) := by
  rw [fin2_vec_eq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [simpa using hf₀; simpa using hf₁])

private noncomputable def fin2Proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def lasalleWitnessField (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  normPowerField (-id) (1 / 2) (-1 / 2) x

private noncomputable def lasalleWitnessPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma continuous_lasalleWitnessField : Continuous lasalleWitnessField :=
  continuous_normPowerField continuous_id.neg neg_zero (by norm_num) (by norm_num)

private lemma hasUniqueForwardSolutions_lasalleWitnessField :
    HasUniqueForwardSolutions lasalleWitnessField := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := -id
  have hf₀_c1 : ContDiff ℝ 1 f₀ := contDiff_id.neg
  have hf₀_0 : f₀ 0 = 0 := neg_zero
  have hf₀_ne : ∀ x ≠ 0, f₀ x ≠ 0 := fun x hx h ↦ hx (neg_eq_zero.mp h)
  have hf₀_coerc : Filter.Tendsto (fun x ↦ ‖f₀ x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 1))) Filter.atTop := by
    simpa [f₀] using tendsto_norm_cocompact_atTop
  have hf₀_spec : IsUniformPosDefSpectral (symNegJacobian f₀) 2 := by
    refine ⟨le_rfl, by norm_num, fun x _ ↦ ⟨isHermitian_symNegJacobian f₀ x, ?_⟩⟩
    refine eigenvalues₀_last_ge_of_inner_ge (fun v ↦ ?_) (isHermitian_symNegJacobian f₀ x)
    rw [inner_toEuclideanLin_symNegJacobian]
    have hfderiv : fderiv ℝ f₀ x = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).hasFDerivAt.fderiv
    rw [hfderiv, neg_apply, ContinuousLinearMap.id_apply, inner_neg_right,
      real_inner_self_eq_norm_sq]
    linarith
  exact hasUniqueForwardSolutions_normPowerField hf₀_c1 hf₀_0 hf₀_ne hf₀_coerc
    (by norm_num) (by norm_num) (Or.inl hf₀_spec)

private lemma contDiff_lasalleWitnessPotential : ContDiff ℝ 1 lasalleWitnessPotential := by
  have heq : lasalleWitnessPotential =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * inner ℝ x x :=
    funext fun x ↦ by simp [lasalleWitnessPotential]
  rw [heq]; exact contDiff_const.mul (contDiff_id.inner (𝕜 := ℝ) contDiff_id)

private lemma hasStrictFDerivAt_lasalleWitnessPotential (x : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt lasalleWitnessPotential (innerSL ℝ x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp

private lemma isCompact_sublevel_lasalleWitnessPotential (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | lasalleWitnessPotential x ≤ c} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    (Real.sqrt (2 * max c 0))).of_isClosed_subset
    (isClosed_le contDiff_lasalleWitnessPotential.continuous continuous_const) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 2 * max c 0 := by
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ c at hx
    linarith [le_max_left c 0]
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

private lemma inner_lasalleWitnessField (x : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ x (lasalleWitnessField x) = -(‖x‖ ^ (3 / 2 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx; simp [lasalleWitnessField]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hneg_norm :
        ‖(-id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ = ‖x‖ := by simp
    rw [lasalleWitnessField, normPowerField_of_ne (-id) (1 / 2) (-1 / 2) hx, hneg_norm]
    change inner ℝ x (((‖x‖ ^ (1 / 2 : ℝ))⁻¹ + (‖x‖ ^ (-1 / 2 : ℝ))⁻¹) • (-x)) = _
    rw [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
      ← Real.rpow_neg hnx.le, ← Real.rpow_neg hnx.le,
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.rpow_natCast ‖x‖ 2]
    have h1 : ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hnx]; norm_num
    have h2 : ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add hnx]; norm_num
    linarith

private lemma setValuedLieDeriv_lasalleWitnessPotential (x : EuclideanSpace ℝ (Fin 1)) :
    setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x =
      {-(‖x‖ ^ (3 / 2 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ))} := by
  rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt lasalleWitnessField
    (hasStrictFDerivAt_lasalleWitnessPotential x), inner_lasalleWitnessField]

private lemma smoothLieDeriv_lasalleWitnessPotential (x : EuclideanSpace ℝ (Fin 1)) :
    smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x =
      -(‖x‖ ^ (3 / 2 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ)) := by
  rw [smoothLieDeriv_fderiv, (hasStrictFDerivAt_lasalleWitnessPotential x).hasFDerivAt.fderiv,
    innerSL_apply_apply, inner_lasalleWitnessField]

private lemma rpow_sum_inv_integrable_and_le {c p q : ℝ} (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q) :
    (∀ V₀ > 0, IntervalIntegrable (fun r : ℝ ↦ (c * (r ^ p + r ^ q))⁻¹)
      MeasureTheory.volume 0 V₀) ∧
    (∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (c * (r ^ p + r ^ q))⁻¹ ≤
      1 / (c * (1 - p)) + 1 / (c * (q - 1))) := by
  let g : ℝ → ℝ := fun r ↦ (c * (r ^ p + r ^ q))⁻¹
  have hg_meas : Measurable g :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).const_mul c).measurable.inv
  have hg_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r hr ↦ by
    dsimp only [g]
    exact inv_nonneg.mpr (mul_nonneg hc.le
      (add_nonneg (Real.rpow_nonneg hr p) (Real.rpow_nonneg hr q)))
  have hg_le_p : ∀ r : ℝ, 0 < r → g r ≤ c⁻¹ * r ^ (-p) := fun r hr ↦ by
    have hcrp : 0 < c * r ^ p := mul_pos hc (Real.rpow_pos_of_pos hr p)
    have hle : c * r ^ p ≤ c * (r ^ p + r ^ q) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr.le q)) hc.le
    calc g r = (c * (r ^ p + r ^ q))⁻¹ := rfl
      _ ≤ (c * r ^ p)⁻¹ := inv_anti₀ hcrp hle
      _ = c⁻¹ * r ^ (-p) := by rw [mul_inv, ← Real.rpow_neg hr.le]
  have hg_le_q : ∀ r : ℝ, 0 < r → g r ≤ c⁻¹ * r ^ (-q) := fun r hr ↦ by
    have hcrq : 0 < c * r ^ q := mul_pos hc (Real.rpow_pos_of_pos hr q)
    have hle : c * r ^ q ≤ c * (r ^ p + r ^ q) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hr.le p)) hc.le
    calc g r = (c * (r ^ p + r ^ q))⁻¹ := rfl
      _ ≤ (c * r ^ q)⁻¹ := inv_anti₀ hcrq hle
      _ = c⁻¹ * r ^ (-q) := by rw [mul_inv, ← Real.rpow_neg hr.le]
  have hint_p : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦ c⁻¹ * r ^ (-p))
      MeasureTheory.volume a b := fun a b ↦
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)).const_mul c⁻¹
  have hint1 : ∀ V₀ > 0, IntervalIntegrable g MeasureTheory.volume 0 V₀ := fun V₀ hV₀ ↦ by
    refine (hint_p 0 V₀).mono_fun' hg_meas.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ by
      rw [Set.uIoc_of_le hV₀.le] at hr
      dsimp only
      rw [Real.norm_of_nonneg (hg_nn r hr.1.le)]
      exact hg_le_p r hr.1
  have hle_one : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∫ r in (0 : ℝ)..b, g r ≤ 1 / (c * (1 - p)) := by
    intro b hb0 hb1
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · rw [intervalIntegral.integral_same]; positivity
    · have hae : (fun r ↦ g r) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 b)]
          (fun r ↦ c⁻¹ * r ^ (-p)) := by
        have hne0 : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc 0 b)), r ≠ (0 : ℝ) :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [hne0, ae_restrict_mem measurableSet_Icc] with r hr0 hr_icc
        exact hg_le_p r (lt_of_le_of_ne hr_icc.1 (Ne.symm hr0))
      have hmono := intervalIntegral.integral_mono_ae_restrict hb_pos.le
        (hint1 b hb_pos) (hint_p 0 b) hae
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < -p)),
        Real.zero_rpow (by linarith : -p + 1 ≠ 0), sub_zero] at hmono
      have hbr : b ^ (-p + 1) ≤ 1 := by
        simpa [show (-p + 1 : ℝ) = 1 - p by ring] using
          Real.rpow_le_one hb0 hb1 (by linarith : 0 ≤ 1 - p)
      have hbound : c⁻¹ * (b ^ (-p + 1) / (-p + 1)) ≤ 1 / (c * (1 - p)) := by
        calc c⁻¹ * (b ^ (-p + 1) / (-p + 1))
            ≤ c⁻¹ * (1 / (-p + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbr (by linarith))
                (inv_nonneg.mpr hc.le)
          _ = 1 / (c * (1 - p)) := by rw [show (-p + 1 : ℝ) = 1 - p by ring]; field_simp
      exact hmono.trans hbound
  refine ⟨hint1, fun r₀ hr₀ ↦ ?_⟩
  rcases le_or_gt r₀ 1 with hr₀1 | hr₀1
  · exact (hle_one r₀ hr₀ hr₀1).trans (le_add_of_nonneg_right (by positivity))
  · have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) r₀ := fun h0 ↦ by
      rw [Set.uIcc_of_le hr₀1.le] at h0; linarith [h0.1]
    have hint_q : IntervalIntegrable (fun r : ℝ ↦ c⁻¹ * r ^ (-q))
        MeasureTheory.volume 1 r₀ :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)).const_mul c⁻¹
    have hint_tail : IntervalIntegrable g MeasureTheory.volume 1 r₀ := by
      refine hint_q.mono_fun' hg_meas.aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ by
        rw [Set.uIoc_of_le hr₀1.le] at hr
        dsimp only
        rw [Real.norm_of_nonneg (hg_nn r (by linarith [hr.1]))]
        exact hg_le_q r (by linarith [hr.1])
    have hae_tail : (fun r ↦ g r) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 1 r₀)]
        (fun r ↦ c⁻¹ * r ^ (-q)) :=
      ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hg_le_q r (by linarith [hr.1])
    have hmono_tail := intervalIntegral.integral_mono_ae_restrict hr₀1.le
      hint_tail hint_q hae_tail
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨(by linarith : -q ≠ -1), hnot0⟩), Real.one_rpow] at hmono_tail
    have hnn_r₀ : 0 ≤ r₀ ^ (-q + 1) := Real.rpow_nonneg (by linarith) _
    have hbound_tail : c⁻¹ * ((r₀ ^ (-q + 1) - 1) / (-q + 1)) ≤ 1 / (c * (q - 1)) := by
      rw [show (r₀ ^ (-q + 1) - 1) / (-q + 1) = (1 - r₀ ^ (-q + 1)) / (q - 1) by
        have hqne1 : -q + 1 ≠ 0 := by linarith
        have hqne2 : q - 1 ≠ 0 := by linarith
        field_simp [hqne1, hqne2]; ring]
      calc c⁻¹ * ((1 - r₀ ^ (-q + 1)) / (q - 1))
          ≤ c⁻¹ * (1 / (q - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
              (inv_nonneg.mpr hc.le)
        _ = 1 / (c * (q - 1)) := by field_simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1 1 zero_lt_one) hint_tail]
    linarith [hle_one 1 zero_le_one le_rfl, hmono_tail.trans hbound_tail]

end Helpers

/-! ### 1. Theorem 2 Witness -/

section Theorem2Witness

private noncomputable def thm2WitnessPhi (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ)
  else -((-r) ^ (3 / 4 : ℝ) + (-r) ^ (5 / 4 : ℝ))

private lemma thm2WitnessPhi_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    thm2WitnessPhi r = r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

private lemma thm2WitnessPhi_of_neg {r : ℝ} (hr : r < 0) :
    thm2WitnessPhi r = -((-r) ^ (3 / 4 : ℝ) + (-r) ^ (5 / 4 : ℝ)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt_of_ge h)

private lemma thm2WitnessPhi_pos {r : ℝ} (hr : 0 < r) : 0 < thm2WitnessPhi r := by
  rw [thm2WitnessPhi_of_nonneg hr.le]
  exact add_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)

private lemma continuous_thm2WitnessPhi : Continuous thm2WitnessPhi := by
  let ψ : ℝ → ℝ := fun r ↦ r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ)
  have hψ : Continuous ψ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
  rw [← continuousOn_univ, ← Set.Ici_union_Iic]
  refine ContinuousOn.union_of_isClosed
    (hψ.continuousOn.congr fun r hr ↦ thm2WitnessPhi_of_nonneg hr)
    ((hψ.comp continuous_neg).neg.continuousOn.congr fun r hr ↦ ?_)
    isClosed_Ici isClosed_Iic
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [thm2WitnessPhi, ψ]
  · exact thm2WitnessPhi_of_neg hlt

private lemma strictMono_thm2WitnessPhi : StrictMono thm2WitnessPhi := by
  have hψ_mono : StrictMonoOn (fun r : ℝ ↦ r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ)) (Set.Ici 0) :=
    fun x hx y _ hxy ↦ add_lt_add
      (Real.rpow_lt_rpow hx hxy (by norm_num)) (Real.rpow_lt_rpow hx hxy (by norm_num))
  intro r₁ r₂ hlt
  rcases lt_trichotomy r₁ 0 with hr₁ | rfl | hr₁
  · rw [thm2WitnessPhi_of_neg hr₁]
    rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
    · rw [thm2WitnessPhi_of_neg hr₂, neg_lt_neg_iff]
      exact hψ_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    · rw [thm2WitnessPhi_of_nonneg le_rfl]
      simp only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0), add_zero, neg_lt_zero]
      exact add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
    · exact (neg_lt_zero.mpr (add_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (by linarith) _))).trans (thm2WitnessPhi_pos hr₂)
  · rw [thm2WitnessPhi_of_nonneg le_rfl]
    simp only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0), add_zero]
    exact thm2WitnessPhi_pos hlt
  · rw [thm2WitnessPhi_of_nonneg hr₁.le, thm2WitnessPhi_of_nonneg (hr₁.trans hlt).le]
    exact hψ_mono (Set.mem_Ici.mpr hr₁.le) (Set.mem_Ici.mpr (hr₁.trans hlt).le) hlt

/-- **Intended-domain 1D witness for Theorem 2**:
on `EuclideanSpace ℝ (Fin 1)`, the two-power modified system
`g = normPowerField (-id) (1 / 2) (-1 / 2)` with Lyapunov function $V(x) = \frac{1}{2}\|x\|^2$
and comparison rate $\phi(r) = \mathrm{sgn}(r)(|r|^{3/4} + |r|^{5/4})$ satisfies every hypothesis
of `exists_invariant_and_finiteTime_convergence_lasalle` (repaired Theorem 2) as well as both
finite-time and uniform fixed-time convergence ($T_M = 8$) with non-trivial initial states
$V(x_0) > 0$. -/
theorem witness_thm2_lasalle :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      normPowerField (-id) (1 / 2) (-1 / 2)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let φ : ℝ → ℝ := fun r ↦
      if 0 ≤ r then r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ)
      else -((-r) ^ (3 / 4 : ℝ) + (-r) ^ (5 / 4 : ℝ))
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {y | (0 : ℝ) ∈ setValuedLieDeriv g V y}
    Continuous g ∧ HasUniqueForwardSolutions g ∧
      IsClarkeRegular V ∧ (∀ x, 0 ≤ V x) ∧
      (∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin 1) | V x ≤ c}) ∧
      (∀ x, V x = 0 ↔ (0 : ℝ) ∈ setValuedLieDeriv g V x) ∧
      Continuous φ ∧ Monotone φ ∧ φ 0 = 0 ∧
      (∀ r ≠ 0, 0 < r * φ r) ∧
      (∀ V₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 V₀) ∧
      (∀ x, (0 : ℝ) ∉ setValuedLieDeriv g V x →
        ∀ a ∈ setValuedLieDeriv g V x, a ≤ -φ (V x)) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 1), 0 < V x₀) ∧
      (∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 1), 0 < V x₀ →
        let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | V y ≤ V x₀}
        let T₀ : ℝ := ∫ r in (0 : ℝ)..(V x₀), (φ r)⁻¹
        IsCompact S ∧ IsStronglyInvariant g S ∧ 0 ≤ T₀ ∧
          ∀ x : ℝ → EuclideanSpace ℝ (Fin 1), IsOdeSolution g x → x 0 = x₀ →
            ∀ t ≥ T₀, x t ∈ largestInvariantSubset g (M ∩ S)) ∧
      (∀ T_M > 0, (∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) →
        ∀ x₀ : EuclideanSpace ℝ (Fin 1),
          let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | V y ≤ V x₀}
          ∀ x : ℝ → EuclideanSpace ℝ (Fin 1), IsOdeSolution g x → x 0 = x₀ →
            ∀ t ≥ T_M, x t ∈ largestInvariantSubset g (M ∩ S)) := by
  change Continuous lasalleWitnessField ∧ HasUniqueForwardSolutions lasalleWitnessField ∧
    IsClarkeRegular lasalleWitnessPotential ∧ (∀ x, 0 ≤ lasalleWitnessPotential x) ∧
    (∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin 1) | lasalleWitnessPotential x ≤ c}) ∧
    (∀ x, lasalleWitnessPotential x = 0 ↔
      (0 : ℝ) ∈ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x) ∧
    Continuous thm2WitnessPhi ∧ Monotone thm2WitnessPhi ∧ thm2WitnessPhi 0 = 0 ∧
    (∀ r ≠ 0, 0 < r * thm2WitnessPhi r) ∧
    (∀ V₀ > 0, IntervalIntegrable (fun r ↦ (thm2WitnessPhi r)⁻¹) MeasureTheory.volume 0 V₀) ∧
    (∀ x, (0 : ℝ) ∉ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x →
      ∀ a ∈ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x,
        a ≤ -thm2WitnessPhi (lasalleWitnessPotential x)) ∧
    (∃ x₀ : EuclideanSpace ℝ (Fin 1), 0 < lasalleWitnessPotential x₀) ∧
    (∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (thm2WitnessPhi r)⁻¹ ≤ T_M) ∧
    _ ∧ _
  have hV_reg : IsClarkeRegular lasalleWitnessPotential :=
    isClarkeRegular_of_contDiff contDiff_lasalleWitnessPotential
  have hV_nn : ∀ x, 0 ≤ lasalleWitnessPotential x := fun x ↦ by
    dsimp [lasalleWitnessPotential]; positivity
  have hV_comp : ∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin 1) | lasalleWitnessPotential x ≤
    c} :=
    fun c _ ↦ isCompact_sublevel_lasalleWitnessPotential c
  have hV_zero : ∀ x, lasalleWitnessPotential x = 0 ↔
      (0 : ℝ) ∈ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x := by
    intro x
    rw [setValuedLieDeriv_lasalleWitnessPotential, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hnx : ‖x‖ = 0 := by
        dsimp [lasalleWitnessPotential] at hx
        exact sq_eq_zero_iff.mp (by linarith)
      simp [hnx]
    · intro hx
      have hsum : ‖x‖ ^ (3 / 2 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ) = 0 := by linarith
      have h32 : ‖x‖ ^ (3 / 2 : ℝ) = 0 := by
        linarith [Real.rpow_nonneg (norm_nonneg x) (3 / 2 : ℝ),
          Real.rpow_nonneg (norm_nonneg x) (5 / 2 : ℝ)]
      have hnx : ‖x‖ = 0 := (Real.rpow_eq_zero (norm_nonneg x) (by norm_num)).mp h32
      simp [lasalleWitnessPotential, hnx]
  have hφ0 : thm2WitnessPhi 0 = 0 := by simp [thm2WitnessPhi]
  have hφ_pos : ∀ r ≠ 0, 0 < r * thm2WitnessPhi r := by
    intro r hr
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · rw [thm2WitnessPhi_of_neg hneg]
      exact mul_pos_of_neg_of_neg hneg (neg_lt_zero.mpr
        (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)))
    · exact absurd rfl hr
    · exact mul_pos hpos (thm2WitnessPhi_pos hpos)
  obtain ⟨hint_raw, hle_raw⟩ := rpow_sum_inv_integrable_and_le
    (c := 1) (p := 3 / 4) (q := 5 / 4) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hφ_int : ∀ V₀ > 0,
      IntervalIntegrable (fun r ↦ (thm2WitnessPhi r)⁻¹) MeasureTheory.volume 0 V₀ := by
    intro V₀ hV₀
    refine (hint_raw V₀ hV₀).congr fun r hr ↦ ?_
    rw [Set.uIoc_of_le hV₀.le] at hr
    simp [thm2WitnessPhi_of_nonneg hr.1.le]
  have hφ_TM : ∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (thm2WitnessPhi r)⁻¹ ≤ T_M := by
    refine ⟨8, by norm_num, fun r₀ hr₀ ↦ ?_⟩
    have hcongr : ∫ r in (0 : ℝ)..r₀, (thm2WitnessPhi r)⁻¹ =
        ∫ r in (0 : ℝ)..r₀, ((1 : ℝ) * (r ^ (3 / 4 : ℝ) + r ^ (5 / 4 : ℝ)))⁻¹ := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hr₀] at hr
      simp [thm2WitnessPhi_of_nonneg hr.1]
    rw [hcongr]
    exact (hle_raw r₀ hr₀).trans (by norm_num)
  have hV_dec : ∀ x, (0 : ℝ) ∉ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x →
      ∀ a ∈ setValuedLieDeriv lasalleWitnessField lasalleWitnessPotential x,
        a ≤ -thm2WitnessPhi (lasalleWitnessPotential x) := by
    intro x _ a ha
    rw [setValuedLieDeriv_lasalleWitnessPotential, Set.mem_singleton_iff] at ha
    subst ha
    rw [thm2WitnessPhi_of_nonneg (hV_nn x)]
    have hle_vx : lasalleWitnessPotential x ≤ ‖x‖ ^ 2 := by
      dsimp [lasalleWitnessPotential]; linarith [sq_nonneg ‖x‖]
    have h1 : (lasalleWitnessPotential x) ^ (3 / 4 : ℝ) ≤ ‖x‖ ^ (3 / 2 : ℝ) := by
      calc (lasalleWitnessPotential x) ^ (3 / 4 : ℝ)
          ≤ (‖x‖ ^ 2) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (hV_nn x) hle_vx (by norm_num)
        _ = ‖x‖ ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num
    have h2 : (lasalleWitnessPotential x) ^ (5 / 4 : ℝ) ≤ ‖x‖ ^ (5 / 2 : ℝ) := by
      calc (lasalleWitnessPotential x) ^ (5 / 4 : ℝ)
          ≤ (‖x‖ ^ 2) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow (hV_nn x) hle_vx (by norm_num)
        _ = ‖x‖ ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num
    linarith
  have hx₀_pos : ∃ x₀ : EuclideanSpace ℝ (Fin 1), 0 < lasalleWitnessPotential x₀ :=
    ⟨EuclideanSpace.single 0 1, by simp [lasalleWitnessPotential]⟩
  obtain ⟨hpart1, hpart2⟩ := exists_invariant_and_finiteTime_convergence_lasalle
    continuous_lasalleWitnessField hasUniqueForwardSolutions_lasalleWitnessField
    hV_reg hV_nn hV_comp hV_zero continuous_thm2WitnessPhi strictMono_thm2WitnessPhi.monotone
    hφ0 hφ_pos hφ_int hV_dec
  exact ⟨continuous_lasalleWitnessField, hasUniqueForwardSolutions_lasalleWitnessField,
    hV_reg, hV_nn, hV_comp, hV_zero, continuous_thm2WitnessPhi, strictMono_thm2WitnessPhi.monotone,
    hφ0, hφ_pos, hφ_int, hV_dec, hx₀_pos, hφ_TM, hpart1, hpart2⟩

end Theorem2Witness

/-! ### 2. Theorem 3 Witness -/

section Theorem3Witness

private noncomputable def thm3WitnessPhi (r : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (r ^ (2 / 3 : ℝ) + r ^ (6 / 5 : ℝ))

private lemma contDiff_smoothLieDeriv_lasalleWitnessPotential :
    ContDiff ℝ 1 (smoothLieDeriv lasalleWitnessField lasalleWitnessPotential) := by
  have heq : smoothLieDeriv lasalleWitnessField lasalleWitnessPotential =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ -(‖x‖ ^ (3 / 2 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ)) :=
    funext smoothLieDeriv_lasalleWitnessPotential
  rw [heq]
  exact ((TauCeti.contDiff_norm_rpow_of_lt (k := 1) (p := 3 / 2) (by norm_num)).add
    (TauCeti.contDiff_norm_rpow_of_lt (k := 1) (p := 5 / 2) (by norm_num))).neg

private lemma setValuedLieDeriv_second_lasalleWitnessPotential
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    setValuedLieDeriv lasalleWitnessField
        (smoothLieDeriv lasalleWitnessField lasalleWitnessPotential) x =
      {(3 / 2 : ℝ) * ‖x‖ + 4 * ‖x‖ ^ 2 + (5 / 2 : ℝ) * ‖x‖ ^ 3} := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let W := smoothLieDeriv lasalleWitnessField lasalleWitnessPotential
  have hW_eq : W = fun y : EuclideanSpace ℝ (Fin 1) ↦
      -(‖y‖ ^ (3 / 2 : ℝ) + ‖y‖ ^ (5 / 2 : ℝ)) :=
    funext smoothLieDeriv_lasalleWitnessPotential
  have h32 := TauCeti.hasFDerivAt_norm_rpow_of_ne (3 / 2 : ℝ) hx
  have h52 := TauCeti.hasFDerivAt_norm_rpow_of_ne (5 / 2 : ℝ) hx
  have hW_fderiv : HasFDerivAt W
      (innerSL ℝ ((-((3 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) +
        (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ))) • x)) x := by
    rw [hW_eq]
    refine (h32.add h52).neg.congr_fderiv ?_
    ext v
    simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
    rw [show (3 / 2 - 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      show (5 / 2 - 2 : ℝ) = (1 / 2 : ℝ) by norm_num]
    ring
  have hW_strict : HasStrictFDerivAt W
      (innerSL ℝ ((-((3 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) +
        (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ))) • x)) x := by
    have hs := (contDiff_smoothLieDeriv_lasalleWitnessPotential.contDiffAt (x :=
      x)).hasStrictFDerivAt
      hW_fderiv.differentiableAt.hasFDerivAt one_ne_zero
    rwa [hW_fderiv.fderiv] at hs
  rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt lasalleWitnessField hW_strict]
  congr 1
  have hneg_norm :
      ‖(-id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ = ‖x‖ := by simp
  rw [lasalleWitnessField, normPowerField_of_ne (-id) (1 / 2) (-1 / 2) hx, hneg_norm]
  change inner ℝ ((-((3 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) +
    (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ))) • x)
    (((‖x‖ ^ (1 / 2 : ℝ))⁻¹ + (‖x‖ ^ (-1 / 2 : ℝ))⁻¹) • (-x)) = _
  rw [real_inner_smul_left, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
    ← Real.rpow_neg hnx.le, ← Real.rpow_neg hnx.le, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num]
  have ha : ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ) = ‖x‖ := by
    rw [← Real.rpow_add hnx, ← Real.rpow_add hnx]
    norm_num
  have hb : ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 := by
    rw [← Real.rpow_add hnx, ← Real.rpow_natCast ‖x‖ 2]
    norm_num
  have hc : ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 3 := by
    rw [← Real.rpow_add hnx, ← Real.rpow_add hnx, ← Real.rpow_natCast ‖x‖ 3]
    norm_num
  calc -(3 / 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + 5 / 2 * ‖x‖ ^ (1 / 2 : ℝ)) *
          ((‖x‖ ^ (-(1 / 2 : ℝ)) + ‖x‖ ^ (1 / 2 : ℝ)) * -‖x‖ ^ 2)
      = -(3 / 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + 5 / 2 * ‖x‖ ^ (1 / 2 : ℝ)) *
          ((‖x‖ ^ (-(1 / 2 : ℝ)) + ‖x‖ ^ (1 / 2 : ℝ)) * -‖x‖ ^ (2 : ℝ)) := by
          rw [← Real.rpow_natCast ‖x‖ 2]; norm_num
    _ = (3 / 2 : ℝ) * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (2 : ℝ)) +
          4 * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ)) +
          (5 / 2 : ℝ) * (‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ)) := by ring
    _ = (3 / 2 : ℝ) * ‖x‖ + 4 * ‖x‖ ^ 2 + (5 / 2 : ℝ) * ‖x‖ ^ 3 := by
          rw [ha, hb, hc]

private lemma thm3WitnessPhi_le_second_lie {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    thm3WitnessPhi (-smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x) ≤
      (3 / 2 : ℝ) * ‖x‖ + 4 * ‖x‖ ^ 2 + (5 / 2 : ℝ) * ‖x‖ ^ 3 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [smoothLieDeriv_lasalleWitnessPotential, neg_neg]
  set r : ℝ := ‖x‖
  set u : ℝ := r ^ (3 / 2 : ℝ) + r ^ (5 / 2 : ℝ)
  have hu_pos : 0 < u := add_pos (Real.rpow_pos_of_pos hnx _) (Real.rpow_pos_of_pos hnx _)
  have h2_23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have h2_65 : (2 : ℝ) ^ (6 / 5 : ℝ) ≤ 3 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) < 5), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hquad_nn : 0 ≤ 4 * r ^ 2 := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · have hu_le : u ≤ 2 * r ^ (3 / 2 : ℝ) := by
      have h53 : r ^ (5 / 2 : ℝ) ≤ r ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hnx hr1 (by norm_num)
      linarith
    have hu23 : u ^ (2 / 3 : ℝ) ≤ 2 * r := by
      calc u ^ (2 / 3 : ℝ)
          ≤ (2 * r ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (r ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnx.le _)
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * r := by
            rw [← Real.rpow_mul hnx.le]; norm_num
        _ ≤ 2 * r := mul_le_mul_of_nonneg_right h2_23 hnx.le
    have hu65 : u ^ (6 / 5 : ℝ) ≤ 3 * r := by
      have hr95 : r ^ (9 / 5 : ℝ) ≤ r := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hnx hr1 (by norm_num : (1 : ℝ) ≤ 9 / 5)
      calc u ^ (6 / 5 : ℝ)
          ≤ (2 * r ^ (3 / 2 : ℝ)) ^ (6 / 5 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
        _ = (2 : ℝ) ^ (6 / 5 : ℝ) * (r ^ (3 / 2 : ℝ)) ^ (6 / 5 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnx.le _)
        _ = (2 : ℝ) ^ (6 / 5 : ℝ) * r ^ (9 / 5 : ℝ) := by
            rw [← Real.rpow_mul hnx.le]; norm_num
        _ ≤ 3 * r := mul_le_mul h2_65 hr95 (Real.rpow_nonneg hnx.le _) (by norm_num)
    have hcub_nn : 0 ≤ (5 / 2 : ℝ) * r ^ 3 := by positivity
    dsimp only [thm3WitnessPhi]
    linarith
  · have hu_le : u ≤ 2 * r ^ (5 / 2 : ℝ) := by
      have h35 : r ^ (3 / 2 : ℝ) ≤ r ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num)
      linarith
    have hu23 : u ^ (2 / 3 : ℝ) ≤ 2 * r ^ 3 := by
      have hr53 : r ^ (5 / 3 : ℝ) ≤ r ^ 3 := by
        have h := Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num : (5 / 3 : ℝ) ≤ (3 : ℕ))
        rwa [Real.rpow_natCast] at h
      calc u ^ (2 / 3 : ℝ)
          ≤ (2 * r ^ (5 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (r ^ (5 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnx.le _)
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * r ^ (5 / 3 : ℝ) := by
            rw [← Real.rpow_mul hnx.le]; norm_num
        _ ≤ 2 * r ^ 3 := mul_le_mul h2_23 hr53 (Real.rpow_nonneg hnx.le _) (by norm_num)
    have hu65 : u ^ (6 / 5 : ℝ) ≤ 3 * r ^ 3 := by
      calc u ^ (6 / 5 : ℝ)
          ≤ (2 * r ^ (5 / 2 : ℝ)) ^ (6 / 5 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
        _ = (2 : ℝ) ^ (6 / 5 : ℝ) * (r ^ (5 / 2 : ℝ)) ^ (6 / 5 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnx.le _)
        _ = (2 : ℝ) ^ (6 / 5 : ℝ) * r ^ 3 := by
            rw [← Real.rpow_mul hnx.le, show (5 / 2 : ℝ) * (6 / 5 : ℝ) = (3 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ 3 * r ^ 3 := mul_le_mul_of_nonneg_right h2_65 (by positivity)
    have hlin_nn : 0 ≤ (3 / 2 : ℝ) * r := by positivity
    have hcub_nn : 0 ≤ r ^ 3 := by positivity
    dsimp only [thm3WitnessPhi]
    linarith

/-- **Intended-domain 1D witness for Theorem 3**:
on `EuclideanSpace ℝ (Fin 1)`, `g = normPowerField (-id) (1 / 2) (-1 / 2)` and
$V(x) = \frac{1}{2}\|x\|^2$ satisfy $L_g V \in C^1$, $L_g V \le 0$, and
$L_g(L_g V)(x) \ge \phi(-L_g V(x))$ with
$\phi(r) = \frac{1}{4}(r^{2/3} + r^{6/5})$, verifying every hypothesis of
`exists_invariant_and_finiteTime_convergence_second_order_lasalle` as well as both finite-time
and uniform fixed-time convergence ($T_M =
  32$) and non-triviality of $\{x \mid L_g V(x) \ne 0\}$. -/
theorem witness_thm3_second_order_lasalle :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      normPowerField (-id) (1 / 2) (-1 / 2)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let φ : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * (r ^ (2 / 3 : ℝ) + r ^ (6 / 5 : ℝ))
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {y | smoothLieDeriv g V y = 0}
    Continuous g ∧ HasUniqueForwardSolutions g ∧
      ContDiff ℝ 1 V ∧
      (∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 1) | V x ≤ c}) ∧
      (∀ x, smoothLieDeriv g V x ≤ 0) ∧
      g 0 = 0 ∧ LocallyLipschitzOn ({0}ᶜ) g ∧ LocallyLipschitz (gradient V) ∧
      ContinuousOn φ (Set.Ici 0) ∧ MonotoneOn φ (Set.Ici 0) ∧
      φ 0 = 0 ∧ (∀ r > 0, 0 < φ r) ∧
      (∀ r₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 r₀) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), smoothLieDeriv g V x ≠ 0 →
        ∀ a ∈ setValuedLieDeriv g (smoothLieDeriv g V) x, φ (-smoothLieDeriv g V x) ≤ a) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 1), smoothLieDeriv g V x₀ ≠ 0) ∧
      (∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 1),
        let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | V y ≤ V x₀}
        let T₀ : ℝ := ∫ v in (0 : ℝ)..(-smoothLieDeriv g V x₀), (φ v)⁻¹
        IsCompact S ∧ IsStronglyInvariant g S ∧ 0 ≤ T₀ ∧
          ∀ x : ℝ → EuclideanSpace ℝ (Fin 1), IsOdeSolution g x → x 0 = x₀ →
            ∀ t ≥ T₀, x t ∈ largestInvariantSubset g (M ∩ S)) ∧
      (∀ T_M > 0, (∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) →
        ∀ x₀ : EuclideanSpace ℝ (Fin 1),
          let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | V y ≤ V x₀}
          ∀ x : ℝ → EuclideanSpace ℝ (Fin 1), IsOdeSolution g x → x 0 = x₀ →
            ∀ t ≥ T_M, x t ∈ largestInvariantSubset g (M ∩ S)) := by
  change Continuous lasalleWitnessField ∧ HasUniqueForwardSolutions lasalleWitnessField ∧
    ContDiff ℝ 1 lasalleWitnessPotential ∧
    (∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 1) | lasalleWitnessPotential x ≤ c}) ∧
    (∀ x, smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x ≤ 0) ∧
    lasalleWitnessField 0 = 0 ∧ LocallyLipschitzOn ({0}ᶜ) lasalleWitnessField ∧
    LocallyLipschitz (gradient lasalleWitnessPotential) ∧
    ContinuousOn thm3WitnessPhi (Set.Ici 0) ∧ MonotoneOn thm3WitnessPhi (Set.Ici 0) ∧
    thm3WitnessPhi 0 = 0 ∧ (∀ r > 0, 0 < thm3WitnessPhi r) ∧
    (∀ r₀ > 0, IntervalIntegrable (fun r ↦ (thm3WitnessPhi r)⁻¹) MeasureTheory.volume 0 r₀) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x ≠ 0 →
      ∀ a ∈ setValuedLieDeriv lasalleWitnessField
        (smoothLieDeriv lasalleWitnessField lasalleWitnessPotential) x,
        thm3WitnessPhi (-smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x) ≤ a) ∧
    (∃ x₀ : EuclideanSpace ℝ (Fin 1),
      smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x₀ ≠ 0) ∧
    (∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (thm3WitnessPhi r)⁻¹ ≤ T_M) ∧
    _ ∧ _
  have hLV_nonpos : ∀ x, smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x ≤ 0 := by
    intro x; rw [smoothLieDeriv_lasalleWitnessPotential]
    linarith [Real.rpow_nonneg (norm_nonneg x) (3 / 2 : ℝ),
      Real.rpow_nonneg (norm_nonneg x) (5 / 2 : ℝ)]
  have hg0 : lasalleWitnessField 0 = 0 := normPowerField_zero (-id) (1 / 2) (-1 / 2)
  have hg_lip : LocallyLipschitzOn ({0}ᶜ) lasalleWitnessField :=
    locallyLipschitzOn_normPowerField_compl_zero contDiff_id.neg
      (fun x hx h ↦ hx (neg_eq_zero.mp h)) (1 / 2) (-1 / 2)
  have hgradV_eq : gradient lasalleWitnessPotential = id := funext fun x ↦ by
    rw [gradient, (hasStrictFDerivAt_lasalleWitnessPotential x).hasFDerivAt.fderiv]
    exact (InnerProductSpace.toDual ℝ _).symm_apply_eq.mpr (by ext v; simp)
  have hgradV_lip : LocallyLipschitz (gradient lasalleWitnessPotential) := by
    rw [hgradV_eq]
    exact fun x ↦ ⟨1, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by simp⟩
  have hφ_cont : ContinuousOn thm3WitnessPhi (Set.Ici 0) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).const_mul (1 / 4 : ℝ)).continuousOn
  have hφ_mono : MonotoneOn thm3WitnessPhi (Set.Ici 0) := fun x hx y _ hxy ↦
    mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow hx hxy (by norm_num))
        (Real.rpow_le_rpow hx hxy (by norm_num)))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hφ0 : thm3WitnessPhi 0 = 0 := by
    simp [thm3WitnessPhi, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (6 / 5 : ℝ) ≠ 0)]
  have hφ_pos : ∀ r > 0, 0 < thm3WitnessPhi r := fun r hr ↦
    mul_pos (by norm_num) (add_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _))
  obtain ⟨hφ_int, hle_raw⟩ := rpow_sum_inv_integrable_and_le
    (c := 1 / 4) (p := 2 / 3) (q := 6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hφ_TM : ∃ T_M > 0, ∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (thm3WitnessPhi r)⁻¹ ≤ T_M :=
    ⟨32, by norm_num, fun r₀ hr₀ ↦ (hle_raw r₀ hr₀).trans (by norm_num)⟩
  have hLLV : ∀ x : EuclideanSpace ℝ (Fin 1),
      smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x ≠ 0 →
      ∀ a ∈ setValuedLieDeriv lasalleWitnessField
        (smoothLieDeriv lasalleWitnessField lasalleWitnessPotential) x,
        thm3WitnessPhi (-smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x) ≤ a := by
    intro x hx_ne a ha
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [smoothLieDeriv_lasalleWitnessPotential] at hx_ne
      simp at hx_ne
    rw [setValuedLieDeriv_second_lasalleWitnessPotential hx0, Set.mem_singleton_iff] at ha
    subst ha
    exact thm3WitnessPhi_le_second_lie hx0
  have hx₀_ne : ∃ x₀ : EuclideanSpace ℝ (Fin 1),
      smoothLieDeriv lasalleWitnessField lasalleWitnessPotential x₀ ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    rw [smoothLieDeriv_lasalleWitnessPotential]
    simp
  obtain ⟨hpart1, hpart2⟩ := exists_invariant_and_finiteTime_convergence_second_order_lasalle
    continuous_lasalleWitnessField hasUniqueForwardSolutions_lasalleWitnessField
    contDiff_lasalleWitnessPotential isCompact_sublevel_lasalleWitnessPotential
    hLV_nonpos hg0 hg_lip hgradV_lip hφ_cont hφ_mono hφ0 hφ_pos hφ_int hLLV
  exact ⟨continuous_lasalleWitnessField, hasUniqueForwardSolutions_lasalleWitnessField,
    contDiff_lasalleWitnessPotential, isCompact_sublevel_lasalleWitnessPotential,
    hLV_nonpos, hg0, hg_lip, hgradV_lip, hφ_cont, hφ_mono, hφ0, hφ_pos, hφ_int, hLLV,
    hx₀_ne, hφ_TM, hpart1, hpart2⟩

end Theorem3Witness

/-! ### 3. Theorem 4 Witness (`\label{thm: FxTS second order}`, Case `(i)`) -/

section Theorem4Witness

/-- Explicit 2D non-gradient rotational cubic-damped vector field
$f(x_1, x_2) = (-(x_1 + x_1^3 - x_2),\; -(x_2 + x_2^3 + x_1))$ witnessing Theorem 4
(`gas_and_normPower_fxts`) under spectral condition `(i)` with $\lambda_0 = 2$. -/
@[expose] noncomputable def thm4WitnessField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-(x 0 + (x 0) ^ 3 - x 1), -(x 1 + (x 1) ^ 3 + x 0)]

theorem thm4WitnessField_def :
    thm4WitnessField = fun x : EuclideanSpace ℝ (Fin 2) ↦
      !₂[-(x 0 + (x 0) ^ 3 - x 1), -(x 1 + (x 1) ^ 3 + x 0)] := rfl

@[simp] theorem thm4WitnessField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    thm4WitnessField x = !₂[-(x 0 + (x 0) ^ 3 - x 1), -(x 1 + (x 1) ^ 3 + x 0)] := rfl

private noncomputable def thm4WitnessFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
    !![-(1 + 3 * (x 0) ^ 2), (1 : ℝ); (-1 : ℝ), -(1 + 3 * (x 1) ^ 2)]

private lemma hasFDerivAt_thm4WitnessField (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt thm4WitnessField (thm4WitnessFDeriv x) x :=
  hasFDerivAt_fin2_vec
    (((fin2Proj 0).hasFDerivAt.add
      ((hasDerivAt_pow 3 (fin2Proj 0 x)).comp_hasFDerivAt x (fin2Proj 0).hasFDerivAt)).sub
      (fin2Proj 1).hasFDerivAt).neg
    (((fin2Proj 1).hasFDerivAt.add
      ((hasDerivAt_pow 3 (fin2Proj 1 x)).comp_hasFDerivAt x (fin2Proj 1).hasFDerivAt)).add
      (fin2Proj 0).hasFDerivAt).neg _
    (fun v ↦ by simp [fin2Proj]; ring) (fun v ↦ by simp [fin2Proj]; ring)

private lemma contDiff_thm4WitnessField : ContDiff ℝ 1 thm4WitnessField :=
  contDiff_fin2_vec
    (((fin2Proj 0).contDiff.add ((fin2Proj 0).contDiff.pow 3)).sub (fin2Proj 1).contDiff).neg
    (((fin2Proj 1).contDiff.add ((fin2Proj 1).contDiff.pow 3)).add (fin2Proj 0).contDiff).neg

/-- `thm4WitnessField` is genuinely non-gradient (its Jacobian at the origin is skew-symmetric in
its off-diagonal entries, violating Schwarz symmetry of a Hessian). -/
theorem not_isGradientField_thm4WitnessField : ¬ IsGradientField thm4WitnessField := by
  rintro ⟨U, hU⟩
  have hf : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt U (innerSL ℝ (-thm4WitnessField y)) y := by
    filter_upwards with y; convert (hU y).hasFDerivAt using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hsymm := second_derivative_symmetric_of_eventually hf
    ((innerSL ℝ).toContinuousLinearMap.hasFDerivAt.comp 0 (hasFDerivAt_thm4WitnessField 0).neg)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  simp [thm4WitnessFDeriv, EuclideanSpace.inner_single_right, Matrix.mulVec,
    dotProduct] at hsymm; norm_num at hsymm

/-- **Intended-domain 2D witness for Theorem 4 (`\label{thm: FxTS second order}`, case `(i)`)**:
`thm4WitnessField` on `EuclideanSpace ℝ (Fin 2)` satisfies every hypothesis of
`gas_and_normPower_isFixedTimeStable` with $\lambda_0 = 2$, yielding global asymptotic stability of
$\dot{x} = f(x)$ and fixed-time stability of `normPowerField thm4WitnessField p q`. -/
theorem witness_thm4_case_i {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) :
    ContDiff ℝ 1 thm4WitnessField ∧ thm4WitnessField 0 = 0 ∧ (∀ x ≠ 0, thm4WitnessField x ≠ 0) ∧
      Filter.Tendsto (fun x ↦ ‖thm4WitnessField x‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      IsUniformPosDefSpectral (symNegJacobian thm4WitnessField) 2 ∧
      IsGloballyAsymptoticallyStable thm4WitnessField ∧
      IsFixedTimeStable (normPowerField thm4WitnessField p q) := by
  have hf0 : thm4WitnessField 0 = 0 := by ext i; fin_cases i <;> simp [thm4WitnessField]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ≤ inner ℝ (-thm4WitnessField x) x := by
    intro x; rw [fin2_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.neg_apply, RCLike.inner_apply, conj_trivial, thm4WitnessField,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg ((x 0) ^ 2), sq_nonneg ((x 1) ^ 2)]
  have hfne : ∀ x ≠ 0, thm4WitnessField x ≠ 0 := fun x hx hfx ↦ by
    have h1 := hquad x; rw [hfx, neg_zero, inner_zero_left] at h1
    exact hx (norm_eq_zero.mp (by nlinarith [norm_nonneg x]))
  have hcoerc : Filter.Tendsto (fun x ↦ ‖thm4WitnessField x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun x ↦ ?_) tendsto_norm_cocompact_atTop
    by_cases hx : x = 0
    · subst hx; simp
    · have h1 := hquad x; have h2 := real_inner_le_norm (-thm4WitnessField x) x
      rw [norm_neg] at h2; nlinarith [norm_pos_iff.mpr hx]
  have hspec : IsUniformPosDefSpectral (symNegJacobian thm4WitnessField) 2 := by
    refine ⟨by omega, by norm_num, fun x _ ↦ ⟨isHermitian_symNegJacobian _ x, ?_⟩⟩
    refine eigenvalues₀_last_ge_of_inner_ge (fun v ↦ ?_) (isHermitian_symNegJacobian _ x)
    rw [inner_toEuclideanLin_symNegJacobian, (hasFDerivAt_thm4WitnessField x).fderiv, fin2_norm_sq]
    change 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) ≤ -2 * inner ℝ v (Matrix.toEuclideanLin _ v)
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 * v 0), sq_nonneg (x 1 * v 1)]
  exact ⟨contDiff_thm4WitnessField, hf0, hfne, hcoerc, hspec,
    gas_and_normPower_isFixedTimeStable contDiff_thm4WitnessField
      hf0 hfne hcoerc hp0 hp1 hq (Or.inl hspec)⟩

end Theorem4Witness

/-! ### 4. Theorem 5 Witness (`\label{thm: FxTS second order gradient field}`, Case `(i)`) -/

section Theorem5Witness

/-- Explicit 2D strongly convex potential $U(x_1, x_2) = \frac{1}{2}(x_1^2 + 2x_2^2)$ with
negative gradient field $f(x_1, x_2) = (-x_1, -2x_2)$ witnessing Theorem 5
(`piecewiseNorm_gradient_isFixedTimeStable`) under spectral condition `(i)` with $\lambda_0 = 1$. -/
@[expose] noncomputable def thm5WitnessField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 0, -2 * x 1]

theorem thm5WitnessField_def :
    thm5WitnessField = fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-x 0, -2 * x 1] := rfl

@[simp] theorem thm5WitnessField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    thm5WitnessField x = !₂[-x 0, -2 * x 1] := rfl

private noncomputable def thm5WitnessPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2)

private lemma hasGradientAt_thm5WitnessPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt thm5WitnessPotential (-thm5WitnessField x) x := by
  have hderiv := ((((hasDerivAt_pow 2 (fin2Proj 0 x)).comp_hasFDerivAt x
      (fin2Proj 0).hasFDerivAt).add (((hasDerivAt_pow 2 (fin2Proj 1 x)).comp_hasFDerivAt x
        (fin2Proj 1).hasFDerivAt).const_mul 2)).const_mul (1 / 2 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]; refine hderiv.congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    PiLp.neg_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, thm5WitnessField,
    Matrix.cons_val_zero, Matrix.cons_val_one, fin2Proj, PiLp.proj_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_thm5WitnessField (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt thm5WitnessField
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) !![(-1 : ℝ), 0; 0, -2]) x :=
  hasFDerivAt_fin2_vec (fin2Proj 0).hasFDerivAt.neg
    ((fin2Proj 1).hasFDerivAt.const_mul (-2 : ℝ)) _
    (fun v ↦ by simp [fin2Proj]) (fun v ↦ by simp [fin2Proj])

private lemma contDiff_thm5WitnessField : ContDiff ℝ 1 thm5WitnessField :=
  contDiff_fin2_vec (fin2Proj 0).contDiff.neg (contDiff_const.mul (fin2Proj 1).contDiff)

/-- `thm5WitnessField` is a negative gradient field with potential `thm5WitnessPotential`. -/
theorem isGradientField_thm5WitnessField : IsGradientField thm5WitnessField :=
  ⟨thm5WitnessPotential, hasGradientAt_thm5WitnessPotential⟩

/-- **Intended-domain 2D witness for Theorem 5 (`\label{thm: FxTS second order gradient field}`,
case `(i)`)**: `thm5WitnessField` on `EuclideanSpace ℝ (Fin 2)` satisfies every hypothesis of
`piecewiseNorm_gradient_isFixedTimeStable` with $\lambda_0 = 1$, yielding fixed-time stability of
`piecewiseNormField thm5WitnessField α β (piecewiseMatchConst α β)`. -/
theorem witness_thm5_gradient_field {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : β < 0) :
    IsGradientField thm5WitnessField ∧ ContDiff ℝ 1 thm5WitnessField ∧
      thm5WitnessField 0 = 0 ∧ (∀ x ≠ 0, thm5WitnessField x ≠ 0) ∧
      Filter.Tendsto (fun x ↦ -lineIntegralPotential thm5WitnessField x)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atBot ∧
      IsUniformPosDefSpectral (halfSymNegJacobian thm5WitnessField) 1 ∧
      IsFixedTimeStable (piecewiseNormField thm5WitnessField α β (piecewiseMatchConst α β)) := by
  have hgrad : IsGradientField thm5WitnessField := isGradientField_thm5WitnessField
  have hf0 : thm5WitnessField 0 = 0 := by ext i; fin_cases i <;> simp [thm5WitnessField]
  have hfne : ∀ x ≠ 0, thm5WitnessField x ≠ 0 := fun x hx hfx ↦ hx (by
    ext i; fin_cases i
    · simpa [thm5WitnessField] using congr_fun (congr_arg WithLp.ofLp hfx) 0
    · simpa [thm5WitnessField] using congr_fun (congr_arg WithLp.ofLp hfx) 1)
  have hpot_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      lineIntegralPotential thm5WitnessField x = thm5WitnessPotential x := by
    intro x; rw [lineIntegralPotential_def]
    dsimp only [thm5WitnessPotential]
    simp_rw [show ∀ s : ℝ, inner ℝ (thm5WitnessField (s • x)) x =
        -(((x 0) ^ 2 + 2 * (x 1) ^ 2) * s) from fun s ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial,
        thm5WitnessField, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring]
    rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul,
      integral_id]; ring
  have hcoerc : Filter.Tendsto (fun x ↦ -lineIntegralPotential thm5WitnessField x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atBot := by
    rw [Filter.tendsto_neg_atBot_iff]
    refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
      (((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_norm_cocompact_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    dsimp only [Function.comp_apply]; rw [hpot_eq x, fin2_norm_sq, thm5WitnessPotential]
    nlinarith [sq_nonneg (x 1)]
  have hspec : IsUniformPosDefSpectral (halfSymNegJacobian thm5WitnessField) 1 := by
    refine ⟨by omega, zero_lt_one, fun x _ ↦ ⟨isHermitian_halfSymNegJacobian _ x, ?_⟩⟩
    refine eigenvalues₀_last_ge_of_inner_ge (fun v ↦ ?_) (isHermitian_halfSymNegJacobian _ x)
    rw [inner_toEuclideanLin_halfSymNegJacobian, (hasFDerivAt_thm5WitnessField x).fderiv,
      fin2_norm_sq]
    change 1 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) ≤ -inner ℝ v (Matrix.toEuclideanLin _ v)
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 1)]
  exact ⟨hgrad, contDiff_thm5WitnessField, hf0, hfne, hcoerc, hspec,
    piecewiseNorm_gradient_isFixedTimeStable hgrad contDiff_thm5WitnessField
      hf0 hfne hcoerc hα0 hα1 hβ (Or.inl hspec)⟩

/-- Concrete non-trivial Filippov solution witness on `EuclideanSpace ℝ (Fin 1)` starting at
`x₀ = (1) ≠ 0` for `normPowerField (-id) (1 / 2) (-1 / 2)`. -/
theorem witness_filippovSolution :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsFilippovSolution (normPowerField (-id) (1 / 2) (-1 / 2)) x ∧ x 0 ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
    flowOfUnique lasalleWitnessField hasUniqueForwardSolutions_lasalleWitnessField x₀
  refine ⟨x, isFilippovSolution_of_isOdeSolution_of_continuous continuous_lasalleWitnessField
    (flowOfUnique_spec hasUniqueForwardSolutions_lasalleWitnessField x₀).1, ?_⟩
  dsimp only [x]
  rw [(flowOfUnique_spec hasUniqueForwardSolutions_lasalleWitnessField x₀).2]
  simp [x₀]

end Theorem5Witness

end Papers.arxiv_2603_22802
