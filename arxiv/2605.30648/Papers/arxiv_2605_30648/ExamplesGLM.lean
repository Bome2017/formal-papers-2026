module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.ModelsAndAlgorithms

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Linear Models with Logistic Link

Formalization of `Appendix/Examples.tex` (`\label{prop:glm}`, lines 271–299) of
`arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad, under standard Lean axioms.

## Main declarations

- `glmLoss_isNonnegC2`: twice continuous differentiability and non-negativity of `glmLoss`.
- `glmLoss_isNUS`: `(3 M_q / 16, M_q / 4)` non-uniform smoothness of `glmLoss`.
- `glmLoss_optVal_eq_zero`: `optVal (glmLoss x y) = 0` under realizable labels.
- `glm_unconditioned_pl_counterexample`: counterexample showing the necessity of design
  conditioning for the non-uniform Łojasiewicz inequality in `\label{prop:glm}`.
- `glmLoss_isNonUniformLojasiewicz`: sharp conditioned non-uniform Łojasiewicz bound.

## Source correspondence

- `Appendix/Examples.tex` (`\label{prop:glm}`, lines 271–299).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### Finite-sum and rank-one operator-norm helpers -/

section OpNormHelpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem clmLpOpNorm_zero {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    clmLpOpNorm p q (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) = 0 := by
  apply le_antisymm _ (clmLpOpNorm_nonneg hp hq 0)
  rw [clmLpOpNorm_le_iff hp hq]; intro _ _; simp [lpNorm_zero q hq]

private theorem clmLpOpNorm_sum_le {α : Type*} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : Finset α) (T : α → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)) :
    clmLpOpNorm p q (∑ a ∈ s, T a) ≤ ∑ a ∈ s, clmLpOpNorm p q (T a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [clmLpOpNorm_zero hp hq]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (clmLpOpNorm_add_le hp hq (T a) (∑ b ∈ u, T b)).trans (add_le_add le_rfl ih)

private noncomputable def rankOneCLM (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v).smulRight v

private theorem rankOneCLM_apply (v h : EuclideanSpace ℝ ι) : rankOneCLM v h = ⟪v, h⟫ • v := by
  simp [rankOneCLM]

private theorem clmLpOpNorm_rankOneCLM {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (v : EuclideanSpace ℝ ι) :
    clmLpOpNorm p q (rankOneCLM v) = (lpNorm q v) ^ 2 := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hqv_nn : 0 ≤ lpNorm q v := lpNorm_nonneg hq1 v
  apply le_antisymm
  · rw [clmLpOpNorm_le_iff hp1 hq1]; intro h hh
    rw [rankOneCLM_apply, lpNorm_smul hq1, real_inner_comm]
    have hin := (abs_inner_le_lpNorm_mul_lpNorm hpq h v).trans
      (mul_le_of_le_one_left hqv_nn hh)
    exact (mul_le_mul_of_nonneg_right hin hqv_nn).trans_eq (sq (lpNorm q v)).symm
  · obtain ⟨d, hd, hdv⟩ := exists_unit_lpNorm_inner_eq hpq v
    have hle := lpNorm_apply_le_clmLpOpNorm hp1 hq1 (rankOneCLM v) d
    rw [rankOneCLM_apply, lpNorm_smul hq1, real_inner_comm, hdv, abs_of_nonneg hqv_nn] at hle
    exact (sq (lpNorm q v)).le.trans (hle.trans
      ((mul_le_mul_of_nonneg_left hd (clmLpOpNorm_nonneg hp1 hq1 _)).trans_eq (mul_one _)))

end OpNormHelpers


section GLM

private theorem logisticLink_pos (z : ℝ) : 0 < logisticLink z := by
  rw [logisticLink_def]; positivity

private theorem logisticLink_lt_one (z : ℝ) : logisticLink z < 1 := by
  rw [logisticLink_def]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-z)])

private theorem one_sub_logisticLink_eq (z : ℝ) :
    1 - logisticLink z = Real.exp (-z) * logisticLink z := by
  rw [logisticLink_def]; have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  field_simp; ring

private theorem logisticLink_mul_one_sub_pos (z : ℝ) :
    0 < logisticLink z * (1 - logisticLink z) :=
  mul_pos (logisticLink_pos z) (by linarith [logisticLink_lt_one z])

private theorem logisticLink_mul_one_sub_le_quarter (z : ℝ) :
    logisticLink z * (1 - logisticLink z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticLink z - 1 / 2)]

private theorem hasDerivAt_logisticLink (z : ℝ) :
    HasDerivAt logisticLink (logisticLink z * (1 - logisticLink z)) z := by
  have hfn : logisticLink = (fun t : ℝ ↦ 1 + Real.exp (-t))⁻¹ := by
    ext t; exact logisticLink_def t
  rw [hfn]
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_id z).neg.exp.const_add (1 : ℝ)
  refine (hexp.inv (by positivity : 1 + Real.exp (-z) ≠ 0)).congr_deriv ?_
  have h1 : 1 - (1 + Real.exp (-z))⁻¹ = Real.exp (-z) * (1 + Real.exp (-z))⁻¹ := by
    simpa [logisticLink_def] using one_sub_logisticLink_eq z
  change -(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2 =
    (1 + Real.exp (-z))⁻¹ * (1 - (1 + Real.exp (-z))⁻¹)
  rw [h1]
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  field_simp

private theorem contDiff_logisticLink {k : WithTop ℕ∞} : ContDiff ℝ k logisticLink := by
  have hfn : logisticLink = (fun t : ℝ ↦ 1 + Real.exp (-t))⁻¹ := by
    ext t; exact logisticLink_def t
  rw [hfn]; exact (contDiff_const.add contDiff_id.neg.exp).inv fun _ ↦ by positivity

private noncomputable def glmSampleLoss {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (yi : ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  2⁻¹ * (logisticLink ⟪v, θ⟫ - yi) ^ 2

private noncomputable def glmSampleGrad {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (yi : ℝ) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((logisticLink ⟪v, θ⟫ - yi) * (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫))) • v

private theorem hasGradientAt_glmSampleLoss {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (yi : ℝ) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (glmSampleLoss v yi) (glmSampleGrad v yi θ) θ := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2⁻¹ * (s - yi) ^ 2) (t - yi) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * (s - yi) ^ 2)
        (2⁻¹ * (2 * (t - yi) ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id t).sub_const yi).pow 2).const_mul (2⁻¹ : ℝ)
    exact hd.congr_deriv (by ring)
  have hcomp : HasFDerivAt (glmSampleLoss v yi)
      (((logisticLink ⟪v, θ⟫ - yi) *
        (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫))) • L) θ :=
    ((hsq (logisticLink ⟪v, θ⟫)).comp ⟪v, θ⟫
      (hasDerivAt_logisticLink ⟪v, θ⟫)).comp_hasFDerivAt θ L.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h; simp [glmSampleGrad, L]

private theorem hessianCLM_glmSampleLoss {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (yi : ℝ) (θ : EuclideanSpace ℝ ι) :
    hessianCLM (glmSampleLoss v yi) θ =
      ((1 - 2 * logisticLink ⟪v, θ⟫) *
          (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) * (logisticLink ⟪v, θ⟫ - yi) +
        (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) ^ 2) • rankOneCLM v := by
  rw [hessianCLM_def, gradient_eq (hasGradientAt_glmSampleLoss v yi)]
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v
  let ψ : ℝ → ℝ := fun s ↦ (s - yi) * (s * (1 - s))
  have hψ : ∀ s : ℝ, HasDerivAt ψ ((1 - 2 * s) * (s - yi) + s * (1 - s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - yi) 1 s := (hasDerivAt_id s).sub_const yi
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * s) s := by
      have hd : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - s) + s * (-1)) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)
      exact hd.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hgrad_fd : HasFDerivAt (glmSampleGrad v yi)
      (((((1 - 2 * logisticLink ⟪v, θ⟫) * (logisticLink ⟪v, θ⟫ - yi) +
          logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) *
        (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫))) • L).smulRight v) θ :=
    (((hψ (logisticLink ⟪v, θ⟫)).comp ⟪v, θ⟫
      (hasDerivAt_logisticLink ⟪v, θ⟫)).comp_hasFDerivAt θ L.hasFDerivAt).smul_const v
  have hsca : ((1 - 2 * logisticLink ⟪v, θ⟫) * (logisticLink ⟪v, θ⟫ - yi) +
      logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) *
      (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) =
      (1 - 2 * logisticLink ⟪v, θ⟫) * (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) *
        (logisticLink ⟪v, θ⟫ - yi) + (logisticLink ⟪v, θ⟫ * (1 - logisticLink ⟪v, θ⟫)) ^ 2 := by
    ring
  rw [hgrad_fd.fderiv]; ext h
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, rankOneCLM_apply, L,
    InnerProductSpace.toDual_apply_apply, smul_smul, smul_eq_mul, hsca]

private theorem hasGradientAt_glmLoss {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (glmLoss x y) ((n : ℝ)⁻¹ • ∑ i : Fin n, glmSampleGrad (x i) (y i) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun η ↦ ∑ i : Fin n, glmSampleLoss (x i) (y i) η)
      (∑ i : Fin n, InnerProductSpace.toDual ℝ _ (glmSampleGrad (x i) (y i) θ)) θ := by
    convert HasFDerivAt.sum fun i (_ : i ∈ (univ : Finset (Fin n))) ↦
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_glmSampleLoss (x i) (y i) θ) with η
    simp
  have heq : glmLoss x y = fun η ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, glmSampleLoss (x i) (y i) η := by
    ext η; rw [glmLoss_def, mul_inv]
    simp only [glmSampleLoss, ← Finset.mul_sum]; ring
  rw [heq]; convert hsum.const_mul (n : ℝ)⁻¹ using 1; rw [map_smul, map_sum]

/-- The GLM squared-error objective with logistic link is twice continuously differentiable and
non-negative everywhere (`IsNonnegC2`). -/
theorem glmLoss_isNonnegC2 {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    IsNonnegC2 (glmLoss x y) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hfn : glmLoss x y =
        fun θ ↦ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (logisticLink ⟪x i, θ⟫ - y i) ^ 2 := by
      ext θ; exact glmLoss_def x y θ
    rw [hfn]; refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    exact ((contDiff_logisticLink.comp
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (x i)).contDiff).sub contDiff_const).pow 2
  · rw [glmLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The GLM squared-error objective with logistic link satisfies `(3 M_q / 16, M_q / 4)`
non-uniform smoothness (`IsNUS`), where `M_q = max_i ‖x_i‖_q²`. -/
theorem glmLoss_isNUS {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    let M : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    IsNUS p q (3 * M / 16) (M / 4) (glmLoss x y) := by
  intro M
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hM_nn : 0 ≤ M := (sq_nonneg (lpNorm q (x 0))).trans
    (Finset.le_sup' (fun i : Fin n ↦ (lpNorm q (x i)) ^ 2) (Finset.mem_univ 0))
  rw [isNUS_iff]
  refine ⟨hpq, by positivity, by positivity, fun θ ↦ ?_⟩
  have hgrad_eq : gradient (glmLoss x y) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (glmSampleLoss (x i) (y i)) := by
    ext η d; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [(hasGradientAt_glmLoss x y η).gradient]
    simp [(hasGradientAt_glmSampleLoss _ _ η).gradient]
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (glmSampleLoss (x i) (y i))) θ :=
    fun i ↦ by
      rw [gradient_eq (hasGradientAt_glmSampleLoss (x i) (y i))]
      have hπ : ContDiff ℝ 1 (fun η : EuclideanSpace ℝ ι ↦ logisticLink ⟪x i, η⟫) :=
        contDiff_logisticLink.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (x i)).contDiff
      exact (((hπ.sub contDiff_const).mul (hπ.mul (contDiff_const.sub hπ))).smul
        contDiff_const).differentiable one_ne_zero θ
  have hfderiv : hessianCLM (glmLoss x y) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, hessianCLM (glmSampleLoss (x i) (y i)) θ := by
    rw [hessianCLM_def, hgrad_eq]; simp_rw [hessianCLM_def]
    exact ((HasFDerivAt.sum fun i _ ↦ (hdiff i).hasFDerivAt).const_smul (n : ℝ)⁻¹).fderiv
  have hsample_bound : ∀ i : Fin n,
      hessianOpNorm p q (glmSampleLoss (x i) (y i)) θ ≤
        (glmSampleLoss (x i) (y i) θ / 4 + 3 / 16) * M := fun i ↦ by
    rw [hessianOpNorm_def, hessianCLM_glmSampleLoss, clmLpOpNorm_smul hp1 hq1,
      clmLpOpNorm_rankOneCLM hpq (x i)]
    let a : ℝ := logisticLink ⟪x i, θ⟫ - y i
    let b : ℝ := logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫)
    have hb0 : 0 ≤ b := (logisticLink_mul_one_sub_pos ⟪x i, θ⟫).le
    have hb4 : b ≤ 1 / 4 := logisticLink_mul_one_sub_le_quarter ⟪x i, θ⟫
    have h12 : |1 - 2 * logisticLink ⟪x i, θ⟫| ≤ 1 :=
      abs_le.mpr ⟨by linarith [logisticLink_lt_one ⟪x i, θ⟫],
        by linarith [logisticLink_pos ⟪x i, θ⟫]⟩
    have hc_le : |(1 - 2 * logisticLink ⟪x i, θ⟫) * b * a + b ^ 2| ≤
        glmSampleLoss (x i) (y i) θ / 4 + 3 / 16 := by
      have htri := abs_add_le ((1 - 2 * logisticLink ⟪x i, θ⟫) * b * a) (b ^ 2)
      rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (sq_nonneg b)] at htri
      have hprod1 : |1 - 2 * logisticLink ⟪x i, θ⟫| * b ≤ 1 / 4 := by nlinarith
      have hprod2 : |1 - 2 * logisticLink ⟪x i, θ⟫| * b * |a| ≤ |a| / 4 := by
        nlinarith [abs_nonneg a]
      have ha_am : |a| ≤ (a ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
      have hb_sq : b ^ 2 ≤ 1 / 16 := by nlinarith
      simp only [glmSampleLoss]; change _ ≤ 2⁻¹ * a ^ 2 / 4 + 3 / 16; linarith
    have hs_nn : 0 ≤ glmSampleLoss (x i) (y i) θ / 4 + 3 / 16 := by
      have hgl : 0 ≤ glmSampleLoss (x i) (y i) θ := by dsimp [glmSampleLoss]; positivity
      linarith
    exact mul_le_mul hc_le
      (Finset.le_sup' (fun j : Fin n ↦ (lpNorm q (x j)) ^ 2) (Finset.mem_univ i))
      (sq_nonneg _) hs_nn
  rw [hessianOpNorm_def, hfderiv, clmLpOpNorm_smul hp1 hq1,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc (n : ℝ)⁻¹ * clmLpOpNorm p q (∑ i : Fin n, hessianCLM (glmSampleLoss (x i) (y i)) θ)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, hessianOpNorm p q (glmSampleLoss (x i) (y i)) θ := by
        simp_rw [hessianOpNorm_def]
        exact mul_le_mul_of_nonneg_left
          (clmLpOpNorm_sum_le hp1 hq1 univ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (glmSampleLoss (x i) (y i) θ / 4 + 3 / 16) * M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsample_bound i)
          (inv_nonneg.mpr hn_pos.le)
    _ = 3 * M / 16 + M / 4 * glmLoss x y θ := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_div, glmLoss_def]
        simp only [glmSampleLoss, ← Finset.mul_sum]; field_simp [hn_pos.ne']; ring

/-- Realizable GLM labels `y_i = σ(⟪x_i, θ*⟫)` imply `optVal (glmLoss x y) = 0`. -/
theorem glmLoss_optVal_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {θStar : EuclideanSpace ℝ ι} (hy : ∀ i : Fin n, y i = logisticLink ⟪x i, θStar⟫) :
    optVal (glmLoss x y) = 0 := by
  have hc2 := glmLoss_isNonnegC2 x y
  apply le_antisymm _ hc2.optVal_nonneg
  refine (hc2.optVal_le θStar).trans_eq ?_; rw [glmLoss_def]; simp [hy]

/-- Counterexample showing that without a positive design-conditioning lower bound, a single-sample
realizable GLM instance satisfying `‖x_0‖₂ ≤ 1`, `‖θ*‖₂ ≤ 1`, `y_0 ∈ [0, 1]`, and
`y_0 = σ(⟪x_0, θ*⟫)` violates the unconditioned non-uniform Łojasiewicz inequality with modulus
`64 υ(θ)² min(υ(θ), υ(θ*))²`. -/
theorem glm_unconditioned_pl_counterexample :
    ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
      (θStar θ : EuclideanSpace ℝ (Fin 1)),
      (∀ i : Fin 1, ‖x i‖ ≤ 1) ∧
      ‖θStar‖ ≤ 1 ∧
      (∀ i : Fin 1, y i ∈ Set.Icc 0 1) ∧
      (∀ i : Fin 1, y i = logisticLink ⟪x i, θStar⟫) ∧
      lpNorm 2 (gradient (glmLoss x y) θ) <
        64 * (glmUpsilon x θ) ^ 2 * (min (glmUpsilon x θ) (glmUpsilon x θStar)) ^ 2 *
          (glmLoss x y θ - optVal (glmLoss x y)) ^ ((1 : ℝ) / 2) := by
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 / 1000 : ℝ))
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  let y : Fin 1 → ℝ := fun i ↦ logisticLink ⟪x i, θStar⟫
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  refine ⟨x, y, θStar, θ, ?_, by simp [θStar],
    fun i ↦ ⟨(logisticLink_pos _).le, (logisticLink_lt_one _).le⟩, fun _ ↦ rfl, ?_⟩
  · intro _; rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    exact Real.sqrt_le_one.mpr (by norm_num [x])
  · rw [glmLoss_optVal_eq_zero x y (fun _ ↦ rfl), sub_zero]
    let z : ℝ := (1 / 1000 : ℝ)
    have hz_in : ⟪x 0, θ⟫ = z := by simp [PiLp.inner_apply, x, θ, z]
    have hy0 : y 0 = 1 / 2 := by
      simp [y, θStar, logisticLink_def]; norm_num
    let π : ℝ := logisticLink z
    have hπ_gt_half : (1 : ℝ) / 2 < π := by
      rw [one_div, show π = (1 + Real.exp (-z))⁻¹ from logisticLink_def z]
      exact inv_strictAnti₀ (by positivity)
        (by linarith [Real.exp_lt_one_iff.mpr (by norm_num [z] : -z < 0)])
    have h1_sub_π : (1 : ℝ) / 3 ≤ 1 - π := by
      have hexp_lb : (999 / 1000 : ℝ) ≤ Real.exp (-z) := by
        have h1 : (999 / 1000 : ℝ) = -z + 1 := by norm_num [z]
        rw [h1]; exact Real.add_one_le_exp (-z)
      have hexp_ub : 1 + Real.exp (-z) ≤ 2 := by
        linarith [Real.exp_lt_one_iff.mpr (by norm_num [z] : -z < 0)]
      have heq : 1 - π = Real.exp (-z) / (1 + Real.exp (-z)) := by
        rw [one_sub_logisticLink_eq, logisticLink_def, div_eq_mul_inv]
      rw [heq, le_div_iff₀ (by positivity)]; linarith
    have hups_θ : (1 : ℝ) / 6 ≤ glmUpsilon x θ := by
      rw [glmUpsilon_def, Finset.le_inf'_iff]; intro i _; fin_cases i
      dsimp; rw [hz_in]; nlinarith
    have hups_star : glmUpsilon x θStar = 1 / 4 := by
      simp [glmUpsilon_def, θStar, logisticLink_def]; norm_num
    have hmin_lb : (1 : ℝ) / 6 ≤ min (glmUpsilon x θ) (glmUpsilon x θStar) :=
      le_min hups_θ (by linarith)
    have hloss_eq : glmLoss x y θ = 2⁻¹ * (π - 1 / 2) ^ 2 := by
      rw [glmLoss_def, Fin.sum_univ_one, hz_in, hy0]; ring
    have hrpow_lb : (π - 1 / 2) / 2 ≤ (glmLoss x y θ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, hloss_eq]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (π - 1 / 2)])
    have hgrad_ub : lpNorm 2 (gradient (glmLoss x y) θ) ≤ (π - 1 / 2) / 4000 := by
      rw [(hasGradientAt_glmLoss x y θ).gradient, Fin.sum_univ_one]
      simp only [Nat.cast_one, inv_one, one_smul, glmSampleGrad, hz_in, hy0,
        lpNorm_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
      have hx_norm : lpNorm 2 (x 0) = 1 / 1000 := by
        rw [lpNorm_two, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        have hsq : ‖(x 0).ofLp 0‖ ^ 2 = (1 / 1000 : ℝ) ^ 2 := by norm_num [x]
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have hpos_coeff : 0 ≤ (π - 1 / 2) * (π * (1 - π)) :=
        mul_nonneg (by linarith) (logisticLink_mul_one_sub_pos z).le
      rw [hx_norm, abs_of_nonneg hpos_coeff]
      nlinarith [logisticLink_mul_one_sub_le_quarter z]
    have hsq1 : (1 / 36 : ℝ) ≤ (glmUpsilon x θ) ^ 2 := by nlinarith
    have hsq2 : (1 / 36 : ℝ) ≤ (min (glmUpsilon x θ) (glmUpsilon x θStar)) ^ 2 := by nlinarith
    have hprod_sq : (1 / 1296 : ℝ) ≤
        (glmUpsilon x θ) ^ 2 * (min (glmUpsilon x θ) (glmUpsilon x θStar)) ^ 2 := by nlinarith
    have hrhs_lb : (2 / 81 : ℝ) * (π - 1 / 2) ≤
        64 * (glmUpsilon x θ) ^ 2 * (min (glmUpsilon x θ) (glmUpsilon x θStar)) ^ 2 *
          (glmLoss x y θ) ^ ((1 : ℝ) / 2) := by
      have h1 : 64 * (1 / 1296 : ℝ) * ((π - 1 / 2) / 2) ≤
          64 * ((glmUpsilon x θ) ^ 2 * (min (glmUpsilon x θ) (glmUpsilon x θStar)) ^ 2) *
            (glmLoss x y θ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul (by linarith) hrpow_lb (by linarith) (by positivity)
      linarith
    linarith

private theorem logisticLink_deriv_eq_inv_cosh_sum (z : ℝ) :
    logisticLink z * (1 - logisticLink z) = (2 + Real.exp z + Real.exp (-z))⁻¹ := by
  rw [one_sub_logisticLink_eq, logisticLink_def]
  have h1 : 1 + Real.exp (-z) ≠ 0 := by positivity
  have h2 : 2 + Real.exp z + Real.exp (-z) ≠ 0 := by
    positivity [Real.exp_pos z, Real.exp_pos (-z)]
  have hexp_mul : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp; linear_combination hexp_mul

private theorem min_logisticLink_deriv_le_of_Icc {z₁ z₂ ξ : ℝ} (h₁ : z₂ ≤ ξ) (h₂ : ξ ≤ z₁) :
    min (logisticLink z₁ * (1 - logisticLink z₁)) (logisticLink z₂ * (1 - logisticLink z₂)) ≤
      logisticLink ξ * (1 - logisticLink ξ) := by
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      2 + Real.exp u + Real.exp (-u) ≤ 2 + Real.exp v + Real.exp (-v) := by
    intro u v hu huv
    let a : ℝ := Real.exp u; let b : ℝ := Real.exp v
    have ha1 : 1 ≤ a := Real.one_le_exp hu; have hab : a ≤ b := Real.exp_le_exp.mpr huv
    have ha_pos : 0 < a := Real.exp_pos u; have hb_pos : 0 < b := Real.exp_pos v
    rw [Real.exp_neg, Real.exp_neg]; change 2 + a + a⁻¹ ≤ 2 + b + b⁻¹
    have hdiff : 0 ≤ (b - a) * (a * b - 1) / (a * b) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos ha_pos hb_pos).le
    have hid : (2 + b + b⁻¹) - (2 + a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
      field_simp; ring
    linarith
  rcases le_or_gt 0 ξ with hξ_nn | hξ_neg
  · refine (min_le_left _ _).trans ?_
    rw [logisticLink_deriv_eq_inv_cosh_sum z₁, logisticLink_deriv_eq_inv_cosh_sum ξ]
    exact inv_anti₀ (by positivity [Real.exp_pos ξ, Real.exp_pos (-ξ)]) (hmono hξ_nn h₂)
  · refine (min_le_right _ _).trans ?_
    rw [logisticLink_deriv_eq_inv_cosh_sum z₂, logisticLink_deriv_eq_inv_cosh_sum ξ]
    have hm := hmono (by linarith : 0 ≤ -ξ) (by linarith : -ξ ≤ -z₂)
    rw [neg_neg, neg_neg] at hm
    exact inv_anti₀ (by positivity [Real.exp_pos ξ, Real.exp_pos (-ξ)])
      (by linarith : 2 + Real.exp ξ + Real.exp (-ξ) ≤ 2 + Real.exp z₂ + Real.exp (-z₂))

private theorem four_mul_sq_logisticLink_sub_le (z₁ z₂ : ℝ) :
    4 * (logisticLink z₁ - logisticLink z₂) ^ 2 ≤
      (logisticLink z₁ - logisticLink z₂) * (z₁ - z₂) := by
  have hlt : ∀ {a b : ℝ}, b < a →
      4 * (logisticLink a - logisticLink b) ^ 2 ≤ (logisticLink a - logisticLink b) * (a - b) := by
    intro a b hab
    obtain ⟨ξ, _, hξ_eq⟩ := exists_deriv_eq_slope logisticLink hab
      (contDiff_logisticLink (k := 1)).continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_logisticLink x).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_logisticLink ξ).deriv, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hξ_eq
    have hdiff_pos : 0 < logisticLink a - logisticLink b := by
      rw [← hξ_eq]; exact mul_pos (logisticLink_mul_one_sub_pos ξ) (sub_pos.mpr hab)
    have hdiff_ub : logisticLink a - logisticLink b ≤ (a - b) / 4 := by
      rw [← hξ_eq]; nlinarith [logisticLink_mul_one_sub_le_quarter ξ]
    nlinarith
  rcases lt_trichotomy z₂ z₁ with h | rfl | h
  · exact hlt h
  · simp
  · convert hlt h using 1 <;> ring

private theorem min_deriv_mul_abs_sub_le_abs_logisticLink_sub (z₁ z₂ : ℝ) :
    min (logisticLink z₁ * (1 - logisticLink z₁)) (logisticLink z₂ * (1 - logisticLink z₂)) *
        |z₁ - z₂| ≤
      |logisticLink z₁ - logisticLink z₂| := by
  have hlt : ∀ {a b : ℝ}, b < a →
      min (logisticLink a * (1 - logisticLink a)) (logisticLink b * (1 - logisticLink b)) *
          |a - b| ≤
        |logisticLink a - logisticLink b| := by
    intro a b hab
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope logisticLink hab
      (contDiff_logisticLink (k := 1)).continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_logisticLink x).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_logisticLink ξ).deriv, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hξ_eq
    have hab_pos : 0 < a - b := sub_pos.mpr hab
    have hdiff_pos : 0 < logisticLink a - logisticLink b := by
      rw [← hξ_eq]; exact mul_pos (logisticLink_mul_one_sub_pos ξ) hab_pos
    rw [abs_of_pos hab_pos, abs_of_pos hdiff_pos, ← hξ_eq]
    exact mul_le_mul_of_nonneg_right (min_logisticLink_deriv_le_of_Icc hξ_mem.1.le hξ_mem.2.le)
      hab_pos.le
  rcases lt_trichotomy z₂ z₁ with h | rfl | h
  · exact hlt h
  · simp
  · rw [min_comm, abs_sub_comm z₁ z₂, abs_sub_comm (logisticLink z₁) (logisticLink z₂)]
    exact hlt h

/-- Under realizable labels `y_i = σ(⟪x_i, θ*⟫)` and design conditioning
`σ_min² ‖u‖_p² ≤ (1/n) ∑_i ⟪x_i, u⟫²` (`σ_min > 0`), the GLM objective satisfies the
non-uniform Łojasiewicz condition with exponent `τ = 1/2` and modulus
`μ(θ) = 4 √2 σ_min υ(θ) min(υ(θ), υ(θ*))`. -/
theorem glmLoss_isNonUniformLojasiewicz {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {θStar : EuclideanSpace ℝ ι} (hy : ∀ i : Fin n, y i = logisticLink ⟪x i, θStar⟫)
    {σMin : ℝ} (hσ : 0 < σMin)
    (hcond : ∀ u : EuclideanSpace ℝ ι,
      σMin ^ 2 * (lpNorm p u) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, u⟫ ^ 2) :
    IsNonUniformLojasiewicz q (1 / 2)
      (fun θ ↦ 4 * Real.sqrt 2 * σMin * glmUpsilon x θ *
        min (glmUpsilon x θ) (glmUpsilon x θStar))
      (glmLoss x y) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hups_pos : ∀ η : EuclideanSpace ℝ ι, 0 < glmUpsilon x η := fun η ↦ by
    rw [glmUpsilon_def, Finset.lt_inf'_iff]; exact fun i _ ↦ logisticLink_mul_one_sub_pos ⟪x i, η⟫
  rw [isNonUniformLojasiewicz_iff, glmLoss_optVal_eq_zero x y hy]
  refine ⟨⟨by norm_num, by norm_num⟩, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)) hσ)
      (hups_pos θ)) (lt_min (hups_pos θ) (hups_pos θStar))
  · rw [sub_zero, ← Real.sqrt_eq_rpow]
    by_cases hθ_eq : θ = θStar
    · subst hθ_eq; have hzero : glmLoss x y θ = 0 := by rw [glmLoss_def]; simp [hy]
      rw [hzero, Real.sqrt_zero, mul_zero]; exact lpNorm_nonneg hq1 _
    have hnorm_pos : 0 < lpNorm p (θ - θStar) := lt_of_le_of_ne (lpNorm_nonneg hp1 _)
      (Ne.symm ((lpNorm_eq_zero_iff hp1).not.mpr (sub_ne_zero.mpr hθ_eq)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hbound_a : 8 * glmUpsilon x θ * glmLoss x y θ ≤
        lpNorm q (gradient (glmLoss x y) θ) * lpNorm p (θ - θStar) := by
      have hterm : ∀ i : Fin n,
          4 * glmUpsilon x θ * (logisticLink ⟪x i, θ⟫ - y i) ^ 2 ≤
            ⟪θ - θStar, glmSampleGrad (x i) (y i) θ⟫ := fun i ↦ by
        rw [glmSampleGrad, inner_smul_right, real_inner_comm (x i) (θ - θStar),
          inner_sub_right, hy i]
        have hmvt := four_mul_sq_logisticLink_sub_le ⟪x i, θ⟫ ⟪x i, θStar⟫
        have hups_le : glmUpsilon x θ ≤ logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫) := by
          rw [glmUpsilon_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
        have hmvt_nn : 0 ≤ (logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) *
            (⟪x i, θ⟫ - ⟪x i, θStar⟫) := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hmvt
        calc 4 * glmUpsilon x θ * (logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) ^ 2
            = glmUpsilon x θ * (4 * (logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) ^ 2) := by
              ring
          _ ≤ glmUpsilon x θ * ((logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) *
                (⟪x i, θ⟫ - ⟪x i, θStar⟫)) :=
              mul_le_mul_of_nonneg_left hmvt (hups_pos θ).le
          _ ≤ (logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫)) *
                ((logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) *
                  (⟪x i, θ⟫ - ⟪x i, θStar⟫)) := mul_le_mul_of_nonneg_right hups_le hmvt_nn
          _ = (logisticLink ⟪x i, θ⟫ - logisticLink ⟪x i, θStar⟫) *
                (logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫)) *
                  (⟪x i, θ⟫ - ⟪x i, θStar⟫) := by ring
      have hinner_lb :
          8 * glmUpsilon x θ * glmLoss x y θ ≤ ⟪θ - θStar, gradient (glmLoss x y) θ⟫ := by
        rw [(hasGradientAt_glmLoss x y θ).gradient, inner_smul_right, inner_sum]
        calc 8 * glmUpsilon x θ * glmLoss x y θ
            = (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * glmUpsilon x θ * (logisticLink ⟪x i, θ⟫ - y i) ^ 2 := by
              rw [glmLoss_def, ← Finset.mul_sum]; ring
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪θ - θStar, glmSampleGrad (x i) (y i) θ⟫ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
                (inv_nonneg.mpr hn_pos.le)
      exact hinner_lb.trans ((inner_le_lpNorm_mul_lpNorm hpq _ _).trans_eq (mul_comm _ _))
    let mυ : ℝ := min (glmUpsilon x θ) (glmUpsilon x θStar)
    have hmυ_pos : 0 < mυ := lt_min (hups_pos θ) (hups_pos θStar)
    have hbound_b : mυ * σMin * lpNorm p (θ - θStar) ≤
        Real.sqrt 2 * Real.sqrt (glmLoss x y θ) := by
      have hsq_le : (mυ * σMin * lpNorm p (θ - θStar)) ^ 2 ≤ 2 * glmLoss x y θ := by
        calc (mυ * σMin * lpNorm p (θ - θStar)) ^ 2
            = mυ ^ 2 * (σMin ^ 2 * (lpNorm p (θ - θStar)) ^ 2) := by ring
          _ ≤ mυ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, θ - θStar⟫ ^ 2) :=
              mul_le_mul_of_nonneg_left (hcond (θ - θStar)) (sq_nonneg mυ)
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (mυ * |⟪x i, θ⟫ - ⟪x i, θStar⟫|) ^ 2 := by
              rw [← mul_assoc, mul_comm (mυ ^ 2), mul_assoc, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_sub_right, mul_pow, sq_abs]
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (logisticLink ⟪x i, θ⟫ - y i) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hn_pos.le)
              have hm_le : mυ ≤ min (logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫))
                  (logisticLink ⟪x i, θStar⟫ * (1 - logisticLink ⟪x i, θStar⟫)) := by
                refine min_le_min ?_ ?_ <;> rw [glmUpsilon_def] <;>
                  exact Finset.inf'_le _ (Finset.mem_univ i)
              have h1 : mυ * |⟪x i, θ⟫ - ⟪x i, θStar⟫| ≤ |logisticLink ⟪x i, θ⟫ - y i| := by
                rw [hy i]
                exact (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)).trans
                  (min_deriv_mul_abs_sub_le_abs_logisticLink_sub _ _)
              have hsq := pow_le_pow_left₀ (mul_nonneg hmυ_pos.le (abs_nonneg _)) h1 2
              rwa [sq_abs] at hsq
          _ = 2 * glmLoss x y θ := by rw [glmLoss_def]; ring
      rw [← Real.sqrt_mul zero_le_two]; exact Real.le_sqrt_of_sq_le hsq_le
    have hloss_nn : 0 ≤ glmLoss x y θ := (glmLoss_isNonnegC2 x y).nonneg θ
    refine le_of_mul_le_mul_right ?_ hnorm_pos
    calc (4 * Real.sqrt 2 * σMin * glmUpsilon x θ * mυ * Real.sqrt (glmLoss x y θ)) *
            lpNorm p (θ - θStar)
        = (4 * Real.sqrt 2 * glmUpsilon x θ * Real.sqrt (glmLoss x y θ)) *
            (mυ * σMin * lpNorm p (θ - θStar)) := by ring
      _ ≤ (4 * Real.sqrt 2 * glmUpsilon x θ * Real.sqrt (glmLoss x y θ)) *
            (Real.sqrt 2 * Real.sqrt (glmLoss x y θ)) :=
          mul_le_mul_of_nonneg_left hbound_b (by positivity [hups_pos θ])
      _ = 8 * glmUpsilon x θ * glmLoss x y θ := by
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          have hsf : Real.sqrt (glmLoss x y θ) * Real.sqrt (glmLoss x y θ) = glmLoss x y θ :=
            Real.mul_self_sqrt hloss_nn
          calc (4 * Real.sqrt 2 * glmUpsilon x θ * Real.sqrt (glmLoss x y θ)) *
                (Real.sqrt 2 * Real.sqrt (glmLoss x y θ))
              = 4 * (Real.sqrt 2 * Real.sqrt 2) * glmUpsilon x θ *
                  (Real.sqrt (glmLoss x y θ) * Real.sqrt (glmLoss x y θ)) := by ring
            _ = 8 * glmUpsilon x θ * glmLoss x y θ := by rw [hs2, hsf]; ring
      _ ≤ lpNorm q (gradient (glmLoss x y) θ) * lpNorm p (θ - θStar) := hbound_a

end GLM

end Papers.arxiv_2605_30648
