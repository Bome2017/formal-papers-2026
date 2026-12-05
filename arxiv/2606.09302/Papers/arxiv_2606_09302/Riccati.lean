module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_09302.LinearODE

import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Backward Matrix Riccati Differential Equations (Appendix A, Theorem 7)

Formalizes Appendix A, Theorem 7 (`\label{theorem:riccati_1}`, Abou-Kandil et al., Theorem 4.1.6)
of Grégoire Lambrecht and Mathieu Laurière, *Inverse Problems for Costs and Controls in LQG MFGs
via Mean Field Trajectories* (`arXiv:2606.09302v2`, `body.tex`), establishing existence,
uniqueness, and positive semidefiniteness for backward matrix Riccati equations under both
continuous and piecewise-continuous locally bounded coefficients.

## Main declarations

* `Papers.arxiv_2606_09302.IsBackwardRiccatiSolOn`, `exists_backwardRiccati_Icc`,
  `eqOn_Icc_of_generalRiccati_initial`, `eqOn_Icc_of_generalRiccati_terminal`: classical backward
  matrix Riccati existence, uniqueness, and positive semidefiniteness on `[t₀, T]`.
* `Papers.arxiv_2606_09302.IsPiecewiseContinuousIic`, `IsLocallyBoundedIic`,
  `IsBackwardRiccatiIntegralSolIic`, `eqOn_Iic_of_isBackwardRiccatiIntegralSolIic`,
  `exists_backwardRiccatiIntegralSolIic_of_piecewiseContinuous`: piecewise-continuous locally
  bounded Carathéodory/integral backward Riccati existence, uniqueness, and positive
  semidefiniteness on `(-∞, T]`.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Appendix A, Theorem 7 (`\label{theorem:riccati_1}`):
  `IsBackwardRiccatiSolOn`, `exists_backwardRiccati_Icc`, `eqOn_Icc_of_generalRiccati_initial`,
  `eqOn_Icc_of_generalRiccati_terminal`, `IsPiecewiseContinuousIic`, `IsLocallyBoundedIic`,
  `IsBackwardRiccatiIntegralSolIic`, `eqOn_Iic_of_isBackwardRiccatiIntegralSolIic`,
  `exists_backwardRiccatiIntegralSolIic_of_piecewiseContinuous`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Filter Matrix MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Operator NNReal Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

private def clampIccR (a b s : ℝ) : ℝ := max a (min s b)
private lemma continuous_clampIccR (a b : ℝ) : Continuous (clampIccR a b) :=
  continuous_const.max (continuous_id.min continuous_const)
private lemma clampIccR_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIccR a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
private lemma clampIccR_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIccR a b s = s := by
  simp only [clampIccR, min_eq_left hs.2, max_eq_right hs.1]

private def transposeCLMR (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

private lemma continuousOn_transposeR {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) : ContinuousOn (fun u ↦ (A u)ᵀ) s :=
  (transposeCLMR n).continuous.comp_continuousOn hA

private def mulVecBilinCLMR (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
      map_add' := fun A B ↦ by ext v i; simp
      map_smul' := fun c A ↦ by ext v i; simp }

private def dotProductLeftCLMR {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }

/-- Classical solution predicate on `s : Set ℝ` for the backward matrix Riccati differential
equation `X'(t) = -A(t)ᵀ * X(t) - X(t) * A(t) - Q(t) + X(t) * S(t) * X(t)`. -/
def IsBackwardRiccatiSolOn {n : ℕ}
    (A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt X (-(A t)ᵀ * X t - X t * A t - Q t + X t * S t * X t) s t

/-- Definitional equation for `IsBackwardRiccatiSolOn`. -/
theorem isBackwardRiccatiSolOn_def {n : ℕ} (A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) :
    IsBackwardRiccatiSolOn A Q S X s = (∀ t ∈ s,
      HasDerivWithinAt X (-(A t)ᵀ * X t - X t * A t - Q t + X t * S t * X t) s t) := rfl

/-- Pointwise `HasDerivWithinAt` characterization of `IsBackwardRiccatiSolOn`. -/
@[grind =]
theorem isBackwardRiccatiSolOn_iff {n : ℕ} {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} :
    IsBackwardRiccatiSolOn A Q S X s ↔ ∀ t ∈ s,
      HasDerivWithinAt X (-(A t)ᵀ * X t - X t * A t - Q t + X t * S t * X t) s t := Iff.rfl

/-- Every classical backward Riccati solution on `s` is continuous on `s`. -/
theorem IsBackwardRiccatiSolOn.continuousOn {n : ℕ} {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (hX : IsBackwardRiccatiSolOn A Q S X s) : ContinuousOn X s :=
  fun t ht ↦ (hX t ht).continuousWithinAt

/-- Subset monotonicity for `IsBackwardRiccatiSolOn`. -/
theorem IsBackwardRiccatiSolOn.mono {n : ℕ} {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s t : Set ℝ} (hX : IsBackwardRiccatiSolOn A Q S X t) (hst : s ⊆ t) :
    IsBackwardRiccatiSolOn A Q S X s := fun u hu ↦ (hX u (hst hu)).mono hst

/-- Classical existence and positive semidefiniteness on `[t₀, T]` for the backward matrix Riccati
terminal value problem `X'(t) = -A(t)ᵀ * X(t) - X(t) * A(t) - Q(t) + X(t) * S(t) * X(t)`,
`X(T) = X_T` with continuous coefficients and positive semidefinite `Q(t)`, `S(t)`, and `X_T`. -/
theorem exists_backwardRiccati_Icc {n : ℕ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {A Q S : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Icc t₀ T))
    (hQ : ContinuousOn Q (Icc t₀ T)) (hS : ContinuousOn S (Icc t₀ T))
    (hQ_psd : ∀ t ∈ Icc t₀ T, (Q t).PosSemidef) (hS_psd : ∀ t ∈ Icc t₀ T, (S t).PosSemidef)
    {X_T : Matrix (Fin n) (Fin n) ℝ} (hXT : X_T.PosSemidef) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X T = X_T ∧ ContDiffOn ℝ 1 X (Icc t₀ T) ∧
      IsBackwardRiccatiSolOn A Q S X (Icc t₀ T) ∧ ∀ t ∈ Icc t₀ T, (X t).PosSemidef := by
  let τ : ℝ → ℝ := fun u ↦ clampIccR t₀ T (T - u)
  have hτ_cont : Continuous τ :=
    (continuous_clampIccR t₀ T).comp (continuous_const.sub continuous_id)
  have hτ_mem (u : ℝ) : τ u ∈ Icc t₀ T := clampIccR_mem ht (T - u)
  let A_op : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun u ↦ toEuclideanCLM n (A (τ u))ᵀ
  let R_op : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun u ↦ toEuclideanCLM n (Q (τ u))
  let S_op : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun u ↦ toEuclideanCLM n (S (τ u))
  have hA_op : Continuous A_op := (toEuclideanCLM n).continuous.comp
    ((transposeCLMR n).continuous.comp (hA.comp_continuous hτ_cont hτ_mem))
  have hR_op : Continuous R_op :=
    (toEuclideanCLM n).continuous.comp (hQ.comp_continuous hτ_cont hτ_mem)
  have hS_op : Continuous S_op :=
    (toEuclideanCLM n).continuous.comp (hS.comp_continuous hτ_cont hτ_mem)
  obtain ⟨Y, hY0, hY_sol, hY_pos⟩ := ODE.exists_nonneg_operatorRiccati_Ici (t₀ := 0)
    hA_op.continuousOn hR_op.continuousOn hS_op.continuousOn
    (fun u _ ↦ nonneg_toEuclideanCLM_iff.mpr (hQ_psd (τ u) (hτ_mem u)))
    (fun u _ ↦ nonneg_toEuclideanCLM_iff.mpr (hS_psd (τ u) (hτ_mem u)))
    (nonneg_toEuclideanCLM_iff.mpr hXT)
  have hY_c1 : ContDiffOn ℝ 1 Y (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun u hu ↦ (hY_sol u hu).differentiableWithinAt, ?_⟩
    have hY_cont : ContinuousOn Y (Ici 0) := hY_sol.continuousOn
    exact ((((hR_op.continuousOn.add (hA_op.continuousOn.mul hY_cont)).add
      (hY_cont.mul (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        hA_op.continuousOn))).sub
      ((hY_cont.mul hS_op.continuousOn).mul hY_cont))).congr
      fun u hu ↦ (hY_sol u hu).derivWithin (uniqueDiffOn_Ici 0 u hu)
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (toEuclideanCLM n).symm (Y (T - t))
  have hmaps : MapsTo (fun t ↦ T - t) (Icc t₀ T) (Ici 0) := fun t ht' ↦ sub_nonneg.mpr ht'.2
  have hX_c1 : ContDiffOn ℝ 1 X (Icc t₀ T) := (toEuclideanCLM n).symm.contDiff.comp_contDiffOn
    (hY_c1.comp (contDiff_const.sub contDiff_id).contDiffOn hmaps)
  refine ⟨X, by simp [X, hY0], hX_c1, fun t ht' ↦ ?_,
    fun t ht' ↦ posSemidef_toEuclideanCLM_symm_iff.mpr (hY_pos (T - t) (hmaps ht'))⟩
  have hτ_eq : τ (T - t) = t := by simp only [τ, sub_sub_cancel, clampIccR_eq ht']
  have hcomp := (hY_sol (T - t) (hmaps ht')).scomp t
    ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt hmaps
  refine hasDerivWithinAt_toEuclideanCLM_iff.mp ?_
  rw [show (fun u ↦ toEuclideanCLM n (X u)) = Y ∘ fun s ↦ T - s from
    funext fun u ↦ by simp [X]]
  refine hcomp.congr_deriv ?_
  simp only [A_op, R_op, S_op, hτ_eq, X, neg_one_smul, map_neg, map_sub, map_add,
    toEuclideanCLM_mul, toEuclideanCLM_transpose, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.neg_comp]
  abel

private def genRiccatiRHS {n : ℕ}
    (A_L A_R B_quad C_const : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A_L t * U + U * A_R t + U * B_quad t * U + C_const t

private lemma norm_genRiccatiRHS_sub_le {n : ℕ}
    (A_L A_R B_quad C_const : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    {ML MR MB B : ℝ} (hML : ‖A_L t‖ ≤ ML) (hMR : ‖A_R t‖ ≤ MR) (hMB : ‖B_quad t‖ ≤ MB)
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : ‖U‖ ≤ B) (hV : ‖V‖ ≤ B) :
    ‖genRiccatiRHS A_L A_R B_quad C_const t U - genRiccatiRHS A_L A_R B_quad C_const t V‖ ≤
      (ML + MR + 2 * B * MB) * ‖U - V‖ := by
  have hdiff : genRiccatiRHS A_L A_R B_quad C_const t U -
      genRiccatiRHS A_L A_R B_quad C_const t V = A_L t * (U - V) + (U - V) * A_R t +
        ((U - V) * B_quad t * U + V * B_quad t * (U - V)) := by
    simp only [genRiccatiRHS, mul_sub, sub_mul]; abel
  rw [hdiff]; have h0 : 0 ≤ ‖U - V‖ := norm_nonneg _
  have h1 : ‖A_L t * (U - V)‖ ≤ ML * ‖U - V‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hML h0)
  have h2 : ‖(U - V) * A_R t‖ ≤ ‖U - V‖ * MR :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hMR h0)
  have h3 : ‖(U - V) * B_quad t * U‖ ≤ ‖U - V‖ * MB * B :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg U)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hMB h0) hU (norm_nonneg _)
        (mul_nonneg h0 ((norm_nonneg _).trans hMB)))
  have h4 : ‖V * B_quad t * (U - V)‖ ≤ B * MB * ‖U - V‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) h0).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hV hMB (norm_nonneg _) ((norm_nonneg _).trans hU)) h0)
  linarith [norm_add_le (A_L t * (U - V) + (U - V) * A_R t)
      ((U - V) * B_quad t * U + V * B_quad t * (U - V)),
    norm_add_le (A_L t * (U - V)) ((U - V) * A_R t),
    norm_add_le ((U - V) * B_quad t * U) (V * B_quad t * (U - V))]

/-- General Picard--Lindelöf uniqueness on `[t₀, T]` for matrix Riccati equations
`Y'(t) = A_L(t) * Y(t) + Y(t) * A_R(t) + Y(t) * B_quad(t) * Y(t) + C_const(t)` with matching
initial condition at `t₀`. -/
theorem eqOn_Icc_of_generalRiccati_initial {n : ℕ} {t₀ T : ℝ}
    {A_L A_R B_quad C_const Y₁ Y₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAL : ContinuousOn A_L (Icc t₀ T)) (hAR : ContinuousOn A_R (Icc t₀ T))
    (hB : ContinuousOn B_quad (Icc t₀ T))
    (hY₁ : ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt Y₁ (A_L t * Y₁ t + Y₁ t * A_R t + Y₁ t * B_quad t * Y₁ t + C_const t)
        (Icc t₀ T) t)
    (hY₂ : ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt Y₂ (A_L t * Y₂ t + Y₂ t * A_R t + Y₂ t * B_quad t * Y₂ t + C_const t)
        (Icc t₀ T) t)
    (h0 : Y₁ t₀ = Y₂ t₀) :
    EqOn Y₁ Y₂ (Icc t₀ T) := by
  have hY₁_cont : ContinuousOn Y₁ (Icc t₀ T) := fun t ht ↦ (hY₁ t ht).continuousWithinAt
  have hY₂_cont : ContinuousOn Y₂ (Icc t₀ T) := fun t ht ↦ (hY₂ t ht).continuousWithinAt
  obtain ⟨CL, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hAL
  obtain ⟨CR, hCR⟩ := isCompact_Icc.exists_bound_of_continuousOn hAR
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₁_cont
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₂_cont
  set ML := max CL 0; set MR := max CR 0; set MB := max CB 0; set B := max (max C₁ C₂) 0
  set K : ℝ≥0 := ⟨ML + MR + 2 * B * MB, by positivity⟩
  have hLip : ∀ t ∈ Ico t₀ T,
      LipschitzOnWith K (genRiccatiRHS A_L A_R B_quad C_const t) (Metric.closedBall 0 B) :=
    fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_genRiccatiRHS_sub_le A_L A_R B_quad C_const t
        ((hCL t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        ((hCR t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        ((hCB t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        (mem_closedBall_zero_iff.mp hU) (mem_closedBall_zero_iff.mp hV)
  have hright {Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
      (hY : ∀ t ∈ Icc t₀ T,
        HasDerivWithinAt Y (genRiccatiRHS A_L A_R B_quad C_const t (Y t)) (Icc t₀ T) t) :
      ∀ t ∈ Ico t₀ T,
        HasDerivWithinAt Y (genRiccatiRHS A_L A_R B_quad C_const t (Y t)) (Ici t) t :=
    fun t ht ↦ (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  exact ODE_solution_unique_of_mem_Icc_right hLip hY₁_cont (hright hY₁)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    hY₂_cont (hright hY₂)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr <|
      (hC₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right _ _).trans (le_max_left _ _))) h0

/-- General Picard--Lindelöf uniqueness on `[t₀, T]` for matrix Riccati equations
`Y'(t) = A_L(t) * Y(t) + Y(t) * A_R(t) + Y(t) * B_quad(t) * Y(t) + C_const(t)` with matching
terminal condition at `T`. -/
theorem eqOn_Icc_of_generalRiccati_terminal {n : ℕ} {t₀ T : ℝ}
    {A_L A_R B_quad C_const Y₁ Y₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAL : ContinuousOn A_L (Icc t₀ T)) (hAR : ContinuousOn A_R (Icc t₀ T))
    (hB : ContinuousOn B_quad (Icc t₀ T))
    (hY₁ : ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt Y₁ (A_L t * Y₁ t + Y₁ t * A_R t + Y₁ t * B_quad t * Y₁ t + C_const t)
        (Icc t₀ T) t)
    (hY₂ : ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt Y₂ (A_L t * Y₂ t + Y₂ t * A_R t + Y₂ t * B_quad t * Y₂ t + C_const t)
        (Icc t₀ T) t)
    (hT : Y₁ T = Y₂ T) :
    EqOn Y₁ Y₂ (Icc t₀ T) := by
  let rev : ℝ → ℝ := fun s ↦ T + t₀ - s
  have hrev_maps : MapsTo rev (Icc t₀ T) (Icc t₀ T) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_cont : ContinuousOn rev (Icc t₀ T) := (continuous_const.sub continuous_id).continuousOn
  have hrev_deriv {Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
      (hY : ∀ t ∈ Icc t₀ T,
        HasDerivWithinAt Y (A_L t * Y t + Y t * A_R t + Y t * B_quad t * Y t + C_const t)
          (Icc t₀ T) t) :
      ∀ s ∈ Icc t₀ T, HasDerivWithinAt (fun u ↦ Y (rev u))
        ((-A_L (rev s)) * Y (rev s) + Y (rev s) * (-A_R (rev s)) +
          Y (rev s) * (-B_quad (rev s)) * Y (rev s) + (-C_const (rev s))) (Icc t₀ T) s :=
    fun s hs ↦ ((hY (rev s) (hrev_maps hs)).scomp s
      ((hasDerivAt_id' s).const_sub (T + t₀)).hasDerivWithinAt hrev_maps).congr_deriv
      (by simp only [neg_one_smul, Matrix.neg_mul, Matrix.mul_neg]; abel)
  have hEq := eqOn_Icc_of_generalRiccati_initial
    (A_L := fun s ↦ -A_L (rev s)) (A_R := fun s ↦ -A_R (rev s))
    (B_quad := fun s ↦ -B_quad (rev s)) (C_const := fun s ↦ -C_const (rev s))
    (hAL.comp hrev_cont hrev_maps).neg (hAR.comp hrev_cont hrev_maps).neg
    (hB.comp hrev_cont hrev_maps).neg (hrev_deriv hY₁) (hrev_deriv hY₂) (by simpa [rev] using hT)
  intro t ht; simpa [rev] using hEq (hrev_maps ht)

/-- Piecewise continuity on `(-∞, T]`: on every compact interval `[a, T]` (`a ≤ T`), there is a
finite partition set `p ⊆ (a, T)` such that on every open subinterval `(c, d) ⊆ [a, T]` disjoint
from `p`, `F` agrees with a continuous function on `[c, d]`. -/
def IsPiecewiseContinuousIic {n : ℕ} (T : ℝ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a ≤ T, ∃ p : Finset ℝ, ↑p ⊆ Ioo a T ∧
    ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a T → Disjoint (↑p : Set ℝ) (Ioo c d) →
      ∃ G : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (Icc c d) ∧ EqOn F G (Ioo c d)

/-- Definitional equation for `IsPiecewiseContinuousIic`. -/
theorem isPiecewiseContinuousIic_def {n : ℕ} (T : ℝ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsPiecewiseContinuousIic T F = (∀ a ≤ T, ∃ p : Finset ℝ, ↑p ⊆ Ioo a T ∧
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a T → Disjoint (↑p : Set ℝ) (Ioo c d) →
        ∃ G : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (Icc c d) ∧ EqOn F G (Ioo c d)) := rfl

/-- Characterization of `IsPiecewiseContinuousIic`. -/
@[grind =]
theorem isPiecewiseContinuousIic_iff {n : ℕ} {T : ℝ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsPiecewiseContinuousIic T F ↔ ∀ a ≤ T, ∃ p : Finset ℝ, ↑p ⊆ Ioo a T ∧
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a T → Disjoint (↑p : Set ℝ) (Ioo c d) →
        ∃ G : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (Icc c d) ∧ EqOn F G (Ioo c d) :=
  Iff.rfl

/-- Every continuous matrix function on `(-∞, T]` is piecewise continuous on `(-∞, T]`. -/
theorem IsPiecewiseContinuousIic.of_continuousOn {n : ℕ} {T : ℝ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ContinuousOn F (Iic T)) : IsPiecewiseContinuousIic T F := fun _ _ ↦
  ⟨∅, by simp, fun _ _ _ hsub _ ↦ ⟨F, hF.mono (hsub.trans Icc_subset_Iic_self), eqOn_refl F _⟩⟩

/-- Local boundedness on `(-∞, T]`: `F` is bounded on `[a, T]` for every `a ≤ T`. -/
def IsLocallyBoundedIic {n : ℕ} (T : ℝ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a ≤ T, Bornology.IsBounded (F '' Icc a T)

/-- Definitional equation for `IsLocallyBoundedIic`. -/
theorem isLocallyBoundedIic_def {n : ℕ} (T : ℝ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLocallyBoundedIic T F = ∀ a ≤ T, Bornology.IsBounded (F '' Icc a T) := rfl

/-- Characterization of `IsLocallyBoundedIic`. -/
@[grind =]
theorem isLocallyBoundedIic_iff {n : ℕ} {T : ℝ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsLocallyBoundedIic T F ↔ ∀ a ≤ T, Bornology.IsBounded (F '' Icc a T) := Iff.rfl

/-- Every continuous matrix function on `(-∞, T]` is locally bounded on `(-∞, T]`. -/
theorem IsLocallyBoundedIic.of_continuousOn {n : ℕ} {T : ℝ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ContinuousOn F (Iic T)) : IsLocallyBoundedIic T F :=
  fun _ _ ↦ (isCompact_Icc.image_of_continuousOn (hF.mono Icc_subset_Iic_self)).isBounded

/-- Carathéodory / integral solution predicate on `(-∞, T]` for the backward matrix Riccati
equation with terminal value `X_T` at `T`. -/
def IsBackwardRiccatiIntegralSolIic {n : ℕ} (T : ℝ)
    (A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ) (X_T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn X (Iic T) ∧
    ∀ t ≤ T, X t = X_T - ∫ s in t..T, (-(A s)ᵀ * X s - X s * A s - Q s + X s * S s * X s)

/-- Definitional equation for `IsBackwardRiccatiIntegralSolIic`. -/
theorem isBackwardRiccatiIntegralSolIic_def {n : ℕ} (T : ℝ) (A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X_T : Matrix (Fin n) (Fin n) ℝ) : IsBackwardRiccatiIntegralSolIic T A Q S X X_T =
      (ContinuousOn X (Iic T) ∧ ∀ t ≤ T,
        X t = X_T - ∫ s in t..T, (-(A s)ᵀ * X s - X s * A s - Q s + X s * S s * X s)) := rfl

/-- Characterization of `IsBackwardRiccatiIntegralSolIic`. -/
@[grind =]
theorem isBackwardRiccatiIntegralSolIic_iff {n : ℕ} {T : ℝ}
    {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ} {X_T : Matrix (Fin n) (Fin n) ℝ} :
    IsBackwardRiccatiIntegralSolIic T A Q S X X_T ↔ (ContinuousOn X (Iic T) ∧ ∀ t ≤ T,
      X t = X_T - ∫ s in t..T, (-(A s)ᵀ * X s - X s * A s - Q s + X s * S s * X s)) := Iff.rfl

private def backwardRiccatiRHS {n : ℕ} (A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := -(A s)ᵀ * X s - X s * A s - Q s + X s * S s * X s

private lemma isClosed_posSemidef (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have hEq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | Mᵀ = M} ∩ ⋂ v : Fin n → ℝ, {M | 0 ≤ v ⬝ᵥ (M *ᵥ v)} := by
    ext M; simp [posSemidef_iff_dotProduct_mulVec, IsHermitian]
  rw [hEq]
  exact (isClosed_eq (transposeCLMR n).continuous continuous_id).inter
    (isClosed_iInter fun v ↦ isClosed_le continuous_const
      ((dotProductLeftCLMR v).continuous.comp
        (((mulVecBilinCLMR n).continuous.comp continuous_id).clm_apply continuous_const)))

private lemma posSemidef_Icc_of_Ioo {n : ℕ} {c d : ℝ} (hcd : c < d)
    {G : ℝ → Matrix (Fin n) (Fin n) ℝ} (hG : ContinuousOn G (Icc c d))
    (hpsd : ∀ s ∈ Ioo c d, (G s).PosSemidef) :
    ∀ t ∈ Icc c d, (G t).PosSemidef := fun t ht ↦ by
  have hcl : t ∈ closure (Ioo c d) := by rwa [closure_Ioo hcd.ne]
  have hne : (𝓝[Ioo c d] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact (isClosed_posSemidef n).mem_of_tendsto ((hG t ht).mono Ioo_subset_Icc_self)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hpsd))

private lemma aestronglyMeasurable_Icc_of_piecewise {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} {p : Finset ℝ}
    (hp_cont : ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a b → Disjoint (↑p : Set ℝ) (Ioo c d) →
      ∃ G : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (Icc c d) ∧ EqOn F G (Ioo c d)) :
    AEStronglyMeasurable F (volume.restrict (Icc a b)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, Measure.restrict_eq_zero.mpr (by simp)]
    exact aestronglyMeasurable_zero_measure F
  · let U : Set ℝ := Ioo a b \ (↑p : Set ℝ)
    have hU_open : IsOpen U := isOpen_Ioo.sdiff p.finite_toSet.isClosed
    have hFU : ContinuousOn F U := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
      have hsub_U : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun y hy ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcd_sub : Icc (x - ε / 2) (x + ε / 2) ⊆ Icc a b :=
        hsub_U.trans (sdiff_subset.trans Ioo_subset_Icc_self)
      have hdisj : Disjoint (↑p : Set ℝ) (Ioo (x - ε / 2) (x + ε / 2)) :=
        Set.disjoint_left.mpr fun z hz hpz ↦ (hsub_U (Ioo_subset_Icc_self hpz)).2 hz
      obtain ⟨G, hG, hFG⟩ := hp_cont (x - ε / 2) (x + ε / 2) (by linarith) hcd_sub hdisj
      have hGx : ContinuousAt G x :=
        (hG x ⟨by linarith, by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hFG_ev : F =ᶠ[𝓝 x] G :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun y hy ↦ hFG hy
      exact (hGx.congr hFG_ev.symm).continuousWithinAt
    have hae : U =ᵐ[volume] Icc a b := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [sdiff_eq_empty.mpr (sdiff_subset.trans Ioo_subset_Icc_self), measure_empty]
      · have hdiff_sub : Icc a b \ U ⊆ insert a (insert b (↑p : Set ℝ)) := by
          intro x ⟨hx, hxU⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr (by_contra fun hxp ↦
                hxU ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩, hxp⟩))
        exact measure_mono_null hdiff_sub (((p.finite_toSet.insert b).insert a).measure_zero volume)
    rw [← Measure.restrict_congr_set hae]
    exact hFU.aestronglyMeasurable hU_open.measurableSet

private lemma integrableOn_backwardRiccatiRHS_Icc {n : ℕ} {T a b : ℝ}
    (hab : a ≤ b) (hbT : b ≤ T) {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S) (hA_bdd : IsLocallyBoundedIic T A)
    (hQ_bdd : IsLocallyBoundedIic T Q) (hS_bdd : IsLocallyBoundedIic T S)
    (hX : ContinuousOn X (Icc a b)) :
    IntegrableOn (backwardRiccatiRHS A Q S X) (Icc a b) volume := by
  have haT : a ≤ T := hab.trans hbT
  obtain ⟨pA, -, hpA⟩ := hA_pc a haT; obtain ⟨pQ, -, hpQ⟩ := hQ_pc a haT
  obtain ⟨pS, -, hpS⟩ := hS_pc a haT
  have hsub : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hbT
  have hA_m := aestronglyMeasurable_Icc_of_piecewise hab (p := pA)
    fun c d hcd hcd_sub ↦ hpA c d hcd (hcd_sub.trans hsub)
  have hQ_m := aestronglyMeasurable_Icc_of_piecewise hab (p := pQ)
    fun c d hcd hcd_sub ↦ hpQ c d hcd (hcd_sub.trans hsub)
  have hS_m := aestronglyMeasurable_Icc_of_piecewise hab (p := pS)
    fun c d hcd hcd_sub ↦ hpS c d hcd (hcd_sub.trans hsub)
  have hX_m := hX.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hAtr_m : AEStronglyMeasurable (fun s ↦ (A s)ᵀ) (volume.restrict (Icc a b)) :=
    (transposeCLMR n).continuous.comp_aestronglyMeasurable hA_m
  have hrhs_m : AEStronglyMeasurable (backwardRiccatiRHS A Q S X) (volume.restrict (Icc a b)) :=
    (((hAtr_m.neg.mul hX_m).sub (hX_m.mul hA_m)).sub hQ_m).add ((hX_m.mul hS_m).mul hX_m)
  obtain ⟨CA, hCA⟩ := (hA_bdd a haT).exists_norm_le
  obtain ⟨CQ, hCQ⟩ := (hQ_bdd a haT).exists_norm_le
  obtain ⟨CS, hCS⟩ := (hS_bdd a haT).exists_norm_le
  obtain ⟨CX, hCX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  set MA := max CA 0; set MQ := max CQ 0; set MS := max CS 0; set MX := max CX 0
  set M_tot := ‖transposeCLMR n‖ * MA * MX + MX * MA + MQ + MX * MS * MX
  refine ⟨hrhs_m, .restrict_of_bounded (C := M_tot) measure_Icc_lt_top <|
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_⟩
  have hAs : ‖A s‖ ≤ MA := (hCA (A s) ⟨s, hsub hs, rfl⟩).trans (le_max_left _ _)
  have hQs : ‖Q s‖ ≤ MQ := (hCQ (Q s) ⟨s, hsub hs, rfl⟩).trans (le_max_left _ _)
  have hSs : ‖S s‖ ≤ MS := (hCS (S s) ⟨s, hsub hs, rfl⟩).trans (le_max_left _ _)
  have hXs : ‖X s‖ ≤ MX := (hCX s hs).trans (le_max_left _ _)
  have hAtr : ‖(A s)ᵀ‖ ≤ ‖transposeCLMR n‖ * MA :=
    ((transposeCLMR n).le_opNorm (A s)).trans (mul_le_mul_of_nonneg_left hAs (norm_nonneg _))
  have h1 : ‖-(A s)ᵀ * X s‖ ≤ ‖transposeCLMR n‖ * MA * MX := by
    rw [Matrix.neg_mul, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul hAtr hXs (norm_nonneg _) (by positivity))
  have h2 : ‖X s * A s‖ ≤ MX * MA :=
    (norm_mul_le _ _).trans (mul_le_mul hXs hAs (norm_nonneg _) (by positivity))
  have h3 : ‖X s * S s * X s‖ ≤ MX * MS * MX :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
      (mul_le_mul (mul_le_mul hXs hSs (norm_nonneg _) (by positivity)) hXs (norm_nonneg _)
        (by positivity))
  change ‖-(A s)ᵀ * X s - X s * A s - Q s + X s * S s * X s‖ ≤ M_tot
  linarith [norm_add_le (-(A s)ᵀ * X s - X s * A s - Q s) (X s * S s * X s),
    norm_sub_le (-(A s)ᵀ * X s - X s * A s) (Q s), norm_sub_le (-(A s)ᵀ * X s) (X s * A s)]

private lemma intervalIntegrable_backwardRiccatiRHS {n : ℕ} {T u v : ℝ} (hu : u ≤ T) (hv : v ≤ T)
    {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_pc : IsPiecewiseContinuousIic T A)
    (hQ_pc : IsPiecewiseContinuousIic T Q) (hS_pc : IsPiecewiseContinuousIic T S)
    (hA_bdd : IsLocallyBoundedIic T A) (hQ_bdd : IsLocallyBoundedIic T Q)
    (hS_bdd : IsLocallyBoundedIic T S) (hX : ContinuousOn X (Icc (min u v) (max u v))) :
    IntervalIntegrable (backwardRiccatiRHS A Q S X) volume u v :=
  (integrableOn_backwardRiccatiRHS_Icc min_le_max (max_le hu hv)
    hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX).intervalIntegrable

private lemma intervalIntegrable_backwardRiccatiRHS_of_sub {n : ℕ} {T a b u v : ℝ} (hbT : b ≤ T)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) {A Q S X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S) (hA_bdd : IsLocallyBoundedIic T A)
    (hQ_bdd : IsLocallyBoundedIic T Q) (hS_bdd : IsLocallyBoundedIic T S)
    (hX : ContinuousOn X (Icc a b)) : IntervalIntegrable (backwardRiccatiRHS A Q S X) volume u v :=
  intervalIntegrable_backwardRiccatiRHS (hu.2.trans hbT) (hv.2.trans hbT) hA_pc hQ_pc hS_pc
    hA_bdd hQ_bdd hS_bdd (hX.mono (Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2)))

private lemma eqOn_Icc_of_backwardRiccatiIntegral {n : ℕ} {T a b : ℝ} (hab : a ≤ b) (hbT : b ≤ T)
    {A Q S X₁ X₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} {X_b : Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S) (hA_bdd : IsLocallyBoundedIic T A)
    (hQ_bdd : IsLocallyBoundedIic T Q) (hS_bdd : IsLocallyBoundedIic T S)
    (hX₁_cont : ContinuousOn X₁ (Icc a b))
    (hX₁_int : ∀ t ∈ Icc a b, X₁ t = X_b - ∫ s in t..b, backwardRiccatiRHS A Q S X₁ s)
    (hX₂_cont : ContinuousOn X₂ (Icc a b))
    (hX₂_int : ∀ t ∈ Icc a b, X₂ t = X_b - ∫ s in t..b, backwardRiccatiRHS A Q S X₂ s) :
    EqOn X₁ X₂ (Icc a b) := by
  have haT : a ≤ T := hab.trans hbT
  obtain ⟨CA, hCA⟩ := (hA_bdd a haT).exists_norm_le
  obtain ⟨CS, hCS⟩ := (hS_bdd a haT).exists_norm_le
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hX₁_cont
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hX₂_cont
  set MA := max CA 0; set MS := max CS 0; set BX := max (max C₁ C₂) 0
  set L : ℝ := (‖transposeCLMR n‖ + 1) * MA + 2 * BX * MS + 1
  have hL_pos : 0 < L := by positivity
  set δ : ℝ := 1 / (2 * L); have hδ : 0 < δ := by positivity
  have hlip : ∀ s ∈ Icc a b,
      ‖backwardRiccatiRHS A Q S X₂ s - backwardRiccatiRHS A Q S X₁ s‖ ≤ L * ‖X₁ s - X₂ s‖ := by
    intro s hs; have hsT : s ∈ Icc a T := ⟨hs.1, hs.2.trans hbT⟩
    have hAs : ‖A s‖ ≤ MA := (hCA (A s) ⟨s, hsT, rfl⟩).trans (le_max_left _ _)
    have hSs : ‖S s‖ ≤ MS := (hCS (S s) ⟨s, hsT, rfl⟩).trans (le_max_left _ _)
    have hX₁s : ‖X₁ s‖ ≤ BX := (hC₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hX₂s : ‖X₂ s‖ ≤ BX := (hC₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hAtr : ‖(A s)ᵀ‖ ≤ ‖transposeCLMR n‖ * MA :=
      ((transposeCLMR n).le_opNorm (A s)).trans (mul_le_mul_of_nonneg_left hAs (norm_nonneg _))
    have hEq : backwardRiccatiRHS A Q S X₂ s - backwardRiccatiRHS A Q S X₁ s =
        genRiccatiRHS (fun u ↦ -(A u)ᵀ) (fun u ↦ -A u) S (fun u ↦ -Q u) s (X₂ s) -
        genRiccatiRHS (fun u ↦ -(A u)ᵀ) (fun u ↦ -A u) S (fun u ↦ -Q u) s (X₁ s) := by
      simp only [backwardRiccatiRHS, genRiccatiRHS, Matrix.mul_neg]; abel
    rw [hEq, norm_sub_rev (X₁ s) (X₂ s)]
    exact (norm_genRiccatiRHS_sub_le (fun u ↦ -(A u)ᵀ) (fun u ↦ -A u) S (fun u ↦ -Q u) s
      (by simpa only [norm_neg] using hAtr) (by simpa only [norm_neg] using hAs) hSs hX₂s hX₁s
      ).trans (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _))
  have hstep : ∀ k : ℕ, EqOn X₁ X₂ (Icc (max a (b - k * δ)) b) := by
    intro k; induction k with
    | zero =>
      intro t ht; simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hab] at ht
      have htb : t = b := le_antisymm ht.2 ht.1
      rw [htb, hX₁_int b ⟨hab, le_rfl⟩, hX₂_int b ⟨hab, le_rfl⟩, integral_same, integral_same]
    | succ k ih =>
      set τ := max a (b - k * δ); set τ' := max a (b - (k + 1 : ℕ) * δ)
      have hτ_mem : τ ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by nlinarith)⟩
      have hτ'τ : τ' ≤ τ := max_le_max_left a (by push_cast; linarith)
      have hτ'_mem : τ' ∈ Icc a b := ⟨le_max_left _ _, hτ'τ.trans hτ_mem.2⟩
      have hXτ : X₁ τ = X₂ τ := ih ⟨le_rfl, hτ_mem.2⟩
      have hdiff_cont : ContinuousOn (fun s ↦ ‖X₁ s - X₂ s‖) (Icc τ' τ) :=
        ((hX₁_cont.mono (Icc_subset_Icc hτ'_mem.1 hτ_mem.2)).sub
          (hX₂_cont.mono (Icc_subset_Icc hτ'_mem.1 hτ_mem.2))).norm
      obtain ⟨t_star, ht_star, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ, hτ'τ, le_rfl⟩ hdiff_cont
      set μ := ‖X₁ t_star - X₂ t_star‖; have hμ_nn : 0 ≤ μ := norm_nonneg _
      have ht_ab : t_star ∈ Icc a b := ⟨hτ'_mem.1.trans ht_star.1, ht_star.2.trans hτ_mem.2⟩
      have hint₁ := intervalIntegrable_backwardRiccatiRHS_of_sub hbT ht_ab hτ_mem
        hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX₁_cont
      have hint₁' := intervalIntegrable_backwardRiccatiRHS_of_sub hbT hτ_mem ⟨hab, le_rfl⟩
        hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX₁_cont
      have hint₂ := intervalIntegrable_backwardRiccatiRHS_of_sub hbT ht_ab hτ_mem
        hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX₂_cont
      have hint₂' := intervalIntegrable_backwardRiccatiRHS_of_sub hbT hτ_mem ⟨hab, le_rfl⟩
        hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX₂_cont
      have hdiff_eq : X₁ t_star - X₂ t_star =
          ∫ s in t_star..τ, (backwardRiccatiRHS A Q S X₂ s - backwardRiccatiRHS A Q S X₁ s) := by
        rw [show X₁ t_star = X₁ τ - ∫ s in t_star..τ, backwardRiccatiRHS A Q S X₁ s from by
            rw [hX₁_int t_star ht_ab, hX₁_int τ hτ_mem,
              ← integral_add_adjacent_intervals hint₁ hint₁']; abel,
          show X₂ t_star = X₂ τ - ∫ s in t_star..τ, backwardRiccatiRHS A Q S X₂ s from by
            rw [hX₂_int t_star ht_ab, hX₂_int τ hτ_mem,
              ← integral_add_adjacent_intervals hint₂ hint₂']; abel,
          hXτ, sub_sub_sub_cancel_left, integral_sub hint₂ hint₁]
      have hμ_le : μ ≤ (L * μ) * (τ - t_star) := by
        have hnorm : ‖X₁ t_star - X₂ t_star‖ ≤ (L * μ) * |τ - t_star| := by
          rw [hdiff_eq]; refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le ht_star.2] at hs
          exact (hlip s ⟨hτ'_mem.1.trans (ht_star.1.trans hs.1.le), hs.2.trans hτ_mem.2⟩).trans
            (mul_le_mul_of_nonneg_left (hmax ⟨ht_star.1.trans hs.1.le, hs.2⟩) hL_pos.le)
        rwa [abs_of_nonneg (sub_nonneg.mpr ht_star.2)] at hnorm
      have hgap : τ - t_star ≤ δ := by
        have ht_ge : τ' ≤ t_star := ht_star.1
        by_cases ha_ge : b - k * δ ≤ a
        · have h1 : τ = a := max_eq_left ha_ge
          have h2 : τ' = a := max_eq_left (by push_cast; linarith)
          linarith
        · push Not at ha_ge
          have h1 : τ = b - k * δ := max_eq_right ha_ge.le
          have h2 : b - (k + 1 : ℕ) * δ ≤ τ' := le_max_right _ _; push_cast at h2; linarith
      have hμ_half : μ ≤ (1 / 2) * μ :=
        (hμ_le.trans (mul_le_mul_of_nonneg_left hgap (mul_nonneg hL_pos.le hμ_nn))).trans_eq
          (by simp only [δ]; field_simp [hL_pos.ne'])
      have hμ_zero : μ = 0 := le_antisymm (by linarith) hμ_nn
      exact fun s hs ↦ (le_or_gt s τ).elim
        (fun h ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax ⟨hs.1, h⟩).trans hμ_zero.le)))
        (fun h ↦ ih ⟨h.le, hs.2⟩)
  obtain ⟨K_steps, hK⟩ := exists_nat_gt ((b - a) / δ)
  simpa only [max_eq_left (show b - K_steps * δ ≤ a by linarith [(div_lt_iff₀ hδ).mp hK])] using
    hstep K_steps

/-- Uniqueness on `(-∞, T]` for integral solutions of the backward matrix Riccati equation with
piecewise-continuous and locally bounded coefficients. -/
theorem eqOn_Iic_of_isBackwardRiccatiIntegralSolIic {n : ℕ} {T : ℝ}
    {A Q S X₁ X₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} {X_T : Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S)
    (hA_bdd : IsLocallyBoundedIic T A) (hQ_bdd : IsLocallyBoundedIic T Q)
    (hS_bdd : IsLocallyBoundedIic T S)
    (hX₁ : IsBackwardRiccatiIntegralSolIic T A Q S X₁ X_T)
    (hX₂ : IsBackwardRiccatiIntegralSolIic T A Q S X₂ X_T) :
    EqOn X₁ X₂ (Iic T) := fun _ ht ↦
  eqOn_Icc_of_backwardRiccatiIntegral ht le_rfl hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd
    (hX₁.1.mono Icc_subset_Iic_self) (fun s hs ↦ hX₁.2 s hs.2)
    (hX₂.1.mono Icc_subset_Iic_self) (fun s hs ↦ hX₂.2 s hs.2) ⟨le_rfl, ht⟩

private lemma exists_backwardRiccatiIntegral_smooth_step {n : ℕ} {T a b : ℝ}
    (hab : a ≤ b) (hbT : b ≤ T) {A Q S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X_b : Matrix (Fin n) (Fin n) ℝ}
    (hGA : ∃ GA, ContinuousOn GA (Icc a b) ∧ EqOn A GA (Ioo a b))
    (hGQ : ∃ GQ, ContinuousOn GQ (Icc a b) ∧ EqOn Q GQ (Ioo a b))
    (hGS : ∃ GS, ContinuousOn GS (Icc a b) ∧ EqOn S GS (Ioo a b))
    (hQ_psd : ∀ t ≤ T, (Q t).PosSemidef) (hS_psd : ∀ t ≤ T, (S t).PosSemidef)
    (hXb : X_b.PosSemidef) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X b = X_b ∧ ContinuousOn X (Icc a b) ∧
      (∀ t ∈ Icc a b, (X t).PosSemidef) ∧
      ∀ t ∈ Icc a b, X t = X_b - ∫ s in t..b, backwardRiccatiRHS A Q S X s := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨fun _ ↦ X_b, rfl, continuousOn_const, fun _ _ ↦ hXb, fun s hs ↦ by
      simp [le_antisymm hs.2 hs.1]⟩
  · obtain ⟨GA, hGA_c, hGA_eq⟩ := hGA; obtain ⟨GQ, hGQ_c, hGQ_eq⟩ := hGQ
    obtain ⟨GS, hGS_c, hGS_eq⟩ := hGS
    have hGQ_psd : ∀ t ∈ Icc a b, (GQ t).PosSemidef :=
      posSemidef_Icc_of_Ioo hlt hGQ_c fun s hs ↦ hGQ_eq hs ▸ hQ_psd s (hs.2.le.trans hbT)
    have hGS_psd : ∀ t ∈ Icc a b, (GS t).PosSemidef :=
      posSemidef_Icc_of_Ioo hlt hGS_c fun s hs ↦ hGS_eq hs ▸ hS_psd s (hs.2.le.trans hbT)
    obtain ⟨X, hXb_eq, -, hX_sol, hX_psd⟩ :=
      exists_backwardRiccati_Icc hab hGA_c hGQ_c hGS_c hGQ_psd hGS_psd hXb
    refine ⟨X, hXb_eq, hX_sol.continuousOn, hX_psd, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · simp [htb_eq, hXb_eq]
    · have hX_cont : ContinuousOn X (Icc t b) := hX_sol.continuousOn.mono (Icc_subset_Icc_left ht.1)
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      have hrhsG_cont : ContinuousOn (backwardRiccatiRHS GA GQ GS X) (Icc t b) :=
        ((((continuousOn_transposeR (hGA_c.mono hsub)).neg.mul hX_cont).sub
          (hX_cont.mul (hGA_c.mono hsub))).sub (hGQ_c.mono hsub)).add
          ((hX_cont.mul (hGS_c.mono hsub)).mul hX_cont)
      have hftc : ∫ s in t..b, backwardRiccatiRHS GA GQ GS X s = X b - X t :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htb.le hX_cont
          (fun s hs ↦ ((hX_sol s ⟨ht.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
            (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)).hasDerivWithinAt)
          (hrhsG_cont.intervalIntegrable_of_Icc htb.le)
      have hint_eq : ∫ s in t..b, backwardRiccatiRHS A Q S X s =
          ∫ s in t..b, backwardRiccatiRHS GA GQ GS X s := by
        rw [integral_of_le htb.le, integral_of_le htb.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_ab : s ∈ Ioo a b := ⟨ht.1.trans_lt hs.1, hs.2⟩
        simp only [backwardRiccatiRHS, hGA_eq hs_ab, hGQ_eq hs_ab, hGS_eq hs_ab]
      rw [hint_eq, hftc, hXb_eq]; abel

private lemma exists_backwardRiccatiIntegral_Icc_aux {n : ℕ} {T : ℝ}
    {A Q S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S)
    (hA_bdd : IsLocallyBoundedIic T A) (hQ_bdd : IsLocallyBoundedIic T Q)
    (hS_bdd : IsLocallyBoundedIic T S)
    (hQ_psd : ∀ t ≤ T, (Q t).PosSemidef) (hS_psd : ∀ t ≤ T, (S t).PosSemidef) :
    ∀ (k : ℕ) {a b : ℝ} (_ : a ≤ b) (_ : b ≤ T) {p : Finset ℝ}
      (_ : p.card = k) (_ : ↑p ⊆ Ioo a b)
      (_ : ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a b → Disjoint (↑p : Set ℝ) (Ioo c d) →
        (∃ GA, ContinuousOn GA (Icc c d) ∧ EqOn A GA (Ioo c d)) ∧
        (∃ GQ, ContinuousOn GQ (Icc c d) ∧ EqOn Q GQ (Ioo c d)) ∧
        (∃ GS, ContinuousOn GS (Icc c d) ∧ EqOn S GS (Ioo c d)))
      {X_b : Matrix (Fin n) (Fin n) ℝ} (_ : X_b.PosSemidef),
      ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ,
        X b = X_b ∧ ContinuousOn X (Icc a b) ∧
        (∀ t ∈ Icc a b, (X t).PosSemidef) ∧
        ∀ t ∈ Icc a b, X t = X_b - ∫ s in t..b, backwardRiccatiRHS A Q S X s := by
  classical
  intro k
  induction k with
  | zero =>
    intro a b hab hbT p hp_card _ hp_cont X_b hXb
    obtain rfl : p = ∅ := Finset.card_eq_zero.mp hp_card
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ ↦ X_b, rfl, continuousOn_const, fun _ _ ↦ hXb, fun s hs ↦ by
        simp [le_antisymm hs.2 hs.1]⟩
    · obtain ⟨hGA, hGQ, hGS⟩ := hp_cont a b hlt Subset.rfl (by simp)
      exact exists_backwardRiccatiIntegral_smooth_step hab hbT hGA hGQ hGS hQ_psd hS_psd hXb
  | succ k ih =>
    intro a b hab hbT p hp_card hp_sub hp_cont X_b hXb
    have hp_ne : p.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℝ := p.max' hp_ne
    have hm_mem : m ∈ Ioo a b := hp_sub (Finset.max'_mem p hp_ne)
    have hdisj_right : Disjoint (↑p : Set ℝ) (Ioo m b) :=
      Set.disjoint_left.mpr fun x hxp hxm ↦ (not_lt_of_ge (Finset.le_max' p x hxp)) hxm.1
    obtain ⟨hGA_r, hGQ_r, hGS_r⟩ :=
      hp_cont m b hm_mem.2 (Icc_subset_Icc_left hm_mem.1.le) hdisj_right
    obtain ⟨X₂, hX₂b, hX₂_cont, hX₂_psd, hX₂_int⟩ :=
      exists_backwardRiccatiIntegral_smooth_step hm_mem.2.le hbT hGA_r hGQ_r hGS_r
        hQ_psd hS_psd hXb
    let p' : Finset ℝ := p.erase m
    have hp'_card : p'.card = k := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem p hp_ne), hp_card]; omega
    have hp'_sub : ↑p' ⊆ Ioo a m := fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx
      exact ⟨(hp_sub hx.2).1, lt_of_le_of_ne (Finset.le_max' p x hx.2) hx.1⟩
    have hp'_cont : ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a m → Disjoint (↑p' : Set ℝ) (Ioo c d) →
        (∃ GA, ContinuousOn GA (Icc c d) ∧ EqOn A GA (Ioo c d)) ∧
        (∃ GQ, ContinuousOn GQ (Icc c d) ∧ EqOn Q GQ (Ioo c d)) ∧
        (∃ GS, ContinuousOn GS (Icc c d) ∧ EqOn S GS (Ioo c d)) := by
      intro c d hcd hcd_sub hdisj'
      refine hp_cont c d hcd (hcd_sub.trans (Icc_subset_Icc_right hm_mem.2.le)) ?_
      exact Set.disjoint_left.mpr fun x hxp hxcd ↦ by
        by_cases hxm : x = m
        · exact absurd (hxm ▸ hxcd.2) (not_lt_of_ge (hcd_sub ⟨hcd.le, le_rfl⟩).2)
        · exact Set.disjoint_left.mp hdisj'
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxm, hxp⟩)) hxcd
    obtain ⟨X₁, hX₁m, hX₁_cont, hX₁_psd, hX₁_int⟩ :=
      ih hm_mem.1.le (hm_mem.2.le.trans hbT) hp'_card hp'_sub hp'_cont
        (hX₂_psd m ⟨le_rfl, hm_mem.2.le⟩)
    let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ m then X₁ t else X₂ t
    have hEq₁ : EqOn X X₁ (Icc a m) := fun s hs ↦ by simp [X, hs.2]
    have hEq₂ : EqOn X X₂ (Icc m b) := fun s hs ↦
      (le_or_gt s m).elim (fun h ↦ by simp [X, le_antisymm h hs.1, hX₁m])
        (fun h ↦ by simp [X, not_le.mpr h])
    have hX_cont : ContinuousOn X (Icc a b) := by
      rw [← Icc_union_Icc_eq_Icc hm_mem.1.le hm_mem.2.le]
      exact (hX₁_cont.congr hEq₁).union_of_isClosed (hX₂_cont.congr hEq₂) isClosed_Icc isClosed_Icc
    refine ⟨X, by rw [hEq₂ ⟨hm_mem.2.le, le_rfl⟩, hX₂b], hX_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (le_or_gt t m).elim
        (fun h ↦ (hEq₁ ⟨ht.1, h⟩).symm ▸ hX₁_psd t ⟨ht.1, h⟩)
        (fun h ↦ (hEq₂ ⟨h.le, ht.2⟩).symm ▸ hX₂_psd t ⟨h.le, ht.2⟩)
    · by_cases htm : t ≤ m
      · have hint_tm := intervalIntegrable_backwardRiccatiRHS_of_sub hbT ht
          ⟨hm_mem.1.le, hm_mem.2.le⟩ hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX_cont
        have hint_mb := intervalIntegrable_backwardRiccatiRHS_of_sub hbT
          ⟨hm_mem.1.le, hm_mem.2.le⟩ ⟨hab, le_rfl⟩ hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd hX_cont
        have hcongr₁ : ∫ s in t..m, backwardRiccatiRHS A Q S X s =
            ∫ s in t..m, backwardRiccatiRHS A Q S X₁ s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le htm] at hs; simp only [backwardRiccatiRHS, hEq₁ ⟨ht.1.trans hs.1, hs.2⟩]
        have hcongr₂ : ∫ s in m..b, backwardRiccatiRHS A Q S X s =
            ∫ s in m..b, backwardRiccatiRHS A Q S X₂ s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hm_mem.2.le] at hs; simp only [backwardRiccatiRHS, hEq₂ hs]
        rw [hEq₁ ⟨ht.1, htm⟩, hX₁_int t ⟨ht.1, htm⟩, hX₂_int m ⟨le_rfl, hm_mem.2.le⟩,
          ← integral_add_adjacent_intervals hint_tm hint_mb, hcongr₁, hcongr₂]; abel
      · have hmt : m ≤ t := le_of_not_ge htm
        have hcongr₂ : ∫ s in t..b, backwardRiccatiRHS A Q S X s =
            ∫ s in t..b, backwardRiccatiRHS A Q S X₂ s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.2] at hs; simp only [backwardRiccatiRHS, hEq₂ ⟨hmt.trans hs.1, hs.2⟩]
        rw [hEq₂ ⟨hmt, ht.2⟩, hX₂_int t ⟨hmt, ht.2⟩, hcongr₂]

/-- **Appendix A, Theorem 7** (`\label{theorem:riccati_1}`, Abou-Kandil et al., Theorem 4.1.6):
for piecewise-continuous and locally bounded matrix functions `A, Q, S` on `(-∞, T]` with
`Q(t), S(t)` positive semidefinite for all `t ≤ T` and `X_T` positive semidefinite, there exists a
positive semidefinite integral solution `X` on `(-∞, T]` satisfying `X(T) = X_T`, which moreover
satisfies the differential equation within `(-∞, T]` at every point where `A, Q, S` are continuous
within `(-∞, T]`. -/
theorem exists_backwardRiccatiIntegralSolIic_of_piecewiseContinuous {n : ℕ} {T : ℝ}
    {A Q S : ℝ → Matrix (Fin n) (Fin n) ℝ} {X_T : Matrix (Fin n) (Fin n) ℝ}
    (hA_pc : IsPiecewiseContinuousIic T A) (hQ_pc : IsPiecewiseContinuousIic T Q)
    (hS_pc : IsPiecewiseContinuousIic T S)
    (hA_bdd : IsLocallyBoundedIic T A) (hQ_bdd : IsLocallyBoundedIic T Q)
    (hS_bdd : IsLocallyBoundedIic T S)
    (hQ_psd : ∀ t ≤ T, (Q t).PosSemidef) (hS_psd : ∀ t ≤ T, (S t).PosSemidef)
    (hXT : X_T.PosSemidef) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ,
      X T = X_T ∧
      IsBackwardRiccatiIntegralSolIic T A Q S X X_T ∧
      (∀ t ≤ T, (X t).PosSemidef) ∧
      ∀ t ≤ T, ContinuousWithinAt A (Iic T) t → ContinuousWithinAt Q (Iic T) t →
        ContinuousWithinAt S (Iic T) t →
        HasDerivWithinAt X
          (-(A t)ᵀ * X t - X t * A t - Q t + X t * S t * X t) (Iic T) t := by
  classical
  have hex (m : ℕ) : ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ,
      X T = X_T ∧ ContinuousOn X (Icc (T - m) T) ∧
      (∀ t ∈ Icc (T - m) T, (X t).PosSemidef) ∧
      ∀ t ∈ Icc (T - m) T, X t = X_T - ∫ s in t..T, backwardRiccatiRHS A Q S X s := by
    have hm : T - (m : ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) m]
    obtain ⟨pA, hpA_sub, hpA⟩ := hA_pc (T - m) hm
    obtain ⟨pQ, hpQ_sub, hpQ⟩ := hQ_pc (T - m) hm
    obtain ⟨pS, hpS_sub, hpS⟩ := hS_pc (T - m) hm
    let p : Finset ℝ := pA ∪ pQ ∪ pS
    have hp_sub : ↑p ⊆ Ioo (T - (m : ℝ)) T := by
      simp only [p, Finset.coe_union, union_subset_iff]; exact ⟨⟨hpA_sub, hpQ_sub⟩, hpS_sub⟩
    exact exists_backwardRiccatiIntegral_Icc_aux hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd
      hQ_psd hS_psd p.card hm le_rfl rfl hp_sub
      (fun c d hcd hcd_sub hdisj ↦ by
        simp only [p, Finset.coe_union, disjoint_union_left] at hdisj
        exact ⟨hpA c d hcd hcd_sub hdisj.1.1, hpQ c d hcd hcd_sub hdisj.1.2,
          hpS c d hcd hcd_sub hdisj.2⟩) hXT
  choose Xm hXmT hXm_cont hXm_psd hXm_int using hex
  have hcompat {k m : ℕ} (hkm : k ≤ m) : EqOn (Xm k) (Xm m) (Icc (T - k) T) := by
    have hkT : T - (k : ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsub : Icc (T - (k : ℝ)) T ⊆ Icc (T - (m : ℝ)) T :=
      Icc_subset_Icc_left (sub_le_sub_left (Nat.cast_le.mpr hkm) T)
    exact eqOn_Icc_of_backwardRiccatiIntegral hkT le_rfl hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd
      (hXm_cont k) (hXm_int k) ((hXm_cont m).mono hsub) (fun s hs ↦ hXm_int m s (hsub hs))
  let N (t : ℝ) : ℕ := Nat.ceil (T - t) + 1
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Xm (N t) t
  have hgt_N (t : ℝ) : T - (N t : ℝ) < t := by
    have := Nat.le_ceil (T - t); simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hX_eq {m : ℕ} {s : ℝ} (hs : s ∈ Icc (T - m) T) : X s = Xm m s :=
    (le_total (N s) m).elim (fun hle ↦ hcompat hle ⟨(hgt_N s).le, hs.2⟩)
      (fun hle ↦ (hcompat hle hs).symm)
  have hX_cont : ContinuousOn X (Iic T) := fun t ht ↦ by
    have hmem_nhds : Icc (T - N t) T ∈ 𝓝[Iic T] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Iic T) (Ioi_mem_nhds (hgt_N t)))
        fun s hs ↦ ⟨hs.2.le, hs.1⟩
    have ht_mem : t ∈ Icc (T - (N t : ℝ)) T := ⟨(hgt_N t).le, ht⟩
    have hEq : EqOn X (Xm (N t)) (Icc (T - N t) T) := fun _ hs ↦ hX_eq hs
    exact (((hXm_cont (N t) t ht_mem).congr hEq (hEq ht_mem)).mono_of_mem_nhdsWithin hmem_nhds)
  have hX_int : ∀ t ≤ T, X t = X_T - ∫ s in t..T, backwardRiccatiRHS A Q S X s := fun t ht ↦ by
    have ht_mem : t ∈ Icc (T - (N t : ℝ)) T := ⟨(hgt_N t).le, ht⟩
    rw [hX_eq ht_mem, hXm_int (N t) t ht_mem]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp only [backwardRiccatiRHS, hX_eq ⟨(hgt_N t).le.trans hs.1, hs.2⟩]
  refine ⟨X, by rw [hX_eq (m := 0) (by simp), hXmT 0], ⟨hX_cont, hX_int⟩,
    fun t ht ↦ by rw [hX_eq ⟨(hgt_N t).le, ht⟩]; exact hXm_psd (N t) t ⟨(hgt_N t).le, ht⟩,
    fun t ht hAc hQc hSc ↦ ?_⟩
  have hXc : ContinuousWithinAt X (Iic T) t := hX_cont t ht
  have hrhs_c : ContinuousWithinAt (backwardRiccatiRHS A Q S X) (Iic T) t :=
    (((((transposeCLMR n).continuous.continuousAt.comp_continuousWithinAt hAc).neg.mul hXc).sub
      (hXc.mul hAc)).sub hQc).add ((hXc.mul hSc).mul hXc)
  have hint_tT := intervalIntegrable_backwardRiccatiRHS ht le_rfl hA_pc hQ_pc hS_pc
    hA_bdd hQ_bdd hS_bdd
    (hX_cont.mono (by rw [min_eq_left ht, max_eq_right ht]; exact Icc_subset_Iic_self))
  have hint_t1 := integrableOn_backwardRiccatiRHS_Icc (show t - 1 ≤ T by linarith) le_rfl
    hA_pc hQ_pc hS_pc hA_bdd hQ_bdd hS_bdd (hX_cont.mono Icc_subset_Iic_self)
  have hmeas : StronglyMeasurableAtFilter (backwardRiccatiRHS A Q S X) (𝓝[Iic T] t) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint_t1.aestronglyMeasurable
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic T) (Ioi_mem_nhds (by linarith)))
        fun s hs ↦ ⟨hs.2.le, hs.1⟩)
  have hint_deriv : HasDerivWithinAt (fun u ↦ ∫ s in u..T, backwardRiccatiRHS A Q S X s)
      (-backwardRiccatiRHS A Q S X t) (Iic T) t := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [nhdsWithin_eq_nhds.mpr (Iic_mem_nhds hlt)] at hmeas
      exact (intervalIntegral.integral_hasDerivAt_left hint_tT hmeas
        ((continuousWithinAt_iff_continuousAt (Iic_mem_nhds hlt)).mp hrhs_c)).hasDerivWithinAt
    · exact intervalIntegral.integral_hasDerivWithinAt_left hint_tT (s := Iic t) (t := Iic t)
        hmeas hrhs_c
  refine (((hasDerivWithinAt_const t (Iic T) X_T).sub hint_deriv).congr
    (fun u hu ↦ hX_int u hu) (hX_int t ht)).congr_deriv (by simp [backwardRiccatiRHS])

end Papers.arxiv_2606_09302
