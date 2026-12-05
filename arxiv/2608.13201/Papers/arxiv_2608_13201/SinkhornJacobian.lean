module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_13201.SinkhornDifferentiability

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spectral Proxy, Conditional Operator Jacobian, and Per-Sample Score Bounds

Sinkhorn spectral proxy operator, conditional transition Jacobian and its singular-value sandwich,
and per-sample negative log-likelihood score expectations and envelopes for `arXiv:2608.13201v1`
under standard Lean axioms.

## Main declarations
- `spectralProxyCLM`, `norm_spectralProxyCLM_sandwich`.
- `condJacobianCLM`, `condJacobianSSPCLM`, `hasFDerivAt_vecSinkhorn_param`,
  `hasFDerivAt_vecParamCondOp`, `contDiff_paramCondOp`, `norm_condJacobianCLM_sandwich`,
  `norm_condJacobianSSPCLM_sandwich`.
- `opGramMat`, `minSingularValue`, `maxSingularValue`, `condJacobianCLM_singularValue_bounds`,
  `condJacobianSSPCLM_singularValue_bounds`.
- `perSampleScore`, `scoreEnvelope`, `scoreRange`, `sum_paramCondOp_mul_perSampleScore`,
  `sum_sinkhornPlan_mul_perSampleScore`, `abs_perSampleScore_le`, `scoreEnvelope_le`,
  `scoreRange_le_two_mul_scoreEnvelope`, `perSampleScore_eq_schurComplement`.

## Source correspondence
- `sections/sinkhorn_linearization.tex`: Definition 3.2 `(37)` (157–205), Jacobians and
  Proposition 3.3 `(38)` (`prop:sigmamin`, 206–268), per-sample score bounds `(39)` and
  Schur-complement score formula (269–300).
-/
public section
namespace Papers.arxiv_2608_13201
open Matrix
open scoped InnerProductSpace MatrixOrder Matrix.Norms.Elementwise
local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ
variable {F K d : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε : ℝ} {π : Mat K} {Φ : Fin F → Mat K}

/-- Sinkhorn spectral proxy operator `-(1/ε) P_T D_π P_T` on `VecMat K`. -/
noncomputable def spectralProxyCLM (π : Mat K) (ε : ℝ) : VecMat K →L[ℝ] VecMat K :=
  -(1 / ε) • (vecTangentProjCLM K).comp ((planDiagCLM π).comp (vecTangentProjCLM K))

theorem spectralProxyCLM_def (π : Mat K) (ε : ℝ) : spectralProxyCLM π ε =
    -(1 / ε) • (vecTangentProjCLM K).comp ((planDiagCLM π).comp (vecTangentProjCLM K)) := by rfl

@[simp, grind =] theorem spectralProxyCLM_apply (π : Mat K) (ε : ℝ) (δc : VecMat K) :
    spectralProxyCLM π ε δc =
      -(1 / ε) • vecTangentProjCLM K (planDiagCLM π (vecTangentProjCLM K δc)) := by
  simp [spectralProxyCLM_def]

/-- Spectral norm sandwich for the Sinkhorn spectral proxy operator. -/
theorem norm_spectralProxyCLM_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) (δc : VecMat K) :
    (planMin π / ε) * ‖vecTangentProjCLM K δc‖ ≤ ‖spectralProxyCLM π ε δc‖ ∧
      ‖spectralProxyCLM π ε δc‖ ≤ (planMax π / ε) * ‖vecTangentProjCLM K δc‖ := by
  rcases eq_or_ne (vecTangentProjCLM K δc) 0 with hw0 | hw0
  · simp [spectralProxyCLM_apply, hw0]
  set w := vecTangentProjCLM K δc
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hK : K ≠ 0 := fun h0 ↦ by subst h0; exact hw0 (Subsingleton.elim _ _)
  have : NeZero K := ⟨hK⟩
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  have hmax_pos : 0 < planMax π := lt_of_lt_of_le (hπ ⟨0, hKpos⟩ ⟨0, hKpos⟩)
    (le_matMax π ⟨0, hKpos⟩ ⟨0, hKpos⟩)
  have hnorm_eq : ‖spectralProxyCLM π ε δc‖ = (1 / ε) * ‖vecTangentProjCLM K (planDiagCLM π w)‖ :=
    by
      rw [spectralProxyCLM_apply, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hε)]
  rw [hnorm_eq]
  have hw_idem : vecTangentProjCLM K w = w :=
    vecTangentProjCLM_eq_self_of_mem (vecTangentProjCLM_mem δc)
  have hlo_in : planMin π * ‖w‖ ^ 2 ≤ ⟪w, vecTangentProjCLM K (planDiagCLM π w)⟫_ℝ := by
    rw [← vecTangentProjCLM_adjoint, ContinuousLinearMap.adjoint_inner_right, hw_idem,
      inner_planDiagCLM, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (matMin_le π p.1 p.2) (sq_nonneg _)
  have hcs := real_inner_le_norm w (vecTangentProjCLM K (planDiagCLM π w))
  have hlo : planMin π * ‖w‖ ≤ ‖vecTangentProjCLM K (planDiagCLM π w)‖ := by nlinarith
  have hhi_diag : ‖planDiagCLM π w‖ ≤ planMax π * ‖w‖ := by
    refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hmax_pos.le hwn.le) ?_
    rw [← sq, ← sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, planDiagCLM_apply, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hπ p.1 p.2).le (le_matMax π p.1 p.2) 2) (sq_nonneg _)
  have hhi : ‖vecTangentProjCLM K (planDiagCLM π w)‖ ≤ planMax π * ‖w‖ :=
    (norm_vecTangentProjCLM_apply_le _).trans hhi_diag
  refine ⟨?_, ?_⟩
  · calc (planMin π / ε) * ‖w‖ = (1 / ε) * (planMin π * ‖w‖) := by ring
      _ ≤ (1 / ε) * ‖vecTangentProjCLM K (planDiagCLM π w)‖ :=
        mul_le_mul_of_nonneg_left hlo (one_div_pos.mpr hε).le
  · calc (1 / ε) * ‖vecTangentProjCLM K (planDiagCLM π w)‖
        ≤ (1 / ε) * (planMax π * ‖w‖) :=
        mul_le_mul_of_nonneg_left hhi (one_div_pos.mpr hε).le
      _ = (planMax π / ε) * ‖w‖ := by ring

/-- Exact Jacobian `R_a B H_T⁻¹ Bᵀ Φ` of the parameterized conditional operator. -/
noncomputable def condJacobianCLM (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) : ParamSpace F →L[ℝ] VecMat K :=
  (rowScaleCLM a).comp ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ))

theorem condJacobianCLM_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ) :
    condJacobianCLM Φ a b θ ε =
      (rowScaleCLM a).comp ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ)) :=
  by rfl

@[simp, grind =] theorem condJacobianCLM_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (v : ParamSpace F) :
    condJacobianCLM Φ a b θ ε v =
      rowScaleCLM a (planSensitivityCLM a b (paramCost Φ θ) ε (featureCLM Φ v)) := by rfl

/-- Spectral-proxy Jacobian `(1/ε) R_a P_T D_π P_T Φ` of the parameterized conditional operator. -/
noncomputable def condJacobianSSPCLM (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) : ParamSpace F →L[ℝ] VecMat K :=
  -(rowScaleCLM a).comp
    ((spectralProxyCLM (sinkhornPlan (paramCost Φ θ) a b ε) ε).comp (featureCLM Φ))

theorem condJacobianSSPCLM_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ) :
    condJacobianSSPCLM Φ a b θ ε = -(rowScaleCLM a).comp
      ((spectralProxyCLM (sinkhornPlan (paramCost Φ θ) a b ε) ε).comp (featureCLM Φ)) := by rfl

@[simp, grind =] theorem condJacobianSSPCLM_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (v : ParamSpace F) :
    condJacobianSSPCLM Φ a b θ ε v = (1 / ε) • rowScaleCLM a (vecTangentProjCLM K
      (planDiagCLM (sinkhornPlan (paramCost Φ θ) a b ε)
        (vecTangentProjCLM K (featureCLM Φ v)))) := by
  simp only [condJacobianSSPCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    spectralProxyCLM_apply, neg_smul, map_neg, map_smul, neg_neg]

theorem hasFDerivAt_vecSinkhorn_param (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) :
    HasFDerivAt (fun θ' : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ') a b ε))
      ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ)) θ := by
  have h1 : HasFDerivAt (fun C' : Mat K ↦ vecEquiv K (sinkhornPlan C' a b ε))
      ((-planSensitivityCLM a b (paramCost Φ θ) ε).comp
        (LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap))
      (paramCostCLM Φ θ) := by
    rw [paramCostCLM_apply]; exact hasFDerivAt_vecSinkhorn_cost hab hε (paramCost Φ θ)
  have hcomp : HasFDerivAt
      (fun θ' : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ') a b ε)) _ θ :=
    (h1.comp θ (paramCostCLM Φ).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ' ↦ by simp)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (-planSensitivityCLM a b (paramCost Φ θ) ε) (vecEquiv K (paramCostCLM Φ v)) = _
  rw [paramCostCLM_apply, vecEquiv_paramCost, map_neg, neg_apply, neg_neg,
    ContinuousLinearMap.comp_apply]

/-- Exact Fréchet derivative of vectorized `paramCondOp` with respect to `θ`. -/
theorem hasFDerivAt_vecParamCondOp (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) :
    HasFDerivAt (fun θ' : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ' ε))
      (condJacobianCLM Φ a b θ ε) θ := by
  have h := (rowScaleCLM a).hasFDerivAt.comp θ (hasFDerivAt_vecSinkhorn_param Φ hab hε θ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ' ↦ ?_)).congr_fderiv rfl
  rw [paramCondOp_def, Function.comp_apply, rowScaleCLM_vecEquiv]

private noncomputable def matToVecCLM (K : ℕ) : Mat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap

private noncomputable def vecToMatCLM (K : ℕ) : VecMat K →L[ℝ] Mat K :=
  LinearMap.toContinuousLinearMap (vecEquiv K).symm.toLinearMap

theorem contDiff_paramCondOp (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε) := by
  have hvec : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) := by
    have h1 := (contDiff_sinkhornPlan_cost hab hε).comp (paramCostCLM Φ).contDiff
    have h2 := (rowScaleCLM a).contDiff.comp ((matToVecCLM K).contDiff.comp h1)
    have hfn : (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) =
        ⇑(rowScaleCLM a) ∘ ⇑(matToVecCLM K) ∘ (fun C : Mat K ↦ sinkhornPlan C a b ε) ∘
          ⇑(paramCostCLM Φ) := by
      ext θ p; simp [matToVecCLM, paramCondOp_def, rowScaleCLM_vecEquiv]
    exact hfn ▸ h2
  have hfn2 : (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε) =
      ⇑(vecToMatCLM K) ∘ fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε) := by
    ext θ i j; simp [vecToMatCLM]
  exact hfn2 ▸ (vecToMatCLM K).contDiff.comp hvec

private theorem ha_of_pair (hab : IsPositiveMarginalPair a b) : IsPositiveMarginal a :=
  (isPositiveMarginalPair_iff.mp hab).1
private theorem ha_pos_of_pair (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (ha_of_pair hab)).1 i
private theorem norm_rowScaleCLM_sandwich (ha : IsPositiveMarginal a) (x : VecMat K) :
    (1 / vecMax a) * ‖x‖ ≤ ‖rowScaleCLM a x‖ ∧ ‖rowScaleCLM a x‖ ≤ (1 / vecMin a) * ‖x‖ := by
  have := ha.neZero_K; have ha_pos := (isPositiveMarginal_iff.mp ha).1
  have hmin := ha.vecMin_pos
  constructor
  · refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
    rw [← sq, ← sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, rowScaleCLM_apply, div_pow, one_pow, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (ha_pos p.1) 2)
      (pow_le_pow_left₀ (ha_pos p.1).le (le_vecMax a p.1) 2)
  · refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (one_div_pos.mpr hmin).le (norm_nonneg _)) ?_
    rw [← sq, ← sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, rowScaleCLM_apply, div_pow, one_pow, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hmin 2)
      (pow_le_pow_left₀ hmin.le (vecMin_le a p.1) 2)
private theorem norm_vecTangentProj_featureCLM [NeZero K] (Φ : Fin F → Mat K) (v : ParamSpace F) :
    ‖vecTangentProjCLM K (featureCLM Φ v)‖ = frobNorm (tangentProj (paramCost Φ v)) := by
  have h : featureCLM Φ v = -vecEquiv K (paramCost Φ v) := by rw [vecEquiv_paramCost, neg_neg]
  rw [h, map_neg, norm_neg, vecTangentProjCLM_vecEquiv, frobNorm_def]
private theorem condJacobian_sandwich_aux (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (π : Mat K) {T : VecMat K →L[ℝ] VecMat K}
    (hT : ∀ δc, (planMin π / ε) * ‖vecTangentProjCLM K δc‖ ≤ ‖T δc‖ ∧
      ‖T δc‖ ≤ (planMax π / ε) * ‖vecTangentProjCLM K δc‖)
    (v : ParamSpace F) :
    (planMin π / (vecMax a * ε)) * frobNorm (tangentProj (paramCost Φ v)) ≤
        ‖rowScaleCLM a (T (featureCLM Φ v))‖ ∧
      ‖rowScaleCLM a (T (featureCLM Φ v))‖ ≤
        (planMax π / (vecMin a * ε)) * frobNorm (tangentProj (paramCost Φ v)) := by
  have := hab.neZero_K; have ha := ha_of_pair hab
  obtain ⟨hS_lo, hS_hi⟩ := hT (featureCLM Φ v); rw [norm_vecTangentProj_featureCLM] at hS_lo hS_hi
  obtain ⟨hR_lo, hR_hi⟩ := norm_rowScaleCLM_sandwich ha (T (featureCLM Φ v))
  have hamax : 0 < vecMax a := lt_of_lt_of_le ha.vecMin_pos
    ((vecMin_le a ⟨0, hab.pos_K⟩).trans (le_vecMax a ⟨0, hab.pos_K⟩))
  refine ⟨?_, ?_⟩
  · calc (planMin π / (vecMax a * ε)) * frobNorm (tangentProj (paramCost Φ v))
        = (1 / vecMax a) * ((planMin π / ε) * frobNorm (tangentProj (paramCost Φ v))) := by ring
      _ ≤ (1 / vecMax a) * ‖T (featureCLM Φ v)‖ :=
        mul_le_mul_of_nonneg_left hS_lo (one_div_pos.mpr hamax).le
      _ ≤ ‖rowScaleCLM a (T (featureCLM Φ v))‖ := hR_lo
  · calc ‖rowScaleCLM a (T (featureCLM Φ v))‖ ≤ (1 / vecMin a) * ‖T (featureCLM Φ v)‖ := hR_hi
      _ ≤ (1 / vecMin a) * ((planMax π / ε) * frobNorm (tangentProj (paramCost Φ v))) :=
        mul_le_mul_of_nonneg_left hS_hi (one_div_pos.mpr ha.vecMin_pos).le
      _ = (planMax π / (vecMin a * ε)) * frobNorm (tangentProj (paramCost Φ v)) := by ring
theorem norm_condJacobianCLM_sandwich (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ v : ParamSpace F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / (vecMax a * ε)) * frobNorm (tangentProj (paramCost Φ v)) ≤
        ‖condJacobianCLM Φ a b θ ε v‖ ∧
      ‖condJacobianCLM Φ a b θ ε v‖ ≤
        (planMax π_θ / (vecMin a * ε)) * frobNorm (tangentProj (paramCost Φ v)) := by
  let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have hT : ∀ δc, (planMin π_θ / ε) * ‖vecTangentProjCLM K δc‖ ≤
        ‖planSensitivityCLM a b (paramCost Φ θ) ε δc‖ ∧
      ‖planSensitivityCLM a b (paramCost Φ θ) ε δc‖ ≤
        (planMax π_θ / ε) * ‖vecTangentProjCLM K δc‖ := fun δc ↦ by
    simpa [norm_neg, π_θ] using norm_planSensitivityCLM_sandwich (C := paramCost Φ θ) hab hε δc
  simpa only [condJacobianCLM_apply] using condJacobian_sandwich_aux Φ hab π_θ hT v
theorem norm_condJacobianSSPCLM_sandwich (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ v : ParamSpace F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / (vecMax a * ε)) * frobNorm (tangentProj (paramCost Φ v)) ≤
        ‖condJacobianSSPCLM Φ a b θ ε v‖ ∧
      ‖condJacobianSSPCLM Φ a b θ ε v‖ ≤
        (planMax π_θ / (vecMin a * ε)) * frobNorm (tangentProj (paramCost Φ v)) := by
  let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have h := condJacobian_sandwich_aux Φ hab π_θ
    (norm_spectralProxyCLM_sandwich hε (sinkhornPlan_pos (paramCost Φ θ) hab hε)) v
  have hnorm : ‖condJacobianSSPCLM Φ a b θ ε v‖ =
      ‖rowScaleCLM a (spectralProxyCLM π_θ ε (featureCLM Φ v))‖ := by
    rw [condJacobianSSPCLM_def]; simp [π_θ]
  simpa only [hnorm] using h

section SingularValues
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
/-- Symmetric positive-semidefinite Gram matrix representing `L^* L` on `EuclideanSpace ℝ ι`. -/
noncomputable def opGramMat (L : EuclideanSpace ℝ ι →L[ℝ] E) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (L.adjoint.comp L)
theorem opGramMat_def (L : EuclideanSpace ℝ ι →L[ℝ] E) :
    opGramMat L = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (L.adjoint.comp L) := by rfl
theorem inner_opGramMat_toEuclideanLin (L : EuclideanSpace ℝ ι →L[ℝ] E)
    (v w : EuclideanSpace ℝ ι) : ⟪v, (opGramMat L).toEuclideanLin w⟫_ℝ = ⟪L v, L w⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, opGramMat_def,
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
theorem opGramMat_isSymm (L : EuclideanSpace ℝ ι →L[ℝ] E) : (opGramMat L).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]; apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (opGramMat L)ᴴ =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (opGramMat L)
  rw [← Matrix.adjoint_toEuclideanCLM, opGramMat_def,
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
theorem opGramMat_posSemidef (L : EuclideanSpace ℝ ι →L[ℝ] E) : (opGramMat L).PosSemidef :=
  posSemidef_of_inner_nonneg (opGramMat_isSymm L) fun v ↦ by
    rw [inner_opGramMat_toEuclideanLin, real_inner_self_eq_norm_sq]; positivity
/-- Smallest singular value `√λ_min(L^* L)` of a linear operator on `EuclideanSpace ℝ ι`. -/
noncomputable def minSingularValue (L : EuclideanSpace ℝ ι →L[ℝ] E) : ℝ :=
  Real.sqrt (opGramMat L).lambdaMin
/-- Largest singular value `√λ_max(L^* L)` of a linear operator on `EuclideanSpace ℝ ι`. -/
noncomputable def maxSingularValue (L : EuclideanSpace ℝ ι →L[ℝ] E) : ℝ :=
  Real.sqrt (opGramMat L).lambdaMax
theorem minSingularValue_def (L : EuclideanSpace ℝ ι →L[ℝ] E) :
    minSingularValue L = Real.sqrt (opGramMat L).lambdaMin := by rfl
theorem maxSingularValue_def (L : EuclideanSpace ℝ ι →L[ℝ] E) :
    maxSingularValue L = Real.sqrt (opGramMat L).lambdaMax := by rfl
private theorem inner_opGramMat_sub_smul (L : EuclideanSpace ℝ ι →L[ℝ] E) (r : ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, (opGramMat L - r • 1).toEuclideanLin v⟫_ℝ = ‖L v‖ ^ 2 - r * ‖v‖ ^ 2 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_opGramMat_toEuclideanLin, real_inner_self_eq_norm_sq]
private theorem inner_smul_sub_opGramMat (L : EuclideanSpace ℝ ι →L[ℝ] E) (r : ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, (r • 1 - opGramMat L).toEuclideanLin v⟫_ℝ = r * ‖v‖ ^ 2 - ‖L v‖ ^ 2 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_opGramMat_toEuclideanLin, real_inner_self_eq_norm_sq]
theorem le_minSingularValue_iff [Nonempty ι] {L : EuclideanSpace ℝ ι →L[ℝ] E} {c : ℝ}
    (hc : 0 ≤ c) : c ≤ minSingularValue L ↔ ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
  rw [minSingularValue_def, Real.le_sqrt hc (opGramMat_posSemidef L).lambdaMin_nonneg,
    (opGramMat_isSymm L).le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
  refine ⟨fun hpsd v ↦ ?_, fun h ↦ posSemidef_of_inner_nonneg
    ((opGramMat_isSymm L).sub (isSymm_one.smul _)) fun v ↦ ?_⟩
  · have hq := inner_nonneg_of_posSemidef hpsd v
    rw [inner_opGramMat_sub_smul, sub_nonneg, ← mul_pow, sq, sq] at hq
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hq
  · rw [inner_opGramMat_sub_smul, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg v)) (h v) 2
theorem maxSingularValue_le_iff [Nonempty ι] {L : EuclideanSpace ℝ ι →L[ℝ] E} {c : ℝ}
    (hc : 0 ≤ c) : maxSingularValue L ≤ c ↔ ∀ v, ‖L v‖ ≤ c * ‖v‖ := by
  have hsqrt : Real.sqrt (opGramMat L).lambdaMax ≤ c ↔ (opGramMat L).lambdaMax ≤ c ^ 2 :=
    ⟨fun h ↦ by simpa [Real.sq_sqrt (opGramMat_posSemidef L).lambdaMax_nonneg] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2, fun h ↦ Real.sqrt_le_iff.mpr ⟨hc, h⟩⟩
  rw [maxSingularValue_def, hsqrt, (opGramMat_isSymm L).lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
  refine ⟨fun hpsd v ↦ ?_, fun h ↦ posSemidef_of_inner_nonneg
    ((isSymm_one.smul _).sub (opGramMat_isSymm L)) fun v ↦ ?_⟩
  · have hq := inner_nonneg_of_posSemidef hpsd v
    rw [inner_smul_sub_opGramMat, sub_nonneg, ← mul_pow, sq, sq] at hq
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hc (norm_nonneg _)) hq
  · rw [inner_smul_sub_opGramMat, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg (L v)) (h v) 2
theorem minSingularValue_mul_norm_le [Nonempty ι] (L : EuclideanSpace ℝ ι →L[ℝ] E)
    (v : EuclideanSpace ℝ ι) : minSingularValue L * ‖v‖ ≤ ‖L v‖ :=
  ((le_minSingularValue_iff (Real.sqrt_nonneg _)).mp le_rfl) v
theorem norm_le_maxSingularValue_mul [Nonempty ι] (L : EuclideanSpace ℝ ι →L[ℝ] E)
    (v : EuclideanSpace ℝ ι) : ‖L v‖ ≤ maxSingularValue L * ‖v‖ :=
  ((maxSingularValue_le_iff (Real.sqrt_nonneg _)).mp le_rfl) v
theorem maxSingularValue_eq_norm [Nonempty ι] (L : EuclideanSpace ℝ ι →L[ℝ] E) :
    maxSingularValue L = ‖L‖ :=
  le_antisymm ((maxSingularValue_le_iff (norm_nonneg L)).mpr L.le_opNorm)
    (ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) (norm_le_maxSingularValue_mul L))
end SingularValues

private theorem frobNorm_tangentProj_paramCost_sandwich [NeZero F] (Φ : Fin F → Mat K)
    (v : ParamSpace F) :
    Real.sqrt (cleanedGram Φ).lambdaMin * ‖v‖ ≤ frobNorm (tangentProj (paramCost Φ v)) ∧
      frobNorm (tangentProj (paramCost Φ v)) ≤ Real.sqrt (cleanedGram Φ).lambdaMax * ‖v‖ := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  have hlo_q := inner_nonneg_of_posSemidef (Matrix.le_iff.mp
    (((cleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le _).mp le_rfl)) v
  have hhi_q := inner_nonneg_of_posSemidef (Matrix.le_iff.mp
    (((cleanedGram_isSymm Φ).lambdaMax_le_iff_le_smul_one _).mp le_rfl)) v
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_cleanedGram_toEuclideanLin,
    sub_nonneg, ← sq_frobNorm] at hlo_q hhi_q
  exact ⟨nonneg_le_nonneg_of_sq_le_sq (frobNorm_nonneg _)
      (by rwa [← sq, ← sq, mul_pow, Real.sq_sqrt (cleanedGram_posSemidef Φ).lambdaMin_nonneg]),
    nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by rwa [← sq, ← sq, mul_pow, Real.sq_sqrt (cleanedGram_posSemidef Φ).lambdaMax_nonneg])⟩

private theorem jacobian_singularValue_bounds_aux [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F)
    (L : ParamSpace F →L[ℝ] VecMat K)
    (hL : ∀ v, (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
          frobNorm (tangentProj (paramCost Φ v)) ≤ ‖L v‖ ∧
        ‖L v‖ ≤ (planMax (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMin a * ε)) *
          frobNorm (tangentProj (paramCost Φ v))) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / (vecMax a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMin ≤ minSingularValue L ∧
      (planMin π_θ / ε) * Real.sqrt (cleanedGram Φ).lambdaMin ≤ minSingularValue L ∧
      maxSingularValue L ≤
        (planMax π_θ / (vecMin a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMax := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  have := hab.neZero_K; have ha := ha_of_pair hab; intro π_θ
  have hmin_pos : 0 < planMin π_θ := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hmax_pos : 0 < planMax π_θ := lt_of_lt_of_le hmin_pos
    ((matMin_le π_θ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans (le_matMax π_θ ⟨0, hab.pos_K⟩ ⟨0,
      hab.pos_K⟩))
  have hamax_pos : 0 < vecMax a := lt_of_lt_of_le ha.vecMin_pos
    ((vecMin_le a ⟨0, hab.pos_K⟩).trans (le_vecMax a ⟨0, hab.pos_K⟩))
  have hlo1 : (planMin π_θ / (vecMax a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMin ≤
      minSingularValue L := by
    rw [le_minSingularValue_iff (mul_nonneg (div_pos hmin_pos (mul_pos hamax_pos hε)).le
      (Real.sqrt_nonneg _))]; intro v; rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (frobNorm_tangentProj_paramCost_sandwich Φ v).1
      (div_pos hmin_pos (mul_pos hamax_pos hε)).le).trans (hL v).1
  have hlo2 : (planMin π_θ / ε) * Real.sqrt (cleanedGram Φ).lambdaMin ≤ minSingularValue L :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hmin_pos.le (mul_pos hamax_pos hε)
      (by nlinarith [vecMax_le_iff.mpr ha.le_one, hε])) (Real.sqrt_nonneg _)).trans hlo1
  refine ⟨hlo1, hlo2, ?_⟩
  rw [maxSingularValue_le_iff (mul_nonneg (div_pos hmax_pos (mul_pos ha.vecMin_pos hε)).le
    (Real.sqrt_nonneg _))]; intro v; rw [mul_assoc]
  exact (hL v).2.trans (mul_le_mul_of_nonneg_left
    (frobNorm_tangentProj_paramCost_sandwich Φ v).2
    (div_pos hmax_pos (mul_pos ha.vecMin_pos hε)).le)

/-- Core singular-value lower and upper bounds for the exact conditional operator Jacobian. -/
theorem condJacobianCLM_singularValue_bounds [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / (vecMax a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMin ≤
        minSingularValue (condJacobianCLM Φ a b θ ε) ∧
      (planMin π_θ / ε) * Real.sqrt (cleanedGram Φ).lambdaMin ≤
        minSingularValue (condJacobianCLM Φ a b θ ε) ∧
      maxSingularValue (condJacobianCLM Φ a b θ ε) ≤
        (planMax π_θ / (vecMin a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMax :=
  jacobian_singularValue_bounds_aux Φ hab hε θ _ (norm_condJacobianCLM_sandwich Φ hab hε θ)

/-- Core singular-value lower and upper bounds for the spectral-proxy Jacobian. -/
theorem condJacobianSSPCLM_singularValue_bounds [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / (vecMax a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMin ≤
        minSingularValue (condJacobianSSPCLM Φ a b θ ε) ∧
      (planMin π_θ / ε) * Real.sqrt (cleanedGram Φ).lambdaMin ≤
        minSingularValue (condJacobianSSPCLM Φ a b θ ε) ∧
      maxSingularValue (condJacobianSSPCLM Φ a b θ ε) ≤
        (planMax π_θ / (vecMin a * ε)) * Real.sqrt (cleanedGram Φ).lambdaMax :=
  jacobian_singularValue_bounds_aux Φ hab hε θ _ (norm_condJacobianSSPCLM_sandwich Φ hab hε θ)

theorem minSingularValue_condJacobianCLM_ge [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
        Real.sqrt (cleanedGram Φ).lambdaMin ≤
      minSingularValue (condJacobianCLM Φ a b θ ε) :=
  (condJacobianCLM_singularValue_bounds Φ hab hε θ).1
theorem maxSingularValue_condJacobianCLM_le [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    maxSingularValue (condJacobianCLM Φ a b θ ε) ≤
      (planMax (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMin a * ε)) *
        Real.sqrt (cleanedGram Φ).lambdaMax :=
  (condJacobianCLM_singularValue_bounds Φ hab hε θ).2.2

/-- Per-sample negative log-likelihood score `s_k(i, j) = -∂_{θ_k} log π_{ij}(θ)`. -/
noncomputable def perSampleScore (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) (k : Fin F) : Mat K :=
  fun i j ↦ -deriv (fun t : ℝ ↦
    Real.log (sinkhornPlan (paramCost Φ (θ + t • EuclideanSpace.single k 1)) a b ε i j)) 0
theorem perSampleScore_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ)
    (k : Fin F) : perSampleScore Φ a b θ ε k = fun i j ↦ -deriv (fun t : ℝ ↦
      Real.log (sinkhornPlan (paramCost Φ (θ + t • EuclideanSpace.single k 1)) a b ε i j)) 0 :=
  by rfl
@[simp, grind =] theorem perSampleScore_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (k : Fin F) (i j : Fin K) :
    perSampleScore Φ a b θ ε k i j = -deriv (fun t : ℝ ↦
      Real.log (sinkhornPlan (paramCost Φ (θ + t • EuclideanSpace.single k 1)) a b ε i j)) 0 :=
  by rfl
private theorem hasFDerivAt_sinkhornPlan_entry (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) (i j : Fin K) :
    HasFDerivAt (fun θ' : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ') a b ε i j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).comp
        ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ))) θ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).hasFDerivAt.comp θ
    (hasFDerivAt_vecSinkhorn_param Φ hab hε θ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)
private theorem hasDerivAt_sinkhornPlan_coord (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F)
    (i j : Fin K) :
    HasDerivAt (fun t : ℝ ↦
        sinkhornPlan (paramCost Φ (θ + t • EuclideanSpace.single k 1)) a b ε i j)
      (planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k)) (i, j)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) (0 : ℝ) :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add θ).congr_deriv
      (one_smul _ _)
  have hfd : HasFDerivAt (fun θ' : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ') a b ε i j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).comp
        ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ)))
      (θ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hasFDerivAt_sinkhornPlan_entry Φ hab hε θ i j
  refine ((hfd.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, featureCLM_apply, EuclideanSpace.coe_proj]
  change ((planSensitivityCLM a b (paramCost Φ θ) ε)
    ((vecEquiv K) (∑ x, (EuclideanSpace.single k (1 : ℝ)) x • Φ x))) (i, j) = _
  simp
theorem perSampleScore_eq_neg_div (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) (i j : Fin K) :
    perSampleScore Φ a b θ ε k i j =
      -planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k)) (i, j) /
        sinkhornPlan (paramCost Φ θ) a b ε i j := by
  have hpos : 0 < sinkhornPlan (paramCost Φ (θ + (0 : ℝ) • EuclideanSpace.single k 1)) a b ε i j :=
    by simpa using sinkhornPlan_pos (paramCost Φ θ) hab hε i j
  rw [perSampleScore_apply, ((hasDerivAt_sinkhornPlan_coord Φ hab hε θ k i j).log hpos.ne').deriv]
  simp [neg_div]
theorem perSampleScore_eq_fderiv_div (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) (i j : Fin K) :
    perSampleScore Φ a b θ ε k i j =
      -(fderiv ℝ (fun θ' : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ') a b ε i j) θ
        (EuclideanSpace.single k 1)) / sinkhornPlan (paramCost Φ θ) a b ε i j := by
  rw [perSampleScore_eq_neg_div Φ hab hε θ k i j,
    (hasFDerivAt_sinkhornPlan_entry Φ hab hε θ i j).fderiv]; simp
theorem perSampleScore_eq_neg_deriv_log_paramCondOp (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F)
    (i j : Fin K) :
    perSampleScore Φ a b θ ε k i j = -deriv (fun t : ℝ ↦
      Real.log (paramCondOp Φ a b (θ + t • EuclideanSpace.single k 1) ε i j)) 0 := by
  have hpos : 0 < sinkhornPlan (paramCost Φ (θ + (0 : ℝ) • EuclideanSpace.single k 1)) a b ε i j :=
    by simpa using sinkhornPlan_pos (paramCost Φ θ) hab hε i j
  have h1 := (hasDerivAt_sinkhornPlan_coord Φ hab hε θ k i j).log hpos.ne'
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ paramCondOp Φ a b (θ + t • EuclideanSpace.single k (1 : ℝ)) ε i j)
      (planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k)) (i, j) / a i) (0 : ℝ) := by
    simpa [paramCondOp_apply] using (hasDerivAt_sinkhornPlan_coord Φ hab hε θ k i j).div_const (a i)
  have hqpos : 0 < paramCondOp Φ a b (θ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) ε i j := by
    rw [paramCondOp_apply]; exact div_pos hpos (ha_pos_of_pair hab i)
  rw [perSampleScore_apply, h1.deriv, (hdiv.log hqpos.ne').deriv, paramCondOp_apply]
  have ha0 := (ha_pos_of_pair hab i).ne'
  have hp0 := (sinkhornPlan_pos (paramCost Φ θ) hab hε i j).ne'
  simp only [zero_smul, add_zero]; field_simp
/-- Row-wise conditional expectation of the per-sample score vanishes identically. -/
theorem sum_paramCondOp_mul_perSampleScore (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) (i : Fin K) :
    ∑ j : Fin K, paramCondOp Φ a b θ ε i j * perSampleScore Φ a b θ ε k i j = 0 := by
  let g := planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k))
  have hg_row : ∑ j, g (i, j) = 0 := by
    have htan := mem_tangentSubspace_iff.mp (mem_vecTangentSubspace_iff.mp
      (planSensitivityCLM_mem_tangent a b (paramCost Φ θ) ε (vecEquiv K (Φ k))))
    simpa [g] using ((hasMarginals_def _ _ _).mp htan).1 i
  have hterm (j : Fin K) : paramCondOp Φ a b θ ε i j * perSampleScore Φ a b θ ε k i j =
      -(g (i, j) / a i) := by
    rw [paramCondOp_apply, perSampleScore_eq_neg_div Φ hab hε θ k i j]
    have hp0 := (sinkhornPlan_pos (paramCost Φ θ) hab hε i j).ne'
    have ha0 := (ha_pos_of_pair hab i).ne'
    change (sinkhornPlan (paramCost Φ θ) a b ε i j / a i) *
      (-g (i, j) / sinkhornPlan (paramCost Φ θ) a b ε i j) = _; field_simp
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div, hg_row, zero_div, neg_zero]
/-- Joint coupling expectation of the per-sample score vanishes identically. -/
theorem sum_sinkhornPlan_mul_perSampleScore (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) :
    ∑ i : Fin K, ∑ j : Fin K,
      sinkhornPlan (paramCost Φ θ) a b ε i j * perSampleScore Φ a b θ ε k i j = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : a i * ∑ j, paramCondOp Φ a b θ ε i j * perSampleScore Φ a b θ ε k i j = a i * 0 :=
    congr_arg (a i * ·) (sum_paramCondOp_mul_perSampleScore Φ hab hε θ k i)
  rw [Finset.mul_sum, mul_zero] at h; rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [paramCondOp_apply, ← mul_assoc, mul_div_cancel₀ _ (ha_pos_of_pair hab i).ne']
/-- Absolute-value score envelope `(π_max / (ε π_min)) ‖P_T Φ_k‖_F`. -/
noncomputable def scoreEnvelope (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) (k : Fin F) : ℝ :=
  (planMax (sinkhornPlan (paramCost Φ θ) a b ε) /
    (ε * planMin (sinkhornPlan (paramCost Φ θ) a b ε))) * frobNorm (cleanedFeature Φ k)
theorem scoreEnvelope_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ)
    (k : Fin F) : scoreEnvelope Φ a b θ ε k =
      (planMax (sinkhornPlan (paramCost Φ θ) a b ε) /
        (ε * planMin (sinkhornPlan (paramCost Φ θ) a b ε))) * frobNorm (cleanedFeature Φ k) :=
  by rfl
/-- Entrywise oscillation range `max_{i,j} s_k(i,j) - min_{i,j} s_k(i,j)` of the `k`-th score. -/
noncomputable def scoreRange (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) (k : Fin F) : ℝ :=
  matMax (perSampleScore Φ a b θ ε k) - matMin (perSampleScore Φ a b θ ε k)
theorem scoreRange_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ)
    (k : Fin F) : scoreRange Φ a b θ ε k =
      matMax (perSampleScore Φ a b θ ε k) - matMin (perSampleScore Φ a b θ ε k) := by rfl
/-- Pointwise absolute-value envelope bound on the per-sample score. -/
theorem abs_perSampleScore_le (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) (k : Fin F) (i j : Fin K) :
    |perSampleScore Φ a b θ ε k i j| ≤ scoreEnvelope Φ a b θ ε k := by
  have := hab.neZero_K; let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  let g := planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k))
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hp := sinkhornPlan_pos (paramCost Φ θ) hab hε i j
  have hg_e : |g (i, j)| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le g (i, j)
  have hg_n : ‖g‖ ≤ (planMax π_θ / ε) * frobNorm (cleanedFeature Φ k) := by
    have h := (norm_planSensitivityOfPlanCLM_sandwich hε
      (sinkhornPlan_pos (paramCost Φ θ) hab hε) (vecEquiv K (Φ k))).2
    simpa [g, π_θ, planSensitivityCLM_def, cleanedFeature_def, frobNorm_def] using h
  rw [perSampleScore_eq_neg_div Φ hab hε θ k i j, abs_div, abs_neg, abs_of_pos hp,
    scoreEnvelope_def]
  calc |g (i, j)| / π_θ i j ≤ |g (i, j)| / planMin π_θ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hmin (matMin_le π_θ i j)
    _ ≤ ‖g‖ / planMin π_θ := div_le_div_of_nonneg_right hg_e hmin.le
    _ ≤ ((planMax π_θ / ε) * frobNorm (cleanedFeature Φ k)) / planMin π_θ :=
        div_le_div_of_nonneg_right hg_n hmin.le
    _ = (planMax π_θ / (ε * planMin π_θ)) * frobNorm (cleanedFeature Φ k) := by ring
theorem scoreEnvelope_le (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) (k : Fin F) :
    scoreEnvelope Φ a b θ ε k ≤
      (planMax (sinkhornPlan (paramCost Φ θ) a b ε) /
        (ε * planMin (sinkhornPlan (paramCost Φ θ) a b ε))) * frobNorm (Φ k) := by
  have := hab.neZero_K; let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hmax : 0 < planMax π_θ := lt_of_lt_of_le hmin
    ((matMin_le π_θ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans (le_matMax π_θ ⟨0, hab.pos_K⟩ ⟨0,
      hab.pos_K⟩))
  rw [scoreEnvelope_def, cleanedFeature_def]
  exact mul_le_mul_of_nonneg_left (frobNorm_tangentProj_le (Φ k))
    (div_pos hmax (mul_pos hε hmin)).le
theorem scoreRange_le_two_mul_scoreEnvelope (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) :
    scoreRange Φ a b θ ε k ≤ 2 * scoreEnvelope Φ a b θ ε k := by
  have := hab.neZero_K
  have hmax : matMax (perSampleScore Φ a b θ ε k) ≤ scoreEnvelope Φ a b θ ε k :=
    matMax_le_iff.mpr fun i j ↦ (abs_le.mp (abs_perSampleScore_le Φ hab hε θ k i j)).2
  have hmin : -scoreEnvelope Φ a b θ ε k ≤ matMin (perSampleScore Φ a b θ ε k) :=
    le_matMin_iff.mpr fun i j ↦ (abs_le.mp (abs_perSampleScore_le Φ hab hε θ k i j)).1
  rw [scoreRange_def]; linarith
/-- Schur-complement gauge-corrected residual representation of the vectorized per-sample score. -/
theorem perSampleScore_eq_schurComplement (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (k : Fin F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    let g_k := planSensitivityCLM a b (paramCost Φ θ) ε (vecEquiv K (Φ k))
    invPlanDiagCLM π_θ g_k = (1 / ε) • (vecEquiv K (Φ k) -
        (reducedConstraintMat K)ᵀ.toEuclideanLin ((schurGramMat π_θ)⁻¹.toEuclideanLin
          ((reducedConstraintMat K).toEuclideanLin (planDiagCLM π_θ (vecEquiv K (Φ k)))))) ∧
      vecEquiv K (perSampleScore Φ a b θ ε k) = -invPlanDiagCLM π_θ g_k := by
  have := hab.neZero_K; intro π_θ g_k
  have hπ := sinkhornPlan_pos (paramCost Φ θ) hab hε
  constructor
  · have hg : g_k = schurComplementCLM π_θ ε (vecEquiv K (Φ k)) := by
      dsimp [g_k]; rw [planSensitivityCLM_def, planSensitivityOfPlanCLM_eq_schurComplement hε hπ]
    rw [hg, schurComplementCLM_def]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanCLM_apply]
    rw [map_smul, map_sub, invPlanDiagCLM_planDiagCLM hπ, invPlanDiagCLM_planDiagCLM hπ]
  · ext ⟨i, j⟩; rw [vecEquiv_apply, PiLp.neg_apply, invPlanDiagCLM_apply]
    dsimp only; rw [perSampleScore_eq_neg_div Φ hab hε θ k i j]; dsimp [g_k, π_θ]; ring

end Papers.arxiv_2608_13201
