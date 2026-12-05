module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.LyapunovConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Shared `(2, 1, 1)` Model Geometry and Trajectory Builder

Reusable `(d, m, n) = (2, 1, 1)` constraint geometry, hyperparameter constructors, exact-oracle
and zero-residual stabilization helpers, and recursive trajectory builder `mkAutoRun` (with
non-`@[expose]` projection equations) used by `Papers/arxiv_2603_10230/Counterexamples.lean` and
`Papers/arxiv_2603_10230/NonVacuity.lean`.

## Main declarations

- `Papers.arxiv_2603_10230.modelC`, `modelH`, `hasGramBounds_model`, `ker_model_iff`,
  `kerProjector_model_apply`, `unscaledNormalDir_model_apply`
- `Papers.arxiv_2603_10230.modelDomX`, `isOpen_modelDomX`, `convex_modelDomX`,
  `modelNu`, `modelPf`, `mkModelInputWithShift`, `mkModelInput`,
  `mkModelInput_lyapunov_and_prob`
- `Papers.arxiv_2603_10230.autoStep`, `autoTrajectory`, `botThenTopFiltration`,
  `constTopFiltration`, `mkAutoRun`, and projection lemmas `mkAutoRun_*`
- `Papers.arxiv_2603_10230.isZerothOrderOracle_of_exact`, `isFirstOrderOracle_of_exact`,
  `predAt_le_predThreshAt_of_vartheta_zero`, `meritStabilizes_of_vartheta_zero`,
  `tangentialStep_model_coords`, `norm_slackDiagInv_fin1_eq`

## Source correspondence

Supports the formal counterexamples in `Papers/arxiv_2603_10230/Counterexamples.lean` and the
non-vacuity witnesses in `Papers/arxiv_2603_10230/NonVacuity.lean` (documented in
`Papers/arxiv_2603_10230/README.md`) for `arXiv:2603.10230v1` (`sec4.tex`,
`sec4_fundamental_lemmas.tex`, `sec4_global_convergence.tex`).
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Shared `(2, 1, 1)` Constraint Geometry and Normal/Null-Space Operators -/

private noncomputable def modelCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ EuclideanSpace.proj (0 : Fin 2))

private noncomputable def modelHLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ -(EuclideanSpace.proj (1 : Fin 2)))

/-- Linear equality constraint `c(x) = (x₀)` on `ℝ²`. -/
noncomputable def modelC (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x 0)

/-- Linear inequality constraint `h(x) = (-x₁)` on `ℝ²`. -/
noncomputable def modelH (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ -x 1)

@[simp] theorem modelC_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    modelC x i = x 0 := by rfl

@[simp] theorem modelH_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    modelH x i = -x 1 := by rfl

private lemma modelC_eq_clm : modelC = ⇑modelCLM := by ext x i; rfl
private lemma modelH_eq_clm : modelH = ⇑modelHLM := by ext x i; rfl

theorem contDiff_modelC : ContDiff ℝ 1 modelC := by rw [modelC_eq_clm]; exact modelCLM.contDiff
theorem contDiff_modelH : ContDiff ℝ 1 modelH := by rw [modelH_eq_clm]; exact modelHLM.contDiff

private lemma fderiv_modelC (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ modelC x = modelCLM := by
  rw [modelC_eq_clm]; exact modelCLM.fderiv
private lemma fderiv_modelH (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ modelH x = modelHLM := by
  rw [modelH_eq_clm]; exact modelHLM.fderiv

theorem jacobianMatrix_modelC_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) (j : Fin 2) :
    jacobianMatrix modelC x i j = if j = 0 then 1 else 0 := by
  rw [jacobianMatrix_apply, fderiv_modelC]
  change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = if j = 0 then 1 else 0
  fin_cases j <;> simp

theorem jacobianMatrix_modelH_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) (j : Fin 2) :
    jacobianMatrix modelH x i j = if j = 1 then -1 else 0 := by
  rw [jacobianMatrix_apply, fderiv_modelH]
  change -((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1) =
    if j = 1 then -1 else 0
  fin_cases j <;> simp

theorem jacobianMatrix_modelC_sub (y z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix modelC y - jacobianMatrix modelC z = 0 := by
  ext i j; simp [jacobianMatrix_modelC_apply]

theorem jacobianMatrix_modelH_sub (y z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix modelH y - jacobianMatrix modelH z = 0 := by
  ext i j; simp [jacobianMatrix_modelH_apply]

theorem toEuclideanLin_jacobianMatrix_modelC_apply (x dx : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix modelC x).toEuclideanLin dx = WithLp.toLp 2 ![dx 0] := by
  rw [toEuclideanLin_jacobianMatrix_apply, fderiv_modelC]; ext i; fin_cases i; rfl

theorem gradient_modelC_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ modelC y 0) x = WithLp.toLp 2 ![1, 0] := by
  apply ext_inner_right ℝ; intro v
  have hclm : (fun y ↦ modelC y 0) =
      ⇑(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by ext y; rfl
  rw [gradient, InnerProductSpace.toDual_symm_apply, hclm, ContinuousLinearMap.fderiv]
  change v 0 = ⟪WithLp.toLp 2 ![1, 0], v⟫_ℝ; simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem gradient_modelH_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ modelH y 0) x = WithLp.toLp 2 ![0, -1] := by
  apply ext_inner_right ℝ; intro v
  have hclm : (fun y ↦ modelH y 0) =
      ⇑(-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by ext y; rfl
  rw [gradient, InnerProductSpace.toDual_symm_apply, hclm, ContinuousLinearMap.fderiv]
  change -v 1 = ⟪WithLp.toLp 2 ![0, -1], v⟫_ℝ; simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem hasGramBounds_model (x : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 1)) {κ₂ : ℝ} (hκ₂ : 1 + (s 0) ^ 2 ≤ κ₂) :
    Optimization.HasGramBounds (augmentedJacobian modelC modelH x s) 1 κ₂ := by
  have hκ₂_pos : 0 < κ₂ := lt_of_lt_of_le (by positivity) hκ₂
  rw [Optimization.hasGramBounds_iff]; refine ⟨zero_lt_one, hκ₂_pos, fun u ↦ ?_⟩
  let A := augmentedJacobian modelC modelH x s
  have hquad : u ⬝ᵥ ((A * Aᵀ) *ᵥ u) = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hAt0 : (Aᵀ *ᵥ u) (Sum.inl 0) = u (Sum.inl 0) := by
    simp [A, augmentedJacobian_def, Matrix.mulVec, dotProduct, jacobianMatrix_modelC_apply,
      jacobianMatrix_modelH_apply]
  have hAt1 : (Aᵀ *ᵥ u) (Sum.inl 1) = -u (Sum.inr 0) := by
    simp [A, augmentedJacobian_def, Matrix.mulVec, dotProduct, jacobianMatrix_modelC_apply,
      jacobianMatrix_modelH_apply]
  have hAt2 : (Aᵀ *ᵥ u) (Sum.inr 0) = s 0 * u (Sum.inr 0) := by
    simp [A, augmentedJacobian_def, Matrix.mulVec, dotProduct, slackDiag_def]
  have hu_dot : u ⬝ᵥ u = u (Sum.inl 0) ^ 2 + u (Sum.inr 0) ^ 2 := by simp [dotProduct, sq]
  have hAt_dot : (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) =
      u (Sum.inl 0) ^ 2 + (1 + (s 0) ^ 2) * u (Sum.inr 0) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hAt0, hAt1, hAt2]; ring
  change 1 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((A * Aᵀ) *ᵥ u) ∧ u ⬝ᵥ ((A * Aᵀ) *ᵥ u) ≤ κ₂ * (u ⬝ᵥ u)
  rw [hquad, hu_dot, hAt_dot]
  exact ⟨by nlinarith [sq_nonneg (s 0 * u (Sum.inr 0))],
    by nlinarith [sq_nonneg (u (Sum.inl 0)), sq_nonneg (u (Sum.inr 0))]⟩

theorem ker_model_iff (x : EuclideanSpace ℝ (Fin 2)) (s : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    v ∈ LinearMap.ker (augmentedJacobian modelC modelH x s).toEuclideanLin ↔
      v (Sum.inl 0) = 0 ∧ v (Sum.inl 1) = s 0 * v (Sum.inr 0) := by
  rw [LinearMap.mem_ker]; conv_lhs => rw [← vcat_vfst_vsnd v, toEuclideanLin_augmentedJacobian_vcat]
  have hG : (jacobianMatrix modelC x).toEuclideanLin (vfst v) 0 = v (Sum.inl 0) := by
    rw [toEuclideanLin_jacobianMatrix_apply, fderiv_modelC]; exact vfst_apply v 0
  have hJ : (jacobianMatrix modelH x).toEuclideanLin (vfst v) 0 = -v (Sum.inl 1) := by
    rw [toEuclideanLin_jacobianMatrix_apply, fderiv_modelH]
    exact congrArg Neg.neg (vfst_apply v 1)
  constructor
  · intro h0
    have h1 := congrArg (fun u ↦ u (Sum.inl 0)) h0; have h2 := congrArg (fun u ↦ u (Sum.inr 0)) h0
    simp only [vcat_inl, vcat_inr, PiLp.add_apply, toEuclideanLin_slackDiag_apply, vsnd_apply,
      PiLp.zero_apply, hG, hJ] at h1 h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨hv0, hv1⟩; ext k; cases k with
    | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0; rw [vcat_inl, hG]; exact hv0
    | inr j =>
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [vcat_inr, PiLp.add_apply, hJ, toEuclideanLin_slackDiag_apply, vsnd_apply,
          PiLp.zero_apply]; linarith

theorem kerProjector_model_apply (x : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    let α := (s 0 * w (Sum.inl 1) + w (Sum.inr 0)) / (1 + (s 0) ^ 2)
    (Optimization.kerProjector (augmentedJacobian modelC modelH x s)).toEuclideanLin w =
      vcat (WithLp.toLp 2 ![0, s 0 * α]) (WithLp.toLp 2 ![α]) := by
  intro α; let K := LinearMap.ker (augmentedJacobian modelC modelH x s).toEuclideanLin
  rw [Optimization.toEuclideanLin_kerProjector_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) ?_ fun v hv ↦ ?_
  · rw [ker_model_iff]; simp
  · obtain ⟨hv0, hv1⟩ := (ker_model_iff x s v).mp hv
    have hden : (1 + (s 0) ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial, vcat_inl, vcat_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1]
    dsimp only [α]; field_simp [hden]; ring

theorem unscaledNormalDir_model_apply (x : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 1)) (ϑ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    let v := unscaledNormalDir (augmentedJacobian modelC modelH x s) ϑ
    v (Sum.inl 0) = -ϑ (Sum.inl 0) ∧
      v (Sum.inl 1) = ϑ (Sum.inr 0) / (1 + (s 0) ^ 2) ∧
      v (Sum.inr 0) = -(s 0 * ϑ (Sum.inr 0)) / (1 + (s 0) ^ 2) := by
  intro v; let A := augmentedJacobian modelC modelH x s; let d : ℝ := 1 + (s 0) ^ 2
  have hd : d ≠ 0 := by dsimp [d]; positivity
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 0 0 (Matrix.diagonal fun _ ↦ d⁻¹)
  have hmul : (A * Aᵀ) * M = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl : i = 0 := Subsingleton.elim i 0 <;> obtain rfl : j = 0 := Subsingleton.elim j 0
    all_goals first
      | (simp [A, M, augmentedJacobian_def, Matrix.mul_apply, Fintype.sum_sum_type,
          jacobianMatrix_modelC_apply, jacobianMatrix_modelH_apply, slackDiag_def]; done)
      | (simp [A, M, augmentedJacobian_def, Matrix.mul_apply, Fintype.sum_sum_type,
          jacobianMatrix_modelC_apply, jacobianMatrix_modelH_apply, slackDiag_def]
         dsimp [d]; field_simp [hd])
  have hv_eq : v = -((Aᵀ * M).toEuclideanLin ϑ) := by
    dsimp [v, A]; rw [unscaledNormalDir_def, Matrix.inv_eq_right_inv hmul]
  rw [hv_eq]; refine ⟨?_, ?_, ?_⟩
  · change -(((Aᵀ * M) *ᵥ ϑ.ofLp) (Sum.inl 0)) = -ϑ (Sum.inl 0)
    simp [A, M, augmentedJacobian_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, jacobianMatrix_modelC_apply, jacobianMatrix_modelH_apply]
  · change -(((Aᵀ * M) *ᵥ ϑ.ofLp) (Sum.inl 1)) = ϑ (Sum.inr 0) / (1 + (s 0) ^ 2)
    simp [A, M, d, augmentedJacobian_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, jacobianMatrix_modelC_apply, jacobianMatrix_modelH_apply,
      div_eq_mul_inv, mul_comm]
  · change -(((Aᵀ * M) *ᵥ ϑ.ofLp) (Sum.inr 0)) = -(s 0 * ϑ (Sum.inr 0)) / (1 + (s 0) ^ 2)
    simp [A, M, d, augmentedJacobian_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, slackDiag_def]
    ring

/-- Linear objective `f(x) = x₁` on `ℝ²`. -/
noncomputable def modelF1b (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1
theorem modelF1b_apply (x : EuclideanSpace ℝ (Fin 2)) : modelF1b x = x 1 := by rfl
private lemma modelF1b_eq_proj :
    modelF1b = ⇑(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  ext x; rfl
theorem contDiff_modelF1b : ContDiff ℝ 1 modelF1b := by
  rw [modelF1b_eq_proj]
  exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
theorem gradient_modelF1b (x : EuclideanSpace ℝ (Fin 2)) :
    gradient modelF1b x = WithLp.toLp 2 ![0, 1] := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, modelF1b_eq_proj, ContinuousLinearMap.fderiv]
  change v 1 = ⟪WithLp.toLp 2 ![0, 1], v⟫_ℝ; simp [PiLp.inner_apply, Fin.sum_univ_two]

/-! ### 2. Shared Domain, Hyperparameters, and Lyapunov-Weight Verification -/

/-- Open convex domain `(-1, 2) × (-1, 3)` in `ℝ²`. -/
def modelDomX : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -1 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 3}

@[simp] theorem mem_modelDomX_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ modelDomX ↔ -1 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 3 := by rfl

private lemma modelDomX_eq_inter :
    modelDomX = (EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Ioo (-1 : ℝ) 2 ∩
      (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo (-1 : ℝ) 3 := by
  ext x; change (-1 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 3) ↔
    (-1 < x 0 ∧ x 0 < 2) ∧ (-1 < x 1 ∧ x 1 < 3); tauto

theorem isOpen_modelDomX : IsOpen modelDomX := by
  rw [modelDomX_eq_inter]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

theorem convex_modelDomX : Convex ℝ modelDomX := by
  rw [modelDomX_eq_inter]
  exact ((convex_Ioo (-1 : ℝ) 2).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 3).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

/-- Admissible Lyapunov weight `ν = 513 / 514` for the model constructions. -/
noncomputable def modelNu : ℝ := 513 / 514
theorem modelNu_def : modelNu = 513 / 514 := by rfl

/-- Zeroth-order failure probability `p_f = 1 / (64 * 513²)` for the model constructions. -/
noncomputable def modelPf : ℝ := 1 / (64 * 513 ^ 2)
theorem modelPf_def : modelPf = 1 / (64 * 513 ^ 2) := by rfl

/-- Shared hyperparameter constructor with shifted barrier sequence `(1 / 4) ^ (k + 1 + shift)`. -/
noncomputable def mkModelInputWithShift (shift : ℕ) (pg deltaMax mu0 : ℝ)
    (hpg : 0 < pg ∧ pg ≤ 1 / 3) (hδ : 1 / 4 ≤ deltaMax ∧ deltaMax ≤ 1)
    (hmu0 : 0 < mu0) : TRIPSQPInput :=
  { pg := pg, pf := modelPf, eta := 1 / 2, zeta := 1 / 2, epsS := 1 / 2, kappaFcd := 1 / 2
    deltaMax := deltaMax, rho := 2, gamma := 2, kappaG := 1, kappaF := 1 / 512, mu0 := mu0
    theta := fun k ↦ (1 / 4 : ℝ) ^ (k + 1 + shift)
    hpg := ⟨hpg.1, by linarith [hpg.2]⟩, hpf := by rw [modelPf_def]; norm_num
    heta := by norm_num, hzeta := by norm_num, hepsS := by norm_num, hkappaFcd := by norm_num
    hdeltaMax := by linarith [hδ.1], hrho := by norm_num, hgamma := by norm_num
    hkappaG := by norm_num
    hkappaF := by refine ⟨by norm_num, ?_⟩; rw [max_eq_left hδ.2]; norm_num
    hmu0 := hmu0, htheta_pos := fun _ ↦ by positivity
    htheta_anti := fun _ _ hab ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.add_le_add_right (Nat.add_le_add_right hab 1) shift)
    htheta_tendsto := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      ((tendsto_add_atTop_nat shift).comp (tendsto_add_atTop_nat 1)) }

/-- Shared hyperparameter constructor with barrier sequence `(1 / 4) ^ (k + 1)`. -/
noncomputable def mkModelInput (pg deltaMax mu0 : ℝ)
    (hpg : 0 < pg ∧ pg ≤ 1 / 3) (hδ : 1 / 4 ≤ deltaMax ∧ deltaMax ≤ 1)
    (hmu0 : 0 < mu0) : TRIPSQPInput :=
  mkModelInputWithShift 0 pg deltaMax mu0 hpg hδ hmu0

section MkModelInputProjections
variable (shift : ℕ) (pg deltaMax mu0 : ℝ)
  (hpg : 0 < pg ∧ pg ≤ 1 / 3) (hδ : 1 / 4 ≤ deltaMax ∧ deltaMax ≤ 1) (hmu0 : 0 < mu0)

@[simp] theorem mkModelInputWithShift_pg :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).pg = pg := by rfl
@[simp] theorem mkModelInputWithShift_eta :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).eta = 1 / 2 := by rfl
@[simp] theorem mkModelInputWithShift_zeta :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).zeta = 1 / 2 := by rfl
@[simp] theorem mkModelInputWithShift_epsS :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).epsS = 1 / 2 := by rfl
@[simp] theorem mkModelInputWithShift_kappaFcd :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).kappaFcd = 1 / 2 := by rfl
@[simp] theorem mkModelInputWithShift_deltaMax :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).deltaMax = deltaMax := by rfl
@[simp] theorem mkModelInputWithShift_rho :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).rho = 2 := by rfl
@[simp] theorem mkModelInputWithShift_gamma :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).gamma = 2 := by rfl
@[simp] theorem mkModelInputWithShift_kappaG :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).kappaG = 1 := by rfl
@[simp] theorem mkModelInputWithShift_mu0 :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).mu0 = mu0 := by rfl
@[simp] theorem mkModelInputWithShift_theta (k : ℕ) :
    (mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0).theta k =
      (1 / 4 : ℝ) ^ (k + 1 + shift) := by rfl
theorem mkModelInput_eq_shift_zero :
    mkModelInput pg deltaMax mu0 hpg hδ hmu0 =
      mkModelInputWithShift 0 pg deltaMax mu0 hpg hδ hmu0 := by rfl
end MkModelInputProjections

theorem mkModelInputWithShift_lyapunov_and_prob (shift : ℕ) {pg deltaMax mu0 : ℝ}
    (hpg : 0 < pg ∧ pg ≤ 1 / 3) (hδ : 1 / 4 ≤ deltaMax ∧ deltaMax ≤ 1) (hmu0 : 0 < mu0) :
    let inp := mkModelInputWithShift shift pg deltaMax mu0 hpg hδ hmu0
    IsLyapunovWeight inp modelNu ∧
      inp.pf ≤ ((1 - modelNu) ^ 2 / (16 * modelNu ^ 2)) * (1 - 1 / inp.gamma) ^ 2 ∧
      inp.pg + inp.pf < 1 / 2 := by
  intro inp
  have hdiv : 1 / 2 ≤ (1 / 2 : ℝ) / deltaMax := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hδ.1]) hδ.2
    simpa using this
  have hmin : 1 / 2 ≤ min (1 : ℝ) ((1 / 2) / deltaMax) := le_min (by norm_num) hdiv
  refine ⟨?_, ?_, ?_⟩
  · rw [isLyapunovWeight_def]; dsimp only [inp, mkModelInputWithShift, modelNu]
    refine ⟨by norm_num, by norm_num, max_le (by norm_num) ?_⟩
    have hfrac : 4 * (2 : ℝ) ^ 2 / ((1 / 2) * (1 / 2) ^ 3 * min 1 ((1 / 2) / deltaMax)) ≤
        4 * 2 ^ 2 / ((1 / 2) * (1 / 2) ^ 3 * (1 / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hmin (by norm_num))
    linarith [show (4 * (2 : ℝ) ^ 2 / ((1 / 2) * (1 / 2) ^ 3 * (1 / 2))) = 512 by norm_num,
      show (513 / 514 : ℝ) / (1 - 513 / 514) = 513 by norm_num]
  · dsimp only [inp, mkModelInputWithShift, modelPf, modelNu]; norm_num
  · dsimp only [inp, mkModelInputWithShift, modelPf]
    linarith [hpg.2, show (1 : ℝ) / (64 * 513 ^ 2) < 1 / 12 by norm_num]

theorem mkModelInput_lyapunov_and_prob {pg deltaMax mu0 : ℝ}
    (hpg : 0 < pg ∧ pg ≤ 1 / 3) (hδ : 1 / 4 ≤ deltaMax ∧ deltaMax ≤ 1) (hmu0 : 0 < mu0) :
    let inp := mkModelInput pg deltaMax mu0 hpg hδ hmu0
    IsLyapunovWeight inp modelNu ∧
      inp.pf ≤ ((1 - modelNu) ^ 2 / (16 * modelNu ^ 2)) * (1 - 1 / inp.gamma) ^ 2 ∧
      inp.pg + inp.pf < 1 / 2 :=
  mkModelInputWithShift_lyapunov_and_prob 0 hpg hδ hmu0

/-! ### 3. Recursive Trajectory Constructor `mkAutoRun` and Projection Equations -/

/-- One state update step with exact `f`, `barH = 0`, and `subspaceCauchyStep`. -/
noncomputable def autoStep {d m n : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (inp : TRIPSQPInput)
    (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (k : ℕ)
    (prev : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ :=
  let xk := prev.1; let sk := prev.2.1; let δk := prev.2.2.1
  let εk := prev.2.2.2.1; let μprev := prev.2.2.2.2
  let barGk := gOracle k ω xk; let Ak := augmentedJacobian c h xk sk
  let barWk : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ := augmentedHessian 0 (inp.theta k)
  let ϑk := constraintResidual c h xk sk
  let barQk := estStationarity c h barGk (inp.theta k) xk sk
  let wk := rescaledNormalStep inp.zeta inp.epsS δk Ak ϑk
  let tk := subspaceCauchyStep inp.epsS δk Ak (estPsi barGk (inp.theta k)) barWk wk
  let dk := wk + tk; let acck := acc1Holds inp.eta δk barQk barWk
  let xCand := xk + vfst dk; let sCand := sk + (slackDiag sk).toEuclideanLin (vsnd dk)
  let xTr := by classical exact if acck then xCand else xk
  let predFn := fun μ ↦ predReduction c h barGk 0 (inp.theta k) μ xk sk dk
  let threshk := predThreshold inp.kappaFcd inp.epsS δk barQk barWk
  let μcur := by
    classical exact if acck then whileUpdateMu inp.rho μprev predFn threshk else μprev
  let predk := predFn μcur
  let aredk := aredReduction c h (f xk) (f xTr) μcur (inp.theta k) xk xCand sk sCand
  by
    classical
    exact if acck ∧ inp.eta ≤ aredk / predk then
      (xCand, sCand, min (inp.gamma * δk) inp.deltaMax,
        (if εk ≤ -predk then inp.gamma * εk else εk / inp.gamma), μcur)
    else (xk, sk, δk / inp.gamma, εk / inp.gamma, μcur)

/-- Recursive trajectory `(x_k, s_k, Δ_k, ε̄_k, μ̄_{k-1})` produced by `autoStep`. -/
noncomputable def autoTrajectory {d m n : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (inp : TRIPSQPInput) (x0 : EuclideanSpace ℝ (Fin d)) (s0 : EuclideanSpace ℝ (Fin n))
    (delta0 barEps0 : ℝ)
    (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ
  | 0 => (x0, s0, delta0, barEps0, inp.mu0)
  | k + 1 =>
      autoStep f c h inp gOracle ω k (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k)

section AutoTrajectoryAux
variable {d m n : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
  (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (inp : TRIPSQPInput)
  (x0 : EuclideanSpace ℝ (Fin d)) (s0 : EuclideanSpace ℝ (Fin n)) (delta0 barEps0 : ℝ)
  (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

@[simp] theorem autoTrajectory_zero (ω : Ω) :
    autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω 0 =
      (x0, s0, delta0, barEps0, inp.mu0) := by rfl
@[simp] theorem autoTrajectory_succ (ω : Ω) (k : ℕ) :
    autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω (k + 1) =
      autoStep f c h inp gOracle ω k
        (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k) := by rfl
end AutoTrajectoryAux

/-- Filtration with `ℱ_prev 0 = ⊥` and `ℱ_prev (k + 1) = mΩ`. -/
def botThenTopFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] : Filtration ℕ mΩ where
  seq | 0 => ⊥ | _ + 1 => mΩ
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j with | zero => cases hij | succ _ => rfl
  le' i := by cases i with | zero => exact bot_le | succ _ => exact le_rfl

@[simp] theorem botThenTopFiltration_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] :
    (botThenTopFiltration (Ω := Ω)) 0 = ⊥ := by rfl
@[simp] theorem botThenTopFiltration_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] (k : ℕ) :
    (botThenTopFiltration (Ω := Ω)) (k + 1) = mΩ := by rfl

/-- Constant top filtration `ℱ_half k = mΩ`. -/
def constTopFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] : Filtration ℕ mΩ where
  seq _ := mΩ
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

@[simp] theorem constTopFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (k : ℕ) :
    (constTopFiltration (Ω := Ω)) k = mΩ := by rfl

theorem stronglyMeasurable_of_discrete_euclidean {Ω ι : Type*} [Finite ι]
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (u : Ω → EuclideanSpace ℝ ι) : StronglyMeasurable[mΩ] u := by
  cases nonempty_fintype ι
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_stronglyMeasurable
    (Measurable.of_eval fun _ ↦ Measurable.of_discrete).stronglyMeasurable

section AutoStepAux
variable {d m n : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
  (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (inp : TRIPSQPInput)
  (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

private lemma autoStep_delta_pos (ω : Ω) (k : ℕ)
    (prev : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
    (hδ : 0 < prev.2.2.1) : 0 < (autoStep f c h inp gOracle ω k prev).2.2.1 := by
  have hγ : 0 < inp.gamma := zero_lt_one.trans inp.hgamma
  dsimp only [autoStep]
  by_cases hacc : acc1Holds inp.eta prev.2.2.1
      (estStationarity c h (gOracle k ω prev.1) (inp.theta k) prev.1 prev.2.1)
      (augmentedHessian 0 (inp.theta k))
  · classical simp only [hacc, true_and, ↓reduceIte]
    split_ifs <;> first | exact lt_min (mul_pos hγ hδ) inp.hdeltaMax | exact div_pos hδ hγ
  · classical simp only [hacc, false_and, ↓reduceIte]; exact div_pos hδ hγ

private lemma autoStep_mu_eq (ω : Ω) (k : ℕ)
    (prev : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    (autoStep f c h inp gOracle ω k prev).2.2.2.2 =
      let Ak := augmentedJacobian c h prev.1 prev.2.1
      let barWk : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ := augmentedHessian 0 (inp.theta k)
      let barQk := estStationarity c h (gOracle k ω prev.1) (inp.theta k) prev.1 prev.2.1
      let wk := rescaledNormalStep inp.zeta inp.epsS prev.2.2.1 Ak
        (constraintResidual c h prev.1 prev.2.1)
      let tk := subspaceCauchyStep inp.epsS prev.2.2.1 Ak
        (estPsi (gOracle k ω prev.1) (inp.theta k)) barWk wk
      by
        classical
        exact (if acc1Holds inp.eta prev.2.2.1 barQk barWk then
          whileUpdateMu inp.rho prev.2.2.2.2
            (fun μ ↦ predReduction c h (gOracle k ω prev.1) 0 (inp.theta k) μ prev.1 prev.2.1
              (wk + tk))
            (predThreshold inp.kappaFcd inp.epsS prev.2.2.1 barQk barWk)
        else prev.2.2.2.2) := by
  dsimp only [autoStep]
  by_cases h1 : acc1Holds inp.eta prev.2.2.1
      (estStationarity c h (gOracle k ω prev.1) (inp.theta k) prev.1 prev.2.1)
      (augmentedHessian 0 (inp.theta k))
  · classical simp only [h1, true_and, ↓reduceIte]; split_ifs <;> rfl
  · classical simp only [h1, false_and, ↓reduceIte]

end AutoStepAux

private lemma evolveMuAux_snd (ρ mu0 : ℝ) (active : ℕ → Prop)
    (predAt : ℕ → ℝ → ℝ) (thresh : ℕ → ℝ) (k : ℕ) :
    (evolveMuAux ρ mu0 active predAt thresh k).2 =
      by
        classical
        exact (if active k then
          whileUpdateMu ρ (evolveMuAux ρ mu0 active predAt thresh k).1 (predAt k) (thresh k)
        else (evolveMuAux ρ mu0 active predAt thresh k).1) := by
  cases k with
  | zero => rw [evolveMuAux_zero]
  | succ k' => rw [evolveMuAux_succ]

/-- Construct a `TRIPSQPRun` on a discrete measurable space `Ω` from `(f, c, h, inp)`, initial
point `(x0, s0, delta0, barEps0)`, and first-order oracle `gOracle`, using exact zeroth-order
evaluations, `barH = 0`, `ℱ_prev = botThenTopFiltration`, and `ℱ_half = constTopFiltration`. -/
noncomputable def mkAutoRun {d m n : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (inp : TRIPSQPInput) (x0 : EuclideanSpace ℝ (Fin d)) (s0 : EuclideanSpace ℝ (Fin n))
    (delta0 barEps0 : ℝ) (hdelta0 : 0 < delta0 ∧ delta0 ≤ inp.deltaMax) (hbarEps0 : 0 < barEps0)
    (hs0 : IsStrictlyPositiveSlack s0)
    (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    TRIPSQPRun d m n Ω :=
  let traj := fun k ω ↦ autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k
  let xSeq := fun k ω ↦ (traj k ω).1; let sSeq := fun k ω ↦ (traj k ω).2.1
  let δSeq := fun k ω ↦ (traj k ω).2.2.1; let εSeq := fun k ω ↦ (traj k ω).2.2.2.1
  let gSeq := fun k ω ↦ gOracle k ω (xSeq k ω)
  let tSeq := fun k ω ↦ subspaceCauchyStep inp.epsS (δSeq k ω)
    (augmentedJacobian c h (xSeq k ω) (sSeq k ω)) (estPsi (gSeq k ω) (inp.theta k))
    (augmentedHessian 0 (inp.theta k))
    (rescaledNormalStep inp.zeta inp.epsS (δSeq k ω)
      (augmentedJacobian c h (xSeq k ω) (sSeq k ω)) (constraintResidual c h (xSeq k ω) (sSeq k ω)))
  let xTrSeq := fun k ω ↦ by
    classical
    exact (if acc1Holds inp.eta (δSeq k ω)
        (estStationarity c h (gSeq k ω) (inp.theta k) (xSeq k ω) (sSeq k ω))
        (augmentedHessian 0 (inp.theta k)) then
      xSeq k ω + vfst (rescaledNormalStep inp.zeta inp.epsS (δSeq k ω)
        (augmentedJacobian c h (xSeq k ω) (sSeq k ω))
        (constraintResidual c h (xSeq k ω) (sSeq k ω)) + tSeq k ω)
    else xSeq k ω)
  have hδ_pos : ∀ k ω, 0 < δSeq k ω := fun k ω ↦ by
    induction k with
    | zero => exact hdelta0.1
    | succ k ih => exact autoStep_delta_pos f c h inp gOracle ω k (traj k ω) ih
  let activeFn := fun ω j ↦ acc1Holds inp.eta (δSeq j ω)
    (estStationarity c h (gSeq j ω) (inp.theta j) (xSeq j ω) (sSeq j ω))
    (augmentedHessian 0 (inp.theta j))
  let predSeqFn := fun ω j μ ↦ predReduction c h (gSeq j ω) 0 (inp.theta j) μ (xSeq j ω) (sSeq j ω)
    (rescaledNormalStep inp.zeta inp.epsS (δSeq j ω)
      (augmentedJacobian c h (xSeq j ω) (sSeq j ω))
      (constraintResidual c h (xSeq j ω) (sSeq j ω)) + tSeq j ω)
  let threshSeqFn := fun ω j ↦ predThreshold inp.kappaFcd inp.epsS (δSeq j ω)
    (estStationarity c h (gSeq j ω) (inp.theta j) (xSeq j ω) (sSeq j ω))
    (augmentedHessian 0 (inp.theta j))
  have hμ_eq : ∀ k ω, (traj k ω).2.2.2.2 =
      (evolveMuAux inp.rho inp.mu0 (activeFn ω) (predSeqFn ω) (threshSeqFn ω) k).1 := by
    intro k ω; induction k with
    | zero => rw [evolveMuAux_zero]; rfl
    | succ k ih =>
        dsimp only [traj, autoTrajectory]
        rw [autoStep_mu_eq, evolveMuAux_succ]; dsimp only; rw [evolveMuAux_snd, ← ih]
  { f := f, c := c, h := h, inp := inp
    ℱ_prev := botThenTopFiltration, ℱ_half := constTopFiltration
    h_filt_half := fun k ↦ botThenTopFiltration.le k, h_filt_next := fun _ ↦ le_rfl
    x := xSeq, s := sSeq, delta := δSeq, barEps := εSeq, barG := gSeq
    barH := fun _ _ ↦ 0, tangentialStep := tSeq
    barF := fun k ω ↦ f (xSeq k ω), barFs := fun k ω ↦ f (xTrSeq k ω)
    hx0_meas := stronglyMeasurable_const, hs0_meas := stronglyMeasurable_const
    hdelta0_meas := measurable_const, hbarEps0_meas := measurable_const
    hdelta0_bounds := fun _ ↦ hdelta0, hbarEps0_pos := fun _ ↦ hbarEps0, hs0_pos := fun _ ↦ hs0
    hbarG_meas := fun k ↦ stronglyMeasurable_of_discrete_euclidean (gSeq k)
    hbarH_meas := fun _ _ _ ↦ measurable_const, hbarH_symm := fun _ _ ↦ Matrix.isSymm_zero
    htang_meas := fun k ↦ stronglyMeasurable_of_discrete_euclidean (tSeq k)
    hbarF_meas := fun _ ↦ by rw [botThenTopFiltration_succ]; exact Measurable.of_discrete
    hbarFs_meas := fun _ ↦ by rw [botThenTopFiltration_succ]; exact Measurable.of_discrete
    htang_valid := fun k ω _ ↦ by
      refine isTangentialStep_subspaceCauchyStep (δSeq k ω) inp.hkappaFcd.2 _ _ _ ?_
      rw [rescaledNormalStep_def]
      let v := unscaledNormalDir (augmentedJacobian c h (xSeq k ω) (sSeq k ω))
        (constraintResidual c h (xSeq k ω) (sSeq k ω))
      have hsc := normalStepScale_pos_and_le_one inp.hzeta.1 inp.hepsS.1 (hδ_pos k ω) v
      have hvs : vsnd (normalStepScale inp.zeta inp.epsS (δSeq k ω) v • v) =
          normalStepScale inp.zeta inp.epsS (δSeq k ω) v • vsnd v := by ext j; simp [vsnd_apply]
      rw [hvs, norm_smul, Real.norm_of_nonneg hsc.1.le]
      exact ((normalStepScale_mul_norm_le inp.hzeta.1.le inp.hepsS.1.le (hδ_pos k ω).le v).2).trans
        (mul_le_of_le_one_left inp.hepsS.1.le inp.hzeta.2.le)
    h_step := fun k ω ↦ by
      have hμ_cur :
          (by classical exact (if activeFn ω k then
              whileUpdateMu inp.rho (traj k ω).2.2.2.2 (predSeqFn ω k) (threshSeqFn ω k)
            else (traj k ω).2.2.2.2)) =
          (evolveMuAux inp.rho inp.mu0 (activeFn ω) (predSeqFn ω) (threshSeqFn ω) k).2 := by
        rw [evolveMuAux_snd, ← hμ_eq k ω]
      dsimp only [activeFn, predSeqFn, threshSeqFn] at hμ_cur
      dsimp only [xSeq, sSeq, δSeq, εSeq, xTrSeq, gSeq, tSeq, traj,
        autoTrajectory, autoStep] at hμ_cur ⊢
      rw [← hμ_cur]
      by_cases h1 : activeFn ω k
      · dsimp only [activeFn, xSeq, sSeq, δSeq, gSeq, traj, autoTrajectory] at h1
        classical simp only [h1, ↓reduceIte, true_and]; split_ifs <;> simp
      · dsimp only [activeFn, xSeq, sSeq, δSeq, gSeq, traj, autoTrajectory] at h1
        classical simp only [h1, ↓reduceIte, false_and]; simp }

section MkAutoRunProjections

variable {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
  (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
  (inp : TRIPSQPInput) (x0 : EuclideanSpace ℝ (Fin d)) (s0 : EuclideanSpace ℝ (Fin n))
  (delta0 barEps0 : ℝ) (hdelta0 : 0 < delta0 ∧ delta0 ≤ inp.deltaMax)
  (hbarEps0 : 0 < barEps0) (hs0 : IsStrictlyPositiveSlack s0)
  (gOracle : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

theorem mkAutoRun_f :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).f = f := by rfl
theorem mkAutoRun_c :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).c = c := by rfl
theorem mkAutoRun_h :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).h = h := by rfl
theorem mkAutoRun_inp :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).inp = inp := by rfl
theorem mkAutoRun_ℱ_prev :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).ℱ_prev =
      botThenTopFiltration := by rfl
theorem mkAutoRun_ℱ_half :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).ℱ_half =
      constTopFiltration := by rfl
theorem mkAutoRun_x_eq (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).x k ω =
      (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k).1 := by rfl
theorem mkAutoRun_s_eq (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).s k ω =
      (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k).2.1 := by rfl
theorem mkAutoRun_delta_eq (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).delta k ω =
      (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k).2.2.1 := by rfl
theorem mkAutoRun_barEps_eq (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barEps k ω =
      (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k).2.2.2.1 := by rfl
theorem mkAutoRun_x_zero (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).x 0 ω = x0 := by rfl
theorem mkAutoRun_s_zero (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).s 0 ω = s0 := by rfl
theorem mkAutoRun_delta_zero (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).delta 0 ω =
      delta0 := by rfl
theorem mkAutoRun_barEps_zero (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barEps 0 ω =
      barEps0 := by rfl
theorem mkAutoRun_barG (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barG k ω =
      gOracle k ω
        ((mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).x k ω) := by rfl
theorem mkAutoRun_barH (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barH k ω = 0 := by rfl
theorem mkAutoRun_barF (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barF k ω =
      f ((mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).x k ω) := by rfl

theorem mkAutoRun_barFs (k : ℕ) (ω : Ω) :
    let run := mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle
    run.barFs k ω = run.f (run.xTrial k ω) := by
  intro run; rw [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def]
  have hacc_eq : run.acc1At k ω ↔ acc1Holds inp.eta ((autoTrajectory f c h inp x0 s0 delta0
      barEps0 gOracle ω k).2.2.1) (estStationarity c h (gOracle k ω (run.x k ω)) (inp.theta k)
      (run.x k ω) (run.s k ω)) (augmentedHessian 0 (inp.theta k)) := by
    rw [TRIPSQPRun.acc1At_def, TRIPSQPRun.barQ_def, TRIPSQPRun.barW_def]; rfl
  by_cases hacc : run.acc1At k ω
  · have h' := hacc_eq.mp hacc
    simp only [hacc, ↓reduceIte, TRIPSQPRun.dTilde_def, TRIPSQPRun.wStep_def, TRIPSQPRun.A_def,
      TRIPSQPRun.vartheta_def]
    dsimp only [run, mkAutoRun] at h' ⊢; classical simp only [h', ↓reduceIte]
  · have h' : ¬ _ := fun h ↦ hacc (hacc_eq.mpr h)
    simp only [hacc, ↓reduceIte, add_zero]
    dsimp only [run, mkAutoRun] at h' ⊢; classical simp only [h', ↓reduceIte]

theorem mkAutoRun_tangentialStep (k : ℕ) (ω : Ω) :
    let run := mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle
    run.tangentialStep k ω = subspaceCauchyStep inp.epsS (run.delta k ω) (run.A k ω)
      (estPsi (run.barG k ω) (inp.theta k)) (run.barW k ω) (run.wStep k ω) := by
  intro run
  simp only [TRIPSQPRun.wStep_def, TRIPSQPRun.A_def, TRIPSQPRun.barW_def,
    TRIPSQPRun.vartheta_def]; dsimp only [run, mkAutoRun]

theorem mkAutoRun_x_succ (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).x (k + 1) ω =
      (autoStep f c h inp gOracle ω k
        (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k)).1 := by rfl
theorem mkAutoRun_s_succ (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).s (k + 1) ω =
      (autoStep f c h inp gOracle ω k
        (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k)).2.1 := by rfl
theorem mkAutoRun_delta_succ (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).delta (k + 1) ω =
      (autoStep f c h inp gOracle ω k
        (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k)).2.2.1 := by rfl
theorem mkAutoRun_barEps_succ (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barEps (k + 1) ω =
      (autoStep f c h inp gOracle ω k
        (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω k)).2.2.2.1 := by rfl

theorem mkAutoRun_barMu (k : ℕ) (ω : Ω) :
    (mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle).barMu k ω =
      (autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω (k + 1)).2.2.2.2 := by
  let run := mkAutoRun f c h inp x0 s0 delta0 barEps0 hdelta0 hbarEps0 hs0 gOracle
  change run.barMu k ω = _
  have hpred : ∀ j, run.predAt j ω = fun μ ↦ predReduction c h (gOracle j ω (run.x j ω)) 0
      (inp.theta j) μ (run.x j ω) (run.s j ω) (rescaledNormalStep inp.zeta inp.epsS
        (run.delta j ω) (augmentedJacobian c h (run.x j ω) (run.s j ω))
        (constraintResidual c h (run.x j ω) (run.s j ω)) + run.tangentialStep j ω) := by
    intro j; funext μ
    rw [TRIPSQPRun.predAt_def, TRIPSQPRun.dTilde_def, TRIPSQPRun.wStep_def, TRIPSQPRun.A_def,
      TRIPSQPRun.vartheta_def]; rfl
  have hthresh : ∀ j, run.predThreshAt j ω = predThreshold inp.kappaFcd inp.epsS (run.delta j ω)
      (estStationarity c h (gOracle j ω (run.x j ω)) (inp.theta j) (run.x j ω) (run.s j ω))
      (augmentedHessian 0 (inp.theta j)) := by
    intro j; rw [TRIPSQPRun.predThreshAt_def, TRIPSQPRun.barQ_def, TRIPSQPRun.barW_def]; rfl
  induction k with
  | zero =>
      conv_rhs => rw [autoTrajectory_succ, autoStep_mu_eq, autoTrajectory_zero]
      rw [run.barMu_eq, run.prevMu_zero, hpred 0, hthresh 0, TRIPSQPRun.acc1At_def,
        TRIPSQPRun.barQ_def, TRIPSQPRun.barW_def]
      dsimp only [run, mkAutoRun]; classical split_ifs <;> rfl
  | succ k ih =>
      conv_rhs => rw [autoTrajectory_succ, autoStep_mu_eq]
      rw [run.barMu_eq, run.prevMu_succ, ih, hpred (k + 1), hthresh (k + 1),
        TRIPSQPRun.acc1At_def, TRIPSQPRun.barQ_def, TRIPSQPRun.barW_def]
      dsimp only [run, mkAutoRun]
      let st := autoTrajectory f c h inp x0 s0 delta0 barEps0 gOracle ω (k + 1)
      by_cases hacc : acc1Holds inp.eta st.2.2.1
          (estStationarity c h (gOracle (k + 1) ω st.1) (inp.theta (k + 1)) st.1 st.2.1)
          (augmentedHessian 0 (inp.theta (k + 1))) <;>
        (simp only [st] at hacc; simp only [hacc, ↓reduceIte])

end MkAutoRunProjections

/-! ### 4. Exact-Oracle, Zero-Residual, and `(2, 1, 1)` Coordinate Helpers -/

theorem isZerothOrderOracle_of_exact {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : ∀ k ω, run.barF k ω = run.f (run.x k ω))
    (hfs : ∀ k ω, run.barFs k ω = run.f (run.xTrial k ω)) :
    IsZerothOrderOracle run P := by
  rw [isZerothOrderOracle_def]; intro k
  have herrF : ∀ ω, run.errF k ω = 0 := fun ω ↦ by
    rw [TRIPSQPRun.errF_def, hf k ω, sub_self, abs_zero]
  have herrFs : ∀ ω, run.errFs k ω = 0 := fun ω ↦ by
    rw [TRIPSQPRun.errFs_def, hfs k ω, sub_self, abs_zero]
  have hevB : run.eventB k = Set.univ := by
    ext ω; rw [TRIPSQPRun.eventB_def, Set.mem_ofPred_eq, herrF ω, herrFs ω, max_self]
    simp only [Set.mem_univ, iff_true]; exact mul_nonneg run.inp.hkappaF.1.le (sq_nonneg _)
  have hsqF : (fun ω ↦ (run.errF k ω) ^ 2) = 0 := by ext ω; simp [herrF ω]
  have hsqFs : (fun ω ↦ (run.errFs k ω) ^ 2) = 0 := by ext ω; simp [herrFs ω]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hevB, Set.indicator_univ, condExp_const (run.ℱ_half.le k) (1 : ℝ)]
    exact Filter.Eventually.of_forall fun _ ↦ by linarith [run.inp.hpf.1]
  · rw [hsqF]; exact integrable_zero Ω ℝ P
  · rw [hsqFs]; exact integrable_zero Ω ℝ P
  · rw [hsqF, condExp_zero]; exact Filter.Eventually.of_forall fun ω ↦ sq_nonneg (run.barEps k ω)
  · rw [hsqFs, condExp_zero]; exact Filter.Eventually.of_forall fun ω ↦ sq_nonneg (run.barEps k ω)

theorem isFirstOrderOracle_of_exact {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (hg : ∀ k ω, run.barG k ω = gradient run.f (run.x k ω)) :
    IsFirstOrderOracle run P := by
  rw [isFirstOrderOracle_def]; intro k
  have hevA : run.eventA k = Set.univ := by
    ext ω; rw [TRIPSQPRun.eventA_def, Set.mem_ofPred_eq, hg k ω, sub_self, norm_zero]
    simp only [Set.mem_univ, iff_true]
    exact mul_nonneg run.inp.hkappaG.le (run.delta_bounds k ω).1.le
  rw [hevA, Set.indicator_univ, condExp_const (run.ℱ_prev.le k) (1 : ℝ)]
  exact Filter.Eventually.of_forall fun _ ↦ by linarith [run.inp.hpg.1]

theorem vsnd_zero_eq {ι₁ ι₂ : Type*} :
    vsnd (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) = 0 := by ext j; rw [vsnd_apply]; rfl

theorem predAt_le_predThreshAt_of_vartheta_zero {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) {k : ℕ} {ω : Ω}
    (hϑ : run.vartheta k ω = 0) (hacc : run.acc1At k ω) (μ : ℝ) :
    run.predAt k ω μ ≤ run.predThreshAt k ω := by
  have hw0 : run.wStep k ω = 0 := by
    rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, hϑ, unscaledNormalDir_def, map_zero,
      neg_zero, smul_zero]
  have hv := run.tangentialStep_valid hacc
  rw [isTangentialStep_def, hw0, tangentialRadius_def, norm_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq (run.delta_bounds k ω).1.le, vsnd_zero_eq, norm_zero, sub_zero, map_zero,
    add_zero] at hv
  let P := Optimization.kerProjector (run.A k ω)
  let barPsi := estPsi (n := n) (run.barG k ω) (run.inp.theta k)
  let barW := run.barW k ω
  have hbarQ_norm : ‖run.barQ k ω‖ = ‖P.toEuclideanLin barPsi‖ := by
    have hq : run.barQ k ω = vcat (P.toEuclideanLin barPsi) 0 := by
      rw [TRIPSQPRun.barQ_def, estStationarity_def, nullProjector_def, ← run.A_def,
        ← run.vartheta_def, hϑ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hq, norm_vcat_sq, norm_zero]; ring)
  have hP_le : ‖P‖ ≤ 1 := Optimization.l2_opNorm_kerProjector_le_one (run.A k ω)
  have hPWP_le : ‖P * barW * P‖ ≤ ‖barW‖ :=
    (norm_mul_le _ _).trans
      ((mul_le_mul (norm_mul_le _ _) hP_le (norm_nonneg _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP_le (norm_nonneg _)) zero_le_one).trans
          (by ring_nf; exact le_rfl)))
  have hcr := cauchyRadius_anti_denom (r := min (run.delta k ω) run.inp.epsS)
    (gNorm := ‖P.toEuclideanLin barPsi‖) (norm_nonneg _) (norm_nonneg _) hPWP_le
  have hpred_eq : run.predAt k ω μ = tangentialQuadObj barPsi barW 0 (run.tangentialStep k ω) := by
    rw [TRIPSQPRun.predAt_def, predReduction_def, TRIPSQPRun.dTilde_def, hw0, zero_add,
      ← run.vartheta_def, ← run.A_def, ← run.barW_def, hϑ, hv.1, add_zero, norm_zero, sub_self,
      mul_zero, add_zero, tangentialQuadObj_def, map_zero, add_zero]; ring
  rw [hpred_eq, TRIPSQPRun.predThreshAt_def, predThreshold_def, hbarQ_norm]
  exact hv.2.2.2.trans (mul_le_mul_of_nonpos_left hcr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [run.inp.hkappaFcd.1]) (norm_nonneg _)))

theorem meritStabilizes_of_vartheta_zero {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (hϑ : ∀ k ω, run.vartheta k ω = 0) :
    MeritStabilizes run (fun _ ↦ 0) run.inp.mu0 := by
  have hmu_const : ∀ k ω, run.barMu k ω = run.inp.mu0 := fun k ω ↦ by
    induction k with
    | zero =>
        rw [run.barMu_eq, run.prevMu_zero]; classical split_ifs with hacc
        · exact whileUpdateMu_eq_prev_of_holds
            (predAt_le_predThreshAt_of_vartheta_zero run (hϑ 0 ω) hacc run.inp.mu0)
        · rfl
    | succ k ih =>
        rw [run.barMu_eq, run.prevMu_succ, ih]; classical split_ifs with hacc
        · exact whileUpdateMu_eq_prev_of_holds
            (predAt_le_predThreshAt_of_vartheta_zero run (hϑ (k + 1) ω) hacc run.inp.mu0)
        · rfl
  rw [meritStabilizes_def]
  refine ⟨run.inp.hmu0, fun ω k _ ↦ ⟨by rw [hmu_const k ω, hmu_const 0 ω], by rw [hmu_const 0 ω],
    fun hacc ↦ ?_⟩⟩
  rw [run.predVal_of_acc1At hacc]
  exact predAt_le_predThreshAt_of_vartheta_zero run (hϑ k ω) hacc (run.barMu k ω)

theorem tangentialStep_model_coords {κfcd εs Δ θ : ℝ} (hκ : 0 ≤ κfcd) (hΔ : 0 ≤ Δ)
    {x : EuclideanSpace ℝ (Fin 2)} {s : EuclideanSpace ℝ (Fin 1)}
    {barPsi wTilde tStep : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)} (hw_snd : ‖vsnd wTilde‖ ≤ εs)
    (hv : IsTangentialStep κfcd εs Δ (augmentedJacobian modelC modelH x s) barPsi
      (augmentedHessian (n := 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) θ) wTilde tStep) :
    vfst tStep 0 = 0 ∧ vfst tStep 1 = s 0 * vsnd tStep 0 ∧ |vsnd tStep 0| ≤ Δ ∧
      (1 / 2 : ℝ) * θ * (vsnd tStep 0) ^ 2 +
        (s 0 * barPsi (Sum.inl 1) + barPsi (Sum.inr 0) + θ * vsnd wTilde 0) *
          vsnd tStep 0 ≤ 0 := by
  let A := augmentedJacobian modelC modelH x s
  let W := augmentedHessian (n := 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) θ
  let P := Optimization.kerProjector A
  let gProj := P.toEuclideanLin (barPsi + W.toEuclideanLin wTilde)
  let r := min (tangentialRadius Δ wTilde) (εs - ‖vsnd wTilde‖)
  rw [isTangentialStep_def] at hv; obtain ⟨hAt, ht_norm, _, hquad⟩ := hv
  obtain ⟨ht0, ht1⟩ := (ker_model_iff x s tStep).mp (LinearMap.mem_ker.mpr hAt)
  have htrad_le : tangentialRadius Δ wTilde ≤ Δ := by
    rw [tangentialRadius_def]
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hΔ)
  have habs_le : |vsnd tStep 0| ≤ Δ :=
    (abs_apply_le_norm (vsnd tStep) 0).trans ((norm_vsnd_le tStep).trans (ht_norm.trans htrad_le))
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]; rw [tangentialRadius_def]; exact le_min (Real.sqrt_nonneg _) (sub_nonneg.mpr hw_snd)
  have hcr_nonneg : 0 ≤ cauchyRadius r ‖gProj‖ ‖P * W * P‖ := by
    rw [cauchyRadius_def]; split_ifs
    exacts [hr_nonneg, le_min hr_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hrhs_nonpos : -(κfcd / 2) * ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖P * W * P‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
      hcr_nonneg
  have hWw : W.toEuclideanLin wTilde = vcat 0 (θ • vsnd wTilde) := by
    dsimp [W]; conv_lhs => rw [← vcat_vfst_vsnd wTilde, toEuclideanLin_augmentedHessian_vcat]; simp
  have hWt : W.toEuclideanLin tStep = vcat 0 (θ • vsnd tStep) := by
    dsimp [W]; conv_lhs => rw [← vcat_vfst_vsnd tStep, toEuclideanLin_augmentedHessian_vcat]; simp
  have hlhs : tangentialQuadObj barPsi W wTilde tStep =
      (1 / 2 : ℝ) * θ * (vsnd tStep 0) ^ 2 +
        (s 0 * barPsi (Sum.inl 1) + barPsi (Sum.inr 0) + θ * vsnd wTilde 0) *
          vsnd tStep 0 := by
    rw [tangentialQuadObj_def, hWw, hWt]
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, PiLp.add_apply, vcat_inl, vcat_inr, PiLp.zero_apply,
      PiLp.smul_apply, smul_eq_mul, ht0, ht1, vsnd_apply]; ring
  exact ⟨by rw [vfst_apply]; exact ht0, by rw [vfst_apply, vsnd_apply]; exact ht1,
    habs_le, hlhs ▸ hquad.trans hrhs_nonpos⟩

theorem norm_slackDiagInv_fin1_eq {s : EuclideanSpace ℝ (Fin 1)} (hs : 0 < s 0) :
    ‖slackDiagInv s‖ = (s 0)⁻¹ := by
  have hinv_pos : 0 < (s 0)⁻¹ := inv_pos.mpr hs
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin 1),
      ‖(slackDiagInv s).toEuclideanLin u‖ = (s 0)⁻¹ * ‖u‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hinv_pos.le (norm_nonneg _))).mp (by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp only [toEuclideanLin_slackDiagInv_apply, Real.norm_eq_abs, sq_abs]; ring)
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hinv_pos.le fun u ↦ ?_
    change ‖(slackDiagInv s).toEuclideanLin u‖ ≤ (s 0)⁻¹ * ‖u‖
    exact (hnorm u).le
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hle :=
      ContinuousLinearMap.le_opNorm (slackDiagInv s).toEuclideanLin.toContinuousLinearMap e
    change ‖(slackDiagInv s).toEuclideanLin e‖ ≤ _ at hle
    rw [hnorm e, he, mul_one, mul_one] at hle
    exact hle

end Papers.arxiv_2603_10230
