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

public import Papers.arxiv_2608_13201.Identifiability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Normed

/-!
# Well-Posedness: Off-Gauge and Quotient Feature-Moment Maps & Jacobian Bounds

Feature-moment map on `ParamSpace F`, `offGaugeSubspace Φ`, and `ParamSpace F ⧸ gaugeKernel Φ`,
exact Jacobian `momentJacobianCLM` and its restricted off-gauge version, two-sided spectral
sandwich, and off-gauge and full-rank singular-value lower bounds for `arXiv:2608.13201v1` under
standard Lean axioms.

## Main declarations
- `mem_offGaugeSubspace_iff`, `quotEquivOffGauge`, `coe_quotEquivOffGauge`,
  `quotEquivOffGauge_symm_eq_mk`, `quotSinkhornPlan`, `quotParamCondOp_eq_condOp_quotSinkhornPlan`.
- `featureMomentMap`, `offGaugeMomentMap`, `quotFeatureMomentMap`, `momentJacobianCLM`,
  `hasFDerivAt_featureMomentMap`, `inner_momentJacobianCLM_sandwich`.
- `lambdaMinPos_mul_norm_sq_le`, `inner_momentJacobianCLM_offGauge_ge`,
  `inner_momentJacobianCLM_fullRank_ge`, `offGaugeMomentJacobianCLM`,
  `minSingularValue_mul_norm_sq_le_of_selfAdjoint_nonneg`,
  `minSingularValue_offGaugeMomentJacobianCLM_ge`, `minSingularValue_momentJacobianCLM_ge`.

## Source correspondence
- `sections/t3_wellposedness.tex`: feature-moment linearization, off-gauge and full-rank
  Jacobian lower bounds supporting Theorem 6.1 (`thm:T3`, 5–60, 152–177).
-/

public section
namespace Papers.arxiv_2608_13201
open Matrix Filter
open scoped InnerProductSpace Topology Matrix.Norms.Elementwise

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {F K : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε ε' : ℝ} {Φ : Fin F → Mat K}
  {θ θ' : ParamSpace F}

private noncomputable def vecEquivCLE (K : ℕ) : Mat K ≃L[ℝ] VecMat K :=
  { vecEquiv K with
    continuous_toFun := (vecEquiv K).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := (vecEquiv K).symm.toLinearMap.continuous_of_finiteDimensional }

private noncomputable def matToVecCLM (K : ℕ) : Mat K →L[ℝ] VecMat K :=
  (vecEquivCLE K).toContinuousLinearMap

private noncomputable def vecToMatCLM (K : ℕ) : VecMat K →L[ℝ] Mat K :=
  (vecEquivCLE K).symm.toContinuousLinearMap

private theorem ha_pos_entry (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i

/-! ### Off-Gauge Subspace, Quotient Space, and Feature-Moment Map -/

@[simp, grind =] theorem mem_offGaugeSubspace_iff (Φ : Fin F → Mat K) (v : ParamSpace F) :
    v ∈ offGaugeSubspace Φ ↔ ∀ w ∈ gaugeKernel Φ, ⟪w, v⟫_ℝ = 0 := by
  rw [offGaugeSubspace_def]
  exact Submodule.mem_orthogonal (gaugeKernel Φ) v

private noncomputable def orthogonalEquivOffGauge (Φ : Fin F → Mat K) :
    (gaugeKernel Φ)ᗮ ≃ₗᵢ[ℝ] offGaugeSubspace Φ where
  toFun x := ⟨x.1, (offGaugeSubspace_def Φ).symm ▸ x.2⟩
  invFun x := ⟨x.1, (offGaugeSubspace_def Φ) ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Isometric linear equivalence between `ParamSpace F ⧸ gaugeKernel Φ` and
`offGaugeSubspace Φ`. -/
noncomputable def quotEquivOffGauge (Φ : Fin F → Mat K) :
    (ParamSpace F ⧸ gaugeKernel Φ) ≃ₗᵢ[ℝ] offGaugeSubspace Φ :=
  (gaugeKernel Φ).quotientEquivOrthogonal.trans (orthogonalEquivOffGauge Φ)

theorem coe_quotEquivOffGauge (Φ : Fin F → Mat K) (q : ParamSpace F ⧸ gaugeKernel Φ) :
    ((quotEquivOffGauge Φ q : offGaugeSubspace Φ) : ParamSpace F) =
      ((gaugeKernel Φ).quotientEquivOrthogonal q : ParamSpace F) := by rfl

theorem quotEquivOffGauge_symm_eq_mk (Φ : Fin F → Mat K) (u : offGaugeSubspace Φ) :
    (quotEquivOffGauge Φ).symm u = (gaugeKernel Φ).mkQ u.1 :=
  (gaugeKernel Φ).quotientEquivOrthogonal_symm_eq_mk u.1 (offGaugeSubspace_def Φ ▸ u.2)

/-- Sinkhorn plan descended to the gauge-quotient parameter space
`ParamSpace F ⧸ gaugeKernel Φ`. -/
noncomputable def quotSinkhornPlan (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (q : ParamSpace F ⧸ gaugeKernel Φ) : Mat K :=
  sinkhornPlan (paramCost Φ ((quotEquivOffGauge Φ q).1)) a b ε

theorem quotSinkhornPlan_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (q : ParamSpace F ⧸ gaugeKernel Φ) :
    quotSinkhornPlan Φ a b ε q =
      sinkhornPlan (paramCost Φ ((quotEquivOffGauge Φ q).1)) a b ε := by rfl

theorem quotSinkhornPlan_mk (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) :
    quotSinkhornPlan Φ a b ε ((gaugeKernel Φ).mkQ θ) = sinkhornPlan (paramCost Φ θ) a b ε := by
  rw [quotSinkhornPlan_def, sinkhornPlan_eq_iff_sub_mem_gaugeSubspace hab hε]
  have hsub : paramCost Φ ((quotEquivOffGauge Φ ((gaugeKernel Φ).mkQ θ)).1) - paramCost Φ θ =
      paramCost Φ ((quotEquivOffGauge Φ ((gaugeKernel Φ).mkQ θ)).1 - θ) := by
    rw [← paramCostCLM_apply, ← paramCostCLM_apply, ← paramCostCLM_apply, map_sub]
  rw [hsub, ← mem_gaugeKernel_iff, ← Submodule.Quotient.eq]
  let u := quotEquivOffGauge Φ ((gaugeKernel Φ).mkQ θ)
  exact (quotEquivOffGauge_symm_eq_mk Φ u).symm.trans ((quotEquivOffGauge Φ).symm_apply_apply _)

theorem continuous_quotSinkhornPlan (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Continuous (quotSinkhornPlan Φ a b ε) :=
  (continuous_sinkhornPlan_paramCost Φ hab hε).comp
    (continuous_subtype_val.comp (quotEquivOffGauge Φ).continuous)

theorem continuous_planMin_quotSinkhornPlan (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Continuous fun q : ParamSpace F ⧸ gaugeKernel Φ ↦ planMin (quotSinkhornPlan Φ a b ε q) :=
  continuous_matMin.comp (continuous_quotSinkhornPlan hab hε)

theorem quotParamCondOp_eq_condOp_quotSinkhornPlan (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (q : ParamSpace F ⧸ gaugeKernel Φ) :
    quotParamCondOp Φ hab hε q = condOp a (quotSinkhornPlan Φ a b ε q) := by
  let u := quotEquivOffGauge Φ q
  have hq : q = (gaugeKernel Φ).mkQ u.1 :=
    ((quotEquivOffGauge Φ).symm_apply_apply q).symm.trans (quotEquivOffGauge_symm_eq_mk Φ u)
  calc quotParamCondOp Φ hab hε q
      = quotParamCondOp Φ hab hε ((gaugeKernel Φ).mkQ u.1) := by rw [← hq]
    _ = paramCondOp Φ a b u.1 ε := quotParamCondOp_mkQ Φ hab hε u.1
    _ = condOp a (quotSinkhornPlan Φ a b ε q) := by
        rw [paramCondOp_def, quotSinkhornPlan_def]

/-- Feature-moment map `M(θ) = Φᵀ vec(π_θ) ∈ ℝ^F` with `M(θ)_k = ⟨Φ_k, π_θ⟩_F`. -/
noncomputable def featureMomentMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) : ParamSpace F :=
  WithLp.toLp 2 fun k : Fin F ↦ frobInner (Φ k) (sinkhornPlan (paramCost Φ θ) a b ε)

theorem featureMomentMap_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) :
    featureMomentMap Φ a b ε θ =
      WithLp.toLp 2 fun k : Fin F ↦ frobInner (Φ k) (sinkhornPlan (paramCost Φ θ) a b ε) := by
  rfl

@[simp, grind =] theorem featureMomentMap_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) (k : Fin F) :
    featureMomentMap Φ a b ε θ k = frobInner (Φ k) (sinkhornPlan (paramCost Φ θ) a b ε) := by
  rfl

theorem featureMomentMap_eq_adjoint (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) :
    featureMomentMap Φ a b ε θ =
      (featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by
  ext k
  have hk : featureMomentMap Φ a b ε θ k =
      ⟪EuclideanSpace.single k (1 : ℝ), featureMomentMap Φ a b ε θ⟫_ℝ := by
    simp [PiLp.inner_apply]
  have hr : ((featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε))) k =
      ⟪EuclideanSpace.single k (1 : ℝ),
        (featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε))⟫_ℝ := by
    simp [PiLp.inner_apply]
  rw [hk, hr, ContinuousLinearMap.adjoint_inner_right]
  simp [PiLp.inner_apply, frobInner_def, featureCLM_apply]

theorem inner_featureMomentMap_left (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ v : ParamSpace F) :
    ⟪featureMomentMap Φ a b ε θ, v⟫_ℝ =
      -frobInner (paramCost Φ v) (sinkhornPlan (paramCost Φ θ) a b ε) := by
  rw [featureMomentMap_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← neg_neg (featureCLM Φ v), ← vecEquiv_paramCost, inner_neg_right, real_inner_comm,
    ← frobInner_def]

theorem inner_featureMomentMap_right (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ v : ParamSpace F) :
    ⟪v, featureMomentMap Φ a b ε θ⟫_ℝ =
      -frobInner (paramCost Φ v) (sinkhornPlan (paramCost Φ θ) a b ε) := by
  rw [real_inner_comm, inner_featureMomentMap_left]

theorem featureMomentMap_eq_of_sub_mem_gaugeKernel (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (hsub : θ - θ' ∈ gaugeKernel Φ) :
    featureMomentMap Φ a b ε θ = featureMomentMap Φ a b ε θ' := by
  have hcost : paramCost Φ θ - paramCost Φ θ' ∈ gaugeSubspace K := by
    rw [← paramCostCLM_apply, ← paramCostCLM_apply, ← map_sub, paramCostCLM_apply]
    exact mem_gaugeKernel_iff.mp hsub
  have hplan := (sinkhornPlan_eq_iff_sub_mem_gaugeSubspace hab hε).mpr hcost
  ext k; rw [featureMomentMap_apply, featureMomentMap_apply, hplan]

theorem featureMomentMap_sub_mem_offGaugeSubspace (hab : IsPositiveMarginalPair a b)
    (θ θ' : ParamSpace F) :
    featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ' ∈ offGaugeSubspace Φ := by
  rw [mem_offGaugeSubspace_iff]; intro w hw
  rw [inner_sub_right, inner_featureMomentMap_right, inner_featureMomentMap_right]
  obtain ⟨α, β, hαβ⟩ := mem_gaugeSubspace_iff.mp (mem_gaugeKernel_iff.mp hw)
  have h1 : frobInner (paramCost Φ w) (sinkhornPlan (paramCost Φ θ) a b ε) =
      ∑ i, α i * a i + ∑ j, β j * b j := by
    rw [frobInner_eq_sum]; simp_rw [hαβ]
    simpa [mul_comm] using
      (sinkhornPlan_hasMarginals (paramCost Φ θ) hab ε).sum_sum_mul_add α β
  have h2 : frobInner (paramCost Φ w) (sinkhornPlan (paramCost Φ θ') a b ε) =
      ∑ i, α i * a i + ∑ j, β j * b j := by
    rw [frobInner_eq_sum]; simp_rw [hαβ]
    simpa [mul_comm] using
      (sinkhornPlan_hasMarginals (paramCost Φ θ') hab ε).sum_sum_mul_add α β
  linarith

/-- Feature-moment map restricted and projected onto `offGaugeSubspace Φ`. -/
noncomputable def offGaugeMomentMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : offGaugeSubspace Φ) : offGaugeSubspace Φ :=
  (offGaugeSubspace Φ).orthogonalProjectionOnto (featureMomentMap Φ a b ε θ.1)

theorem offGaugeMomentMap_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : offGaugeSubspace Φ) :
    offGaugeMomentMap Φ a b ε θ =
      (offGaugeSubspace Φ).orthogonalProjectionOnto (featureMomentMap Φ a b ε θ.1) := by rfl

theorem coe_offGaugeMomentMap_sub (hab : IsPositiveMarginalPair a b)
    (θ θ' : offGaugeSubspace Φ) :
    ((offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ' : offGaugeSubspace Φ) :
        ParamSpace F) =
      featureMomentMap Φ a b ε θ.1 - featureMomentMap Φ a b ε θ'.1 := by
  rw [Submodule.coe_sub, offGaugeMomentMap_def, offGaugeMomentMap_def, ← Submodule.coe_sub,
    ← map_sub]
  exact congr_arg Subtype.val ((offGaugeSubspace Φ).orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨_, featureMomentMap_sub_mem_offGaugeSubspace hab θ.1 θ'.1⟩)

theorem inner_offGaugeMomentMap_sub (hab : IsPositiveMarginalPair a b)
    (θ θ' : offGaugeSubspace Φ) :
    ⟪offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ', θ - θ'⟫_ℝ =
      ⟪featureMomentMap Φ a b ε θ.1 - featureMomentMap Φ a b ε θ'.1, θ.1 - θ'.1⟫_ℝ := by
  rw [Submodule.coe_inner, coe_offGaugeMomentMap_sub hab, Submodule.coe_sub]

theorem norm_offGaugeMomentMap_sub (hab : IsPositiveMarginalPair a b)
    (θ θ' : offGaugeSubspace Φ) :
    ‖offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ'‖ =
      ‖featureMomentMap Φ a b ε θ.1 - featureMomentMap Φ a b ε θ'.1‖ := by
  rw [← Submodule.norm_coe, coe_offGaugeMomentMap_sub hab]

/-- Feature-moment map descended to `ParamSpace F ⧸ gaugeKernel Φ`. -/
noncomputable def quotFeatureMomentMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (q : ParamSpace F ⧸ gaugeKernel Φ) : ParamSpace F ⧸ gaugeKernel Φ :=
  (gaugeKernel Φ).mkQ (featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q).1))

theorem quotFeatureMomentMap_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (q : ParamSpace F ⧸ gaugeKernel Φ) :
    quotFeatureMomentMap Φ a b ε q =
      (gaugeKernel Φ).mkQ (featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q).1)) := by rfl

theorem quotFeatureMomentMap_mk (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) :
    quotFeatureMomentMap Φ a b ε ((gaugeKernel Φ).mkQ θ) =
      (gaugeKernel Φ).mkQ (featureMomentMap Φ a b ε θ) := by
  rw [quotFeatureMomentMap_def]; congr 1
  apply featureMomentMap_eq_of_sub_mem_gaugeKernel hab hε
  rw [← Submodule.Quotient.eq]
  let u := quotEquivOffGauge Φ ((gaugeKernel Φ).mkQ θ)
  exact (quotEquivOffGauge_symm_eq_mk Φ u).symm.trans ((quotEquivOffGauge Φ).symm_apply_apply _)

theorem inner_quotFeatureMomentMap_sub (hab : IsPositiveMarginalPair a b)
    (q q' : ParamSpace F ⧸ gaugeKernel Φ) :
    ⟪quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q', q - q'⟫_ℝ =
      ⟪featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q).1) -
          featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q').1),
        (quotEquivOffGauge Φ q).1 - (quotEquivOffGauge Φ q').1⟫_ℝ := by
  let u := quotEquivOffGauge Φ q; let u' := quotEquivOffGauge Φ q'
  have hq : q = (gaugeKernel Φ).mkQ u.1 :=
    ((quotEquivOffGauge Φ).symm_apply_apply q).symm.trans (quotEquivOffGauge_symm_eq_mk Φ u)
  have hq' : q' = (gaugeKernel Φ).mkQ u'.1 :=
    ((quotEquivOffGauge Φ).symm_apply_apply q').symm.trans (quotEquivOffGauge_symm_eq_mk Φ u')
  rw [quotFeatureMomentMap_def, quotFeatureMomentMap_def, ← map_sub]
  conv_lhs => rhs; rw [hq, hq', ← map_sub]
  exact Submodule.Quotient.inner_mk_mk (gaugeKernel Φ) _ _
    (offGaugeSubspace_def Φ ▸ featureMomentMap_sub_mem_offGaugeSubspace hab u.1 u'.1)
    (offGaugeSubspace_def Φ ▸ (offGaugeSubspace Φ).sub_mem u.2 u'.2)

theorem norm_quotFeatureMomentMap_sub (hab : IsPositiveMarginalPair a b)
    (q q' : ParamSpace F ⧸ gaugeKernel Φ) :
    ‖quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q'‖ =
      ‖featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q).1) -
        featureMomentMap Φ a b ε ((quotEquivOffGauge Φ q').1)‖ := by
  let u := quotEquivOffGauge Φ q; let u' := quotEquivOffGauge Φ q'
  rw [quotFeatureMomentMap_def, quotFeatureMomentMap_def, ← map_sub]
  have hmem : featureMomentMap Φ a b ε u.1 - featureMomentMap Φ a b ε u'.1 ∈
      (gaugeKernel Φ)ᗮ :=
    offGaugeSubspace_def Φ ▸ featureMomentMap_sub_mem_offGaugeSubspace hab u.1 u'.1
  have hin : ⟪(gaugeKernel Φ).mkQ (featureMomentMap Φ a b ε u.1 - featureMomentMap Φ a b ε u'.1),
      (gaugeKernel Φ).mkQ (featureMomentMap Φ a b ε u.1 - featureMomentMap Φ a b ε u'.1)⟫_ℝ =
      ⟪featureMomentMap Φ a b ε u.1 - featureMomentMap Φ a b ε u'.1,
        featureMomentMap Φ a b ε u.1 - featureMomentMap Φ a b ε u'.1⟫_ℝ :=
    Submodule.Quotient.inner_mk_mk (gaugeKernel Φ) _ _ hmem hmem
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hin

/-! ### Jacobian of the Feature-Moment Map and Spectral Lower Bound -/

/-- Exact Jacobian `∇M_θ = Φᵀ 𝒮_{π_θ} Φ` of the feature-moment map on `ParamSpace F`. -/
noncomputable def momentJacobianCLM (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : ParamSpace F →L[ℝ] ParamSpace F :=
  (featureCLM Φ).adjoint.comp ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ))

theorem momentJacobianCLM_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) :
    momentJacobianCLM Φ a b θ ε =
      (featureCLM Φ).adjoint.comp
        ((planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ)) := by rfl

@[simp, grind =] theorem momentJacobianCLM_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (v : ParamSpace F) :
    momentJacobianCLM Φ a b θ ε v =
      (featureCLM Φ).adjoint (planSensitivityCLM a b (paramCost Φ θ) ε (featureCLM Φ v)) := by
  rfl

theorem hasFDerivAt_featureMomentMap (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) :
    HasFDerivAt (featureMomentMap Φ a b ε) (momentJacobianCLM Φ a b θ ε) θ := by
  have h := (featureCLM Φ).adjoint.hasFDerivAt.comp θ
    (hasFDerivAt_vecSinkhorn_param Φ hab hε θ)
  exact (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ' ↦ featureMomentMap_eq_adjoint Φ a b ε θ')).congr_fderiv
    rfl

theorem continuous_momentJacobianCLM (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) :
    Continuous fun θ : ParamSpace F ↦ momentJacobianCLM Φ a b θ ε := by
  let g : ParamSpace F → VecMat K := fun θ ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have h1 := (contDiff_sinkhornPlan_cost hab hε).comp (paramCostCLM Φ).contDiff
    have h2 : g = ⇑(matToVecCLM K) ∘ (fun C : Mat K ↦ sinkhornPlan C a b ε) ∘
        ⇑(paramCostCLM Φ) := by
      ext θ p; simp [g, matToVecCLM, vecEquivCLE]
    exact h2 ▸ (matToVecCLM K).contDiff.comp h1
  have hfderiv_cont : Continuous fun θ : ParamSpace F ↦
      (planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ) := by
    have heq : (fun θ : ParamSpace F ↦
        (planSensitivityCLM a b (paramCost Φ θ) ε).comp (featureCLM Φ)) = fderiv ℝ g := by
      ext θ v; rw [(hasFDerivAt_vecSinkhorn_param Φ hab hε θ).fderiv]
    rw [heq]; exact hg_cd.continuous_fderiv (by simp)
  exact ((ContinuousLinearMap.compL ℝ (ParamSpace F) (VecMat K) (ParamSpace F))
    (featureCLM Φ).adjoint).continuous.comp hfderiv_cont

theorem momentJacobianCLM_adjoint (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) : (momentJacobianCLM Φ a b θ ε).adjoint = momentJacobianCLM Φ a b θ ε := by
  rw [momentJacobianCLM_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, planSensitivityCLM_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Two-sided spectral sandwich for the quadratic form of `∇M_θ`. -/
theorem inner_momentJacobianCLM_sandwich (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ v : ParamSpace F) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    (planMin π_θ / ε) * frobNormSq (tangentProj (paramCost Φ v)) ≤
        ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ ∧
      ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ ≤
        (planMax π_θ / ε) * frobNormSq (tangentProj (paramCost Φ v)) := by
  have := hab.neZero_K; intro π_θ
  rw [momentJacobianCLM_apply, ContinuousLinearMap.adjoint_inner_right]
  have hnorm : ‖vecTangentProjCLM K (featureCLM Φ v)‖ ^ 2 =
      frobNormSq (tangentProj (paramCost Φ v)) := by
    have hneg : featureCLM Φ v = -vecEquiv K (paramCost Φ v) := by
      rw [vecEquiv_paramCost, neg_neg]
    rw [hneg, map_neg, norm_neg, vecTangentProjCLM_vecEquiv, frobNormSq_def]
  simpa only [π_θ, hnorm] using
    inner_planSensitivityCLM_sandwich (C := paramCost Φ θ) hab hε (featureCLM Φ v)

theorem inner_momentJacobianCLM_nonneg (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ v : ParamSpace F) :
    0 ≤ ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ :=
  (mul_nonneg (div_pos (planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε) hε).le
    (frobNormSq_nonneg _)).trans (inner_momentJacobianCLM_sandwich Φ hab hε θ v).1

theorem lambdaMinPos_mul_norm_sq_le (Φ : Fin F → Mat K) (v : ParamSpace F) :
    lambdaMinPos Φ * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 ≤
      frobNormSq (tangentProj (paramCost Φ v)) := by
  let vp := (offGaugeSubspace Φ).starProjection v
  rcases eq_or_ne K 0 with rfl | hK
  · have hmem : vp ∈ gaugeKernel Φ :=
      mem_gaugeKernel_iff.mpr (mem_gaugeSubspace_iff.mpr ⟨0, 0, fun i ↦ i.elim0⟩)
    have hvp0 : vp = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (offGaugeSubspace_def Φ ▸ Submodule.starProjection_apply_mem _ v) _ hmem)
    simp [vp, hvp0, frobNormSq_nonneg]
  have : NeZero K := ⟨hK⟩
  have hv_diff : v - vp ∈ gaugeKernel Φ := by
    have hmem : v - vp ∈ (offGaugeSubspace Φ)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    rwa [offGaugeSubspace_def, Submodule.orthogonal_orthogonal] at hmem
  have htp_eq : tangentProj (paramCost Φ v) = tangentProj (paramCost Φ vp) := by
    have hsub : paramCost Φ v - paramCost Φ vp = paramCost Φ (v - vp) := by
      rw [← paramCostCLM_apply, ← paramCostCLM_apply, ← paramCostCLM_apply, map_sub]
    rw [← sub_eq_zero, ← tangentProjLM_apply, ← tangentProjLM_apply, ← map_sub,
      tangentProjLM_apply, hsub, tangentProj_eq_zero_iff]
    exact mem_gaugeKernel_iff.mp hv_diff
  rw [htp_eq, ← inner_cleanedGram_toEuclideanLin]
  exact lambdaMinPos_mul_norm_sq_le_inner Φ (Submodule.starProjection_apply_mem _ v)

private theorem lambdaMin_cleanedGram_mul_norm_sq_le [NeZero F] (Φ : Fin F → Mat K)
    (v : ParamSpace F) :
    (cleanedGram Φ).lambdaMin * ‖v‖ ^ 2 ≤ frobNormSq (tangentProj (paramCost Φ v)) := by
  have hlo := inner_nonneg_of_posSemidef
    (Matrix.le_iff.mp (((cleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le _).mp le_rfl)) v
  rwa [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_cleanedGram_toEuclideanLin,
    sub_nonneg] at hlo

theorem inner_momentJacobianCLM_offGauge_ge (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ v : ParamSpace F) :
    (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) * lambdaMinPos Φ *
        ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 ≤
      ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ := by
  have := hab.neZero_K
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  calc (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) * lambdaMinPos Φ *
          ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2
      = (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) *
          (lambdaMinPos Φ * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2) := by ring
    _ ≤ (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) *
          frobNormSq (tangentProj (paramCost Φ v)) :=
        mul_le_mul_of_nonneg_left (lambdaMinPos_mul_norm_sq_le Φ v) (div_pos hmin hε).le
    _ ≤ ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ :=
        (inner_momentJacobianCLM_sandwich Φ hab hε θ v).1

theorem inner_momentJacobianCLM_fullRank_ge [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ v : ParamSpace F) :
    (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) * (cleanedGram Φ).lambdaMin * ‖v‖ ^ 2 ≤
      ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ := by
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hsq := lambdaMin_cleanedGram_mul_norm_sq_le Φ v
  calc (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) * (cleanedGram Φ).lambdaMin * ‖v‖ ^ 2
      = (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) *
          ((cleanedGram Φ).lambdaMin * ‖v‖ ^ 2) := by ring
    _ ≤ (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) *
          frobNormSq (tangentProj (paramCost Φ v)) :=
        mul_le_mul_of_nonneg_left hsq (div_pos hmin hε).le
    _ ≤ ⟪v, momentJacobianCLM Φ a b θ ε v⟫_ℝ :=
        (inner_momentJacobianCLM_sandwich Φ hab hε θ v).1

/-- Restricted feature-moment Jacobian `B_V^* ∇M_θ B_V` on the off-gauge orthonormal coordinates. -/
noncomputable def offGaugeMomentJacobianCLM (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : offGaugeSubspace Φ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) :=
  (offGaugeBasisIsometry Φ).toContinuousLinearMap.adjoint.comp
    ((momentJacobianCLM Φ a b θ.1 ε).comp (offGaugeBasisIsometry Φ).toContinuousLinearMap)

theorem offGaugeMomentJacobianCLM_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : offGaugeSubspace Φ) (ε : ℝ) :
    offGaugeMomentJacobianCLM Φ a b θ ε =
      (offGaugeBasisIsometry Φ).toContinuousLinearMap.adjoint.comp
        ((momentJacobianCLM Φ a b θ.1 ε).comp (offGaugeBasisIsometry Φ).toContinuousLinearMap) := by
  rfl

@[simp, grind =] theorem offGaugeMomentJacobianCLM_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : offGaugeSubspace Φ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))) :
    offGaugeMomentJacobianCLM Φ a b θ ε z =
      (offGaugeBasisIsometry Φ).toContinuousLinearMap.adjoint
        (momentJacobianCLM Φ a b θ.1 ε (offGaugeBasisIsometry Φ z)) := by
  rfl

theorem minSingularValue_mul_norm_sq_le_of_selfAdjoint_nonneg
    {d : ℕ} [Nonempty (Fin d)] (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT_adj : T.adjoint = T) (hT_nonneg : ∀ z, 0 ≤ ⟪z, T z⟫_ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    minSingularValue T * ‖z‖ ^ 2 ≤ ⟪z, T z⟫_ℝ := by
  let A : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm T
  have hA_eq : ∀ u, A.toEuclideanLin u = T u := fun u ↦ by
    rw [← Matrix.toEuclideanCLM_apply,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply]
  have hA_symm : A.IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Aᴴ =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
    rw [← Matrix.adjoint_toEuclideanCLM,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply, hT_adj]
  have hA_psd : A.PosSemidef :=
    posSemidef_of_inner_nonneg hA_symm fun u ↦ by simpa only [hA_eq] using hT_nonneg u
  have hA_herm := Matrix.isHermitian_iff_isSymm.mpr hA_symm
  obtain ⟨i, hi⟩ := hA_herm.exists_eigenvalues_eq_lambdaMin
  let u := hA_herm.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hA_herm.eigenvectorBasis.orthonormal.norm_eq_one i
  have hTu : T u = A.lambdaMin • u := by
    rw [← hA_eq, ← hi]
    ext k
    simp only [u, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hA_herm.mulVec_eigenvectorBasis i,
      PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hmin_le : minSingularValue T ≤ A.lambdaMin := by
    have h1 := minSingularValue_mul_norm_le T u
    rwa [hu_norm, mul_one, hTu, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg hA_psd.lambdaMin_nonneg] at h1
  have hquad : A.lambdaMin * ‖z‖ ^ 2 ≤ ⟪z, T z⟫_ℝ := by
    have h2 := inner_nonneg_of_posSemidef
      (Matrix.le_iff.mp ((hA_symm.le_lambdaMin_iff_smul_one_le _).mp le_rfl)) z
    rwa [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hA_eq, sub_nonneg] at h2
  exact (mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)).trans hquad

theorem minSingularValue_offGaugeMomentJacobianCLM_ge (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : offGaugeSubspace Φ)
    (hne : offGaugeSubspace Φ ≠ ⊥) :
    (planMin (sinkhornPlan (paramCost Φ θ.1) a b ε) / ε) * lambdaMinPos Φ ≤
      minSingularValue (offGaugeMomentJacobianCLM Φ a b θ ε) := by
  have := hab.neZero_K
  have : Nonempty (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne))
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ.1) hab hε
  rw [le_minSingularValue_iff (mul_nonneg (div_pos hmin hε).le (lambdaMinPos_nonneg Φ))]
  intro z; rcases eq_or_ne z 0 with rfl | hz0; · simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hproj : (offGaugeSubspace Φ).starProjection (offGaugeBasisIsometry Φ z) =
      offGaugeBasisIsometry Φ z := by
    rw [Submodule.starProjection_eq_self_iff]
    have hmem : offGaugeBasisIsometry Φ z ∈
        LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap := LinearMap.mem_range_self _ z
    rwa [range_offGaugeBasisIsometry Φ] at hmem
  have hinner :
      (planMin (sinkhornPlan (paramCost Φ θ.1) a b ε) / ε) * lambdaMinPos Φ * ‖z‖ ^ 2 ≤
        ⟪z, offGaugeMomentJacobianCLM Φ a b θ ε z⟫_ℝ := by
    have h := inner_momentJacobianCLM_offGauge_ge Φ hab hε θ.1 (offGaugeBasisIsometry Φ z)
    rw [hproj, (offGaugeBasisIsometry Φ).norm_map z] at h
    rw [offGaugeMomentJacobianCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.adjoint_inner_right]
    exact h
  have hcs := real_inner_le_norm z (offGaugeMomentJacobianCLM Φ a b θ ε z)
  nlinarith

theorem minSingularValue_momentJacobianCLM_ge [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / ε) * (cleanedGram Φ).lambdaMin ≤
      minSingularValue (momentJacobianCLM Φ a b θ ε) := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  rw [le_minSingularValue_iff
    (mul_nonneg (div_pos hmin hε).le (cleanedGram_posSemidef Φ).lambdaMin_nonneg)]
  intro v; rcases eq_or_ne v 0 with rfl | hv0; · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hinner := inner_momentJacobianCLM_fullRank_ge Φ hab hε θ v
  have hcs := real_inner_le_norm v (momentJacobianCLM Φ a b θ ε v)
  nlinarith


end Papers.arxiv_2608_13201
