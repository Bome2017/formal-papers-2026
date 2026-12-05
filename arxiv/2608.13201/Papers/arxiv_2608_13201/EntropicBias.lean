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

public import Papers.arxiv_2608_13201.InverseStability

import Papers.arxiv_2608_13201.RegularizationBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Entropic Bias Branch, Regularization Sensitivity, and Local Minimum (Section 6)

Implicit-function characterization of the entropic bias branch (`thm:T3b`), regularization
differentiability recall (`prop:eps_diff`), strict local minimality of squared and
Frobenius-norm bias (`prop:bias_convex`), and a `2 × 2` joint intended-domain witness for
`arXiv:2608.13201v1` under standard Lean axioms.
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

private theorem matToVecCLM_apply (M : Mat K) : matToVecCLM K M = vecEquiv K M := by rfl

private theorem vecToMatCLM_apply (x : VecMat K) : vecToMatCLM K x = (vecEquiv K).symm x := by rfl

private theorem ha_pos_entry (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i


/-! ### Proposition 6.3 (`prop:eps_diff`) and Theorem 6.2 (`thm:T3b`: Entropic Bias) -/

/-- **Proposition 6.3 (`prop:eps_diff`)**: exact derivative of `ε' ↦ sinkhornPlan C a b ε'`. -/
theorem prop_eps_diff_hasDerivAt (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    HasDerivAt (fun ε' : ℝ ↦ sinkhornPlan C a b ε')
      ((vecEquiv K).symm
        (-planSensitivityCLM a b C ε (vecEquiv K ((sinkhornPlan C a b ε).map Real.log)))) ε :=
  hasDerivAt_sinkhornPlan_eps C hab hε

/-- **Proposition 6.3 (`prop:eps_diff`)**: Frobenius-norm bounds on `∂_ε π_ε`. -/
theorem prop_eps_diff_norm_le (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    let π_ε := sinkhornPlan C a b ε
    frobNorm (deriv (fun ε' ↦ sinkhornPlan C a b ε') ε) ≤
        (planMax π_ε / ε) * frobNorm (tangentProj (π_ε.map Real.log)) ∧
      (planMax π_ε / ε) * frobNorm (tangentProj (π_ε.map Real.log)) ≤
        (planMax π_ε / ε) * (K : ℝ) * Real.log (1 / planMin π_ε) :=
  frobNorm_deriv_sinkhornPlan_eps_le C hab hε

/-- Direct regularization derivative `∂_{ε'} Q|_{θ, ε'}` of the conditional transition operator. -/
theorem hasDerivAt_paramCondOp_eps (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) :
    HasDerivAt (fun ε' : ℝ ↦ paramCondOp Φ a b θ ε')
      (condOp a ((vecEquiv K).symm (-planSensitivityCLM a b (paramCost Φ θ) ε
        (vecEquiv K ((sinkhornPlan (paramCost Φ θ) a b ε).map Real.log))))) ε := by
  have h1 := hasDerivAt_vecSinkhorn_eps (paramCost Φ θ) hab hε
  have h2 := ((vecToMatCLM K).comp (rowScaleCLM a)).hasFDerivAt.comp_hasDerivAt ε h1
  have hfn : (fun ε' : ℝ ↦ paramCondOp Φ a b θ ε') =
      ⇑((vecToMatCLM K).comp (rowScaleCLM a)) ∘
        fun ε' : ℝ ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε') := by
    ext ε' i j; simp [vecToMatCLM_apply, paramCondOp_apply]
  have hd : ((vecToMatCLM K).comp (rowScaleCLM a))
      (-planSensitivityCLM a b (paramCost Φ θ) ε
        (vecEquiv K ((sinkhornPlan (paramCost Φ θ) a b ε).map Real.log))) =
      condOp a ((vecEquiv K).symm (-planSensitivityCLM a b (paramCost Φ θ) ε
        (vecEquiv K ((sinkhornPlan (paramCost Φ θ) a b ε).map Real.log)))) := by
    ext i j; simp [vecToMatCLM_apply, condOp_apply, neg_div]
  exact hfn ▸ hd ▸ h2

/-- Canonical smooth unit-norm scale constraint `g(θ) = (‖θ‖^2 - 1) / 2`. -/
noncomputable def unitNormConstraint (θ : ParamSpace F) : ℝ :=
  (‖θ‖ ^ 2 - 1) / 2

theorem unitNormConstraint_def (θ : ParamSpace F) :
    unitNormConstraint θ = (‖θ‖ ^ 2 - 1) / 2 := by rfl

theorem contDiff_unitNormConstraint :
    ContDiff ℝ (⊤ : ℕ∞) (unitNormConstraint (F := F)) := by
  have h : (unitNormConstraint (F := F)) = fun θ : ParamSpace F ↦ (⟪θ, θ⟫_ℝ - 1) / 2 := by
    ext θ; rw [unitNormConstraint_def, real_inner_self_eq_norm_sq]
  rw [h]
  exact ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const 2

theorem gradient_unitNormConstraint (θ : ParamSpace F) :
    gradient unitNormConstraint θ = θ := by
  have hfd : HasFDerivAt unitNormConstraint (InnerProductSpace.toDual ℝ (ParamSpace F) θ) θ := by
    have h1 : HasFDerivAt (fun x : ParamSpace F ↦ ⟪x, x⟫_ℝ)
        (InnerProductSpace.toDual ℝ (ParamSpace F) ((2 : ℝ) • θ)) θ := by
      have h := (hasFDerivAt_id θ).inner ℝ (hasFDerivAt_id θ)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [two_smul, real_inner_comm]
    have h2 := (h1.sub_const 1).const_smul (1 / 2 : ℝ)
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply]
      rw [unitNormConstraint_def, real_inner_self_eq_norm_sq, smul_eq_mul]; ring
    · ext v; simp
  exact hfd.hasGradientAt.gradient.trans
    ((InnerProductSpace.toDual ℝ (ParamSpace F)).symm_apply_apply θ)

/-- Augmented estimating map
`ℱ(θ, ν, ε') = (∇_θ CE(q* ‖ Q_{θ, ε'}) + ν ∇g(θ), g(θ))` for fixed scale constraint `g`. -/
noncomputable def augEstimatingMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (q_star : Mat K) (g : ParamSpace F → ℝ) (θ : ParamSpace F) (ν ε' : ℝ) :
    ParamSpace F × ℝ :=
  (gradient (fun θ' ↦ crossEntropy q_star (paramCondOp Φ a b θ' ε')) θ + ν • gradient g θ, g θ)

theorem augEstimatingMap_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (q_star : Mat K) (g : ParamSpace F → ℝ) (θ : ParamSpace F) (ν ε' : ℝ) :
    augEstimatingMap Φ a b q_star g θ ν ε' =
      (gradient (fun θ' ↦ crossEntropy q_star (paramCondOp Φ a b θ' ε')) θ + ν • gradient g θ,
        g θ) := by rfl

theorem gradient_crossEntropy_paramCondOp_self (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ_star : ParamSpace F) :
    gradient (fun θ' ↦ crossEntropy (paramCondOp Φ a b θ_star ε) (paramCondOp Φ a b θ' ε))
      θ_star = 0 := by
  let q_star := paramCondOp Φ a b θ_star ε
  have hq_pos : ∀ i j, 0 < q_star i j := fun i j ↦ by
    dsimp [q_star]; rw [paramCondOp_apply]
    exact div_pos (sinkhornPlan_pos (paramCost Φ θ_star) hab hε i j) (ha_pos_entry hab i)
  let L : Fin K → Fin K → ParamSpace F →L[ℝ] ℝ := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).comp
      (condJacobianCLM Φ a b θ_star ε)
  have hterm : ∀ i j, HasFDerivAt
      (fun θ' ↦ q_star i j * Real.log (paramCondOp Φ a b θ' ε i j)) (L i j) θ_star := by
    intro i j
    have hq_fd : HasFDerivAt (fun θ' ↦ paramCondOp Φ a b θ' ε i j) (L i j) θ_star :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).hasFDerivAt.comp θ_star
        (hasFDerivAt_vecParamCondOp Φ hab hε θ_star)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    refine ((hq_fd.log (hq_pos i j).ne').const_mul (q_star i j)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp only [q_star]
    simp only [smul_apply, smul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ (hq_pos i j).ne', one_mul]
  have hsum : HasFDerivAt
      (fun θ' ↦ crossEntropy q_star (paramCondOp Φ a b θ' ε))
      (-∑ i : Fin K, ∑ j : Fin K, L i j) θ_star := by
    have hfn : (fun θ' ↦ crossEntropy q_star (paramCondOp Φ a b θ' ε)) =
        fun θ' ↦ -∑ i : Fin K, ∑ j : Fin K,
          q_star i j * Real.log (paramCondOp Φ a b θ' ε i j) := by
      ext θ'; simp [crossEntropy_def]
    rw [hfn]
    exact (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).neg
  have hzero : (-∑ i : Fin K, ∑ j : Fin K, L i j) = 0 := by
    ext v
    simp only [neg_apply, sum_apply, L, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      condJacobianCLM_apply, rowScaleCLM_apply]
    have h0v : (0 : ParamSpace F →L[ℝ] ℝ) v = 0 := rfl
    rw [h0v, neg_eq_zero]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_div]
    have htan := mem_tangentSubspace_iff.mp (mem_vecTangentSubspace_iff.mp
      (planSensitivityCLM_mem_tangent a b (paramCost Φ θ_star) ε (featureCLM Φ v)))
    have hrow : ∑ j : Fin K,
        (planSensitivityCLM a b (paramCost Φ θ_star) ε (featureCLM Φ v)) (i, j) = 0 := by
      simpa only [← vecEquiv_symm_apply, Pi.zero_apply] using
        ((hasMarginals_def _ _ _).mp htan).1 i
    rw [hrow, zero_div]
  rw [hzero] at hsum
  rw [hsum.hasGradientAt.gradient, map_zero]

theorem augEstimatingMap_self_eq_zero (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (g : ParamSpace F → ℝ) (θ_star : ParamSpace F) (hg : g θ_star = 0) :
    augEstimatingMap Φ a b (paramCondOp Φ a b θ_star ε) g θ_star 0 ε = 0 := by
  rw [augEstimatingMap_def, gradient_crossEntropy_paramCondOp_self Φ hab hε θ_star,
    zero_smul, add_zero, hg]
  rfl

private theorem contDiffAt_augEstimatingMap (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (q_star : Mat K)
    (g : ParamSpace F → ℝ) (n : ℕ∞) {θ₀ : ParamSpace F} (ν₀ : ℝ)
    (hg : ContDiffAt ℝ (n + 1 : ℕ∞) g θ₀) :
    ContDiffAt ℝ n (fun p : ℝ × (ParamSpace F × ℝ) ↦
      augEstimatingMap Φ a b q_star g p.2.1 p.2.2 p.1) (ε₀, (θ₀, ν₀)) := by
  let G : ℝ × ParamSpace F → ℝ := fun u ↦ crossEntropy q_star (paramCondOp Φ a b u.2 u.1)
  have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G (ε₀, θ₀) := by
    have hvP : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : ℝ × ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ u.2) a b u.1))
        (ε₀, θ₀) := by
      have h0 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
          (-featureCLM Φ θ₀, ε₀) := by
        simpa only [vecEquiv_paramCost] using
          (contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec hab
            (c₀ := vecEquiv K (paramCost Φ θ₀)) hε₀).1
      have h1 := h0.comp (ε₀, θ₀)
        ((((-featureCLM Φ).contDiff.comp contDiff_snd).prodMk contDiff_fst).contDiffAt)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        dsimp; rw [neg_apply, ← vecEquiv_paramCost, (vecEquiv K).symm_apply_apply])
    have hG_eq : G = fun u : ℝ × ParamSpace F ↦
        -∑ i : Fin K, ∑ j : Fin K, q_star i j *
          Real.log (sinkhornPlan (paramCost Φ u.2) a b u.1 i j / a i) := by
      ext u; simp [G, crossEntropy_def, paramCondOp_apply]
    rw [hG_eq]
    refine ContDiffAt.neg (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_)
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.log ?_ ?_)
    · have hentry : (fun u : ℝ × ParamSpace F ↦
          sinkhornPlan (paramCost Φ u.2) a b u.1 i j / a i) =
          fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) (i, j)
            (vecEquiv K (sinkhornPlan (paramCost Φ u.2) a b u.1))) / a i := by
        ext u; simp [vecEquiv_apply]
      rw [hentry]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).contDiff.contDiffAt.comp
        (ε₀, θ₀) hvP).div_const (a i))
    · exact (div_pos (sinkhornPlan_pos (paramCost Φ θ₀) hab hε₀ i j) (ha_pos_entry hab i)).ne'
  have hgradG_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u : ℝ × ParamSpace F ↦ gradient (fun θ' ↦ G (u.1, θ')) u.2) (ε₀, θ₀) := by
    have hdiff_nhds : ∀ᶠ u : ℝ × ParamSpace F in 𝓝 (ε₀, θ₀), DifferentiableAt ℝ G u :=
      ((hG_cd.of_le (WithTop.coe_le_coe.mpr le_top : ((1 : ℕ∞) : WithTop ℕ∞) ≤ _)).eventually
        (by simp)).mono fun u hu ↦ hu.differentiableAt (by simp)
    have hev_eq : (fun u : ℝ × ParamSpace F ↦ gradient (fun θ' ↦ G (u.1, θ')) u.2) =ᶠ[𝓝 (ε₀, θ₀)]
        fun u ↦ (InnerProductSpace.toDual ℝ (ParamSpace F)).symm
          ((fderiv ℝ G u).comp (ContinuousLinearMap.inr ℝ ℝ (ParamSpace F))) := by
      filter_upwards [hdiff_nhds] with u hu
      have hinr : HasFDerivAt (fun x : ParamSpace F ↦ (u.1, x))
          (ContinuousLinearMap.inr ℝ ℝ (ParamSpace F)) u.2 :=
        ((hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      exact (hu.hasFDerivAt.comp u.2 hinr).hasGradientAt.gradient
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev_eq
    have hcomp_clm : ContDiff ℝ (⊤ : ℕ∞)
        (fun L : ℝ × ParamSpace F →L[ℝ] ℝ ↦
          (InnerProductSpace.toDual ℝ (ParamSpace F)).symm
            (L.comp (ContinuousLinearMap.inr ℝ ℝ (ParamSpace F)))) :=
      (InnerProductSpace.toDual ℝ (ParamSpace F)).symm.toContinuousLinearMap.contDiff.comp
        ((ContinuousLinearMap.compL ℝ (ParamSpace F) (ℝ × ParamSpace F) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (ParamSpace F))).contDiff
    exact (hcomp_clm.contDiffAt.comp (ε₀, θ₀)
      (hG_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hgradg_cd : ContDiffAt ℝ n (gradient g) θ₀ :=
    ((InnerProductSpace.toDual ℝ (ParamSpace F)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      θ₀ (hg.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_cd_n : ContDiffAt ℝ n g θ₀ := hg.of_le (WithTop.coe_le_coe.mpr le_self_add)
  have h1 : ContDiffAt ℝ n
      (fun p : ℝ × (ParamSpace F × ℝ) ↦ gradient (fun θ' ↦ G (p.1, θ')) p.2.1)
      (ε₀, (θ₀, ν₀)) :=
    ((hgradG_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (ε₀, (θ₀, ν₀))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hθ_cd : ContDiffAt ℝ n (fun p : ℝ × (ParamSpace F × ℝ) ↦ p.2.1) (ε₀, (θ₀, ν₀)) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hgrad_comp : ContDiffAt ℝ n (fun p : ℝ × (ParamSpace F × ℝ) ↦ gradient g p.2.1)
      (ε₀, (θ₀, ν₀)) :=
    (hgradg_cd.comp (ε₀, (θ₀, ν₀)) hθ_cd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : ContDiffAt ℝ n (fun p : ℝ × (ParamSpace F × ℝ) ↦ p.2.2 • gradient g p.2.1)
      (ε₀, (θ₀, ν₀)) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt.smul hgrad_comp
  have h3 : ContDiffAt ℝ n (fun p : ℝ × (ParamSpace F × ℝ) ↦ g p.2.1) (ε₀, (θ₀, ν₀)) :=
    hg_cd_n.comp (ε₀, (θ₀, ν₀)) hθ_cd
  exact (h1.add h2).prodMk h3

private theorem thm_T3b_ift_branch_aux (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (g : ParamSpace F → ℝ) (θ_star : ParamSpace F)
    (hg_cd : ContDiffAt ℝ 2 g θ_star) (hg0 : g θ_star = 0)
    (hinv : (fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b (paramCondOp Φ a b θ_star ε) g p.1 p.2 ε)
      (θ_star, 0)).IsInvertible) :
    let q_star := paramCondOp Φ a b θ_star ε
    let D_θν := fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b q_star g p.1 p.2 ε) (θ_star, 0)
    ∃ ψ : ℝ → ParamSpace F × ℝ,
      ψ ε = (θ_star, 0) ∧
      ContDiffAt ℝ 1 ψ ε ∧
      (∀ᶠ ε' in 𝓝 ε, augEstimatingMap Φ a b q_star g (ψ ε').1 (ψ ε').2 ε' = 0) ∧
      (∀ᶠ v : ℝ × (ParamSpace F × ℝ) in 𝓝 (ε, (θ_star, 0)),
        augEstimatingMap Φ a b q_star g v.2.1 v.2.2 v.1 = 0 ↔ ψ v.1 = v.2) ∧
      HasDerivAt ψ
        (-D_θν.inverse (deriv (fun ε' ↦ augEstimatingMap Φ a b q_star g θ_star 0 ε') ε)) ε := by
  intro q_star D_θν
  let F_aug : ℝ × (ParamSpace F × ℝ) → ParamSpace F × ℝ := fun v ↦
    augEstimatingMap Φ a b q_star g v.2.1 v.2.2 v.1
  have hF_cd : ContDiffAt ℝ (1 : ℕ∞) F_aug (ε, (θ_star, 0)) :=
    contDiffAt_augEstimatingMap Φ hab hε q_star g 1 0 hg_cd
  have hF_diff : DifferentiableAt ℝ F_aug (ε, (θ_star, 0)) :=
    hF_cd.differentiableAt (by simp)
  have h_inr : fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ParamSpace F × ℝ) = D_θν :=
    (hF_diff.hasFDerivAt.comp (θ_star, 0)
      (((hasFDerivAt_const ε (θ_star, 0)).prodMk (hasFDerivAt_id (θ_star, 0))).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp))).fderiv.symm
  have hinv_inr : (fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ParamSpace F × ℝ)).IsInvertible := h_inr ▸ hinv
  have h10 : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hF_cd.implicitFunction h10 hinv_inr
  have hF0 : F_aug (ε, (θ_star, 0)) = 0 :=
    augEstimatingMap_self_eq_zero Φ hab hε g θ_star hg0
  have h_inl : (fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
      ContinuousLinearMap.inl ℝ ℝ (ParamSpace F × ℝ)) 1 =
      deriv (fun ε' ↦ augEstimatingMap Φ a b q_star g θ_star 0 ε') ε := by
    have hcomp : HasDerivAt (fun ε' ↦ F_aug (ε', (θ_star, 0)))
        ((fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
          ContinuousLinearMap.inl ℝ ℝ (ParamSpace F × ℝ)) 1) ε :=
      (hF_diff.hasFDerivAt.comp_hasDerivAt ε
        (HasDerivAt.prodMk (hasDerivAt_id ε)
          (hasDerivAt_const ε (θ_star, (0 : ℝ))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.deriv.symm
  have hderiv : HasDerivAt ψ
      (-D_θν.inverse (deriv (fun ε' ↦ augEstimatingMap Φ a b q_star g θ_star 0 ε') ε)) ε := by
    have hd_eq : (-(fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ParamSpace F × ℝ)).inverse ∘L
        (fderiv ℝ F_aug (ε, (θ_star, 0)) ∘L
          ContinuousLinearMap.inl ℝ ℝ (ParamSpace F × ℝ))) 1 =
        -D_θν.inverse (deriv (fun ε' ↦ augEstimatingMap Φ a b q_star g θ_star 0 ε') ε) := by
      simp [h_inr, h_inl]
    exact hd_eq ▸ (hF_cd.hasStrictFDerivAt_implicitFunction h10 hinv_inr).hasFDerivAt.hasDerivAt
  refine ⟨ψ, hF_cd.implicitFunction_apply_self h10 hinv_inr,
    hF_cd.contDiffAt_implicitFunction h10 hinv_inr, ?_, ?_, hderiv⟩
  · simpa [F_aug, hF0] using hF_cd.eventually_apply_implicitFunction h10 hinv_inr
  · simpa [F_aug, hF0] using hF_cd.eventually_apply_eq_iff_implicitFunction h10 hinv_inr

/-- **Theorem 6.2 (`thm:T3b`, IFT branch existence, uniqueness & derivative)**: when the augmented
Jacobian `D_{(θ,ν)} ℱ(θ*, 0, ε)` is invertible and `g` is `C^2` with `g(θ*) = 0`, there exists a
unique local `C^1` branch `ε' ↦ (θ†(ε'), ν†(ε'))` solving `ℱ(θ†(ε'), ν†(ε'), ε') = 0` near `ε`
with `(θ†(ε), ν†(ε)) = (θ*, 0)` and
`d(θ†, ν†)/dε' = -[D_{(θ,ν)} ℱ]⁻¹ ∂_{ε'} ℱ`. -/
theorem thm_T3b_ift_branch (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (g : ParamSpace F → ℝ) (θ_star : ParamSpace F)
    (hg_cd : ContDiffAt ℝ 2 g θ_star) (hg0 : g θ_star = 0)
    (hinv : (fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b (paramCondOp Φ a b θ_star ε) g p.1 p.2 ε)
      (θ_star, 0)).IsInvertible) :
    let q_star := paramCondOp Φ a b θ_star ε
    let D_θν := fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b q_star g p.1 p.2 ε) (θ_star, 0)
    ∃ ψ : ℝ → ParamSpace F × ℝ,
      ψ ε = (θ_star, 0) ∧
      ContDiffAt ℝ 1 ψ ε ∧
      (∀ᶠ ε' in 𝓝 ε, augEstimatingMap Φ a b q_star g (ψ ε').1 (ψ ε').2 ε' = 0) ∧
      (∀ᶠ v : ℝ × (ParamSpace F × ℝ) in 𝓝 (ε, (θ_star, 0)),
        augEstimatingMap Φ a b q_star g v.2.1 v.2.2 v.1 = 0 ↔ ψ v.1 = v.2) ∧
      HasDerivAt ψ
        (-D_θν.inverse (deriv (fun ε' ↦ augEstimatingMap Φ a b q_star g θ_star 0 ε') ε)) ε :=
  thm_T3b_ift_branch_aux Φ hab hε g θ_star hg_cd hg0 hinv

/-- **Theorem 6.2 (`thm:T3b`, branch derivative identity)**: for any differentiable local branch
`ε' ↦ (θ†(ε'), ν†(ε'))` solving `ℱ(θ†(ε'), ν†(ε'), ε') = 0` near `ε'`,
`d(θ†, ν†)/dε' = -[D_{(θ,ν)} ℱ]⁻¹ ∂_{ε'} ℱ`. -/
theorem thm_T3b_branch_deriv (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    {ε' : ℝ} (hε' : 0 < ε') (q_star : Mat K) (g : ParamSpace F → ℝ)
    (θ_dag : ℝ → ParamSpace F) (ν_dag : ℝ → ℝ)
    (hg_cd : ContDiffAt ℝ 2 g (θ_dag ε'))
    (hsol : ∀ᶠ u in 𝓝 ε', augEstimatingMap Φ a b q_star g (θ_dag u) (ν_dag u) u = 0)
    (hdiff : DifferentiableAt ℝ (fun u ↦ (θ_dag u, ν_dag u)) ε')
    (hinv : (fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b q_star g p.1 p.2 ε') (θ_dag ε', ν_dag ε')).IsInvertible) :
    let D_θν := fderiv ℝ (fun p : ParamSpace F × ℝ ↦
      augEstimatingMap Φ a b q_star g p.1 p.2 ε') (θ_dag ε', ν_dag ε')
    deriv (fun u ↦ (θ_dag u, ν_dag u)) ε' =
      -D_θν.inverse (deriv (fun u ↦ augEstimatingMap Φ a b q_star g (θ_dag ε') (ν_dag ε') u) ε') :=
  by
  intro D_θν
  let F_aug : ℝ × (ParamSpace F × ℝ) → ParamSpace F × ℝ := fun v ↦
    augEstimatingMap Φ a b q_star g v.2.1 v.2.2 v.1
  have hF_diff : DifferentiableAt ℝ F_aug (ε', (θ_dag ε', ν_dag ε')) :=
    (contDiffAt_augEstimatingMap Φ hab hε' q_star g 1 (ν_dag ε') hg_cd).differentiableAt (by simp)
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 ε' := hasDerivAt_id ε'
  have hcomp : HasDerivAt (fun u ↦ F_aug (u, (θ_dag u, ν_dag u)))
      (fderiv ℝ F_aug (ε', (θ_dag ε', ν_dag ε'))
        (1, deriv (fun u ↦ (θ_dag u, ν_dag u)) ε')) ε' :=
    (hF_diff.hasFDerivAt.comp_hasDerivAt ε'
      (HasDerivAt.prodMk hid hdiff.hasDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsum_zero : fderiv ℝ F_aug (ε', (θ_dag ε', ν_dag ε'))
      (1, deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') = 0 :=
    hcomp.unique ((hasDerivAt_const ε' (0 : ParamSpace F × ℝ)).congr_of_eventuallyEq hsol)
  have hsplit : fderiv ℝ F_aug (ε', (θ_dag ε', ν_dag ε'))
      (1, deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') =
      deriv (fun u ↦ augEstimatingMap Φ a b q_star g (θ_dag ε') (ν_dag ε') u) ε' +
        D_θν (deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') := by
    have hdecomp : (1, deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') =
        (1, (0 : ParamSpace F × ℝ)) + ((0 : ℝ), deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') := by
      ext <;> simp
    rw [hdecomp, map_add]
    congr 1
    · exact ((hF_diff.hasFDerivAt.comp_hasDerivAt ε'
        (HasDerivAt.prodMk hid (hasDerivAt_const ε' (θ_dag ε', ν_dag ε')))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.symm
    · have hinr : HasFDerivAt (fun p : ParamSpace F × ℝ ↦ (ε', p))
          (ContinuousLinearMap.inr ℝ ℝ (ParamSpace F × ℝ)) (θ_dag ε', ν_dag ε') :=
        ((hasFDerivAt_const ε' (θ_dag ε', ν_dag ε')).prodMk (hasFDerivAt_id _)).congr_fderiv
          (ContinuousLinearMap.ext fun p ↦ by simp)
      have h2 := hF_diff.hasFDerivAt.comp (θ_dag ε', ν_dag ε') hinr
      exact (congr_arg (· (deriv (fun u ↦ (θ_dag u, ν_dag u)) ε')) h2.fderiv).symm
  obtain ⟨E, hE⟩ := hinv
  have hD_eq : D_θν (deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') =
      -deriv (fun u ↦ augEstimatingMap Φ a b q_star g (θ_dag ε') (ν_dag ε') u) ε' := by
    rw [hsplit] at hsum_zero; exact eq_neg_of_add_eq_zero_right hsum_zero
  have hD_inv : D_θν = ↑E := hE.symm
  rw [hD_inv] at hD_eq
  change E (deriv (fun u ↦ (θ_dag u, ν_dag u)) ε') =
    -deriv (fun u ↦ augEstimatingMap Φ a b q_star g (θ_dag ε') (ν_dag ε') u) ε' at hD_eq
  rw [hD_inv, ContinuousLinearMap.inverse_equiv]
  calc deriv (fun u ↦ (θ_dag u, ν_dag u)) ε'
      = E.symm (E (deriv (fun u ↦ (θ_dag u, ν_dag u)) ε')) := (E.symm_apply_apply _).symm
    _ = -E.symm (deriv (fun u ↦ augEstimatingMap Φ a b q_star g (θ_dag ε') (ν_dag ε') u) ε') := by
        rw [hD_eq, map_neg]

/-- **Theorem 6.2 (`thm:T3b`, total derivative of `q†(ε') = Q_{θ†(ε'), ε'}`)**:
`dq†/dε' = J_{θ†}(dθ†/dε') + ∂_{ε'} Q|_{θ†, ε'}`. -/
theorem thm_T3b_total_deriv_condOp (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    {ε' : ℝ} (hε' : 0 < ε') (θ_dag : ℝ → ParamSpace F)
    (hdiff : DifferentiableAt ℝ θ_dag ε') :
    let q_dag := fun u : ℝ ↦ paramCondOp Φ a b (θ_dag u) u
    HasDerivAt (fun u ↦ vecEquiv K (q_dag u))
        (condJacobianCLM Φ a b (θ_dag ε') ε' (deriv θ_dag ε') +
          vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b (θ_dag ε') u) ε')) ε' ∧
      deriv (fun u ↦ vecEquiv K (q_dag u)) ε' =
        condJacobianCLM Φ a b (θ_dag ε') ε' (deriv θ_dag ε') +
          vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b (θ_dag ε') u) ε') ∧
      deriv q_dag ε' =
        (vecEquiv K).symm (condJacobianCLM Φ a b (θ_dag ε') ε' (deriv θ_dag ε')) +
          deriv (fun u ↦ paramCondOp Φ a b (θ_dag ε') u) ε' := by
  intro q_dag
  let θ₀ := θ_dag ε'
  let π₀ := sinkhornPlan (paramCost Φ θ₀) a b ε'
  have hsfd := (contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec hab
    (c₀ := vecEquiv K (paramCost Φ θ₀)) hε').2.hasFDerivAt
  dsimp only [θ₀] at hsfd
  have hcost_deriv : HasDerivAt (fun u ↦ vecEquiv K (paramCost Φ (θ_dag u)))
      (-featureCLM Φ (deriv θ_dag ε')) ε' :=
    ((-featureCLM Φ).hasFDerivAt.comp_hasDerivAt ε' hdiff.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [vecEquiv_paramCost])
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 ε' := hasDerivAt_id ε'
  have hprod : HasDerivAt (fun u ↦ (vecEquiv K (paramCost Φ (θ_dag u)), u))
      (-featureCLM Φ (deriv θ_dag ε'), 1) ε' :=
    HasDerivAt.prodMk hcost_deriv hid
  have hcomp := hsfd.comp_hasDerivAt
    (f := fun u ↦ (vecEquiv K (paramCost Φ (θ_dag u)), u)) ε' hprod
  have hvec_q : HasDerivAt (fun u ↦ vecEquiv K (q_dag u))
      (condJacobianCLM Φ a b θ₀ ε' (deriv θ_dag ε') +
        vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε')) ε' := by
    have h1 := (rowScaleCLM a).hasFDerivAt.comp_hasDerivAt ε' hcomp
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp [q_dag]; rw [paramCondOp_def, rowScaleCLM_vecEquiv, (vecEquiv K).symm_apply_apply]
    · have hd : deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε' =
          condOp a ((vecEquiv K).symm (-planSensitivityCLM a b (paramCost Φ θ₀) ε'
            (vecEquiv K ((sinkhornPlan (paramCost Φ θ₀) a b ε').map Real.log)))) :=
        (hasDerivAt_paramCondOp_eps Φ hab hε' θ₀).deriv
      have heps : vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε') =
          rowScaleCLM a (-planSensitivityCLM a b (paramCost Φ θ₀) ε'
            (vecEquiv K (π₀.map Real.log))) := by
        rw [hd, ← rowScaleCLM_vecEquiv, (vecEquiv K).apply_symm_apply]
      rw [heps, condJacobianCLM_apply]
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        neg_apply, map_add, map_neg, (vecEquiv K).symm_apply_apply, θ₀, π₀]
      rw [show (ContinuousLinearMap.fst ℝ (VecMat K) ℝ) (-(featureCLM Φ) (deriv θ_dag ε'), 1) =
          -(featureCLM Φ) (deriv θ_dag ε') from rfl,
        show (ContinuousLinearMap.snd ℝ (VecMat K) ℝ) (-(featureCLM Φ) (deriv θ_dag ε'), 1) =
          (1 : ℝ) from rfl,
        one_smul]
      simp only [map_neg, neg_neg]
  have hmat_q : HasDerivAt q_dag
      ((vecEquiv K).symm (condJacobianCLM Φ a b θ₀ ε' (deriv θ_dag ε')) +
        deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε') ε' := by
    have h := (vecToMatCLM K).hasFDerivAt.comp_hasDerivAt ε' hvec_q
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      dsimp; rw [vecToMatCLM_apply, (vecEquiv K).symm_apply_apply])).congr_deriv ?_
    calc (vecToMatCLM K)
          (condJacobianCLM Φ a b θ₀ ε' (deriv θ_dag ε') +
            vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε'))
        = (vecEquiv K).symm (condJacobianCLM Φ a b θ₀ ε' (deriv θ_dag ε') +
            vecEquiv K (deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε')) := rfl
      _ = (vecEquiv K).symm (condJacobianCLM Φ a b θ₀ ε' (deriv θ_dag ε')) +
            deriv (fun u ↦ paramCondOp Φ a b θ₀ u) ε' := by
          rw [map_add, (vecEquiv K).symm_apply_apply]
  exact ⟨hvec_q, hvec_q.deriv, hmat_q.deriv⟩

/-- **Theorem 6.2 (`thm:T3b`, vanishing at `ε' = ε` and local linear bias bound)**:
when `q†(ε) = q*` and `‖dq†/dε'‖_F ≤ c` on a convex neighborhood `s ∈ 𝓝 ε`, the bias vanishes
at `ε' = ε` and satisfies `‖q†(ε') - q*‖_F ≤ c * |ε' - ε|` on `s`. -/
theorem thm_T3b_bias_vanishes_and_linear_bound (q_dag : ℝ → Mat K) (q_star : Mat K)
    (ε c : ℝ) (hq_self : q_dag ε = q_star)
    {s : Set ℝ} (hs_nhds : s ∈ 𝓝 ε) (hs_conv : Convex ℝ s)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ q_dag u)
    (hbound : ∀ u ∈ s, frobNorm (deriv q_dag u) ≤ c) :
    frobNorm (q_dag ε - q_star) = 0 ∧
      (∀ ε' ∈ s, frobNorm (q_dag ε' - q_star) ≤ c * |ε' - ε|) ∧
      (∀ᶠ ε' in 𝓝 ε, frobNorm (q_dag ε' - q_star) ≤ c * |ε' - ε|) := by
  have hvan : frobNorm (q_dag ε - q_star) = 0 := by
    rw [hq_self, sub_self, frobNorm_eq_zero_iff]
  let v_dag : ℝ → VecMat K := fun u ↦ vecEquiv K (q_dag u)
  have hv_hasDeriv : ∀ u ∈ s, HasDerivAt v_dag (vecEquiv K (deriv q_dag u)) u := fun u hu ↦
    ((vecEquivCLE K).hasFDerivAt.comp_hasDerivAt u (hdiff u hu).hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hv_diff : ∀ u ∈ s, DifferentiableAt ℝ v_dag u := fun u hu ↦
    (hv_hasDeriv u hu).differentiableAt
  have hv_bound : ∀ u ∈ s, ‖deriv v_dag u‖ ≤ c := fun u hu ↦ by
    rw [(hv_hasDeriv u hu).deriv, ← frobNorm_def]
    exact hbound u hu
  have hmvt : ∀ ε' ∈ s, frobNorm (q_dag ε' - q_star) ≤ c * |ε' - ε| := by
    intro ε' hε'
    have h := hs_conv.norm_image_sub_le_of_norm_deriv_le hv_diff hv_bound
      (mem_of_mem_nhds hs_nhds) hε'
    rw [← hq_self, ← Real.norm_eq_abs]
    simpa [v_dag, frobNorm_def, map_sub] using h
  exact ⟨hvan, hmvt, Filter.eventually_of_mem hs_nhds hmvt⟩

/-! ### Proposition 6.4 (`prop:bias_convex`): Local Minimum of the Entropic Bias Function -/

/-- Squared Frobenius entropic bias `B₂(ε') = ‖q†(ε') - q*‖_F²`. -/
noncomputable def entropicBiasSq (q_dag : ℝ → Mat K) (q_star : Mat K) (ε' : ℝ) : ℝ :=
  frobNormSq (q_dag ε' - q_star)

theorem entropicBiasSq_def (q_dag : ℝ → Mat K) (q_star : Mat K) (ε' : ℝ) :
    entropicBiasSq q_dag q_star ε' = frobNormSq (q_dag ε' - q_star) := by rfl

/-- **Proposition 6.4 (`prop:bias_convex`)**: when `q†(ε) = q*` and `q†` is twice differentiable
in a neighborhood of `ε`, `B₂'(ε) = 0`, `B₂''(ε) = 2 ‖dq†/dε'(ε)‖_F² ≥ 0`, and if
`dq†/dε'(ε) ≠ 0`, then `B₂''(ε) > 0` and `ε' = ε` is a strict local minimizer of both `B₂`
and the Frobenius-norm bias `ε' ↦ ‖q†(ε') - q*‖_F`. -/
theorem prop_bias_convex (q_dag : ℝ → Mat K) (q_star : Mat K) (ε : ℝ)
    (hq_self : q_dag ε = q_star)
    (hdiff1 : ∀ᶠ u in 𝓝 ε, DifferentiableAt ℝ q_dag u)
    (hdiff2 : DifferentiableAt ℝ (deriv q_dag) ε) :
    let B₂ := entropicBiasSq q_dag q_star
    deriv B₂ ε = 0 ∧
      deriv (deriv B₂) ε = 2 * frobNormSq (deriv q_dag ε) ∧
      0 ≤ deriv (deriv B₂) ε ∧
      (deriv q_dag ε ≠ 0 →
        0 < deriv (deriv B₂) ε ∧
        IsLocalMin B₂ ε ∧
        (∀ᶠ ε' in 𝓝[≠] ε, B₂ ε < B₂ ε') ∧
        IsLocalMin (fun ε' ↦ frobNorm (q_dag ε' - q_star)) ε ∧
        (∀ᶠ ε' in 𝓝[≠] ε, frobNorm (q_dag ε - q_star) < frobNorm (q_dag ε' - q_star))) := by
  intro B₂
  let v_dag : ℝ → VecMat K := fun u ↦ vecEquiv K (q_dag u)
  let v_star : VecMat K := vecEquiv K q_star
  have hv_self : v_dag ε - v_star = 0 := by simp [v_dag, v_star, hq_self]
  have hB₂_eq : ∀ u, B₂ u = ⟪v_dag u - v_star, v_dag u - v_star⟫_ℝ := fun u ↦ by
    change frobNormSq (q_dag u - q_star) = _
    rw [frobNormSq_def, real_inner_self_eq_norm_sq, map_sub]
  have hv_deriv1 : ∀ u, DifferentiableAt ℝ q_dag u →
      HasDerivAt (fun t ↦ v_dag t - v_star) (vecEquiv K (deriv q_dag u)) u := fun u hu ↦
    ((((vecEquivCLE K).hasFDerivAt.comp_hasDerivAt u hu.hasDerivAt).sub_const
      v_star).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hB₂_hasDeriv : ∀ u, DifferentiableAt ℝ q_dag u →
      HasDerivAt B₂ (2 * ⟪v_dag u - v_star, vecEquiv K (deriv q_dag u)⟫_ℝ) u := by
    intro u hu
    have h := (hv_deriv1 u hu).inner ℝ (hv_deriv1 u hu)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hB₂_eq t)).congr_deriv
      ?_
    rw [real_inner_comm (vecEquiv K (deriv q_dag u)) (v_dag u - v_star), two_mul]
  have hB₂_deriv1 : deriv B₂ ε = 0 := by
    rw [(hB₂_hasDeriv ε hdiff1.self_of_nhds).deriv, hv_self, inner_zero_left, mul_zero]
  have hB₂_deriv_ev : deriv B₂ =ᶠ[𝓝 ε]
      fun u ↦ 2 * ⟪v_dag u - v_star, vecEquiv K (deriv q_dag u)⟫_ℝ := by
    filter_upwards [hdiff1] with u hu
    exact (hB₂_hasDeriv u hu).deriv
  have hdv_deriv : HasDerivAt (fun u ↦ vecEquiv K (deriv q_dag u))
      (vecEquiv K (deriv (deriv q_dag) ε)) ε :=
    ((vecEquivCLE K).hasFDerivAt.comp_hasDerivAt ε hdiff2.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hB₂_hasDeriv2 : HasDerivAt (deriv B₂) (2 * frobNormSq (deriv q_dag ε)) ε := by
    have h := ((hv_deriv1 ε hdiff1.self_of_nhds).inner ℝ hdv_deriv).const_mul 2
    refine (h.congr_of_eventuallyEq hB₂_deriv_ev).congr_deriv ?_
    rw [hv_self, inner_zero_left, zero_add, real_inner_self_eq_norm_sq, frobNormSq_def]
  have hB₂_deriv2 : deriv (deriv B₂) ε = 2 * frobNormSq (deriv q_dag ε) :=
    hB₂_hasDeriv2.deriv
  refine ⟨hB₂_deriv1, hB₂_deriv2,
    hB₂_deriv2 ▸ mul_nonneg zero_le_two (frobNormSq_nonneg _), fun hne ↦ ?_⟩
  have hpos2 : 0 < 2 * frobNormSq (deriv q_dag ε) :=
    mul_pos zero_lt_two
      ((frobNormSq_nonneg _).lt_of_ne' (fun h0 ↦ hne (frobNormSq_eq_zero_iff.mp h0)))
  have hslope_ev : ∀ᶠ u in 𝓝[≠] ε, 0 < slope (deriv B₂) ε u :=
    (hasDerivAt_iff_tendsto_slope.mp hB₂_hasDeriv2).eventually (eventually_gt_nhds hpos2)
  have hboth : ∀ᶠ u in 𝓝 ε, DifferentiableAt ℝ q_dag u ∧ (u ≠ ε → 0 < slope (deriv B₂) ε u) :=
    hdiff1.and (eventually_nhdsWithin_iff.mp hslope_ev)
  obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp hboth
  have hstrict_ne : ∀ᶠ ε' in 𝓝[≠] ε, B₂ ε < B₂ ε' := by
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds ε hr_pos) fun ε' hε' hne_ε ↦ ?_
    have hdiff_ball : ∀ u ∈ Metric.ball ε r, DifferentiableAt ℝ B₂ u := fun u hu ↦
      (hB₂_hasDeriv u (hr hu).1).differentiableAt
    rcases lt_or_gt_of_ne hne_ε with hlt | hgt
    · have hsub_ball : ∀ u ∈ Set.Icc ε' ε, u ∈ Metric.ball ε r := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hε'_ball := Metric.mem_ball.mp hε'
        rw [Real.dist_eq, abs_lt] at hε'_ball
        exact ⟨by linarith [hu.1, hε'_ball.1], by linarith [hu.2]⟩
      have hcont : ContinuousOn B₂ (Set.Icc ε' ε) := fun u hu ↦
        (hdiff_ball u (hsub_ball u hu)).continuousAt.continuousWithinAt
      have hderiv : ∀ u ∈ Set.Ioo ε' ε, HasDerivAt B₂ (deriv B₂ u) u := fun u hu ↦
        (hdiff_ball u (hsub_ball u ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope B₂ (deriv B₂) hlt hcont hderiv
      have hc_sl := (hr (hsub_ball c ⟨hc.1.le, hc.2.le⟩)).2 hc.2.ne
      rw [slope_def_field, hB₂_deriv1, sub_zero, div_pos_iff] at hc_sl
      have hc_neg : deriv B₂ c < 0 := by
        rcases hc_sl with ⟨_, hpos⟩ | ⟨hneg, _⟩
        · linarith [hc.2]
        · exact hneg
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hc_neg
      exact hc_neg
    · have hsub_ball : ∀ u ∈ Set.Icc ε ε', u ∈ Metric.ball ε r := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hε'_ball := Metric.mem_ball.mp hε'
        rw [Real.dist_eq, abs_lt] at hε'_ball
        exact ⟨by linarith [hu.1], by linarith [hu.2, hε'_ball.2]⟩
      have hcont : ContinuousOn B₂ (Set.Icc ε ε') := fun u hu ↦
        (hdiff_ball u (hsub_ball u hu)).continuousAt.continuousWithinAt
      have hderiv : ∀ u ∈ Set.Ioo ε ε', HasDerivAt B₂ (deriv B₂ u) u := fun u hu ↦
        (hdiff_ball u (hsub_ball u ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope B₂ (deriv B₂) hgt hcont hderiv
      have hc_sl := (hr (hsub_ball c ⟨hc.1.le, hc.2.le⟩)).2 hc.1.ne'
      rw [slope_def_field, hB₂_deriv1, sub_zero, div_pos_iff] at hc_sl
      have hc_pos : 0 < deriv B₂ c := by
        rcases hc_sl with ⟨hpos, _⟩ | ⟨_, hneg⟩
        · exact hpos
        · linarith [hc.1]
      rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hc_pos
      exact hc_pos
  have hmin_B₂ : IsLocalMin B₂ ε := by
    rw [IsLocalMin, IsMinFilter, ← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨hstrict_ne.mono fun _ h ↦ h.le, by simp⟩
  have hstrict_norm : ∀ᶠ ε' in 𝓝[≠] ε,
      frobNorm (q_dag ε - q_star) < frobNorm (q_dag ε' - q_star) := by
    filter_upwards [hstrict_ne] with ε' hlt
    have hsq : frobNorm (q_dag ε - q_star) ^ 2 < frobNorm (q_dag ε' - q_star) ^ 2 := by
      simpa only [sq_frobNorm, ← entropicBiasSq_def] using hlt
    exact lt_of_pow_lt_pow_left₀ 2 (frobNorm_nonneg _) hsq
  have hmin_norm : IsLocalMin (fun ε' ↦ frobNorm (q_dag ε' - q_star)) ε := by
    rw [IsLocalMin, IsMinFilter, ← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨hstrict_norm.mono fun _ h ↦ h.le, by simp⟩
  exact ⟨hB₂_deriv2 ▸ hpos2, hmin_B₂, hstrict_ne, hmin_norm, hstrict_norm⟩

/-- **Proposition 6.4 (`prop:bias_convex`, `C^2` formulation)**: if `q†(ε) = q*` and `q†` is
`C^2` at `ε`, then `B₂'(ε) = 0`, `B₂''(ε) = 2 ‖dq†/dε'(ε)‖_F² ≥ 0`, and `dq†/dε'(ε) ≠ 0`
implies strict local minimality of both `B₂` and `ε' ↦ ‖q†(ε') - q*‖_F` at `ε`. -/
theorem prop_bias_convex_of_contDiffAt (q_dag : ℝ → Mat K) (q_star : Mat K) (ε : ℝ)
    (hq_self : q_dag ε = q_star) (hcd : ContDiffAt ℝ 2 q_dag ε) :
    let B₂ := entropicBiasSq q_dag q_star
    deriv B₂ ε = 0 ∧
      deriv (deriv B₂) ε = 2 * frobNormSq (deriv q_dag ε) ∧
      0 ≤ deriv (deriv B₂) ε ∧
      (deriv q_dag ε ≠ 0 →
        0 < deriv (deriv B₂) ε ∧
        IsLocalMin B₂ ε ∧
        (∀ᶠ ε' in 𝓝[≠] ε, B₂ ε < B₂ ε') ∧
        IsLocalMin (fun ε' ↦ frobNorm (q_dag ε' - q_star)) ε ∧
        (∀ᶠ ε' in 𝓝[≠] ε, frobNorm (q_dag ε - q_star) < frobNorm (q_dag ε' - q_star))) := by
  let v_dag : ℝ → VecMat K := fun u ↦ vecEquiv K (q_dag u)
  have hv_cd : ContDiffAt ℝ 2 v_dag ε := (matToVecCLM K).contDiff.contDiffAt.comp ε hcd
  have hdiff1 : ∀ᶠ u in 𝓝 ε, DifferentiableAt ℝ q_dag u :=
    ((hcd.of_le (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun u hu ↦ hu.differentiableAt (by simp)
  have hv_fd_cd : ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) (fderiv ℝ v_dag) ε :=
    hv_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hdv_eq : (fun u ↦ vecEquiv K (deriv q_dag u)) = fun u ↦ fderiv ℝ v_dag u 1 := by
    ext u
    by_cases hu : DifferentiableAt ℝ q_dag u
    · have hd : HasDerivAt v_dag (vecEquiv K (deriv q_dag u)) u :=
        ((matToVecCLM K).hasFDerivAt.comp_hasDerivAt u hu.hasDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [← hd.deriv]; rfl
    · have hvu : ¬DifferentiableAt ℝ v_dag u := fun h ↦ by
        have hq : DifferentiableAt ℝ q_dag u :=
          (((vecToMatCLM K).hasFDerivAt.comp_hasDerivAt u h.hasDerivAt).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by
              dsimp [v_dag]; rw [vecToMatCLM_apply,
                (vecEquiv K).symm_apply_apply])).differentiableAt
        exact hu hq
      rw [deriv_zero_of_not_differentiableAt hu, map_zero,
        ← deriv_zero_of_not_differentiableAt hvu]; rfl
  have hdv_diff : DifferentiableAt ℝ (fun u ↦ fderiv ℝ v_dag u 1) ε :=
    (hv_fd_cd.differentiableAt (by simp)).clm_apply (differentiableAt_const (1 : ℝ))
  have hdiff2 : DifferentiableAt ℝ (deriv q_dag) ε := by
    have h2 : DifferentiableAt ℝ (fun u ↦ vecToMatCLM K (fderiv ℝ v_dag u 1)) ε :=
      (vecToMatCLM K).differentiableAt.comp ε hdv_diff
    have heq : (fun u ↦ vecToMatCLM K (fderiv ℝ v_dag u 1)) = deriv q_dag := by
      ext u i j
      have h := congr_arg (vecEquiv K).symm (congr_fun hdv_eq u)
      simpa [vecToMatCLM_apply] using (congr_fun (congr_fun h i) j).symm
    exact heq ▸ h2
  exact prop_bias_convex q_dag q_star ε hq_self hdiff1 hdiff2

/-! ### Non-Degenerate Joint Intended-Domain Witness -/

/-- Unconditional non-degenerate `2 × 2`, `F = 1` witness jointly inhabiting the positive
marginals, off-gauge full-rank Gram positivity, compact convex domain strong monotonicity, and
invertible augmented estimating-equation Jacobian of Section 6. -/
theorem exists_wellPosedness_joint_witness :
    ∃ (a b : Fin 2 → ℝ) (ε : ℝ) (Φ : Fin 1 → Mat 2)
      (K_set : Set (ParamSpace 1)) (θ_star : ParamSpace 1),
      IsPositiveMarginalPair a b ∧
      0 < ε ∧
      IsFullRankOffGauge Φ ∧
      offGaugeSubspace Φ ≠ ⊥ ∧
      0 < (cleanedGram Φ).lambdaMin ∧
      0 < lambdaMinPos Φ ∧
      IsCompact K_set ∧
      Convex ℝ K_set ∧
      K_set.Nonempty ∧
      0 < sInf ((fun θ ↦ planMin (sinkhornPlan (paramCost Φ θ) a b ε)) '' K_set) ∧
      0 < sInf ((fun θ ↦ minSingularValue (momentJacobianCLM Φ a b θ ε)) '' K_set) ∧
      unitNormConstraint θ_star = 0 ∧
      augEstimatingMap Φ a b (paramCondOp Φ a b θ_star ε) unitNormConstraint θ_star 0 ε = 0 ∧
      (fderiv ℝ (fun p : ParamSpace 1 × ℝ ↦
        augEstimatingMap Φ a b (paramCondOp Φ a b θ_star ε) unitNormConstraint p.1 p.2 ε)
        (θ_star, 0)).IsInvertible := by
  let Φ : Fin 1 → Mat 2 := fun _ ↦ symmTwoCost 1
  let K_set : Set (ParamSpace 1) := Metric.closedBall 0 1
  let θ_star : ParamSpace 1 := EuclideanSpace.single 0 1
  have hab := isPositiveMarginalPair_unifTwo
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have hcf0 : cleanedFeature Φ 0 =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, tangentProj_apply, Fin.sum_univ_two] <;> norm_num
  have hgram : cleanedGram Φ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [cleanedGram_apply, hcf0, frobInner_eq_sum, Fin.sum_univ_two]; norm_num
  have hfull : IsFullRankOffGauge Φ := by
    rw [← cleanedGram_posDef_iff, hgram]; exact Matrix.PosDef.one
  have hne_sub : offGaugeSubspace Φ ≠ ⊥ := by
    rw [offGaugeSubspace_def, isFullRankOffGauge_iff.mp hfull, Submodule.bot_orthogonal_eq_top]
    exact top_ne_bot
  have hlam_pos : 0 < (cleanedGram Φ).lambdaMin := by
    rw [hgram, Matrix.lambdaMin_one]; exact zero_lt_one
  have hlamPos_pos : 0 < lambdaMinPos Φ := lambdaMinPos_pos Φ hne_sub
  have hK_comp : IsCompact K_set := isCompact_closedBall 0 1
  have hK_conv : Convex ℝ K_set := convex_closedBall 0 1
  have hK_ne : K_set.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨hpi_pos, _, hγ_pos, _⟩ := thm_T3_local Φ hab hε hfull hK_comp hK_conv hK_ne
  have hg0 : unitNormConstraint θ_star = 0 := by
    have hn : ‖θ_star‖ = 1 := by simp [θ_star]
    simp [unitNormConstraint_def, hn]
  have haug0 := augEstimatingMap_self_eq_zero Φ hab hε unitNormConstraint θ_star hg0
  let q_star := paramCondOp Φ unifTwo unifTwo θ_star 1
  let F_aug := fun p : ParamSpace 1 × ℝ ↦
    augEstimatingMap Φ unifTwo unifTwo q_star unitNormConstraint p.1 p.2 1
  have hF_diff : DifferentiableAt ℝ F_aug (θ_star, 0) :=
    ((contDiffAt_augEstimatingMap Φ hab hε q_star unitNormConstraint 1 0
      (contDiff_unitNormConstraint.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).comp
      (θ_star, 0)
      ((contDiffAt_const (c := (1 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  let D := fderiv ℝ F_aug (θ_star, 0)
  have hD_snd : ∀ v : ParamSpace 1, (D (v, 0)).2 = ⟪θ_star, v⟫_ℝ := by
    intro v
    have hcomp := (ContinuousLinearMap.snd ℝ (ParamSpace 1) ℝ).hasFDerivAt.comp (θ_star, 0)
      hF_diff.hasFDerivAt
    have hg_fd : HasFDerivAt (fun p : ParamSpace 1 × ℝ ↦ unitNormConstraint p.1)
        ((InnerProductSpace.toDual ℝ (ParamSpace 1) θ_star).comp
          (ContinuousLinearMap.fst ℝ (ParamSpace 1) ℝ)) (θ_star, 0) := by
      have hgrad := (contDiff_unitNormConstraint.differentiable (by simp) θ_star).hasGradientAt
      rw [gradient_unitNormConstraint] at hgrad
      exact hgrad.hasFDerivAt.comp (θ_star, 0)
        (ContinuousLinearMap.fst ℝ (ParamSpace 1) ℝ).hasFDerivAt
    simpa using DFunLike.congr_fun (hcomp.unique hg_fd) (v, 0)
  have hD_01 : D (0, 1) = (θ_star, 0) := by
    have hcomp : HasDerivAt (fun ν : ℝ ↦ F_aug (θ_star, ν)) (D (0, 1)) 0 :=
      (hF_diff.hasFDerivAt.comp_hasDerivAt (f := fun ν : ℝ ↦ (θ_star, ν)) 0
        (HasDerivAt.prodMk (hasDerivAt_const 0 θ_star) (hasDerivAt_id 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hline : HasDerivAt (fun ν : ℝ ↦
        (gradient (fun θ' ↦ crossEntropy q_star (paramCondOp Φ unifTwo unifTwo θ' 1)) θ_star +
          ν • θ_star, unitNormConstraint θ_star)) (θ_star, 0) 0 := by
      simpa using HasDerivAt.prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const θ_star).const_add
          (gradient (fun θ' ↦ crossEntropy q_star (paramCondOp Φ unifTwo unifTwo θ' 1))
            θ_star))
        (hasDerivAt_const (0 : ℝ) (unitNormConstraint θ_star))
    have heq_fn : (fun ν : ℝ ↦ F_aug (θ_star, ν)) = fun ν : ℝ ↦
        (gradient (fun θ' ↦ crossEntropy q_star (paramCondOp Φ unifTwo unifTwo θ' 1)) θ_star +
          ν • θ_star, unitNormConstraint θ_star) := by
      ext ν <;> simp [F_aug, augEstimatingMap_def, gradient_unitNormConstraint]
    exact (heq_fn ▸ hcomp).unique hline
  have hinj : Function.Injective D := by
    change Function.Injective D.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, ν⟩ hker
    have hker' : D (v, ν) = 0 := hker
    have hv_decomp : (v, ν) = (v, 0) + ν • (0, (1 : ℝ)) := by ext <;> simp
    have hD_decomp : D (v, ν) = D (v, 0) + ν • (θ_star, 0) := by
      rw [hv_decomp, map_add, map_smul, hD_01]
    have h2 : (D (v, ν)).2 = 0 := congr_arg Prod.snd hker'
    rw [hD_decomp] at h2
    change (D (v, 0)).2 + ν * 0 = 0 at h2
    rw [mul_zero, add_zero, hD_snd v] at h2
    have hv0 : v = 0 := by
      ext i; fin_cases i; simpa [θ_star, PiLp.inner_apply] using h2
    subst hv0
    have h1 : (D (0, ν)).1 = 0 := congr_arg Prod.fst hker'
    rw [hD_decomp] at h1
    change (D 0 + ν • (θ_star, 0)).1 = 0 at h1
    rw [map_zero, zero_add] at h1
    change ν • θ_star = 0 at h1
    have hν0 : ν = 0 := by
      have := congr_arg (fun x : ParamSpace 1 ↦ x 0) h1
      simpa [θ_star] using this
    subst hν0; rfl
  have hbij : Function.Bijective D.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let E : (ParamSpace 1 × ℝ) ≃L[ℝ] (ParamSpace 1 × ℝ) :=
    { LinearEquiv.ofBijective D.toLinearMap hbij with
      continuous_toFun := D.continuous
      continuous_invFun :=
        (LinearEquiv.ofBijective D.toLinearMap
          hbij).symm.toLinearMap.continuous_of_finiteDimensional }
  exact ⟨unifTwo, unifTwo, 1, Φ, K_set, θ_star, hab, hε, hfull, hne_sub, hlam_pos, hlamPos_pos,
    hK_comp, hK_conv, hK_ne, hpi_pos, hγ_pos, hg0, haug0, ⟨E, rfl⟩⟩

end Papers.arxiv_2608_13201
