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


public import Papers.arxiv_2608_13201.SinkhornLinearization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness and Implicit Differentiation of the Sinkhorn Plan

Implicit-function smoothness of the entropic OT Sinkhorn plan in both cost `C` and regularization
`ε > 0`, exact Fréchet derivative in `C`, and regularization differentiability with Frobenius-norm
bounds for `arXiv:2608.13201v1` under standard Lean axioms.

## Main declarations
- `contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec`, `contDiffAt_sinkhornPlan`,
  `contDiff_sinkhornPlan_cost`, `continuous_sinkhornPlan_paramCost`.
- `hasFDerivAt_vecSinkhorn_cost_vec`, `hasFDerivAt_vecSinkhorn_cost`,
  `hasDerivAt_vecSinkhorn_eps`, `hasDerivAt_sinkhornPlan_eps`,
  `frobNorm_deriv_sinkhornPlan_eps_le`.

## Source correspondence
- `sections/sinkhorn_linearization.tex`: IFT smoothness and Fréchet derivative `(35)`
  (14–64, 124–156).
- `sections/t3_wellposedness.tex`: Proposition 6.3 (`prop:eps_diff`, 106–123).
-/
public section
namespace Papers.arxiv_2608_13201
open Matrix
open scoped InnerProductSpace MatrixOrder Matrix.Norms.Elementwise
local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ
variable {F K d : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε : ℝ} {π : Mat K} {Φ : Fin F → Mat K}

private noncomputable def logVec (y : VecMat K) : VecMat K :=
  ∑ p : Fin K × Fin K, Real.log (y p) • EuclideanSpace.single p 1

private theorem logVec_apply (y : VecMat K) (p : Fin K × Fin K) :
    logVec y p = Real.log (y p) := by
  simp [logVec, Pi.single_apply]

private theorem logVec_vecEquiv (M : Mat K) :
    logVec (vecEquiv K M) = vecEquiv K (M.map Real.log) := by
  ext p; simp [logVec_apply]

private theorem contDiffAt_logVec {y : VecMat K} (hy : ∀ p, y p ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) logVec y := by
  unfold logVec
  refine ContDiffAt.sum fun p _ ↦ ?_
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : VecMat K ↦ z p) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) p : VecMat K →L[ℝ] ℝ).contDiff.contDiffAt
  exact (hp.log (hy p)).smul contDiffAt_const

private theorem hasFDerivAt_logVec {M : Mat K} (hM : ∀ i j, 0 < M i j) :
    HasFDerivAt logVec (invPlanDiagCLM M) (vecEquiv K M) := by
  have hsum : HasFDerivAt logVec
      (∑ p : Fin K × Fin K, ((1 / M p.1 p.2) •
        (EuclideanSpace.proj (𝕜 := ℝ) p : VecMat K →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single p (1 : ℝ))) (vecEquiv K M) := by
    unfold logVec
    refine HasFDerivAt.fun_sum fun p _ ↦ ?_
    have hp : HasFDerivAt (fun z : VecMat K ↦ z p)
        (EuclideanSpace.proj (𝕜 := ℝ) p : VecMat K →L[ℝ] ℝ) (vecEquiv K M) :=
      (EuclideanSpace.proj (𝕜 := ℝ) p : VecMat K →L[ℝ] ℝ).hasFDerivAt
    have hm0 : vecEquiv K M p ≠ 0 := by rw [vecEquiv_apply]; exact (hM p.1 p.2).ne'
    have hlog : HasFDerivAt (fun z : VecMat K ↦ Real.log (z p))
        ((1 / M p.1 p.2) • (EuclideanSpace.proj (𝕜 := ℝ) p : VecMat K →L[ℝ] ℝ)) (vecEquiv K M) :=
      by simpa [one_div] using hp.log hm0
    exact hlog.smul_const (EuclideanSpace.single p (1 : ℝ))
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  ext p; simp [sum_apply, Pi.single_apply, div_eq_inv_mul]

private theorem contDiffAt_and_hasStrictFDerivAt_aux (hab : IsPositiveMarginalPair a b)
    (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K)
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K)
    {c₀ : VecMat K} {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
        (c₀, ε₀) ∧
      HasStrictFDerivAt
        (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
        ((-planSensitivityCLM a b ((vecEquiv K).symm c₀) ε₀).comp
          (ContinuousLinearMap.fst ℝ (VecMat K) ℝ +
            (ContinuousLinearMap.snd ℝ (VecMat K) ℝ).smulRight
              (vecEquiv K ((sinkhornPlan ((vecEquiv K).symm c₀) a b ε₀).map Real.log))))
        (c₀, ε₀) := by
  have : NeZero K := hab.neZero_K
  let C₀ := (vecEquiv K).symm c₀
  let π₀ := sinkhornPlan C₀ a b ε₀
  let x₀ := vecEquiv K π₀
  have hπ₀_pos : ∀ i j, 0 < π₀ i j := sinkhornPlan_pos C₀ hab hε₀
  have hx₀_ne : ∀ p : Fin K × Fin K, x₀ p ≠ 0 := fun p ↦ by
    have hp : x₀ p = π₀ p.1 p.2 := vecEquiv_apply K π₀ p
    exact hp ▸ (hπ₀_pos p.1 p.2).ne'
  let kkt : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ B.toContinuousLinearMap.adjoint (u.1.1 + u.1.2 • logVec (x₀ + B u.2))
  let u₀ : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) := ((c₀, ε₀), 0)
  have haff : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ x₀ + B u.2) :=
    contDiff_const.add (B.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hkkt_cd : ContDiffAt ℝ (⊤ : ℕ∞) kkt u₀ := by
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ logVec (x₀ + B u.2)) u₀ :=
      (contDiffAt_logVec (by simpa [u₀] using hx₀_ne)).comp u₀ haff.contDiffAt
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ u.1.1) u₀ :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ u.1.2) u₀ :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    exact B.toContinuousLinearMap.adjoint.contDiff.contDiffAt.comp u₀ (h1.add (h2.smul hlog))
  let f₁ : VecMat K × ℝ →L[ℝ] VecMat K :=
    ContinuousLinearMap.fst ℝ (VecMat K) ℝ +
      (ContinuousLinearMap.snd ℝ (VecMat K) ℝ).smulRight (logVec x₀)
  have hkkt_fd : HasFDerivAt kkt
      (B.toContinuousLinearMap.adjoint.comp (f₁.comp
        (ContinuousLinearMap.fst ℝ (VecMat K × ℝ) (EuclideanSpace ℝ (Fin d))) +
        ε₀ • (invPlanDiagCLM π₀).comp (B.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (VecMat K × ℝ) (EuclideanSpace ℝ (Fin d)))))) u₀ := by
    have hlog_fd : HasFDerivAt
        (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ logVec (x₀ + B u.2))
        ((invPlanDiagCLM π₀).comp (B.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ _ _))) u₀ := by
      have hin : HasFDerivAt
          (fun u : (VecMat K × ℝ) × EuclideanSpace ℝ (Fin d) ↦ x₀ + B u.2)
          (B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)) u₀ :=
        (B.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (VecMat K × ℝ)
            (EuclideanSpace ℝ (Fin d)))).hasFDerivAt.const_add
          x₀
      have hlog0 : HasFDerivAt logVec (invPlanDiagCLM π₀) (x₀ + B u₀.2) := by
        rw [show x₀ + B u₀.2 = vecEquiv K π₀ by simp [u₀, x₀]]
        exact hasFDerivAt_logVec hπ₀_pos
      exact hlog0.comp u₀ hin
    have h1 := (ContinuousLinearMap.fst ℝ (VecMat K) ℝ).comp
      (ContinuousLinearMap.fst ℝ (VecMat K × ℝ) _) |>.hasFDerivAt (x := u₀)
    have h2 := (ContinuousLinearMap.snd ℝ (VecMat K) ℝ).comp
      (ContinuousLinearMap.fst ℝ (VecMat K × ℝ) _) |>.hasFDerivAt (x := u₀)
    have hinner := h1.add (h2.smul hlog_fd)
    refine (B.toContinuousLinearMap.adjoint.hasFDerivAt.comp u₀ hinner).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨⟨dc, de⟩, dz⟩ ↦ by simp [f₁, u₀]; abel
  have hf_inr : fderiv ℝ kkt u₀ ∘L ContinuousLinearMap.inr ℝ (VecMat K × ℝ) _ =
      (restrictedHessianCLE B π₀ ε₀ hε₀ hπ₀_pos).toContinuousLinearMap := by
    rw [hkkt_fd.fderiv]; exact ContinuousLinearMap.ext fun z ↦ by simp [restrictedHessianCLM_apply]
  have hf_inl : fderiv ℝ kkt u₀ ∘L ContinuousLinearMap.inl ℝ (VecMat K × ℝ) _ =
      B.toContinuousLinearMap.adjoint.comp f₁ := by
    rw [hkkt_fd.fderiv]; exact ContinuousLinearMap.ext fun p ↦ by simp
  have hinv₂ : (fderiv ℝ kkt u₀ ∘L ContinuousLinearMap.inr ℝ (VecMat K × ℝ) _).IsInvertible :=
    hf_inr ▸ ⟨restrictedHessianCLE B π₀ ε₀ hε₀ hπ₀_pos, rfl⟩
  have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let g := hkkt_cd.implicitFunction hpn hinv₂
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (c₀, ε₀) :=
    hkkt_cd.contDiffAt_implicitFunction hpn hinv₂
  have hg_self : g (c₀, ε₀) = 0 := hkkt_cd.implicitFunction_apply_self hpn hinv₂
  have hkkt_u0 : kkt u₀ = 0 := by
    have htp := tangentProj_add_log_sinkhornPlan C₀ hab hε₀
    have hc₀ : c₀ + ε₀ • logVec x₀ = vecEquiv K (C₀ + ε₀ • π₀.map Real.log) := by
      rw [map_add, map_smul, logVec_vecEquiv]; simp [C₀]
    have h0 : B (kkt u₀) = 0 := by
      dsimp [kkt, u₀]; rw [B.map_zero, add_zero, hc₀, ← B.coe_toContinuousLinearMap,
        ← ContinuousLinearMap.comp_apply, comp_adjoint_eq_vecTangentProjCLM B hB,
        vecTangentProjCLM_vecEquiv, htp, map_zero]
    exact B.injective (by simpa using h0)
  have hev_eq : (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
      =ᶠ[nhds (c₀, ε₀)] (fun p ↦ x₀ + B (g p)) := by
    have hev_kkt := hkkt_cd.eventually_apply_implicitFunction hpn hinv₂
    have hev_eps : ∀ᶠ p : VecMat K × ℝ in nhds (c₀, ε₀), 0 < p.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hε₀)
    have hev_pos : ∀ᶠ p : VecMat K × ℝ in nhds (c₀, ε₀), ∀ idx, 0 < (x₀ + B (g p)) idx := by
      rw [Filter.eventually_all]; intro idx
      have hcont : ContinuousAt (fun p : VecMat K × ℝ ↦ (x₀ + B (g p)) idx) (c₀, ε₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx : VecMat K →L[ℝ] ℝ).continuous.continuousAt.comp
          (continuousAt_const.add (B.continuous.continuousAt.comp hg_cd.continuousAt))
      exact hcont.preimage_mem_nhds
        (Ioi_mem_nhds (by simpa [hg_self, x₀] using hπ₀_pos idx.1 idx.2))
    filter_upwards [hev_kkt, hev_eps, hev_pos] with p hp_kkt hp_eps hp_pos
    let q : Mat K := (vecEquiv K).symm (x₀ + B (g p))
    have hq_pos : ∀ i j, 0 < q i j := fun i j ↦ by simpa [q] using hp_pos (i, j)
    have hq_mem : q ∈ Matrix.transportPolytope a b := by
      rw [Matrix.mem_transportPolytope]
      refine ⟨fun i j ↦ (hq_pos i j).le, ?_⟩
      have hdiff : q - π₀ ∈ tangentSubspace K := by
        have hBmem : B (g p) ∈ vecTangentSubspace K := hB ▸ LinearMap.mem_range_self _ (g p)
        simpa [q, x₀, map_sub] using mem_vecTangentSubspace_iff.mp hBmem
      have hq_eq : q = π₀ + (q - π₀) := by abel
      rw [hq_eq]
      simpa [π₀] using (sinkhornPlan_hasMarginals C₀ hab ε₀).add (mem_tangentSubspace_iff.mp hdiff)
    have hq_tp : tangentProj ((vecEquiv K).symm p.1 + p.2 • q.map Real.log) = 0 := by
      apply (vecEquiv K).injective; rw [map_zero, ← vecTangentProjCLM_vecEquiv,
        ← comp_adjoint_eq_vecTangentProjCLM B hB,
        ContinuousLinearMap.comp_apply, map_add, map_smul, ← logVec_vecEquiv]
      simp only [q, LinearEquiv.apply_symm_apply]
      have hk0 : kkt (p, g p) = 0 := hp_kkt.trans hkkt_u0
      simpa [kkt] using congr_arg B hk0
    have hq_plan := (isSinkhornPlan_iff_tangentProj_eq_zero hab hq_mem hq_pos).mpr hq_tp
    have hq_eq_sp := eq_sinkhornPlan_of_isSinkhornPlan hab hp_eps hq_plan
    simpa [q] using (congr_arg (vecEquiv K) hq_eq_sp).symm
  have hcd_rhs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : VecMat K × ℝ ↦ x₀ + B (g p)) (c₀, ε₀) :=
    contDiffAt_const.add (B.toContinuousLinearMap.contDiff.contDiffAt.comp (c₀, ε₀) hg_cd)
  have hsfd_g := hkkt_cd.hasStrictFDerivAt_implicitFunction hpn hinv₂
  have hsfd_rhs : HasStrictFDerivAt (fun p : VecMat K × ℝ ↦ x₀ + B (g p))
      ((-planSensitivityCLM a b C₀ ε₀).comp f₁) (c₀, ε₀) := by
    have hstep := (hasStrictFDerivAt_const x₀ (c₀, ε₀)).add
      (B.toContinuousLinearMap.hasStrictFDerivAt.comp (c₀, ε₀) hsfd_g)
    refine hstep.congr_fderiv ?_
    have hinv_eq : (fderiv ℝ kkt u₀ ∘L ContinuousLinearMap.inr ℝ (VecMat K × ℝ) _).inverse =
        (restrictedHessianCLE B π₀ ε₀ hε₀ hπ₀_pos).symm.toContinuousLinearMap := by
      rw [hf_inr]; exact ContinuousLinearMap.inverse_equiv _
    rw [zero_add, hinv_eq, hf_inl, planSensitivityCLM_eq_basis hab hε₀ hB]
    exact ContinuousLinearMap.ext fun p ↦ by simp [Matrix.toEuclideanCLM_apply, π₀]
  refine ⟨hcd_rhs.congr_of_eventuallyEq hev_eq, ?_⟩
  have hf₁_eq : f₁ = ContinuousLinearMap.fst ℝ (VecMat K) ℝ +
      (ContinuousLinearMap.snd ℝ (VecMat K) ℝ).smulRight (vecEquiv K (π₀.map Real.log)) :=
    ContinuousLinearMap.ext fun p ↦ by simp [f₁, x₀, logVec_vecEquiv]
  exact hf₁_eq ▸ hsfd_rhs.congr_of_eventuallyEq hev_eq.symm

/-- Joint `C^∞` smoothness and strict Fréchet differentiability of vectorized `sinkhornPlan`. -/
theorem contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec (hab : IsPositiveMarginalPair a b)
    {c₀ : VecMat K} {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
        (c₀, ε₀) ∧
      HasStrictFDerivAt
        (fun p : VecMat K × ℝ ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm p.1) a b p.2))
        ((-planSensitivityCLM a b ((vecEquiv K).symm c₀) ε₀).comp
          (ContinuousLinearMap.fst ℝ (VecMat K) ℝ +
            (ContinuousLinearMap.snd ℝ (VecMat K) ℝ).smulRight
              (vecEquiv K ((sinkhornPlan ((vecEquiv K).symm c₀) a b ε₀).map Real.log))))
        (c₀, ε₀) := by
  have := hab.neZero_K
  exact contDiffAt_and_hasStrictFDerivAt_aux hab (tangentBasisIsometry K)
    range_tangentBasisIsometry hε₀

private noncomputable def matToVecCLM (K : ℕ) : Mat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap

private noncomputable def vecToMatCLM (K : ℕ) : VecMat K →L[ℝ] Mat K :=
  LinearMap.toContinuousLinearMap (vecEquiv K).symm.toLinearMap

/-- Joint `C^∞` smoothness of `sinkhornPlan` in `(C, ε)` on `0 < ε`. -/
theorem contDiffAt_sinkhornPlan (hab : IsPositiveMarginalPair a b) {p : Mat K × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Mat K × ℝ ↦ sinkhornPlan q.1 a b q.2) p := by
  have h := (contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec hab
    (c₀ := matToVecCLM K p.1) hp).1
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Mat K × ℝ ↦ (matToVecCLM K q.1, q.2)) :=
    ((matToVecCLM K).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (vecToMatCLM K).contDiff.contDiffAt.comp p (h.comp p h1.contDiffAt)
  have hfn : (fun q : Mat K × ℝ ↦ sinkhornPlan q.1 a b q.2) =
      ⇑(vecToMatCLM K) ∘ (fun x : VecMat K × ℝ ↦
        vecEquiv K (sinkhornPlan ((vecEquiv K).symm x.1) a b x.2)) ∘
        fun q : Mat K × ℝ ↦ (matToVecCLM K q.1, q.2) := by
    ext q i j; simp [matToVecCLM, vecToMatCLM]
  exact hfn ▸ hcomp

/-- Global `C^∞` smoothness of `sinkhornPlan` with respect to the cost matrix `C`. -/
theorem contDiff_sinkhornPlan_cost (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun C : Mat K ↦ sinkhornPlan C a b ε) :=
  contDiff_iff_contDiffAt.mpr fun C ↦
    (contDiffAt_sinkhornPlan hab (p := (C, ε)) hε).comp C
      (contDiff_id.prodMk contDiff_const).contDiffAt

theorem continuous_matMin : Continuous (matMin (K := K)) := by
  by_cases h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty
  · have heq : matMin (K := K) = fun M ↦ Finset.univ.inf' h (fun p ↦ M p.1 p.2) := by
      ext M; rw [matMin_def]; split_ifs; rfl
    rw [heq]; refine Continuous.finset_inf'_apply h fun p _ ↦ ?_
    exact (continuous_apply p.2).comp (continuous_apply p.1 : Continuous fun M : Mat K ↦ M p.1)
  · have heq : matMin (K := K) = fun _ ↦ 0 := by ext M; rw [matMin_def]; split_ifs; rfl
    rw [heq]; exact continuous_const

theorem continuous_matMax : Continuous (matMax (K := K)) := by
  by_cases h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty
  · have heq : matMax (K := K) = fun M ↦ Finset.univ.sup' h (fun p ↦ M p.1 p.2) := by
      ext M; rw [matMax_def]; split_ifs; rfl
    rw [heq]; refine Continuous.finset_sup'_apply h fun p _ ↦ ?_
    exact (continuous_apply p.2).comp (continuous_apply p.1 : Continuous fun M : Mat K ↦ M p.1)
  · have heq : matMax (K := K) = fun _ ↦ 0 := by ext M; rw [matMax_def]; split_ifs; rfl
    rw [heq]; exact continuous_const

theorem continuous_sinkhornPlan_paramCost (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) : Continuous (fun θ : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ) a b ε) := by
  have hc : paramCost Φ = ⇑(paramCostCLM Φ) := funext fun θ ↦ (paramCostCLM_apply Φ θ).symm
  exact (contDiff_sinkhornPlan_cost hab hε).continuous.comp (hc ▸ (paramCostCLM Φ).continuous)

theorem continuous_planMin_sinkhornPlan_paramCost (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Continuous (fun θ : ParamSpace F ↦ planMin (sinkhornPlan (paramCost Φ θ) a b ε)) :=
  continuous_matMin.comp (continuous_sinkhornPlan_paramCost Φ hab hε)

/-- Exact Fréchet derivative of vectorized `sinkhornPlan` with respect to vectorized cost. -/
theorem hasFDerivAt_vecSinkhorn_cost_vec (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (C : Mat K) :
    HasFDerivAt (fun c : VecMat K ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm c) a b ε))
      (-planSensitivityCLM a b C ε) (vecEquiv K C) := by
  have hsfd := (contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec hab
    (c₀ := vecEquiv K C) hε).2.hasFDerivAt
  have hin : HasFDerivAt (fun c : VecMat K ↦ (c, ε))
      (ContinuousLinearMap.inl ℝ (VecMat K) ℝ) (vecEquiv K C) :=
    hasFDerivAt_id (vecEquiv K C) |>.prodMk (hasFDerivAt_const ε (vecEquiv K C))
  refine (hsfd.comp (vecEquiv K C) hin).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun dc ↦ by simp

/-- Exact Fréchet derivative of vectorized `sinkhornPlan` with respect to the cost matrix. -/
theorem hasFDerivAt_vecSinkhorn_cost (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (C : Mat K) :
    HasFDerivAt (fun C' : Mat K ↦ vecEquiv K (sinkhornPlan C' a b ε))
      ((-planSensitivityCLM a b C ε).comp
        (LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap))
      C := by
  have h1 : HasFDerivAt (fun c : VecMat K ↦ vecEquiv K (sinkhornPlan ((vecEquiv K).symm c) a b ε))
      (-planSensitivityCLM a b C ε) (matToVecCLM K C) :=
    hasFDerivAt_vecSinkhorn_cost_vec hab hε C
  have h := h1.comp C (matToVecCLM K).hasFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun C' ↦ by simp [matToVecCLM])

/-- Exact derivative of vectorized `sinkhornPlan` with respect to regularization `ε > 0`. -/
theorem hasDerivAt_vecSinkhorn_eps (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    HasDerivAt (fun ε' : ℝ ↦ vecEquiv K (sinkhornPlan C a b ε'))
      (-planSensitivityCLM a b C ε (vecEquiv K ((sinkhornPlan C a b ε).map Real.log))) ε := by
  have hsfd := (contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec hab
    (c₀ := vecEquiv K C) hε).2.hasFDerivAt
  have hin : HasDerivAt (fun ε' : ℝ ↦ (vecEquiv K C, ε')) (0, 1) ε :=
    (hasDerivAt_const ε (vecEquiv K C)).prodMk (hasDerivAt_id ε)
  refine ((hsfd.comp_hasDerivAt ε hin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε' ↦ by simp)).congr_deriv ?_
  simp

theorem hasDerivAt_sinkhornPlan_eps (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    HasDerivAt (fun ε' : ℝ ↦ sinkhornPlan C a b ε')
      ((vecEquiv K).symm
        (-planSensitivityCLM a b C ε (vecEquiv K ((sinkhornPlan C a b ε).map Real.log)))) ε := by
  have h := (vecToMatCLM K).hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_vecSinkhorn_eps C hab hε)
  have hfn : (fun ε' : ℝ ↦ sinkhornPlan C a b ε') =
      ⇑(vecToMatCLM K) ∘ fun ε' : ℝ ↦ vecEquiv K (sinkhornPlan C a b ε') := by
    ext ε' i j; simp [vecToMatCLM]
  have hd : vecToMatCLM K
      (-planSensitivityCLM a b C ε (vecEquiv K ((sinkhornPlan C a b ε).map Real.log))) =
      (vecEquiv K).symm
        (-planSensitivityCLM a b C ε (vecEquiv K ((sinkhornPlan C a b ε).map Real.log))) := rfl
  exact hfn ▸ hd ▸ h

/-- Frobenius-norm bounds on the regularization derivative of the Sinkhorn plan. -/
theorem frobNorm_deriv_sinkhornPlan_eps_le (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) :
    let π_ε := sinkhornPlan C a b ε
    frobNorm (deriv (fun ε' ↦ sinkhornPlan C a b ε') ε) ≤
        (planMax π_ε / ε) * frobNorm (tangentProj (π_ε.map Real.log)) ∧
      (planMax π_ε / ε) * frobNorm (tangentProj (π_ε.map Real.log)) ≤
        (planMax π_ε / ε) * (K : ℝ) * Real.log (1 / planMin π_ε) := by
  have := hab.neZero_K
  intro π_ε
  have h1 : frobNorm (deriv (fun ε' ↦ sinkhornPlan C a b ε') ε) ≤
      (planMax π_ε / ε) * frobNorm (tangentProj (π_ε.map Real.log)) := by
    refine le_of_eq_of_le (congr_arg frobNorm (hasDerivAt_sinkhornPlan_eps C hab hε).deriv) ?_
    rw [frobNorm_def, LinearEquiv.apply_symm_apply, frobNorm_def, ← vecTangentProjCLM_vecEquiv]
    exact (norm_planSensitivityCLM_sandwich hab hε (vecEquiv K (π_ε.map Real.log))).2
  refine ⟨h1, ?_⟩
  have hmin_pos : 0 < planMin π_ε := planMin_sinkhornPlan_pos C hab hε
  have hmax_pos : 0 < planMax π_ε := lt_of_lt_of_le hmin_pos
    ((matMin_le π_ε ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans
      (le_matMax π_ε ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩))
  have hmin_le_one : planMin π_ε ≤ 1 :=
    (matMin_le π_ε ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans
      (entry_le_one hab (sinkhornPlan_mem_transportPolytope C hab ε) _ _)
  have hlog_nonneg : 0 ≤ Real.log (1 / planMin π_ε) :=
    Real.log_nonneg ((one_le_div hmin_pos).mpr hmin_le_one)
  have hsq : frobNormSq (π_ε.map Real.log) ≤ ((K : ℝ) * Real.log (1 / planMin π_ε)) ^ 2 := by
    rw [frobNormSq_eq_sum]
    have hentry (i j : Fin K) : (Real.log (π_ε i j)) ^ 2 ≤ (Real.log (1 / planMin π_ε)) ^ 2 := by
      have hp_pos : 0 < π_ε i j := sinkhornPlan_pos C hab hε i j
      have hp_one : π_ε i j ≤ 1 := entry_le_one hab (sinkhornPlan_mem_transportPolytope C hab ε) i j
      have hlo : Real.log (planMin π_ε) ≤ Real.log (π_ε i j) :=
        Real.log_le_log hmin_pos (matMin_le π_ε i j)
      have hhi : Real.log (π_ε i j) ≤ 0 := Real.log_nonpos hp_pos.le hp_one
      have habs : |Real.log (π_ε i j)| ≤ Real.log (1 / planMin π_ε) := by
        rw [abs_of_nonpos hhi, one_div, Real.log_inv]; linarith
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hlog_nonneg])
    calc ∑ i : Fin K, ∑ j : Fin K, (π_ε.map Real.log i j) ^ 2
        ≤ ∑ _i : Fin K, ∑ _j : Fin K, (Real.log (1 / planMin π_ε)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ((K : ℝ) * Real.log (1 / planMin π_ε)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfn : frobNorm (tangentProj (π_ε.map Real.log)) ≤ (K : ℝ) * Real.log (1 / planMin π_ε) :=
    (frobNorm_tangentProj_le _).trans (nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Nat.cast_nonneg K) hlog_nonneg) (by rwa [← sq, ← sq, sq_frobNorm]))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfn (div_pos hmax_pos hε).le

end Papers.arxiv_2608_13201
