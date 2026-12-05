module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_02697.GlobalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Constraint Qualifications and Safeguarded Multiplier Projection Rules

Section 3.3 of Birgin, De Marchi, and Mehlitz (`arXiv:2607.02697`, submitted `2026-07-02`,
updated `2026-07-07`):

1. **Constraint-qualification bridges**: `NLP.HasExtendedMFCQ.hasExtendedSQN`,
   `NLP.HasExtendedMFCQ.hasMFCQ`.
2. **Stationarity under EMFCQ and ESQN** (Theorems 3.10 and 3.12):
   `ElasticALM.IsElasticALM.isStationary_of_hasExtendedMFCQ`,
   `ElasticALM.IsElasticALM.isStationary_of_hasExtendedSQN`.
3. **Safeguarding selection rules guaranteeing Assumption 3.11**
   (repaired Example 3.14 and Remark 3.15):
   `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_muHat_le`,
   `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_projection`,
   `ElasticALM.IsElasticALM.isStationary_of_projection_hasExtendedSQN`,
   `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_reset`.
4. **Intended-domain `EuclideanSpace ℝ (Fin 2)` witnesses**:
   `exists_hasExtendedSQN_not_hasExtendedMFCQ_fin2`,
   `exists_elasticALM_stationary_fin2`.

## Formalization notes

In Example 3.14 (Eq. (3.8)) and Remark 3.16, the source text prints `-ρ̄_k λ_min` and
`-ϱ_k λ_min` for the lower projection bound on `λ̂^k` (making the interval
`[-ρ̄_k λ_min, ρ̄_k λ_max]` empty whenever `λ_max < -λ_min` and placing `λ̂^0` outside
`ϱ_0 Y_sg^h` when `λ_min < 0`). Here the lower bound is repaired to `+ρ̄_k λ_min`.

## Main declarations

- `Papers.arxiv_2607_02697.NLP.HasExtendedMFCQ.hasExtendedSQN`,
  `Papers.arxiv_2607_02697.NLP.HasExtendedMFCQ.hasMFCQ`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isStationary_of_hasExtendedMFCQ`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isStationary_of_hasExtendedSQN`,
  `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_muHat_le`,
  `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_projection`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isStationary_of_projection_hasExtendedSQN`,
  `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_reset`,
  `Papers.arxiv_2607_02697.exists_hasExtendedSQN_not_hasExtendedMFCQ_fin2`,
  `Papers.arxiv_2607_02697.exists_elasticALM_stationary_fin2`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_2607_02697

/-! ### 1. Extended Constraint Qualification Bridges (Definition 3.9) -/

namespace NLP
section CQBridges
variable {n m l : ℕ}

/-- Extended MFCQ at `xBar` implies extended strong quasinormality at `xBar`. -/
theorem HasExtendedMFCQ.hasExtendedSQN {P : NLP n m l} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : P.HasExtendedMFCQ xBar) : P.HasExtendedSQN xBar := by
  rw [NLP.hasExtendedSQN_iff]
  rintro ⟨μ, lam, hsing, -, -⟩
  exact (NLP.hasExtendedMFCQ_iff P xBar).1 h ⟨μ, lam, hsing⟩

/-- At a feasible point `xBar`, extended MFCQ implies standard dual MFCQ. -/
theorem HasExtendedMFCQ.hasMFCQ {P : NLP n m l} {xBar : EuclideanSpace ℝ (Fin n)}
    (hfeas : P.IsFeasible xBar) (h : P.HasExtendedMFCQ xBar) : P.HasMFCQ xBar := by
  rw [NLP.hasMFCQ_iff]
  intro μ lam hgrad hμ hcomp
  by_contra hne
  push Not at hne
  have hne' : μ ≠ 0 ∨ lam ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact absurd hboth.2 (hne hboth.1)
  have hmin : coordMin 0 (P.g xBar) = P.g xBar := by
    ext i
    simp [min_eq_right (hfeas.1 i)]
  exact (NLP.hasExtendedMFCQ_iff P xBar).1 h
    ⟨μ, lam, (NLP.isSingularExtMultiplier_iff P xBar μ lam).2
      ⟨hne', hgrad, hμ, by rw [hmin, hcomp]⟩⟩

end CQBridges
end NLP

/-! ### 2. Shared Contradiction and Convergence Infrastructure -/

namespace ElasticALM
namespace IsElasticALM
section Helpers
variable {n m l : ℕ} {alg : ElasticALM n m l}

private lemma infinite_inter_Ici {K : Set ℕ} (hK : K.Infinite) (N : ℕ) :
    (K ∩ Set.Ici N).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨k, hkK, hk_gt⟩ := hK.exists_gt (max M N)
  exact ⟨k, ⟨hkK, (le_max_right M N).trans hk_gt.le⟩, (le_max_left M N).trans_lt hk_gt⟩

private lemma continuous_adjoint_fderiv {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun x ↦ (fderiv ℝ φ x).adjoint) :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous).comp (hφ.continuous_fderiv one_ne_zero)

private lemma continuous_gradient_of_contDiff
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous).comp
    (hφ.continuous_fderiv one_ne_zero)

private lemma tendsto_lagrangian_gradient_zero (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h) {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k)) :
    Tendsto (fun k ↦ gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k) (alg.lam k))
      (alg.x k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heps
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [alg.gradient_lagrangian_eq_gradient_augLag (h.upsilon_pos k) (hf (alg.x k))
    (hg (alg.x k)) (hh (alg.x k))]
  exact hsub k

private lemma exists_singularExtMultiplier_of_unbounded_multipliers (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {K : Set ℕ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar))
    (hunb : ¬ ∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R) :
    ∃ L ⊆ K, L.Infinite ∧ ∃ μTilde lamTilde,
      alg.prob.IsSingularExtMultiplier xBar μTilde lamTilde ∧
      Tendsto (fun k ↦ ‖alg.mu k‖ + ‖alg.lam k‖) (atTop ⊓ 𝓟 L) atTop ∧
      Tendsto (fun k ↦ (‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ • alg.mu k) (atTop ⊓ 𝓟 L) (𝓝 μTilde) ∧
      Tendsto (fun k ↦ (‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ • alg.lam k)
        (atTop ⊓ 𝓟 L) (𝓝 lamTilde) := by
  have hunb_pair : ¬ ∃ R : ℝ, ∀ k ∈ K, ‖(alg.mu k, alg.lam k)‖ ≤ R := by
    rintro ⟨R, hR⟩
    exact hunb ⟨2 * R, fun k hk ↦ by
      have h1 : ‖alg.mu k‖ ≤ R := (le_max_left _ _).trans (hR k hk)
      have h2 : ‖alg.lam k‖ ≤ R := (le_max_right _ _).trans (hR k hk)
      linarith⟩
  obtain ⟨L₀, hL₀_sub, hL₀_inf, hL₀_top⟩ :=
    exists_subseq_tendsto_top_of_unbounded hunb_pair
  let s : ℕ → ℝ := fun k ↦ ‖alg.mu k‖ + ‖alg.lam k‖
  have hs_top : Tendsto s (atTop ⊓ 𝓟 L₀) atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hL₀_top
    change max ‖alg.mu k‖ ‖alg.lam k‖ ≤ ‖alg.mu k‖ + ‖alg.lam k‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_inf_principal.1 (hs_top.eventually (Filter.Ici_mem_atTop 1)))
  let L₁ : Set ℕ := L₀ ∩ Set.Ici N₀
  have hL₁_sub : L₁ ⊆ L₀ := Set.inter_subset_left
  have hL₁_inf : L₁.Infinite := infinite_inter_Ici hL₀_inf N₀
  have hs_ge1 : ∀ k ∈ L₁, 1 ≤ s k := fun k hk ↦ hN₀ k hk.2 hk.1
  let μT : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (s k)⁻¹ • alg.mu k
  let lamT : ℕ → EuclideanSpace ℝ (Fin l) := fun k ↦ (s k)⁻¹ • alg.lam k
  have hμT_bdd : ∀ k ∈ L₁, ‖μT k‖ ≤ 1 := fun k hk ↦ by
    have hs_pos : 0 < s k := lt_of_lt_of_le zero_lt_one (hs_ge1 k hk)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), inv_mul_le_iff₀ hs_pos,
      mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨L₂, hL₂_sub, hL₂_inf, μTilde, hμ_lim⟩ :=
    exists_subseq_tendsto_of_bounded hL₁_inf hμT_bdd
  have hlamT_bdd : ∀ k ∈ L₂, ‖lamT k‖ ≤ 1 := fun k hk ↦ by
    have hs_pos : 0 < s k := lt_of_lt_of_le zero_lt_one (hs_ge1 k (hL₂_sub hk))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), inv_mul_le_iff₀ hs_pos,
      mul_one]
    exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨L, hL_sub₂, hL_inf, lamTilde, hlam_lim⟩ :=
    exists_subseq_tendsto_of_bounded hL₂_inf hlamT_bdd
  have hL_sub₁ : L ⊆ L₁ := hL_sub₂.trans hL₂_sub
  have hL_sub₀ : L ⊆ L₀ := hL_sub₁.trans hL₁_sub
  have hL_sub : L ⊆ K := hL_sub₀.trans hL₀_sub
  have : (atTop ⊓ 𝓟 L).NeBot := inf_principal_neBot_of_infinite hL_inf
  have hL_le₀ : atTop ⊓ 𝓟 L ≤ atTop ⊓ 𝓟 L₀ := inf_le_inf_left atTop (principal_mono.2 hL_sub₀)
  have hL_le₂ : atTop ⊓ 𝓟 L ≤ atTop ⊓ 𝓟 L₂ := inf_le_inf_left atTop (principal_mono.2 hL_sub₂)
  have hL_leK : atTop ⊓ 𝓟 L ≤ atTop ⊓ 𝓟 K := inf_le_inf_left atTop (principal_mono.2 hL_sub)
  have hμ_limL : Tendsto μT (atTop ⊓ 𝓟 L) (𝓝 μTilde) := hμ_lim.mono_left hL_le₂
  have hs_topL : Tendsto s (atTop ⊓ 𝓟 L) atTop := hs_top.mono_left hL_le₀
  have hxL : Tendsto alg.x (atTop ⊓ 𝓟 L) (𝓝 xBar) := hx.mono_left hL_leK
  have hne : μTilde ≠ 0 ∨ lamTilde ≠ 0 := by
    have hnorm_eq : ∀ᶠ k in atTop ⊓ 𝓟 L, ‖μT k‖ + ‖lamT k‖ = 1 := by
      rw [eventually_inf_principal, eventually_atTop]
      refine ⟨0, fun k _ hkL ↦ ?_⟩
      have hs_pos : 0 < s k := lt_of_lt_of_le zero_lt_one (hs_ge1 k (hL_sub₁ hkL))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), ← mul_add,
        inv_mul_cancel₀ hs_pos.ne']
    have h1 : Tendsto (fun k ↦ ‖μT k‖ + ‖lamT k‖) (atTop ⊓ 𝓟 L) (𝓝 (‖μTilde‖ + ‖lamTilde‖)) :=
      hμ_limL.norm.add hlam_lim.norm
    have hsum1 : ‖μTilde‖ + ‖lamTilde‖ = 1 :=
      tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hnorm_eq.mono fun k hk ↦ hk.symm))
    by_contra hboth
    push Not at hboth
    simp [hboth.1, hboth.2] at hsum1
  have hμ_nn : ∀ i : Fin m, 0 ≤ μTilde i := fun i ↦ by
    have hcoord : Tendsto (fun k ↦ μT k i) (atTop ⊓ 𝓟 L) (𝓝 (μTilde i)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hμ_limL
    have hev : ∀ᶠ k in atTop ⊓ 𝓟 L, 0 ≤ μT k i := by
      rw [eventually_inf_principal, eventually_atTop]
      refine ⟨0, fun k _ hkL ↦ ?_⟩
      have hs_pos : 0 < s k := lt_of_lt_of_le zero_lt_one (hs_ge1 k (hL_sub₁ hkL))
      exact mul_nonneg (inv_nonneg.2 hs_pos.le) (alg.mu_nonneg (h.upsilon_pos k) i)
    exact ge_of_tendsto hcoord hev
  have hcomp : ⟪μTilde, coordMin 0 (alg.prob.g xBar)⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_ge (alg.prob.g xBar i) 0 with hlt | hge
    · have hmu0 := (h.eventually_mu_eq_zero_of_lt_zero (hg.differentiable one_ne_zero).continuous
        hx hlt).filter_mono hL_leK
      have hμT0 : ∀ᶠ k in atTop ⊓ 𝓟 L, μT k i = 0 := hmu0.mono fun k hk ↦ by
        simp [μT, hk]
      have hcoord : Tendsto (fun k ↦ μT k i) (atTop ⊓ 𝓟 L) (𝓝 (μTilde i)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hμ_limL
      have hμi : μTilde i = 0 :=
        tendsto_nhds_unique hcoord (tendsto_const_nhds.congr' (hμT0.mono fun k hk ↦ hk.symm))
      simp [hμi]
    · simp [coordMin_apply, min_eq_left hge]
  have hgrad : (fderiv ℝ alg.prob.g xBar).adjoint μTilde +
      (fderiv ℝ alg.prob.h xBar).adjoint lamTilde = 0 := by
    have hf_diff : Differentiable ℝ alg.prob.f := hf.differentiable one_ne_zero
    have hg_diff : Differentiable ℝ alg.prob.g := hg.differentiable one_ne_zero
    have hh_diff : Differentiable ℝ alg.prob.h := hh.differentiable one_ne_zero
    have hgradL0 : Tendsto (fun k ↦ (s k)⁻¹ •
        gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k) (alg.lam k)) (alg.x k))
        (atTop ⊓ 𝓟 L) (𝓝 0) := by
      have hinv0 : Tendsto (fun k ↦ (s k)⁻¹) (atTop ⊓ 𝓟 L) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hs_topL
      have hgl := (h.tendsto_lagrangian_gradient_zero hf_diff hg_diff hh_diff heps
        hsub).mono_left (inf_le_left : atTop ⊓ 𝓟 L ≤ atTop)
      simpa using hinv0.smul hgl
    have hgradL_lim : Tendsto (fun k ↦ (s k)⁻¹ •
        gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k) (alg.lam k)) (alg.x k))
        (atTop ⊓ 𝓟 L) (𝓝 ((fderiv ℝ alg.prob.g xBar).adjoint μTilde +
          (fderiv ℝ alg.prob.h xBar).adjoint lamTilde)) := by
      have hinv0 : Tendsto (fun k ↦ (s k)⁻¹) (atTop ⊓ 𝓟 L) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hs_topL
      have hf_lim := (continuous_gradient_of_contDiff hf).continuousAt.tendsto.comp hxL
      have ht1 : Tendsto (fun k ↦ (s k)⁻¹ • gradient alg.prob.f (alg.x k))
          (atTop ⊓ 𝓟 L) (𝓝 0) := by
        simpa using hinv0.smul hf_lim
      have hg_adj := (continuous_adjoint_fderiv hg).continuousAt.tendsto.comp hxL
      have hh_adj := (continuous_adjoint_fderiv hh).continuousAt.tendsto.comp hxL
      have ht2 := isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        (hg_adj.prodMk_nhds hμ_limL)
      have ht3 := isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        (hh_adj.prodMk_nhds hlam_lim)
      have hsum : Tendsto (fun k ↦ (s k)⁻¹ • gradient alg.prob.f (alg.x k) +
          (fderiv ℝ alg.prob.g (alg.x k)).adjoint (μT k) +
          (fderiv ℝ alg.prob.h (alg.x k)).adjoint (lamT k))
          (atTop ⊓ 𝓟 L) (𝓝 ((fderiv ℝ alg.prob.g xBar).adjoint μTilde +
            (fderiv ℝ alg.prob.h xBar).adjoint lamTilde)) := by
        simpa only [Function.comp_def, zero_add] using (ht1.add ht2).add ht3
      refine hsum.congr fun k ↦ ?_
      rw [alg.prob.gradient_lagrangian (alg.mu k) (alg.lam k) (hf_diff (alg.x k))
        (hg_diff (alg.x k)) (hh_diff (alg.x k))]
      simp only [μT, lamT, smul_add, ContinuousLinearMap.map_smul]
    exact (tendsto_nhds_unique hgradL_lim hgradL0)
  exact ⟨L, hL_sub, hL_inf, μTilde, lamTilde, ⟨hne, hgrad, hμ_nn, hcomp⟩, hs_topL,
    hμ_limL, hlam_lim⟩

private lemma isStationary_and_clusterPt_of_bounded_multipliers (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {K : Set ℕ} (hK : K.Infinite) {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar))
    (hbdd : ∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R) :
    alg.prob.IsStationary xBar ∧
      ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
        MapClusterPt (μ, lam) (atTop ⊓ 𝓟 K) (fun k ↦ (alg.mu k, alg.lam k)) →
        alg.prob.IsMultiplierFor xBar μ lam := by
  rcases hbdd with ⟨R, hR⟩
  have : (atTop ⊓ 𝓟 K).NeBot := inf_principal_neBot_of_infinite hK
  have hf_diff : Differentiable ℝ alg.prob.f := hf.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ alg.prob.g := hg.differentiable one_ne_zero
  have hh_diff : Differentiable ℝ alg.prob.h := hh.differentiable one_ne_zero
  have hfeas_xBar : alg.prob.IsFeasible xBar := by
    rcases h.upsilon_bounded_below_or_tendsto_zero with hbdd_u | hu
    · have hxBar_cl : MapClusterPt xBar atTop alg.x := by
        have hxBar' : MapClusterPt xBar (atTop ⊓ 𝓟 Set.univ) alg.x :=
          (mapClusterPt_iff_exists_infinite_tendsto Set.infinite_univ).2
            ⟨K, Set.subset_univ K, hK, hx⟩
        simpa using hxBar'
      exact h.isFeasible_of_clusterPt hf_diff.continuous hg_diff.continuous hh_diff.continuous
        hxBar_cl (Or.inl hbdd_u)
    · have hum_zero : Tendsto (fun k ↦ alg.upsilon k • alg.mu k) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (hu.mono_left (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop)).mul_const R)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        rw [eventually_inf_principal, eventually_atTop]
        refine ⟨0, fun k _ hkK ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
        have hμ_le : ‖alg.mu k‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans (hR k hkK)
        exact mul_le_mul_of_nonneg_left hμ_le (h.upsilon_pos k).le
      have hlam_zero : Tendsto (fun k ↦ alg.upsilon k • alg.lam k) (atTop ⊓ 𝓟 K) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (hu.mono_left (inf_le_left : atTop ⊓ 𝓟 K ≤ atTop)).mul_const R)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        rw [eventually_inf_principal, eventually_atTop]
        refine ⟨0, fun k _ hkK ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
        have hlam_le : ‖alg.lam k‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans (hR k hkK)
        exact mul_le_mul_of_nonneg_left hlam_le (h.upsilon_pos k).le
      have hg_eq : 0 = coordMax 0 (alg.prob.g xBar) := by
        have h1 : Tendsto (fun k ↦ coordMax 0 (alg.prob.g (alg.x k) +
            alg.upsilon k • alg.muHat k)) (atTop ⊓ 𝓟 K) (𝓝 (coordMax 0 (alg.prob.g xBar))) := by
          have hg_arg : Tendsto (fun k ↦ alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)
              (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.g xBar)) := by
            simpa using (hg_diff.continuous.continuousAt.tendsto.comp hx).add
              ((h.tendsto_upsilon_smul_muHat_zero hu).mono_left inf_le_left)
          exact coordMax_continuous.continuousAt.tendsto.comp hg_arg
        exact tendsto_nhds_unique (hum_zero.congr fun k ↦ alg.upsilon_smul_mu_eq (h.upsilon_pos k))
          h1
      have hh_eq : 0 = alg.prob.h xBar := by
        have h1 : Tendsto (fun k ↦ alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k)
            (atTop ⊓ 𝓟 K) (𝓝 (alg.prob.h xBar)) := by
          simpa using (hh_diff.continuous.continuousAt.tendsto.comp hx).add
            ((h.tendsto_upsilon_smul_lamHat_zero hu).mono_left inf_le_left)
        exact tendsto_nhds_unique
          (hlam_zero.congr fun k ↦ alg.upsilon_smul_lam_eq (h.upsilon_pos k)) h1
      refine ⟨fun i ↦ ?_, hh_eq.symm⟩
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hg_eq.symm
      simp only [coordMax_apply, PiLp.zero_apply] at hi
      exact max_eq_left_iff.1 hi
  have hmult : ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
      MapClusterPt (μ, lam) (atTop ⊓ 𝓟 K) (fun k ↦ (alg.mu k, alg.lam k)) →
      alg.prob.IsMultiplierFor xBar μ lam := by
    intro μ lam hcl
    obtain ⟨L, hL_sub, hL_inf, hL_lim⟩ :=
      (mapClusterPt_iff_exists_infinite_tendsto hK).1 hcl
    have : (atTop ⊓ 𝓟 L).NeBot := inf_principal_neBot_of_infinite hL_inf
    have hL_leK : atTop ⊓ 𝓟 L ≤ atTop ⊓ 𝓟 K := inf_le_inf_left atTop (principal_mono.2 hL_sub)
    have hxL : Tendsto alg.x (atTop ⊓ 𝓟 L) (𝓝 xBar) := hx.mono_left hL_leK
    have hμL : Tendsto alg.mu (atTop ⊓ 𝓟 L) (𝓝 μ) := continuous_fst.continuousAt.tendsto.comp hL_lim
    have hlamL : Tendsto alg.lam (atTop ⊓ 𝓟 L) (𝓝 lam) :=
      continuous_snd.continuousAt.tendsto.comp hL_lim
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · have hgrad0 : Tendsto (fun k ↦ gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k)
          (alg.lam k)) (alg.x k)) (atTop ⊓ 𝓟 L) (𝓝 0) :=
        (h.tendsto_lagrangian_gradient_zero hf_diff hg_diff hh_diff heps hsub).mono_left
          (inf_le_left : atTop ⊓ 𝓟 L ≤ atTop)
      have hgrad_lim : Tendsto (fun k ↦ gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k)
          (alg.lam k)) (alg.x k)) (atTop ⊓ 𝓟 L)
          (𝓝 (gradient (fun y ↦ alg.prob.lagrangian y μ lam) xBar)) := by
        have hfL := (continuous_gradient_of_contDiff hf).continuousAt.tendsto.comp hxL
        have hgL := isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
          (((continuous_adjoint_fderiv hg).continuousAt.tendsto.comp hxL).prodMk_nhds hμL)
        have hhL := isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
          (((continuous_adjoint_fderiv hh).continuousAt.tendsto.comp hxL).prodMk_nhds hlamL)
        have hsum := (hfL.add hgL).add hhL
        have hsum' : Tendsto (fun k ↦ gradient alg.prob.f (alg.x k) +
            (fderiv ℝ alg.prob.g (alg.x k)).adjoint (alg.mu k) +
            (fderiv ℝ alg.prob.h (alg.x k)).adjoint (alg.lam k)) (atTop ⊓ 𝓟 L)
            (𝓝 (gradient (fun y ↦ alg.prob.lagrangian y μ lam) xBar)) := by
          simpa only [Function.comp_def, ← alg.prob.gradient_lagrangian μ lam (hf_diff xBar)
            (hg_diff xBar) (hh_diff xBar)] using hsum
        exact hsum'.congr fun k ↦ (alg.prob.gradient_lagrangian (alg.mu k) (alg.lam k)
          (hf_diff (alg.x k)) (hg_diff (alg.x k)) (hh_diff (alg.x k))).symm
      exact tendsto_nhds_unique hgrad_lim hgrad0
    · have hcoord : Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) (𝓝 (μ i)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hμL
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hcoord fun k ↦
        alg.mu_nonneg (h.upsilon_pos k) i
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases (hfeas_xBar.1 i).eq_or_lt with hgi_eq | hgi_lt
      · simp [hgi_eq]
      · have hmu0 := (h.eventually_mu_eq_zero_of_lt_zero hg_diff.continuous hx hgi_lt).filter_mono
          hL_leK
        have hcoord : Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) (𝓝 (μ i)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hμL
        have hμi : μ i = 0 :=
          tendsto_nhds_unique hcoord (tendsto_const_nhds.congr' (hmu0.mono fun k hk ↦ hk.symm))
        simp [hμi]
  obtain ⟨L₁, hL₁_sub, hL₁_inf, μ, hμ_lim⟩ := exists_subseq_tendsto_of_bounded hK
    fun k hk ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hR k hk)
  obtain ⟨L₂, hL₂_sub, hL₂_inf, lam, hlam_lim⟩ := exists_subseq_tendsto_of_bounded hL₁_inf
    fun k hk ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hR k (hL₁_sub hk))
  have hL₂_le₁ : atTop ⊓ 𝓟 L₂ ≤ atTop ⊓ 𝓟 L₁ := inf_le_inf_left atTop (principal_mono.2 hL₂_sub)
  have hcl : MapClusterPt (μ, lam) (atTop ⊓ 𝓟 K) (fun k ↦ (alg.mu k, alg.lam k)) :=
    (mapClusterPt_iff_exists_infinite_tendsto hK).2
      ⟨L₂, hL₂_sub.trans hL₁_sub, hL₂_inf, (hμ_lim.mono_left hL₂_le₁).prodMk_nhds hlam_lim⟩
  exact ⟨⟨hfeas_xBar, μ, lam, hmult μ lam hcl⟩, hmult⟩

end Helpers

/-! ### 3. Global Convergence Under EMFCQ and ESQN -/

section ConvergenceUnderCQ
variable {n m l : ℕ} {alg : ElasticALM n m l}

/-- For an elastically safeguarded ALM sequence with `C^1` data, null tolerances `ε_k → 0`,
and approximate subproblem stationarity, if `x^k →_K xBar` along an infinite index set `K` where
extended MFCQ holds, then `{(μ^k, λ^k)}_{k ∈ K}` is bounded, `xBar` is stationary for
`alg.prob`, and every cluster point of `{(μ^k, λ^k)}_{k ∈ K}` certifies stationarity of
`xBar`. -/
theorem isStationary_of_hasExtendedMFCQ (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {K : Set ℕ} (hK : K.Infinite) {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar))
    (hmfcq : alg.prob.HasExtendedMFCQ xBar) :
    (∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R) ∧
      alg.prob.IsStationary xBar ∧
      ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
        MapClusterPt (μ, lam) (atTop ⊓ 𝓟 K) (fun k ↦ (alg.mu k, alg.lam k)) →
        alg.prob.IsMultiplierFor xBar μ lam := by
  have hbdd : ∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R := by
    by_contra hunb
    obtain ⟨_, -, -, μTilde, lamTilde, hsing, -⟩ :=
      h.exists_singularExtMultiplier_of_unbounded_multipliers hf hg hh heps hsub hx hunb
    exact (NLP.hasExtendedMFCQ_iff alg.prob xBar).1 hmfcq ⟨μTilde, lamTilde, hsing⟩
  exact ⟨hbdd, h.isStationary_and_clusterPt_of_bounded_multipliers hf hg hh heps hsub hK hx hbdd⟩

/-- For an elastically safeguarded ALM sequence with `C^1` data, null tolerances `ε_k → 0`,
and approximate subproblem stationarity, if `x^k →_K xBar` along an infinite index set `K` where
extended strong quasinormality and the multiplier-divergence infeasibility condition hold, then
`{(μ^k, λ^k)}_{k ∈ K}` is bounded, `xBar` is stationary for `alg.prob`, and every cluster point of
`{(μ^k, λ^k)}_{k ∈ K}` certifies stationarity of `xBar`. -/
theorem isStationary_of_hasExtendedSQN (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {K : Set ℕ} (hK : K.Infinite) {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar))
    (hsqn : alg.prob.HasExtendedSQN xBar)
    (hdiv : alg.MultiplierDivergenceImpliesInfeasibility K) :
    (∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R) ∧
      alg.prob.IsStationary xBar ∧
      ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
        MapClusterPt (μ, lam) (atTop ⊓ 𝓟 K) (fun k ↦ (alg.mu k, alg.lam k)) →
        alg.prob.IsMultiplierFor xBar μ lam := by
  have hbdd : ∃ R : ℝ, ∀ k ∈ K, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R := by
    by_contra hunb
    obtain ⟨L, hL_sub, hL_inf, μTilde, lamTilde, hsing, hs_top, hμ_lim, hlam_lim⟩ :=
      h.exists_singularExtMultiplier_of_unbounded_multipliers hf hg hh heps hsub hx hunb
    have : (atTop ⊓ 𝓟 L).NeBot := inf_principal_neBot_of_infinite hL_inf
    have hL_leK : atTop ⊓ 𝓟 L ≤ atTop ⊓ 𝓟 K := inf_le_inf_left atTop (principal_mono.2 hL_sub)
    refine (NLP.hasExtendedSQN_iff alg.prob xBar).1 hsqn ⟨μTilde, lamTilde, hsing, ?_, ?_⟩
    · intro i hμi_ne
      have hμi_pos : 0 < μTilde i := lt_of_le_of_ne (hsing.2.2.1 i) hμi_ne.symm
      have hμT_coord : Tendsto (fun k ↦ (‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ * alg.mu k i)
          (atTop ⊓ 𝓟 L) (𝓝 (μTilde i)) := by
        simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hμ_lim
      have hmul_top : Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) atTop := by
        have hpos_ev : ∀ᶠ k in atTop ⊓ 𝓟 L, 0 < ‖alg.mu k‖ + ‖alg.lam k‖ :=
          hs_top.eventually (Filter.Ioi_mem_atTop 0)
        refine (hs_top.atTop_mul_pos hμi_pos hμT_coord).congr' ?_
        filter_upwards [hpos_ev] with k hk_pos
        rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      obtain ⟨L_i, hLi_sub, hLi_inf, hLi_pos⟩ := hdiv.1 L hL_sub hL_inf i hmul_top
      have hxLi : Tendsto alg.x (atTop ⊓ 𝓟 L_i) (𝓝 xBar) :=
        hx.mono_left (inf_le_inf_left atTop (principal_mono.2 hLi_sub))
      exact ⟨alg.x ∘ Nat.nth (· ∈ L_i), (tendsto_atTop_principal_iff_nth hLi_inf).2 hxLi,
        fun k ↦ hLi_pos _ (Nat.nth_mem_of_infinite hLi_inf k)⟩
    · intro j hlj_ne
      have hlamT_coord : Tendsto (fun k ↦ (‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ * alg.lam k j)
          (atTop ⊓ 𝓟 L) (𝓝 (lamTilde j)) := by
        simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp hlam_lim
      have hpos_ev : ∀ᶠ k in atTop ⊓ 𝓟 L, 0 < ‖alg.mu k‖ + ‖alg.lam k‖ :=
        hs_top.eventually (Filter.Ioi_mem_atTop 0)
      have hdiv_sign : Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atTop ∨
          Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atBot := by
        rcases lt_or_gt_of_ne hlj_ne with hneg | hpos
        · right
          refine (hs_top.atTop_mul_neg hneg hlamT_coord).congr' ?_
          filter_upwards [hpos_ev] with k hk_pos
          rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
        · left
          refine (hs_top.atTop_mul_pos hpos hlamT_coord).congr' ?_
          filter_upwards [hpos_ev] with k hk_pos
          rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      obtain ⟨L_j, hLj_sub, hLj_inf, hLj_pos⟩ := hdiv.2 L hL_sub hL_inf j hdiv_sign
      have hL_j_le : atTop ⊓ 𝓟 L_j ≤ atTop ⊓ 𝓟 L :=
        inf_le_inf_left atTop (principal_mono.2 hLj_sub)
      have hprod_ev : ∀ᶠ k in atTop ⊓ 𝓟 L_j,
          0 < lamTilde j * ((‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ * alg.lam k j) :=
        (tendsto_const_nhds.mul (hlamT_coord.mono_left hL_j_le)).eventually
          (Ioi_mem_nhds (mul_self_pos.2 hlj_ne))
      have hs_ev : ∀ᶠ k in atTop ⊓ 𝓟 L_j, 0 < ‖alg.mu k‖ + ‖alg.lam k‖ :=
        hpos_ev.filter_mono hL_j_le
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inf_principal.1 (hprod_ev.and hs_ev))
      let L_j' : Set ℕ := L_j ∩ Set.Ici N
      have hLj'_sub : L_j' ⊆ L_j := Set.inter_subset_left
      have hLj'_inf : L_j'.Infinite := infinite_inter_Ici hLj_inf N
      have hxLj' : Tendsto alg.x (atTop ⊓ 𝓟 L_j') (𝓝 xBar) :=
        (hx.mono_left hL_leK).mono_left
          (inf_le_inf_left atTop (principal_mono.2 (hLj'_sub.trans hLj_sub)))
      refine ⟨alg.x ∘ Nat.nth (· ∈ L_j'), (tendsto_atTop_principal_iff_nth hLj'_inf).2 hxLj',
        fun m ↦ ?_⟩
      set k := Nat.nth (· ∈ L_j') m
      have hk_mem : k ∈ L_j' := Nat.nth_mem_of_infinite hLj'_inf m
      obtain ⟨hprod_k, hs_k⟩ := hN k hk_mem.2 hk_mem.1
      have hsign_k : 0 < lamTilde j * alg.lam k j := by
        have h1 := mul_pos hs_k hprod_k
        have h2 : (‖alg.mu k‖ + ‖alg.lam k‖) *
            (lamTilde j * ((‖alg.mu k‖ + ‖alg.lam k‖)⁻¹ * alg.lam k j)) =
            lamTilde j * alg.lam k j := by
          field_simp [hs_k.ne']
        rwa [h2] at h1
      have hlam_h_k : 0 < alg.lam k j * alg.prob.h (alg.x k) j := hLj_pos k hk_mem.1
      have hlam_ne : alg.lam k j ≠ 0 := by
        intro hz
        simp [hz] at hsign_k
      have hmul_pos := mul_pos hsign_k hlam_h_k
      have hdiv_sq : lamTilde j * alg.prob.h (alg.x k) j =
          (lamTilde j * alg.lam k j * (alg.lam k j * alg.prob.h (alg.x k) j)) /
            (alg.lam k j) ^ 2 := by
        field_simp [hlam_ne]
      change 0 < lamTilde j * alg.prob.h (alg.x k) j
      rw [hdiv_sq]
      exact div_pos hmul_pos (sq_pos_of_ne_zero hlam_ne)
  exact ⟨hbdd, h.isStationary_and_clusterPt_of_bounded_multipliers hf hg hh heps hsub hK hx hbdd⟩

end ConvergenceUnderCQ

/-! ### 4. Safeguarding Rules Implying Multiplier-Divergence Infeasibility -/

section SafeguardingRules
variable {n m l : ℕ} {alg : ElasticALM n m l}

private lemma ineq_divergence_of_muHat_le (h : alg.IsElasticALM)
    (hmu_le : ∀ k ≥ 1, ∀ i : Fin m, alg.muHat k i ≤ alg.mu (k - 1) i)
    {L : Set ℕ} (hL_inf : L.Infinite) {i : Fin m}
    (hL_top : Tendsto (fun k ↦ alg.mu k i) (atTop ⊓ 𝓟 L) atTop) :
    ∃ L_i ⊆ (Set.univ : Set ℕ), L_i.Infinite ∧ ∀ k ∈ L_i, 0 < alg.prob.g (alg.x k) i := by
  have hfreq : ∀ N : ℕ, ∃ k ≥ max N 1, alg.mu (k - 1) i < alg.mu k i := by
    intro N
    by_contra hnone
    push Not at hnone
    have hle_base : ∀ k ≥ max N 1, alg.mu k i ≤ alg.mu (max N 1) i := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hnone (max N 1 + d + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        exact hstep.trans (ih (by omega))
    have hk_ex : ∃ k ≥ max N 1, alg.mu (max N 1) i < alg.mu k i := by
      have hev := hL_top.eventually (Filter.Ioi_mem_atTop (alg.mu (max N 1) i))
      rw [eventually_inf_principal, eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      obtain ⟨k, hkL, hk_gt⟩ := hL_inf.exists_gt (max M (max N 1))
      exact ⟨k, (le_max_right M (max N 1)).trans hk_gt.le,
        hM k ((le_max_left M (max N 1)).trans hk_gt.le) hkL⟩
    obtain ⟨k, hk_ge, hk_gt⟩ := hk_ex
    exact absurd hk_gt (not_lt.2 (hle_base k hk_ge))
  let L_i : Set ℕ := {k | 1 ≤ k ∧ alg.mu (k - 1) i < alg.mu k i}
  have hLi_inf : L_i.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨k, hk_ge, hk_lt⟩ := hfreq (N + 1)
    exact ⟨k, ⟨(le_max_right _ 1).trans hk_ge, hk_lt⟩, by omega⟩
  refine ⟨L_i, Set.subset_univ L_i, hLi_inf, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk.1
  have hk_lt : alg.mu (k - 1) i < alg.mu k i := hk.2
  have hprev_nn : 0 ≤ alg.mu (k - 1) i := alg.mu_nonneg (h.upsilon_pos (k - 1)) i
  have hmu_pos : 0 < alg.mu k i := lt_of_le_of_lt hprev_nn hk_lt
  have hmu_eq : alg.mu k i = alg.muHat k i + (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i := by
    have hmax := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
      (alg.mu_eq_coordMax (h.upsilon_pos k))
    simp only [coordMax_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hmax
    rw [hmax] at hmu_pos ⊢
    rcases le_total 0 (alg.muHat k i + (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i) with hge | hle
    · rw [max_eq_right hge]
    · rw [max_eq_left hle] at hmu_pos
      exact absurd hmu_pos (lt_irrefl 0)
  have hdiv_pos : 0 < (alg.upsilon k)⁻¹ * alg.prob.g (alg.x k) i := by
    linarith [hmu_le k hk1 i]
  exact (mul_pos_iff_of_pos_left (inv_pos.2 (h.upsilon_pos k))).1 hdiv_pos

private lemma eq_divergence_of_bounded_lamHat (h : alg.IsElasticALM)
    (hlam_bdd : ∃ B : ℝ, ∀ k, ‖alg.lamHat k‖ ≤ B)
    {L : Set ℕ} (hL_inf : L.Infinite) {j : Fin l}
    (hL_div : Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atTop ∨
      Tendsto (fun k ↦ alg.lam k j) (atTop ⊓ 𝓟 L) atBot) :
    ∃ L_j ⊆ L, L_j.Infinite ∧ ∀ k ∈ L_j, 0 < alg.lam k j * alg.prob.h (alg.x k) j := by
  rcases hlam_bdd with ⟨B, hB⟩
  have hlamHat_b : ∀ k, |alg.lamHat k j| ≤ B := fun k ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (alg.lamHat k) j).trans (hB k)
  have htail : ∃ N : ℕ, ∀ k ∈ L, N ≤ k → 0 < alg.lam k j * alg.prob.h (alg.x k) j := by
    rcases hL_div with htop | hbot
    · have hev := htop.eventually (Filter.Ioi_mem_atTop (max B 0))
      rw [eventually_inf_principal, eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun k hkL hkN ↦ ?_⟩
      have hlam_gt : max B 0 < alg.lam k j := hN k hkN hkL
      have hlam_pos : 0 < alg.lam k j := lt_of_le_of_lt (le_max_right _ _) hlam_gt
      have hdiff_pos : 0 < alg.lam k j - alg.lamHat k j := by
        linarith [le_abs_self (alg.lamHat k j), hlamHat_b k, le_max_left B 0]
      have hh_eq : alg.prob.h (alg.x k) j = alg.upsilon k * (alg.lam k j - alg.lamHat k j) := by
        have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin l) ↦ v j)
          (alg.upsilon_smul_lam_eq (h.upsilon_pos k))
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at h1
        linarith
      rw [hh_eq]
      exact mul_pos hlam_pos (mul_pos (h.upsilon_pos k) hdiff_pos)
    · have hev := hbot.eventually (Filter.Iio_mem_atBot (-(max B 0)))
      rw [eventually_inf_principal, eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun k hkL hkN ↦ ?_⟩
      have hlam_lt : alg.lam k j < -(max B 0) := hN k hkN hkL
      have hlam_neg : alg.lam k j < 0 := lt_of_lt_of_le hlam_lt (neg_nonpos.2 (le_max_right _ _))
      have hdiff_neg : alg.lam k j - alg.lamHat k j < 0 := by
        linarith [neg_le_abs (alg.lamHat k j), hlamHat_b k, le_max_left B 0]
      have hh_eq : alg.prob.h (alg.x k) j = alg.upsilon k * (alg.lam k j - alg.lamHat k j) := by
        have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin l) ↦ v j)
          (alg.upsilon_smul_lam_eq (h.upsilon_pos k))
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at h1
        linarith
      rw [hh_eq]
      exact mul_pos_of_neg_of_neg hlam_neg (mul_neg_of_pos_of_neg (h.upsilon_pos k) hdiff_neg)
  obtain ⟨N, hN⟩ := htail
  let L_j : Set ℕ := L ∩ Set.Ici N
  have hLj_inf : L_j.Infinite := infinite_inter_Ici hL_inf N
  exact ⟨L_j, Set.inter_subset_left, hLj_inf, fun k hk ↦ hN k hk.1 hk.2⟩

/-- If `alg.IsElasticALM` satisfies `μ̂^k_i ≤ μ^{k-1}_i` for all `k ≥ 1` and `{λ̂^k}` is
norm-bounded, then multiplier divergence implies constraint infeasibility along `Set.univ`. -/
theorem multiplierDivergenceImpliesInfeasibility_of_muHat_le (h : alg.IsElasticALM)
    (hmu_le : ∀ k ≥ 1, ∀ i : Fin m, alg.muHat k i ≤ alg.mu (k - 1) i)
    (hlam_bdd : ∃ B : ℝ, ∀ k, ‖alg.lamHat k‖ ≤ B) :
    alg.MultiplierDivergenceImpliesInfeasibility Set.univ :=
  ⟨fun _ _ hL_inf _ hL_top ↦ ineq_divergence_of_muHat_le h hmu_le hL_inf hL_top,
   fun _ _ hL_inf _ hL_div ↦ eq_divergence_of_bounded_lamHat h hlam_bdd hL_inf hL_div⟩

/-- If `alg.IsElasticALM` holds with `0 ≤ barRho`, `lamMin j ≤ lamMax j` componentwise, and
for all `k ≥ 1` the safeguarded multiplier estimates satisfy
`μ̂^k = max{0, min{μ^{k-1}, ϱ_k μ_{\max}}}` and
`λ̂^k = max{\bar\rho_k λ_{\min}, min{λ^{k-1}, \bar\rho_k λ_{\max}}}` with
`\bar\rho_k = min{ϱ_k, \bar\rho}`, then multiplier divergence implies constraint infeasibility
along `Set.univ`. -/
theorem multiplierDivergenceImpliesInfeasibility_of_projection (h : alg.IsElasticALM)
    (muMax : EuclideanSpace ℝ (Fin m)) (lamMin lamMax : EuclideanSpace ℝ (Fin l))
    {barRho : ℝ} (hbarRho : 0 ≤ barRho) (hlam_ord : ∀ j, lamMin j ≤ lamMax j)
    (hmu_proj : ∀ k ≥ 1,
      alg.muHat k = coordMax 0 (coordMin (alg.mu (k - 1)) (alg.rho k • muMax)))
    (hlam_proj : ∀ k ≥ 1,
      alg.lamHat k = coordMax (min (alg.rho k) barRho • lamMin)
        (coordMin (alg.lam (k - 1)) (min (alg.rho k) barRho • lamMax))) :
    alg.MultiplierDivergenceImpliesInfeasibility Set.univ := by
  have hmu_le : ∀ k ≥ 1, ∀ i : Fin m, alg.muHat k i ≤ alg.mu (k - 1) i := by
    intro k hk i
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (hmu_proj k hk)
    simp only [coordMax_apply, PiLp.zero_apply, coordMin_apply] at hcoord
    rw [hcoord]
    exact max_le (alg.mu_nonneg (h.upsilon_pos (k - 1)) i) (min_le_left _ _)
  have hlam_bdd : ∃ B : ℝ, ∀ k, ‖alg.lamHat k‖ ≤ B := by
    let B0 := ‖alg.lamHat 0‖
    let Bbox : EuclideanSpace ℝ (Fin l) :=
      WithLp.toLp 2 (fun j ↦ max |barRho * lamMin j| |barRho * lamMax j|)
    refine ⟨max B0 ‖Bbox‖, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right B0 ‖Bbox‖)
      have hcoord : ∀ j : Fin l, |alg.lamHat k j| ≤ Bbox j := fun j ↦ by
        have hk_eq := congr_arg (fun v : EuclideanSpace ℝ (Fin l) ↦ v j) (hlam_proj k hk)
        simp only [coordMax_apply, PiLp.smul_apply, smul_eq_mul, coordMin_apply] at hk_eq
        have hr_nn : 0 ≤ min (alg.rho k) barRho := le_min (h.rho_pos k).le hbarRho
        have hr_le : min (alg.rho k) barRho ≤ barRho := min_le_right _ _
        have hlo : min (alg.rho k) barRho * lamMin j ≤ alg.lamHat k j := by
          rw [hk_eq]; exact le_max_left _ _
        have hhi : alg.lamHat k j ≤ min (alg.rho k) barRho * lamMax j := by
          rw [hk_eq]
          exact max_le (mul_le_mul_of_nonneg_left (hlam_ord j) hr_nn) (min_le_right _ _)
        have hlo' : -|barRho * lamMin j| ≤ alg.lamHat k j := by
          rcases le_total 0 (lamMin j) with hlnn | hlnp
          · have : 0 ≤ min (alg.rho k) barRho * lamMin j := mul_nonneg hr_nn hlnn
            linarith [abs_nonneg (barRho * lamMin j)]
          · have h1 : barRho * lamMin j ≤ min (alg.rho k) barRho * lamMin j :=
              mul_le_mul_of_nonpos_right hr_le hlnp
            have h2 : -|barRho * lamMin j| = barRho * lamMin j := by
              rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hbarRho hlnp), neg_neg]
            linarith
        have hhi' : alg.lamHat k j ≤ |barRho * lamMax j| := by
          rcases le_total 0 (lamMax j) with hlnn | hlnp
          · have h1 : min (alg.rho k) barRho * lamMax j ≤ barRho * lamMax j :=
              mul_le_mul_of_nonneg_right hr_le hlnn
            exact hhi.trans (h1.trans (le_abs_self _))
          · have h1 : min (alg.rho k) barRho * lamMax j ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hr_nn hlnp
            exact hhi.trans (h1.trans (abs_nonneg _))
        exact abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans hlo', hhi'.trans (le_max_right _ _)⟩
      have hsq : ‖alg.lamHat k‖ ^ 2 ≤ ‖Bbox‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs]
        have hnn : 0 ≤ Bbox j := le_trans (abs_nonneg _) (le_max_left _ _)
        exact sq_le_sq.2 (by rw [abs_of_nonneg hnn]; exact hcoord j)
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  exact h.multiplierDivergenceImpliesInfeasibility_of_muHat_le hmu_le hlam_bdd

/-- When the primal sequence converges as a whole (`x^k → xBar`) with `C^1` data, null
tolerances `ε_k → 0`, approximate subproblem stationarity, extended strong quasinormality at
`xBar`, and the repaired Euclidean box-projection rules for `k ≥ 1` (`0 ≤ barRho`,
`lamMin j ≤ lamMax j`), `{(μ^k, λ^k)}` is bounded, `xBar` is stationary for `alg.prob`, and
every dual accumulation point certifies stationarity of `xBar`. -/
theorem isStationary_of_projection_hasExtendedSQN (h : alg.IsElasticALM)
    (hf : ContDiff ℝ 1 alg.prob.f) (hg : ContDiff ℝ 1 alg.prob.g) (hh : ContDiff ℝ 1 alg.prob.h)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : Tendsto alg.x atTop (𝓝 xBar))
    (hsqn : alg.prob.HasExtendedSQN xBar)
    (muMax : EuclideanSpace ℝ (Fin m)) (lamMin lamMax : EuclideanSpace ℝ (Fin l))
    {barRho : ℝ} (hbarRho : 0 ≤ barRho) (hlam_ord : ∀ j, lamMin j ≤ lamMax j)
    (hmu_proj : ∀ k ≥ 1,
      alg.muHat k = coordMax 0 (coordMin (alg.mu (k - 1)) (alg.rho k • muMax)))
    (hlam_proj : ∀ k ≥ 1,
      alg.lamHat k = coordMax (min (alg.rho k) barRho • lamMin)
        (coordMin (alg.lam (k - 1)) (min (alg.rho k) barRho • lamMax))) :
    (∃ R : ℝ, ∀ k, ‖alg.mu k‖ + ‖alg.lam k‖ ≤ R) ∧
      alg.prob.IsStationary xBar ∧
      ∀ (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)),
        MapClusterPt (μ, lam) atTop (fun k ↦ (alg.mu k, alg.lam k)) →
        alg.prob.IsMultiplierFor xBar μ lam := by
  have hxUniv : Tendsto alg.x (atTop ⊓ 𝓟 Set.univ) (𝓝 xBar) := by simpa using hx
  have hdiv := h.multiplierDivergenceImpliesInfeasibility_of_projection muMax lamMin lamMax
    hbarRho hlam_ord hmu_proj hlam_proj
  obtain ⟨⟨R, hR⟩, hstat, hmult⟩ := h.isStationary_of_hasExtendedSQN hf hg hh heps hsub
    Set.infinite_univ hxUniv hsqn hdiv
  refine ⟨⟨R, fun k ↦ hR k (Set.mem_univ k)⟩, hstat, fun μ lam hcl ↦ hmult μ lam ?_⟩
  simpa using hcl

/-- Under the zero-reset safeguarding rule (`μ̂^k_i = μ^{k-1}_i` when `μ^{k-1}_i ≤ ϱ_k μ_{\max, i}`
and `μ̂^k_i = 0` otherwise, for `k ≥ 1`), together with norm-bounded `{λ̂^k}`, multiplier
divergence implies constraint infeasibility along `Set.univ`. -/
theorem multiplierDivergenceImpliesInfeasibility_of_reset (h : alg.IsElasticALM)
    (muMax : EuclideanSpace ℝ (Fin m))
    (hreset : ∀ k ≥ 1, ∀ i : Fin m,
      alg.muHat k i = if alg.mu (k - 1) i ≤ alg.rho k * muMax i then alg.mu (k - 1) i else 0)
    (hlam_bdd : ∃ B : ℝ, ∀ k, ‖alg.lamHat k‖ ≤ B) :
    alg.MultiplierDivergenceImpliesInfeasibility Set.univ := by
  refine h.multiplierDivergenceImpliesInfeasibility_of_muHat_le (fun k hk i ↦ ?_) hlam_bdd
  rw [hreset k hk i]
  split_ifs
  · exact le_rfl
  · exact alg.mu_nonneg (h.upsilon_pos (k - 1)) i

end SafeguardingRules
end IsElasticALM
end ElasticALM

/-! ### 5. Concrete Intended-Domain `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section NonVacuity

private noncomputable def toLp1CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : E →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L)

private lemma toLp1CLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) (i : Fin 1) : toLp1CLM L x i = L x := rfl

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: extended strong quasinormality holds at
`(0, 0)` for `g(x) = -x_0^2`, `h(x) = x_1`, while extended MFCQ fails. -/
theorem exists_hasExtendedSQN_not_hasExtendedMFCQ_fin2 :
    ∃ (P : NLP 2 1 1) (xBar : EuclideanSpace ℝ (Fin 2)),
      P.HasExtendedSQN xBar ∧ ¬ P.HasExtendedMFCQ xBar := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let P : NLP 2 1 1 :=
    { f := fun _ ↦ 0
      g := fun x ↦ WithLp.toLp 2 (fun _ ↦ -(x 0) ^ 2)
      h := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 1) }
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  have hg_deriv : fderiv ℝ P.g xBar = 0 := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(p0 x) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) xBar := by
      have hc := p0.hasFDerivAt (x := xBar)
      have hmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(p0 x * p0 x))
          (-(p0 xBar • p0 + p0 xBar • p0)) xBar := (hc.mul hc).neg
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(p0 x * p0 x)) =
          fun x ↦ -(p0 x) ^ 2 := by funext x; ring
      rw [heq] at hmul
      simpa [p0, xBar] using hmul
    have hcomp : HasFDerivAt P.g
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) xBar := by
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := toLp1CLM (ContinuousLinearMap.id ℝ ℝ)
      have h1 := L.hasFDerivAt.comp xBar h0
      have hL : (fun x ↦ L (-(p0 x) ^ 2)) = P.g := by
        ext x i
        simp [L, toLp1CLM_apply, P, p0]
      simpa only [Function.comp_def, hL, ContinuousLinearMap.comp_zero] using h1
    exact hcomp.fderiv
  have hh_deriv : HasFDerivAt P.h (toLp1CLM p1) xBar := by
    have heq : P.h = toLp1CLM p1 := by
      ext x i
      simp [P, toLp1CLM_apply, p1]
    rw [heq]
    exact (toLp1CLM p1).hasFDerivAt
  refine ⟨P, xBar, ?_, ?_⟩
  · rw [NLP.hasExtendedSQN_iff]
    rintro ⟨μ, lam, hsing, hy, -⟩
    have hlam0 : lam = 0 := by
      have hgrad := hsing.2.1
      rw [hg_deriv, map_zero, zero_apply, zero_add] at hgrad
      have heq_f := hh_deriv.fderiv
      have hinner := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦
        ⟪v, WithLp.toLp 2 ![0, 1]⟫_ℝ) hgrad
      rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left, heq_f] at hinner
      ext i
      fin_cases i
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLp1CLM_apply, p1]
        using hinner
    have hμ0_ne : μ 0 ≠ 0 := by
      rcases hsing.1 with hμ | hlam
      · intro hz
        apply hμ
        ext i; fin_cases i; exact hz
      · exact absurd hlam0 hlam
    obtain ⟨y, -, hy_pos⟩ := hy 0 hμ0_ne
    have h0 := hy_pos 0
    simp only [P] at h0
    linarith [sq_nonneg (y 0 0)]
  · rw [NLP.hasExtendedMFCQ_iff]
    intro hmfcq
    apply hmfcq
    refine ⟨WithLp.toLp 2 (fun _ ↦ 1), 0, ?_, ?_, ?_, ?_⟩
    · left; intro h0
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp at this
    · rw [hg_deriv, map_zero, zero_apply, map_zero, add_zero]
    · intro i; fin_cases i; norm_num
    · have hcm : coordMin 0 (P.g xBar) = 0 := by
        ext i; simp [P, xBar, coordMin_apply]
      rw [hcm, inner_zero_right]

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)` for an elastically safeguarded
ALM sequence with `C^1` data, approximate subproblem stationarity, extended MFCQ, extended
strong quasinormality, and stationary convergence. -/
theorem exists_elasticALM_stationary_fin2 :
    ∃ (alg : ElasticALM 2 1 1) (xBar : EuclideanSpace ℝ (Fin 2)),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧
      ContDiff ℝ 1 alg.prob.g ∧
      ContDiff ℝ 1 alg.prob.h ∧
      Tendsto alg.x atTop (𝓝 xBar) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k) 0 (alg.x k)) ∧
      alg.prob.HasExtendedMFCQ xBar ∧
      alg.prob.HasExtendedSQN xBar ∧
      alg.prob.IsStationary xBar := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let P : NLP 2 1 1 :=
    { f := fun x ↦ x 0 + x 1
      g := fun x ↦ WithLp.toLp 2 (fun _ ↦ -(x 0))
      h := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 1) }
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  let μ0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let lam0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  let boxG : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 2))
  let boxH : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ -2)) (WithLp.toLp 2 (fun _ ↦ 2))
  let alg : ElasticALM 2 1 1 :=
    { prob := P
      upsilon0 := 1
      safeG := boxG
      safeH := boxH
      tau := 1 / 2
      gamma := 1 / 4
      eta := 3 / 8
      x := fun _ ↦ xBar
      muHat := fun _ ↦ μ0
      lamHat := fun _ ↦ lam0
      upsilon := fun _ ↦ 1
      rho := fun _ ↦ 1 }
  have hcomp_box : ∀ a b : ℝ, a ≤ b →
      IsCompact (boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))) := fun a b _ ↦ by
    have heq : boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm '' Set.pi Set.univ (fun _ ↦ Set.Icc a b) := by
      ext v
      simp only [mem_boxSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left]
      constructor
      · intro hv
        refine ⟨WithLp.ofLp v, fun i ↦ hv i, rfl⟩
      · rintro ⟨w, hw, rfl⟩ i
        exact hw i
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  have hf_cd : ContDiff ℝ 1 P.f := p0.contDiff.add p1.contDiff
  have hg_cd : ContDiff ℝ 1 P.g := by
    have heq : P.g = toLp1CLM (-p0) := by ext x i; simp [P, toLp1CLM_apply, p0]
    rw [heq]
    exact (toLp1CLM (-p0)).contDiff
  have hh_cd : ContDiff ℝ 1 P.h := by
    have heq : P.h = toLp1CLM p1 := by ext x i; simp [P, toLp1CLM_apply, p1]
    rw [heq]
    exact (toLp1CLM p1).contDiff
  have hg_fd : fderiv ℝ P.g xBar = toLp1CLM (-p0) := by
    have heq : P.g = toLp1CLM (-p0) := by ext y i; simp [P, toLp1CLM_apply, p0]
    rw [heq]
    exact (toLp1CLM (-p0)).hasFDerivAt.fderiv
  have hh_fd : fderiv ℝ P.h xBar = toLp1CLM p1 := by
    have heq : P.h = toLp1CLM p1 := by ext y i; simp [P, toLp1CLM_apply, p1]
    rw [heq]
    exact (toLp1CLM p1).hasFDerivAt.fderiv
  have hAlg : alg.IsElasticALM := by
    refine ⟨one_pos, ⟨μ0, fun i ↦ by fin_cases i; norm_num [μ0]⟩, hcomp_box 0 2 (by norm_num),
      ⟨lam0, fun i ↦ by fin_cases i; norm_num [lam0]⟩, hcomp_box (-2) 2 (by norm_num),
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
      rfl, rfl, fun k ↦ ⟨⟨μ0, fun i ↦ by fin_cases i; norm_num [μ0], one_smul _ _⟩,
        ⟨lam0, fun i ↦ by fin_cases i; norm_num [lam0], one_smul _ _⟩⟩, fun k ↦ ?_⟩
    · dsimp only [alg]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · have hres0 : alg.residual k = 0 := by
        rw [alg.residual_eq_max_norm_coordMax k]
        dsimp only [alg]
        have h1 : coordMax (P.g xBar) (-((1 : ℝ) • μ0)) = 0 := by
          ext i; simp [P, xBar, μ0]
        have h2 : P.h xBar = 0 := by ext i; simp [P, xBar]
        rw [h1, h2, norm_zero, max_self]
      by_cases hk0 : k = 0
      · simp [hk0, alg]
      · have hle : alg.residual k ≤ alg.tau * alg.residual (k - 1) := by
          rw [hres0]
          have hpos : 0 ≤ alg.tau * alg.residual (k - 1) := by
            rw [ElasticALM.residual_def]
            exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_of_le_right (norm_nonneg _))
          exact hpos
        rw [ite_eq_left (Or.inr hle)]
        exact ⟨rfl, rfl⟩
  have hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      0 (alg.x k) := fun k ↦ by
    rw [NLP.isApproxStationary_iff]
    have hf_d := (hf_cd.differentiable one_ne_zero) xBar
    have hg_d := (hg_cd.differentiable one_ne_zero) xBar
    have hh_d := (hh_cd.differentiable one_ne_zero) xBar
    change ‖gradient (fun y ↦ P.augLag 1 y μ0 lam0) xBar‖ ≤ 0
    rw [P.gradient_augLag one_pos μ0 lam0 hf_d hg_d hh_d]
    have hgrad_sum : gradient P.f xBar +
        (fderiv ℝ P.g xBar).adjoint (coordMax 0 (μ0 + (1 : ℝ)⁻¹ • P.g xBar)) +
        (fderiv ℝ P.h xBar).adjoint (lam0 + (1 : ℝ)⁻¹ • P.h xBar) = 0 := by
      have hg_arg : coordMax 0 (μ0 + (1 : ℝ)⁻¹ • P.g xBar) = μ0 := by
        ext i; fin_cases i; simp [P, xBar, μ0]
      have hh_arg : lam0 + (1 : ℝ)⁻¹ • P.h xBar = lam0 := by
        ext i; fin_cases i; simp [P, xBar, lam0]
      rw [hg_arg, hh_arg]
      apply ext_inner_right ℝ; intro w
      rw [inner_zero_left, inner_add_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      have hfd_f : HasGradientAt P.f (WithLp.toLp 2 ![1, 1]) xBar := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hsum : HasFDerivAt P.f (p0 + p1) xBar := p0.hasFDerivAt.add p1.hasFDerivAt
        convert hsum using 1
        ext v
        simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, p0, p1]
      rw [hfd_f.gradient, hg_fd, hh_fd]
      simp [PiLp.inner_apply, Fin.sum_univ_two, toLp1CLM_apply, p0, p1, μ0, lam0]
    rw [hgrad_sum, norm_zero]
  have hmfcq : P.HasExtendedMFCQ xBar := by
    rw [NLP.hasExtendedMFCQ_iff]
    rintro ⟨μ, lam, hsing⟩
    have hgrad := hsing.2.1
    rw [hg_fd, hh_fd] at hgrad
    have hμ0 : μ 0 = 0 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, WithLp.toLp 2 ![1, 0]⟫_ℝ) hgrad
      rw [inner_zero_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left] at h0
      have h0' : -μ 0 = 0 := by
        simpa [PiLp.inner_apply, toLp1CLM_apply, p0, p1] using h0.symm
      linarith
    have hlam0 : lam 0 = 0 := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, WithLp.toLp 2 ![0, 1]⟫_ℝ) hgrad
      rw [inner_zero_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left] at h1
      simpa [PiLp.inner_apply, toLp1CLM_apply, p0, p1] using h1
    rcases hsing.1 with hμ | hlam
    · exact hμ (by ext i; fin_cases i; simpa using hμ0)
    · exact hlam (by ext i; fin_cases i; simpa using hlam0)
  have hx_tend : Tendsto alg.x (atTop ⊓ 𝓟 Set.univ) (𝓝 xBar) := by simp [alg]
  have hconv := hAlg.isStationary_of_hasExtendedMFCQ hf_cd hg_cd hh_cd tendsto_const_nhds hsub
    Set.infinite_univ hx_tend hmfcq
  exact ⟨alg, xBar, hAlg, hf_cd, hg_cd, hh_cd, tendsto_const_nhds, hsub, hmfcq,
    hmfcq.hasExtendedSQN, hconv.2.1⟩

end NonVacuity

end Papers.arxiv_2607_02697
