module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Papers.arxiv_2609_06875.Grassmann.Perturbation
public import Papers.arxiv_2609_06875.Robustness.Residual

import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Norm
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Corollaries

/-!
# Wedin's `sin Θ` Theorem and Subspace / Pairwise Distance Robustness

This module formalizes Theorem 3 (`\label{thm:robustness}`, Eqs.
`\label{eq:robustness_gap_condition}`) and Corollary 2 (`\label{cor:pairwise_robustness}`, Eq.
`\label{eq:pairwise_robustness}`) in Section III-D of Sutavani and
Vaidya, *"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"*
(`arXiv:2609.06875v1`, `arxiv_final.tex`):

* `wedin_norm_sinThetaMap_le`: Wedin's `sin Θ` theorem for dominant `r`-dimensional left singular
  subspaces of finite-dimensional real linear maps, proved via Hermitian dilation
  (`LinearMap.hermitianDilation`) and the interval/exterior Davis–Kahan `sin Θ` theorem.
* `robustnessConst`, `robustnessConst_pos`: rank-dependent constant `C_{\star,r} > 0`.
* `thm_robustness_sinTheta`, `thm_robustness_distance`: Theorem 3.
* `cor_pairwise_robustness`: Corollary 2.
* `exists_robustness_nontrivial_witness`: concrete horizon-2 non-vacuity witness with nonzero
  residual and nontrivial truncation (`σ_0 = 10 > σ_1 = 5 > 0`, `‖E‖ = 1 < Δ / 2`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open Module
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Wedin's `sin Θ` Theorem via Hermitian Dilation -/

section WedinSinTheta

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- An eigenvector `(x, y)` of the Hermitian dilation of `H` lying in the orthogonal complement of
the point-spectral subspace selected by `{μ | μ² ∈ [σ_{r-1}(H)², ∞)}` has eigenvalue `|μ| ≤ σ_r(H)`.
-/
private theorem abs_le_singularValues_of_mem_orthogonal_pointSpectralSubspace
    (H : E →ₗ[ℝ] F) (r : ℕ) :
    Module.End.PointSpectrumIn H.hermitianDilation
      (Module.End.pointSpectralSubspace H.hermitianDilation
        ((· ^ 2) ⁻¹' Set.Ici (H.singularValues (r - 1) ^ 2)))ᗮ
      (Set.Icc (-H.singularValues r) (H.singularValues r)) := by
  let Λ : Set ℝ := Set.Ici (H.singularValues (r - 1) ^ 2)
  rw [Module.End.pointSpectrumIn_iff]
  intro z hzWperp hz0 μ hzEig
  have hzcompl : z ∈ Module.End.pointSpectralSubspace H.hermitianDilation (((· ^ 2) ⁻¹' Λ)ᶜ) := by
    rwa [← H.isSymmetric_hermitianDilation.orthogonal_pointSpectralSubspace]
  have hzpre : z ∈ Module.End.pointSpectralSubspace H.hermitianDilation
      ((· ^ 2) ⁻¹' (Set.Iio (H.singularValues (r - 1) ^ 2))) := by
    have hset : (((· ^ 2) ⁻¹' Λ)ᶜ : Set ℝ) =
        (· ^ 2) ⁻¹' (Set.Iio (H.singularValues (r - 1) ^ 2)) := by
      ext t
      simp [Λ]
    rwa [hset] at hzcompl
  have hmem := (H.mem_pointSpectralSubspace_hermitianDilation_preimage_sq_iff
    (Set.Iio (H.singularValues (r - 1) ^ 2))).mp hzpre
  have hzPair := H.mem_eigenspace_hermitianDilation_iff.mp (Module.End.mem_eigenspace_iff.mpr hzEig)
  have hsqE : (H.adjoint ∘ₗ H) z.fst = (μ ^ 2 : ℝ) • z.fst := by
    rw [LinearMap.comp_apply, hzPair.2, map_smul, hzPair.1, smul_smul, sq]
    simp
  have hsqF : (H ∘ₗ H.adjoint) z.snd = (μ ^ 2 : ℝ) • z.snd := by
    rw [LinearMap.comp_apply, hzPair.1, map_smul, hzPair.2, smul_smul, sq]
    simp
  have hμsq_le : μ ^ 2 ≤ H.singularValues r ^ 2 := by
    by_cases hfst0 : z.fst = 0
    · have hsnd0 : z.snd ≠ 0 := by
        intro hsnd0
        apply hz0
        apply WithLp.ofLp_injective 2
        ext <;> simp [hfst0, hsnd0]
      have hspecF := H.pointSpectrumIn_leftSingularSubspace
        (Set.Iio (H.singularValues (r - 1) ^ 2))
      have hμ2lt : μ ^ 2 < H.singularValues (r - 1) ^ 2 := by
        have hmem_eig : μ ^ 2 ∈ Module.End.restrictedPointSpectrum (H ∘ₗ H.adjoint)
            (H.leftSingularSubspace (Set.Iio (H.singularValues (r - 1) ^ 2))) :=
          Module.End.mem_restrictedPointSpectrum hmem.2 hsnd0 hsqF
        exact Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp hspecF hmem_eig
      have hev : Module.End.HasEigenvalue (H ∘ₗ H.adjoint) (μ ^ 2) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hsqF, hsnd0⟩
      obtain ⟨i, hi⟩ := H.isSymmetric_self_comp_adjoint.exists_eigenvalues_eq rfl hev
      rw [← H.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl i.2] at hi
      have hhi : H.singularValues i.1 ^ 2 = μ ^ 2 := by simpa using hi
      have hlt_sv : H.singularValues i.1 < H.singularValues (r - 1) := by
        have hsq_lt : H.singularValues i.1 ^ 2 < H.singularValues (r - 1) ^ 2 := hhi ▸ hμ2lt
        by_contra hge
        have hsq_ge : H.singularValues (r - 1) ^ 2 ≤ H.singularValues i.1 ^ 2 :=
          pow_le_pow_left₀ (H.singularValues_nonneg _) (not_lt.mp hge) 2
        exact not_le_of_gt hsq_lt hsq_ge
      have hir : r ≤ i.1 := by
        by_contra hilt
        exact not_le_of_gt hlt_sv
          (H.singularValues_antitone (Nat.le_sub_one_of_lt (not_le.mp hilt)))
      rw [← hhi]
      exact H.sq_singularValues_antitone hir
    · have hspecE := H.pointSpectrumIn_rightSingularSubspace
        (Set.Iio (H.singularValues (r - 1) ^ 2))
      have hμ2lt : μ ^ 2 < H.singularValues (r - 1) ^ 2 := by
        have hmem_eig : μ ^ 2 ∈ Module.End.restrictedPointSpectrum (H.adjoint ∘ₗ H)
            (H.rightSingularSubspace (Set.Iio (H.singularValues (r - 1) ^ 2))) :=
          Module.End.mem_restrictedPointSpectrum hmem.1 hfst0 hsqE
        exact Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp hspecE hmem_eig
      have hev : Module.End.HasEigenvalue (H.adjoint ∘ₗ H) (μ ^ 2) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hsqE, hfst0⟩
      obtain ⟨i, hi⟩ := H.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq rfl hev
      rw [← H.sq_singularValues_fin rfl i] at hi
      have hhi : H.singularValues i.1 ^ 2 = μ ^ 2 := by simpa using hi
      have hlt_sv : H.singularValues i.1 < H.singularValues (r - 1) := by
        have hsq_lt : H.singularValues i.1 ^ 2 < H.singularValues (r - 1) ^ 2 := hhi ▸ hμ2lt
        by_contra hge
        have hsq_ge : H.singularValues (r - 1) ^ 2 ≤ H.singularValues i.1 ^ 2 :=
          pow_le_pow_left₀ (H.singularValues_nonneg _) (not_lt.mp hge) 2
        exact not_le_of_gt hsq_lt hsq_ge
      have hir : r ≤ i.1 := by
        by_contra hilt
        exact not_le_of_gt hlt_sv
          (H.singularValues_antitone (Nat.le_sub_one_of_lt (not_le.mp hilt)))
      rw [← hhi]
      exact H.sq_singularValues_antitone hir
  have habs : |μ| ≤ H.singularValues r :=
    (sq_le_sq₀ (abs_nonneg μ) (H.singularValues_nonneg r)).mp (by rwa [sq_abs])
  exact abs_le.mp habs

private theorem starProjection_pointSpectralSubspace_hermitianDilation_zero_snd
    (A : E →ₗ[ℝ] F) (Λ : Set ℝ) (y : F) :
    (Module.End.pointSpectralSubspace A.hermitianDilation ((· ^ 2) ⁻¹' Λ)).starProjection
        (WithLp.toLp 2 ((0 : E), y)) =
      WithLp.toLp 2 ((0 : E), (A.leftSingularSubspace Λ).starProjection y) := by
  let S : Submodule ℝ (WithLp 2 (E × F)) :=
    Module.End.pointSpectralSubspace A.hermitianDilation ((· ^ 2) ⁻¹' Λ)
  let V : Submodule ℝ F := A.leftSingularSubspace Λ
  change S.starProjection (WithLp.toLp 2 ((0 : E), y)) =
    WithLp.toLp 2 ((0 : E), V.starProjection y)
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := S)
    (by
      rw [A.mem_pointSpectralSubspace_hermitianDilation_preimage_sq_iff]
      exact ⟨Submodule.zero_mem _, V.starProjection_apply_mem y⟩)
    (by
      intro w hw
      rw [A.mem_pointSpectralSubspace_hermitianDilation_preimage_sq_iff] at hw
      rw [WithLp.prod_inner_apply]
      change ⟪(0 : E) - 0, w.fst⟫_ℝ + ⟪y - V.starProjection y, w.snd⟫_ℝ = 0
      rw [sub_self, inner_zero_left, zero_add]
      exact V.starProjection_inner_eq_zero y w.snd hw.2)

/-- **Wedin's `sin Θ` theorem (via Hermitian dilation)** for finite-dimensional real linear maps:
under the singular-value gap condition `0 < singularValueGap Hbar r` and
`‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2`,
`‖(dominantLeftSingularSubspace H r).sinThetaMap (dominantLeftSingularSubspace Hbar r)‖ ≤
  ‖(H - Hbar).toContinuousLinearMap‖ /
    (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖)`
and
`‖(H - Hbar).toContinuousLinearMap‖ /
    (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖) ≤
  2 * ‖(H - Hbar).toContinuousLinearMap‖ / singularValueGap Hbar r`. -/
theorem wedin_norm_sinThetaMap_le (Hbar H : E →ₗ[ℝ] F) {r : ℕ}
    (hΔ : 0 < singularValueGap Hbar r)
    (hE : ‖(H - Hbar).toContinuousLinearMap‖ < singularValueGap Hbar r / 2) :
    ‖(dominantLeftSingularSubspace H r).sinThetaMap
        (dominantLeftSingularSubspace Hbar r)‖ ≤
      ‖(H - Hbar).toContinuousLinearMap‖ /
        (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖) ∧
    ‖(H - Hbar).toContinuousLinearMap‖ /
        (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖) ≤
      2 * ‖(H - Hbar).toContinuousLinearMap‖ / singularValueGap Hbar r := by
  have hr : r ≤ Module.finrank ℝ F := le_finrank_of_singularValueGap_pos hΔ
  have hr0 : 0 < r := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    subst h
    simp at hΔ
  have hsep_pos : 0 < singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖ := by
    linarith [hE]
  have hhalf_lt : singularValueGap Hbar r / 2 <
      singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖ := by
    linarith [hE]
  have hsecond :
      ‖(H - Hbar).toContinuousLinearMap‖ /
          (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖) ≤
        2 * ‖(H - Hbar).toContinuousLinearMap‖ / singularValueGap Hbar r := by
    rw [div_le_div_iff₀ hsep_pos hΔ]
    have hnn : 0 ≤ ‖(H - Hbar).toContinuousLinearMap‖ := norm_nonneg _
    nlinarith
  refine ⟨?_, hsecond⟩
  rcases eq_or_lt_of_le hr with hr_eq | hr_lt
  · have hU : dominantLeftSingularSubspace H r = ⊤ :=
      dominantLeftSingularSubspace_of_finrank_le H hr0.ne' hr_eq.ge
    have hUbar : dominantLeftSingularSubspace Hbar r = ⊤ :=
      dominantLeftSingularSubspace_of_finrank_le Hbar hr0.ne' hr_eq.ge
    rw [hU, hUbar, Submodule.sinThetaMap_self, norm_zero]
    exact div_nonneg (norm_nonneg _) hsep_pos.le
  · have hgapHbar : HasDominantSingularGap Hbar r :=
      hasDominantSingularGap_of_singularValueGap_pos hΔ
    have hgapH : HasDominantSingularGap H r :=
      hasDominantSingularGap_of_norm_sub_lt hΔ hE
    set U : Submodule ℝ F := dominantLeftSingularSubspace H r
    set Ubar : Submodule ℝ F := dominantLeftSingularSubspace Hbar r
    have hdim_eq : Module.finrank ℝ U = Module.finrank ℝ Ubar :=
      (finrank_dominantLeftSingularSubspace hgapH).trans
        (finrank_dominantLeftSingularSubspace hgapHbar).symm
    have hU_eq : U = H.leftSingularSubspace (Set.Ici (H.singularValues (r - 1) ^ 2)) :=
      dominantLeftSingularSubspace_pos_of_lt H hr0 hr_lt
    have hUbar_eq : Ubar = Hbar.leftSingularSubspace (Set.Ici (Hbar.singularValues (r - 1) ^ 2)) :=
      dominantLeftSingularSubspace_pos_of_lt Hbar hr0 hr_lt
    set Λbar : Set ℝ := Set.Ici (Hbar.singularValues (r - 1) ^ 2)
    set Λ : Set ℝ := Set.Ici (H.singularValues (r - 1) ^ 2)
    set Wbar : Submodule ℝ (WithLp 2 (E × F)) :=
      Module.End.pointSpectralSubspace Hbar.hermitianDilation ((· ^ 2) ⁻¹' Λbar)
    set W : Submodule ℝ (WithLp 2 (E × F)) :=
      Module.End.pointSpectralSubspace H.hermitianDilation ((· ^ 2) ⁻¹' Λ)
    have hsin_comm : ‖U.sinThetaMap Ubar‖ = ‖Ubar.sinThetaMap U‖ := by
      rw [Submodule.norm_sinThetaMap, Submodule.norm_sinThetaMap,
        Submodule.directedProjectionGap_comm_of_finrank_eq U Ubar hdim_eq]
    have hstar_Wbar (y : F) :
        Wbar.starProjection (WithLp.toLp 2 ((0 : E), y)) =
          WithLp.toLp 2 ((0 : E), Ubar.starProjection y) := by
      simpa only [Wbar, Λbar, hUbar_eq] using
        starProjection_pointSpectralSubspace_hermitianDilation_zero_snd Hbar Λbar y
    have hstar_Wperp (y : F) :
        Wᗮ.starProjection (WithLp.toLp 2 ((0 : E), y)) =
          WithLp.toLp 2 ((0 : E), Uᗮ.starProjection y) := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
      have hstar_W : W.starProjection (WithLp.toLp 2 ((0 : E), y)) =
          WithLp.toLp 2 ((0 : E), U.starProjection y) := by
        simpa only [W, Λ, hU_eq] using
          starProjection_pointSpectralSubspace_hermitianDilation_zero_snd H Λ y
      rw [hstar_W]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    have hsin_le : ‖Ubar.sinThetaMap U‖ ≤ ‖Wbar.sinThetaMap W‖ := by
      rw [Submodule.sinThetaMap_def, Submodule.sinThetaMap_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have hnorm_snd : ‖(Uᗮ.starProjection ∘L Ubar.starProjection) y‖ =
          ‖(Wᗮ.starProjection ∘L Wbar.starProjection) (WithLp.toLp 2 ((0 : E), y))‖ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hstar_Wbar, hstar_Wperp,
          WithLp.norm_toLp_snd]
      calc ‖(Uᗮ.starProjection ∘L Ubar.starProjection) y‖
          = ‖(Wᗮ.starProjection ∘L Wbar.starProjection) (WithLp.toLp 2 ((0 : E), y))‖ := hnorm_snd
        _ ≤ ‖Wᗮ.starProjection ∘L Wbar.starProjection‖ * ‖WithLp.toLp 2 ((0 : E), y)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖Wᗮ.starProjection ∘L Wbar.starProjection‖ * ‖y‖ := by rw [WithLp.norm_toLp_snd]
    set δ : ℝ := Hbar.singularValues (r - 1) - H.singularValues r
    have hδ_ge : singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖ ≤ δ :=
      wedin_separation_ge Hbar H hΔ
    have hδ_pos : 0 < δ := hsep_pos.trans_le hδ_ge
    have hspec_Wperp : Module.End.PointSpectrumIn H.hermitianDilation Wᗮ
        (Set.Icc (-H.singularValues r) (H.singularValues r)) :=
      abs_le_singularValues_of_mem_orthogonal_pointSpectralSubspace H r
    have hspec_Wbar : Module.End.PointSpectrumIn Hbar.hermitianDilation Wbar
        (Set.Ioo (-H.singularValues r - δ) (H.singularValues r + δ))ᶜ := by
      refine (Module.End.pointSpectrumIn_pointSpectralSubspace Hbar.hermitianDilation
        ((· ^ 2) ⁻¹' Λbar)).mono le_rfl fun μ hμ ↦ ?_
      rw [Set.mem_preimage] at hμ
      change Hbar.singularValues (r - 1) ^ 2 ≤ μ ^ 2 at hμ
      have hle_abs : Hbar.singularValues (r - 1) ≤ |μ| := by
        rw [← sq_abs μ] at hμ
        exact (sq_le_sq₀ (Hbar.singularValues_nonneg _) (abs_nonneg μ)).mp hμ
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
      intro hleft
      rcases le_abs'.mp hle_abs with hle | hge
      · exfalso
        have : H.singularValues r + δ = Hbar.singularValues (r - 1) := by dsimp [δ]; ring
        linarith [H.singularValues_nonneg r, Hbar.singularValues_nonneg (r - 1)]
      · linarith
    have hgap_dil : Module.End.PointIntervalExteriorGap
        (H.hermitianDilation.toContinuousLinearMap :
          WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F)) Wᗮ
        (Hbar.hermitianDilation.toContinuousLinearMap :
          WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F)) Wbar
        (-H.singularValues r) (H.singularValues r) δ :=
      ⟨hspec_Wperp, hspec_Wbar⟩
    have hinvW : ∀ z ∈ W, H.hermitianDilation.toContinuousLinearMap z ∈ W := fun z hz ↦ by
      simpa only [LinearMap.coe_toContinuousLinearMap'] using
        (Module.End.map_pointSpectralSubspace_le (A := H.hermitianDilation)
          (Ω := (· ^ 2) ⁻¹' Λ)) (Submodule.mem_map_of_mem hz)
    have hinvWbar : ∀ z ∈ Wbar, Hbar.hermitianDilation.toContinuousLinearMap z ∈ Wbar :=
        fun z hz ↦ by
      simpa only [LinearMap.coe_toContinuousLinearMap'] using
        (Module.End.map_pointSpectralSubspace_le (A := Hbar.hermitianDilation)
          (Ω := (· ^ 2) ⁻¹' Λbar)) (Submodule.mem_map_of_mem hz)
    have hdk :=
      TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_map_sub_swap
        (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ (WithLp 2 (E × F)) (WithLp 2 (E × F)))
        (A := Hbar.hermitianDilation.toContinuousLinearMap)
        (B := H.hermitianDilation.toContinuousLinearMap)
        (U := Wbar) (V := W)
        Hbar.isSymmetric_hermitianDilation H.isSymmetric_hermitianDilation
        hinvWbar hinvW hgap_dil
    simp only [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      ← Submodule.sinThetaMap_def] at hdk
    have h1 :
        LinearMap.toContinuousLinearMap
            ((H.hermitianDilation.toContinuousLinearMap :
                WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F)) -
              (Hbar.hermitianDilation.toContinuousLinearMap :
                WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F))) =
          H.hermitianDilation.toContinuousLinearMap -
            Hbar.hermitianDilation.toContinuousLinearMap := by
      ext z
      simp
    rw [h1, LinearMap.norm_toContinuousLinearMap_hermitianDilation_sub, ← map_sub] at hdk
    have hmul_le : δ * ‖U.sinThetaMap Ubar‖ ≤ ‖(H - Hbar).toContinuousLinearMap‖ := by
      rw [hsin_comm]
      exact (mul_le_mul_of_nonneg_left hsin_le hδ_pos.le).trans hdk
    have hsep_mul_le :
        (singularValueGap Hbar r - ‖(H - Hbar).toContinuousLinearMap‖) * ‖U.sinThetaMap Ubar‖ ≤
          ‖(H - Hbar).toContinuousLinearMap‖ :=
      (mul_le_mul_of_nonneg_right hδ_ge (norm_nonneg _)).trans hmul_le
    exact (le_div_iff₀' hsep_pos).mpr hsep_mul_le

end WedinSinTheta

/-! ### 2. Theorem 3 and Corollary 2: Subspace and Pairwise Distance Robustness -/

section RobustnessTheorems

/-- Rank-dependent robustness constant `C_{\star,r} := 4 * grassmannRankFactor kind r > 0`
appearing in Theorem 3 (Eq. `\label{eq:distance_robustness}`) and Corollary 2
(Eq. `\label{eq:pairwise_robustness}`). -/
noncomputable def robustnessConst (kind : GrassmannDistanceKind) (r : ℕ) : ℝ :=
  4 * grassmannRankFactor kind r

/-- Unfolding lemma for `robustnessConst`. -/
theorem robustnessConst_def (kind : GrassmannDistanceKind) (r : ℕ) :
    robustnessConst kind r = 4 * grassmannRankFactor kind r :=
  (rfl)

/-- `robustnessConst kind r` is strictly positive for every Grassmannian distance kind and rank `r`.
-/
theorem robustnessConst_pos (kind : GrassmannDistanceKind) (r : ℕ) :
    0 < robustnessConst kind r := by
  rw [robustnessConst_def]
  exact mul_pos (by norm_num) (grassmannRankFactor_pos kind r)

variable {n N : ℕ} {ι : Type*} [Fintype ι]

/-- **Theorem 3 (`\label{thm:robustness}`, Eq. `\label{eq:sin_theta_robustness}`):**
Under `0 < Δ(D) = singularValueGap (idealHankelMap D ψ A L) r` and
`‖E_L(D)‖ < Δ(D) / 2` (Eq. `\label{eq:robustness_gap_condition}`), the dominant `r`-dimensional
behaviors `B_{L,r}(D)` and `\bar B_{L,r}(D)` both have dimension `r` and satisfy
`‖sin Θ(B_{L,r}(D), \bar B_{L,r}(D))‖₂ ≤ ‖E_L(D)‖ / (Δ(D) - ‖E_L(D)‖) ≤ 2 ‖E_L(D)‖ / Δ(D)`. -/
theorem thm_robustness_sinTheta (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L r : ℕ)
    (hΔ : 0 < singularValueGap (idealHankelMap D ψ A L) r)
    (hE : ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ <
      singularValueGap (idealHankelMap D ψ A L) r / 2) :
    Module.finrank ℝ (dominantBehavior D ψ L r) = r ∧
    Module.finrank ℝ (idealDominantBehavior D ψ A L r) = r ∧
    ‖(dominantBehavior D ψ L r).sinThetaMap (idealDominantBehavior D ψ A L r)‖ ≤
      ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
        (singularValueGap (idealHankelMap D ψ A L) r -
          ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖) ∧
    ‖(dominantBehavior D ψ L r).sinThetaMap (idealDominantBehavior D ψ A L r)‖ ≤
      2 * ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
        singularValueGap (idealHankelMap D ψ A L) r := by
  have hE' : ‖(liftedHankelMap D ψ L - idealHankelMap D ψ A L).toContinuousLinearMap‖ <
      singularValueGap (idealHankelMap D ψ A L) r / 2 := by
    simpa only [residualHankelMap_def] using hE
  have hgapIdeal : HasDominantSingularGap (idealHankelMap D ψ A L) r :=
    hasDominantSingularGap_of_singularValueGap_pos hΔ
  have hgapEmp : HasDominantSingularGap (liftedHankelMap D ψ L) r :=
    hasDominantSingularGap_of_norm_sub_lt hΔ hE'
  have hwedin := wedin_norm_sinThetaMap_le (idealHankelMap D ψ A L) (liftedHankelMap D ψ L) hΔ hE'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dominantBehavior_def]
    exact finrank_dominantLeftSingularSubspace hgapEmp
  · rw [idealDominantBehavior_def]
    exact finrank_dominantLeftSingularSubspace hgapIdeal
  · rw [dominantBehavior_def, idealDominantBehavior_def]
    simpa only [residualHankelMap_def] using hwedin.1
  · rw [dominantBehavior_def, idealDominantBehavior_def]
    simpa only [residualHankelMap_def] using hwedin.1.trans hwedin.2

/-- **Theorem 3 (`\label{thm:robustness}`, Eq. `\label{eq:distance_robustness}`):**
for every Grassmannian distance `kind : GrassmannDistanceKind`, under the hypotheses of
`thm_robustness_sinTheta`,
`d_⋆(B_{L,r}(D), \bar B_{L,r}(D)) ≤ robustnessConst kind r * (‖E_L(D)‖ / Δ(D))`. -/
theorem thm_robustness_distance (kind : GrassmannDistanceKind) (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L r : ℕ)
    (hΔ : 0 < singularValueGap (idealHankelMap D ψ A L) r)
    (hE : ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ <
      singularValueGap (idealHankelMap D ψ A L) r / 2) :
    grassmannDistance kind (dominantBehavior D ψ L r) (idealDominantBehavior D ψ A L r) ≤
      robustnessConst kind r *
        (‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
          singularValueGap (idealHankelMap D ψ A L) r) := by
  obtain ⟨hdimEmp, hdimIdeal, _, hsin⟩ := thm_robustness_sinTheta D ψ A L r hΔ hE
  have hdist := grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap kind
    hdimEmp hdimIdeal
  have hfac_pos := grassmannRankFactor_pos kind r
  have hle1 : grassmannRankFactor kind r *
      ‖(dominantBehavior D ψ L r).sinThetaMap (idealDominantBehavior D ψ A L r)‖ ≤
      grassmannRankFactor kind r *
        (2 * ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
          singularValueGap (idealHankelMap D ψ A L) r) :=
    mul_le_mul_of_nonneg_left hsin hfac_pos.le
  have hle2 : grassmannRankFactor kind r *
      (2 * ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
        singularValueGap (idealHankelMap D ψ A L) r) ≤
      robustnessConst kind r *
        (‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
          singularValueGap (idealHankelMap D ψ A L) r) := by
    have hratio : 0 ≤ ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
        singularValueGap (idealHankelMap D ψ A L) r :=
      div_nonneg (norm_nonneg _) hΔ.le
    rw [robustnessConst_def]
    calc grassmannRankFactor kind r *
          (2 * ‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D ψ A L) r)
        = (2 * grassmannRankFactor kind r) *
            (‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D ψ A L) r) := by ring
      _ ≤ (4 * grassmannRankFactor kind r) *
            (‖(residualHankelMap D ψ A L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D ψ A L) r) := by
          gcongr
          norm_num
  exact hdist.trans (hle1.trans hle2)

/-- **Corollary 2 (`\label{cor:pairwise_robustness}`, Eq. `\label{eq:pairwise_robustness}`):**
for two datasets `D₁` and `D₂` satisfying the gap and perturbation hypotheses of Theorem 3 at
horizon `L` and rank `r`, the measured truncated Koopman-behavioral distance
`d_{\star,r}^{NL}(D₁, D₂; L)` approximates its ideal counterpart
`d_\star(\bar B_{L,r}(D₁), \bar B_{L,r}(D₂))` within
`robustnessConst kind r * (‖E_L(D₁)‖ / Δ₁ + ‖E_L(D₂)‖ / Δ₂)`. -/
theorem cor_pairwise_robustness {n₁ n₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (A₁ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (A₂ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (L r : ℕ)
    (hΔ₁ : 0 < singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r)
    (hE₁ : ‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ <
      singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r / 2)
    (hΔ₂ : 0 < singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r)
    (hE₂ : ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ <
      singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r / 2) :
    |truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r -
        grassmannDistance kind
          (idealDominantBehavior D₁ ψ₁ A₁ L r)
          (idealDominantBehavior D₂ ψ₂ A₂ L r)| ≤
      robustnessConst kind r *
        (‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
          ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r) := by
  obtain ⟨hdimEmp₁, hdimIdeal₁, _, hsin₁⟩ := thm_robustness_sinTheta D₁ ψ₁ A₁ L r hΔ₁ hE₁
  obtain ⟨hdimEmp₂, hdimIdeal₂, _, hsin₂⟩ := thm_robustness_sinTheta D₂ ψ₂ A₂ L r hΔ₂ hE₂
  rw [truncatedKoopmanBehavioralDistance_def]
  have hpairs := abs_grassmannDistance_sub_le kind hdimEmp₁ hdimEmp₂ hdimIdeal₁ hdimIdeal₂
  have hfac_pos := grassmannRankFactor_pos kind r
  have hsum :
      ‖(dominantBehavior D₁ ψ₁ L r).sinThetaMap (idealDominantBehavior D₁ ψ₁ A₁ L r)‖ +
        ‖(dominantBehavior D₂ ψ₂ L r).sinThetaMap (idealDominantBehavior D₂ ψ₂ A₂ L r)‖ ≤
      2 * (‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
          ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r) := by
    calc ‖(dominantBehavior D₁ ψ₁ L r).sinThetaMap (idealDominantBehavior D₁ ψ₁ A₁ L r)‖ +
          ‖(dominantBehavior D₂ ψ₂ L r).sinThetaMap (idealDominantBehavior D₂ ψ₂ A₂ L r)‖
        ≤ 2 * ‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
          2 * ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r := add_le_add hsin₁ hsin₂
      _ = 2 * (‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
            ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r) := by ring
  calc |grassmannDistance kind (dominantBehavior D₁ ψ₁ L r) (dominantBehavior D₂ ψ₂ L r) -
          grassmannDistance kind (idealDominantBehavior D₁ ψ₁ A₁ L r)
            (idealDominantBehavior D₂ ψ₂ A₂ L r)|
      ≤ 2 * grassmannRankFactor kind r *
          (‖(dominantBehavior D₁ ψ₁ L r).sinThetaMap (idealDominantBehavior D₁ ψ₁ A₁ L r)‖ +
            ‖(dominantBehavior D₂ ψ₂ L r).sinThetaMap (idealDominantBehavior D₂ ψ₂ A₂ L r)‖) :=
        hpairs
    _ ≤ 2 * grassmannRankFactor kind r *
          (2 * (‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
            ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
              singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = robustnessConst kind r *
          (‖(residualHankelMap D₁ ψ₁ A₁ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₁ ψ₁ A₁ L) r +
          ‖(residualHankelMap D₂ ψ₂ A₂ L).toContinuousLinearMap‖ /
            singularValueGap (idealHankelMap D₂ ψ₂ A₂ L) r) := by
        rw [robustnessConst_def]
        ring

end RobustnessTheorems

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Intended-domain non-vacuity for Theorem 3 and Corollary 2**: on a 2-dimensional system with
2 trajectory segments of horizon `L = 2`, lifted contraction `A = (3/4) I`, and nonzero one-step
closure residual on segment 0, the ideal Hankel operator has singular values `σ_0 = 10` and
`σ_1 = 5 > 0` (gap `Δ = 5`), while the residual Hankel operator has nonzero operator norm
`‖E_2‖ = 1 < Δ / 2`, so all hypotheses of Theorem 3 hold jointly with genuine rank-1 truncation. -/
theorem exists_robustness_nontrivial_witness :
    ∃ (D : RolloutDataset 2 (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      residualHankelMap D ψ A 2 ≠ 0 ∧
      0 < singularValueGap (idealHankelMap D ψ A 2) 1 ∧
      0 < ‖(residualHankelMap D ψ A 2).toContinuousLinearMap‖ ∧
      ‖(residualHankelMap D ψ A 2).toContinuousLinearMap‖ <
        singularValueGap (idealHankelMap D ψ A 2) 1 / 2 ∧
      Module.finrank ℝ (dominantBehavior D ψ 2 1) = 1 ∧
      Module.finrank ℝ (idealDominantBehavior D ψ A 2 1) = 1 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • LinearMap.id
  let D : RolloutDataset 2 (Fin 2) :=
    { segment := fun s t ↦
        match s, t with
        | 0, 0 => WithLp.toLp 2 ![8, 0]
        | 0, _ + 1 => WithLp.toLp 2 ![6, 1]
        | 1, 0 => WithLp.toLp 2 ![0, 4]
        | 1, _ + 1 => WithLp.toLp 2 ![0, 3] }
  let Hbar := idealHankelMap D ψ A 2
  let E := residualHankelMap D ψ A 2
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have he_single (i : Fin 2) : e i = EuclideanSpace.single i 1 := by
    ext j
    simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hHbar0 : Hbar (e 0) = idealStackedSegment A 2 (WithLp.toLp 2 ![8, 0]) := by
    simp [Hbar, he_single, D, ψ]
  have hHbar1 : Hbar (e 1) = idealStackedSegment A 2 (WithLp.toLp 2 ![0, 4]) := by
    simp [Hbar, he_single, D, ψ]
  have hA (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : (A v) j = (3 / 4 : ℝ) * v j := by
    simp [A]
  have hinner_Hbar (i j : Fin 2) :
      ⟪Hbar (e j), Hbar (e i)⟫_ℝ = if i = j then (![100, 25] : Fin 2 → ℝ) i else 0 := by
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hHbar0, hHbar1, Fintype.sum_prod_type, Fin.sum_univ_two, hA] <;>
      norm_num
  let μ : Fin 2 → ℝ := ![100, 25]
  have hμ : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
    norm_num
  have heig : ∀ i : Fin 2, (Hbar.adjoint ∘ₗ Hbar) (e i) = μ i • e i := by
    intro i
    apply e.repr.injective
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_right, hinner_Hbar i j, real_inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal j i]
    fin_cases i <;> fin_cases j <;> simp [μ]
  have hsv0 : Hbar.singularValues 0 = 10 := by
    have hsq : Hbar.singularValues 0 ^ 2 = 10 ^ 2 := by
      have h := Hbar.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ heig 0
      simpa [μ] using h.trans (by norm_num : (100 : ℝ) = 10 ^ 2)
    have hnn := Hbar.singularValues_nonneg 0
    nlinarith
  have hsv1 : Hbar.singularValues 1 = 5 := by
    have hsq : Hbar.singularValues 1 ^ 2 = 5 ^ 2 := by
      have h := Hbar.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ heig 1
      simpa [μ] using h.trans (by norm_num : (25 : ℝ) = 5 ^ 2)
    have hnn := Hbar.singularValues_nonneg 1
    nlinarith
  have hgap_eq : singularValueGap Hbar 1 = 5 := by
    rw [singularValueGap_of_ne_zero Hbar one_ne_zero]
    norm_num [hsv0, hsv1]
  have hΔ : 0 < singularValueGap Hbar 1 := by rw [hgap_eq]; norm_num
  have hE_apply (w : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 × Fin 2) :
      E w p = if p = (1, 1) then w 0 else 0 := by
    rcases p with ⟨k, j⟩
    fin_cases k <;> fin_cases j <;>
      simp [E, residualHankelMap_def, liftedHankelMap_apply, idealHankelMap_apply,
        Fin.sum_univ_two, D, ψ, hA]
    ring
  have hE_norm_apply (w : EuclideanSpace ℝ (Fin 2)) : ‖E w‖ = |w 0| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hE_apply, sq_abs]
  have hE_le : ‖E.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul, LinearMap.coe_toContinuousLinearMap', hE_norm_apply]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)
  have hE_ge : 1 ≤ ‖E.toContinuousLinearMap‖ := by
    have hle := E.toContinuousLinearMap.le_opNorm (e 0)
    have he0_norm : ‖e 0‖ = 1 := e.orthonormal.1 0
    have hEe0 : ‖E.toContinuousLinearMap (e 0)‖ = 1 := by
      rw [LinearMap.coe_toContinuousLinearMap', hE_norm_apply, he_single]
      simp
    rw [he0_norm, mul_one, hEe0] at hle
    exact hle
  have hE_norm : ‖E.toContinuousLinearMap‖ = 1 := le_antisymm hE_le hE_ge
  have hE_pos : 0 < ‖E.toContinuousLinearMap‖ := by rw [hE_norm]; norm_num
  have hE_ne : E ≠ 0 := by
    intro h0
    have : ‖E.toContinuousLinearMap‖ = 0 := by simp [h0]
    linarith
  have hE_lt : ‖E.toContinuousLinearMap‖ < singularValueGap Hbar 1 / 2 := by
    rw [hE_norm, hgap_eq]
    norm_num
  obtain ⟨hdimEmp, hdimIdeal, _, _⟩ := thm_robustness_sinTheta D ψ A 2 1 hΔ hE_lt
  exact ⟨D, ψ, A, hE_ne, hΔ, hE_pos, hE_lt, hdimEmp, hdimIdeal⟩

end NonVacuity

end Papers.arxiv_2609_06875
