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

public import Papers.arxiv_2609_06875.Grassmann.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Procrustes

/-!
# Grassmannian Metric Characterizations and Perturbation Bounds

This module develops equal-dimension metric characterizations, triangle inequalities, spectral
`sin Θ` upper bounds, and Weyl pairwise perturbation inequalities for the chordal, geodesic, and
Procrustes Grassmannian distances of Section III and Section III-D of Sutavani and Vaidya
(`arXiv:2609.06875v1`):

* Projector Frobenius-norm characterization of `chordalDistance` and its triangle inequality
  (`chordalDistance_eq_inv_sqrt_two_mul_frobenius_sub_starProjection`, `chordalDistance_triangle`).
* Optimal Procrustes basis alignment and triangle inequality for `procrustesDistance`
  (`exists_orthonormal_span_eq_sum_norm_sub_sq_eq_two_mul_sq_procrustesDistance`,
  `two_mul_sq_procrustesDistance_le_sum_norm_sub_sq`, `procrustesDistance_triangle`).
* Rank-dependent spectral `sin Θ` upper bounds
  (`grassmannRankFactor`, `grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap`).
* Weyl perturbation bounds for principal cosines, principal sines, principal angles, and
  pairwise Grassmannian distances (`abs_chordalDistance_sub_le`, `abs_procrustesDistance_sub_le`,
  `abs_geodesicDistance_sub_le`, `abs_grassmannDistance_sub_le`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open Module
open scoped InnerProductSpace

section MetricAndPerturbation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### 1. Projector Frobenius-Norm and Procrustes Basis-Alignment Characterizations -/

/-- For any two subspaces `U, V ⊆ F`, the squared Frobenius norm of the orthogonal-projector
difference `P_U - P_V` equals `(U.sinThetaFrobenius V)² + (V.sinThetaFrobenius U)²`. -/
theorem sq_frobenius_sub_starProjection_eq_add_sq_sinThetaFrobenius (U V : Submodule ℝ F) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ F F
        ((U.starProjection - V.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) ^ 2 =
      U.sinThetaFrobenius V ^ 2 + V.sinThetaFrobenius U ^ 2 := by
  let e := stdOrthonormalBasis ℝ F
  let A : F →ₗ[ℝ] F := (U.sinThetaMap V : F →ₗ[ℝ] F)
  let B : F →ₗ[ℝ] F := ((V.starProjection ∘L Uᗮ.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F)
  have hsplit (x : F) : (U.starProjection - V.starProjection) x = A x - B x := by
    simp only [A, B, Submodule.sinThetaMap_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_orthogonal_val, map_sub]
    abel
  have horth (x : F) : ⟪A x, B x⟫_ℝ = 0 := by
    dsimp only [A, B]
    rw [ContinuousLinearMap.coe_coe, Submodule.sinThetaMap_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact V.inner_left_of_mem_orthogonal (V.starProjection_apply_mem _)
      (Vᗮ.starProjection_apply_mem _)
  have hnorm (x : F) :
      ‖(U.starProjection - V.starProjection) x‖ ^ 2 = ‖A x‖ ^ 2 + ‖B x‖ ^ 2 := by
    rw [hsplit x, norm_sub_sq_real, horth x, mul_zero, sub_zero]
  have hBadj : B = LinearMap.adjoint (V.sinThetaMap U : F →ₗ[ℝ] F) := by
    simp only [B, Submodule.sinThetaMap_def, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.adjoint_comp, Uᗮ.starProjection_isSymmetric.adjoint_eq,
      V.starProjection_isSymmetric.adjoint_eq]
  have hBfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ F F B = V.sinThetaFrobenius U := by
    rw [hBadj, Submodule.sinThetaFrobenius_def,
      TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
      TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
      LinearMap.singularValues_adjoint]
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    Submodule.sinThetaFrobenius_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    ← hBfrob, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hnorm (e i)

/-- For equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the chordal distance is
`(1 / √2)` times the Frobenius norm of the orthogonal-projector difference `P_U - P_V`. -/
theorem chordalDistance_eq_inv_sqrt_two_mul_frobenius_sub_starProjection {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    chordalDistance U V =
      (1 / √2) *
        TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ F F
          ((U.starProjection - V.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) := by
  have hnonneg : 0 ≤ (1 / √2) *
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ F F
        ((U.starProjection - V.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  rw [← sq_eq_sq₀ (chordalDistance_nonneg U V) hnonneg, mul_pow, div_pow, one_pow,
    Real.sq_sqrt zero_le_two, sq_frobenius_sub_starProjection_eq_add_sq_sinThetaFrobenius,
    ← U.sinThetaFrobenius_comm V hdim, ← chordalDistance_eq_sinThetaFrobenius hdim]
  ring

/-- **Triangle inequality for `chordalDistance` on equal-dimension subspaces.** -/
theorem chordalDistance_triangle {U V W : Submodule ℝ F}
    (hUV : Module.finrank ℝ U = Module.finrank ℝ V)
    (hVW : Module.finrank ℝ V = Module.finrank ℝ W) :
    chordalDistance U W ≤ chordalDistance U V + chordalDistance V W := by
  rw [chordalDistance_eq_inv_sqrt_two_mul_frobenius_sub_starProjection (hUV.trans hVW),
    chordalDistance_eq_inv_sqrt_two_mul_frobenius_sub_starProjection hUV,
    chordalDistance_eq_inv_sqrt_two_mul_frobenius_sub_starProjection hVW, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdecomp :
      ((U.starProjection - W.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        ((U.starProjection - V.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) +
          ((V.starProjection - W.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F) := by
    ext x
    simp
  rw [hdecomp]
  exact map_add_le_add _ _ _

/-- **Optimal Procrustes basis alignment.** Given an orthonormal basis `u : Fin r → F` of `U` and a
subspace `V` of the same dimension `r`, there exists an orthonormal basis `w : Fin r → F` of `V`
attaining `∑ j, ‖w j - u j‖² = 2 * d_proc(U, V)²`. -/
theorem exists_orthonormal_span_eq_sum_norm_sub_sq_eq_two_mul_sq_procrustesDistance
    {U V : Submodule ℝ F} {r : ℕ} {u : Fin r → F}
    (hu : Orthonormal ℝ u) (hU : Submodule.span ℝ (Set.range u) = U)
    (hV : Module.finrank ℝ V = r) :
    ∃ w : Fin r → F, Orthonormal ℝ w ∧ Submodule.span ℝ (Set.range w) = V ∧
      ∑ j : Fin r, ‖w j - u j‖ ^ 2 = 2 * procrustesDistance U V ^ 2 := by
  obtain ⟨v, hv, hVspan⟩ := exists_orthonormal_span_eq V hV
  have hUr : Module.finrank ℝ U = r := by
    rw [← hU, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V := hUr.trans hV.symm
  obtain ⟨w, hw, hspan, hsum⟩ := TauCeti.exists_orthonormal_span_eq_sum_inner_eq hu hv
  refine ⟨w, hw, hspan.trans hVspan, ?_⟩
  rw [hu.sum_norm_sub_sq_eq hw, hsum, RCLike.ofReal_re,
    sq_procrustesDistance_eq_add_sum_one_sub_principalAngleCos,
    dimDiscrepancy_eq_zero_of_finrank_eq hdim, minSubspaceDim_eq_left_of_finrank_eq hdim,
    hUr, zero_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one,
    Fintype.card_fin]
  have hcos : ∑ k ∈ Finset.range r, TauCeti.cosPrincipalAngles hu hv k =
      ∑ k ∈ Finset.range r, principalAngleCos U V k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [principalAngleCos_apply_eq_singularValues_overlap hu hv hU hVspan,
        TauCeti.cosPrincipalAngles_def]
  rw [hcos]

/-- **Procrustes optimality lower bound.** For any orthonormal spanning families `u, w : Fin r → F`
of `U` and `V`, `2 * d_proc(U, V)² ≤ ∑ j, ‖w j - u j‖²`. -/
theorem two_mul_sq_procrustesDistance_le_sum_norm_sub_sq
    {U V : Submodule ℝ F} {r : ℕ} {u w : Fin r → F}
    (hu : Orthonormal ℝ u) (hw : Orthonormal ℝ w)
    (hU : Submodule.span ℝ (Set.range u) = U) (hV : Submodule.span ℝ (Set.range w) = V) :
    2 * procrustesDistance U V ^ 2 ≤ ∑ j : Fin r, ‖w j - u j‖ ^ 2 := by
  have hUr : Module.finrank ℝ U = r := by
    rw [← hU, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hVr : Module.finrank ℝ V = r := by
    rw [← hV, finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V := hUr.trans hVr.symm
  have hle := TauCeti.two_mul_sum_one_sub_cosPrincipalAngles_le_sum_norm_sub_sq hu hw hw
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩)
  rw [sq_procrustesDistance_eq_add_sum_one_sub_principalAngleCos,
    dimDiscrepancy_eq_zero_of_finrank_eq hdim, minSubspaceDim_eq_left_of_finrank_eq hdim,
    hUr, zero_add]
  refine le_trans ?_ hle
  rw [Fintype.card_fin]
  refine le_of_eq (congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [principalAngleCos_apply_eq_singularValues_overlap hu hw hU hV,
    TauCeti.cosPrincipalAngles_def]

/-- **Triangle inequality for `procrustesDistance` on equal-dimension subspaces.** -/
theorem procrustesDistance_triangle {U V W : Submodule ℝ F}
    (hUV : Module.finrank ℝ U = Module.finrank ℝ V)
    (hVW : Module.finrank ℝ V = Module.finrank ℝ W) :
    procrustesDistance U W ≤ procrustesDistance U V + procrustesDistance V W := by
  set r := Module.finrank ℝ V
  obtain ⟨v, hv, hV⟩ := exists_orthonormal_span_eq V rfl
  obtain ⟨u, hu, hU, hsumU⟩ :=
    exists_orthonormal_span_eq_sum_norm_sub_sq_eq_two_mul_sq_procrustesDistance hv hV hUV
  obtain ⟨w, hw, hW, hsumW⟩ :=
    exists_orthonormal_span_eq_sum_norm_sub_sq_eq_two_mul_sq_procrustesDistance hv hV hVW.symm
  have hleUW := two_mul_sq_procrustesDistance_le_sum_norm_sub_sq hu hw hU hW
  let U_lp : PiLp 2 (fun _ : Fin r ↦ F) := WithLp.toLp 2 u
  let V_lp : PiLp 2 (fun _ : Fin r ↦ F) := WithLp.toLp 2 v
  let W_lp : PiLp 2 (fun _ : Fin r ↦ F) := WithLp.toLp 2 w
  have hnormUV : ‖U_lp - V_lp‖ = √2 * procrustesDistance U V := by
    rw [← sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (procrustesDistance_nonneg U V)),
      PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two, procrustesDistance_comm U V,
      ← hsumU]
    rfl
  have hnormVW : ‖V_lp - W_lp‖ = √2 * procrustesDistance V W := by
    rw [← sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (procrustesDistance_nonneg V W)),
      PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two, ← hsumW]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [V_lp, W_lp] using norm_sub_rev (v j) (w j) ▸ rfl
  have hnormUW : √2 * procrustesDistance U W ≤ ‖U_lp - W_lp‖ := by
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (procrustesDistance_nonneg U W))
        (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two]
    refine hleUW.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    simpa [U_lp, W_lp] using norm_sub_rev (w j) (u j)
  have htri : √2 * procrustesDistance U W ≤
      √2 * (procrustesDistance U V + procrustesDistance V W) := by
    calc √2 * procrustesDistance U W
        ≤ ‖U_lp - W_lp‖ := hnormUW
      _ ≤ ‖U_lp - V_lp‖ + ‖V_lp - W_lp‖ := norm_sub_le_norm_sub_add_norm_sub U_lp V_lp W_lp
      _ = √2 * (procrustesDistance U V + procrustesDistance V W) := by
          rw [hnormUV, hnormVW, mul_add]
  exact le_of_mul_le_mul_left htri (by positivity)

/-! ### 2. Spectral `sin Θ` Upper Bounds and Pairwise Perturbation Bounds -/

/-- For subspaces `U, V ⊆ F` of equal dimension `r`, the chordal distance is bounded above by
`√r * ‖U.sinThetaMap V‖`. -/
theorem chordalDistance_le_sqrt_rank_mul_norm_sinThetaMap {U V : Submodule ℝ F} {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hV : Module.finrank ℝ V = r) :
    chordalDistance U V ≤ √(r : ℝ) * ‖U.sinThetaMap V‖ := by
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V := hU.trans hV.symm
  rw [← sq_le_sq₀ (chordalDistance_nonneg U V) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), sq_chordalDistance_of_finrank_eq hdim, hU]
  calc ∑ i ∈ Finset.range r, Real.sin (principalAngle U V i) ^ 2
      ≤ ∑ _i ∈ Finset.range r, ‖U.sinThetaMap V‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hir : i < Module.finrank ℝ U := hU ▸ Finset.mem_range.mp hi
        exact pow_le_pow_left₀ (sin_principalAngle_nonneg U V i)
          (sin_principalAngle_le_norm_sinThetaMap U V hir) 2
    _ = (r : ℝ) * ‖U.sinThetaMap V‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- For subspaces `U, V ⊆ F` of equal dimension `r`, the Procrustes distance is bounded above by
`√r * ‖U.sinThetaMap V‖`. -/
theorem procrustesDistance_le_sqrt_rank_mul_norm_sinThetaMap {U V : Submodule ℝ F} {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hV : Module.finrank ℝ V = r) :
    procrustesDistance U V ≤ √(r : ℝ) * ‖U.sinThetaMap V‖ :=
  (procrustesDistance_le_chordalDistance U V).trans
    (chordalDistance_le_sqrt_rank_mul_norm_sinThetaMap hU hV)

/-- For subspaces `U, V ⊆ F` of equal dimension `r`, the geodesic distance is bounded above by
`(π / 2) * √r * ‖U.sinThetaMap V‖`. -/
theorem geodesicDistance_le_pi_div_two_mul_sqrt_rank_mul_norm_sinThetaMap
    {U V : Submodule ℝ F} {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hV : Module.finrank ℝ V = r) :
    geodesicDistance U V ≤ (Real.pi / 2) * √(r : ℝ) * ‖U.sinThetaMap V‖ := by
  calc geodesicDistance U V
      ≤ (Real.pi / 2) * chordalDistance U V :=
        geodesicDistance_le_pi_div_two_mul_chordalDistance U V
    _ ≤ (Real.pi / 2) * (√(r : ℝ) * ‖U.sinThetaMap V‖) :=
        mul_le_mul_of_nonneg_left
          (chordalDistance_le_sqrt_rank_mul_norm_sinThetaMap hU hV) (by positivity)
    _ = (Real.pi / 2) * √(r : ℝ) * ‖U.sinThetaMap V‖ := by ring

/-- Rank-dependent comparison factor `C_⋆(r) > 0` converting the spectral sine-theta operator norm
`‖U.sinThetaMap V‖` into an upper bound on `grassmannDistance kind U V` for rank-`r` subspaces. -/
noncomputable def grassmannRankFactor (kind : GrassmannDistanceKind) (r : ℕ) : ℝ :=
  match kind with
  | .chordal => √(max (r : ℝ) 1)
  | .procrustes => √(max (r : ℝ) 1)
  | .geodesic => (Real.pi / 2) * √(max (r : ℝ) 1)

/-- Definitional expansion of `grassmannRankFactor`. -/
theorem grassmannRankFactor_def (kind : GrassmannDistanceKind) (r : ℕ) :
    grassmannRankFactor kind r =
      match kind with
      | .chordal => √(max (r : ℝ) 1)
      | .procrustes => √(max (r : ℝ) 1)
      | .geodesic => (Real.pi / 2) * √(max (r : ℝ) 1) :=
  (rfl)

/-- The rank factor `grassmannRankFactor kind r` is strictly positive for every distance kind and
rank `r`. -/
theorem grassmannRankFactor_pos (kind : GrassmannDistanceKind) (r : ℕ) :
    0 < grassmannRankFactor kind r := by
  have hmax : (0 : ℝ) < max (r : ℝ) 1 := lt_max_of_lt_right zero_lt_one
  cases kind
  · exact Real.sqrt_pos.mpr hmax
  · exact mul_pos (by positivity) (Real.sqrt_pos.mpr hmax)
  · exact Real.sqrt_pos.mpr hmax

/-- `√(r : ℝ) ≤ √(max (r : ℝ) 1)`. -/
private theorem sqrt_natCast_le_sqrt_max_one (r : ℕ) :
    √(r : ℝ) ≤ √(max (r : ℝ) 1) :=
  Real.sqrt_le_sqrt (le_max_left _ _)

/-- Unified spectral `sin Θ` upper bound: for subspaces `U, V ⊆ F` of equal dimension `r`,
`grassmannDistance kind U V ≤ grassmannRankFactor kind r * ‖U.sinThetaMap V‖`. -/
theorem grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap
    (kind : GrassmannDistanceKind) {U V : Submodule ℝ F} {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hV : Module.finrank ℝ V = r) :
    grassmannDistance kind U V ≤ grassmannRankFactor kind r * ‖U.sinThetaMap V‖ := by
  cases kind
  · rw [grassmannDistance_chordal, grassmannRankFactor]
    exact (chordalDistance_le_sqrt_rank_mul_norm_sinThetaMap hU hV).trans
      (mul_le_mul_of_nonneg_right (sqrt_natCast_le_sqrt_max_one r) (norm_nonneg _))
  · rw [grassmannDistance_geodesic, grassmannRankFactor]
    calc geodesicDistance U V
        ≤ (Real.pi / 2) * √(r : ℝ) * ‖U.sinThetaMap V‖ :=
          geodesicDistance_le_pi_div_two_mul_sqrt_rank_mul_norm_sinThetaMap hU hV
      _ ≤ (Real.pi / 2) * √(max (r : ℝ) 1) * ‖U.sinThetaMap V‖ := by
          gcongr
          exact le_max_left _ _
  · rw [grassmannDistance_procrustes, grassmannRankFactor]
    exact (procrustesDistance_le_sqrt_rank_mul_norm_sinThetaMap hU hV).trans
      (mul_le_mul_of_nonneg_right (sqrt_natCast_le_sqrt_max_one r) (norm_nonneg _))

/-- Pairwise perturbation bound for `chordalDistance` on rank-`r` subspaces:
`|d_ch(U₁, U₂) - d_ch(V₁, V₂)| ≤
  grassmannRankFactor .chordal r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)`. -/
theorem abs_chordalDistance_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hU₂ : Module.finrank ℝ U₂ = r)
    (hV₁ : Module.finrank ℝ V₁ = r) (hV₂ : Module.finrank ℝ V₂ = r) :
    |chordalDistance U₁ U₂ - chordalDistance V₁ V₂| ≤
      grassmannRankFactor .chordal r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
  have h1a := chordalDistance_triangle (hU₁.trans hV₁.symm) (hV₁.trans hU₂.symm)
  have h1b := chordalDistance_triangle (hV₁.trans hV₂.symm) (hV₂.trans hU₂.symm)
  have h2a := chordalDistance_triangle (hV₁.trans hU₁.symm) (hU₁.trans hV₂.symm)
  have h2b := chordalDistance_triangle (hU₁.trans hU₂.symm) (hU₂.trans hV₂.symm)
  rw [chordalDistance_comm V₂ U₂] at h1b
  rw [chordalDistance_comm V₁ U₁] at h2a
  have habs : |chordalDistance U₁ U₂ - chordalDistance V₁ V₂| ≤
      chordalDistance U₁ V₁ + chordalDistance U₂ V₂ :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hb₁ := grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap .chordal hU₁ hV₁
  have hb₂ := grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap .chordal hU₂ hV₂
  simp only [grassmannDistance_chordal] at hb₁ hb₂
  linarith

/-- Pairwise perturbation bound for `procrustesDistance` on rank-`r` subspaces:
`|d_proc(U₁, U₂) - d_proc(V₁, V₂)| ≤
  grassmannRankFactor .procrustes r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)`. -/
theorem abs_procrustesDistance_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hU₂ : Module.finrank ℝ U₂ = r)
    (hV₁ : Module.finrank ℝ V₁ = r) (hV₂ : Module.finrank ℝ V₂ = r) :
    |procrustesDistance U₁ U₂ - procrustesDistance V₁ V₂| ≤
      grassmannRankFactor .procrustes r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
  have h1a := procrustesDistance_triangle (hU₁.trans hV₁.symm) (hV₁.trans hU₂.symm)
  have h1b := procrustesDistance_triangle (hV₁.trans hV₂.symm) (hV₂.trans hU₂.symm)
  have h2a := procrustesDistance_triangle (hV₁.trans hU₁.symm) (hU₁.trans hV₂.symm)
  have h2b := procrustesDistance_triangle (hU₁.trans hU₂.symm) (hU₂.trans hV₂.symm)
  rw [procrustesDistance_comm V₂ U₂] at h1b
  rw [procrustesDistance_comm V₁ U₁] at h2a
  have habs : |procrustesDistance U₁ U₂ - procrustesDistance V₁ V₂| ≤
      procrustesDistance U₁ V₁ + procrustesDistance U₂ V₂ :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hb₁ := grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap .procrustes hU₁ hV₁
  have hb₂ := grassmannDistance_le_grassmannRankFactor_mul_norm_sinThetaMap .procrustes hU₂ hV₂
  simp only [grassmannDistance_procrustes] at hb₁ hb₂
  linarith

/-- On equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the operator norm of the projector
difference `‖P_U - P_V‖` equals the spectral sine-theta norm `‖U.sinThetaMap V‖`. -/
theorem norm_sub_starProjection_eq_norm_sinThetaMap {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    ‖U.starProjection - V.starProjection‖ = ‖U.sinThetaMap V‖ := by
  rw [← Submodule.projectionGap_def, U.projectionGap_eq_directedProjectionGap_of_finrank_eq V hdim,
    U.norm_sinThetaMap V]

/-- Weyl perturbation bound for principal cosines on equal-rank subspaces:
`|σ_i(U₁, U₂) - σ_i(V₁, V₂)| ≤ ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖`. -/
theorem abs_principalAngleCos_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F}
    (h₁ : Module.finrank ℝ U₁ = Module.finrank ℝ V₁)
    (h₂ : Module.finrank ℝ U₂ = Module.finrank ℝ V₂) (i : ℕ) :
    |principalAngleCos U₁ U₂ i - principalAngleCos V₁ V₂ i| ≤
      ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
  rw [principalAngleCos_def, principalAngleCos_def,
    Submodule.principalCosines_def, Submodule.principalCosines_def]
  have hweyl := ContinuousLinearMap.abs_singularValue_sub_singularValue_le
    (U₁.cosThetaMap U₂) (V₁.cosThetaMap V₂) i
  rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hweyl
  have hdecomp : U₁.cosThetaMap U₂ - V₁.cosThetaMap V₂ =
      (U₂.starProjection - V₂.starProjection) ∘L U₁.starProjection +
        V₂.starProjection ∘L (U₁.starProjection - V₁.starProjection) := by
    ext x
    simp [Submodule.cosThetaMap_apply]
  have hnorm : ‖U₁.cosThetaMap U₂ - V₁.cosThetaMap V₂‖ ≤
      ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
    rw [hdecomp]
    calc ‖(U₂.starProjection - V₂.starProjection) ∘L U₁.starProjection +
            V₂.starProjection ∘L (U₁.starProjection - V₁.starProjection)‖
        ≤ ‖(U₂.starProjection - V₂.starProjection) ∘L U₁.starProjection‖ +
            ‖V₂.starProjection ∘L (U₁.starProjection - V₁.starProjection)‖ :=
          norm_add_le _ _
      _ ≤ ‖U₂.starProjection - V₂.starProjection‖ * ‖U₁.starProjection‖ +
            ‖V₂.starProjection‖ * ‖U₁.starProjection - V₁.starProjection‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖U₂.starProjection - V₂.starProjection‖ * 1 +
            1 * ‖U₁.starProjection - V₁.starProjection‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Submodule.starProjection_norm_le U₁) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le V₂) (norm_nonneg _))
      _ = ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
          rw [mul_one, one_mul, add_comm, norm_sub_starProjection_eq_norm_sinThetaMap h₁,
            norm_sub_starProjection_eq_norm_sinThetaMap h₂]
  exact hweyl.trans hnorm

/-- Weyl perturbation bound for principal sines on equal-rank subspaces:
`|sin θ_i(U₁, U₂) - sin θ_i(V₁, V₂)| ≤ ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖` for `i < r`. -/
theorem abs_sin_principalAngle_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hV₁ : Module.finrank ℝ V₁ = r)
    (h₂ : Module.finrank ℝ U₂ = Module.finrank ℝ V₂) {i : ℕ} (hi : i < r) :
    |Real.sin (principalAngle U₁ U₂ i) - Real.sin (principalAngle V₁ V₂ i)| ≤
      ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
  have h₁ : Module.finrank ℝ U₁ = Module.finrank ℝ V₁ := hU₁.trans hV₁.symm
  rw [sin_principalAngle_eq_principalSines_rev U₁ U₂ (hU₁ ▸ hi),
    sin_principalAngle_eq_principalSines_rev V₁ V₂ (hV₁ ▸ hi), hU₁, hV₁,
    Submodule.principalSines_def, Submodule.principalSines_def]
  have hweyl := ContinuousLinearMap.abs_singularValue_sub_singularValue_le
    (U₁.sinThetaMap U₂) (V₁.sinThetaMap V₂) (r - 1 - i)
  rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hweyl
  have hdecomp : U₁.sinThetaMap U₂ - V₁.sinThetaMap V₂ =
      (U₂ᗮ.starProjection - V₂ᗮ.starProjection) ∘L U₁.starProjection +
        V₂ᗮ.starProjection ∘L (U₁.starProjection - V₁.starProjection) := by
    ext x
    simp [Submodule.sinThetaMap_apply]
  have horth_sub : ‖U₂ᗮ.starProjection - V₂ᗮ.starProjection‖ =
      ‖U₂.starProjection - V₂.starProjection‖ := by
    rw [Submodule.starProjection_orthogonal', Submodule.starProjection_orthogonal',
      sub_sub_sub_cancel_left, norm_sub_rev]
  have hnorm : ‖U₁.sinThetaMap U₂ - V₁.sinThetaMap V₂‖ ≤
      ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
    rw [hdecomp]
    calc ‖(U₂ᗮ.starProjection - V₂ᗮ.starProjection) ∘L U₁.starProjection +
            V₂ᗮ.starProjection ∘L (U₁.starProjection - V₁.starProjection)‖
        ≤ ‖(U₂ᗮ.starProjection - V₂ᗮ.starProjection) ∘L U₁.starProjection‖ +
            ‖V₂ᗮ.starProjection ∘L (U₁.starProjection - V₁.starProjection)‖ :=
          norm_add_le _ _
      _ ≤ ‖U₂ᗮ.starProjection - V₂ᗮ.starProjection‖ * ‖U₁.starProjection‖ +
            ‖V₂ᗮ.starProjection‖ * ‖U₁.starProjection - V₁.starProjection‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖U₂ᗮ.starProjection - V₂ᗮ.starProjection‖ * 1 +
            1 * ‖U₁.starProjection - V₁.starProjection‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Submodule.starProjection_norm_le U₁) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le V₂ᗮ) (norm_nonneg _))
      _ = ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖ := by
          rw [mul_one, one_mul, horth_sub, add_comm, norm_sub_starProjection_eq_norm_sinThetaMap h₁,
            norm_sub_starProjection_eq_norm_sinThetaMap h₂]
  exact hweyl.trans hnorm

/-- Pointwise perturbation bound for principal angles on equal-rank subspaces:
`|θ_i(U₁, U₂) - θ_i(V₁, V₂)| ≤ π * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)` for `i < r`. -/
theorem abs_principalAngle_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hV₁ : Module.finrank ℝ V₁ = r)
    (h₂ : Module.finrank ℝ U₂ = Module.finrank ℝ V₂) {i : ℕ} (hi : i < r) :
    |principalAngle U₁ U₂ i - principalAngle V₁ V₂ i| ≤
      Real.pi * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
  set α := principalAngle U₁ U₂ i
  set β := principalAngle V₁ V₂ i
  set δ := ‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖
  have hδ : 0 ≤ δ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcos : |Real.cos α - Real.cos β| ≤ δ := by
    rw [cos_principalAngle, cos_principalAngle]
    exact abs_principalAngleCos_sub_le (hU₁.trans hV₁.symm) h₂ i
  have hsin : |Real.sin α - Real.sin β| ≤ δ :=
    abs_sin_principalAngle_sub_le hU₁ hV₁ h₂ hi
  have hchord : 4 * Real.sin (|α - β| / 2) ^ 2 =
      (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 := by
    have hsq_abs : Real.sin (|α - β| / 2) ^ 2 = Real.sin ((α - β) / 2) ^ 2 := by
      rcases abs_cases (α - β) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, neg_sq]
    rw [hsq_abs]
    have hdouble : α - β = 2 * ((α - β) / 2) := by ring
    have hcos_sub := Real.cos_sub α β
    have hcos_two : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      conv_lhs => rw [hdouble, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    linarith
  have hhalf_nonneg : 0 ≤ |α - β| / 2 := by positivity
  have hhalf_le : |α - β| / 2 ≤ Real.pi / 2 := by
    have hα0 := principalAngle_nonneg U₁ U₂ i
    have hα1 := principalAngle_le_pi_div_two U₁ U₂ i
    have hβ0 := principalAngle_nonneg V₁ V₂ i
    have hβ1 := principalAngle_le_pi_div_two V₁ V₂ i
    rw [div_le_div_iff_of_pos_right zero_lt_two, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsin_half_nonneg : 0 ≤ Real.sin (|α - β| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nonneg (by linarith [Real.pi_pos])
  have hsin_half_sq : (2 * Real.sin (|α - β| / 2)) ^ 2 ≤ (2 * δ) ^ 2 := by
    have hc2 : (Real.cos α - Real.cos β) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (Real.cos α - Real.cos β)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
    have hs2 : (Real.sin α - Real.sin β) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (Real.sin α - Real.sin β)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hsin_half_le : Real.sin (|α - β| / 2) ≤ δ := by
    have h2le := (sq_le_sq₀ (by positivity) (by positivity)).mp hsin_half_sq
    linarith
  have hjordan := Real.mul_le_sin hhalf_nonneg hhalf_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : (2 / Real.pi) * (|α - β| / 2) ≤ (2 / Real.pi) * (Real.pi * δ / 2) := by
    calc (2 / Real.pi) * (|α - β| / 2)
        ≤ Real.sin (|α - β| / 2) := hjordan
      _ ≤ δ := hsin_half_le
      _ = (2 / Real.pi) * (Real.pi * δ / 2) := by field_simp
  have hdiv : |α - β| / 2 ≤ Real.pi * δ / 2 :=
    le_of_mul_le_mul_left hmul (by positivity)
  linarith

/-- Pairwise perturbation bound for `geodesicDistance` on rank-`r` subspaces:
`|d_geo(U₁, U₂) - d_geo(V₁, V₂)| ≤
  2 * grassmannRankFactor .geodesic r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)`. -/
theorem abs_geodesicDistance_sub_le {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hU₂ : Module.finrank ℝ U₂ = r)
    (hV₁ : Module.finrank ℝ V₁ = r) (hV₂ : Module.finrank ℝ V₂ = r) :
    |geodesicDistance U₁ U₂ - geodesicDistance V₁ V₂| ≤
      2 * grassmannRankFactor .geodesic r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
  let θ₁ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i : Fin r ↦ principalAngle U₁ U₂ i)
  let θ₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i : Fin r ↦ principalAngle V₁ V₂ i)
  have hnorm₁ : ‖θ₁‖ = geodesicDistance U₁ U₂ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (geodesicDistance_nonneg U₁ U₂),
      EuclideanSpace.norm_sq_eq, sq_geodesicDistance_of_finrank_eq (hU₁.trans hU₂.symm), hU₁,
      ← Fin.sum_univ_eq_sum_range]
    simp [θ₁]
  have hnorm₂ : ‖θ₂‖ = geodesicDistance V₁ V₂ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (geodesicDistance_nonneg V₁ V₂),
      EuclideanSpace.norm_sq_eq, sq_geodesicDistance_of_finrank_eq (hV₁.trans hV₂.symm), hV₁,
      ← Fin.sum_univ_eq_sum_range]
    simp [θ₂]
  set B := Real.pi * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)
  have hB : 0 ≤ B := mul_nonneg Real.pi_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdiff_sq : ‖θ₁ - θ₂‖ ^ 2 ≤ (√(r : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc ∑ i : Fin r, ‖(θ₁ - θ₂) i‖ ^ 2
        = ∑ i : Fin r, |principalAngle U₁ U₂ i - principalAngle V₁ V₂ i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [θ₁, θ₂, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin r, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_principalAngle_sub_le hU₁ hV₁ (hU₂.trans hV₂.symm) i.isLt) 2
      _ = (r : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff : ‖θ₁ - θ₂‖ ≤ √(r : ℝ) * B :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp hdiff_sq
  calc |geodesicDistance U₁ U₂ - geodesicDistance V₁ V₂|
      = |‖θ₁‖ - ‖θ₂‖| := by rw [hnorm₁, hnorm₂]
    _ ≤ ‖θ₁ - θ₂‖ := abs_norm_sub_norm_le θ₁ θ₂
    _ ≤ √(r : ℝ) * B := hdiff
    _ ≤ √(max (r : ℝ) 1) * B :=
        mul_le_mul_of_nonneg_right (sqrt_natCast_le_sqrt_max_one r) hB
    _ = 2 * grassmannRankFactor .geodesic r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
        dsimp [grassmannRankFactor, B]
        ring

/-- Unified pairwise perturbation inequality for `grassmannDistance` on rank-`r` subspaces:
`|d_⋆(U₁, U₂) - d_⋆(V₁, V₂)| ≤
  2 * grassmannRankFactor kind r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖)`. -/
theorem abs_grassmannDistance_sub_le (kind : GrassmannDistanceKind)
    {U₁ U₂ V₁ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hU₂ : Module.finrank ℝ U₂ = r)
    (hV₁ : Module.finrank ℝ V₁ = r) (hV₂ : Module.finrank ℝ V₂ = r) :
    |grassmannDistance kind U₁ U₂ - grassmannDistance kind V₁ V₂| ≤
      2 * grassmannRankFactor kind r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) := by
  have hfac : 0 ≤ grassmannRankFactor kind r * (‖U₁.sinThetaMap V₁‖ + ‖U₂.sinThetaMap V₂‖) :=
    mul_nonneg (grassmannRankFactor_pos kind r).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  cases kind
  · have h := abs_chordalDistance_sub_le hU₁ hU₂ hV₁ hV₂
    simp only [grassmannDistance_chordal]
    linarith
  · simp only [grassmannDistance_geodesic]
    exact abs_geodesicDistance_sub_le hU₁ hU₂ hV₁ hV₂
  · have h := abs_procrustesDistance_sub_le hU₁ hU₂ hV₁ hV₂
    simp only [grassmannDistance_procrustes]
    linarith

end MetricAndPerturbation

end Papers.arxiv_2609_06875
