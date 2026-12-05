module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15456.ResidualSubbudgets

/-!
# Conditional Comparison Between Enhanced-Tail and Intrinsic Geometries

This module formalizes the one-sided and conditional two-sided comparisons between the combined
enhanced-tail quotient distance and the original intrinsic quotient distance, the inherited
intrinsic detector lower bound from enhanced-tail transfer, and an end-to-end joint satisfiability
realization on concrete three-dimensional Bochner scale-window carriers from Runlong Yu,
*Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects*
(`arXiv:2606.15456v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.15456».enhanced_tail_dominates_intrinsic_distance`: unconditional one-sided
  dominance `subspaceQuotientDist ≤ combinedTailEnhancedDist`.
- `Papers.«arxiv-2606.15456».IsCommonIntrinsicTailApprox`,
  `Papers.«arxiv-2606.15456».tailToIntrinsicSlope`,
  `Papers.«arxiv-2606.15456».tailToIntrinsicLoss`,
  `Papers.«arxiv-2606.15456».conditional_enhanced_tail_intrinsic_comparison`,
  `Papers.«arxiv-2606.15456».two_sided_conditional_tail_intrinsic_geometry`: common intrinsic
  representative tail-approximation hypothesis and conditional two-sided equivalence up to
  explicit finite-window approximation errors.
- `Papers.«arxiv-2606.15456».intrinsic_lower_bound_from_enhanced_tail_transfer`: intrinsic
  anti-phantom lower bound inherited from an enhanced-tail localized transfer inequality.
- `Papers.«arxiv-2606.15456».BochnerScaleSeven`,
  `Papers.«arxiv-2606.15456».exists_concrete_bochner_enhanced_tail_transfer`: concrete two-scale
  3D Bochner realization certifying joint satisfiability of the full enhanced-tail transfer,
  visibility, residual sub-budget, and intrinsic-comparison pipeline with nontrivial clean and
  intrinsic gauge subspaces.

## Source correspondence

- `\label{subsec:conditional-enhanced-tail-intrinsic-comparison}`,
  `\label{lem:enhanced-tail-dominates-intrinsic-distance}`:
  `enhanced_tail_dominates_intrinsic_distance`
- `\label{ass:common-intrinsic-representative-tail-approximation}`: `IsCommonIntrinsicTailApprox`
- `\label{thm:conditional-enhanced-tail-intrinsic-comparison}`: `tailToIntrinsicSlope`,
  `tailToIntrinsicLoss`, `conditional_enhanced_tail_intrinsic_comparison`
- `\label{cor:two-sided-conditional-tail-intrinsic-geometry}`:
  `two_sided_conditional_tail_intrinsic_geometry`
- `\label{cor:intrinsic-lower-bound-from-enhanced-tail-transfer}`:
  `intrinsic_lower_bound_from_enhanced_tail_transfer`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### 1. Conditional Comparison Between Enhanced-Tail and Intrinsic Geometries -/

section TailIntrinsicComparison

variable {Iloc Yharm : Type*}
  [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
  [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]

/-- One-sided dominance of the original intrinsic quotient distance by the combined enhanced-tail
distance for `0 ≤ αproj` and `0 ≤ αharm`. -/
theorem enhanced_tail_dominates_intrinsic_distance
    (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) {αproj αharm : ℝ}
    (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm) (D : Iloc) :
    subspaceQuotientDist Γint D ≤
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D :=
  subspaceQuotientDist_le_combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D

/-- Common intrinsic representative tail-approximation hypothesis controlling both the core norm
and the projection/harmonic pressure tails on a single representative `ζint D ∈ Γint` in terms of
`subspaceQuotientDist Γint D`. -/
structure IsCommonIntrinsicTailApprox
    (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Iloc →ₗ[ℝ] Yharm) (ζint : Iloc → ↥Γint)
    (δint CprojApp CharmApp Deltaproj Deltaharm : ℝ) : Prop where
  /-- Nonnegativity of the intrinsic representative-selection error `δint`. -/
  δint_nonneg : 0 ≤ δint
  /-- Nonnegativity of the finite-window projection-tail error `Deltaproj`. -/
  Deltaproj_nonneg : 0 ≤ Deltaproj
  /-- Nonnegativity of the finite-window harmonic-tail error `Deltaharm`. -/
  Deltaharm_nonneg : 0 ≤ Deltaharm
  /-- Approximate intrinsic-distance attainment along `ζint D`. -/
  core_approx : ∀ D : Iloc,
    ‖D - (ζint D : Iloc)‖ ≤ subspaceQuotientDist Γint D + δint
  /-- Affine control of `projTailSize` on `ζint D` by `subspaceQuotientDist Γint D`. -/
  proj_approx : ∀ D : Iloc,
    projTailSize Pcl Ucl Rcl D (ζint D : Iloc) ≤
      CprojApp * subspaceQuotientDist Γint D + Deltaproj
  /-- Affine control of `harmTailSize` on `ζint D` by `subspaceQuotientDist Γint D`. -/
  harm_approx : ∀ D : Iloc,
    harmTailSize Jharm Piharm pharm D (ζint D : Iloc) ≤
      CharmApp * subspaceQuotientDist Γint D + Deltaharm

/-- Reverse-comparison slope $C_{\mathrm{tail}/\mathrm{int}} = 1 +
\alpha_{\mathrm{proj}} C_{\mathrm{proj}}^{\mathrm{app}} +
\alpha_{\mathrm{harm}} C_{\mathrm{harm}}^{\mathrm{app}}$. -/
def tailToIntrinsicSlope (αproj αharm CprojApp CharmApp : ℝ) : ℝ :=
  1 + αproj * CprojApp + αharm * CharmApp

/-- Unfolding identity for `tailToIntrinsicSlope`. -/
theorem tailToIntrinsicSlope_def (αproj αharm CprojApp CharmApp : ℝ) :
    tailToIntrinsicSlope αproj αharm CprojApp CharmApp =
      1 + αproj * CprojApp + αharm * CharmApp := by rfl

/-- Reverse-comparison additive error $\Delta_{\mathrm{tail}/\mathrm{int}} =
\delta_{\mathrm{int}} + \alpha_{\mathrm{proj}} \Delta_{\mathrm{proj}, N} +
\alpha_{\mathrm{harm}} \Delta_{\mathrm{harm}, M}$. -/
def tailToIntrinsicLoss (αproj αharm δint Deltaproj Deltaharm : ℝ) : ℝ :=
  δint + αproj * Deltaproj + αharm * Deltaharm

/-- Unfolding identity for `tailToIntrinsicLoss`. -/
theorem tailToIntrinsicLoss_def (αproj αharm δint Deltaproj Deltaharm : ℝ) :
    tailToIntrinsicLoss αproj αharm δint Deltaproj Deltaharm =
      δint + αproj * Deltaproj + αharm * Deltaharm := by rfl

/-- Conditional reverse comparison bounding `combinedTailEnhancedDist` affinely in terms of
`subspaceQuotientDist` under `IsCommonIntrinsicTailApprox`. -/
theorem conditional_enhanced_tail_intrinsic_comparison
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    {ζint : Iloc → ↥Γint} {δint CprojApp CharmApp Deltaproj Deltaharm : ℝ}
    (happ : IsCommonIntrinsicTailApprox Γint Pcl Ucl Rcl Jharm Piharm pharm ζint
      δint CprojApp CharmApp Deltaproj Deltaharm)
    (D : Iloc) :
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ≤
      tailToIntrinsicSlope αproj αharm CprojApp CharmApp * subspaceQuotientDist Γint D +
        tailToIntrinsicLoss αproj αharm δint Deltaproj Deltaharm := by
  have hcomp := combinedTailEnhancedDist_le_of_mem Γint Pcl Ucl Rcl Jharm Piharm pharm
    hαp hαh D (ζint D).2
  have hc := happ.core_approx D
  have hp := mul_le_mul_of_nonneg_left (happ.proj_approx D) hαp
  have hh := mul_le_mul_of_nonneg_left (happ.harm_approx D) hαh
  rw [tailToIntrinsicSlope_def, tailToIntrinsicLoss_def]
  linarith

/-- Two-sided conditional comparison between `subspaceQuotientDist` and
`combinedTailEnhancedDist`. -/
theorem two_sided_conditional_tail_intrinsic_geometry
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    {ζint : Iloc → ↥Γint} {δint CprojApp CharmApp Deltaproj Deltaharm : ℝ}
    (happ : IsCommonIntrinsicTailApprox Γint Pcl Ucl Rcl Jharm Piharm pharm ζint
      δint CprojApp CharmApp Deltaproj Deltaharm)
    (D : Iloc) :
    subspaceQuotientDist Γint D ≤
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ∧
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ≤
      tailToIntrinsicSlope αproj αharm CprojApp CharmApp * subspaceQuotientDist Γint D +
        tailToIntrinsicLoss αproj αharm δint Deltaproj Deltaharm :=
  ⟨enhanced_tail_dominates_intrinsic_distance Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D,
    conditional_enhanced_tail_intrinsic_comparison hαp hαh happ D⟩

/-- Intrinsic lower bound inherited from an enhanced-tail localized transfer inequality whenever
the transfer slope `cTail` is nonnegative. -/
theorem intrinsic_lower_bound_from_enhanced_tail_transfer
    {Γint : Submodule ℝ Iloc} {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {αproj αharm : ℝ}
    (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    {Mloc : Iloc → ℝ} {cTail DeltaTail : ℝ} (hc : 0 ≤ cTail)
    {D : Iloc}
    (htransfer : cTail *
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D -
      DeltaTail ≤ Mloc D) :
    cTail * subspaceQuotientDist Γint D - DeltaTail ≤ Mloc D := by
  have hdom := mul_le_mul_of_nonneg_left
    (enhanced_tail_dominates_intrinsic_distance Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D) hc
  linarith

end TailIntrinsicComparison

/-! ### 2. End-to-End 3D Bochner + Two-Scale Non-Vacuity Verification -/

section ConcreteBochnerNonVacuity

section ParametricSlackGauge

variable (VU VP VR : Type)
  [NormedAddCommGroup VU] [NormedSpace ℝ VU]
  [NormedAddCommGroup VP] [NormedSpace ℝ VP]
  [NormedAddCommGroup VR] [NormedSpace ℝ VR]

private abbrev TwoScaleSevenCarrier : Type :=
  ScaleSevenSpace (dyadicWindow 0 1) unitSevenWeights
    (fun _ ↦ VU) (fun _ ↦ VP) (fun _ ↦ VR)
    (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ)

private lemma mem_zero_window01 : (0 : ℤ) ∈ dyadicWindow 0 1 :=
  mem_dyadicWindow_iff.mpr ⟨by omega, by omega⟩

private def slackBasis0 : TwoScaleSevenCarrier VU VP VR :=
  mkScaleSeven unitSevenWeights
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun k _ ↦ if k = 0 then 1 else 0)

private def piBasis0 : TwoScaleSevenCarrier VU VP VR :=
  mkScaleSeven unitSevenWeights
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun k _ ↦ if k = 0 then 1 else 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)

private lemma coordU_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordUCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordUCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coordP_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordPCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordPCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coordR_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordRCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordRCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coordPi_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordPiCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordPiCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coordPhi_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordPhiCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordPhiCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coordT_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordTCLM k hk (slackBasis0 VU VP VR) = 0 :=
  coordTCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coords_slackBasis0 (k : ℤ) (hk : k ∈ dyadicWindow 0 1) :
    coordsCLM k hk (slackBasis0 VU VP VR) = if k = 0 then 1 else 0 :=
  coordsCLM_mkScaleSeven k hk _ _ _ _ _ _ _

private lemma coords0_slackBasis0 :
    coordsCLM 0 mem_zero_window01 (slackBasis0 VU VP VR) = 1 := by
  rw [coords_slackBasis0]
  simp only [↓reduceIte]

private lemma coordPi0_piBasis0 :
    coordPiCLM 0 mem_zero_window01 (piBasis0 VU VP VR) = 1 := by
  dsimp [piBasis0]
  rw [coordPiCLM_mkScaleSeven]
  simp only [↓reduceIte]

private lemma coords0_piBasis0 :
    coordsCLM 0 mem_zero_window01 (piBasis0 VU VP VR) = 0 :=
  coordsCLM_mkScaleSeven 0 mem_zero_window01 _ _ _ _ _ _ _

private lemma norm_sub_slackBasis0_le (D : TwoScaleSevenCarrier VU VP VR) (c : ℝ) :
    ‖D - coordsCLM 0 mem_zero_window01 D • slackBasis0 VU VP VR‖ ≤
      ‖D - c • slackBasis0 VU VP VR‖ := by
  set b := slackBasis0 VU VP VR
  set s₀ : ℝ := coordsCLM 0 mem_zero_window01 D
  have hsq_le : ‖D - s₀ • b‖ ^ 2 ≤ ‖D - c • b‖ ^ 2 := by
    rw [norm_scaleSevenSpace_sq, norm_scaleSevenSpace_sq]
    refine Finset.sum_le_sum fun ⟨k, hk⟩ _ ↦ ?_
    have hU₁ : coordUCLM k hk (D - s₀ • b) = coordUCLM k hk D := by
      rw [map_sub, map_smul, coordU_slackBasis0, smul_zero, sub_zero]
    have hU₂ : coordUCLM k hk (D - c • b) = coordUCLM k hk D := by
      rw [map_sub, map_smul, coordU_slackBasis0, smul_zero, sub_zero]
    have hP₁ : coordPCLM k hk (D - s₀ • b) = coordPCLM k hk D := by
      rw [map_sub, map_smul, coordP_slackBasis0, smul_zero, sub_zero]
    have hP₂ : coordPCLM k hk (D - c • b) = coordPCLM k hk D := by
      rw [map_sub, map_smul, coordP_slackBasis0, smul_zero, sub_zero]
    have hR₁ : coordRCLM k hk (D - s₀ • b) = coordRCLM k hk D := by
      rw [map_sub, map_smul, coordR_slackBasis0, smul_zero, sub_zero]
    have hR₂ : coordRCLM k hk (D - c • b) = coordRCLM k hk D := by
      rw [map_sub, map_smul, coordR_slackBasis0, smul_zero, sub_zero]
    have hPi₁ : coordPiCLM k hk (D - s₀ • b) = coordPiCLM k hk D := by
      rw [map_sub, map_smul, coordPi_slackBasis0, smul_zero, sub_zero]
    have hPi₂ : coordPiCLM k hk (D - c • b) = coordPiCLM k hk D := by
      rw [map_sub, map_smul, coordPi_slackBasis0, smul_zero, sub_zero]
    have hPhi₁ : coordPhiCLM k hk (D - s₀ • b) = coordPhiCLM k hk D := by
      rw [map_sub, map_smul, coordPhi_slackBasis0, smul_zero, sub_zero]
    have hPhi₂ : coordPhiCLM k hk (D - c • b) = coordPhiCLM k hk D := by
      rw [map_sub, map_smul, coordPhi_slackBasis0, smul_zero, sub_zero]
    have hT₁ : coordTCLM k hk (D - s₀ • b) = coordTCLM k hk D := by
      rw [map_sub, map_smul, coordT_slackBasis0, smul_zero, sub_zero]
    have hT₂ : coordTCLM k hk (D - c • b) = coordTCLM k hk D := by
      rw [map_sub, map_smul, coordT_slackBasis0, smul_zero, sub_zero]
    have hs_le : ‖coordsCLM k hk (D - s₀ • b)‖ ^ 2 ≤ ‖coordsCLM k hk (D - c • b)‖ ^ 2 := by
      by_cases hk0 : k = 0
      · subst hk0
        have hhk : hk = mem_zero_window01 := Subsingleton.elim hk mem_zero_window01
        subst hhk
        rw [map_sub, map_smul, coords0_slackBasis0, smul_eq_mul, mul_one]
        dsimp only [s₀]
        rw [sub_self, norm_zero, sq, zero_mul]
        exact sq_nonneg _
      · have hs0 : coordsCLM k hk b = 0 := by
          rw [coords_slackBasis0]; simp only [hk0, ↓reduceIte]
        rw [map_sub, map_smul, hs0, smul_zero, sub_zero,
          map_sub, map_smul, hs0, smul_zero, sub_zero]
    rw [hU₁, hU₂, hP₁, hP₂, hR₁, hR₂, hPi₁, hPi₂, hPhi₁, hPhi₂, hT₁, hT₂]
    linarith [mul_le_mul_of_nonneg_left hs_le unitSevenWeights.ws_pos.le]
  rw [sq, sq] at hsq_le
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq_le

private lemma surjective_coordR0 :
    Function.Surjective (coordRCLM 0 mem_zero_window01 : TwoScaleSevenCarrier VU VP VR →L[ℝ] VR) :=
  fun r ↦ ⟨mkScaleSeven unitSevenWeights
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ r)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0),
    coordRCLM_mkScaleSeven 0 mem_zero_window01 _ _ _ _ _ _ _⟩

private lemma surjective_coordP0 :
    Function.Surjective (coordPCLM 0 mem_zero_window01 : TwoScaleSevenCarrier VU VP VR →L[ℝ] VP) :=
  fun p ↦ ⟨mkScaleSeven unitSevenWeights
    (fun _ _ ↦ 0) (fun _ _ ↦ p) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0),
    coordPCLM_mkScaleSeven 0 mem_zero_window01 _ _ _ _ _ _ _⟩

end ParametricSlackGauge

section AbstractCarrierRealization

section Helpers

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]

private def spanGauge (sBasis : Iloc) : Submodule ℝ Iloc :=
  Submodule.span ℝ {sBasis}

private def spanSelector (sBasis : Iloc) (sProj : Iloc →L[ℝ] ℝ) (D : Iloc) :
    ↥(spanGauge sBasis) :=
  ⟨sProj D • sBasis, Submodule.mem_span_singleton.mpr ⟨sProj D, rfl⟩⟩

private lemma spanGauge_ne_bot {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hs : sProj sBasis = 1) : spanGauge sBasis ≠ ⊥ := fun hbot ↦ by
  have hb_mem : sBasis ∈ spanGauge sBasis :=
    Submodule.mem_span_singleton.mpr ⟨1, one_smul ℝ sBasis⟩
  have hb0 : sBasis = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hb_mem)
  have hs0 : sProj sBasis = 0 := by rw [hb0, sProj.map_zero]
  linarith

private lemma norm_sub_spanSelector_le {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖)
    (D : Iloc) (ζ : ↥(spanGauge sBasis)) :
    ‖D - (spanSelector sBasis sProj D : Iloc)‖ ≤ ‖D - ζ.1‖ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ζ.2
  rw [← hc]
  exact hmin D c

private lemma subspaceQuotientDist_spanGauge {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖) (D : Iloc) :
    subspaceQuotientDist (spanGauge sBasis) D = ‖D - (spanSelector sBasis sProj D : Iloc)‖ := by
  refine le_antisymm (subspaceQuotientDist_le _ D (spanSelector sBasis sProj D)) ?_
  rw [subspaceQuotientDist_def]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨ζ, rfl⟩
  exact norm_sub_spanSelector_le hmin D ζ

private lemma subspaceQuotientDist_spanGauge_pos {sBasis D₀ : Iloc}
    {baseProj sProj : Iloc →L[ℝ] ℝ}
    (hbase : baseProj D₀ = 1) (hs0 : sProj D₀ = 0)
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖) :
    0 < subspaceQuotientDist (spanGauge sBasis) D₀ := by
  rw [subspaceQuotientDist_spanGauge hmin D₀]
  have hsel0 : (spanSelector sBasis sProj D₀ : Iloc) = 0 := by
    dsimp only [spanSelector]; rw [hs0, zero_smul]
  rw [hsel0, sub_zero]
  refine norm_pos_iff.mpr fun hD0 ↦ ?_
  have hb0 : baseProj D₀ = 0 := by rw [hD0, baseProj.map_zero]
  linarith

private lemma clm_vanish_on_spanGauge {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {sBasis : Iloc} {f : Iloc →L[ℝ] F} (hf : f sBasis = 0) (ζ : ↥(spanGauge sBasis)) :
    f ζ.1 = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ζ.2
  rw [← hc, f.map_smul, hf, smul_zero]

private lemma scaled_clm_surjective {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Iloc →L[ℝ] F} (hf : Function.Surjective f) {cR : ℝ} (hcR : cR ≠ 0) :
    Function.Surjective (cR • f.toLinearMap) := fun y ↦ by
  obtain ⟨x, hx⟩ := hf (cR⁻¹ • y)
  refine ⟨x, ?_⟩
  change cR • f x = y
  rw [hx, smul_inv_smul₀ hcR]

private lemma norm_scaled_clm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Iloc →L[ℝ] F) {cR : ℝ} (hcR : 0 ≤ cR) (X : Iloc) :
    ‖(cR • f.toLinearMap) X‖ ≤ cR * (‖f‖ + 1) * ‖X‖ := by
  change ‖cR • f X‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hcR]
  calc cR * ‖f X‖ ≤ cR * (‖f‖ * ‖X‖) := mul_le_mul_of_nonneg_left (f.le_opNorm X) hcR
    _ ≤ cR * ((‖f‖ + 1) * ‖X‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X)) hcR
    _ = cR * (‖f‖ + 1) * ‖X‖ := by ring

private lemma projTailSize_zero_vel (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) :
    projTailSize Pcl 0 Rcl D ζ = (1 + ‖Pcl‖) * ‖rieszPressureCLM (Rcl (D - ζ))‖ := by
  have hsrc : cleanSourceTensor ((0 : Iloc →ₗ[ℝ] VelSpaceB1) (D - ζ)) (Rcl (D - ζ)) =
      Rcl (D - ζ) :=
    (cleanSourceTensor_def 0 (Rcl (D - ζ))).trans
      ((congrArg (· + Rcl (D - ζ)) quadVelTensor_zero).trans (zero_add (Rcl (D - ζ))))
  exact (projTailSize_def Pcl 0 Rcl D ζ).trans
    (congrArg (fun S ↦ (1 + ‖Pcl‖) * ‖rieszPressureCLM S‖) hsrc)

private lemma harmTailSize_zero_pi {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (pharm : Iloc →ₗ[ℝ] Yharm) (D ζ : Iloc) :
    harmTailSize Jharm 0 pharm D ζ = ‖Jharm‖ * ‖pharm (D - ζ)‖ := by
  have hret : retainedHarmonicTail (0 : Yharm →L[ℝ] Yharm) (pharm (D - ζ)) = pharm (D - ζ) := by
    rw [retainedHarmonicTail_def, sub_zero, ContinuousLinearMap.id_apply]
  exact (harmTailSize_def Jharm 0 pharm D ζ).trans
    (congrArg (fun h ↦ ‖Jharm‖ * ‖h‖) hret)

private lemma norm_restrictVelAnnulus_zero_vel (X : Iloc) :
    ‖restrictVelAnnulus ((0 : Iloc →ₗ[ℝ] VelSpaceB1) X)‖ = 0 :=
  (congrArg norm restrictVelAnnulus.map_zero).trans norm_zero

private lemma norm_pkgActiveMismatch_zero_vel (η : NormalizedCutoff)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) :
    ‖pkgActiveMismatch η 0 0 Rcl X‖ = ‖Rcl X‖ := by
  have hq : mulCutoffSource η (quadVelTensor ((0 : Iloc →ₗ[ℝ] VelSpaceB1) X)) = 0 :=
    (congrArg (mulCutoffSource η) quadVelTensor_zero).trans (mulCutoffSource η).map_zero
  have hc : quadVelTensor ((0 : Iloc →ₗ[ℝ] VelSpaceB1) X) + Rcl X = Rcl X :=
    (congrArg (· + Rcl X) quadVelTensor_zero).trans (zero_add (Rcl X))
  have hm : pkgActiveMismatch η 0 0 Rcl X = -Rcl X :=
    (pkgActiveMismatch_eq_sub η 0 0 Rcl X).trans
      ((congrArg₂ (· - ·) hq hc).trans (zero_sub (Rcl X)))
  exact (congrArg norm hm).trans (norm_neg (Rcl X))

private lemma scaled_riesz_mul_cancel {μ r b x : ℝ} (hrb : (r + 1) * (b + 1) ≠ 0) :
    (r + 1) * ((μ / (8 * ((r + 1) * (b + 1)))) * (b + 1) * x) = (μ / 8) * x := by
  calc (r + 1) * ((μ / (8 * ((r + 1) * (b + 1)))) * (b + 1) * x)
      = (μ / (8 * ((r + 1) * (b + 1)))) * ((r + 1) * (b + 1)) * x := by ring
    _ = (μ * ((r + 1) * (b + 1)) / (8 * ((r + 1) * (b + 1)))) * x := by rw [div_mul_eq_mul_div]
    _ = (μ / 8) * x := by rw [mul_div_mul_right μ 8 hrb]

private lemma scaled_op_mul_cancel {μ b : ℝ} (hb : b + 1 ≠ 0) :
    (μ / (32 * (b + 1))) * (b + 1) = μ / 32 := by
  calc (μ / (32 * (b + 1))) * (b + 1)
      = μ * (b + 1) / (32 * (b + 1)) := div_mul_eq_mul_div _ _ _
    _ = μ / 32 := mul_div_mul_right μ 32 hb

private lemma combinedTailEnhancedDist_spanGauge_eq
    (Pcl Jharm : PressureObsSpace →L[ℝ] PressureObsSpace)
    {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖)
    {rProj : Iloc →L[ℝ] SourceTensorSpace} {pProj : Iloc →L[ℝ] PressureObsSpace}
    (hr_basis : rProj sBasis = 0) (hp_basis : pProj sBasis = 0)
    (cR : ℝ) {αproj : ℝ} (hα : 0 ≤ αproj) (D : Iloc) :
    combinedTailEnhancedDist (spanGauge sBasis) Pcl 0 (cR • rProj.toLinearMap) Jharm 0
        pProj.toLinearMap αproj αproj D =
      ‖D - (spanSelector sBasis sProj D : Iloc)‖ +
        αproj * projTailSize Pcl 0 (cR • rProj.toLinearMap) D (spanSelector sBasis sProj D : Iloc) +
        αproj * harmTailSize Jharm 0 pProj.toLinearMap D (spanSelector sBasis sProj D : Iloc) := by
  let Rcl := cR • rProj.toLinearMap
  let pharm := pProj.toLinearMap
  let ζsel := spanSelector sBasis sProj
  refine le_antisymm
    (combinedTailEnhancedDist_le_of_mem _ Pcl 0 Rcl Jharm 0 pharm hα hα D (ζsel D).2) ?_
  rw [combinedTailEnhancedDist_def]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨ζ, rfl⟩
  have hR_sub : ∀ ξ : ↥(spanGauge sBasis), Rcl (D - ξ.1) = Rcl D := fun ξ ↦ by
    have h0 : Rcl ξ.1 = 0 :=
      (congrArg (cR • ·) (clm_vanish_on_spanGauge hr_basis ξ)).trans (smul_zero cR)
    exact (Rcl.map_sub D ξ.1).trans ((congrArg (Rcl D - ·) h0).trans (sub_zero (Rcl D)))
  have hp_sub : ∀ ξ : ↥(spanGauge sBasis), pharm (D - ξ.1) = pharm D := fun ξ ↦ by
    have h0 : pharm ξ.1 = 0 := clm_vanish_on_spanGauge hp_basis ξ
    exact (pharm.map_sub D ξ.1).trans ((congrArg (pharm D - ·) h0).trans (sub_zero (pharm D)))
  have hTp : projTailSize Pcl 0 Rcl D (ζsel D : Iloc) = projTailSize Pcl 0 Rcl D ζ.1 := by
    have h1 := projTailSize_zero_vel Pcl Rcl D (ζsel D : Iloc)
    have h2 := projTailSize_zero_vel Pcl Rcl D ζ.1
    have h3 : ‖rieszPressureCLM (Rcl (D - (ζsel D : Iloc)))‖ =
        ‖rieszPressureCLM (Rcl (D - ζ.1))‖ :=
      congrArg (fun S ↦ ‖rieszPressureCLM S‖) ((hR_sub (ζsel D)).trans (hR_sub ζ).symm)
    linarith [congrArg (fun t ↦ (1 + ‖Pcl‖) * t) h3]
  have hTh : harmTailSize Jharm 0 pharm D (ζsel D : Iloc) = harmTailSize Jharm 0 pharm D ζ.1 := by
    have h1 := harmTailSize_zero_pi Jharm pharm D (ζsel D : Iloc)
    have h2 := harmTailSize_zero_pi Jharm pharm D ζ.1
    have h3 : ‖pharm (D - (ζsel D : Iloc))‖ = ‖pharm (D - ζ.1)‖ :=
      congrArg norm ((hp_sub (ζsel D)).trans (hp_sub ζ).symm)
    linarith [congrArg (fun t ↦ ‖Jharm‖ * t) h3]
  exact add_le_add
    (add_le_add (norm_sub_spanSelector_le hmin D ζ) (congrArg (αproj * ·) hTp).le)
    (congrArg (αproj * ·) hTh).le

private lemma sameGaugeCompat_spanGauge
    (η : NormalizedCutoff)
    (Pcl Jharm : PressureObsSpace →L[ℝ] PressureObsSpace)
    {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖)
    {rProj : Iloc →L[ℝ] SourceTensorSpace} {pProj : Iloc →L[ℝ] PressureObsSpace}
    (hr_basis : rProj sBasis = 0) (hp_basis : pProj sBasis = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    let cR := μ / (8 * ((rieszBoundConst + 1) * (‖rProj‖ + 1)))
    IsSameGaugeEnhancedTailCompat (spanGauge sBasis) η
      Pcl 0 0 (cR • rProj.toLinearMap) Jharm 0 pProj.toLinearMap
      (8 / μ) (8 / μ) (μ / 8) 0 (spanSelector sBasis sProj) := by
  intro cR
  have hr1_pos : 0 < ‖rProj‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg rProj) zero_lt_one
  have hrp_pos : 0 < (rieszBoundConst + 1) * (‖rProj‖ + 1) :=
    mul_pos (add_pos_of_nonneg_of_pos rieszBoundConst_nonneg zero_lt_one) hr1_pos
  have hcR_pos : 0 < cR := div_pos hμ (mul_pos (by norm_num) hrp_pos)
  have hα_pos : 0 < 8 / μ := div_pos (by norm_num) hμ
  have heta_nn : 0 ≤ μ / 8 := div_nonneg hμ.le (by norm_num)
  refine
    { αproj_pos := hα_pos
      αharm_pos := hα_pos
      etaCore_nonneg := heta_nn
      DeltaCore_nonneg := le_rfl
      attains_dist := combinedTailEnhancedDist_spanGauge_eq Pcl Jharm hmin hr_basis hp_basis
        cR hα_pos.le
      core_bound := fun D ↦ ?_ }
  let X : Iloc := D - (spanSelector sBasis sProj D : Iloc)
  let Rcl := cR • rProj.toLinearMap
  have hu0 : 2 * quadraticCommutatorConst η *
      ‖restrictVelAnnulus ((0 : Iloc →ₗ[ℝ] VelSpaceB1) X)‖ ^ 2 = 0 :=
    mul_eq_zero_of_right _ (sq_eq_zero_iff.mpr (norm_restrictVelAnnulus_zero_vel X))
  have hm0 : rieszBoundConst * ‖pkgActiveMismatch η 0 0 Rcl X‖ =
      rieszBoundConst * ‖Rcl X‖ :=
    congrArg (rieszBoundConst * ·) (norm_pkgActiveMismatch_zero_vel η Rcl X)
  have hle0 : 2 * quadraticCommutatorConst η *
        ‖restrictVelAnnulus ((0 : Iloc →ₗ[ℝ] VelSpaceB1) X)‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η 0 0 Rcl X‖ = rieszBoundConst * ‖Rcl X‖ :=
    (congrArg₂ (· + ·) hu0 hm0).trans (zero_add _)
  have hle1 : rieszBoundConst * ‖Rcl X‖ ≤ (μ / 8) * ‖X‖ := by
    calc rieszBoundConst * ‖Rcl X‖
        ≤ rieszBoundConst * (cR * (‖rProj‖ + 1) * ‖X‖) :=
          mul_le_mul_of_nonneg_left (norm_scaled_clm_le rProj hcR_pos.le X) rieszBoundConst_nonneg
      _ ≤ (rieszBoundConst + 1) * (cR * (‖rProj‖ + 1) * ‖X‖) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (mul_nonneg (mul_nonneg hcR_pos.le hr1_pos.le) (norm_nonneg X))
      _ = (μ / 8) * ‖X‖ := scaled_riesz_mul_cancel hrp_pos.ne'
  have hle2 : ‖X‖ ≤
      combinedTailEnhancedDist (spanGauge sBasis) Pcl 0 Rcl Jharm 0 pProj.toLinearMap
        (8 / μ) (8 / μ) D :=
    (subspaceQuotientDist_spanGauge hmin D).symm.trans_le
      (subspaceQuotientDist_le_combinedTailEnhancedDist _ Pcl 0 Rcl Jharm 0 pProj.toLinearMap
        hα_pos.le hα_pos.le D)
  exact (hle0.trans_le (hle1.trans (mul_le_mul_of_nonneg_left hle2 heta_nn))).trans_eq
    (add_zero _).symm

private lemma commonTailApprox_spanGauge
    (Pcl Jharm : PressureObsSpace →L[ℝ] PressureObsSpace)
    {sBasis : Iloc} {sProj : Iloc →L[ℝ] ℝ}
    (hmin : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖)
    (rProj : Iloc →L[ℝ] SourceTensorSpace) (pProj : Iloc →L[ℝ] PressureObsSpace)
    {cR : ℝ} (hcR : 0 ≤ cR) :
    let CprojApp := (1 + ‖Pcl‖) * rieszBoundConst * (cR * (‖rProj‖ + 1))
    let CharmApp := ‖Jharm‖ * ‖pProj‖
    IsCommonIntrinsicTailApprox (spanGauge sBasis) Pcl 0 (cR • rProj.toLinearMap)
      Jharm 0 pProj.toLinearMap (spanSelector sBasis sProj) 0 CprojApp CharmApp 0 0 := by
  intro CprojApp CharmApp
  have hpcl_nn : 0 ≤ 1 + ‖Pcl‖ := add_nonneg zero_le_one (norm_nonneg Pcl)
  refine
    { δint_nonneg := le_rfl
      Deltaproj_nonneg := le_rfl
      Deltaharm_nonneg := le_rfl
      core_approx := fun D ↦ by
        have h := subspaceQuotientDist_spanGauge hmin D
        linarith
      proj_approx := fun D ↦ ?_
      harm_approx := fun D ↦ ?_ }
  · let X : Iloc := D - (spanSelector sBasis sProj D : Iloc)
    let Rcl := cR • rProj.toLinearMap
    have hp0 := projTailSize_zero_vel Pcl Rcl D (spanSelector sBasis sProj D : Iloc)
    have hd := subspaceQuotientDist_spanGauge hmin D
    have hle : (1 + ‖Pcl‖) * ‖rieszPressureCLM (Rcl X)‖ ≤ CprojApp * ‖X‖ := by
      calc (1 + ‖Pcl‖) * ‖rieszPressureCLM (Rcl X)‖
          ≤ (1 + ‖Pcl‖) * (rieszBoundConst * ‖Rcl X‖) :=
            mul_le_mul_of_nonneg_left (norm_rieszPressureCLM_apply_le _) hpcl_nn
        _ ≤ (1 + ‖Pcl‖) * (rieszBoundConst * (cR * (‖rProj‖ + 1) * ‖X‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_scaled_clm_le rProj hcR X) rieszBoundConst_nonneg)
              hpcl_nn
        _ = CprojApp * ‖X‖ := by ring
    exact (hp0.trans_le (hle.trans_eq (congrArg (CprojApp * ·) hd.symm))).trans_eq
      (add_zero _).symm
  · let X : Iloc := D - (spanSelector sBasis sProj D : Iloc)
    let pharm := pProj.toLinearMap
    have hh0 := harmTailSize_zero_pi Jharm pharm D (spanSelector sBasis sProj D : Iloc)
    have hd := subspaceQuotientDist_spanGauge hmin D
    have hop : ‖pharm X‖ ≤ ‖pProj‖ * ‖X‖ := pProj.le_opNorm X
    have hle : ‖Jharm‖ * ‖pharm X‖ ≤ CharmApp * ‖X‖ := by
      calc ‖Jharm‖ * ‖pharm X‖
          ≤ ‖Jharm‖ * (‖pProj‖ * ‖X‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg Jharm)
        _ = CharmApp * ‖X‖ := by ring
    exact (hh0.trans_le (hle.trans_eq (congrArg (CharmApp * ·) hd.symm))).trans_eq
      (add_zero _).symm

end Helpers

private lemma exists_abstract_enhanced_tail_transfer {Iloc : Type*}
    [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
    (Pcl Jharm : PressureObsSpace →L[ℝ] PressureObsSpace)
    (sBasis D₀ : Iloc)
    (rProj : Iloc →L[ℝ] SourceTensorSpace)
    (pProj : Iloc →L[ℝ] PressureObsSpace)
    (baseProj sProj : Iloc →L[ℝ] ℝ)
    (hr_surj : Function.Surjective rProj)
    (hp_surj : Function.Surjective pProj)
    (hr_basis : rProj sBasis = 0)
    (hp_basis : pProj sBasis = 0)
    (hs_basis : sProj sBasis = 1)
    (hbase_D₀ : baseProj D₀ = 1)
    (hs_D₀ : sProj D₀ = 0)
    (hproj_min : ∀ (D : Iloc) (c : ℝ), ‖D - sProj D • sBasis‖ ≤ ‖D - c • sBasis‖) :
    ∃ (Kcl : Submodule ℝ (∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ))
      (Gcl : ℝ →ₗ[ℝ] ∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (Ocl : ↥Kcl →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
      (Rstep : ∀ _ : ℤ, ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ →ₗ[ℝ] ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (tax : CleanTaxFunctional ↥Kcl)
      (hcompat : IsGaugeCompatibleDetector (cleanGaugeSubspace Kcl Gcl)
        (LinearEquiv.refl ℝ _) Ocl Rstep tax)
      (Γint : Submodule ℝ Iloc)
      (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
      (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)
      (Piharm : PressureObsSpace →L[ℝ] PressureObsSpace)
      (pharm : Iloc →ₗ[ℝ] PressureObsSpace)
      (ζsel : Iloc → ↥Γint)
      (Θ : Iloc → ↥Kcl)
      (Mloc : Iloc → ℝ)
      (KO KRep KTax KTail Ken Kflux Kprs Kmom Kdet Ktax Kslack : Iloc →L[ℝ] ℝ)
      (Krep : ∀ _ : ℤ, Iloc →L[ℝ] ℝ)
      (αproj etaCore κ CprojApp CharmApp cTail : ℝ),
      cleanGaugeSubspace Kcl Gcl ≠ ⊥ ∧
      Nontrivial (↥Kcl ⧸ cleanGaugeSubspace Kcl Gcl) ∧
      IsKernelFreeDetector (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _) Ocl Rstep tax ∧
      0 < antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1 hcompat ∧
      Γint ≠ ⊥ ∧
      Function.Surjective Rcl ∧
      Function.Surjective pharm ∧
      KO ≠ 0 ∧ Ken ≠ 0 ∧ Krep 0 ≠ 0 ∧ Kdet ≠ 0 ∧
      IsSameGaugeEnhancedTailCompat Γint canonicalNormalizedCutoff Pcl uLoc Ucl Rcl Jharm Piharm
        pharm αproj αproj etaCore 0 ζsel ∧
      IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αproj ζsel 0 ∧
      IsThreeChannelTailVisibility (cleanGaugeSubspace Kcl Gcl) Γint Pcl Ucl Rcl Jharm Piharm
        pharm αproj αproj Θ ζsel κ κ κ 0 0 0 ∧
      IsEnhancedTailSubbudgets (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1
        Γint canonicalNormalizedCutoff Pcl uLoc Ucl Rcl Jharm Piharm pharm αproj αproj Θ Mloc ζsel
        (totalChartResidual KO KRep KTax KTail ζsel)
        (totalLocLeakage Ken Kflux Kprs Kmom ζsel)
        (totalRepDrift (dyadicWindow 0 1) Krep ζsel)
        (totalGateMismatch Kdet Ktax Kslack ζsel)
        (chartSlope KO KRep KTax KTail)
        (locLeakageSlope Ken Kflux Kprs Kmom)
        (repDriftSlope (dyadicWindow 0 1) Krep)
        (gateMismatchSlope Kdet Ktax Kslack) 0 0 0 0 ∧
      IsCommonIntrinsicTailApprox Γint Pcl Ucl Rcl Jharm Piharm pharm ζsel
        0 CprojApp CharmApp 0 0 ∧
      0 < cTail ∧
      0 < subspaceQuotientDist Γint D₀ ∧
      (∀ D : Iloc, cTail * subspaceQuotientDist Γint D ≤ Mloc D) ∧
      0 < Mloc D₀ := by
  obtain ⟨Kcl, Gcl, Ocl, Rstep, tax, hcompat, d₀, hΓcl_ne, hNontriv, hkf, hμ_pos, hd₀_pos, -⟩ :=
    exists_nontrivial_sixComponent_cleanGap
  let Γcl := cleanGaugeSubspace Kcl Gcl
  let Γint := spanGauge sBasis
  let ζsel := spanSelector sBasis sProj
  let μ := antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1 hcompat
  have hrp_pos : 0 < (rieszBoundConst + 1) * (‖rProj‖ + 1) :=
    mul_pos (add_pos_of_nonneg_of_pos rieszBoundConst_nonneg zero_lt_one)
      (add_pos_of_nonneg_of_pos (norm_nonneg rProj) zero_lt_one)
  let cR : ℝ := μ / (8 * ((rieszBoundConst + 1) * (‖rProj‖ + 1)))
  have hcR_pos : 0 < cR := div_pos hμ_pos (mul_pos (by norm_num) hrp_pos)
  let Rcl : Iloc →ₗ[ℝ] SourceTensorSpace := cR • rProj.toLinearMap
  let pharm : Iloc →ₗ[ℝ] PressureObsSpace := pProj.toLinearMap
  let αproj : ℝ := 8 / μ
  have hα_pos : 0 < αproj := div_pos (by norm_num) hμ_pos
  have hα_inv : max αproj⁻¹ αproj⁻¹ = μ / 8 := by rw [max_self]; dsimp only [αproj]; rw [inv_div]
  let etaCore : ℝ := μ / 8
  have hcore := sameGaugeCompat_spanGauge canonicalNormalizedCutoff Pcl Jharm hproj_min
    hr_basis hp_basis hμ_pos
  have hsel := hcore.toIsEnhancedTailSelector
  have happ := commonTailApprox_spanGauge Pcl Jharm hproj_min rProj pProj hcR_pos.le
  have hbp_pos : 0 < ‖baseProj‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg baseProj) zero_lt_one
  let cOp : ℝ := μ / (32 * (‖baseProj‖ + 1))
  have hcOp_pos : 0 < cOp := div_pos hμ_pos (mul_pos (by norm_num) hbp_pos)
  let smallProj : Iloc →L[ℝ] ℝ := cOp • baseProj
  have hsmall_ne : smallProj ≠ 0 := fun h0 ↦ by
    have hval : smallProj D₀ = cOp := by
      dsimp only [smallProj]; rw [smul_apply, hbase_D₀, smul_eq_mul, mul_one]
    have hval0 : smallProj D₀ = 0 := by rw [h0]; rfl
    linarith
  have hsmall_norm : ‖smallProj‖ ≤ μ / 32 := by
    dsimp only [smallProj]; rw [norm_smul, Real.norm_of_nonneg hcOp_pos.le]
    calc cOp * ‖baseProj‖ ≤ cOp * (‖baseProj‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hcOp_pos.le
      _ = μ / 32 := scaled_op_mul_cancel hbp_pos.ne'
  let zCLM : Iloc →L[ℝ] ℝ := 0
  let Krep : ∀ _ : ℤ, Iloc →L[ℝ] ℝ := fun _ ↦ smallProj
  have hadj_sub : adjacentWindow (dyadicWindow 0 1) ⊆ ({0} : Finset ℤ) := fun k hk ↦ by
    rw [mem_adjacentWindow_iff, mem_dyadicWindow_iff, mem_dyadicWindow_iff] at hk
    rw [Finset.mem_singleton]; omega
  have hrep_le : repDriftSlope (dyadicWindow 0 1) Krep ≤ μ / 32 := by
    rw [repDriftSlope_def]
    calc ∑ k ∈ adjacentWindow (dyadicWindow 0 1), ‖Krep k‖
        ≤ ∑ k ∈ ({0} : Finset ℤ), ‖Krep k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hadj_sub fun _ _ _ ↦ norm_nonneg _
      _ = ‖smallProj‖ := by simp [Krep]
      _ ≤ μ / 32 := hsmall_norm
  let Θ : Iloc → ↥Kcl := fun D ↦
    ((3 * combinedTailEnhancedDist Γint Pcl 0 Rcl Jharm 0 pharm αproj αproj D) /
      cleanQuotientDist Γcl d₀) • d₀
  have hΘ_dist : ∀ D : Iloc,
      cleanQuotientDist Γcl (Θ D) =
        3 * combinedTailEnhancedDist Γint Pcl 0 Rcl Jharm 0 pharm αproj αproj D := fun D ↦ by
    have hd_nn := combinedTailEnhancedDist_nonneg Γint Pcl 0 Rcl Jharm 0 pharm
      hα_pos.le hα_pos.le D
    dsimp only [Θ]
    rw [cleanQuotientDist_smul,
      abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hd_nn) hd₀_pos.le),
      div_mul_cancel₀ _ hd₀_pos.ne']
  have hvis : IsThreeChannelTailVisibility Γcl Γint Pcl 0 Rcl Jharm 0 pharm
      αproj αproj Θ ζsel 3 3 3 0 0 0 :=
    { αproj_pos := hα_pos
      αharm_pos := hα_pos
      κ0_pos := by norm_num
      κproj_pos := by norm_num
      κharm_pos := by norm_num
      δ0_nonneg := le_rfl
      δproj_nonneg := le_rfl
      δharm_nonneg := le_rfl
      core_vis := fun D ↦ by
        have h1 := hΘ_dist D
        have h2 := hcore.attains_dist D
        have h3 := coreVisChannel_def D (ζsel D : Iloc)
        have hp := mul_nonneg hα_pos.le (projTailSize_nonneg Pcl 0 Rcl D (ζsel D : Iloc))
        have hh := mul_nonneg hα_pos.le (harmTailSize_nonneg Jharm 0 pharm D (ζsel D : Iloc))
        linarith
      proj_vis := fun D ↦ by
        have h1 := hΘ_dist D
        have h2 := hcore.attains_dist D
        have h3 := projVisChannel_def Pcl 0 Rcl αproj D (ζsel D : Iloc)
        have h0 := norm_nonneg (D - (ζsel D : Iloc))
        have hh := mul_nonneg hα_pos.le (harmTailSize_nonneg Jharm 0 pharm D (ζsel D : Iloc))
        linarith
      harm_vis := fun D ↦ by
        have h1 := hΘ_dist D
        have h2 := hcore.attains_dist D
        have h3 := harmVisChannel_def Jharm 0 pharm αproj D (ζsel D : Iloc)
        have h0 := norm_nonneg (D - (ζsel D : Iloc))
        have hp := mul_nonneg hα_pos.le (projTailSize_nonneg Pcl 0 Rcl D (ζsel D : Iloc))
        linarith }
  let Mloc : Iloc → ℝ := fun D ↦
    compDetectorSize (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1 (Θ D)
  have hsub : IsEnhancedTailSubbudgets (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1
      Γint canonicalNormalizedCutoff Pcl 0 0 Rcl Jharm 0 pharm αproj αproj Θ Mloc ζsel
      (totalChartResidual smallProj zCLM zCLM zCLM ζsel)
      (totalLocLeakage smallProj zCLM zCLM zCLM ζsel)
      (totalRepDrift (dyadicWindow 0 1) Krep ζsel)
      (totalGateMismatch smallProj zCLM zCLM ζsel)
      (chartSlope smallProj zCLM zCLM zCLM)
      (locLeakageSlope smallProj zCLM zCLM zCLM)
      (repDriftSlope (dyadicWindow 0 1) Krep)
      (gateMismatchSlope smallProj zCLM zCLM)
      0 0 0 0 :=
    { Rchart_nonneg := totalChartResidual_nonneg smallProj zCLM zCLM zCLM ζsel
      Rloc_nonneg := totalLocLeakage_nonneg smallProj zCLM zCLM zCLM ζsel
      Rrep_nonneg := totalRepDrift_nonneg (dyadicWindow 0 1) Krep ζsel
      Rgate_nonneg := totalGateMismatch_nonneg smallProj zCLM zCLM ζsel
      etaChart_nonneg := chartSlope_nonneg smallProj zCLM zCLM zCLM
      etaLoc_nonneg := locLeakageSlope_nonneg smallProj zCLM zCLM zCLM
      etaRep_nonneg := repDriftSlope_nonneg (dyadicWindow 0 1) Krep
      etaGate_nonneg := gateMismatchSlope_nonneg smallProj zCLM zCLM
      DeltaChart_nonneg := le_rfl
      DeltaLoc_nonneg := le_rfl
      DeltaRep_nonneg := le_rfl
      DeltaGate_nonneg := le_rfl
      detector_comparison := fun D ↦ by
        have hnn := decomposedTailResidual_nonneg Γint canonicalNormalizedCutoff Pcl 0 0
          Rcl Jharm 0 pharm ζsel
          (totalChartResidual_nonneg smallProj zCLM zCLM zCLM ζsel D)
          (totalLocLeakage_nonneg smallProj zCLM zCLM zCLM ζsel D)
          (totalRepDrift_nonneg (dyadicWindow 0 1) Krep ζsel D)
          (totalGateMismatch_nonneg smallProj zCLM zCLM ζsel D)
        dsimp only [Mloc]; linarith
      chart_bound := fun D ↦
        (chart_residual_subbudget_zero_sel hsel smallProj zCLM zCLM zCLM D).trans_eq
          (add_zero _).symm
      loc_bound := fun D ↦
        (loc_leakage_subbudget_zero_sel hsel smallProj zCLM zCLM zCLM D).trans_eq
          (add_zero _).symm
      rep_bound := fun D ↦
        (rep_drift_subbudget_zero_sel (dyadicWindow 0 1) hsel Krep D).trans_eq
          (add_zero _).symm
      gate_bound := fun D ↦
        (gate_mismatch_subbudget_zero_sel hsel smallProj zCLM zCLM D).trans_eq
          (add_zero _).symm }
  let slope := decTailSlope etaCore αproj αproj
    (chartSlope smallProj zCLM zCLM zCLM)
    (locLeakageSlope smallProj zCLM zCLM zCLM)
    (repDriftSlope (dyadicWindow 0 1) Krep)
    (gateMismatchSlope smallProj zCLM zCLM)
  have hslope_le : slope ≤ 3 * μ / 8 := by
    have hc_le : chartSlope smallProj zCLM zCLM zCLM ≤ μ / 32 := by
      simpa [chartSlope_def, zCLM] using hsmall_norm
    have hl_le : locLeakageSlope smallProj zCLM zCLM zCLM ≤ μ / 32 := by
      simpa [locLeakageSlope_def, zCLM] using hsmall_norm
    have hg_le : gateMismatchSlope smallProj zCLM zCLM ≤ μ / 32 := by
      simpa [gateMismatchSlope_def, zCLM] using hsmall_norm
    dsimp only [slope]; rw [decTailSlope_def, hα_inv]; dsimp only [etaCore]; linarith
  have hlam_eq : visTransferFactor 3 3 3 = 1 := by
    rw [visTransferFactor_def, visMinSlope_def]; norm_num
  let cTail : ℝ := μ * visTransferFactor 3 3 3 - slope
  have hcTail_pos : 0 < cTail := by dsimp only [cTail]; rw [hlam_eq]; linarith
  have hlow_all : ∀ D : Iloc, cTail * subspaceQuotientDist Γint D ≤ Mloc D := fun D ↦ by
    have htr := subclaim_criterion_enhanced_tail_localized_transfer zero_lt_one zero_lt_one
      hcompat hkf hvis hcore hsub D
    have hloss0 : μ * visAdditiveLoss 0 0 0 = 0 := by
      rw [visAdditiveLoss_def]; ring
    have hdec0 : decTailLoss 0 0 0 0 0 = 0 := by rw [decTailLoss_def]; norm_num
    have htr' : cTail * combinedTailEnhancedDist Γint Pcl 0 Rcl Jharm 0 pharm αproj αproj D - 0 ≤
        Mloc D := by
      dsimp only [cTail, slope, μ, etaCore, αproj] at hloss0 ⊢
      dsimp only [αproj] at htr
      linarith
    have hint := intrinsic_lower_bound_from_enhanced_tail_transfer hα_pos.le hα_pos.le
      hcTail_pos.le htr'
    linarith
  have hdist_D₀ := subspaceQuotientDist_spanGauge_pos hbase_D₀ hs_D₀ hproj_min
  have hM_D₀ : 0 < Mloc D₀ := lt_of_lt_of_le (mul_pos hcTail_pos hdist_D₀) (hlow_all D₀)
  exact ⟨Kcl, Gcl, Ocl, Rstep, tax, hcompat, Γint, 0, 0, Rcl, 0, pharm,
    ζsel, Θ, Mloc, smallProj, zCLM, zCLM, zCLM, smallProj, zCLM, zCLM, zCLM, smallProj, zCLM,
    zCLM, Krep, αproj, etaCore, 3,
    (1 + ‖Pcl‖) * rieszBoundConst * (cR * (‖rProj‖ + 1)),
    ‖Jharm‖ * ‖pProj‖, cTail,
    hΓcl_ne, hNontriv, hkf, hμ_pos, spanGauge_ne_bot hs_basis,
    scaled_clm_surjective hr_surj hcR_pos.ne', hp_surj,
    hsmall_ne, hsmall_ne, hsmall_ne, hsmall_ne,
    hcore, hsel, hvis, hsub, happ, hcTail_pos, hdist_D₀, hlow_all, hM_D₀⟩

end AbstractCarrierRealization

/-- Two-scale weighted seven-component intrinsic carrier over `dyadicWindow 0 1` whose velocity,
pressure, and Reynolds/covariance fibers at every scale are the infinite-dimensional 3D Bochner
spaces `VelSpaceB1`, `PressureObsSpace`, and `SourceTensorSpace`. -/
abbrev BochnerScaleSeven : Type :=
  ScaleSevenSpace (dyadicWindow 0 1) unitSevenWeights
    (fun _ ↦ VelSpaceB1) (fun _ ↦ PressureObsSpace) (fun _ ↦ SourceTensorSpace)
    (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (fun _ ↦ ℝ)

/-- Concrete end-to-end joint satisfiability of the enhanced-tail anti-phantom transfer framework,
three-channel chart visibility, all four finite-window residual sub-budgets, two-sided
enhanced-tail/intrinsic distance comparison, and positive intrinsic detector lower bound on the
infinite-dimensional 3D Bochner scale-window space `BochnerScaleSeven` with nontrivial clean and
intrinsic gauge subspaces. -/
theorem exists_concrete_bochner_enhanced_tail_transfer :
    ∃ (Kcl : Submodule ℝ (∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ))
      (Gcl : ℝ →ₗ[ℝ] ∀ _ : ↥(dyadicWindow 0 1), ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (Ocl : ↥Kcl →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
      (Rstep : ∀ _ : ℤ, ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ →ₗ[ℝ] ScaleDefectSix ℝ ℝ ℝ ℝ ℝ ℝ)
      (tax : CleanTaxFunctional ↥Kcl)
      (hcompat : IsGaugeCompatibleDetector (cleanGaugeSubspace Kcl Gcl)
        (LinearEquiv.refl ℝ _) Ocl Rstep tax)
      (Γint : Submodule ℝ BochnerScaleSeven)
      (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
      (uLoc Ucl : BochnerScaleSeven →ₗ[ℝ] VelSpaceB1)
      (Rcl : BochnerScaleSeven →ₗ[ℝ] SourceTensorSpace)
      (Jharm : PressureObsSpace →L[ℝ] PressureObsSpace)
      (Piharm : PressureObsSpace →L[ℝ] PressureObsSpace)
      (pharm : BochnerScaleSeven →ₗ[ℝ] PressureObsSpace)
      (ζsel : BochnerScaleSeven → ↥Γint)
      (Θ : BochnerScaleSeven → ↥Kcl)
      (Mloc : BochnerScaleSeven → ℝ)
      (KO KRep KTax KTail Ken Kflux Kprs Kmom Kdet Ktax Kslack : BochnerScaleSeven →L[ℝ] ℝ)
      (Krep : ∀ _ : ℤ, BochnerScaleSeven →L[ℝ] ℝ)
      (D₀ : BochnerScaleSeven)
      (αproj etaCore κ CprojApp CharmApp cTail : ℝ),
      cleanGaugeSubspace Kcl Gcl ≠ ⊥ ∧
      Nontrivial (↥Kcl ⧸ cleanGaugeSubspace Kcl Gcl) ∧
      IsKernelFreeDetector (cleanGaugeSubspace Kcl Gcl) (LinearEquiv.refl ℝ _) Ocl Rstep tax ∧
      0 < antiphantomConst (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1 hcompat ∧
      Γint ≠ ⊥ ∧
      Function.Surjective Rcl ∧
      Function.Surjective pharm ∧
      KO ≠ 0 ∧ Ken ≠ 0 ∧ Krep 0 ≠ 0 ∧ Kdet ≠ 0 ∧
      IsSameGaugeEnhancedTailCompat Γint canonicalNormalizedCutoff Pcl uLoc Ucl Rcl Jharm Piharm
        pharm αproj αproj etaCore 0 ζsel ∧
      IsEnhancedTailSelector Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αproj ζsel 0 ∧
      IsThreeChannelTailVisibility (cleanGaugeSubspace Kcl Gcl) Γint Pcl Ucl Rcl Jharm Piharm
        pharm αproj αproj Θ ζsel κ κ κ 0 0 0 ∧
      IsEnhancedTailSubbudgets (LinearEquiv.refl ℝ _) Ocl Rstep tax 1 1
        Γint canonicalNormalizedCutoff Pcl uLoc Ucl Rcl Jharm Piharm pharm αproj αproj Θ Mloc ζsel
        (totalChartResidual KO KRep KTax KTail ζsel)
        (totalLocLeakage Ken Kflux Kprs Kmom ζsel)
        (totalRepDrift (dyadicWindow 0 1) Krep ζsel)
        (totalGateMismatch Kdet Ktax Kslack ζsel)
        (chartSlope KO KRep KTax KTail)
        (locLeakageSlope Ken Kflux Kprs Kmom)
        (repDriftSlope (dyadicWindow 0 1) Krep)
        (gateMismatchSlope Kdet Ktax Kslack) 0 0 0 0 ∧
      IsCommonIntrinsicTailApprox Γint Pcl Ucl Rcl Jharm Piharm pharm ζsel
        0 CprojApp CharmApp 0 0 ∧
      0 < cTail ∧
      0 < subspaceQuotientDist Γint D₀ ∧
      (∀ D : BochnerScaleSeven, cTail * subspaceQuotientDist Γint D ≤ Mloc D) ∧
      0 < Mloc D₀ := by
  let Pcl : PressureObsSpace →L[ℝ] PressureObsSpace := ContinuousLinearMap.id ℝ PressureObsSpace
  let D₀ : BochnerScaleSeven := piBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace
  obtain ⟨Kcl, Gcl, Ocl, Rstep, tax, hcompat, Γint, uLoc, Ucl, Rcl, Piharm, pharm,
    ζsel, Θ, Mloc, KO, KRep, KTax, KTail, Ken, Kflux, Kprs, Kmom, Kdet, Ktax, Kslack, Krep,
    αproj, etaCore, κ, CprojApp, CharmApp, cTail, h⟩ :=
    exists_abstract_enhanced_tail_transfer Pcl Pcl
      (slackBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace) D₀
      (coordRCLM 0 mem_zero_window01)
      (coordPCLM 0 mem_zero_window01)
      (coordPiCLM 0 mem_zero_window01)
      (coordsCLM 0 mem_zero_window01)
      (surjective_coordR0 VelSpaceB1 PressureObsSpace SourceTensorSpace)
      (surjective_coordP0 VelSpaceB1 PressureObsSpace SourceTensorSpace)
      (coordR_slackBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace 0 mem_zero_window01)
      (coordP_slackBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace 0 mem_zero_window01)
      (coords0_slackBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace)
      (coordPi0_piBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace)
      (coords0_piBasis0 VelSpaceB1 PressureObsSpace SourceTensorSpace)
      (norm_sub_slackBasis0_le VelSpaceB1 PressureObsSpace SourceTensorSpace)
  exact ⟨Kcl, Gcl, Ocl, Rstep, tax, hcompat, Γint, Pcl, uLoc, Ucl, Rcl, Pcl, Piharm, pharm,
    ζsel, Θ, Mloc, KO, KRep, KTax, KTail, Ken, Kflux, Kprs, Kmom, Kdet, Ktax, Kslack, Krep,
    D₀, αproj, etaCore, κ, CprojApp, CharmApp, cTail, h⟩

end ConcreteBochnerNonVacuity

end Papers.arxiv_2606_15456

end
