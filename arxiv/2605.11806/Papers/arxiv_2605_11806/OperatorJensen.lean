module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.Convex.Integral

import Mathlib.Tactic.Positivity

/-!
# Operator Convexity and Jensen Inequality for RKHS Filter Forms (`arXiv:2605.11806`)

Establishes operator convexity of the resolvent quadratic form `A ↦ ⟪u, (A + λ I)⁻¹ u⟫` and the
resulting Bochner-integral Jensen inequality for the filter form `A ↦ ⟪u, A (A + λ I)⁻¹ u⟫` on
positive bounded operators `H →L[ℝ] H`, used in Appendix A.3 of Bing and Wang
(`arXiv:2605.11806`):

* `isClosed_isPositive`, `convex_isPositive`: closedness and convexity of `{A : H →L[ℝ] H |
  A.IsPositive}`.
* `resolventQuadForm`, `filterQuadForm`: totalized resolvent and filter quadratic forms.
* `continuousOn_resolventQuadForm`, `continuousOn_filterQuadForm`: continuity on positive
  operators for `lam > 0`.
* `convexOn_resolventQuadForm`, `concaveOn_filterQuadForm`: operator convexity/concavity.
* `integral_filterQuadForm_le`: Bochner-integral Jensen inequality
  `∫ ω, filterQuadForm u lam (T_hat ω) ∂P ≤ filterQuadForm u lam (∫ ω, T_hat ω ∂P)`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open MeasureTheory ContinuousLinearMap InnerProductSpace Filter
open scoped BigOperators InnerProductSpace Topology

section PositiveCone

theorem isClosed_isPositive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    IsClosed {A : H →L[ℝ] H | A.IsPositive} := by
  have heq : {A : H →L[ℝ] H | A.IsPositive} =
      {A : H →L[ℝ] H | A.adjoint = A} ∩ ⋂ (v : H), {A : H →L[ℝ] H | 0 ≤ ⟪A v, v⟫_ℝ} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      ContinuousLinearMap.isPositive_iff', isSelfAdjoint_iff']
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id
  · refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    exact (ContinuousLinearMap.apply ℝ H v |>.continuous).inner continuous_const

theorem convex_isPositive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    Convex ℝ {A : H →L[ℝ] H | A.IsPositive} := by
  intro A hA B hB a b ha hb _
  change (a • A + b • B).IsPositive
  change A.IsPositive at hA
  change B.IsPositive at hB
  rw [ContinuousLinearMap.isPositive_iff'] at hA hB ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · have hAa : A.adjoint = A := isSelfAdjoint_iff'.mp hA.1
    have hBa : B.adjoint = B := isSelfAdjoint_iff'.mp hB.1
    rw [isSelfAdjoint_iff', map_add, map_smul, map_smul, hAa, hBa]
  · simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha (by simpa using hA.2 v))
      (mul_nonneg hb (by simpa using hB.2 v))

end PositiveCone

section OperatorJensen

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic resolvent form `⟪u, (A + λ I)⁻¹ u⟫` extended by `0` outside `{A | A.IsPositive}`. -/
noncomputable def resolventQuadForm (u : H) (lam : ℝ) (A : H →L[ℝ] H) : ℝ := by
  classical
  exact if hA : A.IsPositive then
    if hlam : 0 < lam then
      ⟪u, (ContinuousLinearMap.posAddSmulEquiv A hA hlam).symm u⟫_ℝ
    else 0
  else 0

/-- Quadratic filter form `⟪u, A (A + λ I)⁻¹ u⟫` extended by `0` outside `{A | A.IsPositive}`. -/
noncomputable def filterQuadForm (u : H) (lam : ℝ) (A : H →L[ℝ] H) : ℝ := by
  classical
  exact if hA : A.IsPositive then
    if hlam : 0 < lam then
      ⟪u, (A.comp (ContinuousLinearMap.posAddSmulEquiv A hA hlam).symm.toContinuousLinearMap) u⟫_ℝ
    else 0
  else 0

theorem resolventQuadForm_of_isPositive (u : H) {lam : ℝ} (hlam : 0 < lam)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    resolventQuadForm u lam A = ⟪u, (ContinuousLinearMap.posAddSmulEquiv A hA hlam).symm u⟫_ℝ := by
  classical
  simp only [resolventQuadForm]
  split_ifs
  rfl

theorem filterQuadForm_of_isPositive (u : H) {lam : ℝ} (hlam : 0 < lam)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    filterQuadForm u lam A =
      ⟪u, (A.comp
        (ContinuousLinearMap.posAddSmulEquiv A hA hlam).symm.toContinuousLinearMap) u⟫_ℝ := by
  classical
  simp only [filterQuadForm]
  split_ifs
  rfl

theorem filterQuadForm_eq_sub_resolventQuadForm (u : H) {lam : ℝ} (hlam : 0 < lam)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    filterQuadForm u lam A = ‖u‖ ^ 2 - lam * resolventQuadForm u lam A := by
  rw [filterQuadForm_of_isPositive u hlam hA, resolventQuadForm_of_isPositive u hlam hA]
  set R := ContinuousLinearMap.posAddSmulEquiv A hA hlam
  set w := R.symm u
  have hu : R w = u := R.apply_symm_apply u
  have hAw : A w = u - lam • w := by
    have hpos : A w + lam • w = u := by
      simpa only [R, ContinuousLinearMap.posAddSmulEquiv_apply] using hu
    exact eq_sub_of_add_eq hpos
  change ⟪u, A w⟫_ℝ = ‖u‖ ^ 2 - lam * ⟪u, w⟫_ℝ
  rw [hAw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem filterQuadForm_nonneg (u : H) {lam : ℝ} (hlam : 0 < lam)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    0 ≤ filterQuadForm u lam A := by
  rw [filterQuadForm_of_isPositive u hlam hA]
  have hpos := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm A hA hlam
  simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_right u

theorem filterQuadForm_le_norm_sq (u : H) {lam : ℝ} (hlam : 0 < lam)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    filterQuadForm u lam A ≤ ‖u‖ ^ 2 := by
  rw [filterQuadForm_eq_sub_resolventQuadForm u hlam hA,
    resolventQuadForm_of_isPositive u hlam hA]
  set R := ContinuousLinearMap.posAddSmulEquiv A hA hlam
  set w := R.symm u
  have hu : u = A w + lam • w := by
    simpa only [R, ContinuousLinearMap.posAddSmulEquiv_apply] using (R.apply_symm_apply u).symm
  have hAw_nn : 0 ≤ ⟪A w, w⟫_ℝ := by simpa only [RCLike.re_to_real] using hA.re_inner_nonneg_left w
  have huw : 0 ≤ ⟪u, w⟫_ℝ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_nonneg hAw_nn (mul_nonneg hlam.le (sq_nonneg _))
  nlinarith

theorem continuousOn_resolventQuadForm (u : H) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (resolventQuadForm u lam) {A : H →L[ℝ] H | A.IsPositive} := by
  rw [Metric.continuousOn_iff]
  intro A₁ h₁ ε hε
  let L : ℝ := (lam⁻¹) ^ 2 * ‖u‖ ^ 2 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun A₂ h₂ hdist ↦ ?_⟩
  rw [Real.dist_eq, resolventQuadForm_of_isPositive u hlam h₁,
    resolventQuadForm_of_isPositive u hlam h₂]
  set B₁ := ContinuousLinearMap.posAddSmulEquiv A₁ h₁ hlam
  set B₂ := ContinuousLinearMap.posAddSmulEquiv A₂ h₂ hlam
  have hdiff : B₂.symm u - B₁.symm u =
      B₁.symm.toContinuousLinearMap ((A₁ - A₂) (B₂.symm u)) := by
    apply B₁.injective
    have h1 : B₁ (B₂.symm u - B₁.symm u) = B₁ (B₂.symm u) - u := by
      rw [map_sub, B₁.apply_symm_apply]
    have h2 : B₁ (B₂.symm u) - u = A₁ (B₂.symm u) - A₂ (B₂.symm u) := by
      have hu : A₂ (B₂.symm u) + lam • B₂.symm u = u := by
        simpa only [B₂, ContinuousLinearMap.posAddSmulEquiv_apply] using B₂.apply_symm_apply u
      have hb : B₁ (B₂.symm u) = A₁ (B₂.symm u) + lam • B₂.symm u :=
        ContinuousLinearMap.posAddSmulEquiv_apply A₁ h₁ hlam (B₂.symm u)
      calc B₁ (B₂.symm u) - u
          = (A₁ (B₂.symm u) + lam • B₂.symm u) - (A₂ (B₂.symm u) + lam • B₂.symm u) := by
            rw [hb, hu]
        _ = A₁ (B₂.symm u) - A₂ (B₂.symm u) := by abel
    have h3 : B₁ (B₁.symm.toContinuousLinearMap ((A₁ - A₂) (B₂.symm u))) =
        (A₁ - A₂) (B₂.symm u) := B₁.apply_symm_apply _
    rw [h1, h2, h3]
    rfl
  have hB₁ : ‖B₁.symm.toContinuousLinearMap‖ ≤ lam⁻¹ :=
    ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le A₁ h₁ hlam
  have hB₂ : ‖B₂.symm.toContinuousLinearMap‖ ≤ lam⁻¹ :=
    ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le A₂ h₂ hlam
  have hnorm_diff : ‖B₂.symm u - B₁.symm u‖ ≤ (lam⁻¹) ^ 2 * ‖u‖ * ‖A₁ - A₂‖ := by
    rw [hdiff]
    calc ‖B₁.symm.toContinuousLinearMap ((A₁ - A₂) (B₂.symm u))‖
        ≤ ‖B₁.symm.toContinuousLinearMap‖ * ‖(A₁ - A₂) (B₂.symm u)‖ :=
          B₁.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ lam⁻¹ * (‖A₁ - A₂‖ * ‖B₂.symm u‖) :=
          mul_le_mul hB₁ ((A₁ - A₂).le_opNorm _) (norm_nonneg _) (inv_nonneg.mpr hlam.le)
      _ ≤ lam⁻¹ * (‖A₁ - A₂‖ * (lam⁻¹ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (B₂.symm.toContinuousLinearMap.le_opNorm u |>.trans
                (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg u)))
              (norm_nonneg _))
            (inv_nonneg.mpr hlam.le)
      _ = (lam⁻¹) ^ 2 * ‖u‖ * ‖A₁ - A₂‖ := by ring
  rw [dist_eq_norm, norm_sub_rev] at hdist
  calc |⟪u, B₂.symm u⟫_ℝ - ⟪u, B₁.symm u⟫_ℝ|
      = |⟪u, B₂.symm u - B₁.symm u⟫_ℝ| := by rw [← inner_sub_right]
    _ ≤ ‖u‖ * ‖B₂.symm u - B₁.symm u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ((lam⁻¹) ^ 2 * ‖u‖ * ‖A₁ - A₂‖) :=
        mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg u)
    _ = ((lam⁻¹) ^ 2 * ‖u‖ ^ 2) * ‖A₁ - A₂‖ := by ring
    _ ≤ L * ‖A₁ - A₂‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

theorem continuousOn_filterQuadForm (u : H) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (filterQuadForm u lam) {A : H →L[ℝ] H | A.IsPositive} := by
  have heq : Set.EqOn (filterQuadForm u lam)
      (fun A ↦ ‖u‖ ^ 2 - lam * resolventQuadForm u lam A) {A : H →L[ℝ] H | A.IsPositive} :=
    fun _ hA ↦ filterQuadForm_eq_sub_resolventQuadForm u hlam hA
  exact (continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_resolventQuadForm u hlam))).congr heq

theorem convexOn_resolventQuadForm (u : H) {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ {A : H →L[ℝ] H | A.IsPositive} (resolventQuadForm u lam) := by
  refine ⟨convex_isPositive H, fun A₁ h₁ A₂ h₂ a b ha hb hab ↦ ?_⟩
  have hA : (a • A₁ + b • A₂).IsPositive := convex_isPositive H h₁ h₂ ha hb hab
  rw [resolventQuadForm_of_isPositive u hlam hA, resolventQuadForm_of_isPositive u hlam h₁,
    resolventQuadForm_of_isPositive u hlam h₂]
  set B₁ := ContinuousLinearMap.posAddSmulEquiv A₁ h₁ hlam
  set B₂ := ContinuousLinearMap.posAddSmulEquiv A₂ h₂ hlam
  set B := ContinuousLinearMap.posAddSmulEquiv (a • A₁ + b • A₂) hA hlam
  set v₁ := B₁.symm u
  set v₂ := B₂.symm u
  set w := B.symm u
  have hv₁ : B₁ v₁ = u := B₁.apply_symm_apply u
  have hv₂ : B₂ v₂ = u := B₂.apply_symm_apply u
  have hw : B w = u := B.apply_symm_apply u
  have hB_pos : ∀ {T : H →L[ℝ] H} (hT : T.IsPositive) (z : H),
      0 ≤ ⟪ContinuousLinearMap.posAddSmulEquiv T hT hlam z, z⟫_ℝ := fun {T} hT z ↦ by
    have hTz : 0 ≤ ⟪T z, z⟫_ℝ := by simpa only [RCLike.re_to_real] using hT.re_inner_nonneg_left z
    rw [ContinuousLinearMap.posAddSmulEquiv_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg hTz (mul_nonneg hlam.le (sq_nonneg _))
  have hB_sym : ∀ {T : H →L[ℝ] H} (hT : T.IsPositive) (x y : H),
      ⟪ContinuousLinearMap.posAddSmulEquiv T hT hlam x, y⟫_ℝ =
        ⟪x, ContinuousLinearMap.posAddSmulEquiv T hT hlam y⟫_ℝ := fun {T} hT x y ↦ by
    have hT_adj : T.adjoint = T := isSelfAdjoint_iff'.mp hT.isSelfAdjoint
    have hsym : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT_adj]
    rw [ContinuousLinearMap.posAddSmulEquiv_apply, ContinuousLinearMap.posAddSmulEquiv_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hsym]
  have hq₁ : ⟪B₁ (v₁ - w), v₁ - w⟫_ℝ = ⟪u, v₁⟫_ℝ - 2 * ⟪u, w⟫_ℝ + ⟪B₁ w, w⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hv₁, hB_sym h₁ w v₁, hv₁,
      real_inner_comm w u]
    ring
  have hq₂ : ⟪B₂ (v₂ - w), v₂ - w⟫_ℝ = ⟪u, v₂⟫_ℝ - 2 * ⟪u, w⟫_ℝ + ⟪B₂ w, w⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hv₂, hB_sym h₂ w v₂, hv₂,
      real_inner_comm w u]
    ring
  have hconv_B : a * ⟪B₁ w, w⟫_ℝ + b * ⟪B₂ w, w⟫_ℝ = ⟪u, w⟫_ℝ := by
    have hBw : a • B₁ w + b • B₂ w = B w := by
      simp only [B₁, B₂, B, ContinuousLinearMap.posAddSmulEquiv_apply, add_apply, smul_apply]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    calc a * ⟪B₁ w, w⟫_ℝ + b * ⟪B₂ w, w⟫_ℝ
        = ⟪a • B₁ w + b • B₂ w, w⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = ⟪B w, w⟫_ℝ := by rw [hBw]
      _ = ⟪u, w⟫_ℝ := by rw [hw]
  have hcomb : 0 ≤ a * ⟪B₁ (v₁ - w), v₁ - w⟫_ℝ + b * ⟪B₂ (v₂ - w), v₂ - w⟫_ℝ :=
    add_nonneg (mul_nonneg ha (hB_pos h₁ _)) (mul_nonneg hb (hB_pos h₂ _))
  rw [hq₁, hq₂] at hcomb
  have h2uw : a * ⟪u, w⟫_ℝ + b * ⟪u, w⟫_ℝ = ⟪u, w⟫_ℝ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

theorem concaveOn_filterQuadForm (u : H) {lam : ℝ} (hlam : 0 < lam) :
    ConcaveOn ℝ {A : H →L[ℝ] H | A.IsPositive} (filterQuadForm u lam) := by
  refine ⟨convex_isPositive H, fun A₁ h₁ A₂ h₂ a b ha hb hab ↦ ?_⟩
  have hA : (a • A₁ + b • A₂).IsPositive := convex_isPositive H h₁ h₂ ha hb hab
  rw [filterQuadForm_eq_sub_resolventQuadForm u hlam hA,
    filterQuadForm_eq_sub_resolventQuadForm u hlam h₁,
    filterQuadForm_eq_sub_resolventQuadForm u hlam h₂]
  have hconv := (convexOn_resolventQuadForm u hlam).2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hnorm : a * ‖u‖ ^ 2 + b * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  nlinarith

theorem isPositive_integral_of_ae_isPositive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T_hat : Ω → H →L[ℝ] H} (hT_int : Integrable T_hat P)
    (hT_pos : ∀ᵐ ω ∂P, (T_hat ω).IsPositive) :
    (∫ ω, T_hat ω ∂P).IsPositive :=
  (convex_isPositive H).integral_mem (isClosed_isPositive H) hT_pos hT_int

theorem aestronglyMeasurable_filterQuadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : H) {lam : ℝ} (hlam : 0 < lam) {T_hat : Ω → H →L[ℝ] H}
    (hT_int : Integrable T_hat P) :
    AEStronglyMeasurable (fun ω ↦ filterQuadForm u lam (T_hat ω)) P := by
  classical
  borelize (H →L[ℝ] H)
  obtain ⟨T₀, hT₀_sm, hT₀_ae⟩ := hT_int.aestronglyMeasurable
  let S : Set (H →L[ℝ] H) := {A : H →L[ℝ] H | A.IsPositive}
  have hg_eq : filterQuadForm u lam = S.piecewise (filterQuadForm u lam) 0 := by
    ext A
    by_cases hAS : A ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hAS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hAS, Pi.zero_apply]
      have hnot : ¬A.IsPositive := hAS
      simp only [filterQuadForm]
      exact dite_eq_right fun h ↦ False.elim (hnot h)
  have hg_meas : Measurable (filterQuadForm u lam) := by
    rw [hg_eq]
    exact (continuousOn_filterQuadForm u hlam).measurable_piecewise continuous_zero.continuousOn
      (isClosed_isPositive H).measurableSet
  exact (hg_meas.comp hT₀_sm.measurable).stronglyMeasurable.aestronglyMeasurable.congr
    (hT₀_ae.symm.fun_comp (filterQuadForm u lam))

theorem integrable_filterQuadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (u : H) {lam : ℝ} (hlam : 0 < lam)
    {T_hat : Ω → H →L[ℝ] H} (hT_int : Integrable T_hat P)
    (hT_pos : ∀ᵐ ω ∂P, (T_hat ω).IsPositive) :
    Integrable (fun ω ↦ filterQuadForm u lam (T_hat ω)) P := by
  refine Integrable.of_mem_Icc (0 : ℝ) (‖u‖ ^ 2)
    (aestronglyMeasurable_filterQuadForm u hlam hT_int).aemeasurable ?_
  filter_upwards [hT_pos] with ω hω
  exact ⟨filterQuadForm_nonneg u hlam hω, filterQuadForm_le_norm_sq u hlam hω⟩

/-- Operator Jensen inequality for `A ↦ ⟪u, A (A + λ I)⁻¹ u⟫` on positive operators in `H →L[ℝ] H`.
-/
theorem integral_filterQuadForm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (u : H) {lam : ℝ} (hlam : 0 < lam)
    {T_hat : Ω → H →L[ℝ] H} (hT_int : Integrable T_hat P)
    (hT_pos : ∀ᵐ ω ∂P, (T_hat ω).IsPositive) :
    ∫ ω, filterQuadForm u lam (T_hat ω) ∂P ≤ filterQuadForm u lam (∫ ω, T_hat ω ∂P) :=
  (concaveOn_filterQuadForm u hlam).le_map_integral (continuousOn_filterQuadForm u hlam)
    (isClosed_isPositive H) hT_pos hT_int (integrable_filterQuadForm u hlam hT_int hT_pos)

end OperatorJensen

end Papers.arxiv_2605_11806
