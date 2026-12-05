module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2608_26051.Defs

/-!
# Algorithms and Alternative Formulations for Controlling Disappointment

Formalization of the two-level cutting plane algorithm (§6.1.2) and the globalized robust
optimization and constrained nominal curve formulations (§6.2) from Bradley Sturt,
*The Value of Human Expertise* (`arXiv:2608.26051`).

## Main declarations

* **Two-level cutting plane method (§6.1.2)**:
  * `Papers.arxiv_2608_26051.cuttingPlaneStep0_exists`
  * `Papers.arxiv_2608_26051.cuttingPlaneStep1_exists`
  * `Papers.arxiv_2608_26051.cuttingPlaneStep2a_exists`
  * `Papers.arxiv_2608_26051.cuttingPlaneStep2b_exists`
  * `Papers.arxiv_2608_26051.cuttingPlaneStep2c_cut_of_gt`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep2c_cert_of_le`
  * `Papers.arxiv_2608_26051.cuttingPlaneStep3_cut_of_lt`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep3_optimal_of_le`
  * `Papers.arxiv_2608_26051.cuttingPlane_inner_terminates_of_finite`
* **Globalized robust optimization (§6.2)**:
  * `Papers.arxiv_2608_26051.augPenaltyObj`, `Papers.arxiv_2608_26051.augPenaltyObj_def`
  * `Papers.arxiv_2608_26051.augRobustVal`, `Papers.arxiv_2608_26051.augRobustVal_def`
  * `Papers.arxiv_2608_26051.augPenaltyObj_bddBelow`,
    `Papers.arxiv_2608_26051.augPenaltyObj_bddAbove`,
    `Papers.arxiv_2608_26051.upperSemicontinuousOn_augPenaltyObj`,
    `Papers.arxiv_2608_26051.lowerSemicontinuousOn_augPenaltyObj`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_augRobustVal`,
    `Papers.arxiv_2608_26051.IsMaxOn.augRobustVal_eq`,
    `Papers.arxiv_2608_26051.exists_augRobustVal_eq`
  * `Papers.arxiv_2608_26051.augRobustVal_mono`,
    `Papers.arxiv_2608_26051.augRobustVal_zero`,
    `Papers.arxiv_2608_26051.augRobustVal_le_reducedRobustVal`,
    `Papers.arxiv_2608_26051.tendsto_augRobustVal_atTop`
  * `Papers.arxiv_2608_26051.prop_globalized_interpretation`
  * `Papers.arxiv_2608_26051.convexOn_nominalOpt`,
    `Papers.arxiv_2608_26051.convexOn_augPenaltyObj`
* **Constrained reduced robust optimization (§6.2)**:
  * `Papers.arxiv_2608_26051.constrainedPolicies`,
    `Papers.arxiv_2608_26051.constrainedPolicies_def`,
    `Papers.arxiv_2608_26051.mem_constrainedPolicies_iff`,
    `Papers.arxiv_2608_26051.constrainedPolicies_subset`
  * `Papers.arxiv_2608_26051.isCompact_constrainedPolicies`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_constrainedPolicies`
* **Concrete witness**:
  * `Papers.arxiv_2608_26051.disappointment_example1_witness`

## Source correspondence

* `sections/controlling_disappointment.tex`:
  * `\label{sec:algorithm:cutting}`, `\label{alg:cutting}`:
    `Papers.arxiv_2608_26051.cuttingPlaneStep0_exists`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep1_exists`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep2a_exists`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep2b_exists`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep2c_cut_of_gt`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep2c_cert_of_le`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep3_cut_of_lt`,
    `Papers.arxiv_2608_26051.cuttingPlaneStep3_optimal_of_le`,
    `Papers.arxiv_2608_26051.cuttingPlane_inner_terminates_of_finite`.
  * `\label{appx:disappointment}`, `\label{prob:robust_augmented}`:
    `Papers.arxiv_2608_26051.augPenaltyObj`, `Papers.arxiv_2608_26051.augRobustVal`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_augRobustVal`,
    `Papers.arxiv_2608_26051.augRobustVal_mono`,
    `Papers.arxiv_2608_26051.augRobustVal_zero`,
    `Papers.arxiv_2608_26051.augRobustVal_le_reducedRobustVal`,
    `Papers.arxiv_2608_26051.tendsto_augRobustVal_atTop`.
  * `\label{prop:globalized_interpretation}`:
    `Papers.arxiv_2608_26051.prop_globalized_interpretation`.
  * Unnumbered inner convexity proposition (§6.2):
    `Papers.arxiv_2608_26051.convexOn_augPenaltyObj`.
  * `\label{prob:ilikeless}`: `Papers.arxiv_2608_26051.constrainedPolicies`,
    `Papers.arxiv_2608_26051.isCompact_constrainedPolicies`,
    `Papers.arxiv_2608_26051.exists_isMaxOn_constrainedPolicies`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26051

/-! ### Two-Level Cutting Plane Method (§6.1.2) -/

section CuttingPlane

/-- Step 0 of the two-level cutting plane method: whenever `minmaxVal X U f ≤ η`, there exists
an initial parameter `θ₀ ∈ reducedUncertaintySet X U f η`, yielding a nonempty finite subset
`({θ₀} : Finset Θ)` contained in `reducedUncertaintySet X U f η`. -/
theorem cuttingPlaneStep0_exists
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hη : minmaxVal X U f ≤ η) :
    ∃ θ₀ ∈ reducedUncertaintySet X U f η,
      ({θ₀} : Finset Θ).Nonempty ∧ (({θ₀} : Finset Θ) : Set Θ) ⊆ reducedUncertaintySet X U f η := by
  obtain ⟨θ₀, hθ₀⟩ :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η).mpr hη
  refine ⟨θ₀, hθ₀, Finset.singleton_nonempty θ₀, ?_⟩
  simpa using hθ₀

/-- Step 1 of the two-level cutting plane method: for any nonempty subset `Utilde` of
`reducedUncertaintySet X U f η`, the outer relaxed robust problem over `Utilde` attains its
optimum at some `xStar ∈ X` with optimal value `tStar = robustVal X Utilde f =
worstCaseVal Utilde f xStar`, which upper-bounds `reducedRobustVal X U f η`. -/
theorem cuttingPlaneStep1_exists
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U Utilde : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hUtilde_ne : Utilde.Nonempty) (hUtilde_sub : Utilde ⊆ reducedUncertaintySet X U f η) :
    ∃ xStar ∈ X, ∃ tStar : ℝ,
      tStar = robustVal X Utilde f ∧
      tStar = worstCaseVal Utilde f xStar ∧
      IsMaxOn (worstCaseVal Utilde f) X xStar ∧
      (∀ θ ∈ Utilde, tStar ≤ f xStar θ) ∧
      reducedRobustVal X U f η ≤ tStar := by
  have hUtilde_U : Utilde ⊆ U := hUtilde_sub.trans (reducedUncertaintySet_subset X U f η)
  have hf_bddB' : BddBelow (Set.image2 f X Utilde) :=
    hf_bddB.mono (Set.image2_subset Set.Subset.rfl hUtilde_U)
  have hf_usc' : ∀ θ ∈ Utilde, UpperSemicontinuousOn (fun x ↦ f x θ) X :=
    fun θ hθ ↦ hf_usc θ (hUtilde_U hθ)
  obtain ⟨xStar, hxStar, hmax⟩ := exists_isMaxOn_robustVal hX_ne hX_comp hf_bddB' hf_usc'
  refine ⟨xStar, hxStar, worstCaseVal Utilde f xStar, ?_, rfl, hmax, ?_, ?_⟩
  · exact (IsMaxOn.robustVal_eq hxStar hmax).symm
  · intro θ hθ
    exact worstCaseVal_le (bddBelow_image_of_bddBelow_image2 hf_bddB' hxStar) hθ
  · rw [reducedRobustVal_def]
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hcurve_le_wc : nominalCurveVal X U f x η ≤ worstCaseVal Utilde f x := by
      rw [nominalCurveVal_def, worstCaseVal_def]
      exact csInf_le_csInf (bddBelow_nominalCurveVal_image hf_bddB hx η)
        (hUtilde_ne.image _) (Set.image_mono hUtilde_sub)
    exact hcurve_le_wc.trans (hmax hx)

/-- Step 2a of the two-level cutting plane method: for any subset `Xtilde ⊆ X` and `xStar ∈ X`,
the relaxed reduced uncertainty set `reducedUncertaintySet Xtilde U f η` is nonempty, compact,
contains `reducedUncertaintySet X U f η`, and `f xStar` attains its minimum on it at some
`θStar`. -/
theorem cuttingPlaneStep2a_exists
    {E Θ : Type*} [TopologicalSpace Θ] {X Xtilde : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {xStar : E}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hη : minmaxVal X U f ≤ η)
    (hXtilde_sub : Xtilde ⊆ X) (hxStar : xStar ∈ X) :
    (reducedUncertaintySet Xtilde U f η).Nonempty ∧
      IsCompact (reducedUncertaintySet Xtilde U f η) ∧
      reducedUncertaintySet X U f η ⊆ reducedUncertaintySet Xtilde U f η ∧
      ∃ θStar ∈ reducedUncertaintySet Xtilde U f η,
        IsMinOn (f xStar) (reducedUncertaintySet Xtilde U f η) θStar := by
  have hsub : reducedUncertaintySet X U f η ⊆ reducedUncertaintySet Xtilde U f η := by
    intro θ hθ
    rw [mem_reducedUncertaintySet_iff] at hθ ⊢
    exact ⟨hθ.1, fun x hx ↦ hθ.2 x (hXtilde_sub hx)⟩
  have hUη_ne : (reducedUncertaintySet X U f η).Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η).mpr hη
  have hUtilde_ne : (reducedUncertaintySet Xtilde U f η).Nonempty := hUη_ne.mono hsub
  have hf_lsc' : ∀ x ∈ Xtilde, LowerSemicontinuousOn (fun θ ↦ f x θ) U :=
    fun x hx ↦ hf_lsc x (hXtilde_sub hx)
  have hUtilde_comp : IsCompact (reducedUncertaintySet Xtilde U f η) :=
    isCompact_reducedUncertaintySet hU_comp hf_lsc' η
  have hmin_ex : ∃ θStar ∈ reducedUncertaintySet Xtilde U f η,
      IsMinOn (f xStar) (reducedUncertaintySet Xtilde U f η) θStar :=
    ((hf_lsc xStar hxStar).mono (reducedUncertaintySet_subset Xtilde U f η)).exists_isMinOn
      hUtilde_ne hUtilde_comp
  exact ⟨hUtilde_ne, hUtilde_comp, hsub, hmin_ex⟩

/-- Step 2b of the two-level cutting plane method: for any `θStar ∈ U`, the nominal problem at
`θStar` attains its maximum at some `xHat ∈ X` with `nominalOpt X f θStar = f xHat θStar`. -/
theorem cuttingPlaneStep2b_exists
    {E Θ : Type*} [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    {θStar : Θ} (hθStar : θStar ∈ U) :
    ∃ xHat ∈ X, IsMaxOn (fun x ↦ f x θStar) X xHat ∧ nominalOpt X f θStar = f xHat θStar := by
  obtain ⟨xHat, hxHat, hmax⟩ := exists_isMaxOn_nominalOpt hX_ne hX_comp hf_usc hθStar
  exact ⟨xHat, hxHat, hmax, IsMaxOn.nominalOpt_eq hxHat hmax⟩

/-- Step 2c (cut generation) of the two-level cutting plane method: if `η < f xHat θStar` for
some `xHat ∈ X` and `θStar ∈ reducedUncertaintySet Xtilde U f η`, then `xHat ∉ Xtilde` and
`θStar ∉ reducedUncertaintySet X U f η`. -/
theorem cuttingPlaneStep2c_cut_of_gt
    {E Θ : Type*} {X Xtilde : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {xHat : E} {θStar : Θ}
    (hxHat : xHat ∈ X) (hθStar : θStar ∈ reducedUncertaintySet Xtilde U f η)
    (hgt : η < f xHat θStar) :
    xHat ∉ Xtilde ∧ θStar ∉ reducedUncertaintySet X U f η := by
  rw [mem_reducedUncertaintySet_iff] at hθStar
  refine ⟨fun hxHat_tilde ↦ ?_, fun hθStar_X ↦ ?_⟩
  · exact not_le_of_gt hgt (hθStar.2 xHat hxHat_tilde)
  · rw [mem_reducedUncertaintySet_iff] at hθStar_X
    exact not_le_of_gt hgt (hθStar_X.2 xHat hxHat)

/-- Step 2c (feasibility certificate) of the two-level cutting plane method: if
`f xHat θStar ≤ η` where `xHat` maximizes `f · θStar` on `X`, then
`θStar ∈ reducedUncertaintySet X U f η`, `θStar` minimizes `f xStar` on
`reducedUncertaintySet X U f η`, and `nominalCurveVal X U f xStar η = f xStar θStar`. -/
theorem cuttingPlaneStep2c_cert_of_le
    {E Θ : Type*} {X Xtilde : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {xStar xHat : E} {θStar : Θ}
    (hXtilde_sub : Xtilde ⊆ X)
    (hθStar_mem : θStar ∈ reducedUncertaintySet Xtilde U f η)
    (hθStar_min : IsMinOn (f xStar) (reducedUncertaintySet Xtilde U f η) θStar)
    (hxHat_max : IsMaxOn (fun x ↦ f x θStar) X xHat)
    (hle : f xHat θStar ≤ η) :
    θStar ∈ reducedUncertaintySet X U f η ∧
      IsMinOn (f xStar) (reducedUncertaintySet X U f η) θStar ∧
      nominalCurveVal X U f xStar η = f xStar θStar := by
  have hθStar_X : θStar ∈ reducedUncertaintySet X U f η := by
    rw [mem_reducedUncertaintySet_iff]
    refine ⟨(reducedUncertaintySet_subset Xtilde U f η) hθStar_mem, fun x hx ↦ ?_⟩
    exact (hxHat_max hx).trans hle
  have hmin_X : IsMinOn (f xStar) (reducedUncertaintySet X U f η) θStar := by
    intro θ hθ
    rw [mem_reducedUncertaintySet_iff] at hθ
    refine hθStar_min ?_
    rw [mem_reducedUncertaintySet_iff]
    exact ⟨hθ.1, fun x hx ↦ hθ.2 x (hXtilde_sub hx)⟩
  exact ⟨hθStar_X, hmin_X, IsMinOn.nominalCurveVal_eq hθStar_X hmin_X⟩

/-- Step 3 (outer cut generation) of the two-level cutting plane method: if `f xStar θStar < tStar`
where `tStar ≤ f xStar θ` for all `θ ∈ Utilde`, then `θStar ∉ Utilde`. -/
theorem cuttingPlaneStep3_cut_of_lt
    {E Θ : Type*} {Utilde : Set Θ} {f : E → Θ → ℝ} {xStar : E} {tStar : ℝ} {θStar : Θ}
    (htStar_le : ∀ θ ∈ Utilde, tStar ≤ f xStar θ) (hlt : f xStar θStar < tStar) :
    θStar ∉ Utilde :=
  fun hθ ↦ not_le_of_gt hlt (htStar_le θStar hθ)

/-- Step 3 (optimality termination) of the two-level cutting plane method: given a nonempty
`Utilde ⊆ reducedUncertaintySet X U f η` and a Step 1 optimal solution `(xStar, tStar)` with
`IsMaxOn (worstCaseVal Utilde f) X xStar` and `tStar = worstCaseVal Utilde f xStar`, if
`tStar ≤ f xStar θStar` where `θStar` minimizes `f xStar` on `reducedUncertaintySet X U f η`,
then `xStar` maximizes `nominalCurveVal X U f · η` on `X` and
`tStar = f xStar θStar = reducedRobustVal X U f η`. -/
theorem cuttingPlaneStep3_optimal_of_le
    {E Θ : Type*} {X : Set E} {U Utilde : Set Θ} {f : E → Θ → ℝ}
    {η tStar : ℝ} {xStar : E} {θStar : Θ}
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hxStar : xStar ∈ X)
    (hUtilde_ne : Utilde.Nonempty)
    (hUtilde_sub : Utilde ⊆ reducedUncertaintySet X U f η)
    (hxStar_max : IsMaxOn (worstCaseVal Utilde f) X xStar)
    (htStar_eq : tStar = worstCaseVal Utilde f xStar)
    (hθStar_mem : θStar ∈ reducedUncertaintySet X U f η)
    (hθStar_min : IsMinOn (f xStar) (reducedUncertaintySet X U f η) θStar)
    (hle : tStar ≤ f xStar θStar) :
    IsMaxOn (fun x ↦ nominalCurveVal X U f x η) X xStar ∧
      tStar = f xStar θStar ∧
      f xStar θStar = reducedRobustVal X U f η := by
  have hred_le : reducedRobustVal X U f η ≤ tStar := by
    rw [reducedRobustVal_def, htStar_eq]
    refine csSup_le ⟨_, xStar, hxStar, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hcurve_le_wc : nominalCurveVal X U f x η ≤ worstCaseVal Utilde f x := by
      rw [nominalCurveVal_def, worstCaseVal_def]
      exact csInf_le_csInf (bddBelow_nominalCurveVal_image hf_bddB hx η)
        (hUtilde_ne.image _) (Set.image_mono hUtilde_sub)
    exact hcurve_le_wc.trans (hxStar_max hx)
  have hcurve_eq : nominalCurveVal X U f xStar η = f xStar θStar :=
    IsMinOn.nominalCurveVal_eq hθStar_mem hθStar_min
  have hbddA_curve : BddAbove ((fun x ↦ nominalCurveVal X U f x η) '' X) :=
    bddAbove_nominalCurveVal_image ⟨θStar, hθStar_mem⟩ hf_bddB hf_bddA
  have hmax : IsMaxOn (fun x ↦ nominalCurveVal X U f x η) X xStar := by
    intro x hx
    calc
      nominalCurveVal X U f x η ≤ reducedRobustVal X U f η := le_reducedRobustVal hbddA_curve hx
      _ ≤ tStar := hred_le
      _ ≤ f xStar θStar := hle
      _ = nominalCurveVal X U f xStar η := hcurve_eq.symm
  have hred_eq : reducedRobustVal X U f η = nominalCurveVal X U f xStar η :=
    IsMaxOn.reducedRobustVal_eq hxStar hmax
  refine ⟨hmax, ?_, ?_⟩
  · linarith
  · linarith

/-- Finite termination of the inner cutting plane loop (Step 2): when `X` is finite, starting from
any `Xtilde : Finset E` contained in `X`, induction on `X.toFinset.card - Xtilde.card` yields a
finite extension `Xtilde'` inside `X` and a parameter `θStar ∈ reducedUncertaintySet X U f η`
minimizing `f xStar` on `reducedUncertaintySet (Xtilde' : Set E) U f η` (and hence also on
`reducedUncertaintySet X U f η`). -/
theorem cuttingPlane_inner_terminates_of_finite
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {η : ℝ} {xStar : E}
    (hX_ne : X.Nonempty) (hX_fin : X.Finite)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hη : minmaxVal X U f ≤ η) (hxStar : xStar ∈ X)
    (Xtilde : Finset E) (hXtilde_sub : (Xtilde : Set E) ⊆ X) :
    ∃ Xtilde' : Finset E, Xtilde ⊆ Xtilde' ∧ (Xtilde' : Set E) ⊆ X ∧
      ∃ θStar ∈ reducedUncertaintySet X U f η,
        IsMinOn (f xStar) (reducedUncertaintySet (Xtilde' : Set E) U f η) θStar ∧
        IsMinOn (f xStar) (reducedUncertaintySet X U f η) θStar := by
  classical
  have h_ind : ∀ n : ℕ, ∀ Xtilde : Finset E, (Xtilde : Set E) ⊆ X →
      hX_fin.toFinset.card - Xtilde.card = n →
      ∃ Xtilde' : Finset E, Xtilde ⊆ Xtilde' ∧ (Xtilde' : Set E) ⊆ X ∧
        ∃ θStar ∈ reducedUncertaintySet X U f η,
          IsMinOn (f xStar) (reducedUncertaintySet (Xtilde' : Set E) U f η) θStar ∧
          IsMinOn (f xStar) (reducedUncertaintySet X U f η) θStar := by
    intro n
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    · intro Xtilde hXtilde_sub hcard
      obtain ⟨_, _, _, θStar, hθStar_mem, hθStar_min⟩ :=
        cuttingPlaneStep2a_exists hX_ne hU_ne hU_comp hf_bddA hf_lsc hη hXtilde_sub hxStar
      have hX_fin_ne : hX_fin.toFinset.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hX_ne
        exact ⟨x₀, hX_fin.mem_toFinset.mpr hx₀⟩
      obtain ⟨xHat, hxHat_fs, hxHat_max_fs⟩ :=
        hX_fin.toFinset.exists_max_image (fun x ↦ f x θStar) hX_fin_ne
      have hxHat : xHat ∈ X := hX_fin.mem_toFinset.mp hxHat_fs
      have hxHat_max : IsMaxOn (fun x ↦ f x θStar) X xHat :=
        fun x hx ↦ hxHat_max_fs x (hX_fin.mem_toFinset.mpr hx)
      rcases le_or_gt (f xHat θStar) η with hle | hgt
      · obtain ⟨hθStar_X, hmin_X, _⟩ :=
          cuttingPlaneStep2c_cert_of_le hXtilde_sub hθStar_mem hθStar_min hxHat_max hle
        exact ⟨Xtilde, Finset.Subset.rfl, hXtilde_sub, θStar, hθStar_X, hθStar_min, hmin_X⟩
      · obtain ⟨hxHat_not_tilde, _⟩ := cuttingPlaneStep2c_cut_of_gt hxHat hθStar_mem hgt
        have hXtilde₁_sub : ((insert xHat Xtilde : Finset E) : Set E) ⊆ X := by
          intro x hx
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx_old
          · exact hxHat
          · exact hXtilde_sub hx_old
        have hsub_fs : insert xHat Xtilde ⊆ hX_fin.toFinset :=
          fun x hx ↦ hX_fin.mem_toFinset.mpr (hXtilde₁_sub hx)
        have hcard_le : (insert xHat Xtilde).card ≤ hX_fin.toFinset.card :=
          Finset.card_le_card hsub_fs
        have hcard_ins : (insert xHat Xtilde).card = Xtilde.card + 1 :=
          Finset.card_insert_of_notMem hxHat_not_tilde
        have hlt_n : hX_fin.toFinset.card - (insert xHat Xtilde).card < n := by
          omega
        obtain ⟨Xtilde', hsub', hX', θStar', hθStar', hmin_tilde', hmin_X'⟩ :=
          ih _ hlt_n (insert xHat Xtilde) hXtilde₁_sub rfl
        exact ⟨Xtilde', (Finset.subset_insert xHat Xtilde).trans hsub', hX',
          θStar', hθStar', hmin_tilde', hmin_X'⟩
  exact h_ind (hX_fin.toFinset.card - Xtilde.card) Xtilde hXtilde_sub rfl

end CuttingPlane

/-! ### Globalized Robust Optimization (§6.2) -/

section GlobalizedRobust

variable {E Θ : Type*}

/-- Augmented penalty objective for globalized robust optimization:
`f(x, θ) + λ * max(sup_{y ∈ X} f(y, θ) - η, 0)`. -/
noncomputable def augPenaltyObj (X : Set E) (f : E → Θ → ℝ) (η lam : ℝ) (x : E) (θ : Θ) : ℝ :=
  f x θ + lam * max (nominalOpt X f θ - η) 0

/-- Optimal value of the globalized robust optimization problem at threshold `η` and penalty
parameter `λ`: `sup_{x ∈ X} inf_{θ ∈ U} (f(x, θ) + λ * max(sup_{y ∈ X} f(y, θ) - η, 0))`. -/
noncomputable def augRobustVal (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η lam : ℝ) : ℝ :=
  robustVal X U (augPenaltyObj X f η lam)

theorem augPenaltyObj_def (X : Set E) (f : E → Θ → ℝ) (η lam : ℝ) (x : E) (θ : Θ) :
    augPenaltyObj X f η lam x θ = f x θ + lam * max (nominalOpt X f θ - η) 0 := by
  rfl

theorem augRobustVal_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η lam : ℝ) :
    augRobustVal X U f η lam = robustVal X U (augPenaltyObj X f η lam) := by
  rfl

/-- Lower boundedness of `augPenaltyObj` on `X × U` when `f` is bounded below on `X × U` and
`0 ≤ lam`. -/
theorem augPenaltyObj_bddBelow {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hf_bddB : BddBelow (Set.image2 f X U)) (hlam : 0 ≤ lam) :
    BddBelow (Set.image2 (augPenaltyObj X f η lam) X U) := by
  obtain ⟨m, hm⟩ := hf_bddB
  refine ⟨m, ?_⟩
  rintro _ ⟨x, hx, θ, hθ, rfl⟩
  rw [augPenaltyObj_def]
  exact (hm (Set.mem_image2_of_mem hx hθ)).trans
    (le_add_of_nonneg_right (mul_nonneg hlam (le_max_right _ _)))

/-- Upper boundedness of `augPenaltyObj` on `X × U` when `f` is bounded above on `X × U` and
`0 ≤ lam`. -/
theorem augPenaltyObj_bddAbove {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hf_bddA : BddAbove (Set.image2 f X U)) (hlam : 0 ≤ lam) :
    BddAbove (Set.image2 (augPenaltyObj X f η lam) X U) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp [Set.image2_empty_left]
  · obtain ⟨M, hM⟩ := hf_bddA
    refine ⟨M + lam * max (M - η) 0, ?_⟩
    rintro _ ⟨x, hx, θ, hθ, rfl⟩
    rw [augPenaltyObj_def]
    have hfx : f x θ ≤ M := hM (Set.mem_image2_of_mem hx hθ)
    have hnom : nominalOpt X f θ ≤ M := by
      refine (nominalOpt_le_iff hX_ne
        (bddAbove_image_of_bddAbove_image2 ⟨M, hM⟩ hθ)).mpr ?_
      exact fun y hy ↦ hM (Set.mem_image2_of_mem hy hθ)
    have hpen : lam * max (nominalOpt X f θ - η) 0 ≤ lam * max (M - η) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hnom η)) hlam
    exact add_le_add hfx hpen

/-- Upper semicontinuity of `x ↦ augPenaltyObj X f η lam x θ` on `X` for each `θ ∈ U`. -/
theorem upperSemicontinuousOn_augPenaltyObj
    [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    {θ : Θ} (hθ : θ ∈ U) :
    UpperSemicontinuousOn (fun x ↦ augPenaltyObj X f η lam x θ) X := by
  simpa only [augPenaltyObj_def] using (hf_usc θ hθ).add upperSemicontinuousOn_const

/-- Lower semicontinuity of `θ ↦ augPenaltyObj X f η lam x θ` on `U` for each `x ∈ X` when
`0 ≤ lam` and `f` is bounded above on `X × U`. -/
theorem lowerSemicontinuousOn_augPenaltyObj
    [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hlam : 0 ≤ lam) {x : E} (hx : x ∈ X) :
    LowerSemicontinuousOn (fun θ ↦ augPenaltyObj X f η lam x θ) U := by
  have hnom : LowerSemicontinuousOn (nominalOpt X f) U :=
    lowerSemicontinuousOn_nominalOpt hf_bddA hf_lsc
  have hsub : LowerSemicontinuousOn (fun θ ↦ nominalOpt X f θ - η) U := by
    simpa only [sub_eq_add_neg] using hnom.add lowerSemicontinuousOn_const
  have hmax : LowerSemicontinuousOn (fun θ ↦ max (nominalOpt X f θ - η) 0) U :=
    hsub.sup lowerSemicontinuousOn_const
  have hmul : LowerSemicontinuousOn (fun θ ↦ lam * max (nominalOpt X f θ - η) 0) U :=
    (continuous_const_mul lam).comp_lowerSemicontinuousOn hmax (monotone_mul_left_of_nonneg hlam)
  simpa only [augPenaltyObj_def] using (hf_lsc x hx).add hmul

/-- Attainment of the outer maximum in the globalized robust optimization problem. -/
theorem exists_isMaxOn_augRobustVal
    [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hlam : 0 ≤ lam) :
    ∃ x ∈ X, IsMaxOn (worstCaseVal U (augPenaltyObj X f η lam)) X x :=
  exists_isMaxOn_robustVal hX_ne hX_comp (augPenaltyObj_bddBelow hf_bddB hlam)
    fun _ hθ ↦ upperSemicontinuousOn_augPenaltyObj hf_usc hθ

theorem IsMaxOn.augRobustVal_eq {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ} {x : E}
    (hx : x ∈ X) (hmax : IsMaxOn (worstCaseVal U (augPenaltyObj X f η lam)) X x) :
    augRobustVal X U f η lam = worstCaseVal U (augPenaltyObj X f η lam) x := by
  rw [augRobustVal_def]
  exact IsMaxOn.robustVal_eq hx hmax

/-- Value-equality form of attainment for the globalized robust optimization problem. -/
theorem exists_augRobustVal_eq
    [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hlam : 0 ≤ lam) :
    ∃ x ∈ X, augRobustVal X U f η lam = worstCaseVal U (augPenaltyObj X f η lam) x := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_augRobustVal hX_ne hX_comp hf_bddB hf_usc hlam
  exact ⟨x, hx, IsMaxOn.augRobustVal_eq hx hmax⟩

/-- Monotonicity of `augRobustVal` in `λ` for `0 ≤ λ₁ ≤ λ₂`. -/
theorem augRobustVal_mono {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam₁ lam₂ : ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂) :
    augRobustVal X U f η lam₁ ≤ augRobustVal X U f η lam₂ := by
  have hbddB₁ : BddBelow (Set.image2 (augPenaltyObj X f η lam₁) X U) :=
    augPenaltyObj_bddBelow hf_bddB hlam₁
  have hlam₂ : 0 ≤ lam₂ := hlam₁.trans hlam
  have hbddB₂ : BddBelow (Set.image2 (augPenaltyObj X f η lam₂) X U) :=
    augPenaltyObj_bddBelow hf_bddB hlam₂
  have hbddA₂ : BddAbove (Set.image2 (augPenaltyObj X f η lam₂) X U) :=
    augPenaltyObj_bddAbove hf_bddA hlam₂
  have hbddA_wc : BddAbove ((fun x ↦ worstCaseVal U (augPenaltyObj X f η lam₂) x) '' X) :=
    bddAbove_worstCaseVal_image hU_ne hbddB₂ hbddA₂
  rw [augRobustVal_def, augRobustVal_def, robustVal_le_iff hX_ne
    (bddAbove_worstCaseVal_image hU_ne hbddB₁ (augPenaltyObj_bddAbove hf_bddA hlam₁))]
  intro x hx
  have hwc_le : worstCaseVal U (augPenaltyObj X f η lam₁) x ≤
      worstCaseVal U (augPenaltyObj X f η lam₂) x := by
    rw [le_worstCaseVal_iff hU_ne (bddBelow_image_of_bddBelow_image2 hbddB₂ hx)]
    intro θ hθ
    have hpt : augPenaltyObj X f η lam₁ x θ ≤ augPenaltyObj X f η lam₂ x θ := by
      rw [augPenaltyObj_def, augPenaltyObj_def]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hlam (le_max_right _ _)) _
    exact (worstCaseVal_le (bddBelow_image_of_bddBelow_image2 hbddB₁ hx) hθ).trans hpt
  exact hwc_le.trans (le_robustVal hbddA_wc hx)

/-- At `λ = 0`, the globalized robust optimization value equals the traditional robust
optimization value. -/
theorem augRobustVal_zero (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (η : ℝ) :
    augRobustVal X U f η 0 = robustVal X U f := by
  have hfun : augPenaltyObj X f η 0 = f := by
    ext x θ
    simp [augPenaltyObj_def]
  rw [augRobustVal_def, hfun]

/-- Upper bound by the reduced robust value: for `0 ≤ lam` and `minmaxVal X U f ≤ η`,
`augRobustVal X U f η lam ≤ reducedRobustVal X U f η`. -/
theorem augRobustVal_le_reducedRobustVal
    [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hη : minmaxVal X U f ≤ η) (hlam : 0 ≤ lam) :
    augRobustVal X U f η lam ≤ reducedRobustVal X U f η := by
  have hUη_ne : (reducedUncertaintySet X U f η).Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η).mpr hη
  have hbddB' : BddBelow (Set.image2 (augPenaltyObj X f η lam) X U) :=
    augPenaltyObj_bddBelow hf_bddB hlam
  have hbddA' : BddAbove (Set.image2 (augPenaltyObj X f η lam) X U) :=
    augPenaltyObj_bddAbove hf_bddA hlam
  have hbddA_wc : BddAbove ((fun x ↦ worstCaseVal U (augPenaltyObj X f η lam) x) '' X) :=
    bddAbove_worstCaseVal_image hU_ne hbddB' hbddA'
  have hbddA_curve : BddAbove ((fun x ↦ nominalCurveVal X U f x η) '' X) :=
    bddAbove_nominalCurveVal_image hUη_ne hf_bddB hf_bddA
  rw [augRobustVal_def, robustVal_le_iff hX_ne hbddA_wc]
  intro x hx
  have hwc_le : worstCaseVal U (augPenaltyObj X f η lam) x ≤ nominalCurveVal X U f x η := by
    rw [le_nominalCurveVal_iff hUη_ne (bddBelow_nominalCurveVal_image hf_bddB hx η)]
    intro θ hθ
    have hθ_U : θ ∈ U := (reducedUncertaintySet_subset X U f η) hθ
    have hnom_le : nominalOpt X f θ ≤ η :=
      (mem_reducedUncertaintySet_iff_nominalOpt_le hX_ne
        (bddAbove_image_of_bddAbove_image2 hf_bddA hθ_U)).mp hθ |>.2
    have hobj_eq : augPenaltyObj X f η lam x θ = f x θ := by
      rw [augPenaltyObj_def, max_eq_right (sub_nonpos.mpr hnom_le), mul_zero, add_zero]
    rw [← hobj_eq]
    exact worstCaseVal_le (bddBelow_image_of_bddBelow_image2 hbddB' hx) hθ_U
  exact hwc_le.trans (le_reducedRobustVal hbddA_curve hx)

/-- Convergence of the globalized robust optimization value to the reduced robust optimization
value as `λ → ∞` under compactness, nonemptiness, boundedness, semicontinuity, and
`minmaxVal X U f ≤ η`. -/
theorem tendsto_augRobustVal_atTop
    [TopologicalSpace E] [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η : ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hη : minmaxVal X U f ≤ η) :
    Filter.Tendsto (augRobustVal X U f η) Filter.atTop (nhds (reducedRobustVal X U f η)) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_reducedRobustVal_eq hX_ne hX_comp hf_bddB hf_usc η
  have ⟨m, hm⟩ := hf_bddB
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c : ℝ := reducedRobustVal X U f η - ε / 2
  set F : Set Θ := U ∩ (fun θ ↦ f x₀ θ) ⁻¹' Set.Iic c
  have hF_comp : IsCompact F :=
    (hf_lsc x₀ hx₀).isCompact_inter_preimage_Iic hU_comp c
  have hlow_bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ lam ≥ Λ, ∀ θ ∈ U,
      c ≤ augPenaltyObj X f η lam x₀ θ := by
    rcases F.eq_empty_or_nonempty with hF_empty | hF_ne
    · refine ⟨0, le_rfl, fun lam hlam θ hθ ↦ ?_⟩
      have hθ_notF : θ ∉ F := by
        rw [hF_empty]
        exact Set.notMem_empty θ
      have hlt : c < f x₀ θ := by
        by_contra! hle
        exact hθ_notF ⟨hθ, hle⟩
      rw [augPenaltyObj_def]
      exact hlt.le.trans (le_add_of_nonneg_right (mul_nonneg hlam (le_max_right _ _)))
    · have hg_lsc : LowerSemicontinuousOn (fun θ ↦ nominalOpt X f θ - η) F := by
        have hnom : LowerSemicontinuousOn (nominalOpt X f) F :=
          (lowerSemicontinuousOn_nominalOpt hf_bddA hf_lsc).mono Set.inter_subset_left
        simpa only [sub_eq_add_neg] using hnom.add lowerSemicontinuousOn_const
      obtain ⟨θ_min, hθ_min_F, hθ_min⟩ := hg_lsc.exists_isMinOn hF_ne hF_comp
      have hθ_min_U : θ_min ∈ U := hθ_min_F.1
      have hδ_pos : 0 < nominalOpt X f θ_min - η := by
        have hnot : θ_min ∉ reducedUncertaintySet X U f η := by
          intro hmem
          have hle_v : reducedRobustVal X U f η ≤ f x₀ θ_min := by
            rw [hx₀_eq]
            exact nominalCurveVal_le (bddBelow_nominalCurveVal_image hf_bddB hx₀ η) hmem
          have hle_c : f x₀ θ_min ≤ c := hθ_min_F.2
          have hc : c = reducedRobustVal X U f η - ε / 2 := rfl
          linarith
        rw [mem_reducedUncertaintySet_iff_nominalOpt_le hX_ne
          (bddAbove_image_of_bddAbove_image2 hf_bddA hθ_min_U)] at hnot
        push Not at hnot
        exact sub_pos.mpr (hnot hθ_min_U)
      set δ : ℝ := nominalOpt X f θ_min - η
      refine ⟨max 0 ((c - m) / δ), le_max_left _ _, fun lam hlam θ hθ ↦ ?_⟩
      have hlam_nonneg : 0 ≤ lam := (le_max_left _ _).trans hlam
      by_cases hθ_F : θ ∈ F
      · have hδ_le : δ ≤ max (nominalOpt X f θ - η) 0 :=
          (hθ_min hθ_F).trans (le_max_left _ _)
        have hmul_le : c - m ≤ lam * max (nominalOpt X f θ - η) 0 := by
          have h1 : (c - m) / δ ≤ lam := (le_max_right _ _).trans hlam
          have h2 : c - m ≤ lam * δ := (div_le_iff₀ hδ_pos).mp h1
          exact h2.trans (mul_le_mul_of_nonneg_left hδ_le hlam_nonneg)
        have hm_le : m ≤ f x₀ θ := hm (Set.mem_image2_of_mem hx₀ hθ)
        rw [augPenaltyObj_def]
        linarith
      · have hlt : c < f x₀ θ := by
          by_contra! hle
          exact hθ_F ⟨hθ, hle⟩
        rw [augPenaltyObj_def]
        exact hlt.le.trans (le_add_of_nonneg_right (mul_nonneg hlam_nonneg (le_max_right _ _)))
  obtain ⟨Λ, hΛ_nonneg, hΛ⟩ := hlow_bound
  refine ⟨Λ, fun lam hlam ↦ ?_⟩
  have hlam_nonneg : 0 ≤ lam := hΛ_nonneg.trans hlam
  have hbddB' : BddBelow (Set.image2 (augPenaltyObj X f η lam) X U) :=
    augPenaltyObj_bddBelow hf_bddB hlam_nonneg
  have hbddA' : BddAbove (Set.image2 (augPenaltyObj X f η lam) X U) :=
    augPenaltyObj_bddAbove hf_bddA hlam_nonneg
  have hwc_ge : c ≤ worstCaseVal U (augPenaltyObj X f η lam) x₀ := by
    rw [le_worstCaseVal_iff hU_ne (bddBelow_image_of_bddBelow_image2 hbddB' hx₀)]
    exact hΛ lam hlam
  have hlow : c ≤ augRobustVal X U f η lam := by
    rw [augRobustVal_def]
    exact hwc_ge.trans (le_robustVal (bddAbove_worstCaseVal_image hU_ne hbddB' hbddA') hx₀)
  have hupp : augRobustVal X U f η lam ≤ reducedRobustVal X U f η :=
    augRobustVal_le_reducedRobustVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hη hlam_nonneg
  have hc : c = reducedRobustVal X U f η - ε / 2 := rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Interpretation of optimal solutions to the globalized robust optimization problem: if `0 ≤ lam`
and `xStar ∈ X` maximizes `worstCaseVal U (augPenaltyObj X f η lam)` on `X`, then
`f xStar θ ≥ augRobustVal X U f η lam` on `reducedUncertaintySet X U f η` and
`f xStar θ ≥ augRobustVal X U f η lam - lam * (nominalOpt X f θ - η)` on
`U \ reducedUncertaintySet X U f η`. -/
theorem prop_globalized_interpretation
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ} {xStar : E}
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hlam : 0 ≤ lam)
    (hxStar : xStar ∈ X)
    (hmax : IsMaxOn (worstCaseVal U (augPenaltyObj X f η lam)) X xStar) :
    (∀ θ ∈ reducedUncertaintySet X U f η, augRobustVal X U f η lam ≤ f xStar θ) ∧
      (∀ θ ∈ U \ reducedUncertaintySet X U f η,
        augRobustVal X U f η lam - lam * (nominalOpt X f θ - η) ≤ f xStar θ) := by
  have hval_eq : augRobustVal X U f η lam = worstCaseVal U (augPenaltyObj X f η lam) xStar :=
    IsMaxOn.augRobustVal_eq hxStar hmax
  have hbddB' : BddBelow ((fun θ ↦ augPenaltyObj X f η lam xStar θ) '' U) :=
    bddBelow_image_of_bddBelow_image2 (augPenaltyObj_bddBelow hf_bddB hlam) hxStar
  constructor
  · intro θ hθ
    have hθ_U : θ ∈ U := (reducedUncertaintySet_subset X U f η) hθ
    have hnom_le : nominalOpt X f θ ≤ η :=
      (mem_reducedUncertaintySet_iff_nominalOpt_le ⟨xStar, hxStar⟩
        (bddAbove_image_of_bddAbove_image2 hf_bddA hθ_U)).mp hθ |>.2
    have hle := hval_eq ▸ worstCaseVal_le hbddB' hθ_U
    rw [augPenaltyObj_def, max_eq_right (sub_nonpos.mpr hnom_le), mul_zero, add_zero] at hle
    exact hle
  · rintro θ ⟨hθ_U, hθ_not⟩
    have hnom_gt : η < nominalOpt X f θ := by
      rw [mem_reducedUncertaintySet_iff_nominalOpt_le ⟨xStar, hxStar⟩
        (bddAbove_image_of_bddAbove_image2 hf_bddA hθ_U)] at hθ_not
      push Not at hθ_not
      exact hθ_not hθ_U
    have hle := hval_eq ▸ worstCaseVal_le hbddB' hθ_U
    rw [augPenaltyObj_def, max_eq_left (sub_nonneg.mpr hnom_gt.le)] at hle
    linarith

/-- Convexity of the nominal optimal value function `θ ↦ sup_{x ∈ X} f(x, θ)` on a convex set `U`
when `f` is bounded above on `X × U` and convex in `θ` on `U` for each `x ∈ X`. -/
theorem convexOn_nominalOpt
    [AddCommMonoid Θ] [SMul ℝ Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_conv : Convex ℝ U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (fun θ ↦ f x θ)) :
    ConvexOn ℝ U (nominalOpt X f) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · have hfun : nominalOpt ∅ f = fun _ ↦ (0 : ℝ) := by
      ext θ
      simp [nominalOpt_def]
    rw [hfun]
    exact convexOn_const 0 hU_conv
  · refine ⟨hU_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
    have hθ_mem : a • θ₁ + b • θ₂ ∈ U := hU_conv hθ₁ hθ₂ ha hb hab
    rw [nominalOpt_le_iff hX_ne (bddAbove_image_of_bddAbove_image2 hf_bddA hθ_mem)]
    intro x hx
    have hfx_conv := (hf_conv x hx).2 hθ₁ hθ₂ ha hb hab
    have hle₁ : f x θ₁ ≤ nominalOpt X f θ₁ :=
      le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθ₁) hx
    have hle₂ : f x θ₂ ≤ nominalOpt X f θ₂ :=
      le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθ₂) hx
    have hsmul : a • f x θ₁ + b • f x θ₂ ≤ a • nominalOpt X f θ₁ + b • nominalOpt X f θ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
    exact hfx_conv.trans hsmul

/-- Inner convexity of the globalized robust objective: under convexity of `U` and `θ ↦ f x θ`,
boundedness above of `f` on `X × U`, and `0 ≤ lam`, the inner objective
`θ ↦ augPenaltyObj X f η lam x θ` is convex on `U` for each `x ∈ X`. -/
theorem convexOn_augPenaltyObj
    [AddCommMonoid Θ] [SMul ℝ Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {η lam : ℝ}
    (hU_conv : Convex ℝ U)
    (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (fun θ ↦ f x θ))
    (hlam : 0 ≤ lam) {x : E} (hx : x ∈ X) :
    ConvexOn ℝ U (augPenaltyObj X f η lam x) := by
  have hnom : ConvexOn ℝ U (nominalOpt X f) := convexOn_nominalOpt hU_conv hf_bddA hf_conv
  have hsub : ConvexOn ℝ U (fun θ ↦ nominalOpt X f θ - η) := by
    refine ⟨hU_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
    have hle := hnom.2 hθ₁ hθ₂ ha hb hab
    simp only [smul_eq_mul] at hle ⊢
    have heta : a * η + b * η = η := by linear_combination η * hab
    linarith
  have hmax : ConvexOn ℝ U (fun θ ↦ max (nominalOpt X f θ - η) 0) :=
    hsub.sup (convexOn_const 0 hU_conv)
  have hmul : ConvexOn ℝ U (fun θ ↦ lam * max (nominalOpt X f θ - η) 0) :=
    hmax.smul hlam
  refine ⟨hU_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have hf_le := (hf_conv x hx).2 hθ₁ hθ₂ ha hb hab
  have hm_le := hmul.2 hθ₁ hθ₂ ha hb hab
  simp only [augPenaltyObj_def, smul_eq_mul] at hf_le hm_le ⊢
  linarith

end GlobalizedRobust

/-! ### Constrained Reduced Robust Optimization (§6.2) -/

section ConstrainedNominalCurves

variable {E Θ : Type*}

/-- Feasible policy set for constrained reduced robust optimization: policies `x ∈ X` whose nominal
curve value at threshold `p.1` is at least `p.2` for every pair `p ∈ A`. -/
def constrainedPolicies (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (A : Set (ℝ × ℝ)) : Set E :=
  {x ∈ X | ∀ p ∈ A, p.2 ≤ nominalCurveVal X U f x p.1}

theorem constrainedPolicies_def (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (A : Set (ℝ × ℝ)) :
    constrainedPolicies X U f A = {x ∈ X | ∀ p ∈ A, p.2 ≤ nominalCurveVal X U f x p.1} := by
  rfl

@[simp, grind =]
theorem mem_constrainedPolicies_iff {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    {A : Set (ℝ × ℝ)} {x : E} :
    x ∈ constrainedPolicies X U f A ↔ x ∈ X ∧ ∀ p ∈ A, p.2 ≤ nominalCurveVal X U f x p.1 := by
  rfl

theorem constrainedPolicies_subset (X : Set E) (U : Set Θ) (f : E → Θ → ℝ) (A : Set (ℝ × ℝ)) :
    constrainedPolicies X U f A ⊆ X :=
  fun _ h ↦ h.1

/-- Compactness of `constrainedPolicies X U f A` in an arbitrary topological space `E` when `X` is
compact, `f` is bounded below on `X × U`, and `x ↦ f x θ` is upper semicontinuous on `X` for each
`θ ∈ U`. -/
theorem isCompact_constrainedPolicies
    [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {A : Set (ℝ × ℝ)}
    (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X) :
    IsCompact (constrainedPolicies X U f A) := by
  have hsub : ∀ p : A, ∃ v : Set E,
      IsClosed v ∧ X ∩ (fun x ↦ nominalCurveVal X U f x p.1.1) ⁻¹' Set.Ici p.1.2 = X ∩ v :=
    fun p ↦ upperSemicontinuousOn_iff_preimage_Ici.mp
      (upperSemicontinuousOn_nominalCurveVal hf_bddB hf_usc p.1.1) p.1.2
  choose v hv_closed hv_eq using hsub
  have hV_closed : IsClosed (⋂ p : A, v p) := isClosed_iInter hv_closed
  have hset : constrainedPolicies X U f A = X ∩ ⋂ p : A, v p := by
    ext x
    simp only [mem_constrainedPolicies_iff, Set.mem_inter_iff, Set.mem_iInter,
      and_congr_right_iff]
    intro hxX
    constructor
    · intro hle p
      have hmem : x ∈ X ∩ (fun x' ↦ nominalCurveVal X U f x' p.1.1) ⁻¹' Set.Ici p.1.2 :=
        ⟨hxX, hle p.1 p.2⟩
      rw [hv_eq p] at hmem
      exact hmem.2
    · intro hv p hp
      have hmem : x ∈ X ∩ v ⟨p, hp⟩ := ⟨hxX, hv ⟨p, hp⟩⟩
      rw [← hv_eq ⟨p, hp⟩] at hmem
      exact hmem.2
  rw [hset]
  exact hX_comp.inter_right hV_closed

/-- Existence of an optimal policy for the constrained reduced robust optimization problem
whenever the constrained policy set is nonempty. -/
theorem exists_isMaxOn_constrainedPolicies
    [TopologicalSpace E] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ} {A : Set (ℝ × ℝ)}
    (hX_comp : IsCompact X)
    (hf_bddB : BddBelow (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hA_ne : (constrainedPolicies X U f A).Nonempty) (η₁ : ℝ) :
    ∃ x ∈ constrainedPolicies X U f A,
      IsMaxOn (fun x' ↦ nominalCurveVal X U f x' η₁) (constrainedPolicies X U f A) x :=
  ((upperSemicontinuousOn_nominalCurveVal hf_bddB hf_usc η₁).mono
    (constrainedPolicies_subset X U f A)).exists_isMaxOn hA_ne
    (isCompact_constrainedPolicies hX_comp hf_bddB hf_usc)

end ConstrainedNominalCurves

/-! ### Concrete Nontrivial Instantiation -/

section Example

private lemma ex_nominalOpt_eq (θ : ℝ) :
    nominalOpt ({-1, 1} : Set ℝ) (fun x θ' ↦ θ' * x) θ = |θ| := by
  rw [nominalOpt_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total 0 θ with h0 | h0
    · refine ⟨1, Or.inr rfl, ?_⟩
      simp [abs_of_nonneg h0]
    · refine ⟨-1, Or.inl rfl, ?_⟩
      simp [abs_of_nonpos h0]
  · rintro _ ⟨x, rfl | rfl, rfl⟩
    · simpa using neg_le_abs θ
    · simpa using le_abs_self θ

private lemma ex_reducedUncertaintySet_eq {η : ℝ} (h1 : η ≤ 1) :
    reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) η =
      Set.Icc (-η) η := by
  ext θ
  rw [mem_reducedUncertaintySet_iff]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, mul_neg, mul_one]
  constructor
  · rintro ⟨_, hneg, hpos⟩
    exact ⟨by linarith, hpos⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, hhi⟩

private lemma ex_nominalCurveVal_eq {x η : ℝ} (hx : x ∈ ({-1, 1} : Set ℝ))
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    nominalCurveVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) x η = -η := by
  rw [nominalCurveVal_def, ex_reducedUncertaintySet_eq h1]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rcases hx with rfl | rfl
    · refine ⟨η, ⟨by linarith, le_rfl⟩, by ring⟩
    · refine ⟨-η, ⟨le_rfl, by linarith⟩, by ring⟩
  · rintro _ ⟨θ, ⟨hlo, hhi⟩, rfl⟩
    rcases hx with rfl | rfl <;> linarith

private lemma ex_augRobustVal_ge_one {lam : ℝ} (hlam : 1 ≤ lam) :
    augRobustVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) (1 / 2) lam =
      -1 / 2 := by
  let X₁ : Set ℝ := {-1, 1}
  let U₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let f₁ : ℝ → ℝ → ℝ := fun x θ ↦ θ * x
  have hwc : ∀ x ∈ X₁, worstCaseVal U₁ (augPenaltyObj X₁ f₁ (1 / 2) lam) x = -1 / 2 := by
    intro x hx
    rw [worstCaseVal_def]
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · rcases hx with rfl | rfl
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only [X₁, f₁]
        rw [augPenaltyObj_def, ex_nominalOpt_eq]
        norm_num
      · refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only [X₁, f₁]
        rw [augPenaltyObj_def, ex_nominalOpt_eq]
        norm_num
    · rintro _ ⟨θ, _, rfl⟩
      dsimp only [X₁, f₁]
      rw [augPenaltyObj_def, ex_nominalOpt_eq]
      have hfx : -|θ| ≤ θ * x := by
        rcases hx with rfl | rfl
        · simpa [mul_neg] using le_abs_self θ
        · simpa using neg_abs_le θ
      rcases le_total |θ| (1 / 2) with hle | hge
      · have hmax : max (|θ| - 1 / 2) 0 = 0 := max_eq_right (by linarith)
        rw [hmax, mul_zero, add_zero]
        linarith
      · have hmax : max (|θ| - 1 / 2) 0 = |θ| - 1 / 2 := max_eq_left (by linarith)
        have hmul : |θ| - 1 / 2 ≤ lam * (|θ| - 1 / 2) :=
          le_mul_of_one_le_left (by linarith) hlam
        rw [hmax]
        linarith
  rw [augRobustVal_def, robustVal_def]
  refine IsGreatest.csSup_eq ⟨⟨1, Or.inr rfl, hwc 1 (Or.inr rfl)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hwc x hx).le

/-- Concrete nontrivial instantiation of globalized robust optimization, convergence as `λ → ∞`,
inner convexity, and constrained nominal curve optimization on `X₁ = {-1, 1}`, `U₁ = [-1, 1]`,
`f(x, θ) = θ * x` at `η = 1 / 2`. -/
theorem disappointment_example1_witness :
    let X₁ : Set ℝ := {-1, 1}
    let U₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f₁ : ℝ → ℝ → ℝ := fun x θ ↦ θ * x
    minmaxVal X₁ U₁ f₁ ≤ (1 / 2 : ℝ) ∧
      reducedRobustVal X₁ U₁ f₁ (1 / 2) = -1 / 2 ∧
      augRobustVal X₁ U₁ f₁ (1 / 2) 0 = -1 ∧
      augRobustVal X₁ U₁ f₁ (1 / 2) 1 = -1 / 2 ∧
      Filter.Tendsto (augRobustVal X₁ U₁ f₁ (1 / 2)) Filter.atTop (nhds (-1 / 2 : ℝ)) ∧
      ConvexOn ℝ U₁ (augPenaltyObj X₁ f₁ (1 / 2) 1 1) ∧
      ∃ x ∈ constrainedPolicies X₁ U₁ f₁ {(1 / 4, -1 / 4)},
        IsMaxOn (fun x' ↦ nominalCurveVal X₁ U₁ f₁ x' (1 / 2))
          (constrainedPolicies X₁ U₁ f₁ {(1 / 4, -1 / 4)}) x ∧
        nominalCurveVal X₁ U₁ f₁ x (1 / 2) = -1 / 2 := by
  intro X₁ U₁ f₁
  have hX_ne : X₁.Nonempty := ⟨1, Or.inr rfl⟩
  have hX_comp : IsCompact X₁ := (Set.toFinite X₁).isCompact
  have hU_ne : U₁.Nonempty := ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hU_comp : IsCompact U₁ := isCompact_Icc
  have hU_conv : Convex ℝ U₁ := convex_Icc (-1) 1
  have hf_bddB : BddBelow (Set.image2 f₁ X₁ U₁) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, rfl | rfl, θ, ⟨hlo, hhi⟩, rfl⟩ <;> linarith
  have hf_bddA : BddAbove (Set.image2 f₁ X₁ U₁) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl | rfl, θ, ⟨hlo, hhi⟩, rfl⟩ <;> linarith
  have hf_usc : ∀ θ ∈ U₁, UpperSemicontinuousOn (fun x ↦ f₁ x θ) X₁ :=
    fun θ _ ↦ (continuous_const.mul continuous_id).continuousOn.upperSemicontinuousOn
  have hf_lsc : ∀ x ∈ X₁, LowerSemicontinuousOn (fun θ ↦ f₁ x θ) U₁ :=
    fun x _ ↦ (continuous_id.mul continuous_const).continuousOn.lowerSemicontinuousOn
  have hf_conv : ∀ x ∈ X₁, ConvexOn ℝ U₁ (fun θ ↦ f₁ x θ) := by
    intro x _
    refine ⟨hU_conv, fun θ₁ _ θ₂ _ a b _ _ _ ↦ ?_⟩
    change (a • θ₁ + b • θ₂) * x ≤ a • (θ₁ * x) + b • (θ₂ * x)
    simp only [smul_eq_mul]
    linarith
  have hmm : minmaxVal X₁ U₁ f₁ = 0 := by
    rw [minmaxVal_def]
    refine IsLeast.csInf_eq ⟨⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · dsimp only [X₁, f₁]
      rw [ex_nominalOpt_eq]
      norm_num
    · rintro _ ⟨θ, _, rfl⟩
      dsimp only [X₁, f₁]
      rw [ex_nominalOpt_eq]
      exact abs_nonneg θ
  have hred : reducedRobustVal X₁ U₁ f₁ (1 / 2) = -1 / 2 := by
    rw [reducedRobustVal_def]
    refine IsGreatest.csSup_eq ⟨⟨1, Or.inr rfl, ?_⟩, ?_⟩
    · dsimp only [X₁, U₁, f₁]
      rw [ex_nominalCurveVal_eq (η := 1 / 2) (Or.inr rfl) (by norm_num) (by norm_num)]
      norm_num
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only [X₁, U₁, f₁]
      rw [ex_nominalCurveVal_eq (η := 1 / 2) hx (by norm_num) (by norm_num)]
      norm_num
  have hzero : augRobustVal X₁ U₁ f₁ (1 / 2) 0 = -1 := by
    rw [augRobustVal_zero, robustVal_def]
    have hwc_neg : ∀ x ∈ X₁, worstCaseVal U₁ f₁ x = -1 := by
      intro x hx
      rw [worstCaseVal_def]
      refine IsLeast.csInf_eq ⟨?_, ?_⟩
      · rcases hx with rfl | rfl
        · refine ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
        · refine ⟨-1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · rintro _ ⟨θ, ⟨hlo, hhi⟩, rfl⟩
        rcases hx with rfl | rfl <;> linarith
    refine IsGreatest.csSup_eq ⟨⟨1, Or.inr rfl, hwc_neg 1 (Or.inr rfl)⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hwc_neg x hx).le
  have hone : augRobustVal X₁ U₁ f₁ (1 / 2) 1 = -1 / 2 :=
    ex_augRobustVal_ge_one le_rfl
  have htend : Filter.Tendsto (augRobustVal X₁ U₁ f₁ (1 / 2)) Filter.atTop (nhds (-1 / 2 : ℝ)) := by
    have h := tendsto_augRobustVal_atTop hX_ne hX_comp hU_ne hU_comp hf_bddB hf_bddA
      hf_usc hf_lsc (by linarith : minmaxVal X₁ U₁ f₁ ≤ 1 / 2)
    rwa [hred] at h
  have hconv_aug : ConvexOn ℝ U₁ (augPenaltyObj X₁ f₁ (1 / 2) 1 1) :=
    convexOn_augPenaltyObj hU_conv hf_bddA hf_conv zero_le_one (Or.inr rfl)
  have hA_ne : (constrainedPolicies X₁ U₁ f₁ {(1 / 4, -1 / 4)}).Nonempty := by
    refine ⟨1, Or.inr rfl, ?_⟩
    rintro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    dsimp only [X₁, U₁, f₁]
    rw [ex_nominalCurveVal_eq (η := 1 / 4) (Or.inr rfl) (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨x_opt, hx_opt, hmax_opt⟩ :=
    exists_isMaxOn_constrainedPolicies hX_comp hf_bddB hf_usc hA_ne (1 / 2)
  have hx_val : nominalCurveVal X₁ U₁ f₁ x_opt (1 / 2) = -1 / 2 := by
    have h := ex_nominalCurveVal_eq (η := 1 / 2)
      (constrainedPolicies_subset X₁ U₁ f₁ _ hx_opt) (by norm_num) (by norm_num)
    dsimp only [X₁, U₁, f₁]
    rw [h]
    norm_num
  exact ⟨by linarith, hred, hzero, hone, htend, hconv_aug, x_opt, hx_opt, hmax_opt, hx_val⟩

end Example

end Papers.arxiv_2608_26051
