module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevCenter
public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2609_38749.OptimalRecoveryExact
public import Papers.arxiv_2609_38749.SProcedureTwoQuad

import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Optimal Global Recovery from Inaccurate Observations

This module formalizes Section 4.1 (the global worst-case error theory for inaccurate
observations, the fixed linear program `\eqref{GWCE-lin}`, the regularization map
`\eqref{RegProg}`, and the minimized error `\eqref{NoisyMGWCEGamma}` / `\eqref{MinGWCEasSDP}`
along with their finite-dimensional matrix SDP equivalences) from Simon Foucart and Jingchun Shao,
*Worst-Case Completion of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`),
entirely under standard Lean axioms.

## Main declarations

- **Inaccurate worst-case errors and compound-object reduction**:
  `Papers.«arxiv-2609.38749».inaccurateGWCE`,
  `Papers.«arxiv-2609.38749».inaccurateLWCE`,
  `Papers.«arxiv-2609.38749».inaccurateGWCE_eq_realRecoveryError`,
  `Papers.«arxiv-2609.38749».inaccurateLWCE_eq_toReal_chebyshevEccentricity`.
- **Fixed linear worst-case error (`\label{GWCE-lin}`)**:
  `Papers.«arxiv-2609.38749».inaccurateGWCE_sq_eq_sInf_of_linear`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_prod_le_iff_adjoint_block`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_prod_le_iff_fromBlocks_posSemidef`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_prod_le_iff_fromBlocks_le`,
  `Papers.«arxiv-2609.38749».inaccurateGWCE_matrix_sq_eq_sInf_fromBlocks`.
- **Regularization map (`\label{RegProg}`) and minimized error (`\label{NoisyMGWCEGamma}`,
  `\label{MinGWCEasSDP}`)**:
  `Papers.«arxiv-2609.38749».regObjective`,
  `Papers.«arxiv-2609.38749».IsRegMinimizer`,
  `Papers.«arxiv-2609.38749».isRegMinimizer_iff_eulerLagrange`,
  `Papers.«arxiv-2609.38749».regOpEquiv`,
  `Papers.«arxiv-2609.38749».regMap`,
  `Papers.«arxiv-2609.38749».isRegMinimizer_regMap`,
  `Papers.«arxiv-2609.38749».realIntrinsicRecoveryError_compound_sq_eq_sInf`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_comp_le_iff_matrix_posSemidef`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_comp_le_iff_matrix_le`,
  `Papers.«arxiv-2609.38749».realIntrinsicRecoveryError_compound_matrix_sq_eq_sInf`,
  `Papers.«arxiv-2609.38749».isOptimalRecovery_regMap_of_isLeast`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`), Section 4:
- Section 4 (L1306–1344): `inaccurateGWCE`, `inaccurateLWCE`, compound reduction.
- Section 4.1 (L1349–1445): `\eqref{GWCE-lin}`, `\eqref{RegProg}`, `\eqref{NoisyMGWCEGamma}`,
  `\eqref{MinGWCEasSDP}`, and finite-dimensional matrix SDP equivalences (L1365–1382, L1422–1435).
-/


public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix Topology
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### 1. Inaccurate Worst-Case Errors and Compound-Object Reduction -/

section CompoundObjects

/-- Compound model set `C_T × E_U ⊆ F × Y` for reducing inaccurate to accurate recovery. -/
def compoundModelSet {F Y H₁ H₂ : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) : Set (F × Y) :=
  {p : F × Y | ‖T p.1‖ ≤ 1 ∧ ‖U p.2‖ ≤ 1}

theorem compoundModelSet_def {F Y H₁ H₂ : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) :
    compoundModelSet T U = {p : F × Y | ‖T p.1‖ ≤ 1 ∧ ‖U p.2‖ ≤ 1} := by
  unfold compoundModelSet; rfl

@[simp]
theorem mem_compoundModelSet_iff {F Y H₁ H₂ : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {T : F →L[ℝ] H₁} {U : Y →L[ℝ] H₂} {p : F × Y} :
    p ∈ compoundModelSet T U ↔ ‖T p.1‖ ≤ 1 ∧ ‖U p.2‖ ≤ 1 := by
  unfold compoundModelSet; exact Iff.rfl

/-- Compound observation map `(f, e) ↦ Λ f + e`. -/
def compoundInfoMap {F Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : F →L[ℝ] Y) : F × Y → Y :=
  fun p ↦ Λ p.1 + p.2

theorem compoundInfoMap_def {F Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : F →L[ℝ] Y) :
    compoundInfoMap Λ = fun p ↦ Λ p.1 + p.2 := by
  unfold compoundInfoMap; rfl

@[simp]
theorem compoundInfoMap_apply {F Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : F →L[ℝ] Y) (p : F × Y) :
    compoundInfoMap Λ p = Λ p.1 + p.2 := by
  unfold compoundInfoMap; rfl

/-- Compound target map `(f, e) ↦ Γ f`. -/
def compoundTargetMap {F G : Type*} (Y : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Γ : F →L[ℝ] G) : F × Y → G :=
  fun p ↦ Γ p.1

theorem compoundTargetMap_def {F G : Type*} (Y : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Γ : F →L[ℝ] G) :
    compoundTargetMap Y Γ = fun p ↦ Γ p.1 := by
  unfold compoundTargetMap; rfl

@[simp]
theorem compoundTargetMap_apply {F G : Type*} (Y : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Γ : F →L[ℝ] G) (p : F × Y) :
    compoundTargetMap Y Γ p = Γ p.1 := by
  unfold compoundTargetMap; rfl

end CompoundObjects

section InaccurateErrors

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Global worst-case error for recovery of `Γ` from inaccurate observations `y = Λ f + e`
with hyperellipsoidal model set `{f | ‖T f‖ ≤ 1}` and uncertainty set `{e | ‖U e‖ ≤ 1}`. -/
def inaccurateGWCE (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (Δ : Y → G) : ℝ :=
  sSup {r : ℝ | ∃ (f : F) (e : Y), ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖}

theorem inaccurateGWCE_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (Δ : Y → G) :
    inaccurateGWCE T U Λ Γ Δ =
      sSup {r : ℝ | ∃ (f : F) (e : Y), ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖} := by
  unfold inaccurateGWCE; rfl

/-- Local worst-case error at observation `y` and candidate `g` for inaccurate observations
`y = Λ f + e` with `‖T f‖ ≤ 1` and `‖U e‖ ≤ 1`. -/
def inaccurateLWCE (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (y : Y) (g : G) : ℝ :=
  sSup {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1 ∧ r = ‖Γ f - g‖}

theorem inaccurateLWCE_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (y : Y) (g : G) :
    inaccurateLWCE T U Λ Γ y g =
      sSup {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1 ∧ r = ‖Γ f - g‖} := by
  unfold inaccurateLWCE; rfl

private lemma sSup_set_nonneg {S : Set ℝ} (h0 : ∃ x ∈ S, 0 ≤ x) : 0 ≤ sSup S := by
  by_cases hB : BddAbove S
  · obtain ⟨x, hx, hx0⟩ := h0
    exact hx0.trans (le_csSup hB hx)
  · rw [Real.sSup_of_not_bddAbove hB]

theorem inaccurateGWCE_nonneg (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (Δ : Y → G) : 0 ≤ inaccurateGWCE T U Λ Γ Δ := by
  rw [inaccurateGWCE_def]
  exact sSup_set_nonneg ⟨‖Γ 0 - Δ (Λ 0 + 0)‖, ⟨0, 0, by simp, by simp, rfl⟩, norm_nonneg _⟩

theorem inaccurateLWCE_nonneg (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (y : Y) (g : G) : 0 ≤ inaccurateLWCE T U Λ Γ y g := by
  rw [inaccurateLWCE_def]
  by_cases hne : {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1 ∧ r = ‖Γ f - g‖}.Nonempty
  · obtain ⟨r, f, hf, hU, rfl⟩ := hne
    exact sSup_set_nonneg ⟨‖Γ f - g‖, ⟨f, hf, hU, rfl⟩, norm_nonneg _⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] in
private lemma ofReal_sSup_eq_iSup {S : Set ℝ} (hne : S.Nonempty) (hnn : ∀ x ∈ S, 0 ≤ x)
    (hbdd : BddAbove S) : ENNReal.ofReal (sSup S) = ⨆ x ∈ S, ENNReal.ofReal x := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : (⨆ y ∈ S, ENNReal.ofReal y) < ⊤ :=
    (iSup₂_le (f := fun y _ ↦ ENNReal.ofReal y) fun y hy ↦
      ENNReal.ofReal_le_ofReal (hM hy)).trans_lt ENNReal.ofReal_lt_top
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (le_csSup ⟨M, hM⟩ hx))
  rw [ENNReal.ofReal_le_iff_le_toReal htop.ne]
  refine csSup_le hne fun x hx ↦ ?_
  have hle := ENNReal.toReal_mono htop.ne (le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal y) x hx)
  rwa [ENNReal.toReal_ofReal (hnn x hx)] at hle

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] in
private lemma toReal_iSup_ofReal_eq_sSup {α : Type*} (P : Set α) (φ : α → ℝ)
    (hφ : ∀ a ∈ P, 0 ≤ φ a) :
    (⨆ a ∈ P, ENNReal.ofReal (φ a)).toReal = sSup {r : ℝ | ∃ a ∈ P, r = φ a} := by
  let S : Set ℝ := {r : ℝ | ∃ a ∈ P, r = φ a}
  by_cases hP : P.Nonempty
  · have hS_ne : S.Nonempty := ⟨φ hP.some, hP.some, hP.some_mem, rfl⟩
    have hS_nn : ∀ r ∈ S, 0 ≤ r := by rintro r ⟨a, ha, rfl⟩; exact hφ a ha
    by_cases hbdd : BddAbove S
    · have heq : (⨆ a ∈ P, ENNReal.ofReal (φ a)) = ENNReal.ofReal (sSup S) := by
        rw [ofReal_sSup_eq_iSup hS_ne hS_nn hbdd]
        refine le_antisymm ?_ ?_
        · exact iSup₂_le fun a ha ↦ le_iSup₂ (f := fun r _ ↦ ENNReal.ofReal r) (φ a) ⟨a, ha, rfl⟩
        · exact iSup₂_le fun r ⟨a, ha, hr⟩ ↦ by
            rw [hr]; exact le_iSup₂ (f := fun a _ ↦ ENNReal.ofReal (φ a)) a ha
      rw [heq, ENNReal.toReal_ofReal (sSup_set_nonneg ⟨_, hS_ne.some_mem, hS_nn _ hS_ne.some_mem⟩)]
    · have htop : (⨆ a ∈ P, ENNReal.ofReal (φ a)) = ⊤ := by
        by_contra hne
        refine hbdd ⟨(⨆ a ∈ P, ENNReal.ofReal (φ a)).toReal, ?_⟩
        rintro r ⟨a, ha, rfl⟩
        have hle := ENNReal.toReal_mono hne (le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (φ x)) a ha)
        rwa [ENNReal.toReal_ofReal (hφ a ha)] at hle
      rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]
  · have hP0 : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    have hS0 : {r : ℝ | ∃ a ∈ P, r = φ a} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, ha, _⟩; exact hP ⟨a, ha⟩
    rw [hS0, Real.sSup_empty, hP0]
    simp

/-- **Compound-object reduction (`\eqref{SecORInexact}`, L1324–1327)**: when the error set is
bounded above, `ENNReal.ofReal (inaccurateGWCE T U Λ Γ Δ)` equals the canonical `recoveryError`
on the compound problem. -/
theorem ofReal_inaccurateGWCE_of_bddAbove (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G)
    (hbdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖}) :
    ENNReal.ofReal (inaccurateGWCE T U Λ Γ Δ) =
      NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
  rw [inaccurateGWCE_def, NumericalAnalysis.OptimalRecovery.recoveryError_def]
  let S : Set ℝ :=
    {r : ℝ | ∃ (f : F) (e : Y), ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖}
  have hne : S.Nonempty := ⟨‖Γ 0 - Δ (Λ 0 + 0)‖, 0, 0, by simp, by simp, rfl⟩
  have hnn : ∀ r ∈ S, 0 ≤ r := by rintro r ⟨_, _, _, _, rfl⟩; exact norm_nonneg _
  rw [ofReal_sSup_eq_iSup hne hnn hbdd]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r ⟨f, e, hf, he, hr⟩ ↦ ?_
    rw [hr, show ENNReal.ofReal ‖Γ f - Δ (Λ f + e)‖ =
        edist (compoundTargetMap Y Γ (f, e)) (Δ (compoundInfoMap Λ (f, e))) by
      rw [edist_dist, dist_eq_norm, compoundTargetMap_apply, compoundInfoMap_apply]]
    exact le_iSup₂ (f := fun p _ ↦
      edist (compoundTargetMap Y Γ p) (Δ (compoundInfoMap Λ p))) (f, e) ⟨hf, he⟩
  · refine iSup₂_le fun p hp ↦ ?_
    rw [edist_dist, dist_eq_norm, compoundTargetMap_apply, compoundInfoMap_apply]
    exact le_iSup₂ (f := fun r _ ↦ ENNReal.ofReal r)
      ‖Γ p.1 - Δ (Λ p.1 + p.2)‖ ⟨p.1, p.2, hp.1, hp.2, rfl⟩

/-- Unconditional compound-object reduction: `inaccurateGWCE T U Λ Γ Δ` equals
`realRecoveryError` on the compound model set `C_T × E_U`, information map `(f, e) ↦ Λ f + e`,
and target `(f, e) ↦ Γ f`. -/
theorem inaccurateGWCE_eq_realRecoveryError (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G) :
    inaccurateGWCE T U Λ Γ Δ =
      NumericalAnalysis.OptimalRecovery.realRecoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
  rw [inaccurateGWCE_def, NumericalAnalysis.OptimalRecovery.realRecoveryError_def,
    NumericalAnalysis.OptimalRecovery.recoveryError_def]
  have h := toReal_iSup_ofReal_eq_sSup (compoundModelSet T U)
    (fun p ↦ ‖compoundTargetMap Y Γ p - Δ (compoundInfoMap Λ p)‖) (fun _ _ ↦ norm_nonneg _)
  have hed : (⨆ p ∈ compoundModelSet T U,
      edist (compoundTargetMap Y Γ p) (Δ (compoundInfoMap Λ p))) =
      ⨆ p ∈ compoundModelSet T U,
        ENNReal.ofReal ‖compoundTargetMap Y Γ p - Δ (compoundInfoMap Λ p)‖ := by
    simp only [edist_dist, dist_eq_norm]
  rw [hed, h]
  congr 1; ext r
  constructor
  · rintro ⟨f, e, hf, he, rfl⟩; exact ⟨(f, e), ⟨hf, he⟩, rfl⟩
  · rintro ⟨⟨f, e⟩, ⟨hf, he⟩, rfl⟩; exact ⟨f, e, hf, he, rfl⟩

theorem norm_sub_le_inaccurateGWCE_of_bddAbove {T : F →L[ℝ] H₁} {U : Y →L[ℝ] H₂}
    {Λ : F →L[ℝ] Y} {Γ : F →L[ℝ] G} {Δ : Y → G}
    (hbdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖})
    {f : F} {e : Y} (hf : ‖T f‖ ≤ 1) (he : ‖U e‖ ≤ 1) :
    ‖Γ f - Δ (Λ f + e)‖ ≤ inaccurateGWCE T U Λ Γ Δ := by
  rw [inaccurateGWCE_def]; exact le_csSup hbdd ⟨f, e, hf, he, rfl⟩

/-- Characterization of `targetValueSet` on the compound problem. -/
theorem targetValueSet_compound_eq (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (y : Y) :
    NumericalAnalysis.OptimalRecovery.targetValueSet
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) y =
      {g' : G | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1 ∧ g' = Γ f} := by
  ext g'
  rw [NumericalAnalysis.OptimalRecovery.mem_targetValueSet_iff]
  constructor
  · rintro ⟨⟨f, e⟩, ⟨hf, he⟩, hinfo, rfl⟩
    have he' : e = y - Λ f := eq_sub_of_add_eq' (by simpa using hinfo)
    exact ⟨f, hf, he' ▸ he, rfl⟩
  · rintro ⟨f, hf, he, rfl⟩
    exact ⟨(f, y - Λ f), ⟨hf, he⟩, by simp, rfl⟩

/-- Compound-object reduction for local worst-case error via `chebyshevEccentricity`. -/
theorem inaccurateLWCE_eq_toReal_chebyshevEccentricity (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂)
    (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (y : Y) (g : G) :
    inaccurateLWCE T U Λ Γ y g =
      (NumericalAnalysis.OptimalRecovery.chebyshevEccentricity
        (NumericalAnalysis.OptimalRecovery.targetValueSet
          (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) y) g).toReal := by
  rw [inaccurateLWCE_def, targetValueSet_compound_eq,
    NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_def]
  let P : Set G := {g' : G | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1 ∧ g' = Γ f}
  have h := toReal_iSup_ofReal_eq_sSup P (fun a ↦ ‖a - g‖) (fun _ _ ↦ norm_nonneg _)
  have hed : (⨆ a ∈ P, edist g a) = ⨆ a ∈ P, ENNReal.ofReal ‖a - g‖ := by
    simp only [edist_dist, dist_eq_norm, norm_sub_rev]
  rw [hed, h]
  congr 1; ext r
  constructor
  · rintro ⟨f, hf, he, rfl⟩; exact ⟨Γ f, ⟨f, hf, he, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨f, hf, he, rfl⟩, rfl⟩; exact ⟨f, hf, he, rfl⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] in
private lemma bddAbove_sq_image_iff {S : Set ℝ} (hS : ∀ r ∈ S, 0 ≤ r) :
    BddAbove S ↔ BddAbove ((fun r : ℝ ↦ r ^ 2) '' S) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(max M 0) ^ 2, fun _ ⟨r, hr, hrfl⟩ ↦ hrfl ▸ sq_le_sq'
      (by linarith [hS r hr, le_max_right M 0]) ((hM hr).trans (le_max_left M 0))⟩
  · rintro ⟨M, hM⟩
    refine ⟨Real.sqrt (max M 0), fun r hr ↦ ?_⟩
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (hS r hr)).symm
      _ ≤ Real.sqrt (max M 0) := Real.sqrt_le_sqrt ((hM ⟨r, hr, rfl⟩).trans (le_max_left M 0))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] in
private lemma sSup_sq_image {S : Set ℝ} (hne : S.Nonempty) (hS : ∀ r ∈ S, 0 ≤ r)
    (hbdd : BddAbove S) :
    (sSup S) ^ 2 = sSup ((fun r : ℝ ↦ r ^ 2) '' S) := by
  have hbdd2 : BddAbove ((fun r : ℝ ↦ r ^ 2) '' S) := (bddAbove_sq_image_iff hS).mp hbdd
  have hsSup_nn : 0 ≤ sSup S := sSup_set_nonneg ⟨hne.some, hne.some_mem, hS _ hne.some_mem⟩
  refine le_antisymm ?_ ?_
  · have hsqrt : sSup S ≤ Real.sqrt (sSup ((fun r : ℝ ↦ r ^ 2) '' S)) := csSup_le hne fun r hr ↦ by
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (hS r hr)).symm
        _ ≤ Real.sqrt (sSup ((fun r : ℝ ↦ r ^ 2) '' S)) :=
            Real.sqrt_le_sqrt (le_csSup hbdd2 ⟨r, hr, rfl⟩)
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (sSup ((fun r : ℝ ↦ r ^ 2) '' S))]) hsqrt
    have hnn2 : 0 ≤ sSup ((fun r : ℝ ↦ r ^ 2) '' S) :=
      (sq_nonneg hne.some).trans (le_csSup hbdd2 ⟨hne.some, hne.some_mem, rfl⟩)
    rwa [Real.sq_sqrt hnn2] at hsq
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact sq_le_sq' (by linarith [hS r hr]) (le_csSup hbdd hr)

private lemma sq_prod_set_eq_image (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G) :
    (fun r : ℝ ↦ r ^ 2) ''
        {r : ℝ | ∃ (f : F) (e : Y), ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖} =
      {r : ℝ | ∃ (f : F) (e : Y),
        ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} := by
  ext r
  constructor
  · rintro ⟨x, ⟨f, e, hf, he, rfl⟩, rfl⟩
    exact ⟨f, e, (sq_le_one_iff₀ (norm_nonneg _)).mpr hf,
      (sq_le_one_iff₀ (norm_nonneg _)).mpr he, rfl⟩
  · rintro ⟨f, e, hf, he, rfl⟩
    exact ⟨‖Γ f - Δ (Λ f + e)‖, ⟨f, e, (sq_le_one_iff₀ (norm_nonneg _)).mp hf,
      (sq_le_one_iff₀ (norm_nonneg _)).mp he, rfl⟩, rfl⟩

/-- Equivalence between `‖·‖ ≤ 1` and `‖·‖ ^ 2 ≤ 1` for product error sets. -/
theorem bddAbove_sq_norm_prod_iff (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G) :
    BddAbove {r : ℝ | ∃ (f : F) (e : Y), ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖} ↔
      BddAbove {r : ℝ | ∃ (f : F) (e : Y),
        ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} := by
  rw [← sq_prod_set_eq_image]
  exact bddAbove_sq_image_iff (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)

/-- Squared global worst-case error equals the supremum of squared error norms. -/
theorem inaccurateGWCE_sq_eq_sSup_sq (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G)
    (hbdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖}) :
    (inaccurateGWCE T U Λ Γ Δ) ^ 2 =
      sSup {r : ℝ | ∃ (f : F) (e : Y),
        ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} := by
  rw [inaccurateGWCE_def, ← sq_prod_set_eq_image]
  exact sSup_sq_image ⟨‖Γ 0 - Δ (Λ 0 + 0)‖, 0, 0, by simp, by simp, rfl⟩
    (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _) hbdd

end InaccurateErrors

/-! ### 2. Fixed Linear Global Worst-Case Error (`\label{GWCE-lin}`) -/

section FixedLinearGWCE

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Fixed linear `gwce` duality (`\label{GWCE-lin}`, L1353–1361)**: for any linear recovery
map `Δ : Y →L[ℝ] G` on arbitrary real inner product spaces, when the S-procedure feasible set is
nonempty, `(inaccurateGWCE T U Λ Γ Δ) ^ 2` is attained as the least sum `a + b`. -/
theorem isLeast_sProcedure_inaccurateGWCE_sq_of_linear
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G)
    (hne : {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ (f : F) (e : Y),
        ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2}.Nonempty) :
    IsLeast
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : F) (e : Y),
          ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2}
      ((inaccurateGWCE T U Λ Γ Δ) ^ 2) := by
  have hBdd2 : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} := by
    obtain ⟨_, a, b, ha, hb, rfl, hall⟩ := hne
    refine ⟨a + b, ?_⟩
    rintro r ⟨f, e, hf, he, rfl⟩
    have hsub : Γ f - Δ (Λ f + e) = (Γ - Δ.comp Λ) f - Δ e := by simp [map_add]; abel
    rw [hsub]
    calc ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2
      _ ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 := hall f e
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left he hb)
      _ = a + b := by ring
  rw [inaccurateGWCE_sq_eq_sSup_sq T U Λ Γ Δ ((bddAbove_sq_norm_prod_iff T U Λ Γ Δ).mpr hBdd2)]
  exact isLeast_sProcedure_two_sq_norm_prod
    T.toLinearMap U.toLinearMap Λ.toLinearMap Γ.toLinearMap Δ.toLinearMap hBdd2

/-- **Fixed linear `gwce` equality (`\label{GWCE-lin}`, L1353–1361)**. -/
theorem inaccurateGWCE_sq_eq_sInf_of_linear
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G)
    (hne : {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ (f : F) (e : Y),
        ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2}.Nonempty) :
    (inaccurateGWCE T U Λ Γ Δ) ^ 2 =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : F) (e : Y),
          ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2} :=
  (isLeast_sProcedure_inaccurateGWCE_sq_of_linear T U Λ Γ Δ hne).csInf_eq.symm

/-- **Block-operator adjoint PSD equivalence (L1367–1381)**: on real Hilbert spaces, the
product-space multiplier inequality `‖(Γ - Δ Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2`
is equivalent to the block positive-semidefinite adjoint operator inequality on `F × Y`. -/
theorem forall_sq_norm_prod_le_iff_adjoint_block
    [CompleteSpace F] [CompleteSpace Y] [CompleteSpace G] [CompleteSpace H₁] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G)
    (a b : ℝ) :
    (∀ (f : F) (e : Y), ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2) ↔
      ∀ (f : F) (e : Y),
        ⟪(((Γ - Δ.comp Λ).adjoint ∘L (Γ - Δ.comp Λ)) f +
            ((Γ - Δ.comp Λ).adjoint ∘L Δ) e), f⟫_ℝ +
          ⟪((Δ.adjoint ∘L (Γ - Δ.comp Λ)) f + (Δ.adjoint ∘L Δ) e), e⟫_ℝ ≤
          a * ⟪(T.adjoint ∘L T) f, f⟫_ℝ + b * ⟪(U.adjoint ∘L U) e, e⟫_ℝ := by
  let A := Γ - Δ.comp Λ
  have heq : ∀ (f : F) (e : Y),
      ‖A f + Δ e‖ ^ 2 =
        ⟪(A.adjoint ∘L A) f + (A.adjoint ∘L Δ) e, f⟫_ℝ +
          ⟪(Δ.adjoint ∘L A) f + (Δ.adjoint ∘L Δ) e, e⟫_ℝ := fun f e ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_add_left]
    rw [real_inner_comm (Δ e) (A f)]
  have hT : ∀ f : F, ⟪(T.adjoint ∘L T) f, f⟫_ℝ = ‖T f‖ ^ 2 := fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hU : ∀ e : Y, ⟪(U.adjoint ∘L U) e, e⟫_ℝ = ‖U e‖ ^ 2 := fun e ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  constructor
  · intro h f e
    have hneg := h f (-e)
    rw [map_neg, sub_neg_eq_add] at hneg
    rw [map_neg, norm_neg] at hneg
    rwa [heq f e, ← hT f, ← hU e] at hneg
  · intro h f e
    have hneg := h f (-e)
    rw [← heq f (-e), map_neg, hT f, hU (-e), map_neg, norm_neg, ← sub_eq_add_neg] at hneg
    exact hneg

end FixedLinearGWCE

/-! ### 3. Regularization Map (`\label{RegProg}`) and Optimal Global Recovery -/

section Regularization

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Regularized objective `(1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (y - Λ f)‖ ^ 2` (`\eqref{RegProg}`). -/
def regObjective (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (y : Y)
    (f : F) : ℝ :=
  (1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (y - Λ f)‖ ^ 2

theorem regObjective_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (y : Y)
    (f : F) :
    regObjective T U Λ σ y f = (1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (y - Λ f)‖ ^ 2 := by
  unfold regObjective; rfl

theorem regObjective_nonneg (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (y : Y) (f : F) :
    0 ≤ regObjective T U Λ σ y f := by
  rw [regObjective_def]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hσ.2) (sq_nonneg _))
    (mul_nonneg hσ.1 (sq_nonneg _))

/-- Predicate asserting that `f₀` minimizes the regularized objective (`\eqref{RegProg}`). -/
def IsRegMinimizer (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (y : Y)
    (f₀ : F) : Prop :=
  ∀ f : F, (1 - σ) * ‖T f₀‖ ^ 2 + σ * ‖U (y - Λ f₀)‖ ^ 2 ≤
    (1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (y - Λ f)‖ ^ 2

theorem isRegMinimizer_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (y : Y)
    (f₀ : F) :
    IsRegMinimizer T U Λ σ y f₀ ↔
      ∀ f : F, regObjective T U Λ σ y f₀ ≤ regObjective T U Λ σ y f := by
  unfold IsRegMinimizer regObjective; exact Iff.rfl

private lemma regObjective_add_smul (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (σ : ℝ) (y : Y) (f₀ w : F) (t : ℝ) :
    regObjective T U Λ σ y (f₀ + t • w) =
      regObjective T U Λ σ y f₀ +
        2 * t * ((1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ) +
        t ^ 2 * ((1 - σ) * ‖T w‖ ^ 2 + σ * ‖U (Λ w)‖ ^ 2) := by
  rw [regObjective_def, regObjective_def]
  have hT : ‖T (f₀ + t • w)‖ ^ 2 =
      ‖T f₀‖ ^ 2 + 2 * t * ⟪T f₀, T w⟫_ℝ + t ^ 2 * ‖T w‖ ^ 2 := by
    rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hUsub : U (y - Λ (f₀ + t • w)) = U (y - Λ f₀) - t • U (Λ w) := by
    rw [map_add, map_smul, sub_add_eq_sub_sub, map_sub, map_smul]
  have hU : ‖U (y - Λ (f₀ + t • w))‖ ^ 2 =
      ‖U (y - Λ f₀)‖ ^ 2 - 2 * t * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ + t ^ 2 * ‖U (Λ w)‖ ^ 2 := by
    rw [hUsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hT, hU]; ring

/-- First-order Euler-Lagrange characterization of `IsRegMinimizer` for `σ ∈ [0, 1]`. -/
theorem isRegMinimizer_iff_eulerLagrange (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (y : Y) (f₀ : F) :
    IsRegMinimizer T U Λ σ y f₀ ↔
      ∀ w : F, (1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ = 0 := by
  rw [isRegMinimizer_def]
  constructor
  · intro hmin w
    let A : ℝ := (1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ
    let Q : ℝ := (1 - σ) * ‖T w‖ ^ 2 + σ * ‖U (Λ w)‖ ^ 2
    have hQ : 0 ≤ Q :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hσ.2) (sq_nonneg _)) (mul_nonneg hσ.1 (sq_nonneg _))
    by_contra hA
    let t : ℝ := -A / (Q + 1)
    have hle := hmin (f₀ + t • w)
    rw [regObjective_add_smul] at hle
    have hneg : 2 * t * A + t ^ 2 * Q < 0 := by
      have hid : 2 * t * A + t ^ 2 * Q = -((A ^ 2 * (Q + 2)) / (Q + 1) ^ 2) := by
        dsimp [t]; field_simp [show Q + 1 ≠ 0 by linarith]; ring
      rw [hid, neg_lt_zero]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hA) (by linarith)) (by positivity)
    linarith
  · intro hEL f
    have heq : f = f₀ + (1 : ℝ) • (f - f₀) := by simp
    rw [heq, regObjective_add_smul, hEL (f - f₀), mul_zero, add_zero, one_pow, one_mul]
    have hQ : 0 ≤ (1 - σ) * ‖T (f - f₀)‖ ^ 2 + σ * ‖U (Λ (f - f₀))‖ ^ 2 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hσ.2) (sq_nonneg _)) (mul_nonneg hσ.1 (sq_nonneg _))
    linarith

/-- Normal-equation equivalence on complete Hilbert spaces. -/
theorem eulerLagrange_iff_normalEq
    [CompleteSpace F] [CompleteSpace Y] [CompleteSpace H₁] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (y : Y) (f₀ : F) :
    (∀ w : F, (1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ = 0) ↔
      ((1 - σ) • (T.adjoint ∘L T) + σ • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ)) f₀ =
        σ • (Λ.adjoint (U.adjoint (U y))) := by
  have hinner : ∀ w : F,
      ⟪((1 - σ) • (T.adjoint ∘L T) + σ • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ)) f₀ -
          σ • (Λ.adjoint (U.adjoint (U y))), w⟫_ℝ =
        (1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ := fun w ↦ by
    simp only [inner_sub_left, add_apply, smul_apply, inner_add_left, inner_smul_left,
      starRingEnd_apply, star_trivial, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_left]
    ring
  constructor
  · intro h
    rw [← sub_eq_zero]
    exact ext_inner_right ℝ fun w ↦ by rw [inner_zero_left]; exact (hinner w).trans (h w)
  · intro h w
    rw [← hinner w, h, sub_self, inner_zero_left]

/-- Finite-dimensional coercivity from trivial joint kernel `ker T ⊓ ker (U ∘ Λ) = ⊥`
(Footnote 5, L1657). -/
theorem exists_coercive_of_finiteDimensional [FiniteDimensional ℝ F]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (U.comp Λ).toLinearMap = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖ := by
  by_cases hsub : Subsingleton F
  · refine ⟨1, one_pos, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0, norm_zero, mul_zero]
    exact le_max_of_le_left (norm_nonneg _)
  · have hnt : Nontrivial F := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : F)
    let u₀ : F := ‖x₀‖⁻¹ • x₀
    have hu₀ : u₀ ∈ Metric.sphere (0 : F) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    let φ : F → ℝ := fun f ↦ max ‖T f‖ ‖U (Λ f)‖
    have hcont : Continuous φ := (T.continuous.norm).max ((U.comp Λ).continuous.norm)
    obtain ⟨f₀, hf₀, hmin⟩ :=
      (isCompact_sphere (0 : F) 1).exists_isMinOn ⟨u₀, hu₀⟩ hcont.continuousOn
    have hf₀_norm : ‖f₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf₀
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hf₀_norm; norm_num at hf₀_norm
    have hφ_pos : 0 < φ f₀ := by
      by_contra hle; push Not at hle
      have hT0 : T f₀ = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
      have hU0 : (U.comp Λ) f₀ = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
      have hmem : f₀ ∈ LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (U.comp Λ).toLinearMap :=
        ⟨hT0, hU0⟩
      rw [hker, Submodule.mem_bot] at hmem
      exact hf₀_ne hmem
    refine ⟨φ f₀, hφ_pos, fun f ↦ ?_⟩
    by_cases hf : f = 0
    · subst hf; simp only [norm_zero, mul_zero]; exact le_max_of_le_left (norm_nonneg _)
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      let g : F := ‖f‖⁻¹ • f
      have hg : g ∈ Metric.sphere (0 : F) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hf_pos.ne']
      have hle : φ f₀ ≤ ‖f‖⁻¹ * φ f := by
        have h1 : φ f₀ ≤ φ g := hmin hg
        have hscale : φ g = ‖f‖⁻¹ * φ f := by
          simp only [φ, g, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
          exact (mul_max_of_nonneg _ _ (inv_nonneg.mpr hf_pos.le)).symm
        rwa [hscale] at h1
      calc φ f₀ * ‖f‖ ≤ (‖f‖⁻¹ * φ f) * ‖f‖ := mul_le_mul_of_nonneg_right hle hf_pos.le
        _ = φ f := by rw [mul_assoc, mul_comm (φ f), ← mul_assoc, inv_mul_cancel₀ hf_pos.ne',
            one_mul]

section HilbertRegularization

variable [CompleteSpace F] [CompleteSpace Y] [CompleteSpace H₁] [CompleteSpace H₂]

/-- Self-adjoint regularization operator `(1 - σ) T^* T + σ Λ^* U^* U Λ`. -/
def regOp (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) : F →L[ℝ] F :=
  (1 - σ) • (T.adjoint ∘L T) + σ • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ)

theorem regOp_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) :
    regOp T U Λ σ = (1 - σ) • (T.adjoint ∘L T) + σ • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ) := by
  unfold regOp; rfl

@[simp]
theorem regOp_apply (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) (f : F) :
    regOp T U Λ σ f =
      (1 - σ) • T.adjoint (T f) + σ • Λ.adjoint (U.adjoint (U (Λ f))) := by
  unfold regOp; rfl

private lemma regOp_inner (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ)
    (u v : F) :
    ⟪regOp T U Λ σ u, v⟫_ℝ = (1 - σ) * ⟪T u, T v⟫_ℝ + σ * ⟪U (Λ u), U (Λ v)⟫_ℝ := by
  rw [regOp_apply, inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply,
    starRingEnd_apply, star_trivial, star_trivial, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

private def regOpBilin (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ) :
    F →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪regOp T U Λ σ u, v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ inner_add_right _ _ _
          map_smul' := fun r v ↦ by simp [inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add, inner_add_left]
      map_smul' := fun r u ↦ by
        ext v
        change ⟪regOp T U Λ σ (r • u), v⟫_ℝ = r * ⟪regOp T U Λ σ u, v⟫_ℝ
        rw [map_smul, inner_smul_left, starRingEnd_apply, star_trivial] }
    ‖regOp T U Λ σ‖
    fun u v ↦ by
      calc ‖⟪regOp T U Λ σ u, v⟫_ℝ‖
        _ ≤ ‖regOp T U Λ σ u‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (‖regOp T U Λ σ‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((regOp T U Λ σ).le_opNorm u) (norm_nonneg v)
        _ = ‖regOp T U Λ σ‖ * ‖u‖ * ‖v‖ := by ring

private lemma regOpBilin_apply (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (σ : ℝ)
    (u v : F) :
    regOpBilin T U Λ σ u v = ⟪regOp T U Λ σ u, v⟫_ℝ := by
  unfold regOpBilin; rfl

private lemma isCoercive_regOpBilin (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    IsCoercive (regOpBilin T U Λ σ) := by
  obtain ⟨δ, hδ, hbound⟩ := hcoerc
  let c : ℝ := min (1 - σ) σ
  have hc : 0 < c := lt_min (sub_pos.mpr hσ.2) hσ.1
  refine ⟨c * δ ^ 2, mul_pos hc (sq_pos_of_ne_zero hδ.ne'), fun f ↦ ?_⟩
  rw [regOpBilin_apply, regOp_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hsq1 : δ ^ 2 * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 + ‖U (Λ f)‖ ^ 2 := by
    have hmax_nn : 0 ≤ max ‖T f‖ ‖U (Λ f)‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    have h2 : (δ * ‖f‖) ^ 2 ≤ (max ‖T f‖ ‖U (Λ f)‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hδ.le (norm_nonneg f)]) (hbound f)
    have hmax : (max ‖T f‖ ‖U (Λ f)‖) ^ 2 ≤ ‖T f‖ ^ 2 + ‖U (Λ f)‖ ^ 2 := by
      rcases le_total ‖T f‖ ‖U (Λ f)‖ with hle | hle
      · rw [max_eq_right hle]; linarith [sq_nonneg ‖T f‖]
      · rw [max_eq_left hle]; linarith [sq_nonneg ‖U (Λ f)‖]
    linarith [show (δ * ‖f‖) ^ 2 = δ ^ 2 * ‖f‖ ^ 2 by ring]
  have hsq2 : c * (‖T f‖ ^ 2 + ‖U (Λ f)‖ ^ 2) ≤ (1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (Λ f)‖ ^ 2 := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  calc c * δ ^ 2 * ‖f‖ * ‖f‖ = c * (δ ^ 2 * ‖f‖ ^ 2) := by ring
    _ ≤ c * (‖T f‖ ^ 2 + ‖U (Λ f)‖ ^ 2) := mul_le_mul_of_nonneg_left hsq1 hc.le
    _ ≤ (1 - σ) * ‖T f‖ ^ 2 + σ * ‖U (Λ f)‖ ^ 2 := hsq2

/-- Continuous linear equivalence `[(1 - σ) T^* T + σ Λ^* U^* U Λ] : F ≃L[ℝ] F` via
Lax–Milgram under Footnote 5 coercivity on arbitrary Hilbert spaces (`\eqref{RegProg}`). -/
def regOpEquiv (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) : F ≃L[ℝ] F :=
  (isCoercive_regOpBilin T U Λ hcoerc hσ).continuousLinearEquivOfBilin

theorem regOpEquiv_toContinuousLinearMap (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (regOpEquiv T U Λ hcoerc hσ : F →L[ℝ] F) = regOp T U Λ σ := by
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe]
  unfold regOpEquiv
  rw [(isCoercive_regOpBilin T U Λ hcoerc hσ).continuousLinearEquivOfBilin_apply v w,
    regOpBilin_apply]

@[simp]
theorem regOpEquiv_apply (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (v : F) :
    regOpEquiv T U Λ hcoerc hσ v = regOp T U Λ σ v :=
  congrArg (fun (L : F →L[ℝ] F) ↦ L v) (regOpEquiv_toContinuousLinearMap T U Λ hcoerc hσ)

/-- Continuous linear regularization map
`Δ^σ = [(1 - σ) T^* T + σ Λ^* U^* U Λ]⁻¹ σ Λ^* U^* U` (`\eqref{RegProg}`, L1395–1404). -/
def regMap (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) : Y →L[ℝ] F :=
  (regOpEquiv T U Λ hcoerc hσ).symm.toContinuousLinearMap.comp
    (σ • (Λ.adjoint ∘L U.adjoint ∘L U))

theorem regMap_def (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    regMap T U Λ hcoerc hσ =
      (regOpEquiv T U Λ hcoerc hσ).symm.toContinuousLinearMap.comp
        (σ • (Λ.adjoint ∘L U.adjoint ∘L U)) := by
  unfold regMap; rfl

/-- `regMap` satisfies the normal equation `regOp T U Λ σ (regMap ... y) = σ • Λ^* U^* U y`. -/
theorem regOp_regMap_apply (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (y : Y) :
    regOp T U Λ σ (regMap T U Λ hcoerc hσ y) = σ • (Λ.adjoint (U.adjoint (U y))) := by
  rw [← regOpEquiv_apply T U Λ hcoerc hσ, regMap_def]; simp

/-- `regMap T U Λ hcoerc hσ y` minimizes the regularized objective (`\eqref{RegProg}`). -/
theorem isRegMinimizer_regMap (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (y : Y) :
    IsRegMinimizer T U Λ σ y (regMap T U Λ hcoerc hσ y) := by
  rw [isRegMinimizer_iff_eulerLagrange T U Λ ⟨hσ.1.le, hσ.2.le⟩ y,
    eulerLagrange_iff_normalEq T U Λ σ y, ← regOp_def]
  exact regOp_regMap_apply T U Λ hcoerc hσ y

/-- Uniqueness of the regularized minimizer under coercivity (`σ ∈ (0, 1)`). -/
theorem eq_regMap_of_isRegMinimizer (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) {y : Y} {f₀ : F}
    (hf₀ : IsRegMinimizer T U Λ σ y f₀) :
    f₀ = regMap T U Λ hcoerc hσ y := by
  rw [isRegMinimizer_iff_eulerLagrange T U Λ ⟨hσ.1.le, hσ.2.le⟩ y,
    eulerLagrange_iff_normalEq T U Λ σ y, ← regOp_def] at hf₀
  apply (regOpEquiv T U Λ hcoerc hσ).injective
  rw [regOpEquiv_apply, regOpEquiv_apply, hf₀, regOp_regMap_apply]

end HilbertRegularization

/-- Universal lower bound in `[0, ∞]` for ANY (possibly nonlinear) recovery map `Δ : Y → G`:
`‖Γ f‖ ≤ recoveryError` whenever `‖T f‖ ≤ 1` and `‖U (Λ f)‖ ≤ 1`. -/
theorem ofReal_norm_le_recoveryError (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G) {f : F} (hf : ‖T f‖ ≤ 1) (hΛ : ‖U (Λ f)‖ ≤ 1) :
    ENNReal.ofReal ‖Γ f‖ ≤
      NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
  have hmem1 : (f, -Λ f) ∈ compoundModelSet T U := ⟨hf, by simpa [map_neg, norm_neg] using hΛ⟩
  have hmem2 : (-f, Λ f) ∈ compoundModelSet T U := ⟨by simpa [map_neg, norm_neg] using hf, hΛ⟩
  have hle1 : edist (Γ f) (Δ 0) ≤
      NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
    rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
    simpa [compoundInfoMap_apply, compoundTargetMap_apply] using le_iSup₂ (f := fun p _ ↦
      edist (compoundTargetMap Y Γ p) (Δ (compoundInfoMap Λ p))) (f, -Λ f) hmem1
  have hle2 : edist (Δ 0) (-Γ f) ≤
      NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
    rw [edist_comm, NumericalAnalysis.OptimalRecovery.recoveryError_def]
    simpa [compoundInfoMap_apply, compoundTargetMap_apply] using le_iSup₂ (f := fun p _ ↦
      edist (compoundTargetMap Y Γ p) (Δ (compoundInfoMap Λ p))) (-f, Λ f) hmem2
  have h2 : 2 * ENNReal.ofReal ‖Γ f‖ = edist (Γ f) (-Γ f) := by
    rw [edist_dist, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (Γ f), norm_smul,
      Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have htri : 2 * ENNReal.ofReal ‖Γ f‖ ≤
      2 * NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
    calc 2 * ENNReal.ofReal ‖Γ f‖ = edist (Γ f) (-Γ f) := h2
      _ ≤ edist (Γ f) (Δ 0) + edist (Δ 0) (-Γ f) := edist_triangle _ _ _
      _ ≤ _ := add_le_add hle1 hle2
      _ = 2 * _ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp htri

/-- Real-valued universal lower bound for any bounded recovery map `Δ : Y → G`. -/
theorem norm_le_inaccurateGWCE_of_bddAbove (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G)
    (hbdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖})
    {f : F} (hf : ‖T f‖ ≤ 1) (hΛ : ‖U (Λ f)‖ ≤ 1) :
    ‖Γ f‖ ≤ inaccurateGWCE T U Λ Γ Δ := by
  have hle := ofReal_norm_le_recoveryError T U Λ Γ Δ hf hΛ
  rw [← ofReal_inaccurateGWCE_of_bddAbove T U Λ Γ Δ hbdd] at hle
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (inaccurateGWCE_nonneg _ _ _ _ _)] at htr

/-- **Hilbert-space energy identity** (key upper bound for `\eqref{NoisyMGWCEGamma}` and
`\eqref{MinGWCEasSDP}`): if `‖Γ h‖ ^ 2 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2` for all `h` and
`f₀` satisfies the `(a, b)`-weighted Euler-Lagrange equation at `y = Λ f + e`, then
`‖Γ (f - f₀)‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2`. -/
theorem sq_norm_sub_le_of_eulerLagrange
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ h : F, ‖Γ h‖ ^ 2 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2)
    {y : Y} {f₀ f : F} {e : Y} (hy : y = Λ f + e)
    (hEL : ∀ w : F, a * ⟪T f₀, T w⟫_ℝ - b * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ = 0) :
    ‖Γ (f - f₀)‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 := by
  have hT_exp : ‖T f‖ ^ 2 =
      ‖T f₀‖ ^ 2 + 2 * ⟪T f₀, T (f - f₀)⟫_ℝ + ‖T (f - f₀)‖ ^ 2 := by
    have hsplit : T f = T f₀ + T (f - f₀) := by rw [← map_add, add_sub_cancel]
    conv_lhs => rw [hsplit, norm_add_sq_real]
  have hU_exp : ‖U e‖ ^ 2 =
      ‖U (y - Λ f₀)‖ ^ 2 - 2 * ⟪U (y - Λ f₀), U (Λ (f - f₀))⟫_ℝ + ‖U (Λ (f - f₀))‖ ^ 2 := by
    have hsplit : U e = U (y - Λ f₀) - U (Λ (f - f₀)) := by
      rw [show e = (y - Λ f₀) - Λ (f - f₀) by rw [hy, map_sub]; abel, map_sub]
    rw [hsplit, norm_sub_sq_real]
  have hid : a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 =
      (a * ‖T (f - f₀)‖ ^ 2 + b * ‖U (Λ (f - f₀))‖ ^ 2) +
        (a * ‖T f₀‖ ^ 2 + b * ‖U (y - Λ f₀)‖ ^ 2) +
        2 * (a * ⟪T f₀, T (f - f₀)⟫_ℝ - b * ⟪U (y - Λ f₀), U (Λ (f - f₀))⟫_ℝ) := by
    rw [hT_exp, hU_exp]; ring
  have hnn : 0 ≤ a * ‖T f₀‖ ^ 2 + b * ‖U (y - Λ f₀)‖ ^ 2 :=
    add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  have hcross := hEL (f - f₀)
  linarith [hquad (f - f₀)]

/-- Boundedness of the primal constrained supremum under coercivity. -/
theorem bddAbove_sq_norm_comp_of_coercive
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖) :
    BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2} := by
  obtain ⟨δ, hδ, hbound⟩ := hcoerc
  refine ⟨(‖Γ‖ / δ) ^ 2, ?_⟩
  rintro r ⟨f, hfT, hfU, rfl⟩
  have hf_le : ‖f‖ ≤ 1 / δ := (le_div_iff₀' hδ).mpr ((hbound f).trans
    (max_le ((sq_le_one_iff₀ (norm_nonneg _)).mp hfT) ((sq_le_one_iff₀ (norm_nonneg _)).mp hfU)))
  have hG_le : ‖Γ f‖ ≤ ‖Γ‖ / δ := by
    calc ‖Γ f‖ ≤ ‖Γ‖ * ‖f‖ := Γ.le_opNorm f
      _ ≤ ‖Γ‖ * (1 / δ) := mul_le_mul_of_nonneg_left hf_le (norm_nonneg Γ)
      _ = ‖Γ‖ / δ := by ring
  exact sq_le_sq' (by linarith [norm_nonneg (Γ f), div_nonneg (norm_nonneg Γ) hδ.le]) hG_le

section OptimalRecoveryTheorems

variable [CompleteSpace F] [CompleteSpace Y] [CompleteSpace H₁] [CompleteSpace H₂]

private lemma recoveryError_regMap_le_of_quad
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hquad : ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2) :
    let σ : ℝ := b / (a + b)
    have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U)
        (Γ.comp (regMap T U Λ hcoerc hσ)) ≤
      ENNReal.ofReal (Real.sqrt (a + b)) := by
  intro σ hσ
  rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
  refine iSup₂_le fun ⟨f, e⟩ ⟨hf, he⟩ ↦ ?_
  have hEL : ∀ w : F,
      a * ⟪T (regMap T U Λ hcoerc hσ (Λ f + e)), T w⟫_ℝ -
        b * ⟪U ((Λ f + e) - Λ (regMap T U Λ hcoerc hσ (Λ f + e))), U (Λ w)⟫_ℝ = 0 := fun w ↦ by
    have h0 := (isRegMinimizer_iff_eulerLagrange T U Λ ⟨hσ.1.le, hσ.2.le⟩ (Λ f + e)
      (regMap T U Λ hcoerc hσ (Λ f + e))).mp (isRegMinimizer_regMap T U Λ hcoerc hσ (Λ f + e)) w
    have ha_eq : (a + b) * (1 - σ) = a := by
      dsimp [σ]; field_simp [show a + b ≠ 0 by linarith]; ring
    have hb_eq : (a + b) * σ = b := by dsimp [σ]; field_simp [show a + b ≠ 0 by linarith]
    calc a * ⟪T (regMap T U Λ hcoerc hσ (Λ f + e)), T w⟫_ℝ -
          b * ⟪U ((Λ f + e) - Λ (regMap T U Λ hcoerc hσ (Λ f + e))), U (Λ w)⟫_ℝ
      _ = (a + b) * ((1 - σ) * ⟪T (regMap T U Λ hcoerc hσ (Λ f + e)), T w⟫_ℝ -
            σ * ⟪U ((Λ f + e) - Λ (regMap T U Λ hcoerc hσ (Λ f + e))), U (Λ w)⟫_ℝ) := by
          rw [mul_sub, ← mul_assoc, ha_eq, ← mul_assoc, hb_eq]
      _ = 0 := by rw [h0, mul_zero]
  have hsq := sq_norm_sub_le_of_eulerLagrange T U Λ Γ ha.le hb.le hquad rfl hEL
  have hsub_le : ‖Γ f - (Γ.comp (regMap T U Λ hcoerc hσ)) (Λ f + e)‖ ^ 2 ≤ a + b := by
    rw [show Γ f - (Γ.comp (regMap T U Λ hcoerc hσ)) (Λ f + e) =
      Γ (f - regMap T U Λ hcoerc hσ (Λ f + e)) by simp [map_sub]]
    calc ‖Γ (f - regMap T U Λ hcoerc hσ (Λ f + e))‖ ^ 2
      _ ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 := hsq
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left ((sq_le_one_iff₀ (norm_nonneg _)).mpr hf) ha.le)
          (mul_le_mul_of_nonneg_left ((sq_le_one_iff₀ (norm_nonneg _)).mpr he) hb.le)
      _ = a + b := by ring
  rw [edist_dist, dist_eq_norm, compoundTargetMap_apply, compoundInfoMap_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖Γ f - (Γ.comp (regMap T U Λ hcoerc hσ)) (Λ f + e)‖
    _ = Real.sqrt (‖Γ f - (Γ.comp (regMap T U Λ hcoerc hσ)) (Λ f + e)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt hsub_le

/-- **Minimized global worst-case error SDP identity (`\label{MinGWCEasSDP}`, L1429–1435)**:
under Footnote 5 coercivity, the intrinsic recovery error equals `Real.sqrt` of the S-procedure
dual infimum, and the squared real intrinsic recovery error equals that infimum. -/
theorem intrinsicRecoveryError_compound_eq_ofReal
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖) :
    NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) =
      ENNReal.ofReal (Real.sqrt (sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2})) := by
  set D := {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
    ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2}
  set P := {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2}
  have hBdd := bddAbove_sq_norm_comp_of_coercive T U Λ Γ hcoerc
  have hleast : IsLeast D (sSup P) :=
    isLeast_sProcedure_two_sq_norm_comp T.toLinearMap U.toLinearMap Λ.toLinearMap Γ.toLinearMap
      hBdd
  have hsInf_eq : sInf D = sSup P := hleast.csInf_eq
  have hP_ne : P.Nonempty := ⟨0, 0, by simp, by simp, by simp⟩
  have hsInf_nn : 0 ≤ sInf D := by
    rw [hsInf_eq]; exact (sq_nonneg ‖Γ 0‖).trans (le_csSup hBdd ⟨0, by simp, by simp, by simp⟩)
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨a, b, ha, hb, hs_eq, hquad⟩ := hleast.1
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let δ' : ℝ := (ε : ℝ) ^ 2 / 2
    have hδ' : 0 < δ' := by positivity
    have hquad' : ∀ f : F,
        ‖Γ f‖ ^ 2 ≤ (a + δ') * ‖T f‖ ^ 2 + (b + δ') * ‖U (Λ f)‖ ^ 2 := fun f ↦ by
      have h0 := hquad f
      linarith [mul_nonneg hδ'.le (sq_nonneg ‖T f‖), mul_nonneg hδ'.le (sq_nonneg ‖U (Λ f)‖)]
    let σ' : ℝ := (b + δ') / ((a + δ') + (b + δ'))
    have herr := recoveryError_regMap_le_of_quad T U Λ Γ hcoerc (by linarith) (by linarith) hquad'
    have hintr := (NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_le_recoveryError
      (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) _).trans herr
    have hsqrt : Real.sqrt ((a + δ') + (b + δ')) ≤ Real.sqrt (sInf D) + (ε : ℝ) := by
      have heq_ab : a + b = sInf D := hs_eq.symm.trans hsInf_eq.symm
      rw [show (a + δ') + (b + δ') = sInf D + (ε : ℝ) ^ 2 by dsimp [δ']; linarith]
      have hsq : Real.sqrt (sInf D + (ε : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt (sInf D) + (ε : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hsInf_nn]
        nlinarith [Real.sqrt_nonneg (sInf D), hε_pos]
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
    have h_add : ENNReal.ofReal (Real.sqrt (sInf D) + (ε : ℝ)) =
        ENNReal.ofReal (Real.sqrt (sInf D)) + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) hε_pos.le, ENNReal.ofReal_coe_nnreal]
    exact hintr.trans ((ENNReal.ofReal_le_ofReal hsqrt).trans h_add.le)
  · rw [NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_def]
    refine le_iInf fun Δ ↦ ?_
    have hsub : ∀ r ∈ P, ENNReal.ofReal (Real.sqrt r) ≤
        NumericalAnalysis.OptimalRecovery.recoveryError
          (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ := by
      rintro r ⟨f, hfT, hfU, rfl⟩
      rw [Real.sqrt_sq (norm_nonneg _)]
      exact ofReal_norm_le_recoveryError T U Λ Γ Δ
        ((sq_le_one_iff₀ (norm_nonneg _)).mp hfT) ((sq_le_one_iff₀ (norm_nonneg _)).mp hfU)
    by_cases htop : NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ = ⊤
    · rw [htop]; exact le_top
    · set R := (NumericalAnalysis.OptimalRecovery.recoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ).toReal
      have hsSup_le : sInf D ≤ R ^ 2 := by
        rw [hsInf_eq]
        refine csSup_le hP_ne fun r hr ↦ ?_
        have h1 := ENNReal.toReal_mono htop (hsub r hr)
        obtain ⟨f, _, _, rfl⟩ := hr
        rw [Real.sqrt_sq (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)] at h1
        exact sq_le_sq' (by linarith [norm_nonneg (Γ f)]) h1
      calc ENNReal.ofReal (Real.sqrt (sInf D))
        _ ≤ ENNReal.ofReal (Real.sqrt (R ^ 2)) :=
            ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsSup_le)
        _ = ENNReal.ofReal R := by rw [Real.sqrt_sq ENNReal.toReal_nonneg]
        _ = _ := ENNReal.ofReal_toReal htop

/-- Real squared form of `\eqref{MinGWCEasSDP}` (L1429–1435). -/
theorem realIntrinsicRecoveryError_compound_sq_eq_sInf
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖) :
    (NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U)) ^ 2 =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2} := by
  have hBdd := bddAbove_sq_norm_comp_of_coercive T U Λ Γ hcoerc
  have hleast := isLeast_sProcedure_two_sq_norm_comp
    T.toLinearMap U.toLinearMap Λ.toLinearMap Γ.toLinearMap hBdd
  have hsInf_eq : sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2} =
      sSup {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2} := by
    simpa using hleast.csInf_eq
  have hsInf_nn : 0 ≤ sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2} := by
    rw [hsInf_eq]; exact (sq_nonneg ‖Γ 0‖).trans (le_csSup hBdd ⟨0, by simp, by simp, by simp⟩)
  rw [NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError_def,
    intrinsicRecoveryError_compound_eq_ofReal T U Λ Γ hcoerc,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hsInf_nn]

/-- **Global optimality of `Γ ∘ Δ^{σ♯}` (`\label{NoisyMGWCEGamma}`, L1412–1420)**: when the
optimal multipliers `(a♯, b♯)` satisfy `0 < a♯` and `0 < b♯`, setting `σ♯ = b♯ / (a♯ + b♯)` yields
a globally optimal recovery map `Γ ∘ Δ^{σ♯}` attaining `(inaccurateGWCE ...)^2 = a♯ + b♯`. -/
theorem isOptimalRecovery_regMap_of_isLeast
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hleast : IsLeast
      {s : ℝ | ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ s = a' + b' ∧
        ∀ f : F, ‖Γ f‖ ^ 2 ≤ a' * ‖T f‖ ^ 2 + b' * ‖U (Λ f)‖ ^ 2}
      (a + b))
    (hquad : ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2) :
    let σ : ℝ := b / (a + b)
    have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U)
        (Γ.comp (regMap T U Λ hcoerc hσ)) ∧
      (inaccurateGWCE T U Λ Γ (Γ.comp (regMap T U Λ hcoerc hσ))) ^ 2 = a + b := by
  intro σ hσ
  have herr_le := recoveryError_regMap_le_of_quad T U Λ Γ hcoerc ha hb hquad
  have hintr := intrinsicRecoveryError_compound_eq_ofReal T U Λ Γ hcoerc
  rw [hleast.csInf_eq] at hintr
  have hopt : NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
      (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U)
      (Γ.comp (regMap T U Λ hcoerc hσ)) :=
    NumericalAnalysis.OptimalRecovery.isOptimalRecovery_iff_le.mpr (hintr ▸ herr_le)
  have hreal : inaccurateGWCE T U Λ Γ (Γ.comp (regMap T U Λ hcoerc hσ)) = Real.sqrt (a + b) := by
    rw [inaccurateGWCE_eq_realRecoveryError,
      NumericalAnalysis.OptimalRecovery.realRecoveryError_def, hopt, hintr,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact ⟨hopt, by rw [hreal, Real.sq_sqrt (by linarith)]⟩

end OptimalRecoveryTheorems

end Regularization

/-! ### 4. Finite-Dimensional Matrix SDP Equivalences (Section 4.1) -/

section MatrixSDP

variable {n m g h₁ h₂ : Type*}

private lemma dot_transpose_mul_mulVec [Fintype n] [Fintype m] [Fintype g]
    (X : Matrix g n ℝ) (Y : Matrix g m ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (Xᵀ * Y) *ᵥ v = (X *ᵥ u) ⬝ᵥ (Y *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma norm_sq_matCLM_eq_dotProduct [Fintype n] [DecidableEq n] [Fintype h₁]
    (M : Matrix h₁ n ℝ) (x : EuclideanSpace ℝ n) :
    ‖matCLM M x‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
  rw [matCLM_apply, ← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply]
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ x.ofLp), WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]; simp [dotProduct, sq]
  rw [hinner, dot_transpose_mul_mulVec]

private lemma matCLM_sub_comp_apply [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype g] (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ)
    (f : EuclideanSpace ℝ n) :
    (matCLM Γ - (matCLM Δ).comp (matCLM Λ)) f = matCLM (Γ - Δ * Λ) f := by
  ext i
  simp only [sub_apply, ContinuousLinearMap.comp_apply, matCLM_apply,
    Matrix.toLpLin_apply, PiLp.sub_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  rfl

/-- **Finite-dimensional block PSD equivalence for fixed linear `(GWCE-lin)` (L1365–1382)**:
on `EuclideanSpace`, the product-space multiplier bound holds for all `(f, e)` if and only if
the `(n ⊕ m) × (n ⊕ m)` block matrix difference is positive semidefinite. -/
theorem forall_sq_norm_prod_le_iff_fromBlocks_posSemidef [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ)
    (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ) (a b : ℝ) :
    (∀ (f : EuclideanSpace ℝ n) (e : EuclideanSpace ℝ m),
        ‖(matCLM Γ - (matCLM Δ).comp (matCLM Λ)) f - matCLM Δ e‖ ^ 2 ≤
          a * ‖matCLM T f‖ ^ 2 + b * ‖matCLM U e‖ ^ 2) ↔
      (Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U)) -
        Matrix.fromBlocks ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) ((Γ - Δ * Λ)ᵀ * Δ)
          (Δᵀ * (Γ - Δ * Λ)) (Δᵀ * Δ)).PosSemidef := by
  let A := Γ - Δ * Λ
  let Lmat := Matrix.fromBlocks (Aᵀ * A) (Aᵀ * Δ) (Δᵀ * A) (Δᵀ * Δ)
  let Rmat := Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U))
  have hL_symm : Lmat.IsSymm := Matrix.IsSymm.fromBlocks
    (by rw [IsSymm, transpose_mul, transpose_transpose])
    (by rw [transpose_mul, transpose_transpose])
    (by rw [IsSymm, transpose_mul, transpose_transpose])
  have hR_symm : Rmat.IsSymm := Matrix.IsSymm.fromBlocks
    (by rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose])
    transpose_zero
    (by rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose])
  have hD_symm : (Rmat - Lmat).IsSymm := hR_symm.sub hL_symm
  have hquad_L : ∀ (u : n → ℝ) (v : m → ℝ),
      (u ⊕ᵥ v) ⬝ᵥ Lmat *ᵥ (u ⊕ᵥ v) =
        ‖matCLM A (WithLp.toLp 2 u) + matCLM Δ (WithLp.toLp 2 v)‖ ^ 2 := fun u v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [matCLM_apply, Matrix.toLpLin_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
    have hl : (u ⊕ᵥ v) ∘ Sum.inl = u := rfl
    have hr : (u ⊕ᵥ v) ∘ Sum.inr = v := rfl
    have hdot : (∑ i : g, ((A *ᵥ u) i + (Δ *ᵥ v) i) * ((A *ᵥ u) i + (Δ *ᵥ v) i)) =
        (A *ᵥ u) ⬝ᵥ (A *ᵥ u) + (A *ᵥ u) ⬝ᵥ (Δ *ᵥ v) +
          (Δ *ᵥ v) ⬝ᵥ (A *ᵥ u) + (Δ *ᵥ v) ⬝ᵥ (Δ *ᵥ v) := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, fromBlocks_mulVec, sumElim_dotProduct_sumElim, hl, hr, dotProduct_add,
      dotProduct_add, dot_transpose_mul_mulVec, dot_transpose_mul_mulVec,
      dot_transpose_mul_mulVec, dot_transpose_mul_mulVec]
    ring
  have hquad_R : ∀ (u : n → ℝ) (v : m → ℝ),
      (u ⊕ᵥ v) ⬝ᵥ Rmat *ᵥ (u ⊕ᵥ v) =
        a * ‖matCLM T (WithLp.toLp 2 u)‖ ^ 2 + b * ‖matCLM U (WithLp.toLp 2 v)‖ ^ 2 := fun u v ↦ by
    have hl : (u ⊕ᵥ v) ∘ Sum.inl = u := rfl
    have hr : (u ⊕ᵥ v) ∘ Sum.inr = v := rfl
    rw [norm_sq_matCLM_eq_dotProduct, norm_sq_matCLM_eq_dotProduct, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, fromBlocks_mulVec, sumElim_dotProduct_sumElim, hl, hr]
    simp only [zero_mulVec, add_zero, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  change _ ↔ (Rmat - Lmat).PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, and_iff_right hD_symm]
  constructor
  · intro h z
    let u : n → ℝ := z ∘ Sum.inl
    let v : m → ℝ := z ∘ Sum.inr
    have hz : z = u ⊕ᵥ v := by ext (i | j) <;> rfl
    have hneg := h (WithLp.toLp 2 u) (-WithLp.toLp 2 v)
    simp only [matCLM_sub_comp_apply, map_neg, sub_neg_eq_add, norm_neg] at hneg
    rw [hz, star_trivial, sub_mulVec, dotProduct_sub, hquad_R u v, hquad_L u v]
    exact sub_nonneg.mpr hneg
  · intro h f e
    have hz := h (f.ofLp ⊕ᵥ (-e.ofLp))
    rw [star_trivial, sub_mulVec, dotProduct_sub, hquad_R f.ofLp (-e.ofLp),
      hquad_L f.ofLp (-e.ofLp), sub_nonneg] at hz
    have hmap : WithLp.toLp 2 (-e.ofLp) = -e := by ext i; rfl
    simp only [WithLp.toLp_ofLp, hmap, map_neg, norm_neg, ← sub_eq_add_neg] at hz
    rw [← matCLM_sub_comp_apply] at hz
    exact hz

/-- Loewner-order version of `forall_sq_norm_prod_le_iff_fromBlocks_posSemidef` (L1370–1381). -/
theorem forall_sq_norm_prod_le_iff_fromBlocks_le [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ)
    (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ) (a b : ℝ) :
    (∀ (f : EuclideanSpace ℝ n) (e : EuclideanSpace ℝ m),
        ‖(matCLM Γ - (matCLM Δ).comp (matCLM Λ)) f - matCLM Δ e‖ ^ 2 ≤
          a * ‖matCLM T f‖ ^ 2 + b * ‖matCLM U e‖ ^ 2) ↔
      Matrix.fromBlocks ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) ((Γ - Δ * Λ)ᵀ * Δ)
          (Δᵀ * (Γ - Δ * Λ)) (Δᵀ * Δ) ≤
        Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U)) := by
  rw [forall_sq_norm_prod_le_iff_fromBlocks_posSemidef, Matrix.le_iff]

/-- **Matrix block SDP formula for fixed linear `(GWCE-lin)` (L1367–1381)** on
`EuclideanSpace`. -/
theorem inaccurateGWCE_matrix_sq_eq_sInf_fromBlocks [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ)
    (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ)
    (hne : {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      Matrix.fromBlocks ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) ((Γ - Δ * Λ)ᵀ * Δ)
          (Δᵀ * (Γ - Δ * Λ)) (Δᵀ * Δ) ≤
        Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U))}.Nonempty) :
    (inaccurateGWCE (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) (matCLM Δ)) ^ 2 =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        Matrix.fromBlocks ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) ((Γ - Δ * Λ)ᵀ * Δ)
            (Δᵀ * (Γ - Δ * Λ)) (Δᵀ * Δ) ≤
          Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U))} := by
  have hset :
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : EuclideanSpace ℝ n) (e : EuclideanSpace ℝ m),
          ‖(matCLM Γ - (matCLM Δ).comp (matCLM Λ)) f - matCLM Δ e‖ ^ 2 ≤
            a * ‖matCLM T f‖ ^ 2 + b * ‖matCLM U e‖ ^ 2} =
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        Matrix.fromBlocks ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) ((Γ - Δ * Λ)ᵀ * Δ)
            (Δᵀ * (Γ - Δ * Λ)) (Δᵀ * Δ) ≤
          Matrix.fromBlocks (a • (Tᵀ * T)) 0 0 (b • (Uᵀ * U))} := by
    ext s
    refine exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall_sq_norm_prod_le_iff_fromBlocks_le T U Λ Γ Δ a b
  rw [← hset]
  exact inaccurateGWCE_sq_eq_sInf_of_linear
    (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) (matCLM Δ) (hset ▸ hne)

/-- **Finite-dimensional Loewner PSD equivalence for `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)`
(L1422–1435)**: on `EuclideanSpace ℝ n`, `‖Γ f‖ ^ 2 ≤ a ‖T f‖ ^ 2 + b ‖U (Λ f)‖ ^ 2` holds
for all `f` if and only if `a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) - Γᵀ * Γ` is positive
semidefinite. -/
theorem forall_sq_norm_comp_le_iff_matrix_posSemidef [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ) (a b : ℝ) :
    (∀ f : EuclideanSpace ℝ n,
        ‖matCLM Γ f‖ ^ 2 ≤ a * ‖matCLM T f‖ ^ 2 + b * ‖matCLM U (matCLM Λ f)‖ ^ 2) ↔
      (a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) - Γᵀ * Γ).PosSemidef := by
  let M : Matrix n n ℝ := a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) - Γᵀ * Γ
  have hsymm : M.IsSymm := by
    have h1 : (a • (Tᵀ * T)).IsSymm := by
      simp only [IsSymm, transpose_smul, transpose_mul, transpose_transpose]
    have h2 : (b • (Λᵀ * (Uᵀ * U) * Λ)).IsSymm := by
      simp only [IsSymm, transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have h3 : (Γᵀ * Γ).IsSymm := by
      simp only [IsSymm, transpose_mul, transpose_transpose]
    exact (h1.add h2).sub h3
  have hUΛ : ∀ f : EuclideanSpace ℝ n,
      ‖matCLM U (matCLM Λ f)‖ ^ 2 = f.ofLp ⬝ᵥ (Λᵀ * (Uᵀ * U) * Λ) *ᵥ f.ofLp := fun f ↦ by
    rw [norm_sq_matCLM_eq_dotProduct U (matCLM Λ f)]
    have hΛ : (matCLM Λ f).ofLp = Λ *ᵥ f.ofLp := by
      rw [matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [hΛ]; symm
    rw [Matrix.mul_assoc Λᵀ, dot_transpose_mul_mulVec, ← Matrix.mulVec_mulVec]
  have hquad : ∀ v : n → ℝ,
      v ⬝ᵥ M *ᵥ v =
        a * ‖matCLM T (WithLp.toLp 2 v)‖ ^ 2 +
          b * ‖matCLM U (matCLM Λ (WithLp.toLp 2 v))‖ ^ 2 -
          ‖matCLM Γ (WithLp.toLp 2 v)‖ ^ 2 := fun v ↦ by
    rw [norm_sq_matCLM_eq_dotProduct T, hUΛ, norm_sq_matCLM_eq_dotProduct Γ, WithLp.ofLp_toLp]
    simp only [M, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  change _ ↔ M.PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, and_iff_right hsymm]
  constructor
  · intro h v
    rw [star_trivial, hquad v]
    exact sub_nonneg.mpr (h (WithLp.toLp 2 v))
  · intro h f
    have hf := h f.ofLp
    rw [star_trivial, hquad f.ofLp, sub_nonneg] at hf
    exact hf

/-- Loewner-order version of `forall_sq_norm_comp_le_iff_matrix_posSemidef` (L1425). -/
theorem forall_sq_norm_comp_le_iff_matrix_le [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ) (a b : ℝ) :
    (∀ f : EuclideanSpace ℝ n,
        ‖matCLM Γ f‖ ^ 2 ≤ a * ‖matCLM T f‖ ^ 2 + b * ‖matCLM U (matCLM Λ f)‖ ^ 2) ↔
      Γᵀ * Γ ≤ a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) := by
  rw [forall_sq_norm_comp_le_iff_matrix_posSemidef, Matrix.le_iff]

/-- **Matrix SDP formula for minimized global worst-case error (`\label{MinGWCEasSDP}`,
L1429–1435)**: under Footnote 5 trivial joint kernel `ker T ⊓ ker (U ∘ Λ) = ⊥`, the squared
real intrinsic recovery error equals the Loewner-matrix SDP infimum. -/
theorem realIntrinsicRecoveryError_compound_matrix_sq_eq_sInf [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ)
    (hker : LinearMap.ker (matCLM T).toLinearMap ⊓
      LinearMap.ker ((matCLM U).comp (matCLM Λ)).toLinearMap = ⊥) :
    (NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
        (compoundTargetMap (EuclideanSpace ℝ m) (matCLM Γ))
        (compoundInfoMap (matCLM Λ))
        (compoundModelSet (matCLM T) (matCLM U))) ^ 2 =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        Γᵀ * Γ ≤ a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ)} := by
  have hcoerc := exists_coercive_of_finiteDimensional (matCLM T) (matCLM U) (matCLM Λ) hker
  rw [realIntrinsicRecoveryError_compound_sq_eq_sInf
    (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) hcoerc]
  congr 1
  ext s
  exact exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_sq_norm_comp_le_iff_matrix_le T U Λ Γ a b

end MatrixSDP

end Papers.arxiv_2609_38749

end
