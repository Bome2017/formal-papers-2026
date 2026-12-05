module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.BMTWeightMatrix
public import Papers.arxiv_2607_28112.ConvolvedSequence
public import Papers.arxiv_2607_28112.UltradiffSpaces
public import Papers.arxiv_2607_28112.UltraTestSpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Mixed (O)-Regularity Conditions and BMT-Space Identifications

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Weight-function equivalence invariance and `[compositionpaper]` Thm 5.14(2) for both
  `ℰ_{[·]}(U)` and `𝒟_{[·]}(U)` (`ultradiff*_bmtMatrixWeight_equiv`,
  `ultraTest*_bmtMatrixWeight_equiv`).
- `[equalitymixedOregular]` Thm 3.2, Prop 4.1, and Thm 5.4 characterizing `HasMatrix*Omega1Var`,
  `HasMatrix*MG1D`, and `ℰ_{[W]}(U) = ℰ_{[ω_W]}(U)` (plus `𝒟_{[·]}`).
- Companion module `ConvolvedMatrix.lean` builds Section 3.2 main results on top of these
  identifications.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 3.2.
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset Function Set TopologicalSpace
open scoped NNReal Topology

noncomputable section MixedOregularImpl

/-! ### Section 1: Weight-Function Equivalence Invariance & `[compositionpaper]` Thm 5.14(2) -/

/-- Direct Legendre–Fenchel conjugate comparison under `ω₂(t) ≤ C * ω₁(t) + C` (`C ≥ 1`). -/
theorem bmtConjugate_le_of_mul_add {ω₁ ω₂ : ℝ → ℝ} (hω₂ : IsBMTWeight ω₂) {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ t ≥ 0, ω₂ t ≤ C * ω₁ t + C) (x : ℝ) :
    bmtConjugate ω₁ x ≤ (1 / C) * bmtConjugate ω₂ (C * x) + 1 := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [bmtConjugate_def]
  refine csSup_le ⟨x * 0 - expPullback ω₁ 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; dsimp only
  have hm := mul_le_mul_of_nonneg_left (hb (Real.exp y) (Real.exp_pos y).le)
    (one_div_pos.mpr hC_pos).le
  rw [mul_add, ← mul_assoc, one_div_mul_cancel hC_pos.ne', one_mul] at hm
  have hconj := mul_le_mul_of_nonneg_left (le_bmtConjugate hω₂ (C * x) hy)
    (one_div_pos.mpr hC_pos).le
  have hmul : (1 / C) * ((C * x) * y - expPullback ω₂ y) =
      x * y - (1 / C) * expPullback ω₂ y := by field_simp [hC_pos.ne']
  rw [expPullback_apply] at hconj hmul ⊢; linarith

/-- Matrix-weight comparison under `ω₂(t) ≤ C * ω₁(t) + C` (`C ≥ 1`). -/
theorem bmtMatrixWeight_le_of_mul_add {ω₁ ω₂ : ℝ → ℝ} (hω₂ : IsBMTWeight ω₂) {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ t ≥ 0, ω₂ t ≤ C * ω₁ t + C) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℕ) :
    bmtMatrixWeight ω₁ ℓ p ≤ Real.exp (1 / ℓ) * bmtMatrixWeight ω₂ (C * ℓ) p := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hx := mul_le_mul_of_nonneg_left
    (bmtConjugate_le_of_mul_add hω₂ hC hb (ℓ * p)) (one_div_pos.mpr hℓ).le
  rw [bmtMatrixWeight_apply, bmtMatrixWeight_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hr : 1 / ℓ + 1 / (C * ℓ) * bmtConjugate ω₂ (C * ℓ * p) =
      1 / ℓ * (1 / C * bmtConjugate ω₂ (C * (ℓ * p)) + 1) := by
    field_simp [hℓ.ne', hC_pos.ne']; ring
  exact hr ▸ hx

private lemma weightFunLe_global {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (hle : WeightFunLe ω₁ ω₂) : ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, ω₂ t ≤ C * ω₁ t + C :=
  (weightFunLe_iff_forall_nonneg (fun _ ht ↦ hω₁.hasOmega0.nonneg ht)
    hω₁.hasOmega0.tendsto_atTop hω₂.hasOmega0.monotoneOn).mp hle

/-- Roumieu step-domination for `WeightFunMatrix` under pointwise `WeightFunLe`. -/
theorem stepDomRoumieu_weightFunMatrix_of_pointwise_le {Ω₁ Ω₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (hle : ∀ ι > 0, WeightFunLe (Ω₁ ι) (Ω₂ ι)) :
    StepDomRoumieu (fun ι ℓ ↦ bmtMatrixWeight (Ω₁ ι) ℓ)
      (fun ι ℓ ↦ bmtMatrixWeight (Ω₂ ι) ℓ) := by
  rw [stepDomRoumieu_iff]; intro ι hι ℓ hℓ
  obtain ⟨C, hC, hb⟩ := weightFunLe_global (h₁ ι hι) (h₂ ι hι) (hle ι hι)
  exact ⟨ι, hι, C * ℓ, mul_pos (lt_of_lt_of_le zero_lt_one hC) hℓ, Real.exp (1 / ℓ),
    (Real.exp_pos _).le, fun p ↦ bmtMatrixWeight_le_of_mul_add (h₂ ι hι) hC hb hℓ p⟩

/-- Beurling step-domination for `WeightFunMatrix` under pointwise `WeightFunLe`. -/
theorem stepDomBeurling_weightFunMatrix_of_pointwise_le {Ω₁ Ω₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (hle : ∀ ι > 0, WeightFunLe (Ω₁ ι) (Ω₂ ι)) :
    StepDomBeurling (fun ι ℓ ↦ bmtMatrixWeight (Ω₁ ι) ℓ)
      (fun ι ℓ ↦ bmtMatrixWeight (Ω₂ ι) ℓ) := by
  rw [stepDomBeurling_iff]; intro ι hι ℓ hℓ
  obtain ⟨C, hC, hb⟩ := weightFunLe_global (h₁ ι hι) (h₂ ι hι) (hle ι hι)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨ι, hι, ℓ / C, div_pos hℓ hC_pos, Real.exp (1 / (ℓ / C)),
    (Real.exp_pos _).le, fun p ↦ ?_⟩
  simpa [mul_div_cancel₀ ℓ hC_pos.ne'] using
    bmtMatrixWeight_le_of_mul_add (h₂ ι hι) hC hb (div_pos hℓ hC_pos) p

/-- Pointwise `WeightFunEquiv` induces `WeightFunMatrixRoumieuSpace` equivalence. -/
def weightFunMatrixRoumieu_equiv_of_pointwise_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι)) :
    WeightFunMatrixRoumieuSpace U Ω₁ ≃L[ℂ] WeightFunMatrixRoumieuSpace U Ω₂ :=
  (hasContinuousInclusion_ultraSmoothRoumieu (stepDomRoumieu_weightFunMatrix_of_pointwise_le
    h₁ h₂ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).1)).toCLE
    (hasContinuousInclusion_ultraSmoothRoumieu (stepDomRoumieu_weightFunMatrix_of_pointwise_le
      h₂ h₁ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).2))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem weightFunMatrixRoumieu_equiv_of_pointwise_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : WeightFunMatrixRoumieuSpace U Ω₁) :
    (weightFunMatrixRoumieu_equiv_of_pointwise_equiv h₁ h₂ heq f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem weightFunMatrixRoumieu_equiv_of_pointwise_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : WeightFunMatrixRoumieuSpace U Ω₂) :
    ((weightFunMatrixRoumieu_equiv_of_pointwise_equiv h₁ h₂ heq).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- Pointwise `WeightFunEquiv` induces `WeightFunMatrixBeurlingSpace` equivalence. -/
def weightFunMatrixBeurling_equiv_of_pointwise_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι)) :
    WeightFunMatrixBeurlingSpace U Ω₁ ≃L[ℂ] WeightFunMatrixBeurlingSpace U Ω₂ :=
  (hasContinuousInclusion_ultraSmoothBeurling (stepDomBeurling_weightFunMatrix_of_pointwise_le
    h₁ h₂ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).1)).toCLE
    (hasContinuousInclusion_ultraSmoothBeurling (stepDomBeurling_weightFunMatrix_of_pointwise_le
      h₂ h₁ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).2))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem weightFunMatrixBeurling_equiv_of_pointwise_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : WeightFunMatrixBeurlingSpace U Ω₁) :
    (weightFunMatrixBeurling_equiv_of_pointwise_equiv h₁ h₂ heq f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem weightFunMatrixBeurling_equiv_of_pointwise_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : WeightFunMatrixBeurlingSpace U Ω₂) :
    ((weightFunMatrixBeurling_equiv_of_pointwise_equiv h₁ h₂ heq).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- Pointwise `WeightFunEquiv` induces `UltraTestWeightRoumieuSpace` equivalence. -/
def ultraTestWeightRoumieu_equiv_of_pointwise_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι)) :
    UltraTestWeightRoumieuSpace U Ω₁ ≃L[ℂ] UltraTestWeightRoumieuSpace U Ω₂ :=
  (hasContinuousInclusion_ultraTestRoumieu (stepDomRoumieu_weightFunMatrix_of_pointwise_le
    h₁ h₂ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).1)).toCLE
    (hasContinuousInclusion_ultraTestRoumieu (stepDomRoumieu_weightFunMatrix_of_pointwise_le
      h₂ h₁ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).2))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestWeightRoumieu_equiv_of_pointwise_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : UltraTestWeightRoumieuSpace U Ω₁) :
    (ultraTestWeightRoumieu_equiv_of_pointwise_equiv h₁ h₂ heq f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestWeightRoumieu_equiv_of_pointwise_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : UltraTestWeightRoumieuSpace U Ω₂) :
    ((ultraTestWeightRoumieu_equiv_of_pointwise_equiv h₁ h₂ heq).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- Pointwise `WeightFunEquiv` induces `UltraTestWeightBeurlingSpace` equivalence. -/
def ultraTestWeightBeurling_equiv_of_pointwise_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι)) (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι))
    (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι)) :
    UltraTestWeightBeurlingSpace U Ω₁ ≃L[ℂ] UltraTestWeightBeurlingSpace U Ω₂ :=
  (hasContinuousInclusion_ultraTestBeurling (stepDomBeurling_weightFunMatrix_of_pointwise_le
    h₁ h₂ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).1)).toCLE
    (hasContinuousInclusion_ultraTestBeurling (stepDomBeurling_weightFunMatrix_of_pointwise_le
      h₂ h₁ fun _ h ↦ (weightFunEquiv_iff.mp (heq _ h)).2))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestWeightBeurling_equiv_of_pointwise_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : UltraTestWeightBeurlingSpace U Ω₁) :
    (ultraTestWeightBeurling_equiv_of_pointwise_equiv h₁ h₂ heq f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestWeightBeurling_equiv_of_pointwise_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {Ω₁ Ω₂ : ℝ → ℝ → ℝ} (h₁ : ∀ ι > 0, IsBMTWeight (Ω₁ ι))
    (h₂ : ∀ ι > 0, IsBMTWeight (Ω₂ ι)) (heq : ∀ ι > 0, WeightFunEquiv (Ω₁ ι) (Ω₂ ι))
    (f : UltraTestWeightBeurlingSpace U Ω₂) :
    ((ultraTestWeightBeurling_equiv_of_pointwise_equiv h₁ h₂ heq).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

private lemma constWeightMatrix_eq (ω : ℝ → ℝ) (ι : ℝ) : constWeightMatrix ω ι = ω := by
  ext t; exact constWeightMatrix_apply ω ι t
private lemma isBMT_cwm {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (ι : ℝ) :
    IsBMTWeight (constWeightMatrix ω ι) := (constWeightMatrix_eq ω ι).symm ▸ hω
private lemma wfe_cwm {ω₁ ω₂ : ℝ → ℝ} (heq : WeightFunEquiv ω₁ ω₂) (ι : ℝ) :
    WeightFunEquiv (constWeightMatrix ω₁ ι) (constWeightMatrix ω₂ ι) :=
  (constWeightMatrix_eq ω₁ ι).symm ▸ (constWeightMatrix_eq ω₂ ι).symm ▸ heq

/-- Weight-function equivalence invariance for `BMTWeightRoumieuSpace`. -/
def bmtWeightRoumieu_equiv_of_weightFunEquiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂) (heq : WeightFunEquiv ω₁ ω₂) :
    BMTWeightRoumieuSpace U ω₁ ≃L[ℂ] BMTWeightRoumieuSpace U ω₂ :=
  weightFunMatrixRoumieu_equiv_of_pointwise_equiv (fun ι _ ↦ isBMT_cwm hω₁ ι)
    (fun ι _ ↦ isBMT_cwm hω₂ ι) (fun ι _ ↦ wfe_cwm heq ι)

@[simp, grind =] theorem bmtWeightRoumieu_equiv_of_weightFunEquiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : BMTWeightRoumieuSpace U ω₁) :
    (bmtWeightRoumieu_equiv_of_weightFunEquiv hω₁ hω₂ heq f).val = f.val :=
  weightFunMatrixRoumieu_equiv_of_pointwise_equiv_apply _ _ _ f

@[simp, grind =] theorem bmtWeightRoumieu_equiv_of_weightFunEquiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : BMTWeightRoumieuSpace U ω₂) :
    ((bmtWeightRoumieu_equiv_of_weightFunEquiv hω₁ hω₂ heq).symm f).val = f.val :=
  weightFunMatrixRoumieu_equiv_of_pointwise_equiv_symm_apply _ _ _ f

/-- Weight-function equivalence invariance for `BMTWeightBeurlingSpace`. -/
def bmtWeightBeurling_equiv_of_weightFunEquiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂) (heq : WeightFunEquiv ω₁ ω₂) :
    BMTWeightBeurlingSpace U ω₁ ≃L[ℂ] BMTWeightBeurlingSpace U ω₂ :=
  weightFunMatrixBeurling_equiv_of_pointwise_equiv (fun ι _ ↦ isBMT_cwm hω₁ ι)
    (fun ι _ ↦ isBMT_cwm hω₂ ι) (fun ι _ ↦ wfe_cwm heq ι)

@[simp, grind =] theorem bmtWeightBeurling_equiv_of_weightFunEquiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : BMTWeightBeurlingSpace U ω₁) :
    (bmtWeightBeurling_equiv_of_weightFunEquiv hω₁ hω₂ heq f).val = f.val :=
  weightFunMatrixBeurling_equiv_of_pointwise_equiv_apply _ _ _ f

@[simp, grind =] theorem bmtWeightBeurling_equiv_of_weightFunEquiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : BMTWeightBeurlingSpace U ω₂) :
    ((bmtWeightBeurling_equiv_of_weightFunEquiv hω₁ hω₂ heq).symm f).val = f.val :=
  weightFunMatrixBeurling_equiv_of_pointwise_equiv_symm_apply _ _ _ f

/-- Weight-function equivalence invariance for `UltraTestBMTRoumieu`. -/
def ultraTestBMTRoumieu_equiv_of_weightFunEquiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂) (heq : WeightFunEquiv ω₁ ω₂) :
    UltraTestBMTRoumieu U ω₁ ≃L[ℂ] UltraTestBMTRoumieu U ω₂ :=
  ultraTestWeightRoumieu_equiv_of_pointwise_equiv (fun ι _ ↦ isBMT_cwm hω₁ ι)
    (fun ι _ ↦ isBMT_cwm hω₂ ι) (fun ι _ ↦ wfe_cwm heq ι)

@[simp, grind =] theorem ultraTestBMTRoumieu_equiv_of_weightFunEquiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : UltraTestBMTRoumieu U ω₁) :
    (ultraTestBMTRoumieu_equiv_of_weightFunEquiv hω₁ hω₂ heq f).val = f.val :=
  ultraTestWeightRoumieu_equiv_of_pointwise_equiv_apply _ _ _ f

@[simp, grind =] theorem ultraTestBMTRoumieu_equiv_of_weightFunEquiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : UltraTestBMTRoumieu U ω₂) :
    ((ultraTestBMTRoumieu_equiv_of_weightFunEquiv hω₁ hω₂ heq).symm f).val = f.val :=
  ultraTestWeightRoumieu_equiv_of_pointwise_equiv_symm_apply _ _ _ f

/-- Weight-function equivalence invariance for `UltraTestBMTBeurling`. -/
def ultraTestBMTBeurling_equiv_of_weightFunEquiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂) (heq : WeightFunEquiv ω₁ ω₂) :
    UltraTestBMTBeurling U ω₁ ≃L[ℂ] UltraTestBMTBeurling U ω₂ :=
  ultraTestWeightBeurling_equiv_of_pointwise_equiv (fun ι _ ↦ isBMT_cwm hω₁ ι)
    (fun ι _ ↦ isBMT_cwm hω₂ ι) (fun ι _ ↦ wfe_cwm heq ι)

@[simp, grind =] theorem ultraTestBMTBeurling_equiv_of_weightFunEquiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : UltraTestBMTBeurling U ω₁) :
    (ultraTestBMTBeurling_equiv_of_weightFunEquiv hω₁ hω₂ heq f).val = f.val :=
  ultraTestWeightBeurling_equiv_of_pointwise_equiv_apply _ _ _ f

@[simp, grind =] theorem ultraTestBMTBeurling_equiv_of_weightFunEquiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁) (hω₂ : IsBMTWeight ω₂)
    (heq : WeightFunEquiv ω₁ ω₂) (f : UltraTestBMTBeurling U ω₂) :
    ((ultraTestBMTBeurling_equiv_of_weightFunEquiv hω₁ hω₂ heq).symm f).val = f.val :=
  ultraTestWeightBeurling_equiv_of_pointwise_equiv_symm_apply _ _ _ f

private lemma stepDomRoumieu_seqWeight_bmt {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    StepDomRoumieu (fun ι h ↦ seqWeight (bmtMatrixWeight ω ι) h)
      (fun ι ℓ ↦ bmtMatrixWeight (constWeightMatrix ω ι) ℓ) := by
  rw [stepDomRoumieu_iff]; intro ι hι h _
  obtain ⟨d, hd, hstep⟩ := bmtMatrixWeight_newExpAbsorb hω hω1 (max h 1) (le_max_right _ _)
  obtain ⟨D, hD, hb⟩ := hstep ι hι
  refine ⟨1, zero_lt_one, d * ι, mul_pos (by linarith) hι, D, by linarith, fun p ↦ ?_⟩
  rw [seqWeight_apply, constWeightMatrix_eq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left _ _) p)
    (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω ι) p).le).trans (hb p)

private lemma stepDomRoumieu_bmt_seqWeight {ω : ℝ → ℝ} :
    StepDomRoumieu (fun ι ℓ ↦ bmtMatrixWeight (constWeightMatrix ω ι) ℓ)
      (fun ι h ↦ seqWeight (bmtMatrixWeight ω ι) h) := by
  rw [stepDomRoumieu_iff]; exact fun _ _ ℓ hℓ ↦ ⟨ℓ, hℓ, 1, zero_lt_one, 1, zero_le_one,
    fun p ↦ by simp [seqWeight_apply, constWeightMatrix_eq]⟩

private lemma stepDomBeurling_seqWeight_bmt {ω : ℝ → ℝ} :
    StepDomBeurling (fun ι h ↦ seqWeight (bmtMatrixWeight ω ι) h)
      (fun ι ℓ ↦ bmtMatrixWeight (constWeightMatrix ω ι) ℓ) := by
  rw [stepDomBeurling_iff]; exact fun _ _ ℓ hℓ ↦ ⟨ℓ, hℓ, 1, zero_lt_one, 1, zero_le_one,
    fun p ↦ by simp [seqWeight_apply, constWeightMatrix_eq]⟩

private lemma stepDomBeurling_bmt_seqWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    StepDomBeurling (fun ι ℓ ↦ bmtMatrixWeight (constWeightMatrix ω ι) ℓ)
      (fun ι h ↦ seqWeight (bmtMatrixWeight ω ι) h) := by
  rw [stepDomBeurling_iff]; intro ι hι h hh
  obtain ⟨d, hd, hstep⟩ := bmtMatrixWeight_newExpAbsorb hω hω1 (max h⁻¹ 1) (le_max_right _ _)
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  obtain ⟨D, hD, hb⟩ := hstep (ι / d) (div_pos hι hd_pos)
  rw [mul_div_cancel₀ ι hd_pos.ne'] at hb
  refine ⟨1, zero_lt_one, ι / d, div_pos hι hd_pos, D, by linarith, fun p ↦ ?_⟩
  rw [constWeightMatrix_eq, seqWeight_apply]
  have h1 : (h⁻¹) ^ p * bmtMatrixWeight ω (ι / d) p ≤ D * bmtMatrixWeight ω ι p :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hh).le (le_max_left _ _) p)
      (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω (ι / d)) p).le).trans (hb p)
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hh.le p)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul] at hmul
  exact hmul.trans_eq (by ring)

/-- `[compositionpaper]` Thm 5.14(2) (Roumieu): `ℰ_{\{M_ω\}}(U) ≃L[ℂ] ℰ_{\{ω\}}(U)`. -/
def ultradiffRoumieu_bmtMatrixWeight_equiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ}
    (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    UltradiffRoumieuSpace U (bmtMatrixWeight ω) ≃L[ℂ] BMTWeightRoumieuSpace U ω :=
  (hasContinuousInclusion_ultraSmoothRoumieu (stepDomRoumieu_seqWeight_bmt hω hω1)).toCLE
    (hasContinuousInclusion_ultraSmoothRoumieu stepDomRoumieu_bmt_seqWeight)
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultradiffRoumieu_bmtMatrixWeight_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltradiffRoumieuSpace U (bmtMatrixWeight ω)) :
    (ultradiffRoumieu_bmtMatrixWeight_equiv hω hω1 f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultradiffRoumieu_bmtMatrixWeight_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : BMTWeightRoumieuSpace U ω) :
    ((ultradiffRoumieu_bmtMatrixWeight_equiv hω hω1).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[compositionpaper]` Thm 5.14(2) (Beurling): `ℰ_{(M_ω)}(U) ≃L[ℂ] ℰ_{(ω)}(U)`. -/
def ultradiffBeurling_bmtMatrixWeight_equiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ}
    (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    UltradiffBeurlingSpace U (bmtMatrixWeight ω) ≃L[ℂ] BMTWeightBeurlingSpace U ω :=
  (hasContinuousInclusion_ultraSmoothBeurling stepDomBeurling_seqWeight_bmt).toCLE
    (hasContinuousInclusion_ultraSmoothBeurling (stepDomBeurling_bmt_seqWeight hω hω1))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultradiffBeurling_bmtMatrixWeight_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltradiffBeurlingSpace U (bmtMatrixWeight ω)) :
    (ultradiffBeurling_bmtMatrixWeight_equiv hω hω1 f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultradiffBeurling_bmtMatrixWeight_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : BMTWeightBeurlingSpace U ω) :
    ((ultradiffBeurling_bmtMatrixWeight_equiv hω hω1).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[compositionpaper]` Thm 5.14(2) (Roumieu test): `𝒟_{\{M_ω\}}(U) ≃L[ℂ] 𝒟_{\{ω\}}(U)`. -/
def ultraTestRoumieu_bmtMatrixWeight_equiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ}
    (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    UltraTestRoumieuSpace U (bmtMatrixWeight ω) ≃L[ℂ] UltraTestBMTRoumieu U ω :=
  (hasContinuousInclusion_ultraTestRoumieu (stepDomRoumieu_seqWeight_bmt hω hω1)).toCLE
    (hasContinuousInclusion_ultraTestRoumieu stepDomRoumieu_bmt_seqWeight)
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestRoumieu_bmtMatrixWeight_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltraTestRoumieuSpace U (bmtMatrixWeight ω)) :
    (ultraTestRoumieu_bmtMatrixWeight_equiv hω hω1 f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestRoumieu_bmtMatrixWeight_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltraTestBMTRoumieu U ω) :
    ((ultraTestRoumieu_bmtMatrixWeight_equiv hω hω1).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[compositionpaper]` Thm 5.14(2) (Beurling test): `𝒟_{(M_ω)}(U) ≃L[ℂ] 𝒟_{(ω)}(U)`. -/
def ultraTestBeurling_bmtMatrixWeight_equiv {d : ℕ} {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ}
    (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    UltraTestBeurlingSpace U (bmtMatrixWeight ω) ≃L[ℂ] UltraTestBMTBeurling U ω :=
  (hasContinuousInclusion_ultraTestBeurling stepDomBeurling_seqWeight_bmt).toCLE
    (hasContinuousInclusion_ultraTestBeurling (stepDomBeurling_bmt_seqWeight hω hω1))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestBeurling_bmtMatrixWeight_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltraTestBeurlingSpace U (bmtMatrixWeight ω)) :
    (ultraTestBeurling_bmtMatrixWeight_equiv hω hω1 f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestBeurling_bmtMatrixWeight_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    (f : UltraTestBMTBeurling U ω) :
    ((ultraTestBeurling_bmtMatrixWeight_equiv hω hω1).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-! ### Section 2: Conditions `(W_{ω₁})`, `(W_{ω₆})`, and `[equalitymixedOregular]` -/

/-- Roumieu root-liminf condition `\eqref{mixedom1roumvar}` (`[equalitymixedOregular]` (3.5)). -/
def HasMatrixRoumieuOmega1Var (W : ℝ → ℕ → ℝ) : Prop :=
  ∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ), (r : EReal) < Filter.liminf (fun j : ℕ ↦
    ((((W ι₁ (L * j)) ^ ((L * j : ℝ)⁻¹) / (W ι j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal)) Filter.atTop

theorem hasMatrixRoumieuOmega1Var_def (W : ℝ → ℕ → ℝ) : HasMatrixRoumieuOmega1Var W =
    (∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ), (r : EReal) < Filter.liminf (fun j : ℕ ↦
      ((((W ι₁ (L * j)) ^ ((L * j : ℝ)⁻¹) / (W ι j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal))
      Filter.atTop) := by rfl

@[simp, grind =] theorem hasMatrixRoumieuOmega1Var_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixRoumieuOmega1Var W ↔ ∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ),
      (r : EReal) < Filter.liminf (fun j : ℕ ↦ ((((W ι₁ (L * j)) ^ ((L * j : ℝ)⁻¹) /
        (W ι j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal)) Filter.atTop := Iff.rfl

/-- Beurling root-liminf `\eqref{mixedom1beurvar}` (`[equalitymixedOregular]` (3.11)). -/
def HasMatrixBeurlingOmega1Var (W : ℝ → ℕ → ℝ) : Prop :=
  ∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ), (r : EReal) < Filter.liminf (fun j : ℕ ↦
    ((((W ι (L * j)) ^ ((L * j : ℝ)⁻¹) / (W ι₁ j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal)) Filter.atTop

theorem hasMatrixBeurlingOmega1Var_def (W : ℝ → ℕ → ℝ) : HasMatrixBeurlingOmega1Var W =
    (∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ), (r : EReal) < Filter.liminf (fun j : ℕ ↦
      ((((W ι (L * j)) ^ ((L * j : ℝ)⁻¹) / (W ι₁ j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal))
      Filter.atTop) := by rfl

@[simp, grind =] theorem hasMatrixBeurlingOmega1Var_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixBeurlingOmega1Var W ↔ ∃ r > (1 : ℝ), ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℕ),
      (r : EReal) < Filter.liminf (fun j : ℕ ↦ ((((W ι (L * j)) ^ ((L * j : ℝ)⁻¹) /
        (W ι₁ j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal)) Filter.atTop := Iff.rfl

/-- Roumieu mixed `(ω₁)` condition `\eqref{mixedom1roum}` on associated weight functions. -/
def HasMatrixRoumieuOmega1 (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, WeightFunLe (assocFun1D (W ι)) (fun t ↦ assocFun1D (W ι₁) (2 * t))

theorem hasMatrixRoumieuOmega1_def (W : ℝ → ℕ → ℝ) : HasMatrixRoumieuOmega1 W =
    (∀ ι > 0, ∃ ι₁ > 0,
      WeightFunLe (assocFun1D (W ι)) (fun t ↦ assocFun1D (W ι₁) (2 * t))) := by rfl

@[simp, grind =] theorem hasMatrixRoumieuOmega1_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixRoumieuOmega1 W ↔ ∀ ι > 0, ∃ ι₁ > 0,
      WeightFunLe (assocFun1D (W ι)) (fun t ↦ assocFun1D (W ι₁) (2 * t)) := Iff.rfl

/-- Beurling mixed `(ω₁)` condition on associated weight functions. -/
def HasMatrixBeurlingOmega1 (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, WeightFunLe (assocFun1D (W ι₁)) (fun t ↦ assocFun1D (W ι) (2 * t))

theorem hasMatrixBeurlingOmega1_def (W : ℝ → ℕ → ℝ) : HasMatrixBeurlingOmega1 W =
    (∀ ι > 0, ∃ ι₁ > 0,
      WeightFunLe (assocFun1D (W ι₁)) (fun t ↦ assocFun1D (W ι) (2 * t))) := by rfl

@[simp, grind =] theorem hasMatrixBeurlingOmega1_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixBeurlingOmega1 W ↔ ∀ ι > 0, ∃ ι₁ > 0,
      WeightFunLe (assocFun1D (W ι₁)) (fun t ↦ assocFun1D (W ι) (2 * t)) := Iff.rfl

/-- Roumieu mixed `(ω₆)` condition on associated weight functions. -/
def HasMatrixRoumieuOmega6 (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
    ∀ t ≥ 0, 2 * assocFun1D (W ι₁) t ≤ assocFun1D (W ι) (H * t) + H

theorem hasMatrixRoumieuOmega6_def (W : ℝ → ℕ → ℝ) : HasMatrixRoumieuOmega6 W =
    (∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
      ∀ t ≥ 0, 2 * assocFun1D (W ι₁) t ≤ assocFun1D (W ι) (H * t) + H) := by rfl

@[simp, grind =] theorem hasMatrixRoumieuOmega6_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixRoumieuOmega6 W ↔ ∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
      ∀ t ≥ 0, 2 * assocFun1D (W ι₁) t ≤ assocFun1D (W ι) (H * t) + H := Iff.rfl

/-- Beurling mixed `(ω₆)` condition on associated weight functions. -/
def HasMatrixBeurlingOmega6 (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
    ∀ t ≥ 0, 2 * assocFun1D (W ι) t ≤ assocFun1D (W ι₁) (H * t) + H

theorem hasMatrixBeurlingOmega6_def (W : ℝ → ℕ → ℝ) : HasMatrixBeurlingOmega6 W =
    (∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
      ∀ t ≥ 0, 2 * assocFun1D (W ι) t ≤ assocFun1D (W ι₁) (H * t) + H) := by rfl

@[simp, grind =] theorem hasMatrixBeurlingOmega6_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixBeurlingOmega6 W ↔ ∀ ι > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ),
      ∀ t ≥ 0, 2 * assocFun1D (W ι) t ≤ assocFun1D (W ι₁) (H * t) + H := Iff.rfl

private lemma weightFunLe_assocFun1D_iff_limsup_lt_top {m n : ℕ → ℝ} (hm : IsWeightSeq1D m) :
    WeightFunLe (assocFun1D m) (fun t ↦ assocFun1D n (2 * t)) ↔
      Filter.limsup (fun t : ℝ ↦ ((assocFun1D n (2 * t) / assocFun1D m t : ℝ) : EReal))
        Filter.atTop < ⊤ := by
  rw [weightFunLe_iff]; constructor
  · rintro ⟨C, _, hev⟩
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top C)
    rw [Filter.limsup_eq]; refine csInf_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
    filter_upwards [hev, (assocFun1D_tendsto_atTop hm).eventually_gt_atTop 0] with t hnt hmt
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hmt).mpr hnt)
  · intro hlt
    obtain ⟨C, hLC⟩ : ∃ C : ℝ, Filter.limsup (fun t : ℝ ↦
        ((assocFun1D n (2 * t) / assocFun1D m t : ℝ) : EReal)) Filter.atTop < (C : EReal) := by
      generalize Filter.limsup (fun t : ℝ ↦
        ((assocFun1D n (2 * t) / assocFun1D m t : ℝ) : EReal)) Filter.atTop = L at hlt
      cases L with
      | bot => exact ⟨1, EReal.bot_lt_coe 1⟩
      | top => exact absurd hlt (lt_irrefl _)
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩
    refine ⟨max C 1, le_max_right _ _, ?_⟩
    filter_upwards [Filter.eventually_lt_of_limsup_lt (lt_of_lt_of_le hLC
      (EReal.coe_le_coe_iff.mpr (le_max_left C 1))),
      (assocFun1D_tendsto_atTop hm).eventually_gt_atTop 0] with t ht hmt
    exact (div_le_iff₀ hmt).mp (EReal.coe_lt_coe_iff.mp ht).le

/-- `\eqref{mixedom1roum}`: equivalence of `HasMatrixRoumieuOmega1` with `limsup < ⊤`. -/
theorem hasMatrixRoumieuOmega1_iff_limsup_lt_top {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixRoumieuOmega1 W ↔ ∀ ι > 0, ∃ ι₁ > 0,
      Filter.limsup (fun t : ℝ ↦
        ((assocFun1D (W ι₁) (2 * t) / assocFun1D (W ι) t : ℝ) : EReal)) Filter.atTop < ⊤ :=
  forall₂_congr fun _ hι ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    weightFunLe_assocFun1D_iff_limsup_lt_top (hW.isWeightSeq1D hι)

/-- Beurling `limsup < ⊤` equivalence for `HasMatrixBeurlingOmega1`. -/
theorem hasMatrixBeurlingOmega1_iff_limsup_lt_top {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixBeurlingOmega1 W ↔ ∀ ι > 0, ∃ ι₁ > 0,
      Filter.limsup (fun t : ℝ ↦
        ((assocFun1D (W ι) (2 * t) / assocFun1D (W ι₁) t : ℝ) : EReal)) Filter.atTop < ⊤ :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun hι₁ ↦
    weightFunLe_assocFun1D_iff_limsup_lt_top (hW.isWeightSeq1D hι₁)

private lemma isLCSeq_monotone {m : ℕ → ℝ} (hm : IsLCSeq m) : Monotone m := by
  have hm_lc := (isLCSeq_iff.mp hm).1
  have hm_norm := isNormalized1D_iff.mp (isLCSeq_iff.mp hm).2.1
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp (isLCSeq_iff.mp hm).2.2).1
  refine monotone_nat_of_le_succ fun p ↦ ?_
  have h1 : (1 : ℝ) ≤ stepQuot m 1 := by
    rw [stepQuot_succ, one_le_div (hm_pos 0)]; exact hm_norm.1 ▸ hm_norm.2
  have hp : stepQuot m 1 ≤ stepQuot m (p + 1) :=
    (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm_lc).2
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (Nat.le_add_left 1 p)) (Nat.le_add_left 1 p)
  have hp1 := h1.trans hp; rwa [stepQuot_succ, one_le_div (hm_pos p)] at hp1

private lemma weightFunLe_two_mul_global {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsBMTWeight ω₁)
    (hω₂ : IsBMTWeight ω₂) (hle : WeightFunLe ω₁ (fun t ↦ ω₂ (2 * t))) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, ω₂ (2 * t) ≤ C * ω₁ t + C :=
  (weightFunLe_iff_forall_nonneg (fun _ ht ↦ hω₁.hasOmega0.nonneg ht) hω₁.hasOmega0.tendsto_atTop
    (fun _ hx _ hy hxy ↦ hω₂.hasOmega0.monotoneOn (mul_nonneg zero_le_two hx)
      (mul_nonneg zero_le_two hy) (mul_le_mul_of_nonneg_left hxy zero_le_two))).mp hle

private lemma liminf_root_ratio_gt_of_weightFunLe {m n : ℕ → ℝ} (hm : IsLCSeq m) (hn : IsLCSeq n)
    (hle : WeightFunLe (assocFun1D m) (fun t ↦ assocFun1D n (2 * t))) :
    ∃ L ≥ (1 : ℕ), ((3 / 2 : ℝ) : EReal) < Filter.liminf (fun j : ℕ ↦
      ((((n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal)) Filter.atTop := by
  have hm_lc := (isLCSeq_iff.mp hm).1; have hm_w := (isLCSeq_iff.mp hm).2.2
  have hm0 : m 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hm).2.1).1
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm_w).1
  have hn_w := (isLCSeq_iff.mp hn).2.2
  have hn0 : n 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hn).2.1).1
  have hn_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hn_w).1
  have hm_bmt := isBMTWeight_assocFun1D hm
  obtain ⟨C, hC, hb⟩ := weightFunLe_two_mul_global hm_bmt (isBMTWeight_assocFun1D hn) hle
  let L : ℕ := Nat.ceil C
  have hL1 : 1 ≤ L := Nat.one_le_cast.mp (hC.trans (Nat.le_ceil C))
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hbL : ∀ t ≥ 0, assocFun1D n (2 * t) ≤ (L : ℝ) * assocFun1D m t + L := fun t ht ↦ by
    have hCL : C ≤ L := Nat.le_ceil C; nlinarith [hb t ht, assocFun1D_nonneg m t]
  have hmj : ∀ j ≥ (1 : ℕ),
      m j ≤ Real.exp 1 * (2⁻¹ : ℝ) ^ j * (n (L * j)) ^ ((L : ℝ)⁻¹) := fun j _ ↦ by
    rw [logConvex1D_eq_sSup hm_lc hm_w j, hm0, one_mul]
    refine csSup_le ⟨1 ^ j / Real.exp (assocFun1D m 1), 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩; dsimp only
    have hs_pos : 0 < s := mem_Ioi.mp hs
    let s' : ℝ := max s 1
    have hs'_pos : 0 < s' := lt_of_lt_of_le zero_lt_one (le_max_right s 1)
    have hstep1 : s ^ j / Real.exp (assocFun1D m s) ≤ s' ^ j / Real.exp (assocFun1D m s') := by
      rcases le_or_gt s 1 with hs1 | hs1
      · simp only [s', max_eq_right hs1, hm_bmt.hasOmega0.eq_zero_of_mem_Icc ⟨hs_pos.le, hs1⟩,
          hm_bmt.hasOmega0.apply_one, Real.exp_zero, div_one]
        exact pow_le_pow_left₀ hs_pos.le hs1 j
      · rw [show s' = s from max_eq_left hs1.le]
    have hlog := (le_assocFun1D hn_w (by positivity : 2 * s' ≠ 0) (L * j)).trans
      (hbL s' hs'_pos.le)
    rw [hn0, one_mul, abs_of_pos (by positivity : 0 < 2 * s'),
      Real.log_div (pow_pos (by positivity) _).ne' (hn_pos _).ne', Real.log_pow,
      Real.log_mul two_ne_zero hs'_pos.ne', Nat.cast_mul] at hlog
    have hdiv : (j : ℝ) * (Real.log 2 + Real.log s') - (L : ℝ)⁻¹ * Real.log (n (L * j)) ≤
        assocFun1D m s' + 1 := by
      have hm := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hLpos.le)
      have h1 : (L : ℝ)⁻¹ * ((L : ℝ) * j * (Real.log 2 + Real.log s') - Real.log (n (L * j))) =
          (j : ℝ) * (Real.log 2 + Real.log s') - (L : ℝ)⁻¹ * Real.log (n (L * j)) := by
        field_simp [hLpos.ne']
      have h2 : (L : ℝ)⁻¹ * ((L : ℝ) * assocFun1D m s' + L) = assocFun1D m s' + 1 := by
        field_simp [hLpos.ne']
      linarith
    have hlog_l : Real.log (s' ^ j / Real.exp (assocFun1D m s')) =
        (j : ℝ) * Real.log s' - assocFun1D m s' := by
      rw [Real.log_div (pow_pos hs'_pos j).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    have hlog_r : Real.log (Real.exp 1 * (2⁻¹ : ℝ) ^ j * (n (L * j)) ^ (L : ℝ)⁻¹) =
        1 + (j : ℝ) * (-Real.log 2) + (L : ℝ)⁻¹ * Real.log (n (L * j)) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hn_pos _) _).ne',
        Real.log_mul (Real.exp_pos 1).ne' (pow_pos (by positivity) j).ne', Real.log_exp,
        Real.log_pow, Real.log_inv, Real.log_rpow (hn_pos _)]
    have hle_log : Real.log (s' ^ j / Real.exp (assocFun1D m s')) ≤
        Real.log (Real.exp 1 * (2⁻¹ : ℝ) ^ j * (n (L * j)) ^ (L : ℝ)⁻¹) := by
      rw [hlog_l, hlog_r]; linarith
    have hrhs_pos : 0 < Real.exp 1 * (2⁻¹ : ℝ) ^ j * (n (L * j)) ^ (L : ℝ)⁻¹ :=
      mul_pos (mul_pos (Real.exp_pos 1) (pow_pos (by positivity) j))
        (Real.rpow_pos_of_pos (hn_pos _) _)
    exact hstep1.trans ((Real.log_le_log_iff (by positivity) hrhs_pos).mp hle_log)
  have hrat : ∀ j ≥ (1 : ℕ), 2 * ((Real.exp 1) ^ ((j : ℝ)⁻¹))⁻¹ ≤
      (n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (hm_pos j) (hmj j hj)
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hn_pos _) _).ne',
      Real.log_mul (Real.exp_pos 1).ne' (pow_pos (by positivity) j).ne', Real.log_exp,
      Real.log_pow, Real.log_inv, Real.log_rpow (hn_pos _)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hj_pos.le)
    have hlog_l : Real.log (2 * ((Real.exp 1) ^ ((j : ℝ)⁻¹))⁻¹) = Real.log 2 - (j : ℝ)⁻¹ := by
      rw [Real.log_mul two_ne_zero (inv_pos.mpr (Real.rpow_pos_of_pos (Real.exp_pos 1) _)).ne',
        Real.log_inv, Real.log_rpow (Real.exp_pos 1), Real.log_exp, mul_one]; ring
    have hlog_r : Real.log ((n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹)) =
        (L * j : ℝ)⁻¹ * Real.log (n (L * j)) - (j : ℝ)⁻¹ * Real.log (m j) := by
      rw [Real.log_div (Real.rpow_pos_of_pos (hn_pos _) _).ne'
        (Real.rpow_pos_of_pos (hm_pos j) _).ne', Real.log_rpow (hn_pos _),
        Real.log_rpow (hm_pos j)]
    have hle_log : Real.log (2 * ((Real.exp 1) ^ ((j : ℝ)⁻¹))⁻¹) ≤
        Real.log ((n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹)) := by
      rw [hlog_l, hlog_r, mul_inv]
      have h1 : (j : ℝ)⁻¹ * ((j : ℝ) * (-Real.log 2)) = -Real.log 2 := by
        field_simp [hj_pos.ne']
      nlinarith
    exact (Real.log_le_log_iff (by positivity) (div_pos (Real.rpow_pos_of_pos (hn_pos _) _)
      (Real.rpow_pos_of_pos (hm_pos j) _))).mp hle_log
  have htend : Tendsto (fun j : ℕ ↦ 2 * ((Real.exp 1) ^ ((j : ℝ)⁻¹))⁻¹) atTop (𝓝 2) := by
    have h1 : Tendsto (fun j : ℕ ↦ (Real.exp 1) ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl (Real.exp_pos 1).ne')
    simpa using tendsto_const_nhds.mul (h1.inv₀ one_ne_zero)
  have hev : ∀ᶠ j : ℕ in atTop, ((7 / 4 : ℝ) : EReal) ≤
      ((((n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹)) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1,
      htend.eventually (le_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2))] with j hj h2
    exact EReal.coe_le_coe_iff.mpr (h2.trans (hrat j hj))
  refine ⟨L, hL1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr
    (by norm_num : (3 / 2 : ℝ) < 7 / 4)) ?_⟩
  rw [Filter.liminf_eq]; exact le_sSup hev

private lemma weightFunLe_of_eventually_root_ratio_ge_two {m n : ℕ → ℝ} (hm : IsLCSeq m)
    (hn : IsLCSeq n) {L : ℕ} (hL : 1 ≤ L)
    (hev : ∀ᶠ j : ℕ in atTop, 2 ≤ (n (L * j)) ^ ((L * j : ℝ)⁻¹) / (m j) ^ ((j : ℝ)⁻¹)) :
    WeightFunLe (assocFun1D m) (fun t ↦ assocFun1D n (2 * t)) := by
  have hm0 : m 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hm).2.1).1
  have hm_w := (isLCSeq_iff.mp hm).2.2
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm_w).1
  have hn0 : n 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hn).2.1).1
  have hn_w := (isLCSeq_iff.mp hn).2.2
  have hn_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hn_w).1
  have hn_mono : Monotone n := isLCSeq_monotone hn
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  let J₁ : ℕ := max J 1
  let C₀ : ℝ := max 1 ((Finset.range J₁).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun j ↦ (2 : ℝ) ^ (L * j) * (m j) ^ L / n (L * j))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_j : ∀ j : ℕ, (2 : ℝ) ^ (L * j) * (m j) ^ L ≤ C₀ * n (L * j) := fun j ↦ by
    by_cases hj : J₁ ≤ j
    · have hj1 : 1 ≤ j := le_trans (le_max_right J 1) hj
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmr : 0 < (m j) ^ ((j : ℝ)⁻¹) := Real.rpow_pos_of_pos (hm_pos j) _
      have hmul := (le_div_iff₀ hmr).mp (hJ j (le_trans (le_max_left J 1) hj))
      have hpow := Real.rpow_le_rpow (by positivity) hmul
        (Nat.cast_pos.mpr (Nat.mul_pos hL hj1)).le
      rw [Real.mul_rpow (by norm_num) hmr.le, Real.rpow_natCast, ← Real.rpow_mul (hm_pos j).le,
        show (j : ℝ)⁻¹ * ((L * j : ℕ) : ℝ) = (L : ℝ) by push_cast; field_simp [hj_ne],
        Real.rpow_natCast, ← Real.rpow_mul (hn_pos _).le,
        show ((L : ℝ) * (j : ℝ))⁻¹ * ((L * j : ℕ) : ℝ) = 1 by
          push_cast; field_simp [hL_ne, hj_ne], Real.rpow_one] at hpow
      exact hpow.trans (le_mul_of_one_le_left (hn_pos _).le (le_max_left _ _))
    · push Not at hj
      exact (div_le_iff₀ (hn_pos _)).mp ((Finset.le_sup' (fun k ↦ (2 : ℝ) ^ (L * k) * (m k) ^ L /
        n (L * k)) (Finset.mem_range.mpr hj)).trans (le_max_right _ _))
  have homega_bd : ∀ t ≥ (1 : ℝ), assocFun1D n (2 * t) ≤
      Real.log C₀ + (L : ℝ) * Real.log (2 * t) + (L : ℝ) * assocFun1D m t := fun t ht ↦ by
    have h2t_pos : 0 < 2 * t := by linarith
    rw [assocFun1D_eq_sSup hn_w h2t_pos.ne']
    refine csSup_le (range_nonempty _) ?_; rintro _ ⟨p, rfl⟩; dsimp only
    let j : ℕ := p / L
    have hp_lt : p < L * j + L := by
      dsimp only [j]; have h1 := Nat.mod_lt p hL; have h2 := Nat.div_add_mod p L; omega
    have hterm_le : n 0 * |2 * t| ^ p / n p ≤ C₀ * (2 * t) ^ L * (m 0 * |t| ^ j / m j) ^ L := by
      rw [hn0, hm0, one_mul, one_mul, abs_of_pos h2t_pos, abs_of_pos (by linarith : 0 < t)]
      have hp_pow : (2 * t) ^ p ≤ (2 * t) ^ (L * j) * (2 * t) ^ L := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hp_lt.le
      calc (2 * t) ^ p / n p
          ≤ ((2 * t) ^ (L * j) * (2 * t) ^ L) / n (L * j) :=
            div_le_div₀ (by positivity) hp_pow (hn_pos _) (hn_mono (Nat.mul_div_le p L))
        _ = (2 * t) ^ L * ((2 : ℝ) ^ (L * j) * t ^ (L * j) / n (L * j)) := by rw [mul_pow]; ring
        _ ≤ (2 * t) ^ L * (C₀ * t ^ (L * j) / (m j) ^ L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (hn_pos _) (pow_pos (hm_pos j) L)]
            linarith [mul_le_mul_of_nonneg_right (hbound_j j)
              (pow_nonneg (by linarith : 0 ≤ t) (L * j))]
        _ = C₀ * (2 * t) ^ L * (t ^ j / m j) ^ L := by rw [div_pow, ← pow_mul, mul_comm j L]; ring
    have hlog := Real.log_le_log (div_pos (mul_pos (hn_pos 0)
      (pow_pos (abs_pos.mpr h2t_pos.ne') p)) (hn_pos p)) hterm_le
    rw [Real.log_mul (mul_pos hC₀_pos (pow_pos h2t_pos L)).ne' (pow_pos (div_pos
        (mul_pos (hm_pos 0) (pow_pos (abs_pos.mpr (by linarith)) j)) (hm_pos j)) L).ne',
      Real.log_mul hC₀_pos.ne' (pow_pos h2t_pos L).ne', Real.log_pow, Real.log_pow] at hlog
    nlinarith [mul_le_mul_of_nonneg_left (le_assocFun1D hm_w (by linarith : t ≠ 0) j)
      (Nat.cast_nonneg L)]
  have hlog_ev := (hasOmega3_iff_forall_pos_eventually_le (assocFun1D_tendsto_atTop hm_w)).mp
    (hasOmega3_assocFun1D hm_w) 1 zero_lt_one
  refine weightFunLe_iff.mpr ⟨2 * (L : ℝ) + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog_ev,
    (assocFun1D_tendsto_atTop hm_w).eventually_ge_atTop
      (max 1 (Real.log C₀ + (L : ℝ) * Real.log 2))] with t ht hlog hbig
  have hlogt : Real.log t ≤ assocFun1D m t := by simpa using hlog
  have h1 : 1 ≤ assocFun1D m t := le_trans (le_max_left _ _) hbig
  have h2 : Real.log C₀ + (L : ℝ) * Real.log 2 ≤ assocFun1D m t := le_trans (le_max_right _ _) hbig
  have hb := homega_bd t ht; rw [Real.log_mul two_ne_zero (by linarith)] at hb; nlinarith

private def RootRatioGe (W : ℝ → ℕ → ℝ) (a b c : ℝ) : Prop :=
  ∃ L ≥ (1 : ℕ), ∀ᶠ j : ℕ in atTop, c ≤ (W b (L * j)) ^ ((L * j : ℝ)⁻¹) / (W a j) ^ ((j : ℝ)⁻¹)

private lemma rootRatioGe_trans {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) {a b d c₁ c₂ : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hc₁ : 0 < c₁)
    (h1 : RootRatioGe W a b c₁) (h2 : RootRatioGe W b d c₂) : RootRatioGe W a d (c₁ * c₂) := by
  have hW_pos : ∀ e > 0, ∀ p, 0 < W e p := fun e he p ↦
    isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp (hW.isWeightSeq1D he)).1 p
  rcases h1 with ⟨L₁, hL₁, hev₁⟩; rcases h2 with ⟨L₂, hL₂, hev₂⟩
  refine ⟨L₂ * L₁, Nat.mul_pos hL₂ hL₁, ?_⟩
  have htend : Tendsto (fun j : ℕ ↦ L₁ * j) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun j hj ↦ by nlinarith⟩
  filter_upwards [hev₁, htend.eventually hev₂] with j hj₁ hj₂
  push_cast at hj₁ hj₂ ⊢
  have hWb : 0 < (W b (L₁ * j)) ^ ((L₁ : ℝ) * j)⁻¹ := Real.rpow_pos_of_pos (hW_pos b hb _) _
  have hWd : 0 ≤ (W d (L₂ * (L₁ * j))) ^ ((L₂ : ℝ) * ((L₁ : ℝ) * j))⁻¹ :=
    Real.rpow_nonneg (hW_pos d hd _).le _
  have hmul := mul_le_mul hj₂ hj₁ hc₁.le (div_nonneg hWd hWb.le)
  rw [div_mul_div_cancel₀ hWb.ne', ← mul_assoc L₂ L₁ j] at hmul
  exact (mul_comm c₁ c₂) ▸ (by simpa [mul_assoc] using hmul)

private lemma eventually_le_of_lt_liminf {f : ℕ → ℝ} {r : ℝ}
    (hlim : (r : EReal) < Filter.liminf (fun j : ℕ ↦ ((f j : ℝ) : EReal)) Filter.atTop) :
    ∀ᶠ j : ℕ in atTop, r ≤ f j :=
  (Filter.eventually_lt_of_lt_liminf hlim).mono fun _ hj ↦ (EReal.coe_lt_coe_iff.mp hj).le

/-- `[equalitymixedOregular]` Thm 3.2 (Roumieu): equivalence of `\eqref{mixedom1roumvar}` and
`HasMatrixRoumieuOmega1`. -/
theorem hasMatrixRoumieuOmega1Var_iff_omega1 {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixRoumieuOmega1Var W ↔ HasMatrixRoumieuOmega1 W := by
  have hWc := isStdLCMatrix_iff.mp hW; constructor
  · rintro ⟨r, hr, hvar⟩
    have hbase : ∀ ι > 0, ∃ ι₁ > 0, RootRatioGe W ι ι₁ r := fun ι hι ↦ by
      obtain ⟨ι₁, hι₁, L, hL, hlim⟩ := hvar ι hι
      exact ⟨ι₁, hι₁, L, hL, eventually_le_of_lt_liminf hlim⟩
    have hpow : ∀ k : ℕ, ∀ ι > 0, ∃ ι₁ > 0, RootRatioGe W ι ι₁ (r ^ (k + 1)) := by
      intro k; induction k with
      | zero => simpa using hbase
      | succ k ih =>
        intro ι hι; obtain ⟨ι₁, hι₁, h1⟩ := ih ι hι; obtain ⟨ι₂, hι₂, h2⟩ := hbase ι₁ hι₁
        exact ⟨ι₂, hι₂, (pow_succ r (k + 1)).symm ▸
          rootRatioGe_trans hW hι₁ hι₂ (pow_pos (by linarith) _) h1 h2⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 2 hr; intro ι hι
    obtain ⟨ι₁, hι₁, L, hL, hev⟩ := hpow k ι hι
    exact ⟨ι₁, hι₁, weightFunLe_of_eventually_root_ratio_ge_two (hWc.2 ι hι) (hWc.2 ι₁ hι₁) hL
      (hev.mono fun j hj ↦ (hk.le.trans (pow_le_pow_right₀ hr.le (Nat.le_succ k))).trans hj)⟩
  · intro hom1; refine ⟨3 / 2, by norm_num, fun ι hι ↦ ?_⟩
    obtain ⟨ι₁, hι₁, hle⟩ := hom1 ι hι
    obtain ⟨L, hL, hlim⟩ := liminf_root_ratio_gt_of_weightFunLe (hWc.2 ι hι) (hWc.2 ι₁ hι₁) hle
    exact ⟨ι₁, hι₁, L, hL, hlim⟩

/-- `[equalitymixedOregular]` Thm 3.2 (Beurling): equivalence of `\eqref{mixedom1beurvar}` and
`HasMatrixBeurlingOmega1`. -/
theorem hasMatrixBeurlingOmega1Var_iff_omega1 {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixBeurlingOmega1Var W ↔ HasMatrixBeurlingOmega1 W := by
  have hWc := isStdLCMatrix_iff.mp hW; constructor
  · rintro ⟨r, hr, hvar⟩
    have hbase : ∀ ι > 0, ∃ ι₁ > 0, RootRatioGe W ι₁ ι r := fun ι hι ↦ by
      obtain ⟨ι₁, hι₁, L, hL, hlim⟩ := hvar ι hι
      exact ⟨ι₁, hι₁, L, hL, eventually_le_of_lt_liminf hlim⟩
    have hpow : ∀ k : ℕ, ∀ ι > 0, ∃ ι₁ > 0, RootRatioGe W ι₁ ι (r ^ (k + 1)) := by
      intro k; induction k with
      | zero => simpa using hbase
      | succ k ih =>
        intro ι hι; obtain ⟨ι₁, hι₁, h1⟩ := ih ι hι; obtain ⟨ι₂, hι₂, h2⟩ := hbase ι₁ hι₁
        exact ⟨ι₂, hι₂,
          (by rw [pow_succ r (k + 1)]; ring : r * r ^ (k + 1) = r ^ (k + 1 + 1)) ▸
            rootRatioGe_trans hW hι₁ hι (by linarith) h2 h1⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 2 hr; intro ι hι
    obtain ⟨ι₁, hι₁, L, hL, hev⟩ := hpow k ι hι
    exact ⟨ι₁, hι₁, weightFunLe_of_eventually_root_ratio_ge_two (hWc.2 ι₁ hι₁) (hWc.2 ι hι) hL
      (hev.mono fun j hj ↦ (hk.le.trans (pow_le_pow_right₀ hr.le (Nat.le_succ k))).trans hj)⟩
  · intro hom1; refine ⟨3 / 2, by norm_num, fun ι hι ↦ ?_⟩
    obtain ⟨ι₁, hι₁, hle⟩ := hom1 ι hι
    obtain ⟨L, hL, hlim⟩ := liminf_root_ratio_gt_of_weightFunLe (hWc.2 ι₁ hι₁) (hWc.2 ι hι) hle
    exact ⟨ι₁, hι₁, L, hL, hlim⟩

private lemma hasMixedModGrowth1D_iff_omega6 {l n : ℕ → ℝ} (hl : IsLCSeq l) (hn : IsLCSeq n) :
    HasMixedModGrowth1D l n ↔
      ∃ H ≥ (1 : ℝ), ∀ t ≥ 0, 2 * assocFun1D n t ≤ assocFun1D l (H * t) + H := by
  have hl_w := isWeightSeq_isotropicLift_iff (d := 1).mpr (isLCSeq_iff.mp hl).2.2
  have hn_w := isWeightSeq_isotropicLift_iff (d := 1).mpr (isLCSeq_iff.mp hn).2.2
  have hl_lc := isAnisoLogConvex_isotropicLift_iff (d := 1).mpr (isLCSeq_iff.mp hl).1
  constructor
  · intro hmg
    obtain ⟨H, hH, hb⟩ := hasOmega6Aniso_of_hasMixedModGrowth hl_w hn_w
      (hasMixedModGrowth_isotropicLift_iff.mpr hmg)
    refine ⟨H, hH, fun t _ ↦ ?_⟩
    have h1 := hb (fun _ ↦ t)
    simpa only [assocFun1D_def, show H • (fun _ : Fin 1 ↦ t) = fun _ ↦ H * t by ext; simp]
      using h1
  · rintro ⟨H, hH, hb⟩
    refine hasMixedModGrowth_isotropicLift_iff (d := 1).mp
      (hasMixedModGrowth_of_hasOmega6Aniso hl_lc hl_w hn_w ⟨H, hH, fun t ↦ ?_⟩)
    have h1 := hb |t 0| (abs_nonneg _)
    rw [assocFun1D_abs, show H * |t 0| = |H * t 0| by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hH)], assocFun1D_abs] at h1
    rw [show H • t = fun _ ↦ H * t 0 by ext i; fin_cases i; simp [smul_eq_mul]]
    simpa only [assocFun1D_def, ← show t = fun _ ↦ t 0 by ext i; fin_cases i; rfl] using h1

/-- `[equalitymixedOregular]` Prop 4.1 (Roumieu):
`HasMatrixRoumieuMG1D W ↔ HasMatrixRoumieuOmega6 W`. -/
theorem hasMatrixRoumieuMG1D_iff_omega6 {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixRoumieuMG1D W ↔ HasMatrixRoumieuOmega6 W := by
  rw [hasMatrixRoumieuMG1D_iff, hasMatrixRoumieuOmega6_iff]
  exact forall₂_congr fun ι hι ↦ exists_congr fun ι₁ ↦ and_congr_right fun hι₁ ↦
    hasMixedModGrowth1D_iff_omega6 ((isStdLCMatrix_iff.mp hW).2 ι hι)
      ((isStdLCMatrix_iff.mp hW).2 ι₁ hι₁)

/-- `[equalitymixedOregular]` Prop 4.1 (Beurling):
`HasMatrixBeurlingMG1D W ↔ HasMatrixBeurlingOmega6 W`. -/
theorem hasMatrixBeurlingMG1D_iff_omega6 {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) :
    HasMatrixBeurlingMG1D W ↔ HasMatrixBeurlingOmega6 W := by
  rw [hasMatrixBeurlingMG1D_iff, hasMatrixBeurlingOmega6_iff]
  exact forall₂_congr fun ι hι ↦ exists_congr fun ι₁ ↦ and_congr_right fun hι₁ ↦
    hasMixedModGrowth1D_iff_omega6 ((isStdLCMatrix_iff.mp hW).2 ι₁ hι₁)
      ((isStdLCMatrix_iff.mp hW).2 ι hι)

private lemma bmtConjugate_mixed_two_mul {ω₁ ω₂ : ℝ → ℝ} (hω₂ : IsBMTWeight ω₂) {L : ℝ}
    (hL : 1 ≤ L) (hb : ∀ t ≥ 0, ω₂ (2 * t) ≤ L * ω₁ t + L) (x : ℝ) :
    bmtConjugate ω₁ x + x * Real.log 2 ≤ (1 / L) * bmtConjugate ω₂ (L * x) + 1 := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsup : bmtConjugate ω₁ x ≤ (1 / L) * bmtConjugate ω₂ (L * x) + 1 - x * Real.log 2 := by
    rw [bmtConjugate_def]
    refine csSup_le ⟨x * 0 - expPullback ω₁ 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only
    let z : ℝ := y + Real.log 2
    have hz : 0 ≤ z := add_nonneg hy (Real.log_nonneg (by norm_num))
    have h2 : expPullback ω₂ z ≤ L * expPullback ω₁ y + L := by
      rw [expPullback_apply, expPullback_apply, show Real.exp z = 2 * Real.exp y by
        dsimp only [z]; rw [Real.exp_add, Real.exp_log zero_lt_two, mul_comm]]
      exact hb (Real.exp y) (Real.exp_pos y).le
    have hm := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hL_pos).le
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hL_pos.ne', one_mul] at hm
    have hconj := mul_le_mul_of_nonneg_left (le_bmtConjugate hω₂ (L * x) hz)
      (one_div_pos.mpr hL_pos).le
    have hmul_L : (1 / L) * ((L * x) * z - expPullback ω₂ z) =
        x * z - (1 / L) * expPullback ω₂ z := by field_simp [hL_pos.ne']
    rw [hmul_L] at hconj; dsimp only [z] at hconj hm; linarith
  linarith

private lemma bmtMatrixWeight_mixed_two_pow {ω₁ ω₂ : ℝ → ℝ} (hω₂ : IsBMTWeight ω₂) {L : ℝ}
    (hL : 1 ≤ L) (hb : ∀ t ≥ 0, ω₂ (2 * t) ≤ L * ω₁ t + L) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℕ) :
    (2 : ℝ) ^ p * bmtMatrixWeight ω₁ ℓ p ≤ Real.exp (1 / ℓ) * bmtMatrixWeight ω₂ (L * ℓ) p := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hmul := mul_le_mul_of_nonneg_left
    (bmtConjugate_mixed_two_mul hω₂ hL hb (ℓ * p)) (one_div_pos.mpr hℓ).le
  have hexp_lhs : (2 : ℝ) ^ p * bmtMatrixWeight ω₁ ℓ p =
      Real.exp ((1 / ℓ) * (bmtConjugate ω₁ (ℓ * p) + ℓ * p * Real.log 2)) := by
    rw [bmtMatrixWeight_apply, show (2 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log zero_lt_two], ← Real.exp_add]
    congr 1; field_simp [hℓ.ne']; ring
  have hexp_rhs : Real.exp (1 / ℓ) * bmtMatrixWeight ω₂ (L * ℓ) p =
      Real.exp ((1 / ℓ) * ((1 / L) * bmtConjugate ω₂ (L * (ℓ * p)) + 1)) := by
    rw [bmtMatrixWeight_apply, ← Real.exp_add]; congr 1; field_simp [hℓ.ne', hL_pos.ne']; ring
  rw [hexp_lhs, hexp_rhs]; exact Real.exp_le_exp.mpr hmul

private lemma bmtConjugate_mixed_omega6 {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ t ≥ 0, 2 * σ t ≤ τ (H * t) + H) {x : ℝ} (hx : 0 ≤ x) :
    bmtConjugate τ x ≤ x * Real.log H + H + 2 * bmtConjugate σ (x / 2) := by
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  rw [bmtConjugate_def]
  refine csSup_le ⟨x * 0 - expPullback τ 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨y, _, rfl⟩; dsimp only
  let u : ℝ := y - Real.log H
  have hyu_exp : Real.exp y = H * Real.exp u := by
    dsimp only [u]; rw [Real.exp_sub, Real.exp_log hH_pos]; field_simp [hH_pos.ne']
  have hτ : 2 * expPullback σ u ≤ expPullback τ y + H := by
    rw [expPullback_apply, expPullback_apply, hyu_exp]; exact hb (Real.exp u) (Real.exp_pos u).le
  have hconj : (x / 2) * u - expPullback σ u ≤ bmtConjugate σ (x / 2) := by
    rcases le_or_gt 0 u with hu | hu
    · exact le_bmtConjugate hσ (x / 2) hu
    · rw [expPullback_eq_zero_of_nonpos hσ.hasOmega0 hu.le, sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le).trans
        (bmtConjugate_nonneg hσ _)
  have hyu : x * y = x * Real.log H + 2 * ((x / 2) * u) := by dsimp only [u]; ring
  linarith [hτ, hconj, hyu]

private lemma bmtMatrixWeight_mixed_omega6 {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ t ≥ 0, 2 * σ t ≤ τ (H * t) + H) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℕ) :
    bmtMatrixWeight τ (2 * ℓ) p ≤ Real.exp (H / (2 * ℓ)) * H ^ p * bmtMatrixWeight σ ℓ p := by
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hmul := mul_le_mul_of_nonneg_left (bmtConjugate_mixed_omega6 hσ hH hb
    (mul_nonneg (by positivity : 0 ≤ 2 * ℓ) (Nat.cast_nonneg p)))
    (one_div_pos.mpr (by positivity : 0 < 2 * ℓ)).le
  have hexp : Real.exp (H / (2 * ℓ)) * H ^ p * bmtMatrixWeight σ ℓ p = Real.exp ((1 / (2 * ℓ)) *
      (2 * ℓ * p * Real.log H + H + 2 * bmtConjugate σ (2 * ℓ * p / 2))) := by
    rw [bmtMatrixWeight_apply, show H ^ p = Real.exp ((p : ℝ) * Real.log H) by
        rw [Real.exp_nat_mul, Real.exp_log hH_pos], ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hℓ.ne']; ring
  rw [bmtMatrixWeight_apply, hexp]; exact Real.exp_le_exp.mpr hmul

private lemma stepDomRoumieu_matrix_to_assoc {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixRoumieuOmega1 W) :
    StepDomRoumieu (fun ι h ↦ seqWeight (W ι) h)
      (fun ι ℓ ↦ bmtMatrixWeight (assocFun1D (W ι)) ℓ) := by
  have hWc := isStdLCMatrix_iff.mp hW
  have hpow2 : ∀ k : ℕ, ∀ ι > 0, ∀ ℓ > 0, ∃ ι₁ > 0, ∃ ℓ₁ > 0, ∃ D ≥ (0 : ℝ), ∀ p : ℕ,
      ((2 : ℝ) ^ k) ^ p * bmtMatrixWeight (assocFun1D (W ι)) ℓ p ≤
        D * bmtMatrixWeight (assocFun1D (W ι₁)) ℓ₁ p := by
    intro k; induction k with
    | zero => intro ι hι ℓ hℓ; exact ⟨ι, hι, ℓ, hℓ, 1, zero_le_one, fun p ↦ by simp⟩
    | succ k ih =>
      intro ι hι ℓ hℓ
      obtain ⟨ι₁, hι₁, ℓ₁, hℓ₁, D₀, hD₀, hb₀⟩ := ih ι hι ℓ hℓ
      obtain ⟨ι₂, hι₂, hle⟩ := h1 ι₁ hι₁
      obtain ⟨L, hL, hbound⟩ := weightFunLe_two_mul_global
        (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁)) (isBMTWeight_assocFun1D (hWc.2 ι₂ hι₂)) hle
      refine ⟨ι₂, hι₂, L * ℓ₁, mul_pos (by linarith) hℓ₁, D₀ * Real.exp (1 / ℓ₁),
        mul_nonneg hD₀ (Real.exp_pos _).le, fun p ↦ ?_⟩
      have hs := mul_le_mul_of_nonneg_left (bmtMatrixWeight_mixed_two_pow
        (isBMTWeight_assocFun1D (hWc.2 ι₂ hι₂)) hL hbound hℓ₁ p) hD₀
      have hm := mul_le_mul_of_nonneg_left (hb₀ p) (pow_nonneg zero_le_two p)
      rw [pow_succ', mul_pow, mul_assoc]; nlinarith
  rw [stepDomRoumieu_iff]; intro ι hι h hh
  obtain ⟨k, hk0⟩ := exists_nat_gt h
  have hk : h ≤ (2 : ℝ) ^ k :=
    hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  obtain ⟨ι₁, hι₁, ℓ₁, hℓ₁, D, hD, hb⟩ := hpow2 k ι hι 1 zero_lt_one
  refine ⟨ι₁, hι₁, ℓ₁, hℓ₁, D, hD, fun p ↦ ?_⟩
  rw [seqWeight_apply, ← bmtMatrixWeight_assocFun1D_one (hWc.2 ι hι) p]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hk p)
    (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight _ 1) p).le).trans (hb p)

private lemma stepDomRoumieu_assoc_to_matrix {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h6 : HasMatrixRoumieuOmega6 W) :
    StepDomRoumieu (fun ι ℓ ↦ bmtMatrixWeight (assocFun1D (W ι)) ℓ)
      (fun ι h ↦ seqWeight (W ι) h) := by
  have hWc := isStdLCMatrix_iff.mp hW
  have hdiv2 : ∀ k : ℕ, ∀ ι > 0, ∀ ℓ > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ p : ℕ,
      bmtMatrixWeight (assocFun1D (W ι)) ℓ p ≤
        D * H ^ p * bmtMatrixWeight (assocFun1D (W ι₁)) (ℓ / (2 : ℝ) ^ k) p := by
    intro k; induction k with
    | zero => intro ι hι ℓ _; exact ⟨ι, hι, 1, le_rfl, 1, le_rfl, fun p ↦ by simp⟩
    | succ k ih =>
      intro ι hι ℓ hℓ
      obtain ⟨ι₁, hι₁, H₁, hH₁, D₁, hD₁, hb₁⟩ := ih ι hι ℓ hℓ
      obtain ⟨ι₂, hι₂, H₂, hH₂, hb₂⟩ := h6 ι₁ hι₁
      have hℓk : 0 < ℓ / (2 : ℝ) ^ k := div_pos hℓ (by positivity)
      have hstep := bmtMatrixWeight_mixed_omega6 (isBMTWeight_assocFun1D (hWc.2 ι₂ hι₂))
        hH₂ hb₂ (half_pos hℓk)
      have h2eq : 2 * (ℓ / (2 : ℝ) ^ k / 2) = ℓ / (2 : ℝ) ^ k := by ring
      have hpeq : ℓ / (2 : ℝ) ^ k / 2 = ℓ / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ', div_div, mul_comm ((2 : ℝ) ^ k) 2]
      have hH₂p : 0 ≤ H₂ := (lt_of_lt_of_le zero_lt_one hH₂).le
      have hD₁p : 0 ≤ D₁ := (lt_of_lt_of_le zero_lt_one hD₁).le
      have hH₁p : 0 ≤ H₁ := (lt_of_lt_of_le zero_lt_one hH₁).le
      refine ⟨ι₂, hι₂, H₁ * H₂, one_le_mul_of_one_le_of_one_le hH₁ hH₂,
        D₁ * Real.exp (H₂ / (ℓ / (2 : ℝ) ^ k)),
        one_le_mul_of_one_le_of_one_le hD₁ (Real.one_le_exp (div_nonneg hH₂p hℓk.le)), fun p ↦ ?_⟩
      have hs := hstep p; rw [h2eq, hpeq] at hs
      have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hD₁p (pow_nonneg hH₁p p))
      rw [mul_pow]; nlinarith [hb₁ p]
  rw [stepDomRoumieu_iff]; intro ι hι ℓ hℓ
  obtain ⟨k, hk0⟩ := exists_nat_gt ℓ
  have hle1 : ℓ / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr
    (hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le))
  obtain ⟨ι₁, hι₁, H, hH, D, hD, hb⟩ := hdiv2 k ι hι ℓ hℓ
  have hHp : 0 ≤ H := (lt_of_lt_of_le zero_lt_one hH).le
  have hDp : 0 ≤ D := (lt_of_lt_of_le zero_lt_one hD).le
  refine ⟨ι₁, hι₁, H, lt_of_lt_of_le zero_lt_one hH, D, hDp, fun p ↦ ?_⟩
  have hmono : bmtMatrixWeight (assocFun1D (W ι₁)) (ℓ / (2 : ℝ) ^ k) p ≤ W ι₁ p := by
    rw [← bmtMatrixWeight_assocFun1D_one (hWc.2 ι₁ hι₁) p]
    exact bmtMatrixWeight_mono_param (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁))
      (div_pos hℓ (by positivity)) hle1 p
  rw [seqWeight_apply, ← mul_assoc]
  exact (hb p).trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hDp (pow_nonneg hHp p)))

private lemma stepDomBeurling_assoc_to_matrix {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixBeurlingOmega1 W) :
    StepDomBeurling (fun ι ℓ ↦ bmtMatrixWeight (assocFun1D (W ι)) ℓ)
      (fun ι h ↦ seqWeight (W ι) h) := by
  have hWc := isStdLCMatrix_iff.mp hW
  have hpow2 : ∀ k : ℕ, ∀ ι > 0, ∃ ι₁ > 0, ∃ L ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ p : ℕ,
      ((2 : ℝ) ^ k) ^ p * bmtMatrixWeight (assocFun1D (W ι₁)) (1 / L) p ≤
        D * bmtMatrixWeight (assocFun1D (W ι)) 1 p := by
    intro k; induction k with
    | zero => intro ι hι; exact ⟨ι, hι, 1, le_rfl, 1, le_rfl, fun p ↦ by simp⟩
    | succ k ih =>
      intro ι hι
      obtain ⟨ι₁, hι₁, L₁, hL₁, D₁, hD₁, hb₁⟩ := ih ι hι
      obtain ⟨ι₂, hι₂, hle⟩ := h1 ι₁ hι₁
      obtain ⟨L₂, hL₂, hbound⟩ := weightFunLe_two_mul_global
        (isBMTWeight_assocFun1D (hWc.2 ι₂ hι₂)) (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁)) hle
      have hL1p : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁
      have hL2p : 0 < L₂ := lt_of_lt_of_le zero_lt_one hL₂
      have hℓ2 : 0 < 1 / (L₁ * L₂) := one_div_pos.mpr (mul_pos hL1p hL2p)
      refine ⟨ι₂, hι₂, L₁ * L₂, one_le_mul_of_one_le_of_one_le hL₁ hL₂,
        D₁ * Real.exp (L₁ * L₂), one_le_mul_of_one_le_of_one_le hD₁
          (Real.one_le_exp (by positivity)), fun p ↦ ?_⟩
      have hstep := bmtMatrixWeight_mixed_two_pow (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁))
        hL₂ hbound hℓ2 p
      rw [show L₂ * (1 / (L₁ * L₂)) = 1 / L₁ by field_simp [hL1p.ne', hL2p.ne'],
        show 1 / (1 / (L₁ * L₂)) = L₁ * L₂ by field_simp [hL1p.ne', hL2p.ne']] at hstep
      have hm1 := mul_le_mul_of_nonneg_left hstep (pow_nonneg (pow_nonneg zero_le_two k) p)
      have hm2 := mul_le_mul_of_nonneg_left (hb₁ p) (Real.exp_pos (L₁ * L₂)).le
      rw [pow_succ', mul_pow]; nlinarith
  rw [stepDomBeurling_iff]; intro ι hι h hh
  obtain ⟨k, hk0⟩ := exists_nat_gt h⁻¹
  have hk : h⁻¹ ≤ (2 : ℝ) ^ k :=
    hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  obtain ⟨ι₁, hι₁, L, hL, D, hD, hb⟩ := hpow2 k ι hι
  refine ⟨ι₁, hι₁, 1 / L, one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hL), D,
    (lt_of_lt_of_le zero_lt_one hD).le, fun p ↦ ?_⟩
  rw [seqWeight_apply, ← bmtMatrixWeight_assocFun1D_one (hWc.2 ι hι) p]
  have h1' : (h⁻¹) ^ p * bmtMatrixWeight (assocFun1D (W ι₁)) (1 / L) p ≤
      D * bmtMatrixWeight (assocFun1D (W ι)) 1 p :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hh).le hk p)
      (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight _ _) p).le).trans (hb p)
  have hmul := mul_le_mul_of_nonneg_left h1' (pow_nonneg hh.le p)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul] at hmul
  exact hmul.trans_eq (by ring)

private lemma stepDomBeurling_matrix_to_assoc {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h6 : HasMatrixBeurlingOmega6 W) :
    StepDomBeurling (fun ι h ↦ seqWeight (W ι) h)
      (fun ι ℓ ↦ bmtMatrixWeight (assocFun1D (W ι)) ℓ) := by
  have hWc := isStdLCMatrix_iff.mp hW
  have hmul2 : ∀ k : ℕ, ∀ ι > 0, ∀ ℓ > 0, ∃ ι₁ > 0, ∃ H ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ p : ℕ,
      bmtMatrixWeight (assocFun1D (W ι₁)) ((2 : ℝ) ^ k * ℓ) p ≤
        D * H ^ p * bmtMatrixWeight (assocFun1D (W ι)) ℓ p := by
    intro k; induction k with
    | zero => intro ι hι ℓ _; exact ⟨ι, hι, 1, le_rfl, 1, le_rfl, fun p ↦ by simp⟩
    | succ k ih =>
      intro ι hι ℓ hℓ
      obtain ⟨ι₁, hι₁, H₁, hH₁, D₁, hD₁, hb₁⟩ := ih ι hι ℓ hℓ
      obtain ⟨ι₂, hι₂, H₂, hH₂, hb₂⟩ := h6 ι₁ hι₁
      have hℓk : 0 < (2 : ℝ) ^ k * ℓ := mul_pos (by positivity) hℓ
      have hstep := bmtMatrixWeight_mixed_omega6 (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁))
        hH₂ hb₂ hℓk
      have h2eq : 2 * ((2 : ℝ) ^ k * ℓ) = (2 : ℝ) ^ (k + 1) * ℓ := by rw [pow_succ']; ring
      refine ⟨ι₂, hι₂, H₂ * H₁, one_le_mul_of_one_le_of_one_le hH₂ hH₁,
        Real.exp (H₂ / (2 * ((2 : ℝ) ^ k * ℓ))) * D₁,
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hD₁, fun p ↦ ?_⟩
      have hs := hstep p
      have hm := mul_le_mul_of_nonneg_left (hb₁ p) (mul_nonneg
        (Real.exp_pos (H₂ / (2 * ((2 : ℝ) ^ k * ℓ)))).le
        (pow_nonneg (lt_of_lt_of_le zero_lt_one hH₂).le p))
      rw [h2eq] at hs hm ⊢; rw [mul_pow]; exact hs.trans (hm.trans_eq (by ring))
  rw [stepDomBeurling_iff]; intro ι hι ℓ hℓ
  obtain ⟨k, hk0⟩ := exists_nat_gt ℓ⁻¹
  have hge1 : 1 ≤ (2 : ℝ) ^ k * ℓ := by
    have hk : ℓ⁻¹ ≤ (2 : ℝ) ^ k :=
      hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
    have hmul := mul_le_mul_of_nonneg_right hk hℓ.le
    rwa [inv_mul_cancel₀ hℓ.ne'] at hmul
  obtain ⟨ι₁, hι₁, H, hH, D, hD, hb⟩ := hmul2 k ι hι ℓ hℓ
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  refine ⟨ι₁, hι₁, H⁻¹, inv_pos.mpr hH_pos, D, (lt_of_lt_of_le zero_lt_one hD).le, fun p ↦ ?_⟩
  have hmono : W ι₁ p ≤ bmtMatrixWeight (assocFun1D (W ι₁)) ((2 : ℝ) ^ k * ℓ) p := by
    rw [← bmtMatrixWeight_assocFun1D_one (hWc.2 ι₁ hι₁) p]
    exact bmtMatrixWeight_mono_param (isBMTWeight_assocFun1D (hWc.2 ι₁ hι₁)) zero_lt_one hge1 p
  rw [seqWeight_apply]
  have h1 := mul_le_mul_of_nonneg_left (hmono.trans (hb p)) (pow_nonneg (inv_pos.mpr hH_pos).le p)
  exact h1.trans_eq (by rw [inv_pow]; field_simp [pow_ne_zero p hH_pos.ne'])

/-- `[equalitymixedOregular]` Thm 5.4 (Roumieu): `ℰ_{\{W\}}(U) ≃L[ℂ] ℰ_{\{ω_W\}}(U)`. -/
def ultradiffRoumieu_equiv_weightFunMatrix {d : ℕ} {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ}
    (hW : IsStdLCMatrix W) (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W) :
    UltradiffRoumieuSpace U W ≃L[ℂ] WeightFunMatrixRoumieuSpace U (fun ι ↦ assocFun1D (W ι)) :=
  (hasContinuousInclusion_ultraSmoothRoumieu
    (stepDomRoumieu_matrix_to_assoc hW ((hasMatrixRoumieuOmega1Var_iff_omega1 hW).mp h1))).toCLE
    (hasContinuousInclusion_ultraSmoothRoumieu
      (stepDomRoumieu_assoc_to_matrix hW ((hasMatrixRoumieuMG1D_iff_omega6 hW).mp hmg)))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultradiffRoumieu_equiv_weightFunMatrix_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W)
    (f : UltradiffRoumieuSpace U W) :
    (ultradiffRoumieu_equiv_weightFunMatrix hW h1 hmg f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultradiffRoumieu_equiv_weightFunMatrix_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W)
    (f : WeightFunMatrixRoumieuSpace U (fun ι ↦ assocFun1D (W ι))) :
    ((ultradiffRoumieu_equiv_weightFunMatrix hW h1 hmg).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[equalitymixedOregular]` Thm 5.4 (Roumieu test): `𝒟_{\{W\}}(U) ≃L[ℂ] 𝒟_{\{ω_W\}}(U)`. -/
def ultraTestRoumieu_equiv_weightFunMatrix {d : ℕ} {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ}
    (hW : IsStdLCMatrix W) (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W) :
    UltraTestRoumieuSpace U W ≃L[ℂ] UltraTestWeightRoumieuSpace U (fun ι ↦ assocFun1D (W ι)) :=
  (hasContinuousInclusion_ultraTestRoumieu
    (stepDomRoumieu_matrix_to_assoc hW ((hasMatrixRoumieuOmega1Var_iff_omega1 hW).mp h1))).toCLE
    (hasContinuousInclusion_ultraTestRoumieu
      (stepDomRoumieu_assoc_to_matrix hW ((hasMatrixRoumieuMG1D_iff_omega6 hW).mp hmg)))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestRoumieu_equiv_weightFunMatrix_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W)
    (f : UltraTestRoumieuSpace U W) :
    (ultraTestRoumieu_equiv_weightFunMatrix hW h1 hmg f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestRoumieu_equiv_weightFunMatrix_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixRoumieuOmega1Var W) (hmg : HasMatrixRoumieuMG1D W)
    (f : UltraTestWeightRoumieuSpace U (fun ι ↦ assocFun1D (W ι))) :
    ((ultraTestRoumieu_equiv_weightFunMatrix hW h1 hmg).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[equalitymixedOregular]` Thm 5.4 (Beurling): `ℰ_{(W)}(U) ≃L[ℂ] ℰ_{(ω_W)}(U)`. -/
def ultradiffBeurling_equiv_weightFunMatrix {d : ℕ} {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ}
    (hW : IsStdLCMatrix W) (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W) :
    UltradiffBeurlingSpace U W ≃L[ℂ] WeightFunMatrixBeurlingSpace U (fun ι ↦ assocFun1D (W ι)) :=
  (hasContinuousInclusion_ultraSmoothBeurling
    (stepDomBeurling_matrix_to_assoc hW ((hasMatrixBeurlingMG1D_iff_omega6 hW).mp hmg))).toCLE
    (hasContinuousInclusion_ultraSmoothBeurling
      (stepDomBeurling_assoc_to_matrix hW ((hasMatrixBeurlingOmega1Var_iff_omega1 hW).mp h1)))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultradiffBeurling_equiv_weightFunMatrix_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W)
    (f : UltradiffBeurlingSpace U W) :
    (ultradiffBeurling_equiv_weightFunMatrix hW h1 hmg f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultradiffBeurling_equiv_weightFunMatrix_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W)
    (f : WeightFunMatrixBeurlingSpace U (fun ι ↦ assocFun1D (W ι))) :
    ((ultradiffBeurling_equiv_weightFunMatrix hW h1 hmg).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

/-- `[equalitymixedOregular]` Thm 5.4 (Beurling test): `𝒟_{(W)}(U) ≃L[ℂ] 𝒟_{(ω_W)}(U)`. -/
def ultraTestBeurling_equiv_weightFunMatrix {d : ℕ} {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ}
    (hW : IsStdLCMatrix W) (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W) :
    UltraTestBeurlingSpace U W ≃L[ℂ] UltraTestWeightBeurlingSpace U (fun ι ↦ assocFun1D (W ι)) :=
  (hasContinuousInclusion_ultraTestBeurling
    (stepDomBeurling_matrix_to_assoc hW ((hasMatrixBeurlingMG1D_iff_omega6 hW).mp hmg))).toCLE
    (hasContinuousInclusion_ultraTestBeurling
      (stepDomBeurling_assoc_to_matrix hW ((hasMatrixBeurlingOmega1Var_iff_omega1 hW).mp h1)))
    UltraSubspace.val_injective UltraSubspace.val_injective

@[simp, grind =] theorem ultraTestBeurling_equiv_weightFunMatrix_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W)
    (f : UltraTestBeurlingSpace U W) :
    (ultraTestBeurling_equiv_weightFunMatrix hW h1 hmg f).val = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

@[simp, grind =] theorem ultraTestBeurling_equiv_weightFunMatrix_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (h1 : HasMatrixBeurlingOmega1Var W) (hmg : HasMatrixBeurlingMG1D W)
    (f : UltraTestWeightBeurlingSpace U (fun ι ↦ assocFun1D (W ι))) :
    ((ultraTestBeurling_equiv_weightFunMatrix hW h1 hmg).symm f).val = f.val :=
  HasContinuousInclusion.toCLE_symm_coe _ _
    UltraSubspace.val_injective UltraSubspace.val_injective f

end MixedOregularImpl

end Papers.arxiv_2607_28112
