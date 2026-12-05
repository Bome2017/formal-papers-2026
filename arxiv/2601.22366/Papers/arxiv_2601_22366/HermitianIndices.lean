module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Dritschel, Alejandra
   Maestripieri, James Rovnyak, "Hermitian indices and factorization of selfadjoint operators on
   a Kreĭn space", arXiv:2601.22366, https://arxiv.org/abs/2601.22366. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FundamentalSymmetry
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Hermitian Indices and Congruence Invariance of Self-Adjoint Operators

This module formalizes the $C$-inner product, Kreĭn congruence, Hermitian indices $h_\pm(C)$,
spectral attainment on Hilbert spaces, and congruence invariance from Sections 1 and 2 of
Dritschel, Maestripieri, and Rovnyak (`arXiv:2601.22366v1`) under standard Lean axioms.

## Main declarations

- **$C$-inner product, strict positivity/negativity, and $C$-orthogonality**:
  `Papers.arxiv_2601_22366.cInner`, `Papers.arxiv_2601_22366.IsCStrictlyPos`,
  `Papers.arxiv_2601_22366.IsCStrictlyNeg`, `Papers.arxiv_2601_22366.IsCOrtho`,
  `Papers.arxiv_2601_22366.IsCSubmoduleOrtho`.
- **Kreĭn congruence**: `Papers.arxiv_2601_22366.IsKreinCongruent`,
  `Papers.arxiv_2601_22366.exists_hilbert_congruent`,
  `Papers.arxiv_2601_22366.congruent_closedStrictlyPosEquiv`,
  `Papers.arxiv_2601_22366.congruent_closedStrictlyNegEquiv`,
  `Papers.arxiv_2601_22366.congruent_subspaceDim_eq`,
  `Papers.arxiv_2601_22366.congruent_isCOrtho_iff`.
- **Hermitian indices and spectral attainment**:
  `Papers.arxiv_2601_22366.posHermitianIndex`, `Papers.arxiv_2601_22366.negHermitianIndex`,
  `Papers.arxiv_2601_22366.hilbertPosSpectralSubspace`,
  `Papers.arxiv_2601_22366.hilbertNegSpectralSubspace`,
  `Papers.arxiv_2601_22366.hilbertZeroSpectralSubspace`,
  `Papers.arxiv_2601_22366.posHermitianIndex_ofHilbertSpace_eq`,
  `Papers.arxiv_2601_22366.negHermitianIndex_ofHilbertSpace_eq`,
  `Papers.arxiv_2601_22366.exists_closed_cStrictlyPos_subspaceDim_eq`,
  `Papers.arxiv_2601_22366.exists_closed_cStrictlyNeg_subspaceDim_eq`,
  `Papers.arxiv_2601_22366.IsKreinCongruent.posHermitianIndex_eq`,
  `Papers.arxiv_2601_22366.IsKreinCongruent.negHermitianIndex_eq`,
  `Papers.arxiv_2601_22366.exists_hilbert_congruent_same_indices`.

## Source correspondence

From `bk-2026-01-26.tex` (`arXiv:2601.22366v1`):

- `\label{S:Introduction and preliminaries}` (lines 161–172): `cInner`, `IsCStrictlyPos`,
  `IsCStrictlyNeg`, `IsCOrtho`, `IsCSubmoduleOrtho`.
- `\label{Sect2}` (lines 191–193): `IsKreinCongruent`, `IsKreinCongruent.refl`,
  `IsKreinCongruent.symm`, `IsKreinCongruent.trans`.
- `\label{LemmaA}` (Lemma 2.1): `exists_hilbert_congruent`.
- `\label{LemmaB}` (Lemma 2.2): `congruent_closedStrictlyPosEquiv`,
  `congruent_closedStrictlyNegEquiv`, `congruent_subspaceDim_eq`, `congruent_isCOrtho_iff`.
- `\label{defhermindices}` (Definition 2.3): `posHermitianIndex`, `negHermitianIndex`,
  `posHermitianIndex_one`, `negHermitianIndex_one`, `posHermitianIndex_zero`,
  `negHermitianIndex_zero`.
- `\label{indices-exist}` (Theorem 2.4): `posHermitianIndex_ofHilbertSpace_eq`,
  `negHermitianIndex_ofHilbertSpace_eq`, `exists_closed_cStrictlyPos_subspaceDim_eq`,
  `exists_closed_cStrictlyNeg_subspaceDim_eq`, `IsKreinCongruent.posHermitianIndex_eq`,
  `IsKreinCongruent.negHermitianIndex_eq`.
- `\label{congruent2sa}` (Corollary 2.5): `exists_hilbert_congruent_same_indices`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2601_22366

open Cardinal MeasureTheory Submodule TauCeti FundamentalSymmetry
open scoped InnerProductSpace

/-! ### $C$-inner product, $C$-strict positivity/negativity, and $C$-orthogonality -/

section CInnerProduct

universe u

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- The $C$-inner product `⟪f, g⟫_C := K.inner (C f) g` induced by an operator `C` on a Kreĭn
space `(H, K)`. -/
def cInner (K : KreinSpace H) (C : H →L[ℂ] H) (f g : H) : ℂ :=
  K.inner (C f) g

theorem cInner_def (K : KreinSpace H) (C : H →L[ℂ] H) (f g : H) :
    cInner K C f g = K.inner (C f) g :=
  rfl

@[simp, grind =]
theorem cInner_apply (K : KreinSpace H) (C : H →L[ℂ] H) (f g : H) :
    cInner K C f g = K.inner (C f) g :=
  rfl

/-- Conjugate symmetry of the $C$-inner product when `C` is Kreĭn self-adjoint. -/
theorem cInner_conj_symm {K : KreinSpace H} {C : H →L[ℂ] H} (hC : K.IsSelfAdjoint C) (f g : H) :
    starRingEnd ℂ (cInner K C f g) = cInner K C g f :=
  (K.conj_symm (C f) g).trans (hC.inner_eq g f).symm

/-- The diagonal $C$-quadratic form of a Kreĭn self-adjoint operator has zero imaginary part. -/
theorem im_cInner_self {K : KreinSpace H} {C : H →L[ℂ] H} (hC : K.IsSelfAdjoint C) (f : H) :
    (cInner K C f f).im = 0 :=
  hC.im_inner_self f

/-- A submodule `M` is $C$-strictly positive if `0 < (K.inner (C f) f).re` for every nonzero
`f ∈ M`. -/
def IsCStrictlyPos (K : KreinSpace H) (C : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ f ∈ M, f ≠ 0 → 0 < (K.inner (C f) f).re

@[simp, grind =]
theorem isCStrictlyPos_iff (K : KreinSpace H) (C : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCStrictlyPos K C M ↔ ∀ f ∈ M, f ≠ 0 → 0 < (K.inner (C f) f).re :=
  Iff.rfl

theorem isCStrictlyPos_bot (K : KreinSpace H) (C : H →L[ℂ] H) :
    IsCStrictlyPos K C ⊥ := by
  intro f hf hne
  simp only [Submodule.mem_bot] at hf
  exact False.elim (hne hf)

theorem IsCStrictlyPos.eq_zero_of_re_nonpos {K : KreinSpace H} {C : H →L[ℂ] H}
    {M : Submodule ℂ H} (hpos : IsCStrictlyPos K C M) {f : H} (hf : f ∈ M)
    (hre : (K.inner (C f) f).re ≤ 0) : f = 0 := by
  by_contra hne
  exact not_lt_of_ge hre (hpos f hf hne)

theorem IsCStrictlyPos.re_nonneg {K : KreinSpace H} {C : H →L[ℂ] H} {M : Submodule ℂ H}
    (hpos : IsCStrictlyPos K C M) {f : H} (hf : f ∈ M) : 0 ≤ (K.inner (C f) f).re := by
  rcases eq_or_ne f 0 with rfl | hne
  · simp
  · exact (hpos f hf hne).le

/-- A submodule `M` is $C$-strictly negative if `(K.inner (C f) f).re < 0` for every nonzero
`f ∈ M`. -/
def IsCStrictlyNeg (K : KreinSpace H) (C : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ f ∈ M, f ≠ 0 → (K.inner (C f) f).re < 0

@[simp, grind =]
theorem isCStrictlyNeg_iff (K : KreinSpace H) (C : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCStrictlyNeg K C M ↔ ∀ f ∈ M, f ≠ 0 → (K.inner (C f) f).re < 0 :=
  Iff.rfl

theorem isCStrictlyNeg_bot (K : KreinSpace H) (C : H →L[ℂ] H) :
    IsCStrictlyNeg K C ⊥ := by
  intro f hf hne
  simp only [Submodule.mem_bot] at hf
  exact False.elim (hne hf)

theorem IsCStrictlyNeg.eq_zero_of_re_nonneg {K : KreinSpace H} {C : H →L[ℂ] H}
    {M : Submodule ℂ H} (hneg : IsCStrictlyNeg K C M) {f : H} (hf : f ∈ M)
    (hre : 0 ≤ (K.inner (C f) f).re) : f = 0 := by
  by_contra hne
  exact not_lt_of_ge hre (hneg f hf hne)

theorem IsCStrictlyNeg.re_nonpos {K : KreinSpace H} {C : H →L[ℂ] H} {M : Submodule ℂ H}
    (hneg : IsCStrictlyNeg K C M) {f : H} (hf : f ∈ M) : (K.inner (C f) f).re ≤ 0 := by
  rcases eq_or_ne f 0 with rfl | hne
  · simp
  · exact (hneg f hf hne).le

/-- A submodule is $C$-strictly negative if and only if it is `(-C)`-strictly positive. -/
theorem isCStrictlyNeg_iff_isCStrictlyPos_neg [IsTopologicalAddGroup H]
    (K : KreinSpace H) (C : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCStrictlyNeg K C M ↔ IsCStrictlyPos K (-C) M := by
  simp only [isCStrictlyNeg_iff, isCStrictlyPos_iff, neg_apply, map_neg, LinearMap.neg_apply,
    Complex.neg_re, Left.neg_pos_iff]

/-- Two vectors `f, g` are $C$-orthogonal (`f ⊥_C g`) when `K.inner (C f) g = 0`. -/
def IsCOrtho (K : KreinSpace H) (C : H →L[ℂ] H) (f g : H) : Prop :=
  K.inner (C f) g = 0

@[simp, grind =]
theorem isCOrtho_iff (K : KreinSpace H) (C : H →L[ℂ] H) (f g : H) :
    IsCOrtho K C f g ↔ K.inner (C f) g = 0 :=
  Iff.rfl

theorem IsCOrtho.symm {K : KreinSpace H} {C : H →L[ℂ] H} (hC : K.IsSelfAdjoint C) {f g : H}
    (h : IsCOrtho K C f g) : IsCOrtho K C g f := by
  rw [isCOrtho_iff, hC.inner_eq, ← K.conj_symm, h, map_zero]

/-- Two submodules `M` and `N` are $C$-orthogonal (`M ⊥_C N`) when `K.inner (C f) g = 0` for all
`f ∈ M` and `g ∈ N`. -/
def IsCSubmoduleOrtho (K : KreinSpace H) (C : H →L[ℂ] H) (M N : Submodule ℂ H) : Prop :=
  ∀ f ∈ M, ∀ g ∈ N, K.inner (C f) g = 0

@[simp, grind =]
theorem isCSubmoduleOrtho_iff (K : KreinSpace H) (C : H →L[ℂ] H) (M N : Submodule ℂ H) :
    IsCSubmoduleOrtho K C M N ↔ ∀ f ∈ M, ∀ g ∈ N, K.inner (C f) g = 0 :=
  Iff.rfl

theorem IsCSubmoduleOrtho.symm {K : KreinSpace H} {C : H →L[ℂ] H} (hC : K.IsSelfAdjoint C)
    {M N : Submodule ℂ H} (h : IsCSubmoduleOrtho K C M N) : IsCSubmoduleOrtho K C N M :=
  fun g hg f hf ↦ IsCOrtho.symm hC (h f hf g hg)

end CInnerProduct

/-! ### Kreĭn congruence and Lemmas 2.1–2.2 -/

section Congruence

universe u v w

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
variable {K : Type v} [AddCommGroup K] [Module ℂ K] [TopologicalSpace K]

/-- Two bounded operators `A : H →L[ℂ] H` and `B : K →L[ℂ] K` on Kreĭn spaces `(H, K₁)` and
`(K, K₂)` are congruent if `A = X^{[*]} ∘L B ∘L X` for some topological linear isomorphism
`X : H ≃L[ℂ] K`. -/
def IsKreinCongruent (K₁ : KreinSpace H) (K₂ : KreinSpace K)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) : Prop :=
  ∃ X : H ≃L[ℂ] K, A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)

@[simp, grind =]
theorem isKreinCongruent_iff (K₁ : KreinSpace H) (K₂ : KreinSpace K)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    IsKreinCongruent K₁ K₂ A B ↔
      ∃ X : H ≃L[ℂ] K, A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K) :=
  Iff.rfl

theorem IsKreinCongruent.refl (K₁ : KreinSpace H) (A : H →L[ℂ] H) :
    IsKreinCongruent K₁ K₁ A A := by
  refine ⟨ContinuousLinearEquiv.refl ℂ H, ?_⟩
  change A = K₁.adjoint K₁ (ContinuousLinearMap.id ℂ H) ∘L A ∘L ContinuousLinearMap.id ℂ H
  rw [K₁.adjoint_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

theorem IsKreinCongruent.symm {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} (h : IsKreinCongruent K₁ K₂ A B) :
    IsKreinCongruent K₂ K₁ B A := by
  obtain ⟨X, rfl⟩ := h
  refine ⟨X.symm, ?_⟩
  have h1 :
      K₂.adjoint K₁ (X.symm : K →L[ℂ] H) ∘L
        (K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) ∘L
        (X.symm : K →L[ℂ] H) =
      (K₂.adjoint K₁ (X.symm : K →L[ℂ] H) ∘L K₁.adjoint K₂ (X : H →L[ℂ] K)) ∘L
        B ∘L ((X : H →L[ℂ] K) ∘L (X.symm : K →L[ℂ] H)) := by
    simp only [ContinuousLinearMap.comp_assoc]
  rw [h1, K₁.adjoint_symm_comp_adjoint K₂ X]
  ext y
  simp

theorem IsKreinCongruent.trans {L : Type w} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
    {K₁ : KreinSpace H} {K₂ : KreinSpace K} {K₃ : KreinSpace L}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {C : L →L[ℂ] L}
    (h₁ : IsKreinCongruent K₁ K₂ A B) (h₂ : IsKreinCongruent K₂ K₃ B C) :
    IsKreinCongruent K₁ K₃ A C := by
  obtain ⟨X, rfl⟩ := h₁
  obtain ⟨Y, rfl⟩ := h₂
  refine ⟨X.trans Y, ?_⟩
  have hcoe : ((X.trans Y : H ≃L[ℂ] L) : H →L[ℂ] L) = (Y : K →L[ℂ] L) ∘L (X : H →L[ℂ] K) := rfl
  rw [hcoe, K₁.adjoint_comp K₂ K₃]
  simp only [ContinuousLinearMap.comp_assoc]

theorem isSelfAdjoint_ofHilbertSpace_iff {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (D : E →L[ℂ] E) :
    (KreinSpace.ofHilbertSpace E).IsSelfAdjoint D ↔ _root_.IsSelfAdjoint D := by
  rw [KreinSpace.isSelfAdjoint_iff, KreinSpace.adjoint_ofHilbertSpace,
    ContinuousLinearMap.isSelfAdjoint_iff']

/-- Every Kreĭn self-adjoint operator on a Kreĭn space is congruent to a Hilbert self-adjoint
operator on a complete complex Hilbert space. -/
theorem exists_hilbert_congruent (K₁ : KreinSpace H) {C : H →L[ℂ] H} (hC : K₁.IsSelfAdjoint C) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (D : E →L[ℂ] E),
      _root_.IsSelfAdjoint D ∧ IsKreinCongruent K₁ (KreinSpace.ofHilbertSpace E) C D := by
  let A := K₁.associatedHilbertSpace
  let X : H ≃L[ℂ] A.Carrier := A.toCarrier
  let D : A.Carrier →L[ℂ] A.Carrier :=
    (KreinSpace.ofHilbertSpace A.Carrier).adjoint K₁ (X.symm : A.Carrier →L[ℂ] H) ∘L
      C ∘L (X.symm : A.Carrier →L[ℂ] H)
  have hD_krein : (KreinSpace.ofHilbertSpace A.Carrier).IsSelfAdjoint D :=
    hC.adjoint_comp_self_comp (X.symm : A.Carrier →L[ℂ] H)
  have hcong : IsKreinCongruent (KreinSpace.ofHilbertSpace A.Carrier) K₁ D C := ⟨X.symm, rfl⟩
  exact ⟨A.Carrier, inferInstance, inferInstance, inferInstance, D,
    (isSelfAdjoint_ofHilbertSpace_iff D).mp hD_krein, hcong.symm⟩

/-- A congruence `A = X^{[*]} ∘L B ∘L X` intertwines the $A$-inner product and the $B$-inner
product. -/
theorem cInner_map_of_eq_adjoint_comp {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {X : H ≃L[ℂ] K}
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) (f g : H) :
    cInner K₁ A f g = cInner K₂ B (X f) (X g) := by
  rw [cInner_apply, hA]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [← K₁.conj_symm, ← K₁.inner_apply_left, K₂.conj_symm]
  simp only [ContinuousLinearEquiv.coe_coe, cInner_apply]

theorem isCStrictlyPos_map_iff_of_eq_adjoint_comp {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {X : H ≃L[ℂ] K}
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) (M : Submodule ℂ H) :
    IsCStrictlyPos K₁ A M ↔ IsCStrictlyPos K₂ B (M.map X.toLinearMap) := by
  refine ⟨fun hpos u hu hune ↦ ?_, fun hpos f hf hfne ↦ ?_⟩
  · rcases Submodule.mem_map.mp hu with ⟨f, hf, rfl⟩
    have hfne : f ≠ 0 := fun h0 ↦ hune (by simp [h0])
    have heq : (K₁.inner (A f) f).re = (K₂.inner (B (X f)) (X f)).re :=
      congrArg Complex.re (cInner_map_of_eq_adjoint_comp hA f f)
    change 0 < (K₂.inner (B (X f)) (X f)).re
    rw [← heq]
    exact hpos f hf hfne
  · have hXf : X f ∈ M.map X.toLinearMap := Submodule.mem_map_of_mem hf
    have hXfne : X f ≠ 0 := fun h0 ↦ hfne (X.map_eq_zero_iff.mp h0)
    have heq : (K₁.inner (A f) f).re = (K₂.inner (B (X f)) (X f)).re :=
      congrArg Complex.re (cInner_map_of_eq_adjoint_comp hA f f)
    rw [heq]
    exact hpos (X f) hXf hXfne

theorem isCStrictlyNeg_map_iff_of_eq_adjoint_comp {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {X : H ≃L[ℂ] K}
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) (M : Submodule ℂ H) :
    IsCStrictlyNeg K₁ A M ↔ IsCStrictlyNeg K₂ B (M.map X.toLinearMap) := by
  refine ⟨fun hneg u hu hune ↦ ?_, fun hneg f hf hfne ↦ ?_⟩
  · rcases Submodule.mem_map.mp hu with ⟨f, hf, rfl⟩
    have hfne : f ≠ 0 := fun h0 ↦ hune (by simp [h0])
    have heq : (K₁.inner (A f) f).re = (K₂.inner (B (X f)) (X f)).re :=
      congrArg Complex.re (cInner_map_of_eq_adjoint_comp hA f f)
    change (K₂.inner (B (X f)) (X f)).re < 0
    rw [← heq]
    exact hneg f hf hfne
  · have hXf : X f ∈ M.map X.toLinearMap := Submodule.mem_map_of_mem hf
    have hXfne : X f ≠ 0 := fun h0 ↦ hfne (X.map_eq_zero_iff.mp h0)
    have heq : (K₁.inner (A f) f).re = (K₂.inner (B (X f)) (X f)).re :=
      congrArg Complex.re (cInner_map_of_eq_adjoint_comp hA f f)
    rw [heq]
    exact hneg (X f) hXf hXfne

theorem submodule_map_symm_map (X : H ≃L[ℂ] K) (M : Submodule ℂ H) :
    (M.map X.toLinearMap).map X.symm.toLinearMap = M := by
  ext f
  simp only [Submodule.mem_map]
  refine ⟨?_, fun hf ↦ ⟨X f, ⟨f, hf, rfl⟩, X.symm_apply_apply f⟩⟩
  rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  simpa using hg

theorem submodule_map_map_symm (X : H ≃L[ℂ] K) (N : Submodule ℂ K) :
    (N.map X.symm.toLinearMap).map X.toLinearMap = N :=
  submodule_map_symm_map X.symm N

/-- A congruence `A = X^{[*]} ∘L B ∘L X` induces a bijection `M ↦ X '' M` between closed
$A$-strictly positive subspaces of `H` and closed $B$-strictly positive subspaces of `K`. -/
def congruent_closedStrictlyPosEquiv {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} (X : H ≃L[ℂ] K)
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) :
    { M : Submodule ℂ H // IsClosed (M : Set H) ∧ IsCStrictlyPos K₁ A M } ≃
      { N : Submodule ℂ K // IsClosed (N : Set K) ∧ IsCStrictlyPos K₂ B N } where
  toFun M :=
    ⟨M.1.map X.toLinearMap,
      X.toHomeomorph.isClosed_image.mpr M.2.1,
      (isCStrictlyPos_map_iff_of_eq_adjoint_comp hA M.1).mp M.2.2⟩
  invFun N :=
    ⟨N.1.map X.symm.toLinearMap,
      X.symm.toHomeomorph.isClosed_image.mpr N.2.1,
      (isCStrictlyPos_map_iff_of_eq_adjoint_comp hA _).mpr
        (by rw [submodule_map_map_symm]; exact N.2.2)⟩
  left_inv M := Subtype.ext (submodule_map_symm_map X M.1)
  right_inv N := Subtype.ext (submodule_map_map_symm X N.1)

/-- A congruence `A = X^{[*]} ∘L B ∘L X` induces a bijection `M ↦ X '' M` between closed
$A$-strictly negative subspaces of `H` and closed $B$-strictly negative subspaces of `K`. -/
def congruent_closedStrictlyNegEquiv {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} (X : H ≃L[ℂ] K)
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) :
    { M : Submodule ℂ H // IsClosed (M : Set H) ∧ IsCStrictlyNeg K₁ A M } ≃
      { N : Submodule ℂ K // IsClosed (N : Set K) ∧ IsCStrictlyNeg K₂ B N } where
  toFun M :=
    ⟨M.1.map X.toLinearMap,
      X.toHomeomorph.isClosed_image.mpr M.2.1,
      (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hA M.1).mp M.2.2⟩
  invFun N :=
    ⟨N.1.map X.symm.toLinearMap,
      X.symm.toHomeomorph.isClosed_image.mpr N.2.1,
      (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hA _).mpr
        (by rw [submodule_map_map_symm]; exact N.2.2)⟩
  left_inv M := Subtype.ext (submodule_map_symm_map X M.1)
  right_inv N := Subtype.ext (submodule_map_map_symm X N.1)

/-- The correspondence `M ↦ X '' M` preserves closed-subspace dimension across universes. -/
theorem congruent_subspaceDim_eq (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    Cardinal.lift.{v} (K₁.subspaceDim M hM) =
      Cardinal.lift.{u}
        (K₂.subspaceDim (M.map X.toLinearMap) (X.toHomeomorph.isClosed_image.mpr hM)) :=
  K₁.subspaceDim_map_equiv K₂ X M hM

/-- Same-universe specialization of `congruent_subspaceDim_eq`. -/
theorem congruent_subspaceDim_eq' {K' : Type u} [AddCommGroup K'] [Module ℂ K']
    [TopologicalSpace K'] (K₁ : KreinSpace H) (K₂ : KreinSpace K') (X : H ≃L[ℂ] K')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    K₁.subspaceDim M hM =
      K₂.subspaceDim (M.map X.toLinearMap) (X.toHomeomorph.isClosed_image.mpr hM) :=
  K₁.subspaceDim_map_equiv' K₂ X M hM

/-- Under `A = X^{[*]} ∘L B ∘L X`, vectors `f, g` are $A$-orthogonal if and only if `X f, X g`
are $B$-orthogonal. -/
theorem congruent_isCOrtho_iff {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} {X : H ≃L[ℂ] K}
    (hA : A = K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L B ∘L (X : H →L[ℂ] K)) (f g : H) :
    IsCOrtho K₁ A f g ↔ IsCOrtho K₂ B (X f) (X g) := by
  rw [isCOrtho_iff, isCOrtho_iff, ← cInner_apply K₁ A, ← cInner_apply K₂ B,
    cInner_map_of_eq_adjoint_comp hA]

end Congruence

/-! ### Hermitian indices `posHermitianIndex` and `negHermitianIndex` -/

section HermitianIndicesDef

universe u

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- The positive Hermitian index `h₊(C)` of an operator `C` on a Kreĭn space `(H, K)`. -/
def posHermitianIndex (K : KreinSpace H) (C : H →L[ℂ] H) : Cardinal.{u} :=
  sSup { d : Cardinal.{u} |
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyPos K C M ∧ K.subspaceDim M hM = d }

/-- Definitional equation for `posHermitianIndex`. -/
theorem posHermitianIndex_def (K : KreinSpace H) (C : H →L[ℂ] H) :
    posHermitianIndex K C =
      sSup { d : Cardinal.{u} |
        ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
          IsCStrictlyPos K C M ∧ K.subspaceDim M hM = d } :=
  rfl

/-- The negative Hermitian index `h₋(C)` of an operator `C` on a Kreĭn space `(H, K)`. -/
def negHermitianIndex (K : KreinSpace H) (C : H →L[ℂ] H) : Cardinal.{u} :=
  sSup { d : Cardinal.{u} |
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyNeg K C M ∧ K.subspaceDim M hM = d }

/-- Definitional equation for `negHermitianIndex`. -/
theorem negHermitianIndex_def (K : KreinSpace H) (C : H →L[ℂ] H) :
    negHermitianIndex K C =
      sSup { d : Cardinal.{u} |
        ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
          IsCStrictlyNeg K C M ∧ K.subspaceDim M hM = d } :=
  rfl

theorem subspaceDim_le_associatedHilbertDim (K : KreinSpace H) (M : Submodule ℂ H)
    (hM : IsClosed (M : Set H)) :
    K.subspaceDim M hM ≤ InnerProductSpace.hilbertDim ℂ K.associatedHilbertSpace.Carrier := by
  let _inst : CompleteSpace (M.map K.associatedHilbertSpace.toCarrier.toLinearMap) :=
    (K.associatedHilbertSpace.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  exact Submodule.hilbertDim_le _

theorem bddAbove_cStrictlyPosDim (K : KreinSpace H) (C : H →L[ℂ] H) :
    BddAbove { d : Cardinal.{u} |
      ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
        IsCStrictlyPos K C M ∧ K.subspaceDim M hM = d } := by
  refine ⟨InnerProductSpace.hilbertDim ℂ K.associatedHilbertSpace.Carrier, ?_⟩
  rintro d ⟨M, hM, _, rfl⟩
  exact subspaceDim_le_associatedHilbertDim K M hM

theorem bddAbove_cStrictlyNegDim (K : KreinSpace H) (C : H →L[ℂ] H) :
    BddAbove { d : Cardinal.{u} |
      ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
        IsCStrictlyNeg K C M ∧ K.subspaceDim M hM = d } := by
  refine ⟨InnerProductSpace.hilbertDim ℂ K.associatedHilbertSpace.Carrier, ?_⟩
  rintro d ⟨M, hM, _, rfl⟩
  exact subspaceDim_le_associatedHilbertDim K M hM

theorem subspaceDim_le_posHermitianIndex {K : KreinSpace H} {C : H →L[ℂ] H}
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (hpos : IsCStrictlyPos K C M) :
    K.subspaceDim M hM ≤ posHermitianIndex K C :=
  le_csSup (bddAbove_cStrictlyPosDim K C) ⟨M, hM, hpos, rfl⟩

theorem subspaceDim_le_negHermitianIndex {K : KreinSpace H} {C : H →L[ℂ] H}
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (hneg : IsCStrictlyNeg K C M) :
    K.subspaceDim M hM ≤ negHermitianIndex K C :=
  le_csSup (bddAbove_cStrictlyNegDim K C) ⟨M, hM, hneg, rfl⟩

private def subspaceSubtypeEquivMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃L[ℂ] E₂) (M : Submodule ℂ E₁) : M ≃L[ℂ] M.map e.toLinearMap where
  toLinearEquiv := e.toLinearEquiv.submoduleMap M
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

private def subspaceOfEq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M N : Submodule ℂ E) (h : M = N) : M ≃L[ℂ] N where
  toLinearEquiv := LinearEquiv.ofEq M N h
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

private lemma subspaceDim_bot (K : KreinSpace H) (hbot : IsClosed ((⊥ : Submodule ℂ H) : Set H)) :
    K.subspaceDim ⊥ hbot = 0 := by
  let A := K.associatedHilbertSpace
  rw [K.subspaceDim_eq_hilbertDim_map A ⊥ hbot]
  let _instMap : CompleteSpace ((⊥ : Submodule ℂ H).map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr hbot).completeSpace_coe
  let _instBot : CompleteSpace (⊥ : Submodule ℂ A.Carrier) :=
    (isClosed_singleton (x := (0 : A.Carrier))).completeSpace_coe
  have hsub : ((⊥ : Submodule ℂ H).map A.toCarrier.toLinearMap) = ⊥ := Submodule.map_bot _
  rw [(subspaceOfEq _ _ hsub).hilbertDim_eq', InnerProductSpace.hilbertDim_eq_finrank, finrank_bot]
  simp

theorem posHermitianIndex_le_of_forall {K : KreinSpace H} {C : H →L[ℂ] H} {d : Cardinal.{u}}
    (hd : ∀ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyPos K C M → K.subspaceDim M hM ≤ d) :
    posHermitianIndex K C ≤ d := by
  have : T2Space H := K.t2Space
  refine csSup_le ⟨0, ⊥, isClosed_singleton, isCStrictlyPos_bot K C, subspaceDim_bot K _⟩ ?_
  rintro _ ⟨M, hM, hpos, rfl⟩
  exact hd M hM hpos

theorem negHermitianIndex_le_of_forall {K : KreinSpace H} {C : H →L[ℂ] H} {d : Cardinal.{u}}
    (hd : ∀ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyNeg K C M → K.subspaceDim M hM ≤ d) :
    negHermitianIndex K C ≤ d := by
  have : T2Space H := K.t2Space
  refine csSup_le ⟨0, ⊥, isClosed_singleton, isCStrictlyNeg_bot K C, subspaceDim_bot K _⟩ ?_
  rintro _ ⟨M, hM, hneg, rfl⟩
  exact hd M hM hneg

/-- The negative Hermitian index of `C` equals the positive Hermitian index of `-C`. -/
theorem negHermitianIndex_eq_posHermitianIndex_neg [IsTopologicalAddGroup H]
    (K : KreinSpace H) (C : H →L[ℂ] H) :
    negHermitianIndex K C = posHermitianIndex K (-C) := by
  simp only [negHermitianIndex, posHermitianIndex, isCStrictlyNeg_iff_isCStrictlyPos_neg]

/-- The positive Hermitian index of the identity operator equals `K.posIndex`. -/
theorem posHermitianIndex_one (K : KreinSpace H) :
    posHermitianIndex K 1 = K.posIndex := by
  let A := K.associatedHilbertSpace
  have hpos_eq : K.posIndex =
      let _inst : CompleteSpace A.symmetry.fundamentalPosEigenspace :=
        A.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalPosEigenspace :=
    K.posIndex_eq_hilbertDim_fundamentalPosEigenspace A K.inner_eq_associatedHilbertSpace
  refine le_antisymm ?_ ?_
  · refine posHermitianIndex_le_of_forall fun M hM hpos ↦ ?_
    rw [K.subspaceDim_eq_hilbertDim_map A M hM, hpos_eq]
    let N : Submodule ℂ A.Carrier := M.map A.toCarrier.toLinearMap
    let _instN : CompleteSpace N :=
      (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
    let _instPos : CompleteSpace A.symmetry.fundamentalPosEigenspace :=
      A.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
    let P₂ : A.Carrier →L[ℂ] A.Carrier :=
      ((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ A.Carrier + A.symmetry)
    have hP₂_mem : ∀ w : A.Carrier, P₂ w ∈ A.symmetry.fundamentalPosEigenspace := fun w ↦ by
      rw [ContinuousLinearMap.mem_fundamentalPosEigenspace]
      simp [P₂, map_add, A.isSignature.apply_apply, add_comm]
    have hQ₂_mem : ∀ w : A.Carrier, w - P₂ w ∈ A.symmetry.fundamentalNegEigenspace := fun w ↦ by
      rw [ContinuousLinearMap.mem_fundamentalNegEigenspace]
      have hsub : w - P₂ w = ((2 : ℂ)⁻¹) • (w - A.symmetry w) := by
        have h2 : (2 : ℂ) • (w - P₂ w) = w - A.symmetry w := by
          simp only [P₂, smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_sub]
          rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul ℂ w]
          abel
        rw [← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [hsub]
      simp [A.isSignature.apply_apply, sub_eq_add_neg, add_comm]
    let Φ : N →L[ℂ] A.symmetry.fundamentalPosEigenspace :=
      { toLinearMap :=
          { toFun := fun u ↦ ⟨P₂ u.1, hP₂_mem u.1⟩
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp }
        cont := Continuous.subtype_mk (P₂.continuous.comp continuous_subtype_val) _ }
    refine Φ.hilbertDim_le_of_injective' fun u₁ u₂ hu ↦ ?_
    suffices hzero : u₁ - u₂ = 0 from sub_eq_zero.mp hzero
    set u := u₁ - u₂
    have hΦu : P₂ u.1 = 0 := congrArg Subtype.val (by rw [map_sub, hu, sub_self] : Φ u = 0)
    have hsymm : A.symmetry u.1 = -u.1 :=
      ContinuousLinearMap.mem_fundamentalNegEigenspace.mp (by simpa [hΦu] using hQ₂_mem u.1)
    rcases Submodule.mem_map.mp u.2 with ⟨f, hf, hfu⟩
    change A.toCarrier f = u.1 at hfu
    have hre : (K.inner ((1 : H →L[ℂ] H) f) f).re ≤ 0 := by
      rw [one_apply_eq_self, K.inner_eq_associatedHilbertSpace, hfu, hsymm,
        inner_neg_left, Complex.neg_re, Left.neg_nonpos_iff,
        ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact sq_nonneg ‖u.1‖
    exact Subtype.ext (by rw [← hfu, hpos.eq_zero_of_re_nonpos hf hre, map_zero]; rfl)
  · let M : Submodule ℂ H := A.symmetry.fundamentalPosEigenspace.map A.toCarrier.symm.toLinearMap
    have hMclosed : IsClosed (M : Set H) :=
      A.toCarrier.symm.toHomeomorph.isClosed_image.mpr A.symmetry.isClosed_fundamentalPosEigenspace
    have hMpos : IsCStrictlyPos K 1 M := by
      intro f hf hfne
      rcases Submodule.mem_map.mp hf with ⟨u, hu, rfl⟩
      have hune : u ≠ 0 := fun h0 ↦ hfne (by simp [h0])
      rw [one_apply_eq_self, K.inner_eq_associatedHilbertSpace]
      change 0 < (⟪A.symmetry (A.toCarrier (A.toCarrier.symm u)),
        A.toCarrier (A.toCarrier.symm u)⟫_ℂ).re
      rw [A.toCarrier.apply_symm_apply, ContinuousLinearMap.mem_fundamentalPosEigenspace.mp hu,
        ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact sq_pos_of_pos (norm_pos_iff.mpr hune)
    have hdim : K.subspaceDim M hMclosed = K.posIndex := by
      rw [K.subspaceDim_eq_hilbertDim_map A M hMclosed, hpos_eq]
      let _inst₁ : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
        (A.toCarrier.toHomeomorph.isClosed_image.mpr hMclosed).completeSpace_coe
      let _inst₂ : CompleteSpace A.symmetry.fundamentalPosEigenspace :=
        A.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
      exact (subspaceOfEq _ _
        (submodule_map_map_symm A.toCarrier A.symmetry.fundamentalPosEigenspace)).hilbertDim_eq'
    rw [← hdim]
    exact subspaceDim_le_posHermitianIndex hMclosed hMpos

/-- The negative Hermitian index of the identity operator equals `K.negIndex`. -/
theorem negHermitianIndex_one (K : KreinSpace H) :
    negHermitianIndex K 1 = K.negIndex := by
  have heq : negHermitianIndex K 1 = posHermitianIndex K.neg 1 := by
    have hdim : ∀ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
        K.neg.subspaceDim M hM = K.subspaceDim M hM := fun M hM ↦
      K.neg.subspaceDim_eq_hilbertDim_map K.associatedHilbertSpace M hM
    simp only [negHermitianIndex, posHermitianIndex, isCStrictlyNeg_iff,
      isCStrictlyPos_iff, one_apply_eq_self, KreinSpace.neg_inner_apply,
      Complex.neg_re, Left.neg_pos_iff]
    congr 1
    ext d
    exact ⟨fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).trans h2⟩,
      fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).symm.trans h2⟩⟩
  rw [heq, posHermitianIndex_one]
  let A := K.associatedHilbertSpace
  rw [K.neg.posIndex_eq_hilbertDim_fundamentalPosEigenspace A.neg (fun x y ↦ by
    rw [K.neg_inner_apply, A.neg_inner_toCarrier, K.inner_eq_associatedHilbertSpace]),
    K.negIndex_eq_hilbertDim_fundamentalNegEigenspace A K.inner_eq_associatedHilbertSpace]
  let _inst₁ : CompleteSpace A.neg.symmetry.fundamentalPosEigenspace :=
    A.neg.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _inst₂ : CompleteSpace A.symmetry.fundamentalNegEigenspace :=
    A.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
  exact (subspaceOfEq _ _ ContinuousLinearMap.fundamentalPosEigenspace_neg).hilbertDim_eq'

/-- The positive Hermitian index of the zero operator is `0`. -/
theorem posHermitianIndex_zero (K : KreinSpace H) :
    posHermitianIndex K 0 = 0 := by
  refine le_antisymm ?_ zero_le
  refine posHermitianIndex_le_of_forall fun M hM hpos ↦ ?_
  have hMbot : M = ⊥ := eq_bot_iff.mpr fun f hf ↦
    (Submodule.mem_bot _).mpr (hpos.eq_zero_of_re_nonpos hf (by simp))
  subst hMbot
  exact le_of_eq (subspaceDim_bot K hM)

/-- The negative Hermitian index of the zero operator is `0`. -/
theorem negHermitianIndex_zero (K : KreinSpace H) :
    negHermitianIndex K 0 = 0 := by
  refine le_antisymm ?_ zero_le
  refine negHermitianIndex_le_of_forall fun M hM hneg ↦ ?_
  have hMbot : M = ⊥ := eq_bot_iff.mpr fun f hf ↦
    (Submodule.mem_bot _).mpr (hneg.eq_zero_of_re_nonneg hf (by simp))
  subst hMbot
  exact le_of_eq (subspaceDim_bot K hM)

end HermitianIndicesDef

/-! ### Hilbert spectral subspaces, Theorem 2.4, and Corollary 2.5 -/

section SpectralAndExistence

universe u v

section HilbertSpectralSets

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Positive spectral subset `{z ∈ σ(C) | Re z > 0}`. -/
def posSpecSet (C : E →L[ℂ] E) : Set (spectrum ℂ C) :=
  { z : spectrum ℂ C | 0 < (z : ℂ).re }

/-- Negative spectral subset `{z ∈ σ(C) | Re z < 0}`. -/
def negSpecSet (C : E →L[ℂ] E) : Set (spectrum ℂ C) :=
  { z : spectrum ℂ C | (z : ℂ).re < 0 }

/-- Zero-real-part spectral subset `{z ∈ σ(C) | Re z = 0}`. -/
def zeroSpecSet (C : E →L[ℂ] E) : Set (spectrum ℂ C) :=
  { z : spectrum ℂ C | (z : ℂ).re = 0 }

theorem isOpen_posSpecSet (C : E →L[ℂ] E) : IsOpen (posSpecSet C) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

theorem isOpen_negSpecSet (C : E →L[ℂ] E) : IsOpen (negSpecSet C) :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const

theorem isClosed_zeroSpecSet (C : E →L[ℂ] E) : IsClosed (zeroSpecSet C) :=
  isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const

theorem disjoint_posSpecSet_negSpecSet (C : E →L[ℂ] E) :
    Disjoint (posSpecSet C) (negSpecSet C) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_gt (show (0 : ℝ) < _ from h1) h2

theorem disjoint_posSpecSet_zeroSpecSet (C : E →L[ℂ] E) :
    Disjoint (posSpecSet C) (zeroSpecSet C) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    ne_of_gt (show (0 : ℝ) < _ from h1) h2

theorem disjoint_negSpecSet_zeroSpecSet (C : E →L[ℂ] E) :
    Disjoint (negSpecSet C) (zeroSpecSet C) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    ne_of_lt (show _ < (0 : ℝ) from h1) h2

theorem union_specSets_eq_univ (C : E →L[ℂ] E) :
    posSpecSet C ∪ negSpecSet C ∪ zeroSpecSet C = Set.univ := by
  ext z
  simp only [Set.mem_union, posSpecSet, negSpecSet, zeroSpecSet, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true]
  rcases lt_trichotomy 0 (z : ℂ).re with hpos | hzero | hneg
  · exact Or.inl (Or.inl hpos)
  · exact Or.inr hzero.symm
  · exact Or.inl (Or.inr hneg)

end HilbertSpectralSets

section HilbertSpectral

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Spectral projection of `C` onto `{z ∈ σ(C) | 0 < Re z}`. -/
def hilbertPosSpectralProj (C : E →L[ℂ] E) [IsStarNormal C] : E →L[ℂ] E :=
  C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet

/-- Definitional equation for `hilbertPosSpectralProj`. -/
theorem hilbertPosSpectralProj_def (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertPosSpectralProj C =
      C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet :=
  rfl

/-- Spectral projection of `C` onto `{z ∈ σ(C) | Re z < 0}`. -/
def hilbertNegSpectralProj (C : E →L[ℂ] E) [IsStarNormal C] : E →L[ℂ] E :=
  C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet

/-- Definitional equation for `hilbertNegSpectralProj`. -/
theorem hilbertNegSpectralProj_def (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertNegSpectralProj C =
      C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet :=
  rfl

/-- Spectral projection of `C` onto `{z ∈ σ(C) | Re z = 0}`. -/
def hilbertZeroSpectralProj (C : E →L[ℂ] E) [IsStarNormal C] : E →L[ℂ] E :=
  C.spectralPVM.proj (zeroSpecSet C) (isClosed_zeroSpecSet C).measurableSet

/-- Positive spectral subspace of `C` on a Hilbert space `E`. -/
def hilbertPosSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] : Submodule ℂ E :=
  LinearMap.range (hilbertPosSpectralProj C).toLinearMap

/-- Negative spectral subspace of `C` on a Hilbert space `E`. -/
def hilbertNegSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] : Submodule ℂ E :=
  LinearMap.range (hilbertNegSpectralProj C).toLinearMap

/-- Zero spectral subspace of `C` on a Hilbert space `E`. -/
def hilbertZeroSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] : Submodule ℂ E :=
  LinearMap.range (hilbertZeroSpectralProj C).toLinearMap

private lemma isClosed_range_pvm_proj (C : E →L[ℂ] E) [IsStarNormal C]
    (B : Set (spectrum ℂ C)) (hB : MeasurableSet B) :
    IsClosed ((LinearMap.range (C.spectralPVM.proj B hB).toLinearMap : Submodule ℂ E) : Set E) := by
  have heq : LinearMap.range (C.spectralPVM.proj B hB).toLinearMap =
      LinearMap.ker (ContinuousLinearMap.id ℂ E - C.spectralPVM.proj B hB).toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rintro ⟨y, rfl⟩
    exact (C.spectralPVM.proj_apply_proj B hB y).symm
  rw [heq]
  exact (ContinuousLinearMap.id ℂ E - C.spectralPVM.proj B hB).isClosed_ker

theorem isClosed_hilbertPosSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] :
    IsClosed ((hilbertPosSpectralSubspace C : Submodule ℂ E) : Set E) :=
  isClosed_range_pvm_proj C (posSpecSet C) (isOpen_posSpecSet C).measurableSet

theorem isClosed_hilbertNegSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] :
    IsClosed ((hilbertNegSpectralSubspace C : Submodule ℂ E) : Set E) :=
  isClosed_range_pvm_proj C (negSpecSet C) (isOpen_negSpecSet C).measurableSet

theorem isClosed_hilbertZeroSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] :
    IsClosed ((hilbertZeroSpectralSubspace C : Submodule ℂ E) : Set E) :=
  isClosed_range_pvm_proj C (zeroSpecSet C) (isClosed_zeroSpecSet C).measurableSet

private lemma isOrtho_range_pvm_proj (C : E →L[ℂ] E) [IsStarNormal C]
    {B₁ B₂ : Set (spectrum ℂ C)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) :
    LinearMap.range (C.spectralPVM.proj B₁ hB₁).toLinearMap ⟂
      LinearMap.range (C.spectralPVM.proj B₂ hB₂).toLinearMap := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change ⟪(C.spectralPVM.proj B₁ hB₁ : E →ₗ[ℂ] E) x, C.spectralPVM.proj B₂ hB₂ y⟫_ℂ = 0
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (C.spectralPVM.isSelfAdjoint_proj B₁ hB₁)]
  change ⟪x, (C.spectralPVM.proj B₁ hB₁ * C.spectralPVM.proj B₂ hB₂) y⟫_ℂ = 0
  rw [C.spectralPVM.proj_mul_eq_zero_of_disjoint hB₁ hB₂ hdisj, zero_apply, inner_zero_right]

theorem orthogonal_hilbertPosSpectralSubspace_neg (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertPosSpectralSubspace C ⟂ hilbertNegSpectralSubspace C :=
  isOrtho_range_pvm_proj C _ _ (disjoint_posSpecSet_negSpecSet C)

theorem orthogonal_hilbertPosSpectralSubspace_zero (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertPosSpectralSubspace C ⟂ hilbertZeroSpectralSubspace C :=
  isOrtho_range_pvm_proj C _ _ (disjoint_posSpecSet_zeroSpecSet C)

theorem orthogonal_hilbertNegSpectralSubspace_zero (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertNegSpectralSubspace C ⟂ hilbertZeroSpectralSubspace C :=
  isOrtho_range_pvm_proj C _ _ (disjoint_negSpecSet_zeroSpecSet C)

theorem sum_hilbertSpectralProj_eq_one (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertPosSpectralProj C + hilbertNegSpectralProj C + hilbertZeroSpectralProj C = 1 := by
  have h12 := C.spectralPVM.proj_union (isOpen_posSpecSet C).measurableSet
    (isOpen_negSpecSet C).measurableSet (disjoint_posSpecSet_negSpecSet C)
  have hdisj123 : Disjoint (posSpecSet C ∪ negSpecSet C) (zeroSpecSet C) :=
    Set.disjoint_union_left.mpr
      ⟨disjoint_posSpecSet_zeroSpecSet C, disjoint_negSpecSet_zeroSpecSet C⟩
  have h123 := C.spectralPVM.proj_union
    ((isOpen_posSpecSet C).measurableSet.union (isOpen_negSpecSet C).measurableSet)
    (isClosed_zeroSpecSet C).measurableSet hdisj123
  calc
    hilbertPosSpectralProj C + hilbertNegSpectralProj C + hilbertZeroSpectralProj C =
        C.spectralPVM.proj (posSpecSet C ∪ negSpecSet C) _ + hilbertZeroSpectralProj C := by
      rw [hilbertPosSpectralProj, hilbertNegSpectralProj, ← h12]
    _ = C.spectralPVM.proj (posSpecSet C ∪ negSpecSet C ∪ zeroSpecSet C) _ := by
      rw [hilbertZeroSpectralProj, ← h123]
    _ = C.spectralPVM.proj Set.univ MeasurableSet.univ :=
      C.spectralPVM.proj_congr (union_specSets_eq_univ C) _ MeasurableSet.univ
    _ = 1 := C.spectralPVM.proj_univ

theorem sup_hilbertSpectralSubspaces_eq_top (C : E →L[ℂ] E) [IsStarNormal C] :
    hilbertPosSpectralSubspace C ⊔ hilbertNegSpectralSubspace C ⊔
      hilbertZeroSpectralSubspace C = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsum : hilbertPosSpectralProj C x + hilbertNegSpectralProj C x +
      hilbertZeroSpectralProj C x = x := by
    have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) x
    simpa [add_apply] using h
  rw [← hsum]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩) ⟨x, rfl⟩

private def specIdBorel (C : E →L[ℂ] E) : BoundedBorelFunction (spectrum ℂ C) :=
  BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ C))

private lemma inner_self_comp_pvm_proj (C : E →L[ℂ] E) [IsStarNormal C]
    (B : Set (spectrum ℂ C)) (hB : MeasurableSet B) (x : E) :
    ⟪x, C (C.spectralPVM.proj B hB x)⟫_ℂ =
      ∫ z, (specIdBorel C * BoundedBorelFunction.indicator B hB 1) z ∂(C.diagMeasure x) := by
  have hmul : C * C.spectralPVM.proj B hB =
      C.borelCalculus (specIdBorel C * BoundedBorelFunction.indicator B hB 1) := by
    rw [map_mul, C.borelCalculus_indicator hB]
    have hid : C.borelCalculus (specIdBorel C) = C := C.borelCalculus_restrict_id
    rw [hid]
  change ⟪x, (C * C.spectralPVM.proj B hB) x⟫_ℂ = _
  rw [hmul, C.inner_borelCalculus_self]

theorem isCStrictlyPos_hilbertPosSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] :
    IsCStrictlyPos (KreinSpace.ofHilbertSpace E) C (hilbertPosSpectralSubspace C) := by
  intro x hx hxne
  rcases hx with ⟨y, rfl⟩
  set x := hilbertPosSpectralProj C y
  change x ≠ 0 at hxne
  have hxfix : hilbertPosSpectralProj C x = x :=
    C.spectralPVM.proj_apply_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet y
  have hre_symm : (⟪C x, x⟫_ℂ).re = (⟪x, C x⟫_ℂ).re := by
    rw [← inner_conj_symm (C x) x, Complex.conj_re]
  rw [KreinSpace.ofHilbertSpace_inner_apply]
  change (⟪C x, x⟫_ℂ).re > 0
  rw [hre_symm, ← hxfix]
  nth_rw 1 [hxfix]
  change (⟪x, C (C.spectralPVM.proj (posSpecSet C) _ x)⟫_ℂ).re > 0
  rw [inner_self_comp_pvm_proj C (posSpecSet C) (isOpen_posSpecSet C).measurableSet x]
  let f : BoundedBorelFunction (spectrum ℂ C) :=
    specIdBorel C * BoundedBorelFunction.indicator (posSpecSet C)
      (isOpen_posSpecSet C).measurableSet 1
  have hint : Integrable f (C.diagMeasure x) := f.integrable (C.diagMeasure x)
  rw [← RCLike.re_to_complex, ← integral_re hint]
  have hnonneg : 0 ≤ fun z : spectrum ℂ C ↦ (f z).re := fun z ↦ by
    dsimp only [Pi.zero_apply]
    by_cases hz : z ∈ posSpecSet C
    · have hval : (f z).re = (z : ℂ).re := by simp [f, specIdBorel, hz]
      rw [hval]; exact hz.le
    · have hval : (f z).re = 0 := by simp [f, hz]
      rw [hval]
  by_contra hle
  push Not at hle
  have hae0 : (fun z ↦ (f z).re) =ᵐ[C.diagMeasure x] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint.re).mp (le_antisymm hle (integral_nonneg hnonneg))
  have hmeas0 : C.diagMeasure x (posSpecSet C) = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hsub : posSpecSet C ⊆ { z : spectrum ℂ C | (f z).re ≠ 0 } := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq]
      have hval : (f z).re = (z : ℂ).re := by simp [f, specIdBorel, hz]
      rw [hval]; exact ne_of_gt hz
    exact (measure_mono hsub).trans (le_of_eq (ae_iff.mp hae0))
  have hnorm0 : ‖hilbertPosSpectralProj C x‖ ^ 2 = 0 := by
    rw [hilbertPosSpectralProj, C.spectralPVM.norm_sq_proj_apply, C.spectralPVM_diag x,
      hmeas0, ENNReal.toReal_zero]
  exact hxne (hxfix ▸ norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

theorem isCStrictlyNeg_hilbertNegSpectralSubspace (C : E →L[ℂ] E) [IsStarNormal C] :
    IsCStrictlyNeg (KreinSpace.ofHilbertSpace E) C (hilbertNegSpectralSubspace C) := by
  intro x hx hxne
  rcases hx with ⟨y, rfl⟩
  set x := hilbertNegSpectralProj C y
  change x ≠ 0 at hxne
  have hxfix : hilbertNegSpectralProj C x = x :=
    C.spectralPVM.proj_apply_proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet y
  have hre_symm : (⟪C x, x⟫_ℂ).re = (⟪x, C x⟫_ℂ).re := by
    rw [← inner_conj_symm (C x) x, Complex.conj_re]
  rw [KreinSpace.ofHilbertSpace_inner_apply]
  change (⟪C x, x⟫_ℂ).re < 0
  rw [hre_symm, ← hxfix]
  nth_rw 1 [hxfix]
  change (⟪x, C (C.spectralPVM.proj (negSpecSet C) _ x)⟫_ℂ).re < 0
  rw [inner_self_comp_pvm_proj C (negSpecSet C) (isOpen_negSpecSet C).measurableSet x]
  let f : BoundedBorelFunction (spectrum ℂ C) :=
    specIdBorel C * BoundedBorelFunction.indicator (negSpecSet C)
      (isOpen_negSpecSet C).measurableSet 1
  have hint : Integrable f (C.diagMeasure x) := f.integrable (C.diagMeasure x)
  rw [← RCLike.re_to_complex, ← integral_re hint, ← Left.neg_pos_iff, ← integral_neg]
  have hnonneg : 0 ≤ fun z : spectrum ℂ C ↦ -(f z).re := fun z ↦ by
    dsimp only [Pi.zero_apply]
    by_cases hz : z ∈ negSpecSet C
    · have hval : -(f z).re = -(z : ℂ).re := by simp [f, specIdBorel, hz]
      rw [hval]; linarith [show (z : ℂ).re < 0 from hz]
    · have hval : -(f z).re = 0 := by simp [f, hz]
      rw [hval]
  by_contra hle
  push Not at hle
  have hae0 : (fun z ↦ -(f z).re) =ᵐ[C.diagMeasure x] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint.re.neg).mp
      (le_antisymm hle (integral_nonneg hnonneg))
  have hmeas0 : C.diagMeasure x (negSpecSet C) = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hsub : negSpecSet C ⊆ { z : spectrum ℂ C | -(f z).re ≠ 0 } := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq]
      have hval : -(f z).re = -(z : ℂ).re := by simp [f, specIdBorel, hz]
      rw [hval]; linarith [show (z : ℂ).re < 0 from hz]
    exact (measure_mono hsub).trans (le_of_eq (ae_iff.mp hae0))
  have hnorm0 : ‖hilbertNegSpectralProj C x‖ ^ 2 = 0 := by
    rw [hilbertNegSpectralProj, C.spectralPVM.norm_sq_proj_apply, C.spectralPVM_diag x,
      hmeas0, ENNReal.toReal_zero]
  exact hxne (hxfix ▸ norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

theorem hilbertZeroSpectralSubspace_eq_ker (C : E →L[ℂ] E) [IsStarNormal C]
    (hC : _root_.IsSelfAdjoint C) :
    hilbertZeroSpectralSubspace C = LinearMap.ker C.toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hmul : C * hilbertZeroSpectralProj C =
        C.borelCalculus (specIdBorel C * BoundedBorelFunction.indicator (zeroSpecSet C)
          (isClosed_zeroSpecSet C).measurableSet 1) := by
      rw [map_mul, hilbertZeroSpectralProj,
        C.borelCalculus_indicator (isClosed_zeroSpecSet C).measurableSet]
      have hid : C.borelCalculus (specIdBorel C) = C := C.borelCalculus_restrict_id
      rw [hid]
    have hfunc0 : specIdBorel C * BoundedBorelFunction.indicator (zeroSpecSet C)
        (isClosed_zeroSpecSet C).measurableSet 1 = 0 := by
      ext z
      by_cases hz : z ∈ zeroSpecSet C
      · have hre0 : (z : ℂ).re = 0 := hz
        have hspec : (z : ℂ) = ((z : ℂ).re : ℂ) := hC.mem_spectrum_eq_re z.2
        have hz0 : (z : ℂ) = 0 := by rw [hspec, hre0, Complex.ofReal_zero]
        simp [specIdBorel, hz, hz0]
      · simp [hz]
    have hop0 : C * hilbertZeroSpectralProj C = 0 := by rw [hmul, hfunc0, map_zero]
    change (C * hilbertZeroSpectralProj C) x = 0
    rw [hop0, zero_apply]
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    have hcomm_pos : Commute C (hilbertPosSpectralProj C) :=
      (C.forall_commute_spectralPVM_proj_iff C).mpr (Commute.refl C)
        (posSpecSet C) (isOpen_posSpecSet C).measurableSet
    have hcomm_neg : Commute C (hilbertNegSpectralProj C) :=
      (C.forall_commute_spectralPVM_proj_iff C).mpr (Commute.refl C)
        (negSpecSet C) (isOpen_negSpecSet C).measurableSet
    have hpos0 : hilbertPosSpectralProj C x = 0 := by
      refine (isCStrictlyPos_hilbertPosSpectralSubspace C).eq_zero_of_re_nonpos ⟨x, rfl⟩ ?_
      have hCx : C (hilbertPosSpectralProj C x) = 0 := by
        have h := DFunLike.congr_fun hcomm_pos.eq x
        change C (hilbertPosSpectralProj C x) = hilbertPosSpectralProj C (C x) at h
        rw [h, hx, map_zero]
      simp [hCx]
    have hneg0 : hilbertNegSpectralProj C x = 0 := by
      refine (isCStrictlyNeg_hilbertNegSpectralSubspace C).eq_zero_of_re_nonneg ⟨x, rfl⟩ ?_
      have hCx : C (hilbertNegSpectralProj C x) = 0 := by
        have h := DFunLike.congr_fun hcomm_neg.eq x
        change C (hilbertNegSpectralProj C x) = hilbertNegSpectralProj C (C x) at h
        rw [h, hx, map_zero]
      simp [hCx]
    have hsum : hilbertPosSpectralProj C x + hilbertNegSpectralProj C x +
        hilbertZeroSpectralProj C x = x := by
      have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) x
      simpa [add_apply] using h
    rw [hpos0, hneg0, add_zero, zero_add] at hsum
    exact ⟨x, hsum⟩

theorem re_inner_nonpos_of_mem_neg_sup_zero (C : E →L[ℂ] E) [IsStarNormal C]
    (hC : _root_.IsSelfAdjoint C) {f : E}
    (hf : f ∈ hilbertNegSpectralSubspace C ⊔ hilbertZeroSpectralSubspace C) :
    (⟪C f, f⟫_ℂ).re ≤ 0 := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
  rw [hilbertZeroSpectralSubspace_eq_ker C hC, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hv
  have hsymm : ⟪C u, v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hC.adjoint_eq, hv, inner_zero_right]
  have hinner : ⟪C (u + v), u + v⟫_ℂ = ⟪C u, u⟫_ℂ := by simp [map_add, hv, hsymm]
  rw [hinner]
  exact (isCStrictlyNeg_hilbertNegSpectralSubspace C).re_nonpos hu

theorem re_inner_nonneg_of_mem_pos_sup_zero (C : E →L[ℂ] E) [IsStarNormal C]
    (hC : _root_.IsSelfAdjoint C) {f : E}
    (hf : f ∈ hilbertPosSpectralSubspace C ⊔ hilbertZeroSpectralSubspace C) :
    0 ≤ (⟪C f, f⟫_ℂ).re := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
  rw [hilbertZeroSpectralSubspace_eq_ker C hC, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hv
  have hsymm : ⟪C u, v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hC.adjoint_eq, hv, inner_zero_right]
  have hinner : ⟪C (u + v), u + v⟫_ℂ = ⟪C u, u⟫_ℂ := by simp [map_add, hv, hsymm]
  rw [hinner]
  exact (isCStrictlyPos_hilbertPosSpectralSubspace C).re_nonneg hu

private lemma ofHilbertSpace_subspaceDim_eq (M : Submodule ℂ E) (hM : IsClosed (M : Set E)) :
    let _inst : CompleteSpace M := hM.completeSpace_coe
    (KreinSpace.ofHilbertSpace E).subspaceDim M hM = InnerProductSpace.hilbertDim ℂ M := by
  let _inst : CompleteSpace M := hM.completeSpace_coe
  let K₀ := KreinSpace.ofHilbertSpace E
  let A := K₀.associatedHilbertSpace
  let _instMap : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  rw [K₀.subspaceDim_eq_hilbertDim_map A M hM]
  exact (subspaceSubtypeEquivMap A.toCarrier M).symm.hilbertDim_eq'

theorem posHermitianIndex_ofHilbertSpace_eq (C : E →L[ℂ] E) [IsStarNormal C]
    (hC : _root_.IsSelfAdjoint C) :
    let _inst : CompleteSpace (hilbertPosSpectralSubspace C) :=
      (isClosed_hilbertPosSpectralSubspace C).completeSpace_coe
    posHermitianIndex (KreinSpace.ofHilbertSpace E) C =
      InnerProductSpace.hilbertDim ℂ (hilbertPosSpectralSubspace C) := by
  let _instPos : CompleteSpace (hilbertPosSpectralSubspace C) :=
    (isClosed_hilbertPosSpectralSubspace C).completeSpace_coe
  refine le_antisymm ?_ ?_
  · refine posHermitianIndex_le_of_forall fun M hM hpos ↦ ?_
    let _instM : CompleteSpace M := hM.completeSpace_coe
    rw [ofHilbertSpace_subspaceDim_eq M hM]
    let T : M →L[ℂ] hilbertPosSpectralSubspace C :=
      { toLinearMap :=
          { toFun := fun f ↦ ⟨hilbertPosSpectralProj C f.1, ⟨f.1, rfl⟩⟩
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp }
        cont := Continuous.subtype_mk
          ((hilbertPosSpectralProj C).continuous.comp continuous_subtype_val) _ }
    refine T.hilbertDim_le_of_injective' fun f₁ f₂ hu ↦ ?_
    suffices hzero : f₁ - f₂ = 0 from sub_eq_zero.mp hzero
    set f := f₁ - f₂
    have hTf : hilbertPosSpectralProj C f.1 = 0 :=
      congrArg Subtype.val (by rw [map_sub, hu, sub_self] : T f = 0)
    have hsum : hilbertPosSpectralProj C f.1 + hilbertNegSpectralProj C f.1 +
        hilbertZeroSpectralProj C f.1 = f.1 := by
      have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) f.1
      simpa [add_apply] using h
    have hmem : f.1 ∈ hilbertNegSpectralSubspace C ⊔ hilbertZeroSpectralSubspace C := by
      rw [← hsum, hTf, zero_add]
      exact Submodule.add_mem_sup ⟨f.1, rfl⟩ ⟨f.1, rfl⟩
    exact Subtype.ext
      (hpos.eq_zero_of_re_nonpos f.2 (re_inner_nonpos_of_mem_neg_sup_zero C hC hmem))
  · rw [← ofHilbertSpace_subspaceDim_eq (hilbertPosSpectralSubspace C)
      (isClosed_hilbertPosSpectralSubspace C)]
    exact subspaceDim_le_posHermitianIndex (isClosed_hilbertPosSpectralSubspace C)
      (isCStrictlyPos_hilbertPosSpectralSubspace C)

theorem negHermitianIndex_ofHilbertSpace_eq (C : E →L[ℂ] E) [IsStarNormal C]
    (hC : _root_.IsSelfAdjoint C) :
    let _inst : CompleteSpace (hilbertNegSpectralSubspace C) :=
      (isClosed_hilbertNegSpectralSubspace C).completeSpace_coe
    negHermitianIndex (KreinSpace.ofHilbertSpace E) C =
      InnerProductSpace.hilbertDim ℂ (hilbertNegSpectralSubspace C) := by
  let _instNeg : CompleteSpace (hilbertNegSpectralSubspace C) :=
    (isClosed_hilbertNegSpectralSubspace C).completeSpace_coe
  refine le_antisymm ?_ ?_
  · refine negHermitianIndex_le_of_forall fun M hM hneg ↦ ?_
    let _instM : CompleteSpace M := hM.completeSpace_coe
    rw [ofHilbertSpace_subspaceDim_eq M hM]
    let T : M →L[ℂ] hilbertNegSpectralSubspace C :=
      { toLinearMap :=
          { toFun := fun f ↦ ⟨hilbertNegSpectralProj C f.1, ⟨f.1, rfl⟩⟩
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp }
        cont := Continuous.subtype_mk
          ((hilbertNegSpectralProj C).continuous.comp continuous_subtype_val) _ }
    refine T.hilbertDim_le_of_injective' fun f₁ f₂ hu ↦ ?_
    suffices hzero : f₁ - f₂ = 0 from sub_eq_zero.mp hzero
    set f := f₁ - f₂
    have hTf : hilbertNegSpectralProj C f.1 = 0 :=
      congrArg Subtype.val (by rw [map_sub, hu, sub_self] : T f = 0)
    have hsum : hilbertPosSpectralProj C f.1 + hilbertNegSpectralProj C f.1 +
        hilbertZeroSpectralProj C f.1 = f.1 := by
      have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) f.1
      simpa [add_apply] using h
    have hmem : f.1 ∈ hilbertPosSpectralSubspace C ⊔ hilbertZeroSpectralSubspace C := by
      rw [← hsum, hTf, add_zero]
      exact Submodule.add_mem_sup ⟨f.1, rfl⟩ ⟨f.1, rfl⟩
    exact Subtype.ext
      (hneg.eq_zero_of_re_nonneg f.2 (re_inner_nonneg_of_mem_pos_sup_zero C hC hmem))
  · rw [← ofHilbertSpace_subspaceDim_eq (hilbertNegSpectralSubspace C)
      (isClosed_hilbertNegSpectralSubspace C)]
    exact subspaceDim_le_negHermitianIndex (isClosed_hilbertNegSpectralSubspace C)
      (isCStrictlyNeg_hilbertNegSpectralSubspace C)

end HilbertSpectral

section CongruenceInvarianceAndAttainment

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
variable {K : Type v} [AddCommGroup K] [Module ℂ K] [TopologicalSpace K]

private lemma congruent_subspaceDim_pullback {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    (X : H ≃L[ℂ] K) (N : Submodule ℂ K) (hN : IsClosed (N : Set K)) :
    Cardinal.lift.{v} (K₁.subspaceDim (N.map X.symm.toLinearMap)
        (X.symm.toHomeomorph.isClosed_image.mpr hN)) =
      Cardinal.lift.{u} (K₂.subspaceDim N hN) := by
  have hdim := congruent_subspaceDim_eq K₁ K₂ X (N.map X.symm.toLinearMap)
    (X.symm.toHomeomorph.isClosed_image.mpr hN)
  have hmap : (N.map X.symm.toLinearMap).map X.toLinearMap = N := submodule_map_map_symm X N
  simp only [hmap] at hdim
  exact hdim

private lemma lift_posHermitianIndex_le {K₁ : KreinSpace H} {C : H →L[ℂ] H} {c : Cardinal.{max u v}}
    (hc : ∀ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyPos K₁ C M → Cardinal.lift.{v} (K₁.subspaceDim M hM) ≤ c) :
    Cardinal.lift.{v} (posHermitianIndex (H := H) K₁ C) ≤ c := by
  have : T2Space H := K₁.t2Space
  rw [posHermitianIndex, Cardinal.lift_sSup (bddAbove_cStrictlyPosDim (H := H) K₁ C)]
  refine csSup_le ?_ ?_
  · exact ⟨Cardinal.lift.{v} 0, 0, ⟨⊥, isClosed_singleton, isCStrictlyPos_bot K₁ C,
      subspaceDim_bot K₁ _⟩, rfl⟩
  · rintro _ ⟨_, ⟨M, hM, hpos, rfl⟩, rfl⟩
    exact hc M hM hpos

private lemma lift_negHermitianIndex_le {K₁ : KreinSpace H} {C : H →L[ℂ] H} {c : Cardinal.{max u v}}
    (hc : ∀ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyNeg K₁ C M → Cardinal.lift.{v} (K₁.subspaceDim M hM) ≤ c) :
    Cardinal.lift.{v} (negHermitianIndex (H := H) K₁ C) ≤ c := by
  have : T2Space H := K₁.t2Space
  rw [negHermitianIndex, Cardinal.lift_sSup (bddAbove_cStrictlyNegDim (H := H) K₁ C)]
  refine csSup_le ?_ ?_
  · exact ⟨Cardinal.lift.{v} 0, 0, ⟨⊥, isClosed_singleton, isCStrictlyNeg_bot K₁ C,
      subspaceDim_bot K₁ _⟩, rfl⟩
  · rintro _ ⟨_, ⟨M, hM, hneg, rfl⟩, rfl⟩
    exact hc M hM hneg

theorem IsKreinCongruent.posHermitianIndex_eq {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} (h : IsKreinCongruent K₁ K₂ A B) :
    Cardinal.lift.{v} (posHermitianIndex K₁ A) = Cardinal.lift.{u} (posHermitianIndex K₂ B) := by
  obtain ⟨X, hA⟩ := h
  refine le_antisymm ?_ ?_
  · refine lift_posHermitianIndex_le fun M hM hpos ↦ ?_
    have hNclosed : IsClosed ((M.map X.toLinearMap : Submodule ℂ K) : Set K) :=
      X.toHomeomorph.isClosed_image.mpr hM
    have hNpos : IsCStrictlyPos K₂ B (M.map X.toLinearMap) :=
      (isCStrictlyPos_map_iff_of_eq_adjoint_comp hA M).mp hpos
    calc
      Cardinal.lift.{v} (K₁.subspaceDim M hM) =
          Cardinal.lift.{u} (K₂.subspaceDim (M.map X.toLinearMap) hNclosed) :=
        congruent_subspaceDim_eq K₁ K₂ X M hM
      _ ≤ Cardinal.lift.{u} (posHermitianIndex K₂ B) :=
        Cardinal.lift_le.mpr (subspaceDim_le_posHermitianIndex hNclosed hNpos)
  · refine lift_posHermitianIndex_le fun N hN hpos ↦ ?_
    let M : Submodule ℂ H := N.map X.symm.toLinearMap
    have hMclosed : IsClosed (M : Set H) := X.symm.toHomeomorph.isClosed_image.mpr hN
    have hMpos : IsCStrictlyPos K₁ A M :=
      (isCStrictlyPos_map_iff_of_eq_adjoint_comp hA M).mpr
        (by rw [submodule_map_map_symm]; exact hpos)
    calc
      Cardinal.lift.{u} (K₂.subspaceDim N hN) =
          Cardinal.lift.{v} (K₁.subspaceDim M hMclosed) :=
        (congruent_subspaceDim_pullback X N hN).symm
      _ ≤ Cardinal.lift.{v} (posHermitianIndex K₁ A) :=
        Cardinal.lift_le.mpr (subspaceDim_le_posHermitianIndex hMclosed hMpos)

theorem IsKreinCongruent.posHermitianIndex_eq' {K' : Type u} [AddCommGroup K'] [Module ℂ K']
    [TopologicalSpace K'] {K₁ : KreinSpace H} {K₂ : KreinSpace K'}
    {A : H →L[ℂ] H} {B : K' →L[ℂ] K'} (h : IsKreinCongruent K₁ K₂ A B) :
    posHermitianIndex K₁ A = posHermitianIndex K₂ B :=
  Cardinal.lift_inj.mp h.posHermitianIndex_eq

theorem IsKreinCongruent.negHermitianIndex_eq {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    {A : H →L[ℂ] H} {B : K →L[ℂ] K} (h : IsKreinCongruent K₁ K₂ A B) :
    Cardinal.lift.{v} (negHermitianIndex K₁ A) = Cardinal.lift.{u} (negHermitianIndex K₂ B) := by
  obtain ⟨X, hA⟩ := h
  refine le_antisymm ?_ ?_
  · refine lift_negHermitianIndex_le fun M hM hneg ↦ ?_
    have hNclosed : IsClosed ((M.map X.toLinearMap : Submodule ℂ K) : Set K) :=
      X.toHomeomorph.isClosed_image.mpr hM
    have hNneg : IsCStrictlyNeg K₂ B (M.map X.toLinearMap) :=
      (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hA M).mp hneg
    calc
      Cardinal.lift.{v} (K₁.subspaceDim M hM) =
          Cardinal.lift.{u} (K₂.subspaceDim (M.map X.toLinearMap) hNclosed) :=
        congruent_subspaceDim_eq K₁ K₂ X M hM
      _ ≤ Cardinal.lift.{u} (negHermitianIndex K₂ B) :=
        Cardinal.lift_le.mpr (subspaceDim_le_negHermitianIndex hNclosed hNneg)
  · refine lift_negHermitianIndex_le fun N hN hneg ↦ ?_
    let M : Submodule ℂ H := N.map X.symm.toLinearMap
    have hMclosed : IsClosed (M : Set H) := X.symm.toHomeomorph.isClosed_image.mpr hN
    have hMneg : IsCStrictlyNeg K₁ A M :=
      (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hA M).mpr
        (by rw [submodule_map_map_symm]; exact hneg)
    calc
      Cardinal.lift.{u} (K₂.subspaceDim N hN) =
          Cardinal.lift.{v} (K₁.subspaceDim M hMclosed) :=
        (congruent_subspaceDim_pullback X N hN).symm
      _ ≤ Cardinal.lift.{v} (negHermitianIndex K₁ A) :=
        Cardinal.lift_le.mpr (subspaceDim_le_negHermitianIndex hMclosed hMneg)

theorem IsKreinCongruent.negHermitianIndex_eq' {K' : Type u} [AddCommGroup K'] [Module ℂ K']
    [TopologicalSpace K'] {K₁ : KreinSpace H} {K₂ : KreinSpace K'}
    {A : H →L[ℂ] H} {B : K' →L[ℂ] K'} (h : IsKreinCongruent K₁ K₂ A B) :
    negHermitianIndex K₁ A = negHermitianIndex K₂ B :=
  Cardinal.lift_inj.mp h.negHermitianIndex_eq

theorem exists_closed_cStrictlyPos_subspaceDim_eq (K₁ : KreinSpace H) {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyPos K₁ C M ∧ K₁.subspaceDim M hM = posHermitianIndex K₁ C := by
  obtain ⟨E, _, _, _, D, hD, X, hCX⟩ := exists_hilbert_congruent K₁ hC
  have : IsStarNormal D := hD.isStarNormal
  have hcong : IsKreinCongruent K₁ (KreinSpace.ofHilbertSpace E) C D := ⟨X, hCX⟩
  let N := hilbertPosSpectralSubspace D
  have hNclosed := isClosed_hilbertPosSpectralSubspace D
  let M : Submodule ℂ H := N.map X.symm.toLinearMap
  have hMclosed : IsClosed (M : Set H) := X.symm.toHomeomorph.isClosed_image.mpr hNclosed
  have hMpos : IsCStrictlyPos K₁ C M :=
    (isCStrictlyPos_map_iff_of_eq_adjoint_comp hCX M).mpr
      (by rw [submodule_map_map_symm]; exact isCStrictlyPos_hilbertPosSpectralSubspace D)
  have hdim_M : K₁.subspaceDim M hMclosed =
      (KreinSpace.ofHilbertSpace E).subspaceDim N hNclosed :=
    Cardinal.lift_inj.mp (congruent_subspaceDim_pullback X N hNclosed)
  have hdim_N : (KreinSpace.ofHilbertSpace E).subspaceDim N hNclosed =
      posHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
    rw [posHermitianIndex_ofHilbertSpace_eq D hD, ofHilbertSpace_subspaceDim_eq N hNclosed]
  exact ⟨M, hMclosed, hMpos, hdim_M.trans (hdim_N.trans hcong.posHermitianIndex_eq'.symm)⟩

theorem exists_closed_cStrictlyNeg_subspaceDim_eq (K₁ : KreinSpace H) {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      IsCStrictlyNeg K₁ C M ∧ K₁.subspaceDim M hM = negHermitianIndex K₁ C := by
  obtain ⟨E, _, _, _, D, hD, X, hCX⟩ := exists_hilbert_congruent K₁ hC
  have : IsStarNormal D := hD.isStarNormal
  have hcong : IsKreinCongruent K₁ (KreinSpace.ofHilbertSpace E) C D := ⟨X, hCX⟩
  let N := hilbertNegSpectralSubspace D
  have hNclosed := isClosed_hilbertNegSpectralSubspace D
  let M : Submodule ℂ H := N.map X.symm.toLinearMap
  have hMclosed : IsClosed (M : Set H) := X.symm.toHomeomorph.isClosed_image.mpr hNclosed
  have hMneg : IsCStrictlyNeg K₁ C M :=
    (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hCX M).mpr
      (by rw [submodule_map_map_symm]; exact isCStrictlyNeg_hilbertNegSpectralSubspace D)
  have hdim_M : K₁.subspaceDim M hMclosed =
      (KreinSpace.ofHilbertSpace E).subspaceDim N hNclosed :=
    Cardinal.lift_inj.mp (congruent_subspaceDim_pullback X N hNclosed)
  have hdim_N : (KreinSpace.ofHilbertSpace E).subspaceDim N hNclosed =
      negHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
    rw [negHermitianIndex_ofHilbertSpace_eq D hD, ofHilbertSpace_subspaceDim_eq N hNclosed]
  exact ⟨M, hMclosed, hMneg, hdim_M.trans (hdim_N.trans hcong.negHermitianIndex_eq'.symm)⟩

theorem exists_hilbert_congruent_same_indices (K₁ : KreinSpace H) {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (D : E →L[ℂ] E),
      _root_.IsSelfAdjoint D ∧ IsKreinCongruent K₁ (KreinSpace.ofHilbertSpace E) C D ∧
      posHermitianIndex K₁ C = posHermitianIndex (KreinSpace.ofHilbertSpace E) D ∧
      negHermitianIndex K₁ C = negHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
  obtain ⟨E, _, _, _, D, hD, hcong⟩ := exists_hilbert_congruent K₁ hC
  exact ⟨E, inferInstance, inferInstance, inferInstance, D, hD, hcong,
    hcong.posHermitianIndex_eq', hcong.negHermitianIndex_eq'⟩

end CongruenceInvarianceAndAttainment

end SpectralAndExistence

end Papers.arxiv_2601_22366
