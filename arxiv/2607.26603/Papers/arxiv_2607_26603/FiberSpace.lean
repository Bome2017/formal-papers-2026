module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2607_26603.AdaptedNorm

import TauCeti.Topology.FiberBundle.Separation

/-!
# Bounded Continuous Bundle Sections and the Pushforward Contraction Operator

This module formalizes the complete metric space `C_b(E)` of bounded continuous fiber-preserving
maps, the global continuity of the perturbed fiberwise inverse bundle map `(A + φ)⁻¹`, and the
contraction mapping analysis of the pushforward operator `𝒯` from Section 3 of `arXiv:2607.26603`
(inside `namespace Papers.arxiv_2607_26603`):

- `BoundedBundleSection F E nrm`: continuous fiber-preserving maps `σ : ∀ x : X, E x → E x` with
  `IsFiberBounded E nrm σ`, equipped with `‖σ‖ = sSup {nrm x (σ.val x v) | (x : X) (v : E x)}` and
  `dist σ₁ σ₂`, together with `NormedAddCommGroup`, `MetricSpace`, and `CompleteSpace` over a
  compact metric base `X` and finite-dimensional model fiber `F`.
- `IsAdmissiblePerturbation.fiberHomeo`, `perturbedFiberInv`, `perturbedFiberInvBundleMap`, and
  `perturbedBundleHomeomorph`: global continuity on `TotalSpace F E` of the inverse of
  `⟨x, v⟩ ↦ ⟨f x, A x v + φ x v⟩` via compactness of `{q : TotalSpace F E | nrm q.proj q.2 ≤ M}`.
- `pushforwardOp` (`(𝒯 σ)_x` in Eq. `(3.14)`) and `pushforwardFixedPoint`: strict contraction with
  rate `τ + δ < 1`, equivalence between fixed points of `pushforwardOp` and solutions of
  `IsConjugacyOverId`, uniqueness in `BoundedBundleSection F E nrm`, and zero-section
  preservation.

## Main declarations

- `BoundedBundleSection`, `BoundedBundleSection.metricSpace`, `BoundedBundleSection.completeSpace`
- `IsAdmissiblePerturbation.fiberHomeo`, `isAdmissiblePerturbation_zero`, `perturbedFiberInv`,
  `perturbedFiberInvBundleMap`, `continuous_perturbedFiberInvBundleMap`,
  `perturbedBundleHomeomorph`
- `pushforwardStableVal`, `pushforwardUnstableVal`, `pushforwardVal`, `pushforwardOp`,
  `contractingWith_pushforwardOp`, `pushforwardFixedPoint`,
  `isFixedPt_pushforwardOp_iff_isConjugacyOverId`, `isConjugacyOverId_pushforwardFixedPoint`,
  `eq_pushforwardFixedPoint_of_isConjugacyOverId`, `pushforwardFixedPoint_zero`

## Source correspondence

- Section 3 (`arXiv:2607.26603`, lines 452–544): reduction of `(3.12)` to `(3.13)`, space `C_b(E)`,
  continuity of `(x, v) ↦ (f⁻¹(x), (A_{f⁻¹(x)} + φ_{f⁻¹(x)})⁻¹ v)`, contraction of `𝒯` in
  `(3.14)` with factor `τ + δ < 1`, and unique fixed point in `C_b(E)`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section BundleMapAlgebra

variable {X F : Type*} {E : X → Type*}

/-- Fiberwise transport along `hab : a = b` preserves any fiber norm family `nrm`. -/
lemma bundleNorm_bundleFiberTransport [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (nrm : ∀ x : X, E x → ℝ) {a b : X} (hab : a = b) (v : E a) :
    nrm b (bundleFiberTransport E hab v) = nrm a v := by subst hab; rfl

/-- Fiberwise transport along `hab : a = b` commutes with any continuous linear map family `P`. -/
lemma bundleFiberTransport_commute_clm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x) {a b : X} (hab : a = b)
    (v : E a) :
    bundleFiberTransport E hab (P a v) = P b (bundleFiberTransport E hab v) := by subst hab; rfl

section ContinuityOps

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The zero fiberwise map covering a continuous map `g : X → X` is continuous on total space. -/
theorem isContinuousBundleMap_zero {g : X → X} (hg : Continuous g) :
    IsContinuousBundleMap F E g (fun x _ ↦ (0 : E (g x))) := by
  rw [isContinuousBundleMap_iff, continuous_iff_continuousAt]
  intro p₀
  have hgp : ContinuousAt (fun p : TotalSpace F E ↦ g p.proj) p₀ :=
    hg.continuousAt.comp (FiberBundle.continuous_proj F E).continuousAt
  let e := trivializationAt F E (g p₀.proj)
  have hp₀ : g p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E (g p₀.proj)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hgp, (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq ?_⟩
  filter_upwards [hgp.preimage_mem_nhds (e.open_baseSet.mem_nhds hp₀)] with p hp
  exact (e.linearEquivAt ℝ (g p.proj) hp).map_zero

/-- Pointwise addition of two continuous bundle maps covering `g : X → X` is continuous. -/
theorem isContinuousBundleMap_add {g : X → X} (hg : Continuous g) {Φ Ψ : ∀ x : X, E x → E (g x)}
    (hΦ : IsContinuousBundleMap F E g Φ) (hΨ : IsContinuousBundleMap F E g Ψ) :
    IsContinuousBundleMap F E g (fun x v ↦ Φ x v + Ψ x v) := by
  rw [isContinuousBundleMap_iff] at hΦ hΨ ⊢
  rw [continuous_iff_continuousAt]
  intro p₀
  have hgp : ContinuousAt (fun p : TotalSpace F E ↦ g p.proj) p₀ :=
    hg.continuousAt.comp (FiberBundle.continuous_proj F E).continuousAt
  let e := trivializationAt F E (g p₀.proj)
  have hp₀ : g p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E (g p₀.proj)
  let qΦ : TotalSpace F E := TotalSpace.mk' F (g p₀.proj) (Φ p₀.proj p₀.2)
  let qΨ : TotalSpace F E := TotalSpace.mk' F (g p₀.proj) (Ψ p₀.proj p₀.2)
  have hΦ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨g p.proj, Φ p.proj p.2⟩).2) p₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hp₀ : qΦ ∈ e.source)).comp_of_eq
      hΦ.continuousAt rfl).snd
  have hΨ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨g p.proj, Ψ p.proj p.2⟩).2) p₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hp₀ : qΨ ∈ e.source)).comp_of_eq
      hΨ.continuousAt rfl).snd
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hgp, (hΦ_at.add hΨ_at).congr_of_eventuallyEq ?_⟩
  filter_upwards [hgp.preimage_mem_nhds (e.open_baseSet.mem_nhds hp₀)] with p hp
  exact (e.linearEquivAt ℝ (g p.proj) hp).map_add (Φ p.proj p.2) (Ψ p.proj p.2)

/-- Pointwise negation of a continuous bundle map covering `g : X → X` is continuous. -/
theorem isContinuousBundleMap_neg {g : X → X} (hg : Continuous g) {Φ : ∀ x : X, E x → E (g x)}
    (hΦ : IsContinuousBundleMap F E g Φ) :
    IsContinuousBundleMap F E g (fun x v ↦ -Φ x v) := by
  rw [isContinuousBundleMap_iff] at hΦ ⊢
  rw [continuous_iff_continuousAt]
  intro p₀
  have hgp : ContinuousAt (fun p : TotalSpace F E ↦ g p.proj) p₀ :=
    hg.continuousAt.comp (FiberBundle.continuous_proj F E).continuousAt
  let e := trivializationAt F E (g p₀.proj)
  have hp₀ : g p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E (g p₀.proj)
  let qΦ : TotalSpace F E := TotalSpace.mk' F (g p₀.proj) (Φ p₀.proj p₀.2)
  have hΦ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨g p.proj, Φ p.proj p.2⟩).2) p₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hp₀ : qΦ ∈ e.source)).comp_of_eq
      hΦ.continuousAt rfl).snd
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hgp, hΦ_at.neg.congr_of_eventuallyEq ?_⟩
  filter_upwards [hgp.preimage_mem_nhds (e.open_baseSet.mem_nhds hp₀)] with p hp
  exact (e.linearEquivAt ℝ (g p.proj) hp).map_neg (Φ p.proj p.2)

/-- Pointwise subtraction of two continuous bundle maps covering `g : X → X` is continuous. -/
theorem isContinuousBundleMap_sub_over {g : X → X} (hg : Continuous g)
    {Φ Ψ : ∀ x : X, E x → E (g x)} (hΦ : IsContinuousBundleMap F E g Φ)
    (hΨ : IsContinuousBundleMap F E g Ψ) :
    IsContinuousBundleMap F E g (fun x v ↦ Φ x v - Ψ x v) := by
  simpa only [sub_eq_add_neg] using
    isContinuousBundleMap_add hg hΦ (isContinuousBundleMap_neg hg hΨ)

end ContinuityOps

/-- Composition of `Φ` covering `id` with `Ψ` covering `g` is continuous on total space. -/
theorem isContinuousBundleMap_comp_id [TopologicalSpace (TotalSpace F E)]
    {g : X → X} {Φ : ∀ x : X, E x → E x} {Ψ : ∀ x : X, E x → E (g x)}
    (hΦ : IsContinuousBundleMap F E id Φ) (hΨ : IsContinuousBundleMap F E g Ψ) :
    IsContinuousBundleMap F E g (fun x v ↦ Φ (g x) (Ψ x v)) :=
  isContinuousBundleMap_iff.mpr
    ((isContinuousBundleMap_iff.mp hΦ).comp (isContinuousBundleMap_iff.mp hΨ))

end BundleMapAlgebra

section BoundedBundleSection

variable {X F : Type*} {E : X → Type*}

/-- The space `C_b(E)` of continuous fiber-preserving maps `σ : ∀ x : X, E x → E x` on
`TotalSpace F E` that are uniformly bounded with respect to `nrm`. -/
@[ext]
structure BoundedBundleSection (F : Type*) (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (nrm : ∀ x : X, E x → ℝ) where
  /-- Underlying fiber-preserving map `∀ x : X, E x → E x`. -/
  val : ∀ x : X, E x → E x
  /-- Joint continuity of `(x, v) ↦ (x, val x v)` on `TotalSpace F E`. -/
  continuous_bundle : IsContinuousBundleMap F E id val
  /-- Uniform fiberwise boundedness `∃ B, ∀ x v, nrm x (val x v) ≤ B`. -/
  bounded : IsFiberBounded E nrm val

namespace BoundedBundleSection

@[simp]
lemma val_mk [TopologicalSpace (TotalSpace F E)] {nrm : ∀ x : X, E x → ℝ}
    (val : ∀ x : X, E x → E x) (hc : IsContinuousBundleMap F E id val)
    (hb : IsFiberBounded E nrm val) :
    (BoundedBundleSection.mk (F := F) val hc hb).val = val := by rfl

private lemma bddAbove_normSet [TopologicalSpace (TotalSpace F E)] {nrm : ∀ x : X, E x → ℝ}
    (σ : BoundedBundleSection F E nrm) :
    BddAbove {nrm x (σ.val x v) | (x : X) (v : E x)} := by
  rcases isFiberBounded_iff.mp σ.bounded with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro _ ⟨x, v, rfl⟩
  exact hB x v

section RawDistHelpers

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {nrm : ∀ x : X, E x → ℝ}

private lemma bddAbove_distSet (hnrm : IsBundleNorm nrm)
    (σ₁ σ₂ : BoundedBundleSection F E nrm) :
    BddAbove {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} := by
  rcases isFiberBounded_iff.mp σ₁.bounded with ⟨B₁, hB₁⟩
  rcases isFiberBounded_iff.mp σ₂.bounded with ⟨B₂, hB₂⟩
  refine ⟨B₁ + B₂, ?_⟩
  rintro _ ⟨x, v, rfl⟩
  exact (hnrm.sub_le x _ _).trans (add_le_add (hB₁ x v) (hB₂ x v))

private lemma rawDist_nonneg (hnrm : IsBundleNorm nrm)
    (σ₁ σ₂ : BoundedBundleSection F E nrm) :
    0 ≤ sSup {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} := by
  rcases Set.eq_empty_or_nonempty {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} with
    hempty | ⟨_, x, v, rfl⟩
  · rw [hempty, Real.sSup_empty]
  · exact (hnrm.nonneg x _).trans (le_csSup (bddAbove_distSet hnrm σ₁ σ₂) ⟨x, v, rfl⟩)

private lemma rawDist_le_iff (hnrm : IsBundleNorm nrm)
    {σ₁ σ₂ : BoundedBundleSection F E nrm} {C : ℝ} (hC : 0 ≤ C) :
    sSup {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} ≤ C ↔
      ∀ (x : X) (v : E x), nrm x (σ₁.val x v - σ₂.val x v) ≤ C := by
  refine ⟨fun h x v ↦ (le_csSup (bddAbove_distSet hnrm σ₁ σ₂) ⟨x, v, rfl⟩).trans h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} with
    hempty | hne
  · rw [hempty, Real.sSup_empty]; exact hC
  · exact csSup_le hne (by rintro _ ⟨x, v, rfl⟩; exact h x v)

end RawDistHelpers

section NormedStructure

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {nrm : ∀ x : X, E x → ℝ} [Fact (IsContinuousBundleNorm F E nrm)]

noncomputable instance instZero : Zero (BoundedBundleSection F E nrm) where
  zero :=
    { val := fun _ _ ↦ 0
      continuous_bundle := isContinuousBundleMap_zero continuous_id
      bounded := ⟨0, fun x _ ↦ by
        rw [(isContinuousBundleNorm_iff.mp
          (Fact.out : IsContinuousBundleNorm F E nrm)).1.zero x]⟩ }

noncomputable instance instAdd : Add (BoundedBundleSection F E nrm) where
  add σ₁ σ₂ :=
    { val := fun x v ↦ σ₁.val x v + σ₂.val x v
      continuous_bundle := isContinuousBundleMap_add continuous_id
        σ₁.continuous_bundle σ₂.continuous_bundle
      bounded := by
        have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
        rcases isFiberBounded_iff.mp σ₁.bounded with ⟨B₁, hB₁⟩
        rcases isFiberBounded_iff.mp σ₂.bounded with ⟨B₂, hB₂⟩
        exact ⟨B₁ + B₂, fun x v ↦ (hnrm.add_le x _ _).trans (add_le_add (hB₁ x v) (hB₂ x v))⟩ }

noncomputable instance instNeg : Neg (BoundedBundleSection F E nrm) where
  neg σ :=
    { val := fun x v ↦ -σ.val x v
      continuous_bundle := isContinuousBundleMap_neg continuous_id σ.continuous_bundle
      bounded := by
        have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
        rcases isFiberBounded_iff.mp σ.bounded with ⟨B, hB⟩
        exact ⟨B, fun x v ↦ by rw [hnrm.neg]; exact hB x v⟩ }

noncomputable instance instSub : Sub (BoundedBundleSection F E nrm) where
  sub σ₁ σ₂ :=
    { val := fun x v ↦ σ₁.val x v - σ₂.val x v
      continuous_bundle := isContinuousBundleMap_sub_over continuous_id
        σ₁.continuous_bundle σ₂.continuous_bundle
      bounded := by
        have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
        rcases isFiberBounded_iff.mp σ₁.bounded with ⟨B₁, hB₁⟩
        rcases isFiberBounded_iff.mp σ₂.bounded with ⟨B₂, hB₂⟩
        exact ⟨B₁ + B₂, fun x v ↦ (hnrm.sub_le x _ _).trans (add_le_add (hB₁ x v) (hB₂ x v))⟩ }

@[simp, grind =]
lemma zero_val (x : X) (v : E x) : (0 : BoundedBundleSection F E nrm).val x v = 0 := by rfl

@[simp, grind =]
lemma add_val (σ₁ σ₂ : BoundedBundleSection F E nrm) (x : X) (v : E x) :
    (σ₁ + σ₂).val x v = σ₁.val x v + σ₂.val x v := by rfl

@[simp, grind =]
lemma neg_val (σ : BoundedBundleSection F E nrm) (x : X) (v : E x) :
    (-σ).val x v = -σ.val x v := by rfl

@[simp, grind =]
lemma sub_val (σ₁ σ₂ : BoundedBundleSection F E nrm) (x : X) (v : E x) :
    (σ₁ - σ₂).val x v = σ₁.val x v - σ₂.val x v := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (BoundedBundleSection F E nrm) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Normed additive commutative group structure on `BoundedBundleSection F E nrm` (inducing its
supremum `Norm`, `Dist`, and `MetricSpace` structures). -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoundedBundleSection F E nrm) where
  norm σ := sSup {nrm x (σ.val x v) | (x : X) (v : E x)}
  dist σ₁ σ₂ := sSup {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)}
  dist_self σ := by
    have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
    exact le_antisymm
      ((rawDist_le_iff hnrm le_rfl).mpr fun x v ↦ by rw [sub_self, hnrm.zero])
      (rawDist_nonneg hnrm σ σ)
  dist_comm σ₁ σ₂ := by
    have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
    have hle : ∀ τ₁ τ₂ : BoundedBundleSection F E nrm,
        sSup {nrm x (τ₁.val x v - τ₂.val x v) | (x : X) (v : E x)} ≤
          sSup {nrm x (τ₂.val x v - τ₁.val x v) | (x : X) (v : E x)} :=
      fun τ₁ τ₂ ↦ (rawDist_le_iff hnrm (rawDist_nonneg hnrm τ₂ τ₁)).mpr fun x v ↦ by
        rw [← hnrm.neg x, neg_sub]; exact le_csSup (bddAbove_distSet hnrm τ₂ τ₁) ⟨x, v, rfl⟩
    exact le_antisymm (hle σ₁ σ₂) (hle σ₂ σ₁)
  dist_triangle σ₁ σ₂ σ₃ := by
    have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
    refine (rawDist_le_iff hnrm
      (add_nonneg (rawDist_nonneg hnrm σ₁ σ₂) (rawDist_nonneg hnrm σ₂ σ₃))).mpr fun x v ↦ ?_
    rw [show σ₁.val x v - σ₃.val x v =
      (σ₁.val x v - σ₂.val x v) + (σ₂.val x v - σ₃.val x v) by abel]
    exact (hnrm.add_le x _ _).trans
      (add_le_add (le_csSup (bddAbove_distSet hnrm σ₁ σ₂) ⟨x, v, rfl⟩)
        (le_csSup (bddAbove_distSet hnrm σ₂ σ₃) ⟨x, v, rfl⟩))
  eq_of_dist_eq_zero {σ₁ σ₂} h0 := by
    have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
    ext x v
    refine sub_eq_zero.mp (hnrm.eq_zero_of_map_eq_zero (le_antisymm ?_ (hnrm.nonneg x _)))
    exact (le_csSup (bddAbove_distSet hnrm σ₁ σ₂) ⟨x, v, rfl⟩).trans_eq h0
  dist_eq σ₁ σ₂ := by
    have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
    congr 1; ext r; refine exists_congr fun x ↦ exists_congr fun v ↦ ?_
    rw [add_val, neg_val, show -σ₁.val x v + σ₂.val x v = -(σ₁.val x v - σ₂.val x v) by abel,
      hnrm.neg]

/-- `BoundedBundleSection F E nrm` is inhabited by the zero section. -/
noncomputable instance instInhabited : Inhabited (BoundedBundleSection F E nrm) := ⟨0⟩

lemma norm_def (σ : BoundedBundleSection F E nrm) :
    ‖σ‖ = sSup {nrm x (σ.val x v) | (x : X) (v : E x)} := by rfl

lemma dist_def (σ₁ σ₂ : BoundedBundleSection F E nrm) :
    dist σ₁ σ₂ = sSup {nrm x (σ₁.val x v - σ₂.val x v) | (x : X) (v : E x)} := by rfl

/-- Pointwise evaluation bound `nrm x (σ.val x v) ≤ ‖σ‖`. -/
lemma apply_le_norm (σ : BoundedBundleSection F E nrm) (x : X) (v : E x) :
    nrm x (σ.val x v) ≤ ‖σ‖ := by
  rw [norm_def]; exact le_csSup (bddAbove_normSet σ) ⟨x, v, rfl⟩

/-- Pointwise difference bound `nrm x (σ₁.val x v - σ₂.val x v) ≤ dist σ₁ σ₂`. -/
lemma apply_sub_le_dist (σ₁ σ₂ : BoundedBundleSection F E nrm) (x : X) (v : E x) :
    nrm x (σ₁.val x v - σ₂.val x v) ≤ dist σ₁ σ₂ := by
  have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
  rw [dist_def]; exact le_csSup (bddAbove_distSet hnrm σ₁ σ₂) ⟨x, v, rfl⟩

/-- Least upper bound characterization `‖σ‖ ≤ C ↔ ∀ x v, nrm x (σ.val x v) ≤ C` for `0 ≤ C`. -/
lemma norm_le_iff {σ : BoundedBundleSection F E nrm} {C : ℝ} (hC : 0 ≤ C) :
    ‖σ‖ ≤ C ↔ ∀ (x : X) (v : E x), nrm x (σ.val x v) ≤ C := by
  rw [norm_def]
  refine ⟨fun h x v ↦ (le_csSup (bddAbove_normSet σ) ⟨x, v, rfl⟩).trans h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {nrm x (σ.val x v) | (x : X) (v : E x)} with hempty | hne
  · rw [hempty, Real.sSup_empty]; exact hC
  · exact csSup_le hne (by rintro _ ⟨x, v, rfl⟩; exact h x v)

/-- Characterization `dist σ₁ σ₂ ≤ C ↔ ∀ x v, nrm x (σ₁.val x v - σ₂.val x v) ≤ C` for `0 ≤ C`. -/
lemma dist_le_iff {σ₁ σ₂ : BoundedBundleSection F E nrm} {C : ℝ} (hC : 0 ≤ C) :
    dist σ₁ σ₂ ≤ C ↔ ∀ (x : X) (v : E x), nrm x (σ₁.val x v - σ₂.val x v) ≤ C := by
  have hnrm := (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
  rw [dist_def]; exact rawDist_le_iff hnrm hC

end NormedStructure

section Completeness

/-- Explicit `MetricSpace` constructor on `BoundedBundleSection F E nrm` given
`hnrm : IsContinuousBundleNorm F E nrm`. -/
@[instance_reducible]
noncomputable def metricSpace [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm) :
    MetricSpace (BoundedBundleSection F E nrm) :=
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  inferInstance

/-- Over a compact metric base `X` and finite-dimensional model fiber `F`, the space
`BoundedBundleSection F E nrm` is a complete metric space. -/
instance instCompleteSpace [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} [Fact (IsContinuousBundleNorm F E nrm)] :
    CompleteSpace (BoundedBundleSection F E nrm) := by
  classical
  have hnrm_cont : IsContinuousBundleNorm F E nrm := Fact.out
  have hnrm : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm_cont).1
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hrad : ∀ a : X, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall a r ⊆ (trivializationAt F E a).baseSet := fun a ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (trivializationAt F E a).open_baseSet a
      (mem_baseSet_trivializationAt F E a)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ Metric.ball a (rad a))
    (fun a ↦ Metric.isOpen_ball) fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩
  obtain ⟨C₁, C₂, hC₁, _, htriv_bd⟩ := exists_bundleTrivCover_norm_bounds hnrm_cont
    (fun i : t ↦ trivializationAt F E i.1) (fun i : t ↦ Metric.closedBall i.1 (rad i.1))
    (fun i ↦ ⟨Metric.isClosed_closedBall.isCompact, hrad_sub i.1⟩)
  have hpt_conv : ∀ (x : X) (v : E x),
      ∃ y : E x, Tendsto (fun n ↦ nrm x ((u n).val x v - y)) atTop (𝓝 0) := by
    intro x v
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    let i : t := ⟨a, ha⟩
    let e := trivializationAt F E i.1
    have hx_cb : x ∈ Metric.closedBall i.1 (rad i.1) := Metric.ball_subset_closedBall hxa
    have hx_base : x ∈ e.baseSet := hrad_sub i.1 hx_cb
    let w : ℕ → F := fun n ↦ e.continuousLinearMapAt ℝ x ((u n).val x v)
    have hw_cauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (C₁ * ε) (mul_pos hC₁ hε)
      refine ⟨N, fun n hn m hm ↦ lt_of_mul_lt_mul_left ?_ hC₁.le⟩
      have hle := (htriv_bd i x hx_cb (w n - w m)).1
      rw [map_sub, e.symmL_continuousLinearMapAt (R := ℝ) hx_base,
        e.symmL_continuousLinearMapAt (R := ℝ) hx_base] at hle
      rw [dist_eq_norm]
      exact hle.trans_lt ((apply_sub_le_dist (u n) (u m) x v).trans_lt (hN n hn m hm))
    obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    refine ⟨e.symmL ℝ x w_lim, squeeze_zero (fun n ↦ hnrm.nonneg x _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := C₂)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim))⟩
    rw [show (u n).val x v - e.symmL ℝ x w_lim = e.symmL ℝ x (w n - w_lim) by
      rw [map_sub, e.symmL_continuousLinearMapAt (R := ℝ) hx_base]]
    exact (htriv_bd i x hx_cb (w n - w_lim)).2
  choose σ_lim hσ_lim using hpt_conv
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : X) (v : E x),
      nrm x ((u n).val x v - σ_lim x v) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn x v ↦ ge_of_tendsto
      (by simpa only [add_zero] using tendsto_const_nhds.add (hσ_lim x v)) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    rw [show (u n).val x v - σ_lim x v =
      ((u n).val x v - (u m).val x v) + ((u m).val x v - σ_lim x v) by abel]
    exact (hnrm.add_le x _ _).trans
      (add_le_add ((apply_sub_le_dist (u n) (u m) x v).trans (hN n hn m hm).le) le_rfl)
  have hσ_bd : IsFiberBounded E nrm σ_lim := by
    obtain ⟨N, hN⟩ := hunif 1 one_pos
    refine ⟨1 + ‖u N‖, fun x v ↦ ?_⟩
    rw [show σ_lim x v = (σ_lim x v - (u N).val x v) + (u N).val x v by abel]
    have hdiff : nrm x (σ_lim x v - (u N).val x v) ≤ 1 := by
      rw [← hnrm.neg x, neg_sub]; exact hN N le_rfl x v
    exact (hnrm.add_le x _ _).trans (add_le_add hdiff (apply_le_norm (u N) x v))
  have hσ_cont : IsContinuousBundleMap F E id σ_lim := by
    rw [isContinuousBundleMap_iff, continuous_iff_continuousAt]
    intro p₀
    obtain ⟨a, ha, hp₀_ball⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p₀.proj))
    let i : t := ⟨a, ha⟩
    let e := trivializationAt F E i.1
    have hp₀_e : p₀.proj ∈ e.baseSet := hrad_sub i.1 (Metric.ball_subset_closedBall hp₀_ball)
    have hcoord_cont : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨p.proj, σ_lim p.proj p.2⟩).2)
        p₀ := Metric.continuousAt_iff'.mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := hunif (C₁ * (δ / 3)) (mul_pos hC₁ (div_pos hδ (by norm_num)))
      let q₀ : TotalSpace F E := TotalSpace.mk' F (id p₀.proj) ((u N).val p₀.proj p₀.2)
      have hq₀_src : q₀ ∈ e.source := e.mem_source.mpr hp₀_e
      have huN_at : ContinuousAt
          (fun p : TotalSpace F E ↦ TotalSpace.mk' F (id p.proj) ((u N).val p.proj p.2)) p₀ :=
        (isContinuousBundleMap_iff.mp (u N).continuous_bundle).continuousAt
      have hgN_cont : ContinuousAt
          (fun p : TotalSpace F E ↦ (e ⟨p.proj, (u N).val p.proj p.2⟩).2) p₀ :=
        ((e.toOpenPartialHomeomorph.continuousAt hq₀_src).comp_of_eq huN_at rfl).snd
      have hclose : ∀ p : TotalSpace F E, p.proj ∈ Metric.ball i.1 (rad i.1) →
          dist (e ⟨p.proj, (u N).val p.proj p.2⟩).2 (e ⟨p.proj, σ_lim p.proj p.2⟩).2 ≤ δ / 3 := by
        intro p hp
        have hp_cb : p.proj ∈ Metric.closedBall i.1 (rad i.1) := Metric.ball_subset_closedBall hp
        have hp_base : p.proj ∈ e.baseSet := hrad_sub i.1 hp_cb
        let diff_F : F :=
          (e ⟨p.proj, (u N).val p.proj p.2⟩).2 - (e ⟨p.proj, σ_lim p.proj p.2⟩).2
        have hsymm : e.symmL ℝ p.proj diff_F = (u N).val p.proj p.2 - σ_lim p.proj p.2 := by
          dsimp only [diff_F]
          rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hp_base
              ((u N).val p.proj p.2),
            ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hp_base
              (σ_lim p.proj p.2),
            map_sub, e.symmL_continuousLinearMapAt (R := ℝ) hp_base,
            e.symmL_continuousLinearMapAt (R := ℝ) hp_base]
        have hbd1 := (htriv_bd i p.proj hp_cb diff_F).1
        rw [hsymm] at hbd1
        refine le_of_mul_le_mul_left ?_ hC₁
        rw [dist_eq_norm]
        exact hbd1.trans (hN N le_rfl p.proj p.2)
      filter_upwards [Metric.continuousAt_iff'.mp hgN_cont (δ / 3) (div_pos hδ (by norm_num)),
        (FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hp₀_ball)] with p hp_dist hp_ball
      have h1 : dist (e ⟨p.proj, σ_lim p.proj p.2⟩).2 (e ⟨p.proj, (u N).val p.proj p.2⟩).2 ≤
          δ / 3 := by rw [dist_comm]; exact hclose p hp_ball
      have h3 := hclose p₀ hp₀_ball
      linarith [dist_triangle4 (e ⟨p.proj, σ_lim p.proj p.2⟩).2
        (e ⟨p.proj, (u N).val p.proj p.2⟩).2 (e ⟨p₀.proj, (u N).val p₀.proj p₀.2⟩).2
        (e ⟨p₀.proj, σ_lim p₀.proj p₀.2⟩).2]
    have he_symm : ContinuousAt e.toOpenPartialHomeomorph.symm
        (p₀.proj, (e ⟨p₀.proj, σ_lim p₀.proj p₀.2⟩).2) :=
      e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hp₀_e)
    have hprod_cont : ContinuousAt
        (fun p : TotalSpace F E ↦ (p.proj, (e ⟨p.proj, σ_lim p.proj p.2⟩).2)) p₀ :=
      (FiberBundle.continuous_proj F E).continuousAt.prodMk hcoord_cont
    refine (he_symm.comp_of_eq hprod_cont rfl).congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hp₀_e)] with p hp
    have hmem : (⟨p.proj, σ_lim p.proj p.2⟩ : TotalSpace F E) ∈ e.source := e.mem_source.mpr hp
    dsimp only [Function.comp_def]
    rw [show (p.proj, (e ⟨p.proj, σ_lim p.proj p.2⟩).2) = e ⟨p.proj, σ_lim p.proj p.2⟩ from
      Prod.ext (e.coe_fst hmem).symm rfl]
    exact (e.left_inv hmem).symm
  refine ⟨⟨σ_lim, hσ_cont, hσ_bd⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn ↦
    ((dist_le_iff (half_pos hε).le).mpr fun x v ↦ hN n hn x v).trans_lt (half_lt_self hε)⟩

/-- Explicit completeness theorem for `BoundedBundleSection F E nrm` given
`hnrm : IsContinuousBundleNorm F E nrm`. -/
theorem completeSpace [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm) :
    let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
    CompleteSpace (BoundedBundleSection F E nrm) := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  exact inferInstance

end Completeness

end BoundedBundleSection

end BoundedBundleSection

section PerturbedBundleInverse

variable {X F : Type*} {E : X → Type*}

section AdmissibleAPI

variable [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] {f : X → X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ δ : ℝ} {φ : ∀ x : X, E x → E (f x)}

lemma IsAdmissiblePerturbation.nonneg (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    0 ≤ δ := (isAdmissiblePerturbation_iff.mp hφ).1

lemma IsAdmissiblePerturbation.lt_min (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    δ < min (1 - τ) ℓ := (isAdmissiblePerturbation_iff.mp hφ).2.1

lemma IsAdmissiblePerturbation.lt_one_sub (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    δ < 1 - τ := (lt_min_iff.mp hφ.lt_min).1

lemma IsAdmissiblePerturbation.lt_lower (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    δ < ℓ := (lt_min_iff.mp hφ.lt_min).2

lemma IsAdmissiblePerturbation.continuous_bundle
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    IsContinuousBundleMap F E f φ := (isAdmissiblePerturbation_iff.mp hφ).2.2.1

lemma IsAdmissiblePerturbation.lipschitz (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (x : X) (v₁ v₂ : E x) :
    nrm (f x) (φ x v₁ - φ x v₂) ≤ δ * nrm x (v₁ - v₂) :=
  (isAdmissiblePerturbation_iff.mp hφ).2.2.2.1 x v₁ v₂

lemma IsAdmissiblePerturbation.bounded (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    ∃ B : ℝ, ∀ (x : X) (v : E x), nrm (f x) (φ x v) ≤ B :=
  (isAdmissiblePerturbation_iff.mp hφ).2.2.2.2.2

lemma IsAdmissiblePerturbation.apply_le_bound (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (x : X) (v : E x) :
    nrm (f x) (φ x v) ≤ bundlePerturbationBound F E f nrm φ :=
  apply_le_bundlePerturbationBound hφ.bounded x v

/-- Chosen fiberwise homeomorphism `E x ≃ₜ E (f x)` agreeing with `v ↦ A x v + φ x v`. -/
noncomputable def IsAdmissiblePerturbation.fiberHomeo
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) : E x ≃ₜ E (f x) :=
  Classical.choose ((isAdmissiblePerturbation_iff.mp hφ).2.2.2.2.1 x)

lemma IsAdmissiblePerturbation.fiberHomeo_def
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) :
    hφ.fiberHomeo x = Classical.choose ((isAdmissiblePerturbation_iff.mp hφ).2.2.2.2.1 x) := by
  rfl

@[simp, grind =]
lemma IsAdmissiblePerturbation.fiberHomeo_apply
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (v : E x) :
    hφ.fiberHomeo x v = A x v + φ x v :=
  congrFun (Classical.choose_spec ((isAdmissiblePerturbation_iff.mp hφ).2.2.2.2.1 x)) v

@[simp, grind =]
lemma IsAdmissiblePerturbation.apply_fiberHomeo_symm
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (w : E (f x)) :
    A x ((hφ.fiberHomeo x).symm w) + φ x ((hφ.fiberHomeo x).symm w) = w := by
  rw [← hφ.fiberHomeo_apply x, (hφ.fiberHomeo x).apply_symm_apply]

@[simp, grind =]
lemma IsAdmissiblePerturbation.fiberHomeo_symm_apply_add
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (v : E x) :
    (hφ.fiberHomeo x).symm (A x v + φ x v) = v := by
  rw [← hφ.fiberHomeo_apply x, (hφ.fiberHomeo x).symm_apply_apply]

lemma IsAdmissiblePerturbation.fiberHomeo_symm_zero
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) {x : X} (h0 : φ x 0 = 0) :
    (hφ.fiberHomeo x).symm 0 = 0 := by
  rw [← show A x 0 + φ x 0 = 0 by rw [map_zero, h0, add_zero], hφ.fiberHomeo_symm_apply_add]

/-- Lower Lipschitz bound for `v ↦ A x v + φ x v` with factor `ℓ - δ`. -/
lemma IsAdmissiblePerturbation.sub_lower_bound {L : ℝ} (hnrm : IsBundleNorm nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (v₁ v₂ : E x) :
    (ℓ - δ) * nrm x (v₁ - v₂) ≤ nrm (f x) ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) := by
  have htri : nrm (f x) (A x (v₁ - v₂)) ≤
      nrm (f x) ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) + nrm (f x) (φ x v₁ - φ x v₂) := by
    have h := hnrm.sub_le (f x) ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) (φ x v₁ - φ x v₂)
    rwa [show ((A x v₁ + φ x v₁) - (A x v₂ + φ x v₂)) - (φ x v₁ - φ x v₂) = A x (v₁ - v₂) by
      rw [map_sub]; abel] at h
  linarith [((hasTwoSidedBundleBounds_iff.mp hbounds).2.2 x (v₁ - v₂)).1, hφ.lipschitz x v₁ v₂]

/-- Inverse Lipschitz bound `(ℓ - δ)⁻¹` for `(hφ.fiberHomeo x).symm`. -/
lemma IsAdmissiblePerturbation.norm_fiberHomeo_symm_sub_le {L : ℝ} (hnrm : IsBundleNorm nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (w₁ w₂ : E (f x)) :
    nrm x ((hφ.fiberHomeo x).symm w₁ - (hφ.fiberHomeo x).symm w₂) ≤
      nrm (f x) (w₁ - w₂) / (ℓ - δ) := by
  rw [le_div_iff₀' (sub_pos.mpr hφ.lt_lower)]
  have h := hφ.sub_lower_bound hnrm hbounds x ((hφ.fiberHomeo x).symm w₁)
    ((hφ.fiberHomeo x).symm w₂)
  rwa [hφ.apply_fiberHomeo_symm, hφ.apply_fiberHomeo_symm] at h

/-- Coercive norm growth `(ℓ - δ) * nrm x v ≤ nrm (f x) (A x v + φ x v) + B_φ`. -/
lemma IsAdmissiblePerturbation.coercive_bound {L : ℝ} (hnrm : IsBundleNorm nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (x : X) (v : E x) :
    (ℓ - δ) * nrm x v ≤ nrm (f x) (A x v + φ x v) + bundlePerturbationBound F E f nrm φ := by
  have htri : nrm (f x) (A x v) ≤ nrm (f x) (A x v + φ x v) + nrm (f x) (φ x v) := by
    have h := hnrm.sub_le (f x) (A x v + φ x v) (φ x v)
    rwa [add_sub_cancel_right] at h
  nlinarith [((hasTwoSidedBundleBounds_iff.mp hbounds).2.2 x v).1, hφ.apply_le_bound x v,
    hφ.nonneg, hnrm.nonneg x v]

end AdmissibleAPI

/-- The zero perturbation `(x, v) ↦ 0` lies in `C^{0,1}_b(E; δ)` whenever `0 ≤ δ < min (1 - τ) ℓ`.
-/
theorem isAdmissiblePerturbation_zero [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] {f : X → X} (hf : Continuous f) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsBundleNorm nrm) {τ ℓ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < min (1 - τ) ℓ) :
    IsAdmissiblePerturbation F E f A nrm τ ℓ δ (fun x _ ↦ (0 : E (f x))) := by
  rw [isAdmissiblePerturbation_iff]
  refine ⟨hδ0, hδ, isContinuousBundleMap_zero hf,
    fun x v₁ v₂ ↦ by rw [sub_self, hnrm.zero]; exact mul_nonneg hδ0 (hnrm.nonneg x _),
    fun x ↦ ⟨(A x).toHomeomorph, funext fun v ↦ (add_zero (A x v)).symm⟩,
    ⟨0, fun x _ ↦ by rw [hnrm.zero]⟩⟩

section InverseContinuity

variable [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {nrm : ∀ x : X, E x → ℝ} {τ ℓ δ : ℝ}
  {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)

/-- Fiberwise inverse `(A_{f⁻¹(x)} + φ_{f⁻¹(x)})⁻¹ : E x → E (f.symm x)` covering `f.symm`. -/
noncomputable def perturbedFiberInv (x : X) (v : E x) : E (f.symm x) :=
  (hφ.fiberHomeo (f.symm x)).symm (bundleFiberTransport E (f.apply_symm_apply x).symm v)

lemma perturbedFiberInv_def :
    perturbedFiberInv hφ = fun x v ↦
      (hφ.fiberHomeo (f.symm x)).symm (bundleFiberTransport E (f.apply_symm_apply x).symm v) := by
  rfl

@[simp, grind =]
lemma perturbedFiberInv_apply (x : X) (v : E x) :
    perturbedFiberInv hφ x v =
      (hφ.fiberHomeo (f.symm x)).symm (bundleFiberTransport E (f.apply_symm_apply x).symm v) := by
  rfl

/-- Global inverse bundle map `p ↦ ⟨f.symm p.proj, (A_{f⁻¹(p.proj)} + φ_{f⁻¹(p.proj)})⁻¹ p.2⟩`
on `TotalSpace F E`. -/
noncomputable def perturbedFiberInvBundleMap (p : TotalSpace F E) : TotalSpace F E :=
  ⟨f.symm p.proj,
    (hφ.fiberHomeo (f.symm p.proj)).symm
      (bundleFiberTransport E (f.apply_symm_apply p.proj).symm p.2)⟩

lemma perturbedFiberInvBundleMap_def :
    perturbedFiberInvBundleMap hφ = fun p ↦
      ⟨f.symm p.proj,
        (hφ.fiberHomeo (f.symm p.proj)).symm
          (bundleFiberTransport E (f.apply_symm_apply p.proj).symm p.2)⟩ := by rfl

@[simp, grind =]
lemma perturbedFiberInvBundleMap_apply (p : TotalSpace F E) :
    perturbedFiberInvBundleMap hφ p = ⟨f.symm p.proj, perturbedFiberInv hφ p.proj p.2⟩ := by rfl

@[grind =]
lemma proj_perturbedFiberInvBundleMap (p : TotalSpace F E) :
    (perturbedFiberInvBundleMap hφ p).proj = f.symm p.proj := by rfl

private lemma perturbedFiberInv_left_inv_aux (x z : X) (hz : x = z) (hfz : f z = f x) (v : E x) :
    (hφ.fiberHomeo z).symm (bundleFiberTransport E hfz.symm (A x v + φ x v)) =
      bundleFiberTransport E hz v := by subst hz; simp

lemma perturbedFiberInv_apply_add (x : X) (v : E x) :
    perturbedFiberInv hφ (f x) (A x v + φ x v) =
      bundleFiberTransport E (f.symm_apply_apply x).symm v :=
  perturbedFiberInv_left_inv_aux hφ x (f.symm (f x))
    (f.symm_apply_apply x).symm (f.apply_symm_apply (f x)) v

lemma perturbedFiberInvBundleMap_left_inv (q : TotalSpace F E) :
    perturbedFiberInvBundleMap hφ ⟨f q.proj, A q.proj q.2 + φ q.proj q.2⟩ = q := by
  rw [perturbedFiberInvBundleMap_apply]
  change (⟨f.symm (f q.proj), perturbedFiberInv hφ (f q.proj)
    (A q.proj q.2 + φ q.proj q.2)⟩ : TotalSpace F E) = q
  rw [perturbedFiberInv_apply_add, totalSpace_mk_bundleFiberTransport]

lemma perturbedFiberInvBundleMap_right_inv (p : TotalSpace F E) :
    (let q := perturbedFiberInvBundleMap hφ p;
      (⟨f q.proj, A q.proj q.2 + φ q.proj q.2⟩ : TotalSpace F E)) = p := by
  dsimp only [perturbedFiberInvBundleMap]
  rw [hφ.apply_fiberHomeo_symm, totalSpace_mk_bundleFiberTransport]

end InverseContinuity

section CompactnessAndGlobalInverse

variable [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

omit [T2Space X] in
/-- Norm-bounded subsets `{q : TotalSpace F E | nrm q.proj q.2 ≤ M}` are compact over a compact
base when `F` is finite-dimensional and `nrm` is continuous and uniformly equivalent to the
Riemannian bundle norm. -/
theorem isCompact_setOf_bundleNorm_le {nrm : ∀ x : X, E x → ℝ}
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm) (M : ℝ) :
    IsCompact {q : TotalSpace F E | nrm q.proj q.2 ≤ M} := by
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨r₁, _, hr₁, _, hle⟩
  refine (isCompact_univ.norm_le_bundle (F := F) (E := E) (M / r₁)).of_isClosed_subset
    (isClosed_le (isContinuousBundleNorm_iff.mp hnrm).2 continuous_const) fun q hq ↦ ?_
  have h1 := (hle q.proj q.2).1
  rw [riemannianBundleNorm_apply] at h1
  exact ⟨Set.mem_univ _, (le_div_iff₀' hr₁).mpr (h1.trans hq)⟩

/-- Global continuity of `perturbedFiberInvBundleMap` on `TotalSpace F E`. -/
theorem continuous_perturbedFiberInvBundleMap {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    {τ ℓ L δ : ℝ} (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    Continuous (perturbedFiberInvBundleMap hφ) := by
  let G : TotalSpace F E → TotalSpace F E := fun q ↦ ⟨f q.proj, A q.proj q.2 + φ q.proj q.2⟩
  let G_inv : TotalSpace F E → TotalSpace F E := perturbedFiberInvBundleMap hφ
  have hG : Continuous G :=
    isContinuousBundleMap_iff.mp (isContinuousBundleMap_add f.continuous hA hφ.continuous_bundle)
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hnrm_cont : Continuous (fun p : TotalSpace F E ↦ nrm p.proj p.2) :=
    (isContinuousBundleNorm_iff.mp hnrm).2
  rw [continuous_iff_continuousAt]
  intro p₀
  let R : ℝ := nrm p₀.proj p₀.2 + 1
  let B_φ : ℝ := bundlePerturbationBound F E f nrm φ
  have hpos : 0 < ℓ - δ := sub_pos.mpr hφ.lt_lower
  let M : ℝ := (R + B_φ + 1) / (ℓ - δ)
  let U : Set (TotalSpace F E) := {p : TotalSpace F E | nrm p.proj p.2 < R}
  let K : Set (TotalSpace F E) := {q : TotalSpace F E | nrm q.proj q.2 ≤ M}
  have hU_open : IsOpen U := isOpen_lt hnrm_cont continuous_const
  have hp₀U : p₀ ∈ U := by change nrm p₀.proj p₀.2 < nrm p₀.proj p₀.2 + 1; linarith
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_setOf_bundleNorm_le hnrm hequiv M)
  let g : K → TotalSpace F E := fun q ↦ G q.1
  have hg_inj : Function.Injective g := fun q₁ q₂ hq ↦ Subtype.ext <| by
    have h1 := perturbedFiberInvBundleMap_left_inv hφ q₁.1
    have h2 := perturbedFiberInvBundleMap_left_inv hφ q₂.1
    change G_inv (G q₁.1) = q₁.1 at h1; change G_inv (G q₂.1) = q₂.1 at h2
    rw [← h1, ← h2]; exact congrArg G_inv hq
  have hg_emb : Topology.IsClosedEmbedding g :=
    (hG.comp continuous_subtype_val).isClosedEmbedding hg_inj
  have hU_maps : ∀ p ∈ U, G_inv p ∈ K := fun p hp ↦ by
    change nrm (G_inv p).proj (G_inv p).2 ≤ M
    have hcoerc := hφ.coercive_bound hnrm_ax hbounds (G_inv p).proj (G_inv p).2
    have hright : G (G_inv p) = p := perturbedFiberInvBundleMap_right_inv hφ p
    rw [congrArg (fun z : TotalSpace F E ↦ nrm z.proj z.2) hright] at hcoerc
    have hpR : nrm p.proj p.2 < R := hp
    have hM_mul : (ℓ - δ) * M = R + B_φ + 1 := mul_div_cancel₀ _ hpos.ne'
    exact (lt_of_mul_lt_mul_left (by linarith : (ℓ - δ) * nrm (G_inv p).proj (G_inv p).2 <
      (ℓ - δ) * M) hpos.le).le
  let liftU : U → K := fun p ↦ ⟨G_inv p.1, hU_maps p.1 p.2⟩
  have hlift_cont : Continuous liftU :=
    hg_emb.isInducing.continuous_iff.mpr
      (continuous_subtype_val.congr fun p ↦ (perturbedFiberInvBundleMap_right_inv hφ p.1).symm)
  have hGinv_U : Continuous (U.domRestrict G_inv) := continuous_subtype_val.comp hlift_cont
  exact (continuousOn_iff_continuous_domRestrict.mpr hGinv_U).continuousAt
    (hU_open.mem_nhds hp₀U)

/-- Bundle-map continuity of `perturbedFiberInv` covering `f.symm`. -/
theorem isContinuousBundleMap_perturbedFiberInv {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    {τ ℓ L δ : ℝ} (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    IsContinuousBundleMap F E f.symm (perturbedFiberInv hφ) :=
  isContinuousBundleMap_iff.mpr (continuous_perturbedFiberInvBundleMap hA hnrm hequiv hbounds hφ)

/-- Global bundle homeomorphism `⟨x, v⟩ ↦ ⟨f x, A x v + φ x v⟩` on `TotalSpace F E`. -/
noncomputable def perturbedBundleHomeomorph {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    {τ ℓ L δ : ℝ} (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) :
    TotalSpace F E ≃ₜ TotalSpace F E where
  toFun p := ⟨f p.proj, A p.proj p.2 + φ p.proj p.2⟩
  invFun := perturbedFiberInvBundleMap hφ
  left_inv := perturbedFiberInvBundleMap_left_inv hφ
  right_inv := perturbedFiberInvBundleMap_right_inv hφ
  continuous_toFun :=
    isContinuousBundleMap_iff.mp (isContinuousBundleMap_add f.continuous hA hφ.continuous_bundle)
  continuous_invFun := continuous_perturbedFiberInvBundleMap hA hnrm hequiv hbounds hφ

@[simp, grind =]
lemma perturbedBundleHomeomorph_apply {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    {τ ℓ L δ : ℝ} (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (p : TotalSpace F E) :
    perturbedBundleHomeomorph hA hnrm hequiv hbounds hφ p =
      ⟨f p.proj, A p.proj p.2 + φ p.proj p.2⟩ := by rfl

@[simp, grind =]
lemma perturbedBundleHomeomorph_symm_apply {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    {τ ℓ L δ : ℝ} (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    {φ : ∀ x : X, E x → E (f x)} (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (p : TotalSpace F E) :
    (perturbedBundleHomeomorph hA hnrm hequiv hbounds hφ).symm p =
      perturbedFiberInvBundleMap hφ p := by rfl

end CompactnessAndGlobalInverse

end PerturbedBundleInverse

section PushforwardOperator

variable {X F : Type*} {E : X → Type*}

section UnstableInverseHelpers

variable [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)]

lemma symm_mem_ker_of_mem_ker {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) {x : X} {w : E (f x)}
    (hw : w ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x))) :
    (A x).symm w ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
  apply (A x).injective
  have hc := DFunLike.congr_fun (hcomm x) ((A x).symm w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hc
  rw [hc, hw, map_zero]

lemma adaptedNorm_symm_le {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x} {nrm : ∀ x : X, E x → ℝ} {τ : ℝ}
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) {x : X} {w : E (f x)}
    (hw : w ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x))) :
    nrm x ((A x).symm w) ≤ τ * nrm (f x) w := by
  have hstep := (isAdaptedBundleNorm_iff.mp hadapt).2.2.2 (f x) w hw
  have hinv := bundleInvStep_apply_A f A x ((A x).symm w)
  rw [(A x).apply_symm_apply] at hinv
  rwa [hinv, bundleNorm_bundleFiberTransport nrm] at hstep

theorem isContinuousBundleMap_symm_comp [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {Φ : ∀ x : X, E x → E (f x)} (hΦ : IsContinuousBundleMap F E f Φ) :
    IsContinuousBundleMap F E id (fun x v ↦ (A x).symm (Φ x v)) := by
  rw [isContinuousBundleMap_iff] at hΦ ⊢
  refine ((isContinuousBundleMap_iff.mp (continuous_bundleInvStep f A hA)).comp hΦ).congr
    fun p ↦ ?_
  dsimp only [Function.comp_def, TotalSpace.mk']
  have h := bundleInvStep_apply_A f A p.proj ((A p.proj).symm (Φ p.proj p.2))
  rw [(A p.proj).apply_symm_apply] at h
  rw [h, totalSpace_mk_bundleFiberTransport]; rfl

end UnstableInverseHelpers

section PushforwardDefs

variable [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} (P : ∀ x : X, E x →L[ℝ] E x)
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ δ : ℝ} {φ : ∀ x : X, E x → E (f x)}
  (ψ : ∀ x : X, E x → E (f x)) (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
  (σ : ∀ x : X, E x → E x)

/-- Stable component `P_x ((𝒯 σ)_x v)` of the pushforward operator `(3.14)`. -/
noncomputable def pushforwardStableVal (x : X) (v : E x) : E x :=
  let u := perturbedFiberInv hφ x v
  P x (bundleFiberTransport E (f.apply_symm_apply x)
    (A (f.symm x) (σ (f.symm x) u) + ψ (f.symm x) (u + σ (f.symm x) u) - φ (f.symm x) u))

lemma pushforwardStableVal_def :
    pushforwardStableVal P ψ hφ σ = fun x v ↦
      let u := perturbedFiberInv hφ x v
      P x (bundleFiberTransport E (f.apply_symm_apply x)
        (A (f.symm x) (σ (f.symm x) u) + ψ (f.symm x) (u + σ (f.symm x) u) -
          φ (f.symm x) u)) := by rfl

@[simp, grind =]
lemma pushforwardStableVal_apply (x : X) (v : E x) :
    pushforwardStableVal P ψ hφ σ x v =
      P x (bundleFiberTransport E (f.apply_symm_apply x)
        (A (f.symm x) (σ (f.symm x) (perturbedFiberInv hφ x v)) +
          ψ (f.symm x) (perturbedFiberInv hφ x v + σ (f.symm x) (perturbedFiberInv hφ x v)) -
          φ (f.symm x) (perturbedFiberInv hφ x v))) := by rfl

/-- Unstable component `Q_x ((𝒯 σ)_x v)` of the pushforward operator `(3.14)`. -/
noncomputable def pushforwardUnstableVal (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (φ ψ : ∀ x : X, E x → E (f x))
    (σ : ∀ x : X, E x → E x) (x : X) (v : E x) : E x :=
  let w := φ x v + σ (f x) (A x v + φ x v) - ψ x (v + σ x v)
  (A x).symm (w - P (f x) w)

lemma pushforwardUnstableVal_def (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (φ ψ : ∀ x : X, E x → E (f x)) (σ : ∀ x : X, E x → E x) :
    pushforwardUnstableVal A P φ ψ σ = fun x v ↦
      let w := φ x v + σ (f x) (A x v + φ x v) - ψ x (v + σ x v)
      (A x).symm (w - P (f x) w) := by rfl

@[simp, grind =]
lemma pushforwardUnstableVal_apply (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (P : ∀ x : X, E x →L[ℝ] E x) (φ ψ : ∀ x : X, E x → E (f x)) (σ : ∀ x : X, E x → E x)
    (x : X) (v : E x) :
    pushforwardUnstableVal A P φ ψ σ x v =
      (A x).symm ((φ x v + σ (f x) (A x v + φ x v) - ψ x (v + σ x v)) -
        P (f x) (φ x v + σ (f x) (A x v + φ x v) - ψ x (v + σ x v))) := by rfl

/-- Underlying fiberwise formula `(𝒯 σ)_x v` of the pushforward operator `(3.14)`. -/
noncomputable def pushforwardVal (x : X) (v : E x) : E x :=
  pushforwardStableVal P ψ hφ σ x v + pushforwardUnstableVal A P φ ψ σ x v

lemma pushforwardVal_def :
    pushforwardVal P ψ hφ σ = fun x v ↦
      pushforwardStableVal P ψ hφ σ x v + pushforwardUnstableVal A P φ ψ σ x v := by rfl

@[simp, grind =]
lemma pushforwardVal_apply (x : X) (v : E x) :
    pushforwardVal P ψ hφ σ x v =
      pushforwardStableVal P ψ hφ σ x v + pushforwardUnstableVal A P φ ψ σ x v := by rfl

lemma proj_pushforwardVal {P : ∀ x : X, E x →L[ℝ] E x}
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (ψ : ∀ x : X, E x → E (f x)) (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (σ : ∀ x : X, E x → E x) (x : X) (v : E x) :
    P x (pushforwardVal P ψ hφ σ x v) = pushforwardStableVal P ψ hφ σ x v := by
  rw [pushforwardVal_apply, map_add]
  have h1 : P x (pushforwardStableVal P ψ hφ σ x v) = pushforwardStableVal P ψ hφ σ x v := by
    rw [pushforwardStableVal_apply]; exact DFunLike.congr_fun (hP_idem x).eq _
  let w := φ x v + σ (f x) (A x v + φ x v) - ψ x (v + σ x v)
  have hPP : P (f x) (P (f x) w) = P (f x) w := DFunLike.congr_fun (hP_idem (f x)).eq w
  have hker_fx : w - P (f x) w ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
  have h2 : P x (pushforwardUnstableVal A P φ ψ σ x v) = 0 := by
    have hker_x := symm_mem_ker_of_mem_ker hcomm hker_fx
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker_x
  rw [h1, h2, add_zero]

lemma sub_proj_pushforwardVal {P : ∀ x : X, E x →L[ℝ] E x}
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (ψ : ∀ x : X, E x → E (f x)) (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (σ : ∀ x : X, E x → E x) (x : X) (v : E x) :
    pushforwardVal P ψ hφ σ x v - P x (pushforwardVal P ψ hφ σ x v) =
      pushforwardUnstableVal A P φ ψ σ x v := by
  rw [proj_pushforwardVal hP_idem hcomm, pushforwardVal_apply, add_sub_cancel_left]

private lemma pushforwardStableVal_at_image_aux (x z : X) (hz : x = z) (hfz : f z = f x)
    (v : E x) :
    P (f x) (bundleFiberTransport E hfz
      (A z (σ z ((hφ.fiberHomeo z).symm (bundleFiberTransport E hfz.symm (A x v + φ x v)))) +
        ψ z ((hφ.fiberHomeo z).symm (bundleFiberTransport E hfz.symm (A x v + φ x v)) +
          σ z ((hφ.fiberHomeo z).symm (bundleFiberTransport E hfz.symm (A x v + φ x v)))) -
        φ z ((hφ.fiberHomeo z).symm (bundleFiberTransport E hfz.symm (A x v + φ x v))))) =
      P (f x) (A x (σ x v) + ψ x (v + σ x v) - φ x v) := by subst hz; simp

private lemma pushforwardStableVal_apply_add (x : X) (v : E x) :
    pushforwardStableVal P ψ hφ σ (f x) (A x v + φ x v) =
      P (f x) (A x (σ x v) + ψ x (v + σ x v) - φ x v) :=
  pushforwardStableVal_at_image_aux P ψ hφ σ x (f.symm (f x))
    (f.symm_apply_apply x).symm (f.apply_symm_apply (f x)) v

private lemma stable_eq_of_conj_aux {z x : X} (hfx : f z = x) {u : E z} {v : E x}
    (huv : A z u + φ z u = bundleFiberTransport E hfx.symm v)
    (hconj_z : P (f z) (σ (f z) (A z u + φ z u)) =
      P (f z) (A z (σ z u) + ψ z (u + σ z u) - φ z u)) :
    P x (bundleFiberTransport E hfx (A z (σ z u) + ψ z (u + σ z u) - φ z u)) = P x (σ x v) := by
  subst hfx; rw [bundleFiberTransport_rfl] at huv ⊢; rw [← huv]; exact hconj_z.symm

end PushforwardDefs

section ContractionAndConjugacy

variable [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}

private lemma isContinuousBundleMap_pushforwardVal
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (σ : BoundedBundleSection F E nrm) :
    IsContinuousBundleMap F E id (pushforwardVal P ψ hφ σ.val) := by
  have hid : IsContinuousBundleMap F E id (fun _ v ↦ v) :=
    isContinuousBundleMap_iff.mpr continuous_id
  have hinv_cont := continuous_perturbedFiberInvBundleMap hA hnrm hequiv hbounds hφ
  have hIdAddσ := isContinuousBundleMap_add continuous_id hid σ.continuous_bundle
  have hAσ : IsContinuousBundleMap F E f (fun z w ↦ A z (σ.val z w)) :=
    isContinuousBundleMap_iff.mpr
      ((isContinuousBundleMap_iff.mp hA).comp (isContinuousBundleMap_iff.mp σ.continuous_bundle))
  have hψ_comp : IsContinuousBundleMap F E f (fun z w ↦ ψ z (w + σ.val z w)) :=
    isContinuousBundleMap_iff.mpr
      ((isContinuousBundleMap_iff.mp hψ.continuous_bundle).comp
        (isContinuousBundleMap_iff.mp hIdAddσ))
  have hraw := isContinuousBundleMap_sub_over f.continuous
    (isContinuousBundleMap_add f.continuous hAσ hψ_comp) hφ.continuous_bundle
  have hstable : IsContinuousBundleMap F E id (pushforwardStableVal P ψ hφ σ.val) := by
    rw [isContinuousBundleMap_iff]
    have htr_cont : Continuous (fun p : TotalSpace F E ↦
        TotalSpace.mk' F p.proj (bundleFiberTransport E (f.apply_symm_apply p.proj)
          (A (f.symm p.proj) (σ.val (f.symm p.proj) (perturbedFiberInv hφ p.proj p.2)) +
            ψ (f.symm p.proj) (perturbedFiberInv hφ p.proj p.2 +
              σ.val (f.symm p.proj) (perturbedFiberInv hφ p.proj p.2)) -
            φ (f.symm p.proj) (perturbedFiberInv hφ p.proj p.2)))) :=
      ((isContinuousBundleMap_iff.mp hraw).comp hinv_cont).congr fun p ↦
        (totalSpace_mk_bundleFiberTransport (F := F) E (f.apply_symm_apply p.proj) _).symm
    exact (isContinuousBundleMap_iff.mp hP_cont).comp htr_cont
  have hcomb_u := isContinuousBundleMap_sub_over f.continuous
    (isContinuousBundleMap_add f.continuous hφ.continuous_bundle
      (isContinuousBundleMap_comp_id σ.continuous_bundle
        (isContinuousBundleMap_add f.continuous hA hφ.continuous_bundle))) hψ_comp
  have hunstable : IsContinuousBundleMap F E id (pushforwardUnstableVal A P φ ψ σ.val) :=
    isContinuousBundleMap_symm_comp hA
      (isContinuousBundleMap_comp_id (isContinuousBundleMap_sub_over continuous_id hid hP_cont)
        hcomb_u)
  exact isContinuousBundleMap_add continuous_id hstable hunstable

omit [CompactSpace X] [FiniteDimensional ℝ F] [IsContinuousRiemannianBundle F E] in
private lemma isFiberBounded_pushforwardVal (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hnrm : IsContinuousBundleNorm F E nrm) (hadapt : IsAdaptedBundleNorm f A P nrm τ)
    (hmax : IsMaxSplittingNorm P nrm) (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (σ : BoundedBundleSection F E nrm) :
    IsFiberBounded E nrm (pushforwardVal P ψ hφ σ.val) := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hτ0 : 0 < τ := (isAdaptedBundleNorm_iff.mp hadapt).1
  let B_φ := bundlePerturbationBound F E f nrm φ
  let B_ψ := bundlePerturbationBound F E f nrm ψ
  refine ⟨2 * τ * ‖σ‖ + (1 + τ) * (B_φ + B_ψ), fun x v ↦ ?_⟩
  let z := f.symm x
  let u := perturbedFiberInv hφ x v
  have hstab : nrm x (pushforwardStableVal P ψ hφ σ.val x v) ≤ τ * ‖σ‖ + B_ψ + B_φ := by
    rw [pushforwardStableVal_apply, ← bundleFiberTransport_commute_clm P (f.apply_symm_apply x),
      bundleNorm_bundleFiberTransport nrm, map_sub, map_add]
    have hPA : P (f z) (A z (σ.val z u)) = A z (P z (σ.val z u)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        (DFunLike.congr_fun (hcomm z) (σ.val z u)).symm
    rw [hPA]
    have h1 : nrm (f z) (A z (P z (σ.val z u))) ≤ τ * ‖σ‖ :=
      ((isAdaptedBundleNorm_iff.mp hadapt).2.2.1 z _ ⟨_, rfl⟩).trans
        (mul_le_mul_of_nonneg_left ((hmax.proj_le z _).trans (σ.apply_le_norm z u)) hτ0.le)
    exact (hnrm_ax.sub_le (f z) _ _).trans
      (add_le_add ((hnrm_ax.add_le (f z) _ _).trans
        (add_le_add h1 ((hmax.proj_le (f z) _).trans (hψ.apply_le_bound z _))))
        ((hmax.proj_le (f z) _).trans (hφ.apply_le_bound z u)))
  have hunstab : nrm x (pushforwardUnstableVal A P φ ψ σ.val x v) ≤ τ * (B_φ + ‖σ‖ + B_ψ) := by
    rw [pushforwardUnstableVal_apply]
    let w_raw := φ x v + σ.val (f x) (A x v + φ x v) - ψ x (v + σ.val x v)
    have hPP : P (f x) (P (f x) w_raw) = P (f x) w_raw :=
      DFunLike.congr_fun (hP_idem (f x)).eq w_raw
    have hker : w_raw - P (f x) w_raw ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    refine (adaptedNorm_symm_le hadapt hker).trans (mul_le_mul_of_nonneg_left ?_ hτ0.le)
    exact (hmax.sub_proj_le (f x) w_raw).trans ((hnrm_ax.sub_le (f x) _ _).trans
      (add_le_add ((hnrm_ax.add_le (f x) _ _).trans
        (add_le_add (hφ.apply_le_bound x v) (σ.apply_le_norm (f x) _)))
        (hψ.apply_le_bound x _)))
  rw [pushforwardVal_apply]
  linarith [hnrm_ax.add_le x (pushforwardStableVal P ψ hφ σ.val x v)
    (pushforwardUnstableVal A P φ ψ σ.val x v)]

/-- Pushforward operator `𝒯 : BoundedBundleSection F E nrm → BoundedBundleSection F E nrm`
defined by Eq. `(3.14)` in `arXiv:2607.26603`. -/
noncomputable def pushforwardOp (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (σ : BoundedBundleSection F E nrm) : BoundedBundleSection F E nrm where
  val := pushforwardVal P ψ hφ σ.val
  continuous_bundle := isContinuousBundleMap_pushforwardVal hA hP_cont hnrm hequiv hbounds hφ hψ σ
  bounded := isFiberBounded_pushforwardVal hP_idem hcomm hnrm hadapt hmax hφ hψ σ

@[simp, grind =]
lemma pushforwardOp_val (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (σ : BoundedBundleSection F E nrm) :
    (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ σ).val =
      pushforwardVal P ψ hφ σ.val := by rfl

/-- Contraction distance bound `dist (𝒯 σ₁) (𝒯 σ₂) ≤ (τ + δ) * dist σ₁ σ₂`. -/
theorem dist_pushforwardOp_le [Fact (IsContinuousBundleNorm F E nrm)]
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (σ₁ σ₂ : BoundedBundleSection F E nrm) :
    dist (pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ σ₁)
      (pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ σ₂) ≤
      (τ + δ) * dist σ₁ σ₂ := by
  have hnrm_ax : IsBundleNorm nrm :=
    (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
  have hτ0 : 0 < τ := (isAdaptedBundleNorm_iff.mp hadapt).1
  have hτ1 : τ < 1 := (isAdaptedBundleNorm_iff.mp hadapt).2.1
  have hδ0 : 0 ≤ δ := hφ.nonneg
  refine (BoundedBundleSection.dist_le_iff
    (mul_nonneg (add_nonneg hτ0.le hδ0) dist_nonneg)).mpr fun x v ↦ ?_
  rw [pushforwardOp_val, pushforwardOp_val, isMaxSplittingNorm_iff.mp hmax x, map_sub,
    proj_pushforwardVal hP_idem hcomm, proj_pushforwardVal hP_idem hcomm]
  rw [show (pushforwardVal P ψ hφ σ₁.val x v - pushforwardVal P ψ hφ σ₂.val x v) -
      (pushforwardStableVal P ψ hφ σ₁.val x v - pushforwardStableVal P ψ hφ σ₂.val x v) =
      pushforwardUnstableVal A P φ ψ σ₁.val x v - pushforwardUnstableVal A P φ ψ σ₂.val x v by
    rw [pushforwardVal_apply, pushforwardVal_apply]; abel]
  refine max_le ?_ ?_
  · let z := f.symm x
    let u := perturbedFiberInv hφ x v
    rw [pushforwardStableVal_apply, pushforwardStableVal_apply, ← map_sub,
      ← map_sub (bundleFiberTransport E (f.apply_symm_apply x)),
      ← bundleFiberTransport_commute_clm P (f.apply_symm_apply x),
      bundleNorm_bundleFiberTransport nrm]
    rw [show (A z (σ₁.val z u) + ψ z (u + σ₁.val z u) - φ z u) -
        (A z (σ₂.val z u) + ψ z (u + σ₂.val z u) - φ z u) =
        A z (σ₁.val z u - σ₂.val z u) + (ψ z (u + σ₁.val z u) - ψ z (u + σ₂.val z u)) by
      rw [map_sub]; abel, map_add]
    have hPA : P (f z) (A z (σ₁.val z u - σ₂.val z u)) = A z (P z (σ₁.val z u - σ₂.val z u)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        (DFunLike.congr_fun (hcomm z) (σ₁.val z u - σ₂.val z u)).symm
    rw [hPA]
    have h1 : nrm (f z) (A z (P z (σ₁.val z u - σ₂.val z u))) ≤ τ * dist σ₁ σ₂ :=
      ((isAdaptedBundleNorm_iff.mp hadapt).2.2.1 z _ ⟨_, rfl⟩).trans
        (mul_le_mul_of_nonneg_left
          ((hmax.proj_le z _).trans (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ z u)) hτ0.le)
    have h2 : nrm (f z) (P (f z) (ψ z (u + σ₁.val z u) - ψ z (u + σ₂.val z u))) ≤
        δ * dist σ₁ σ₂ := by
      refine (hmax.proj_le (f z) _).trans ((hψ.lipschitz z _ _).trans ?_)
      rw [show (u + σ₁.val z u) - (u + σ₂.val z u) = σ₁.val z u - σ₂.val z u by abel]
      exact mul_le_mul_of_nonneg_left (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ z u) hδ0
    linarith [hnrm_ax.add_le (f z) (A z (P z (σ₁.val z u - σ₂.val z u)))
      (P (f z) (ψ z (u + σ₁.val z u) - ψ z (u + σ₂.val z u)))]
  · let w₁ := φ x v + σ₁.val (f x) (A x v + φ x v) - ψ x (v + σ₁.val x v)
    let w₂ := φ x v + σ₂.val (f x) (A x v + φ x v) - ψ x (v + σ₂.val x v)
    let diff_u := (σ₁.val (f x) (A x v + φ x v) - σ₂.val (f x) (A x v + φ x v)) -
      (ψ x (v + σ₁.val x v) - ψ x (v + σ₂.val x v))
    have hw_sub : w₁ - w₂ = diff_u := by dsimp only [w₁, w₂, diff_u]; abel
    change nrm x ((A x).symm (w₁ - P (f x) w₁) - (A x).symm (w₂ - P (f x) w₂)) ≤
      (τ + δ) * dist σ₁ σ₂
    rw [← map_sub, sub_sub_sub_comm, ← map_sub (P (f x)), hw_sub]
    have hPP : P (f x) (P (f x) diff_u) = P (f x) diff_u :=
      DFunLike.congr_fun (hP_idem (f x)).eq diff_u
    have hker : diff_u - P (f x) diff_u ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    have h3 : nrm (f x) (diff_u - P (f x) diff_u) ≤ dist σ₁ σ₂ + δ * dist σ₁ σ₂ := by
      refine (hmax.sub_proj_le (f x) diff_u).trans ((hnrm_ax.sub_le (f x) _ _).trans
        (add_le_add (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ (f x) _) ?_))
      refine (hψ.lipschitz x _ _).trans ?_
      rw [show (v + σ₁.val x v) - (v + σ₂.val x v) = σ₁.val x v - σ₂.val x v by abel]
      exact mul_le_mul_of_nonneg_left (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x v) hδ0
    have h4 := (adaptedNorm_symm_le hadapt hker).trans (mul_le_mul_of_nonneg_left h3 hτ0.le)
    have hτδ : τ * (δ * dist σ₁ σ₂) ≤ 1 * (δ * dist σ₁ σ₂) :=
      mul_le_mul_of_nonneg_right hτ1.le (mul_nonneg hδ0 dist_nonneg)
    linarith

/-- `pushforwardOp` is a strict contraction on `BoundedBundleSection F E nrm` with factor
`τ + δ < 1`. -/
theorem contractingWith_pushforwardOp [Fact (IsContinuousBundleNorm F E nrm)]
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    ContractingWith
      (NNReal.mk (τ + δ) (add_nonneg (isAdaptedBundleNorm_iff.mp hadapt).1.le hφ.nonneg))
      (pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ) :=
  ⟨Subtype.mk_lt_mk.mpr (by linarith [hφ.lt_one_sub]),
    LipschitzWith.of_dist_le_mul (dist_pushforwardOp_le hA hP_idem hcomm hP_cont hequiv hadapt
      hmax hbounds hφ hψ)⟩

/-- Unique Banach fixed point of `pushforwardOp` in `BoundedBundleSection F E nrm`. -/
noncomputable def pushforwardFixedPoint (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) : BoundedBundleSection F E nrm :=
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  ContractingWith.fixedPoint
    (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
    (contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds hφ hψ)

lemma pushforwardFixedPoint_def [Fact (IsContinuousBundleNorm F E nrm)]
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    pushforwardFixedPoint hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ =
      ContractingWith.fixedPoint
        (pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ)
        (contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
          hφ hψ) := by rfl

@[simp, grind =]
theorem pushforwardOp_pushforwardFixedPoint (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
      (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ) =
      pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ :=
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  ContractingWith.fixedPoint_isFixedPt
    (contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds hφ hψ)

/-- Fixed points of `pushforwardOp` in `BoundedBundleSection F E nrm` coincide with fiberwise
semiconjugacies `Id + σ` between `A + φ` and `A + ψ` covering `f`. -/
theorem isFixedPt_pushforwardOp_iff_isConjugacyOverId
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (σ : BoundedBundleSection F E nrm) :
    IsFixedPt (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ) σ ↔
      IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
        (fun x v ↦ v + σ.val x v) := by
  rw [Function.IsFixedPt, BoundedBundleSection.ext_iff, funext_iff, isConjugacyOverId_iff]
  simp_rw [funext_iff, pushforwardOp_val]
  constructor
  · intro hfix x v
    have hstab : P (f x) (σ.val (f x) (A x v + φ x v)) =
        P (f x) (A x (σ.val x v) + ψ x (v + σ.val x v) - φ x v) := by
      have h1 := congrArg (P (f x)) (hfix (f x) (A x v + φ x v))
      rw [proj_pushforwardVal hP_idem hcomm, pushforwardStableVal_apply_add] at h1
      exact h1.symm
    let w_rhs := φ x v + σ.val (f x) (A x v + φ x v) - ψ x (v + σ.val x v)
    have hunstab : w_rhs - P (f x) w_rhs = A x (σ.val x v) - P (f x) (A x (σ.val x v)) := by
      have h2 : σ.val x v - P x (σ.val x v) = pushforwardUnstableVal A P φ ψ σ.val x v := by
        have hsub := sub_proj_pushforwardVal hP_idem hcomm ψ hφ σ.val x v
        rwa [hfix x v] at hsub
      have hA2 := congrArg (A x) h2
      rw [pushforwardUnstableVal_apply, (A x).apply_symm_apply, map_sub] at hA2
      have hPA : A x (P x (σ.val x v)) = P (f x) (A x (σ.val x v)) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
          DFunLike.congr_fun (hcomm x) (σ.val x v)
      rw [hPA] at hA2; exact hA2.symm
    have hPw : P (f x) w_rhs = P (f x) (A x (σ.val x v)) := by
      dsimp only [w_rhs]; rw [map_sub, map_add, hstab, map_sub, map_add]; abel
    have hw_eq : w_rhs = A x (σ.val x v) := sub_left_inj.mp (by rwa [hPw] at hunstab)
    dsimp only [w_rhs] at hw_eq; rw [map_add]
    calc
      (A x v + φ x v) + σ.val (f x) (A x v + φ x v)
        = A x v + (φ x v + σ.val (f x) (A x v + φ x v) - ψ x (v + σ.val x v)) +
            ψ x (v + σ.val x v) := by abel
      _ = (A x v + A x (σ.val x v)) + ψ x (v + σ.val x v) := by rw [hw_eq]
  · intro hconj x v
    have hdiff : ∀ (z : X) (w : E z),
        σ.val (f z) (A z w + φ z w) = A z (σ.val z w) + ψ z (w + σ.val z w) - φ z w := by
      intro z w; have hc := hconj z w; rw [map_add] at hc
      calc
        σ.val (f z) (A z w + φ z w)
          = ((A z w + φ z w) + σ.val (f z) (A z w + φ z w)) - A z w - φ z w := by abel
        _ = ((A z w + A z (σ.val z w)) + ψ z (w + σ.val z w)) - A z w - φ z w := by rw [hc]
        _ = A z (σ.val z w) + ψ z (w + σ.val z w) - φ z w := by abel
    have hstab : pushforwardStableVal P ψ hφ σ.val x v = P x (σ.val x v) := by
      rw [pushforwardStableVal_apply]
      exact stable_eq_of_conj_aux P ψ σ.val (f.apply_symm_apply x)
        (hφ.apply_fiberHomeo_symm (f.symm x) _)
        (congrArg (P (f (f.symm x))) (hdiff (f.symm x) _))
    have hunstab : pushforwardUnstableVal A P φ ψ σ.val x v = σ.val x v - P x (σ.val x v) := by
      rw [pushforwardUnstableVal_apply, hdiff x v,
        show φ x v + (A x (σ.val x v) + ψ x (v + σ.val x v) - φ x v) - ψ x (v + σ.val x v) =
          A x (σ.val x v) by abel]
      have hPA : P (f x) (A x (σ.val x v)) = A x (P x (σ.val x v)) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
          (DFunLike.congr_fun (hcomm x) (σ.val x v)).symm
      rw [hPA, ← map_sub, (A x).symm_apply_apply]
    rw [pushforwardVal_apply, hstab, hunstab, add_sub_cancel]

/-- The Banach fixed point `pushforwardFixedPoint` yields a fiberwise semiconjugacy
`v ↦ v + pushforwardFixedPoint.val x v` from `A + φ` to `A + ψ` covering `f`. -/
theorem isConjugacyOverId_pushforwardFixedPoint
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
      (fun x v ↦ v + (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
        hbounds hφ hψ).val x v) :=
  (isFixedPt_pushforwardOp_iff_isConjugacyOverId hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
    hbounds hφ hψ _).mp
    (pushforwardOp_pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ)

/-- Uniqueness of bounded continuous semiconjugacies: any `σ : BoundedBundleSection F E nrm`
such that `v ↦ v + σ.val x v` satisfies `IsConjugacyOverId` equals `pushforwardFixedPoint`. -/
theorem eq_pushforwardFixedPoint_of_isConjugacyOverId
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    {σ : BoundedBundleSection F E nrm}
    (hconj : IsConjugacyOverId f (fun x v ↦ A x v + φ x v) (fun x v ↦ A x v + ψ x v)
      (fun x v ↦ v + σ.val x v)) :
    σ = pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  exact ContractingWith.fixedPoint_unique
    (contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds hφ hψ)
    ((isFixedPt_pushforwardOp_iff_isConjugacyOverId hA hP_idem hcomm hP_cont hnrm hequiv hadapt
      hmax hbounds hφ hψ σ).mpr hconj)

/-- If `∀ x, φ x 0 = 0` and `∀ x, ψ x 0 = 0`, then `pushforwardOp` maps the subspace of sections
vanishing along the zero section into itself. -/
theorem mapsTo_pushforwardOp_zeroSection (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (hφ0 : ∀ x : X, φ x 0 = 0) (hψ0 : ∀ x : X, ψ x 0 = 0) :
    MapsTo (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
      {σ : BoundedBundleSection F E nrm | ∀ x : X, σ.val x 0 = 0}
      {σ : BoundedBundleSection F E nrm | ∀ x : X, σ.val x 0 = 0} := by
  intro σ hσ x
  rw [pushforwardOp_val, pushforwardVal_apply]
  have hu0 : perturbedFiberInv hφ x 0 = 0 := by
    rw [perturbedFiberInv_apply, map_zero, hφ.fiberHomeo_symm_zero (hφ0 (f.symm x))]
  have hstab0 : pushforwardStableVal P ψ hφ σ.val x 0 = 0 := by
    rw [pushforwardStableVal_apply, hu0, hσ (f.symm x), add_zero, hψ0 (f.symm x), hφ0 (f.symm x),
      map_zero, add_zero, sub_self, map_zero, map_zero]
  have hw0 : φ x 0 + σ.val (f x) (A x 0 + φ x 0) - ψ x (0 + σ.val x 0) = 0 := by
    rw [hφ0 x, map_zero, add_zero, hσ (f x), add_zero, hσ x, add_zero, hψ0 x, sub_self]
  have hunstab0 : pushforwardUnstableVal A P φ ψ σ.val x 0 = 0 := by
    rw [pushforwardUnstableVal_apply, hw0, map_zero, sub_self, map_zero]
  rw [hstab0, hunstab0, add_zero]

/-- If `∀ x, φ x 0 = 0` and `∀ x, ψ x 0 = 0`, then `pushforwardFixedPoint` vanishes on the zero
section `0 : E x` for every `x : X`. -/
theorem pushforwardFixedPoint_zero (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
    (hnrm : IsContinuousBundleNorm F E nrm)
    (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (hφ0 : ∀ x : X, φ x 0 = 0) (hψ0 : ∀ x : X, ψ x 0 = 0) (x : X) :
    (pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ).val x 0 = 0 := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  let T := pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  let S : Set (BoundedBundleSection F E nrm) :=
    {σ : BoundedBundleSection F E nrm | ∀ y : X, σ.val y 0 = 0}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ y : X, {σ : BoundedBundleSection F E nrm | nrm y (σ.val y 0) ≤ 0} := by
      ext σ; simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun y ↦ ⟨fun hy ↦ by rw [hy, hnrm_ax.zero],
        fun hy ↦ hnrm_ax.eq_zero_of_map_eq_zero (le_antisymm hy (hnrm_ax.nonneg y _))⟩
    rw [hS_eq]; refine isClosed_iInter fun y ↦ ?_
    have hlip : LipschitzWith 1 (fun σ : BoundedBundleSection F E nrm ↦ nrm y (σ.val y 0)) :=
      LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact (hnrm_ax.abs_sub_le y _ _).trans (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ y 0)
    exact isClosed_le hlip.continuous continuous_const
  have hmaps := mapsTo_pushforwardOp_zeroSection hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
    hbounds hφ hψ hφ0 hψ0
  have hiter : ∀ n : ℕ, (T^[n]) 0 ∈ S := fun n ↦ by
    induction n with
    | zero => intro y; exact BoundedBundleSection.zero_val y 0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  exact (hS_closed.mem_of_tendsto
    ((contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
      hφ hψ).tendsto_iterate_fixedPoint 0)
    (Filter.Eventually.of_forall hiter)) x

end ContractionAndConjugacy

end PushforwardOperator

end Papers.arxiv_2607_26603
