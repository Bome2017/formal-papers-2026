module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarik Anowar, Ripan Saha, Sayan Thokdar,
   "Nilpotency and Engel-Type Theorems for Lie Affgebras", arXiv:2608.15190,
   https://arxiv.org/abs/2608.15190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiheap.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2608_15190.Defs

import Mathlib.Tactic.Abel

/-!
# Quotient Lie Affgebras via Subsemiheap Quotients

Formalization of Subsection 4.1 of T. Anowar, R. Saha, and S. Thokdar, *Affine Nilpotency and
Engel's Theorem for Lie Affgebras* (`arXiv:2608.15190`):
- Sub-heap congruence characterization `subspaceToSubsemiheap_rel_iff_vsub_mem` for an affine
  subspace `B : AffineSubspace K P` under `Heap.AffineModule.ofAffineSpace`.
- Quotient affine space `IdeafQuotient K B hB` built directly on `Subsemiheap.Quotient` and
  `V ⧸ B.direction`.
- Quotient Lie affgebra `quotientAffgebra`, projection homomorphism `quotMkHom`, and universal
  property `quotLiftHom` for nonempty ideafs.

## Main declarations

- `subspaceToSubsemiheap`, `subspaceToSubsemiheap_rel_iff_vsub_mem`: subsemiheap wrapper and
  Brzeziński congruence relation on cosets.
- `IdeafQuotient`, `quotEquivSubsemiheapQuotient`, `quotMk`, `quotAffineMap`: quotient affine
  space structure (`AddTorsor (V ⧸ B.direction)`).
- `quotientAffgebra`, `quotMkHom`, `quotLiftHom`: quotient Lie affgebra and universal property.

## Source correspondence

`Affine_version_of_Engel_theorem_14-08-26.tex`, Subsection 4.1
(Def. 4.3, Prop. 4.4, Remark 4.1, Example 4.5, and quotient affgebra construction):
- `subspaceToSubsemiheap`, `subspaceToSubsemiheap_rel_iff_vsub_mem`: sub-heap relation `~_b`.
- `IdeafQuotient`, `IdeafQuotient.instAddTorsor`, `quotAffineMap`: quotient affine space `a / b`.
- `quotientAffgebra`, `quotMkHom`, `quotLiftHom`: quotient Lie affgebra structure on `a / b`.

## Formalization Notes

None in the general quotient construction (see `README.md#formalization-notes` for the
notation typo in the Remark at line 529 where `b ∈ a` stands in place of `b ∈ b`, handled directly
by `Subsemiheap.rel_iff_exists_br_eq`).
-/

public section

namespace Papers.arxiv_2608_15190

open LieAlgebra
open scoped Affine

section Quotient

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]

/-- Every `AffineSubspace K P` is a `Subsemiheap P` with respect to
`Heap.AffineModule.ofAffineSpace` (`⁅a, b, c⁆ = (a -ᵥ b) +ᵥ c`). -/
@[expose] def subspaceToSubsemiheap (B : AffineSubspace K P) :
    @Subsemiheap P (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar :=
  @Subsemiheap.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar (B : Set P)
    fun {a b c} ha hb hc ↦ by
      have hbr : @Ternar.br P (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar a b c =
          (a -ᵥ b) +ᵥ c :=
        Heap.AffineModule.ofAffineSpace_br K P a b c
      rw [hbr]
      have hmem := B.smul_vsub_vadd_mem (1 : K) ha hb hc
      simpa only [one_smul] using SetLike.mem_coe.mpr hmem

@[simp, grind =] theorem mem_subspaceToSubsemiheap_iff {B : AffineSubspace K P} {x : P} :
    x ∈ subspaceToSubsemiheap K B ↔ x ∈ B := Iff.rfl

/-- Characterization of the Brzeziński sub-heap relation on `subspaceToSubsemiheap K B` in terms
of `B.direction`: `B.rel a₁ a₂ ↔ a₁ -ᵥ a₂ ∈ B.direction`. -/
theorem subspaceToSubsemiheap_rel_iff_vsub_mem {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    {a₁ a₂ : P} :
    @Subsemiheap.rel P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) a₁ a₂ ↔ a₁ -ᵥ a₂ ∈ B.direction := by
  let _ : Heap P := (Heap.AffineModule.ofAffineSpace K P).toHeap
  rw [Subsemiheap.rel_def]
  have ⟨b₀, hb₀⟩ := hB
  constructor
  · rintro ⟨b, hb, hbr⟩
    rw [Heap.AffineModule.ofAffineSpace_br] at hbr
    exact (B.vadd_mem_iff_mem_direction (a₁ -ᵥ a₂) hb).mp hbr
  · intro hdir
    refine ⟨b₀, hb₀, ?_⟩
    rw [Heap.AffineModule.ofAffineSpace_br]
    exact (B.vadd_mem_iff_mem_direction (a₁ -ᵥ a₂) hb₀).mpr hdir

private theorem subspaceToSubsemiheap_isNormal (B : AffineSubspace K P) :
    @Subsemiheap.IsNormal P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) :=
  @Subsemiheap.instIsNormalOfIsAbelian P (Heap.AffineModule.ofAffineSpace K P).toHeap
    (Heap.AffineModule.ofAffineSpace K P).toIsAbelian (subspaceToSubsemiheap K B)

private theorem lift_mk_subspace {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (T : Type*) (instT : Ternar T)
    (f : @TernarHom P T (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar instT)
    (hf : ∀ ⦃a₁ a₂ : P⦄, @Subsemiheap.rel P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) a₁ a₂ → f a₁ = f a₂)
    (a : P) :
    @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap T instT
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B) f hf
      (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB a) = f a := by
  let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
  let _ := subspaceToSubsemiheap_isNormal K B
  exact @Subsemiheap.Quotient.lift_mk P _ T instT (subspaceToSubsemiheap K B) hB _ f hf a

private theorem mk_br_subspace {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (a₁ a₂ a₃ : P) :
    @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB ((a₁ -ᵥ a₂) +ᵥ a₃) =
      @Ternar.br _ (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₁)
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₂)
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₃) := by
  let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
  let _ := subspaceToSubsemiheap_isNormal K B
  rw [← Heap.AffineModule.ofAffineSpace_br K P a₁ a₂ a₃]
  exact @Subsemiheap.Quotient.mk_br P _ (subspaceToSubsemiheap K B) hB _ a₁ a₂ a₃

/-- Quotient of an affine space `P` by a nonempty affine subspace `B`, wrapped around
`Subsemiheap.Quotient` (`PaperLib.Algebra.Semiheap.Quotient`). -/
structure IdeafQuotient (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) where
  /-- Wraps an element of the canonical subsemiheap quotient. -/
  mk' ::
  /-- Underlying element of `Subsemiheap.Quotient`. -/
  raw : @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
    (subspaceToSubsemiheap K B) hB

/-- Equivalence between `IdeafQuotient K B hB` and `Subsemiheap.Quotient`. -/
def quotEquivSubsemiheapQuotient (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    IdeafQuotient K B hB ≃
      @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB where
  toFun := IdeafQuotient.raw
  invFun := IdeafQuotient.mk'
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical quotient projection `P → IdeafQuotient K B hB`. -/
def quotMk (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) (a : P) :
    IdeafQuotient K B hB :=
  ⟨@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
    (subspaceToSubsemiheap K B) hB a⟩

/-- Surjectivity of `quotMk`. -/
theorem quotMk_surjective (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    Function.Surjective (quotMk K B hB) := by
  rintro ⟨q⟩
  obtain ⟨a, rfl⟩ := @Subsemiheap.Quotient.mk_surjective P
    (Heap.AffineModule.ofAffineSpace K P).toHeap (subspaceToSubsemiheap K B) hB q
  exact ⟨a, rfl⟩

/-- Induction principle on `IdeafQuotient K B hB`. -/
theorem quotInductionOn {B : AffineSubspace K P} {hB : (B : Set P).Nonempty}
    {motive : IdeafQuotient K B hB → Prop} (q : IdeafQuotient K B hB)
    (h : ∀ a : P, motive (quotMk K B hB a)) : motive q := by
  obtain ⟨a, rfl⟩ := quotMk_surjective K B hB q
  exact h a

/-- Two-argument induction principle on `IdeafQuotient K B hB`. -/
theorem quotInductionOn₂ {B : AffineSubspace K P} {hB : (B : Set P).Nonempty}
    {motive : IdeafQuotient K B hB → IdeafQuotient K B hB → Prop}
    (q₁ q₂ : IdeafQuotient K B hB)
    (h : ∀ a₁ a₂ : P, motive (quotMk K B hB a₁) (quotMk K B hB a₂)) : motive q₁ q₂ := by
  obtain ⟨a₁, rfl⟩ := quotMk_surjective K B hB q₁
  obtain ⟨a₂, rfl⟩ := quotMk_surjective K B hB q₂
  exact h a₁ a₂

/-- Equivalence criterion for `quotMk`: equal iff related by `subspaceToSubsemiheap K B`. -/
theorem quotMk_eq_iff {B : AffineSubspace K P} {hB : (B : Set P).Nonempty} {a₁ a₂ : P} :
    quotMk K B hB a₁ = quotMk K B hB a₂ ↔
      @Subsemiheap.rel P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) a₁ a₂ := by
  let _ : Heap P := (Heap.AffineModule.ofAffineSpace K P).toHeap
  constructor
  · intro h
    exact (@Subsemiheap.Quotient.mk_eq_mk_iff P _ (subspaceToSubsemiheap K B) hB a₁ a₂).mp
      (congrArg IdeafQuotient.raw h)
  · intro h
    exact congrArg IdeafQuotient.mk'
      ((@Subsemiheap.Quotient.mk_eq_mk_iff P _ (subspaceToSubsemiheap K B) hB a₁ a₂).mpr h)

/-- Equivalence criterion for `quotMk` in terms of `B.direction`: `a₁ -ᵥ a₂ ∈ B.direction`. -/
@[simp, grind =] theorem quotMk_eq_iff_vsub_mem {B : AffineSubspace K P} {hB : (B : Set P).Nonempty}
    {a₁ a₂ : P} :
    quotMk K B hB a₁ = quotMk K B hB a₂ ↔ a₁ -ᵥ a₂ ∈ B.direction :=
  (quotMk_eq_iff K).trans (subspaceToSubsemiheap_rel_iff_vsub_mem K hB)

private theorem rel_vsub_vadd {B : AffineSubspace K P}
    {a₁ a₂ : P} (ha : a₁ -ᵥ a₂ ∈ B.direction) {v₁ v₂ : V} (hv : v₁ - v₂ ∈ B.direction) :
    (v₁ +ᵥ a₁) -ᵥ (v₂ +ᵥ a₂) ∈ B.direction := by
  have heq : (v₁ +ᵥ a₁) -ᵥ (v₂ +ᵥ a₂) = (v₁ - v₂) + (a₁ -ᵥ a₂) := by
    rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]; abel
  rw [heq]
  exact B.direction.add_mem hv ha

private theorem rel_vsub_sub {B : AffineSubspace K P}
    {a₁ a₁' a₂ a₂' : P} (h₁ : a₁ -ᵥ a₁' ∈ B.direction) (h₂ : a₂ -ᵥ a₂' ∈ B.direction) :
    (a₁ -ᵥ a₂) - (a₁' -ᵥ a₂') ∈ B.direction := by
  have heq : (a₁ -ᵥ a₂) - (a₁' -ᵥ a₂') = (a₁ -ᵥ a₁') - (a₂ -ᵥ a₂') := by
    rw [← vsub_sub_vsub_cancel_right a₁ a₂ a₂', ← vsub_sub_vsub_cancel_right a₁ a₁' a₂']; abel
  rw [heq]
  exact B.direction.sub_mem h₁ h₂

private theorem vsub_ternar (p₁ p₂ p₃ q₁ q₂ q₃ : P) :
    ((p₁ -ᵥ p₂) +ᵥ p₃) -ᵥ ((q₁ -ᵥ q₂) +ᵥ q₃) =
      (p₁ -ᵥ q₁) - (p₂ -ᵥ q₂) + (p₃ -ᵥ q₃) := by
  rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub,
    ← vsub_sub_vsub_cancel_right p₁ p₂ q₃, ← vsub_sub_vsub_cancel_right q₁ q₂ q₃,
    ← vsub_sub_vsub_cancel_right p₁ q₁ q₃, ← vsub_sub_vsub_cancel_right p₂ q₂ q₃]
  abel

/-- `IdeafQuotient K B hB` is nonempty. -/
instance IdeafQuotient.instNonempty (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    Nonempty (IdeafQuotient K B hB) :=
  ⟨quotMk K B hB (Classical.arbitrary P)⟩

private def quotVAddHom (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) (v : V) :
    @TernarHom P
      (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar :=
  @TernarHom.mk P
    (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
    (fun a ↦ @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (v +ᵥ a))
    fun a b c ↦ by
      have hv : v +ᵥ ((a -ᵥ b) +ᵥ c) = ((v +ᵥ a) -ᵥ (v +ᵥ b)) +ᵥ (v +ᵥ c) := by
        rw [← vsub_eq_zero_iff_eq]
        simp only [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, vsub_self]
        abel
      rw [Heap.AffineModule.ofAffineSpace_br, hv]
      exact mk_br_subspace K hB (v +ᵥ a) (v +ᵥ b) (v +ᵥ c)

private def quotVAddRaw (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) (v : V) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _
    (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotVAddHom K B hB v) fun a₁ a₂ h ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      apply Subsemiheap.Quotient.sound
      rw [subspaceToSubsemiheap_rel_iff_vsub_mem K hB] at h ⊢
      exact rel_vsub_vadd K h (by simpa only [sub_self] using B.direction.zero_mem)

private theorem quotVAddRaw_mk (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (v : V) (a : P) :
    quotVAddRaw K B hB v
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a) =
      @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (v +ᵥ a) :=
  lift_mk_subspace K hB _ _ (quotVAddHom K B hB v) _ a

/-- Vector addition action of `V ⧸ B.direction` on `IdeafQuotient K B hB`. -/
def IdeafQuotient.vadd (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (w : V ⧸ B.direction) (q : IdeafQuotient K B hB) : IdeafQuotient K B hB :=
  ⟨Quotient.liftOn w (fun v ↦ quotVAddRaw K B hB v q.raw) fun v₁ v₂ hv ↦ by
    let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
    let _ := subspaceToSubsemiheap_isNormal K B
    let _ := (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB).toTernar
    have hv' : v₁ - v₂ ∈ B.direction := (Submodule.Quotient.eq B.direction).mp (Quotient.sound hv)
    obtain ⟨a, ha⟩ := @Subsemiheap.Quotient.mk_surjective P _ (subspaceToSubsemiheap K B) hB q.raw
    rw [← ha]
    change quotVAddRaw K B hB v₁ (Subsemiheap.Quotient.mk (subspaceToSubsemiheap K B) hB a) =
      quotVAddRaw K B hB v₂ (Subsemiheap.Quotient.mk (subspaceToSubsemiheap K B) hB a)
    rw [quotVAddRaw_mk, quotVAddRaw_mk]
    apply Subsemiheap.Quotient.sound
    exact (subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mpr
      (rel_vsub_vadd K (vsub_self a ▸ B.direction.zero_mem) hv')⟩

/-- Vector addition of `V ⧸ B.direction` on `IdeafQuotient K B hB`. -/
instance IdeafQuotient.instVAdd (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    VAdd (V ⧸ B.direction) (IdeafQuotient K B hB) :=
  ⟨IdeafQuotient.vadd K B hB⟩

@[instance_reducible]
private def quotDirTernar (B : AffineSubspace K P) : Ternar (V ⧸ B.direction) where
  br x y z := x - y + z

private def quotVSubRightHom (B : AffineSubspace K P) (a₂ : P) :
    @TernarHom P (V ⧸ B.direction) (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (quotDirTernar K B) :=
  @TernarHom.mk P (V ⧸ B.direction) (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (quotDirTernar K B)
    (fun a₁ ↦ (Submodule.Quotient.mk (a₁ -ᵥ a₂) : V ⧸ B.direction))
    fun a b c ↦ by
      let _ := quotDirTernar K B
      rw [Heap.AffineModule.ofAffineSpace_br]
      change (Submodule.Quotient.mk (((a -ᵥ b) +ᵥ c) -ᵥ a₂) : V ⧸ B.direction) =
        Submodule.Quotient.mk (a -ᵥ a₂) - Submodule.Quotient.mk (b -ᵥ a₂) +
          Submodule.Quotient.mk (c -ᵥ a₂)
      rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
      congr 1
      rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right a b a₂]

private def quotVSubRightLift (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) (a₂ : P) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB → V ⧸ B.direction :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _ (quotDirTernar K B)
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotVSubRightHom K B a₂) fun a₁ a₁' h ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      have h' : a₁ -ᵥ a₁' ∈ B.direction := (subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h
      exact (Submodule.Quotient.eq B.direction).mpr
        (rel_vsub_sub K h' (vsub_self a₂ ▸ B.direction.zero_mem))

private theorem quotVSubRightLift_mk (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (a₂ a₁ : P) :
    quotVSubRightLift K B hB a₂
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₁) =
      (Submodule.Quotient.mk (a₁ -ᵥ a₂) : V ⧸ B.direction) :=
  lift_mk_subspace K hB _ (quotDirTernar K B) (quotVSubRightHom K B a₂) _ a₁

private def quotVSubHom (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    @TernarHom P
      (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB → V ⧸ B.direction)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (@Pi.instTernar _ _ (fun _ ↦ quotDirTernar K B)) :=
  @TernarHom.mk P
    (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB → V ⧸ B.direction)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (@Pi.instTernar _ _ (fun _ ↦ quotDirTernar K B))
    (quotVSubRightLift K B hB)
    fun x y z ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      let _ := subspaceToSubsemiheap_isNormal K B
      let _ := quotDirTernar K B
      ext q₁
      induction q₁ using Subsemiheap.Quotient.inductionOn with | h a₁ =>
      change quotVSubRightLift K B hB (Ternar.br x y z)
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁) =
        quotVSubRightLift K B hB x
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁) -
        quotVSubRightLift K B hB y
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁) +
        quotVSubRightLift K B hB z
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁)
      rw [Heap.AffineModule.ofAffineSpace_br, quotVSubRightLift_mk, quotVSubRightLift_mk,
        quotVSubRightLift_mk, quotVSubRightLift_mk, ← Submodule.Quotient.mk_sub,
        ← Submodule.Quotient.mk_add]
      congr 1
      rw [vsub_vadd_eq_vsub_sub, ← vsub_sub_vsub_cancel_right a₁ x y,
        ← vsub_sub_vsub_cancel_right a₁ z y]
      abel

private def quotVSubRaw (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB → V ⧸ B.direction :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _
    (@Pi.instTernar _ _ (fun _ ↦ quotDirTernar K B))
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotVSubHom K B hB) fun a₂ a₂' h ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      let _ := subspaceToSubsemiheap_isNormal K B
      have h' : a₂ -ᵥ a₂' ∈ B.direction := (subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h
      ext q₁
      induction q₁ using Subsemiheap.Quotient.inductionOn with | h a₁ =>
      change quotVSubRightLift K B hB a₂
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁) =
        quotVSubRightLift K B hB a₂'
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₁)
      rw [quotVSubRightLift_mk, quotVSubRightLift_mk]
      exact (Submodule.Quotient.eq B.direction).mpr
        (rel_vsub_sub K (vsub_self a₁ ▸ B.direction.zero_mem) h')

private theorem quotVSubRaw_mk (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (a₂ a₁ : P) :
    quotVSubRaw K B hB
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₂)
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₁) =
      (Submodule.Quotient.mk (a₁ -ᵥ a₂) : V ⧸ B.direction) := by
  dsimp only [quotVSubRaw]
  rw [lift_mk_subspace K hB _ (@Pi.instTernar _ _ (fun _ ↦ quotDirTernar K B))]
  exact quotVSubRightLift_mk K B hB a₂ a₁

/-- Vector subtraction operation on `IdeafQuotient K B hB` taking values in `V ⧸ B.direction`. -/
def IdeafQuotient.vsub (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (q₁ q₂ : IdeafQuotient K B hB) : V ⧸ B.direction :=
  quotVSubRaw K B hB q₂.raw q₁.raw

/-- Vector subtraction on `IdeafQuotient K B hB` taking values in `V ⧸ B.direction`. -/
instance IdeafQuotient.instVSub (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    VSub (V ⧸ B.direction) (IdeafQuotient K B hB) :=
  ⟨IdeafQuotient.vsub K B hB⟩

@[simp, grind =] theorem quotMk_vadd (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (v : V) (a : P) :
    (Submodule.Quotient.mk v : V ⧸ B.direction) +ᵥ quotMk K B hB a = quotMk K B hB (v +ᵥ a) := by
  apply congrArg IdeafQuotient.mk'
  exact quotVAddRaw_mk K B hB v a

@[simp, grind =] theorem quotMk_vsub (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (a₁ a₂ : P) :
    quotMk K B hB a₁ -ᵥ quotMk K B hB a₂ =
      (Submodule.Quotient.mk (a₁ -ᵥ a₂) : V ⧸ B.direction) :=
  quotVSubRaw_mk K B hB a₂ a₁

/-- Canonical `AddTorsor (V ⧸ B.direction)` structure on `IdeafQuotient K B hB`. -/
instance IdeafQuotient.instAddTorsor (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    AddTorsor (V ⧸ B.direction) (IdeafQuotient K B hB) where
  zero_vadd q := by
    induction q using quotInductionOn K with
    | h a => change (Submodule.Quotient.mk (0 : V) : V ⧸ B.direction) +ᵥ quotMk K B hB a = _
             rw [quotMk_vadd, zero_vadd]
  add_vadd w₁ w₂ q := by
    induction w₁ using Submodule.Quotient.induction_on with | _ v₁ =>
    induction w₂ using Submodule.Quotient.induction_on with | _ v₂ =>
    induction q using quotInductionOn K with | h a =>
    change Submodule.Quotient.mk (v₁ + v₂) +ᵥ quotMk K B hB a = _
    simp only [quotMk_vadd, add_vadd]
  vsub_vadd' q₁ q₂ := by
    induction q₁, q₂ using quotInductionOn₂ K with | h a₁ a₂ =>
    rw [quotMk_vsub, quotMk_vadd, vsub_vadd]
  vadd_vsub' w q := by
    induction w using Submodule.Quotient.induction_on with | _ v =>
    induction q using quotInductionOn K with | h a =>
    rw [quotMk_vadd, quotMk_vsub, vadd_vsub]

/-- `quotMk` bundled as a surjective `AffineMap`. -/
def quotAffineMap (B : AffineSubspace K P) (hB : (B : Set P).Nonempty) :
    P →ᵃ[K] IdeafQuotient K B hB where
  toFun := quotMk K B hB
  linear := B.direction.mkQ
  map_vadd' a v := (quotMk_vadd K B hB v a).symm

@[simp, grind =] theorem quotAffineMap_apply (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (a : P) : quotAffineMap K B hB a = quotMk K B hB a := by rfl

/-- `quotMk` preserves `lineMap`. -/
@[simp, grind =] theorem quotMk_lineMap (B : AffineSubspace K P) (hB : (B : Set P).Nonempty)
    (α : K) (a b : P) :
    quotMk K B hB (AffineMap.lineMap a b α) =
      AffineMap.lineMap (quotMk K B hB a) (quotMk K B hB b) α :=
  (quotAffineMap K B hB).apply_lineMap a b α

section AffgebraQuotient

variable [Affgebra K P]

private theorem rel_ibracket {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) {a₁ a₁' a₂ a₂' : P}
    (h₁ : a₁ -ᵥ a₁' ∈ B.direction) (h₂ : a₂ -ᵥ a₂' ∈ B.direction) :
    Affgebra.ibracket (K := K) a₁ a₂ -ᵥ Affgebra.ibracket (K := K) a₁' a₂' ∈ B.direction := by
  rcases (isIdeaf_iff_left_right K).mp hi with ⟨hL, hR⟩
  rw [isLeftIdeaf_iff] at hL
  rw [isRightIdeaf_iff] at hR
  have hex₁ : ∃ b₁ ∈ B, ∃ b₂ ∈ B, a₁ = (a₁' -ᵥ b₁) +ᵥ b₂ := by
    obtain ⟨b₁, hb₁⟩ := hB
    refine ⟨b₁, hb₁, (a₁ -ᵥ a₁') +ᵥ b₁, (B.vadd_mem_iff_mem_direction _ hb₁).mpr h₁, ?_⟩
    rw [← add_vadd, add_comm (a₁' -ᵥ b₁), vsub_add_vsub_cancel, vsub_vadd]
  have hex₂ : ∃ b₃ ∈ B, ∃ b₄ ∈ B, a₂ = (a₂' -ᵥ b₃) +ᵥ b₄ := by
    obtain ⟨b₃, hb₃⟩ := hB
    refine ⟨b₃, hb₃, (a₂ -ᵥ a₂') +ᵥ b₃, (B.vadd_mem_iff_mem_direction _ hb₃).mpr h₂, ?_⟩
    rw [← add_vadd, add_comm (a₂' -ᵥ b₃), vsub_add_vsub_cancel, vsub_vadd]
  obtain ⟨b₁, hb₁, b₂, hb₂, ha₁eq⟩ := hex₁
  obtain ⟨b₃, hb₃, b₄, hb₄, ha₂eq⟩ := hex₂
  rw [ha₁eq, ha₂eq]
  have hRight : ∀ (x u v w : P),
      Affgebra.ibracket (K := K) x ((u -ᵥ v) +ᵥ w) =
        (Affgebra.ibracket (K := K) x u -ᵥ Affgebra.ibracket (K := K) x v) +ᵥ
          Affgebra.ibracket (K := K) x w := fun x u v w ↦ by
    rw [← Affgebra.ibracketRight_apply, (Affgebra.ibracketRight (K := K) x).map_vadd,
      AffineMap.linear_apply_vsub, Affgebra.ibracketRight_apply, Affgebra.ibracketRight_apply,
      Affgebra.ibracketRight_apply]
  have hLeft : ∀ (u v w y : P),
      Affgebra.ibracket (K := K) ((u -ᵥ v) +ᵥ w) y =
        (Affgebra.ibracket (K := K) u y -ᵥ Affgebra.ibracket (K := K) v y) +ᵥ
          Affgebra.ibracket (K := K) w y := fun u v w y ↦ by
    rw [← Affgebra.ibracketLeft_apply, (Affgebra.ibracketLeft (K := K) y).map_vadd,
      AffineMap.linear_apply_vsub, Affgebra.ibracketLeft_apply, Affgebra.ibracketLeft_apply,
      Affgebra.ibracketLeft_apply]
  have hd : ∀ {p q r : P}, p ∈ B → q ∈ B → r ∈ B →
      ((p -ᵥ q) +ᵥ r) ∈ B := fun hp hq hr ↦ by
    simpa only [one_smul] using B.smul_vsub_vadd_mem (1 : K) hp hq hr
  have hs₅ := hd (hR a₂' b₁ hb₁) (hR b₃ b₁ hb₁) (hR b₄ b₁ hb₁)
  have hs₆ := hd (hR a₂' b₂ hb₂) (hR b₃ b₂ hb₂) (hR b₄ b₂ hb₂)
  have hb₃' : Affgebra.ibracket (K := K) a₁' b₃ ∈ B := hL a₁' b₃ hb₃
  have hb₄' : Affgebra.ibracket (K := K) a₁' b₄ ∈ B := hL a₁' b₄ hb₄
  set b₇ := ((Affgebra.ibracket (K := K) a₁' b₄ -ᵥ
    ((Affgebra.ibracket (K := K) b₁ a₂' -ᵥ Affgebra.ibracket (K := K) b₁ b₃) +ᵥ
      Affgebra.ibracket (K := K) b₁ b₄)) +ᵥ
    ((Affgebra.ibracket (K := K) b₂ a₂' -ᵥ Affgebra.ibracket (K := K) b₂ b₃) +ᵥ
      Affgebra.ibracket (K := K) b₂ b₄))
  have hcalc : Affgebra.ibracket (K := K) ((a₁' -ᵥ b₁) +ᵥ b₂) ((a₂' -ᵥ b₃) +ᵥ b₄) =
      (Affgebra.ibracket (K := K) a₁' a₂' -ᵥ Affgebra.ibracket (K := K) a₁' b₃) +ᵥ b₇ := by
    rw [hLeft, hRight, hRight, hRight, ← vsub_eq_zero_iff_eq]
    simp only [b₇, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, vsub_self]
    abel
  rw [hcalc, vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]
  exact B.vsub_mem_direction (hd hb₄' hs₅ hs₆) hb₃'

private theorem quotient_mapQ_dir {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₁ : P) {v : V} (hv : v ∈ B.direction) :
    (Affgebra.ibracketRight (K := K) a₁).linear v ∈ B.direction := by
  rcases (isIdeaf_iff_left_right K).mp hi with ⟨hL, _⟩
  rw [isLeftIdeaf_iff] at hL
  obtain ⟨b, hb⟩ := hB
  have hdiff := B.vsub_mem_direction (hL a₁ _ ((B.vadd_mem_iff_mem_direction v hb).mpr hv))
    (hL a₁ b hb)
  rw [← Affgebra.ibracketRight_apply, ← Affgebra.ibracketRight_apply,
    ← AffineMap.linear_apply_vsub, vadd_vsub] at hdiff
  exact hdiff

private theorem quotient_mapQ_left_dir {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₂ : P) {v : V} (hv : v ∈ B.direction) :
    (Affgebra.ibracketLeft (K := K) a₂).linear v ∈ B.direction := by
  rcases (isIdeaf_iff_left_right K).mp hi with ⟨_, hR⟩
  rw [isRightIdeaf_iff] at hR
  obtain ⟨b, hb⟩ := hB
  have hdiff := B.vsub_mem_direction (hR a₂ _ ((B.vadd_mem_iff_mem_direction v hb).mpr hv))
    (hR a₂ b hb)
  rw [← Affgebra.ibracketLeft_apply, ← Affgebra.ibracketLeft_apply,
    ← AffineMap.linear_apply_vsub, vadd_vsub] at hdiff
  exact hdiff

private def quotIbracketRightHom {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (a₁ : P) :
    @TernarHom P
      (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar :=
  @TernarHom.mk P
    (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
    (fun a₂ ↦ @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (Affgebra.ibracket (K := K) a₁ a₂))
    fun a b c ↦ by
      have hmap := (Affgebra.ibracketRight (K := K) a₁).map_vadd c (a -ᵥ b)
      have hlin : (Affgebra.ibracketRight (K := K) a₁).linear (a -ᵥ b) =
          Affgebra.ibracket (K := K) a₁ a -ᵥ Affgebra.ibracket (K := K) a₁ b := by
        rw [← Affgebra.ibracketRight_apply, ← Affgebra.ibracketRight_apply,
          AffineMap.linear_apply_vsub]
      simp only [Affgebra.ibracketRight_apply, hlin] at hmap
      rw [Heap.AffineModule.ofAffineSpace_br, hmap]
      exact mk_br_subspace K hB (Affgebra.ibracket (K := K) a₁ a)
        (Affgebra.ibracket (K := K) a₁ b) (Affgebra.ibracket (K := K) a₁ c)

private def quotIbracketRightLift {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₁ : P) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _
    (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotIbracketRightHom K hB a₁) fun a₂ a₂' h₂ ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      exact Subsemiheap.Quotient.sound
        ((subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mpr
          (rel_ibracket K hB hi (vsub_self a₁ ▸ B.direction.zero_mem)
            ((subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h₂)))

private theorem quotIbracketRightLift_mk {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₁ a₂ : P) :
    quotIbracketRightLift K hB hi a₁
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₂) =
      @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (Affgebra.ibracket (K := K) a₁ a₂) :=
  lift_mk_subspace K hB _ _ (quotIbracketRightHom K hB a₁) _ a₂

private def quotIbracketHom {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @TernarHom P
      (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB →
       @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (@Pi.instTernar _ _ fun _ ↦
        (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar) :=
  @TernarHom.mk P
    (@Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
     @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (@Pi.instTernar _ _ fun _ ↦
      (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar)
    (quotIbracketRightLift K hB hi)
    fun x y z ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      let _ := subspaceToSubsemiheap_isNormal K B
      let _ := (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar
      ext q₂
      induction q₂ using Subsemiheap.Quotient.inductionOn with | h a₂ =>
      change quotIbracketRightLift K hB hi (Ternar.br x y z)
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂) =
        Ternar.br
          (quotIbracketRightLift K hB hi x
            (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂))
          (quotIbracketRightLift K hB hi y
            (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂))
          (quotIbracketRightLift K hB hi z
            (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂))
      rw [Heap.AffineModule.ofAffineSpace_br, quotIbracketRightLift_mk, quotIbracketRightLift_mk,
        quotIbracketRightLift_mk, quotIbracketRightLift_mk]
      have hmap := (Affgebra.ibracketLeft (K := K) a₂).map_vadd z (x -ᵥ y)
      have hlin : (Affgebra.ibracketLeft (K := K) a₂).linear (x -ᵥ y) =
          Affgebra.ibracket (K := K) x a₂ -ᵥ Affgebra.ibracket (K := K) y a₂ := by
        rw [← Affgebra.ibracketLeft_apply, ← Affgebra.ibracketLeft_apply,
          AffineMap.linear_apply_vsub]
      simp only [Affgebra.ibracketLeft_apply, hlin] at hmap
      rw [hmap]
      exact mk_br_subspace K hB (Affgebra.ibracket (K := K) x a₂)
        (Affgebra.ibracket (K := K) y a₂) (Affgebra.ibracket (K := K) z a₂)

private def quotIbracketRaw {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB →
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _
    (@Pi.instTernar _ _ fun _ ↦
      (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar)
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotIbracketHom K hB hi) fun a₁ a₁' h₁ ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      let _ := subspaceToSubsemiheap_isNormal K B
      ext q₂
      induction q₂ using Subsemiheap.Quotient.inductionOn with | h a₂ =>
      change quotIbracketRightLift K hB hi a₁
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂) =
        quotIbracketRightLift K hB hi a₁'
          (@Subsemiheap.Quotient.mk P _ (subspaceToSubsemiheap K B) hB a₂)
      rw [quotIbracketRightLift_mk, quotIbracketRightLift_mk]
      exact Subsemiheap.Quotient.sound
        ((subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mpr
          (rel_ibracket K hB hi ((subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h₁)
            (vsub_self a₂ ▸ B.direction.zero_mem)))

@[instance_reducible]
private def quotEndTernar (B : AffineSubspace K P) :
    Ternar (V ⧸ B.direction →ₗ[K] V ⧸ B.direction) where
  br f g h := f - g + h

private def quotMapQRightHom {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @TernarHom P (V ⧸ B.direction →ₗ[K] V ⧸ B.direction)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar (quotEndTernar K B) :=
  @TernarHom.mk P (V ⧸ B.direction →ₗ[K] V ⧸ B.direction)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar (quotEndTernar K B)
    (fun a₁ ↦ B.direction.mapQ B.direction (Affgebra.ibracketRight (K := K) a₁).linear
      (fun _ hv ↦ quotient_mapQ_dir K hB hi a₁ hv))
    fun a₁ a₂ a₃ ↦ by
      let _ := quotEndTernar K B
      ext v
      change B.direction.mapQ B.direction
          (Affgebra.ibracketRight (K := K)
            (@Ternar.br P (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar a₁ a₂ a₃)).linear
          (fun _ hv ↦ quotient_mapQ_dir K hB hi _ hv) (Submodule.Quotient.mk v) =
        (B.direction.mapQ B.direction (Affgebra.ibracketRight (K := K) a₁).linear
            (fun _ hv ↦ quotient_mapQ_dir K hB hi a₁ hv) -
          B.direction.mapQ B.direction (Affgebra.ibracketRight (K := K) a₂).linear
            (fun _ hv ↦ quotient_mapQ_dir K hB hi a₂ hv) +
          B.direction.mapQ B.direction (Affgebra.ibracketRight (K := K) a₃).linear
            (fun _ hv ↦ quotient_mapQ_dir K hB hi a₃ hv))
          (Submodule.Quotient.mk v)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, Submodule.mapQ_apply]
      rw [Heap.AffineModule.ofAffineSpace_br, ← Submodule.Quotient.mk_sub,
        ← Submodule.Quotient.mk_add]
      congr 1
      let o : P := Classical.arbitrary P
      have hlin : ∀ p : P, (Affgebra.ibracketRight (K := K) p).linear v =
          Affgebra.ibracket (K := K) p (v +ᵥ o) -ᵥ Affgebra.ibracket (K := K) p o := fun p ↦ by
        rw [← Affgebra.ibracketRight_apply, ← Affgebra.ibracketRight_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      have hbr : ∀ x : P, Affgebra.ibracket (K := K) ((a₁ -ᵥ a₂) +ᵥ a₃) x =
          (Affgebra.ibracket (K := K) a₁ x -ᵥ Affgebra.ibracket (K := K) a₂ x) +ᵥ
            Affgebra.ibracket (K := K) a₃ x := fun x ↦ by
        have hm := (Affgebra.ibracketLeft (K := K) x).map_vadd a₃ (a₁ -ᵥ a₂)
        rw [Affgebra.ibracketLeft_apply, AffineMap.linear_apply_vsub,
          Affgebra.ibracketLeft_apply, Affgebra.ibracketLeft_apply,
          Affgebra.ibracketLeft_apply] at hm
        exact hm
      rw [hlin, hlin, hlin, hlin, hbr, hbr, vsub_ternar]

private theorem quotMapQRightHom_apply {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₁ : P) (v : V) :
    quotMapQRightHom K hB hi a₁ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((Affgebra.ibracketRight (K := K) a₁).linear v) := rfl

private def quotMapQRightLift {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB → (V ⧸ B.direction →ₗ[K] V ⧸ B.direction) :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _ (quotEndTernar K B)
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotMapQRightHom K hB hi) fun a₁ a₁' h₁ ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      have ⟨b, _⟩ := hB
      have h₁' := (subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h₁
      ext v
      change (quotMapQRightHom K hB hi a₁) (Submodule.Quotient.mk v) =
        (quotMapQRightHom K hB hi a₁') (Submodule.Quotient.mk v)
      rw [quotMapQRightHom_apply, quotMapQRightHom_apply, Submodule.Quotient.eq]
      have hdiff := rel_ibracket K hB hi h₁' (vsub_self b ▸ B.direction.zero_mem)
      have hrel := rel_ibracket K hB hi h₁' (vsub_self (v +ᵥ b) ▸ B.direction.zero_mem)
      have hsub1 : Affgebra.ibracket (K := K) a₁ (v +ᵥ b) -ᵥ
          Affgebra.ibracket (K := K) a₁ b = (Affgebra.ibracketRight (K := K) a₁).linear v := by
        rw [← Affgebra.ibracketRight_apply, ← Affgebra.ibracketRight_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      have hsub2 : Affgebra.ibracket (K := K) a₁' (v +ᵥ b) -ᵥ
          Affgebra.ibracket (K := K) a₁' b =
          (Affgebra.ibracketRight (K := K) a₁').linear v := by
        rw [← Affgebra.ibracketRight_apply, ← Affgebra.ibracketRight_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      rw [← hsub1, ← hsub2]
      have heq : (Affgebra.ibracket (K := K) a₁ (v +ᵥ b) -ᵥ Affgebra.ibracket (K := K) a₁ b) -
          (Affgebra.ibracket (K := K) a₁' (v +ᵥ b) -ᵥ Affgebra.ibracket (K := K) a₁' b) =
          (Affgebra.ibracket (K := K) a₁ (v +ᵥ b) -ᵥ
            Affgebra.ibracket (K := K) a₁' (v +ᵥ b)) -
          (Affgebra.ibracket (K := K) a₁ b -ᵥ Affgebra.ibracket (K := K) a₁' b) := by
        rw [← vsub_sub_vsub_cancel_right (Affgebra.ibracket (K := K) a₁ (v +ᵥ b))
          (Affgebra.ibracket (K := K) a₁ b) (Affgebra.ibracket (K := K) a₁' b),
          ← vsub_sub_vsub_cancel_right (Affgebra.ibracket (K := K) a₁ (v +ᵥ b))
            (Affgebra.ibracket (K := K) a₁' (v +ᵥ b)) (Affgebra.ibracket (K := K) a₁' b)]
        abel
      rw [heq]
      exact B.direction.sub_mem hrel hdiff

private theorem quotMapQRightLift_mk {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₁ : P) (v : V) :
    quotMapQRightLift K hB hi
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₁)
        (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((Affgebra.ibracketRight (K := K) a₁).linear v) := by
  dsimp only [quotMapQRightLift]
  rw [lift_mk_subspace K hB _ (quotEndTernar K B)]
  rfl

private def quotMapQLeftHom {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @TernarHom P (V ⧸ B.direction →ₗ[K] V ⧸ B.direction)
      (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar (quotEndTernar K B) :=
  @TernarHom.mk P (V ⧸ B.direction →ₗ[K] V ⧸ B.direction)
    (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar (quotEndTernar K B)
    (fun a₂ ↦ B.direction.mapQ B.direction (Affgebra.ibracketLeft (K := K) a₂).linear
      (fun _ hv ↦ quotient_mapQ_left_dir K hB hi a₂ hv))
    fun a₁ a₂ a₃ ↦ by
      let _ := quotEndTernar K B
      ext v
      change B.direction.mapQ B.direction
          (Affgebra.ibracketLeft (K := K)
            (@Ternar.br P (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar a₁ a₂ a₃)).linear
          (fun _ hv ↦ quotient_mapQ_left_dir K hB hi _ hv) (Submodule.Quotient.mk v) =
        (B.direction.mapQ B.direction (Affgebra.ibracketLeft (K := K) a₁).linear
            (fun _ hv ↦ quotient_mapQ_left_dir K hB hi a₁ hv) -
          B.direction.mapQ B.direction (Affgebra.ibracketLeft (K := K) a₂).linear
            (fun _ hv ↦ quotient_mapQ_left_dir K hB hi a₂ hv) +
          B.direction.mapQ B.direction (Affgebra.ibracketLeft (K := K) a₃).linear
            (fun _ hv ↦ quotient_mapQ_left_dir K hB hi a₃ hv))
          (Submodule.Quotient.mk v)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, Submodule.mapQ_apply]
      rw [Heap.AffineModule.ofAffineSpace_br, ← Submodule.Quotient.mk_sub,
        ← Submodule.Quotient.mk_add]
      congr 1
      let o : P := Classical.arbitrary P
      have hlin : ∀ p : P, (Affgebra.ibracketLeft (K := K) p).linear v =
          Affgebra.ibracket (K := K) (v +ᵥ o) p -ᵥ Affgebra.ibracket (K := K) o p := fun p ↦ by
        rw [← Affgebra.ibracketLeft_apply, ← Affgebra.ibracketLeft_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      have hbr : ∀ x : P, Affgebra.ibracket (K := K) x ((a₁ -ᵥ a₂) +ᵥ a₃) =
          (Affgebra.ibracket (K := K) x a₁ -ᵥ Affgebra.ibracket (K := K) x a₂) +ᵥ
            Affgebra.ibracket (K := K) x a₃ := fun x ↦ by
        have hm := (Affgebra.ibracketRight (K := K) x).map_vadd a₃ (a₁ -ᵥ a₂)
        rw [Affgebra.ibracketRight_apply, AffineMap.linear_apply_vsub,
          Affgebra.ibracketRight_apply, Affgebra.ibracketRight_apply,
          Affgebra.ibracketRight_apply] at hm
        exact hm
      rw [hlin, hlin, hlin, hlin, hbr, hbr, vsub_ternar]

private theorem quotMapQLeftHom_apply {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₂ : P) (v : V) :
    quotMapQLeftHom K hB hi a₂ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((Affgebra.ibracketLeft (K := K) a₂).linear v) := rfl

private def quotMapQLeftLift {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) :
    @Subsemiheap.Quotient P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB → (V ⧸ B.direction →ₗ[K] V ⧸ B.direction) :=
  @Subsemiheap.Quotient.lift P (Heap.AffineModule.ofAffineSpace K P).toHeap _ (quotEndTernar K B)
    (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)
    (quotMapQLeftHom K hB hi) fun a₂ a₂' h₂ ↦ by
      let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
      have ⟨b, _⟩ := hB
      have h₂' := (subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h₂
      ext v
      change (quotMapQLeftHom K hB hi a₂) (Submodule.Quotient.mk v) =
        (quotMapQLeftHom K hB hi a₂') (Submodule.Quotient.mk v)
      rw [quotMapQLeftHom_apply, quotMapQLeftHom_apply, Submodule.Quotient.eq]
      have hdiff := rel_ibracket K hB hi (vsub_self b ▸ B.direction.zero_mem) h₂'
      have hrel := rel_ibracket K hB hi (vsub_self (v +ᵥ b) ▸ B.direction.zero_mem) h₂'
      have hsub1 : Affgebra.ibracket (K := K) (v +ᵥ b) a₂ -ᵥ
          Affgebra.ibracket (K := K) b a₂ = (Affgebra.ibracketLeft (K := K) a₂).linear v := by
        rw [← Affgebra.ibracketLeft_apply, ← Affgebra.ibracketLeft_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      have hsub2 : Affgebra.ibracket (K := K) (v +ᵥ b) a₂' -ᵥ
          Affgebra.ibracket (K := K) b a₂' =
          (Affgebra.ibracketLeft (K := K) a₂').linear v := by
        rw [← Affgebra.ibracketLeft_apply, ← Affgebra.ibracketLeft_apply,
          ← AffineMap.linear_apply_vsub, vadd_vsub]
      rw [← hsub1, ← hsub2]
      have heq : (Affgebra.ibracket (K := K) (v +ᵥ b) a₂ -ᵥ Affgebra.ibracket (K := K) b a₂) -
          (Affgebra.ibracket (K := K) (v +ᵥ b) a₂' -ᵥ Affgebra.ibracket (K := K) b a₂') =
          (Affgebra.ibracket (K := K) (v +ᵥ b) a₂ -ᵥ
            Affgebra.ibracket (K := K) (v +ᵥ b) a₂') -
          (Affgebra.ibracket (K := K) b a₂ -ᵥ Affgebra.ibracket (K := K) b a₂') := by
        rw [← vsub_sub_vsub_cancel_right (Affgebra.ibracket (K := K) (v +ᵥ b) a₂)
          (Affgebra.ibracket (K := K) b a₂) (Affgebra.ibracket (K := K) b a₂'),
          ← vsub_sub_vsub_cancel_right (Affgebra.ibracket (K := K) (v +ᵥ b) a₂)
            (Affgebra.ibracket (K := K) (v +ᵥ b) a₂') (Affgebra.ibracket (K := K) b a₂')]
        abel
      rw [heq]
      exact B.direction.sub_mem hrel hdiff

private theorem quotMapQLeftLift_mk {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a₂ : P) (v : V) :
    quotMapQLeftLift K hB hi
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a₂)
        (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((Affgebra.ibracketLeft (K := K) a₂).linear v) := by
  dsimp only [quotMapQLeftLift]
  rw [lift_mk_subspace K hB _ (quotEndTernar K B)]
  rfl

private theorem quotIbracketRaw_mk {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a b : P) :
    quotIbracketRaw K hB hi
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB a)
        (@Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
          (subspaceToSubsemiheap K B) hB b) =
      @Subsemiheap.Quotient.mk P (Heap.AffineModule.ofAffineSpace K P).toHeap
        (subspaceToSubsemiheap K B) hB (Affgebra.ibracket (K := K) a b) := by
  let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
  let _ := subspaceToSubsemiheap_isNormal K B
  dsimp only [quotIbracketRaw]
  rw [lift_mk_subspace K hB _ (@Pi.instTernar _ _ fun _ ↦
    (@Subsemiheap.Quotient.instHeap P (Heap.AffineModule.ofAffineSpace K P).toHeap
      (subspaceToSubsemiheap K B) hB (subspaceToSubsemiheap_isNormal K B)).toTernar)]
  exact quotIbracketRightLift_mk K hB hi a b

private theorem quot_ibracket_antisymm {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (q₁ q₂ : IdeafQuotient K B hB) :
    (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw q₂.raw) -ᵥ
      IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw q₁.raw)) +ᵥ
      IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw q₁.raw) =
      IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw q₂.raw) := by
  obtain ⟨a, rfl⟩ := quotMk_surjective K B hB q₁
  obtain ⟨b, rfl⟩ := quotMk_surjective K B hB q₂
  have hq : ∀ x y : P, IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB x).raw
      (quotMk K B hB y).raw) = quotMk K B hB (Affgebra.ibracket (K := K) x y) := fun x y ↦ by
    dsimp only [quotMk]
    exact congrArg IdeafQuotient.mk' (quotIbracketRaw_mk K hB hi x y)
  rw [hq a b, hq a a, hq b a, hq b b, quotMk_vsub, quotMk_vadd, Affgebra.ibracket_antisymm]

private theorem quot_ibracket_jacobi {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (q₁ q₂ q₃ : IdeafQuotient K B hB) :
    ((((IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw
          (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw q₃.raw)).raw) -ᵥ
        IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw
          (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw q₁.raw)).raw)) +ᵥ
        IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw
          (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₃.raw q₁.raw)).raw)) -ᵥ
        IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw
          (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₂.raw q₂.raw)).raw)) +ᵥ
        IdeafQuotient.mk' (quotIbracketRaw K hB hi q₃.raw
          (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₁.raw q₂.raw)).raw)) =
      IdeafQuotient.mk' (quotIbracketRaw K hB hi q₃.raw
        (IdeafQuotient.mk' (quotIbracketRaw K hB hi q₃.raw q₃.raw)).raw) := by
  obtain ⟨a, rfl⟩ := quotMk_surjective K B hB q₁
  obtain ⟨b, rfl⟩ := quotMk_surjective K B hB q₂
  obtain ⟨c, rfl⟩ := quotMk_surjective K B hB q₃
  have hq : ∀ x y : P, IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB x).raw
      (quotMk K B hB y).raw) = quotMk K B hB (Affgebra.ibracket (K := K) x y) := fun x y ↦ by
    dsimp only [quotMk]
    exact congrArg IdeafQuotient.mk' (quotIbracketRaw_mk K hB hi x y)
  have hq' : ∀ (x : P) (q : IdeafQuotient K B hB) (y : P),
      q = quotMk K B hB y →
      IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB x).raw q.raw) =
        quotMk K B hB (Affgebra.ibracket (K := K) x y) := by
    rintro x _ y rfl; exact hq x y
  rw [hq' a _ _ (hq b c), hq' a _ _ (hq a a), hq' b _ _ (hq c a), hq' b _ _ (hq b b),
    hq' c _ _ (hq a b), hq' c _ _ (hq c c), quotMk_vsub, quotMk_vadd, quotMk_vsub, quotMk_vadd,
    Affgebra.ibracket_jacobi]

/-- Induced Lie affgebra `Affgebra K (IdeafQuotient K B hB)` when `B` is a nonempty ideaf of `P`. -/
@[instance_reducible]
def quotientAffgebra {B : AffineSubspace K P} (hB : (B : Set P).Nonempty) (hi : IsIdeaf K B) :
    Affgebra K (IdeafQuotient K B hB) where
  ibracket q₁ q₂ := ⟨quotIbracketRaw K hB hi q₁.raw q₂.raw⟩
  ibracketRight q₁ :=
    { toFun := fun q₂ ↦ ⟨quotIbracketRaw K hB hi q₁.raw q₂.raw⟩
      linear := quotMapQRightLift K hB hi q₁.raw
      map_vadd' := fun q₂ w ↦ by
        induction q₁ using quotInductionOn K with | h a₁ =>
        induction q₂ using quotInductionOn K with | h a₂ =>
        induction w using Submodule.Quotient.induction_on with | _ v =>
        have hv : ((Submodule.Quotient.mk v : V ⧸ B.direction) +ᵥ quotMk K B hB a₂).raw =
            (quotMk K B hB (v +ᵥ a₂)).raw := by rw [quotMk_vadd]
        change IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB a₁).raw
            ((Submodule.Quotient.mk v : V ⧸ B.direction) +ᵥ quotMk K B hB a₂).raw) =
          quotMapQRightLift K hB hi (quotMk K B hB a₁).raw (Submodule.Quotient.mk v) +ᵥ
            IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB a₁).raw
              (quotMk K B hB a₂).raw)
        rw [hv]
        dsimp only [quotMk]
        rw [quotMapQRightLift_mk, quotIbracketRaw_mk, quotIbracketRaw_mk]
        change quotMk K B hB (Affgebra.ibracket (K := K) a₁ (v +ᵥ a₂)) =
          (Submodule.Quotient.mk ((Affgebra.ibracketRight (K := K) a₁).linear v) :
            V ⧸ B.direction) +ᵥ quotMk K B hB (Affgebra.ibracket (K := K) a₁ a₂)
        rw [quotMk_vadd, ← Affgebra.ibracketRight_apply,
          (Affgebra.ibracketRight (K := K) a₁).map_vadd, Affgebra.ibracketRight_apply] }
  ibracketLeft q₂ :=
    { toFun := fun q₁ ↦ ⟨quotIbracketRaw K hB hi q₁.raw q₂.raw⟩
      linear := quotMapQLeftLift K hB hi q₂.raw
      map_vadd' := fun q₁ w ↦ by
        induction q₁ using quotInductionOn K with | h a₁ =>
        induction q₂ using quotInductionOn K with | h a₂ =>
        induction w using Submodule.Quotient.induction_on with | _ v =>
        have hv : ((Submodule.Quotient.mk v : V ⧸ B.direction) +ᵥ quotMk K B hB a₁).raw =
            (quotMk K B hB (v +ᵥ a₁)).raw := by rw [quotMk_vadd]
        change IdeafQuotient.mk' (quotIbracketRaw K hB hi
            ((Submodule.Quotient.mk v : V ⧸ B.direction) +ᵥ quotMk K B hB a₁).raw
            (quotMk K B hB a₂).raw) =
          quotMapQLeftLift K hB hi (quotMk K B hB a₂).raw (Submodule.Quotient.mk v) +ᵥ
            IdeafQuotient.mk' (quotIbracketRaw K hB hi (quotMk K B hB a₁).raw
              (quotMk K B hB a₂).raw)
        rw [hv]
        dsimp only [quotMk]
        rw [quotMapQLeftLift_mk, quotIbracketRaw_mk, quotIbracketRaw_mk]
        change quotMk K B hB (Affgebra.ibracket (K := K) (v +ᵥ a₁) a₂) =
          (Submodule.Quotient.mk ((Affgebra.ibracketLeft (K := K) a₂).linear v) :
            V ⧸ B.direction) +ᵥ quotMk K B hB (Affgebra.ibracket (K := K) a₁ a₂)
        rw [quotMk_vadd, ← Affgebra.ibracketLeft_apply,
          (Affgebra.ibracketLeft (K := K) a₂).map_vadd, Affgebra.ibracketLeft_apply] }
  ibracketRight_apply _ _ := rfl
  ibracketLeft_apply _ _ := rfl
  ibracket_antisymm q₁ q₂ := quot_ibracket_antisymm K hB hi q₁ q₂
  ibracket_jacobi q₁ q₂ q₃ := quot_ibracket_jacobi K hB hi q₁ q₂ q₃

/-- Evaluation of the bracket on `quotientAffgebra`. -/
@[simp, grind =] theorem quotMk_ibracket {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a b : P) :
    @Affgebra.ibracket K (V ⧸ B.direction) (IdeafQuotient K B hB) _ _ _ _
      (quotientAffgebra K hB hi) (quotMk K B hB a) (quotMk K B hB b) =
      quotMk K B hB (Affgebra.ibracket (K := K) a b) := by
  dsimp only [quotMk]
  exact congrArg IdeafQuotient.mk' (quotIbracketRaw_mk K hB hi a b)

/-- The quotient projection `quotMk` bundled as a `LieAlgebra.Affgebra.Hom`. -/
def quotMkHom {B : AffineSubspace K P} (hB : (B : Set P).Nonempty) (hi : IsIdeaf K B) :
    @Affgebra.Hom K V (V ⧸ B.direction) P (IdeafQuotient K B hB) _ _ _ _ _ _ _
      inferInstance (quotientAffgebra K hB hi) :=
  @Affgebra.Hom.mk K V (V ⧸ B.direction) P (IdeafQuotient K B hB) _ _ _ _ _ _ _
    inferInstance (quotientAffgebra K hB hi) (quotAffineMap K B hB)
    fun a b ↦ (quotMk_ibracket K hB hi a b).symm

@[simp, grind =] theorem quotMkHom_apply {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (a : P) :
    @DFunLike.coe
      (@Affgebra.Hom K V (V ⧸ B.direction) P (IdeafQuotient K B hB) _ _ _ _ _ _ _
        inferInstance (quotientAffgebra K hB hi))
      P (fun _ ↦ IdeafQuotient K B hB)
      (@Affgebra.Hom.instFunLike K V (V ⧸ B.direction) P (IdeafQuotient K B hB) _ _ _ _ _ _ _
        inferInstance (quotientAffgebra K hB hi))
      (quotMkHom K hB hi) a =
      quotMk K B hB a := by rfl

private def quotLiftHomTernar {V' P' : Type*} [AddCommGroup V'] [Module K V'] [AffineSpace V' P']
    (φ : P →ᵃ[K] P') :
    @TernarHom P P' (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
      (Heap.AffineModule.ofAffineSpace K P').toHeap.toTernar :=
  @TernarHom.mk P P' (Heap.AffineModule.ofAffineSpace K P).toHeap.toTernar
    (Heap.AffineModule.ofAffineSpace K P').toHeap.toTernar
    φ fun a b c ↦ by
      rw [Heap.AffineModule.ofAffineSpace_br, Heap.AffineModule.ofAffineSpace_br,
        φ.map_vadd, AffineMap.linear_apply_vsub]

private noncomputable def quotLiftFun {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (φ : P →ᵃ[K] P') (hφ : ∀ a₁ a₂ : P, a₁ -ᵥ a₂ ∈ B.direction → φ a₁ = φ a₂) :
    IdeafQuotient K B hB → P' :=
  let _ := (Heap.AffineModule.ofAffineSpace K P).toHeap
  let _ := Heap.AffineModule.ofAffineSpace K P'
  fun q ↦
    @Subsemiheap.Quotient.lift P _ P' _ (subspaceToSubsemiheap K B) hB
      (subspaceToSubsemiheap_isNormal K B) (quotLiftHomTernar K φ)
      (fun a₁ a₂ h ↦ hφ a₁ a₂ ((subspaceToSubsemiheap_rel_iff_vsub_mem K hB).mp h)) q.raw

omit [Affgebra K P] in
private theorem quotLiftFun_mk {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (φ : P →ᵃ[K] P') (hφ : ∀ a₁ a₂ : P, a₁ -ᵥ a₂ ∈ B.direction → φ a₁ = φ a₂) (a : P) :
    quotLiftFun K hB φ hφ (quotMk K B hB a) = φ a :=
  lift_mk_subspace K hB P' (Heap.AffineModule.ofAffineSpace K P').toHeap.toTernar
    (quotLiftHomTernar K φ) _ a

/-- Universal property of `quotientAffgebra`: any Lie affgebra homomorphism `φ : P → P'` constant
on `B.direction` factors uniquely through `IdeafQuotient K B hB`. -/
noncomputable def quotLiftHom {V' P' : Type*} [AddCommGroup V'] [Module K V'] [AffineSpace V' P']
    [Affgebra K P'] {B : AffineSubspace K P} (hB : (B : Set P).Nonempty) (hi : IsIdeaf K B)
    (φ : Affgebra.Hom K P P') (hφ : ∀ a₁ a₂ : P, a₁ -ᵥ a₂ ∈ B.direction → φ a₁ = φ a₂) :
    @Affgebra.Hom K (V ⧸ B.direction) V' (IdeafQuotient K B hB) P' _ _ _ _ _ _ _
      (quotientAffgebra K hB hi) inferInstance :=
  @Affgebra.Hom.mk K (V ⧸ B.direction) V' (IdeafQuotient K B hB) P' _ _ _ _ _ _ _
    (quotientAffgebra K hB hi) inferInstance
    { toFun := quotLiftFun K hB φ.toAffineMap hφ
      linear := B.direction.liftQ φ.toAffineMap.linear fun v hv ↦ by
        have ⟨b, _⟩ := hB
        have heq := hφ (v +ᵥ b) b (by simpa [vadd_vsub] using hv)
        have hlin := φ.toAffineMap.map_vadd b v
        change φ.toAffineMap (v +ᵥ b) = φ.toAffineMap.linear v +ᵥ φ.toAffineMap b at hlin
        have hcoe1 : φ.toAffineMap (v +ᵥ b) = φ (v +ᵥ b) := rfl
        have hcoe2 : φ.toAffineMap b = φ b := rfl
        rw [hcoe1, hcoe2, heq] at hlin
        have hv0 := congrArg (· -ᵥ φ b) hlin.symm
        rw [vadd_vsub, vsub_self] at hv0
        exact LinearMap.mem_ker.mpr hv0
      map_vadd' := fun q w ↦ by
        induction q using quotInductionOn K with | h a =>
        induction w using Submodule.Quotient.induction_on with | _ v =>
        rw [quotMk_vadd, quotLiftFun_mk, quotLiftFun_mk, Submodule.liftQ_apply]
        exact φ.toAffineMap.map_vadd a v }
    fun q₁ q₂ ↦ by
      induction q₁ using quotInductionOn K with | h a =>
      induction q₂ using quotInductionOn K with | h b =>
      change quotLiftFun K hB φ.toAffineMap hφ
          (@Affgebra.ibracket K (V ⧸ B.direction) (IdeafQuotient K B hB) _ _ _ _
            (quotientAffgebra K hB hi) (quotMk K B hB a) (quotMk K B hB b)) =
        Affgebra.ibracket (K := K) (quotLiftFun K hB φ.toAffineMap hφ (quotMk K B hB a))
          (quotLiftFun K hB φ.toAffineMap hφ (quotMk K B hB b))
      rw [quotMk_ibracket, quotLiftFun_mk, quotLiftFun_mk, quotLiftFun_mk]
      exact φ.map_ibracket a b

@[simp, grind =] theorem quotLiftHom_mk {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] [Affgebra K P'] {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) (φ : Affgebra.Hom K P P')
    (hφ : ∀ a₁ a₂ : P, a₁ -ᵥ a₂ ∈ B.direction → φ a₁ = φ a₂) (a : P) :
    @DFunLike.coe
      (@Affgebra.Hom K (V ⧸ B.direction) V' (IdeafQuotient K B hB) P' _ _ _ _ _ _ _
        (quotientAffgebra K hB hi) inferInstance)
      (IdeafQuotient K B hB) (fun _ ↦ P')
      (@Affgebra.Hom.instFunLike K (V ⧸ B.direction) V' (IdeafQuotient K B hB) P' _ _ _ _ _ _ _
        (quotientAffgebra K hB hi) inferInstance)
      (quotLiftHom K hB hi φ hφ) (quotMk K B hB a) = φ a :=
  quotLiftFun_mk K hB φ.toAffineMap hφ a

end AffgebraQuotient

end Quotient

end Papers.arxiv_2608_15190
