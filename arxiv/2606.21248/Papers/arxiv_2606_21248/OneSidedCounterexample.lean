module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kopylov, Max Zinchenko, "Some
   remarks about integral categories", arXiv:2606.21248, https://arxiv.org/abs/2606.21248, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.08.014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BornologicalCategory
public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import Papers.arxiv_2606_21248.RickardCategory
public import TauCeti.CategoryTheory.Products.Preadditive

import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
import PaperLib.CategoryTheory.Abelian.Preabelian.Product
import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness

/-!
# One-Sided Integral Counterexamples in Section 5

This module formalizes Part 2 of Section 5 of *Some Remarks about Integral
Categories* (`arXiv:2606.21248`, `integral_cat.tex`, lines 388–490)
under standard Lean axioms:

1. **Failure of left semi-abelianity and left integrality in `RickardCat k` ($\mathcal{D}$)**:
   we construct the nonzero morphism `(𝟙 k, 0, 0)` from $(k \xrightarrow{=} k \xrightarrow{=} k)$ to
   $(k \xrightarrow{0} 0 \xrightarrow{0} 0)$, identify its coimage with
   $(k \xrightarrow{=} k \xrightarrow{0} 0)$ and its image with
   $(k \xrightarrow{0} 0 \xrightarrow{0} 0)$, prove that its coimage–image comparison is not a
   monomorphism, and deduce `¬ IsLeftSemiAbelian (RickardCat k)` and
   `¬ IsLeftIntegral (RickardCat k)`.
2. **Exactness profile of `CategoryTheory.BornLCSCat` ($\mathbf{BOR}$)**: we show that the category
   of bornological locally convex real vector spaces is preabelian and integral, while failing to
   be right quasi-abelian.
3. **Product counterexample `RickardProdBor k` ($\mathcal{D} \times \mathbf{BOR}$)**: combining the
   two factors componentwise, we obtain a preabelian category that is right integral, yet neither
   right quasi-abelian, nor left semi-abelian, nor left integral.

## Main declarations

- `rickardSrc`, `rickardTgt`, `rickardCoimObj`, `rickardKerObj`, `rickardWitnessHom`,
  `rickardWitnessHom_ne_zero`, `coimageRickardWitnessHomIso`, `imageRickardWitnessHomIso`,
  `not_mono_coimageImageComparison_rickardWitnessHom`, `not_isLeftSemiAbelian_rickardCat`,
  `not_isLeftIntegral_rickardCat`, `rickardCat_profile`.
- `isPreabelian_bornLCSCat`, `isLeftIntegral_bornLCSCat`, `isRightIntegral_bornLCSCat`,
  `isIntegral_bornLCSCat`, `not_isRightQuasiAbelian_bornLCSCat`, `bornLCSCat_profile`.
- `RickardProdBor`, `rickardProdBor_profile`,
  `exists_rightIntegral_not_rightQuasiAbelian_not_leftSemiAbelian`.

## Source correspondence

References `integral_cat.tex`, Section 5,
lines 388–490:
- Nonzero witness morphism in $\mathcal{D}$, its coimage $k \to k \to 0$, its image
  $k \to 0 \to 0$, failure of monicity of the coimage–image comparison, and failure of left
  semi-abelianity / left integrality: `rickardSrc`, `rickardTgt`, `rickardCoimObj`,
  `rickardWitnessHom`, `rickardWitnessHom_ne_zero`, `coimageRickardWitnessHomIso`,
  `imageRickardWitnessHomIso`, `not_mono_coimageImageComparison_rickardWitnessHom`,
  `not_isLeftSemiAbelian_rickardCat`, `not_isLeftIntegral_rickardCat`, `rickardCat_profile`.
- Integral, non-right-quasi-abelian profile of $\mathbf{BOR}$: `isPreabelian_bornLCSCat`,
  `isLeftIntegral_bornLCSCat`, `isRightIntegral_bornLCSCat`, `isIntegral_bornLCSCat`,
  `not_isRightQuasiAbelian_bornLCSCat`, `bornLCSCat_profile`.
- Product category $\mathcal{D} \times \mathbf{BOR}$ (right integral, neither right quasi-abelian
  nor left semi-abelian): `RickardProdBor`, `rickardProdBor_profile`,
  `exists_rightIntegral_not_rightQuasiAbelian_not_leftSemiAbelian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21248

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  PaperLib.CategoryTheory.Preabelian
open scoped ZeroObject

/-! ### Part 1: Explicit Non-Left-Semi-Abelian Witness in `RickardCat k` ($\mathcal{D}$) -/

section RickardWitness

universe u

variable (k : Type u) [Field k]

/-- The source object $(k \xrightarrow{=} k \xrightarrow{=} k)$ in `RickardCat k` ($\mathcal{D}$).
-/
def rickardSrc : RickardCat k :=
  RickardCat.of (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k) (𝟙 _) (𝟙 _) <| by
    have hrange : LinearMap.range (ModuleCat.Hom.hom (𝟙 (ModuleCat.of k k))) = ⊤ :=
      LinearMap.range_id
    rw [hrange, top_sup_eq]

/-- The target object $(k \xrightarrow{0} 0 \xrightarrow{0} 0)$ in `RickardCat k` ($\mathcal{D}$).
-/
def rickardTgt : RickardCat k :=
  RickardCat.of (ModuleCat.of k k) (0 : ModuleCat.{u} k) (0 : ModuleCat.{u} k) 0 0 <| by
    have hker : LinearMap.ker
        (ModuleCat.Hom.hom (0 : (0 : ModuleCat.{u} k) ⟶ (0 : ModuleCat.{u} k))) = ⊤ := by
      ext x; simp
    rw [hker, sup_top_eq]

/-- The coimage object $(k \xrightarrow{=} k \xrightarrow{0} 0)$ in `RickardCat k`
($\mathcal{D}$). -/
def rickardCoimObj : RickardCat k :=
  RickardCat.of (ModuleCat.of k k) (ModuleCat.of k k) (0 : ModuleCat.{u} k) (𝟙 _) 0 <| by
    have hrange : LinearMap.range (ModuleCat.Hom.hom (𝟙 (ModuleCat.of k k))) = ⊤ :=
      LinearMap.range_id
    rw [hrange, top_sup_eq]

/-- The kernel object $(0 \xrightarrow{0} 0 \xrightarrow{0} k)$ of `rickardWitnessHom k` in
`RickardCat k` ($\mathcal{D}$). -/
def rickardKerObj : RickardCat k :=
  RickardCat.of (0 : ModuleCat.{u} k) (0 : ModuleCat.{u} k) (ModuleCat.of k k) 0 0 <| by
    have hker : LinearMap.ker
        (ModuleCat.Hom.hom (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k)) = ⊤ := by
      ext x; simp
    rw [hker, sup_top_eq]

/-- The nonzero witness morphism `(𝟙 k, 0, 0) : rickardSrc k ⟶ rickardTgt k` in `RickardCat k`
($\mathcal{D}$). -/
def rickardWitnessHom : rickardSrc k ⟶ rickardTgt k :=
  RickardCat.homMk (TwoStepDiagram.homMk (𝟙 (ModuleCat.of k k)) 0 0
    (by
      change 𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) =
        𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k))
      rfl)
    (by
      change 𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) =
        (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) ≫ 0
      simp))

/-- The kernel inclusion `(0, 0, 𝟙 k) : rickardKerObj k ⟶ rickardSrc k`. -/
def rickardKerι : rickardKerObj k ⟶ rickardSrc k :=
  RickardCat.homMk (TwoStepDiagram.homMk 0 0 (𝟙 (ModuleCat.of k k))
    (by
      change (0 : (0 : ModuleCat.{u} k) ⟶ (0 : ModuleCat.{u} k)) ≫
          (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) =
        (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k)
      simp)
    (by
      change (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k) =
        (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k)
      rfl))

/-- The coimage projection `(𝟙 k, 𝟙 k, 0) : rickardSrc k ⟶ rickardCoimObj k`. -/
def rickardCoimπ : rickardSrc k ⟶ rickardCoimObj k :=
  RickardCat.homMk (TwoStepDiagram.homMk (𝟙 (ModuleCat.of k k)) (𝟙 (ModuleCat.of k k)) 0
    (by
      change 𝟙 (ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k) =
        𝟙 (ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k)
      rfl)
    (by
      change 𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) =
        𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k))
      rfl))

@[simp]
private lemma rickardWitnessHom_app_zero :
    (rickardWitnessHom k).hom.app 0 = 𝟙 (ModuleCat.of k k) := rfl

@[simp]
private lemma rickardWitnessHom_app_one :
    (rickardWitnessHom k).hom.app 1 = 0 := rfl

@[simp]
private lemma rickardWitnessHom_app_two :
    (rickardWitnessHom k).hom.app 2 = 0 := rfl

@[simp]
private lemma rickardKerι_app_zero : (rickardKerι k).hom.app 0 = 0 := rfl

@[simp]
private lemma rickardKerι_app_one : (rickardKerι k).hom.app 1 = 0 := rfl

@[simp]
private lemma rickardKerι_app_two : (rickardKerι k).hom.app 2 = 𝟙 (ModuleCat.of k k) := rfl

@[simp]
private lemma rickardCoimπ_app_zero : (rickardCoimπ k).hom.app 0 = 𝟙 (ModuleCat.of k k) := rfl

@[simp]
private lemma rickardCoimπ_app_one : (rickardCoimπ k).hom.app 1 = 𝟙 (ModuleCat.of k k) := rfl

@[simp]
private lemma rickardCoimπ_app_two : (rickardCoimπ k).hom.app 2 = 0 := rfl

/-- The witness morphism `rickardWitnessHom k` is nonzero. -/
theorem rickardWitnessHom_ne_zero : rickardWitnessHom k ≠ 0 := by
  intro h
  have h0 : (rickardWitnessHom k).hom.app 0 = 0 := by
    have := congrArg (fun f : rickardSrc k ⟶ rickardTgt k ↦ f.hom.app 0) h
    simpa using this
  have hval := ConcreteCategory.congr_hom h0 (1 : k)
  change (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) (1 : k) =
    (0 : ModuleCat.of k k ⟶ ModuleCat.of k k) (1 : k) at hval
  simp at hval

private lemma rickardKerι_comp_witness : rickardKerι k ≫ rickardWitnessHom k = 0 := by
  apply RickardCat.hom_ext
  · change (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k) = 0; simp
  · change (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 0 = 0; simp
  · change 𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) = 0; simp

private lemma rickardKerι_comp_coimπ : rickardKerι k ≫ rickardCoimπ k = 0 := by
  apply RickardCat.hom_ext
  · change (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k) = 0; simp
  · change (0 : (0 : ModuleCat.{u} k) ⟶ ModuleCat.of k k) ≫ 𝟙 (ModuleCat.of k k) = 0; simp
  · change 𝟙 (ModuleCat.of k k) ≫ (0 : ModuleCat.of k k ⟶ (0 : ModuleCat.{u} k)) = 0; simp

private lemma epi_rickardWitnessHom : Epi (rickardWitnessHom k) := by
  have hepi_incl : Epi ((RickardCat.incl k).map (rickardWitnessHom k)) := by
    rw [TwoStepDiagram.epi_iff]
    refine ⟨?_, ?_, ?_⟩
    · change Epi (𝟙 (ModuleCat.of k k))
      infer_instance
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      have hsub : Subsingleton ((RickardCat.incl k).obj (rickardTgt k)).objV :=
        ModuleCat.subsingleton_of_isZero (isZero_zero _)
      exact ⟨0, Subsingleton.elim _ _⟩
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      have hsub : Subsingleton ((RickardCat.incl k).obj (rickardTgt k)).objW :=
        ModuleCat.subsingleton_of_isZero (isZero_zero _)
      exact ⟨0, Subsingleton.elim _ _⟩
  exact (RickardCat.incl k).epi_of_epi_map hepi_incl

private def isLimit_rickardKerFork :
    IsLimit (KernelFork.ofι (rickardKerι k) (rickardKerι_comp_witness k)) := by
  have hzero0 : IsZero (0 : ModuleCat.{u} k) := isZero_zero _
  have happ_zero_eq : ∀ {Z : RickardCat k} {s : Z ⟶ rickardSrc k},
      s ≫ rickardWitnessHom k = 0 → s.hom.app 0 = 0 := fun {Z s} hs ↦ by
    have h0 : s.hom.app 0 ≫ (rickardWitnessHom k).hom.app 0 = 0 :=
      congrArg (fun f : Z ⟶ rickardTgt k ↦ f.hom.app 0) hs
    change s.hom.app 0 ≫ 𝟙 ((rickardSrc k).obj.obj 0) = 0 at h0
    rw [Category.comp_id] at h0
    exact h0
  have happ_one_eq : ∀ {Z : RickardCat k} {s : Z ⟶ rickardSrc k},
      s ≫ rickardWitnessHom k = 0 → s.hom.app 1 = 0 := fun {Z s} hs ↦ by
    have hs0 : s.hom.app 0 = 0 := happ_zero_eq hs
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨u, z, hz, rfl⟩ := (isRickardObj_iff_forall Z.obj).mp Z.property v
    have hu : (s.hom.app 1) (Z.obj.α u) = 0 := by
      rw [RickardCat.nat_app_zero_one s.hom u, hs0]
      simp
    have hz' : (s.hom.app 1) z = 0 := by
      have hnat := RickardCat.nat_app_one_two s.hom z
      rw [hz, map_zero] at hnat
      exact hnat.symm
    simp [map_add, hu, hz']
  refine KernelFork.IsLimit.ofι (rickardKerι k) (rickardKerι_comp_witness k)
    (fun {Z} s hs ↦
      RickardCat.homMk (TwoStepDiagram.homMk 0 0 (s.hom.app 2) (by simp) (by
        have hs1 : s.hom.app 1 = 0 := happ_one_eq hs
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        have hnat := RickardCat.nat_app_one_two s.hom v
        have hzero : (s.hom.app 1) v = 0 := by simp [hs1]
        have hval : (s.hom.app 2) (Z.obj.β v) = 0 := by
          change (s.hom.app 2) (Z.obj.β v) = (s.hom.app 1) v at hnat
          exact hnat.trans hzero
        change (s.hom.app 2) (Z.obj.β v) = (0 : Z.obj.objV ⟶ (rickardKerObj k).obj.objW) v
        exact hval)))
    (fun {Z} s hs ↦ by
      apply RickardCat.hom_ext
      · simp [happ_zero_eq hs]
      · simp [happ_one_eq hs]
      · exact Category.comp_id (s.hom.app 2))
    (fun {Z} s hs m hm ↦ by
      apply RickardCat.hom_ext
      · exact hzero0.eq_of_tgt _ _
      · exact hzero0.eq_of_tgt _ _
      · have h2 : m.hom.app 2 ≫ (rickardKerι k).hom.app 2 = s.hom.app 2 :=
          congrArg (fun f : Z ⟶ rickardSrc k ↦ f.hom.app 2) hm
        change m.hom.app 2 ≫ 𝟙 ((rickardKerObj k).obj.obj 2) = s.hom.app 2 at h2
        rw [Category.comp_id] at h2
        exact h2)

private def isColimit_rickardCoimCofork :
    IsColimit (CokernelCofork.ofπ (rickardCoimπ k) (rickardKerι_comp_coimπ k)) := by
  have hzero0 : IsZero (0 : ModuleCat.{u} k) := isZero_zero _
  have happ_two_eq : ∀ {Z : RickardCat k} {t : rickardSrc k ⟶ Z},
      rickardKerι k ≫ t = 0 → t.hom.app 2 = 0 := fun {Z t} ht ↦ by
    have h2 : (rickardKerι k).hom.app 2 ≫ t.hom.app 2 = 0 :=
      congrArg (fun f : rickardKerObj k ⟶ Z ↦ f.hom.app 2) ht
    change 𝟙 ((rickardSrc k).obj.obj 2) ≫ t.hom.app 2 = 0 at h2
    rw [Category.id_comp] at h2
    exact h2
  refine CokernelCofork.IsColimit.ofπ (rickardCoimπ k) (rickardKerι_comp_coimπ k)
    (fun {Z} t ht ↦
      RickardCat.homMk (TwoStepDiagram.homMk (t.hom.app 0) (t.hom.app 1) 0
        (by
          have hnat := t.hom.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1))
          simpa [rickardSrc, rickardCoimObj] using hnat)
        (by
          have ht2 : t.hom.app 2 = 0 := happ_two_eq ht
          have hnat := t.hom.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))
          change 𝟙 ((rickardSrc k).obj.obj 2) ≫ t.hom.app 2 = t.hom.app 1 ≫ Z.obj.β at hnat
          rw [ht2, comp_zero] at hnat
          change (0 : (rickardCoimObj k).obj.obj 1 ⟶ (rickardCoimObj k).obj.obj 2) ≫ 0 =
            t.hom.app 1 ≫ Z.obj.β
          rw [zero_comp]
          exact hnat)))
    (fun {Z} t ht ↦ by
      apply RickardCat.hom_ext
      · exact Category.id_comp (t.hom.app 0)
      · exact Category.id_comp (t.hom.app 1)
      · simp [happ_two_eq ht])
    (fun {Z} t ht m hm ↦ by
      apply RickardCat.hom_ext
      · have h0 : (rickardCoimπ k).hom.app 0 ≫ m.hom.app 0 = t.hom.app 0 :=
          congrArg (fun f : rickardSrc k ⟶ Z ↦ f.hom.app 0) hm
        change 𝟙 ((rickardCoimObj k).obj.obj 0) ≫ m.hom.app 0 = t.hom.app 0 at h0
        rw [Category.id_comp] at h0
        exact h0
      · have h1 : (rickardCoimπ k).hom.app 1 ≫ m.hom.app 1 = t.hom.app 1 :=
          congrArg (fun f : rickardSrc k ⟶ Z ↦ f.hom.app 1) hm
        change 𝟙 ((rickardCoimObj k).obj.obj 1) ≫ m.hom.app 1 = t.hom.app 1 at h1
        rw [Category.id_comp] at h1
        exact h1
      · exact hzero0.eq_of_src _ _)

/-- Canonical isomorphism identifying `Abelian.coimage (rickardWitnessHom k)` with
`rickardCoimObj k` ($k \xrightarrow{=} k \xrightarrow{0} 0$). -/
def coimageRickardWitnessHomIso :
    Abelian.coimage (rickardWitnessHom k) ≅ rickardCoimObj k := by
  let eK : kernel (rickardWitnessHom k) ≅ rickardKerObj k :=
    limit.isoLimitCone ⟨KernelFork.ofι (rickardKerι k) (rickardKerι_comp_witness k),
      isLimit_rickardKerFork k⟩
  have heK : eK.hom ≫ rickardKerι k = kernel.ι (rickardWitnessHom k) :=
    limit.isoLimitCone_hom_π ⟨KernelFork.ofι (rickardKerι k) (rickardKerι_comp_witness k),
      isLimit_rickardKerFork k⟩ WalkingParallelPair.zero
  have hcond : kernel.ι (rickardWitnessHom k) ≫ rickardCoimπ k = 0 := by
    rw [← heK, Category.assoc, rickardKerι_comp_coimπ, comp_zero]
  have hcolim : IsColimit (CokernelCofork.ofπ (f := kernel.ι (rickardWitnessHom k))
      (rickardCoimπ k) hcond) := by
    refine CokernelCofork.IsColimit.ofπ (rickardCoimπ k) hcond
      (fun {Z} t ht ↦ (isColimit_rickardCoimCofork k).desc
        (CokernelCofork.ofπ t (by
          rw [← cancel_epi eK.hom, ← Category.assoc, heK, ht, comp_zero])))
      (fun {Z} t ht ↦ (isColimit_rickardCoimCofork k).fac _ WalkingParallelPair.one)
      (fun {Z} t ht m hm ↦ (isColimit_rickardCoimCofork k).uniq
        (CokernelCofork.ofπ t (by
          rw [← cancel_epi eK.hom, ← Category.assoc, heK, ht, comp_zero])) m (by
          rintro (_ | _)
          · simp [hm]
          · exact hm))
  exact colimit.isoColimitCocone ⟨CokernelCofork.ofπ (rickardCoimπ k) hcond, hcolim⟩

/-- Compatibility of `coimageRickardWitnessHomIso` with the coimage projection. -/
@[reassoc]
lemma coimage_π_comp_coimageRickardWitnessHomIso_hom :
    Abelian.coimage.π (rickardWitnessHom k) ≫ (coimageRickardWitnessHomIso k).hom =
      rickardCoimπ k := by
  dsimp [coimageRickardWitnessHomIso]
  exact colimit.isoColimitCocone_ι_hom _ WalkingParallelPair.one

/-- Canonical isomorphism identifying `Abelian.image (rickardWitnessHom k)` with
`rickardTgt k` ($k \xrightarrow{0} 0 \xrightarrow{0} 0$). -/
def imageRickardWitnessHomIso :
    Abelian.image (rickardWitnessHom k) ≅ rickardTgt k :=
  have : Epi (rickardWitnessHom k) := epi_rickardWitnessHom k
  (imageIsoOfEpiNormalMonoFactorisation (rickardWitnessHom k) (𝟙 (rickardTgt k))
    (normalMonoId (rickardTgt k)) (Category.comp_id _)).symm

/-- Compatibility of `imageRickardWitnessHomIso` with the image inclusion. -/
@[reassoc]
lemma imageRickardWitnessHomIso_inv_comp_image_ι :
    (imageRickardWitnessHomIso k).inv ≫ Abelian.image.ι (rickardWitnessHom k) =
      𝟙 (rickardTgt k) := by
  have : Epi (rickardWitnessHom k) := epi_rickardWitnessHom k
  exact imageIsoOfEpiNormalMonoFactorisation_hom_comp_image_ι
    (rickardWitnessHom k) (𝟙 (rickardTgt k)) (normalMonoId (rickardTgt k)) (Category.comp_id _)

/-- The canonical coimage–image comparison morphism of `rickardWitnessHom k` is not a monomorphism
in `RickardCat k` ($\mathcal{D}$). -/
theorem not_mono_coimageImageComparison_rickardWitnessHom :
    ¬ Mono (Abelian.coimageImageComparison (rickardWitnessHom k)) := by
  intro hmono
  let μ : rickardCoimObj k ⟶ rickardTgt k :=
    (coimageRickardWitnessHomIso k).inv ≫
      Abelian.coimageImageComparison (rickardWitnessHom k) ≫
      (imageRickardWitnessHomIso k).hom
  have hmonoμ : Mono μ := inferInstance
  have hmono_incl : Mono ((RickardCat.incl k).map μ) :=
    (RickardCat.mono_iff_mono_incl μ).mp hmonoμ
  have hmono1 : Mono (μ.hom.app 1) := ((TwoStepDiagram.mono_iff μ.hom).mp hmono_incl).2.1
  have hinj : Function.Injective (μ.hom.app 1) := (ModuleCat.mono_iff_injective _).mp hmono1
  have hsub0 : Subsingleton ((rickardTgt k).obj.obj 1) :=
    ModuleCat.subsingleton_of_isZero (isZero_zero _)
  have h10 : (1 : k) = 0 := hinj (Subsingleton.elim ((μ.hom.app 1) (1 : k)) ((μ.hom.app 1) (0 : k)))
  exact one_ne_zero h10

/-- `RickardCat k` ($\mathcal{D}$) is not left semi-abelian. -/
theorem not_isLeftSemiAbelian_rickardCat : ¬ IsLeftSemiAbelian (RickardCat k) := fun _ ↦
  not_mono_coimageImageComparison_rickardWitnessHom k
    (mono_coimageImageComparison_of_isLeftSemiAbelian (rickardWitnessHom k))

/-- `RickardCat k` ($\mathcal{D}$) is not left integral. -/
theorem not_isLeftIntegral_rickardCat : ¬ IsLeftIntegral (RickardCat k) := fun _ ↦
  not_isLeftSemiAbelian_rickardCat k isLeftSemiAbelian_of_isLeftIntegral

/-- Complete Section 5 exactness profile of `RickardCat k` ($\mathcal{D}$): it is preabelian,
right integral, and right quasi-abelian, yet neither left semi-abelian nor left integral. -/
theorem rickardCat_profile :
    IsPreabelian (RickardCat k) ∧
      IsRightIntegral (RickardCat k) ∧
      IsRightQuasiAbelian (RickardCat k) ∧
      ¬ IsLeftSemiAbelian (RickardCat k) ∧
      ¬ IsLeftIntegral (RickardCat k) :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isLeftSemiAbelian_rickardCat k, not_isLeftIntegral_rickardCat k⟩

end RickardWitness

/-! ### Part 2: Exactness Profile of `CategoryTheory.BornLCSCat` ($\mathbf{BOR}$) -/

section BornologicalProfile

universe u

/-- `CategoryTheory.BornLCSCat.{u}` ($\mathbf{BOR}$) is a preabelian category. -/
theorem isPreabelian_bornLCSCat : IsPreabelian CategoryTheory.BornLCSCat.{u} :=
  IsPreabelian.of_hasBinaryBiproducts

/-- `CategoryTheory.BornLCSCat.{u}` ($\mathbf{BOR}$) is left integral: pullbacks of epimorphisms
are epimorphisms. -/
theorem isLeftIntegral_bornLCSCat : IsLeftIntegral CategoryTheory.BornLCSCat.{u} :=
  isLeftIntegral_iff.mpr fun sq hd ↦ CategoryTheory.BornLCSCat.epi_snd_of_isPullback sq.flip hd

/-- `CategoryTheory.BornLCSCat.{u}` ($\mathbf{BOR}$) is right integral: pushouts of monomorphisms
are monomorphisms. -/
theorem isRightIntegral_bornLCSCat : IsRightIntegral CategoryTheory.BornLCSCat.{u} :=
  isRightIntegral_iff.mpr fun sq ha ↦ CategoryTheory.BornLCSCat.mono_inr_of_isPushout sq ha

/-- `CategoryTheory.BornLCSCat.{u}` ($\mathbf{BOR}$) is an integral category. -/
theorem isIntegral_bornLCSCat : IsIntegral CategoryTheory.BornLCSCat.{u} :=
  isIntegral_iff.mpr ⟨isLeftIntegral_bornLCSCat, isRightIntegral_bornLCSCat⟩

/-- `CategoryTheory.BornLCSCat.{0}` ($\mathbf{BOR}$) is not right quasi-abelian: there exists a
pushout of a normal monomorphism that fails to be a normal monomorphism. -/
theorem not_isRightQuasiAbelian_bornLCSCat :
    ¬ IsRightQuasiAbelian CategoryTheory.BornLCSCat.{0} := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, hpo, hi, hnj⟩ :=
    CategoryTheory.BornLCSCat.exists_isPushout_normalMono_not_normalMono_bornLCSCat
  exact hnj ((isRightQuasiAbelian_iff.mp h) hpo hi)

/-- Exactness profile of `CategoryTheory.BornLCSCat.{0}` ($\mathbf{BOR}$): preabelian and integral,
but not right quasi-abelian. -/
theorem bornLCSCat_profile :
    IsPreabelian CategoryTheory.BornLCSCat.{0} ∧
      IsIntegral CategoryTheory.BornLCSCat.{0} ∧
      ¬ IsRightQuasiAbelian CategoryTheory.BornLCSCat.{0} :=
  ⟨isPreabelian_bornLCSCat, isIntegral_bornLCSCat, not_isRightQuasiAbelian_bornLCSCat⟩

end BornologicalProfile

/-! ### Part 3: Product Category `RickardProdBor k` ($\mathcal{D} \times \mathbf{BOR}$) -/

section ProductCounterexample

universe u

/-- The product category $\mathcal{D} \times \mathbf{BOR}$ of Rickard's category `RickardCat k`
with the category `CategoryTheory.BornLCSCat.{0}` of bornological locally convex real vector
spaces. -/
abbrev RickardProdBor (k : Type u) [Field k] : Type (max (u + 1) 1) :=
  RickardCat.{u} k × CategoryTheory.BornLCSCat.{0}

/-- Exactness profile of $\mathcal{D} \times \mathbf{BOR}$: for every field `k`, the product
category `RickardProdBor k` is preabelian and right integral, yet neither right quasi-abelian, nor
left semi-abelian, nor left integral. -/
theorem rickardProdBor_profile (k : Type u) [Field k] :
    IsPreabelian (RickardProdBor k) ∧
      IsRightIntegral (RickardProdBor k) ∧
      ¬ IsRightQuasiAbelian (RickardProdBor k) ∧
      ¬ IsLeftSemiAbelian (RickardProdBor k) ∧
      ¬ IsLeftIntegral (RickardProdBor k) := by
  have : IsPreabelian CategoryTheory.BornLCSCat.{0} := isPreabelian_bornLCSCat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isPreabelian_prod_iff.mpr ⟨inferInstance, inferInstance⟩
  · exact isRightIntegral_prod_iff.mpr ⟨inferInstance, isRightIntegral_bornLCSCat⟩
  · intro h
    exact not_isRightQuasiAbelian_bornLCSCat (isRightQuasiAbelian_prod_iff.mp h).2
  · intro h
    exact not_isLeftSemiAbelian_rickardCat k (isLeftSemiAbelian_prod_iff.mp h).1
  · intro h
    exact not_isLeftIntegral_rickardCat k (isLeftIntegral_prod_iff.mp h).1

/-- Concrete witness (instantiating `RickardProdBor ℚ`): there exists a preabelian category that is
right integral, but neither right quasi-abelian, nor left semi-abelian, nor left integral. -/
theorem exists_rightIntegral_not_rightQuasiAbelian_not_leftSemiAbelian :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C),
      IsPreabelian C ∧
        IsRightIntegral C ∧
        ¬ IsRightQuasiAbelian C ∧
        ¬ IsLeftSemiAbelian C ∧
        ¬ IsLeftIntegral C :=
  ⟨RickardProdBor ℚ, inferInstance, inferInstance, rickardProdBor_profile ℚ⟩

end ProductCounterexample

end Papers.arxiv_2606_21248
