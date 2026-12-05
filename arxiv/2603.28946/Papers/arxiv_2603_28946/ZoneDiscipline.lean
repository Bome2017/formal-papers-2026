module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Ramírez Ovalle, "From categorized
   neural architectures to subexponential proof theory", arXiv:2603.28946,
   https://arxiv.org/abs/2603.28946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2603_28946.ArchitecturalCategory

/-!
# Coherent Zone Disciplines and Extracted Subexponential Signatures

This module formalizes Section 2.2 ("Coherent zone disciplines and extracted subexponential
data") and Definition `def:signature` of Carlos Ramírez Ovalle, *From Categorized Neural
Architectures to Subexponential Proof Theory* (`arXiv:2603.28946`).

## Main definitions

* `Papers.arxiv_2603_28946.oneZoneEmbedding`: the one-zone functor `J_z : C ⥤ Arch Z C`
  (`def:one-zone-embedding`, `lem:Jz-functor`).
* `Papers.arxiv_2603_28946.SubexpSignature`: a subexponential signature `(Z, ⪯, W, C)`
  (`def:signature`).
* `Papers.arxiv_2603_28946.ZoneDiscipline`: a coherent zone discipline `Lic` on `Arch Z C`
  (`def:discipline`).
* `Papers.arxiv_2603_28946.licensedFamily`: the licensed structural morphism family
  `Str(Lic)` (`def:licensed-family`).
* `Papers.arxiv_2603_28946.weakeningZonesReconstructed`,
  `Papers.arxiv_2603_28946.contractionZonesReconstructed`, and
  `Papers.arxiv_2603_28946.extractedSignature`: the reconstructed structural classes
  `W^disc_Lic`, `C^diag_Lic`, and extracted signature `Σ_Lic` (`def:reconstructed-classes`,
  `def:extracted-signature`).

## Main results

* `Papers.arxiv_2603_28946.weakeningZonesReconstructed_eq`,
  `Papers.arxiv_2603_28946.contractionZonesReconstructed_eq`, and
  `Papers.arxiv_2603_28946.faithful_reconstruction`: faithful reconstruction of the
  structural signature (`thm:recovery`).
* `Papers.arxiv_2603_28946.extractedSignature_no_loss`: no-loss structural characterization
  (`cor:no-loss`).
-/

public section

universe uZ uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### One-zone embedding (`def:one-zone-embedding`, `lem:Jz-functor`) -/

section OneZone

variable (Z : Type uZ) (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]

/-- The one-zone embedding functor `J_z : C ⥤ Arch Z C` sending `A ↦ ⟨z, A⟩` and
`f ↦ ⟦1, f ∘ π₂⟧` (`def:one-zone-embedding`, `lem:Jz-functor`). -/
@[expose]
noncomputable def oneZoneEmbedding (z : Z) : C ⥤ Arch Z C where
  obj A := Arch.singleton z A
  map f := ofCarrierHom f
  map_id A := ofCarrierHom_id (Arch.singleton z A)
  map_comp {A B D} f g :=
    ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z B)
      (Θ := Arch.singleton z D) f g

@[simp]
theorem oneZoneEmbedding_obj (z : Z) (A : C) :
    (oneZoneEmbedding Z C z).obj A = Arch.singleton z A := rfl

@[simp]
theorem oneZoneEmbedding_map (z : Z) {A B : C} (f : A ⟶ B) :
    (oneZoneEmbedding Z C z).map f = ofCarrierHom f := rfl

end OneZone

/-! ### Subexponential signatures (`def:signature`) -/

/-- A subexponential signature `Σ = (Z, ⪯, W, C)` consists of a preorder on `Z` together with
two upward-closed subsets `W, C ⊆ Z` of weakening and contraction zones (`def:signature`). -/
structure SubexpSignature (Z : Type uZ) where
  /-- The zone preorder `⪯` on `Z`. -/
  preorder : Preorder Z
  /-- Zones admitting weakening (`W`). -/
  W : Set Z
  /-- Zones admitting contraction (`C`). -/
  C : Set Z
  /-- `W` is upward closed under `preorder`. -/
  W_upper : @IsUpperSet Z preorder.toLE W
  /-- `C` is upward closed under `preorder`. -/
  C_upper : @IsUpperSet Z preorder.toLE C

/-- Extensionality for subexponential signatures on a fixed zone type `Z`. -/
@[ext]
theorem SubexpSignature.ext {Z : Type uZ} {S₁ S₂ : SubexpSignature Z}
    (hpre : S₁.preorder = S₂.preorder) (hW : S₁.W = S₂.W) (hC : S₁.C = S₂.C) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  cases hpre
  cases hW
  cases hC
  rfl

/-! ### Coherent zone disciplines (`def:discipline`) -/

/-- A coherent zone discipline `Lic` on `Arch Z 𝒞` equips the architectural category with a
zone preorder, natural functorial zone coercions, upward-closed subsets `W` and `C`, and
natural, coercion-coherent families of licensed discards and diagonals (`def:discipline`). -/
structure ZoneDiscipline (Z : Type uZ) (𝒞 : Type uC) [Category.{vC} 𝒞] [HasFiniteProducts 𝒞] where
  /-- The zone refinement preorder `⪯` on `Z`. -/
  preorder : Preorder Z
  /-- Zone coercions `χ_{z,z',A} : J_z(A) ⟶ J_{z'}(A)` for `z ⪯ z'`. -/
  coercion : ∀ {z z' : Z}, preorder.le z z' → ∀ (A : 𝒞),
    (oneZoneEmbedding Z 𝒞 z).obj A ⟶ (oneZoneEmbedding Z 𝒞 z').obj A
  /-- Naturality of zone coercions in the carrier object `A`. -/
  coercion_natural : ∀ {z z' : Z} (h : preorder.le z z') {A B : 𝒞} (f : A ⟶ B),
    (oneZoneEmbedding Z 𝒞 z).map f ≫ coercion h B =
      coercion h A ≫ (oneZoneEmbedding Z 𝒞 z').map f
  /-- Reflexivity coherence: `χ_{z,z,A} = id_{J_z(A)}`. -/
  coercion_id : ∀ (z : Z) (A : 𝒞),
    coercion (preorder.le_refl z) A = 𝟙 ((oneZoneEmbedding Z 𝒞 z).obj A)
  /-- Transitivity coherence: `χ_{z',z'',A} ∘ χ_{z,z',A} = χ_{z,z'',A}`. -/
  coercion_comp : ∀ {z z' z'' : Z} (h₁ : preorder.le z z') (h₂ : preorder.le z' z'') (A : 𝒞),
    coercion h₁ A ≫ coercion h₂ A = coercion (preorder.le_trans z z' z'' h₁ h₂) A
  /-- Designated weakening zones `W_Lic ⊆ Z`. -/
  W : Set Z
  /-- Designated contraction zones `C_Lic ⊆ Z`. -/
  C : Set Z
  /-- `W_Lic` is upward closed under `preorder`. -/
  W_upper : @IsUpperSet Z preorder.toLE W
  /-- `C_Lic` is upward closed under `preorder`. -/
  C_upper : @IsUpperSet Z preorder.toLE C
  /-- Licensed discards `ω_{z,A} : J_z(A) ⟶ ∅` for `z ∈ W_Lic`. -/
  discard : ∀ {z : Z}, z ∈ W → ∀ (A : 𝒞),
    (oneZoneEmbedding Z 𝒞 z).obj A ⟶ 𝟙_ (Arch Z 𝒞)
  /-- Naturality of licensed discards in `A`. -/
  discard_natural : ∀ {z : Z} (hz : z ∈ W) {A B : 𝒞} (f : A ⟶ B),
    (oneZoneEmbedding Z 𝒞 z).map f ≫ discard hz B = discard hz A
  /-- Compatibility of licensed discards with zone coercions. -/
  discard_coherence : ∀ {z z' : Z} (hz : z ∈ W) (h : preorder.le z z') (A : 𝒞),
    coercion h A ≫ discard (W_upper h hz) A = discard hz A
  /-- Licensed diagonals `δ_{z,A} : J_z(A) ⟶ J_z(A) ⊗ J_z(A)` for `z ∈ C_Lic`. -/
  diagonal : ∀ {z : Z}, z ∈ C → ∀ (A : 𝒞),
    (oneZoneEmbedding Z 𝒞 z).obj A ⟶
      (oneZoneEmbedding Z 𝒞 z).obj A ⊗ (oneZoneEmbedding Z 𝒞 z).obj A
  /-- Naturality of licensed diagonals in `A`. -/
  diagonal_natural : ∀ {z : Z} (hz : z ∈ C) {A B : 𝒞} (f : A ⟶ B),
    diagonal hz A ≫ ((oneZoneEmbedding Z 𝒞 z).map f ⊗ₘ (oneZoneEmbedding Z 𝒞 z).map f) =
      (oneZoneEmbedding Z 𝒞 z).map f ≫ diagonal hz B
  /-- Compatibility of licensed diagonals with zone coercions. -/
  diagonal_coherence : ∀ {z z' : Z} (hz : z ∈ C) (h : preorder.le z z') (A : 𝒞),
    diagonal hz A ≫ (coercion h A ⊗ₘ coercion h A) =
      coercion h A ≫ diagonal (C_upper h hz) A

/-! ### Licensed family and reconstructed signature (`def:licensed-family`,
`def:reconstructed-classes`, `def:extracted-signature`, `thm:recovery`, `cor:no-loss`) -/

section Recovery

variable {Z : Type uZ} {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]

/-- The licensed structural morphism family `Str(Lic)` consisting of all licensed discards
`ω_{u,B}` (`u ∈ W_Lic`) and all licensed diagonals `δ_{u,B}` (`u ∈ C_Lic`)
(`def:licensed-family`). -/
inductive licensedFamily (Lic : ZoneDiscipline Z C) : MorphismProperty (Arch Z C) where
  | discard {u : Z} (hu : u ∈ Lic.W) (B : C) :
      licensedFamily Lic (Lic.discard hu B)
  | diagonal {u : Z} (hu : u ∈ Lic.C) (B : C) :
      licensedFamily Lic (Lic.diagonal hu B)

/-- The weakening zones `W^disc_Lic` reconstructed directly from `Str(Lic)`
(`def:reconstructed-classes`). -/
def weakeningZonesReconstructed (Lic : ZoneDiscipline Z C) : Set Z :=
  { z : Z | ∀ A : C, ∃ f : (oneZoneEmbedding Z C z).obj A ⟶ 𝟙_ (Arch Z C),
      licensedFamily Lic f }

/-- The contraction zones `C^diag_Lic` reconstructed directly from `Str(Lic)`
(`def:reconstructed-classes`). -/
def contractionZonesReconstructed (Lic : ZoneDiscipline Z C) : Set Z :=
  { z : Z | ∀ A : C, ∃ f : (oneZoneEmbedding Z C z).obj A ⟶
      (oneZoneEmbedding Z C z).obj A ⊗ (oneZoneEmbedding Z C z).obj A,
      licensedFamily Lic f }

/-- Weakening zone reconstruction depends only on `licensedFamily`. -/
theorem weakeningZonesReconstructed_eq_of_licensedFamily_eq {Lic Lic' : ZoneDiscipline Z C}
    (h : licensedFamily Lic = licensedFamily Lic') :
    weakeningZonesReconstructed Lic = weakeningZonesReconstructed Lic' := by
  simp only [weakeningZonesReconstructed, h]

/-- Contraction zone reconstruction depends only on `licensedFamily`. -/
theorem contractionZonesReconstructed_eq_of_licensedFamily_eq {Lic Lic' : ZoneDiscipline Z C}
    (h : licensedFamily Lic = licensedFamily Lic') :
    contractionZonesReconstructed Lic = contractionZonesReconstructed Lic' := by
  simp only [contractionZonesReconstructed, h]

/-- Faithful reconstruction of weakening zones: `W^disc_Lic = W_Lic` (`thm:recovery`). -/
theorem weakeningZonesReconstructed_eq (Lic : ZoneDiscipline Z C) :
    weakeningZonesReconstructed Lic = Lic.W := by
  ext z
  constructor
  · intro hz
    -- Because `C` has finite products, `⊤_ C : C` witnesses that `Ob(C)` is nonempty.
    rcases hz (⊤_ C) with ⟨f, hf⟩
    cases hf with
    | discard hu B =>
      exact hu
  · intro hz A
    exact ⟨Lic.discard hz A, licensedFamily.discard hz A⟩

/-- Faithful reconstruction of contraction zones: `C^diag_Lic = C_Lic` (`thm:recovery`). -/
theorem contractionZonesReconstructed_eq (Lic : ZoneDiscipline Z C) :
    contractionZonesReconstructed Lic = Lic.C := by
  ext z
  constructor
  · intro hz
    rcases hz (⊤_ C) with ⟨f, hf⟩
    cases hf with
    | diagonal hu B =>
      exact hu
  · intro hz A
    exact ⟨Lic.diagonal hz A, licensedFamily.diagonal hz A⟩

/-- The extracted subexponential signature `Σ_Lic = (Z, ⪯, W^disc_Lic, C^diag_Lic)`
(`def:extracted-signature`, `thm:recovery`). -/
@[expose]
def extractedSignature (Lic : ZoneDiscipline Z C) : SubexpSignature Z where
  preorder := Lic.preorder
  W := weakeningZonesReconstructed Lic
  C := contractionZonesReconstructed Lic
  W_upper := by
    rw [weakeningZonesReconstructed_eq]
    exact Lic.W_upper
  C_upper := by
    rw [contractionZonesReconstructed_eq]
    exact Lic.C_upper

/-- The designated subexponential signature `(Z, ⪯, W_Lic, C_Lic)` carried directly by `Lic`. -/
@[expose]
def designatedSignature (Lic : ZoneDiscipline Z C) : SubexpSignature Z where
  preorder := Lic.preorder
  W := Lic.W
  C := Lic.C
  W_upper := Lic.W_upper
  C_upper := Lic.C_upper

/-- Faithful reconstruction of the structural signature:
`W^disc_Lic = W_Lic`, `C^diag_Lic = C_Lic`, and `Σ_Lic = (Z, ⪯, W_Lic, C_Lic)`
(`thm:recovery`). -/
theorem faithful_reconstruction (Lic : ZoneDiscipline Z C) :
    weakeningZonesReconstructed Lic = Lic.W ∧
    contractionZonesReconstructed Lic = Lic.C ∧
    extractedSignature Lic = designatedSignature Lic :=
  ⟨weakeningZonesReconstructed_eq Lic, contractionZonesReconstructed_eq Lic,
    SubexpSignature.ext rfl (weakeningZonesReconstructed_eq Lic)
      (contractionZonesReconstructed_eq Lic)⟩

/-- Corollary (`cor:no-loss`): the weakening and contraction zones of `Σ_Lic` coincide
exactly with the zones in which `Lic` designates discard and diagonal families. -/
theorem extractedSignature_no_loss (Lic : ZoneDiscipline Z C) (z : Z) :
    (z ∈ (extractedSignature Lic).W ↔ z ∈ Lic.W) ∧
    (z ∈ (extractedSignature Lic).C ↔ z ∈ Lic.C) := by
  have h := (faithful_reconstruction Lic).2.2
  exact ⟨by rw [h]; rfl, by rw [h]; rfl⟩

end Recovery

end Papers.arxiv_2603_28946
