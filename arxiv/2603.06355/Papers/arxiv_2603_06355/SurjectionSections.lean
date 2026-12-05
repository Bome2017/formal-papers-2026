module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Fløystad, "The five-sequence of
   adjoints for combinatorial simplicial complexes", arXiv:2603.06355,
   https://arxiv.org/abs/2603.06355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06355.Surjections

/-!
# Supports, Co-Supports, Sections, and Example 8.13 for Surjective Vertex Maps

Formalization of Section 8.3 (and Erratum #5) of Gunnar Fløystad, *"The five-sequence of
adjoints for combinatorial simplicial complexes"* (`arXiv:2603.06355`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Supports and co-supports**: `complexSupport` and `complexCosupport`, Alexander duality laws
   `complexSupport_alexanderDual` and `complexCosupport_alexanderDual`, and functorial images
   `complexSupport_scBangBang` and `complexCosupport_scIBangIBang`.
2. **Minimal-support, middle, and maximal-cosupport sections**: face bijection
   `faceScBangBangSectionEquiv`, minimal-support characterization
   (`exists_section_scBangBang_iff_injOn_support`, `exists_section_scBangBang_iff_minimal_support`),
   sandwich `scStarStar_section_between`, facet and co-facet bijections
   (`facetsScStarStarSectionEquiv`, `cofacetsScStarStarSectionEquiv`), non-face bijection
   `nonfaceScIBangIBangSectionEquiv`, and maximal-cosupport characterization
   `exists_section_scIBangIBang_iff_maximal_cosupport`.
3. **Example 8.13 and Erratum #5**: `Ex813B`, `Ex813A`, `ex813Map`, `erratum5_printed_example`,
   and `example8_13_repaired`.

## Main declarations & source correspondence (`AdjSC.tex`, `arXiv:2603.06355`)

- Section 8.3: `complexSupport`, `complexCosupport`, `complexSupport_alexanderDual`,
  `complexCosupport_alexanderDual`, `complexSupport_scBangBang`, `complexCosupport_scIBangIBang`,
  `faceScBangBangSectionEquiv`, `exists_section_scBangBang_iff_injOn_support`,
  `exists_section_scBangBang_iff_minimal_support`, `scStarStar_section_between`,
  `scStarStar_section_eq_coneOn`, `facetsScStarStarSectionEquiv`,
  `cofacetsScStarStarSectionEquiv`, `scIBangIBang_section_eq_sup_coneOn`,
  `nonfaceScIBangIBangSectionEquiv`, `exists_section_scIBangIBang_iff_maximal_cosupport`.
- Example 8.13 & Erratum #5: `Ex813B`, `Ex813A`, `ex813Map`, `ex813Map_surjective`, `ex813Y`,
  `ex813XPrinted`, `ex813XRepaired`, `erratum5_printed_example`, `example8_13_repaired`.

## Formalization Notes

- Erratum #5 (Section 8.3, Example 8.13): with printed second facet $\{b,r_1,x,y\}$, $\{b,r_1\}$
  is a face and $\{r_2,x,y\}$ is already a non-face; replacing $\{b,r_1,x,y\}$ by $\{b,r_2,x,y\}$
  restores the printed co-facets and $\mathrm{core}_f(X) = Y$.
-/

@[expose] public section

namespace Papers.arxiv_2603_06355

/-! ### Section 8.3: Supports, co-supports, sections, Example 8.13, and Erratum #5 -/

section SupportsAndSections

variable {A B : Type*}

/-- Vertex support of `X : LowerSet (Set A)`: all `a : A` with `{a} ∈ X`. -/
def complexSupport (X : LowerSet (Set A)) : Set A := {a : A | ({a} : Set A) ∈ X}
/-- Definitional formula for `complexSupport`. -/
theorem complexSupport_def (X : LowerSet (Set A)) :
    complexSupport X = {a : A | ({a} : Set A) ∈ X} := rfl
/-- Membership criterion for `complexSupport X`. -/
@[simp, grind =] theorem mem_complexSupport_iff {X : LowerSet (Set A)} {a : A} :
    a ∈ complexSupport X ↔ ({a} : Set A) ∈ X := Iff.rfl
/-- Every face of `X` is contained in `complexSupport X`. -/
theorem subset_complexSupport_of_mem {X : LowerSet (Set A)} {D : Set A} (hD : D ∈ X) :
    D ⊆ complexSupport X :=
  fun _ ha ↦ X.lower (Set.singleton_subset_iff.mpr ha) hD
/-- `complexSupport` is monotone. -/
theorem complexSupport_mono : Monotone (complexSupport : LowerSet (Set A) → Set A) :=
  fun _ _ h _ ha ↦ h ha
/-- `complexSupport ⊥ = ∅` and `complexSupport ⊤ = univ`. -/
@[simp] theorem complexSupport_bot : complexSupport (⊥ : LowerSet (Set A)) = ∅ := rfl
@[simp] theorem complexSupport_top : complexSupport (⊤ : LowerSet (Set A)) = Set.univ := rfl

/-- Co-support of `X : LowerSet (Set A)`: all `a : A` with `{a}ᶜ ∈ X`. -/
def complexCosupport (X : LowerSet (Set A)) : Set A := {a : A | ({a} : Set A)ᶜ ∈ X}
/-- Definitional formula for `complexCosupport`. -/
theorem complexCosupport_def (X : LowerSet (Set A)) :
    complexCosupport X = {a : A | ({a} : Set A)ᶜ ∈ X} := rfl
/-- Membership criterion for `complexCosupport X`. -/
@[simp, grind =] theorem mem_complexCosupport_iff {X : LowerSet (Set A)} {a : A} :
    a ∈ complexCosupport X ↔ ({a} : Set A)ᶜ ∈ X := Iff.rfl
/-- `complexCosupport` is monotone. -/
theorem complexCosupport_mono : Monotone (complexCosupport : LowerSet (Set A) → Set A) :=
  fun _ _ h _ ha ↦ h ha
/-- `complexCosupport ⊥ = ∅` and `complexCosupport ⊤ = univ`. -/
@[simp] theorem complexCosupport_bot : complexCosupport (⊥ : LowerSet (Set A)) = ∅ := rfl
@[simp] theorem complexCosupport_top : complexCosupport (⊤ : LowerSet (Set A)) = Set.univ := rfl

/-- `complexSupport X.alexanderDual = (complexCosupport X)ᶜ`. -/
@[simp, grind =] theorem complexSupport_alexanderDual (X : LowerSet (Set A)) :
    complexSupport X.alexanderDual = (complexCosupport X)ᶜ := by
  ext a; simp [LowerSet.mem_alexanderDual_iff]
/-- `complexCosupport X.alexanderDual = (complexSupport X)ᶜ`. -/
@[simp, grind =] theorem complexCosupport_alexanderDual (X : LowerSet (Set A)) :
    complexCosupport X.alexanderDual = (complexSupport X)ᶜ := by
  ext a; simp [LowerSet.mem_alexanderDual_iff]

/-- Support of `scBangBang f X` equals `f '' complexSupport X`. -/
@[simp] theorem complexSupport_scBangBang (f : A → B) (X : LowerSet (Set A)) :
    complexSupport (scBangBang f X) = f '' complexSupport X := by
  ext b; simp only [mem_complexSupport_iff, mem_scBangBang_iff, Set.mem_image]
  exact ⟨fun ⟨D, hDX, hsub⟩ ↦ let ⟨a, haD, ha⟩ := hsub (Set.mem_singleton b);
      ⟨a, subset_complexSupport_of_mem hDX haD, ha⟩, fun ⟨a, ha, ha'⟩ ↦ ⟨{a}, ha, by simp [ha']⟩⟩

/-- Co-support of `scIBangIBang f X` equals `setCore f (complexCosupport X)`. -/
@[simp] theorem complexCosupport_scIBangIBang (f : A → B) (X : LowerSet (Set A)) :
    complexCosupport (scIBangIBang f X) = setCore f (complexCosupport X) := by
  have h := complexSupport_scBangBang f X.alexanderDual
  rw [scBangBang_alexanderDual, complexSupport_alexanderDual, complexSupport_alexanderDual,
    ← setBang_apply, ← compl_setCore] at h
  exact compl_inj_iff.mp h

/-- Face bijection `{D // D ∈ scBangBang s Y} ≃ {C // C ∈ Y}` for injective `s : B → A`. -/
def faceScBangBangSectionEquiv {s : B → A} (hs : Function.Injective s) (Y : LowerSet (Set B)) :
    {D : Set A // D ∈ scBangBang s Y} ≃ {C : Set B // C ∈ Y} where
  toFun D := ⟨s ⁻¹' D.1, by
    obtain ⟨C, hCY, hCD⟩ := (mem_scBangBang_iff_eq s Y D.1).mp D.2
    rwa [← hCD, hs.preimage_image]⟩
  invFun C := ⟨s '' C.1, (mem_scBangBang_iff_eq s Y (s '' C.1)).mpr ⟨C.1, C.2, rfl⟩⟩
  left_inv D := Subtype.ext (by
    obtain ⟨C, _, hCD⟩ := (mem_scBangBang_iff_eq s Y D.1).mp D.2
    change s '' (s ⁻¹' D.1) = D.1; rw [← hCD, hs.preimage_image])
  right_inv C := Subtype.ext (hs.preimage_image C.1)
/-- Evaluation of `faceScBangBangSectionEquiv hs Y`. -/
@[simp, grind =] theorem faceScBangBangSectionEquiv_apply {s : B → A} (hs : Function.Injective s)
    (Y : LowerSet (Set B)) (D : {D : Set A // D ∈ scBangBang s Y}) :
    (faceScBangBangSectionEquiv hs Y D).1 = s ⁻¹' D.1 := rfl
/-- Evaluation of `(faceScBangBangSectionEquiv hs Y).symm`. -/
@[simp, grind =] theorem faceScBangBangSectionEquiv_symm_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B)) (C : {C : Set B // C ∈ Y}) :
    ((faceScBangBangSectionEquiv hs Y).symm C).1 = s '' C.1 := rfl

/-- For a surjection `f`, `X = scBangBang s Y` for some section `s` of `f` iff `scBangBang f X = Y`
and `f` is injective on `complexSupport X`. -/
theorem exists_section_scBangBang_iff_injOn_support {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (X : LowerSet (Set A)) :
    (∃ s : B → A, Function.RightInverse s f ∧ X = scBangBang s Y) ↔
      scBangBang f X = Y ∧ Set.InjOn f (complexSupport X) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by rw [← scBangBang_comp_apply, show f ∘ s = id from funext hs, scBangBang_id]; rfl, ?_⟩
    rw [complexSupport_scBangBang]; rintro _ ⟨b₁, _, rfl⟩ _ ⟨b₂, _, rfl⟩ heq
    rw [hs b₁, hs b₂] at heq; rw [heq]
  · rintro ⟨hXY, hinj⟩
    classical
    choose s hsf hs_mem using (fun b : B ↦ if hb : b ∈ f '' complexSupport X then
      let ⟨a, ha, hab⟩ := hb; ⟨a, hab, fun _ ↦ ha⟩
      else let ⟨a, ha⟩ := hf b; ⟨a, ha, fun h ↦ absurd h hb⟩ :
      ∀ b : B, ∃ a : A, f a = b ∧ (b ∈ f '' complexSupport X → a ∈ complexSupport X))
    have hs_fa : ∀ a ∈ complexSupport X, s (f a) = a := fun a ha ↦
      hinj (hs_mem (f a) ⟨a, ha, rfl⟩) ha (hsf (f a))
    have himg : ∀ D ∈ X, s '' (f '' D) = D := fun D hD ↦ Set.ext fun a ↦
      ⟨fun ⟨_, ⟨x, hxD, rfl⟩, hx⟩ ↦ hx ▸ (hs_fa x (subset_complexSupport_of_mem hD hxD)).symm ▸ hxD,
        fun haD ↦ ⟨f a, ⟨a, haD, rfl⟩, hs_fa a (subset_complexSupport_of_mem hD haD)⟩⟩
    refine ⟨s, hsf, SetLike.ext fun D ↦ ?_⟩
    rw [mem_scBangBang_iff_eq]
    refine ⟨fun hD ↦ ⟨f '' D, hXY ▸ (mem_scBangBang_iff_eq f X _).mpr ⟨D, hD, rfl⟩, himg D hD⟩,
      fun ⟨C, hCY, hCD⟩ ↦ ?_⟩
    obtain ⟨D', hD'X, rfl⟩ := (mem_scBangBang_iff_eq f X C).mp (hXY ▸ hCY)
    exact hCD ▸ (himg D' hD'X).symm ▸ hD'X

/-- For a surjection `f`, `X = scBangBang s Y` for some section `s` of `f` iff `scBangBang f X = Y`
and `complexSupport X` is inclusion-minimal among supports of `X'` with `scBangBang f X' = Y`. -/
theorem exists_section_scBangBang_iff_minimal_support {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (X : LowerSet (Set A)) :
    (∃ s : B → A, Function.RightInverse s f ∧ X = scBangBang s Y) ↔
      scBangBang f X = Y ∧
        Minimal (fun S ↦ ∃ X', scBangBang f X' = Y ∧ complexSupport X' = S)
          (complexSupport X) := by
  rw [exists_section_scBangBang_iff_injOn_support hf Y X]
  constructor
  · rintro ⟨hXY, hinj⟩
    refine ⟨hXY, ⟨X, hXY, rfl⟩, fun S ⟨X', hX'Y, hX'S⟩ hSX a ha ↦ ?_⟩
    obtain ⟨a', ha'X', hfa'⟩ : f a ∈ f '' complexSupport X' := by
      rw [← complexSupport_scBangBang, hX'Y, ← hXY, complexSupport_scBangBang]; exact ⟨a, ha, rfl⟩
    exact hX'S ▸ (hinj (hSX (hX'S ▸ ha'X')) ha hfa') ▸ ha'X'
  · rintro ⟨hXY, _, hmin⟩
    classical
    choose s hsf hs_mem using (fun b : B ↦ if hb : b ∈ complexSupport Y then by
        rw [← hXY, complexSupport_scBangBang] at hb
        obtain ⟨a, ha, hab⟩ := hb; exact ⟨a, hab, fun _ ↦ ha⟩
      else let ⟨a, ha⟩ := hf b; ⟨a, ha, fun h ↦ absurd h hb⟩ :
      ∀ b : B, ∃ a : A, f a = b ∧ (b ∈ complexSupport Y → a ∈ complexSupport X))
    have hX'Y : scBangBang f (scBangBang s Y) = Y := by
      rw [← scBangBang_comp_apply, show f ∘ s = id from funext hsf, scBangBang_id]; rfl
    have hsup : complexSupport X ⊆ complexSupport (scBangBang s Y) :=
      hmin ⟨scBangBang s Y, hX'Y, rfl⟩ (by
        rw [complexSupport_scBangBang]; rintro _ ⟨b, hb, rfl⟩; exact hs_mem b hb)
    rw [complexSupport_scBangBang] at hsup
    refine ⟨hXY, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_⟩
    obtain ⟨b₁, _, rfl⟩ := hsup ha₁; obtain ⟨b₂, _, rfl⟩ := hsup ha₂
    rw [hsf b₁, hsf b₂] at heq; rw [heq]

/-- For any section `s` of `f`, `scStarBang f Y ≤ scStarStar s Y ≤ scStarIBang f Y`. -/
theorem scStarStar_section_between {f : A → B} {s : B → A} (hs : Function.RightInverse s f)
    (Y : LowerSet (Set B)) :
    scStarBang f Y ≤ scStarStar s Y ∧ scStarStar s Y ≤ scStarIBang f Y :=
  (scStarStar_eq_iff f (scStarStar s Y) Y).mp (by
    rw [← scStarStar_comp_apply, show f ∘ s = id from funext hs, scStarStar_id]; rfl)

/-- For any `s : B → A`, `scStarStar s Y = coneOn s Y`. -/
theorem scStarStar_section_eq_coneOn (s : B → A) (Y : LowerSet (Set B)) :
    scStarStar s Y = coneOn s Y := rfl

/-- Facet bijection `(scStarStar s Y).facets ≃ Y.facets` for injective `s : B → A`. -/
def facetsScStarStarSectionEquiv {s : B → A} (hs : Function.Injective s) (Y : LowerSet (Set B)) :
    (scStarStar s Y).facets ≃ Y.facets where
  toFun F := ⟨s ⁻¹' F.1, by
    classical
    have hF := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp F.2)
    rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff]
    refine ⟨(mem_scStarStar_iff s Y F.1).mp hF.1, fun C hCY hsub ↦ ?_⟩
    have hmem : s '' C ∪ (Set.range s)ᶜ ∈ scStarStar s Y := by
      rw [mem_scStarStar_iff, Set.preimage_union, hs.preimage_image, Set.preimage_compl,
        Set.preimage_range, Set.compl_univ, Set.union_empty]; exact hCY
    have hFsub : F.1 ⊆ s '' C ∪ (Set.range s)ᶜ := fun a haF ↦ by
      by_cases ha : a ∈ Set.range s
      · obtain ⟨b, rfl⟩ := ha; exact Or.inl ⟨b, hsub haF, rfl⟩
      · exact Or.inr ha
    exact fun b hbC ↦ hF.2 hmem hFsub (Or.inl ⟨b, hbC, rfl⟩)⟩
  invFun S := ⟨s '' S.1 ∪ (Set.range s)ᶜ, by
    classical
    have hS := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp S.2)
    rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff]
    refine ⟨by rw [mem_scStarStar_iff, Set.preimage_union, hs.preimage_image, Set.preimage_compl,
        Set.preimage_range, Set.compl_univ, Set.union_empty]; exact hS.1, fun D hD hsub a haD ↦ ?_⟩
    have hpre : s ⁻¹' D ⊆ S.1 := hS.2 ((mem_scStarStar_iff s Y D).mp hD)
      fun b hbS ↦ hsub (Or.inl ⟨b, hbS, rfl⟩)
    by_cases ha : a ∈ Set.range s
    · obtain ⟨b, rfl⟩ := ha; exact Or.inl ⟨b, hpre haD, rfl⟩
    · exact Or.inr ha⟩
  left_inv F := Subtype.ext (by
    classical
    change s '' (s ⁻¹' F.1) ∪ (Set.range s)ᶜ = F.1
    have hF := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp F.2)
    have hcompl : (Set.range s)ᶜ ⊆ F.1 := Set.subset_union_right.trans (hF.2 (by
      rw [mem_scStarStar_iff, Set.preimage_union, Set.preimage_compl, Set.preimage_range,
        Set.compl_univ, Set.union_empty]; exact (mem_scStarStar_iff s Y F.1).mp hF.1)
      Set.subset_union_left)
    rw [Set.image_preimage_eq_inter_range]; ext a; by_cases ha : a ∈ Set.range s <;>
      simp [ha, @hcompl a])
  right_inv S := Subtype.ext (by
    change s ⁻¹' (s '' S.1 ∪ (Set.range s)ᶜ) = S.1
    rw [Set.preimage_union, hs.preimage_image, Set.preimage_compl, Set.preimage_range,
      Set.compl_univ, Set.union_empty])
/-- Evaluation of `facetsScStarStarSectionEquiv hs Y`. -/
@[simp, grind =] theorem facetsScStarStarSectionEquiv_apply {s : B → A} (hs : Function.Injective s)
    (Y : LowerSet (Set B)) (F : (scStarStar s Y).facets) :
    (facetsScStarStarSectionEquiv hs Y F).1 = s ⁻¹' F.1 := rfl
/-- Evaluation of `(facetsScStarStarSectionEquiv hs Y).symm`. -/
@[simp, grind =] theorem facetsScStarStarSectionEquiv_symm_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B)) (S : Y.facets) :
    ((facetsScStarStarSectionEquiv hs Y).symm S).1 = s '' S.1 ∪ (Set.range s)ᶜ := rfl

/-- Co-facet bijection between `scStarStar s Y` and `Y` for injective `s : B → A`. -/
def cofacetsScStarStarSectionEquiv {s : B → A} (hs : Function.Injective s) (Y : LowerSet (Set B)) :
    {M : Set A // IsCofacet (scStarStar s Y) M} ≃ {N : Set B // IsCofacet Y N} where
  toFun M := ⟨s ⁻¹' M.1, by
    rw [isCofacet_iff]
    refine ⟨(mem_scStarStar_iff s Y M.1).not.mp M.2.1, fun C hCY hsub b hbM ↦ ?_⟩
    obtain ⟨b', hb'C, hb'eq⟩ := M.2.2
      (show s '' C ∉ scStarStar s Y by rw [mem_scStarStar_iff, hs.preimage_image]; exact hCY)
      (Set.image_subset_iff.mpr hsub) hbM
    exact (hs hb'eq) ▸ hb'C⟩
  invFun N := ⟨s '' N.1, by
    rw [isCofacet_iff]
    exact ⟨by rw [mem_scStarStar_iff, hs.preimage_image]; exact N.2.1, fun D hD hsub ↦
      Set.image_subset_iff.mpr (N.2.2 ((mem_scStarStar_iff s Y D).not.mp hD)
        ((hs.preimage_image N.1) ▸ Set.preimage_mono hsub))⟩⟩
  left_inv M := Subtype.ext (by
    change s '' (s ⁻¹' M.1) = M.1
    rw [Set.image_preimage_eq_inter_range]
    exact Set.Subset.antisymm Set.inter_subset_left (M.2.2
      (show M.1 ∩ Set.range s ∉ scStarStar s Y by
        rw [mem_scStarStar_iff, Set.preimage_inter, Set.preimage_range, Set.inter_univ]
        exact (mem_scStarStar_iff s Y M.1).not.mp M.2.1) Set.inter_subset_left))
  right_inv N := Subtype.ext (hs.preimage_image N.1)
/-- Evaluation of `cofacetsScStarStarSectionEquiv hs Y`. -/
@[simp, grind =] theorem cofacetsScStarStarSectionEquiv_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B))
    (M : {M : Set A // IsCofacet (scStarStar s Y) M}) :
    (cofacetsScStarStarSectionEquiv hs Y M).1 = s ⁻¹' M.1 := rfl
/-- Evaluation of `(cofacetsScStarStarSectionEquiv hs Y).symm`. -/
@[simp, grind =] theorem cofacetsScStarStarSectionEquiv_symm_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B)) (N : {N : Set B // IsCofacet Y N}) :
    ((cofacetsScStarStarSectionEquiv hs Y).symm N).1 = s '' N.1 := rfl

/-- Join/boundary presentation for `scIBangIBang s Y` along injective `s : B → A`. -/
theorem scIBangIBang_section_eq_sup_coneOn {s : B → A} (hs : Function.Injective s)
    (Y : LowerSet (Set B)) :
    scIBangIBang s Y =
      scStarStar s Y ⊔ coneOn Subtype.val (simplexBoundary ↥(Set.range s)ᶜ) :=
  scIBangIBang_eq_of_injective hs Y

/-- Non-face bijection `{D // D ∉ scIBangIBang s Y} ≃ {C // C ∉ Y}` for injective `s : B → A`. -/
def nonfaceScIBangIBangSectionEquiv {s : B → A} (hs : Function.Injective s)
    (Y : LowerSet (Set B)) :
    {D : Set A // D ∉ scIBangIBang s Y} ≃ {C : Set B // C ∉ Y} where
  toFun D :=
    ⟨s ⁻¹' D.1, fun hmem ↦ D.2 ((mem_scIBangIBang_of_injective hs Y D.1).mpr (Or.inl hmem))⟩
  invFun C := ⟨s '' C.1 ∪ (Set.range s)ᶜ, fun hmem ↦ by
    rcases (mem_scIBangIBang_of_injective hs Y _).mp hmem with hpre | hnot
    · rw [Set.preimage_union, hs.preimage_image, Set.preimage_compl, Set.preimage_range,
        Set.compl_univ, Set.union_empty] at hpre; exact C.2 hpre
    · exact hnot Set.subset_union_right⟩
  left_inv D := Subtype.ext (by
    classical
    change s '' (s ⁻¹' D.1) ∪ (Set.range s)ᶜ = D.1
    have hcompl : (Set.range s)ᶜ ⊆ D.1 := by_contra fun hnot ↦
      D.2 ((mem_scIBangIBang_of_injective hs Y D.1).mpr (Or.inr hnot))
    rw [Set.image_preimage_eq_inter_range]; ext a; by_cases ha : a ∈ Set.range s <;>
      simp [ha, @hcompl a])
  right_inv C := Subtype.ext (by
    change s ⁻¹' (s '' C.1 ∪ (Set.range s)ᶜ) = C.1
    rw [Set.preimage_union, hs.preimage_image, Set.preimage_compl, Set.preimage_range,
      Set.compl_univ, Set.union_empty])
/-- Evaluation of `nonfaceScIBangIBangSectionEquiv hs Y`. -/
@[simp, grind =] theorem nonfaceScIBangIBangSectionEquiv_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B)) (D : {D : Set A // D ∉ scIBangIBang s Y}) :
    (nonfaceScIBangIBangSectionEquiv hs Y D).1 = s ⁻¹' D.1 := rfl
/-- Evaluation of `(nonfaceScIBangIBangSectionEquiv hs Y).symm`. -/
@[simp, grind =] theorem nonfaceScIBangIBangSectionEquiv_symm_apply {s : B → A}
    (hs : Function.Injective s) (Y : LowerSet (Set B)) (C : {C : Set B // C ∉ Y}) :
    ((nonfaceScIBangIBangSectionEquiv hs Y).symm C).1 = s '' C.1 ∪ (Set.range s)ᶜ := rfl

/-- For a surjection `f`, `X = scIBangIBang s Y` for some section `s` of `f` iff
`scIBangIBang f X = Y` and `complexCosupport X` is inclusion-maximal among co-supports of `X'`
with `scIBangIBang f X' = Y`. -/
theorem exists_section_scIBangIBang_iff_maximal_cosupport {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (X : LowerSet (Set A)) :
    (∃ s : B → A, Function.RightInverse s f ∧ X = scIBangIBang s Y) ↔
      scIBangIBang f X = Y ∧
        Maximal (fun S ↦ ∃ X', scIBangIBang f X' = Y ∧ complexCosupport X' = S)
          (complexCosupport X) := by
  have hdual_sec : (∃ s : B → A, Function.RightInverse s f ∧ X = scIBangIBang s Y) ↔
      (∃ s : B → A, Function.RightInverse s f ∧ X.alexanderDual = scBangBang s Y.alexanderDual) :=
    exists_congr fun _ ↦ and_congr_right fun _ ↦ by
      rw [← LowerSet.alexanderDual_inj, scBangBang_alexanderDual]
  rw [hdual_sec, exists_section_scBangBang_iff_minimal_support hf Y.alexanderDual X.alexanderDual]
  have hfiber : ∀ Z : LowerSet (Set A),
      scBangBang f Z.alexanderDual = Y.alexanderDual ↔ scIBangIBang f Z = Y :=
    fun Z ↦ by rw [scBangBang_alexanderDual, LowerSet.alexanderDual_inj]
  refine ⟨fun ⟨hXY, _, hmin⟩ ↦ ⟨(hfiber X).mp hXY, ⟨X, (hfiber X).mp hXY, rfl⟩,
      fun S ⟨X', hX'Y, hX'S⟩ hle ↦ ?_⟩,
    fun ⟨hXY, _, hmax⟩ ↦ ⟨(hfiber X).mpr hXY, ⟨X.alexanderDual, (hfiber X).mpr hXY, rfl⟩,
      fun T ⟨Z, hZY, hZT⟩ hle ↦ ?_⟩⟩
  · have hres := hmin ⟨X'.alexanderDual, (hfiber X').mpr hX'Y, rfl⟩ (by
      rw [complexSupport_alexanderDual, complexSupport_alexanderDual, hX'S]
      exact Set.compl_subset_compl.mpr hle)
    rw [complexSupport_alexanderDual, complexSupport_alexanderDual, hX'S] at hres
    exact Set.compl_subset_compl.mp hres
  · have hres := hmax ⟨Z.alexanderDual, by
        rw [← LowerSet.alexanderDual_inj, ← scBangBang_alexanderDual,
          LowerSet.alexanderDual_alexanderDual]; exact hZY, rfl⟩
      (by rw [complexCosupport_alexanderDual, hZT]; rw [complexSupport_alexanderDual] at hle
          exact Set.subset_compl_comm.mp hle)
    rw [complexCosupport_alexanderDual, hZT] at hres
    rw [complexSupport_alexanderDual]; exact Set.compl_subset_comm.mp hres

end SupportsAndSections

section Example813

/-- Five-element vertex set `{a, b, x, y, r}`. -/
inductive Ex813B : Type | a | b | x | y | r deriving DecidableEq

/-- Six-element vertex set `{a, b, x, y, r1, r2}`. -/
inductive Ex813A : Type | a | b | x | y | r1 | r2 deriving DecidableEq

/-- Surjection `Ex813A → Ex813B` identifying `r1` and `r2` to `r`. -/
def ex813Map : Ex813A → Ex813B
  | .a => .a | .b => .b | .x => .x | .y => .y | .r1 => .r | .r2 => .r

/-- `ex813Map` is surjective. -/
theorem ex813Map_surjective : Function.Surjective ex813Map := by
  rintro (_ | _ | _ | _ | _) <;> [exact ⟨.a, rfl⟩; exact ⟨.b, rfl⟩; exact ⟨.x, rfl⟩;
    exact ⟨.y, rfl⟩; exact ⟨.r1, rfl⟩]

/-- Simplicial complex `Y` on `Ex813B` with facets `{a,x,y}, {b,x,y}, {r,x}, {r,y}`. -/
def ex813Y : LowerSet (Set Ex813B) where
  carrier := {S : Set Ex813B | S ⊆ {.a, .x, .y} ∨ S ⊆ {.b, .x, .y} ∨ S ⊆ {.r, .x} ∨ S ⊆ {.r, .y}}
  lower' _ _ hsub := by
    rintro (h | h | h | h); exacts [Or.inl (hsub.trans h), Or.inr (Or.inl (hsub.trans h)),
      Or.inr (Or.inr (Or.inl (hsub.trans h))), Or.inr (Or.inr (Or.inr (hsub.trans h)))]

/-- Simplicial complex `X_printed` on `Ex813A` with facets
`{a,r1,x,y}, {b,r1,x,y}, {r1,r2,x}, {r1,r2,y}`. -/
def ex813XPrinted : LowerSet (Set Ex813A) where
  carrier := {S : Set Ex813A |
    S ⊆ {.a, .r1, .x, .y} ∨ S ⊆ {.b, .r1, .x, .y} ∨ S ⊆ {.r1, .r2, .x} ∨ S ⊆ {.r1, .r2, .y}}
  lower' _ _ hsub := by
    rintro (h | h | h | h); exacts [Or.inl (hsub.trans h), Or.inr (Or.inl (hsub.trans h)),
      Or.inr (Or.inr (Or.inl (hsub.trans h))), Or.inr (Or.inr (Or.inr (hsub.trans h)))]

/-- Repaired simplicial complex `X_repaired` on `Ex813A` with second facet `{b,r2,x,y}`. -/
def ex813XRepaired : LowerSet (Set Ex813A) where
  carrier := {S : Set Ex813A |
    S ⊆ {.a, .r1, .x, .y} ∨ S ⊆ {.b, .r2, .x, .y} ∨ S ⊆ {.r1, .r2, .x} ∨ S ⊆ {.r1, .r2, .y}}
  lower' _ _ hsub := by
    rintro (h | h | h | h); exacts [Or.inl (hsub.trans h), Or.inr (Or.inl (hsub.trans h)),
      Or.inr (Or.inr (Or.inl (hsub.trans h))), Or.inr (Or.inr (Or.inr (hsub.trans h)))]

private theorem ex813A_sub_ar1xy {S : Set Ex813A} : S ⊆ {.a, .r1, .x, .y} ↔ .b ∉ S ∧ .r2 ∉ S :=
  ⟨fun h ↦ ⟨fun hb ↦ by simpa using h hb, fun hr ↦ by simpa using h hr⟩,
    fun ⟨_, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813A_sub_br1xy {S : Set Ex813A} : S ⊆ {.b, .r1, .x, .y} ↔ .a ∉ S ∧ .r2 ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hr ↦ by simpa using h hr⟩,
    fun ⟨_, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813A_sub_br2xy {S : Set Ex813A} : S ⊆ {.b, .r2, .x, .y} ↔ .a ∉ S ∧ .r1 ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hr ↦ by simpa using h hr⟩,
    fun ⟨_, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813A_sub_r12x {S : Set Ex813A} : S ⊆ {.r1, .r2, .x} ↔ .a ∉ S ∧ .b ∉ S ∧ .y ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hb ↦ by simpa using h hb,
    fun hy ↦ by simpa using h hy⟩, fun ⟨_, _, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813A_sub_r12y {S : Set Ex813A} : S ⊆ {.r1, .r2, .y} ↔ .a ∉ S ∧ .b ∉ S ∧ .x ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hb ↦ by simpa using h hb,
    fun hx ↦ by simpa using h hx⟩, fun ⟨_, _, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813B_sub_axy {S : Set Ex813B} : S ⊆ {.a, .x, .y} ↔ .b ∉ S ∧ .r ∉ S :=
  ⟨fun h ↦ ⟨fun hb ↦ by simpa using h hb, fun hr ↦ by simpa using h hr⟩,
    fun ⟨_, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813B_sub_bxy {S : Set Ex813B} : S ⊆ {.b, .x, .y} ↔ .a ∉ S ∧ .r ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hr ↦ by simpa using h hr⟩,
    fun ⟨_, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813B_sub_rx {S : Set Ex813B} : S ⊆ {.r, .x} ↔ .a ∉ S ∧ .b ∉ S ∧ .y ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hb ↦ by simpa using h hb,
    fun hy ↦ by simpa using h hy⟩, fun ⟨_, _, _⟩ z _ ↦ by cases z <;> simp_all⟩
private theorem ex813B_sub_ry {S : Set Ex813B} : S ⊆ {.r, .y} ↔ .a ∉ S ∧ .b ∉ S ∧ .x ∉ S :=
  ⟨fun h ↦ ⟨fun ha ↦ by simpa using h ha, fun hb ↦ by simpa using h hb,
    fun hx ↦ by simpa using h hx⟩, fun ⟨_, _, _⟩ z _ ↦ by cases z <;> simp_all⟩

private theorem ex813XRepaired_mem (S : Set Ex813A) : S ∈ ex813XRepaired ↔
    (.b ∉ S ∧ .r2 ∉ S) ∨ (.a ∉ S ∧ .r1 ∉ S) ∨ (.a ∉ S ∧ .b ∉ S ∧ .y ∉ S) ∨
      (.a ∉ S ∧ .b ∉ S ∧ .x ∉ S) := by
  change (S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _) ↔ _
  rw [ex813A_sub_ar1xy, ex813A_sub_br2xy, ex813A_sub_r12x, ex813A_sub_r12y]

private theorem ex813Y_mem (S : Set Ex813B) : S ∈ ex813Y ↔
    (.b ∉ S ∧ .r ∉ S) ∨ (.a ∉ S ∧ .r ∉ S) ∨ (.a ∉ S ∧ .b ∉ S ∧ .y ∉ S) ∨
      (.a ∉ S ∧ .b ∉ S ∧ .x ∉ S) := by
  change (S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _) ↔ _
  rw [ex813B_sub_axy, ex813B_sub_bxy, ex813B_sub_rx, ex813B_sub_ry]

private theorem ex813_four_facets {α : Type*} {X : LowerSet (Set α)} {F₁ F₂ F₃ F₄ : Set α}
    (hmem : ∀ S, S ∈ X ↔ S ⊆ F₁ ∨ S ⊆ F₂ ∨ S ⊆ F₃ ∨ S ⊆ F₄)
    (hmax : ∀ F ∈ ({F₁, F₂, F₃, F₄} : Set (Set α)), ∀ F' ∈ ({F₁, F₂, F₃, F₄} : Set (Set α)),
      F ⊆ F' → F = F') (S : Set α) :
    X.IsFacet S ↔ S = F₁ ∨ S = F₂ ∨ S = F₃ ∨ S = F₄ := by
  rw [LowerSet.isFacet_iff]
  refine ⟨fun ⟨hS, hSmax⟩ ↦ ?_, fun hS ↦ ⟨(hmem S).mpr (by
      rcases hS with rfl | rfl | rfl | rfl <;> simp), fun D hD hSD ↦ ?_⟩⟩
  · rcases (hmem S).mp hS with h | h | h | h
    · exact Or.inl (Set.Subset.antisymm h (hSmax ((hmem _).mpr (Or.inl subset_rfl)) h))
    · exact Or.inr (Or.inl (Set.Subset.antisymm h
        (hSmax ((hmem _).mpr (Or.inr (Or.inl subset_rfl))) h)))
    · exact Or.inr (Or.inr (Or.inl (Set.Subset.antisymm h
        (hSmax ((hmem _).mpr (Or.inr (Or.inr (Or.inl subset_rfl)))) h))))
    · exact Or.inr (Or.inr (Or.inr (Set.Subset.antisymm h
        (hSmax ((hmem _).mpr (Or.inr (Or.inr (Or.inr subset_rfl)))) h))))
  · have hS' : S ∈ ({F₁, F₂, F₃, F₄} : Set (Set α)) := by simpa [or_assoc] using hS
    rcases (hmem D).mp hD with h | h | h | h
    exacts [(hmax S hS' F₁ (by simp) (hSD.trans h)) ▸ h,
      (hmax S hS' F₂ (by simp) (hSD.trans h)) ▸ h,
      (hmax S hS' F₃ (by simp) (hSD.trans h)) ▸ h,
      (hmax S hS' F₄ (by simp) (hSD.trans h)) ▸ h]

private theorem ex813_four_cofacets {α : Type*} {X : LowerSet (Set α)} {N₁ N₂ N₃ N₄ : Set α}
    (h₁ : IsCofacet X N₁) (h₂ : IsCofacet X N₂) (h₃ : IsCofacet X N₃) (h₄ : IsCofacet X N₄)
    (hcov : ∀ M : Set α, M ∉ X → N₁ ⊆ M ∨ N₂ ⊆ M ∨ N₃ ⊆ M ∨ N₄ ⊆ M) (M : Set α) :
    IsCofacet X M ↔ M = N₁ ∨ M = N₂ ∨ M = N₃ ∨ M = N₄ := by
  refine ⟨fun hM ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> assumption⟩
  rcases hcov M hM.1 with h | h | h | h
  exacts [Or.inl (Set.Subset.antisymm (hM.2 h₁.1 h) h),
    Or.inr (Or.inl (Set.Subset.antisymm (hM.2 h₂.1 h) h)),
    Or.inr (Or.inr (Or.inl (Set.Subset.antisymm (hM.2 h₃.1 h) h))),
    Or.inr (Or.inr (Or.inr (Set.Subset.antisymm (hM.2 h₄.1 h) h)))]

private theorem isCofacet_of_erase {α : Type*} {X : LowerSet (Set α)} {M : Set α}
    (hnot : M ∉ X) (her : ∀ x ∈ M, M \ {x} ∈ X) : IsCofacet X M :=
  isCofacet_iff.mpr ⟨hnot, fun _ hD hsub x hx ↦ by_contra fun hxD ↦
    hD (X.lower (Set.subset_sdiff_singleton hsub hxD) (her x hx))⟩

private theorem set_ne {α : Type*} (x : α) {S T : Set α} (hxS : x ∈ S) (hxT : x ∉ T) : S ≠ T :=
  fun h ↦ hxT (h ▸ hxS)

private theorem four_subtype_equiv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {a₁ a₂ a₃ a₄ : α} {b₁ b₂ b₃ b₄ : β}
    (hP : ∀ x, P x ↔ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄)
    (hQ : ∀ y, Q y ↔ y = b₁ ∨ y = b₂ ∨ y = b₃ ∨ y = b₄)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₁₄ : a₁ ≠ a₄)
    (ha₂₃ : a₂ ≠ a₃) (ha₂₄ : a₂ ≠ a₄) (ha₃₄ : a₃ ≠ a₄)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₁₄ : b₁ ≠ b₄)
    (hb₂₃ : b₂ ≠ b₃) (hb₂₄ : b₂ ≠ b₄) (hb₃₄ : b₃ ≠ b₄) :
    Nonempty (Subtype P ≃ Subtype Q) := by
  classical
  let g : α → Subtype Q := fun x ↦
    if x = a₁ then ⟨b₁, (hQ _).mpr (Or.inl rfl)⟩
    else if x = a₂ then ⟨b₂, (hQ _).mpr (Or.inr (Or.inl rfl))⟩
    else if x = a₃ then ⟨b₃, (hQ _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    else ⟨b₄, (hQ _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let k : β → Subtype P := fun y ↦
    if y = b₁ then ⟨a₁, (hP _).mpr (Or.inl rfl)⟩
    else if y = b₂ then ⟨a₂, (hP _).mpr (Or.inr (Or.inl rfl))⟩
    else if y = b₃ then ⟨a₃, (hP _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    else ⟨a₄, (hP _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  refine ⟨⟨fun x ↦ g x.1, fun y ↦ k y.1, fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩⟩
  · rcases (hP x.1).mp x.2 with h | h | h | h <;> simp [g, k, h, ha₁₂.symm, ha₁₃.symm,
      ha₁₄.symm, ha₂₃.symm, ha₂₄.symm, ha₃₄.symm, hb₁₂.symm, hb₁₃.symm, hb₁₄.symm,
      hb₂₃.symm, hb₂₄.symm, hb₃₄.symm]
  · rcases (hQ y.1).mp y.2 with h | h | h | h <;> simp [g, k, h, ha₁₂.symm, ha₁₃.symm,
      ha₁₄.symm, ha₂₃.symm, ha₂₄.symm, ha₃₄.symm, hb₁₂.symm, hb₁₃.symm, hb₁₄.symm,
      hb₂₃.symm, hb₂₄.symm, hb₃₄.symm]

/-- In `ex813XPrinted`, `{b, r1}` is a face (hence not a co-facet), `{r2, x, y}` is already a
non-face (hence `{r1, r2, x, y}` is not a co-facet), and the actual co-facets are
`{a, r2}`, `{b, r2}`, `{a, b}`, and `{r2, x, y}`. -/
theorem erratum5_printed_example :
    ({Ex813A.b, .r1} : Set Ex813A) ∈ ex813XPrinted ∧
      ¬ IsCofacet ex813XPrinted ({Ex813A.b, .r1} : Set Ex813A) ∧
      ({Ex813A.r2, .x, .y} : Set Ex813A) ∉ ex813XPrinted ∧
      ¬ IsCofacet ex813XPrinted ({Ex813A.r1, .r2, .x, .y} : Set Ex813A) ∧
      (∀ M : Set Ex813A, IsCofacet ex813XPrinted M ↔
        M = {.a, .r2} ∨ M = {.b, .r2} ∨ M = {.a, .b} ∨ M = {.r2, .x, .y}) := by
  have hmem : ∀ S : Set Ex813A, S ∈ ex813XPrinted ↔
      (.b ∉ S ∧ .r2 ∉ S) ∨ (.a ∉ S ∧ .r2 ∉ S) ∨ (.a ∉ S ∧ .b ∉ S ∧ .y ∉ S) ∨
        (.a ∉ S ∧ .b ∉ S ∧ .x ∉ S) := fun S ↦ by
    change (S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _ ∨ S ⊆ _) ↔ _
    rw [ex813A_sub_ar1xy, ex813A_sub_br1xy, ex813A_sub_r12x, ex813A_sub_r12y]
  have hbr1 : ({Ex813A.b, .r1} : Set Ex813A) ∈ ex813XPrinted :=
    (hmem _).mpr (Or.inr (Or.inl (by simp)))
  have hr2xy : ({Ex813A.r2, .x, .y} : Set Ex813A) ∉ ex813XPrinted := by simp [hmem]
  refine ⟨hbr1, fun h ↦ h.1 hbr1, hr2xy, fun h ↦ ?_, ex813_four_cofacets
    (isCofacet_of_erase (by simp [hmem]) fun _ hx ↦ (hmem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [hmem]) fun _ hx ↦ (hmem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [hmem]) fun _ hx ↦ (hmem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase hr2xy fun _ hx ↦ (hmem _).mpr (by
      rcases hx with rfl | rfl | rfl <;> simp)) fun M hM ↦ ?_⟩
  · have hle := h.2 hr2xy (by rintro z (rfl | rfl | rfl) <;> simp)
    exact absurd (hle (show Ex813A.r1 ∈ ({Ex813A.r1, .r2, .x, .y} : Set Ex813A) by simp)) (by simp)
  · simp only [hmem, Set.insert_subset_iff, Set.singleton_subset_iff] at hM ⊢; tauto

private theorem ex813XRepaired_scStarStar : scStarStar ex813Map ex813XRepaired = ex813Y :=
  SetLike.ext fun C ↦ by
    simp only [mem_scStarStar_iff, ex813XRepaired_mem, ex813Y_mem, Set.mem_preimage]; rfl

private theorem ex813XRepaired_isCofacet (M : Set Ex813A) :
    IsCofacet ex813XRepaired M ↔
      M = {.a, .r2} ∨ M = {.b, .r1} ∨ M = {.a, .b} ∨ M = {.r1, .r2, .x, .y} := by
  refine ex813_four_cofacets
    (isCofacet_of_erase (by simp [ex813XRepaired_mem]) fun _ hx ↦ (ex813XRepaired_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813XRepaired_mem]) fun _ hx ↦ (ex813XRepaired_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813XRepaired_mem]) fun _ hx ↦ (ex813XRepaired_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813XRepaired_mem]) fun _ hx ↦ (ex813XRepaired_mem _).mpr (by
      rcases hx with rfl | rfl | rfl | rfl <;> simp)) (fun N hN ↦ ?_) M
  simp only [ex813XRepaired_mem, Set.insert_subset_iff, Set.singleton_subset_iff] at hN ⊢; tauto

private theorem ex813Y_isCofacet (N : Set Ex813B) :
    IsCofacet ex813Y N ↔
      N = {.a, .r} ∨ N = {.b, .r} ∨ N = {.a, .b} ∨ N = {.r, .x, .y} := by
  refine ex813_four_cofacets
    (isCofacet_of_erase (by simp [ex813Y_mem]) fun _ hx ↦ (ex813Y_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813Y_mem]) fun _ hx ↦ (ex813Y_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813Y_mem]) fun _ hx ↦ (ex813Y_mem _).mpr (by
      rcases hx with rfl | rfl <;> simp))
    (isCofacet_of_erase (by simp [ex813Y_mem]) fun _ hx ↦ (ex813Y_mem _).mpr (by
      rcases hx with rfl | rfl | rfl <;> simp)) (fun M hM ↦ ?_) N
  simp only [ex813Y_mem, Set.insert_subset_iff, Set.singleton_subset_iff] at hM ⊢; tauto

/-- Repaired complex `ex813XRepaired`: `scStarStar ex813Map ex813XRepaired = ex813Y`, its facets
and co-facets biject with those of `ex813Y`, and the matching co-facets `{r1,r2,x,y}` (size 4)
and `{r,x,y}` (size 3) differ in cardinality. -/
theorem example8_13_repaired :
    scStarStar ex813Map ex813XRepaired = ex813Y ∧
      (∀ F : Set Ex813A, ex813XRepaired.IsFacet F ↔
        F = {.a, .r1, .x, .y} ∨ F = {.b, .r2, .x, .y} ∨ F = {.r1, .r2, .x} ∨
          F = {.r1, .r2, .y}) ∧
      (∀ M : Set Ex813A, IsCofacet ex813XRepaired M ↔
        M = {.a, .r2} ∨ M = {.b, .r1} ∨ M = {.a, .b} ∨ M = {.r1, .r2, .x, .y}) ∧
      (∀ S : Set Ex813B, ex813Y.IsFacet S ↔
        S = {.a, .x, .y} ∨ S = {.b, .x, .y} ∨ S = {.r, .x} ∨ S = {.r, .y}) ∧
      (∀ N : Set Ex813B, IsCofacet ex813Y N ↔
        N = {.a, .r} ∨ N = {.b, .r} ∨ N = {.a, .b} ∨ N = {.r, .x, .y}) ∧
      Nonempty (ex813XRepaired.facets ≃ ex813Y.facets) ∧
      Nonempty ({M : Set Ex813A // IsCofacet ex813XRepaired M} ≃
        {N : Set Ex813B // IsCofacet ex813Y N}) ∧
      Nat.card ({Ex813A.r1, .r2, .x, .y} : Set Ex813A) ≠
        Nat.card ({Ex813B.r, .x, .y} : Set Ex813B) := by
  have hYfac : ∀ S : Set Ex813B, ex813Y.IsFacet S ↔
      S = {.a, .x, .y} ∨ S = {.b, .x, .y} ∨ S = {.r, .x} ∨ S = {.r, .y} :=
    ex813_four_facets (fun _ ↦ Iff.rfl) (by
      rintro F (rfl | rfl | rfl | rfl) F' (rfl | rfl | rfl | rfl) hsub <;>
        first | rfl | (exfalso; simp_all [ex813B_sub_axy, ex813B_sub_bxy,
          ex813B_sub_rx, ex813B_sub_ry]))
  have hXfac : ∀ F : Set Ex813A, ex813XRepaired.IsFacet F ↔
      F = {.a, .r1, .x, .y} ∨ F = {.b, .r2, .x, .y} ∨ F = {.r1, .r2, .x} ∨
        F = {.r1, .r2, .y} :=
    ex813_four_facets (fun _ ↦ Iff.rfl) (by
      rintro F (rfl | rfl | rfl | rfl) F' (rfl | rfl | rfl | rfl) hsub <;>
        first | rfl | (exfalso; simp_all [ex813A_sub_ar1xy, ex813A_sub_br2xy,
          ex813A_sub_r12x, ex813A_sub_r12y]))
  have hFac : Nonempty (ex813XRepaired.facets ≃ ex813Y.facets) :=
    four_subtype_equiv (fun S ↦ by simpa [LowerSet.mem_facets_iff] using hXfac S)
      (fun S ↦ by simpa [LowerSet.mem_facets_iff] using hYfac S)
      (set_ne .a (by simp) (by simp)) (set_ne .a (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .b (by simp) (by simp))
      (set_ne .b (by simp) (by simp)) (set_ne .x (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .a (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .b (by simp) (by simp))
      (set_ne .b (by simp) (by simp)) (set_ne .x (by simp) (by simp))
  have hCof : Nonempty ({M : Set Ex813A // IsCofacet ex813XRepaired M} ≃
      {N : Set Ex813B // IsCofacet ex813Y N}) :=
    four_subtype_equiv ex813XRepaired_isCofacet ex813Y_isCofacet
      (set_ne .a (by simp) (by simp)) (set_ne .r2 (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .r1 (by simp) (by simp))
      (set_ne .b (by simp) (by simp)) (set_ne .a (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .r (by simp) (by simp))
      (set_ne .a (by simp) (by simp)) (set_ne .r (by simp) (by simp))
      (set_ne .b (by simp) (by simp)) (set_ne .a (by simp) (by simp))
  have he4A : ↥({Ex813A.r1, .r2, .x, .y} : Set Ex813A) ≃ Fin 4 :=
    ⟨fun | ⟨.r1, _⟩ => 0 | ⟨.r2, _⟩ => 1 | ⟨.x, _⟩ => 2 | ⟨.y, _⟩ => 3
         | ⟨.a, h⟩ => False.elim (by simp at h) | ⟨.b, h⟩ => False.elim (by simp at h),
      fun | 0 => ⟨.r1, by simp⟩ | 1 => ⟨.r2, by simp⟩ | 2 => ⟨.x, by simp⟩
          | 3 => ⟨.y, by simp⟩,
      fun ⟨z, hz⟩ ↦ by cases z <;> [simp at hz; simp at hz; rfl; rfl; rfl; rfl],
      fun i ↦ by fin_cases i <;> rfl⟩
  have he3B : ↥({Ex813B.r, .x, .y} : Set Ex813B) ≃ Fin 3 :=
    ⟨fun | ⟨.r, _⟩ => 0 | ⟨.x, _⟩ => 1 | ⟨.y, _⟩ => 2
         | ⟨.a, h⟩ => False.elim (by simp at h) | ⟨.b, h⟩ => False.elim (by simp at h),
      fun | 0 => ⟨.r, by simp⟩ | 1 => ⟨.x, by simp⟩ | 2 => ⟨.y, by simp⟩,
      fun ⟨z, hz⟩ ↦ by cases z <;> [simp at hz; simp at hz; rfl; rfl; rfl],
      fun i ↦ by fin_cases i <;> rfl⟩
  exact ⟨ex813XRepaired_scStarStar, hXfac, ex813XRepaired_isCofacet, hYfac, ex813Y_isCofacet,
    hFac, hCof,
    by rw [Nat.card_congr he4A, Nat.card_congr he3B, Nat.card_fin, Nat.card_fin]; decide⟩

end Example813

end Papers.arxiv_2603_06355
