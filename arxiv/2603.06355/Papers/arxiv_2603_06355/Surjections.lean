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

public import Papers.arxiv_2603_06355.AlexanderAndOps

/-!
# Surjective Vertex Maps, Lower and Upper `f`-Complexes, and Fiber Intervals

Formalization of Sections 8.1–8.2 (with Erratum #4) of Gunnar Fløystad, *"The five-sequence of
adjoints for combinatorial simplicial complexes"* (`arXiv:2603.06355`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); Section 8.3 (sections, supports, co-supports,
Example 8.13, and Erratum #5) continues in `Papers/arxiv_2603_06355/SurjectionSections.lean`:

1. **Core preimages, lower/upper `f`-complexes, ideals, and Erratum #4 (8.1)**: `coresLe`, fiberwise
   boundary and maximal-core facet characterizations, `IsLowerFComplex` vs. `IsLowerFFacetComplex`
   (finite equivalence and `erratum4_lowerFComplex_facet_counterexample`), `IsUpperFComplex`,
   `lowerFComplexOrderIso` and `upperFComplexOrderIso`, facet/co-facet bijections, and ideals of
   `scStarBang`, `scStarIBang`, and `LowerSet.Iic ∅`.
2. **Pushforward functors and fiber intervals for surjections (8.2)**: extremal characterizations,
   Stanley–Reisner ideal presentations (`coreFinset`, `monomialCore`), and adjoint fiber intervals.

## Main declarations & source correspondence (`AdjSC.tex`, `arXiv:2603.06355`)

- Section 8.1: `coresLe`,
  `mem_coresLe_iff_simplexBoundary`, `isFacet_coresLe_iff_maximal_setCore_eq`,
  `isFacet_coresLe_iff_existsUnique_notMem`, `exists_isFacet_coresLe_of_surjective`,
  `IsLowerFComplex`, `IsLowerFFacetComplex`, `isLowerFComplex_iff_isLowerFFacetComplex_of_finite`,
  `erratum4_lowerFComplex_facet_counterexample`, `IsUpperFComplex`, `lowerFComplexOrderIso`,
  `upperFComplexOrderIso`, `facetsScStarBangEquiv`, `cofacetsScStarIBangEquiv`,
  `scStarBang_eq_of_isLowerFComplex`, `stanleyReisnerIdeal_scStarBang_eq_iSup_prod_coordVarIdeal`,
  `stanleyReisnerIdeal_scStarIBang_eq_span_preimage`, `scStarBang_iic_empty`,
  `scStarIBang_iic_empty_eq_coresLe`, `stanleyReisnerIdeal_scStarIBang_iic_empty`.
- Section 8.2 (Prop. 8.8, Cor. 8.9, Cor. 8.10): `scBangBang_isLeast_lowerFComplex`,
  `scStarStar_isGreatest_lowerFComplex`, `scStarStar_isLeast_upperFComplex`,
  `scIBangIBang_isGreatest_upperFComplex`, `stanleyReisnerIdeal_scBangBang`,
  `stanleyReisnerIdeal_scStarStar_of_finite`, `coreFinset`, `monomialCore`,
  `stanleyReisnerIdeal_scIBangIBang_of_surjective`,
  `stanleyReisnerIdeal_scIBangIBang_eq_span_monomialCore_of_surjective`, `scStarStar_eq_iff`,
  `scStarBang_isGreatest_scBangBang_fiber`, `scStarIBang_isLeast_scIBangIBang_fiber`.

## Formalization Notes

- Erratum #4 (Section 8.1, Definition 8.1): characterizing lower $f$-complexes via facets fails on
  infinite vertex sets ($f : \mathbb{N} \to \mathrm{Unit}$, finite subsets of $\mathbb{N}$).
-/

@[expose] public section

namespace Papers.arxiv_2603_06355

/-! ### Section 8.1: `coresLe`, lower and upper `f`-complexes, and Erratum #4 -/

section CoresLe

variable {A B : Type*}

/-- Simplicial complex on `A` of all `D : Set A` with `setCore f D ⊆ C`. -/
def coresLe (f : A → B) (C : Set B) : LowerSet (Set A) where
  carrier := {D : Set A | setCore f D ⊆ C}
  lower' _ _ hD₁D₂ hD₂ := (setCore f).monotone hD₁D₂ |>.trans hD₂

/-- Explicit constructor formula for `coresLe`. -/
theorem coresLe_def (f : A → B) (C : Set B) :
    coresLe f C = ⟨{D : Set A | setCore f D ⊆ C},
      fun _ _ hD₁D₂ hD₂ ↦ (setCore f).monotone hD₁D₂ |>.trans hD₂⟩ := rfl
/-- Carrier set of `coresLe f C`. -/
@[simp, grind =] theorem coe_coresLe (f : A → B) (C : Set B) :
    (coresLe f C : Set (Set A)) = {D : Set A | setCore f D ⊆ C} := rfl
/-- Membership criterion for `coresLe f C`. -/
@[simp, grind =] theorem mem_coresLe_iff {f : A → B} {C : Set B} {D : Set A} :
    D ∈ coresLe f C ↔ setCore f D ⊆ C := Iff.rfl

/-- `D ∈ coresLe f C` iff `D ∩ f ⁻¹' {b}` lies in `simplexBoundary ↥(f ⁻¹' {b})` for `b ∉ C`. -/
theorem mem_coresLe_iff_simplexBoundary (f : A → B) (C : Set B) (D : Set A) :
    D ∈ coresLe f C ↔
      ∀ b : B, b ∉ C → {x : ↥(f ⁻¹' {b}) | x.1 ∈ D} ∈ simplexBoundary ↥(f ⁻¹' {b}) := by
  simp only [mem_coresLe_iff, mem_simplexBoundary_iff, ne_eq, Set.eq_univ_iff_forall]
  refine ⟨fun h b hb huniv ↦ hb (h ((mem_setCore_iff_preimage f D b).mpr fun a ha ↦ huniv ⟨a, ha⟩)),
    fun h b hbCore ↦ by_contra fun hbC ↦
      h b hbC fun ⟨a, ha⟩ ↦ (mem_setCore_iff_preimage f D b).mp hbCore ha⟩

/-- Facets of `coresLe f C` are maximal subsets `D : Set A` with `setCore f D = C`. -/
theorem isFacet_coresLe_iff_maximal_setCore_eq (f : A → B) (C : Set B) (D : Set A) :
    (coresLe f C).IsFacet D ↔ Maximal (fun D' ↦ setCore f D' = C) D := by
  rw [LowerSet.isFacet_iff]
  constructor
  · rintro ⟨hD, hmax⟩
    have hcore : setCore f D = C := Set.Subset.antisymm hD fun b hbC ↦ by_contra fun hbCore ↦ by
      have hsub : D ∪ f ⁻¹' {b} ∈ coresLe f C := fun b' hb' ↦ by
        by_cases hbb' : b' = b
        · exact hbb' ▸ hbC
        · refine hD ((mem_setCore_iff_preimage f D b').mpr fun a ha ↦ ?_)
          rcases (mem_setCore_iff_preimage f (D ∪ f ⁻¹' {b}) b').mp hb' ha with haD | hab
          · exact haD
          · exact absurd (Set.mem_preimage.mp hab) fun hfab ↦ hbb' (ha.symm.trans hfab)
      exact (mem_setCore_iff_preimage f D b).not.mp hbCore
        (Set.subset_union_right.trans (hmax hsub Set.subset_union_left))
    exact ⟨hcore, fun D' hD' hDD' ↦ hmax (mem_coresLe_iff.mpr hD'.le) hDD'⟩
  · rintro ⟨hD, hmax⟩
    exact ⟨mem_coresLe_iff.mpr hD.le, fun D' hD' hDD' ↦
      hmax (Set.Subset.antisymm (mem_coresLe_iff.mp hD') (hD ▸ (setCore f).monotone hDD')) hDD'⟩

/-- `(coresLe f C).IsFacet D` iff `f ⁻¹' C ⊆ D` and each fiber `f ⁻¹' {b}` (`b ∉ C`) omits a
unique element of `D`. -/
theorem isFacet_coresLe_iff_existsUnique_notMem (f : A → B) (C : Set B) (D : Set A) :
    (coresLe f C).IsFacet D ↔
      f ⁻¹' C ⊆ D ∧ ∀ b : B, b ∉ C → ∃! a : A, f a = b ∧ a ∉ D := by
  rw [isFacet_coresLe_iff_maximal_setCore_eq]
  constructor
  · rintro ⟨hcore, hmax⟩
    refine ⟨(gc_setStar_setCore f C D).mpr hcore.ge, fun b hbC ↦ ?_⟩
    obtain ⟨a, ha_pre, haD⟩ := Set.not_subset.mp
      ((mem_setCore_iff_preimage f D b).not.mp (hcore ▸ hbC))
    refine ⟨a, ⟨Set.mem_preimage.mp ha_pre, haD⟩, fun a' ⟨ha'f, ha'D⟩ ↦ by_contra fun hne ↦ ?_⟩
    have hcore_ins : setCore f (insert a' D) = C := by
      refine Set.Subset.antisymm (fun b' hb' ↦ ?_)
        (hcore ▸ (setCore f).monotone (Set.subset_insert a' D))
      by_cases hbb' : b' = b
      · rcases (mem_setCore_iff f (insert a' D) b').mp hb' a (hbb' ▸ ha_pre) with rfl | ha_in
        · exact absurd rfl hne
        · exact absurd ha_in haD
      · refine hcore ▸ (mem_setCore_iff f D b').mpr fun x hfx ↦ ?_
        rcases (mem_setCore_iff f (insert a' D) b').mp hb' x hfx with rfl | hxD
        · exact absurd (hfx.symm.trans ha'f) hbb'
        · exact hxD
    exact ha'D (hmax hcore_ins (Set.subset_insert a' D) (Set.mem_insert a' D))
  · rintro ⟨hpre, huniq⟩
    classical
    have hcore : setCore f D = C := Set.Subset.antisymm
      (fun b hb ↦ by_contra fun hbC ↦
        let ⟨_, ⟨hfa, haD⟩, _⟩ := huniq b hbC; haD ((mem_setCore_iff f D b).mp hb _ hfa))
      ((gc_setStar_setCore f C D).mp hpre)
    refine ⟨hcore, fun D' hD' hDD' x hxD' ↦ by_contra fun hxD ↦ ?_⟩
    have hfxC : f x ∉ C := fun h ↦ hxD (hpre h)
    obtain ⟨a, _, ha_uniq⟩ := huniq (f x) hfxC
    obtain rfl : x = a := ha_uniq x ⟨rfl, hxD⟩
    exact hfxC (hD' ▸ fun y hfy ↦
      if hyD : y ∈ D then hDD' hyD else ha_uniq y ⟨hfy, hyD⟩ ▸ hxD')

/-- When `f : A → B` is surjective, `coresLe f C` has a facet for every `C : Set B`. -/
theorem exists_isFacet_coresLe_of_surjective {f : A → B} (hf : Function.Surjective f)
    (C : Set B) : ∃ D : Set A, (coresLe f C).IsFacet D := by
  classical
  choose g hg using hf
  refine ⟨{a : A | f a ∈ C ∨ a ≠ g (f a)},
    (isFacet_coresLe_iff_existsUnique_notMem f C _).mpr ⟨fun _ ha ↦ Or.inl ha, fun b hbC ↦
      ⟨g b, ⟨hg b, fun h ↦ h.elim (fun hC ↦ hbC (hg b ▸ hC)) (· (congrArg g (hg b)).symm)⟩,
        fun _ ⟨hfa, haD⟩ ↦ by_contra fun hne ↦
          haD (Or.inr fun heq ↦ hne (heq.trans (congrArg g hfa)))⟩⟩⟩

end CoresLe

section LowerAndUpperFComplexes

variable {A B : Type*}

/-- `X : LowerSet (Set A)` is a lower `f`-complex if `D ∈ X → f ⁻¹' (f '' D) ∈ X`. -/
def IsLowerFComplex (f : A → B) (X : LowerSet (Set A)) : Prop :=
  ∀ ⦃D : Set A⦄, D ∈ X → f ⁻¹' (f '' D) ∈ X
/-- Definitional formula for `IsLowerFComplex`. -/
theorem isLowerFComplex_def (f : A → B) (X : LowerSet (Set A)) :
    IsLowerFComplex f X = (∀ ⦃D : Set A⦄, D ∈ X → f ⁻¹' (f '' D) ∈ X) := rfl
/-- Characterization of `IsLowerFComplex`. -/
@[simp, grind =] theorem isLowerFComplex_iff {f : A → B} {X : LowerSet (Set A)} :
    IsLowerFComplex f X ↔ ∀ ⦃D : Set A⦄, D ∈ X → f ⁻¹' (f '' D) ∈ X := Iff.rfl

/-- Every `scStarBang f Y` is a lower `f`-complex. -/
theorem isLowerFComplex_scStarBang (f : A → B) (Y : LowerSet (Set B)) :
    IsLowerFComplex f (scStarBang f Y) := fun D hD ↦
  (mem_scStarBang_iff f Y _).mpr (Y.lower (Set.image_preimage_subset f (f '' D))
    ((mem_scStarBang_iff f Y D).mp hD))

/-- For any lower `f`-complex `X`, `scStarBang f (scBangBang f X) = X`. -/
theorem scStarBang_scBangBang_of_isLowerFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsLowerFComplex f X) : scStarBang f (scBangBang f X) = X := by
  refine le_antisymm (fun D hD ↦ ?_) ((gc_scBangBang_scStarBang f).le_u_l X)
  obtain ⟨D', hD'X, hsub⟩ := (mem_scBangBang_iff f X _).mp ((mem_scStarBang_iff f _ D).mp hD)
  exact X.lower ((Set.subset_preimage_image f D).trans (Set.preimage_mono hsub)) (hX hD'X)

/-- For any lower `f`-complex `X`, `scStarBang f (scStarStar f X) = X`. -/
theorem scStarBang_scStarStar_of_isLowerFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsLowerFComplex f X) : scStarBang f (scStarStar f X) = X :=
  le_antisymm ((gc_scStarBang_scStarStar f).l_u_le X) fun _ hD ↦
    (mem_scStarBang_iff f _ _).mpr ((mem_scStarStar_iff f X _).mpr (hX hD))

/-- `X` is a lower `f`-complex iff it lies in the image of `scStarBang f`. -/
theorem isLowerFComplex_iff_exists_scStarBang (f : A → B) (X : LowerSet (Set A)) :
    IsLowerFComplex f X ↔ ∃ Y : LowerSet (Set B), scStarBang f Y = X :=
  ⟨fun hX ↦ ⟨scStarStar f X, scStarBang_scStarStar_of_isLowerFComplex hX⟩,
    fun ⟨Y, hY⟩ ↦ hY ▸ isLowerFComplex_scStarBang f Y⟩

/-- Facet-based condition: every facet `F` of `X` equals `f ⁻¹' (setCore f F)`. -/
def IsLowerFFacetComplex (f : A → B) (X : LowerSet (Set A)) : Prop :=
  ∀ ⦃F : Set A⦄, X.IsFacet F → F = f ⁻¹' (setCore f F)
/-- Definitional formula for `IsLowerFFacetComplex`. -/
theorem isLowerFFacetComplex_def (f : A → B) (X : LowerSet (Set A)) :
    IsLowerFFacetComplex f X = (∀ ⦃F : Set A⦄, X.IsFacet F → F = f ⁻¹' (setCore f F)) := rfl

/-- Fiber dichotomy characterization of `IsLowerFFacetComplex`: `F ∩ f ⁻¹' {b}` is `f ⁻¹' {b}`
or `∅` for every facet `F` and `b : B`. -/
theorem isLowerFFacetComplex_iff_inter_fiber (f : A → B) (X : LowerSet (Set A)) :
    IsLowerFFacetComplex f X ↔
      ∀ ⦃F : Set A⦄, X.IsFacet F → ∀ b : B,
        F ∩ f ⁻¹' {b} = f ⁻¹' {b} ∨ F ∩ f ⁻¹' {b} = ∅ := by
  constructor
  · intro h F hF b
    by_cases hb : b ∈ setCore f F
    · exact Or.inl (Set.inter_eq_right.mpr ((mem_setCore_iff_preimage f F b).mp hb))
    · refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun a ⟨haF, hab⟩ ↦ hb ?_)
      exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hab)) ▸
        Set.mem_preimage.mp ((h hF) ▸ haF)
  · intro h F hF
    refine Set.Subset.antisymm (fun a haF ↦ ?_)
      ((gc_setStar_setCore f (setCore f F) F).mpr subset_rfl)
    rcases h hF (f a) with hfull | hempty
    · exact (mem_setCore_iff_preimage f F (f a)).mpr (Set.inter_eq_right.mp hfull)
    · have hmem : a ∈ F ∩ f ⁻¹' {f a} := ⟨haF, rfl⟩
      rw [hempty] at hmem; exact False.elim hmem

/-- Every lower `f`-complex satisfies `IsLowerFFacetComplex`. -/
theorem IsLowerFComplex.to_isLowerFFacetComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsLowerFComplex f X) : IsLowerFFacetComplex f X := by
  intro F hF
  rw [LowerSet.isFacet_iff] at hF
  have heq : f ⁻¹' (f '' F) = F :=
    Set.Subset.antisymm (hF.2 (hX hF.1) (Set.subset_preimage_image f F))
      (Set.subset_preimage_image f F)
  refine Set.Subset.antisymm (fun a haF ↦ (mem_setCore_iff f F (f a)).mpr fun a' ha' ↦ ?_)
    ((gc_setStar_setCore f (setCore f F) F).mpr subset_rfl)
  exact heq ▸ Set.mem_preimage.mpr ⟨a, haF, ha'.symm⟩

/-- Over `[Finite A]`, `IsLowerFComplex` and `IsLowerFFacetComplex` are equivalent. -/
theorem isLowerFComplex_iff_isLowerFFacetComplex_of_finite [Finite A]
    (f : A → B) (X : LowerSet (Set A)) :
    IsLowerFComplex f X ↔ IsLowerFFacetComplex f X := by
  refine ⟨IsLowerFComplex.to_isLowerFFacetComplex, fun hfacet D hD ↦ ?_⟩
  obtain ⟨F, hDF, hF⟩ := LowerSet.exists_subset_isFacet hD
  have hFeq : F = f ⁻¹' (setCore f F) := hfacet hF
  refine X.lower (fun _ ha ↦ ?_) (LowerSet.isFacet_iff.mp hF).1
  obtain ⟨d, hdD, hfd⟩ := Set.mem_preimage.mp ha
  exact hFeq ▸ Set.mem_preimage.mpr (hfd ▸ Set.mem_preimage.mp (hFeq ▸ hDF hdD))

/-- Counterexample on `A = ℕ`, `B = Unit`, `f := fun _ ↦ ()`: the finite-subset complex
`X = {D : Set ℕ | D.Finite}` has no facets so `IsLowerFFacetComplex f X` holds vacuously, yet
`¬ IsLowerFComplex f X` and `X` is not in the range of `scStarBang f`. -/
theorem erratum4_lowerFComplex_facet_counterexample :
    let f : ℕ → Unit := fun _ ↦ ()
    let X : LowerSet (Set ℕ) := ⟨{D : Set ℕ | D.Finite}, fun _ _ hsub hfin ↦ hfin.subset hsub⟩
    Function.Surjective f ∧ IsLowerFFacetComplex f X ∧ ¬ IsLowerFComplex f X ∧
      ¬ ∃ Y : LowerSet (Set Unit), scStarBang f Y = X := by
  intro f X
  have hno_facet : ∀ F : Set ℕ, ¬ X.IsFacet F := fun F hF ↦ by
    obtain ⟨hFfin, hmax⟩ := LowerSet.isFacet_iff.mp hF
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset hFfin.toFinset
    exact (by simpa [Set.Finite.mem_toFinset] using hn : n ∉ F)
      (hmax (hFfin.insert n) (Set.subset_insert n F) (Set.mem_insert n F))
  have hnot_lower : ¬ IsLowerFComplex f X := fun hlow ↦
    Set.infinite_univ (by
      have hmem : f ⁻¹' (f '' ({0} : Set ℕ)) ∈ X := hlow (Set.finite_singleton 0)
      rwa [show f ⁻¹' (f '' ({0} : Set ℕ)) = Set.univ from Set.eq_univ_of_forall fun _ ↦
        ⟨0, rfl, rfl⟩] at hmem)
  exact ⟨fun u ↦ ⟨0, Subsingleton.elim _ u⟩, fun F hF ↦ False.elim (hno_facet F hF),
    hnot_lower, fun ⟨Y, hY⟩ ↦ hnot_lower (hY ▸ isLowerFComplex_scStarBang f Y)⟩

/-- `X : LowerSet (Set A)` is an upper `f`-complex if membership is invariant under `setCore f`. -/
def IsUpperFComplex (f : A → B) (X : LowerSet (Set A)) : Prop :=
  ∀ ⦃D D' : Set A⦄, D ∈ X → setCore f D' = setCore f D → D' ∈ X
/-- Definitional formula for `IsUpperFComplex`. -/
theorem isUpperFComplex_def (f : A → B) (X : LowerSet (Set A)) :
    IsUpperFComplex f X =
      (∀ ⦃D D' : Set A⦄, D ∈ X → setCore f D' = setCore f D → D' ∈ X) := rfl
/-- Characterization of `IsUpperFComplex`. -/
@[simp, grind =] theorem isUpperFComplex_iff {f : A → B} {X : LowerSet (Set A)} :
    IsUpperFComplex f X ↔ ∀ ⦃D D' : Set A⦄, D ∈ X → setCore f D' = setCore f D → D' ∈ X :=
  Iff.rfl

/-- Every `scStarIBang f Y` is an upper `f`-complex. -/
theorem isUpperFComplex_scStarIBang (f : A → B) (Y : LowerSet (Set B)) :
    IsUpperFComplex f (scStarIBang f Y) := fun _ _ hD hcore ↦
  (mem_scStarIBang_iff f Y _).mpr (hcore ▸ (mem_scStarIBang_iff f Y _).mp hD)

/-- For any upper `f`-complex `X`, `scStarIBang f (scStarStar f X) = X`. -/
theorem scStarIBang_scStarStar_of_isUpperFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsUpperFComplex f X) : scStarIBang f (scStarStar f X) = X := by
  refine le_antisymm (fun D hD ↦ hX ((mem_scStarStar_iff f X (setCore f D)).mp
    ((mem_scStarIBang_iff f _ D).mp hD)) ?_) ((gc_scStarStar_scStarIBang f).le_u_l X)
  rw [setCore_preimage, Set.union_eq_left.mpr (compl_range_subset_setCore f D)]

/-- For any upper `f`-complex `X`, `scStarIBang f (scIBangIBang f X) = X`. -/
theorem scStarIBang_scIBangIBang_of_isUpperFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsUpperFComplex f X) : scStarIBang f (scIBangIBang f X) = X :=
  le_antisymm ((gc_scStarIBang_scIBangIBang f).l_u_le X) fun _ hD ↦
    (mem_scStarIBang_iff f _ _).mpr ((mem_scIBangIBang_iff f X _).mpr fun _ hD' ↦ hX hD hD')

/-- `X` is an upper `f`-complex iff it lies in the image of `scStarIBang f`. -/
theorem isUpperFComplex_iff_exists_scStarIBang (f : A → B) (X : LowerSet (Set A)) :
    IsUpperFComplex f X ↔ ∃ Y : LowerSet (Set B), scStarIBang f Y = X :=
  ⟨fun hX ↦ ⟨scStarStar f X, scStarIBang_scStarStar_of_isUpperFComplex hX⟩,
    fun ⟨Y, hY⟩ ↦ hY ▸ isUpperFComplex_scStarIBang f Y⟩

/-- Alexander duality sends upper `f`-complexes to lower `f`-complexes. -/
theorem isUpperFComplex_iff_isLowerFComplex_alexanderDual (f : A → B) (X : LowerSet (Set A)) :
    IsUpperFComplex f X ↔ IsLowerFComplex f X.alexanderDual := by
  constructor
  · intro hX E hE
    rw [LowerSet.mem_alexanderDual_iff] at hE ⊢
    refine fun hmem ↦ hE (hX hmem ?_)
    simp only [setCore_eq_compl_image_compl, compl_compl, Set.image_preimage_eq_inter_range,
      Set.inter_eq_left.mpr (Set.image_subset_range f E)]
  · intro hdual D D' hD hcore
    by_contra hD'
    have hpre := hdual (show D'ᶜ ∈ X.alexanderDual by simpa using hD')
    have himg : f '' D'ᶜ = f '' Dᶜ := by
      rw [← setBang_apply, ← setBang_apply, ← compl_setCore, ← compl_setCore, hcore]
    rw [himg, LowerSet.mem_alexanderDual_iff] at hpre
    exact hpre (X.lower (Set.compl_subset_compl.mpr (Set.subset_preimage_image f Dᶜ))
      ((compl_compl D).symm ▸ hD))

/-- For a surjection `f : A → B`, `scStarStar f (scStarBang f Y) = Y`. -/
theorem scStarStar_scStarBang_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) : scStarStar f (scStarBang f Y) = Y :=
  SetLike.ext fun C ↦ by rw [mem_scStarStar_iff, mem_scStarBang_iff, hf.image_preimage C]

/-- For a surjection `f : A → B`, `scBangBang f (scStarBang f Y) = Y`. -/
theorem scBangBang_scStarBang_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) : scBangBang f (scStarBang f Y) = Y :=
  SetLike.ext fun C ↦ by
    rw [mem_scBangBang_iff_eq]
    exact ⟨fun ⟨D, hD, hDC⟩ ↦ hDC ▸ (mem_scStarBang_iff f Y D).mp hD,
      fun hC ↦ ⟨f ⁻¹' C, (mem_scStarBang_iff f Y _).mpr ((hf.image_preimage C).symm ▸ hC),
        hf.image_preimage C⟩⟩

/-- For a surjection `f : A → B`, `scStarStar f (scStarIBang f Y) = Y`. -/
theorem scStarStar_scStarIBang_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) : scStarStar f (scStarIBang f Y) = Y :=
  SetLike.ext fun C ↦ by
    rw [mem_scStarStar_iff, mem_scStarIBang_iff, setCore_preimage_eq_of_surjective hf C]

/-- For a surjection `f : A → B`, `scIBangIBang f (scStarIBang f Y) = Y`. -/
theorem scIBangIBang_scStarIBang_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) : scIBangIBang f (scStarIBang f Y) = Y :=
  SetLike.ext fun C ↦ by
    rw [mem_scIBangIBang_iff]
    refine ⟨fun h ↦ ?_, fun hC D hDC ↦ (mem_scStarIBang_iff f Y D).mpr (hDC ▸ hC)⟩
    have hmem := (mem_scStarIBang_iff f Y (f ⁻¹' C)).mp
      (h (f ⁻¹' C) (setCore_preimage_eq_of_surjective hf C))
    rwa [setCore_preimage_eq_of_surjective hf C] at hmem

/-- On any lower `f`-complex `X` along a surjection `f`, `scStarStar f X = scBangBang f X`. -/
theorem scStarStar_eq_scBangBang_of_isLowerFComplex {f : A → B} (hf : Function.Surjective f)
    {X : LowerSet (Set A)} (hX : IsLowerFComplex f X) :
    scStarStar f X = scBangBang f X := by
  conv_lhs => rw [← scStarBang_scStarStar_of_isLowerFComplex hX]
  rw [scStarStar_scStarBang_of_surjective hf, ← scBangBang_scStarBang_of_surjective hf
    (scStarStar f X), scStarBang_scStarStar_of_isLowerFComplex hX]

/-- On any upper `f`-complex `X` along a surjection `f`, `scStarStar f X = scIBangIBang f X`. -/
theorem scStarStar_eq_scIBangIBang_of_isUpperFComplex {f : A → B} (hf : Function.Surjective f)
    {X : LowerSet (Set A)} (hX : IsUpperFComplex f X) :
    scStarStar f X = scIBangIBang f X := by
  conv_lhs => rw [← scStarIBang_scStarStar_of_isUpperFComplex hX]
  rw [scStarStar_scStarIBang_of_surjective hf, ← scIBangIBang_scStarIBang_of_surjective hf
    (scStarStar f X), scStarIBang_scStarStar_of_isUpperFComplex hX]

/-- Order isomorphism between lower `f`-complexes on `A` and complexes on `B` for a surjection
`f : A → B`. -/
def lowerFComplexOrderIso {f : A → B} (hf : Function.Surjective f) :
    {X : LowerSet (Set A) // IsLowerFComplex f X} ≃o LowerSet (Set B) where
  toFun X := scStarStar f X.1
  invFun Y := ⟨scStarBang f Y, isLowerFComplex_scStarBang f Y⟩
  left_inv X := Subtype.ext (scStarBang_scStarStar_of_isLowerFComplex X.2)
  right_inv Y := scStarStar_scStarBang_of_surjective hf Y
  map_rel_iff' {X₁ X₂} := ⟨fun h ↦ by
    change X₁.1 ≤ X₂.1
    rw [← scStarBang_scStarStar_of_isLowerFComplex X₁.2,
      ← scStarBang_scStarStar_of_isLowerFComplex X₂.2]
    exact OrderHomClass.mono (scStarBang f) h, fun h ↦ OrderHomClass.mono (scStarStar f) h⟩
/-- Definitional formula for `lowerFComplexOrderIso`. -/
theorem lowerFComplexOrderIso_def {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsLowerFComplex f X}) :
    lowerFComplexOrderIso hf X = scStarStar f X.1 := rfl
/-- Evaluation of `lowerFComplexOrderIso hf`. -/
@[simp, grind =] theorem lowerFComplexOrderIso_apply {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsLowerFComplex f X}) :
    lowerFComplexOrderIso hf X = scStarStar f X.1 := rfl
/-- Evaluation of `(lowerFComplexOrderIso hf).symm` at `Y`. -/
@[simp, grind =] theorem lowerFComplexOrderIso_symm_apply {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) :
    (lowerFComplexOrderIso hf).symm Y = ⟨scStarBang f Y, isLowerFComplex_scStarBang f Y⟩ := rfl
/-- On lower `f`-complexes, `lowerFComplexOrderIso hf` agrees with `scBangBang f`. -/
theorem lowerFComplexOrderIso_apply_eq_scBangBang {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsLowerFComplex f X}) :
    lowerFComplexOrderIso hf X = scBangBang f X.1 :=
  scStarStar_eq_scBangBang_of_isLowerFComplex hf X.2

/-- Order isomorphism between upper `f`-complexes on `A` and complexes on `B` for a surjection
`f : A → B`. -/
def upperFComplexOrderIso {f : A → B} (hf : Function.Surjective f) :
    {X : LowerSet (Set A) // IsUpperFComplex f X} ≃o LowerSet (Set B) where
  toFun X := scStarStar f X.1
  invFun Y := ⟨scStarIBang f Y, isUpperFComplex_scStarIBang f Y⟩
  left_inv X := Subtype.ext (scStarIBang_scStarStar_of_isUpperFComplex X.2)
  right_inv Y := scStarStar_scStarIBang_of_surjective hf Y
  map_rel_iff' {X₁ X₂} := ⟨fun h ↦ by
    change X₁.1 ≤ X₂.1
    rw [← scStarIBang_scStarStar_of_isUpperFComplex X₁.2,
      ← scStarIBang_scStarStar_of_isUpperFComplex X₂.2]
    exact OrderHomClass.mono (scStarIBang f) h, fun h ↦ OrderHomClass.mono (scStarStar f) h⟩
/-- Definitional formula for `upperFComplexOrderIso`. -/
theorem upperFComplexOrderIso_def {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsUpperFComplex f X}) :
    upperFComplexOrderIso hf X = scStarStar f X.1 := rfl
/-- Evaluation of `upperFComplexOrderIso hf`. -/
@[simp, grind =] theorem upperFComplexOrderIso_apply {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsUpperFComplex f X}) :
    upperFComplexOrderIso hf X = scStarStar f X.1 := rfl
/-- Evaluation of `(upperFComplexOrderIso hf).symm` at `Y`. -/
@[simp, grind =] theorem upperFComplexOrderIso_symm_apply {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) :
    (upperFComplexOrderIso hf).symm Y = ⟨scStarIBang f Y, isUpperFComplex_scStarIBang f Y⟩ := rfl
/-- On upper `f`-complexes, `upperFComplexOrderIso hf` agrees with `scIBangIBang f`. -/
theorem upperFComplexOrderIso_apply_eq_scIBangIBang {f : A → B} (hf : Function.Surjective f)
    (X : {X : LowerSet (Set A) // IsUpperFComplex f X}) :
    upperFComplexOrderIso hf X = scIBangIBang f X.1 :=
  scStarStar_eq_scIBangIBang_of_isUpperFComplex hf X.2

/-- Facet bijection `Y.facets ≃ (scStarBang f Y).facets` for a surjection `f : A → B`. -/
def facetsScStarBangEquiv {f : A → B} (hf : Function.Surjective f) (Y : LowerSet (Set B)) :
    Y.facets ≃ (scStarBang f Y).facets where
  toFun S := ⟨f ⁻¹' S.1, by
    have hS := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp S.2)
    rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff]
    refine ⟨(mem_scStarBang_iff f Y _).mpr ((hf.image_preimage S.1).symm ▸ hS.1),
      fun D hD hsub ↦ (Set.subset_preimage_image f D).trans (Set.preimage_mono
        (hS.2 ((mem_scStarBang_iff f Y D).mp hD) ((hf.image_preimage S.1) ▸ Set.image_mono hsub)))⟩⟩
  invFun F := ⟨f '' F.1, by
    have hF := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp F.2)
    rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff]
    refine ⟨(mem_scStarBang_iff f Y F.1).mp hF.1, fun C hC hsub ↦ ?_⟩
    have hpre := hF.2 ((mem_scStarBang_iff f Y (f ⁻¹' C)).mpr ((hf.image_preimage C).symm ▸ hC))
      ((Set.subset_preimage_image f F.1).trans (Set.preimage_mono hsub))
    exact (hf.image_preimage C) ▸ Set.image_mono hpre⟩
  left_inv S := Subtype.ext (hf.image_preimage S.1)
  right_inv F := Subtype.ext (by
    have hF := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp F.2)
    exact Set.Subset.antisymm (hF.2 (isLowerFComplex_scStarBang f Y hF.1)
      (Set.subset_preimage_image f F.1)) (Set.subset_preimage_image f F.1))
/-- Evaluation of `facetsScStarBangEquiv hf Y`. -/
@[simp, grind =] theorem facetsScStarBangEquiv_apply {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (S : Y.facets) :
    (facetsScStarBangEquiv hf Y S).1 = f ⁻¹' S.1 := rfl
/-- Evaluation of `(facetsScStarBangEquiv hf Y).symm`. -/
@[simp, grind =] theorem facetsScStarBangEquiv_symm_apply {f : A → B}
    (hf : Function.Surjective f) (Y : LowerSet (Set B)) (F : (scStarBang f Y).facets) :
    ((facetsScStarBangEquiv hf Y).symm F).1 = f '' F.1 := rfl

/-- Co-facet bijection between `Y` and `scStarIBang f Y` for a surjection `f : A → B`. -/
def cofacetsScStarIBangEquiv {f : A → B} (hf : Function.Surjective f) (Y : LowerSet (Set B)) :
    {N : Set B // IsCofacet Y N} ≃ {M : Set A // IsCofacet (scStarIBang f Y) M} where
  toFun N := ⟨f ⁻¹' N.1, by
    rw [isCofacet_iff]
    refine ⟨by rw [mem_scStarIBang_iff, setCore_preimage_eq_of_surjective hf]; exact N.2.1,
      fun D hD hDN ↦ (gc_setStar_setCore f N.1 D).mpr (N.2.2
        ((mem_scStarIBang_iff f Y D).not.mp hD)
        ((setCore_preimage_eq_of_surjective hf N.1) ▸ (setCore f).monotone hDN))⟩⟩
  invFun M := ⟨setCore f M.1, by
    rw [isCofacet_iff]
    refine ⟨(mem_scStarIBang_iff f Y M.1).not.mp M.2.1, fun C hC hMC ↦ ?_⟩
    have hM := M.2.2
      (by change f ⁻¹' C ∉ scStarIBang f Y
          rw [mem_scStarIBang_iff, setCore_preimage_eq_of_surjective hf]; exact hC)
      ((gc_setStar_setCore f C M.1).mpr hMC)
    exact (setCore_preimage_eq_of_surjective hf C) ▸ (setCore f).monotone hM⟩
  left_inv N := Subtype.ext (setCore_preimage_eq_of_surjective hf N.1)
  right_inv M := Subtype.ext (Set.Subset.antisymm
    ((gc_setStar_setCore f (setCore f M.1) M.1).mpr subset_rfl)
    (M.2.2 (by
      change f ⁻¹' (setCore f M.1) ∉ scStarIBang f Y
      rw [mem_scStarIBang_iff, setCore_preimage_eq_of_surjective hf]
      exact (mem_scStarIBang_iff f Y M.1).not.mp M.2.1)
      ((gc_setStar_setCore f (setCore f M.1) M.1).mpr subset_rfl)))
/-- Evaluation of `cofacetsScStarIBangEquiv hf Y`. -/
@[simp, grind =] theorem cofacetsScStarIBangEquiv_apply {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (N : {N : Set B // IsCofacet Y N}) :
    (cofacetsScStarIBangEquiv hf Y N).1 = f ⁻¹' N.1 := rfl
/-- Evaluation of `(cofacetsScStarIBangEquiv hf Y).symm`. -/
@[simp, grind =] theorem cofacetsScStarIBangEquiv_symm_apply {f : A → B}
    (hf : Function.Surjective f) (Y : LowerSet (Set B))
    (M : {M : Set A // IsCofacet (scStarIBang f Y) M}) :
    ((cofacetsScStarIBangEquiv hf Y).symm M).1 = setCore f M.1 := rfl

/-- If `X` is a lower `f`-complex with `scStarStar f X = Y`, then `scStarBang f Y = X`. -/
theorem scStarBang_eq_of_isLowerFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsLowerFComplex f X) (Y : LowerSet (Set B)) (hY : scStarStar f X = Y) :
    scStarBang f Y = X :=
  hY ▸ scStarBang_scStarStar_of_isLowerFComplex hX

/-- For a surjection `f : A → B`, `scStarBang f Y = X ↔ IsLowerFComplex f X ∧ scStarStar f X = Y`.
-/
theorem scStarBang_eq_iff_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (X : LowerSet (Set A)) :
    scStarBang f Y = X ↔ IsLowerFComplex f X ∧ scStarStar f X = Y :=
  ⟨by rintro rfl; exact ⟨isLowerFComplex_scStarBang f Y, scStarStar_scStarBang_of_surjective hf Y⟩,
    fun ⟨hX, hY⟩ ↦ scStarBang_eq_of_isLowerFComplex hX Y hY⟩

/-- If `X` is an upper `f`-complex with `scStarStar f X = Y`, then `scStarIBang f Y = X`. -/
theorem scStarIBang_eq_of_isUpperFComplex {f : A → B} {X : LowerSet (Set A)}
    (hX : IsUpperFComplex f X) (Y : LowerSet (Set B)) (hY : scStarStar f X = Y) :
    scStarIBang f Y = X :=
  hY ▸ scStarIBang_scStarStar_of_isUpperFComplex hX

/-- For a surjection `f : A → B`, `scStarIBang f Y = X ↔ IsUpperFComplex f X ∧ scStarStar f X = Y`.
-/
theorem scStarIBang_eq_iff_of_surjective {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) (X : LowerSet (Set A)) :
    scStarIBang f Y = X ↔ IsUpperFComplex f X ∧ scStarStar f X = Y :=
  ⟨by rintro rfl
      exact ⟨isUpperFComplex_scStarIBang f Y, scStarStar_scStarIBang_of_surjective hf Y⟩,
    fun ⟨hX, hY⟩ ↦ scStarIBang_eq_of_isUpperFComplex hX Y hY⟩

end LowerAndUpperFComplexes

section SurjectionIdeals

variable {A B k : Type*} [CommSemiring k]

private theorem mem_prod_coordVarIdeal_imp {S : B → Set A} {C : Finset B}
    {p : MvPolynomial A k} (hp : p ∈ ∏ b ∈ C, MvPolynomial.coordVarIdeal k (S b)) :
    ∀ m ∈ p.support, ∀ b ∈ C, ∃ a ∈ S b, a ∈ m.support := by
  classical
  induction C using Finset.induction generalizing p with
  | empty => exact fun _ _ _ hb ↦ absurd hb (Finset.notMem_empty _)
  | insert b₀ C hb₀ ih =>
    rw [Finset.prod_insert hb₀] at hp
    refine Submodule.mul_induction_on hp (fun x hx y hy m hm b hb ↦ ?_)
      (fun _ _ h₁ h₂ m hm b hb ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
        (h₁ m · b hb) (h₂ m · b hb))
    rw [MvPolynomial.mem_coordVarIdeal_iff] at hx
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul x y hm)
    have hsub₁ : ∀ a, a ∈ m₁.support → a ∈ (m₁ + m₂).support := fun a ha ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at *; omega
    have hsub₂ : ∀ a, a ∈ m₂.support → a ∈ (m₁ + m₂).support := fun a ha ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at *; omega
    rcases Finset.mem_insert.mp hb with rfl | hbC
    · obtain ⟨a, haS, ham₁⟩ := hx m₁ hm₁
      exact ⟨a, haS, hsub₁ a (Finsupp.mem_support_iff.mpr ham₁)⟩
    · obtain ⟨a, haS, ham₂⟩ := ih hy m₂ hm₂ b hbC; exact ⟨a, haS, hsub₂ a ham₂⟩

private theorem monomial_mem_prod_coordVarIdeal_of_subset {f : A → B} {C : Finset B}
    {m : A →₀ ℕ} (hsub : (C : Set B) ⊆ f '' (m.support : Set A)) :
    MvPolynomial.monomial m (1 : k) ∈ ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) := by
  classical
  choose g hg_supp hg_f using fun b : ↥(C : Set B) ↦ (hsub b.2 : ∃ a ∈ m.support, f a = b.1)
  let t : Finset A := C.attach.image g
  have ht_sub : t ⊆ m.support := fun a ha ↦
    let ⟨b, _, hb⟩ := Finset.mem_image.mp ha; hb ▸ hg_supp b
  have hprod_mem : MvPolynomial.squarefreeMonomial k t ∈
      ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) := by
    have hinj : ∀ b₁ ∈ C.attach, ∀ b₂ ∈ C.attach, g b₁ = g b₂ → b₁ = b₂ :=
      fun b₁ _ b₂ _ heq ↦ Subtype.ext (by rw [← hg_f b₁, ← hg_f b₂, heq])
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_image hinj,
      ← Finset.prod_attach C fun b ↦ MvPolynomial.coordVarIdeal k (f ⁻¹' {b})]
    refine Ideal.prod_mem_prod fun b _ ↦ ?_
    rw [MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span ⟨g b, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hg_f b)), rfl⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (MvPolynomial.finset_sum_single_one_le_iff.mpr
    (Finset.coe_subset.mpr ht_sub))
  have hdvd : MvPolynomial.squarefreeMonomial k t ∣ MvPolynomial.monomial m (1 : k) :=
    ⟨MvPolynomial.monomial d (1 : k), by
      rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, ← hd]⟩
  exact hdvd.choose_spec ▸ Ideal.mul_mem_right _ _ hprod_mem

/-- Membership criterion for `∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b})`. -/
theorem mem_prod_coordVarIdeal_preimage_iff (f : A → B) (C : Finset B) (p : MvPolynomial A k) :
    p ∈ ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) ↔
      ∀ m ∈ p.support, (C : Set B) ⊆ f '' (m.support : Set A) := by
  refine ⟨fun hp m hm b hb ↦ let ⟨a, ha, ham⟩ := mem_prod_coordVarIdeal_imp hp m hm b hb;
      ⟨a, ham, ha⟩, fun h ↦ ?_⟩
  rw [p.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  rw [← mul_one (p.coeff m), ← MvPolynomial.C_mul_monomial]
  exact Ideal.mul_mem_left _ _ (monomial_mem_prod_coordVarIdeal_of_subset (h m hm))

/-- Stanley–Reisner ideal of `scStarBang f Y` as the supremum of fiber product ideals over
finite non-faces `C` of `Y`. -/
theorem stanleyReisnerIdeal_scStarBang_eq_iSup_prod_coordVarIdeal (f : A → B)
    (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarBang f Y) =
      ⨆ (C : Finset B) (_ : (C : Set B) ∉ Y),
        ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun C hCY p hp ↦ by
    rw [MvPolynomial.mem_stanleyReisnerIdeal_iff]
    exact fun m hm hmem ↦ hCY (Y.lower ((mem_prod_coordVarIdeal_preimage_iff f C p).mp hp m hm)
      ((mem_scStarBang_iff f Y m.support).mp hmem)))
  rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  have hCY : ((D.image f : Finset B) : Set B) ∉ Y := by
    simpa using (mem_scStarBang_iff f Y D).not.mp hD
  refine le_iSup₂ (f := fun (C : Finset B) (_ : (C : Set B) ∉ Y) ↦
    ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b})) (D.image f) hCY ?_
  rw [mem_prod_coordVarIdeal_preimage_iff]
  intro m hm
  have hmem : MvPolynomial.squarefreeMonomial k D ∈
      Ideal.span {MvPolynomial.squarefreeMonomial k D} := Ideal.subset_span rfl
  rw [← varProductIdeal_def, mem_varProductIdeal_iff] at hmem
  simpa [Finset.coe_image] using Set.image_mono (hmem m hm)

/-- Over `[Nontrivial k]`, Stanley–Reisner ideal of `scStarBang f Y` indexed by
`squarefreeMonomial k C ∈ stanleyReisnerIdeal k Y`. -/
theorem stanleyReisnerIdeal_scStarBang_eq_iSup_prod_coordVarIdeal_of_nontrivial [Nontrivial k]
    (f : A → B) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarBang f Y) =
      ⨆ (C : Finset B)
          (_ : MvPolynomial.squarefreeMonomial k C ∈ MvPolynomial.stanleyReisnerIdeal k Y),
        ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) := by
  rw [stanleyReisnerIdeal_scStarBang_eq_iSup_prod_coordVarIdeal]
  exact iSup_congr fun C ↦ by rw [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff]

/-- Over `[Finite A]`, `squarefreeMonomial k` of `f ⁻¹' C` factors as a product over `C`. -/
theorem squarefreeMonomial_preimage_eq_prod [Finite A] (f : A → B) (C : Finset B) :
    MvPolynomial.squarefreeMonomial k ((f ⁻¹' (C : Set B)).toFinite.toFinset) =
      ∏ b ∈ C, MvPolynomial.squarefreeMonomial k ((f ⁻¹' {b}).toFinite.toFinset) := by
  classical
  have hbi : (f ⁻¹' (C : Set B)).toFinite.toFinset =
      C.biUnion fun b ↦ (f ⁻¹' {b}).toFinite.toFinset := by
    ext a; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe,
      Finset.mem_biUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨f a, h, rfl⟩, fun ⟨_, hb, hfa⟩ ↦ hfa ▸ hb⟩
  have hdisj : (C : Set B).PairwiseDisjoint fun b ↦ (f ⁻¹' {b}).toFinite.toFinset :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha₁ ha₂
      exact hne (ha₁.symm.trans ha₂)
  rw [hbi, MvPolynomial.squarefreeMonomial_def, Finset.prod_biUnion hdisj]
  simp only [MvPolynomial.squarefreeMonomial_def]

/-- Over `[Finite A] [Finite B]`, Stanley–Reisner ideal of `scStarIBang f Y` is spanned by
`squarefreeMonomial k ((f ⁻¹' (C : Set B)).toFinite.toFinset)` for `(C : Set B) ∉ Y`. -/
theorem stanleyReisnerIdeal_scStarIBang_eq_span_preimage [Finite A] [Finite B] (f : A → B)
    (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) =
      Ideal.span ((fun C : Finset B ↦
        MvPolynomial.squarefreeMonomial k ((f ⁻¹' (C : Set B)).toFinite.toFinset)) ''
          {C : Finset B | (C : Set B) ∉ Y}) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨C, hCY, hc⟩ ↦ hc ▸
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k (by
      rw [mem_scStarIBang_iff, Set.Finite.coe_toFinset, setCore_preimage]
      exact fun hmem ↦ hCY (Y.lower Set.subset_union_left hmem)))
  rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  let C : Finset B := (setCore f (D : Set A)).toFinite.toFinset
  have hCY : (C : Set B) ∉ Y := by simpa [C] using (mem_scStarIBang_iff f Y D).not.mp hD
  have hsub : (f ⁻¹' (C : Set B)).toFinite.toFinset ⊆ D := fun a ha ↦
    (gc_setStar_setCore f (setCore f (D : Set A)) D).mpr subset_rfl (by simpa [C] using ha)
  obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset k hsub
  rw [SetLike.mem_coe, hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨C, hCY, rfl⟩)

/-- Surjective variant requiring only `[Finite A]` and `hf : Function.Surjective f`. -/
theorem stanleyReisnerIdeal_scStarIBang_eq_span_preimage_of_surjective [Finite A]
    {f : A → B} (hf : Function.Surjective f) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) =
      Ideal.span ((fun C : Finset B ↦
        MvPolynomial.squarefreeMonomial k ((f ⁻¹' (C : Set B)).toFinite.toFinset)) ''
          {C : Finset B | (C : Set B) ∉ Y}) :=
  let : Finite B := Finite.of_surjective f hf
  stanleyReisnerIdeal_scStarIBang_eq_span_preimage f Y

/-- Product-of-fibers ideal presentation of `scStarIBang f Y` over `[Nontrivial k]`. -/
theorem stanleyReisnerIdeal_scStarIBang_eq_span_prod_of_nontrivial [Nontrivial k]
    [Finite A] [Finite B] (f : A → B) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f Y) =
      Ideal.span ((fun C : Finset B ↦
        ∏ b ∈ C, MvPolynomial.squarefreeMonomial k ((f ⁻¹' {b}).toFinite.toFinset)) ''
          {C : Finset B |
            MvPolynomial.squarefreeMonomial k C ∈ MvPolynomial.stanleyReisnerIdeal k Y}) := by
  rw [stanleyReisnerIdeal_scStarIBang_eq_span_preimage]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff,
    squarefreeMonomial_preimage_eq_prod]

/-- `scStarBang f (LowerSet.Iic ∅) = LowerSet.Iic ∅`. -/
theorem scStarBang_iic_empty (f : A → B) :
    scStarBang f (LowerSet.Iic (∅ : Set B)) = LowerSet.Iic (∅ : Set A) :=
  SetLike.ext fun _ ↦ by
    rw [mem_scStarBang_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff, Set.subset_empty_iff,
      Set.subset_empty_iff, Set.image_eq_empty]

/-- `scStarIBang f (LowerSet.Iic ∅) = coresLe f ∅`. -/
theorem scStarIBang_iic_empty_eq_coresLe (f : A → B) :
    scStarIBang f (LowerSet.Iic (∅ : Set B)) = coresLe f ∅ :=
  SetLike.ext fun _ ↦ by rw [mem_scStarIBang_iff, mem_coresLe_iff, LowerSet.mem_Iic_iff]

/-- Fiberwise boundary membership for `scStarIBang f (LowerSet.Iic ∅)`. -/
theorem mem_scStarIBang_iic_empty_iff (f : A → B) (D : Set A) :
    D ∈ scStarIBang f (LowerSet.Iic (∅ : Set B)) ↔
      ∀ b : B, {x : ↥(f ⁻¹' {b}) | x.1 ∈ D} ∈ simplexBoundary ↥(f ⁻¹' {b}) := by
  rw [scStarIBang_iic_empty_eq_coresLe, mem_coresLe_iff_simplexBoundary]
  simp only [Set.notMem_empty, not_false_eq_true, forall_const]

/-- Stanley–Reisner ideal of `LowerSet.Iic ∅` equals `coordVarIdeal k Set.univ`. -/
theorem stanleyReisnerIdeal_iic_empty (B : Type*) :
    MvPolynomial.stanleyReisnerIdeal k (LowerSet.Iic (∅ : Set B)) =
      MvPolynomial.coordVarIdeal k (Set.univ : Set B) := by
  ext p
  rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, MvPolynomial.mem_coordVarIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_
  simp only [LowerSet.mem_Iic_iff, Set.subset_empty_iff, Set.mem_univ, true_and, ne_eq,
    ← Finsupp.mem_support_iff, ← Finset.mem_coe, ← Set.nonempty_iff_ne_empty]
  rfl

/-- Over `[Finite A]`, Stanley–Reisner ideal of `scStarIBang f (LowerSet.Iic ∅)` is generated by
the fiber monomials `squarefreeMonomial k ((f ⁻¹' {b}).toFinite.toFinset)`. -/
theorem stanleyReisnerIdeal_scStarIBang_iic_empty [Finite A] (f : A → B) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang f (LowerSet.Iic (∅ : Set B))) =
      Ideal.span (Set.range fun b : B ↦
        MvPolynomial.squarefreeMonomial k ((f ⁻¹' {b}).toFinite.toFinset)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨b, hb⟩ ↦ hb ▸
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k (fun h ↦ by
      have hb' := (mem_scStarIBang_iic_empty_iff f _).mp h b
      rw [mem_simplexBoundary_iff, ne_eq, Set.eq_univ_iff_forall] at hb'
      exact hb' fun ⟨a, ha⟩ ↦ by simp [Set.Finite.coe_toFinset]))
  rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  have hmem := (mem_scStarIBang_iic_empty_iff f (D : Set A)).not.mp hD
  push Not at hmem; obtain ⟨b, hb⟩ := hmem
  rw [mem_simplexBoundary_iff, not_not, Set.eq_univ_iff_forall] at hb
  obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset k
    (fun a ha ↦ hb ⟨a, (Set.Finite.mem_toFinset _).mp ha⟩ :
      (f ⁻¹' {b}).toFinite.toFinset ⊆ D)
  rw [SetLike.mem_coe, hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨b, rfl⟩)

end SurjectionIdeals

/-! ### Section 8.2: Pushforward functors and fiber intervals for surjections -/

section PushforwardsAndFibers

variable {A B : Type*}

/-- Carrier formula for `scBangBang f X` as direct images `{f '' D | D ∈ X}`. -/
theorem coe_scBangBang_eq_image (f : A → B) (X : LowerSet (Set A)) :
    (scBangBang f X : Set (Set B)) = (fun D : Set A ↦ f '' D) '' (X : Set (Set A)) :=
  Set.ext fun _ ↦ by simp only [SetLike.mem_coe, mem_scBangBang_iff_eq, Set.mem_image]

/-- `scBangBang f X` is the least `Y` whose corresponding lower `f`-complex
`((lowerFComplexOrderIso hf).symm Y).1` contains `X`. -/
theorem scBangBang_isLeast_lowerFComplex {f : A → B} (hf : Function.Surjective f)
    (X : LowerSet (Set A)) :
    IsLeast {Y : LowerSet (Set B) | X ≤ ((lowerFComplexOrderIso hf).symm Y).1}
      (scBangBang f X) := by
  simpa only [lowerFComplexOrderIso_symm_apply] using scBangBang_isLeast f X

/-- `scStarStar f X` is the greatest `Y` whose corresponding lower `f`-complex
`((lowerFComplexOrderIso hf).symm Y).1` is contained in `X`. -/
theorem scStarStar_isGreatest_lowerFComplex {f : A → B} (hf : Function.Surjective f)
    (X : LowerSet (Set A)) :
    IsGreatest {Y : LowerSet (Set B) | ((lowerFComplexOrderIso hf).symm Y).1 ≤ X}
      (scStarStar f X) := by
  simpa only [lowerFComplexOrderIso_symm_apply] using scStarStar_isGreatest f X

/-- `scStarStar f X` is the least `Y` whose corresponding upper `f`-complex
`((upperFComplexOrderIso hf).symm Y).1` contains `X`. -/
theorem scStarStar_isLeast_upperFComplex {f : A → B} (hf : Function.Surjective f)
    (X : LowerSet (Set A)) :
    IsLeast {Y : LowerSet (Set B) | X ≤ ((upperFComplexOrderIso hf).symm Y).1}
      (scStarStar f X) := by
  simpa only [upperFComplexOrderIso_symm_apply] using scStarStar_isLeast f X

/-- `scIBangIBang f X` is the greatest `Y` whose corresponding upper `f`-complex
`((upperFComplexOrderIso hf).symm Y).1` is contained in `X`. -/
theorem scIBangIBang_isGreatest_upperFComplex {f : A → B} (hf : Function.Surjective f)
    (X : LowerSet (Set A)) :
    IsGreatest {Y : LowerSet (Set B) | ((upperFComplexOrderIso hf).symm Y).1 ≤ X}
      (scIBangIBang f X) := by
  simpa only [upperFComplexOrderIso_symm_apply] using scIBangIBang_isGreatest f X

section Corollary89

variable {k : Type*} [CommSemiring k]

private theorem ideal_eq_of_subsingleton {R : Type*} [CommSemiring R] [Subsingleton R]
    (I J : Ideal R) : I = J :=
  Ideal.ext fun x ↦ ⟨fun _ ↦ Subsingleton.elim x 0 ▸ J.zero_mem,
    fun _ ↦ Subsingleton.elim x 0 ▸ I.zero_mem⟩

/-- Stanley–Reisner ideal of `scBangBang f X` via fiber product containment in
`stanleyReisnerIdeal k X`. -/
theorem stanleyReisnerIdeal_scBangBang (f : A → B) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scBangBang f X) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {C : Finset B |
          ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) ≤
            MvPolynomial.stanleyReisnerIdeal k X}) := by
  classical
  rcases subsingleton_or_nontrivial k with hsub | hnontriv
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]; congr 2; ext C
    refine ⟨fun hC p hp ↦ by
        rw [MvPolynomial.mem_stanleyReisnerIdeal_iff]
        exact fun m hm hmem ↦ hC ((mem_scBangBang_iff f X _).mpr ⟨m.support, hmem,
          (mem_prod_coordVarIdeal_preimage_iff f C p).mp hp m hm⟩),
      fun hle hmem ↦ ?_⟩
    obtain ⟨D, hDX, hDC⟩ := (mem_scBangBang_iff_eq f X _).mp hmem
    choose g hgD hgf using fun b : ↥(C : Set B) ↦ (hDC.symm ▸ b.2 : (b.1 : B) ∈ f '' D)
    let t : Finset A := C.attach.image g
    have ht_mem : (t : Set A) ∈ X := X.lower (fun a ha ↦
      let ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha); hb ▸ hgD b) hDX
    have hprod_mem : MvPolynomial.squarefreeMonomial k t ∈
        ∏ b ∈ C, MvPolynomial.coordVarIdeal k (f ⁻¹' {b}) := by
      rw [mem_prod_coordVarIdeal_preimage_iff]; intro m hm b hb
      have hmem' : MvPolynomial.squarefreeMonomial k t ∈
          Ideal.span {MvPolynomial.squarefreeMonomial k t} := Ideal.subset_span rfl
      rw [← varProductIdeal_def, mem_varProductIdeal_iff] at hmem'
      exact ⟨g ⟨b, hb⟩, hmem' m hm (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨b, hb⟩, Finset.mem_attach C _, rfl⟩)), hgf ⟨b, hb⟩⟩
    have hsr := hle hprod_mem
    rw [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff] at hsr
    exact hsr ht_mem

/-- Over `[Finite A]`, Stanley–Reisner ideal of `scStarStar f X` via preimage monomials. -/
theorem stanleyReisnerIdeal_scStarStar_of_finite [Finite A] (f : A → B)
    (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarStar f X) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {C : Finset B |
          MvPolynomial.squarefreeMonomial k ((f ⁻¹' (C : Set B)).toFinite.toFinset) ∈
            MvPolynomial.stanleyReisnerIdeal k X}) := by
  rcases subsingleton_or_nontrivial k with hsub | hnontriv
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]; congr 2; ext C
    simp only [mem_scStarStar_iff,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Set.Finite.coe_toFinset]

end Corollary89

section CoreMonomials

/-- For a surjection `f : A → B`, `setCore f D ⊆ f '' D` for every `D : Set A`. -/
theorem setCore_subset_image_of_surjective {f : A → B} (hf : Function.Surjective f) (D : Set A) :
    setCore f D ⊆ f '' D := fun b hb ↦
  let ⟨a, ha⟩ := hf b; ⟨a, (mem_setCore_iff f D b).mp hb a ha, ha⟩

/-- Finite `f`-core of `D : Finset A` along a surjection `f : A → B`. -/
noncomputable def coreFinset (f : A → B) (hf : Function.Surjective f) (D : Finset A) : Finset B :=
  ((D.finite_toSet.image f).subset (setCore_subset_image_of_surjective hf D)).toFinset
/-- Definitional formula for `coreFinset`. -/
theorem coreFinset_def (f : A → B) (hf : Function.Surjective f) (D : Finset A) :
    coreFinset f hf D =
      ((D.finite_toSet.image f).subset (setCore_subset_image_of_surjective hf D)).toFinset := rfl
/-- Carrier set of `coreFinset f hf D` equals `setCore f (D : Set A)`. -/
@[simp, grind =] theorem coe_coreFinset (f : A → B) (hf : Function.Surjective f) (D : Finset A) :
    (coreFinset f hf D : Set B) = setCore f (D : Set A) :=
  Set.Finite.coe_toFinset _
/-- Membership criterion for `coreFinset f hf D`. -/
@[simp, grind =] theorem mem_coreFinset_iff (f : A → B) (hf : Function.Surjective f)
    (D : Finset A) (b : B) :
    b ∈ coreFinset f hf D ↔ ∀ a : A, f a = b → a ∈ D := by
  rw [← Finset.mem_coe, coe_coreFinset, mem_setCore_iff]; simp only [Finset.mem_coe]
/-- On `∅`, `coreFinset f hf ∅ = ∅` for any surjection `f : A → B`. -/
@[simp] theorem coreFinset_empty (f : A → B) (hf : Function.Surjective f) :
    coreFinset f hf ∅ = ∅ := by
  ext b; simp only [mem_coreFinset_iff, Finset.notMem_empty, iff_false, not_forall]
  obtain ⟨a, rfl⟩ := hf b; exact ⟨a, rfl, id⟩

/-- `f`-core monomial `MvPolynomial.squarefreeMonomial k (coreFinset f hf m.support)`. -/
noncomputable def monomialCore (f : A → B) (hf : Function.Surjective f) (k : Type*)
    [CommSemiring k] (m : A →₀ ℕ) : MvPolynomial B k :=
  MvPolynomial.squarefreeMonomial k (coreFinset f hf m.support)
/-- Definitional formula for `monomialCore`. -/
theorem monomialCore_def (f : A → B) (hf : Function.Surjective f) (k : Type*) [CommSemiring k]
    (m : A →₀ ℕ) :
    monomialCore f hf k m = MvPolynomial.squarefreeMonomial k (coreFinset f hf m.support) := rfl
/-- On `∑ a ∈ D, Finsupp.single a 1`, `monomialCore` equals `squarefreeMonomial k (coreFinset ...)`.
-/
@[simp] theorem monomialCore_sum_single_one (f : A → B) (hf : Function.Surjective f)
    (k : Type*) [CommSemiring k] (D : Finset A) :
    monomialCore f hf k (D.sum fun a ↦ Finsupp.single a 1) =
      MvPolynomial.squarefreeMonomial k (coreFinset f hf D) := by
  rw [monomialCore_def, MvPolynomial.support_finset_sum_single_one]

end CoreMonomials

section Corollary89c

variable {k : Type*} [CommSemiring k]

/-- Over `[Finite A]` and a surjection `f : A → B`, `stanleyReisnerIdeal k (scIBangIBang f X)`
is generated by `squarefreeMonomial k (coreFinset f hf D)` for `D` in `stanleyReisnerIdeal k X`.
-/
theorem stanleyReisnerIdeal_scIBangIBang_of_surjective [Finite A] {f : A → B}
    (hf : Function.Surjective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
      Ideal.span ((fun D : Finset A ↦ MvPolynomial.squarefreeMonomial k (coreFinset f hf D)) ''
        {D : Finset A |
          MvPolynomial.squarefreeMonomial k D ∈ MvPolynomial.stanleyReisnerIdeal k X}) := by
  rcases subsingleton_or_nontrivial k with hsub | hnontriv
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def,
      show (fun D : Finset A ↦ MvPolynomial.squarefreeMonomial k (coreFinset f hf D)) ''
          {D : Finset A |
            MvPolynomial.squarefreeMonomial k D ∈ MvPolynomial.stanleyReisnerIdeal k X} =
          MvPolynomial.squarefreeMonomial k '' (coreFinset f hf '' {D : Finset A |
            MvPolynomial.squarefreeMonomial k D ∈ MvPolynomial.stanleyReisnerIdeal k X}) by
        ext p; simp [Set.mem_image]]
    congr 2; ext C
    simp only [Set.mem_ofPred_eq, Set.mem_image,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, mem_scIBangIBang_iff]
    refine ⟨fun hnot ↦ ?_, fun ⟨D, hDX, hC⟩ h ↦ hDX (h (D : Set A)
      (hC ▸ coe_coreFinset f hf D).symm)⟩
    push Not at hnot; obtain ⟨D₀, hcore, hD₀⟩ := hnot
    exact ⟨D₀.toFinite.toFinset, by simpa using hD₀, Finset.coe_injective (by simpa using hcore)⟩

/-- Over `[Finite A]` and a surjection `f : A → B`, `stanleyReisnerIdeal k (scIBangIBang f X)`
is generated by `monomialCore f hf k m` over monic monomials in `stanleyReisnerIdeal k X`. -/
theorem stanleyReisnerIdeal_scIBangIBang_eq_span_monomialCore_of_surjective [Finite A]
    {f : A → B} (hf : Function.Surjective f) (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang f X) =
      Ideal.span (monomialCore f hf k ''
        {m : A →₀ ℕ | MvPolynomial.monomial m (1 : k) ∈ MvPolynomial.stanleyReisnerIdeal k X}) := by
  classical
  rcases subsingleton_or_nontrivial k with hsub | hnontriv
  · exact ideal_eq_of_subsingleton _ _
  · rw [stanleyReisnerIdeal_scIBangIBang_of_surjective hf X]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff]
    refine ⟨fun ⟨D, hDX, hp⟩ ↦ ⟨D.sum fun a ↦ Finsupp.single a 1, by
        rw [← MvPolynomial.squarefreeMonomial_eq_monomial,
          MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff]; exact hDX,
        hp ▸ monomialCore_sum_single_one f hf k D⟩,
      fun ⟨m, hm, hp⟩ ↦ ⟨m.support, by
        rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hm
        exact hm m (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp), hp⟩⟩

end Corollary89c

section Corollary810

/-- `scStarStar f X = Y` holds iff `scStarBang f Y ≤ X ∧ X ≤ scStarIBang f Y`. -/
theorem scStarStar_eq_iff (f : A → B) (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarStar f X = Y ↔ scStarBang f Y ≤ X ∧ X ≤ scStarIBang f Y :=
  adj_fiber_iff (gc_scStarBang_scStarStar f) (gc_scStarStar_scStarIBang f)

/-- For a surjection `f`, `scStarBang f Y` is the greatest `X` with `scBangBang f X = Y`. -/
theorem scStarBang_isGreatest_scBangBang_fiber {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) :
    IsGreatest {X : LowerSet (Set A) | scBangBang f X = Y} (scStarBang f Y) :=
  ⟨scBangBang_scStarBang_of_surjective hf Y, fun X (hX : scBangBang f X = Y) ↦
    (gc_scBangBang_scStarBang f X Y).mp hX.le⟩

/-- For a surjection `f`, `scStarIBang f Y` is the least `X` with `scIBangIBang f X = Y`. -/
theorem scStarIBang_isLeast_scIBangIBang_fiber {f : A → B} (hf : Function.Surjective f)
    (Y : LowerSet (Set B)) :
    IsLeast {X : LowerSet (Set A) | scIBangIBang f X = Y} (scStarIBang f Y) :=
  ⟨scIBangIBang_scStarIBang_of_surjective hf Y, fun X (hX : scIBangIBang f X = Y) ↦
    (gc_scStarIBang_scIBangIBang f Y X).mpr hX.ge⟩

end Corollary810

end PushforwardsAndFibers


end Papers.arxiv_2603_06355
