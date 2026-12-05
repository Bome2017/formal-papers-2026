module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Semisimple.Isotypic
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2603_26368.Redundancy
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.RepresentationTheory.Irreducible

/-!
# Characteristic Top Subrepresentation, `F`-Tight Relations, Theorem A, and Lemma 3.11

Formalization of the characteristic top subrepresentation, `F`-tight subfunctors, Theorem A,
and Theorem B part 1:
1. Characteristic top isotypic subrepresentation `topSubrep K M F`, universal vanishing and
   maximality properties, surjective restriction homomorphism `thetaMap`, and `phiMap`.
2. `F`-tight subfunctors `IsFTight` and graph subfunctors `graphSubfunctor α`.
3. Four-case factorization of non-tight `T_H`, Theorem A (`theoremA_exists_unique_minimal_functor`),
   Lemma 3.11 (`ker_thetaMap_eq_span_not_isFTight`), and Theorem B part 1 (`phiMap_surjective`).

## Source correspondence
* `arXiv:2603.26368v1`, Section 2.1 (Theorem A, Theorem B part 1) and Section 3
  (Definition 3.10, Lemma 3.11).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v
/-! ### 1. Characteristic top subrepresentation `topSubrep`, `thetaMap`, and `phiMap` -/

section TopSubrepresentation

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι]
  {M_fam : ι → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]

omit [Finite ι] [∀ i, Finite (M_fam i)] in
/-- Simple `Aut M`-classes appearing in `topSubrep K M F`: those having no nonzero morphisms into
`linearizeRep K G M` for any strict subquotient `G ≺ F`. -/
@[expose] def topSimpleClasses (K : Type v) [Field K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : Set (TauCeti.SimpleClasses (FDRep K (Aut M))) :=
  { S | ∀ G, IsStrictSubquotient G F → Subsingleton (S.repr ⟶ linearizeRep K G M) }

/-- Central projector cutting out `topSubrep K M F` inside `linearizeRep K F M`. -/
@[expose] noncomputable def topCentralIdem (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    linearizeRep K F M ⟶ linearizeRep K F M :=
  (TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F)).app
    (linearizeRep K F M)

private noncomputable def lowerCentralIdem (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    linearizeRep K F M ⟶ linearizeRep K F M :=
  (TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F)ᶜ).app
    (linearizeRep K F M)

private lemma topCentralIdem_add_lowerCentralIdem (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topCentralIdem K M F + lowerCentralIdem K M F = 𝟙 (linearizeRep K F M) := by
  have h0 : TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F) +
      TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F)ᶜ = 1 := by
    rw [TauCeti.centralSubsetIdempotent_compl, add_sub_cancel]
  simpa [topCentralIdem, lowerCentralIdem, CatCenter.app_add] using
    congrArg (fun c : CatCenter (FDRep K (Aut M)) ↦ c.app (linearizeRep K F M)) h0

@[simp, reassoc] theorem topCentralIdem_comp_self (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topCentralIdem K M F ≫ topCentralIdem K M F = topCentralIdem K M F := by simp [topCentralIdem]

@[reassoc] theorem topCentralIdem_natural (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (f : linearizeRep K F M ⟶ linearizeRep K F M) :
    f ≫ topCentralIdem K M F = topCentralIdem K M F ≫ f :=
  (TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F)).naturality f

/-- Underlying `K`-submodule of `topSubrep K M F` ($\overline{KF(M)} \subseteq KF(M)$). -/
@[expose] noncomputable def topSubrepSubmodule (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) : Submodule K (linearizeRep K F M) :=
  LinearMap.range (fdRepHomLinearMap (topCentralIdem K M F))

omit [Finite ι] [∀ i, Finite (M_fam i)] in
/-- Sum of images of all `Aut M`-morphisms from `KG(M)` for strict subquotients `G ≺ F`. -/
@[expose] noncomputable def lowerSubrepSubmodule (K : Type v) [Field K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : Submodule K (linearizeRep K F M) :=
  ⨆ (G : {G : AddFunctorCat M_fam // IsStrictSubquotient G F})
    (φ : linearizeRep K G.1 M ⟶ linearizeRep K F M), LinearMap.range (fdRepHomLinearMap φ)

/-- `Subrepresentation` carrying $\overline{KF(M)}$ inside `linearizeRep K F M`. -/
@[expose] noncomputable def topSubrepresentation (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    Subrepresentation (linearizeRep K F M).ρ where
  toSubmodule := topSubrepSubmodule K M F
  apply_mem_toSubmodule g _ := by
    rintro ⟨y, rfl⟩; exact ⟨(linearizeRep K F M).ρ g y, fdRepHomLinearMap_comm _ g y⟩

/-- Characteristic top subrepresentation $\overline{KF(M)} : \mathrm{FDRep}\ K\ (\mathrm{Aut}\ M)$,
the largest subrepresentation admitting no nonzero morphism to `KG(M)` for any `G ≺ F`. -/
@[expose] noncomputable def topSubrep (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : FDRep K (Aut M) :=
  FDRep.of (topSubrepresentation K M F).toRepresentation

/-- Canonical inclusion `topSubrep K M F ⟶ linearizeRep K F M`. -/
noncomputable def topSubrepIncl (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : topSubrep K M F ⟶ linearizeRep K F M :=
  fdRepOfLinearMap (topSubrepresentation K M F).toSubmodule.subtype fun g x ↦ by
    let x' : (topSubrepresentation K M F).toSubmodule := x
    have h := LinearMap.congr_fun ((topSubrepresentation K M F).subtype.isIntertwining' g) x'
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, Subrepresentation.toLinearMap_subtype] at h

/-- Canonical projection `linearizeRep K F M ⟶ topSubrep K M F` induced by `topCentralIdem`. -/
noncomputable def topSubrepProj (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : linearizeRep K F M ⟶ topSubrep K M F :=
  fdRepOfLinearMap
    { toFun := fun x ↦ (⟨fdRepHomLinearMap (topCentralIdem K M F) x,
        LinearMap.mem_range.mpr ⟨x, rfl⟩⟩ : (topSubrepresentation K M F).toSubmodule)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x) }
    fun g x ↦ Subtype.ext (fdRepHomLinearMap_comm (topCentralIdem K M F) g x)

@[simp] theorem fdRepHomLinearMap_topSubrepIncl_apply (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (x : topSubrep K M F) :
    fdRepHomLinearMap (topSubrepIncl K M F) x = x.1 := by
  unfold topSubrepIncl; exact LinearMap.congr_fun (fdRepHomLinearMap_fdRepOfLinearMap _ _) x

@[simp] theorem fdRepHomLinearMap_topSubrepProj_coe (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (x : linearizeRep K F M) :
    (fdRepHomLinearMap (topSubrepProj K M F) x).1 = fdRepHomLinearMap (topCentralIdem K M F) x := by
  unfold topSubrepProj; exact congrArg (fun (z : topSubrep K M F) ↦ z.1)
    (LinearMap.congr_fun (fdRepHomLinearMap_fdRepOfLinearMap _ _) x)

@[simp, reassoc] theorem topSubrepIncl_comp_topSubrepProj (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topSubrepIncl K M F ≫ topSubrepProj K M F = 𝟙 (topSubrep K M F) := by
  refine fdRep_hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_); obtain ⟨y, hy⟩ := x.2
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, fdRepHomLinearMap_topSubrepIncl_apply,
    fdRepHomLinearMap_topSubrepProj_coe, fdRepHomLinearMap_id, LinearMap.id_apply, ← hy,
    ← LinearMap.comp_apply, ← fdRepHomLinearMap_comp, topCentralIdem_comp_self]

@[simp, reassoc] theorem topSubrepProj_comp_topSubrepIncl (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topSubrepProj K M F ≫ topSubrepIncl K M F = topCentralIdem K M F :=
  fdRep_hom_ext <| LinearMap.ext fun x ↦ by simp [fdRepHomLinearMap_comp, LinearMap.comp_apply]

@[simp, reassoc] private lemma topCentralIdem_comp_topSubrepProj (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topCentralIdem K M F ≫ topSubrepProj K M F = topSubrepProj K M F := by
  rw [← topSubrepProj_comp_topSubrepIncl, Category.assoc, topSubrepIncl_comp_topSubrepProj,
    Category.comp_id]

@[simp, reassoc] private lemma topSubrepIncl_comp_topCentralIdem (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    topSubrepIncl K M F ≫ topCentralIdem K M F = topSubrepIncl K M F := by
  rw [← topSubrepProj_comp_topSubrepIncl, ← Category.assoc, topSubrepIncl_comp_topSubrepProj,
    Category.id_comp]

instance instMonoTopSubrepIncl (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : Mono (topSubrepIncl K M F) :=
  (IsSplitMono.mk' ⟨topSubrepProj K M F, topSubrepIncl_comp_topSubrepProj K M F⟩).mono

instance instEpiTopSubrepProj (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : Epi (topSubrepProj K M F) :=
  (IsSplitEpi.mk' ⟨topSubrepIncl K M F, topSubrepIncl_comp_topSubrepProj K M F⟩).epi

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma subsingleton_hom_of_mem_topSimpleClasses {K : Type v} [Field K]
    {M : AddSpan M_fam} {F G : AddFunctorCat M_fam} (hGF : IsStrictSubquotient G F)
    {T : FDRep K (Aut M)} [Simple T]
    (hS : TauCeti.SimpleClasses.classOf T ∈ topSimpleClasses K M F) :
    Subsingleton (T ⟶ linearizeRep K G M) :=
  ⟨fun _ _ ↦ (cancel_epi (TauCeti.SimpleClasses.classOfReprIso T).hom).mp
    (@Subsingleton.elim _ (hS G hGF) _ _)⟩

private lemma exists_hom_of_notMem_topSimpleClasses {K : Type v} [Field K] [CharZero K]
    {M : AddSpan M_fam} {F : AddFunctorCat M_fam} {T : FDRep K (Aut M)} [Simple T]
    (hS : TauCeti.SimpleClasses.classOf T ∉ topSimpleClasses K M F) :
    ∃ G, IsStrictSubquotient G F ∧
      ∃ (g₀ : (TauCeti.SimpleClasses.classOf T).repr ⟶ linearizeRep K G M)
        (h₀ : linearizeRep K G M ⟶ (TauCeti.SimpleClasses.classOf T).repr), g₀ ≠ 0 ∧ h₀ ≠ 0 := by
  change ¬ ∀ G, IsStrictSubquotient G F → Subsingleton _ at hS; push Not at hS
  obtain ⟨G, hGF, hns⟩ := hS; obtain ⟨g₀, hg₀⟩ := @exists_ne _ hns 0
  obtain ⟨h₀, hh₀⟩ := TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mp ⟨g₀, hg₀⟩
  exact ⟨G, hGF, g₀, h₀, hg₀, hh₀⟩

private lemma lowerCentralIdem_eq_sum (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → (linearizeRep K F M ⟶ linearizeRep K F M)),
      (∀ i, p i = 0 ∨ ∃ G, IsStrictSubquotient G F ∧
        ∃ (ψ : linearizeRep K F M ⟶ linearizeRep K G M)
          (φ : linearizeRep K G M ⟶ linearizeRep K F M), p i = ψ ≫ φ) ∧
      lowerCentralIdem K M F = ∑ i : κ, p i := by
  obtain ⟨κ, hκ, f, hf, hbf, ⟨e⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (linearizeRep K F M)
  let _ := hκ; let _ := hf; let _ := hbf
  let p i := (e.hom ≫ biproduct.π f i) ≫ (biproduct.ι f i ≫ e.inv) ≫ lowerCentralIdem K M F
  refine ⟨κ, hκ, p, fun i ↦ ?_, ?_⟩
  · by_cases hS : TauCeti.SimpleClasses.classOf (f i) ∈ topSimpleClasses K M F
    · left; have h0 : (biproduct.ι f i ≫ e.inv) ≫ lowerCentralIdem K M F = 0 :=
        TauCeti.comp_centralSubsetIdempotent_app_of_notMem (by simpa using hS) _
      dsimp only [p]; rw [h0, comp_zero]
    · right; obtain ⟨G, hGF, _, h₀, _, hh₀⟩ := exists_hom_of_notMem_topSimpleClasses hS
      have := TauCeti.isSplitEpi_of_nonzero_to_simple hh₀
      let eIso := TauCeti.SimpleClasses.classOfReprIso (f i)
      refine ⟨G, hGF, lowerCentralIdem K M F ≫ e.hom ≫ biproduct.π f i ≫ eIso.inv ≫ section_ h₀,
        h₀ ≫ eIso.hom ≫ biproduct.ι f i ≫ e.inv, ?_⟩
      simpa only [p, lowerCentralIdem, Category.assoc, IsSplitEpi.id_assoc,
          Iso.inv_hom_id_assoc] using
        (TauCeti.centralSubsetIdempotent (FDRep K (Aut M)) (topSimpleClasses K M F)ᶜ).naturality
          (e.hom ≫ biproduct.π f i ≫ biproduct.ι f i ≫ e.inv)
  · conv_lhs => rw [← Category.id_comp (lowerCentralIdem K M F), ← e.hom_inv_id,
      ← Category.comp_id e.hom, ← biproduct.total]
    simp only [p, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

private lemma lowerSubrepSubmodule_eq_range (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    lowerSubrepSubmodule K M F = LinearMap.range (fdRepHomLinearMap (lowerCentralIdem K M F)) := by
  refine le_antisymm (iSup₂_le fun ⟨G, hGF⟩ φ _ ⟨y, hy⟩ ↦ ?_) (fun _ ⟨x, hx⟩ ↦ ?_)
  · subst hy
    have hcomp : φ ≫ topCentralIdem K M F = 0 := (𝟭 _).hom_ext_of_simple fun T _ s ↦ by
      by_cases hS : TauCeti.SimpleClasses.classOf T ∈ topSimpleClasses K M F
      · rw [@Subsingleton.elim _ (subsingleton_hom_of_mem_topSimpleClasses hGF hS) s 0]; simp
      · exact TauCeti.comp_centralSubsetIdempotent_app_of_notMem hS (s ≫ φ)
    have hlow : φ ≫ lowerCentralIdem K M F = φ := by
      simpa [hcomp] using congrArg (φ ≫ ·) (topCentralIdem_add_lowerCentralIdem K M F)
    exact ⟨fdRepHomLinearMap φ y, by rw [← LinearMap.comp_apply, ← fdRepHomLinearMap_comp, hlow]⟩
  · subst hx; obtain ⟨κ, _, p, hp, hsum⟩ := lowerCentralIdem_eq_sum K M F
    rw [hsum, fdRepHomLinearMap_sum, LinearMap.sum_apply]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases hp i with h0 | ⟨G, hGF, ψ, φ, hpi⟩
    · simp [h0, zero_mem]
    · rw [hpi, fdRepHomLinearMap_comp, LinearMap.comp_apply]
      exact Submodule.mem_iSup_of_mem ⟨G, hGF⟩
        (Submodule.mem_iSup_of_mem φ ⟨fdRepHomLinearMap ψ x, rfl⟩)

/-- Splitting `linearizeRep K F M = lowerSubrepSubmodule ⊕ topSubrepSubmodule`. -/
theorem isCompl_lowerSubrepSubmodule_topSubrepSubmodule (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    IsCompl (lowerSubrepSubmodule K M F) (topSubrepSubmodule K M F) := by
  rw [lowerSubrepSubmodule_eq_range, topSubrepSubmodule]
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have h0 : fdRepHomLinearMap (topCentralIdem K M F) x = 0 := by
      rw [← ha, ← LinearMap.comp_apply, ← fdRepHomLinearMap_comp,
        show lowerCentralIdem K M F ≫ topCentralIdem K M F = 0 by
          simp [lowerCentralIdem, topCentralIdem], fdRepHomLinearMap_zero, LinearMap.zero_apply]
    have hx : fdRepHomLinearMap (topCentralIdem K M F) x = x := by
      rw [← hb, ← LinearMap.comp_apply, ← fdRepHomLinearMap_comp, topCentralIdem_comp_self]
    exact by simp [hx.symm.trans h0]
  · have hsum : fdRepHomLinearMap (lowerCentralIdem K M F) x +
        fdRepHomLinearMap (topCentralIdem K M F) x = x := by
      rw [← LinearMap.add_apply, ← fdRepHomLinearMap_add, add_comm (lowerCentralIdem K M F),
        topCentralIdem_add_lowerCentralIdem, fdRepHomLinearMap_id, LinearMap.id_apply]
    exact hsum ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- No nonzero morphism exists from `topSubrep K M F` to `linearizeRep K G M` for `G ≺ F`. -/
theorem hom_topSubrep_linearizeRep_eq_zero (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F G : AddFunctorCat M_fam} (hGF : IsStrictSubquotient G F)
    (φ : topSubrep K M F ⟶ linearizeRep K G M) : φ = 0 := by
  rw [← cancel_epi (topSubrepProj K M F), comp_zero]
  refine (𝟭 (FDRep K (Aut M))).hom_ext_of_simple fun T _ s ↦ ?_
  by_cases hS : TauCeti.SimpleClasses.classOf T ∈ topSimpleClasses K M F
  · exact @Subsingleton.elim _ (subsingleton_hom_of_mem_topSimpleClasses hGF hS) _ _
  · have h0 : s ≫ topCentralIdem K M F = 0 :=
      TauCeti.comp_centralSubsetIdempotent_app_of_notMem hS s
    change s ≫ topSubrepProj K M F ≫ φ = 0
    rw [← topCentralIdem_comp_topSubrepProj K M F, ← Category.assoc, ← Category.assoc, h0,
      zero_comp, zero_comp]

/-- No nonzero morphism exists from `linearizeRep K G M` to `topSubrep K M F` for `G ≺ F`. -/
theorem hom_linearizeRep_topSubrep_eq_zero (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F G : AddFunctorCat M_fam} (hGF : IsStrictSubquotient G F)
    (ψ : linearizeRep K G M ⟶ topSubrep K M F) : ψ = 0 :=
  (𝟭 (FDRep K (Aut M))).hom_ext_of_simple fun T _ s ↦ by
    change s ≫ ψ = 0
    by_cases hS : TauCeti.SimpleClasses.classOf T ∈ topSimpleClasses K M F
    · rw [@Subsingleton.elim _ (subsingleton_hom_of_mem_topSimpleClasses hGF hS) s 0, zero_comp]
    · have h0 : (s ≫ ψ ≫ topSubrepIncl K M F) ≫ topCentralIdem K M F = 0 :=
        TauCeti.comp_centralSubsetIdempotent_app_of_notMem hS _
      rw [Category.assoc, Category.assoc, topSubrepIncl_comp_topCentralIdem, ← Category.assoc] at h0
      exact (cancel_mono (topSubrepIncl K M F)).mp (h0.trans zero_comp.symm)

theorem subsingleton_hom_topSubrep_of_isStrictSubquotient (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F G : AddFunctorCat M_fam} (hGF : IsStrictSubquotient G F) :
    Subsingleton (topSubrep K M F ⟶ linearizeRep K G M) :=
  subsingleton_of_forall_eq 0 (hom_topSubrep_linearizeRep_eq_zero K M hGF)

/-- Maximality of `topSubrep`: any `Aut M`-morphism `W ⟶ KF(M)` whose target-side composites to
`KG(M)` vanish for all `G ≺ F` factors through `topCentralIdem`. -/
theorem comp_topCentralIdem_eq_of_hom_eq_zero (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} {W : FDRep K (Aut M)}
    (ιW : W ⟶ linearizeRep K F M)
    (hvanish : ∀ G, IsStrictSubquotient G F → ∀ φ : W ⟶ linearizeRep K G M, φ = 0) :
    ιW ≫ topCentralIdem K M F = ιW := by
  have h0 : ιW ≫ lowerCentralIdem K M F = 0 := (𝟭 _).hom_ext_of_simple fun T _ s ↦ by
    change (s ≫ ιW) ≫ lowerCentralIdem K M F = 0
    by_cases hS : TauCeti.SimpleClasses.classOf T ∈ topSimpleClasses K M F
    · exact TauCeti.comp_centralSubsetIdempotent_app_of_notMem (by simpa using hS) (s ≫ ιW)
    · by_cases hs0 : s = 0
      · simp [hs0]
      · exfalso; obtain ⟨G, hGF, g₀, _, hg₀, _⟩ := exists_hom_of_notMem_topSimpleClasses hS
        have := TauCeti.isSplitMono_of_nonzero_from_simple hs0
        let φ : W ⟶ linearizeRep K G M :=
          retraction s ≫ (TauCeti.SimpleClasses.classOfReprIso T).inv ≫ g₀
        have hφ : s ≫ φ = (TauCeti.SimpleClasses.classOfReprIso T).inv ≫ g₀ := by simp [φ]
        rw [hvanish G hGF φ, comp_zero] at hφ
        exact hg₀ ((cancel_epi (TauCeti.SimpleClasses.classOfReprIso T).inv).mp
          (by simpa using hφ.symm))
  simpa [h0] using congrArg (ιW ≫ ·) (topCentralIdem_add_lowerCentralIdem K M F)

/-- Maximality of `topSubrepSubmodule`: any subrepresentation `W` admitting no nonzero map to
`KG(M)` for `G ≺ F` satisfies `W ≤ topSubrepSubmodule K M F`. -/
theorem le_topSubrepSubmodule_of_hom_eq_zero (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (W : Subrepresentation (linearizeRep K F M).ρ)
    (hvanish : ∀ G, IsStrictSubquotient G F →
      ∀ φ : FDRep.of W.toRepresentation ⟶ linearizeRep K G M, φ = 0) :
    W.toSubmodule ≤ topSubrepSubmodule K M F := by
  let ιW : FDRep.of W.toRepresentation ⟶ linearizeRep K F M :=
    fdRepOfLinearMap W.toSubmodule.subtype fun g x ↦ by
      rw [FDRep.of_ρ', Subrepresentation.toRepresentation_apply]; rfl
  have hid := comp_topCentralIdem_eq_of_hom_eq_zero K M ιW hvanish
  intro x hx; let x' : W.toSubmodule := ⟨x, hx⟩
  have h1 : fdRepHomLinearMap ιW x' = x := by
    dsimp only [ιW]; rw [fdRepHomLinearMap_fdRepOfLinearMap]; rfl
  have heq := LinearMap.congr_fun (congrArg fdRepHomLinearMap hid) x'
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, h1] at heq; exact ⟨x, heq⟩

theorem map_mem_topSubrepSubmodule_of_end (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (f : End (linearizeRep K F M)) {x : linearizeRep K F M}
    (hx : x ∈ topSubrepSubmodule K M F) :
    fdRepHomLinearMap f.asHom x ∈ topSubrepSubmodule K M F := by
  obtain ⟨y, rfl⟩ := hx; exact ⟨fdRepHomLinearMap f.asHom y, by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← fdRepHomLinearMap_comp,
      ← fdRepHomLinearMap_comp, topCentralIdem_natural]⟩

/-- Restriction algebra homomorphism `Θ_F(M) : End (KF(M)) →ₐ[K] End (topSubrep K M F)`. -/
@[expose] noncomputable def thetaMap (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : End (linearizeRep K F M) →ₐ[K] End (topSubrep K M F) where
  toFun f := End.of (topSubrepIncl K M F ≫ f.asHom ≫ topSubrepProj K M F)
  map_one' := End.ext (by simp [End.one_asHom])
  map_mul' f g := End.ext <| by
    change topSubrepIncl K M F ≫ (g.asHom ≫ f.asHom) ≫ topSubrepProj K M F =
      (topSubrepIncl K M F ≫ g.asHom ≫ topSubrepProj K M F) ≫
        (topSubrepIncl K M F ≫ f.asHom ≫ topSubrepProj K M F)
    simp only [Category.assoc, topSubrepProj_comp_topSubrepIncl_assoc]
    rw [← topCentralIdem_natural_assoc, topCentralIdem_comp_topSubrepProj]
  map_zero' := End.ext (by simp)
  map_add' _ _ := End.ext (by simp [Preadditive.add_comp, Preadditive.comp_add])
  commutes' _ := End.ext (by simp [Linear.comp_smul, Linear.smul_comp])

theorem thetaMap_asHom (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (f : End (linearizeRep K F M)) :
    (thetaMap K M F f).asHom = topSubrepIncl K M F ≫ f.asHom ≫ topSubrepProj K M F := rfl

@[reassoc] theorem topSubrepIncl_comp_eq_thetaMap_comp_topSubrepIncl (K : Type v) [Field K]
    [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (f : End (linearizeRep K F M)) :
    topSubrepIncl K M F ≫ f.asHom = (thetaMap K M F f).asHom ≫ topSubrepIncl K M F := by
  rw [thetaMap_asHom, Category.assoc, Category.assoc, topSubrepProj_comp_topSubrepIncl,
    topCentralIdem_natural, ← Category.assoc, topSubrepIncl_comp_topCentralIdem]

@[reassoc] theorem comp_topSubrepProj_eq_topSubrepProj_comp_thetaMap (K : Type v) [Field K]
    [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (f : End (linearizeRep K F M)) :
    f.asHom ≫ topSubrepProj K M F = topSubrepProj K M F ≫ (thetaMap K M F f).asHom := by
  rw [thetaMap_asHom, ← Category.assoc, topSubrepProj_comp_topSubrepIncl, ← Category.assoc,
    ← topCentralIdem_natural, Category.assoc, topCentralIdem_comp_topSubrepProj]

theorem thetaMap_surjective (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : Function.Surjective (thetaMap K M F) := fun h ↦
  ⟨End.of (topSubrepProj K M F ≫ h.asHom ≫ topSubrepIncl K M F), End.ext <| by
    change topSubrepIncl K M F ≫ (topSubrepProj K M F ≫ h.asHom ≫ topSubrepIncl K M F) ≫
      topSubrepProj K M F = h.asHom
    simp only [Category.assoc, topSubrepIncl_comp_topSubrepProj_assoc,
      topSubrepIncl_comp_topSubrepProj, Category.comp_id]⟩

/-- Algebra homomorphism `Φ_F(M) : MonoidAlgebra K (Aut F) →ₐ[K] End (topSubrep K M F)` induced
by restricting the commuting `Aut F`-action to `topSubrep K M F`. -/
@[expose] noncomputable def phiMap (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : MonoidAlgebra K (Aut F) →ₐ[K] End (topSubrep K M F) :=
  MonoidAlgebra.lift K (End (topSubrep K M F)) (Aut F)
    { toFun := fun α ↦ thetaMap K M F (End.of (autFunctorHom K F M α))
      map_one' := by simp
      map_mul' := fun α β ↦ by rw [autFunctorHom_mul, End.of_comp, map_mul] }

theorem phiMap_of (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (α : Aut F) :
    phiMap K M F (MonoidAlgebra.of K (Aut F) α) =
      thetaMap K M F (End.of (autFunctorHom K F M α)) := MonoidAlgebra.lift_of _ _

@[simp] theorem phiMap_single_one (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (α : Aut F) :
    phiMap K M F (MonoidAlgebra.single α (1 : K)) =
      thetaMap K M F (End.of (autFunctorHom K F M α)) := by
  rw [← MonoidAlgebra.of_apply, phiMap_of]

end TopSubrepresentation

/-! ### 2. `F`-tight subfunctors and graph subfunctors `H_α` (Definition 3.10) -/

section TightSubfunctors

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

private lemma biprodObjAddEquiv_lift {A B C : AddFunctorCat M_fam} (f : A ⟶ B) (g : A ⟶ C)
    (N : AddSpan M_fam) (x : A.1.obj N) :
    biprodObjAddEquiv B C N ((biprod.lift f g).hom.app N x) = (f.hom.app N x, g.hom.app N x) := by
  rw [biprodObjAddEquiv_apply, ← AddFunctorCat.hom_comp_app_apply, biprod.lift_fst,
    ← AddFunctorCat.hom_comp_app_apply, biprod.lift_snd]

private lemma mem_range_biprod_lift_iff {A B C : AddFunctorCat M_fam} (f : A ⟶ B) (g : A ⟶ C)
    (N : AddSpan M_fam) (x : B.1.obj N) (y : C.1.obj N) :
    (biprodObjAddEquiv B C N).symm (x, y) ∈ (AddSubfunctor.range (biprod.lift f g)).obj N ↔
      ∃ z : A.1.obj N, f.hom.app N z = x ∧ g.hom.app N z = y := by
  rw [AddSubfunctor.mem_range]; exact exists_congr fun z ↦ by
    rw [← (biprodObjAddEquiv B C N).apply_eq_iff_eq, biprodObjAddEquiv_lift,
      AddEquiv.apply_symm_apply, Prod.ext_iff]

private lemma biprodObjAddEquiv_map_app {A B C D : AddFunctorCat M_fam} (f : A ⟶ B) (g : C ⟶ D)
    (N : AddSpan M_fam) (w : (A ⊞ C).1.obj N) :
    biprodObjAddEquiv B D N ((biprod.map f g).hom.app N w) =
      (f.hom.app N (biprodObjAddEquiv A C N w).1, g.hom.app N (biprodObjAddEquiv A C N w).2) := by
  rw [biprodObjAddEquiv_apply, biprodObjAddEquiv_apply, ← AddFunctorCat.hom_comp_app_apply,
    ← AddFunctorCat.hom_comp_app_apply, biprod.map_fst, biprod.map_snd]; rfl

private lemma biprod_desc_symm_app {A B C : AddFunctorCat M_fam} (i₁ : A ⟶ C) (i₂ : B ⟶ C)
    (N : AddSpan M_fam) (x : A.1.obj N) (y : B.1.obj N) :
    (biprod.desc i₁ i₂).hom.app N ((biprodObjAddEquiv A B N).symm (x, y)) =
      i₁.hom.app N x + i₂.hom.app N y := by
  rw [biprodObjAddEquiv_symm_apply, map_add, ← AddFunctorCat.hom_comp_app_apply,
    ← AddFunctorCat.hom_comp_app_apply, biprod.inl_desc, biprod.inr_desc]

private lemma eq_inl_of_snd_eq_zero {A B : AddFunctorCat M_fam} {N : AddSpan M_fam}
    {w : (A ⊞ B).1.obj N} (h : (biprodObjAddEquiv A B N w).2 = 0) :
    (biprod.inl : A ⟶ A ⊞ B).hom.app N (biprodObjAddEquiv A B N w).1 = w :=
  (biprodObjAddEquiv A B N).injective (by rw [biprodObjAddEquiv_inl]; exact Prod.ext rfl h.symm)

private lemma eq_inr_of_fst_eq_zero {A B : AddFunctorCat M_fam} {N : AddSpan M_fam}
    {w : (A ⊞ B).1.obj N} (h : (biprodObjAddEquiv A B N w).1 = 0) :
    (biprod.inr : B ⟶ A ⊞ B).hom.app N (biprodObjAddEquiv A B N w).2 = w :=
  (biprodObjAddEquiv A B N).injective (by rw [biprodObjAddEquiv_inr]; exact Prod.ext h.symm rfl)

/-- **Definition 3.10**: `H : AddSubfunctor (F ⊞ F)` is **`F`-tight** if both coordinate projections
`H.ι ≫ biprod.fst` and `H.ι ≫ biprod.snd` are isomorphisms. -/
@[expose] def IsFTight {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) : Prop :=
  IsIso (H.ι ≫ (biprod.fst : F ⊞ F ⟶ F)) ∧ IsIso (H.ι ≫ (biprod.snd : F ⊞ F ⟶ F))

theorem isFTight_def {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) :
    IsFTight H ↔
      IsIso (H.ι ≫ (biprod.fst : F ⊞ F ⟶ F)) ∧ IsIso (H.ι ≫ (biprod.snd : F ⊞ F ⟶ F)) := Iff.rfl

/-- **Graph subfunctor `H_α`**: image of `biprod.lift (𝟙 F) α.asIso.hom : F ⟶ F ⊞ F`. -/
@[expose] noncomputable def graphSubfunctor {F : AddFunctorCat M_fam} (α : Aut F) :
    AddSubfunctor (F ⊞ F) :=
  AddSubfunctor.range (biprod.lift (𝟙 F) α.asIso.hom)

@[simp] theorem mem_graphSubfunctor_iff {F : AddFunctorCat M_fam} (α : Aut F)
    (N : AddSpan M_fam) (w : (F ⊞ F).1.obj N) :
    w ∈ (graphSubfunctor α).obj N ↔
      α.asIso.hom.hom.app N (biprodObjAddEquiv F F N w).1 = (biprodObjAddEquiv F F N w).2 := by
  rw [graphSubfunctor, AddSubfunctor.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨(biprodObjAddEquiv F F N w).1,
    (biprodObjAddEquiv F F N).injective
      (by rw [biprodObjAddEquiv_lift, AddFunctorCat.hom_id_app_apply]; exact Prod.ext rfl h)⟩⟩
  subst hx; rw [biprodObjAddEquiv_lift, AddFunctorCat.hom_id_app_apply]

theorem mem_graphSubfunctor_symm_iff {F : AddFunctorCat M_fam} (α : Aut F)
    (N : AddSpan M_fam) (v v' : F.1.obj N) :
    (biprodObjAddEquiv F F N).symm (v, v') ∈ (graphSubfunctor α).obj N ↔
      α.asIso.hom.hom.app N v = v' := by simp

theorem isFTight_graphSubfunctor {F : AddFunctorCat M_fam} (α : Aut F) :
    IsFTight (graphSubfunctor α) := by
  let f := biprod.lift (𝟙 F) α.asIso.hom
  have : Mono f := mono_of_mono_fac (biprod.lift_fst (𝟙 F) α.asIso.hom)
  let e := AddSubfunctor.rangeIsoOfMono f
  have h1 : (AddSubfunctor.range f).ι ≫ biprod.fst = e.inv := by
    rw [← Category.id_comp ((AddSubfunctor.range f).ι ≫ _), ← e.inv_hom_id, Category.assoc,
      ← Category.assoc e.hom, AddSubfunctor.rangeIsoOfMono_hom_ι, biprod.lift_fst, Category.comp_id]
  have h2 : (AddSubfunctor.range f).ι ≫ biprod.snd = e.inv ≫ α.asIso.hom := by
    rw [← Category.id_comp ((AddSubfunctor.range f).ι ≫ _), ← e.inv_hom_id, Category.assoc,
      ← Category.assoc e.hom, AddSubfunctor.rangeIsoOfMono_hom_ι, biprod.lift_snd]
  have : IsIso e.inv := inferInstance; have : IsIso (e.inv ≫ α.asIso.hom) := inferInstance
  exact ⟨h1 ▸ ‹IsIso e.inv›, h2 ▸ ‹IsIso (e.inv ≫ α.asIso.hom)›⟩

theorem graphSubfunctor_injective {F : AddFunctorCat M_fam} :
    Function.Injective (graphSubfunctor (F := F)) := fun α₁ α₂ h ↦ by
  apply Aut.ext; apply Iso.ext; ext N v
  exact ((mem_graphSubfunctor_symm_iff α₂ N v (α₁.asIso.hom.hom.app N v)).mp
    (h ▸ (mem_graphSubfunctor_symm_iff α₁ N v _).mpr rfl)).symm

private noncomputable def isFTightToAut {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F))
    (hT : IsFTight H) : Aut F :=
  have := hT.1; have := hT.2
  Aut.of ((asIso (H.ι ≫ (biprod.fst : F ⊞ F ⟶ F))).symm ≪≫
    asIso (H.ι ≫ (biprod.snd : F ⊞ F ⟶ F)))

private lemma range_graph_of_isFTight {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F))
    (hT : IsFTight H) : graphSubfunctor (isFTightToAut H hT) = H := by
  have := hT.1; have := hT.2
  let p₁ : H.toFunctor ⟶ F := H.ι ≫ biprod.fst; let p₂ : H.toFunctor ⟶ F := H.ι ≫ biprod.snd
  have hcomp : inv p₁ ≫ H.ι = biprod.lift (𝟙 F) (inv p₁ ≫ p₂) := by
    apply biprod.hom_ext <;> rw [Category.assoc]
    · rw [biprod.lift_fst]; exact IsIso.inv_hom_id p₁
    · rw [biprod.lift_snd]
  have hr : AddSubfunctor.range (inv p₁ ≫ H.ι) = AddSubfunctor.range H.ι := by
    ext N y; simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨(inv p₁).hom.app N a, ha⟩, fun ⟨b, hb⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app (inv p₁)).mp inferInstance N b
    exact ⟨a, hb⟩
  rw [graphSubfunctor]; change AddSubfunctor.range (biprod.lift (𝟙 F) (inv p₁ ≫ p₂)) = H
  rw [← hcomp, hr, AddSubfunctor.range_ι]

/-- Bijection between `Aut F` and `F`-tight subfunctors of `F ⊞ F` (Definition 3.10). -/
noncomputable def graphSubfunctorEquiv (F : AddFunctorCat M_fam) :
    Aut F ≃ { H : AddSubfunctor (F ⊞ F) // IsFTight H } where
  toFun α := ⟨graphSubfunctor α, isFTight_graphSubfunctor α⟩
  invFun H := isFTightToAut H.1 H.2
  left_inv α := graphSubfunctor_injective (range_graph_of_isFTight _ (isFTight_graphSubfunctor α))
  right_inv H := Subtype.ext (range_graph_of_isFTight H.1 H.2)

@[simp] theorem graphSubfunctorEquiv_apply {F : AddFunctorCat M_fam} (α : Aut F) :
    (graphSubfunctorEquiv F α).1 = graphSubfunctor α := by unfold graphSubfunctorEquiv; rfl

theorem homSpanOp_graphSubfunctor (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (α : Aut F) :
    homSpanOp K M (graphSubfunctor α) = autFunctorHom K F M α := by
  classical
  apply linearizeRep_hom_ext; intro v; rw [homSpanOp_basisVec, autFunctorHom_basisVec]
  let Sv : Set (F.1.obj M) :=
    {v' | (biprodObjAddEquiv F F M).symm (v, v') ∈ (graphSubfunctor α).obj M}
  have hfin : Sv.toFinite.toFinset = {α.asIso.hom.hom.app M v} := by ext v'; simp [Sv, eq_comm]
  rw [hfin, Finset.sum_singleton]

theorem not_isFTight_of_lt {F : AddFunctorCat M_fam} {K H : AddSubfunctor (F ⊞ F)}
    (hKH : K < H) (hTight : IsFTight H) : ¬ IsFTight K := by
  intro hTK; have := hTight.1; have := hTK.1
  let j : K.toFunctor ⟶ H.toFunctor := H.lift K.ι (by rw [K.range_ι]; exact hKH.le)
  have hj : j = (K.ι ≫ biprod.fst) ≫ inv (H.ι ≫ biprod.fst) := by
    have hfac : j ≫ (H.ι ≫ (biprod.fst : F ⊞ F ⟶ F)) = K.ι ≫ biprod.fst := by
      rw [← Category.assoc, H.lift_ι]
    rw [← hfac, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : IsIso j := hj ▸ inferInstance; have hEpi := IsIso.epi_of_iso j
  apply hKH.ne; apply le_antisymm hKH.le; intro N x hx
  obtain ⟨z, hz⟩ := (AddFunctorCat.epi_iff_surjective_app j).mp hEpi N ⟨x, hx⟩
  exact ((K.ι_app_apply N z).symm.trans (by simpa [j] using congrArg Subtype.val hz)) ▸ z.2

end TightSubfunctors

/-! ### 3. Factorization of non-tight `T_H`, Theorem A, Lemma 3.11, Theorem B part 1 -/

section TheoremAAndB

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι]
  {M_fam : ι → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma biprod_map_symm_app {A B C D : AddFunctorCat M_fam} (f : A ⟶ B) (g : C ⟶ D)
    (N : AddSpan M_fam) (x : A.1.obj N) (y : C.1.obj N) :
    (biprod.map f g).hom.app N ((biprodObjAddEquiv A C N).symm (x, y)) =
      (biprodObjAddEquiv B D N).symm (f.hom.app N x, g.hom.app N y) :=
  (biprodObjAddEquiv B D N).injective (by simp [biprodObjAddEquiv_map_app])

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma biprod_fst_symm_app {A B : AddFunctorCat M_fam} (N : AddSpan M_fam) (a : A.1.obj N)
    (b : B.1.obj N) :
    (biprod.fst : A ⊞ B ⟶ A).hom.app N ((biprodObjAddEquiv A B N).symm (a, b)) = a := by
  simpa only [biprodObjAddEquiv_apply] using
    congrArg Prod.fst ((biprodObjAddEquiv A B N).apply_symm_apply (a, b))

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma biprod_snd_symm_app {A B : AddFunctorCat M_fam} (N : AddSpan M_fam) (a : A.1.obj N)
    (b : B.1.obj N) :
    (biprod.snd : A ⊞ B ⟶ B).hom.app N ((biprodObjAddEquiv A B N).symm (a, b)) = b := by
  simpa only [biprodObjAddEquiv_apply] using
    congrArg Prod.snd ((biprodObjAddEquiv A B N).apply_symm_apply (a, b))

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma homSpanOp_eq_comp_of_relCompKer_eq_bot (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ G : AddFunctorCat M_fam} {H : AddSubfunctor (F₁ ⊞ F₂)}
    (A : AddSubfunctor (F₁ ⊞ G)) (B : AddSubfunctor (G ⊞ F₂))
    (hker : relCompKer A B = ⊥) (hcomp : relComp A B = H) :
    homSpanOp K M H = homSpanOp K M A ≫ homSpanOp K M B := by
  have : Subsingleton ((⊥ : AddSubfunctor G).toFunctor.1.obj M) :=
    ⟨fun a b ↦ Subtype.ext ((AddSubgroup.mem_bot.mp a.2).trans (AddSubgroup.mem_bot.mp b.2).symm)⟩
  rw [homSpanOp_comp K M A B, hcomp, hker, Nat.card_unique, Nat.cast_one, one_smul]

omit [∀ i, Finite (M_fam i)] in
private lemma factor_not_epi_fst (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (H : AddSubfunctor (F₁ ⊞ F₂))
    (hne : ¬ Epi (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁))) :
    ∃ G, IsStrictSubquotient G F₁ ∧
      ∃ (φ : linearizeRep K F₁ M ⟶ linearizeRep K G M)
        (ψ : linearizeRep K G M ⟶ linearizeRep K F₂ M), homSpanOp K M H = φ ≫ ψ := by
  let K₁ := AddSubfunctor.range (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁))
  have hlt : K₁ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hne ((AddSubfunctor.range_eq_top_iff _).mp h)
  let A' := AddSubfunctor.range (biprod.lift K₁.ι (𝟙 K₁.toFunctor))
  let B' := AddSubfunctor.comap (biprod.map K₁.ι (𝟙 F₂)) H
  refine ⟨K₁.toFunctor, AddSubfunctor.isStrictSubquotient_toFunctor_of_lt_top hlt,
    homSpanOp K M A', homSpanOp K M B', homSpanOp_eq_comp_of_relCompKer_eq_bot K M A' B' ?_ ?_⟩
  · refine eq_bot_iff.mpr fun N g hg ↦ AddSubgroup.mem_bot.mpr ?_
    obtain ⟨z, hz₁, hz₂⟩ := (mem_range_biprod_lift_iff K₁.ι (𝟙 _) N 0 g).mp
      ((mem_relCompKer A' B' N g).mp hg).1
    exact hz₂.symm.trans (Subtype.ext ((K₁.ι_app_apply N z).symm.trans hz₁))
  · ext N w; rw [mem_relComp]; refine ⟨fun ⟨g, hgA, hgB⟩ ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨z, hz₁, rfl⟩ := (mem_range_biprod_lift_iff K₁.ι (𝟙 _) N _ g).mp hgA
      have heq : (biprod.map K₁.ι (𝟙 F₂)).hom.app N ((biprodObjAddEquiv K₁.toFunctor F₂ N).symm
          (z, (biprodObjAddEquiv F₁ F₂ N w).2)) = w := by
        rw [biprod_map_symm_app, AddFunctorCat.hom_id_app_apply, hz₁, AddEquiv.symm_apply_apply]
      exact heq ▸ AddSubfunctor.mem_comap.mp hgB
    · let wH : H.toFunctor.1.obj N := (⟨w, hw⟩ : H.obj N)
      have hx₁ : (biprodObjAddEquiv F₁ F₂ N w).1 ∈ K₁.obj N := AddSubfunctor.mem_range.mpr
        ⟨wH, by rw [AddFunctorCat.hom_comp_app_apply, H.ι_app_apply, biprodObjAddEquiv_apply]⟩
      let z₁ : K₁.toFunctor.1.obj N := (⟨_, hx₁⟩ : K₁.obj N)
      refine ⟨z₁, (mem_range_biprod_lift_iff K₁.ι (𝟙 _) N _ _).mpr ⟨z₁, rfl, rfl⟩,
        AddSubfunctor.mem_comap.mpr ?_⟩
      rw [biprod_map_symm_app, AddFunctorCat.hom_id_app_apply,
        show K₁.ι.hom.app N z₁ = _ from K₁.ι_app_apply N ⟨_, hx₁⟩, AddEquiv.symm_apply_apply]
      exact hw

omit [∀ i, Finite (M_fam i)] in
private lemma factor_not_epi_snd (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (H : AddSubfunctor (F₁ ⊞ F₂))
    (hne : ¬ Epi (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂))) :
    ∃ G, IsStrictSubquotient G F₂ ∧
      ∃ (φ : linearizeRep K F₁ M ⟶ linearizeRep K G M)
        (ψ : linearizeRep K G M ⟶ linearizeRep K F₂ M), homSpanOp K M H = φ ≫ ψ := by
  let K₂ := AddSubfunctor.range (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂))
  have hlt : K₂ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hne ((AddSubfunctor.range_eq_top_iff _).mp h)
  let A' := AddSubfunctor.comap (biprod.map (𝟙 F₁) K₂.ι) H
  let B' := AddSubfunctor.range (biprod.lift (𝟙 K₂.toFunctor) K₂.ι)
  refine ⟨K₂.toFunctor, AddSubfunctor.isStrictSubquotient_toFunctor_of_lt_top hlt,
    homSpanOp K M A', homSpanOp K M B', homSpanOp_eq_comp_of_relCompKer_eq_bot K M A' B' ?_ ?_⟩
  · refine eq_bot_iff.mpr fun N g hg ↦ AddSubgroup.mem_bot.mpr ?_
    obtain ⟨z, hz₁, hz₂⟩ := (mem_range_biprod_lift_iff (𝟙 _) K₂.ι N g 0).mp
      ((mem_relCompKer A' B' N g).mp hg).2
    exact hz₁.symm.trans (Subtype.ext ((K₂.ι_app_apply N z).symm.trans hz₂))
  · ext N w; rw [mem_relComp]; refine ⟨fun ⟨g, hgA, hgB⟩ ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨z, rfl, hz₂⟩ := (mem_range_biprod_lift_iff (𝟙 _) K₂.ι N g _).mp hgB
      have heq : (biprod.map (𝟙 F₁) K₂.ι).hom.app N ((biprodObjAddEquiv F₁ K₂.toFunctor N).symm
          ((biprodObjAddEquiv F₁ F₂ N w).1, z)) = w := by
        rw [biprod_map_symm_app, AddFunctorCat.hom_id_app_apply, hz₂, AddEquiv.symm_apply_apply]
      exact heq ▸ AddSubfunctor.mem_comap.mp hgA
    · let wH : H.toFunctor.1.obj N := (⟨w, hw⟩ : H.obj N)
      have hx₂ : (biprodObjAddEquiv F₁ F₂ N w).2 ∈ K₂.obj N := AddSubfunctor.mem_range.mpr
        ⟨wH, by rw [AddFunctorCat.hom_comp_app_apply, H.ι_app_apply, biprodObjAddEquiv_apply]⟩
      let z₂ : K₂.toFunctor.1.obj N := (⟨_, hx₂⟩ : K₂.obj N)
      refine ⟨z₂, AddSubfunctor.mem_comap.mpr ?_,
        (mem_range_biprod_lift_iff (𝟙 _) K₂.ι N _ _).mpr ⟨z₂, rfl, rfl⟩⟩
      rw [biprod_map_symm_app, AddFunctorCat.hom_id_app_apply,
        show K₂.ι.hom.app N z₂ = _ from K₂.ι_app_apply N ⟨_, hx₂⟩, AddEquiv.symm_apply_apply]
      exact hw

omit [∀ i, Finite (M_fam i)] in
private lemma factor_not_mono_snd (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (H : AddSubfunctor (F₁ ⊞ F₂))
    (hnm : ¬ Mono (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂))) :
    ∃ G, IsStrictSubquotient G F₁ ∧
      ∃ (φ : linearizeRep K F₁ M ⟶ linearizeRep K G M)
        (ψ : linearizeRep K G M ⟶ linearizeRep K F₂ M), homSpanOp K M H = φ ≫ ψ := by
  let K₁ := AddSubfunctor.comap biprod.inl H
  have hK₁ne : K₁ ≠ ⊥ := fun hbot ↦ hnm <| (AddFunctorCat.mono_iff_injective_app _).mpr fun N ↦
    (injective_iff_map_eq_zero _).mpr fun w' h0 ↦ (AddFunctorCat.mono_iff_injective_app H.ι).mp
      inferInstance N <| (biprodObjAddEquiv F₁ F₂ N).injective <| by
      let w := H.ι.hom.app N w'
      have h2 : (biprodObjAddEquiv F₁ F₂ N w).2 = 0 := by
        simpa [w, biprodObjAddEquiv_apply] using h0
      have h1 : (biprodObjAddEquiv F₁ F₂ N w).1 = 0 := AddSubgroup.mem_bot.mp <| by
        rw [← AddSubfunctor.bot_obj, ← hbot, AddSubfunctor.mem_comap]
        exact (eq_inl_of_snd_eq_zero h2).symm ▸ (H.range_ι ▸ AddSubfunctor.mem_range.mpr ⟨w', rfl⟩)
      rw [map_zero, map_zero]; exact Prod.ext h1 h2
  let A' := AddSubfunctor.range (biprod.lift (𝟙 F₁) K₁.π)
  let B' := AddSubfunctor.map (biprod.map K₁.π (𝟙 F₂)) H
  refine ⟨K₁.quotient, AddSubfunctor.isStrictSubquotient_quotient_of_ne_bot hK₁ne,
    homSpanOp K M A', homSpanOp K M B', homSpanOp_eq_comp_of_relCompKer_eq_bot K M A' B' ?_ ?_⟩
  · refine eq_bot_iff.mpr fun N q hq ↦ AddSubgroup.mem_bot.mpr ?_
    obtain ⟨_, hz₁, hz₂⟩ := (mem_range_biprod_lift_iff (𝟙 F₁) K₁.π N 0 q).mp
      ((mem_relCompKer A' B' N q).mp hq).1
    rw [AddFunctorCat.hom_id_app_apply] at hz₁; rw [hz₁, map_zero] at hz₂; exact hz₂.symm
  · ext N w; rw [mem_relComp]; refine ⟨fun ⟨q, hgA, hgB⟩ ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨_, rfl, hz₂⟩ := (mem_range_biprod_lift_iff (𝟙 F₁) K₁.π N _ q).mp hgA
      obtain ⟨u, huH, huq⟩ := AddSubfunctor.mem_map.mp hgB
      have hp := congrArg (biprodObjAddEquiv K₁.quotient F₂ N) huq
      rw [biprodObjAddEquiv_map_app, AddEquiv.apply_symm_apply, AddFunctorCat.hom_id_app_apply,
        Prod.mk.injEq] at hp
      have hsub : (biprodObjAddEquiv F₁ F₂ N w).1 - (biprodObjAddEquiv F₁ F₂ N u).1 ∈
          K₁.obj N := by rw [← K₁.ker_π, AddSubfunctor.mem_ker, map_sub, hp.1, ← hz₂, sub_self]
      have hwsum : w = u + (biprod.inl : F₁ ⟶ F₁ ⊞ F₂).hom.app N
          ((biprodObjAddEquiv F₁ F₂ N w).1 - (biprodObjAddEquiv F₁ F₂ N u).1) :=
        (biprodObjAddEquiv F₁ F₂ N).injective <| by
          rw [map_add, biprodObjAddEquiv_inl]; exact Prod.ext (by simp) (by simpa using hp.2.symm)
      exact hwsum ▸ (H.obj N).add_mem huH (AddSubfunctor.mem_comap.mp hsub)
    · exact ⟨K₁.π.hom.app N (biprodObjAddEquiv F₁ F₂ N w).1,
        (mem_range_biprod_lift_iff (𝟙 F₁) K₁.π N _ _).mpr ⟨_, rfl, rfl⟩,
        AddSubfunctor.mem_map.mpr ⟨w, hw, by
          rw [← (biprodObjAddEquiv F₁ F₂ N).symm_apply_apply w, biprod_map_symm_app,
            AddFunctorCat.hom_id_app_apply, AddEquiv.apply_symm_apply]⟩⟩

omit [∀ i, Finite (M_fam i)] in
private lemma factor_not_mono_fst (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (H : AddSubfunctor (F₁ ⊞ F₂))
    (hnm : ¬ Mono (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁))) :
    ∃ G, IsStrictSubquotient G F₂ ∧
      ∃ (φ : linearizeRep K F₁ M ⟶ linearizeRep K G M)
        (ψ : linearizeRep K G M ⟶ linearizeRep K F₂ M), homSpanOp K M H = φ ≫ ψ := by
  let K₂ := AddSubfunctor.comap biprod.inr H
  have hK₂ne : K₂ ≠ ⊥ := fun hbot ↦ hnm <| (AddFunctorCat.mono_iff_injective_app _).mpr fun N ↦
    (injective_iff_map_eq_zero _).mpr fun w' h0 ↦ (AddFunctorCat.mono_iff_injective_app H.ι).mp
      inferInstance N <| (biprodObjAddEquiv F₁ F₂ N).injective <| by
      let w := H.ι.hom.app N w'
      have h1 : (biprodObjAddEquiv F₁ F₂ N w).1 = 0 := by
        simpa [w, biprodObjAddEquiv_apply] using h0
      have h2 : (biprodObjAddEquiv F₁ F₂ N w).2 = 0 := AddSubgroup.mem_bot.mp <| by
        rw [← AddSubfunctor.bot_obj, ← hbot, AddSubfunctor.mem_comap]
        exact (eq_inr_of_fst_eq_zero h1).symm ▸ (H.range_ι ▸ AddSubfunctor.mem_range.mpr ⟨w', rfl⟩)
      rw [map_zero, map_zero]; exact Prod.ext h1 h2
  let A' := AddSubfunctor.map (biprod.map (𝟙 F₁) K₂.π) H
  let B' := AddSubfunctor.range (biprod.lift K₂.π (𝟙 F₂))
  refine ⟨K₂.quotient, AddSubfunctor.isStrictSubquotient_quotient_of_ne_bot hK₂ne,
    homSpanOp K M A', homSpanOp K M B', homSpanOp_eq_comp_of_relCompKer_eq_bot K M A' B' ?_ ?_⟩
  · refine eq_bot_iff.mpr fun N q hq ↦ AddSubgroup.mem_bot.mpr ?_
    obtain ⟨_, hz₁, hz₂⟩ := (mem_range_biprod_lift_iff K₂.π (𝟙 F₂) N q 0).mp
      ((mem_relCompKer A' B' N q).mp hq).2
    rw [AddFunctorCat.hom_id_app_apply] at hz₂; rw [hz₂, map_zero] at hz₁; exact hz₁.symm
  · ext N w; rw [mem_relComp]; refine ⟨fun ⟨q, hgA, hgB⟩ ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨_, hz₁, rfl⟩ := (mem_range_biprod_lift_iff K₂.π (𝟙 F₂) N q _).mp hgB
      obtain ⟨u, huH, huq⟩ := AddSubfunctor.mem_map.mp hgA
      have hp := congrArg (biprodObjAddEquiv F₁ K₂.quotient N) huq
      rw [biprodObjAddEquiv_map_app, AddEquiv.apply_symm_apply, AddFunctorCat.hom_id_app_apply,
        Prod.mk.injEq] at hp
      have hsub : (biprodObjAddEquiv F₁ F₂ N w).2 - (biprodObjAddEquiv F₁ F₂ N u).2 ∈
          K₂.obj N := by rw [← K₂.ker_π, AddSubfunctor.mem_ker, map_sub, hp.2, ← hz₁, sub_self]
      have hwsum : w = u + (biprod.inr : F₂ ⟶ F₁ ⊞ F₂).hom.app N
          ((biprodObjAddEquiv F₁ F₂ N w).2 - (biprodObjAddEquiv F₁ F₂ N u).2) :=
        (biprodObjAddEquiv F₁ F₂ N).injective <| by
          rw [map_add, biprodObjAddEquiv_inr]; exact Prod.ext (by simpa using hp.1.symm) (by simp)
      exact hwsum ▸ (H.obj N).add_mem huH (AddSubfunctor.mem_comap.mp hsub)
    · exact ⟨K₂.π.hom.app N (biprodObjAddEquiv F₁ F₂ N w).2, AddSubfunctor.mem_map.mpr ⟨w, hw, by
        rw [← (biprodObjAddEquiv F₁ F₂ N).symm_apply_apply w, biprod_map_symm_app,
          AddFunctorCat.hom_id_app_apply, AddEquiv.apply_symm_apply]⟩,
        (mem_range_biprod_lift_iff K₂.π (𝟙 F₂) N _ _).mpr ⟨_, rfl, rfl⟩⟩

omit [∀ i, Finite (M_fam i)] in
/-- **Four-case factorization**: if either projection `H.ι ≫ biprod.fst` or `H.ι ≫ biprod.snd`
of `H : AddSubfunctor (F₁ ⊞ F₂)` is not an isomorphism, `homSpanOp K M H` factors through
`linearizeRep K G M` for some strict subquotient `G ≺ F₁` or `G ≺ F₂`. -/
theorem exists_factor_homSpanOp_of_not_isIso (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (H : AddSubfunctor (F₁ ⊞ F₂))
    (hNotIso : ¬ IsIso (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁)) ∨
      ¬ IsIso (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂))) :
    ∃ (G : AddFunctorCat M_fam), (IsStrictSubquotient G F₁ ∨ IsStrictSubquotient G F₂) ∧
      ∃ (φ : linearizeRep K F₁ M ⟶ linearizeRep K G M)
        (ψ : linearizeRep K G M ⟶ linearizeRep K F₂ M), homSpanOp K M H = φ ≫ ψ := by
  have hsplit : ¬ Epi (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁)) ∨
      ¬ Epi (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂)) ∨
      ¬ Mono (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂)) ∨
      ¬ Mono (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁)) := by
    by_contra! hAll; rcases hAll with ⟨_, _, _, _⟩
    exact hNotIso.elim (fun h ↦ h (isIso_of_mono_of_epi _)) (fun h ↦ h (isIso_of_mono_of_epi _))
  rcases hsplit with h | h | h | h
  · obtain ⟨G, hG, φ, ψ, heq⟩ := factor_not_epi_fst K M H h; exact ⟨G, Or.inl hG, φ, ψ, heq⟩
  · obtain ⟨G, hG, φ, ψ, heq⟩ := factor_not_epi_snd K M H h; exact ⟨G, Or.inr hG, φ, ψ, heq⟩
  · obtain ⟨G, hG, φ, ψ, heq⟩ := factor_not_mono_snd K M H h; exact ⟨G, Or.inl hG, φ, ψ, heq⟩
  · obtain ⟨G, hG, φ, ψ, heq⟩ := factor_not_mono_fst K M H h; exact ⟨G, Or.inr hG, φ, ψ, heq⟩

private def homObjToEnd (M : AddSpan M_fam) (h : (homFunctor M_fam M).1.obj M) : M ⟶ M := h
private def endToHomObj (M : AddSpan M_fam) (h : M ⟶ M) : (homFunctor M_fam M).1.obj M := h

private noncomputable def homFunctorRegHom (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) : linearizeRep K (homFunctor M_fam M) M ⟶ V := by
  classical
  exact linearizeRepDesc
    (fun h ↦ if hg : ∃ g : Aut M, g.asIso.hom = homObjToEnd M h then V.ρ hg.choose v₀ else 0)
    fun x h ↦ by
      let h' : M ⟶ M := homObjToEnd M h
      have hact : homObjToEnd M ((homFunctor M_fam M).1.map x.asIso.hom h) = h' ≫ x.asIso.hom :=
        homFunctor_obj_map_apply M_fam x.asIso.hom h'
      change (if hg₁ : ∃ g : Aut M, g.asIso.hom =
          homObjToEnd M ((homFunctor M_fam M).1.map x.asIso.hom h) then V.ρ hg₁.choose v₀ else 0) =
        V.ρ x (if hg₂ : ∃ g : Aut M, g.asIso.hom = h' then V.ρ hg₂.choose v₀ else 0)
      rw [hact]
      by_cases h₁ : ∃ g : Aut M, g.asIso.hom = h' ≫ x.asIso.hom <;>
        by_cases h₂ : ∃ g : Aut M, g.asIso.hom = h' <;> simp only [h₁, h₂, ↓reduceDIte]
      · rw [show h₁.choose = x * h₂.choose from Aut.ext (Iso.ext (by
          rw [aut_mul_asIso_hom, h₂.choose_spec, h₁.choose_spec])), map_mul, mul_apply_eq_comp]
      · exact absurd ⟨x⁻¹ * h₁.choose, by rw [aut_mul_asIso_hom, h₁.choose_spec,
          aut_inv_asIso_hom, Category.assoc, x.asIso.hom_inv_id, Category.comp_id]⟩ h₂
      · exact absurd ⟨x * h₂.choose, by rw [aut_mul_asIso_hom, h₂.choose_spec]⟩ h₁
      · rw [map_zero]

private lemma homFunctorRegHom_aut_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) (g : Aut M) :
    fdRepHomLinearMap (homFunctorRegHom K M V v₀)
        (basisVec K (homFunctor M_fam M) M (endToHomObj M g.asIso.hom)) = V.ρ g v₀ := by
  classical
  unfold homFunctorRegHom; rw [linearizeRepDesc_basisVec]
  have hex : ∃ g' : Aut M, g'.asIso.hom = homObjToEnd M (endToHomObj M g.asIso.hom) := ⟨g, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex),
    show hex.choose = g from Aut.ext (Iso.ext hex.choose_spec)]

private lemma homFunctorRegHom_not_aut_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) {h : (homFunctor M_fam M).1.obj M}
    (hnot : ¬ ∃ g : Aut M, g.asIso.hom = homObjToEnd M h) :
    fdRepHomLinearMap (homFunctorRegHom K M V v₀) (basisVec K (homFunctor M_fam M) M h) = 0 := by
  classical
  unfold homFunctorRegHom; rw [linearizeRepDesc_basisVec, dite_eq_right_of_eq_false (eq_false hnot)]

/-- **Theorem A (Existence)**: every simple `V : FDRep K (Aut M)` receives a nonzero map from
`linearizeRep K F M` for a `≺`-minimal functor `F`. -/
theorem theoremA_exists_minimal_functor (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) [Simple V] :
    ∃ F : AddFunctorCat M_fam, ¬ Subsingleton (linearizeRep K F M ⟶ V) ∧
      ∀ G : AddFunctorCat M_fam, IsStrictSubquotient G F →
        Subsingleton (linearizeRep K G M ⟶ V) := by
  have := ((FDRep.simple_iff_isIrreducible V).mp inferInstance).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hne : homFunctorRegHom K M V v₀ ≠ 0 := fun h0 ↦ hv₀ <| by
    have h1 := congrArg (fun η : linearizeRep K (homFunctor M_fam M) M ⟶ V ↦ fdRepHomLinearMap η
      (basisVec K (homFunctor M_fam M) M (endToHomObj M (1 : Aut M).asIso.hom))) h0
    rw [homFunctorRegHom_aut_basisVec, map_one, fdRepHomLinearMap_zero, LinearMap.zero_apply] at h1
    exact h1
  obtain ⟨F, hF, hmin⟩ := (wellFounded_isStrictSubquotient (M_fam := M_fam)).has_min
    { F | ¬ Subsingleton (linearizeRep K F M ⟶ V) }
    ⟨homFunctor M_fam M, fun _ ↦ hne (Subsingleton.elim _ _)⟩
  exact ⟨F, hF, fun G hGF ↦ Classical.byContradiction fun hnot ↦ hmin G hnot hGF⟩

/-- **Theorem A (Uniqueness)**: the `≺`-minimal functor for a simple `V : FDRep K (Aut M)` is
unique up to isomorphism. -/
theorem theoremA_unique_minimal_functor (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) (V : FDRep K (Aut M)) [Simple V]
    {F₁ F₂ : AddFunctorCat M_fam}
    (h₁ : ¬ Subsingleton (linearizeRep K F₁ M ⟶ V) ∧
      ∀ G, IsStrictSubquotient G F₁ → Subsingleton (linearizeRep K G M ⟶ V))
    (h₂ : ¬ Subsingleton (linearizeRep K F₂ M ⟶ V) ∧
      ∀ G, IsStrictSubquotient G F₂ → Subsingleton (linearizeRep K G M ⟶ V)) :
    Nonempty (F₁ ≅ F₂) := by
  obtain ⟨p₁, hp₁⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp h₁.1) 0
  obtain ⟨p₂, hp₂⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp h₂.1) 0
  have : Epi p₂ := epi_of_ne_zero_to_simple hp₂
  have hmem : Projective.factorThru p₁ p₂ ∈
      Submodule.span K (Set.range (homSpanOp K M (F := F₁) (G := F₂))) := by
    rw [span_homSpanOp_eq_top hIndec K M F₁ F₂]; trivial
  obtain ⟨H, hHne⟩ : ∃ H : AddSubfunctor (F₁ ⊞ F₂), homSpanOp K M H ≫ p₂ ≠ 0 := by
    by_contra! hall
    have hzero : ∀ f ∈ Submodule.span K (Set.range (homSpanOp K M (F := F₁) (G := F₂))),
        f ≫ p₂ = 0 := fun f hf ↦ by
      induction hf using Submodule.span_induction with
      | mem _ hx => obtain ⟨H, rfl⟩ := hx; exact hall H
      | zero => rw [zero_comp]
      | add _ _ _ _ hA hB => rw [Preadditive.add_comp, hA, hB, add_zero]
      | smul _ _ _ hA => rw [Linear.smul_comp, hA, smul_zero]
    exact hp₁ ((Projective.factorThru_comp p₁ p₂).symm.trans (hzero _ hmem))
  have hIsos : IsIso (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁)) ∧
      IsIso (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂)) := by
    by_contra hNot
    obtain ⟨G, hGF, _, ψ, hfac⟩ := exists_factor_homSpanOp_of_not_isIso K M H (not_and_or.mp hNot)
    have hψp : ψ ≫ p₂ = 0 := hGF.elim (fun h ↦ @Subsingleton.elim _ (h₁.2 G h) (ψ ≫ p₂) 0)
      (fun h ↦ @Subsingleton.elim _ (h₂.2 G h) (ψ ≫ p₂) 0)
    exact hHne (by rw [hfac, Category.assoc, hψp, comp_zero])
  have := hIsos.1; have := hIsos.2
  exact ⟨(asIso (H.ι ≫ (biprod.fst : F₁ ⊞ F₂ ⟶ F₁))).symm ≪≫
    asIso (H.ι ≫ (biprod.snd : F₁ ⊞ F₂ ⟶ F₂))⟩

/-- **Theorem A (`[CMO4]`)**: every simple `V : FDRep K (Aut M)` admits a `≺`-minimal functor
`F` with `Hom_{Aut M}(KF(M), V) ≠ 0`, unique up to isomorphism. -/
theorem theoremA_exists_unique_minimal_functor (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) (V : FDRep K (Aut M)) [Simple V] :
    ∃ F : AddFunctorCat M_fam,
      (¬ Subsingleton (linearizeRep K F M ⟶ V) ∧
        ∀ G, IsStrictSubquotient G F → Subsingleton (linearizeRep K G M ⟶ V)) ∧
      ∀ F' : AddFunctorCat M_fam,
        (¬ Subsingleton (linearizeRep K F' M ⟶ V) ∧
          ∀ G, IsStrictSubquotient G F' → Subsingleton (linearizeRep K G M ⟶ V)) →
        Nonempty (F ≅ F') :=
  let ⟨F, hF⟩ := theoremA_exists_minimal_functor K M V
  ⟨F, hF, fun _ hF' ↦ theoremA_unique_minimal_functor hIndec K M V hF hF'⟩

/-- A simple `V : FDRep K (Aut M)` appears in `topSubrep K M F` iff `F` is its minimal functor. -/
theorem not_subsingleton_hom_topSubrep_iff_minimal (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (V : FDRep K (Aut M)) [Simple V] :
    ¬ Subsingleton (topSubrep K M F ⟶ V) ↔
      (¬ Subsingleton (linearizeRep K F M ⟶ V) ∧
        ∀ G : AddFunctorCat M_fam, IsStrictSubquotient G F →
          Subsingleton (linearizeRep K G M ⟶ V)) := by
  let S := TauCeti.SimpleClasses.classOf V; let eIso := TauCeti.SimpleClasses.classOfReprIso V
  refine ⟨fun hns ↦ ⟨fun _ ↦ hns ⟨fun a b ↦ ?_⟩, fun G hGF ↦ ⟨fun a b ↦ ?_⟩⟩,
    fun ⟨hF, hmin⟩ _ ↦ ?_⟩
  · have ha : topSubrepProj K M F ≫ a = 0 := Subsingleton.elim _ _
    have hb : topSubrepProj K M F ≫ b = 0 := Subsingleton.elim _ _
    rw [← Category.id_comp a, ← Category.id_comp b, ← topSubrepIncl_comp_topSubrepProj K M F,
      Category.assoc, Category.assoc, ha, hb]
  · obtain ⟨ψ, hψ⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp hns) 0
    have hS : S ∈ topSimpleClasses K M F := by
      obtain ⟨s, hs⟩ := TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr ⟨ψ, hψ⟩
      by_contra hnot
      have h0 : (s ≫ topSubrepIncl K M F) ≫ topCentralIdem K M F = 0 :=
        TauCeti.comp_centralSubsetIdempotent_app_of_notMem hnot _
      rw [Category.assoc, topSubrepIncl_comp_topCentralIdem] at h0
      exact hs ((cancel_mono (topSubrepIncl K M F)).mp (h0.trans zero_comp.symm))
    have hzero (φ : linearizeRep K G M ⟶ V) : φ = 0 := by
      by_contra hne
      obtain ⟨g, hg⟩ := TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr ⟨φ, hne⟩
      exact hg ((cancel_epi eIso.hom).mp
        (by simpa using @Subsingleton.elim _ (hS G hGF) (eIso.hom ≫ g) 0))
    exact (hzero a).trans (hzero b).symm
  · obtain ⟨φ, hφ⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp hF) 0
    have htop : topCentralIdem K M F ≫ φ ≠ 0 := fun h0 ↦ by
      have hS : S ∉ topSimpleClasses K M F := fun hmem ↦
        hφ ((TauCeti.centralSubsetIdempotent_app_comp_of_mem hmem φ).symm.trans h0)
      obtain ⟨G, hGF, _, h, _, hh⟩ := exists_hom_of_notMem_topSimpleClasses hS
      exact hh ((cancel_mono eIso.hom).mp
        (by simpa using @Subsingleton.elim _ (hmin G hGF) (h ≫ eIso.hom) 0))
    rw [← topSubrepProj_comp_topSubrepIncl K M F, Category.assoc] at htop
    exact htop (by rw [Subsingleton.elim (topSubrepIncl K M F ≫ φ) 0, comp_zero])

omit [∀ i, Finite (M_fam i)] in
/-- Relational composition through a strict subquotient `G ≺ F` is never `F`-tight. -/
theorem not_isFTight_relComp_of_strictSubquotient {F G : AddFunctorCat M_fam}
    (hGF : IsStrictSubquotient G F) (H₁ : AddSubfunctor (F ⊞ G)) (H₂ : AddSubfunctor (G ⊞ F)) :
    ¬ IsFTight (relComp H₁ H₂) := by
  intro hTight
  obtain ⟨α, hα⟩ := (graphSubfunctorEquiv F).surjective ⟨relComp H₁ H₂, hTight⟩
  have hR : relComp H₁ H₂ = graphSubfunctor α := by
    simpa [graphSubfunctorEquiv_apply] using (congrArg Subtype.val hα).symm
  let φ : F ⊞ G ⟶ G ⊞ F := biprod.lift biprod.snd (biprod.fst ≫ α.asIso.hom)
  let P : AddSubfunctor (F ⊞ G) := H₁ ⊓ AddSubfunctor.comap φ H₂
  let p₁ : P.toFunctor ⟶ F := P.ι ≫ biprod.fst; let p₂ : P.toFunctor ⟶ G := P.ι ≫ biprod.snd
  have hφ_app (N : AddSpan M_fam) a b : φ.hom.app N ((biprodObjAddEquiv F G N).symm (a, b)) =
      (biprodObjAddEquiv G F N).symm (b, α.asIso.hom.hom.app N a) :=
    (biprodObjAddEquiv G F N).injective <| by
      rw [biprodObjAddEquiv_lift, AddEquiv.apply_symm_apply]
      exact Prod.ext (biprod_snd_symm_app N a b)
        (by rw [AddFunctorCat.hom_comp_app_apply, biprod_fst_symm_app])
  have hp₁ : Epi p₁ := (AddFunctorCat.epi_iff_surjective_app p₁).mpr fun N v₁ ↦ by
    obtain ⟨x, hx₁, hx₂⟩ := (mem_relComp H₁ H₂ N _).mp
      (hR ▸ (mem_graphSubfunctor_symm_iff α N v₁ _).mpr rfl :
        (biprodObjAddEquiv F F N).symm (v₁, α.asIso.hom.hom.app N v₁) ∈ (relComp H₁ H₂).obj N)
    rw [AddEquiv.apply_symm_apply] at hx₁ hx₂
    refine ⟨(⟨(biprodObjAddEquiv F G N).symm (v₁, x),
      ⟨hx₁, AddSubfunctor.mem_comap.mpr ((hφ_app N v₁ x).symm ▸ hx₂)⟩⟩ : P.obj N), ?_⟩
    change (biprod.fst : F ⊞ G ⟶ F).hom.app N (P.ι.hom.app N _) = v₁
    rw [P.ι_app_apply, biprod_fst_symm_app]
  have hp₂ : Mono p₂ := (AddFunctorCat.mono_iff_injective_app p₂).mpr fun N ↦
    (injective_iff_map_eq_zero _).mpr fun w' h0 ↦ (AddFunctorCat.mono_iff_injective_app P.ι).mp
      inferInstance N <| (biprodObjAddEquiv F G N).injective <| by
        let w := P.ι.hom.app N w'
        have hw : w ∈ P.obj N := P.range_ι ▸ AddSubfunctor.mem_range.mpr ⟨w', rfl⟩
        have hw2 : (biprodObjAddEquiv F G N w).2 = 0 := by
          simpa [p₂, w, biprodObjAddEquiv_apply] using h0
        have hw_eq : w = (biprodObjAddEquiv F G N).symm ((biprodObjAddEquiv F G N w).1, 0) :=
          (biprodObjAddEquiv F G N).injective (by
            rw [AddEquiv.apply_symm_apply]; exact Prod.ext rfl hw2)
        have h0α : (biprodObjAddEquiv F F N).symm
            (0, α.asIso.hom.hom.app N (biprodObjAddEquiv F G N w).1) ∈ (relComp H₁ H₂).obj N :=
          (mem_relComp H₁ H₂ N _).mpr ⟨0, by
            rw [AddEquiv.apply_symm_apply]
            refine ⟨by rw [Prod.mk_zero_zero, map_zero]; exact (H₁.obj N).zero_mem, ?_⟩
            have hφw := congrArg (φ.hom.app N) hw_eq; rw [hφ_app] at hφw
            exact hφw ▸ AddSubfunctor.mem_comap.mp hw.2⟩
        rw [hR, mem_graphSubfunctor_symm_iff, map_zero] at h0α
        have hw1' : (biprodObjAddEquiv F G N w).1 = 0 :=
          ((AddFunctorCat.isIso_iff_bijective_app α.asIso.hom).mp inferInstance N).1
            (h0α.symm.trans (map_zero _).symm)
        change biprodObjAddEquiv F G N w = biprodObjAddEquiv F G N 0
        rw [map_zero]; exact Prod.ext hw1' hw2
  exact not_isStrictSubquotient_self F (hGF.trans_of_isSubquotient_left
    (((IsSubquotient.quotient (AddSubfunctor.ker p₁)).of_iso
      (AddSubfunctor.quotientKerIsoOfEpi p₁) (Iso.refl P.toFunctor)).trans
      ((IsSubquotient.subfunctor (AddSubfunctor.range p₂)).of_iso
        (AddSubfunctor.rangeIsoOfMono p₂).symm (Iso.refl G))))

/-- Every non-`F`-tight `H : AddSubfunctor (F ⊞ F)` gives `thetaMap (End.of (homSpanOp K M H)) = 0`.
-/
theorem thetaMap_homSpanOp_eq_zero_of_not_isFTight (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)}
    (hNot : ¬ IsFTight H) : thetaMap K M F (End.of (homSpanOp K M H)) = 0 := by
  obtain ⟨G, hGF, φ, _, hfac⟩ := exists_factor_homSpanOp_of_not_isIso K M H (not_and_or.mp hNot)
  apply End.ext; rw [thetaMap_asHom, hfac, Category.assoc, ← Category.assoc (topSubrepIncl K M F) φ,
    hom_topSubrep_linearizeRep_eq_zero K M (hGF.elim id id) (topSubrepIncl K M F ≫ φ),
    zero_comp, End.zero_asHom]

omit [∀ i, Finite (M_fam i)] in
private lemma mem_span_not_isFTight_of_comp (K : Type v) [Field K]
    (M : AddSpan M_fam) {F G : AddFunctorCat M_fam} (hGF : IsStrictSubquotient G F)
    {a₁ : linearizeRep K F M ⟶ linearizeRep K G M} {a₂ : linearizeRep K G M ⟶ linearizeRep K F M}
    (ha₁ : a₁ ∈ Submodule.span K (Set.range (homSpanOp K M (F := F) (G := G))))
    (ha₂ : a₂ ∈ Submodule.span K (Set.range (homSpanOp K M (F := G) (G := F)))) :
    End.of (a₁ ≫ a₂) ∈ Submodule.span K
      { f : End (linearizeRep K F M) | ∃ H : AddSubfunctor (F ⊞ F),
        ¬ IsFTight H ∧ f = End.of (homSpanOp K M H) } := by
  induction ha₁ using Submodule.span_induction with
  | mem _ hx₁ =>
    obtain ⟨H₁, rfl⟩ := hx₁
    induction ha₂ using Submodule.span_induction with
    | mem _ hx₂ =>
      obtain ⟨H₂, rfl⟩ := hx₂; rw [homSpanOp_comp K M H₁ H₂, End.of_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨relComp H₁ H₂, not_isFTight_relComp_of_strictSubquotient hGF H₁ H₂, rfl⟩)
    | zero => simp [zero_mem]
    | add _ _ _ _ ihA ihB => rw [Preadditive.comp_add, End.of_add]; exact add_mem ihA ihB
    | smul c _ _ ihA => rw [Linear.comp_smul, End.of_smul]; exact Submodule.smul_mem _ c ihA
  | zero => simp [zero_mem]
  | add _ _ _ _ ihA ihB => rw [Preadditive.add_comp, End.of_add]; exact add_mem ihA ihB
  | smul c _ _ ihA => rw [Linear.smul_comp, End.of_smul]; exact Submodule.smul_mem _ c ihA

/-- **Lemma 3.11**: the kernel of `thetaMap K M F` is spanned over `K` by `End.of (homSpanOp K M H)`
for non-`F`-tight subfunctors `H : AddSubfunctor (F ⊞ F)`. -/
theorem ker_thetaMap_eq_span_not_isFTight (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    LinearMap.ker (thetaMap K M F).toLinearMap =
      Submodule.span K
        { f : End (linearizeRep K F M) | ∃ H : AddSubfunctor (F ⊞ F),
          ¬ IsFTight H ∧ f = End.of (homSpanOp K M H) } := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro f hf
    have htf : thetaMap K M F f = 0 := LinearMap.mem_ker.mp hf
    have htop0 : topCentralIdem K M F ≫ f.asHom = 0 := by
      rw [← topSubrepProj_comp_topSubrepIncl K M F, Category.assoc,
        topSubrepIncl_comp_eq_thetaMap_comp_topSubrepIncl, htf, End.zero_asHom,
        zero_comp, comp_zero]
    have hf_low : f.asHom = lowerCentralIdem K M F ≫ f.asHom := by
      have h := congrArg (· ≫ f.asHom) (topCentralIdem_add_lowerCentralIdem K M F)
      rwa [Preadditive.add_comp, htop0, zero_add, Category.id_comp, eq_comm] at h
    obtain ⟨κ, _, p, hp, hsum⟩ := lowerCentralIdem_eq_sum K M F
    have hfEnd : f = ∑ i : κ, End.of (p i ≫ f.asHom) := End.ext <| by
      conv_lhs => rw [hf_low, hsum, Preadditive.sum_comp]
      rw [End.sum_asHom]
    rw [hfEnd]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases hp i with h0 | ⟨G, hGF, _, _, hpi⟩
    · simp [h0, zero_mem]
    · rw [hpi, Category.assoc]
      exact mem_span_not_isFTight_of_comp K M hGF
        (by rw [span_homSpanOp_eq_top hIndec K M F G]; trivial)
        (by rw [span_homSpanOp_eq_top hIndec K M G F]; trivial)
  · rintro _ ⟨H, hNot, rfl⟩; exact thetaMap_homSpanOp_eq_zero_of_not_isFTight K M hNot

/-- **Theorem B (Part 1, `[CMO4]`)**: `phiMap K M F : K[Aut F] →ₐ[K] End (topSubrep K M F)` is
surjective. -/
theorem phiMap_surjective (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K]
    [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    Function.Surjective (phiMap K M F) := fun y ↦ by
  obtain ⟨f, rfl⟩ := thetaMap_surjective K M F y
  suffices h : ∀ t ∈ Submodule.span K (Set.range (homSpanOp K M (F := F) (G := F))),
      ∃ r, phiMap K M F r = thetaMap K M F (End.of t) from
    h f.asHom (by rw [span_homSpanOp_eq_top hIndec K M F F]; trivial)
  intro t ht; induction ht using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨H, rfl⟩ := hx; by_cases hT : IsFTight H
    · obtain ⟨α, hα⟩ := (graphSubfunctorEquiv F).surjective ⟨H, hT⟩
      have hα' : graphSubfunctor α = H := by
        simpa [graphSubfunctorEquiv_apply] using congrArg Subtype.val hα
      exact ⟨MonoidAlgebra.of K (Aut F) α, by rw [phiMap_of, ← hα', homSpanOp_graphSubfunctor]⟩
    · exact ⟨0, by rw [map_zero, thetaMap_homSpanOp_eq_zero_of_not_isFTight K M hT]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂
    exact ⟨r₁ + r₂, by simp [hr₁, hr₂, End.of_add]⟩
  | smul c _ _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨c • r, by simp [hr, End.of_smul]⟩

end TheoremAAndB

end Papers.arxiv_2603_26368
