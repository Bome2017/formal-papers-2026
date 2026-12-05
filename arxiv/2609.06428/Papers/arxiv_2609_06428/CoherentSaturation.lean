module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Papers.arxiv_2609_06428.AbelianCategories
public import Papers.arxiv_2609_06428.CoherentAssociatedPoints

import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.Logic.Small.Basic
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Gabriel's Serre Classification, Saturation, and Essential Smallness of `CoherentSheaf X`

Completes Section 8.5 (`\label{P:CohAS}`, `\label{C:Populated}`) of Caviglia–Mesiti–Van der Linden,
*A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

- **Gabriel's specialization-closed Serre classification**: on a Noetherian scheme `X`, every Serre
  class `T` in `CoherentSheaf X` is characterized by `{M | support M ⊆ serreSupport T}`
  (`mem_serreClass_iff_support_subset`, `exists_specializing_set_iff_mem_serreClass`).
- **Condition `(AS)` and Saturation (`\label{P:CohAS}`)**: `CoherentSheaf X` satisfies
  `IsSerreDetectedBySubobjects` (`instIsSerreDetectedBySubobjectsCoherentSheaf`) and
  `IsSaturatedAbelian` (`instIsSaturatedAbelianCoherentSheaf`), and its small model is saturated
  (`instIsSaturatedAbelianSmallModelCoherentSheaf`).
- **Essential smallness (`\label{C:Populated}`)**: for any scheme `X : Scheme.{u}`,
  `CoherentSheaf X` is `EssentiallySmall.{u}` (`instEssentiallySmallCoherentSheaf`), so
  `SmallModel.{u} (CoherentSheaf X)` inhabits `SatCat.{u}` whenever `X` is Noetherian.

## Main declarations

- `serreSupport`, `stableUnderSpecialization_serreSupport`, `mem_serreClass_iff_support_subset`,
  `exists_specializing_set_iff_mem_serreClass`
- `mem_serreClass_of_forall_subobject`, `mem_serreClass_of_forall_mono`,
  `mem_serreClass_of_forall_subobject_le`
- `instIsSerreDetectedBySubobjectsCoherentSheaf`, `instIsSaturatedAbelianCoherentSheaf`,
  `instEssentiallySmallCoherentSheaf`, `instIsSaturatedAbelianSmallModelCoherentSheaf`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace ZeroObject
  TauCeti.AlgebraicGeometry

universe u

noncomputable section CoherentSerreAndSaturation

/-! ### 1. Gabriel's Serre Classification and Subobject Detection on `CoherentSheaf X` -/

/-- The specialization-closed subset `{x : X | ∃ E : CoherentSheaf X, T E ∧ x ∈ support E}` cut out
by a class `T` of coherent sheaves on `X`. -/
def serreSupport {X : Scheme.{u}} (T : ObjectProperty (CoherentSheaf X)) : Set X :=
  {x : X | ∃ E : CoherentSheaf X, T E ∧ x ∈ support E}

/-- Unfolding identity for `serreSupport`. -/
theorem serreSupport_def {X : Scheme.{u}} (T : ObjectProperty (CoherentSheaf X)) :
    serreSupport T = {x : X | ∃ E : CoherentSheaf X, T E ∧ x ∈ support E} := rfl

/-- Pointwise membership criterion for `serreSupport`. -/
@[simp, grind =]
theorem mem_serreSupport_iff {X : Scheme.{u}} (T : ObjectProperty (CoherentSheaf X)) (x : X) :
    x ∈ serreSupport T ↔ ∃ E : CoherentSheaf X, T E ∧ x ∈ support E := Iff.rfl

/-- For any class `T` of coherent sheaves on `X`, `serreSupport T` is closed under specialization.
-/
theorem stableUnderSpecialization_serreSupport {X : Scheme.{u}}
    (T : ObjectProperty (CoherentSheaf X)) :
    StableUnderSpecialization (serreSupport T) := fun _ _ hxy ⟨E, hTE, hxE⟩ ↦
  ⟨E, hTE, (isClosed_support E).closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr hxE) (specializes_iff_mem_closure.mp hxy)⟩

section GabrielAndAS

private lemma notMem_support_of_isZero_restrict {W R : Scheme.{u}}
    (j : R ⟶ W) [IsOpenImmersion j] {y : R} (K : CoherentSheaf W)
    (hZ : IsZero (K.obj.restrict j)) : j y ∉ support K := by
  rw [mem_support_iff, not_nontrivial_iff_subsingleton]
  exact @Equiv.subsingleton _ _
    (Scheme.Modules.restrictStalkAddEquiv j y K.obj).toEquiv.symm
    (Scheme.Modules.subsingleton_stalk_of_isZero hZ y)

private lemma shortExact_kernel_factorThruImage {C : Type*} [Category* C] [Abelian C]
    {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac,
            kernel.condition, zero_comp])).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun g hg ↦ kernel.lift f g (by
      rw [← Abelian.image.fac f, ← Category.assoc]
      exact (congrArg (· ≫ Abelian.image.ι f) hg).trans (zero_comp)))
    (fun _ _ ↦ kernel.lift_ι _ _ _)
    (fun _ _ m hm ↦ by rw [← cancel_mono (kernel.ι f), kernel.lift_ι]; exact hm))
  mono_f := inferInstance
  epi_g := inferInstance

private lemma shortExact_image_cokernel {C : Type*} [Category* C] [Abelian C]
    {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (by rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, Abelian.image.fac,
            cokernel.condition, comp_zero])).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun g hg ↦ cokernel.desc f g (by
      rw [← Abelian.image.fac f, Category.assoc]
      exact (congrArg (Abelian.factorThruImage f ≫ ·) hg).trans (comp_zero)))
    (fun _ _ ↦ cokernel.π_desc _ _ _)
    (fun _ _ m hm ↦ by rw [← cancel_epi (cokernel.π f), cokernel.π_desc]; exact hm))
  mono_f := inferInstance
  epi_g := inferInstance

private lemma prop_iff_of_kernel_of_cokernel {C : Type*} [Category* C] [Abelian C]
    (T : ObjectProperty C) [T.IsSerreClass] {A B : C} (f : A ⟶ B)
    (hker : T (kernel f)) (hcoker : T (cokernel f)) : T A ↔ T B := by
  rw [T.prop_iff_of_shortExact (shortExact_kernel_factorThruImage f),
    T.prop_iff_of_shortExact (shortExact_image_cokernel f)]
  exact ⟨fun ⟨_, him⟩ ↦ ⟨him, hcoker⟩, fun ⟨him, _⟩ ↦ ⟨hker, him⟩⟩

private lemma exists_graph_extension_of_restrict {W U : Scheme.{u}} [IsNoetherian W]
    (j : U ⟶ W) [IsOpenImmersion j]
    (A B : CoherentSheaf W) (q : A.obj.restrict j ⟶ B.obj.restrict j) :
    ∃ (G : CoherentSheaf W) (f_A : G ⟶ A) (f_B : G ⟶ B) (eG : G.obj.restrict j ≅ A.obj.restrict j),
      (Scheme.Modules.restrictFunctor j).map ((cohι W).map f_A) = eG.hom ∧
      (Scheme.Modules.restrictFunctor j).map ((cohι W).map f_B) = eG.hom ≫ q := by
  let Rj := Scheme.Modules.restrictFunctor j
  let cmp : Rj.obj (A.obj ⊞ B.obj) ⟶ Rj.obj A.obj ⊞ Rj.obj B.obj :=
    Rj.biprodComparison A.obj B.obj
  let cmp' : Rj.obj A.obj ⊞ Rj.obj B.obj ⟶ Rj.obj (A.obj ⊞ B.obj) :=
    Rj.biprodComparison' A.obj B.obj
  let γ : A.obj.restrict j ⟶ Rj.obj (A.obj ⊞ B.obj) :=
    biprod.lift (𝟙 (Rj.obj A.obj)) q ≫ cmp'
  have hγ_split : γ ≫ cmp ≫ biprod.fst = 𝟙 (Rj.obj A.obj) := by
    change (biprod.lift (𝟙 (Rj.obj A.obj)) q ≫ cmp') ≫ cmp ≫ biprod.fst = 𝟙 (Rj.obj A.obj)
    rw [Category.assoc, Functor.biprodComparison'_comp_biprodComparison_assoc, biprod.lift_fst]
  have : Mono γ := mono_of_mono_fac hγ_split
  obtain ⟨G_mod, _, _, i_mod, _, eG, heG⟩ :=
    Scheme.Modules.exists_isFiniteType_mono_restrict_iso j γ
  have : G_mod.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType G_mod).mpr
      ⟨inferInstance, inferInstance⟩
  let G : CoherentSheaf W := mkCoh G_mod
  have hcmp'_fst : cmp' ≫ Rj.map biprod.fst = biprod.fst := by
    rw [← Functor.biprodComparison_fst Rj A.obj B.obj,
      Functor.biprodComparison'_comp_biprodComparison_assoc]
  have hcmp'_snd : cmp' ≫ Rj.map biprod.snd = biprod.snd := by
    rw [← Functor.biprodComparison_snd Rj A.obj B.obj,
      Functor.biprodComparison'_comp_biprodComparison_assoc]
  refine ⟨G, ObjectProperty.homMk (i_mod ≫ biprod.fst),
    ObjectProperty.homMk (i_mod ≫ biprod.snd), eG, ?_, ?_⟩
  · change Rj.map (i_mod ≫ biprod.fst) = eG.hom
    rw [Rj.map_comp, heG]
    change (eG.hom ≫ biprod.lift (𝟙 (Rj.obj A.obj)) q ≫ cmp') ≫ Rj.map biprod.fst = eG.hom
    rw [Category.assoc, Category.assoc, hcmp'_fst, biprod.lift_fst, Category.comp_id]
  · change Rj.map (i_mod ≫ biprod.snd) = eG.hom ≫ q
    rw [Rj.map_comp, heG]
    change (eG.hom ≫ biprod.lift (𝟙 (Rj.obj A.obj)) q ≫ cmp') ≫ Rj.map biprod.snd = eG.hom ≫ q
    rw [Category.assoc, Category.assoc, hcmp'_snd, biprod.lift_snd]

private def freeBiprod (W : Scheme.{u}) [IsLocallyNoetherian W] : ℕ → CoherentSheaf W
  | 0 => 0
  | n + 1 => mkCoh (𝟙_ W.Modules) ⊞ freeBiprod W n

private lemma prop_freeBiprod {W : Scheme.{u}} [IsLocallyNoetherian W]
    (T : ObjectProperty (CoherentSheaf W)) [T.IsSerreClass]
    (hUnit : T (mkCoh (𝟙_ W.Modules))) : ∀ n : ℕ, T (freeBiprod W n)
  | 0 => T.prop_of_isZero (Limits.isZero_zero (CoherentSheaf W))
  | n + 1 => T.prop_biprod hUnit (prop_freeBiprod T hUnit n)

private def unitRestrictToTildeIso {W : Scheme.{u}} {R : CommRingCat.{u}}
    (j : Spec R ⟶ W) [IsOpenImmersion j] :
    (𝟙_ W.Modules).restrict j ≅ (tilde (ModuleCat.of R R) : (Spec R).Modules) :=
  Scheme.Modules.restrictUnitIso j ≪≫ (Scheme.Modules.isoOfSheafIso (Spec R) tildeSelf).symm

private lemma exists_epi_restrict_freeBiprod_aux {W : Scheme.{u}} [IsLocallyNoetherian W]
    {R : CommRingCat.{u}} (j : Spec R ⟶ W) [IsOpenImmersion j] (N : ModuleCat.{u} R)
    [Module.Finite R N] :
    ∃ (n : ℕ) (ψ : ((freeBiprod W n).obj).restrict j ⟶ tilde N), Epi ψ := by
  obtain ⟨n, φ, hφ_surj⟩ := Module.Finite.exists_fin' R N
  let ΓF : (Spec R).Modules ⥤ ModuleCat.{u} R := moduleSpecΓFunctor (R := R)
  let eN : ΓF.obj (tilde N) ≅ N := ((tilde.toTildeΓNatIso (R := R)).app N).symm
  let eR : ΓF.obj (tilde (ModuleCat.of R R)) ≅ ModuleCat.of R R :=
    ((tilde.toTildeΓNatIso (R := R)).app (ModuleCat.of R R)).symm
  let Rj := Scheme.Modules.restrictFunctor j
  have : PreservesBinaryBiproducts (cohι W) := preservesBinaryBiproducts_of_preservesBiproducts _
  have : PreservesBinaryBiproducts Rj := preservesBinaryBiproducts_of_preservesBiproducts _
  have hgen : ∀ (k : ℕ) (v : Fin k → N),
      ∃ ψ : ((freeBiprod W k).obj).restrict j ⟶ tilde N,
        ∀ i : Fin k, v i ∈ Set.range ((ΓF.map ψ ≫ eN.hom).hom) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨0, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro v
      obtain ⟨ψ_tail, htail⟩ := ih (fun i ↦ v i.succ)
      let f₀ : ModuleCat.of R R ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton R N (v 0))
      let eU := unitRestrictToTildeIso j
      let ψ_head : (𝟙_ W.Modules).restrict j ⟶ tilde N := eU.hom ≫ tilde.map f₀
      let hcoh_biprod : ((freeBiprod W (k + 1)).obj).restrict j ≅
          (𝟙_ W.Modules).restrict j ⊞ ((freeBiprod W k).obj).restrict j :=
        Rj.mapIso ((cohι W).mapBiprod (mkCoh (𝟙_ W.Modules)) (freeBiprod W k)) ≪≫
          Rj.mapBiprod (𝟙_ W.Modules) ((freeBiprod W k).obj)
      let ψ_tot : ((freeBiprod W (k + 1)).obj).restrict j ⟶ tilde N :=
        hcoh_biprod.hom ≫ biprod.desc ψ_head ψ_tail
      refine ⟨ψ_tot, fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i⟩
      · obtain ⟨u, hu⟩ := (ΓF.mapIso eU ≪≫ eR).toLinearEquiv.surjective (1 : R)
        refine ⟨(ΓF.map (biprod.inl ≫ hcoh_biprod.inv)).hom u, ?_⟩
        have hinl : (biprod.inl ≫ hcoh_biprod.inv) ≫ ψ_tot = ψ_head := by
          simp [ψ_tot, Category.assoc]
        have h1 : (ΓF.map ψ_tot ≫ eN.hom).hom ((ΓF.map (biprod.inl ≫ hcoh_biprod.inv)).hom u) =
            (ΓF.map ψ_head ≫ eN.hom).hom u := by rw [← hinl, ΓF.map_comp, Category.assoc]; rfl
        have hnat : ΓF.map (tilde.map f₀) ≫ eN.hom = eR.hom ≫ f₀ :=
          ((tilde.toTildeΓNatIso (R := R)).inv.naturality f₀)
        have h2 : (ΓF.map ψ_head ≫ eN.hom).hom u = f₀.hom ((ΓF.map eU.hom ≫ eR.hom).hom u) := by
          dsimp only [ψ_head]; rw [ΓF.map_comp, Category.assoc, hnat]; rfl
        have hu' : (ΓF.map eU.hom ≫ eR.hom).hom u = (1 : R) := hu
        rw [h1, h2, hu']; exact one_smul R (v 0)
      · obtain ⟨w, hw⟩ := htail i'
        refine ⟨(ΓF.map (biprod.inr ≫ hcoh_biprod.inv)).hom w, ?_⟩
        have hinr : (biprod.inr ≫ hcoh_biprod.inv) ≫ ψ_tot = ψ_tail := by
          simp [ψ_tot, Category.assoc]
        have h1 : (ΓF.map ψ_tot ≫ eN.hom).hom ((ΓF.map (biprod.inr ≫ hcoh_biprod.inv)).hom w) =
            (ΓF.map ψ_tail ≫ eN.hom).hom w := by rw [← hinr, ΓF.map_comp, Category.assoc]; rfl
        exact h1.trans hw
  obtain ⟨ψ, hψ⟩ := hgen n (fun i ↦ φ (Pi.single i 1))
  have hsurj_ψ : Function.Surjective ((ΓF.map ψ).hom) := fun y ↦ by
    let z : N := eN.hom.hom y
    obtain ⟨a, ha⟩ := hφ_surj z
    have ha_sum : a = ∑ i : Fin n, a i • Pi.single i (1 : R) := by ext i; simp [Pi.single_apply]
    have hsum : z = ∑ i : Fin n, a i • φ (Pi.single i 1) := by
      rw [← ha]; conv_lhs => rw [ha_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ LinearMap.map_smul φ (a i) (Pi.single i 1)
    have hz_mem : z ∈ LinearMap.range ((ΓF.map ψ ≫ eN.hom).hom) := by
      rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (a i) (hψ i)
    obtain ⟨x, hx⟩ := hz_mem
    exact ⟨x, eN.toLinearEquiv.injective hx⟩
  let A := ((freeBiprod W n).obj).restrict j
  have hIsoB : IsIso (tilde N : (Spec R).Modules).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) (tilde N)
  have hepi_Γ : Epi (ΓF.map ψ) := (ModuleCat.epi_iff_surjective _).mpr hsurj_ψ
  have hepi_tilde : Epi (tilde.map (ΓF.map ψ)) := (tilde.functor R).map_epi (ΓF.map ψ)
  have hepi_comp : Epi (A.fromTildeΓ ≫ ψ) := by
    have hnat : tilde.map (ΓF.map ψ) ≫ (tilde N : (Spec R).Modules).fromTildeΓ =
        A.fromTildeΓ ≫ ψ := (tilde.adjunction (R := R)).counit.naturality ψ
    rw [← hnat]
    exact @epi_comp _ _ _ _ _ _ hepi_tilde _ (@IsIso.epi_of_iso _ _ _ _ _ hIsoB)
  exact ⟨n, ψ, epi_of_epi A.fromTildeΓ ψ⟩

private lemma exists_epi_restrict_freeBiprod {W : Scheme.{u}} [IsLocallyNoetherian W]
    {R : CommRingCat.{u}} (j : Spec R ⟶ W) [IsOpenImmersion j] (M : CoherentSheaf W) :
    ∃ (n : ℕ) (q : ((freeBiprod W n).obj).restrict j ⟶ M.obj.restrict j), Epi q := by
  have : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj (M.obj.restrict j)) :=
    Scheme.Modules.finite_moduleSpecΓ (M.obj.restrict j)
  obtain ⟨n, ψ, _⟩ :=
    exists_epi_restrict_freeBiprod_aux j ((moduleSpecΓFunctor (R := R)).obj (M.obj.restrict j))
  have hIsoM : IsIso (M.obj.restrict j).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) (M.obj.restrict j)
  let eM : tilde ((moduleSpecΓFunctor (R := R)).obj (M.obj.restrict j)) ≅ M.obj.restrict j :=
    @asIso _ _ _ _ (M.obj.restrict j).fromTildeΓ hIsoM
  exact ⟨n, ψ ≫ eM.hom, epi_comp _ _⟩

private lemma exists_mono_from_ring_of_mem_support_bot {R : CommRingCat.{u}} [IsDomain R]
    (N : ModuleCat.{u} R)
    (hsupp : (⟨⊥, (Ideal.isPrime_iff).mpr
      ⟨bot_ne_top, fun h ↦ by simpa using mul_eq_zero.mp h⟩⟩ : PrimeSpectrum R) ∈
        Module.support R N) :
    ∃ φ : ModuleCat.of R R ⟶ N, Mono φ := by
  obtain ⟨s, hs⟩ := Module.mem_support_iff'.mp hsupp
  let φ : ModuleCat.of R R ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton R N s)
  have hinj : Function.Injective φ.hom := injective_iff_map_eq_zero _ |>.mpr fun r hr ↦ by
    by_contra hr0; exact hs r (by simpa using hr0) hr
  exact ⟨φ, (ModuleCat.mono_iff_injective _).mpr hinj⟩

private theorem mem_serreClass_of_isIntegral {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
    (T : ObjectProperty (CoherentSheaf W)) [T.IsSerreClass]
    (hTors : ∀ B : CoherentSheaf W, genericPoint W ∉ support B → T B)
    (hGen : ∃ H : CoherentSheaf W, T H ∧ genericPoint W ∈ support H)
    (M : CoherentSheaf W) : T M := by
  obtain ⟨U₀, hU₀, hηU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint W) trivial
  let U : W.affineOpens := ⟨U₀, hU₀⟩
  let R := Γ(W, U)
  have : Nonempty U.1 := ⟨⟨genericPoint W, hηU⟩⟩
  have : IsDomain R := IsIntegral.component_integral U.1
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let j : Spec R ⟶ W := hU₀.fromSpec
  have : IsOpenImmersion j := hU₀.isOpenImmersion_fromSpec
  let p_bot : PrimeSpectrum R :=
    ⟨⊥, (Ideal.isPrime_iff).mpr ⟨bot_ne_top, fun h ↦ by simpa using mul_eq_zero.mp h⟩⟩
  have hp_eta : hU₀.primeIdealOf ⟨genericPoint W, hηU⟩ = p_bot := by
    apply PrimeSpectrum.ext; rw [eq_bot_iff]
    have hsp : j (hU₀.primeIdealOf ⟨genericPoint W, hηU⟩) ⤳ j p_bot := by
      rw [hU₀.fromSpec_primeIdealOf ⟨genericPoint W, hηU⟩]
      exact (genericPoint_spec W).specializes trivial
    exact (PrimeSpectrum.le_iff_specializes _ p_bot).mpr
      (j.isOpenEmbedding.isInducing.specializes_iff.mp hsp)
  have hj_bot : j p_bot = genericPoint W := by
    rw [← hp_eta]; exact hU₀.fromSpec_primeIdealOf ⟨genericPoint W, hηU⟩
  let Rj := Scheme.Modules.restrictFunctor j
  have hCoker_zero_of_epi : ∀ {A B : CoherentSheaf W} (f : A ⟶ B),
      Epi (Rj.map ((cohι W).map f)) → IsZero (((cokernel f).obj).restrict j) := fun f _ ↦ by
    let eCoker : Rj.obj ((cohι W).obj (cokernel f)) ≅ cokernel (Rj.map ((cohι W).map f)) :=
      Rj.mapIso (PreservesCokernel.iso (cohι W) f) ≪≫ PreservesCokernel.iso Rj ((cohι W).map f)
    exact (Limits.isZero_cokernel_of_epi (Rj.map ((cohι W).map f))).of_iso eCoker
  have hIso_iff : ∀ {A B : CoherentSheaf W} (f : A ⟶ B),
      IsIso (Rj.map ((cohι W).map f)) → (T A ↔ T B) := fun f _ ↦ by
    let eKer : Rj.obj ((cohι W).obj (kernel f)) ≅ kernel (Rj.map ((cohι W).map f)) :=
      Rj.mapIso (PreservesKernel.iso (cohι W) f) ≪≫ PreservesKernel.iso Rj ((cohι W).map f)
    have hker_zero : IsZero (((kernel f).obj).restrict j) :=
      (Limits.isZero_kernel_of_mono (Rj.map ((cohι W).map f))).of_iso eKer
    have hker_nmem : genericPoint W ∉ support (kernel f) := by
      rw [← hj_bot]; exact notMem_support_of_isZero_restrict j (kernel f) hker_zero
    have hcoker_nmem : genericPoint W ∉ support (cokernel f) := by
      rw [← hj_bot]
      exact notMem_support_of_isZero_restrict j (cokernel f) (hCoker_zero_of_epi f inferInstance)
    exact prop_iff_of_kernel_of_cokernel T f
      (hTors (kernel f) hker_nmem) (hTors (cokernel f) hcoker_nmem)
  have hUnit : T (mkCoh (𝟙_ W.Modules)) := by
    obtain ⟨H, hTH, hηH⟩ := hGen
    let eSecH : Γ(H.obj, U) ≃ₗ[R] (moduleSpecΓFunctor (R := R)).obj (H.obj.restrict j) :=
      (hU₀.restrictFromSpecCompModuleSpecΓFunctorIso.app H.obj).symm.toLinearEquiv
    have hsupp_HSpec :
        p_bot ∈ Module.support R ((moduleSpecΓFunctor (R := R)).obj (H.obj.restrict j)) := by
      rw [← LinearEquiv.support_eq eSecH, ← hp_eta]
      exact (mem_support_iff_of_mem H (U := U) hηU).mp hηH
    obtain ⟨φ_s, _⟩ := exists_mono_from_ring_of_mem_support_bot _ hsupp_HSpec
    have hIsoH : IsIso (H.obj.restrict j).fromTildeΓ :=
      Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) (H.obj.restrict j)
    let eH : tilde ((moduleSpecΓFunctor (R := R)).obj (H.obj.restrict j)) ≅ H.obj.restrict j :=
      @asIso _ _ _ _ (H.obj.restrict j).fromTildeΓ hIsoH
    let eU := unitRestrictToTildeIso j
    let ι_s : (𝟙_ W.Modules).restrict j ⟶ H.obj.restrict j := eU.hom ≫ tilde.map φ_s ≫ eH.hom
    have : Mono (tilde.map φ_s ≫ eH.hom) := mono_comp _ _
    have : Mono ι_s := mono_comp eU.hom (tilde.map φ_s ≫ eH.hom)
    obtain ⟨L_mod, _, _, i_L_mod, _, e_L, -⟩ :=
      Scheme.Modules.exists_isFiniteType_mono_restrict_iso j ι_s
    have : L_mod.IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType L_mod).mpr
        ⟨inferInstance, inferInstance⟩
    let L : CoherentSheaf W := mkCoh L_mod
    let i_L : L ⟶ H := ObjectProperty.homMk i_L_mod
    have : Mono i_L := (mono_iff_mono_obj i_L).mpr (show Mono i_L_mod from inferInstance)
    obtain ⟨G', f_L, f_O, eG', hf_L, hf_O⟩ :=
      exists_graph_extension_of_restrict j L (mkCoh (𝟙_ W.Modules)) e_L.hom
    exact (hIso_iff f_O (hf_O.symm ▸ (eG' ≪≫ e_L).isIso_hom)).mp
      ((hIso_iff f_L (hf_L.symm ▸ eG'.isIso_hom)).mpr (T.prop_of_mono i_L hTH))
  obtain ⟨n, q, hepi_q⟩ := exists_epi_restrict_freeBiprod j M
  obtain ⟨G, f_Fn, f_M, eG, hf_Fn, hf_M⟩ :=
    exists_graph_extension_of_restrict j (freeBiprod W n) M q
  have hepi_M : Epi (Rj.map ((cohι W).map f_M)) := by
    rw [hf_M]; exact @epi_comp _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ eG.isIso_hom) _ hepi_q
  have hTG : T G := (hIso_iff f_Fn (hf_Fn.symm ▸ eG.isIso_hom)).mpr (prop_freeBiprod T hUnit n)
  exact T.prop_X₂_of_shortExact (shortExact_image_cokernel f_M)
    (T.prop_of_epi (Abelian.factorThruImage f_M) hTG)
    (hTors (cokernel f_M) (by
      rw [← hj_bot]; exact notMem_support_of_isZero_restrict j _ (hCoker_zero_of_epi f_M hepi_M)))

private def coherentPushforwardClosed {W X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : W ⟶ X) [IsClosedImmersion i] :
    CoherentSheaf W ⥤ CoherentSheaf X :=
  ObjectProperty.lift _ (cohι W ⋙ Scheme.Modules.pushforward i) fun A ↦
    Scheme.Modules.isCoherent_pushforward_of_isFinite i A.obj

private instance instAdditiveCoherentPushforwardClosed {W X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : W ⟶ X) [IsClosedImmersion i] :
    (coherentPushforwardClosed i).Additive where
  map_add {A B f g} := by
    have : (Scheme.Modules.pushforward i).Additive :=
      (Scheme.Modules.pushforward i).additive_of_preserves_binary_products
    refine (cohι X).map_injective ?_
    change (cohι W ⋙ Scheme.Modules.pushforward i).map (f + g) = _
    rw [Functor.map_add]; rfl

private lemma shortExact_map_coherentPushforwardClosed {W X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : W ⟶ X) [IsClosedImmersion i]
    {S : ShortComplex (CoherentSheaf W)} (hS : S.ShortExact) :
    (S.map (coherentPushforwardClosed i)).ShortExact := by
  have hSW : (S.map (cohι W)).ShortExact := hS.map_of_exact (cohι W)
  have : (S.map (cohι W)).X₂.IsQuasicoherent := isQuasicoherent_cohι_obj S.X₂
  have : (S.map (cohι W)).X₃.IsQuasicoherent := isQuasicoherent_cohι_obj S.X₃
  have hSX : ((S.map (cohι W)).map (Scheme.Modules.pushforward i)).ShortExact :=
    i.shortExact_pushforward_of_isAffineHom hSW
  exact { exact := (cohι X).reflects_exact_of_faithful _ hSX.exact
          mono_f := (mono_iff_mono_obj _).mpr hSX.mono_f
          epi_g := (epi_iff_epi_obj _).mpr hSX.epi_g }

private lemma isSerreClass_inverseImage_coherentPushforwardClosed {W X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : W ⟶ X) [IsClosedImmersion i]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] :
    (T.inverseImage (coherentPushforwardClosed i)).IsSerreClass := by
  let F := coherentPushforwardClosed i
  have : F.PreservesMonomorphisms := ⟨fun {A B} f _ ↦ by
    have : Mono ((cohι W).map f) := (cohι W).map_mono f
    exact (mono_iff_mono_obj (F.map f)).mpr
      ((Scheme.Modules.pushforward i).map_mono ((cohι W).map f))⟩
  have : F.PreservesEpimorphisms := ⟨fun {A B} f _ ↦ by
    have : ((cohι W).obj A).IsQuasicoherent := isQuasicoherent_cohι_obj A
    have : ((cohι W).obj B).IsQuasicoherent := isQuasicoherent_cohι_obj B
    have : Epi ((cohι W).map f) := (cohι W).map_epi f
    exact (epi_iff_epi_obj (F.map f)).mpr (i.epi_pushforward_map_of_isAffineHom ((cohι W).map f))⟩
  have : (T.inverseImage F).IsClosedUnderExtensions := ⟨fun hS h₁ h₃ ↦
    T.prop_X₂_of_shortExact (shortExact_map_coherentPushforwardClosed i hS) h₁ h₃⟩
  exact {}

private lemma support_coherentPushforwardSubscheme {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (B : CoherentSheaf I.subscheme) :
    support ((coherentPushforwardClosed I.subschemeι).obj B) =
      I.subschemeι '' support B := by
  let i := I.subschemeι
  ext x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let V : X.affineOpens := ⟨U, hU⟩
  have hV' : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let V' : I.subscheme.affineOpens := ⟨i ⁻¹ᵁ U, hV'⟩
  have : Module.Finite Γ(I.subscheme, V') Γ(B.obj, V') :=
    B.obj.finite_sections_of_isAffineOpen V'.1 hV'
  have : Module.Finite Γ(X, V) Γ(((coherentPushforwardClosed i).obj B).obj, V) :=
    ((coherentPushforwardClosed i).obj B).obj.finite_sections_of_isAffineOpen U hU
  have hann : Module.annihilator Γ(X, V) Γ(((coherentPushforwardClosed i).obj B).obj, V) =
      (Module.annihilator Γ(I.subscheme, V') Γ(B.obj, V')).comap (i.app U).hom := by
    ext r; rw [Module.mem_annihilator, Ideal.mem_comap, Module.mem_annihilator]
    exact forall_congr' fun s ↦ Iff.of_eq (congrArg (· = 0)
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul i B.obj r s))
  have hsurj : Function.Surjective (i.app U).hom := i.app_surjective U hU
  have hcomap_prime : ∀ (z : I.subscheme) (hzV : z ∈ V'.1),
      (hU.primeIdealOf ⟨i z, hzV⟩).asIdeal =
        ((hV'.primeIdealOf ⟨z, hzV⟩).asIdeal).comap (i.app U).hom := fun z hzV ↦ by
    ext r; rw [Ideal.mem_comap, ← not_iff_not]
    refine (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨i z, hzV⟩ r).symm.trans ?_
    have hpre : (i ⁻¹ᵁ X.basicOpen r : Set I.subscheme) =
        (I.subscheme.basicOpen (i.app U r) : Set I.subscheme) :=
      congrArg Opens.carrier (Scheme.preimage_basicOpen i r)
    have hmem : i z ∈ X.basicOpen r ↔ z ∈ I.subscheme.basicOpen (i.app U r) :=
      Iff.of_eq (congrArg (z ∈ ·) hpre)
    exact hmem.trans (IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hV' ⟨z, hzV⟩ (i.app U r))
  rw [mem_support_iff_of_mem _ (U := V) hxU, Module.mem_support_iff_of_finite, hann]
  constructor
  · intro hle
    have hker_le : I.ideal V ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
      rw [← I.ker_subschemeι_app V]
      exact fun r hr ↦ hle (by rw [Ideal.mem_comap, RingHom.mem_ker.mp hr]; exact zero_mem _)
    obtain ⟨z, rfl⟩ : x ∈ Set.range i := by
      rw [I.range_subschemeι]
      exact (ideal_le_primeIdealOf_iff_mem_support I hU hxU).mp hker_le
    have hzV : z ∈ V'.1 := hxU
    refine ⟨z, ?_, rfl⟩
    rw [mem_support_iff_of_mem B (U := V') hzV, Module.mem_support_iff_of_finite]
    rw [hcomap_prime z hzV] at hle
    intro b hb; obtain ⟨r, rfl⟩ := hsurj b; exact hle hb
  · rintro ⟨z, hzB, rfl⟩
    have hzV : z ∈ V'.1 := hxU
    rw [mem_support_iff_of_mem B (U := V') hzV, Module.mem_support_iff_of_finite] at hzB
    rw [hcomap_prime z hzV]; exact Ideal.comap_mono hzB

/-- **Gabriel's classification of Serre classes on a Noetherian scheme**: for any Serre class `T`
in `CoherentSheaf X` on a Noetherian scheme `X`, a coherent `𝒪_X`-module `M` belongs to `T` if and
only if `support M ⊆ serreSupport T`. -/
theorem mem_serreClass_iff_support_subset {X : Scheme.{u}} [IsNoetherian X]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] (M : CoherentSheaf X) :
    T M ↔ support M ⊆ serreSupport T := by
  refine ⟨fun hTM x hx ↦ ⟨M, hTM, hx⟩, fun hM ↦ ?_⟩
  have hNoethSpace : NoetherianSpace X := inferInstance
  suffices hInd : ∀ Y : Closeds X, (Y : Set X) ⊆ serreSupport T →
      ∀ N : CoherentSheaf X, support N ⊆ (Y : Set X) → T N from
    hInd ⟨support M, isClosed_support M⟩ hM M Set.Subset.rfl
  intro Y
  refine wellFounded_lt.induction (C := fun Y : Closeds X ↦ (Y : Set X) ⊆ serreSupport T →
      ∀ N : CoherentSheaf X, support N ⊆ (Y : Set X) → T N) Y fun Y ih hYZ N hNY ↦ ?_
  rcases eq_or_ne Y ⊥ with rfl | hY_ne_bot
  · exact T.prop_of_isZero ((support_eq_empty_iff_isZero N).mp (Set.eq_empty_of_subset hNY rfl))
  · by_cases hPre : IsPreirreducible (Y : Set X)
    · have hIrr : IsIrreducible (Y : Set X) := ⟨Closeds.coe_nonempty.mpr hY_ne_bot, hPre⟩
      let η : X := hIrr.genericPoint
      have hgen_η : IsGenericPoint η (Y : Set X) := hIrr.isGenericPoint_genericPoint Y.isClosed
      have hY_eq : Y = ⟨closure {η}, isClosed_closure⟩ := by
        ext x
        change x ∈ (Y : Set X) ↔ x ∈ closure {η}
        rw [hgen_η]
      have hηY : η ∈ (Y : Set X) := hgen_η ▸ subset_closure (Set.mem_singleton η)
      have hηZ : η ∈ serreSupport T := hYZ hηY
      let I_Y : X.IdealSheafData :=
        Scheme.IdealSheafData.vanishingIdeal ⟨closure {η}, isClosed_closure⟩
      have hsupp_IY : (I_Y.support : Set X) = (Y : Set X) := by
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hY_eq]
      have hAnn : ∀ A : CoherentSheaf X,
          (∀ V : X.affineOpens, I_Y.ideal V ≤ Module.annihilator Γ(X, V) Γ(A.obj, V)) → T A := by
        intro A hA_ann
        let W := I_Y.subscheme
        let iW := I_Y.subschemeι
        have : IsIntegral W :=
          Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton η
        have : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType iW
        let F_push := coherentPushforwardClosed iW
        let T_W : ObjectProperty (CoherentSheaf W) := T.inverseImage F_push
        have : T_W.IsSerreClass := isSerreClass_inverseImage_coherentPushforwardClosed iW T
        have hiW_gen : iW (genericPoint W) = η :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton η
        have hTors : ∀ B : CoherentSheaf W, genericPoint W ∉ support B → T_W B := fun B hB_nmem ↦ by
          let Y' : Closeds X := ⟨support (F_push.obj B), isClosed_support (F_push.obj B)⟩
          have hY'_sub_Y : (Y' : Set X) ⊆ (Y : Set X) := by
            change support (F_push.obj B) ⊆ (Y : Set X)
            rw [support_coherentPushforwardSubscheme I_Y B, ← hsupp_IY, ← I_Y.range_subschemeι]
            exact Set.image_subset_range iW (support B)
          have hη_nmem_Y' : η ∉ (Y' : Set X) := by
            change η ∉ support (F_push.obj B)
            rw [support_coherentPushforwardSubscheme I_Y B, ← hiW_gen]
            rintro ⟨z, hzB, hz_eq⟩
            exact hB_nmem (iW.isClosedEmbedding.injective hz_eq ▸ hzB)
          exact ih Y' (lt_of_le_of_ne hY'_sub_Y fun heq ↦ hη_nmem_Y' (heq.symm ▸ hηY))
            (hY'_sub_Y.trans hYZ) (F_push.obj B) Set.Subset.rfl
        have hGen : ∃ H : CoherentSheaf W, T_W H ∧ genericPoint W ∈ support H := by
          obtain ⟨E, hTE, hηE⟩ := hηZ
          let H : CoherentSheaf W :=
            ⟨(Scheme.Modules.pullback iW).obj E.obj,
              Scheme.Modules.instIsCoherentPullbackObj iW E.obj⟩
          have hη_im : iW (genericPoint W) ∈ iW '' support H := by
            rw [← support_coherentPushforwardSubscheme I_Y H, hiW_gen]
            change η ∈ support (subschemeQuot I_Y E)
            rw [support_subschemeQuot, hsupp_IY]; exact ⟨hηE, hηY⟩
          rcases hη_im with ⟨z, hzH, hz_eq⟩
          have hTQ : T (subschemeQuot I_Y E) := T.prop_of_epi (subschemeQuotπ I_Y E) hTE
          exact ⟨H, hTQ, iW.isClosedEmbedding.injective hz_eq ▸ hzH⟩
        let A_W : CoherentSheaf W :=
          ⟨(Scheme.Modules.pullback iW).obj A.obj,
            Scheme.Modules.instIsCoherentPullbackObj iW A.obj⟩
        have hIsoUnit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction iW).unit.app A.obj) :=
          Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator iW A.obj fun V ↦ by
            rw [I_Y.ker_subschemeι]; exact hA_ann V
        have hIsoπ : IsIso (subschemeQuotπ I_Y A) := by
          have : IsIso ((cohι X).map (subschemeQuotπ I_Y A)) := hIsoUnit
          exact isIso_of_fully_faithful (cohι X) (subschemeQuotπ I_Y A)
        exact T.prop_of_iso (asIso (subschemeQuotπ I_Y A)).symm
          (mem_serreClass_of_isIntegral T_W hTors hGen A_W)
      have hPow : ∀ (k : ℕ) (A : CoherentSheaf X),
          (∀ V : X.affineOpens, (I_Y.ideal V) ^ k ≤ Module.annihilator Γ(X, V) Γ(A.obj, V)) →
            T A := by
        intro k; induction k with
        | zero =>
          intro A hA0
          refine T.prop_of_isZero ((isZero_iff_isZero_obj A).mpr
            (isZero_of_subsingleton_sections _ fun j ↦ ?_))
          refine subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ ?_
          let Wj : X.affineOpens :=
            ⟨(X.affineCover.finiteSubcover.f j).opensRange, isAffineOpen_opensRange _⟩
          have h1 : (1 : Γ(X, Wj)) ∈ (I_Y.ideal Wj) ^ 0 := by
            rw [pow_zero, Ideal.one_eq_top]; trivial
          simpa using Module.mem_annihilator.mp (hA0 Wj h1) s
        | succ k ihk =>
          intro A hAk1
          have hTQ : T (subschemeQuot I_Y A) := hAnn (subschemeQuot I_Y A) fun V ↦ by
            have hV : IsAffineOpen V.1 := V.2
            intro r hr; rw [Module.mem_annihilator]; intro y
            apply (subschemeQuotSectionsEquiv I_Y A V hV).injective
            rw [map_smul, map_zero]
            obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _
              (subschemeQuotSectionsEquiv I_Y A V hV y)
            rw [← hs]
            change Submodule.Quotient.mk (r • s) = 0
            rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.smul_mem_smul hr trivial
          have hTS : T (idealSmul I_Y A) := ihk (idealSmul I_Y A) fun V ↦ by
            intro r hr; rw [Module.mem_annihilator]; intro y
            apply (idealSmulSectionsEquiv I_Y A V).injective
            rw [map_smul, map_zero]
            obtain ⟨m, hm⟩ := idealSmulSectionsEquiv I_Y A V y
            ext; change r • m = 0
            refine Submodule.smul_induction_on hm (fun a ha s _ ↦ ?_)
              (fun _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
            rw [← mul_smul]
            exact Module.mem_annihilator.mp
              (hAk1 V (by rw [pow_succ]; exact Ideal.mul_mem_mul hr ha)) s
          exact T.prop_X₂_of_shortExact (shortExact_idealSmul I_Y A) hTS hTQ
      obtain ⟨k, hk⟩ := exists_pow_le_annihilator_of_support_subset I_Y N (hsupp_IY.symm ▸ hNY)
      exact hPow k N hk
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hPre
      obtain ⟨z₁, z₂, hz₁, hz₂, hcov_z, hz₁', hz₂'⟩ := hPre
      let Y₁ : Closeds X := Y ⊓ ⟨z₁, hz₁⟩
      let Y₂ : Closeds X := Y ⊓ ⟨z₂, hz₂⟩
      have hY_sup : Y₁ ⊔ Y₂ = Y := by rw [← inf_sup_left, inf_eq_left]; exact hcov_z
      let I₁ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Y₁
      let I₂ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Y₂
      have hsupp_mul : ((I₁ * I₂).support : Set X) = (Y : Set X) := by
        rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup,
          Scheme.IdealSheafData.coe_support_vanishingIdeal,
          Scheme.IdealSheafData.coe_support_vanishingIdeal, ← Closeds.coe_sup, hY_sup]
      obtain ⟨k, hk⟩ := exists_pow_le_annihilator_of_support_subset (I₁ * I₂) N
        (hsupp_mul.symm ▸ hNY)
      let m := k + 1
      have hsupp_Q : support (subschemeQuot (I₂ ^ m) N) ⊆ (Y₂ : Set X) := by
        rw [support_subschemeQuot, Scheme.IdealSheafData.support_pow_succ,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact Set.inter_subset_right
      have hTQ : T (subschemeQuot (I₂ ^ m) N) :=
        ih Y₂ (inf_lt_left.mpr hz₂') ((Set.inter_subset_left : (Y₂ : Set X) ⊆ Y).trans hYZ)
          _ hsupp_Q
      have hsupp_S : support (idealSmul (I₂ ^ m) N) ⊆ (Y₁ : Set X) := fun x hxS ↦ by
        obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
        let V : X.affineOpens := ⟨U, hU⟩
        have := (idealSmul (I₂ ^ m) N).obj.finite_sections_of_isAffineOpen U hU
        rw [mem_support_iff_of_mem _ (U := V) hxU, Module.mem_support_iff_of_finite,
          (idealSmulSectionsEquiv (I₂ ^ m) N V).annihilator_eq] at hxS
        have hI₁_le : (I₁.ideal V) ^ m ≤
            Module.annihilator Γ(X, V)
              ↥((I₂ ^ m).ideal V • (⊤ : Submodule Γ(X, V) Γ(N.obj, V))) := by
          intro r hr; rw [Module.mem_annihilator]; rintro ⟨s, hs⟩
          ext; change r • s = 0
          rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at hs
          refine Submodule.smul_induction_on hs (fun b hb t _ ↦ ?_)
            (fun _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
          rw [← mul_smul]
          have hrb : r * b ∈ ((I₁ * I₂).ideal V) ^ m := by
            rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, mul_pow]
            exact Ideal.mul_mem_mul hr hb
          exact Module.mem_annihilator.mp (hk V (Ideal.pow_le_pow_right (Nat.le_succ k) hrb)) t
        have hI₁_prime : I₁.ideal V ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := fun r hr ↦
          (hU.primeIdealOf ⟨x, hxU⟩).isPrime.mem_of_pow_mem m
            (hxS (hI₁_le (Ideal.pow_mem_pow hr m)))
        have hxI₁ : x ∈ (I₁.support : Set X) :=
          (ideal_le_primeIdealOf_iff_mem_support I₁ hU hxU).mp hI₁_prime
        rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hxI₁
      have hTS : T (idealSmul (I₂ ^ m) N) :=
        ih Y₁ (inf_lt_left.mpr hz₁') ((Set.inter_subset_left : (Y₁ : Set X) ⊆ Y).trans hYZ)
          _ hsupp_S
      exact T.prop_X₂_of_shortExact (shortExact_idealSmul (I₂ ^ m) N) hTS hTQ

/-- **Existential form of Gabriel's classification**: every Serre class `T` in `CoherentSheaf X`
on a Noetherian scheme `X` is characterized as `{M | support M ⊆ Z}` for a specialization-closed
subset `Z ⊆ X`. -/
theorem exists_specializing_set_iff_mem_serreClass {X : Scheme.{u}} [IsNoetherian X]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] :
    ∃ Z : Set X, StableUnderSpecialization Z ∧
      ∀ M : CoherentSheaf X, T M ↔ support M ⊆ Z :=
  ⟨serreSupport T, stableUnderSpecialization_serreSupport T, mem_serreClass_iff_support_subset T⟩

/-- **Subobject detection for Serre classes on `CoherentSheaf X`**: on a Noetherian scheme `X`, if
every nonzero coherent subobject `G : Subobject F` admits a nonzero coherent subobject
`H : Subobject (G : CoherentSheaf X)` belonging to a Serre class `T`, then `F` belongs to `T`. -/
theorem mem_serreClass_of_forall_subobject {X : Scheme.{u}} [IsNoetherian X]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] (F : CoherentSheaf X)
    (hF : ∀ G : Subobject F, ¬ IsZero (G : CoherentSheaf X) →
      ∃ H : Subobject (G : CoherentSheaf X),
        ¬ IsZero (H : CoherentSheaf X) ∧ T (H : CoherentSheaf X)) :
    T F := by
  refine (mem_serreClass_iff_support_subset T F).mpr ?_
  have hass_sub : associatedPoints F ⊆ serreSupport T := fun x hx ↦ by
    obtain ⟨G, hG_ass⟩ := exists_subobject_associatedPoints_eq_singleton F hx
    obtain ⟨H, hH_ne, hTH⟩ := hF G fun hZ ↦ Set.singleton_ne_empty x
      (hG_ass ▸ (associatedPoints_eq_empty_iff_isZero _).mpr hZ)
    obtain ⟨y, hyH⟩ : (associatedPoints (H : CoherentSheaf X)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt (associatedPoints_eq_empty_iff_isZero _).mp hH_ne)
    have hyG := Set.mem_singleton_iff.mp (hG_ass ▸ associatedPoints_mono H.arrow hyH)
    subst hyG
    exact ⟨(H : CoherentSheaf X), hTH, associatedPoints_subset_support (H : CoherentSheaf X) hyH⟩
  rw [support_eq_biUnion_closure_associatedPoints]
  exact Set.iUnion₂_subset fun x hx _ hy ↦
    stableUnderSpecialization_serreSupport T (specializes_iff_mem_closure.mpr hy) (hass_sub hx)

/-- Monomorphism formulation of `mem_serreClass_of_forall_subobject`: on a Noetherian scheme `X`,
if every nonzero monomorphism `i : G ⟶ F` in `CoherentSheaf X` admits a nonzero monomorphism
`k : H ⟶ G` with `T H`, then `T F`. -/
theorem mem_serreClass_of_forall_mono {X : Scheme.{u}} [IsNoetherian X]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] (F : CoherentSheaf X)
    (hF : ∀ ⦃G : CoherentSheaf X⦄ (i : G ⟶ F) [Mono i], ¬ IsZero G →
      ∃ (H : CoherentSheaf X) (k : H ⟶ G) (_ : Mono k), ¬ IsZero H ∧ T H) :
    T F := by
  refine mem_serreClass_of_forall_subobject T F fun G hG ↦ ?_
  obtain ⟨H, k, _, hHZ, hTH⟩ := hF G.arrow hG
  exact ⟨Subobject.mk k, fun hZ ↦ hHZ (hZ.of_iso (Subobject.underlyingIso k).symm),
    T.prop_of_iso (Subobject.underlyingIso k).symm hTH⟩

/-- Lattice-order subobject formulation of `mem_serreClass_of_forall_subobject`: if every
`G : Subobject F` with `G ≠ ⊥` contains some `H ≤ G` with `H ≠ ⊥` and `T (H : CoherentSheaf X)`,
then `T F`. -/
theorem mem_serreClass_of_forall_subobject_le {X : Scheme.{u}} [IsNoetherian X]
    (T : ObjectProperty (CoherentSheaf X)) [T.IsSerreClass] (F : CoherentSheaf X)
    (hF : ∀ G : Subobject F, G ≠ ⊥ → ∃ H ≤ G, H ≠ ⊥ ∧ T (H : CoherentSheaf X)) : T F := by
  have hbot : ∀ {A : CoherentSheaf X} (U : Subobject A), U = ⊥ ↔ IsZero (U : CoherentSheaf X) :=
    fun U ↦ ⟨fun h ↦ h ▸ (Limits.isZero_zero _).of_iso Subobject.botCoeIsoZero,
      fun hZ ↦ le_bot_iff.mp (Subobject.le_of_comm 0 (hZ.eq_of_src _ _))⟩
  refine mem_serreClass_of_forall_mono T F fun G i _ hGZ ↦ ?_
  obtain ⟨H, hHG, hHbot, hTH⟩ := hF (Subobject.mk i)
    (mt (hbot _).mp fun hZ ↦ hGZ (hZ.of_iso (Subobject.underlyingIso i).symm))
  exact ⟨(H : CoherentSheaf X), Subobject.ofLE H (Subobject.mk i) hHG ≫
    (Subobject.underlyingIso i).hom, mono_comp _ _, mt (hbot H).mpr hHbot, hTH⟩

/-! ### 2. Condition `(AS)`, Saturation, and Essential Smallness of `CoherentSheaf X` -/

/-- On a Noetherian scheme `X`, `CoherentSheaf X` satisfies condition `(AS)`
(`IsSerreDetectedBySubobjects`, `\label{P:CohAS}`). -/
instance instIsSerreDetectedBySubobjectsCoherentSheaf {X : Scheme.{u}} [IsNoetherian X] :
    IsSerreDetectedBySubobjects (CoherentSheaf X) where
  prop_of_subobjects T _ F hSub :=
    mem_serreClass_of_forall_subobject_le T F fun G hG ↦ by
      obtain ⟨H, hHbot, hHG, hTH⟩ := hSub G hG
      exact ⟨H, hHG, hHbot, hTH⟩

/-- On a Noetherian scheme `X`, `CoherentSheaf X` is a saturated abelian category
(`IsSaturatedAbelian`, `\label{P:CohAS}`, `\label{C:Populated}`). -/
instance instIsSaturatedAbelianCoherentSheaf {X : Scheme.{u}} [IsNoetherian X] :
    IsSaturatedAbelian (CoherentSheaf X) :=
  isSaturatedAbelian_of_isNoetherianObject_of_isSerreDetectedBySubobjects (CoherentSheaf X)

private lemma epi_sigma_desc_of_forall_comp_eq_zero {C : Type*} [Category C] [Preadditive C]
    {ι : Type u} {F : ι → C} [HasCoproduct F] {M : C} (g : ∀ i, F i ⟶ M)
    (h : ∀ {N : C} (δ : M ⟶ N), (∀ i, g i ≫ δ = 0) → δ = 0) :
    Epi (Sigma.desc g) :=
  ⟨fun {_} φ₁ φ₂ hφ ↦ sub_eq_zero.mp <| h (φ₁ - φ₂) fun i ↦ by
    have hi : Sigma.ι F i ≫ (Sigma.desc g ≫ φ₁ - Sigma.desc g ≫ φ₂) = 0 := by
      rw [hφ, sub_self, comp_zero]
    rwa [Preadditive.comp_sub, ← Category.assoc, Sigma.ι_comp_desc,
      ← Category.assoc, Sigma.ι_comp_desc, ← Preadditive.comp_sub] at hi⟩

private noncomputable def freeYonedaSheaf (X : Scheme.{u}) (U : X.Opens) : X.Modules :=
  (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)).obj
    ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U))

private noncomputable def freeYonedaSheafHom (X : Scheme.{u})
    {M : X.Modules} (U : X.Opens) (m : Γ(M, U)) :
    freeYonedaSheaf X U ⟶ M :=
  let G := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let M₀ : SheafOfModules.{u} X.ringCatSheaf := M
  let m' : (G.obj M₀).obj (op U) := m
  show (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)).obj
      ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)) ⟶ M₀ from
    ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).homEquiv _ M₀).symm
      (PresheafOfModules.freeYonedaEquiv.symm m')

private lemma freeYonedaSheafHom_comp_eq_zero {X : Scheme.{u}}
    {M N : X.Modules} (U : X.Opens) (m : Γ(M, U))
    (δ : M ⟶ N) (h : freeYonedaSheafHom X U m ≫ δ = 0) :
    δ.app U m = 0 := by
  let G := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let M₀ : SheafOfModules.{u} X.ringCatSheaf := M
  let N₀ : SheafOfModules.{u} X.ringCatSheaf := N
  let δ₀ : M₀ ⟶ N₀ := δ
  let m' : (G.obj M₀).obj (op U) := m
  let f₀ : (PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U) ⟶ G.obj M₀ :=
    PresheafOfModules.freeYonedaEquiv.symm m'
  have h0 : (adj.homEquiv _ M₀).symm f₀ ≫ δ₀ = 0 := h
  have h1 : adj.homEquiv _ N₀ ((adj.homEquiv _ M₀).symm f₀ ≫ δ₀) = adj.homEquiv _ N₀ 0 :=
    congrArg (adj.homEquiv _ N₀) h0
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h1
  have h2 : ((G.map δ₀).app (op U)).hom ((f₀.app (op U)).hom (ModuleCat.freeMk (𝟙 U))) = 0 :=
    congrArg (fun φ : _ ⟶ G.obj N₀ ↦ (φ.app (op U)).hom (ModuleCat.freeMk (𝟙 U))) h1
  rw [PresheafOfModules.freeYonedaEquiv_symm_app (G.obj M₀) U m'] at h2
  exact h2

private noncomputable abbrev affineGenCoprod (X : Scheme.{u}) (k : X.affineOpens → ℕ) : X.Modules :=
  ∐ fun p : (Σ u : X.affineOpens, Fin (k u)) ↦ freeYonedaSheaf X p.1.1

/-- Every coherent `𝒪_X`-module on a scheme `X : Scheme.{u}` is quasi-coherent of finite type,
hence finitely generated on every affine open `U : X.affineOpens`, and therefore a quotient in the
Grothendieck abelian category `X.Modules` of a `Type u`-indexed coproduct `affineGenCoprod X k` of
sheafified Yoneda-free modules. Since `X.Modules` is `IsGrothendieckAbelian.{u}` (hence
`WellPowered.{u}`), `X.Modulesᵒᵖ` is also `WellPowered.{u}`, so `CoherentSheaf X` is
`EssentiallySmall.{u}` (`\label{Conv Size}`, `\label{C:Populated}`). -/
noncomputable scoped instance instEssentiallySmallCoherentSheaf (X : Scheme.{u}) :
    EssentiallySmall.{u} (CoherentSheaf X) := by
  classical
  have : LocallySmall.{u} (CoherentSheaf X) :=
    locallySmall_of_faithful (Scheme.Modules.isCoherent X).ι
  have : WellPowered.{u} X.Modulesᵒᵖ :=
    CategoryTheory.Abelian.wellPowered_opposite (C := X.Modules)
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hcovW (W : X.Opens) : (⨆ u : {U : X.affineOpens // U.1 ≤ W}, u.1.1) = W := by
    refine le_antisymm (iSup_le fun u ↦ u.2) fun x hxW ↦ ?_
    obtain ⟨U, hU_aff, hxU, hUW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU_aff⟩, hUW⟩, hxU⟩
  have hex_epi : ∀ (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
      ∃ (k : X.affineOpens → ℕ) (p : affineGenCoprod X k ⟶ M), Epi p := by
    intro M _ _
    choose S hS using fun u : X.affineOpens ↦
      @Module.Finite.fg_top Γ(X, u.1) Γ(M, u.1) _ _ _ (M.finite_sections_of_isAffineOpen u.1 u.2)
    let kOf (u : X.affineOpens) : ℕ := (S u).card
    let eqv (u : X.affineOpens) : Fin (kOf u) ≃ ↥(S u) := (S u).equivFin.symm
    let gi (p : Σ u : X.affineOpens, Fin (kOf u)) : freeYonedaSheaf X p.1.1 ⟶ M :=
      freeYonedaSheafHom X p.1.1 (eqv p.1 p.2).1
    refine ⟨kOf, Sigma.desc gi, epi_sigma_desc_of_forall_comp_eq_zero gi fun {N} δ hδ ↦ ?_⟩
    have happ_aff (u : X.affineOpens) (x : Γ(M, u.1)) : δ.app u.1 x = 0 := by
      have hx : x ∈ Submodule.span Γ(X, u.1) (S u : Set Γ(M, u.1)) := hS u ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        let j : Fin (kOf u) := (eqv u).symm ⟨y, hy⟩
        have hj_eq : (eqv u j).1 = y := congrArg Subtype.val ((eqv u).apply_symm_apply ⟨y, hy⟩)
        have hy0 := freeYonedaSheafHom_comp_eq_zero u.1 (eqv u j).1 δ (hδ ⟨u, j⟩)
        rwa [hj_eq] at hy0
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [Scheme.Modules.Hom.app_smul, ha, smul_zero]
    refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun sec ↦ ?_
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      (fun u : {U : X.affineOpens // U.1 ≤ W} ↦ u.1.1) W (fun u ↦ homOfLE u.2)
      (by rw [hcovW W]) _ _ fun u ↦ ?_
    have hnat := congr($(δ.mapPresheaf.naturality (homOfLE u.2).op) sec)
    simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at hnat
    dsimp only
    rw [← hnat, Scheme.Modules.Hom.zero_app]
    exact (happ_aff u.1 _).trans (map_zero (N.presheaf.map (homOfLE u.2).op).hom).symm
  have : Small.{u} (Σ k : (X.affineOpens → ℕ), Subobject (op (affineGenCoprod X k))) :=
    inferInstance
  have hex_code : ∀ sk : Skeleton (CoherentSheaf X),
      ∃ code : (Σ k : (X.affineOpens → ℕ), Subobject (op (affineGenCoprod X k))),
        Nonempty (((fromSkeleton (CoherentSheaf X)).obj sk).obj ≅ unop (code.2 : X.Modulesᵒᵖ)) := by
    intro sk
    let M : X.Modules := ((fromSkeleton (CoherentSheaf X)).obj sk).obj
    obtain ⟨k, p, hp⟩ := hex_epi M
    have : Epi p := hp
    have : Mono p.op := inferInstance
    exact ⟨⟨k, Subobject.mk p.op⟩, ⟨(Subobject.underlyingIso p.op).unop⟩⟩
  choose codeOf hcodeOf using hex_code
  refine small_of_injective (f := codeOf) fun s₁ s₂ hEq ↦ ?_
  obtain ⟨e₁⟩ := hcodeOf s₁
  obtain ⟨e₂⟩ := hcodeOf s₂
  have hiso_mod : ((fromSkeleton (CoherentSheaf X)).obj s₁).obj ≅
      ((fromSkeleton (CoherentSheaf X)).obj s₂).obj :=
    e₁ ≪≫ eqToIso (by rw [hEq]) ≪≫ e₂.symm
  have hiso_coh : (fromSkeleton (CoherentSheaf X)).obj s₁ ≅
      (fromSkeleton (CoherentSheaf X)).obj s₂ :=
    (Scheme.Modules.isCoherent X).fullyFaithfulι.preimageIso hiso_mod
  rw [← toSkeleton_fromSkeleton_obj s₁, ← toSkeleton_fromSkeleton_obj s₂]
  exact congr_toSkeleton_of_iso hiso_coh

/-- On a Noetherian scheme `X : Scheme.{u}`, `SmallModel.{u} (CoherentSheaf X)` is a saturated
small abelian category (`\label{C:Populated}`). -/
instance instIsSaturatedAbelianSmallModelCoherentSheaf {X : Scheme.{u}} [IsNoetherian X] :
    IsSaturatedAbelian (SmallModel.{u} (CoherentSheaf X)) :=
  .of_equivalence (equivSmallModel.{u} (CoherentSheaf X))

end GabrielAndAS

end CoherentSerreAndSaturation

end Papers.arxiv_2609_06428
