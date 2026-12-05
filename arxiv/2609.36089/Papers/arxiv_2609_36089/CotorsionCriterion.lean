module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Papers.arxiv_2609_36089.RingProductTransport

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Theorem C: The Cotorsion Criterion over Commutative Noetherian Rings

Following Section 1 (`inverse_limits_note.tex:L87-97`) and Section 3.3
(`inverse_limits_note.tex:L520-538`) of Chencheng Zhang, *A note on inverse limits of injective
modules* (`arXiv:2609.36089`), this module proves **Theorem C**:

1. **Global dimension at most one and hereditary ideals**: over any commutative ring `R`,
   `TauCeti.globalDimension.{u} R ≤ 1` if and only if every ideal of `R` is projective. Over a
   commutative Noetherian ring `R`, `Cot(R) ⊆ 𝓒_R` forces `TauCeti.globalDimension.{u} R ≤ 1` via
   Lemma 3.1 and projectivity of finitely presented flat ideals.
2. **Idempotent splitting and finite Dedekind product decomposition**: every nontrivial commutative
   Noetherian ring of global dimension at most one splits via Noetherian induction into a finite
   product `∏ i : Fin t, D i` of Dedekind domains (`inverse_limits_note.tex:L528`).
3. **Componentwise invariance along ring equivalences and binary products**: injectivity, flatness,
   cotorsion, `𝓛_R`, `𝓒_R`, projectivity of ideals, and countability of `PrimeSpectrum` transfer
   across ring equivalences and decompose componentwise over `R₁ × R₂`.
4. **Theorem C (`theorem_c` and `theorem_c_stabilization`)**: for a nontrivial commutative
   Noetherian ring `R`, `𝓒_R = Cot(R)` if and only if `TauCeti.globalDimension.{u} R ≤ 1` and
   `#(PrimeSpectrum R) ≤ ℵ₀`; moreover, whenever `TauCeti.globalDimension.{u} R ≤ 1`, every
   cotorsion `R`-module `C` satisfies `D × C ∈ 𝓛_R` for some injective `R`-module `D`.

## Main declarations

- `Papers.arxiv_2609_36089.globalDimension_le_one_iff_forall_projective_ideal`
- `Papers.arxiv_2609_36089.globalDimension_le_one_of_cotorsion_subset_classC`
- `Papers.arxiv_2609_36089.exists_ringEquiv_pi_dedekindDomain_of_globalDimension_le_one`
- `Papers.arxiv_2609_36089.theorem_c` (Theorem C, main biconditional)
- `Papers.arxiv_2609_36089.theorem_c_stabilization` (Theorem C, injective stabilization)
-/

public section

noncomputable section

namespace Papers.arxiv_2609_36089

open CategoryTheory
open scoped Cardinal

universe u

/-! ### Hereditary Ideals and Necessity of `gldim R ≤ 1` -/

section GlobalDimObstruction

/-- Over any commutative ring `R`, `TauCeti.globalDimension.{u} R ≤ 1` holds if and only if every
ideal of `R` is a projective `R`-module (`inverse_limits_note.tex:L527`). -/
theorem globalDimension_le_one_iff_forall_projective_ideal {R : Type u} [CommRing R] :
    TauCeti.globalDimension.{u} R ≤ 1 ↔ ∀ I : Ideal R, Module.Projective R I := by
  refine ⟨IsDomain.forall_projective_ideal_of_globalDimension_le_one, fun h ↦ ?_⟩
  refine ((TauCeti.globalDimension_le_tfae.{u} R 1).out 3 1).mp fun I ↦ ?_
  have _ : Module.Projective R I := h I
  have hprojKer : Module.Projective R (LinearMap.ker I.mkQ) :=
    Module.Projective.of_equiv (LinearEquiv.ofEq I (LinearMap.ker I.mkQ) I.ker_mkQ.symm)
  have hpd0 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker I.mkQ)) 0 :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mp
      ((IsProjective.iff_projective (R := R) (LinearMap.ker I.mkQ)).mp hprojKer)
  have hpd1 : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 1 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 0).mpr hpd0
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
    (M := ModuleCat.of R (R ⧸ I)) (Shrink.linearEquiv.{u} R (R ⧸ I)).symm 1

/-- Over a commutative Noetherian ring `R`, if `Cot(R) ⊆ 𝓒_R`, then every ideal of `R` is
projective and `TauCeti.globalDimension.{u} R ≤ 1` (`inverse_limits_note.tex:L523-527`). -/
theorem globalDimension_le_one_of_cotorsion_subset_classC {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (hCot : ∀ (C : Type u) [AddCommGroup C] [Module R C],
      Module.IsCotorsion R C → IsSummandOfCountableSurjectiveInjectiveLimit R C) :
    TauCeti.globalDimension.{u} R ≤ 1 := by
  rw [globalDimension_le_one_iff_forall_projective_ideal]
  intro J
  have _ : Module.Flat R J := submodule_flat_of_cotorsion_subset_classC hCot J
  have hFG : J.FG := IsNoetherian.noetherian J
  have _ : Module.Finite R J := Module.Finite.iff_fg.mpr hFG
  have _ : Module.FinitePresentation R J := Module.finitePresentation_of_finite R J
  exact projective_of_flat_of_finitePresentation

end GlobalDimObstruction

/-! ### Scalar Restriction along Ring Equivalences -/

section RingEquivTransport

@[ext]
private structure ResMod (R S : Type u) [CommRing R] [CommRing S]
    (f : R →+* S) (M : Type u) where
  val : M

@[reducible]
private instance instAddCommGroupResMod {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Type u) [AddCommGroup M] : AddCommGroup (ResMod R S f M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ResMod.ext (add_assoc _ _ _)
  zero_add _ := ResMod.ext (zero_add _)
  add_zero _ := ResMod.ext (add_zero _)
  nsmul_zero _ := ResMod.ext (zero_nsmul _)
  nsmul_succ n x := ResMod.ext (succ_nsmul x.val n)
  sub_eq_add_neg _ _ := ResMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' x := ResMod.ext (zero_zsmul x.val)
  zsmul_succ' n x := ResMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ResMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ResMod.ext (neg_add_cancel _)
  add_comm _ _ := ResMod.ext (add_comm _ _)

@[reducible]
private instance instModuleResMod {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    Module R (ResMod R S f M) where
  smul r x := ⟨f r • x.val⟩
  one_smul x := ResMod.ext (by change f 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r₁ r₂ x := ResMod.ext (by
    change f (r₁ * r₂) • x.val = f r₁ • f r₂ • x.val
    rw [map_mul, mul_smul])
  smul_zero r := ResMod.ext (smul_zero (f r))
  smul_add r x y := ResMod.ext (smul_add (f r) x.val y.val)
  add_smul r₁ r₂ x := ResMod.ext (by
    change f (r₁ + r₂) • x.val = f r₁ • x.val + f r₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := ResMod.ext (by change f 0 • x.val = 0; rw [map_zero, zero_smul])

private def resLin {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    (φ : M₁ →ₗ[S] M₂) : ResMod R S e.toRingHom M₁ →ₗ[R] ResMod R S e.toRingHom M₂ where
  toFun x := ⟨φ x.val⟩
  map_add' x y := ResMod.ext (map_add φ x.val y.val)
  map_smul' r x := ResMod.ext (map_smul φ (e r) x.val)

private def unresLin {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    (ψ : ResMod R S e.toRingHom M₁ →ₗ[R] ResMod R S e.toRingHom M₂) : M₁ →ₗ[S] M₂ where
  toFun x := (ψ ⟨x⟩).val
  map_add' x y := congrArg ResMod.val (map_add ψ ⟨x⟩ ⟨y⟩)
  map_smul' s x := by
    have h := congrArg ResMod.val (map_smul ψ (e.symm s) ⟨x⟩)
    change (ψ ⟨e (e.symm s) • x⟩).val = e (e.symm s) • (ψ ⟨x⟩).val at h
    simpa [e.apply_symm_apply] using h

private def resUnresEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (N : Type u) [AddCommGroup N] [Module R N] :
    ResMod R S e.toRingHom (ResMod S R e.symm.toRingHom N) ≃ₗ[R] N where
  toFun x := x.val.val
  invFun n := ⟨⟨n⟩⟩
  map_add' _ _ := rfl
  map_smul' r x := by
    change e.symm (e r) • x.val.val = r • x.val.val
    rw [e.symm_apply_apply]
  left_inv _ := rfl
  right_inv _ := rfl

private theorem resMod_injective {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {E : Type u} [AddCommGroup E] [Module S E] (hE : Module.Injective S E) :
    Module.Injective R (ResMod R S e.toRingHom E) where
  out X Y _ _ _ _ f hf g := by
    let fS : ResMod S R e.symm.toRingHom X →ₗ[S] ResMod S R e.symm.toRingHom Y :=
      resLin e.symm f
    have hfS : Function.Injective fS := fun x y hxy ↦ ResMod.ext (hf (congrArg ResMod.val hxy))
    let gS : ResMod S R e.symm.toRingHom X →ₗ[S] E :=
      { toFun := fun x ↦ (g x.val).val
        map_add' := fun x y ↦ congrArg ResMod.val (map_add g x.val y.val)
        map_smul' := fun s x ↦ by
          have h := congrArg ResMod.val (map_smul g (e.symm s) x.val)
          change (g (e.symm s • x.val)).val = e (e.symm s) • (g x.val).val at h
          rwa [e.apply_symm_apply] at h }
    have _ : Module.Injective S E := hE
    obtain ⟨hS, hhS⟩ := Module.Injective.out fS hfS gS
    refine ⟨{ toFun := fun y ↦ ⟨hS ⟨y⟩⟩
              map_add' := fun y₁ y₂ ↦ ResMod.ext (map_add hS ⟨y₁⟩ ⟨y₂⟩)
              map_smul' := fun r y ↦ ResMod.ext (by
                change hS ⟨r • y⟩ = e r • hS ⟨y⟩
                have hr : (⟨r • y⟩ : ResMod S R e.symm.toRingHom Y) = e r • ⟨y⟩ :=
                  ResMod.ext (by
                    change r • y = e.symm (e r) • y
                    rw [e.symm_apply_apply])
                rw [hr, map_smul]) },
      fun x ↦ ResMod.ext (hhS ⟨x⟩)⟩

private theorem resMod_projective {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {P : Type u} [AddCommGroup P] [Module S P] (hP : Module.Projective S P) :
    Module.Projective R (ResMod R S e.toRingHom P) := by
  have _ : Module.Projective S P := hP
  refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf ↦ ?_
  let fS := resLin e.symm f
  have hfS : Function.Surjective fS := fun b ↦ by
    obtain ⟨a, ha⟩ := hf b.val
    exact ⟨⟨a⟩, ResMod.ext ha⟩
  let gS : P →ₗ[S] ResMod S R e.symm.toRingHom B :=
    { toFun := fun p ↦ ⟨g ⟨p⟩⟩
      map_add' := fun p₁ p₂ ↦ ResMod.ext (map_add g ⟨p₁⟩ ⟨p₂⟩)
      map_smul' := fun s p ↦ ResMod.ext (by
        have h := map_smul g (e.symm s) ⟨p⟩
        change g ⟨e (e.symm s) • p⟩ = e.symm s • g ⟨p⟩ at h
        rwa [e.apply_symm_apply] at h) }
  obtain ⟨hS, hhS⟩ := Module.projective_lifting_property fS gS hfS
  refine ⟨{ toFun := fun p ↦ (hS p.val).val
            map_add' := fun p₁ p₂ ↦ congrArg ResMod.val (map_add hS p₁.val p₂.val)
            map_smul' := fun r p ↦ by
              have h := congrArg ResMod.val (map_smul hS (e r) p.val)
              change (hS (e r • p.val)).val = e.symm (e r) • (hS p.val).val at h
              rwa [e.symm_apply_apply] at h }, ?_⟩
  ext p
  exact congrArg ResMod.val (LinearMap.congr_fun hhS p.val)

private theorem resMod_classL {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {L : Type u} [AddCommGroup L] [Module S L] (hL : IsCountableSurjectiveInjectiveLimit S L) :
    IsCountableSurjectiveInjectiveLimit R (ResMod R S e.toRingHom L) := by
  obtain ⟨I, _, _, hInj, p, hp, ⟨eL⟩⟩ :=
    isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hL
  let IR : ℕ → Type u := fun n ↦ ResMod R S e.toRingHom (I n)
  let pR : ∀ n : ℕ, IR (n + 1) →ₗ[R] IR n := fun n ↦ resLin e (p n)
  have hInjR : ∀ n : ℕ, Module.Injective R (IR n) := fun n ↦ resMod_injective e (hInj n)
  have hpR : ∀ n : ℕ, Function.Surjective (pR n) := fun n y ↦ by
    obtain ⟨x, hx⟩ := hp n y.val
    exact ⟨⟨x⟩, ResMod.ext hx⟩
  let eLim : ResMod R S e.toRingHom L ≃ₗ[R] towerLimitSubmodule pR :=
    { toFun := fun x ↦ ⟨fun n ↦ ⟨(eL x.val).1 n⟩, fun n ↦ ResMod.ext ((eL x.val).2 n)⟩
      invFun := fun t ↦ ⟨eL.symm ⟨fun n ↦ (t.1 n).val, fun n ↦ congrArg ResMod.val (t.2 n)⟩⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ ResMod.ext (by
        change (eL (x.val + y.val)).1 n = (eL x.val).1 n + (eL y.val).1 n
        rw [map_add]; rfl))
      map_smul' := fun r x ↦ Subtype.ext (funext fun n ↦ ResMod.ext (by
        change (eL (e r • x.val)).1 n = e r • (eL x.val).1 n
        rw [map_smul]; rfl))
      left_inv := fun x ↦ ResMod.ext (eL.symm_apply_apply x.val)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ ResMod.ext (by simp)) }
  exact isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
    ⟨IR, inferInstance, inferInstance, hInjR, pR, hpR, ⟨eLim⟩⟩

private theorem resMod_classC {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {C : Type u} [AddCommGroup C] [Module S C]
    (hC : IsSummandOfCountableSurjectiveInjectiveLimit S C) :
    IsSummandOfCountableSurjectiveInjectiveLimit R (ResMod R S e.toRingHom C) := by
  rw [isSummandOfCountableSurjectiveInjectiveLimit_iff] at hC ⊢
  obtain ⟨L, _, _, hL, i, r, hri⟩ := hC
  refine ⟨ResMod R S e.toRingHom L, inferInstance, inferInstance, resMod_classL e hL,
    resLin e i, resLin e r, ?_⟩
  apply LinearMap.ext
  intro x
  exact ResMod.ext (LinearMap.congr_fun hri x.val)

private theorem resMod_isFlat {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (e : R ≃+* S)
    {F : Type u} [AddCommGroup F] [Module S F] (hF : Module.IsFlat S F) :
    Module.IsFlat R (ResMod R S e.toRingHom F) := by
  classical
  rw [Module.isFlat_iff]
  intro P _ _ hFP f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := P)
  let sS : Finset (ResMod S R e.symm.toRingHom P) := s.map ⟨fun p ↦ ⟨p⟩, fun _ _ h ↦
    congrArg ResMod.val h⟩
  have hspanS : Submodule.span S (sS : Set (ResMod S R e.symm.toRingHom P)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p⟩ _
    have hp : p ∈ Submodule.span R (s : Set P) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span ?_) (zero_mem _)
      (fun _ _ _ _ ih₁ ih₂ ↦ add_mem ih₁ ih₂)
      (fun r x _ ih ↦ ?_) hp
    · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    · have hsmul : (⟨r • x⟩ : ResMod S R e.symm.toRingHom P) = e r • ⟨x⟩ :=
        ResMod.ext (by change r • x = e.symm (e r) • x; rw [e.symm_apply_apply])
      exact hsmul ▸ Submodule.smul_mem _ (e r) ih
  have _ : Module.Finite S (ResMod S R e.symm.toRingHom P) := ⟨⟨sS, hspanS⟩⟩
  have _ : Module.FinitePresentation S (ResMod S R e.symm.toRingHom P) :=
    Module.finitePresentation_of_finite S _
  let fS : ResMod S R e.symm.toRingHom P →ₗ[S] F :=
    { toFun := fun p ↦ (f p.val).val
      map_add' := fun p₁ p₂ ↦ congrArg ResMod.val (map_add f p₁.val p₂.val)
      map_smul' := fun r p ↦ by
        have h := congrArg ResMod.val (map_smul f (e.symm r) p.val)
        change (f (e.symm r • p.val)).val = e (e.symm r) • (f p.val).val at h
        rwa [e.apply_symm_apply] at h }
  obtain ⟨k, gS, hS, hghS⟩ := (Module.isFlat_iff S F).mp hF fS
  let gR : P →ₗ[R] (Fin k →₀ R) :=
    { toFun := fun p ↦ (gS ⟨p⟩).mapRange e.symm (map_zero e.symm)
      map_add' := fun p₁ p₂ ↦ by
        ext i
        have ha : (⟨p₁ + p₂⟩ : ResMod S R e.symm.toRingHom P) = ⟨p₁⟩ + ⟨p₂⟩ := rfl
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply, ha, map_add]
      map_smul' := fun r p ↦ by
        ext i
        change e.symm ((gS ⟨r • p⟩) i) = r * e.symm ((gS ⟨p⟩) i)
        have hr : (⟨r • p⟩ : ResMod S R e.symm.toRingHom P) = e r • ⟨p⟩ :=
          ResMod.ext (by change r • p = e.symm (e r) • p; rw [e.symm_apply_apply])
        rw [hr, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply] }
  let hR : (Fin k →₀ R) →ₗ[R] ResMod R S e.toRingHom F :=
    { toFun := fun u ↦ ⟨hS (u.mapRange e (map_zero e))⟩
      map_add' := fun u₁ u₂ ↦ ResMod.ext (by
        have hm : (u₁ + u₂).mapRange e (map_zero e) =
            u₁.mapRange e (map_zero e) + u₂.mapRange e (map_zero e) := by
          ext i; simp [map_add]
        rw [hm, map_add]
        rfl)
      map_smul' := fun r u ↦ ResMod.ext (by
        have hm : (r • u).mapRange e (map_zero e) = e r • u.mapRange e (map_zero e) := by
          ext i; simp [map_mul]
        rw [hm, map_smul]
        rfl) }
  refine ⟨k, gR, hR, ?_⟩
  ext p
  have hmap_id : ((gS ⟨p⟩).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e) = gS ⟨p⟩ := by
    ext i; simp
  change (f p).val = hS (((gS ⟨p⟩).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e))
  rw [hmap_id]
  exact LinearMap.congr_fun hghS ⟨p⟩

private theorem resMod_isCotorsion {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] (e : R ≃+* S)
    {C : Type u} [AddCommGroup C] [Module S C] (hC : Module.IsCotorsion S C) :
    Module.IsCotorsion R (ResMod R S e.toRingHom C) := by
  rw [Module.isCotorsion_iff] at hC ⊢
  intro A B _ _ _ _ i hi hFlatQ
  rw [LinearMap.isRelInjective_iff]
  intro φ
  let iS := resLin e.symm i
  have hiS : Function.Injective iS := fun x y h ↦ ResMod.ext (hi (congrArg ResMod.val h))
  let qMap : ResMod S R e.symm.toRingHom B →ₗ[S]
      ResMod S R e.symm.toRingHom (B ⧸ LinearMap.range i) :=
    resLin e.symm (LinearMap.range i).mkQ
  have hq_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ q.val
    exact ⟨⟨b⟩, ResMod.ext hb⟩
  have hq_ker : LinearMap.ker qMap = LinearMap.range iS := by
    ext b
    rw [LinearMap.mem_ker]
    change (⟨(LinearMap.range i).mkQ b.val⟩ : ResMod S R e.symm.toRingHom _) = 0 ↔
      b ∈ LinearMap.range iS
    constructor
    · intro h0
      have hb0 : (LinearMap.range i).mkQ b.val = 0 := congrArg ResMod.val h0
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb0
      exact ⟨⟨a⟩, ResMod.ext ha⟩
    · rintro ⟨a, ha⟩
      exact ResMod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a.val, congrArg ResMod.val ha⟩)
  let qEquiv : (ResMod S R e.symm.toRingHom B ⧸ LinearMap.range iS) ≃ₗ[S]
      ResMod S R e.symm.toRingHom (B ⧸ LinearMap.range i) :=
    (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (qMap.quotKerEquivOfSurjective hq_surj)
  have hFlatQS : Module.IsFlat S (ResMod S R e.symm.toRingHom B ⧸ LinearMap.range iS) :=
    (isFlat_congr qEquiv).mpr (resMod_isFlat e.symm hFlatQ)
  let φS : ResMod S R e.symm.toRingHom A →ₗ[S] C :=
    { toFun := fun a ↦ (φ a.val).val
      map_add' := fun a₁ a₂ ↦ congrArg ResMod.val (map_add φ a₁.val a₂.val)
      map_smul' := fun s a ↦ by
        have h := congrArg ResMod.val (map_smul φ (e.symm s) a.val)
        change (φ (e.symm s • a.val)).val = e (e.symm s) • (φ a.val).val at h
        rwa [e.apply_symm_apply] at h }
  obtain ⟨ψS, hψS⟩ := (LinearMap.isRelInjective_iff _ _).mp (hC iS hiS hFlatQS) φS
  refine ⟨{ toFun := fun b ↦ ⟨ψS ⟨b⟩⟩
            map_add' := fun b₁ b₂ ↦ ResMod.ext (map_add ψS ⟨b₁⟩ ⟨b₂⟩)
            map_smul' := fun r b ↦ ResMod.ext (by
              have hr : (⟨r • b⟩ : ResMod S R e.symm.toRingHom B) = e r • ⟨b⟩ :=
                ResMod.ext (by change r • b = e.symm (e r) • b; rw [e.symm_apply_apply])
              rw [hr, map_smul]
              rfl) }, ?_⟩
  apply LinearMap.ext
  intro a
  exact ResMod.ext (LinearMap.congr_fun hψS ⟨a⟩)

private theorem ringEquiv_forall_projective_ideal_iff {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    (∀ I : Ideal R, Module.Projective R I) ↔ (∀ J : Ideal S, Module.Projective S J) := by
  constructor
  · intro hR J
    let I : Ideal R := J.comap e.toRingHom
    have hProjI : Module.Projective S (ResMod S R e.symm.toRingHom I) :=
      resMod_projective e.symm (hR I)
    let eqIJ : ResMod S R e.symm.toRingHom I ≃ₗ[S] J :=
      { toFun := fun x ↦ ⟨e x.val.1, x.val.2⟩
        invFun := fun y ↦ ⟨⟨e.symm y.1, by
          change e (e.symm y.1) ∈ J
          rw [e.apply_symm_apply]
          exact y.2⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.val.1 x₂.val.1)
        map_smul' := fun s x ↦ Subtype.ext (by
          change e (e.symm s * x.val.1) = s * e x.val.1
          rw [map_mul, e.apply_symm_apply])
        left_inv := fun x ↦ ResMod.ext (Subtype.ext (e.symm_apply_apply x.val.1))
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    have _ := hProjI
    exact Module.Projective.of_equiv eqIJ
  · intro hS I
    let J : Ideal S := I.comap e.symm.toRingHom
    have hProjJ : Module.Projective R (ResMod R S e.toRingHom J) :=
      resMod_projective e (hS J)
    let eqJI : ResMod R S e.toRingHom J ≃ₗ[R] I :=
      { toFun := fun x ↦ ⟨e.symm x.val.1, x.val.2⟩
        invFun := fun y ↦ ⟨⟨e y.1, by
          change e.symm (e y.1) ∈ I
          rw [e.symm_apply_apply]
          exact y.2⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e.symm x₁.val.1 x₂.val.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          change e.symm (e r * x.val.1) = r * e.symm x.val.1
          rw [map_mul, e.symm_apply_apply])
        left_inv := fun x ↦ ResMod.ext (Subtype.ext (e.apply_symm_apply x.val.1))
        right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
    have _ := hProjJ
    exact Module.Projective.of_equiv eqJI

private def primeSpectrumEquivOfRingEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : PrimeSpectrum S ≃ PrimeSpectrum R where
  toFun q := ⟨q.asIdeal.comap e.toRingHom, q.isPrime.comap e.toRingHom⟩
  invFun p := ⟨p.asIdeal.comap e.symm.toRingHom, p.isPrime.comap e.symm.toRingHom⟩
  left_inv q := PrimeSpectrum.ext (by ext s; change e (e.symm s) ∈ q.asIdeal ↔ s ∈ q.asIdeal; simp)
  right_inv p := PrimeSpectrum.ext (by ext r; change e.symm (e r) ∈ p.asIdeal ↔ r ∈ p.asIdeal; simp)

private theorem ringEquiv_classC_eq_cotorsion_iff {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (e : R ≃+* S) :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
        IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M) ↔
      (∀ (N : Type u) [AddCommGroup N] [Module S N],
        IsSummandOfCountableSurjectiveInjectiveLimit S N ↔ Module.IsCotorsion S N) := by
  constructor
  · intro hR N _ _
    have hRN := hR (ResMod R S e.toRingHom N)
    constructor
    · intro hNC
      have hCotR : Module.IsCotorsion R (ResMod R S e.toRingHom N) :=
        hRN.mp (resMod_classC e hNC)
      exact isCotorsion_congr (resUnresEquiv e.symm N) |>.mp (resMod_isCotorsion e.symm hCotR)
    · intro hNCot
      have hCR : IsSummandOfCountableSurjectiveInjectiveLimit R (ResMod R S e.toRingHom N) :=
        hRN.mpr (resMod_isCotorsion e hNCot)
      exact (resMod_classC e.symm hCR).of_linearEquiv (resUnresEquiv e.symm N)
  · intro hS M _ _
    have hSM := hS (ResMod S R e.symm.toRingHom M)
    constructor
    · intro hMC
      have hCotS : Module.IsCotorsion S (ResMod S R e.symm.toRingHom M) :=
        hSM.mp (resMod_classC e.symm hMC)
      exact isCotorsion_congr (resUnresEquiv e M) |>.mp (resMod_isCotorsion e hCotS)
    · intro hMCot
      have hCS : IsSummandOfCountableSurjectiveInjectiveLimit S (ResMod S R e.symm.toRingHom M) :=
        hSM.mpr (resMod_isCotorsion e.symm hMCot)
      exact (resMod_classC e hCS).of_linearEquiv (resUnresEquiv e M)

private theorem ringEquiv_stabilization {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (e : R ≃+* S)
    (hStabS : ∀ (C : Type u) [AddCommGroup C] [Module S C], Module.IsCotorsion S C →
      ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module S D),
        Module.Injective S D ∧ IsCountableSurjectiveInjectiveLimit S (D × C))
    (C : Type u) [AddCommGroup C] [Module R C] (hC : Module.IsCotorsion R C) :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module R D),
      Module.Injective R D ∧ IsCountableSurjectiveInjectiveLimit R (D × C) := by
  obtain ⟨DS, _, _, hInjDS, hDCS⟩ :=
    hStabS (ResMod S R e.symm.toRingHom C) (resMod_isCotorsion e.symm hC)
  let DR := ResMod R S e.toRingHom DS
  have hInjDR : Module.Injective R DR := resMod_injective e hInjDS
  have hResProd : IsCountableSurjectiveInjectiveLimit R
      (ResMod R S e.toRingHom (DS × ResMod S R e.symm.toRingHom C)) :=
    resMod_classL e hDCS
  let eProd : ResMod R S e.toRingHom (DS × ResMod S R e.symm.toRingHom C) ≃ₗ[R] DR × C :=
    { toFun := fun z ↦ (⟨z.val.1⟩, z.val.2.val)
      invFun := fun z ↦ ⟨(z.1.val, ⟨z.2⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ Prod.ext rfl (by
        change e.symm (e r) • z.val.2.val = r • z.val.2.val
        rw [e.symm_apply_apply])
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨DR, inferInstance, inferInstance, hInjDR, hResProd.of_linearEquiv eProd⟩

end RingEquivTransport


/-! ### Idempotent Splitting and Noetherian Induction (Proof of Theorem C) -/

section TheoremC

private theorem exists_idempotent_of_forall_projective_ideal_of_not_isDomain {Q : Type u}
    [CommRing Q] [Nontrivial Q]
    (hProj : ∀ I : Ideal Q, Module.Projective Q I) (hNotDom : ¬ IsDomain Q) :
    ∃ f : Q, f * f = f ∧ f ≠ 0 ∧ f ≠ 1 := by
  have hex_zd : ∃ a b : Q, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
    by_contra! hno
    have _ : NoZeroDivisors Q :=
      ⟨fun {a b} hab ↦ by
        by_cases ha : a = 0
        · exact Or.inl ha
        · by_cases hb : b = 0
          · exact Or.inr hb
          · exact False.elim (hno a b ha hb hab)⟩
    exact hNotDom (NoZeroDivisors.to_isDomain Q)
  obtain ⟨a, b, ha0, hb0, hab⟩ := hex_zd
  let I : Ideal Q := Ideal.span {a}
  let μ : Q →ₗ[Q] I :=
    { toFun := fun q ↦ ⟨q * a, Ideal.mul_mem_left I q (Ideal.subset_span rfl)⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (add_mul q₁ q₂ a)
      map_smul' := fun c q ↦ Subtype.ext (mul_assoc c q a) }
  have hμ_surj : Function.Surjective μ := fun y ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp y.2
    exact ⟨q, Subtype.ext hq⟩
  have _ : Module.Projective Q I := hProj I
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property μ LinearMap.id hμ_surj
  let a' : I := ⟨a, Ideal.subset_span rfl⟩
  let f : Q := σ a'
  have hfa : f * a = a := congrArg Subtype.val (LinearMap.congr_fun hσ a')
  have hann : ∀ q : Q, q * a = 0 → q * f = 0 := fun q hqa ↦ by
    have hsmul : q • a' = 0 := Subtype.ext hqa
    calc
      q * f = q • σ a' := rfl
      _ = σ (q • a') := (map_smul σ q a').symm
      _ = σ 0 := by rw [hsmul]
      _ = 0 := map_zero σ
  have hf_idem : f * f = f := by
    have h1fa : (1 - f) * a = 0 := by rw [sub_mul, one_mul, hfa, sub_self]
    have h1ff : (1 - f) * f = 0 := hann (1 - f) h1fa
    rw [sub_mul, one_mul] at h1ff
    exact (sub_eq_zero.mp h1ff).symm
  have hf_ne0 : f ≠ 0 := fun hf0 ↦ ha0 (by rw [← hfa, hf0, zero_mul])
  have hf_ne1 : f ≠ 1 := fun hf1 ↦ hb0 (by
    have hba : b * a = 0 := by rw [mul_comm, hab]
    have hbf : b * f = 0 := hann b hba
    rw [hf1, mul_one] at hbf
    exact hbf)
  exact ⟨f, hf_idem, hf_ne0, hf_ne1⟩

private def idempotentQuotientProdEquiv {Q : Type u} [CommRing Q] {f : Q}
    (hf : f * f = f) :
    Q ≃+* (Q ⧸ Ideal.span {1 - f}) × (Q ⧸ Ideal.span {f}) := by
  let I₁ : Ideal Q := Ideal.span {1 - f}
  let I₂ : Ideal Q := Ideal.span {f}
  have hf1f : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf, sub_self]
  have h1ff : (1 - f) * f = 0 := by rw [mul_comm, hf1f]
  let mulF : Q →ₗ[Q] Q :=
    { toFun := fun x ↦ x * f
      map_add' := fun x y ↦ add_mul x y f
      map_smul' := fun c x ↦ mul_assoc c x f }
  let mul1F : Q →ₗ[Q] Q :=
    { toFun := fun y ↦ y * (1 - f)
      map_add' := fun x y ↦ add_mul x y (1 - f)
      map_smul' := fun c y ↦ mul_assoc c y (1 - f) }
  let lift₁ : (Q ⧸ I₁) →ₗ[Q] Q := I₁.liftQ mulF (by
    rw [Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact h1ff)
  let lift₂ : (Q ⧸ I₂) →ₗ[Q] Q := I₂.liftQ mul1F (by
    rw [Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact hf1f)
  refine
    { toFun := fun q ↦ (Ideal.Quotient.mk I₁ q, Ideal.Quotient.mk I₂ q)
      invFun := fun z ↦ lift₁ z.1 + lift₂ z.2
      left_inv := fun q ↦ by
        change q * f + q * (1 - f) = q
        ring
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        refine Prod.ext ?_ ?_
        · apply sub_eq_zero.mp
          change Ideal.Quotient.mk I₁ (x * f + y * (1 - f)) - Ideal.Quotient.mk I₁ x = 0
          rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton'.mpr ⟨y - x, by ring⟩
        · apply sub_eq_zero.mp
          change Ideal.Quotient.mk I₂ (x * f + y * (1 - f)) - Ideal.Quotient.mk I₂ y = 0
          rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton'.mpr ⟨x - y, by ring⟩
      map_mul' := fun q₁ q₂ ↦ Prod.ext (map_mul _ q₁ q₂) (map_mul _ q₁ q₂)
      map_add' := fun q₁ q₂ ↦ Prod.ext (map_add _ q₁ q₂) (map_add _ q₁ q₂) }

private def quotComapRingEquiv {R : Type u} [CommRing R] (J : Ideal R)
    (I : Ideal (R ⧸ J)) :
    ((R ⧸ J) ⧸ I) ≃+* (R ⧸ I.comap (Ideal.Quotient.mk J)) := by
  let π : R →+* (R ⧸ J) ⧸ I := (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk J)
  have hπ_surj : Function.Surjective π :=
    (Ideal.Quotient.mk_surjective).comp (Ideal.Quotient.mk_surjective)
  have hπ_ker : RingHom.ker π = I.comap (Ideal.Quotient.mk J) := by
    ext r
    simp [π, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.quotientKerEquivOfSurjective hπ_surj).symm.trans (Ideal.quotEquivOfEq hπ_ker)

private def ringEquivQuotBot (R : Type u) [CommRing R] : R ≃+* (R ⧸ (⊥ : Ideal R)) :=
  (RingEquiv.quotientBot R).symm

private theorem quotient_split_of_not_isDomain {R : Type u} [CommRing R]
    (J : Ideal R) (hJ : J ≠ ⊤)
    (hProj : ∀ K : Ideal (R ⧸ J), Module.Projective (R ⧸ J) K)
    (hNotDom : ¬ IsDomain (R ⧸ J)) :
    ∃ (J₁ J₂ : Ideal R), J < J₁ ∧ J < J₂ ∧ J₁ ≠ ⊤ ∧ J₂ ≠ ⊤ ∧
      Nonempty ((R ⧸ J) ≃+* (R ⧸ J₁) × (R ⧸ J₂)) := by
  have _ : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨f, hf_idem, hf_ne0, hf_ne1⟩ :=
    exists_idempotent_of_forall_projective_ideal_of_not_isDomain hProj hNotDom
  let I₁ : Ideal (R ⧸ J) := Ideal.span {1 - f}
  let I₂ : Ideal (R ⧸ J) := Ideal.span {f}
  have hf1f : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf_idem, sub_self]
  have hI₁_ne_top : I₁ ≠ ⊤ := fun htop ↦ by
    have h1I₁ : (1 : R ⧸ J) ∈ I₁ := htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1I₁
    have hmul : (c * (1 - f)) * f = 1 * f := congrArg (· * f) hc
    rw [mul_assoc, mul_comm (1 - f) f, hf1f, mul_zero, one_mul] at hmul
    exact hf_ne0 hmul.symm
  have hI₂_ne_top : I₂ ≠ ⊤ := fun htop ↦ by
    have h1I₂ : (1 : R ⧸ J) ∈ I₂ := htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1I₂
    have hmul : (c * f) * (1 - f) = 1 * (1 - f) := congrArg (· * (1 - f)) hc
    rw [mul_assoc, hf1f, mul_zero, one_mul] at hmul
    exact hf_ne1 (sub_eq_zero.mp hmul.symm).symm
  let J₁ : Ideal R := I₁.comap (Ideal.Quotient.mk J)
  let J₂ : Ideal R := I₂.comap (Ideal.Quotient.mk J)
  have hJJ₁ : J < J₁ := by
    refine lt_of_le_of_ne (fun r hr ↦ ?_) (fun heq ↦ ?_)
    · change Ideal.Quotient.mk J r ∈ I₁
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact I₁.zero_mem
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (1 - f)
      have hrJ₁ : r ∈ J₁ := by
        change Ideal.Quotient.mk J r ∈ I₁
        rw [hr]
        exact Ideal.subset_span rfl
      have hmk0 : Ideal.Quotient.mk J r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (heq ▸ hrJ₁)
      exact hf_ne1 (sub_eq_zero.mp (hr.symm.trans hmk0)).symm
  have hJJ₂ : J < J₂ := by
    refine lt_of_le_of_ne (fun r hr ↦ ?_) (fun heq ↦ ?_)
    · change Ideal.Quotient.mk J r ∈ I₂
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact I₂.zero_mem
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective f
      have hrJ₂ : r ∈ J₂ := by
        change Ideal.Quotient.mk J r ∈ I₂
        rw [hr]
        exact Ideal.subset_span rfl
      have hmk0 : Ideal.Quotient.mk J r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (heq ▸ hrJ₂)
      exact hf_ne0 (hr.symm.trans hmk0)
  have hJ₁_ne_top : J₁ ≠ ⊤ := fun htop ↦ hI₁_ne_top (eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (show r ∈ J₁ from htop.symm ▸ Submodule.mem_top))
  have hJ₂_ne_top : J₂ ≠ ⊤ := fun htop ↦ hI₂_ne_top (eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (show r ∈ J₂ from htop.symm ▸ Submodule.mem_top))
  let eSplit := idempotentQuotientProdEquiv hf_idem
  let eProd := RingEquiv.prodCongr (quotComapRingEquiv J I₁) (quotComapRingEquiv J I₂)
  exact ⟨J₁, J₂, hJJ₁, hJJ₂, hJ₁_ne_top, hJ₂_ne_top, ⟨eSplit.trans eProd⟩⟩

/-- Every nontrivial commutative Noetherian ring `R` of global dimension at most one is
ring-isomorphic to a finite product `∏ i : Fin t, D i` of Dedekind domains
(`inverse_limits_note.tex:L528`). -/
theorem exists_ringEquiv_pi_dedekindDomain_of_globalDimension_le_one {R : Type u}
    [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (hgldim : TauCeti.globalDimension.{u} R ≤ 1) :
    ∃ (t : ℕ) (D : Fin t → Type u) (hComm : ∀ i, CommRing (D i)),
      (∀ i, @IsDedekindDomain (D i) (hComm i)) ∧
      Nonempty (R ≃+* ∀ i : Fin t, D i) := by
  classical
  have hQuot : ∀ (J : Ideal R), J ≠ ⊤ →
      (∀ K : Ideal (R ⧸ J), Module.Projective (R ⧸ J) K) →
      ∃ (t : ℕ) (D : Fin t → Type u) (hComm : ∀ i, CommRing (D i)),
        (∀ i, @IsDedekindDomain (D i) (hComm i)) ∧
        Nonempty ((R ⧸ J) ≃+* ∀ i : Fin t, D i) := by
    intro J
    refine WellFounded.induction
      (C := fun J ↦ J ≠ ⊤ →
        (∀ K : Ideal (R ⧸ J), Module.Projective (R ⧸ J) K) →
        ∃ (t : ℕ) (D : Fin t → Type u) (hComm : ∀ i, CommRing (D i)),
          (∀ i, @IsDedekindDomain (D i) (hComm i)) ∧
          Nonempty ((R ⧸ J) ≃+* ∀ i : Fin t, D i))
      (inferInstance : WellFoundedGT (Ideal R)) J ?_
    intro J ih hJ hProjJ
    have _ : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    by_cases hDom : IsDomain (R ⧸ J)
    · have _ : IsDomain (R ⧸ J) := hDom
      have hDed : IsDedekindDomain (R ⧸ J) :=
        IsDomain.isDedekindDomain_of_forall_projective_ideal hProjJ
      let e1 : (R ⧸ J) ≃+* (Fin 1 → (R ⧸ J)) :=
        { toFun := fun q _ ↦ q
          invFun := fun g ↦ g 0
          left_inv := fun _ ↦ rfl
          right_inv := fun g ↦ funext fun i ↦ congrArg g (Subsingleton.elim 0 i)
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact ⟨1, fun _ ↦ R ⧸ J, fun _ ↦ inferInstance, fun _ ↦ hDed, ⟨e1⟩⟩
    · obtain ⟨J₁, J₂, hJJ₁, hJJ₂, hJ₁_top, hJ₂_top, ⟨eJ⟩⟩ :=
        quotient_split_of_not_isDomain J hJ hProjJ hDom
      have hProjProd := (ringEquiv_forall_projective_ideal_iff eJ).mp hProjJ
      obtain ⟨hProj₁, hProj₂⟩ := prod_forall_projective_ideal_iff.mp hProjProd
      obtain ⟨t₁, D₁, hC₁, hDed₁, ⟨e₁⟩⟩ := ih J₁ hJJ₁ hJ₁_top hProj₁
      obtain ⟨t₂, D₂, hC₂, hDed₂, ⟨e₂⟩⟩ := ih J₂ hJJ₂ hJ₂_top hProj₂
      let S : Fin t₁ ⊕ Fin t₂ → Type u := fun s ↦ match s with
        | Sum.inl i => D₁ i
        | Sum.inr j => D₂ j
      let hCS : ∀ s : Fin t₁ ⊕ Fin t₂, CommRing (S s) := fun s ↦ match s with
        | Sum.inl i => hC₁ i
        | Sum.inr j => hC₂ j
      have hDedS : ∀ s : Fin t₁ ⊕ Fin t₂, @IsDedekindDomain (S s) (hCS s) := fun s ↦ match s with
        | Sum.inl i => hDed₁ i
        | Sum.inr j => hDed₂ j
      let D : Fin (t₁ + t₂) → Type u := fun k ↦ S (finSumFinEquiv.symm k)
      let hC : ∀ k : Fin (t₁ + t₂), CommRing (D k) := fun k ↦ hCS (finSumFinEquiv.symm k)
      have hDed : ∀ k : Fin (t₁ + t₂), @IsDedekindDomain (D k) (hC k) :=
        fun k ↦ hDedS (finSumFinEquiv.symm k)
      let _ : ∀ i, CommRing (D₁ i) := hC₁
      let _ : ∀ j, CommRing (D₂ j) := hC₂
      let _ : ∀ s, CommRing (S s) := hCS
      let _ : ∀ k, CommRing (D k) := hC
      let eSum : ((∀ i : Fin t₁, D₁ i) × (∀ j : Fin t₂, D₂ j)) ≃+*
          (∀ s : Fin t₁ ⊕ Fin t₂, S s) :=
        { toFun := fun p s ↦ match s with
            | Sum.inl i => p.1 i
            | Sum.inr j => p.2 j
          invFun := fun g ↦ (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))
          left_inv := fun _ ↦ rfl
          right_inv := fun g ↦ funext fun s ↦ by rcases s with i | j <;> rfl
          map_mul' := fun _ _ ↦ funext fun s ↦ by rcases s with i | j <;> rfl
          map_add' := fun _ _ ↦ funext fun s ↦ by rcases s with i | j <;> rfl }
      let eCat := eSum.trans (RingEquiv.piCongrLeft' S finSumFinEquiv)
      exact ⟨t₁ + t₂, D, hC, hDed, ⟨eJ.trans ((RingEquiv.prodCongr e₁ e₂).trans eCat)⟩⟩
  have hProjR : ∀ I : Ideal R, Module.Projective R I :=
    globalDimension_le_one_iff_forall_projective_ideal.mp hgldim
  have hBot_ne_top : (⊥ : Ideal R) ≠ ⊤ := fun h ↦
    one_ne_zero (Ideal.mem_bot.mp (h.symm ▸ Submodule.mem_top))
  have hProjBot : ∀ K : Ideal (R ⧸ (⊥ : Ideal R)), Module.Projective (R ⧸ (⊥ : Ideal R)) K :=
    (ringEquiv_forall_projective_ideal_iff (ringEquivQuotBot R)).mp hProjR
  obtain ⟨t, D, hC, hDed, ⟨eBot⟩⟩ := hQuot ⊥ hBot_ne_top hProjBot
  let _ : ∀ i, CommRing (D i) := hC
  exact ⟨t, D, hC, hDed, ⟨(ringEquivQuotBot R).trans eBot⟩⟩

private theorem quotient_hereditary_properties {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (hJ : J ≠ ⊤)
    (hProjJ : ∀ K : Ideal (R ⧸ J), Module.Projective (R ⧸ J) K) :
    (∀ (C : Type u) [AddCommGroup C] [Module (R ⧸ J) C],
      Module.IsCotorsion (R ⧸ J) C →
      ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module (R ⧸ J) D),
        Module.Injective (R ⧸ J) D ∧ IsCountableSurjectiveInjectiveLimit (R ⧸ J) (D × C)) ∧
    ((∀ (M : Type u) [AddCommGroup M] [Module (R ⧸ J) M],
        IsSummandOfCountableSurjectiveInjectiveLimit (R ⧸ J) M ↔
          Module.IsCotorsion (R ⧸ J) M) ↔
      #(PrimeSpectrum (R ⧸ J)) ≤ ℵ₀) := by
  revert hJ hProjJ
  refine WellFounded.induction
    (C := fun J ↦ J ≠ ⊤ →
      (∀ K : Ideal (R ⧸ J), Module.Projective (R ⧸ J) K) →
      (∀ (C : Type u) [AddCommGroup C] [Module (R ⧸ J) C],
        Module.IsCotorsion (R ⧸ J) C →
        ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module (R ⧸ J) D),
          Module.Injective (R ⧸ J) D ∧ IsCountableSurjectiveInjectiveLimit (R ⧸ J) (D × C)) ∧
      ((∀ (M : Type u) [AddCommGroup M] [Module (R ⧸ J) M],
          IsSummandOfCountableSurjectiveInjectiveLimit (R ⧸ J) M ↔
            Module.IsCotorsion (R ⧸ J) M) ↔
        #(PrimeSpectrum (R ⧸ J)) ≤ ℵ₀))
    (inferInstance : WellFoundedGT (Ideal R)) J ?_
  intro J ih hJ hProjJ
  have _ : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  by_cases hDom : IsDomain (R ⧸ J)
  · have _ : IsDomain (R ⧸ J) := hDom
    have _ : IsDedekindDomain (R ⧸ J) :=
      IsDomain.isDedekindDomain_of_forall_projective_ideal hProjJ
    exact ⟨fun _ _ _ hC ↦ exists_injective_prod_mem_classL_of_isCotorsion hC,
      dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0⟩
  · obtain ⟨J₁, J₂, hJJ₁, hJJ₂, hJ₁_top, hJ₂_top, ⟨eJ⟩⟩ :=
      quotient_split_of_not_isDomain J hJ hProjJ hDom
    have hProjProd := (ringEquiv_forall_projective_ideal_iff eJ).mp hProjJ
    obtain ⟨hProj₁, hProj₂⟩ := prod_forall_projective_ideal_iff.mp hProjProd
    obtain ⟨hStab₁, hEq₁⟩ := ih J₁ hJJ₁ hJ₁_top hProj₁
    obtain ⟨hStab₂, hEq₂⟩ := ih J₂ hJJ₂ hJ₂_top hProj₂
    have _ : IsNoetherianRing ((R ⧸ J₁) × (R ⧸ J₂)) :=
      prod_isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
    refine ⟨ringEquiv_stabilization eJ (prod_stabilization hStab₁ hStab₂), ?_⟩
    rw [ringEquiv_classC_eq_cotorsion_iff eJ, prod_classC_eq_cotorsion_iff, hEq₁, hEq₂,
      ← prod_card_primeSpectrum_le_aleph0_iff]
    simp only [Cardinal.mk_le_aleph0_iff,
      Equiv.countable_iff (primeSpectrumEquivOfRingEquiv eJ)]

/-- **Theorem C, stabilization part** (`Theorem C`, `inverse_limits_note.tex:L96-97` and
`L528-530`): over a nontrivial commutative Noetherian ring `R` with
`TauCeti.globalDimension.{u} R ≤ 1`, every cotorsion `R`-module `C` satisfies `D × C ∈ 𝓛_R` for
some injective `R`-module `D`. -/
theorem theorem_c_stabilization {R : Type u} [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (hgldim : TauCeti.globalDimension.{u} R ≤ 1)
    (C : Type u) [AddCommGroup C] [Module R C] (hC : Module.IsCotorsion R C) :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module R D),
      Module.Injective R D ∧ IsCountableSurjectiveInjectiveLimit R (D × C) := by
  have hProjR : ∀ I : Ideal R, Module.Projective R I :=
    globalDimension_le_one_iff_forall_projective_ideal.mp hgldim
  have hBot_ne_top : (⊥ : Ideal R) ≠ ⊤ := fun h ↦
    one_ne_zero (Ideal.mem_bot.mp (h.symm ▸ Submodule.mem_top))
  have hProjBot : ∀ K : Ideal (R ⧸ (⊥ : Ideal R)), Module.Projective (R ⧸ (⊥ : Ideal R)) K :=
    (ringEquiv_forall_projective_ideal_iff (ringEquivQuotBot R)).mp hProjR
  obtain ⟨hStabBot, _⟩ := quotient_hereditary_properties ⊥ hBot_ne_top hProjBot
  exact ringEquiv_stabilization (ringEquivQuotBot R) hStabBot C hC

/-- **Theorem C** (`Theorem C`, `inverse_limits_note.tex:L87-97` and `L520-538`): for a nontrivial
commutative Noetherian ring `R`, the class `𝓒_R` of direct summands of countable surjective
inverse limits of injective `R`-modules coincides with `Cot(R)` (`Module.IsCotorsion R`) if and
only if `TauCeti.globalDimension.{u} R ≤ 1` and `#(PrimeSpectrum R) ≤ ℵ₀`. -/
theorem theorem_c {R : Type u} [CommRing R] [IsNoetherianRing R] [Nontrivial R] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
        IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M) ↔
      TauCeti.globalDimension.{u} R ≤ 1 ∧ #(PrimeSpectrum R) ≤ ℵ₀ := by
  have hBot_ne_top : (⊥ : Ideal R) ≠ ⊤ := fun h ↦
    one_ne_zero (Ideal.mem_bot.mp (h.symm ▸ Submodule.mem_top))
  constructor
  · intro hEq
    have hgldim : TauCeti.globalDimension.{u} R ≤ 1 :=
      globalDimension_le_one_of_cotorsion_subset_classC fun C _ _ hCot ↦ (hEq C).mpr hCot
    have hProjR : ∀ I : Ideal R, Module.Projective R I :=
      globalDimension_le_one_iff_forall_projective_ideal.mp hgldim
    have hProjBot : ∀ K : Ideal (R ⧸ (⊥ : Ideal R)), Module.Projective (R ⧸ (⊥ : Ideal R)) K :=
      (ringEquiv_forall_projective_ideal_iff (ringEquivQuotBot R)).mp hProjR
    obtain ⟨_, hSpecBot⟩ := quotient_hereditary_properties ⊥ hBot_ne_top hProjBot
    have hEqBot := (ringEquiv_classC_eq_cotorsion_iff (ringEquivQuotBot R)).mp hEq
    have hCntBot : #(PrimeSpectrum (R ⧸ (⊥ : Ideal R))) ≤ ℵ₀ := hSpecBot.mp hEqBot
    have hCntR : #(PrimeSpectrum R) ≤ ℵ₀ := by
      rw [Cardinal.mk_le_aleph0_iff] at hCntBot ⊢
      exact (Equiv.countable_iff (primeSpectrumEquivOfRingEquiv (ringEquivQuotBot R))).mp hCntBot
    exact ⟨hgldim, hCntR⟩
  · rintro ⟨hgldim, hCntR⟩
    have hProjR : ∀ I : Ideal R, Module.Projective R I :=
      globalDimension_le_one_iff_forall_projective_ideal.mp hgldim
    have hProjBot : ∀ K : Ideal (R ⧸ (⊥ : Ideal R)), Module.Projective (R ⧸ (⊥ : Ideal R)) K :=
      (ringEquiv_forall_projective_ideal_iff (ringEquivQuotBot R)).mp hProjR
    obtain ⟨_, hSpecBot⟩ := quotient_hereditary_properties ⊥ hBot_ne_top hProjBot
    have hCntBot : #(PrimeSpectrum (R ⧸ (⊥ : Ideal R))) ≤ ℵ₀ := by
      rw [Cardinal.mk_le_aleph0_iff] at hCntR ⊢
      exact (Equiv.countable_iff (primeSpectrumEquivOfRingEquiv (ringEquivQuotBot R))).mpr hCntR
    exact (ringEquiv_classC_eq_cotorsion_iff (ringEquivQuotBot R)).mpr (hSpecBot.mpr hCntBot)

end TheoremC

end Papers.arxiv_2609_36089

end

