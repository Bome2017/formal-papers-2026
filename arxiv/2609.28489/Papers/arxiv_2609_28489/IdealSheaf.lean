module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2609_28489.ClosedImmersion
public import Papers.arxiv_2609_28489.GlobalBlowup

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk

/-!
# Ideal-Sheaf Blowups, `IsBlowupAlong` Bridge, and Two-Center Witness

This module specializes `GlobalBlowup` to finite families of quasi-coherent ideal sheaves and
closed immersions (§2.4 `cor:mathlib`), bridges singleton multicentered blowups to
`AlgebraicGeometry.IsBlowupAlong` / `I.blowup` (§2.3 Remark, Stacks Project Tag `0806`), and
exhibits a non-degenerate two-center witness on `𝔸²_ℤ` along `(X₀, X₁)` and `(X₀ + 1, X₁)`.

## Main declarations

* `idealSheafBlowup`, `idealSheafBlowup_isEffectiveCartier`, `idealSheafBlowup_univProp`,
  `exists_blowup_isEffectiveCartier`, `exists_blowup_isEffectiveCartier_of_isClosedImmersion`,
  `idealSheafBlowupKerSubschemeIso`, `idealSheafBlowup_ker_subschemeIso`: §2.4 `cor:mathlib`.
* `isBlowupAlong_idealSheafBlowup_punit`, `idealSheafBlowupPUnitIsoPaperLib`,
  `locToClos_eq_toClos`, `isBlowupAlong_blMu_punit`, `blMuIsoIdealSheafBlowup`,
  `blMuPUnitIsoPaperLib`: `IsBlowupAlong` and `I.blowup` bridges.
* `twoCenterIdeals`, `twoCenterIdealSheaf`, `twoCenterIdeals_zero_ne_one`,
  `not_isPrincipal_twoCenterIdeals`, `not_isEffectiveCartier_twoCenterIdealSheaf`,
  `not_isIso_blMu_twoCenterIdeals`, `not_isIso_idealSheafBlowup_twoCenter`,
  `nontrivial_idealSheafBlowup_twoCenter`, `nontrivial_blMu_twoCenterIdeals`: 2-center witness.

## Source correspondence & errata

`blowups.tex` (`arXiv:2609.28489`), §2.3 Remark (Tag `0806`) and
§2.4 `ssec:mathlib` (`cor:mathlib`, lines 654–677). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

/-! ### 1. Explicit global blowup for ideal sheaves and closed immersions (§2.4 `cor:mathlib`) -/

section IdealSheafBlowup

/-- If `ι` is finite, `(toClos I).out` has a finite index type. -/
theorem finite_out_toClos_indnumb {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) : Finite (toClos I).out.indnumb :=
  @finite_out_indnumb_of_eq X (toClos I) (toPreClos I) (toClos_def I).symm
    ((toPreClos_indnumb I).symm ▸ ‹Finite ι›)

/-- The multicentered blowup scheme of `X` along a finite family of ideal sheaves `I`. -/
@[expose]
noncomputable def idealSheafBlowup {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) : Scheme.{u} :=
  @GlobalBlowup X (toClos I) (finite_out_toClos_indnumb I)

/-- Definitional unfolding of `idealSheafBlowup`. -/
theorem idealSheafBlowup_def {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) :
    idealSheafBlowup I = @GlobalBlowup X (toClos I) (finite_out_toClos_indnumb I) := rfl

/-- Canonical `X`-scheme structure on `idealSheafBlowup I`. -/
noncomputable instance instOverIdealSheafBlowup {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) : (idealSheafBlowup I).Over X :=
  @instOverGlobalBlowupX X (toClos I) (finite_out_toClos_indnumb I)

/-- Each ideal sheaf `I i` pulls back along `idealSheafBlowup I ↘ X` to an effective Cartier
divisor on `idealSheafBlowup I`. -/
theorem idealSheafBlowup_isEffectiveCartier {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) (i : ι) :
    ((I i).comap (idealSheafBlowup I ↘ X)).IsEffectiveCartier :=
  (isCars_pullback_toClos_iff I (idealSheafBlowup I ↘ X)).mp
    (@globalBlowup_isCars X (toClos I) (finite_out_toClos_indnumb I)) i

/-- Universal property of `idealSheafBlowup I`: any `X`-scheme `T` on which every `I i` pulls back
to an effective Cartier divisor admits a unique `X`-morphism `T ⟶ idealSheafBlowup I`. -/
theorem idealSheafBlowup_univProp {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) {T : Scheme.{u}} [T.Over X]
    (hT : ∀ i, ((I i).comap (T ↘ X)).IsEffectiveCartier) :
    ∃! φ : T ⟶ idealSheafBlowup I, φ.IsOver X :=
  @globalBlowup_univProp X (toClos I) (finite_out_toClos_indnumb I) T _
    ((isCars_pullback_toClos_iff I (T ↘ X)).mpr hT)

/-- Corollary `cor:mathlib`: for a finite family of ideal sheaves `I` on `X`, there exists a scheme
`B` over `X` such that each `I i` pulls back to an effective Cartier ideal sheaf on `B`, and every
`X`-scheme with this property admits a unique morphism to `B` over `X`. -/
theorem exists_blowup_isEffectiveCartier {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : ι → X.IdealSheafData) :
    ∃ (B : Scheme.{u}) (_ : B.Over X),
      (∀ i, ((I i).comap (B ↘ X)).IsEffectiveCartier) ∧
        ∀ (T : Scheme.{u}) [T.Over X],
          (∀ i, ((I i).comap (T ↘ X)).IsEffectiveCartier) → ∃! φ : T ⟶ B, φ.IsOver X :=
  ⟨idealSheafBlowup I, instOverIdealSheafBlowup I,
    idealSheafBlowup_isEffectiveCartier I, fun _ _ hT ↦ idealSheafBlowup_univProp I hT⟩

private noncomputable def pullbackClosedImmersionImageIso {X B Z : Scheme.{u}}
    (f : Z ⟶ X) [IsClosedImmersion f] (g : B ⟶ X) :
    pullback g f ≅ pullback g f.ker.subschemeι where
  hom := pullback.map g f g f.ker.subschemeι (𝟙 B) f.toImage (𝟙 X) (by simp) (by simp)
  inv := pullback.map g f.ker.subschemeι g f (𝟙 B) (inv f.toImage) (𝟙 X) (by simp) (by simp)
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]

/-- Canonical `B`-isomorphism between `Z i ×_X B` and `((f i).ker.comap (B ↘ X)).subscheme` for
`B = idealSheafBlowup (fun j ↦ (f j).ker)`. -/
noncomputable def idealSheafBlowupKerSubschemeIso {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] (i : ι) :
    pullback (f i) (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X) ≅
      ((f i).ker.comap (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X)).subscheme :=
  pullbackSymmetry (f i) _ ≪≫
    pullbackClosedImmersionImageIso (f i) (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X) ≪≫
    ((f i).ker.comapIso (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X)).symm

/-- Compatibility of `idealSheafBlowupKerSubschemeIso` with the projections to
`idealSheafBlowup (fun j ↦ (f j).ker)`. -/
@[reassoc (attr := simp)]
theorem idealSheafBlowupKerSubschemeIso_hom_subschemeι {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] (i : ι) :
    (idealSheafBlowupKerSubschemeIso Z f i).hom ≫
        ((f i).ker.comap (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X)).subschemeι =
      pullback.snd (f i) (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X) := by
  dsimp only [idealSheafBlowupKerSubschemeIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι]
  simp [pullbackClosedImmersionImageIso]

/-- Each base-changed subscheme `Z i ×_X B ⟶ B` on `B = idealSheafBlowup (fun j ↦ (f j).ker)`
is isomorphic over `B` to the effective Cartier divisor `((f i).ker.comap (B ↘ X)).subscheme`. -/
theorem idealSheafBlowup_ker_subschemeIso {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] (i : ι) :
    ∃ e : pullback (f i) (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X) ≅
        ((f i).ker.comap (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X)).subscheme,
      e.hom ≫ ((f i).ker.comap (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X)).subschemeι =
        pullback.snd (f i) (idealSheafBlowup (fun j ↦ (f j).ker) ↘ X) :=
  ⟨idealSheafBlowupKerSubschemeIso Z f i, idealSheafBlowupKerSubschemeIso_hom_subschemeι Z f i⟩

/-- Closed-immersion variant of Corollary `cor:mathlib` (`blowups.tex` lines 674–676): for a
finite family of closed immersions `f i : Z i ⟶ X`, there exists a scheme `B` over `X` on which
each `(f i).ker` pulls back to an effective Cartier divisor (with `Z i ×_X B` identified over `B`
with `((f i).ker.comap (B ↘ X)).subscheme`), terminal among such `X`-schemes. -/
theorem exists_blowup_isEffectiveCartier_of_isClosedImmersion {X : Scheme.{u}} {ι : Type w}
    [Finite ι] (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] :
    ∃ (B : Scheme.{u}) (_ : B.Over X),
      (∀ i, ((f i).ker.comap (B ↘ X)).IsEffectiveCartier ∧
        ∃ e : pullback (f i) (B ↘ X) ≅ ((f i).ker.comap (B ↘ X)).subscheme,
          e.hom ≫ ((f i).ker.comap (B ↘ X)).subschemeι = pullback.snd (f i) (B ↘ X)) ∧
        ∀ (T : Scheme.{u}) [T.Over X],
          (∀ i, ((f i).ker.comap (T ↘ X)).IsEffectiveCartier) → ∃! φ : T ⟶ B, φ.IsOver X :=
  ⟨idealSheafBlowup (fun j ↦ (f j).ker), instOverIdealSheafBlowup _,
    fun i ↦ ⟨idealSheafBlowup_isEffectiveCartier _ i, idealSheafBlowup_ker_subschemeIso Z f i⟩,
    fun _ _ hT ↦ idealSheafBlowup_univProp _ hT⟩

end IdealSheafBlowup

/-! ### 2. Canonical bridge to `AlgebraicGeometry.IsBlowupAlong` (§2.3 Remark, Tag 0806) -/

section IsBlowupAlongBridge

/-- For a singleton family indexed by `PUnit`, `idealSheafBlowup (fun _ : PUnit ↦ I) ↘ X`
satisfies `AlgebraicGeometry.IsBlowupAlong I` (§2.3 Remark, Stacks Project Tag `0806`). -/
theorem isBlowupAlong_idealSheafBlowup_punit {X : Scheme.{u}} (I : X.IdealSheafData) :
    AlgebraicGeometry.IsBlowupAlong I (idealSheafBlowup (fun _ : PUnit ↦ I) ↘ X) where
  isEffectiveCartier_comap := idealSheafBlowup_isEffectiveCartier (fun _ : PUnit ↦ I) PUnit.unit
  existsUnique_lift T f hf := by
    let _ : T.Over X := ⟨f⟩
    obtain ⟨φ, hφ, huniq⟩ := idealSheafBlowup_univProp (fun _ : PUnit ↦ I) (fun _ ↦ hf)
    exact ⟨φ, hφ.1, fun ψ hψ ↦ huniq ψ ⟨hψ⟩⟩

/-- Canonical `X`-isomorphism identifying `idealSheafBlowup (fun _ : PUnit ↦ I)` with
`AlgebraicGeometry.Scheme.IdealSheafData.blowup I`. -/
noncomputable def idealSheafBlowupPUnitIsoPaperLib {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealSheafBlowup (fun _ : PUnit ↦ I) ≅ I.blowup :=
  @AlgebraicGeometry.IsBlowupAlong.isoBlowup _ _ I _ (isBlowupAlong_idealSheafBlowup_punit I)

/-- Compatibility of `idealSheafBlowupPUnitIsoPaperLib` with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem idealSheafBlowupPUnitIsoPaperLib_hom_blowupToBase {X : Scheme.{u}}
    (I : X.IdealSheafData) :
    (idealSheafBlowupPUnitIsoPaperLib I).hom ≫ I.blowupToBase =
      idealSheafBlowup (fun _ : PUnit ↦ I) ↘ X :=
  @AlgebraicGeometry.IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ I _
    (isBlowupAlong_idealSheafBlowup_punit I)

/-- On `Spec A`, `locToClos A L` agrees with `toClos` of the ideal sheaves
`ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)`. -/
theorem locToClos_eq_toClos {A : CommRingCat.{u}} {ι : Type w} (L : ι → Ideal A) :
    locToClos A L =
      toClos (fun i ↦
        Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)) := by
  rw [locToClos_def, toClos_def]
  apply Quotient.sound
  let J := fun i ↦ Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)
  let q : ∀ i : ι, Spec (.of (A ⧸ L i)) ⟶ Spec A :=
    fun i ↦ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L i)))
  have hker (i : ι) : (q i).ker = (J i).subschemeι.ker := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker,
      Scheme.IdealSheafData.ker_subschemeι]
  let liftHom (i : ι) := IsClosedImmersion.lift (J i).subschemeι (q i) (hker i).symm.le
  refine ⟨⟨Equiv.refl ι,
    fun i ↦ @asIso _ _ _ _ (liftHom i) (IsClosedImmersion.isIso_lift _ _ (hker i).symm),
    fun i ↦ ⟨?_⟩⟩⟩
  change liftHom i ≫ (J i).subschemeι = Spec (.of (A ⧸ L i)) ↘ Spec A
  rw [IsClosedImmersion.lift_fac]
  exact (AlgebraicGeometry.specOverSpec_over (R := A) (A := .of (A ⧸ L i))).symm

/-- On a `Spec A`-scheme, `locToClos A L` pulls back to a Cartier centre iff every
`ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)` pulls back to an effective Cartier divisor. -/
theorem isCars_pullback_locToClos_iff_isEffectiveCartier {A : CommRingCat.{u}} {ι : Type v}
    [Finite ι] (L : ι → Ideal A) {T : Scheme.{u}} (p : T ⟶ Spec A) :
    IsCars (pullbackClos p (locToClos A L)) ↔
      ∀ i, ((Scheme.IdealSheafData.ofIdealTop
        ((L i).map (Scheme.ΓSpecIso A).inv.hom)).comap p).IsEffectiveCartier := by
  rw [locToClos_eq_toClos, isCars_pullback_toClos_iff]

/-- For any ideal `I` of `A`, `BlMu (fun _ : PUnit ↦ I) ↘ Spec A` satisfies
`AlgebraicGeometry.IsBlowupAlong`. -/
theorem isBlowupAlong_blMu_punit {A : CommRingCat.{u}} (I : Ideal A) :
    AlgebraicGeometry.IsBlowupAlong
      (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom))
      (BlMu (fun _ : PUnit ↦ I) ↘ Spec A) where
  isEffectiveCartier_comap :=
    (isCars_pullback_locToClos_iff_isEffectiveCartier (fun _ : PUnit ↦ I)
      (BlMu (fun _ : PUnit ↦ I) ↘ Spec A)).mp
      (isCars_pullback_blMu (fun _ : PUnit ↦ I)) PUnit.unit
  existsUnique_lift _ f hf :=
    existsUnique_blMu_hom_of_comp (fun _ : PUnit ↦ I) f
      ((isCars_pullback_locToClos_iff_isEffectiveCartier (fun _ : PUnit ↦ I) f).mpr
        (fun _ ↦ hf))

/-- Canonical `Spec A`-isomorphism between `BlMu L` and `idealSheafBlowup` for the ideal sheaves
generated by `L`. -/
noncomputable def blMuIsoIdealSheafBlowup {A : CommRingCat.{u}} {ι : Type w} [Finite ι]
    (L : ι → Ideal A) :
    BlMu L ≅ idealSheafBlowup
      (fun i ↦ Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)) :=
  let J := fun i ↦ Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)
  let f := idealSheafBlowup_univProp J
    ((isCars_pullback_locToClos_iff_isEffectiveCartier L (BlMu L ↘ Spec A)).mp
      (isCars_pullback_blMu L))
  let g := existsUnique_blMu_hom_of_comp L (idealSheafBlowup J ↘ Spec A)
    ((isCars_pullback_locToClos_iff_isEffectiveCartier L (idealSheafBlowup J ↘ Spec A)).mpr
      (idealSheafBlowup_isEffectiveCartier J))
  { hom := f.choose
    inv := g.choose
    hom_inv_id := blMu_hom_ext_of_comp L (BlMu L ↘ Spec A) (isCars_pullback_blMu L)
      (by rw [Category.assoc, g.choose_spec.1, f.choose_spec.1.1]) (Category.id_comp _)
    inv_hom_id := by
      have huniq :=
        (idealSheafBlowup_univProp J (idealSheafBlowup_isEffectiveCartier J)).choose_spec
      exact (huniq.2 (g.choose ≫ f.choose) ⟨by
        rw [Category.assoc, f.choose_spec.1.1, g.choose_spec.1]⟩).trans
        (huniq.2 (𝟙 _) ⟨Category.id_comp _⟩).symm }

/-- Compatibility of `blMuIsoIdealSheafBlowup` with the projections to `Spec A`. -/
@[simp, reassoc]
theorem blMuIsoIdealSheafBlowup_hom_over {A : CommRingCat.{u}} {ι : Type w} [Finite ι]
    (L : ι → Ideal A) :
    (blMuIsoIdealSheafBlowup L).hom ≫
        idealSheafBlowup
          (fun i ↦ Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)) ↘
          Spec A =
      BlMu L ↘ Spec A :=
  let J := fun i ↦ Scheme.IdealSheafData.ofIdealTop ((L i).map (Scheme.ΓSpecIso A).inv.hom)
  (idealSheafBlowup_univProp J
    ((isCars_pullback_locToClos_iff_isEffectiveCartier L (BlMu L ↘ Spec A)).mp
      (isCars_pullback_blMu L))).choose_spec.1.1

/-- Canonical `Spec A`-isomorphism identifying `BlMu (fun _ : PUnit ↦ I)` with the PaperLib
relative-`Proj` blowup of `Spec A` along `ofIdealTop (I.map (ΓSpecIso A).inv.hom)`. -/
noncomputable def blMuPUnitIsoPaperLib {A : CommRingCat.{u}} (I : Ideal A) :
    BlMu (fun _ : PUnit ↦ I) ≅
      (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)).blowup :=
  @AlgebraicGeometry.IsBlowupAlong.isoBlowup _ _ _ _ (isBlowupAlong_blMu_punit I)

/-- Compatibility of `blMuPUnitIsoPaperLib` with the projections to `Spec A`. -/
@[reassoc (attr := simp)]
theorem blMuPUnitIsoPaperLib_hom_blowupToBase {A : CommRingCat.{u}} (I : Ideal A) :
    (blMuPUnitIsoPaperLib I).hom ≫
        (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)).blowupToBase =
      BlMu (fun _ : PUnit ↦ I) ↘ Spec A :=
  @AlgebraicGeometry.IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ _ _
    (isBlowupAlong_blMu_punit I)

end IsBlowupAlongBridge

/-! ### 3. Concrete non-trivial two-center witness on `𝔸²_ℤ` -/

section TwoCenterWitness

/-- Two distinct non-principal ideals `(X₀, X₁)` and `(X₀ + 1, X₁)` in `ℤ[X₀, X₁]`,
representing `(0, 0)` and `(-1, 0)` in `𝔸²_ℤ`. -/
@[expose]
noncomputable def twoCenterIdeals :
    Fin 2 → Ideal (CommRingCat.of (MvPolynomial (Fin 2) ℤ)) :=
  fun i ↦ if i = 0 then Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
    else Ideal.span {MvPolynomial.X 0 + 1, MvPolynomial.X 1}

@[simp] theorem twoCenterIdeals_zero :
    twoCenterIdeals 0 = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := rfl

@[simp] theorem twoCenterIdeals_one :
    twoCenterIdeals 1 = Ideal.span {MvPolynomial.X 0 + 1, MvPolynomial.X 1} := rfl

/-- The two-center family of ideal sheaves on `𝔸²_ℤ = Spec (MvPolynomial (Fin 2) ℤ)`
corresponding to `twoCenterIdeals`. -/
@[expose]
noncomputable def twoCenterIdealSheaf :
    Fin 2 → (Spec (.of (MvPolynomial (Fin 2) ℤ))).IdealSheafData :=
  fun i ↦ Scheme.IdealSheafData.ofIdealTop
    ((twoCenterIdeals i).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℤ))).inv.hom)

private noncomputable def evalAxisHom (k : Fin 2) : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = k then Polynomial.X else 0)

private theorem coeff_zero_evalAxisHom (k : Fin 2) (p : MvPolynomial (Fin 2) ℤ) :
    (evalAxisHom k p).coeff 0 = MvPolynomial.constantCoeff p := by
  have h : (Polynomial.constantCoeff : Polynomial ℤ →+* ℤ).comp (evalAxisHom k) =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.constantCoeff_apply, evalAxisHom,
        MvPolynomial.eval₂Hom_C, Polynomial.coeff_C_zero, MvPolynomial.constantCoeff_C]
    · intro i
      simp only [RingHom.comp_apply, Polynomial.constantCoeff_apply, evalAxisHom,
        MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X]
      split_ifs <;> simp
  exact RingHom.congr_fun h p

private theorem twoCenterIdeals_zero_eq_ker :
    twoCenterIdeals 0 =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ) := by
  ext f
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ ha hb => simpa using congrArg₂ (· + ·) ha hb
    | smul r _ _ ha => simp [RingHom.mem_ker.mp ha]
  · rw [RingHom.mem_ker] at hf
    have hsub (p : MvPolynomial (Fin 2) ℤ) :
        p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ twoCenterIdeals 0 := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa [sub_add_sub_comm] using (twoCenterIdeals 0).add_mem hp hq
      | mul_X p i _ =>
        simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
        fin_cases i
        · exact (twoCenterIdeals 0).mul_mem_left p (Ideal.subset_span (Set.mem_insert _ _))
        · exact (twoCenterIdeals 0).mul_mem_left p
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa [hf] using hsub f

private theorem not_eq_mul_of_constantCoeff {num t₁ t₂ p₁ p₂ : MvPolynomial (Fin 2) ℤ}
    (hnum : MvPolynomial.constantCoeff num = 0)
    (ht₁ : MvPolynomial.constantCoeff t₁ ≠ 0) (ht₂ : MvPolynomial.constantCoeff t₂ ≠ 0)
    (h0 : t₁ * MvPolynomial.X 0 = num * p₁) (h1 : t₂ * MvPolynomial.X 1 = num * p₂) : False := by
  obtain ⟨u₀, hu₀⟩ : Polynomial.X ∣ evalAxisHom 0 num := by
    rw [Polynomial.X_dvd_iff, coeff_zero_evalAxisHom, hnum]
  have hφ₀ := congrArg (evalAxisHom 0) h0
  simp only [map_mul, evalAxisHom, MvPolynomial.eval₂Hom_X', ↓reduceIte] at hφ₀
  change evalAxisHom 0 t₁ * Polynomial.X = evalAxisHom 0 num * evalAxisHom 0 p₁ at hφ₀
  rw [hu₀, mul_assoc] at hφ₀
  have hmul : evalAxisHom 0 t₁ = u₀ * evalAxisHom 0 p₁ :=
    mul_right_cancel₀ Polynomial.X_ne_zero (by simpa [mul_comm Polynomial.X] using hφ₀)
  have hp₁_ne : MvPolynomial.constantCoeff p₁ ≠ 0 := fun hp₁ ↦ ht₁ <| by
    rw [← coeff_zero_evalAxisHom 0, hmul, Polynomial.mul_coeff_zero, coeff_zero_evalAxisHom 0,
      hp₁, mul_zero]
  have hφ₁_1 := congrArg (evalAxisHom 1) h1
  simp only [map_mul, evalAxisHom, MvPolynomial.eval₂Hom_X'] at hφ₁_1
  change evalAxisHom 1 t₂ * Polynomial.X = evalAxisHom 1 num * evalAxisHom 1 p₂ at hφ₁_1
  have hnum_ne : evalAxisHom 1 num ≠ 0 := fun hnum0 ↦ by
    rw [hnum0, zero_mul] at hφ₁_1
    exact mul_ne_zero (fun h ↦ ht₂ (by simpa [h] using (coeff_zero_evalAxisHom 1 t₂).symm))
      Polynomial.X_ne_zero hφ₁_1
  have hφ₁_0 := congrArg (evalAxisHom 1) h0
  simp only [map_mul, evalAxisHom, MvPolynomial.eval₂Hom_X'] at hφ₁_0
  change evalAxisHom 1 t₁ * 0 = evalAxisHom 1 num * evalAxisHom 1 p₁ at hφ₁_0
  rw [mul_zero] at hφ₁_0
  have hp₁0 : evalAxisHom 1 p₁ = 0 := (mul_eq_zero.mp hφ₁_0.symm).resolve_left hnum_ne
  exact hp₁_ne (by simpa [hp₁0] using (coeff_zero_evalAxisHom 1 p₁).symm)

private noncomputable def shiftZeroEquiv : MvPolynomial (Fin 2) ℤ ≃+* MvPolynomial (Fin 2) ℤ :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 - 1 else MvPolynomial.X 1))
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 + 1 else MvPolynomial.X 1))
    (MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by fin_cases i <;> simp))
    (MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by fin_cases i <;> simp))

private theorem twoCenterIdeals_one_map_shift :
    (twoCenterIdeals 1).map shiftZeroEquiv.toRingHom = twoCenterIdeals 0 := by
  rw [twoCenterIdeals_one, twoCenterIdeals_zero, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨q, rfl | rfl, rfl⟩ <;> simp [shiftZeroEquiv],
    fun h ↦ h.elim (fun h ↦ ⟨_, Or.inl rfl, by simp [shiftZeroEquiv, h]⟩)
      (fun h ↦ ⟨_, Or.inr rfl, by simp [shiftZeroEquiv, h]⟩)⟩

/-- The two centers `twoCenterIdeals 0` and `twoCenterIdeals 1` are distinct ideals of `ℤ[X₀, X₁]`.
-/
theorem twoCenterIdeals_zero_ne_one : twoCenterIdeals 0 ≠ twoCenterIdeals 1 := by
  intro h
  have hmem : MvPolynomial.X 0 + 1 ∈ twoCenterIdeals 0 := by
    rw [h]; exact Ideal.subset_span (Set.mem_insert _ _)
  rw [twoCenterIdeals_zero_eq_ker, RingHom.mem_ker] at hmem; simp at hmem

/-- The two ideal sheaves `twoCenterIdealSheaf 0` and `twoCenterIdealSheaf 1` on `𝔸²_ℤ` are
distinct. -/
theorem twoCenterIdealSheaf_zero_ne_one : twoCenterIdealSheaf 0 ≠ twoCenterIdealSheaf 1 := by
  intro h
  have htop := congrArg
    (fun K : (Spec (.of (MvPolynomial (Fin 2) ℤ))).IdealSheafData ↦
      K.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [twoCenterIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at htop
  have hmap := congrArg (Ideal.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℤ))).hom.hom) htop
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
    CommRingCat.hom_id, Ideal.map_id, Ideal.map_id] at hmap
  exact twoCenterIdeals_zero_ne_one hmap

private theorem exists_mul_eq_mul_of_mem_span_atPrime
    {P : Ideal (MvPolynomial (Fin 2) ℤ)} [P.IsPrime] {num x : MvPolynomial (Fin 2) ℤ}
    (hx : algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P) x ∈
      Ideal.span {algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P) num}) :
    ∃ (t : P.primeCompl) (p : MvPolynomial (Fin 2) ℤ), t.1 * x = num * p := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.mk'_surjective P.primeCompl q
  dsimp only at hb
  have hmk : algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P) (b.1 * x) =
      algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P) (num * a) := by
    rw [map_mul, hq, ← hb, map_mul, mul_left_comm, mul_comm (algebraMap _ _ b.1),
      ← map_mul, IsLocalization.mk'_spec, ← map_mul]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hmk
  exact ⟨c * b, a * c.1, by
    rw [Submonoid.coe_mul, mul_assoc, hc, mul_left_comm, mul_comm c.1]⟩

/-- Neither `twoCenterIdealSheaf 0` nor `twoCenterIdealSheaf 1` is effective Cartier on `𝔸²_ℤ`. -/
theorem not_isEffectiveCartier_twoCenterIdealSheaf (i : Fin 2) :
    ¬ (twoCenterIdealSheaf i).IsEffectiveCartier := by
  have h0 : ¬ (twoCenterIdealSheaf 0).IsEffectiveCartier := by
    intro hEC
    let P := twoCenterIdeals 0
    have hP : P.IsPrime := by
      dsimp only [P]; rw [twoCenterIdeals_zero_eq_ker]; exact RingHom.ker_isPrime _
    obtain ⟨g, _, hg_eq⟩ :=
      Scheme.IdealSheafData.IsEffectiveCartier.exists_map_algebraMap_eq_span_singleton hEC P
    obtain ⟨⟨⟨num, hnum⟩, s⟩, hgs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).mp
        (hg_eq ▸ Ideal.mem_span_singleton_self g)
    have hspan : P.map (algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P)) =
        Ideal.span {algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.AtPrime P) num} := by
      rw [← hgs, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ s)]; exact hg_eq
    obtain ⟨t₁, p₁, hp₁⟩ := exists_mul_eq_mul_of_mem_span_atPrime (P := P) <|
      hspan ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    obtain ⟨t₂, p₂, hp₂⟩ := exists_mul_eq_mul_of_mem_span_atPrime (P := P) <|
      hspan ▸ Ideal.mem_map_of_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hne : ∀ x ∈ P.primeCompl, MvPolynomial.constantCoeff x ≠ 0 := fun x hx hcx ↦ hx <| by
      change x ∈ twoCenterIdeals 0; rwa [twoCenterIdeals_zero_eq_ker, RingHom.mem_ker]
    exact not_eq_mul_of_constantCoeff
      (by change num ∈ twoCenterIdeals 0 at hnum; rwa [twoCenterIdeals_zero_eq_ker] at hnum)
      (hne _ t₁.2) (hne _ t₂.2) hp₁ hp₂
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨h0, fun h1 ↦ h0 ?_⟩
  let φ : CommRingCat.of (MvPolynomial (Fin 2) ℤ) ⟶ CommRingCat.of (MvPolynomial (Fin 2) ℤ) :=
    CommRingCat.ofHom shiftZeroEquiv.toRingHom
  have : IsIso φ := ⟨⟨CommRingCat.ofHom shiftZeroEquiv.symm.toRingHom,
    CommRingCat.hom_ext (RingHom.ext shiftZeroEquiv.symm_apply_apply),
    CommRingCat.hom_ext (RingHom.ext shiftZeroEquiv.apply_symm_apply)⟩⟩
  have hcomap := h1.comap (Spec.map φ)
  dsimp only [twoCenterIdealSheaf] at hcomap ⊢
  rwa [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    twoCenterIdeals_one_map_shift] at hcomap

/-- Neither `twoCenterIdeals 0` nor `twoCenterIdeals 1` is a principal ideal of `ℤ[X₀, X₁]`. -/
theorem not_isPrincipal_twoCenterIdeals (i : Fin 2) : ¬ (twoCenterIdeals i).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hg_ne : g ≠ 0 := fun hg0 ↦ MvPolynomial.X_ne_zero (R := ℤ) 1 <| by
    have hX1 : MvPolynomial.X (1 : Fin 2) ∈ twoCenterIdeals i := by
      fin_cases i <;> exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hg, hg0] at hX1; simp at hX1
  apply not_isEffectiveCartier_twoCenterIdealSheaf i
  let R := CommRingCat.of (MvPolynomial (Fin 2) ℤ)
  have hg_reg : IsSMulRegular (MvPolynomial (Fin 2) ℤ) g := mul_right_injective₀ hg_ne
  have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec R))
    ((TauCeti.isSMulRegular_map_iff
      (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv g).mpr hg_reg)
  simp only [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at h
  change (Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {(Scheme.ΓSpecIso R).inv.hom g})).IsEffectiveCartier at h
  have hmap : Ideal.span {(Scheme.ΓSpecIso R).inv.hom g} =
      (twoCenterIdeals i).map (Scheme.ΓSpecIso R).inv.hom := by
    rw [hg, Ideal.map_span, Set.image_singleton]
  rwa [hmap] at h

/-- Instantiation of `idealSheafBlowup_isEffectiveCartier` on `twoCenterIdealSheaf`. -/
theorem idealSheafBlowup_twoCenter_isEffectiveCartier (i : Fin 2) :
    ((twoCenterIdealSheaf i).comap (idealSheafBlowup twoCenterIdealSheaf ↘
      Spec (.of (MvPolynomial (Fin 2) ℤ)))).IsEffectiveCartier :=
  idealSheafBlowup_isEffectiveCartier twoCenterIdealSheaf i

/-- The two-centered ideal-sheaf blowup projection
`idealSheafBlowup twoCenterIdealSheaf ↘ Spec (MvPolynomial (Fin 2) ℤ)` is not an isomorphism. -/
theorem not_isIso_idealSheafBlowup_twoCenter :
    ¬ IsIso (idealSheafBlowup twoCenterIdealSheaf ↘ Spec (.of (MvPolynomial (Fin 2) ℤ))) := by
  intro hiso
  let π := idealSheafBlowup twoCenterIdealSheaf ↘ Spec (.of (MvPolynomial (Fin 2) ℤ))
  have hec := (idealSheafBlowup_twoCenter_isEffectiveCartier 0).comap (inv π)
  rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id] at hec
  exact not_isEffectiveCartier_twoCenterIdealSheaf 0 hec

/-- The two-centered affine blowup projection `BlMu twoCenterIdeals ↘ Spec (MvPolynomial (Fin 2) ℤ)`
is not an isomorphism. -/
theorem not_isIso_blMu_twoCenterIdeals :
    ¬ IsIso (BlMu twoCenterIdeals ↘ Spec (.of (MvPolynomial (Fin 2) ℤ))) := by
  intro hiso
  apply not_isIso_idealSheafBlowup_twoCenter
  have heq : idealSheafBlowup twoCenterIdealSheaf ↘ Spec (.of (MvPolynomial (Fin 2) ℤ)) =
      (blMuIsoIdealSheafBlowup twoCenterIdeals).inv ≫
        (BlMu twoCenterIdeals ↘ Spec (.of (MvPolynomial (Fin 2) ℤ))) :=
    (Iso.eq_inv_comp _).mpr (blMuIsoIdealSheafBlowup_hom_over twoCenterIdeals)
  change IsIso (idealSheafBlowup twoCenterIdealSheaf ↘ Spec (.of (MvPolynomial (Fin 2) ℤ)))
  rw [heq]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) hiso

/-- `idealSheafBlowup twoCenterIdealSheaf` is nontrivial, witnessed by lifting the `X₀`-axis
`Spec (Polynomial ℤ) ⟶ 𝔸²_ℤ` and separating the points over `(0, 0)` and `(-1, 0)`. -/
theorem nontrivial_idealSheafBlowup_twoCenter :
    Nontrivial (idealSheafBlowup twoCenterIdealSheaf) := by
  let A := CommRingCat.of (MvPolynomial (Fin 2) ℤ)
  let R := CommRingCat.of (Polynomial ℤ)
  let φ : A ⟶ R := CommRingCat.ofHom (evalAxisHom 0)
  let f : Spec R ⟶ Spec A := Spec.map φ
  let _ : (Spec R).Over (Spec A) := ⟨f⟩
  have hX0 : evalAxisHom 0 (MvPolynomial.X 0) = Polynomial.X := by dsimp [evalAxisHom]; simp
  have hX1 : evalAxisHom 0 (MvPolynomial.X 1) = 0 := by dsimp [evalAxisHom]; simp
  have hspan (i : Fin 2) :
      ∃ g : Polynomial ℤ, g ≠ 0 ∧ (twoCenterIdeals i).map φ.hom = Ideal.span {g} := by
    revert i; rw [Fin.forall_fin_two]
    refine ⟨⟨Polynomial.X, Polynomial.X_ne_zero, ?_⟩,
      ⟨Polynomial.X + 1, fun h0 ↦ by simpa using congrArg (Polynomial.eval 0) h0, ?_⟩⟩
    · dsimp only [φ]; rw [CommRingCat.hom_ofHom, twoCenterIdeals_zero, Ideal.map_span,
        Set.image_insert_eq, Set.image_singleton, hX0, hX1]; ext p; simp [Ideal.mem_span_singleton]
    · dsimp only [φ]; rw [CommRingCat.hom_ofHom, twoCenterIdeals_one, Ideal.map_span,
        Set.image_insert_eq, Set.image_singleton, map_add, map_one, hX0, hX1]
      ext p; simp [Ideal.mem_span_singleton]
  have hT : ∀ i, ((twoCenterIdealSheaf i).comap (Spec R ↘ Spec A)).IsEffectiveCartier := by
    intro i; obtain ⟨g, hg_ne, hg_span⟩ := hspan i
    change ((twoCenterIdealSheaf i).comap f).IsEffectiveCartier
    dsimp only [twoCenterIdealSheaf]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, hg_span, Ideal.map_span,
      Set.image_singleton]
    have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec R))
      ((TauCeti.isSMulRegular_map_iff
        (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv g).mpr (mul_right_injective₀ hg_ne))
    rwa [Scheme.Hom.id_appTop] at h
  obtain ⟨σ, hσ, -⟩ := idealSheafBlowup_univProp twoCenterIdealSheaf hT
  let q₀ : Spec R := ⟨RingHom.ker (Polynomial.evalRingHom (0 : ℤ)), RingHom.ker_isPrime _⟩
  let q₁ : Spec R := ⟨RingHom.ker (Polynomial.evalRingHom (-1 : ℤ)), RingHom.ker_isPrime _⟩
  refine ⟨σ q₀, σ q₁, fun h ↦ ?_⟩
  have hpi := congrArg (idealSheafBlowup twoCenterIdealSheaf ↘ Spec A) h
  have hcomp (q : Spec R) : (idealSheafBlowup twoCenterIdealSheaf ↘ Spec A) (σ q) = f q := by
    rw [← Scheme.Hom.comp_apply, hσ.1]; rfl
  rw [hcomp q₀, hcomp q₁] at hpi
  have hmem : MvPolynomial.X 0 ∈ (f q₁).asIdeal := hpi ▸ show
      (Polynomial.evalRingHom (0 : ℤ)) (evalAxisHom 0 (MvPolynomial.X 0)) = 0 by simp [hX0]
  change (Polynomial.evalRingHom (-1 : ℤ)) (evalAxisHom 0 (MvPolynomial.X 0)) = 0 at hmem
  simp [hX0] at hmem

/-- `BlMu twoCenterIdeals` is nontrivial. -/
theorem nontrivial_blMu_twoCenterIdeals : Nontrivial (BlMu twoCenterIdeals) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_idealSheafBlowup_twoCenter
  let e := blMuIsoIdealSheafBlowup twoCenterIdeals
  have h (z : idealSheafBlowup twoCenterIdealSheaf) : e.hom (e.inv z) = z := by
    change (e.inv ≫ e.hom) z = z; rw [e.inv_hom_id]; rfl
  exact ⟨e.inv x, e.inv y, fun heq ↦ hxy ((h x).symm.trans ((congrArg e.hom heq).trans (h y)))⟩

end TwoCenterWitness

end Papers.arxiv_2609_28489
