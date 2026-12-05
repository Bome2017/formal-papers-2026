module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Aravantinos-Sotiropoulos, Panagis
   Karazeris, Joshua Wrigley, "Locales in presheaf toposes vs. presheaves of locales",
   arXiv:2606.21273 (v1), https://arxiv.org/abs/2606.21273v1. Original paper copyright (c) 2026
   the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_21273.DoctrinalSite
public import Papers.arxiv_2606_21273.FreeInternalFrame
import Mathlib.Tactic.TFAE

/-!
# Difference Frames, Closed-Sieve Internal Frames, and the Groupoid Characterization

This module completes Section 2.2 of *Locales in presheaf toposes vs. presheaves of locales*
(Vasileios Aravantinos-Sotiropoulos, Panagis Karazeris, Joshua Wrigley, `arXiv:2606.21273v1`) under
standard Lean axioms:

1. **Free internal difference frames over $(\mathbb{N}, +)$**: Modelling the additive monoid
   $(\mathbb{N}, +)$ as the `Type u` single-object category `NatSingleObj.{u}`
   (`AsSmall.{u} (SingleObj (Multiplicative ℕ))`), we construct explicit pullbacks and weak
   pullbacks on `NatSingleObj.{u}` via `max a b - a` and `max a b - b`, define the category
   `DifferenceFrm.{u}` of frames equipped with a frame endomorphism $\sigma : F \to F$, prove the
   categorical equivalence `differenceFrmEquivPresheaf : DifferenceFrm.{u} ≌ (NatSingleObj.{u}ᵒᵖ ⥤
   Frm.{u})`, characterize internal difference frames `InternalDifferenceFrm.{u}` via a left adjoint
   $\sigma_* \dashv \sigma$ satisfying $\sigma \circ \sigma_* = \mathrm{id}$ and Frobenius
   reciprocity $\sigma_*(\sigma u \sqcap v) = u \sqcap \sigma_* v$, instantiate the free internal
   difference frame adjunction, and establish the explicit frame isomorphism with Tomasić's
   monotone-step sequence construction $\{(u_n)_{n \in \mathbb{N}} \mid \sigma(u_n) \le u_{n + 1}\}$
   with shift $\sigma_{\mathfrak{z}}(u)_n = u_{n + 1}$ and left adjoint
   $\Sigma_1(u)_0 = \bot$, $\Sigma_1(u)_{n + 1} = u_n$.
2. **$\mathbf{Frm}$-level doctrinal closed-sieve isomorphism**: We upgrade the suplattice natural
   isomorphism `zPresheafIsoClosedSievesSupLat` to `zFrmPresheafIsoClosedSieves : zFrmPresheaf L ≅
   closedSieveTopSectionPresheaf L` in `Cᵒᵖ ⥤ Frm.{u}` and transport the free internal frame
   structure to `closedSieveTopSectionInternalFrm L` via `zInternalFrmIsoClosedSieves L`.
3. **Presheaves on a groupoid and the five-way characterization**: We prove the explicit
   factorization-supremum characterization $Lf(\Sigma_r u) = \bigvee_{g \gg r = f} Lg(u)$ of when
   the unit $\eta_L$ commutes with $\Sigma$, prove the five-way equivalence `groupoid_tfae`
   characterizing when a small category `C` with weak pullbacks is a groupoid, and instantiate both
   directions on `IntSingleObj.{u}` ($(\mathbb{Z}, +)$) and `NatSingleObj.{u}` ($(\mathbb{N}, +)$).

## Main declarations

- `NatSingleObj`, `natSingleObjStar`, `natSingleObjHom`, `isPullback_natSingleObj`,
  `natSingleObjHasPullbacks`, `natSingleObjHasWeakPullbacks`: explicit pullbacks and weak pullbacks
  on the single-object category of $(\mathbb{N}, +)$ in `Type u`.
- `DifferenceFrm`, `DifferenceFrm.Hom`, `differenceFrmToPresheaf`, `presheafToDifferenceFrm`,
  `differenceFrmEquivPresheaf`: category of frames with an endomorphism and equivalence with
  `NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}`.
- `InternalDifferenceFrm`, `exists_internalDifferenceFrm_iff`, `freeInternalDifferenceFrmFunctor`,
  `forgetInternalDifferenceFrm`, `freeInternalDifferenceFrmAdjunction`: internal difference frames,
  characterization in terms of $\sigma_* \dashv \sigma$, and free adjunction.
- `TomasicSeq`, `tomasicShift`, `tomasicSigmaOne`, `gc_tomasicSigmaOne_tomasicShift`,
  `tomasicShift_tomasicSigmaOne`, `tomasicSigmaOne_frobenius`, `tomasicUnit`,
  `tomasicDifferenceFrm`, `zCarrierOrderIsoTomasicSeq`, `zFrmObjIsoTomasicSeq`,
  `zCarrierOrderIsoTomasicSeq_restrict_one`, `zCarrierOrderIsoTomasicSeq_sigma_one`,
  `zCarrierOrderIsoTomasicSeq_unit`, `forgetFreeInternalDifferenceFrmIsoTomasic`: Tomasić's explicit
  sequence carrier, shift, $\Sigma_1$, unit, and isomorphism with $\mathfrak{z}L$.
- `zFrmPresheafIsoClosedSieves`, `closedSieveTopSectionInternalFrm`,
  `zInternalFrmIsoClosedSieves`: $\mathbf{Frm}$-level and `InternalFrm`-level doctrinal site
  isomorphisms $\mathfrak{z}L \cong \Omega_{\mathrm{Sh}(\mathcal{C} \rtimes L, J^L)} \circ
  t^{\mathrm{op}}$.
- `zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup`, `exists_internalFrmHom_zFrmUnit_iff_comm_sigma`,
  `exists_internalFrmHom_zFrmUnit_iff_map_sigma_eq_iSup`, `InternalFrm.sigma_eq_map_inv`,
  `isGroupoid_iff_all_isIso`, `nonempty_groupoidExt_iff_all_isIso`, `groupoid_tfae`,
  `IntSingleObj`, `isGroupoid_intSingleObj`, `isEquivalence_forgetInternalFrm_intSingleObj`,
  `not_isGroupoid_natSingleObj`, `not_isEquivalence_forgetInternalFrm_natSingleObj`: unit
  commutativity formula, five-way groupoid characterization, and $(\mathbb{Z}, +)$ / $(\mathbb{N},
  +)$ witnesses.

## Source correspondence

- `internal_frames.tex`:
  - Section 2.2, Remark 2.8 (lines 526–528): `NatSingleObj`, `natSingleObjHasPullbacks`,
    `DifferenceFrm`, `differenceFrmEquivPresheaf`, `InternalDifferenceFrm`,
    `exists_internalDifferenceFrm_iff`, `freeInternalDifferenceFrmAdjunction`, `TomasicSeq`,
    `tomasicShift`, `tomasicSigmaOne`, `zCarrierOrderIsoTomasicSeq`, `zFrmObjIsoTomasicSeq`.
  - Section 2.2, Remark 2.11 closing isomorphism (lines 568–575): `zFrmPresheafIsoClosedSieves`,
    `closedSieveTopSectionInternalFrm`, `zInternalFrmIsoClosedSieves`.
  - Section 2.2, Paragraph & Proposition 2.12 (`Groupoid characterization`, lines 576–615):
    `zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup`, `exists_internalFrmHom_zFrmUnit_iff_comm_sigma`,
    `exists_internalFrmHom_zFrmUnit_iff_map_sigma_eq_iSup`, `groupoid_tfae`,
    `isEquivalence_forgetInternalFrm_intSingleObj`,
    `not_isEquivalence_forgetInternalFrm_natSingleObj`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: Free internal difference frames over `(ℕ, +)` (Tomasić's construction) -/

/-- The additive monoid $(\mathbb{N}, +)$ viewed as a `Type u` single-object small category via
`AsSmall.{u} (SingleObj (Multiplicative ℕ))`. -/
abbrev NatSingleObj : Type u := AsSmall.{u} (SingleObj (Multiplicative ℕ))

/-- The unique object of `NatSingleObj.{u}`. -/
def natSingleObjStar : NatSingleObj.{u} := ⟨SingleObj.star (Multiplicative ℕ)⟩

theorem natSingleObjStar_def : natSingleObjStar.{u} = ⟨SingleObj.star (Multiplicative ℕ)⟩ := rfl

theorem natSingleObj_eq_star (x : NatSingleObj.{u}) : x = natSingleObjStar.{u} := by
  rcases x with ⟨⟨⟩⟩; rfl

/-- Morphism `x ⟶ y` in `NatSingleObj.{u}` corresponding to `n : ℕ`. -/
def natSingleObjHom {x y : NatSingleObj.{u}} (n : ℕ) : x ⟶ y :=
  ULift.up (Multiplicative.ofAdd n)

theorem natSingleObjHom_def {x y : NatSingleObj.{u}} (n : ℕ) :
    natSingleObjHom (x := x) (y := y) n = ULift.up (Multiplicative.ofAdd n) := rfl

/-- Underlying natural number of a morphism `f : x ⟶ y` in `NatSingleObj.{u}`. -/
def natSingleObjToNat {x y : NatSingleObj.{u}} (f : x ⟶ y) : ℕ :=
  Multiplicative.toAdd f.down

theorem natSingleObjToNat_def {x y : NatSingleObj.{u}} (f : x ⟶ y) :
    natSingleObjToNat f = Multiplicative.toAdd f.down := rfl

@[simp, grind =] theorem natSingleObjToNat_hom {x y : NatSingleObj.{u}} (n : ℕ) :
    natSingleObjToNat (natSingleObjHom (x := x) (y := y) n) = n := rfl

@[simp, grind =] theorem natSingleObjHom_toNat {x y : NatSingleObj.{u}} (f : x ⟶ y) :
    natSingleObjHom (natSingleObjToNat f) = f := rfl

theorem natSingleObj_hom_ext {x y : NatSingleObj.{u}} {f g : x ⟶ y}
    (h : natSingleObjToNat f = natSingleObjToNat g) : f = g := by
  rw [← natSingleObjHom_toNat f, ← natSingleObjHom_toNat g, h]

@[simp, grind =] theorem natSingleObjToNat_id (x : NatSingleObj.{u}) :
    natSingleObjToNat (𝟙 x) = 0 := rfl

@[simp, grind =] theorem natSingleObjHom_zero (x : NatSingleObj.{u}) :
    natSingleObjHom (x := x) (y := x) 0 = 𝟙 x := rfl

@[simp, grind =] theorem natSingleObjToNat_comp {x y z : NatSingleObj.{u}}
    (f : x ⟶ y) (g : y ⟶ z) :
    natSingleObjToNat (f ≫ g) = natSingleObjToNat g + natSingleObjToNat f := rfl

theorem natSingleObjHom_add {x y z : NatSingleObj.{u}} (m n : ℕ) :
    natSingleObjHom (x := x) (y := z) (n + m) =
      natSingleObjHom (x := x) (y := y) m ≫ natSingleObjHom (x := y) (y := z) n := rfl

/-- Explicit pullback square in `NatSingleObj.{u}`: for `f : x ⟶ z` (`a : ℕ`) and `g : y ⟶ z`
(`b : ℕ`), the projections `max a b - a` and `max a b - b` from `natSingleObjStar` form a genuine
pullback square. -/
theorem isPullback_natSingleObj {x y z : NatSingleObj.{u}} (f : x ⟶ z) (g : y ⟶ z) :
    IsPullback
      (natSingleObjHom (x := natSingleObjStar) (y := x)
        (max (natSingleObjToNat f) (natSingleObjToNat g) - natSingleObjToNat f))
      (natSingleObjHom (x := natSingleObjStar) (y := y)
        (max (natSingleObjToNat f) (natSingleObjToNat g) - natSingleObjToNat g))
      f g := by
  let a := natSingleObjToNat f
  let b := natSingleObjToNat g
  let p : natSingleObjStar.{u} ⟶ x := natSingleObjHom (max a b - a)
  let q : natSingleObjStar.{u} ⟶ y := natSingleObjHom (max a b - b)
  have hw : p ≫ f = q ≫ g := by
    apply natSingleObj_hom_ext
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom, p, q, a, b]
    omega
  refine IsPullback.of_isLimit (c := PullbackCone.mk p q hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s ↦ natSingleObjHom (a + natSingleObjToNat s.fst - max a b))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ _ ↦ ?_)
  · apply natSingleObj_hom_ext
    have hcond := congrArg natSingleObjToNat s.condition
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom, p, a, b] at hcond ⊢
    omega
  · apply natSingleObj_hom_ext
    have hcond := congrArg natSingleObjToNat s.condition
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom, q, a, b] at hcond ⊢
    omega
  · apply natSingleObj_hom_ext
    have hm := congrArg natSingleObjToNat hm₁
    have hcond := congrArg natSingleObjToNat s.condition
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom, p, a, b] at hm hcond ⊢
    omega

/-- Any pullback square `IsPullback p q r s` in `NatSingleObj.{u}` has projections given
additively by `max a b - a` and `max a b - b`. -/
theorem natSingleObjToNat_of_isPullback {d b c a : NatSingleObj.{u}}
    {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a} (hpb : IsPullback p q r s) :
    natSingleObjToNat p = max (natSingleObjToNat r) (natSingleObjToNat s) - natSingleObjToNat r ∧
      natSingleObjToNat q =
        max (natSingleObjToNat r) (natSingleObjToNat s) - natSingleObjToNat s := by
  let nr := natSingleObjToNat r
  let ns := natSingleObjToNat s
  have hcomm :
      natSingleObjHom (x := natSingleObjStar) (y := b) (max nr ns - nr) ≫ r =
        natSingleObjHom (x := natSingleObjStar) (y := c) (max nr ns - ns) ≫ s := by
    apply natSingleObj_hom_ext
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom, nr, ns]
    omega
  obtain ⟨k, hkp, hkq⟩ := hpb.exists_lift _ _ hcomm
  have hw := congrArg natSingleObjToNat hpb.w
  have hkp' := congrArg natSingleObjToNat hkp
  have hkq' := congrArg natSingleObjToNat hkq
  simp only [natSingleObjToNat_comp, natSingleObjToNat_hom] at hw hkp' hkq'
  change natSingleObjToNat p = max nr ns - nr ∧ natSingleObjToNat q = max nr ns - ns
  omega

/-- Explicit `HasPullbacks` structure on `NatSingleObj.{u}` (kept as a `theorem` rather than a
global instance on `AsSmall`). -/
theorem natSingleObjHasPullbacks : HasPullbacks NatSingleObj.{u} where
  has_limit F := by
    have _ : HasPullback (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr) :=
      (isPullback_natSingleObj _ _).hasPullback
    exact hasLimit_of_iso (diagramIsoCospan F).symm

/-- Explicit `HasWeakPullbacks` structure on `NatSingleObj.{u}`. -/
theorem natSingleObjHasWeakPullbacks : HasWeakPullbacks NatSingleObj.{u} where
  hasWeakLimit F := by
    have _ : HasPullback (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr) :=
      (isPullback_natSingleObj _ _).hasPullback
    exact hasWeakLimit_of_iso (diagramIsoCospan F).symm

/-- Iterate an endomorphism `σ : F ⟶ F` in `Frm.{u}` `n` times (`σ⁰ = 𝟙 F`, `σⁿ⁺¹ = σⁿ ≫ σ`). -/
def iterateFrmEnd {F : Frm.{u}} (σ : F ⟶ F) : ℕ → (F ⟶ F)
  | 0 => 𝟙 F
  | n + 1 => iterateFrmEnd σ n ≫ σ

@[simp, grind =] theorem iterateFrmEnd_zero {F : Frm.{u}} (σ : F ⟶ F) :
    iterateFrmEnd σ 0 = 𝟙 F := rfl

@[simp, grind =] theorem iterateFrmEnd_one {F : Frm.{u}} (σ : F ⟶ F) :
    iterateFrmEnd σ 1 = σ := Category.id_comp σ

theorem iterateFrmEnd_succ {F : Frm.{u}} (σ : F ⟶ F) (n : ℕ) :
    iterateFrmEnd σ (n + 1) = iterateFrmEnd σ n ≫ σ := rfl

@[simp, grind =] theorem iterateFrmEnd_apply {F : Frm.{u}} (σ : F ⟶ F) (n : ℕ) (x : F) :
    (iterateFrmEnd σ n).hom x = (σ.hom)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateFrmEnd_succ, Frm.hom_comp, FrameHom.comp_apply, ih, Function.iterate_succ_apply']

theorem iterateFrmEnd_add {F : Frm.{u}} (σ : F ⟶ F) (m n : ℕ) :
    iterateFrmEnd σ (m + n) = iterateFrmEnd σ m ≫ iterateFrmEnd σ n := by
  induction n with
  | zero => simp [iterateFrmEnd]
  | succ n ih => rw [Nat.add_succ, iterateFrmEnd_succ, iterateFrmEnd_succ, ih, Category.assoc]

/-- A difference frame: a frame `carrier : Frm.{u}` equipped with a distinguished frame
endomorphism `endomorphism : carrier ⟶ carrier`. -/
@[ext]
structure DifferenceFrm : Type (u + 1) where
  /-- The underlying frame. -/
  carrier : Frm.{u}
  /-- The distinguished frame endomorphism $\sigma : F \to F$. -/
  endomorphism : carrier ⟶ carrier

namespace DifferenceFrm

/-- A morphism of difference frames `(F₁, σ₁) ⟶ (F₂, σ₂)`: a frame morphism commuting with the
distinguished endomorphisms. -/
@[ext]
structure Hom (D₁ D₂ : DifferenceFrm.{u}) : Type u where
  /-- The underlying morphism in `Frm.{u}`. -/
  hom : D₁.carrier ⟶ D₂.carrier
  /-- Equivariance `hom ≫ D₂.endomorphism = D₁.endomorphism ≫ hom`. -/
  comm : hom ≫ D₂.endomorphism = D₁.endomorphism ≫ hom

instance instCategory : Category.{u} DifferenceFrm.{u} where
  Hom := Hom
  id D := { hom := 𝟙 D.carrier, comm := (Category.id_comp _).trans (Category.comp_id _).symm }
  comp φ ψ :=
    { hom := φ.hom ≫ ψ.hom
      comm := by rw [Category.assoc, ψ.comm, ← Category.assoc, φ.comm, Category.assoc] }

@[ext] theorem hom_ext {D₁ D₂ : DifferenceFrm.{u}} {φ ψ : D₁ ⟶ D₂} (h : φ.hom = ψ.hom) :
    φ = ψ := Hom.ext h

@[simp, grind =] theorem id_hom (D : DifferenceFrm.{u}) : (𝟙 D : D ⟶ D).hom = 𝟙 D.carrier := rfl

@[simp, grind =] theorem comp_hom {D₁ D₂ D₃ : DifferenceFrm.{u}} (φ : D₁ ⟶ D₂) (ψ : D₂ ⟶ D₃) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := rfl

theorem Hom.comm_iterate {D₁ D₂ : DifferenceFrm.{u}} (φ : D₁ ⟶ D₂) (n : ℕ) :
    φ.hom ≫ iterateFrmEnd D₂.endomorphism n = iterateFrmEnd D₁.endomorphism n ≫ φ.hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterateFrmEnd_succ, iterateFrmEnd_succ, ← Category.assoc, ih, Category.assoc, φ.comm,
      ← Category.assoc]

end DifferenceFrm

/-- Functor `DifferenceFrm.{u} ⥤ (NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u})` sending `(F, σ)` to the presheaf
on `(ℕ, +)` with section `F` and restriction along `n` given by `σⁿ`. -/
def differenceFrmToPresheaf : DifferenceFrm.{u} ⥤ (NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) where
  obj D :=
    { obj := fun _ ↦ D.carrier
      map := fun f ↦ iterateFrmEnd D.endomorphism (natSingleObjToNat f.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun f g ↦ iterateFrmEnd_add D.endomorphism
        (natSingleObjToNat f.unop) (natSingleObjToNat g.unop) }
  map φ :=
    { app := fun _ ↦ φ.hom
      naturality := fun _ _ f ↦ (φ.comm_iterate (natSingleObjToNat f.unop)).symm }

@[grind =] theorem differenceFrmToPresheaf_obj_obj (D : DifferenceFrm.{u})
    (a : NatSingleObj.{u}ᵒᵖ) : ((differenceFrmToPresheaf.obj D).obj a) = D.carrier := rfl

@[simp, grind =] theorem differenceFrmToPresheaf_obj_map_apply (D : DifferenceFrm.{u})
    {b a : NatSingleObj.{u}} (f : b ⟶ a) (x : D.carrier) :
    ((differenceFrmToPresheaf.obj D).map f.op).hom x =
      (D.endomorphism.hom)^[natSingleObjToNat f] x :=
  iterateFrmEnd_apply D.endomorphism (natSingleObjToNat f) x

/-- Inverse functor `(NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) ⥤ DifferenceFrm.{u}` evaluating a presheaf on
`(ℕ, +)` at `natSingleObjStar` together with restriction along `1 : ℕ`. -/
def presheafToDifferenceFrm : (NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) ⥤ DifferenceFrm.{u} where
  obj P :=
    { carrier := P.obj (op natSingleObjStar)
      endomorphism := P.map (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1).op }
  map α :=
    { hom := α.app (op natSingleObjStar)
      comm := (α.naturality
        (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1).op).symm }

@[simp, grind =] theorem presheafToDifferenceFrm_obj_carrier (P : NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) :
    (presheafToDifferenceFrm.obj P).carrier = P.obj (op natSingleObjStar) := rfl

@[simp, grind =] theorem presheafToDifferenceFrm_obj_endomorphism
    (P : NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) :
    (presheafToDifferenceFrm.obj P).endomorphism =
      P.map (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1).op := rfl

private theorem presheaf_natSingleObj_map_eq_iterate (P : NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) (n : ℕ) :
    P.map (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n).op =
      iterateFrmEnd
        (P.map (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1).op) n := by
  induction n with
  | zero => rw [natSingleObjHom_zero, op_id, P.map_id, iterateFrmEnd_zero]
  | succ n ih =>
    have hadd : natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) (n + 1) =
        natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1 ≫
          natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n := rfl
    rw [hadd, op_comp, P.map_comp, ih, iterateFrmEnd_succ]

/-- Categorical equivalence between difference frames `DifferenceFrm.{u}` and frame-valued
presheaves `NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}` on the monoid `(ℕ, +)`. -/
def differenceFrmEquivPresheaf : DifferenceFrm.{u} ≌ (NatSingleObj.{u}ᵒᵖ ⥤ Frm.{u}) where
  functor := differenceFrmToPresheaf
  inverse := presheafToDifferenceFrm
  unitIso := NatIso.ofComponents
    (fun D ↦
      { hom := { hom := 𝟙 D.carrier,
                 comm := by simp [presheafToDifferenceFrm, differenceFrmToPresheaf] }
        inv := { hom := 𝟙 D.carrier,
                 comm := by simp [presheafToDifferenceFrm, differenceFrmToPresheaf] } })
    (fun φ ↦ DifferenceFrm.hom_ext ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm))
  counitIso := NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun a ↦ eqToIso (by
        change P.obj (op natSingleObjStar) = P.obj a
        rw [← op_unop a, natSingleObj_eq_star a.unop] :
          ((presheafToDifferenceFrm ⋙ differenceFrmToPresheaf).obj P).obj a = P.obj a))
      (fun {a b} f ↦ by
        have ha : a = op natSingleObjStar := by rw [← op_unop a, natSingleObj_eq_star a.unop]
        have hb : b = op natSingleObjStar := by rw [← op_unop b, natSingleObj_eq_star b.unop]
        subst ha; subst hb
        change iterateFrmEnd
            (P.map (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1).op)
            (natSingleObjToNat f.unop) ≫ eqToHom rfl = eqToHom rfl ≫ P.map f
        rw [eqToHom_refl, Category.comp_id, Category.id_comp,
          ← presheaf_natSingleObj_map_eq_iterate P (natSingleObjToNat f.unop),
          natSingleObjHom_toNat, Quiver.Hom.op_unop]))
    (fun α ↦ NatTrans.ext <| funext fun a ↦ by
      have ha : a = op natSingleObjStar := by rw [← op_unop a, natSingleObj_eq_star a.unop]
      subst ha
      change α.app (op natSingleObjStar) ≫ eqToHom rfl = eqToHom rfl ≫ α.app (op natSingleObjStar)
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp])
  functor_unitIso_comp D := NatTrans.ext <| funext fun a ↦ by
    have ha : a = op natSingleObjStar := by rw [← op_unop a, natSingleObj_eq_star a.unop]
    subst ha
    change 𝟙 D.carrier ≫ eqToHom rfl = 𝟙 D.carrier
    rw [eqToHom_refl, Category.comp_id]

/-- An internal difference frame in `[ℕᵒᵖ, Set]`, defined as an internal frame over
`NatSingleObj.{u}`. -/
abbrev InternalDifferenceFrm : Type (u + 1) := InternalFrm NatSingleObj.{u}

/-- Characterization of internal difference frames: a difference frame `D = (F, σ)` underlies an
internal difference frame on `(ℕ, +)` if and only if `σ` admits a left adjoint `σ_* ⊣ σ` satisfying
`σ (σ_* u) = u` (Beck–Chevalley on the monomorphism `1` of `(ℕ, +)`) and Frobenius reciprocity
`σ_* (σ u ⊓ v) = u ⊓ σ_* v`. -/
theorem exists_internalDifferenceFrm_iff (D : DifferenceFrm.{u}) :
    (∃ M : InternalDifferenceFrm.{u}, M.presheaf = differenceFrmToPresheaf.obj D) ↔
      ∃ σLeft : D.carrier → D.carrier,
        GaloisConnection σLeft D.endomorphism.hom ∧
          (∀ u : D.carrier, D.endomorphism.hom (σLeft u) = u) ∧
          (∀ u v : D.carrier, σLeft (D.endomorphism.hom u ⊓ v) = u ⊓ σLeft v) := by
  let _ : HasPullbacks NatSingleObj.{u} := natSingleObjHasPullbacks.{u}
  let e1 : natSingleObjStar.{u} ⟶ natSingleObjStar.{u} := natSingleObjHom 1
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨σLeft, hgc, hret, hfrob⟩ ↦ ?_⟩
  · rcases M with ⟨P, sigma, gc, bc, frob⟩
    dsimp only at hM
    subst hM
    refine ⟨sigma e1, ?_, ?_, ?_⟩
    · intro u v
      exact gc e1 u v
    · intro u
      have hpb1 : IsPullback (𝟙 natSingleObjStar.{u}) (𝟙 natSingleObjStar.{u}) e1 e1 := by
        simpa [e1] using isPullback_natSingleObj e1 e1
      have hbc := bc (isWeakPullbackSq_of_isPullback hpb1) u
      have hid_sigma : sigma (𝟙 natSingleObjStar.{u}) u = u :=
        (gc (𝟙 natSingleObjStar.{u})).l_unique GaloisConnection.id fun _ ↦ rfl
      change D.endomorphism.hom (sigma e1 u) = sigma (𝟙 natSingleObjStar.{u}) u at hbc
      exact hbc.trans hid_sigma
    · intro u v
      exact frob e1 u v
  · have hgc_iter : ∀ n : ℕ, GaloisConnection (σLeft^[n]) ((D.endomorphism.hom)^[n]) := by
      intro n
      induction n with
      | zero => exact GaloisConnection.id
      | succ n ih =>
        intro u v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hgc, ih]
    have hret_iter : ∀ (n : ℕ) (u : D.carrier), (D.endomorphism.hom)^[n] (σLeft^[n] u) = u := by
      intro n
      induction n with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hret]
    have hfrob_iter : ∀ (n : ℕ) (u v : D.carrier),
        σLeft^[n] ((D.endomorphism.hom)^[n] u ⊓ v) = u ⊓ σLeft^[n] v := by
      intro n
      induction n with
      | zero => intro u v; rfl
      | succ n ih =>
        intro u v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hfrob,
          ← Function.iterate_succ_apply' σLeft n v]
    refine ⟨InternalFrm.ofIsPullback
      (differenceFrmToPresheaf.obj D)
      (fun {_ _} f u ↦ σLeft^[natSingleObjToNat f] u)
      (fun {_ _} f u v ↦ by
        let u' : D.carrier := u
        let v' : D.carrier := v
        change σLeft^[natSingleObjToNat f] u' ≤ v' ↔
          u' ≤ (iterateFrmEnd D.endomorphism (natSingleObjToNat f)).hom v'
        rw [iterateFrmEnd_apply]
        exact hgc_iter (natSingleObjToNat f) u' v')
      (fun {_ _ _ _} {p q r s} hpb u ↦ ?_)
      (fun {_ _} r u v ↦ by
        let u' : D.carrier := u
        let v' : D.carrier := v
        change σLeft^[natSingleObjToNat r]
            ((iterateFrmEnd D.endomorphism (natSingleObjToNat r)).hom u' ⊓ v') =
          u' ⊓ σLeft^[natSingleObjToNat r] v'
        rw [iterateFrmEnd_apply]
        exact hfrob_iter (natSingleObjToNat r) u' v'), rfl⟩
    obtain ⟨hp, hq⟩ := natSingleObjToNat_of_isPullback hpb
    let u' : D.carrier := u
    change (iterateFrmEnd D.endomorphism (natSingleObjToNat s)).hom
        (σLeft^[natSingleObjToNat r] u') =
      σLeft^[natSingleObjToNat q]
        ((iterateFrmEnd D.endomorphism (natSingleObjToNat p)).hom u')
    rw [iterateFrmEnd_apply, iterateFrmEnd_apply, hp, hq]
    let nr := natSingleObjToNat r
    let ns := natSingleObjToNat s
    change (D.endomorphism.hom)^[ns] (σLeft^[nr] u') =
      σLeft^[max nr ns - ns] ((D.endomorphism.hom)^[max nr ns - nr] u')
    by_cases hle : nr ≤ ns
    · have hmax : max nr ns = ns := Nat.max_eq_right hle
      have hsplit : ns = (ns - nr) + nr := (Nat.sub_add_cancel hle).symm
      rw [hmax, Nat.sub_self, Function.iterate_zero, id_eq]
      conv_lhs => rw [hsplit]
      rw [Function.iterate_add_apply, hret_iter]
    · have hle' : ns ≤ nr := Nat.le_of_not_ge hle
      have hmax : max nr ns = nr := Nat.max_eq_left hle'
      have hsplit : nr = ns + (nr - ns) := (Nat.add_sub_of_le hle').symm
      rw [hmax, Nat.sub_self, Function.iterate_zero, id_eq]
      conv_lhs => rw [hsplit]
      rw [Function.iterate_add_apply, hret_iter]

/-- Free internal difference frame functor `DifferenceFrm.{u} ⥤ InternalDifferenceFrm.{u}`. -/
def freeInternalDifferenceFrmFunctor : DifferenceFrm.{u} ⥤ InternalDifferenceFrm.{u} :=
  differenceFrmToPresheaf ⋙ zFrmFunctor NatSingleObj.{u}

theorem freeInternalDifferenceFrmFunctor_def :
    freeInternalDifferenceFrmFunctor.{u} =
      differenceFrmToPresheaf ⋙ zFrmFunctor NatSingleObj.{u} := rfl

/-- Forgetful functor `InternalDifferenceFrm.{u} ⥤ DifferenceFrm.{u}`. -/
def forgetInternalDifferenceFrm : InternalDifferenceFrm.{u} ⥤ DifferenceFrm.{u} :=
  forgetInternalFrm NatSingleObj.{u} ⋙ presheafToDifferenceFrm

theorem forgetInternalDifferenceFrm_def :
    forgetInternalDifferenceFrm.{u} =
      forgetInternalFrm NatSingleObj.{u} ⋙ presheafToDifferenceFrm := rfl

/-- Free internal difference frame adjunction
`freeInternalDifferenceFrmFunctor ⊣ forgetInternalDifferenceFrm`, specializing `zFrmAdjunction` to
the monoid `(ℕ, +)`. -/
def freeInternalDifferenceFrmAdjunction :
    freeInternalDifferenceFrmFunctor.{u} ⊣ forgetInternalDifferenceFrm.{u} :=
  let _ : HasWeakPullbacks NatSingleObj.{u} := natSingleObjHasWeakPullbacks.{u}
  differenceFrmEquivPresheaf.toAdjunction.comp (zFrmAdjunction NatSingleObj.{u})

/-- Tomasić's explicit sequence carrier for the free internal difference frame on `D = (F, σ)`:
sequences `u : ℕ → D.carrier` satisfying `σ (u n) ≤ u (n + 1)` for all `n : ℕ`. -/
@[ext]
structure TomasicSeq (D : DifferenceFrm.{u}) : Type u where
  /-- Underlying `ℕ`-indexed sequence in `D.carrier`. -/
  seq : ℕ → D.carrier
  /-- Stepwise compatibility `σ (u_n) ≤ u_{n + 1}`. -/
  map_le_succ : ∀ n : ℕ, D.endomorphism.hom (seq n) ≤ seq (n + 1)

namespace TomasicSeq
variable {D : DifferenceFrm.{u}}

theorem iterate_le_add (u : TomasicSeq D) (m n : ℕ) :
    (D.endomorphism.hom)^[m] (u.seq n) ≤ u.seq (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine ((OrderHomClass.mono D.endomorphism.hom).iterate m (u.map_le_succ n)).trans ?_
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (n + 1)

instance instPartialOrder : PartialOrder (TomasicSeq D) where
  le u v := ∀ n : ℕ, u.seq n ≤ v.seq n
  le_refl _ _ := le_rfl
  le_trans _ _ _ huv hvw n := (huv n).trans (hvw n)
  le_antisymm _ _ huv hvu := TomasicSeq.ext (funext fun n ↦ le_antisymm (huv n) (hvu n))

@[grind =] theorem le_iff {u v : TomasicSeq D} : u ≤ v ↔ ∀ n : ℕ, u.seq n ≤ v.seq n := Iff.rfl

instance instCompleteLattice : CompleteLattice (TomasicSeq D) where
  __ := instPartialOrder
  bot := { seq := fun _ ↦ ⊥, map_le_succ := fun _ ↦ by simp }
  bot_le _ _ := bot_le
  top := { seq := fun _ ↦ ⊤, map_le_succ := fun _ ↦ le_top }
  le_top _ _ := le_top
  sup u v :=
    { seq := fun n ↦ u.seq n ⊔ v.seq n
      map_le_succ := fun n ↦ by
        rw [map_sup]; exact sup_le_sup (u.map_le_succ n) (v.map_le_succ n) }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hu hv n := sup_le (hu n) (hv n)
  inf u v :=
    { seq := fun n ↦ u.seq n ⊓ v.seq n
      map_le_succ := fun n ↦ by
        rw [map_inf]; exact inf_le_inf (u.map_le_succ n) (v.map_le_succ n) }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hu hv n := le_inf (hu n) (hv n)
  sSup S :=
    { seq := fun n ↦ ⨆ u ∈ S, u.seq n
      map_le_succ := fun n ↦ by
        rw [map_iSup₂]
        exact iSup₂_le fun u hu ↦
          (u.map_le_succ n).trans (le_iSup₂ (f := fun (v : TomasicSeq D) (_ : v ∈ S) ↦
            v.seq (n + 1)) u hu) }
  isLUB_sSup S :=
    ⟨fun u hu n ↦ le_iSup₂ (f := fun (v : TomasicSeq D) (_ : v ∈ S) ↦ v.seq n) u hu,
     fun _ hw n ↦ iSup₂_le fun u hu ↦ hw hu n⟩
  sInf S :=
    { seq := fun n ↦ ⨅ u ∈ S, u.seq n
      map_le_succ := fun n ↦
        le_iInf₂ fun u hu ↦
          (OrderHomClass.mono D.endomorphism.hom
            (iInf₂_le (f := fun (v : TomasicSeq D) (_ : v ∈ S) ↦ v.seq n) u hu)).trans
            (u.map_le_succ n) }
  isGLB_sInf S :=
    ⟨fun u hu n ↦ iInf₂_le (f := fun (v : TomasicSeq D) (_ : v ∈ S) ↦ v.seq n) u hu,
     fun _ hw n ↦ le_iInf₂ fun u hu ↦ hw hu n⟩

@[simp, grind =] theorem seq_bot (n : ℕ) : (⊥ : TomasicSeq D).seq n = ⊥ := rfl
@[simp, grind =] theorem seq_top (n : ℕ) : (⊤ : TomasicSeq D).seq n = ⊤ := rfl
@[simp, grind =] theorem seq_sup (u v : TomasicSeq D) (n : ℕ) :
    (u ⊔ v).seq n = u.seq n ⊔ v.seq n := rfl
@[simp, grind =] theorem seq_inf (u v : TomasicSeq D) (n : ℕ) :
    (u ⊓ v).seq n = u.seq n ⊓ v.seq n := rfl
@[simp, grind =] theorem seq_sSup (S : Set (TomasicSeq D)) (n : ℕ) :
    (sSup S).seq n = ⨆ u ∈ S, u.seq n := rfl
@[simp, grind =] theorem seq_iSup {ι : Sort*} (f : ι → TomasicSeq D) (n : ℕ) :
    (⨆ i, f i).seq n = ⨆ i, (f i).seq n := by
  change (⨆ u ∈ Set.range f, u.seq n) = ⨆ i, (f i).seq n
  exact iSup_range

instance instFrame : Order.Frame (TomasicSeq D) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun u S n ↦ by
        rw [seq_inf, seq_sSup, seq_iSup]
        simp_rw [seq_iSup, seq_inf]
        exact (inf_iSup₂_eq (a := u.seq n)).le }

end TomasicSeq

/-- Shift frame endomorphism $\sigma_{\mathfrak{z}}(u)_n = u_{n + 1}$ on `TomasicSeq D`. -/
def tomasicShift (D : DifferenceFrm.{u}) : FrameHom (TomasicSeq D) (TomasicSeq D) where
  toFun u := { seq := fun n ↦ u.seq (n + 1), map_le_succ := fun n ↦ u.map_le_succ (n + 1) }
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := TomasicSeq.ext <| funext fun n ↦ by
    let sh : TomasicSeq D → TomasicSeq D := fun u ↦
      { seq := fun k ↦ u.seq (k + 1), map_le_succ := fun k ↦ u.map_le_succ (k + 1) }
    change (⨆ u ∈ S, u.seq (n + 1)) = ⨆ v ∈ sh '' S, v.seq n
    exact (iSup_image (f := sh) (g := fun v : TomasicSeq D ↦ v.seq n)).symm

@[simp, grind =] theorem seq_tomasicShift (D : DifferenceFrm.{u}) (u : TomasicSeq D) (n : ℕ) :
    (tomasicShift D u).seq n = u.seq (n + 1) := rfl

/-- Left adjoint $\Sigma_1 : \mathrm{TomasicSeq}(D) \to \mathrm{TomasicSeq}(D)$ to `tomasicShift D`,
given by $\Sigma_1(u)_0 = \bot$ and $\Sigma_1(u)_{n + 1} = u_n$. -/
def tomasicSigmaOne (D : DifferenceFrm.{u}) (u : TomasicSeq D) : TomasicSeq D where
  seq
    | 0 => ⊥
    | n + 1 => u.seq n
  map_le_succ
    | 0 => by simp
    | n + 1 => u.map_le_succ n

@[simp, grind =] theorem seq_tomasicSigmaOne_zero (D : DifferenceFrm.{u}) (u : TomasicSeq D) :
    (tomasicSigmaOne D u).seq 0 = ⊥ := rfl

@[simp, grind =] theorem seq_tomasicSigmaOne_succ (D : DifferenceFrm.{u}) (u : TomasicSeq D)
    (n : ℕ) : (tomasicSigmaOne D u).seq (n + 1) = u.seq n := rfl

/-- Direct Galois connection `tomasicSigmaOne D ⊣ tomasicShift D` on `TomasicSeq D`. -/
theorem gc_tomasicSigmaOne_tomasicShift (D : DifferenceFrm.{u}) :
    GaloisConnection (tomasicSigmaOne D) (tomasicShift D) := fun u v ↦
  ⟨fun h n ↦ h (n + 1), fun h k ↦ by cases k with | zero => exact bot_le | succ n => exact h n⟩

/-- Retraction law `tomasicShift D (tomasicSigmaOne D u) = u` on `TomasicSeq D`. -/
@[simp, grind =] theorem tomasicShift_tomasicSigmaOne (D : DifferenceFrm.{u}) (u : TomasicSeq D) :
    tomasicShift D (tomasicSigmaOne D u) = u :=
  TomasicSeq.ext <| funext fun _ ↦ rfl

/-- Frobenius reciprocity `Σ_1 (σ_𝔷 u ⊓ v) = u ⊓ Σ_1 v` on `TomasicSeq D`. -/
theorem tomasicSigmaOne_frobenius (D : DifferenceFrm.{u}) (u v : TomasicSeq D) :
    tomasicSigmaOne D (tomasicShift D u ⊓ v) = u ⊓ tomasicSigmaOne D v :=
  TomasicSeq.ext <| funext fun k ↦ by cases k <;> simp

/-- Tomasić's explicit difference frame `(Frm.of (TomasicSeq D), Frm.ofHom (tomasicShift D))`. -/
def tomasicDifferenceFrm (D : DifferenceFrm.{u}) : DifferenceFrm.{u} where
  carrier := Frm.of (TomasicSeq D)
  endomorphism := Frm.ofHom (tomasicShift D)

theorem tomasicDifferenceFrm_def (D : DifferenceFrm.{u}) :
    (tomasicDifferenceFrm D).carrier = Frm.of (TomasicSeq D) ∧
      (tomasicDifferenceFrm D).endomorphism = Frm.ofHom (tomasicShift D) := ⟨rfl, rfl⟩

/-- Trajectory unit `η_D : D.carrier → TomasicSeq D` sending `x` to `(σⁿ x)_{n : ℕ}`. -/
def tomasicUnit (D : DifferenceFrm.{u}) : FrameHom D.carrier (TomasicSeq D) where
  toFun x :=
    { seq := fun n ↦ (D.endomorphism.hom)^[n] x
      map_le_succ := fun n ↦ by rw [Function.iterate_succ_apply'] }
  map_inf' x y := TomasicSeq.ext <| funext fun n ↦ by
    change (D.endomorphism.hom)^[n] (x ⊓ y) =
      (D.endomorphism.hom)^[n] x ⊓ (D.endomorphism.hom)^[n] y
    simp_rw [← iterateFrmEnd_apply]
    exact map_inf (iterateFrmEnd D.endomorphism n).hom x y
  map_top' := TomasicSeq.ext <| funext fun n ↦ by
    change (D.endomorphism.hom)^[n] ⊤ = ⊤
    rw [← iterateFrmEnd_apply]
    exact map_top (iterateFrmEnd D.endomorphism n).hom
  map_sSup' S := TomasicSeq.ext <| funext fun n ↦ by
    let fn : D.carrier → TomasicSeq D := fun y ↦
      { seq := fun k ↦ (D.endomorphism.hom)^[k] y
        map_le_succ := fun k ↦ by rw [Function.iterate_succ_apply'] }
    change (D.endomorphism.hom)^[n] (sSup S) = ⨆ u ∈ fn '' S, u.seq n
    rw [iSup_image, ← iterateFrmEnd_apply, map_sSup, sSup_image]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ iterateFrmEnd_apply D.endomorphism n x

@[simp, grind =] theorem seq_tomasicUnit (D : DifferenceFrm.{u}) (x : D.carrier) (n : ℕ) :
    (tomasicUnit D x).seq n = (D.endomorphism.hom)^[n] x := rfl

/-- Explicit order isomorphism between `(𝔷L)(*)` for `L = differenceFrmToPresheaf.obj D` and
Tomasić's sequence carrier `TomasicSeq D`. -/
def zCarrierOrderIsoTomasicSeq (D : DifferenceFrm.{u}) :
    ZCarrier (differenceFrmToPresheaf.obj D ⋙ forgetFrmToSupLat) natSingleObjStar ≃o
      TomasicSeq D where
  toFun u :=
    { seq := fun n ↦ u.val (natSingleObjHom (x := natSingleObjStar) n)
      map_le_succ := fun n ↦
        u.lax_compat
          (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n)
          (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1) }
  invFun v :=
    { val := fun {_} f ↦ v.seq (natSingleObjToNat f)
      lax_compat := fun {_ _} f g ↦ by
        change (iterateFrmEnd D.endomorphism (natSingleObjToNat g)).hom
            (v.seq (natSingleObjToNat f)) ≤
          v.seq (natSingleObjToNat f + natSingleObjToNat g)
        rw [iterateFrmEnd_apply]
        exact v.iterate_le_add (natSingleObjToNat g) (natSingleObjToNat f) }
  left_inv u := ZCarrier.ext fun {b} f ↦ by
    have hb : b = natSingleObjStar := natSingleObj_eq_star b
    subst hb
    change u.val (natSingleObjHom (natSingleObjToNat f)) = u.val f
    rw [natSingleObjHom_toNat]
  right_inv _ := TomasicSeq.ext <| funext fun _ ↦ rfl
  map_rel_iff' {u₁ u₂} := by
    refine ⟨fun h {b} f ↦ ?_, fun h n ↦ h (natSingleObjHom (x := natSingleObjStar) n)⟩
    have hb : b = natSingleObjStar := natSingleObj_eq_star b
    subst hb
    have h' : u₁.val (natSingleObjHom (natSingleObjToNat f)) ≤
        u₂.val (natSingleObjHom (natSingleObjToNat f)) := h (natSingleObjToNat f)
    rwa [natSingleObjHom_toNat] at h'

@[simp, grind =] theorem seq_zCarrierOrderIsoTomasicSeq (D : DifferenceFrm.{u})
    (u : ZCarrier (differenceFrmToPresheaf.obj D ⋙ forgetFrmToSupLat) natSingleObjStar) (n : ℕ) :
    (zCarrierOrderIsoTomasicSeq D u).seq n =
      u.val (natSingleObjHom (x := natSingleObjStar) n) := rfl

@[grind =] theorem val_zCarrierOrderIsoTomasicSeq_symm (D : DifferenceFrm.{u})
    (v : TomasicSeq D) {b : NatSingleObj.{u}} (f : b ⟶ natSingleObjStar) :
    ((zCarrierOrderIsoTomasicSeq D).symm v).val f = v.seq (natSingleObjToNat f) := rfl

/-- Bundled `Frm.{u}` isomorphism between the section of `zFrmPresheaf` over `(ℕ, +)` and
`Frm.of (TomasicSeq D)`. -/
def zFrmObjIsoTomasicSeq (D : DifferenceFrm.{u}) :
    (zFrmPresheaf (differenceFrmToPresheaf.obj D)).obj (op natSingleObjStar) ≅
      Frm.of (TomasicSeq D) :=
  Frm.Iso.mk
    (α := (zFrmPresheaf (differenceFrmToPresheaf.obj D)).obj (op natSingleObjStar))
    (β := Frm.of (TomasicSeq D))
    (zCarrierOrderIsoTomasicSeq D)

/-- Under `zCarrierOrderIsoTomasicSeq D`, restriction in `𝔷L` along the generator `1 : ℕ`
corresponds to the shift endomorphism `tomasicShift D` (`u_n ↦ u_{n + 1}`). -/
theorem zCarrierOrderIsoTomasicSeq_restrict_one (D : DifferenceFrm.{u})
    (u : ZCarrier (differenceFrmToPresheaf.obj D ⋙ forgetFrmToSupLat) natSingleObjStar) :
    zCarrierOrderIsoTomasicSeq D
        (zRestrictFrameHom (differenceFrmToPresheaf.obj D)
          (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1) u) =
      tomasicShift D (zCarrierOrderIsoTomasicSeq D u) :=
  TomasicSeq.ext <| funext fun n ↦ by
    rw [seq_zCarrierOrderIsoTomasicSeq, val_zRestrictFrameHom, seq_tomasicShift,
      seq_zCarrierOrderIsoTomasicSeq]
    congr 1
    apply natSingleObj_hom_ext
    simp [Nat.add_comm]

/-- Under `zCarrierOrderIsoTomasicSeq D`, the left adjoint `Σ_1` of `zInternalFrmObj` along `1 : ℕ`
corresponds to `tomasicSigmaOne D` (`0 ↦ ⊥`, `n + 1 ↦ u_n`). -/
theorem zCarrierOrderIsoTomasicSeq_sigma_one (D : DifferenceFrm.{u})
    (u : ZCarrier (differenceFrmToPresheaf.obj D ⋙ forgetFrmToSupLat) natSingleObjStar) :
    zCarrierOrderIsoTomasicSeq D
        (InternalFrm.sigma (zInternalFrmObj (differenceFrmToPresheaf.obj D))
          (b := natSingleObjStar) (a := natSingleObjStar)
          (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1) u) =
      tomasicSigmaOne D (zCarrierOrderIsoTomasicSeq D u) := by
  rw [zInternalFrmObj_sigma]
  refine TomasicSeq.ext <| funext fun k ↦ ?_
  cases k with
  | zero =>
    rw [seq_zCarrierOrderIsoTomasicSeq, val_zSigma, seq_tomasicSigmaOne_zero]
    refine le_bot_iff.mp (iSup₂_le fun g hg ↦ ?_)
    have hnat := congrArg natSingleObjToNat hg
    simp only [natSingleObjToNat_comp, natSingleObjToNat_hom] at hnat
    omega
  | succ n =>
    rw [seq_zCarrierOrderIsoTomasicSeq, val_zSigma, seq_tomasicSigmaOne_succ,
      seq_zCarrierOrderIsoTomasicSeq]
    refine le_antisymm (iSup₂_le fun g hg ↦ ?_) ?_
    · have hnat := congrArg natSingleObjToNat hg
      simp only [natSingleObjToNat_comp, natSingleObjToNat_hom] at hnat
      have hgeq : g = natSingleObjHom n := by
        apply natSingleObj_hom_ext
        rw [natSingleObjToNat_hom]
        omega
      rw [hgeq]; exact le_rfl
    · have hcomp : natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n ≫
          natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1 =
          natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) (n + 1) := by
        apply natSingleObj_hom_ext
        simp [Nat.add_comm]
      exact le_iSup_of_le (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n)
        (le_iSup (fun _ : natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n ≫
            natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) 1 =
            natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) (n + 1) ↦
          u.val (natSingleObjHom (x := natSingleObjStar) (y := natSingleObjStar) n)) hcomp)

/-- Under `zCarrierOrderIsoTomasicSeq D`, the unit `zUnitFrameHom` corresponds to `tomasicUnit D`
(`x ↦ (σⁿ x)_{n : ℕ}`). -/
theorem zCarrierOrderIsoTomasicSeq_unit (D : DifferenceFrm.{u}) (x : D.carrier) :
    zCarrierOrderIsoTomasicSeq D
        (zUnitFrameHom (differenceFrmToPresheaf.obj D) natSingleObjStar x) =
      tomasicUnit D x :=
  TomasicSeq.ext <| funext fun n ↦ by
    change (iterateFrmEnd D.endomorphism n).hom x = (D.endomorphism.hom)^[n] x
    exact iterateFrmEnd_apply D.endomorphism n x

/-- Isomorphism in `DifferenceFrm.{u}` identifying the underlying difference frame of the free
internal difference frame on `D` with `tomasicDifferenceFrm D`. -/
def forgetFreeInternalDifferenceFrmIsoTomasic (D : DifferenceFrm.{u}) :
    forgetInternalDifferenceFrm.obj (freeInternalDifferenceFrmFunctor.obj D) ≅
      tomasicDifferenceFrm D :=
  let e :
      (forgetInternalDifferenceFrm.obj (freeInternalDifferenceFrmFunctor.obj D)).carrier ≅
        (tomasicDifferenceFrm D).carrier :=
    zFrmObjIsoTomasicSeq D
  let hcomm :
      e.hom ≫ (tomasicDifferenceFrm D).endomorphism =
        (forgetInternalDifferenceFrm.obj (freeInternalDifferenceFrmFunctor.obj D)).endomorphism ≫
          e.hom :=
    Frm.ext fun u ↦ (zCarrierOrderIsoTomasicSeq_restrict_one D u).symm
  { hom := { hom := e.hom, comm := hcomm }
    inv :=
      { hom := e.inv
        comm := by
          rw [Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, e.hom_inv_id,
            Category.comp_id] }
    hom_inv_id := DifferenceFrm.hom_ext e.hom_inv_id
    inv_hom_id := DifferenceFrm.hom_ext e.inv_hom_id }

/-! ### Part 2: `Frm`-level doctrinal closed-sieve isomorphism -/

section ClosedSieveInternalFrm
variable {C : Type u} [SmallCategory C]

/-- Natural isomorphism `zFrmPresheaf L ≅ closedSieveTopSectionPresheaf L` in `Cᵒᵖ ⥤ Frm.{u}`
between the free internal frame presheaf $\mathfrak{z}L$ and
$\Omega_{\mathrm{Sh}(\mathcal{C} \rtimes L, J^L)} \circ t^{\mathrm{op}}$. -/
def zFrmPresheafIsoClosedSieves (L : Cᵒᵖ ⥤ Frm.{u}) :
    zFrmPresheaf L ≅ closedSieveTopSectionPresheaf L :=
  NatIso.ofComponents
    (fun a ↦ Frm.Iso.mk
      (α := (zFrmPresheaf L).obj a)
      (β := (closedSieveTopSectionPresheaf L).obj a)
      (zPresheafIsoClosedSieves L a.unop))
    (fun r ↦ Frm.ext fun u ↦ zPresheafIsoClosedSieves_naturality L r.unop u)

theorem zFrmPresheafIsoClosedSieves_def (L : Cᵒᵖ ⥤ Frm.{u}) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) :
    ((zFrmPresheafIsoClosedSieves L).hom.app (op a)).hom u =
      zPresheafIsoClosedSieves L a u := rfl

@[simp, grind =] theorem zFrmPresheafIsoClosedSieves_hom_app_apply (L : Cᵒᵖ ⥤ Frm.{u}) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) :
    ((zFrmPresheafIsoClosedSieves L).hom.app (op a)).hom u =
      zPresheafIsoClosedSieves L a u := rfl

@[simp, grind =] theorem zFrmPresheafIsoClosedSieves_inv_app_apply (L : Cᵒᵖ ⥤ Frm.{u}) (a : C)
    (R : (frameSiteTopology L).ClosedSieve ((grothendieckTopSection L).obj a)) :
    ((zFrmPresheafIsoClosedSieves L).inv.app (op a)).hom R =
      (zPresheafIsoClosedSieves L a).symm R := rfl

/-- Whiskering `zFrmPresheafIsoClosedSieves L` with `forgetFrmToSupLat` recovers
`zPresheafIsoClosedSievesSupLat L`. -/
theorem whiskerRight_zFrmPresheafIsoClosedSieves (L : Cᵒᵖ ⥤ Frm.{u}) :
    Functor.isoWhiskerRight (zFrmPresheafIsoClosedSieves L) forgetFrmToSupLat =
      zPresheafIsoClosedSievesSupLat L :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ FormalTopology.SupLat.ext fun _ ↦ rfl

/-- Canonical `InternalFrm C` structure on $\Omega_{\mathrm{Sh}(\mathcal{C} \rtimes L, J^L)} \circ
t^{\mathrm{op}}$ transported from `zInternalFrmObj L` along `zFrmPresheafIsoClosedSieves L`. -/
def closedSieveTopSectionInternalFrm (L : Cᵒᵖ ⥤ Frm.{u}) : InternalFrm C :=
  (zInternalFrmObj L).ofNatIso (zFrmPresheafIsoClosedSieves L)

theorem closedSieveTopSectionInternalFrm_def (L : Cᵒᵖ ⥤ Frm.{u}) :
    closedSieveTopSectionInternalFrm L =
      (zInternalFrmObj L).ofNatIso (zFrmPresheafIsoClosedSieves L) := rfl

@[simp, grind =] theorem closedSieveTopSectionInternalFrm_presheaf (L : Cᵒᵖ ⥤ Frm.{u}) :
    (closedSieveTopSectionInternalFrm L).presheaf = closedSieveTopSectionPresheaf L := rfl

/-- Isomorphism `(zFrmFunctor C).obj L ≅ closedSieveTopSectionInternalFrm L` in `InternalFrm C`. -/
def zInternalFrmIsoClosedSieves (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zFrmFunctor C).obj L ≅ closedSieveTopSectionInternalFrm L :=
  (zInternalFrmObj L).isoOfNatIso (zFrmPresheafIsoClosedSieves L)

theorem zInternalFrmIsoClosedSieves_def (L : Cᵒᵖ ⥤ Frm.{u}) :
    zInternalFrmIsoClosedSieves L =
      (zInternalFrmObj L).isoOfNatIso (zFrmPresheafIsoClosedSieves L) := rfl

@[simp, grind =] theorem zInternalFrmIsoClosedSieves_hom_natTrans (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zInternalFrmIsoClosedSieves L).hom.natTrans = (zFrmPresheafIsoClosedSieves L).hom := rfl

@[simp, grind =] theorem zInternalFrmIsoClosedSieves_inv_natTrans (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zInternalFrmIsoClosedSieves L).inv.natTrans = (zFrmPresheafIsoClosedSieves L).inv := rfl

end ClosedSieveInternalFrm

/-! ### Part 3: Presheaves on a groupoid and five-way characterization -/

section GroupoidCharacterization
variable {C : Type u} [SmallCategory C]

/-- Explicit factorization-supremum characterization of when the unit component
`(zFrmUnit C).app L.presheaf` commutes with `sigma` along `r : a ⟶ b`: for every `u ∈ L(a)` and
`f : c ⟶ b`, $Lf(\Sigma_r u) = \bigvee_{g \gg r = f} Lg(u)$. -/
theorem zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup (L : InternalFrm C) {a b : C} (r : a ⟶ b) :
    (∀ u : L.presheaf.obj (op a),
      (((zFrmUnit C).app L.presheaf).app (op b)).hom (L.sigma r u) =
        (zInternalFrmObj L.presheaf).sigma r
          ((((zFrmUnit C).app L.presheaf).app (op a)).hom u)) ↔
      ∀ ⦃c : C⦄ (f : c ⟶ b) (u : L.presheaf.obj (op a)),
        (L.presheaf.map f.op).hom (L.sigma r u) =
          ⨆ (g : c ⟶ a) (_ : g ≫ r = f), (L.presheaf.map g.op).hom u :=
  ⟨fun h _ f u ↦ congrArg (fun w : ZCarrier (L.presheaf ⋙ forgetFrmToSupLat) b ↦ w.val f) (h u),
   fun h u ↦ ZCarrier.ext fun _ f ↦ h f u⟩

/-- The unit `(zFrmUnit C).app L.presheaf` lifts to a morphism `L ⟶ (zFrmFunctor C).obj L.presheaf`
in `InternalFrm C` if and only if it commutes with `sigma` along every `r : a ⟶ b`. -/
theorem exists_internalFrmHom_zFrmUnit_iff_comm_sigma (L : InternalFrm C) :
    (∃ ψ : L ⟶ (zFrmFunctor C).obj L.presheaf,
      (forgetInternalFrm C).map ψ = (zFrmUnit C).app L.presheaf) ↔
      ∀ ⦃a b : C⦄ (r : a ⟶ b) (u : L.presheaf.obj (op a)),
        (((zFrmUnit C).app L.presheaf).app (op b)).hom (L.sigma r u) =
          (zInternalFrmObj L.presheaf).sigma r
            ((((zFrmUnit C).app L.presheaf).app (op a)).hom u) := by
  refine ⟨fun ⟨ψ, hψ⟩ a b r u ↦ ?_, fun h ↦ ⟨{ natTrans := (zFrmUnit C).app L.presheaf,
                                                map_sigma := h }, rfl⟩⟩
  have hcomm := ψ.map_sigma r u
  rw [forgetInternalFrm_map] at hψ
  rwa [hψ] at hcomm

/-- The unit `(zFrmUnit C).app L.presheaf` lifts to an `InternalFrm C` morphism if and only if
$Lf(\Sigma_r u) = \bigvee_{g \gg r = f} Lg(u)$ holds for all `r : a ⟶ b`, `f : c ⟶ b`, and
`u ∈ L(a)`. -/
theorem exists_internalFrmHom_zFrmUnit_iff_map_sigma_eq_iSup (L : InternalFrm C) :
    (∃ ψ : L ⟶ (zFrmFunctor C).obj L.presheaf,
      (forgetInternalFrm C).map ψ = (zFrmUnit C).app L.presheaf) ↔
      ∀ ⦃a b c : C⦄ (r : a ⟶ b) (f : c ⟶ b) (u : L.presheaf.obj (op a)),
        (L.presheaf.map f.op).hom (L.sigma r u) =
          ⨆ (g : c ⟶ a) (_ : g ≫ r = f), (L.presheaf.map g.op).hom u := by
  rw [exists_internalFrmHom_zFrmUnit_iff_comm_sigma]
  refine ⟨fun h a b c r f u ↦
      (zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup L r).mp (fun x ↦ h r x) f u,
    fun h a b r ↦
      (zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup L r).mpr (fun _ f u ↦ h r f u)⟩

/-- Along any isomorphism `f : b ⟶ a` in `C`, the left adjoint `M.sigma f` of an internal frame
`M : InternalFrm C` is equal to restriction along `inv f`. -/
theorem InternalFrm.sigma_eq_map_inv (M : InternalFrm C) {b a : C} (f : b ⟶ a) [IsIso f]
    (u : M.presheaf.obj (op b)) :
    M.sigma f u = (M.presheaf.map (CategoryTheory.inv f).op).hom u := by
  have hgc_inv : GaloisConnection
      (M.presheaf.map (CategoryTheory.inv f).op).hom (M.presheaf.map f.op).hom := fun x y ↦ by
    have h₁ : (M.presheaf.map f.op).hom ((M.presheaf.map (CategoryTheory.inv f).op).hom x) = x := by
      rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← M.presheaf.map_comp, ← op_comp,
        IsIso.hom_inv_id, op_id, M.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
    have h₂ : (M.presheaf.map (CategoryTheory.inv f).op).hom ((M.presheaf.map f.op).hom y) = y := by
      rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← M.presheaf.map_comp, ← op_comp,
        IsIso.inv_hom_id, op_id, M.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
    exact ⟨fun h ↦ h₁.symm.trans_le (OrderHomClass.mono (M.presheaf.map f.op).hom h),
      fun h ↦ (OrderHomClass.mono (M.presheaf.map (CategoryTheory.inv f).op).hom h).trans_eq h₂⟩
  exact (M.gc f).l_unique hgc_inv fun _ ↦ rfl

/-- The forgetful functor `forgetInternalFrm C` reflects isomorphisms over every small category
`C`. -/
theorem isIso_of_isIso_forgetInternalFrm {M N : InternalFrm C} (α : M ⟶ N)
    [IsIso ((forgetInternalFrm C).map α)] : IsIso α := by
  let βNat : (forgetInternalFrm C).obj N ⟶ (forgetInternalFrm C).obj M :=
    CategoryTheory.inv ((forgetInternalFrm C).map α)
  have hαβ : (forgetInternalFrm C).map α ≫ βNat = 𝟙 ((forgetInternalFrm C).obj M) :=
    IsIso.hom_inv_id ((forgetInternalFrm C).map α)
  have hβα : βNat ≫ (forgetInternalFrm C).map α = 𝟙 ((forgetInternalFrm C).obj N) :=
    IsIso.inv_hom_id ((forgetInternalFrm C).map α)
  let βNat' : N.presheaf ⟶ M.presheaf := βNat
  have hαβ' : α.natTrans ≫ βNat' = 𝟙 M.presheaf := hαβ
  have hβα' : βNat' ≫ α.natTrans = 𝟙 N.presheaf := hβα
  let β : N ⟶ M :=
    { natTrans := βNat'
      map_sigma := fun {b a} f v ↦ by
        have h₁ := ConcreteCategory.congr_hom (C := Frm.{u}) (NatTrans.congr_app hβα' (op b)) v
        have h₂ := ConcreteCategory.congr_hom (C := Frm.{u}) (NatTrans.congr_app hαβ' (op a))
          (M.sigma f ((βNat'.app (op b)).hom v))
        simp only [NatTrans.comp_app, NatTrans.id_app, Frm.hom_comp, FrameHom.comp_apply,
          Frm.hom_id, FrameHom.id_apply] at h₁ h₂
        calc (βNat'.app (op a)).hom (N.sigma f v)
            = (βNat'.app (op a)).hom
                (N.sigma f ((α.natTrans.app (op b)).hom ((βNat'.app (op b)).hom v))) := by rw [h₁]
          _ = (βNat'.app (op a)).hom
                ((α.natTrans.app (op a)).hom (M.sigma f ((βNat'.app (op b)).hom v))) := by
              rw [← α.map_sigma]
          _ = M.sigma f ((βNat'.app (op b)).hom v) := h₂ }
  exact ⟨⟨β, InternalFrm.Hom.ext hαβ', InternalFrm.Hom.ext hβα'⟩⟩

/-- If the unit `(zFrmUnit C).app L.presheaf` commutes with `sigma` for every internal frame
`L : InternalFrm C` (in particular for the constant Boolean internal frame), then every morphism in
`C` is an isomorphism. -/
theorem all_isIso_of_zFrmUnit_comm_sigma
    (hcomm : ∀ (L : InternalFrm C) ⦃a b : C⦄ (r : a ⟶ b) (u : L.presheaf.obj (op a)),
      (((zFrmUnit C).app L.presheaf).app (op b)).hom (L.sigma r u) =
        (zInternalFrmObj L.presheaf).sigma r
          ((((zFrmUnit C).app L.presheaf).app (op a)).hom u)) :
    ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f := by
  have hfac : ∀ {x y z : C} (r : x ⟶ y) (f : z ⟶ y), ∃ g : z ⟶ x, g ≫ r = f := by
    intro x y z r f
    classical
    by_contra hne
    let twoFrm : InternalFrm C := constFrmInternal C (Frm.of (ULift.{u} Bool))
    have heq := (zFrmUnit_comm_sigma_iff_map_sigma_eq_iSup twoFrm r).mp
      (fun u ↦ hcomm twoFrm r u) f (⊤ : ULift.{u} Bool)
    change (⊤ : ULift.{u} Bool) =
      ⨆ (g : z ⟶ x) (_ : g ≫ r = f), (⊤ : ULift.{u} Bool) at heq
    have hrhs : (⨆ (g : z ⟶ x) (_ : g ≫ r = f), (⊤ : ULift.{u} Bool)) = ⊥ :=
      le_bot_iff.mp (iSup₂_le fun g hg ↦ False.elim (hne ⟨g, hg⟩))
    rw [hrhs] at heq
    exact absurd (congrArg ULift.down heq : true = false) (by decide)
  intro a b r
  obtain ⟨s, hsr⟩ := hfac r (𝟙 b)
  obtain ⟨t, hts⟩ := hfac s (𝟙 a)
  have htr : t = r := by
    calc t = t ≫ 𝟙 b := (Category.comp_id t).symm
      _ = t ≫ (s ≫ r) := by rw [hsr]
      _ = (t ≫ s) ≫ r := (Category.assoc t s r).symm
      _ = 𝟙 a ≫ r := by rw [hts]
      _ = r := Category.id_comp r
  rw [htr] at hts
  exact ⟨⟨s, hts, hsr⟩⟩

/-- When every morphism in `C` is an isomorphism, the forgetful functor `forgetInternalFrm C` is an
equivalence of categories. -/
theorem isEquivalence_forgetInternalFrm_of_all_isIso
    (hIso : ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f) :
    (forgetInternalFrm C).IsEquivalence where
  faithful := inferInstance
  full :=
    { map_surjective := fun {M N} φ ↦
        let φ' : M.presheaf ⟶ N.presheaf := φ
        ⟨{ natTrans := φ'
           map_sigma := fun {b a} f u ↦ by
             have _ : IsIso f := hIso f
             have hnat := ConcreteCategory.congr_hom (C := Frm.{u})
               (φ'.naturality (CategoryTheory.inv f).op) u
             simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat
             rw [M.sigma_eq_map_inv f u, N.sigma_eq_map_inv f ((φ'.app (op b)).hom u), hnat] },
          rfl⟩ }
  essSurj :=
    { mem_essImage := fun L ↦ by
        let instG : Groupoid.{u} C := Groupoid.ofIsIso fun f ↦ hIso f
        let M : InternalFrm C := @groupoidInternalFrm C instG L
        exact ⟨M, ⟨Iso.refl L⟩⟩ }

end GroupoidCharacterization

/-- Bridge between `CategoryTheory.IsGroupoid C` and `∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f`. -/
theorem isGroupoid_iff_all_isIso (C : Type u) [SmallCategory C] :
    IsGroupoid C ↔ ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f :=
  ⟨fun h _ _ f ↦ h.all_isIso f, fun h ↦ ⟨fun f ↦ h f⟩⟩

/-- Bridge between `Nonempty { G : Groupoid.{u} C // G.toCategory = ‹SmallCategory C› }` (existence
of a groupoid structure extending the given category structure on `C`) and
`∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f`. -/
theorem nonempty_groupoidExt_iff_all_isIso (C : Type u) [instC : SmallCategory C] :
    Nonempty { G : Groupoid.{u} C // G.toCategory = instC } ↔
      ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f := by
  refine ⟨fun ⟨⟨G, hG⟩⟩ a b f ↦ ?_, fun h ↦ ⟨⟨Groupoid.ofIsIso fun f ↦ h f, rfl⟩⟩⟩
  subst hG
  exact @IsIso.of_groupoid C G a b f

/-- Five-way characterization of groupoids among small categories `C` with weak pullbacks:
1. Every morphism in `C` is an isomorphism (`IsGroupoid C`).
2. For every internal frame `L : InternalFrm C`, the unit `η_L` commutes with `sigma` (equivalently
   defines a morphism in `InternalFrm C`).
3. For every presheaf of frames `L : Cᵒᵖ ⥤ Frm.{u}`, the unit `(zFrmUnit C).app L` is an
   isomorphism.
4. The forgetful functor `forgetInternalFrm C` is full and faithful.
5. The forgetful functor `forgetInternalFrm C` is an equivalence of categories. -/
theorem groupoid_tfae (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    List.TFAE
      [∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso f,
       ∀ (L : InternalFrm C) ⦃a b : C⦄ (r : a ⟶ b) (u : L.presheaf.obj (op a)),
         (((zFrmUnit C).app L.presheaf).app (op b)).hom (L.sigma r u) =
           (zInternalFrmObj L.presheaf).sigma r
             ((((zFrmUnit C).app L.presheaf).app (op a)).hom u),
       ∀ L : Cᵒᵖ ⥤ Frm.{u}, IsIso ((zFrmUnit C).app L),
       (forgetInternalFrm C).Full ∧ (forgetInternalFrm C).Faithful,
       (forgetInternalFrm C).IsEquivalence] := by
  tfae_have 1 → 5 := isEquivalence_forgetInternalFrm_of_all_isIso
  tfae_have 5 → 4 := fun hEqv ↦ ⟨hEqv.full, hEqv.faithful⟩
  tfae_have 5 → 3 := fun hEqv L ↦ by
    have _ : (forgetInternalFrm C).IsEquivalence := hEqv
    have _ : IsIso (zFrmAdjunction C).unit := inferInstance
    change IsIso ((zFrmAdjunction C).unit.app L)
    infer_instance
  tfae_have 4 → 2 := fun ⟨hFull, _⟩ L a b r u ↦ by
    have _ : (forgetInternalFrm C).Full := hFull
    obtain ⟨ψ, hψ⟩ := (forgetInternalFrm C).map_surjective ((zFrmUnit C).app L.presheaf)
    exact (exists_internalFrmHom_zFrmUnit_iff_comm_sigma L).mp ⟨ψ, hψ⟩ r u
  tfae_have 3 → 2 := fun hUnitIso L a b r u ↦ by
    let UL : Cᵒᵖ ⥤ Frm.{u} := (forgetInternalFrm C).obj L
    let ZUL : InternalFrm C := (forgetInternalFrm C ⋙ zFrmFunctor C).obj L
    let UZUL : Cᵒᵖ ⥤ Frm.{u} := (forgetInternalFrm C).obj ZUL
    let εL : ZUL ⟶ L := (zFrmCounit C).app L
    let η : UL ⟶ UZUL := (zFrmUnit C).app UL
    let uε : UZUL ⟶ UL := (forgetInternalFrm C).map εL
    have _ : IsIso ((zFrmUnit C).app UL) := hUnitIso UL
    have htri : η ≫ uε = 𝟙 UL := (zFrmAdjunction C).right_triangle_components L
    have heq_inv : (forgetInternalFrm C).map εL = CategoryTheory.inv ((zFrmUnit C).app UL) :=
      IsIso.eq_inv_of_hom_inv_id htri
    have _ : IsIso ((forgetInternalFrm C).map εL) := by rw [heq_inv]; infer_instance
    have _ : IsIso εL := isIso_of_isIso_forgetInternalFrm εL
    let ψ : L ⟶ ZUL := CategoryTheory.inv εL
    let uψ : UL ⟶ UZUL := (forgetInternalFrm C).map ψ
    have hcomp : uε ≫ uψ = 𝟙 UZUL := by
      change (forgetInternalFrm C).map εL ≫ (forgetInternalFrm C).map ψ = 𝟙 UZUL
      rw [← (forgetInternalFrm C).map_comp, IsIso.hom_inv_id, (forgetInternalFrm C).map_id]
    have hψ : uψ = η := by
      calc uψ = 𝟙 UL ≫ uψ := (Category.id_comp uψ).symm
        _ = (η ≫ uε) ≫ uψ := by rw [htri]
        _ = η ≫ (uε ≫ uψ) := Category.assoc η uε uψ
        _ = η ≫ 𝟙 UZUL := by rw [hcomp]
        _ = η := Category.comp_id η
    exact (exists_internalFrmHom_zFrmUnit_iff_comm_sigma L).mp ⟨ψ, hψ⟩ r u
  tfae_have 2 → 1 := all_isIso_of_zFrmUnit_comm_sigma
  tfae_finish

/-- Companion equivalence `IsGroupoid C ↔ (forgetInternalFrm C).IsEquivalence` for any small
category `C` with weak pullbacks. -/
theorem isGroupoid_iff_isEquivalence_forgetInternalFrm (C : Type u) [SmallCategory C]
    [HasWeakPullbacks C] :
    IsGroupoid C ↔ (forgetInternalFrm C).IsEquivalence :=
  (isGroupoid_iff_all_isIso C).trans ((groupoid_tfae C).out 1 5)

/-! ### Part 4: Non-vacuity and sharpness witnesses on `(ℤ, +)` and `(ℕ, +)` -/

/-- The additive group $(\mathbb{Z}, +)$ viewed as a `Type u` single-object small category via
`AsSmall.{u} (SingleObj (Multiplicative ℤ))`. -/
abbrev IntSingleObj : Type u := AsSmall.{u} (SingleObj (Multiplicative ℤ))

/-- `IntSingleObj.{u}` is a groupoid (`IsGroupoid IntSingleObj.{u}`). -/
theorem isGroupoid_intSingleObj : IsGroupoid IntSingleObj.{u} where
  all_isIso f :=
    ⟨⟨⟨Groupoid.inv f.down⟩,
      ULift.ext (Groupoid.comp_inv f.down),
      ULift.ext (Groupoid.inv_comp f.down)⟩⟩

/-- Explicit `HasWeakPullbacks` structure on `IntSingleObj.{u}` induced by its groupoid
structure. -/
theorem intSingleObjHasWeakPullbacks : HasWeakPullbacks IntSingleObj.{u} :=
  let instG : Groupoid.{u} IntSingleObj.{u} :=
    Groupoid.ofIsIso fun f ↦ isGroupoid_intSingleObj.all_isIso f
  @hasWeakPullbacks_of_groupoid IntSingleObj.{u} instG

/-- Positive instantiation of `groupoid_tfae` on `IntSingleObj.{u}` ($(\mathbb{Z}, +)$): the
forgetful functor `forgetInternalFrm IntSingleObj.{u}` is an equivalence of categories. -/
theorem isEquivalence_forgetInternalFrm_intSingleObj :
    (forgetInternalFrm IntSingleObj.{u}).IsEquivalence := by
  let _ : HasWeakPullbacks IntSingleObj.{u} := intSingleObjHasWeakPullbacks.{u}
  exact (isGroupoid_iff_isEquivalence_forgetInternalFrm IntSingleObj.{u}).mp
    isGroupoid_intSingleObj

/-- `NatSingleObj.{u}` ($(\mathbb{N}, +)$) is not a groupoid: the generator `1 : ℕ` is not an
isomorphism. -/
theorem not_isGroupoid_natSingleObj : ¬ IsGroupoid NatSingleObj.{u} := by
  intro hG
  let e1 : natSingleObjStar.{u} ⟶ natSingleObjStar.{u} := natSingleObjHom 1
  have _ : IsIso e1 := hG.all_isIso e1
  have hinv := congrArg natSingleObjToNat (IsIso.hom_inv_id e1)
  simp only [natSingleObjToNat_comp, natSingleObjToNat_id, e1, natSingleObjToNat_hom] at hinv
  omega

/-- Negative instantiation of `groupoid_tfae` on `NatSingleObj.{u}` ($(\mathbb{N}, +)$): the
forgetful functor `forgetInternalFrm NatSingleObj.{u}` is not an equivalence of categories. -/
theorem not_isEquivalence_forgetInternalFrm_natSingleObj :
    ¬ (forgetInternalFrm NatSingleObj.{u}).IsEquivalence := by
  let _ : HasWeakPullbacks NatSingleObj.{u} := natSingleObjHasWeakPullbacks.{u}
  rw [← isGroupoid_iff_isEquivalence_forgetInternalFrm NatSingleObj.{u}]
  exact not_isGroupoid_natSingleObj

/-- Negative instantiation of `groupoid_tfae` on `NatSingleObj.{u}` ($(\mathbb{N}, +)$): the
forgetful functor `forgetInternalFrm NatSingleObj.{u}` is not full. -/
theorem not_full_forgetInternalFrm_natSingleObj :
    ¬ (forgetInternalFrm NatSingleObj.{u}).Full := by
  let _ : HasWeakPullbacks NatSingleObj.{u} := natSingleObjHasWeakPullbacks.{u}
  intro hFull
  have hff : (forgetInternalFrm NatSingleObj.{u}).Full ∧
      (forgetInternalFrm NatSingleObj.{u}).Faithful := ⟨hFull, inferInstance⟩
  have hall := ((groupoid_tfae NatSingleObj.{u}).out 4 1).mp hff
  exact not_isGroupoid_natSingleObj ((isGroupoid_iff_all_isIso NatSingleObj.{u}).mpr hall)

end Papers.arxiv_2606_21273
