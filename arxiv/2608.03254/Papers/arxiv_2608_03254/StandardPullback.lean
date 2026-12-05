module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.QuotientTower
public import PaperLib.Algebra.Group.RingUnits.Pullback

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Normal-Subgroup Pullback and `G₃` Specialization for Verbeken's Construction

This module formalizes Section 4.1 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`), providing
finite enumerations on the normal subgroups `M, N ◁ G_r`, `N ◁ G₃`, and `M ◁ G₅`, reusable
pullback-congruence and center-membership helpers, the normal-subgroup pullback isomorphism
`\label{lem:standardpullback}`, and its specialization to `N ◁ G₃` yielding
`ℤ[G₃] ≃+* ℤ[H] ×_{𝔽₃[H]} Λ₃`. Formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.03254».instFintypeMSubgroup`,
  `Papers.«arxiv-2608.03254».instFintypeNSubgroup`,
  `Papers.«arxiv-2608.03254».instFintypeG3NSubgroup`,
  `Papers.«arxiv-2608.03254».instFintypeG5MSubgroup`.
- `Papers.«arxiv-2608.03254».pullbackCongrEquiv`,
  `Papers.«arxiv-2608.03254».pullbackFst_pullbackCongrEquiv`,
  `Papers.«arxiv-2608.03254».pullbackSnd_pullbackCongrEquiv`,
  `Papers.«arxiv-2608.03254».natCast_mem_center`,
  `Papers.«arxiv-2608.03254».sub_mem_center`,
  `Papers.«arxiv-2608.03254».mapDomainRingHom_surjective_of_surjective`.
- `Papers.«arxiv-2608.03254».standardPullbackEquiv`,
  `Papers.«arxiv-2608.03254».Lambda3Ring`, `Papers.«arxiv-2608.03254».Lambda5Ring`,
  `Papers.«arxiv-2608.03254».hToHMod3`, `Papers.«arxiv-2608.03254».lambda3ToHMod3`,
  `Papers.«arxiv-2608.03254».g3StandardPullbackEquiv`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\label{lem:standardpullback}`: `standardPullbackEquiv`, `Lambda3Ring`, `Lambda5Ring`,
  `hToHMod3`, `lambda3ToHMod3`, `g3StandardPullbackEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

/-- Finite enumeration on `mSubgroup r`. -/
instance instFintypeMSubgroup (r : ℕ) : Fintype (mSubgroup r) :=
  Fintype.ofEquiv MGroup
    { toFun := fun m ↦ ⟨SemidirectProduct.inl (m, 1, 1), by simp⟩
      invFun := fun x ↦ x.1.left.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨h1, h2, h3⟩ := (mem_mSubgroup_iff r x.1).mp x.2
        ext <;> simp [h1, h2, h3] }

/-- Finite enumeration on `nSubgroup r`. -/
instance instFintypeNSubgroup (r : ℕ) : Fintype (nSubgroup r) :=
  Fintype.ofEquiv NGroup
    { toFun := fun n ↦ ⟨SemidirectProduct.inl (1, n, 1), by simp⟩
      invFun := fun x ↦ x.1.left.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨h1, h2, h3⟩ := (mem_nSubgroup_iff r x.1).mp x.2
        ext <;> simp [h1, h2, h3] }

/-- Finite enumeration on `g3NSubgroup r`. -/
instance instFintypeG3NSubgroup (r : ℕ) : Fintype (g3NSubgroup r) :=
  Fintype.ofEquiv NGroup
    { toFun := fun n ↦ ⟨SemidirectProduct.inl (n, 1), by simp⟩
      invFun := fun x ↦ x.1.left.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨h1, h2⟩ := (mem_g3NSubgroup_iff r x.1).mp x.2
        ext <;> simp [h1, h2] }

/-- Finite enumeration on `g5MSubgroup r`. -/
instance instFintypeG5MSubgroup (r : ℕ) : Fintype (g5MSubgroup r) :=
  Fintype.ofEquiv MGroup
    { toFun := fun m ↦ ⟨SemidirectProduct.inl (m, 1), by simp⟩
      invFun := fun x ↦ x.1.left.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨h1, h2⟩ := (mem_g5MSubgroup_iff r x.1).mp x.2
        ext <;> simp [h1, h2] }

/-- Transport a ring pullback `f.pullback g` along compatible ring isomorphisms. -/
noncomputable def pullbackCongrEquiv
    {R₁ R₂ T R₁' R₂' T' : Type*} [Ring R₁] [Ring R₂] [Semiring T]
    [Ring R₁'] [Ring R₂'] [Semiring T']
    (f : R₁ →+* T) (g : R₂ →+* T) (f' : R₁' →+* T') (g' : R₂' →+* T')
    (e₁ : R₁ ≃+* R₁') (e₂ : R₂ ≃+* R₂') (eT : T ≃+* T')
    (hf : ∀ x, eT (f x) = f' (e₁ x)) (hg : ∀ y, eT (g y) = g' (e₂ y)) :
    f.pullback g ≃+* f'.pullback g' :=
  RingEquiv.ofRingHom
    (f'.pullbackLift g' (e₁.toRingHom.comp (f.pullbackFst g))
      (e₂.toRingHom.comp (f.pullbackSnd g))
      (RingHom.ext fun p ↦ by
        have hp : f (f.pullbackFst g p) = g (f.pullbackSnd g p) := p.2
        change f' (e₁ (f.pullbackFst g p)) = g' (e₂ (f.pullbackSnd g p))
        rw [← hf, ← hg, hp]))
    (f.pullbackLift g (e₁.symm.toRingHom.comp (f'.pullbackFst g'))
      (e₂.symm.toRingHom.comp (f'.pullbackSnd g'))
      (RingHom.ext fun p ↦ eT.injective (by
        have hp : f' (f'.pullbackFst g' p) = g' (f'.pullbackSnd g' p) := p.2
        change eT (f (e₁.symm (f'.pullbackFst g' p))) =
          eT (g (e₂.symm (f'.pullbackSnd g' p)))
        rw [hf, hg, e₁.apply_symm_apply, e₂.apply_symm_apply, hp])))
    (RingHom.ext fun p ↦ RingHom.pullback_ext
      ((RingHom.pullbackFst_pullbackLift _ _ _ _ _ _).trans
        ((congrArg e₁ (RingHom.pullbackFst_pullbackLift _ _ _ _ _ p)).trans
          (e₁.apply_symm_apply _)))
      ((RingHom.pullbackSnd_pullbackLift _ _ _ _ _ _).trans
        ((congrArg e₂ (RingHom.pullbackSnd_pullbackLift _ _ _ _ _ p)).trans
          (e₂.apply_symm_apply _))))
    (RingHom.ext fun p ↦ RingHom.pullback_ext
      ((RingHom.pullbackFst_pullbackLift _ _ _ _ _ _).trans
        ((congrArg e₁.symm (RingHom.pullbackFst_pullbackLift _ _ _ _ _ p)).trans
          (e₁.symm_apply_apply _)))
      ((RingHom.pullbackSnd_pullbackLift _ _ _ _ _ _).trans
        ((congrArg e₂.symm (RingHom.pullbackSnd_pullbackLift _ _ _ _ _ p)).trans
          (e₂.symm_apply_apply _))))

@[simp, grind =] theorem pullbackFst_pullbackCongrEquiv
    {R₁ R₂ T R₁' R₂' T' : Type*} [Ring R₁] [Ring R₂] [Semiring T]
    [Ring R₁'] [Ring R₂'] [Semiring T']
    (f : R₁ →+* T) (g : R₂ →+* T) (f' : R₁' →+* T') (g' : R₂' →+* T')
    (e₁ : R₁ ≃+* R₁') (e₂ : R₂ ≃+* R₂') (eT : T ≃+* T')
    (hf : ∀ x, eT (f x) = f' (e₁ x)) (hg : ∀ y, eT (g y) = g' (e₂ y))
    (p : f.pullback g) :
    f'.pullbackFst g' (pullbackCongrEquiv f g f' g' e₁ e₂ eT hf hg p) =
      e₁ (f.pullbackFst g p) :=
  RingHom.pullbackFst_pullbackLift _ _ _ _ _ p

@[simp, grind =] theorem pullbackSnd_pullbackCongrEquiv
    {R₁ R₂ T R₁' R₂' T' : Type*} [Ring R₁] [Ring R₂] [Semiring T]
    [Ring R₁'] [Ring R₂'] [Semiring T']
    (f : R₁ →+* T) (g : R₂ →+* T) (f' : R₁' →+* T') (g' : R₂' →+* T')
    (e₁ : R₁ ≃+* R₁') (e₂ : R₂ ≃+* R₂') (eT : T ≃+* T')
    (hf : ∀ x, eT (f x) = f' (e₁ x)) (hg : ∀ y, eT (g y) = g' (e₂ y))
    (p : f.pullback g) :
    f'.pullbackSnd g' (pullbackCongrEquiv f g f' g' e₁ e₂ eT hf hg p) =
      e₂ (f.pullbackSnd g p) :=
  RingHom.pullbackSnd_pullbackLift _ _ _ _ _ p

/-- Every natural-number cast `(n : R)` belongs to `Set.center R`. -/
theorem natCast_mem_center (R : Type*) [Ring R] (n : ℕ) : (n : R) ∈ Set.center R :=
  _root_.Semigroup.mem_center_iff.mpr fun r ↦ (Nat.commute_cast r n).eq

/-- Difference of two central elements in a ring lies in `Set.center R`. -/
theorem sub_mem_center {R : Type*} [Ring R] {a b : R}
    (ha : a ∈ Set.center R) (hb : b ∈ Set.center R) : a - b ∈ Set.center R :=
  _root_.Semigroup.mem_center_iff.mpr fun r ↦ by
    rw [mul_sub, sub_mul, _root_.Semigroup.mem_center_iff.mp ha r,
      _root_.Semigroup.mem_center_iff.mp hb r]

/-- Surjectivity of `φ : G₁ →* G₂` lifts to `MonoidAlgebra.mapDomainRingHom ℤ φ`. -/
theorem mapDomainRingHom_surjective_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hφ : Function.Surjective φ) :
    Function.Surjective (MonoidAlgebra.mapDomainRingHom ℤ φ) := by
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ha hb => obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a + b, map_add ..⟩
  | single g c =>
    obtain ⟨x, rfl⟩ := hφ g
    exact ⟨MonoidAlgebra.single x c, by
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]⟩

/-! ### 1. Normal-Subgroup Pullback (`\label{lem:standardpullback}`) & `G₃` Specialization -/

/-- Normal-subgroup pullback isomorphism (`\label{lem:standardpullback}`): for any group `X` and
finite normal subgroup `Y ◁ X`, `ℤ[X] ≃+* ℤ[X ⧸ Y] ×_{(ℤ/|Y|ℤ)[X ⧸ Y]} (ℤ[X] ⧸ (Ŷ))`. -/
noncomputable def standardPullbackEquiv {X : Type*} [Group X] (Y : Subgroup X)
    [Y.Normal] [Fintype Y] :
    MonoidAlgebra ℤ X ≃+*
      (MonoidAlgebra.quotientModCardRingHom Y).pullback
        (MonoidAlgebra.normQuotientToModCardRingHom Y) :=
  MonoidAlgebra.normalSubgroupPullbackEquiv Y

theorem standardPullbackEquiv_def {X : Type*} [Group X] (Y : Subgroup X)
    [Y.Normal] [Fintype Y] :
    standardPullbackEquiv Y = MonoidAlgebra.normalSubgroupPullbackEquiv Y := by rfl

@[simp, grind =] theorem pullbackFst_standardPullbackEquiv {X : Type*} [Group X]
    (Y : Subgroup X) [Y.Normal] [Fintype Y] (a : MonoidAlgebra ℤ X) :
    (MonoidAlgebra.quotientModCardRingHom Y).pullbackFst
        (MonoidAlgebra.normQuotientToModCardRingHom Y) (standardPullbackEquiv Y a) =
      MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' Y) a := by
  rw [standardPullbackEquiv_def, MonoidAlgebra.pullbackFst_normalSubgroupPullbackEquiv]

@[simp, grind =] theorem pullbackSnd_standardPullbackEquiv {X : Type*} [Group X]
    (Y : Subgroup X) [Y.Normal] [Fintype Y] (a : MonoidAlgebra ℤ X) :
    (MonoidAlgebra.quotientModCardRingHom Y).pullbackSnd
        (MonoidAlgebra.normQuotientToModCardRingHom Y) (standardPullbackEquiv Y a) =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ Y}) a := by
  rw [standardPullbackEquiv_def, MonoidAlgebra.pullbackSnd_normalSubgroupPullbackEquiv]

/-- Quotient ring `Λ₃ = ℤ[G₃] ⧸ (N̂)`. -/
abbrev Lambda3Ring (r : ℕ) : Type :=
  MonoidAlgebra ℤ (G3Group r) ⧸ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)}

/-- Quotient ring `Λ₅ = ℤ[G₅] ⧸ (M̂)`. -/
abbrev Lambda5Ring (r : ℕ) : Type :=
  MonoidAlgebra ℤ (G5Group r) ⧸ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g5MSubgroup r)}

/-- Coefficient reduction modulo `3` on `ℤ[H]`, `hToHMod3 r : ℤ[H] →+* 𝔽₃[H]`. -/
noncomputable def hToHMod3 (r : ℕ) :
    MonoidAlgebra ℤ (HGroup r) →+* MonoidAlgebra (ZMod 3) (HGroup r) :=
  MonoidAlgebra.mapRingHom (HGroup r) (Int.castRingHom (ZMod 3))

theorem hToHMod3_def (r : ℕ) :
    hToHMod3 r = MonoidAlgebra.mapRingHom (HGroup r) (Int.castRingHom (ZMod 3)) := by rfl

@[simp, grind =] theorem hToHMod3_single (r : ℕ) (h : HGroup r) (n : ℤ) :
    hToHMod3 r (MonoidAlgebra.single h n) = MonoidAlgebra.single h (n : ZMod 3) := by
  simp [hToHMod3_def]

@[simp, grind =] theorem coeff_hToHMod3 (r : ℕ) (z : MonoidAlgebra ℤ (HGroup r))
    (h : HGroup r) : (hToHMod3 r z).coeff h = (z.coeff h : ZMod 3) := by
  rw [hToHMod3_def, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom]

private lemma mapDomainRingHom_g3Quotient_comp (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    MonoidAlgebra.mapDomainRingEquiv ℤ (g3QuotientNSubgroupEquivH r)
        (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (g3NSubgroup r)) a) =
      MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c =>
    simp [MonoidAlgebra.mapDomainRingHom_apply, g3QuotientNSubgroupEquivH_mk]

private lemma mapDomainRingHom_g3ToHHom_subgroupNorm (r : ℕ) :
    MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r)
        (MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)) =
      (3 : MonoidAlgebra ℤ (HGroup r)) := by
  rw [← mapDomainRingHom_g3Quotient_comp,
    MonoidAlgebra.mapDomainRingHom_quotient_subgroupNorm, natCard_g3NSubgroup r, map_natCast]
  rfl

private lemma three_eq_zero_mod3 (r : ℕ) : (3 : MonoidAlgebra (ZMod 3) (HGroup r)) = 0 := by
  rw [show (3 : MonoidAlgebra (ZMod 3) (HGroup r)) = 1 + 1 + 1 by norm_num,
    MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add,
    show (1 : ZMod 3) + 1 + 1 = 0 by decide, MonoidAlgebra.single_zero]

/-- Canonical ring homomorphism `Λ₃ →+* 𝔽₃[H]` induced by `G₃ →* H` and reduction mod `3`. -/
noncomputable def lambda3ToHMod3 (r : ℕ) :
    Lambda3Ring r →+* MonoidAlgebra (ZMod 3) (HGroup r) :=
  Ideal.Quotient.lift (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
    ((hToHMod3 r).comp (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r))) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, map_mul, mapDomainRingHom_g3ToHHom_subgroupNorm, map_mul,
        map_ofNat, three_eq_zero_mod3, mul_zero]

theorem lambda3ToHMod3_def (r : ℕ) :
    lambda3ToHMod3 r =
      Ideal.Quotient.lift (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
        ((hToHMod3 r).comp (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r))) (fun a ha ↦ by
          obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
          rw [RingHom.comp_apply, map_mul, mapDomainRingHom_g3ToHHom_subgroupNorm, map_mul,
            map_ofNat, three_eq_zero_mod3, mul_zero]) := by rfl

@[simp, grind =] theorem lambda3ToHMod3_mk (r : ℕ) (a : MonoidAlgebra ℤ (G3Group r)) :
    lambda3ToHMod3 r
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)}) a) =
      hToHMod3 r (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r) a) := by rfl

private noncomputable def zmodEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+* ZMod n :=
  h ▸ RingEquiv.refl (ZMod n)

/-- Specialization of `standardPullbackEquiv` to `N ◁ G₃`:
`ℤ[G₃] ≃+* ℤ[H] ×_{𝔽₃[H]} Λ₃`. -/
noncomputable def g3StandardPullbackEquiv (r : ℕ) :
    MonoidAlgebra ℤ (G3Group r) ≃+* (hToHMod3 r).pullback (lambda3ToHMod3 r) :=
  let e₁ : MonoidAlgebra ℤ (G3Group r ⧸ g3NSubgroup r) ≃+* MonoidAlgebra ℤ (HGroup r) :=
    MonoidAlgebra.mapDomainRingEquiv ℤ (g3QuotientNSubgroupEquivH r)
  let eBase :
      MonoidAlgebra (ZMod (Nat.card (g3NSubgroup r))) (G3Group r ⧸ g3NSubgroup r) ≃+*
        MonoidAlgebra (ZMod 3) (HGroup r) :=
    (MonoidAlgebra.mapRingEquiv (G3Group r ⧸ g3NSubgroup r)
        (zmodEquivOfEq (natCard_g3NSubgroup r))).trans
      (MonoidAlgebra.mapDomainRingEquiv (ZMod 3) (g3QuotientNSubgroupEquivH r))
  (standardPullbackEquiv (g3NSubgroup r)).trans
    (pullbackCongrEquiv
      (MonoidAlgebra.quotientModCardRingHom (g3NSubgroup r))
      (MonoidAlgebra.normQuotientToModCardRingHom (g3NSubgroup r))
      (hToHMod3 r) (lambda3ToHMod3 r) e₁ (RingEquiv.refl (Lambda3Ring r)) eBase
      (fun u ↦ by
        induction u using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | single q n =>
          simp [eBase, e₁, MonoidAlgebra.quotientModCardRingHom_single, hToHMod3_single])
      (fun v ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [MonoidAlgebra.normQuotientToModCardRingHom_mk, RingEquiv.refl_apply,
          lambda3ToHMod3_mk, ← mapDomainRingHom_g3Quotient_comp]
        generalize MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (g3NSubgroup r)) a = u
        induction u using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | single q n =>
          simp [eBase, MonoidAlgebra.quotientModCardRingHom_single, hToHMod3_single]))

@[simp, grind =] theorem pullbackFst_g3StandardPullbackEquiv (r : ℕ)
    (a : MonoidAlgebra ℤ (G3Group r)) :
    (hToHMod3 r).pullbackFst (lambda3ToHMod3 r) (g3StandardPullbackEquiv r a) =
      MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r) a := by
  rw [g3StandardPullbackEquiv, RingEquiv.trans_apply, pullbackFst_pullbackCongrEquiv,
    pullbackFst_standardPullbackEquiv, mapDomainRingHom_g3Quotient_comp]

@[simp, grind =] theorem pullbackSnd_g3StandardPullbackEquiv (r : ℕ)
    (a : MonoidAlgebra ℤ (G3Group r)) :
    (hToHMod3 r).pullbackSnd (lambda3ToHMod3 r) (g3StandardPullbackEquiv r a) =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)}) a := by
  rw [g3StandardPullbackEquiv, RingEquiv.trans_apply, pullbackSnd_pullbackCongrEquiv,
    pullbackSnd_standardPullbackEquiv, RingEquiv.refl_apply]

end Papers.arxiv_2608_03254
