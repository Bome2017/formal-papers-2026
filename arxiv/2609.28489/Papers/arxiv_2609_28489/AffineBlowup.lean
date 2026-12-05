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

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.MultigradedProj
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid
public import PaperLib.RingTheory.ReesAlgebra.Multigraded
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2609_28489.Centres
public import Papers.arxiv_2609_28489.Dilatation

import Mathlib.Tactic.Ring

/-!
# Presentations, Dilatations as Potions, and the Affine Blowup `BlMu`

Formalization of presentations (`Mu`, §3.5 `def:pres`), the dilatation-potion isomorphism (`cloMu`,
`muMorIso`, §3.6 `prop:dil-is-potion`), the affine blowup `BlMu` (§3.6 `def:blm`), and the Cartier
property (`isCars_pullback_blMu`, §4.1 `prop:blm-cartier`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GradedRing HomogeneousSubmonoid
  Ideal multiReesAlgebra

universe u v w w' v' w₁ w₂

/-! ### 1. Presentations (`Mu`, §3.5 `def:pres`) -/

/-- A presentation of `L : ι → Ideal A` consists of a multicenter `F` with finite index `Λ`,
maps `ψ : Λ → ι` and `sec : ι → Λ` with `ψ ∘ sec = id`, and `F.largeIdeal j = L (ψ j)`. -/
structure Mu {A : Type u} [CommRing A] {ι : Type v} (L : ι → Ideal A) :
    Type (max u (v + 1) (w + 1)) where
  /-- The underlying multicenter on `A`. -/
  multicenter : Multicenter.{u, w} A
  /-- Finiteness of the chart-direction index type. -/
  [fin : Finite multicenter.index]
  /-- Map sending each chart direction `j` to the ideal index `ψ j : ι` it presents. -/
  psi : multicenter.index → ι
  /-- Section of `ψ`, witnessing surjectivity. -/
  sec : ι → multicenter.index
  /-- Section property `ψ (sec i) = i`. -/
  surj : ∀ i : ι, psi (sec i) = i
  /-- Presentation identity `𝓛_j = L (ψ j)`. -/
  cond : ∀ j : multicenter.index, multicenter.largeIdeal j = L (psi j)

instance instFiniteMuIndex {A : Type u} [CommRing A] {ι : Type v} {L : ι → Ideal A}
    (P : Mu.{u, v, w} L) : Finite P.multicenter.index := P.fin

namespace Multicenter

/-- Reindex a multicenter `F` along an equivalence `e : Λ' ≃ F.index`. -/
@[expose] def reindex {A : Type u} [CommRing A] (F : Multicenter.{u, w} A) {Λ' : Type w'}
    (e : Λ' ≃ F.index) : Multicenter.{u, w'} A where
  index := Λ'; ideal j' := F.ideal (e j'); elem j' := F.elem (e j')

/-- Large ideals of `F.reindex e` pull back from `F` along `e`. -/
@[simp] theorem reindex_largeIdeal {A : Type u} [CommRing A] (F : Multicenter.{u, w} A)
    {Λ' : Type w'} (e : Λ' ≃ F.index) (j' : Λ') :
    (F.reindex e).largeIdeal j' = F.largeIdeal (e j') := rfl

end Multicenter

namespace Dilatation

/-- Reindexing a multicenter along `e : Λ' ≃ F.index` yields `A[F.reindex e] ≃ₐ[A] A[F]`. -/
noncomputable def reindexEquiv {A : Type u} [CommRing A] (F : Multicenter.{u, w} A)
    {Λ' : Type w'} (e : Λ' ≃ F.index) : A[F.reindex e] ≃ₐ[A] A[F] :=
  let F' := F.reindex e
  AlgEquiv.ofAlgHom
    (F'.desc (fun j' ↦ F.elem_mem_nonZeroDivisors (e j'))
      (fun j' ↦ F.span_elem_eq_map_largeIdeal (e j')))
    (F.desc
      (fun j ↦ by
        have h := F'.elem_mem_nonZeroDivisors (e.symm j)
        change algebraMap A A[F'] (F.elem (e (e.symm j))) ∈ _ at h; rwa [e.apply_symm_apply] at h)
      (fun j ↦ by
        have h := F'.span_elem_eq_map_largeIdeal (e.symm j)
        change Ideal.span {algebraMap A A[F'] (F.elem (e (e.symm j)))} =
          Ideal.map _ (F'.largeIdeal (e.symm j)) at h
        rwa [e.apply_symm_apply, Multicenter.reindex_largeIdeal, e.apply_symm_apply] at h))
    ((F.desc_unique F.elem_mem_nonZeroDivisors F.span_elem_eq_map_largeIdeal _).trans
      (F.desc_unique F.elem_mem_nonZeroDivisors F.span_elem_eq_map_largeIdeal _).symm)
    ((F'.desc_unique F'.elem_mem_nonZeroDivisors F'.span_elem_eq_map_largeIdeal _).trans
      (F'.desc_unique F'.elem_mem_nonZeroDivisors F'.span_elem_eq_map_largeIdeal _).symm)

end Dilatation

namespace Mu

section Basic

variable {A : Type u} [CommRing A] {ι : Type v} {L : ι → Ideal A} (P : Mu.{u, v, w} L)

/-- Each chosen element `a_j` of a presentation `P` belongs to `L (P.psi j)`. -/
theorem elem_mem (j : P.multicenter.index) : P.multicenter.elem j ∈ L (P.psi j) :=
  P.cond j ▸ P.multicenter.elem_mem_largeIdeal j

/-- Compatibility between multi-index large ideal powers of `P` and `multiReesAlgebra.idealPow`. -/
theorem largeIdealPow_eq (ν : P.multicenter.index →₀ ℕ) :
    P.multicenter.largeIdealPow ν = idealPow L (Finsupp.mapDomain P.psi ν) := by
  classical
  induction ν using Finsupp.induction with
  | zero => simp
  | single_add a _ _ _ _ ih =>
    rw [Multicenter.largeIdealPow_add, Finsupp.mapDomain_add, idealPow_add, ih,
      Multicenter.largeIdealPow_single, Finsupp.mapDomain_single, idealPow_single, P.cond a]

/-- Reindex a presentation `P` of `L` along `eι : ι' ≃ ι` and `eΛ : Λ' ≃ P.multicenter.index`. -/
@[expose] def reindex {ι' : Type v'} (eι : ι' ≃ ι) {Λ' : Type w'} [Finite Λ']
    (eΛ : Λ' ≃ P.multicenter.index) : Mu.{u, v', w'} (L ∘ eι) where
  multicenter := P.multicenter.reindex eΛ; fin := ‹Finite Λ'›
  psi j' := eι.symm (P.psi (eΛ j')); sec i' := eΛ.symm (P.sec (eι i')); surj i' := by simp [P.surj]
  cond j' := by
    change P.multicenter.largeIdeal (eΛ j') = L (eι (eι.symm (P.psi (eΛ j'))))
    rw [eι.apply_symm_apply, P.cond (eΛ j')]

end Basic

/-- Construct the tautological presentation `Mu.ofElem` from elements `a i ∈ L i`. -/
@[expose] def ofElem {A : Type u} [CommRing A] {ι : Type v} [Finite ι] (L : ι → Ideal A)
    (a : ι → A) (ha : ∀ i : ι, a i ∈ L i) : Mu.{u, v, v} L where
  multicenter := { index := ι, ideal := L, elem := a }; fin := ‹Finite ι›
  psi := id; sec := id; surj _ := rfl
  cond i := sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (ha i)))

/-- Transport a presentation of `L ∘ e` back to a presentation of `L` along `e : ι₀ ≃ ι`. -/
@[expose] def ofBase {A : Type u} [CommRing A] {ι : Type v} {ι₀ : Type w'}
    (L : ι → Ideal A) (e : ι₀ ≃ ι) (P₀ : Mu.{u, w', w} (L ∘ e)) : Mu.{u, v, w} L where
  multicenter := P₀.multicenter; fin := P₀.fin; psi j := e (P₀.psi j)
  sec i := P₀.sec (e.symm i); cond := P₀.cond; surj i := by simp [P₀.surj]

/-- Disjoint union presentation `P.union Q` on `P.multicenter.index ⊕ Q.multicenter.index`. -/
@[expose] def union {A : Type u} [CommRing A] {ι : Type v} {L : ι → Ideal A}
    (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) : Mu.{u, v, max w₁ w₂} L where
  multicenter := { index := P.multicenter.index ⊕ Q.multicenter.index
                   ideal := Sum.elim P.multicenter.ideal Q.multicenter.ideal
                   elem := Sum.elim P.multicenter.elem Q.multicenter.elem }
  fin := inferInstance; psi := Sum.elim P.psi Q.psi; sec := Sum.inl ∘ P.sec; surj := P.surj
  cond j := by rcases j with j | k <;> [exact P.cond j; exact Q.cond k]

end Mu

section UnionMaps

variable {A : Type u} [CommRing A] {ι : Type v} {L : ι → Ideal A}

/-- Canonical `A`-algebra morphism `A[P.multicenter] →ₐ[A] A[(P.union Q).multicenter]`. -/
noncomputable def dilatationToUnionLeft (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    A[P.multicenter] →ₐ[A] A[(P.union Q).multicenter] :=
  P.multicenter.desc (fun j ↦ (P.union Q).multicenter.elem_mem_nonZeroDivisors (Sum.inl j))
    (fun j ↦ (P.union Q).multicenter.span_elem_eq_map_largeIdeal (Sum.inl j))

/-- Canonical `A`-algebra morphism `A[Q.multicenter] →ₐ[A] A[(P.union Q).multicenter]`. -/
noncomputable def dilatationToUnionRight (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    A[Q.multicenter] →ₐ[A] A[(P.union Q).multicenter] :=
  Q.multicenter.desc (fun k ↦ (P.union Q).multicenter.elem_mem_nonZeroDivisors (Sum.inr k))
    (fun k ↦ (P.union Q).multicenter.span_elem_eq_map_largeIdeal (Sum.inr k))

end UnionMaps

/-! ### 2. Dilatations as Potions (`cloMu` and `prop:dil-is-potion`, §3.6) -/

section PotionSubmonoid

variable {A : Type u} [CommRing A] {ι : Type v} (L : ι → Ideal A)

/-- The homogeneous submonoid `S_P` of `multiReesAlgebra L` generated by `a_j t^{e_{ψ j}}`. -/
@[expose] noncomputable def cloMu (P : Mu.{u, v, w} L) : HomogeneousSubmonoid (intGrading L) :=
  closure (Set.range fun j : P.multicenter.index ↦ monomialDegOne L (P.psi j) (P.elem_mem j))
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, monomialDegOne_mem_intGrading L (P.psi j) (P.elem_mem j)⟩)

/-- Every `cloMu L P` is finitely generated. -/
theorem fg_cloMu (P : Mu.{u, v, w} L) : (cloMu L P).FG := by
  classical
  let _ := Fintype.ofFinite P.multicenter.index
  let s := Finset.univ.image fun j : P.multicenter.index ↦ monomialDegOne L (P.psi j) (P.elem_mem j)
  have hs : ∀ x ∈ s, SetLike.IsHomogeneousElem (intGrading L) x := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_, monomialDegOne_mem_intGrading L (P.psi j) (P.elem_mem j)⟩
  exact (toSubmonoid_injective
    (by rw [cloMu, toSubmonoid_closure, toSubmonoid_ofFinset]; simp [s]) :
    cloMu L P = ofFinset s hs) ▸ fg_ofFinset s hs

/-- Every `cloMu L P` is relevant. -/
theorem isRelevant_cloMu (P : Mu.{u, v, w} L) : (cloMu L P).IsRelevant := by
  classical
  refine IsRelevant.of_range_subset
    (fun i : ι ↦ monomialDegOne L (P.psi (P.sec i)) (P.elem_mem (P.sec i)))
    (fun i : ι ↦ natToIntHom (Finsupp.single i 1))
    (fun i ↦ by
      rw [show natToIntHom (Finsupp.single i 1) =
        natToIntHom (Finsupp.single (P.psi (P.sec i)) 1) from by rw [P.surj i]]
      exact monomialDegOne_mem_intGrading L (P.psi (P.sec i)) (P.elem_mem (P.sec i)))
    (by rintro _ ⟨i, rfl⟩; exact le_saturation _ (subset_closure ⟨P.sec i, rfl⟩)) ?_
  rw [eq_top_iff]; rintro d -
  induction d using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add a b _ _ _ ih =>
    refine AddSubgroup.add_mem _ ?_ ih
    rw [show Finsupp.single a b = b • natToIntHom (Finsupp.single a 1) from by
      ext i; simp [natToIntHom_apply, Finsupp.single_apply]]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self a)) b

/-- Package `cloMu L P` as a `GoodPotionIngredient` for `intGrading L`. -/
@[expose] noncomputable def mapIndex (P : Mu.{u, v, w} L) : GoodPotionIngredient (intGrading L) :=
  ⟨cloMu L P, fg_cloMu L P, isRelevant_cloMu L P⟩

private theorem cloMu_monomial_of_mem {P : Mu.{u, v, w} L} {s : multiReesAlgebra L}
    (hs : s ∈ cloMu L P) : ∃ ν : P.multicenter.index →₀ ℕ, (s : MvPolynomial ι A) =
      MvPolynomial.monomial (Finsupp.mapDomain P.psi ν) (P.multicenter.elemPow ν) := by
  classical
  change s ∈ Submonoid.closure _ at hs
  induction hs using Submonoid.closure_induction with
  | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact ⟨Finsupp.single j 1, by simp [coe_monomialDegOne]⟩
  | one => exact ⟨0, by simp⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨ν₁, hν₁⟩ := ihx; obtain ⟨ν₂, hν₂⟩ := ihy
    exact ⟨ν₁ + ν₂, by rw [Subalgebra.coe_mul, hν₁, hν₂, MvPolynomial.monomial_mul_monomial,
      Finsupp.mapDomain_add, P.multicenter.elemPow_add]⟩

/-- `cloMu L P ≤ cloMu L (P.union Q)`. -/
theorem cloMu_le_union_left (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    cloMu L P ≤ cloMu L (P.union Q) :=
  closure_le.mpr fun _ ⟨j, h⟩ ↦ h ▸ subset_closure ⟨.inl j, rfl⟩

/-- `cloMu L Q ≤ cloMu L (P.union Q)`. -/
theorem cloMu_le_union_right (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    cloMu L Q ≤ cloMu L (P.union Q) :=
  closure_le.mpr fun _ ⟨k, h⟩ ↦ h ▸ subset_closure ⟨.inr k, rfl⟩

/-- Reindexing only the multicenter index preserves `cloMu L P`. -/
theorem cloMu_reindex_refl (P : Mu.{u, v, w} L) {Λ' : Type w'} [Finite Λ']
    (eΛ : Λ' ≃ P.multicenter.index) : cloMu L (P.reindex (Equiv.refl ι) eΛ) = cloMu L P :=
  le_antisymm (closure_le.mpr fun _ ⟨j', h⟩ ↦ h ▸ subset_closure ⟨eΛ j', rfl⟩)
    (closure_le.mpr fun _ ⟨j, h⟩ ↦ h ▸
      subset_closure ⟨eΛ.symm j, by simp [Mu.reindex, Multicenter.reindex]⟩)

end PotionSubmonoid

section PotionIso

variable {A : Type u} [CommRing A] {ι : Type v} [DecidableEq ι] (L : ι → Ideal A)

/-- Ring homomorphism `A →+* S.Potion` via `intGradingZeroEquiv` and `fromZeroRingHom`. -/
@[expose] noncomputable def potionRingHom (S : HomogeneousSubmonoid (intGrading L)) :
    A →+* S.Potion :=
  (HomogeneousLocalization.fromZeroRingHom (intGrading L) S.toSubmonoid).comp
    (intGradingZeroEquiv L).symm.toAlgHom.toRingHom

/-- `potionRingHom L S` agrees definitionally with `algebraMap A S.Potion`. -/
theorem potionRingHom_eq_algebraMap (S : HomogeneousSubmonoid (intGrading L)) :
    potionRingHom L S = algebraMap A S.Potion := rfl

private theorem val_algebraMap_potion {S : HomogeneousSubmonoid (intGrading L)} (b : A) :
    ((algebraMap A S.Potion : A →+* S.Potion) b).val =
      Localization.mk (algebraMap A (multiReesAlgebra L) b) 1 := by
  rw [HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply A (multiReesAlgebra L) (Localization S.toSubmonoid),
    ← Localization.mk_one_eq_algebraMap]

private theorem val_algebraMap_mul_mk {S : HomogeneousSubmonoid (intGrading L)} (a : A)
    (c : HomogeneousLocalization.NumDenSameDeg (intGrading L) S.toSubmonoid) :
    ((algebraMap A S.Potion : A →+* S.Potion) a * HomogeneousLocalization.mk c).val =
      Localization.mk (algebraMap A (multiReesAlgebra L) a * c.num) ⟨c.den, c.den_mem⟩ := by
  rw [HomogeneousLocalization.val_mul, val_algebraMap_potion, HomogeneousLocalization.val_mk,
    Localization.mk_mul, one_mul]

/-- Every generator `P.multicenter.elem j` maps to a non-zero-divisor in `(cloMu L P).Potion`. -/
theorem algebraMap_cloMu_elem_mem_nonZeroDivisors (P : Mu.{u, v, w} L) (j : P.multicenter.index) :
    (algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion) (P.multicenter.elem j) ∈
      nonZeroDivisors (cloMu L P).Potion := by
  rw [mem_nonZeroDivisors_iff]
  suffices h : ∀ z : (cloMu L P).Potion,
      (algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion)
        (P.multicenter.elem j) * z = 0 → z = 0 from
    ⟨h, fun z hz ↦ h z ((mul_comm _ z).trans hz)⟩
  intro z hz
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  have hval := congrArg HomogeneousLocalization.val hz
  rw [val_algebraMap_mul_mk, HomogeneousLocalization.val_zero,
    ← Localization.mk_zero (S := (cloMu L P).toSubmonoid) 1, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hval
  obtain ⟨⟨t, ht⟩, hmul⟩ := hval; simp only [OneMemClass.coe_one, mul_zero, one_mul] at hmul
  let gj : multiReesAlgebra L := monomialDegOne L (P.psi j) (P.elem_mem j)
  have hkill : (gj * t) * (c.num : multiReesAlgebra L) = 0 := by
    ext1; have hm := congrArg Subtype.val hmul
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq,
      ZeroMemClass.coe_zero] at hm
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_monomialDegOne,
      ← MvPolynomial.C_mul_X_eq_monomial]
    calc (MvPolynomial.C (P.multicenter.elem j) * MvPolynomial.X (P.psi j)) *
          (t : MvPolynomial ι A) * (c.num : MvPolynomial ι A)
        = MvPolynomial.X (P.psi j) * ((t : MvPolynomial ι A) *
            (MvPolynomial.C (P.multicenter.elem j) * (c.num : MvPolynomial ι A))) := by ring
      _ = 0 := by rw [hm, mul_zero]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    ← Localization.mk_zero (S := (cloMu L P).toSubmonoid) 1, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨⟨gj * t, mul_mem (subset_closure ⟨j, rfl⟩) ht⟩,
    by simpa only [OneMemClass.coe_one, one_mul, mul_zero]⟩

/-- `potionRingHom` form of `algebraMap_cloMu_elem_mem_nonZeroDivisors`. -/
theorem potionRingHom_elem_mem_nonZeroDivisors (P : Mu.{u, v, w} L) (j : P.multicenter.index) :
    potionRingHom L (cloMu L P) (P.multicenter.elem j) ∈ nonZeroDivisors (cloMu L P).Potion :=
  algebraMap_cloMu_elem_mem_nonZeroDivisors L P j

/-- In `(cloMu L P).Potion`, `(a_j) = 𝓛_j · (cloMu L P).Potion`. -/
theorem span_algebraMap_cloMu_elem_eq (P : Mu.{u, v, w} L) (j : P.multicenter.index) :
    Ideal.span {((algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion)
        (P.multicenter.elem j))} =
      Ideal.map (algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion)
        (P.multicenter.largeIdeal j) := by
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem _ (P.multicenter.elem_mem_largeIdeal j))))
    (Ideal.map_le_iff_le_comap.mpr fun m hm ↦ ?_)
  have hmL : m ∈ L (P.psi j) := P.cond j ▸ hm
  refine Ideal.mem_span_singleton.mpr ⟨HomogeneousLocalization.mk
    ⟨natToIntHom (Finsupp.single (P.psi j) 1),
      ⟨monomialDegOne L (P.psi j) hmL, monomialDegOne_mem_intGrading L (P.psi j) hmL⟩,
      ⟨monomialDegOne L (P.psi j) (P.elem_mem j),
        monomialDegOne_mem_intGrading L (P.psi j) (P.elem_mem j)⟩, subset_closure ⟨j, rfl⟩⟩, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [val_algebraMap_mul_mk, val_algebraMap_potion, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul]; ext1
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq,
    coe_monomialDegOne, ← MvPolynomial.C_mul_X_eq_monomial]; ring

/-- `potionRingHom` form of `span_algebraMap_cloMu_elem_eq`. -/
theorem span_potionRingHom_elem_eq (P : Mu.{u, v, w} L) (j : P.multicenter.index) :
    Ideal.span {potionRingHom L (cloMu L P) (P.multicenter.elem j)} =
      Ideal.map (potionRingHom L (cloMu L P)) (P.multicenter.largeIdeal j) :=
  span_algebraMap_cloMu_elem_eq L P j

/-- The canonical `A`-algebra homomorphism `A[P.multicenter] →ₐ[A] (cloMu L P).Potion`. -/
noncomputable def cloMuMor (P : Mu.{u, v, w} L) : A[P.multicenter] →ₐ[A] (cloMu L P).Potion :=
  P.multicenter.desc
    (algebraMap_cloMu_elem_mem_nonZeroDivisors L P) (span_algebraMap_cloMu_elem_eq L P)

/-- Injectivity of `cloMuMor L P`. -/
theorem cloMuMor_injective (P : Mu.{u, v, w} L) : Function.Injective (cloMuMor L P) := by
  refine (injective_iff_map_eq_zero (cloMuMor L P)).mpr fun x hx ↦ ?_
  induction x using Dilatation.ind with | h ν m hm =>
    have hmul : (algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion) m = 0 := by
      have h0 := P.multicenter.elemPow_mul_desc_mk
        (algebraMap_cloMu_elem_mem_nonZeroDivisors L P) (span_algebraMap_cloMu_elem_eq L P) ν m hm
      change (algebraMap A (cloMu L P).Potion : A →+* (cloMu L P).Potion)
          (P.multicenter.elemPow ν) * cloMuMor L P _ = _ at h0
      rw [hx] at h0; exact h0.symm.trans (mul_zero _)
    have hval := congrArg HomogeneousLocalization.val hmul
    rw [val_algebraMap_potion, HomogeneousLocalization.val_zero,
      ← Localization.mk_zero (S := (cloMu L P).toSubmonoid) 1, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hval
    obtain ⟨⟨s, hs⟩, hs_eq⟩ := hval; simp only [OneMemClass.coe_one, one_mul, mul_zero] at hs_eq
    obtain ⟨β, hβ⟩ := cloMu_monomial_of_mem L hs
    have hcoeff : ((s * algebraMap A (multiReesAlgebra L) m : multiReesAlgebra L) :
        MvPolynomial ι A).coeff (Finsupp.mapDomain P.psi β) = 0 := by
      rw [hs_eq, ZeroMemClass.coe_zero]; simp
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, hβ,
      mul_comm (MvPolynomial.monomial _ _) (MvPolynomial.C m), MvPolynomial.C_mul_monomial,
      ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hcoeff
    rw [← Dilatation.mk_zero, Dilatation.eq_iff]; exact ⟨β, by rw [add_zero, zero_mul, hcoeff]⟩

/-- Surjectivity of `cloMuMor L P`. -/
theorem cloMuMor_surjective (P : Mu.{u, v, w} L) : Function.Surjective (cloMuMor L P) := by
  intro z; by_cases h0 : (0 : multiReesAlgebra L) ∈ (cloMu L P).toSubmonoid
  · have := HomogeneousLocalization.subsingleton (intGrading L) h0
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  obtain ⟨ν, hν⟩ := cloMu_monomial_of_mem L hden; let μ := Finsupp.mapDomain P.psi ν
  have hden_mem : (den : multiReesAlgebra L) ∈ intGrading L (natToIntHom μ) := by
    rw [intGrading_natToInt, mem_grade_iff]
    exact ⟨_, P.largeIdealPow_eq ν ▸ P.multicenter.elemPow_mem_largeIdealPow ν, hν.symm⟩
  have hd := DirectSum.degree_eq_of_mem_mem (intGrading L) den.2 hden_mem (fun h ↦ h0 (h ▸ hden))
  obtain ⟨m, hmμ, hm_eq⟩ := mem_grade_iff.mp (show (num : multiReesAlgebra L) ∈ grade L μ by
    rw [← intGrading_natToInt, ← hd]; exact num.2)
  have hm : m ∈ P.multicenter.largeIdealPow ν := (P.largeIdealPow_eq ν).symm ▸ hmμ
  refine ⟨Dilatation.mk ν m hm, P.multicenter.desc_mk_eq
    (algebraMap_cloMu_elem_mem_nonZeroDivisors L P) (span_algebraMap_cloMu_elem_eq L P) hm ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [val_algebraMap_mul_mk, val_algebraMap_potion, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]; refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul]; ext1
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, ← hm_eq, hν,
    MvPolynomial.C_mul_monomial, mul_comm (MvPolynomial.monomial μ _) (MvPolynomial.C m),
    MvPolynomial.C_mul_monomial, mul_comm m _]

/-- Proposition `prop:dil-is-potion`: `A[P.multicenter] ≃ₐ[A] (cloMu L P).Potion`. -/
noncomputable def muMorIso (P : Mu.{u, v, w} L) : A[P.multicenter] ≃ₐ[A] (cloMu L P).Potion :=
  AlgEquiv.ofBijective (cloMuMor L P) ⟨cloMuMor_injective L P, cloMuMor_surjective L P⟩

/-- `Potion.inclusion` lifted to an `A`-algebra homomorphism on potions of `intGrading L`. -/
noncomputable def potionInclusionAlgHom {S T : HomogeneousSubmonoid (intGrading L)} (h : S ≤ T) :
    S.Potion →ₐ[A] T.Potion where __ := Potion.inclusion h; commutes' _ := rfl

/-- `Potion.map (.id _)` lifted to an `A`-algebra homomorphism on potions of `intGrading L`. -/
noncomputable def potionIdMapAlgHom {S T : HomogeneousSubmonoid (intGrading L)} (h : S ≤ T) :
    S.Potion →ₐ[A] T.Potion where
  __ := Potion.map (GradedRingHom.id (intGrading L)) (fun _ hx ↦ h hx); commutes' _ := rfl

/-- Compatibility of `muMorIso` with `dilatationToUnionLeft` and `Potion.inclusion`. -/
theorem muMorIso_comp_dilatationToUnionLeft (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    (muMorIso L (P.union Q)).toAlgHom.comp (dilatationToUnionLeft P Q) =
      (potionInclusionAlgHom L (cloMu_le_union_left L P Q)).comp (muMorIso L P).toAlgHom :=
  let hn j := algebraMap_cloMu_elem_mem_nonZeroDivisors L (P.union Q) (.inl j)
  let hg j := span_algebraMap_cloMu_elem_eq L (P.union Q) (.inl j)
  (P.multicenter.desc_unique hn hg _).trans (P.multicenter.desc_unique hn hg _).symm

/-- Compatibility of `muMorIso` with `dilatationToUnionRight` and `Potion.inclusion`. -/
theorem muMorIso_comp_dilatationToUnionRight (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    (muMorIso L (P.union Q)).toAlgHom.comp (dilatationToUnionRight P Q) =
      (potionInclusionAlgHom L (cloMu_le_union_right L P Q)).comp (muMorIso L Q).toAlgHom :=
  let hn k := algebraMap_cloMu_elem_mem_nonZeroDivisors L (P.union Q) (.inr k)
  let hg k := span_algebraMap_cloMu_elem_eq L (P.union Q) (.inr k)
  (Q.multicenter.desc_unique hn hg _).trans (Q.multicenter.desc_unique hn hg _).symm

/-- Compatibility of `muMorIso` with `Dilatation.reindexEquiv` and `Potion.map (.id _)`. -/
theorem muMorIso_comp_reindex_refl (P : Mu.{u, v, w} L) {Λ' : Type w'} [Finite Λ']
    (eΛ : Λ' ≃ P.multicenter.index) :
    (muMorIso L P).toAlgHom.comp (Dilatation.reindexEquiv P.multicenter eΛ).toAlgHom =
      (potionIdMapAlgHom L (cloMu_reindex_refl L P eΛ).le).comp
        (muMorIso L (P.reindex (Equiv.refl ι) eΛ)).toAlgHom :=
  let P' : Mu.{u, v, w'} L := P.reindex (Equiv.refl ι) eΛ
  let hn j' := algebraMap_cloMu_elem_mem_nonZeroDivisors L P (eΛ j')
  let hg j' := span_algebraMap_cloMu_elem_eq L P (eΛ j')
  (P'.multicenter.desc_unique hn hg _).trans (P'.multicenter.desc_unique hn hg _).symm

end PotionIso

/-! ### 3. `BlMu` (`def:blm`) and `prop:blm-cartier` (`isCars_pullback_blMu`, §4.1) -/

namespace BlMu

/-- Canonical `Type u₀` finite indexing type of cardinality `Nat.card ι` for `BlMu`. -/
abbrev index.{u₀, v₀} (ι : Type v₀) : Type u₀ := ULift.{u₀} (Fin (Nat.card ι))

/-- Equivalence between `BlMu.index.{u₀, v₀} ι` and `ι`. -/
@[expose] noncomputable def indexEquiv.{u₀, v₀} (ι : Type v₀) [Finite ι] : index.{u₀, v₀} ι ≃ ι :=
  Equiv.ulift.trans (Finite.equivFin ι).symm

/-- Reindexed ideal family `L ∘ BlMu.indexEquiv ι` on `BlMu.index.{u, v} ι`. -/
noncomputable abbrev ideal₀ {A : Type u} [CommRing A] {ι : Type v} [Finite ι] (L : ι → Ideal A) :
    index.{u, v} ι → Ideal A := L ∘ indexEquiv.{u, v} ι

/-- Multi-degree `∑ i, e_i` in `BlMu.index.{u₀, v₀} ι →₀ ℤ`. -/
@[expose] noncomputable def prodDeg.{u₀, v₀} (ι : Type v₀) : index.{u₀, v₀} ι →₀ ℤ :=
  ∑ i : index.{u₀, v₀} ι, natToIntHom (Finsupp.single i 1)

/-- Chart index type for `BlMu L`: good potion ingredients of `intGrading (ideal₀ L)`. -/
abbrev chartIndex {A : Type u} [CommRing A] {ι : Type v} [Finite ι] (L : ι → Ideal A) : Type u :=
  { S : GoodPotionIngredient (intGrading (ideal₀ L)) //
      ∃ P : Mu.{u, u, 0} (ideal₀ L), S.toHomogeneousSubmonoid = cloMu (ideal₀ L) P }

/-- Underlying family of good potion ingredients indexed by `BlMu.chartIndex L`. -/
abbrev family {A : Type u} [CommRing A] {ι : Type v} [Finite ι] (L : ι → Ideal A) :
    chartIndex L → GoodPotionIngredient (intGrading (ideal₀ L)) := Subtype.val

end BlMu

/-- Definition `def:blm`: the affine blowup scheme `BlMu L` over `Spec A`, constructed by gluing
the potions `cloMu (BlMu.ideal₀ L) P` via `MultigradedProj`. -/
noncomputable def BlMu {A : CommRingCat.{u}} {ι : Type v} [Finite ι] (L : ι → Ideal A) :
    Scheme.{u} := MultigradedProj (BlMu.family L)

namespace BlMu

section StructureAndCharts

variable {A : CommRingCat.{u}} {ι : Type v} [Finite ι]

/-- Canonical `A →+* ULift.{u, u} (intGrading (ideal₀ L) 0)` ring homomorphism. -/
private noncomputable def toLiftedZeroRingHom (L : ι → Ideal A) :
    A →+* ULift.{u, u} (intGrading (ideal₀ L) 0) :=
  (@ULift.ringEquiv (intGrading (ideal₀ L) 0) _).symm.toRingHom.comp
    (intGradingZeroEquiv (ideal₀ L)).symm.toAlgHom.toRingHom

/-- Canonical structure morphism `BlMu L ⟶ Spec A`. -/
noncomputable def toSpec (L : ι → Ideal A) : BlMu L ⟶ Spec A :=
  MultigradedProj.toSpecZero (family L) ≫ Spec.map (CommRingCat.ofHom (toLiftedZeroRingHom L))

/-- Expose `BlMu L` as a scheme over `Spec A`. -/
noncomputable instance instOverBlMuSpec (L : ι → Ideal A) : (BlMu L).Over (Spec A) := ⟨toSpec L⟩

/-- Canonical open immersion of the `S`-th affine potion chart into `BlMu L`. -/
noncomputable def iota (L : ι → Ideal A) (S : chartIndex L) : Spec (.of S.1.Potion) ⟶ BlMu L :=
  MultigradedProj.ι (family L) S

/-- Every `BlMu.iota L S` is an open immersion. -/
instance instIsOpenImmersionIota (L : ι → Ideal A) (S : chartIndex L) :
    IsOpenImmersion (iota L S) := MultigradedProj.instIsOpenImmersionι _ S

/-- Compatibility of `BlMu.iota` with inclusion of potion submonoids. -/
@[reassoc (attr := simp)] theorem iota_comp_of_le (L : ι → Ideal A) {S T : chartIndex L}
    (h : S.1 ≤ T.1) : Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫ iota L S = iota L T :=
  MultigradedProj.ι_comp_of_le (family L) h

/-- Compatibility of `BlMu.iota` with `BlMu.toSpec`. -/
@[reassoc (attr := simp)] theorem iota_toSpec (L : ι → Ideal A) (S : chartIndex L) :
    iota L S ≫ toSpec L =
      Spec.map (CommRingCat.ofHom (potionRingHom (ideal₀ L) S.1.toHomogeneousSubmonoid)) := by
  dsimp only [BlMu, iota, toSpec]
  rw [MultigradedProj.ι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-- Joint surjectivity of the chart open immersions `BlMu.iota L S`. -/
theorem iota_jointly_surjective (L : ι → Ideal A) (x : BlMu L) :
    ∃ (S : chartIndex L) (y : Spec (.of S.1.Potion)), iota L S y = x :=
  MultigradedProj.ι_jointly_surjective (family L) x

/-- Reindex an arbitrary presentation `P : Mu.{u, v, w} L` to `Mu.{u, u, 0} (ideal₀ L)`. -/
@[expose] noncomputable def toBase (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    Mu.{u, u, 0} (ideal₀ L) :=
  P.reindex (indexEquiv.{u, v} ι) (Finite.equivFin P.multicenter.index).symm

/-- The `chartIndex L` element associated to a presentation `P : Mu.{u, v, w} L`. -/
@[expose] noncomputable def chartIndexOf (L : ι → Ideal A) (P : Mu.{u, v, w} L) : chartIndex L :=
  ⟨mapIndex (ideal₀ L) (toBase L P), ⟨toBase L P, rfl⟩⟩

/-- Universe-`u` dilatation ring for an arbitrary presentation `P : Mu.{u, v, w} L`. -/
noncomputable abbrev chartRing (L : ι → Ideal A) (P : Mu.{u, v, w} L) : Type u :=
  (A : Type u)[(toBase L P).multicenter]

/-- Canonical `A`-algebra isomorphism `BlMu.chartRing L P ≃ₐ[A] A[P.multicenter]`. -/
noncomputable def chartRingEquiv (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    chartRing L P ≃ₐ[A] (A : Type u)[P.multicenter] :=
  Dilatation.reindexEquiv P.multicenter (Finite.equivFin P.multicenter.index).symm

/-- Canonical `A`-algebra isomorphism `(chartIndexOf L P).1.Potion ≃ₐ[A] chartRing L P`. -/
noncomputable def chartEquiv (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    (chartIndexOf L P).1.Potion ≃ₐ[A] chartRing L P :=
  (muMorIso (ideal₀ L) (toBase L P)).symm

private noncomputable def chartHom (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    CommRingCat.of (chartIndexOf L P).1.Potion ⟶ CommRingCat.of (chartRing L P) :=
  CommRingCat.ofHom (chartEquiv L P).toRingHom

private noncomputable def chartInvHom (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    CommRingCat.of (chartRing L P) ⟶ CommRingCat.of (chartIndexOf L P).1.Potion :=
  CommRingCat.ofHom (chartEquiv L P).symm.toRingHom

/-- Canonical chart open immersion `Spec (.of (chartRing L P)) ⟶ BlMu L` for arbitrary
`P : Mu.{u, v, w} L`. -/
noncomputable def chart (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    Spec (.of (chartRing L P)) ⟶ BlMu L :=
  Spec.map (chartHom L P) ≫ iota L (chartIndexOf L P)

/-- Every `BlMu.chart L P` is an open immersion. -/
instance instIsOpenImmersionChart (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    IsOpenImmersion (chart L P) := by
  have : IsIso (chartHom L P) :=
    ⟨⟨chartInvHom L P, CommRingCat.hom_ext (RingHom.ext (chartEquiv L P).symm_apply_apply),
      CommRingCat.hom_ext (RingHom.ext (chartEquiv L P).apply_symm_apply)⟩⟩
  exact IsOpenImmersion.comp (Spec.map (chartHom L P)) (iota L (chartIndexOf L P))

/-- `BlMu.chart L P` commutes with the structure morphisms to `Spec A`. -/
@[simp, reassoc] theorem chart_over (L : ι → Ideal A) (P : Mu.{u, v, w} L) :
    chart L P ≫ BlMu L ↘ Spec A = Spec.algebraMap A (chartRing L P) := by
  change (Spec.map (chartHom L P) ≫ iota L (chartIndexOf L P)) ≫ toSpec L = _
  rw [Category.assoc, iota_toSpec, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (chartEquiv L P).commutes))

/-- Canonical `A`-algebra morphism `chartRing L P →ₐ[A] chartRing L (P.union Q)` covering the
left summand for arbitrary `P : Mu.{u, v, w₁} L`, `Q : Mu.{u, v, w₂} L`. -/
noncomputable def chartRingToUnionLeft (L : ι → Ideal A) (P : Mu.{u, v, w₁} L)
    (Q : Mu.{u, v, w₂} L) : chartRing L P →ₐ[A] chartRing L (P.union Q) :=
  (chartRingEquiv L (P.union Q)).symm.toAlgHom.comp
    ((dilatationToUnionLeft P Q).comp (chartRingEquiv L P).toAlgHom)

/-- Canonical `A`-algebra morphism `chartRing L Q →ₐ[A] chartRing L (P.union Q)` covering the
right summand for arbitrary `P : Mu.{u, v, w₁} L`, `Q : Mu.{u, v, w₂} L`. -/
noncomputable def chartRingToUnionRight (L : ι → Ideal A) (P : Mu.{u, v, w₁} L)
    (Q : Mu.{u, v, w₂} L) : chartRing L Q →ₐ[A] chartRing L (P.union Q) :=
  (chartRingEquiv L (P.union Q)).symm.toAlgHom.comp
    ((dilatationToUnionRight P Q).comp (chartRingEquiv L Q).toAlgHom)

private theorem chartIndexOf_le_of_map (L : ι → Ideal A)
    {P : Mu.{u, v, w₁} L} {Q : Mu.{u, v, w₂} L}
    (f : P.multicenter.index → Q.multicenter.index) (hpsi : ∀ j, Q.psi (f j) = P.psi j)
    (helem : ∀ j, Q.multicenter.elem (f j) = P.multicenter.elem j) :
    (chartIndexOf L P).1 ≤ (chartIndexOf L Q).1 := by
  rw [GoodPotionIngredient.le_def]
  change cloMu (ideal₀ L) (toBase L P) ≤ cloMu (ideal₀ L) (toBase L Q)
  refine closure_le.mpr ?_; rintro _ ⟨j', rfl⟩; dsimp only
  let k' := (Finite.equivFin Q.multicenter.index)
    (f ((Finite.equivFin P.multicenter.index).symm j'))
  rw [show monomialDegOne (ideal₀ L) ((toBase L P).psi j') _ =
    monomialDegOne (ideal₀ L) ((toBase L Q).psi k') ((toBase L Q).elem_mem k') from Subtype.ext (by
      rw [coe_monomialDegOne, coe_monomialDegOne]
      have h1 : (toBase L P).psi j' = (toBase L Q).psi k' := by simp [toBase, Mu.reindex, k', hpsi]
      have h2 : (toBase L P).multicenter.elem j' = (toBase L Q).multicenter.elem k' := by
        simp [toBase, Mu.reindex, Multicenter.reindex, k', helem]
      rw [h1, h2])]
  exact subset_closure ⟨k', rfl⟩

private theorem chartHom_comp_eq {R : Type u} [CommRing R] {κ : Type u} [DecidableEq κ]
    (L₀ : κ → Ideal R) {P Q : Mu.{u, u, 0} L₀} {P' Q' : Multicenter.{u, 0} R}
    (eqvP : (cloMu L₀ P).Potion →+* R[P'])
    (heqvP : ∀ r, eqvP ((algebraMap R (cloMu L₀ P).Potion : R →+* (cloMu L₀ P).Potion) r) =
      algebraMap R R[P'] r)
    (eqvQ : (cloMu L₀ Q).Potion →+* R[Q'])
    (heqvQ : ∀ r, eqvQ ((algebraMap R (cloMu L₀ Q).Potion : R →+* (cloMu L₀ Q).Potion) r) =
      algebraMap R R[Q'] r)
    (hle : cloMu L₀ P ≤ cloMu L₀ Q) (χ : R[P'] →ₐ[R] R[Q'])
    (hnzd : ∀ j', algebraMap R R[Q'] (P.multicenter.elem j') ∈ nonZeroDivisors R[Q'])
    (hgen : ∀ j', Ideal.span {algebraMap R R[Q'] (P.multicenter.elem j')} =
      Ideal.map (algebraMap R R[Q']) (P.multicenter.largeIdeal j'))
    (z : (cloMu L₀ P).Potion) : χ (eqvP z) = eqvQ (Potion.inclusion hle z) := by
  obtain ⟨x, rfl⟩ := cloMuMor_surjective L₀ P z
  let φ₁ : R[P.multicenter] →ₐ[R] R[Q'] :=
    { toRingHom := χ.toRingHom.comp (eqvP.comp (cloMuMor L₀ P).toRingHom)
      commutes' r := by simp [(cloMuMor L₀ P).commutes, heqvP, χ.commutes] }
  let φ₂ : R[P.multicenter] →ₐ[R] R[Q'] :=
    { toRingHom := eqvQ.comp ((Potion.inclusion hle).comp (cloMuMor L₀ P).toRingHom)
      commutes' r := by
        change eqvQ (Potion.inclusion hle (cloMuMor L₀ P (algebraMap R R[P.multicenter] r))) =
          algebraMap R R[Q'] r
        rw [(cloMuMor L₀ P).commutes]; exact heqvQ r }
  exact DFunLike.congr_fun ((P.multicenter.desc_unique hnzd hgen φ₁).trans
    (P.multicenter.desc_unique hnzd hgen φ₂).symm) x

private theorem chart_comp_of_union (L : ι → Ideal A)
    {P : Mu.{u, v, w₁} L} {Q : Mu.{u, v, w₂} L}
    (f : P.multicenter.index → Q.multicenter.index) (hpsi : ∀ j, Q.psi (f j) = P.psi j)
    (helem : ∀ j, Q.multicenter.elem (f j) = P.multicenter.elem j)
    (χ : chartRing L P →ₐ[A] chartRing L Q)
    (hnzd : ∀ j', algebraMap A (chartRing L Q) ((toBase L P).multicenter.elem j') ∈
      nonZeroDivisors (chartRing L Q))
    (hgen : ∀ j', Ideal.span
        {algebraMap A (chartRing L Q) ((toBase L P).multicenter.elem j')} =
      Ideal.map (algebraMap A (chartRing L Q))
        ((toBase L P).multicenter.largeIdeal j')) :
    Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ chart L P = chart L Q := by
  have hle := chartIndexOf_le_of_map L f hpsi helem
  change Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (Spec.map (chartHom L P) ≫
      iota L (chartIndexOf L P)) = Spec.map (chartHom L Q) ≫ iota L (chartIndexOf L Q)
  rw [← iota_comp_of_le L hle, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (· ≫ _) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z ↦
    chartHom_comp_eq (ideal₀ L) (chartEquiv L P).toRingHom (chartEquiv L P).commutes
      (chartEquiv L Q).toRingHom (chartEquiv L Q).commutes hle χ hnzd hgen z)))

/-- `BlMu.chart` commutes with `chartRingToUnionLeft`. -/
@[reassoc] theorem chart_comp_toUnion_left (L : ι → Ideal A)
    (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    Spec.map (CommRingCat.ofHom (chartRingToUnionLeft L P Q).toRingHom) ≫ chart L P =
      chart L (P.union Q) :=
  let eP := (Finite.equivFin P.multicenter.index).symm
  let ePQ := (Finite.equivFin (P.union Q).multicenter.index).symm
  chart_comp_of_union L Sum.inl (fun _ ↦ rfl) (fun _ ↦ rfl) (chartRingToUnionLeft L P Q)
    (fun j' ↦ by
      let j0 : Fin (Nat.card P.multicenter.index) := j'
      let u : (P.union Q).multicenter.index := Sum.inl (eP j0)
      have he : (toBase L (P.union Q)).multicenter.elem (ePQ.symm u) =
          (toBase L P).multicenter.elem j' := by
        change (P.union Q).multicenter.elem (ePQ (ePQ.symm u)) = P.multicenter.elem (eP j0)
        rw [ePQ.apply_symm_apply]; rfl
      rw [← he]; exact (toBase L (P.union Q)).multicenter.elem_mem_nonZeroDivisors _)
    (fun j' ↦ by
      let j0 : Fin (Nat.card P.multicenter.index) := j'
      let u : (P.union Q).multicenter.index := Sum.inl (eP j0)
      have he : (toBase L (P.union Q)).multicenter.elem (ePQ.symm u) =
          (toBase L P).multicenter.elem j' := by
        change (P.union Q).multicenter.elem (ePQ (ePQ.symm u)) = P.multicenter.elem (eP j0)
        rw [ePQ.apply_symm_apply]; rfl
      have hl : (toBase L (P.union Q)).multicenter.largeIdeal (ePQ.symm u) =
          (toBase L P).multicenter.largeIdeal j' := by
        change (P.union Q).multicenter.largeIdeal (ePQ (ePQ.symm u)) =
          P.multicenter.largeIdeal (eP j0)
        rw [ePQ.apply_symm_apply]; rfl
      rw [← he, ← hl]
      exact (toBase L (P.union Q)).multicenter.span_elem_eq_map_largeIdeal _)

/-- `BlMu.chart` commutes with `chartRingToUnionRight`. -/
@[reassoc] theorem chart_comp_toUnion_right (L : ι → Ideal A)
    (P : Mu.{u, v, w₁} L) (Q : Mu.{u, v, w₂} L) :
    Spec.map (CommRingCat.ofHom (chartRingToUnionRight L P Q).toRingHom) ≫ chart L Q =
      chart L (P.union Q) :=
  let eQ := (Finite.equivFin Q.multicenter.index).symm
  let ePQ := (Finite.equivFin (P.union Q).multicenter.index).symm
  chart_comp_of_union L Sum.inr (fun _ ↦ rfl) (fun _ ↦ rfl) (chartRingToUnionRight L P Q)
    (fun k' ↦ by
      let k0 : Fin (Nat.card Q.multicenter.index) := k'
      let u : (P.union Q).multicenter.index := Sum.inr (eQ k0)
      have he : (toBase L (P.union Q)).multicenter.elem (ePQ.symm u) =
          (toBase L Q).multicenter.elem k' := by
        change (P.union Q).multicenter.elem (ePQ (ePQ.symm u)) = Q.multicenter.elem (eQ k0)
        rw [ePQ.apply_symm_apply]; rfl
      rw [← he]; exact (toBase L (P.union Q)).multicenter.elem_mem_nonZeroDivisors _)
    (fun k' ↦ by
      let k0 : Fin (Nat.card Q.multicenter.index) := k'
      let u : (P.union Q).multicenter.index := Sum.inr (eQ k0)
      have he : (toBase L (P.union Q)).multicenter.elem (ePQ.symm u) =
          (toBase L Q).multicenter.elem k' := by
        change (P.union Q).multicenter.elem (ePQ (ePQ.symm u)) = Q.multicenter.elem (eQ k0)
        rw [ePQ.apply_symm_apply]; rfl
      have hl : (toBase L (P.union Q)).multicenter.largeIdeal (ePQ.symm u) =
          (toBase L Q).multicenter.largeIdeal k' := by
        change (P.union Q).multicenter.largeIdeal (ePQ (ePQ.symm u)) =
          Q.multicenter.largeIdeal (eQ k0)
        rw [ePQ.apply_symm_apply]; rfl
      rw [← he, ← hl]
      exact (toBase L (P.union Q)).multicenter.span_elem_eq_map_largeIdeal _)

/-- Chosen `Mu.{u, v, 0} L` presentation representing a chart index `S : BlMu.chartIndex L`. -/
@[expose] noncomputable def affineCoverIndex (L : ι → Ideal A) (S : chartIndex L) :
    Mu.{u, v, 0} L := Mu.ofBase L (indexEquiv.{u, v} ι) S.2.choose

/-- `cloMu` of the reindexed `affineCoverIndex L S` coincides with `S.1`. -/
theorem cloMu_toBase_affineCoverIndex (L : ι → Ideal A) (S : chartIndex L) :
    cloMu (ideal₀ L) (toBase L (affineCoverIndex L S)) = S.1.toHomogeneousSubmonoid := by
  rw [S.2.choose_spec]; let P₀ := S.2.choose; let eΛ := (Finite.equivFin P₀.multicenter.index).symm
  have hpsi (j') : (toBase L (affineCoverIndex L S)).psi j' = P₀.psi (eΛ j') := by
    simp [toBase, affineCoverIndex, Mu.reindex, Mu.ofBase, P₀, eΛ]
  refine le_antisymm (closure_le.mpr ?_) (closure_le.mpr ?_)
  · rintro _ ⟨j', rfl⟩; dsimp only
    rw [show monomialDegOne (ideal₀ L) ((toBase L (affineCoverIndex L S)).psi j') _ =
      monomialDegOne (ideal₀ L) (P₀.psi (eΛ j')) (P₀.elem_mem (eΛ j')) from Subtype.ext
        (by rw [coe_monomialDegOne, coe_monomialDegOne, hpsi j']; rfl)]
    exact subset_closure ⟨eΛ j', rfl⟩
  · rintro _ ⟨j, rfl⟩; dsimp only
    rw [show monomialDegOne (ideal₀ L) (P₀.psi j) (P₀.elem_mem j) =
      monomialDegOne (ideal₀ L) ((toBase L (affineCoverIndex L S)).psi (eΛ.symm j))
        ((toBase L (affineCoverIndex L S)).elem_mem (eΛ.symm j)) from Subtype.ext (by
          rw [coe_monomialDegOne, coe_monomialDegOne, hpsi (eΛ.symm j), eΛ.apply_symm_apply]
          change MvPolynomial.monomial _ (P₀.multicenter.elem j) =
            MvPolynomial.monomial _ (P₀.multicenter.elem (eΛ (eΛ.symm j)))
          rw [eΛ.apply_symm_apply])]
    exact subset_closure ⟨eΛ.symm j, rfl⟩

/-- Canonical affine open cover of `BlMu L` by dilatation charts `Spec (.of (chartRing L P_S))`. -/
@[expose] noncomputable def affineCover (L : ι → Ideal A) :
    Scheme.AffineOpenCover.{u} (BlMu L) where
  I₀ := chartIndex L
  X S := .of (chartRing L (affineCoverIndex L S))
  f S := chart L (affineCoverIndex L S)
  idx x := (iota_jointly_surjective L x).choose
  covers x := by
    set S := (iota_jointly_surjective L x).choose
    set y := (iota_jointly_surjective L x).choose_spec.choose
    have hy : iota L S y = x := (iota_jointly_surjective L x).choose_spec.choose_spec
    let P_S := affineCoverIndex L S
    have hS : (chartIndexOf L P_S).1 ≤ S.1 :=
      GoodPotionIngredient.le_def.mpr (cloMu_toBase_affineCoverIndex L S).le
    let inclHom : CommRingCat.of (chartIndexOf L P_S).1.Potion ⟶ CommRingCat.of S.1.Potion :=
      CommRingCat.ofHom (Potion.inclusion hS)
    refine ⟨Spec.map (chartInvHom L P_S) (Spec.map inclHom y), ?_⟩
    have hmor : Spec.map inclHom ≫ Spec.map (chartInvHom L P_S) ≫ chart L P_S = iota L S := by
      change Spec.map inclHom ≫ Spec.map (chartInvHom L P_S) ≫ Spec.map (chartHom L P_S) ≫
          iota L (chartIndexOf L P_S) = iota L S
      rw [← Spec.map_comp_assoc (chartHom L P_S) (chartInvHom L P_S),
        show chartHom L P_S ≫ chartInvHom L P_S = 𝟙 _ from
          CommRingCat.hom_ext (RingHom.ext (chartEquiv L P_S).symm_apply_apply),
        Spec.map_id, Category.id_comp, iota_comp_of_le L hS]
    change (Spec.map (chartInvHom L P_S) ≫ chart L P_S) (Spec.map inclHom y) = x
    rw [← Scheme.Hom.comp_apply, hmor, hy]
  map_prop S := instIsOpenImmersionChart L (affineCoverIndex L S)

/-- Definitional identification of `(BlMu.affineCover L).f S` with `BlMu.chart`. -/
@[simp] theorem affineCover_f (L : ι → Ideal A) (S : chartIndex L) :
    (affineCover L).f S = chart L (affineCoverIndex L S) := rfl

/-- Product monomial `∏ i, p_i t^{e_i}` in `multiReesAlgebra (BlMu.ideal₀ L)`. -/
@[expose] noncomputable def prodMonomial (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i) : multiReesAlgebra (ideal₀ L) :=
  ∏ i : index.{u, v} ι, monomialDegOne (ideal₀ L) i (hp i)

/-- `prodMonomial L p hp` is homogeneous of degree `prodDeg.{u, v} ι`. -/
theorem prodMonomial_mem_intGrading (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i) :
    prodMonomial L p hp ∈ intGrading (ideal₀ L) (prodDeg.{u, v} ι) := by
  classical
  suffices ∀ s : Finset (index.{u, v} ι), (∏ i ∈ s, monomialDegOne (ideal₀ L) i (hp i)) ∈
      intGrading (ideal₀ L) (∑ i ∈ s, natToIntHom (Finsupp.single i 1)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [SetLike.one_mem_graded]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact SetLike.mul_mem_graded (monomialDegOne_mem_intGrading _ a (hp a)) ih

/-- Base-level `Mu.{u, u, 0} (ideal₀ L)` presentation built from `p : index.{u, v} ι → A`. -/
@[expose] noncomputable def powersProdBase (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i) : Mu.{u, u, 0} (ideal₀ L) :=
  (Mu.ofElem (ideal₀ L) p hp).reindex (Equiv.refl _) Equiv.ulift.{u, 0}.symm

/-- Saturation of `cloMu` for `powersProdBase` equals saturation of `powers (prodMonomial)`. -/
theorem cloMu_ofElem_saturation_eq_powers_prod (L : ι → Ideal A)
    (p : index.{u, v} ι → A) (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i) :
    (cloMu (ideal₀ L) (powersProdBase L p hp)).saturation =
      (powers ⟨_, prodMonomial_mem_intGrading L p hp⟩).saturation := by
  let eU : Fin (Nat.card ι) ≃ index.{u, v} ι := Equiv.ulift.{u, 0}.symm
  have h1 (j : Fin (Nat.card ι)) : monomialDegOne (ideal₀ L) ((powersProdBase L p hp).psi j)
      ((powersProdBase L p hp).elem_mem j) = monomialDegOne (ideal₀ L) (eU j) (hp (eU j)) := by
    ext1; simp [powersProdBase, Mu.reindex, Mu.ofElem, Multicenter.reindex, eU]; rfl
  refine le_antisymm (le_saturation_iff_saturation_le.mp (closure_le.mpr ?_))
    (saturation_mono (powers_le.mpr (prod_mem fun i _ ↦ ?_)))
  · rintro _ ⟨j, rfl⟩
    refine ⟨⟨_, monomialDegOne_mem_intGrading _ _ ((powersProdBase L p hp).elem_mem j)⟩,
      ∏ k ∈ Finset.univ.erase (eU j), monomialDegOne (ideal₀ L) k (hp k), ?_⟩
    dsimp only; rw [h1 j, Finset.mul_prod_erase Finset.univ
      (fun k ↦ monomialDegOne (ideal₀ L) k (hp k)) (Finset.mem_univ (eU j))]
    exact self_mem_powers ⟨_, prodMonomial_mem_intGrading L p hp⟩
  · have heq := (h1 (eU.symm i)).symm; simp only [Equiv.apply_symm_apply] at heq
    exact heq ▸ subset_closure ⟨eU.symm i, rfl⟩

/-- The `powers` submonoid generated by `prodMonomial L p hp` is always relevant. -/
theorem isRelevant_powers_prodMonomial (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i) :
    (powers ⟨_, prodMonomial_mem_intGrading L p hp⟩).IsRelevant :=
  (isRelevant_cloMu (ideal₀ L) _).of_saturation_eq (cloMu_ofElem_saturation_eq_powers_prod L p hp)

private noncomputable def powersProdEquiv (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i)
    (hgRel : (powers ⟨_, prodMonomial_mem_intGrading L p hp⟩).IsRelevant) :
    (mapIndex (ideal₀ L) (powersProdBase L p hp)).Potion ≃ₐ[intGrading (ideal₀ L) 0]
      (MultigradedProj.powersGoodPotionIngredient
        (prodMonomial_mem_intGrading L p hp) hgRel).Potion :=
  ((equivSaturation _).trans (Potion.equivOfEqₐ
    (cloMu_ofElem_saturation_eq_powers_prod L p hp))).trans (equivSaturation _).symm

/-- Chart morphism `Spec (.of (powersGoodPotionIngredient ... hgRel).Potion) ⟶ BlMu L`. -/
noncomputable def powersProdChart (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i)
    (hgRel : (powers ⟨_, prodMonomial_mem_intGrading L p hp⟩).IsRelevant) :
    Spec (.of (MultigradedProj.powersGoodPotionIngredient
      (prodMonomial_mem_intGrading L p hp) hgRel).Potion) ⟶ BlMu L :=
  Spec.map (CommRingCat.ofHom (powersProdEquiv L p hp hgRel).toRingHom) ≫
    iota L ⟨mapIndex (ideal₀ L) (powersProdBase L p hp), ⟨powersProdBase L p hp, rfl⟩⟩

/-- `BlMu.powersProdChart` is a morphism over `Spec A`. -/
@[simp, reassoc] theorem powersProdChart_over (L : ι → Ideal A) (p : index.{u, v} ι → A)
    (hp : ∀ i : index.{u, v} ι, p i ∈ ideal₀ L i)
    (hgRel : (powers ⟨_, prodMonomial_mem_intGrading L p hp⟩).IsRelevant) :
    powersProdChart L p hp hgRel ≫ BlMu L ↘ Spec A =
      Spec.algebraMap A (MultigradedProj.powersGoodPotionIngredient
        (prodMonomial_mem_intGrading L p hp) hgRel).Potion := by
  let P₀ := powersProdBase L p hp; let S₀ : chartIndex L := ⟨mapIndex (ideal₀ L) P₀, ⟨P₀, rfl⟩⟩
  let eqv := powersProdEquiv L p hp hgRel
  change (Spec.map (CommRingCat.ofHom eqv.toRingHom) ≫ iota L S₀) ≫ toSpec L = _
  rw [Category.assoc, iota_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show eqv.toRingEquiv.toRingHom = eqv.toRingHom from rfl, show eqv.toRingHom.comp
      (potionRingHom (ideal₀ L) S₀.1.toHomogeneousSubmonoid) = algebraMap A _ from
      RingHom.ext fun a ↦ eqv.commutes ((intGradingZeroEquiv _).symm a)]

end StructureAndCharts

end BlMu

/-! ### 4. Cartier property of the blown-up centre (`prop:blm-cartier`) -/

/-- Proposition `prop:blm-cartier`: `locToClos A L` pulled back to `BlMu L` is Cartier. -/
theorem isCars_pullback_blMu {A : CommRingCat.{u}} {ι : Type v} [Finite ι] (L : ι → Ideal A) :
    IsCars (pullbackClos (BlMu L ↘ Spec A) (locToClos A L)) := by
  let P (S : BlMu.chartIndex L) : Mu.{u, u, 0} (BlMu.ideal₀ L) :=
    BlMu.toBase L (BlMu.affineCoverIndex L S)
  refine isCars_pullback_locToClos_of_nzd_preimage L (BlMu.affineCover L)
    (fun i S ↦ algebraMap A (BlMu.chartRing L (BlMu.affineCoverIndex L S))
      ((P S).multicenter.elem ((P S).sec (BlMu.indexEquiv.{u, v} ι |>.symm i))))
    (fun i S ↦ (P S).multicenter.elem_mem_nonZeroDivisors _) (fun i S ↦ ?_)
  change (L i).map (Spec.preimage (BlMu.chart L (BlMu.affineCoverIndex L S) ≫
      BlMu L ↘ Spec A)).hom = _
  rw [BlMu.chart_over L (BlMu.affineCoverIndex L S), Spec.preimage_map, CommRingCat.hom_ofHom,
    show L i = (P S).multicenter.largeIdeal ((P S).sec ((BlMu.indexEquiv.{u, v} ι).symm i)) by
      rw [(P S).cond _, (P S).surj _]
      simp only [BlMu.ideal₀, Function.comp_apply, Equiv.apply_symm_apply]]
  exact ((P S).multicenter.span_elem_eq_map_largeIdeal _).symm

/-- Flat base change preserves the Cartier property on any scheme mapping flatly into `BlMu L`. -/
theorem isCars_pullback_flat_blMu {A : CommRingCat.{u}} {ι : Type v} [Finite ι]
    (L : ι → Ideal A) {U : Scheme.{u}} (f : U ⟶ BlMu L) [Flat f] :
    IsCars (pullbackClos (f ≫ BlMu L ↘ Spec A) (locToClos A L)) := by
  rw [pullbackClos_comp]; exact (isCars_pullback_blMu L).pullback f

end Papers.arxiv_2609_28489
