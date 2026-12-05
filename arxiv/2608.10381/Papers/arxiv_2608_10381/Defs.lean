module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Normal.GroupAlgebra
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational Group Fields and Monomial Defect Groups

This module formalizes the foundational objects from Sections 1 and 4 of Jinyu Lin and Xiaodong
Wang, *Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields*
(`arXiv:2608.10381`):

* For a field `k` and a torsion-free abelian group `G`, the group algebra `k[G]`
  (`AddMonoidAlgebra k G`) is an integral domain (`instIsDomainAddMonoidAlgebra`), and its fraction
  field is the rational group field `K_k(G) = Frac k[G]` (`RationalGroupField k G`).
* The formal monomials `X^g` (`groupAlgebraMonomial k g` in `k[G]` and `monomial k g` in `K_k(G)`),
  satisfying `X^g X^h = X^{g+h}`, together with the unit homomorphism `g ↦ X^g`
  (`monomialUnit k`) and scalar unit embedding `c ↦ c` (`scalarUnit k G`).
* The monomial subgroup `k^× X^G = {c X^g : c ∈ k^×, g ∈ G} ≤ K_k(G)^×`
  (`monomialSubgroup k G`) and the uniqueness of the representation `u = c X^g`.
* Definition 4.1: the monomial defect group `Δ_k(G) = K_k(G)^× / (k^× X^G)`
  (`MonomialDefect k G`).
* Lemma 4.3 (`lem:defect-injective`): for any injective homomorphism `ι : H →+ G` of torsion-free
  abelian groups (in particular, for an inclusion `H ≤ G`), the induced homomorphism
  `Δ_k(H) →* Δ_k(G)` (`monomialDefectMap k hι`) is injective, proved via support translation
  `supp(a) = v + supp(b)` in `k[G]`.
-/

public section

namespace Papers.arxiv_2608_10381

open Function

/-! ### Domain Instance and Rational Group Field Carrier -/

/-- For an integral domain `R` and a torsion-free abelian group `G`, the group algebra
`AddMonoidAlgebra R G` is an integral domain. -/
scoped instance instIsDomainAddMonoidAlgebra (R G : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup G] [IsAddTorsionFree G] : IsDomain (AddMonoidAlgebra R G) := by
  have : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  exact AddMonoidAlgebra.isDomain_of_hasUniqueDiv R G

/-- The group algebra `k[G]` of an additive group `G` over `k`. -/
abbrev GroupAlgebra (k G : Type*) [CommSemiring k] : Type _ :=
  AddMonoidAlgebra k G

/-- The rational group field `K_k(G) = Frac k[G]` of an additive commutative monoid `G` over a
commutative ring `k`. When `k` is a field and `G` is a torsion-free abelian group, this is a
field. -/
abbrev RationalGroupField (k G : Type*) [CommRing k] [AddCommMonoid G] : Type _ :=
  FractionRing (AddMonoidAlgebra k G)

/-- Characteristic zero transfers from the base field `k` to `RationalGroupField k G`. -/
scoped instance instCharZeroRationalGroupField (k G : Type*) [Field k] [CharZero k]
    [AddCommGroup G] : CharZero (RationalGroupField k G) :=
  charZero_of_injective_algebraMap (algebraMap k (RationalGroupField k G)).injective

/-! ### Formal Monomials in `k[G]` and Support Translation -/

/-- The formal basis monomial `X^g ∈ k[G]` corresponding to `g : G`. -/
noncomputable def groupAlgebraMonomial (k : Type*) {G : Type*} [CommSemiring k] (g : G) :
    AddMonoidAlgebra k G :=
  AddMonoidAlgebra.single g 1

/-- Definitional expansion of `groupAlgebraMonomial`. -/
theorem groupAlgebraMonomial_def (k : Type*) {G : Type*} [CommSemiring k] (g : G) :
    groupAlgebraMonomial k g = AddMonoidAlgebra.single g 1 := by
  rfl

@[simp]
theorem groupAlgebraMonomial_zero (k : Type*) {G : Type*} [CommSemiring k] [AddZeroClass G] :
    groupAlgebraMonomial k (0 : G) = 1 := by
  rfl

@[simp]
theorem groupAlgebraMonomial_add (k : Type*) {G : Type*} [CommSemiring k] [AddMonoid G]
    (g h : G) :
    groupAlgebraMonomial k (g + h) = groupAlgebraMonomial k g * groupAlgebraMonomial k h := by
  simp [groupAlgebraMonomial]

theorem groupAlgebraMonomial_mul_neg (k : Type*) {G : Type*} [CommSemiring k] [AddGroup G]
    (g : G) :
    groupAlgebraMonomial k g * groupAlgebraMonomial k (-g) = 1 := by
  rw [← groupAlgebraMonomial_add, add_neg_cancel, groupAlgebraMonomial_zero]

theorem groupAlgebraMonomial_neg_mul (k : Type*) {G : Type*} [CommSemiring k] [AddGroup G]
    (g : G) :
    groupAlgebraMonomial k (-g) * groupAlgebraMonomial k g = 1 := by
  rw [← groupAlgebraMonomial_add, neg_add_cancel, groupAlgebraMonomial_zero]

@[simp]
theorem groupAlgebraMonomial_ne_zero (k : Type*) {G : Type*} [CommSemiring k] [Nontrivial k]
    (g : G) : groupAlgebraMonomial k g ≠ 0 := by
  simp [groupAlgebraMonomial]

theorem groupAlgebraMonomial_injective (k : Type*) {G : Type*} [CommSemiring k] [Nontrivial k] :
    Injective (groupAlgebraMonomial k (G := G)) := by
  intro g h hgh
  have h1 : (groupAlgebraMonomial k g).coeff g = (1 : k) := by
    simp [groupAlgebraMonomial]
  rw [hgh] at h1
  by_contra hne
  have h0 : (groupAlgebraMonomial k h).coeff g = 0 := by
    rw [groupAlgebraMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  exact one_ne_zero (h1.symm.trans h0)

/-- Multiplication by a nonzero term `c X^v` translates the support of `b ∈ k[G]` by `v`
without cancellation (`supp(c X^v b) = v + supp(b)`). -/
theorem mem_support_single_mul_iff {k G : Type*} [CommRing k] [IsDomain k] [AddCommGroup G]
    {v : G} {c : k} (hc : c ≠ 0) (b : AddMonoidAlgebra k G) (x : G) :
    x ∈ (AddMonoidAlgebra.single v c * b).coeff.support ↔ -v + x ∈ b.coeff.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply,
    mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- If `g ∈ supp(b)` and `c ≠ 0`, then `v + g ∈ supp(c X^v b)`. -/
theorem add_mem_support_single_mul {k G : Type*} [CommRing k] [IsDomain k] [AddCommGroup G]
    {v g : G} {c : k} (hc : c ≠ 0) {b : AddMonoidAlgebra k G} (hg : g ∈ b.coeff.support) :
    v + g ∈ (AddMonoidAlgebra.single v c * b).coeff.support := by
  rw [mem_support_single_mul_iff hc]
  simpa using hg

/-! ### Monomials and the Monomial Subgroup in `K_k(G)` -/

section Monomials

variable {k G : Type*} [Field k] [AddCommGroup G]

variable (k) in
/-- The formal monomial `X^g` inside the rational group field `K_k(G) = Frac k[G]`. -/
noncomputable def monomial (g : G) : RationalGroupField k G :=
  algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) (groupAlgebraMonomial k g)

variable (k) in
/-- Definitional expansion of `monomial`. -/
theorem monomial_def (g : G) :
    monomial k g =
      algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) (groupAlgebraMonomial k g) := by
  rfl

@[simp]
theorem monomial_zero : monomial k (0 : G) = 1 := by
  simp [monomial]

@[simp]
theorem monomial_add (g h : G) : monomial k (g + h) = monomial k g * monomial k h := by
  simp [monomial]

theorem monomial_mul_neg (g : G) : monomial k g * monomial k (-g) = 1 := by
  rw [← monomial_add, add_neg_cancel, monomial_zero]

theorem monomial_neg_mul (g : G) : monomial k (-g) * monomial k g = 1 := by
  rw [← monomial_add, neg_add_cancel, monomial_zero]

variable (k) in
/-- The group homomorphism `g ↦ X^g` from `Multiplicative G` to the unit group `K_k(G)^×`. -/
noncomputable def monomialUnit : Multiplicative G →* (RationalGroupField k G)ˣ where
  toFun g :=
    ⟨monomial k (Multiplicative.toAdd g), monomial k (-Multiplicative.toAdd g),
      monomial_mul_neg _, monomial_neg_mul _⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [toAdd_mul]

@[simp]
theorem val_monomialUnit_ofAdd (g : G) :
    ((monomialUnit k (Multiplicative.ofAdd g) : (RationalGroupField k G)ˣ) :
      RationalGroupField k G) = monomial k g := by
  rfl

@[simp]
theorem val_monomialUnit_inv_ofAdd (g : G) :
    (((monomialUnit k (Multiplicative.ofAdd g))⁻¹ : (RationalGroupField k G)ˣ) :
      RationalGroupField k G) = monomial k (-g) := by
  rfl

@[simp]
theorem monomial_nsmul (n : ℕ) (g : G) : monomial k (n • g) = (monomial k g) ^ n := by
  have h := congrArg Units.val (map_pow (monomialUnit k (G := G)) (Multiplicative.ofAdd g) n)
  simpa [← ofAdd_nsmul] using h

variable (k G) in
/-- The embedding `k^× →* K_k(G)^×` of nonzero base-field scalars. -/
noncomputable def scalarUnit : kˣ →* (RationalGroupField k G)ˣ :=
  Units.map (algebraMap k (RationalGroupField k G)).toMonoidHom

@[simp]
theorem val_scalarUnit (c : kˣ) :
    ((scalarUnit k G c : (RationalGroupField k G)ˣ) : RationalGroupField k G) =
      algebraMap k (RationalGroupField k G) (c : k) := by
  rfl

/-- Representation of `c X^g` inside `k[G]` maps to `scalarUnit k G c * monomialUnit k g` in
`K_k(G)^×`. -/
theorem algebraMap_single_eq_scalar_mul_monomial (c : k) (g : G) :
    algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) (AddMonoidAlgebra.single g c) =
      algebraMap k (RationalGroupField k G) c * monomial k g := by
  have h : AddMonoidAlgebra.single g c =
      AddMonoidAlgebra.single 0 c * groupAlgebraMonomial k g := by
    simp [groupAlgebraMonomial]
  rw [h, map_mul]
  rfl

variable (k G) in
/-- The monomial subgroup `k^× X^G = {c X^g : c ∈ k^×, g ∈ G} ≤ K_k(G)^×`. -/
noncomputable def monomialSubgroup : Subgroup (RationalGroupField k G)ˣ where
  carrier :=
    {u | ∃ (c : kˣ) (g : G), u = scalarUnit k G c * monomialUnit k (Multiplicative.ofAdd g)}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, g₁, rfl⟩ ⟨c₂, g₂, rfl⟩
    refine ⟨c₁ * c₂, g₁ + g₂, ?_⟩
    rw [map_mul, ofAdd_add, map_mul]
    ac_rfl
  inv_mem' := by
    rintro _ ⟨c, g, rfl⟩
    refine ⟨c⁻¹, -g, ?_⟩
    rw [map_inv, ofAdd_neg, map_inv, mul_inv]

/-- Membership characterization for `monomialSubgroup k G = k^× X^G`. -/
@[simp]
theorem mem_monomialSubgroup_iff {u : (RationalGroupField k G)ˣ} :
    u ∈ monomialSubgroup k G ↔
      ∃ (c : kˣ) (g : G), u = scalarUnit k G c * monomialUnit k (Multiplicative.ofAdd g) :=
  Iff.rfl

theorem scalarUnit_mem_monomialSubgroup (c : kˣ) :
    scalarUnit k G c ∈ monomialSubgroup k G :=
  ⟨c, 0, by simp⟩

theorem monomialUnit_mem_monomialSubgroup (g : G) :
    monomialUnit k (Multiplicative.ofAdd g) ∈ monomialSubgroup k G :=
  ⟨1, g, by simp⟩

/-! ### Definition 4.1: The Monomial Defect Group `Δ_k(G)` -/

variable (k G) in
/-- **Definition 4.1**: For a field `k` and a torsion-free abelian group `G`, the *monomial defect
group* is the quotient
`Δ_k(G) = K_k(G)^× / (k^× X^G)`. -/
abbrev MonomialDefect : Type _ :=
  (RationalGroupField k G)ˣ ⧸ monomialSubgroup k G

variable (k G) in
/-- The quotient homomorphism `K_k(G)^× →* Δ_k(G)`, written `u ↦ [u]`. -/
noncomputable def monomialDefectMk : (RationalGroupField k G)ˣ →* MonomialDefect k G :=
  QuotientGroup.mk' (monomialSubgroup k G)

variable (k G) in
/-- Definitional expansion of `monomialDefectMk`. -/
theorem monomialDefectMk_def :
    monomialDefectMk k G = QuotientGroup.mk' (monomialSubgroup k G) := by
  rfl

@[simp]
theorem monomialDefectMk_eq_one_iff {u : (RationalGroupField k G)ˣ} :
    monomialDefectMk k G u = 1 ↔ u ∈ monomialSubgroup k G :=
  QuotientGroup.eq_one_iff u

theorem monomialDefectMk_surjective : Surjective (monomialDefectMk k G) :=
  QuotientGroup.mk'_surjective (monomialSubgroup k G)

@[simp]
theorem monomialDefectMk_scalarUnit (c : kˣ) :
    monomialDefectMk k G (scalarUnit k G c) = 1 :=
  monomialDefectMk_eq_one_iff.mpr (scalarUnit_mem_monomialSubgroup (G := G) c)

@[simp]
theorem monomialDefectMk_monomialUnit (g : G) :
    monomialDefectMk k G (monomialUnit k (Multiplicative.ofAdd g)) = 1 :=
  monomialDefectMk_eq_one_iff.mpr (monomialUnit_mem_monomialSubgroup (k := k) g)

@[simp]
theorem monomial_ne_zero (g : G) : monomial k g ≠ 0 :=
  (monomialUnit k (Multiplicative.ofAdd g)).ne_zero

theorem monomial_injective : Injective (monomial k (G := G)) := by
  intro g h hgh
  have hinj := IsFractionRing.injective (AddMonoidAlgebra k G) (RationalGroupField k G)
  exact groupAlgebraMonomial_injective k (hinj hgh)

theorem monomialUnit_injective : Injective (monomialUnit k (G := G)) := by
  intro g h hgh
  apply Multiplicative.toAdd.injective
  apply monomial_injective (k := k)
  exact congrArg Units.val hgh

theorem scalarUnit_injective : Injective (scalarUnit k G) := by
  intro c₁ c₂ h
  ext
  have hinj : Injective (algebraMap k (RationalGroupField k G)) :=
    (IsFractionRing.injective (AddMonoidAlgebra k G) (RationalGroupField k G)).comp
      (algebraMap k (AddMonoidAlgebra k G)).injective
  exact hinj (congrArg Units.val h)

/-- Uniqueness of the scalar and exponent in a monomial term `c X^g = c' X^{g'}` inside
`K_k(G)`. -/
theorem scalar_mul_monomial_eq_iff {c c' : kˣ} {g g' : G} :
    algebraMap k (RationalGroupField k G) (c : k) * monomial k g =
      algebraMap k (RationalGroupField k G) (c' : k) * monomial k g' ↔
      c = c' ∧ g = g' := by
  constructor
  · intro h
    rw [← algebraMap_single_eq_scalar_mul_monomial,
      ← algebraMap_single_eq_scalar_mul_monomial] at h
    have heq := IsFractionRing.injective (AddMonoidAlgebra k G) (RationalGroupField k G) h
    have hg : g = g' := by
      by_contra hne
      have h1 : (AddMonoidAlgebra.single g (c : k)).coeff g = (c : k) := by simp
      rw [heq, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne] at h1
      exact c.ne_zero h1.symm
    subst hg
    have hc : (c : k) = (c' : k) := by
      simpa using congrArg (fun x : AddMonoidAlgebra k G ↦ x.coeff g) heq
    exact ⟨Units.ext hc, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Uniqueness of `(c, g) ∈ k^× × G` in the unit representation `c X^g ∈ K_k(G)^×`. -/
theorem scalarUnit_mul_monomialUnit_eq_iff {c c' : kˣ} {g g' : G} :
    scalarUnit k G c * monomialUnit k (Multiplicative.ofAdd g) =
      scalarUnit k G c' * monomialUnit k (Multiplicative.ofAdd g') ↔
      c = c' ∧ g = g' := by
  rw [Units.ext_iff]
  exact scalar_mul_monomial_eq_iff

variable [IsAddTorsionFree G]

@[simp]
theorem monomial_neg (g : G) : monomial k (-g) = (monomial k g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (monomial_mul_neg g)

@[simp]
theorem monomial_sub (g h : G) : monomial k (g - h) = monomial k g / monomial k h := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, div_eq_mul_inv]

@[simp]
theorem monomial_zsmul (n : ℤ) (g : G) : monomial k (n • g) = (monomial k g) ^ n := by
  have h := congrArg Units.val (map_zpow (monomialUnit k (G := G)) (Multiplicative.ofAdd g) n)
  simpa [← ofAdd_zsmul] using h

end Monomials

/-! ### Functoriality and Lemma 4.3 (Passage to an Overgroup) -/

section Functoriality

variable {k G H V : Type*} [Field k] [AddCommGroup G] [AddCommGroup H] [AddCommGroup V]

variable (k) in
/-- An injective additive group homomorphism `ι : H →+ G` induces an injective ring homomorphism
`k[H] →+* k[G]`. -/
theorem mapDomainRingHom_injective {ι : H →+ G} (hι : Injective ι) :
    Injective (AddMonoidAlgebra.mapDomainRingHom k ι) := by
  intro x y hxy
  apply AddMonoidAlgebra.ext
  exact Finsupp.mapDomain_injective hι (congrArg AddMonoidAlgebra.coeff hxy)

variable (k) in
/-- The ring isomorphism `K_k(G) ≃+* K_k(H)` induced by an additive group isomorphism
`e : G ≃+ H`. -/
noncomputable def rationalGroupFieldEquiv (e : G ≃+ H) :
    RationalGroupField k G ≃+* RationalGroupField k H :=
  IsFractionRing.ringEquivOfRingEquiv (AddMonoidAlgebra.mapDomainRingEquiv k e)

@[simp]
theorem rationalGroupFieldEquiv_algebraMap (e : G ≃+ H) (a : AddMonoidAlgebra k G) :
    rationalGroupFieldEquiv k e
        (algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) a) =
      algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H)
        (AddMonoidAlgebra.mapDomainRingEquiv k e a) := by
  simp [rationalGroupFieldEquiv]

@[simp]
theorem rationalGroupFieldEquiv_monomial (e : G ≃+ H) (g : G) :
    rationalGroupFieldEquiv k e (monomial k g) = monomial k (e g) := by
  simp [monomial, groupAlgebraMonomial]

@[simp]
theorem rationalGroupFieldEquiv_scalar (e : G ≃+ H) (c : k) :
    rationalGroupFieldEquiv k e (algebraMap k (RationalGroupField k G) c) =
      algebraMap k (RationalGroupField k H) c := by
  change rationalGroupFieldEquiv k e
      (algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G)
        (AddMonoidAlgebra.single 0 c)) =
    algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H)
      (AddMonoidAlgebra.single 0 c)
  simp

@[simp]
theorem rationalGroupFieldEquiv_symm (e : G ≃+ H) :
    (rationalGroupFieldEquiv k e).symm = rationalGroupFieldEquiv k e.symm := by
  rfl

variable [IsAddTorsionFree G]

variable (k) in
/-- The field embedding `K_k(H) →+* K_k(G)` induced by an injective additive group homomorphism
`ι : H →+ G`. -/
noncomputable def rationalGroupFieldMap {ι : H →+ G} (hι : Injective ι) :
    RationalGroupField k H →+* RationalGroupField k G :=
  IsFractionRing.map (mapDomainRingHom_injective k hι)

@[simp]
theorem rationalGroupFieldMap_algebraMap {ι : H →+ G} (hι : Injective ι)
    (a : AddMonoidAlgebra k H) :
    rationalGroupFieldMap k hι (algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H) a) =
      algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G)
        (AddMonoidAlgebra.mapDomainRingHom k ι a) := by
  simp [rationalGroupFieldMap, IsFractionRing.map]

@[simp]
theorem rationalGroupFieldMap_monomial {ι : H →+ G} (hι : Injective ι) (h : H) :
    rationalGroupFieldMap k hι (monomial k h) = monomial k (ι h) := by
  simp [monomial, groupAlgebraMonomial]

@[simp]
theorem rationalGroupFieldMap_scalar {ι : H →+ G} (hι : Injective ι) (c : k) :
    rationalGroupFieldMap k hι (algebraMap k (RationalGroupField k H) c) =
      algebraMap k (RationalGroupField k G) c := by
  change rationalGroupFieldMap k hι
      (algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H)
        (AddMonoidAlgebra.single 0 c)) =
    algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G)
      (AddMonoidAlgebra.single 0 c)
  simp

theorem rationalGroupFieldMap_maps_monomialSubgroup {ι : H →+ G} (hι : Injective ι)
    {u : (RationalGroupField k H)ˣ} (hu : u ∈ monomialSubgroup k H) :
    Units.map (rationalGroupFieldMap k hι).toMonoidHom u ∈ monomialSubgroup k G := by
  rcases hu with ⟨c, h, rfl⟩
  refine ⟨c, ι h, ?_⟩
  ext
  simp

variable (k) in
/-- The natural homomorphism `Δ_k(H) →* Δ_k(G)` of monomial defect groups induced by an injective
homomorphism `ι : H →+ G`. -/
noncomputable def monomialDefectMap {ι : H →+ G} (hι : Injective ι) :
    MonomialDefect k H →* MonomialDefect k G :=
  QuotientGroup.map (monomialSubgroup k H) (monomialSubgroup k G)
    (Units.map (rationalGroupFieldMap k hι).toMonoidHom)
    (fun _ hu ↦ rationalGroupFieldMap_maps_monomialSubgroup hι hu)

@[simp]
theorem monomialDefectMap_mk {ι : H →+ G} (hι : Injective ι) (u : (RationalGroupField k H)ˣ) :
    monomialDefectMap k hι (monomialDefectMk k H u) =
      monomialDefectMk k G (Units.map (rationalGroupFieldMap k hι).toMonoidHom u) := by
  rfl

variable [IsAddTorsionFree V]

variable (k) in
/-- **Lemma 4.3 (`lem:defect-injective`, Passage to an overgroup)**:
If `ι : G →+ V` is an injective homomorphism of torsion-free abelian groups (in particular, if
`G ≤ V`), then the natural homomorphism `Δ_k(G) →* Δ_k(V)` is injective. -/
theorem monomialDefectMap_injective {ι : G →+ V} (hι : Injective ι) :
    Injective (monomialDefectMap k hι) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨f, rfl⟩ := monomialDefectMk_surjective x
  rw [MonoidHom.mem_ker, monomialDefectMap_mk, monomialDefectMk_eq_one_iff,
    mem_monomialSubgroup_iff] at hx
  rcases hx with ⟨c, v, hcv⟩
  rw [monomialDefectMk_eq_one_iff, mem_monomialSubgroup_iff]
  obtain ⟨a, b, hb, hfab⟩ :=
    IsFractionRing.div_surjective (A := AddMonoidAlgebra k G) (f : RationalGroupField k G)
  have hb_ne : b ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb_coeff_ne : b.coeff ≠ 0 := by
    intro h0
    exact hb_ne (AddMonoidAlgebra.ext h0)
  have hmap_f : rationalGroupFieldMap k hι (f : RationalGroupField k G) =
      algebraMap k (RationalGroupField k V) (c : k) * monomial k v := by
    simpa using congrArg Units.val hcv
  have hmap_div : rationalGroupFieldMap k hι (f : RationalGroupField k G) =
      algebraMap (AddMonoidAlgebra k V) (RationalGroupField k V)
        (AddMonoidAlgebra.mapDomainRingHom k ι a) /
      algebraMap (AddMonoidAlgebra k V) (RationalGroupField k V)
        (AddMonoidAlgebra.mapDomainRingHom k ι b) := by
    rw [← hfab, map_div₀, rationalGroupFieldMap_algebraMap, rationalGroupFieldMap_algebraMap]
  have hbV_ne :
      algebraMap (AddMonoidAlgebra k V) (RationalGroupField k V)
        (AddMonoidAlgebra.mapDomainRingHom k ι b) ≠ 0 := by
    intro h0
    apply hb_ne
    exact mapDomainRingHom_injective k hι
      ((IsFractionRing.injective (AddMonoidAlgebra k V) (RationalGroupField k V))
        (by simpa using h0))
  have hmul_field :
      algebraMap (AddMonoidAlgebra k V) (RationalGroupField k V)
        (AddMonoidAlgebra.mapDomainRingHom k ι a) =
      algebraMap (AddMonoidAlgebra k V) (RationalGroupField k V)
        (AddMonoidAlgebra.single v (c : k) *
          AddMonoidAlgebra.mapDomainRingHom k ι b) := by
    rw [map_mul, algebraMap_single_eq_scalar_mul_monomial, ← hmap_f, hmap_div,
      div_mul_cancel₀ _ hbV_ne]
  have hmul_ring :
      AddMonoidAlgebra.mapDomainRingHom k ι a =
        AddMonoidAlgebra.single v (c : k) *
          AddMonoidAlgebra.mapDomainRingHom k ι b :=
    IsFractionRing.injective (AddMonoidAlgebra k V) (RationalGroupField k V) hmul_field
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hb_coeff_ne
  have hιg :
      ι g ∈ (AddMonoidAlgebra.mapDomainRingHom k ι b).coeff.support := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hι]
    exact Finsupp.mem_support_iff.mp hg
  have hvg_supp : v + ι g ∈ (AddMonoidAlgebra.mapDomainRingHom k ι a).coeff.support := by
    rw [hmul_ring]
    exact add_mem_support_single_mul c.ne_zero hιg
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain] at hvg_supp
  obtain ⟨g', _, hg'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hvg_supp)
  have hv : v = ι (g' - g) := by
    rw [map_sub, hg', add_sub_cancel_right]
  refine ⟨c, g' - g, ?_⟩
  apply Units.map_injective (rationalGroupFieldMap k hι).injective
  ext
  simpa [hv] using hmap_f

variable (k) in
/-- Specialization of Lemma 4.3 to an additive subgroup `H ≤ G`: the natural map
`Δ_k(H) →* Δ_k(G)` is injective. -/
theorem monomialDefectSubgroupMap_injective (H : AddSubgroup G) :
    Injective (monomialDefectMap k H.subtype_injective) :=
  monomialDefectMap_injective k H.subtype_injective

end Functoriality

end Papers.arxiv_2608_10381
