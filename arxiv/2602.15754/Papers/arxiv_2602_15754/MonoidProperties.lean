module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Data.ENat.Basic

/-!
# Restricted Finitary Power Monoids, Augmentations, and Semigroup Properties

This module formalizes the carriers and structural monoid properties introduced in Sections 1 and 2
of Salvatore Tringali, *Power monoids and their arithmetic: a survey* (`arXiv:2602.15754`),
building on `PowerSemigroup`, `FinPowerSemigroup`, `ReducedPowerMonoid`, and
`ReducedFinPowerMonoid`.

## Main declarations

- `Papers.arxiv_2602_15754.RestrictedFinPowerMonoid`: the restricted finitary power monoid
  $\mathcal{P}_{\mathrm{fin},\times}(M) = \{X \in \mathcal{P}_{\mathrm{fin}}(M) \mid
  X \cap M^\times \neq \emptyset\}$ of finite subsets containing a unit, with its monoid
  structure and canonical embeddings.
- `Papers.arxiv_2602_15754.powerSemigroup_eq_finPowerSemigroup_iff_finite`: equivalence between
  every non-empty subset being finite ($\mathcal{P}(S) = \mathcal{P}_{\mathrm{fin}}(S)$) and
  finiteness of $S$.
- `Papers.arxiv_2602_15754.finPowerSemigroupCongr`,
  `Papers.arxiv_2602_15754.finPowerSemigroupMulAutHom`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoidCongr`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoidMulAutHom`: functorial augmentation
  isomorphisms and injective automorphism embeddings for $\mathcal{P}_{\mathrm{fin}}(S)$ and
  $\mathcal{P}_{\mathrm{fin},\times}(M)$.
- `Papers.arxiv_2602_15754.IsUnitCancellative`,
  `Papers.arxiv_2602_15754.IsStronglyUnitCancellative`,
  `Papers.arxiv_2602_15754.IsAcyclicMonoid`, `Papers.arxiv_2602_15754.elemOrder`,
  `Papers.arxiv_2602_15754.IsTorsionFreeMonoid`, `Papers.arxiv_2602_15754.IsTorsionMonoid`,
  `Papers.arxiv_2602_15754.IsBreakableSemigroup`,
  `Papers.arxiv_2602_15754.IsLinearlyOrderableMonoid`: structural semigroup and monoid
  properties and their implication hierarchy.

## Source correspondence

- `sec_01.tex` (Section 1):
  - Large and finitary power semigroups (`PowerSemigroup`, `FinPowerSemigroup`) and
    `powerSemigroup_eq_finPowerSemigroup_iff_finite` ($\mathcal{P}(S) =
    \mathcal{P}_{\mathrm{fin}}(S)$ iff $S$ is finite).
  - Restricted and reduced finitary power monoids (`RestrictedFinPowerMonoid`,
    `ReducedFinPowerMonoid`, `RestrictedFinPowerMonoid.ofReducedFinPowerMonoid`).
  - Augmentation isomorphisms and injective canonical embeddings
    $\mathrm{Aut}(S) \hookrightarrow \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}}(S))$ and
    $\mathrm{Aut}(M) \hookrightarrow \mathrm{Aut}(\mathcal{P}_{\mathrm{fin},\times}(M))$
    (`finPowerSemigroupMulAutHom_injective`, `restrictedFinPowerMonoidMulAutHom_injective`,
    alongside `ReducedFinPowerMonoid.mulAutHom_injective`).
- `sec_02.tex` (Section 2):
  - `IsUnitCancellative`, `IsStronglyUnitCancellative`, `IsAcyclicMonoid`, `elemOrder`,
    `IsTorsionFreeMonoid`, `IsTorsionMonoid`, `IsBreakableSemigroup`,
    `IsLinearlyOrderableMonoid`, and implications `IsAcyclicMonoid.toIsUnitCancellative`,
    `IsUnitCancellative.toIsDedekindFiniteMonoid`, `IsUnitCancellative.toIsAcyclicMonoid`,
    `IsStronglyUnitCancellative.toIsUnitCancellative`,
    `IsAcyclicMonoid.toIsTorsionFreeMonoid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-! ### Large vs Finitary Power Semigroups and Augmentation -/

section PowerSemigroupAugmentation

/-- Every non-empty subset of a type `S` is finite if and only if `S` itself is finite,
corresponding to $\mathcal{P}(S) = \mathcal{P}_{\mathrm{fin}}(S)$. -/
theorem powerSemigroup_eq_finPowerSemigroup_iff_finite (S : Type*) :
    (∀ X : PowerSemigroup S, (X : Set S).Finite) ↔ Finite S := by
  constructor
  · intro h
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      have huniv : (Set.univ : Set S).Finite := h ⟨Set.univ, ⟨s, Set.mem_univ s⟩⟩
      exact Set.finite_univ_iff.mp huniv
    · rw [not_nonempty_iff] at hne
      infer_instance
  · intro _ X
    exact Set.toFinite (X : Set S)

/-- Pushforward semigroup homomorphism $\mathcal{P}_{\mathrm{fin}}(f)$ along a semigroup
homomorphism $f : H \to_n^* K$. -/
def finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) :
    FinPowerSemigroup H →ₙ* FinPowerSemigroup K where
  toFun X := ⟨f '' (X : Set H), X.coe_finite.image f, X.coe_nonempty.image f⟩
  map_mul' _ _ := Subtype.ext (Set.image_mul f)

/-- The underlying set of `finPowerSemigroupMap f X` is `f '' X`. -/
@[simp, grind =]
lemma coe_finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : FinPowerSemigroup H) : (finPowerSemigroupMap f X : Set K) = f '' (X : Set H) := rfl

/-- Applying `finPowerSemigroupMap f` to a singleton yields the singleton of the image. -/
@[simp, grind =]
lemma finPowerSemigroupMap_singleton {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) (a : H) :
    finPowerSemigroupMap f (FinPowerSemigroup.singleton a) =
      FinPowerSemigroup.singleton (f a) := by
  ext y
  change y ∈ f '' ({a} : Set H) ↔ y = f a
  simp

/-- Functorial semigroup isomorphism $\mathcal{P}_{\mathrm{fin}}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}}(K)$ induced by a multiplicative equivalence $e : H \simeq^* K$. -/
def finPowerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (e : H ≃* K) :
    FinPowerSemigroup H ≃* FinPowerSemigroup K where
  toFun := finPowerSemigroupMap e.toMulHom
  invFun := finPowerSemigroupMap e.symm.toMulHom
  left_inv X := Subtype.ext (e.toEquiv.symm_image_image X)
  right_inv Y := Subtype.ext (e.toEquiv.image_symm_image Y)
  map_mul' := map_mul (finPowerSemigroupMap e.toMulHom)

/-- Evaluating `finPowerSemigroupCongr e` on a singleton yields the singleton of `e a`. -/
@[simp, grind =]
lemma finPowerSemigroupCongr_singleton {H K : Type*} [Mul H] [Mul K] (e : H ≃* K) (a : H) :
    finPowerSemigroupCongr e (FinPowerSemigroup.singleton a) =
      FinPowerSemigroup.singleton (e a) :=
  finPowerSemigroupMap_singleton e.toMulHom a

/-- Canonical augmentation group homomorphism $\mathrm{Aut}(S) \to^*
\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}}(S))$ sending an automorphism to its image action. -/
def finPowerSemigroupMulAutHom {S : Type*} [Mul S] :
    MulAut S →* MulAut (FinPowerSemigroup S) where
  toFun := finPowerSemigroupCongr
  map_one' := MulEquiv.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)
  map_mul' e₁ e₂ := MulEquiv.ext fun _ ↦
    SetLike.coe_injective (Set.image_image e₁ e₂ _).symm

/-- The canonical augmentation embedding $\mathrm{Aut}(S) \hookrightarrow
\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}}(S))$ is injective. -/
theorem finPowerSemigroupMulAutHom_injective {S : Type*} [Mul S] :
    Function.Injective (finPowerSemigroupMulAutHom (S := S)) := by
  intro e₁ e₂ h
  ext a
  have hsing :
      finPowerSemigroupCongr e₁ (FinPowerSemigroup.singleton a) =
        finPowerSemigroupCongr e₂ (FinPowerSemigroup.singleton a) :=
    DFunLike.congr_fun h (FinPowerSemigroup.singleton a)
  rw [finPowerSemigroupCongr_singleton, finPowerSemigroupCongr_singleton,
    FinPowerSemigroup.singleton_inj] at hsing
  exact hsing

end PowerSemigroupAugmentation

/-! ### Restricted Finitary Power Monoid -/

section RestrictedFinPowerMonoid

/-- The restricted finitary power monoid $\mathcal{P}_{\mathrm{fin},\times}(M)$ of a monoid $M$,
consisting of all non-empty finite subsets $X \subseteq M$ that contain at least one unit of $M$. -/
def RestrictedFinPowerMonoid (M : Type*) [Monoid M] : Type _ :=
  {X : Set M // X.Finite ∧ ∃ x ∈ X, IsUnit x}

namespace RestrictedFinPowerMonoid

variable {M : Type*} [Monoid M]

/-- Definitional unfolding of `RestrictedFinPowerMonoid`. -/
lemma restrictedFinPowerMonoid_def :
    RestrictedFinPowerMonoid M = {X : Set M // X.Finite ∧ ∃ x ∈ X, IsUnit x} := rfl

instance instSetLike : SetLike (RestrictedFinPowerMonoid M) M :=
  ⟨Subtype.val, Subtype.val_injective⟩

instance instPartialOrder : PartialOrder (RestrictedFinPowerMonoid M) :=
  .ofSetLike (RestrictedFinPowerMonoid M)

/-- Two elements of `RestrictedFinPowerMonoid M` are equal iff they have the same elements. -/
@[ext]
lemma ext {X Y : RestrictedFinPowerMonoid M} (h : ∀ x : M, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The underlying subset of any element of `RestrictedFinPowerMonoid M` is finite. -/
lemma coe_finite (X : RestrictedFinPowerMonoid M) : (X : Set M).Finite :=
  X.2.1

/-- Every element of `RestrictedFinPowerMonoid M` contains a unit of `M`. -/
lemma exists_isUnit (X : RestrictedFinPowerMonoid M) : ∃ x ∈ X, IsUnit x :=
  X.2.2

/-- The underlying subset of any element of `RestrictedFinPowerMonoid M` is non-empty. -/
lemma coe_nonempty (X : RestrictedFinPowerMonoid M) : (X : Set M).Nonempty :=
  let ⟨x, hx, _⟩ := X.exists_isUnit
  ⟨x, hx⟩

instance instOne : One (RestrictedFinPowerMonoid M) where
  one := ⟨{1}, Set.finite_singleton 1, ⟨1, Set.mem_singleton 1, isUnit_one⟩⟩

/-- The underlying set of `1 : RestrictedFinPowerMonoid M` is `{1}`. -/
@[simp, grind =]
lemma coe_one : ((1 : RestrictedFinPowerMonoid M) : Set M) = {1} := rfl

/-- Membership in `1 : RestrictedFinPowerMonoid M` holds iff the element equals `1`. -/
@[simp, grind =]
lemma mem_one_iff {x : M} : x ∈ (1 : RestrictedFinPowerMonoid M) ↔ x = 1 :=
  Set.mem_singleton_iff

instance instInhabited : Inhabited (RestrictedFinPowerMonoid M) := ⟨1⟩

instance instMul : Mul (RestrictedFinPowerMonoid M) where
  mul X Y :=
    ⟨(X : Set M) * (Y : Set M), X.coe_finite.mul Y.coe_finite, by
      obtain ⟨u, huX, hu⟩ := X.exists_isUnit
      obtain ⟨v, hvY, hv⟩ := Y.exists_isUnit
      exact ⟨u * v, Set.mul_mem_mul huX hvY, hu.mul hv⟩⟩

/-- The underlying set of a product in `RestrictedFinPowerMonoid M` is the pointwise product. -/
@[simp, grind =]
lemma coe_mul (X Y : RestrictedFinPowerMonoid M) :
    ((X * Y : RestrictedFinPowerMonoid M) : Set M) = (X : Set M) * (Y : Set M) := rfl

/-- Membership in a pointwise product `X * Y` in `RestrictedFinPowerMonoid M`. -/
@[simp, grind =]
lemma mem_mul {X Y : RestrictedFinPowerMonoid M} {z : M} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

instance instMonoid : Monoid (RestrictedFinPowerMonoid M) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set M) Y Z)
  one_mul X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, mul_one])

instance instCommMonoid {N : Type*} [CommMonoid N] : CommMonoid (RestrictedFinPowerMonoid N) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set N) Y)

/-- The underlying set of `X ^ n` in `RestrictedFinPowerMonoid M` is the `n`-fold pointwise
power. -/
@[simp, grind =]
lemma coe_pow (X : RestrictedFinPowerMonoid M) (n : ℕ) :
    ((X ^ n : RestrictedFinPowerMonoid M) : Set M) = (X : Set M) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, coe_one, Set.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

/-- The elementary two-element set `{u, x}` in `RestrictedFinPowerMonoid M` for a unit `u`. -/
def pairUnit (u : Mˣ) (x : M) : RestrictedFinPowerMonoid M :=
  ⟨{(u : M), x}, (Set.finite_singleton x).insert (u : M),
    ⟨(u : M), Set.mem_insert (u : M) {x}, u.isUnit⟩⟩

/-- The underlying set of `pairUnit u x` is `{(u : M), x}`. -/
@[simp, grind =]
lemma coe_pairUnit (u : Mˣ) (x : M) : (pairUnit u x : Set M) = {(u : M), x} := rfl

/-- Membership in `pairUnit u x` holds iff the element is `(u : M)` or `x`. -/
@[simp, grind =]
lemma mem_pairUnit_iff {u : Mˣ} {x y : M} : y ∈ pairUnit u x ↔ y = (u : M) ∨ y = x :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- Canonical semigroup embedding of `RestrictedFinPowerMonoid M` into `FinPowerSemigroup M`. -/
def toFinPowerSemigroup : RestrictedFinPowerMonoid M →ₙ* FinPowerSemigroup M where
  toFun X := ⟨X.1, X.coe_finite, X.coe_nonempty⟩
  map_mul' _ _ := rfl

/-- The underlying set of `toFinPowerSemigroup X` equals `(X : Set M)`. -/
@[simp, grind =]
lemma coe_toFinPowerSemigroup (X : RestrictedFinPowerMonoid M) :
    (toFinPowerSemigroup X : Set M) = X := rfl

/-- The canonical map `RestrictedFinPowerMonoid.toFinPowerSemigroup` is injective. -/
lemma toFinPowerSemigroup_injective :
    Function.Injective (toFinPowerSemigroup (M := M)) :=
  fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.mp h x

/-- Canonical monoid embedding of `ReducedFinPowerMonoid M` into `RestrictedFinPowerMonoid M`. -/
def ofReducedFinPowerMonoid : ReducedFinPowerMonoid M →* RestrictedFinPowerMonoid M where
  toFun X := ⟨X.1, X.coe_finite, ⟨1, X.one_mem, isUnit_one⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The underlying set of `ofReducedFinPowerMonoid X` equals `(X : Set M)`. -/
@[simp, grind =]
lemma coe_ofReducedFinPowerMonoid (X : ReducedFinPowerMonoid M) :
    (ofReducedFinPowerMonoid X : Set M) = X := rfl

/-- The canonical map `RestrictedFinPowerMonoid.ofReducedFinPowerMonoid` is injective. -/
lemma ofReducedFinPowerMonoid_injective :
    Function.Injective (ofReducedFinPowerMonoid (M := M)) :=
  fun _ _ h ↦ ReducedFinPowerMonoid.ext fun x ↦ SetLike.ext_iff.mp h x

/-- Left and right translation of `X : RestrictedFinPowerMonoid M` by units `u, v : Mˣ`. -/
def unitMul (u v : Mˣ) (X : RestrictedFinPowerMonoid M) : RestrictedFinPowerMonoid M :=
  ⟨{(u : M)} * (X : Set M) * {(v : M)},
    ((Set.finite_singleton (u : M)).mul X.coe_finite).mul (Set.finite_singleton (v : M)), by
      obtain ⟨w, hwX, hw⟩ := X.exists_isUnit
      refine ⟨(u : M) * w * (v : M), ?_, (u.isUnit.mul hw).mul v.isUnit⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton _) hwX) (Set.mem_singleton _)⟩

/-- Membership in `unitMul u v X`. -/
@[simp, grind =]
lemma mem_unitMul_iff {u v : Mˣ} {X : RestrictedFinPowerMonoid M} {y : M} :
    y ∈ unitMul u v X ↔ ∃ x ∈ X, (u : M) * x * (v : M) = y := by
  change y ∈ ({(u : M)} * (X : Set M) * {(v : M)}) ↔ _
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl, x, hx, rfl⟩, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : M) * x, ⟨(u : M), rfl, x, hx, rfl⟩, (v : M), rfl, rfl⟩

/-- `unitMul u v X` equals `pairUnit u u * X * pairUnit v v`. -/
lemma unitMul_eq_mul (u v : Mˣ) (X : RestrictedFinPowerMonoid M) :
    unitMul u v X = pairUnit u u * X * pairUnit v v := by
  ext y
  simp [mem_unitMul_iff, mem_mul, mem_pairUnit_iff]

/-- Inverse cancellation on `unitMul`: `unitMul u⁻¹ v⁻¹ (unitMul u v X) = X`. -/
@[simp]
lemma unitMul_inv_cancel (u v : Mˣ) (X : RestrictedFinPowerMonoid M) :
    unitMul u⁻¹ v⁻¹ (unitMul u v X) = X := by
  ext y
  simp only [mem_unitMul_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have h' : x = y := by
      calc x = ((u⁻¹ : Mˣ) : M) * ((u : M) * x * (v : M)) * ((v⁻¹ : Mˣ) : M) := by
            simp [mul_assoc]
        _ = y := h
    exact h' ▸ hx
  · intro hy
    refine ⟨(u : M) * y * (v : M), ⟨y, hy, rfl⟩, ?_⟩
    simp [mul_assoc]

/-- `unitMul u v` preserves set cardinality. -/
lemma ncard_unitMul (u v : Mˣ) (X : RestrictedFinPowerMonoid M) :
    (unitMul u v X : Set M).ncard = (X : Set M).ncard := by
  have hset : (unitMul u v X : Set M) = (fun x : M ↦ (u : M) * x * (v : M)) '' (X : Set M) := by
    ext y
    simp [mem_unitMul_iff]
  rw [hset]
  refine Set.ncard_image_of_injective _ ?_
  intro x₁ x₂ h
  have h1 : (u : M) * x₁ = (u : M) * x₂ := v.mul_left_inj.mp (by simpa [mul_assoc] using h)
  exact u.mul_right_inj.mp h1

/-- Functorial isomorphism $\mathcal{P}_{\mathrm{fin},\times}(H) \simeq^*
\mathcal{P}_{\mathrm{fin},\times}(K)$ induced by a monoid equivalence $e : H \simeq^* K$. -/
def congr {H K : Type*} [Monoid H] [Monoid K] (e : H ≃* K) :
    RestrictedFinPowerMonoid H ≃* RestrictedFinPowerMonoid K where
  toFun X :=
    ⟨e '' (X : Set H), X.coe_finite.image e, by
      obtain ⟨u, huX, hu⟩ := X.exists_isUnit
      exact ⟨e u, ⟨u, huX, rfl⟩, hu.map e⟩⟩
  invFun Y :=
    ⟨e.symm '' (Y : Set K), Y.coe_finite.image e.symm, by
      obtain ⟨v, hvY, hv⟩ := Y.exists_isUnit
      exact ⟨e.symm v, ⟨v, hvY, rfl⟩, hv.map e.symm⟩⟩
  left_inv X := Subtype.ext (e.toEquiv.symm_image_image X)
  right_inv Y := Subtype.ext (e.toEquiv.image_symm_image Y)
  map_mul' _ _ := Subtype.ext (Set.image_mul e)

/-- Evaluating `congr e` on `pairUnit 1 a` yields `pairUnit 1 (e a)`. -/
@[simp, grind =]
lemma congr_pairUnit_one {H K : Type*} [Monoid H] [Monoid K] (e : H ≃* K) (a : H) :
    congr e (pairUnit 1 a) = pairUnit 1 (e a) := by
  ext y
  change y ∈ e '' (pairUnit (1 : Hˣ) a : Set H) ↔ y ∈ pairUnit (1 : Kˣ) (e a)
  simp only [coe_pairUnit, Units.val_one, Set.mem_image, mem_pairUnit_iff]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact Or.inl (map_one e)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, map_one e⟩
    · exact ⟨a, Or.inr rfl, rfl⟩

/-- Canonical augmentation group homomorphism $\mathrm{Aut}(M) \to^*
\mathrm{Aut}(\mathcal{P}_{\mathrm{fin},\times}(M))$. -/
def mulAutHom : MulAut M →* MulAut (RestrictedFinPowerMonoid M) where
  toFun := congr
  map_one' := MulEquiv.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)
  map_mul' e₁ e₂ := MulEquiv.ext fun _ ↦ SetLike.coe_injective (Set.image_image e₁ e₂ _).symm

/-- The canonical augmentation embedding $\mathrm{Aut}(M) \hookrightarrow
\mathrm{Aut}(\mathcal{P}_{\mathrm{fin},\times}(M))$ is injective. -/
theorem mulAutHom_injective : Function.Injective (mulAutHom (M := M)) := by
  intro e₁ e₂ h
  ext a
  have hpair : congr e₁ (pairUnit (1 : Mˣ) a) = congr e₂ (pairUnit (1 : Mˣ) a) :=
    DFunLike.congr_fun h (pairUnit (1 : Mˣ) a)
  rw [congr_pairUnit_one, congr_pairUnit_one] at hpair
  by_cases ha : e₁ a = 1
  · have hmem : e₂ a ∈ pairUnit (1 : Mˣ) 1 := by
      have : e₂ a ∈ pairUnit (1 : Mˣ) (e₂ a) := mem_pairUnit_iff.mpr (Or.inr rfl)
      rw [← hpair, ha] at this
      exact this
    rcases mem_pairUnit_iff.mp hmem with h1 | h1
    · exact ha.trans h1.symm
    · exact ha.trans h1.symm
  · have hmem : e₁ a ∈ pairUnit (1 : Mˣ) (e₂ a) := by
      rw [← hpair]
      exact mem_pairUnit_iff.mpr (Or.inr rfl)
    rcases mem_pairUnit_iff.mp hmem with h1 | h2
    · exact False.elim (ha h1)
    · exact h2

end RestrictedFinPowerMonoid

end RestrictedFinPowerMonoid

/-! ### Semigroup and Monoid Structural Properties -/

section MonoidProperties

/-- A monoid $M$ is *unit-cancellative* if $xy \neq x$ and $yx \neq x$ for all $x, y \in M$
with $y$ a non-unit. -/
class IsUnitCancellative (M : Type*) [Monoid M] : Prop where
  /-- Right multiplication by a non-unit has no fixed points. -/
  mul_right_ne_self : ∀ x y : M, ¬IsUnit y → x * y ≠ x
  /-- Left multiplication by a non-unit has no fixed points. -/
  mul_left_ne_self : ∀ x y : M, ¬IsUnit y → y * x ≠ x

/-- A monoid $M$ is *strongly unit-cancellative* if $xy \neq x$ and $yx \neq x$ for all
$x, y \in M$ with $y \neq 1$. -/
class IsStronglyUnitCancellative (M : Type*) [Monoid M] : Prop where
  /-- Right multiplication by a non-identity element has no fixed points. -/
  mul_right_ne_self_of_ne_one : ∀ x y : M, y ≠ 1 → x * y ≠ x
  /-- Left multiplication by a non-identity element has no fixed points. -/
  mul_left_ne_self_of_ne_one : ∀ x y : M, y ≠ 1 → y * x ≠ x

/-- A monoid $M$ is *acyclic* if $uxv \neq x$ for all $u, v, x \in M$ whenever $u$ or $v$ is a
non-unit. -/
class IsAcyclicMonoid (M : Type*) [Monoid M] : Prop where
  /-- Two-sided multiplication by at least one non-unit has no fixed points. -/
  mul_mul_ne_self : ∀ u v x : M, (¬IsUnit u ∨ ¬IsUnit v) → u * x * v ≠ x

/-- Every strongly unit-cancellative monoid is unit-cancellative. -/
instance (priority := 100) IsStronglyUnitCancellative.toIsUnitCancellative
    (M : Type*) [Monoid M] [IsStronglyUnitCancellative M] : IsUnitCancellative M where
  mul_right_ne_self x y hy :=
    IsStronglyUnitCancellative.mul_right_ne_self_of_ne_one x y fun h ↦ hy (h ▸ isUnit_one)
  mul_left_ne_self x y hy :=
    IsStronglyUnitCancellative.mul_left_ne_self_of_ne_one x y fun h ↦ hy (h ▸ isUnit_one)

/-- A unit-cancellative monoid with trivial unit group is strongly unit-cancellative. -/
theorem IsUnitCancellative.toIsStronglyUnitCancellative
    (M : Type*) [Monoid M] [IsUnitCancellative M] [Subsingleton Mˣ] :
    IsStronglyUnitCancellative M where
  mul_right_ne_self_of_ne_one x y hy :=
    IsUnitCancellative.mul_right_ne_self x y fun hu ↦ by
      obtain ⟨u, rfl⟩ := hu
      exact hy (congrArg Units.val (Subsingleton.elim u 1))
  mul_left_ne_self_of_ne_one x y hy :=
    IsUnitCancellative.mul_left_ne_self x y fun hu ↦ by
      obtain ⟨u, rfl⟩ := hu
      exact hy (congrArg Units.val (Subsingleton.elim u 1))

/-- Every acyclic monoid is unit-cancellative. -/
instance (priority := 100) IsAcyclicMonoid.toIsUnitCancellative
    (M : Type*) [Monoid M] [IsAcyclicMonoid M] : IsUnitCancellative M where
  mul_right_ne_self x y hy := by
    have h := IsAcyclicMonoid.mul_mul_ne_self 1 y x (Or.inr hy)
    rwa [one_mul] at h
  mul_left_ne_self x y hy := by
    have h := IsAcyclicMonoid.mul_mul_ne_self y 1 x (Or.inl hy)
    rwa [mul_one] at h

/-- In a commutative monoid, unit-cancellativity implies acyclicity. -/
theorem IsUnitCancellative.toIsAcyclicMonoid
    (M : Type*) [CommMonoid M] [IsUnitCancellative M] : IsAcyclicMonoid M where
  mul_mul_ne_self u v x huv heq := by
    have hcomm : x * (u * v) = x := by
      calc x * (u * v) = u * x * v := by ac_rfl
        _ = x := heq
    have huv_unit : IsUnit (u * v) := by
      by_contra hnot
      exact IsUnitCancellative.mul_right_ne_self x (u * v) hnot hcomm
    rcases huv with hu | hv
    · exact hu (isUnit_of_mul_isUnit_left huv_unit)
    · exact hv (isUnit_of_mul_isUnit_right huv_unit)

/-- Every unit-cancellative monoid is Dedekind-finite. -/
instance (priority := 100) IsUnitCancellative.toIsDedekindFiniteMonoid
    (M : Type*) [Monoid M] [IsUnitCancellative M] : IsDedekindFiniteMonoid M where
  mul_eq_one_symm {x y} hxy := by
    have hyx_idem : (y * x) * (y * x) = y * x := by
      calc (y * x) * (y * x) = y * (x * y) * x := by simp [mul_assoc]
        _ = y * x := by rw [hxy, mul_one]
    have hyx_unit : IsUnit (y * x) := by
      by_contra hnot
      exact IsUnitCancellative.mul_right_ne_self (y * x) (y * x) hnot hyx_idem
    obtain ⟨w, hw⟩ := hyx_unit
    have hw_sq : (w : M) * (w : M) = (w : M) * 1 := by
      rw [mul_one, hw]
      exact hyx_idem
    exact hw.symm.trans (w.mul_right_inj.mp hw_sq)

/-- The order of an element $x$ in a monoid $M$, defined as the cardinality of $\{x^k : k \in
\mathbb{N}\}$ if this set is finite, and $\top$ ($\infty$) otherwise. -/
noncomputable def elemOrder {M : Type*} [Monoid M] (x : M) : ℕ∞ :=
  (Set.range (fun k : ℕ ↦ x ^ k)).encard

/-- An element $x \in M$ has finite order iff $\{x^k : k \in \mathbb{N}\}$ is finite. -/
lemma elemOrder_ne_top_iff {M : Type*} [Monoid M] {x : M} :
    elemOrder x ≠ ⊤ ↔ (Set.range (fun k : ℕ ↦ x ^ k)).Finite :=
  Set.encard_ne_top_iff

/-- A monoid $M$ is *torsion-free* if the only element of finite order is `1`. -/
class IsTorsionFreeMonoid (M : Type*) [Monoid M] : Prop where
  /-- Every element with finite power orbit equals `1`. -/
  eq_one_of_finite_range_pow : ∀ x : M, (Set.range (fun k : ℕ ↦ x ^ k)).Finite → x = 1

/-- A monoid $M$ is *torsion* if every element has finite order. -/
class IsTorsionMonoid (M : Type*) [Monoid M] : Prop where
  /-- Every element has finite power orbit. -/
  finite_range_pow : ∀ x : M, (Set.range (fun k : ℕ ↦ x ^ k)).Finite

/-- An acyclic monoid with trivial unit group is torsion-free. -/
theorem IsAcyclicMonoid.toIsTorsionFreeMonoid
    (M : Type*) [Monoid M] [IsAcyclicMonoid M] [Subsingleton Mˣ] :
    IsTorsionFreeMonoid M where
  eq_one_of_finite_range_pow x hfin := by
    by_contra hx1
    have hnot_unit : ¬IsUnit x := fun hu ↦ by
      obtain ⟨u, rfl⟩ := hu
      exact hx1 (congrArg Units.val (Subsingleton.elim u 1))
    have hnot_inj : ¬Function.Injective (fun k : ℕ ↦ x ^ k) :=
      fun hinj ↦ Set.infinite_range_of_injective hinj hfin
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hnot_inj
    suffices hlt_imp : ∀ a b : ℕ, a < b → x ^ a = x ^ b → False by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact hlt_imp m n hlt hmn_eq
      · exact hmn_ne rfl
      · exact hlt_imp n m hgt hmn_eq.symm
    intro a b hlt hab
    have hdecomp : x ^ b = x ^ a * x ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hpow_not_unit : ¬IsUnit (x ^ (b - a)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      rw [hd, pow_succ]
      intro hu
      exact hnot_unit (isUnit_of_mul_isUnit_right hu)
    exact IsUnitCancellative.mul_right_ne_self (x ^ a) (x ^ (b - a)) hpow_not_unit
      (hdecomp.symm.trans hab.symm)

/-- A semigroup $S$ is *breakable* if $xy = x$ or $xy = y$ for all $x, y \in S$. -/
class IsBreakableSemigroup (S : Type*) [Mul S] : Prop where
  /-- Every product of two elements equals one of the two factors. -/
  mul_eq_left_or_right : ∀ x y : S, x * y = x ∨ x * y = y

/-- A monoid $M$ is *linearly orderable* if it admits a linear order strictly compatible with
left and right multiplication. -/
def IsLinearlyOrderableMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ ord : LinearOrder M, ∀ a b u v : M, ord.lt a b → ord.lt (u * a * v) (u * b * v)

end MonoidProperties

end Papers.arxiv_2602_15754
