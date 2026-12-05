module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuolin Liu, Salvatore Tringali,
   "Kobayashi's problem for power semigroups of inverse semigroups", arXiv:2610.29525,
   https://arxiv.org/abs/2610.29525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Localizer.Basic
public import PaperLib.GroupTheory.Semigroup.Localizer.PowerStructure
public import PaperLib.GroupTheory.Semigroup.Localizer.Witnesses

import Mathlib.Tactic.FinCases

/-!
# Localizers and Global Determination for Power Semigroups (Sections 1–3)

This module formalizes Sections 1–3 of Shuolin Liu and Salvatore Tringali, *"Kobayashi's problem
for power semigroups of inverse semigroups"* (`arXiv:2610.29525`), in Lean with standard Lean
axioms:

1. **Augmentations and global determination (Sections 1–2)**:
   - `augmentation` and `finAugmentation`: the induced isomorphisms
     $\mathcal{P}(H) \simeq^\ast \mathcal{P}(K)$ and
     $\mathcal{P}_{\mathrm{fin}}(H) \simeq^\ast \mathcal{P}_{\mathrm{fin}}(K)$ associated to a
     semigroup isomorphism $\phi : H \simeq^\ast K$, together with compatibility
     `finAugmentation_toPowerSemigroup` under `FinPowerSemigroup.toPowerSemigroup`.
   - `IsGloballyDetermined`, `IsStronglyGloballyDetermined`, `IsFinitaryGloballyDetermined`, and
     `IsFinitaryStronglyGloballyDetermined`: Tamura–Shafer and Kobayashi determination predicates
     for semigroup classes, characterizations via `Set.MapsTo`
     (`isStronglyGloballyDetermined_iff_mapsTo`, `isFinitaryStronglyGloballyDetermined_iff_mapsTo`),
     and implications from strong to ordinary global determination.
   - `IsHereditary` and `IsUnionClosed`, instantiated for both $\mathcal{P}(S)$
     (`powerSemigroup_isHereditary`, `powerSemigroup_isUnionClosed`) and
     $\mathcal{P}_{\mathrm{fin}}(S)$ (`finPowerSemigroup_isHereditary`,
     `finPowerSemigroup_isUnionClosed`).

2. **Semigroup and power-semigroup localizers (Section 3)**:
   - Definition 3.1: left, right, and two-sided localizers (`lLoc`, `rLoc`, `Loc`), fixed-point
     sets (`lFix`, `rFix`, `Fix`), singleton-gauge reduction (`lLoc_singleton_eq_lFix`,
     `rLoc_singleton_eq_rFix`, `Loc_singleton_eq_Fix`), constant-gauge formula (`lLoc_const_eq`),
     and total-gauge characterizations (`mem_lLoc_total_iff`, `mem_rLoc_total_iff`,
     `mem_Loc_total_iff`).
   - Proposition 3.2 (`iso_preserve_lLoc`, `iso_preserve_rLoc`, `iso_preserve_Loc`): isomorphism
     equivariance of localizers under transported gauges.
   - Proposition 3.3 (`prop_localizer_and_inclusion`, `prop_localizer_and_inclusion_right`) and
     Remark 3.4 (`rem_two_gauge_functions_eq`, `rem_two_gauge_functions_mono`, and right/two-sided
     variants): absorption under idempotents and gauge evaluation/antitonicity.
   - Proposition 3.5 and Corollary 3.6 (`prop_localizer_and_inclusion_hereditary`,
     `cor_localizer_and_inclusion_hereditary`, and right/two-sided variants): hereditariness of
     localizers at idempotents.
   - Section 3 Examples (`example_non_union_closed_localizer`,
     `example_non_monotone_gauge_localizer`): literal witnesses on the full transformation monoid
     $\mathrm{End}(\mathrm{Fin}\ 3)$ and the $3$-element $\min$-semilattice on $\mathrm{Fin}\ 3$,
     alongside `exists_not_isHereditary_lLoc_not_unionClosed` and
     `exists_not_isHereditary_lLoc_nonmonotone`.
   - Propositions 3.8 and 3.10 and Corollaries 3.9 and 3.11 (`prop_key_property_of_left_localizers`,
     `prop_key_property_of_right_localizers`, `cor_key_property_of_left_localizers`,
     `cor_key_property_of_right_localizers`, `prop_key_property_of_localizers`,
     `cor_key_property_of_localizers`, plus specializations
     `cor_key_property_of_localizers_powerSemigroup`,
     `cor_key_property_of_localizers_finPowerSemigroup`, and
     `cor_key_property_of_localizers_downset`): right-zero/left-zero band rigidity and singleton
     idempotent collapse.
   - Lemma 3.12 (`lem_uniqueness_of_localizing_idempotent`): uniqueness of a localizing
     singleton idempotent.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29525

open scoped Pointwise

/-! ### Sections 1–2: Augmentations, Global Determination, and Families -/

section AugmentationAndDetermination

universe u

/-- The augmentation `PowerSemigroup H ≃* PowerSemigroup K` of a multiplicative isomorphism
`φ : H ≃* K`, mapping `X` to `φ '' X`. -/
def augmentation {H K : Type*} [Mul H] [Mul K] (φ : H ≃* K) :
    PowerSemigroup H ≃* PowerSemigroup K where
  toFun X := ⟨φ '' (X : Set H), X.coe_nonempty.image φ⟩
  invFun Y := ⟨φ.symm '' (Y : Set K), Y.coe_nonempty.image φ.symm⟩
  left_inv X := SetLike.coe_injective
    ((Set.image_comp φ.symm φ (X : Set H)).symm.trans (by simp))
  right_inv Y := SetLike.coe_injective
    ((Set.image_comp φ φ.symm (Y : Set K)).symm.trans (by simp))
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul φ)

lemma augmentation_def {H K : Type*} [Mul H] [Mul K] (φ : H ≃* K) (X : PowerSemigroup H) :
    augmentation φ X = ⟨φ '' (X : Set H), X.coe_nonempty.image φ⟩ := rfl

@[simp, grind =] lemma coe_augmentation {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) (X : PowerSemigroup H) :
    (augmentation φ X : Set K) = φ '' (X : Set H) := rfl

@[simp, grind =] lemma mem_augmentation {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) {X : PowerSemigroup H} {y : K} :
    y ∈ augmentation φ X ↔ φ.symm y ∈ X :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (φ.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩

@[simp, grind =] lemma augmentation_singleton {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) (a : H) :
    augmentation φ (PowerSemigroup.singleton a) = PowerSemigroup.singleton (φ a) :=
  SetLike.coe_injective Set.image_singleton

/-- The finitary augmentation `FinPowerSemigroup H ≃* FinPowerSemigroup K` induced by a
multiplicative isomorphism `φ : H ≃* K`. -/
def finAugmentation {H K : Type*} [Mul H] [Mul K] (φ : H ≃* K) :
    FinPowerSemigroup H ≃* FinPowerSemigroup K where
  toFun X := ⟨φ '' (X : Set H), X.coe_finite.image φ, X.coe_nonempty.image φ⟩
  invFun Y := ⟨φ.symm '' (Y : Set K), Y.coe_finite.image φ.symm, Y.coe_nonempty.image φ.symm⟩
  left_inv X := SetLike.coe_injective
    ((Set.image_comp φ.symm φ (X : Set H)).symm.trans (by simp))
  right_inv Y := SetLike.coe_injective
    ((Set.image_comp φ φ.symm (Y : Set K)).symm.trans (by simp))
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul φ)

lemma finAugmentation_def {H K : Type*} [Mul H] [Mul K] (φ : H ≃* K)
    (X : FinPowerSemigroup H) :
    finAugmentation φ X =
      ⟨φ '' (X : Set H), X.coe_finite.image φ, X.coe_nonempty.image φ⟩ := rfl

@[simp, grind =] lemma coe_finAugmentation {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) (X : FinPowerSemigroup H) :
    (finAugmentation φ X : Set K) = φ '' (X : Set H) := rfl

@[simp, grind =] lemma mem_finAugmentation {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) {X : FinPowerSemigroup H} {y : K} :
    y ∈ finAugmentation φ X ↔ φ.symm y ∈ X := by
  rw [← SetLike.mem_coe, coe_finAugmentation, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (φ.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩

@[simp, grind =] lemma finAugmentation_singleton {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) (a : H) :
    finAugmentation φ (FinPowerSemigroup.singleton a) = FinPowerSemigroup.singleton (φ a) :=
  SetLike.coe_injective Set.image_singleton

/-- Compatibility of `finAugmentation` with `FinPowerSemigroup.toPowerSemigroup`. -/
@[simp, grind =] theorem finAugmentation_toPowerSemigroup {H K : Type*} [Mul H] [Mul K]
    (φ : H ≃* K) (X : FinPowerSemigroup H) :
    FinPowerSemigroup.toPowerSemigroup (finAugmentation φ X) =
      augmentation φ (FinPowerSemigroup.toPowerSemigroup X) := rfl

/-- A class `O` of semigroups is *globally determined* if any isomorphism between the large
power semigroups of two members of `O` implies an isomorphism between the semigroups
themselves. -/
def IsGloballyDetermined (O : ∀ (S : Type u) [Semigroup S], Prop) : Prop :=
  ∀ {H K : Type u} [Semigroup H] [Semigroup K],
    O H → O K → Nonempty (PowerSemigroup H ≃* PowerSemigroup K) → Nonempty (H ≃* K)

lemma isGloballyDetermined_def (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsGloballyDetermined O =
      (∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → Nonempty (PowerSemigroup H ≃* PowerSemigroup K) → Nonempty (H ≃* K)) := rfl

@[simp, grind =] theorem isGloballyDetermined_iff (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → Nonempty (PowerSemigroup H ≃* PowerSemigroup K) → Nonempty (H ≃* K) := Iff.rfl

/-- A class `O` of semigroups is *strongly globally determined* if every isomorphism between
the large power semigroups of two members of `O` maps singletons bijectively onto
singletons. -/
def IsStronglyGloballyDetermined (O : ∀ (S : Type u) [Semigroup S], Prop) : Prop :=
  ∀ {H K : Type u} [Semigroup H] [Semigroup K],
    O H → O K → ∀ Φ : PowerSemigroup H ≃* PowerSemigroup K,
      Set.BijOn Φ (Set.range PowerSemigroup.singleton) (Set.range PowerSemigroup.singleton)

lemma isStronglyGloballyDetermined_def (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsStronglyGloballyDetermined O =
      (∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : PowerSemigroup H ≃* PowerSemigroup K,
          Set.BijOn Φ (Set.range PowerSemigroup.singleton)
            (Set.range PowerSemigroup.singleton)) := rfl

@[simp, grind =] theorem isStronglyGloballyDetermined_iff
    (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsStronglyGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : PowerSemigroup H ≃* PowerSemigroup K,
          Set.BijOn Φ (Set.range PowerSemigroup.singleton)
            (Set.range PowerSemigroup.singleton) := Iff.rfl

/-- A class `O` of semigroups is *finitary globally determined* if any isomorphism between the
finitary power semigroups of two members of `O` implies an isomorphism between the semigroups
themselves. -/
def IsFinitaryGloballyDetermined (O : ∀ (S : Type u) [Semigroup S], Prop) : Prop :=
  ∀ {H K : Type u} [Semigroup H] [Semigroup K],
    O H → O K → Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) → Nonempty (H ≃* K)

lemma isFinitaryGloballyDetermined_def (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsFinitaryGloballyDetermined O =
      (∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) →
          Nonempty (H ≃* K)) := rfl

@[simp, grind =] theorem isFinitaryGloballyDetermined_iff
    (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsFinitaryGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) →
          Nonempty (H ≃* K) := Iff.rfl

/-- A class `O` of semigroups is *finitary strongly globally determined* if every isomorphism
between the finitary power semigroups of two members of `O` maps singletons bijectively onto
singletons. -/
def IsFinitaryStronglyGloballyDetermined (O : ∀ (S : Type u) [Semigroup S], Prop) : Prop :=
  ∀ {H K : Type u} [Semigroup H] [Semigroup K],
    O H → O K → ∀ Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K,
      Set.BijOn Φ (Set.range FinPowerSemigroup.singleton) (Set.range FinPowerSemigroup.singleton)

lemma isFinitaryStronglyGloballyDetermined_def (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsFinitaryStronglyGloballyDetermined O =
      (∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K,
          Set.BijOn Φ (Set.range FinPowerSemigroup.singleton)
            (Set.range FinPowerSemigroup.singleton)) := rfl

@[simp, grind =] theorem isFinitaryStronglyGloballyDetermined_iff
    (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsFinitaryStronglyGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K,
          Set.BijOn Φ (Set.range FinPowerSemigroup.singleton)
            (Set.range FinPowerSemigroup.singleton) := Iff.rfl

private lemma bijOn_of_mapsTo_symm {P₁ P₂ : Type*} [Mul P₁] [Mul P₂]
    (Φ : P₁ ≃* P₂) {S₁ : Set P₁} {S₂ : Set P₂}
    (h₁ : Set.MapsTo Φ S₁ S₂) (h₂ : Set.MapsTo Φ.symm S₂ S₁) :
    Set.BijOn Φ S₁ S₂ :=
  ⟨h₁, fun _ _ _ _ hxy ↦ Φ.injective hxy,
    fun y hy ↦ ⟨Φ.symm y, h₂ hy, Φ.apply_symm_apply y⟩⟩

private lemma mulEquiv_of_bijOn_singleton {H K P₁ P₂ : Type*}
    [Semigroup H] [Semigroup K] [Semigroup P₁] [Semigroup P₂]
    (s₁ : H → P₁) (s₂ : K → P₂) (Φ : P₁ ≃* P₂)
    (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs₁_mul : ∀ a b : H, s₁ a * s₁ b = s₁ (a * b))
    (hs₂_mul : ∀ a b : K, s₂ a * s₂ b = s₂ (a * b))
    (hBij : Set.BijOn Φ (Set.range s₁) (Set.range s₂)) :
    Nonempty (H ≃* K) := by
  classical
  have hMap : ∀ x : H, ∃ y : K, Φ (s₁ x) = s₂ y := fun x ↦ by
    obtain ⟨y, hy⟩ := hBij.mapsTo ⟨x, rfl⟩; exact ⟨y, hy.symm⟩
  let g : H → K := fun x ↦ Classical.choose (hMap x)
  have hg : ∀ x : H, Φ (s₁ x) = s₂ (g x) := fun x ↦ Classical.choose_spec (hMap x)
  let gHom : H →ₙ* K :=
    { toFun := g
      map_mul' := fun x y ↦ hs₂_inj
        (by rw [← hs₂_mul, ← hg x, ← hg y, ← hg (x * y), ← hs₁_mul, map_mul]) }
  refine ⟨MulEquiv.ofBijective gHom ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩
  · change g x = g y at hxy
    exact hs₁_inj (Φ.injective (by rw [hg x, hg y, hxy]))
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hBij.surjOn ⟨y, rfl⟩
    exact ⟨x, hs₂_inj ((hg x).symm.trans hx)⟩

/-- Because classes in `IsStronglyGloballyDetermined O` are symmetric in `(H, K)` and `MulEquiv`
is closed under `symm`, mapping singletons into singletons is equivalent to mapping singletons
bijectively onto singletons. -/
theorem isStronglyGloballyDetermined_iff_mapsTo (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsStronglyGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : PowerSemigroup H ≃* PowerSemigroup K,
          Set.MapsTo Φ (Set.range PowerSemigroup.singleton)
            (Set.range PowerSemigroup.singleton) :=
  ⟨fun h _ _ _ _ hH hK Φ ↦ (h hH hK Φ).mapsTo,
    fun h _ _ _ _ hH hK Φ ↦ bijOn_of_mapsTo_symm Φ (h hH hK Φ) (h hK hH Φ.symm)⟩

/-- Finitary analogue of `isStronglyGloballyDetermined_iff_mapsTo`. -/
theorem isFinitaryStronglyGloballyDetermined_iff_mapsTo
    (O : ∀ (S : Type u) [Semigroup S], Prop) :
    IsFinitaryStronglyGloballyDetermined O ↔
      ∀ {H K : Type u} [Semigroup H] [Semigroup K],
        O H → O K → ∀ Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K,
          Set.MapsTo Φ (Set.range FinPowerSemigroup.singleton)
            (Set.range FinPowerSemigroup.singleton) :=
  ⟨fun h _ _ _ _ hH hK Φ ↦ (h hH hK Φ).mapsTo,
    fun h _ _ _ _ hH hK Φ ↦ bijOn_of_mapsTo_symm Φ (h hH hK Φ) (h hK hH Φ.symm)⟩

/-- Every strongly globally determined class of semigroups is globally determined. -/
theorem IsStronglyGloballyDetermined.isGloballyDetermined
    {O : ∀ (S : Type u) [Semigroup S], Prop}
    (h : IsStronglyGloballyDetermined O) : IsGloballyDetermined O :=
  fun hH hK ⟨Φ⟩ ↦ mulEquiv_of_bijOn_singleton PowerSemigroup.singleton PowerSemigroup.singleton Φ
    PowerSemigroup.singleton_injective PowerSemigroup.singleton_injective
    PowerSemigroup.singleton_mul_singleton PowerSemigroup.singleton_mul_singleton (h hH hK Φ)

/-- Every finitary strongly globally determined class of semigroups is finitary globally
determined. -/
theorem IsFinitaryStronglyGloballyDetermined.isFinitaryGloballyDetermined
    {O : ∀ (S : Type u) [Semigroup S], Prop}
    (h : IsFinitaryStronglyGloballyDetermined O) : IsFinitaryGloballyDetermined O :=
  fun hH hK ⟨Φ⟩ ↦ mulEquiv_of_bijOn_singleton
    FinPowerSemigroup.singleton FinPowerSemigroup.singleton Φ
    (fun _ _ hxy ↦ FinPowerSemigroup.singleton_inj.mp hxy)
    (fun _ _ hxy ↦ FinPowerSemigroup.singleton_inj.mp hxy)
    FinPowerSemigroup.singleton_mul_singleton FinPowerSemigroup.singleton_mul_singleton
    (h hH hK Φ)

/-- A family `F : Set (PowerSemigroup S)` is *hereditary* if every nonempty subset of a
member of `F` belongs to `F`. -/
abbrev IsHereditary {S : Type*} (F : Set (PowerSemigroup S)) : Prop :=
  PowerSemigroup.IsHereditary F

/-- A family `F : Set (PowerSemigroup S)` is *union-closed* if it is closed under binary union. -/
abbrev IsUnionClosed {S : Type*} (F : Set (PowerSemigroup S)) : Prop :=
  PowerSemigroup.IsUnionClosed F

/-- The large power semigroup `Set.univ : Set (PowerSemigroup S)` is hereditary. -/
theorem powerSemigroup_isHereditary {S : Type*} :
    IsHereditary (Set.univ : Set (PowerSemigroup S)) :=
  PowerSemigroup.isHereditary_univ

/-- The large power semigroup `Set.univ : Set (PowerSemigroup S)` is union-closed. -/
theorem powerSemigroup_isUnionClosed {S : Type*} :
    IsUnionClosed (Set.univ : Set (PowerSemigroup S)) :=
  PowerSemigroup.isUnionClosed_univ

/-- The finitary power semigroup `FinPowerSemigroup.subsemigroup S` is hereditary. -/
theorem finPowerSemigroup_isHereditary {S : Type*} [Semigroup S] :
    IsHereditary (FinPowerSemigroup.subsemigroup S : Set (PowerSemigroup S)) :=
  FinPowerSemigroup.isHereditary_subsemigroup S

/-- The finitary power semigroup `FinPowerSemigroup.subsemigroup S` is union-closed. -/
theorem finPowerSemigroup_isUnionClosed {S : Type*} [Semigroup S] :
    IsUnionClosed (FinPowerSemigroup.subsemigroup S : Set (PowerSemigroup S)) :=
  FinPowerSemigroup.isUnionClosed_subsemigroup S

end AugmentationAndDetermination

/-! ### Section 3: Localizers -/

section Localizers

section BasicLocalizers

variable {S : Type*} [Semigroup S]

/-- The left `ϑ`-localizer of `a : S` in a semigroup `S`. -/
abbrev lLoc (a : S) (ϑ : S → Set S) : Set S := Semigroup.lLoc a ϑ

/-- The right `ϑ`-localizer of `a : S` in a semigroup `S`. -/
abbrev rLoc (a : S) (ϑ : S → Set S) : Set S := Semigroup.rLoc a ϑ

/-- The two-sided `ϑ`-localizer of `a : S` in a semigroup `S`. -/
abbrev Loc (a : S) (ϑ : S → Set S) : Set S := Semigroup.Loc a ϑ

/-- The left fixed-point set `{b : S | a * b = b}` of `a : S`. -/
abbrev lFix (a : S) : Set S := Semigroup.lFix a

/-- The right fixed-point set `{b : S | b * a = b}` of `a : S`. -/
abbrev rFix (a : S) : Set S := Semigroup.rFix a

/-- The two-sided fixed-point set `lFix a ∩ rFix a` of `a : S`. -/
abbrev Fix (a : S) : Set S := Semigroup.Fix a

/-- Membership in `lLoc a ϑ` implies `b ∈ ϑ b`. -/
theorem mem_lLoc_self {a b : S} {ϑ : S → Set S} (hb : b ∈ lLoc a ϑ) : b ∈ ϑ b :=
  (Semigroup.mem_lLoc_iff.mp hb).1

/-- Membership in `rLoc a ϑ` implies `b ∈ ϑ b`. -/
theorem mem_rLoc_self {a b : S} {ϑ : S → Set S} (hb : b ∈ rLoc a ϑ) : b ∈ ϑ b :=
  (Semigroup.mem_rLoc_iff.mp hb).1

/-- Membership in `Loc a ϑ` implies `b ∈ ϑ b`. -/
theorem mem_Loc_self {a b : S} {ϑ : S → Set S} (hb : b ∈ Loc a ϑ) : b ∈ ϑ b :=
  (Semigroup.mem_lLoc_iff.mp hb.1).1

/-- Relative to `b ↦ {b}`, `lLoc` coincides with `lFix`. -/
theorem lLoc_singleton_eq_lFix (a : S) : lLoc a (fun b ↦ ({b} : Set S)) = lFix a :=
  Semigroup.lLoc_singleton_eq_lFix a

/-- Relative to `b ↦ {b}`, `rLoc` coincides with `rFix`. -/
theorem rLoc_singleton_eq_rFix (a : S) : rLoc a (fun b ↦ ({b} : Set S)) = rFix a :=
  Semigroup.rLoc_singleton_eq_rFix a

/-- Relative to `b ↦ {b}`, `Loc` coincides with `Fix`. -/
theorem Loc_singleton_eq_Fix (a : S) : Loc a (fun b ↦ ({b} : Set S)) = Fix a :=
  Semigroup.Loc_singleton_eq_Fix a

/-- Explicit characterization of the constant-gauge left localizer `lLoc a (fun _ ↦ Γ)`. -/
theorem lLoc_const_eq (a : S) (Γ : Set S) :
    lLoc a (fun _ ↦ Γ) = {b ∈ lFix a ∩ Γ | ∀ x ∈ Γ, x ≠ b → a * x ≠ b} := by
  ext b
  change b ∈ lLoc a (fun _ ↦ Γ) ↔ b ∈ lFix a ∩ Γ ∧ ∀ x ∈ Γ, x ≠ b → a * x ≠ b
  rw [Semigroup.mem_lLoc_const_iff, Set.mem_inter_iff, Semigroup.mem_lFix_iff]
  refine ⟨fun ⟨hbΓ, hab, huniq⟩ ↦ ⟨⟨hab, hbΓ⟩, fun x hx hne hax ↦ hne (huniq x hx hax)⟩,
    fun ⟨⟨hab, hbΓ⟩, hne⟩ ↦ ⟨hbΓ, hab, fun x hx hax ↦ by_contra fun h ↦ hne x hx h hax⟩⟩

/-- Explicit characterization of the constant-gauge right localizer `rLoc a (fun _ ↦ Γ)`. -/
theorem rLoc_const_eq (a : S) (Γ : Set S) :
    rLoc a (fun _ ↦ Γ) = {b ∈ rFix a ∩ Γ | ∀ x ∈ Γ, x ≠ b → x * a ≠ b} := by
  ext b
  change b ∈ rLoc a (fun _ ↦ Γ) ↔ b ∈ rFix a ∩ Γ ∧ ∀ x ∈ Γ, x ≠ b → x * a ≠ b
  rw [Semigroup.mem_rLoc_const_iff, Set.mem_inter_iff, Semigroup.mem_rFix_iff]
  refine ⟨fun ⟨hbΓ, hba, huniq⟩ ↦ ⟨⟨hba, hbΓ⟩, fun x hx hne hxa ↦ hne (huniq x hx hxa)⟩,
    fun ⟨⟨hba, hbΓ⟩, hne⟩ ↦ ⟨hbΓ, hba, fun x hx hxa ↦ by_contra fun h ↦ hne x hx h hxa⟩⟩

/-- Membership characterization for the total left localizer `lLoc a (fun _ ↦ Set.univ)`. -/
theorem mem_lLoc_total_iff {a b : S} :
    b ∈ lLoc a (fun _ ↦ Set.univ) ↔ a * b = b ∧ ∀ x : S, a * x = b → x = b :=
  Semigroup.mem_lLoc_univ_iff

/-- Membership characterization for the total right localizer `rLoc a (fun _ ↦ Set.univ)`. -/
theorem mem_rLoc_total_iff {a b : S} :
    b ∈ rLoc a (fun _ ↦ Set.univ) ↔ b * a = b ∧ ∀ x : S, x * a = b → x = b :=
  Semigroup.mem_rLoc_univ_iff

/-- Membership characterization for the total two-sided localizer `Loc a (fun _ ↦ Set.univ)`. -/
theorem mem_Loc_total_iff {a b : S} :
    b ∈ Loc a (fun _ ↦ Set.univ) ↔
      (a * b = b ∧ ∀ x : S, a * x = b → x = b) ∧
        (b * a = b ∧ ∀ x : S, x * a = b → x = b) :=
  Semigroup.mem_Loc_iff.trans (and_congr Semigroup.mem_lLoc_univ_iff Semigroup.mem_rLoc_univ_iff)

end BasicLocalizers

section IsomorphismAndGaugeProperties

/-- Semigroup isomorphisms preserve left localizers under transported gauges. -/
theorem iso_preserve_lLoc {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) (ϑ : S → Set S) :
    φ '' lLoc a ϑ = lLoc (φ a) (fun y : T ↦ φ '' ϑ (φ.symm y)) :=
  MulEquiv.image_lLoc φ a ϑ

/-- Semigroup isomorphisms preserve right localizers under transported gauges. -/
theorem iso_preserve_rLoc {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) (ϑ : S → Set S) :
    φ '' rLoc a ϑ = rLoc (φ a) (fun y : T ↦ φ '' ϑ (φ.symm y)) :=
  MulEquiv.image_rLoc φ a ϑ

/-- Semigroup isomorphisms preserve two-sided localizers under transported gauges. -/
theorem iso_preserve_Loc {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) (ϑ : S → Set S) :
    φ '' Loc a ϑ = Loc (φ a) (fun y : T ↦ φ '' ϑ (φ.symm y)) :=
  MulEquiv.image_Loc φ a ϑ

/-- Left absorption property for power-semigroup localizers at idempotents. -/
theorem prop_localizer_and_inclusion {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hϑ : ∀ Z : D, IsHereditary (Subtype.val '' ϑ Z))
    {A X : D} (hA : A * A = A) (hX : X ∈ lLoc A ϑ)
    {B Y : PowerSemigroup S} (hBA : B ≤ A) (hYX : Y ≤ X) : B * Y = Y :=
  PowerSemigroup.mul_eq_self_of_mem_lLoc hϑ hA hX hBA hYX

/-- Right absorption property for power-semigroup localizers at idempotents. -/
theorem prop_localizer_and_inclusion_right {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hϑ : ∀ Z : D, IsHereditary (Subtype.val '' ϑ Z))
    {A X : D} (hA : A * A = A) (hX : X ∈ rLoc A ϑ)
    {B Y : PowerSemigroup S} (hBA : B ≤ A) (hYX : Y ≤ X) : Y * B = Y :=
  PowerSemigroup.mul_eq_self_of_mem_rLoc hϑ hA hX hBA hYX

/-- Membership in `lLoc a ϑ` depends on `ϑ` only through `ϑ x`. -/
theorem rem_two_gauge_functions_eq {S : Type*} [Semigroup S]
    {a x : S} {ϑ : S → Set S} :
    x ∈ lLoc a ϑ ↔ x ∈ lLoc a (fun _ ↦ ϑ x) :=
  Semigroup.mem_lLoc_iff_mem_lLoc_const

/-- Membership in `rLoc a ϑ` depends on `ϑ` only through `ϑ x`. -/
theorem rem_two_gauge_functions_eq_right {S : Type*} [Semigroup S]
    {a x : S} {ϑ : S → Set S} :
    x ∈ rLoc a ϑ ↔ x ∈ rLoc a (fun _ ↦ ϑ x) :=
  Semigroup.mem_rLoc_iff_mem_rLoc_const

/-- Membership in `Loc a ϑ` depends on `ϑ` only through `ϑ x`. -/
theorem rem_two_gauge_functions_eq_twoSided {S : Type*} [Semigroup S]
    {a x : S} {ϑ : S → Set S} :
    x ∈ Loc a ϑ ↔ x ∈ Loc a (fun _ ↦ ϑ x) :=
  Semigroup.mem_Loc_iff_mem_Loc_const

/-- Antitonicity of `lLoc` under gauge inclusion. -/
theorem rem_two_gauge_functions_mono {S : Type*} [Semigroup S]
    {a x : S} {ϑ ϑ' : S → Set S}
    (hx : x ∈ ϑ x) (hsub : ϑ x ⊆ ϑ' x) (hloc : x ∈ lLoc a ϑ') :
    x ∈ lLoc a ϑ :=
  Semigroup.mem_lLoc_of_subset hsub hx hloc

/-- Antitonicity of `rLoc` under gauge inclusion. -/
theorem rem_two_gauge_functions_mono_right {S : Type*} [Semigroup S]
    {a x : S} {ϑ ϑ' : S → Set S}
    (hx : x ∈ ϑ x) (hsub : ϑ x ⊆ ϑ' x) (hloc : x ∈ rLoc a ϑ') :
    x ∈ rLoc a ϑ :=
  Semigroup.mem_rLoc_of_subset hsub hx hloc

/-- Antitonicity of `Loc` under gauge inclusion. -/
theorem rem_two_gauge_functions_mono_twoSided {S : Type*} [Semigroup S]
    {a x : S} {ϑ ϑ' : S → Set S}
    (hx : x ∈ ϑ x) (hsub : ϑ x ⊆ ϑ' x) (hloc : x ∈ Loc a ϑ') :
    x ∈ Loc a ϑ :=
  Semigroup.mem_Loc_of_subset hsub hx hloc

/-- Hereditariness of left power-semigroup localizers under hereditary, union-closed,
reflexive, and inclusion-monotone gauges. -/
theorem prop_localizer_and_inclusion_hereditary {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' lLoc A ϑ) :=
  PowerSemigroup.isHereditary_lLoc hher hunion hrefl hmono hA

/-- Hereditariness of right power-semigroup localizers under hereditary, union-closed,
reflexive, and inclusion-monotone gauges. -/
theorem prop_localizer_and_inclusion_hereditary_right {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' rLoc A ϑ) :=
  PowerSemigroup.isHereditary_rLoc hher hunion hrefl hmono hA

/-- Hereditariness of two-sided power-semigroup localizers under hereditary, union-closed,
reflexive, and inclusion-monotone gauges. -/
theorem prop_localizer_and_inclusion_hereditary_twoSided {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Loc A ϑ) :=
  PowerSemigroup.isHereditary_Loc hher hunion hrefl hmono hA

/-- Hereditariness of total left localizers in hereditary, union-closed subsemigroups. -/
theorem cor_localizer_and_inclusion_hereditary {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' lLoc A (fun _ ↦ Set.univ)) :=
  PowerSemigroup.isHereditary_lLoc_univ hher hunion hA

/-- Hereditariness of total right localizers in hereditary, union-closed subsemigroups. -/
theorem cor_localizer_and_inclusion_hereditary_right {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' rLoc A (fun _ ↦ Set.univ)) :=
  PowerSemigroup.isHereditary_rLoc_univ hher hunion hA

/-- Hereditariness of total two-sided localizers in hereditary, union-closed subsemigroups. -/
theorem cor_localizer_and_inclusion_hereditary_twoSided {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Loc A (fun _ ↦ Set.univ)) :=
  PowerSemigroup.isHereditary_Loc_univ hher hunion hA

end IsomorphismAndGaugeProperties

section Section3Examples

/-- The transformation `α : Function.End (Fin 3)` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 0`. -/
def transAlpha : Function.End (Fin 3) := fun i ↦ if i = 1 then 1 else 0

/-- The constant transformation `cᵢ : Function.End (Fin 3)` with value `i`. -/
def transConst (i : Fin 3) : Function.End (Fin 3) := fun _ ↦ i

private lemma transAlpha_mul_transAlpha : transAlpha * transAlpha = transAlpha := by
  funext x; fin_cases x <;> rfl

private lemma transAlpha_mul_transConst_zero : transAlpha * transConst 0 = transConst 0 := by
  funext x; rfl

private lemma transAlpha_mul_transConst_one : transAlpha * transConst 1 = transConst 1 := by
  funext x; rfl

private lemma transAlpha_mul_transConst_two : transAlpha * transConst 2 = transConst 0 := by
  funext x; rfl

private lemma transConst_mul_eq (i : Fin 3) (f : Function.End (Fin 3)) :
    transConst i * f = transConst i := by
  funext x; rfl

/-- The four-element subsemigroup `{α, c₀, c₁, c₂}` of `Function.End (Fin 3)`. -/
def transSubsemigroup : Subsemigroup (Function.End (Fin 3)) where
  carrier := {transAlpha, transConst 0, transConst 1, transConst 2}
  mul_mem' := by
    rintro f g (rfl | rfl | rfl | rfl) hg
    · rcases hg with rfl | rfl | rfl | rfl
      · rw [transAlpha_mul_transAlpha]; exact Or.inl rfl
      · rw [transAlpha_mul_transConst_zero]; exact Or.inr (Or.inl rfl)
      · rw [transAlpha_mul_transConst_one]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [transAlpha_mul_transConst_two]; exact Or.inr (Or.inl rfl)
    · rw [transConst_mul_eq 0 g]; exact Or.inr (Or.inl rfl)
    · rw [transConst_mul_eq 1 g]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [transConst_mul_eq 2 g]; exact Or.inr (Or.inr (Or.inr rfl))

private lemma left_zero_power_mul {S : Type*} [Semigroup S] {a : S}
    (ha : ∀ x : S, a * x = a) (V : PowerSemigroup S) :
    PowerSemigroup.singleton a * V = PowerSemigroup.singleton a := by
  ext w; rw [PowerSemigroup.mem_mul, PowerSemigroup.mem_singleton_iff]
  refine ⟨fun ⟨_, hu, v, _, huv⟩ ↦
      huv ▸ (PowerSemigroup.mem_singleton_iff.mp hu) ▸ ha v,
    fun hw ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := V.coe_nonempty
  exact ⟨a, PowerSemigroup.mem_singleton_iff.mpr rfl, v₀, hv₀, hw ▸ ha v₀⟩

private lemma eq_singleton_of_le {S : Type*} {a : S} {Y : PowerSemigroup S}
    (hY : Y ≤ PowerSemigroup.singleton a) : Y = PowerSemigroup.singleton a := by
  obtain ⟨y₀, hy₀⟩ := Y.coe_nonempty
  exact PowerSemigroup.ext fun w ↦ ⟨fun hw ↦ hY hw, fun hw ↦
    (PowerSemigroup.mem_singleton_iff.mp hw) ▸
      (PowerSemigroup.mem_singleton_iff.mp (hY hy₀)) ▸ hy₀⟩

/-- The element `α` inside `transSubsemigroup`. -/
def transElemAlpha : transSubsemigroup := ⟨transAlpha, Or.inl rfl⟩

/-- The constant element `cᵢ` inside `transSubsemigroup`. -/
def transElemConst (i : Fin 3) : transSubsemigroup :=
  ⟨transConst i, by fin_cases i <;> simp [transSubsemigroup]⟩

/-- The two-element subset `{c₀, c₁}` in `PowerSemigroup transSubsemigroup`. -/
def transPair01 : PowerSemigroup transSubsemigroup :=
  ⟨{transElemConst 0, transElemConst 1}, ⟨transElemConst 0, Or.inl rfl⟩⟩

private lemma sAlpha_mul_sAlpha :
    PowerSemigroup.singleton transElemAlpha * PowerSemigroup.singleton transElemAlpha =
      PowerSemigroup.singleton transElemAlpha := by
  rw [PowerSemigroup.singleton_mul_singleton]
  exact congrArg PowerSemigroup.singleton (Subtype.ext transAlpha_mul_transAlpha)

private lemma sAlpha_mul_sC0 :
    PowerSemigroup.singleton transElemAlpha * PowerSemigroup.singleton (transElemConst 0) =
      PowerSemigroup.singleton (transElemConst 0) := by
  rw [PowerSemigroup.singleton_mul_singleton]
  exact congrArg PowerSemigroup.singleton (Subtype.ext transAlpha_mul_transConst_zero)

private lemma sAlpha_mul_sC1 :
    PowerSemigroup.singleton transElemAlpha * PowerSemigroup.singleton (transElemConst 1) =
      PowerSemigroup.singleton (transElemConst 1) := by
  rw [PowerSemigroup.singleton_mul_singleton]
  exact congrArg PowerSemigroup.singleton (Subtype.ext transAlpha_mul_transConst_one)

private lemma sAlpha_mul_sC2 :
    PowerSemigroup.singleton transElemAlpha * PowerSemigroup.singleton (transElemConst 2) =
      PowerSemigroup.singleton (transElemConst 0) := by
  rw [PowerSemigroup.singleton_mul_singleton]
  exact congrArg PowerSemigroup.singleton (Subtype.ext transAlpha_mul_transConst_two)

private lemma singleton_mul_pair_of_fix {S : Type*} [Semigroup S] {a b c : S}
    (hab : a * b = b) (hac : a * c = c)
    (P : PowerSemigroup S) (hP : ∀ x, x ∈ P ↔ x = b ∨ x = c) :
    PowerSemigroup.singleton a * P = P := by
  ext w; rw [PowerSemigroup.mem_mul, hP w]
  refine ⟨fun ⟨_, ha, u, hu, hau⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [PowerSemigroup.mem_singleton_iff.mp ha] at hau
    rcases (hP u).mp hu with hu' | hu'
    · rw [← hau, hu', hab]; exact Or.inl rfl
    · rw [← hau, hu', hac]; exact Or.inr rfl
  · rcases hw with hw' | hw' <;> rw [hw']
    · exact ⟨a, PowerSemigroup.mem_singleton_iff.mpr rfl, b, (hP b).mpr (Or.inl rfl), hab⟩
    · exact ⟨a, PowerSemigroup.mem_singleton_iff.mpr rfl, c, (hP c).mpr (Or.inr rfl), hac⟩

private lemma sAlpha_mul_pair01 :
    PowerSemigroup.singleton transElemAlpha * transPair01 = transPair01 :=
  singleton_mul_pair_of_fix
    (Subtype.ext transAlpha_mul_transConst_zero :
      transElemAlpha * transElemConst 0 = transElemConst 0)
    (Subtype.ext transAlpha_mul_transConst_one :
      transElemAlpha * transElemConst 1 = transElemConst 1)
    transPair01 (fun _ ↦ Iff.rfl)

private lemma pair01_mul_eq (V : PowerSemigroup transSubsemigroup) :
    transPair01 * V = transPair01 := by
  have hc0 : ∀ x : transSubsemigroup, transElemConst 0 * x = transElemConst 0 :=
    fun x ↦ Subtype.ext (transConst_mul_eq 0 x.1)
  have hc1 : ∀ x : transSubsemigroup, transElemConst 1 * x = transElemConst 1 :=
    fun x ↦ Subtype.ext (transConst_mul_eq 1 x.1)
  ext w; rw [PowerSemigroup.mem_mul]
  refine ⟨fun ⟨a, ha, u, _, hau⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rcases ha with rfl | rfl
    · rw [← hau, hc0 u]; exact Or.inl rfl
    · rw [← hau, hc1 u]; exact Or.inr rfl
  · obtain ⟨v₀, hv₀⟩ := V.coe_nonempty
    rcases hw with rfl | rfl
    · exact ⟨transElemConst 0, Or.inl rfl, v₀, hv₀, hc0 v₀⟩
    · exact ⟨transElemConst 1, Or.inr rfl, v₀, hv₀, hc1 v₀⟩

/-- The hereditary, non-union-closed subsemigroup
`{{α}, {c₀}, {c₁}, {c₂}, {c₀, c₁}}` of `PowerSemigroup transSubsemigroup`. -/
def transPowerSubsemigroup : Subsemigroup (PowerSemigroup transSubsemigroup) where
  carrier :=
    {PowerSemigroup.singleton transElemAlpha, PowerSemigroup.singleton (transElemConst 0),
      PowerSemigroup.singleton (transElemConst 1), PowerSemigroup.singleton (transElemConst 2),
      transPair01}
  mul_mem' := by
    rintro U V (rfl | rfl | rfl | rfl | rfl) hV
    · rcases hV with rfl | rfl | rfl | rfl | rfl
      · rw [sAlpha_mul_sAlpha]; exact Or.inl rfl
      · rw [sAlpha_mul_sC0]; exact Or.inr (Or.inl rfl)
      · rw [sAlpha_mul_sC1]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [sAlpha_mul_sC2]; exact Or.inr (Or.inl rfl)
      · rw [sAlpha_mul_pair01]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [left_zero_power_mul (fun x ↦ Subtype.ext (transConst_mul_eq 0 x.1)) V]
      exact Or.inr (Or.inl rfl)
    · rw [left_zero_power_mul (fun x ↦ Subtype.ext (transConst_mul_eq 1 x.1)) V]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [left_zero_power_mul (fun x ↦ Subtype.ext (transConst_mul_eq 2 x.1)) V]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [pair01_mul_eq V]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma transPowerSubsemigroup_isHereditary :
    IsHereditary (transPowerSubsemigroup : Set (PowerSemigroup transSubsemigroup)) := by
  rintro U Y (rfl | rfl | rfl | rfl | rfl) hYU
  · exact (eq_singleton_of_le hYU) ▸ Or.inl rfl
  · exact (eq_singleton_of_le hYU) ▸ Or.inr (Or.inl rfl)
  · exact (eq_singleton_of_le hYU) ▸ Or.inr (Or.inr (Or.inl rfl))
  · exact (eq_singleton_of_le hYU) ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · by_cases h0 : transElemConst 0 ∈ Y <;> by_cases h1 : transElemConst 1 ∈ Y
    · have heq : Y = transPair01 := PowerSemigroup.ext fun w ↦
        ⟨fun hw ↦ hYU hw, fun hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
      exact heq ▸ Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have heq : Y = PowerSemigroup.singleton (transElemConst 0) := PowerSemigroup.ext fun w ↦
        ⟨fun hw ↦ by
            rcases hYU hw with h | h
            · exact h
            · exact absurd (PowerSemigroup.mem_singleton_iff.mp h ▸ hw) h1,
          fun hw ↦ (PowerSemigroup.mem_singleton_iff.mp hw) ▸ h0⟩
      exact heq ▸ Or.inr (Or.inl rfl)
    · have heq : Y = PowerSemigroup.singleton (transElemConst 1) := PowerSemigroup.ext fun w ↦
        ⟨fun hw ↦ by
            rcases hYU hw with h | h
            · exact absurd (PowerSemigroup.mem_singleton_iff.mp h ▸ hw) h0
            · exact h,
          fun hw ↦ (PowerSemigroup.mem_singleton_iff.mp hw) ▸ h1⟩
      exact heq ▸ Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨y₀, hy₀⟩ := Y.coe_nonempty
      exfalso; rcases hYU hy₀ with h | h
      · exact h0 (PowerSemigroup.mem_singleton_iff.mp h ▸ hy₀)
      · exact h1 (PowerSemigroup.mem_singleton_iff.mp h ▸ hy₀)

private lemma sC_ne_of_val {i j : Fin 3} (hij : i ≠ j) :
    transElemConst i ≠ transElemConst j :=
  fun h ↦ hij (congrFun (congrArg Subtype.val h) 0)

private lemma sAlpha_ne_sC (i : Fin 3) : transElemAlpha ≠ transElemConst i := by
  intro h
  have h0 : (0 : Fin 3) = i := congrFun (congrArg Subtype.val h) 0
  have h1 : (1 : Fin 3) = i := congrFun (congrArg Subtype.val h) 1
  exact absurd (h0.trans h1.symm) (by decide)

/-- Counterexample showing that union-closure of `D` cannot be omitted in
`cor_localizer_and_inclusion_hereditary`, constructed on the four-element subsemigroup
`{α, c₀, c₁, c₂}` of `Function.End (Fin 3)` with `D = {{α}, {c₀}, {c₁}, {c₂}, {c₀, c₁}}`.
See also `PowerSemigroup.exists_not_isHereditary_lLoc_not_unionClosed`. -/
theorem example_non_union_closed_localizer :
    let A : transPowerSubsemigroup := ⟨PowerSemigroup.singleton transElemAlpha, Or.inl rfl⟩
    let X : transPowerSubsemigroup :=
      ⟨transPair01, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    let Y : transPowerSubsemigroup :=
      ⟨PowerSemigroup.singleton (transElemConst 0), Or.inr (Or.inl rfl)⟩
    IsHereditary (transPowerSubsemigroup : Set (PowerSemigroup transSubsemigroup)) ∧
      ¬ IsUnionClosed (transPowerSubsemigroup : Set (PowerSemigroup transSubsemigroup)) ∧
      A * A = A ∧
      X ∈ lLoc A (fun _ ↦ Set.univ) ∧
      (Y : PowerSemigroup transSubsemigroup) ≤ X ∧
      Y ∉ lLoc A (fun _ ↦ Set.univ) ∧
      ¬ IsHereditary (Subtype.val '' lLoc A (fun _ ↦ Set.univ)) := by
  intro A X Y
  have hNotUnion :
      ¬ IsUnionClosed (transPowerSubsemigroup : Set (PowerSemigroup transSubsemigroup)) := by
    intro hunion
    have hmem := hunion
      (show transPair01 ∈ transPowerSubsemigroup from Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (show PowerSemigroup.singleton (transElemConst 2) ∈ transPowerSubsemigroup from
        Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h2 : transElemConst 2 ∈
        PowerSemigroup.union transPair01 (PowerSemigroup.singleton (transElemConst 2)) :=
      Or.inr (PowerSemigroup.mem_singleton_iff.mpr rfl)
    rcases hmem with h | h | h | h | h
    · exact sAlpha_ne_sC 2 (PowerSemigroup.mem_singleton_iff.mp (h ▸ h2)).symm
    · exact sC_ne_of_val (by decide) (PowerSemigroup.mem_singleton_iff.mp (h ▸ h2))
    · exact sC_ne_of_val (by decide) (PowerSemigroup.mem_singleton_iff.mp (h ▸ h2))
    · have h0 : transElemConst 0 ∈
          PowerSemigroup.union transPair01 (PowerSemigroup.singleton (transElemConst 2)) :=
        Or.inl (Or.inl rfl)
      exact sC_ne_of_val (by decide) (PowerSemigroup.mem_singleton_iff.mp (h ▸ h0))
    · rcases (SetLike.ext_iff.mp h (transElemConst 2)).mp h2 with h' | h'
      · exact sC_ne_of_val (by decide) h'
      · exact sC_ne_of_val (by decide) h'
  have hX_loc : X ∈ lLoc A (fun _ ↦ Set.univ) := by
    refine mem_lLoc_total_iff.mpr ⟨Subtype.ext sAlpha_mul_pair01, ?_⟩
    rintro ⟨Z, hZ⟩ hAZ
    have hZ' : PowerSemigroup.singleton transElemAlpha * Z = transPair01 :=
      congrArg Subtype.val hAZ
    have h0 : transElemConst 0 ∈ transPair01 := Or.inl rfl
    have h1 : transElemConst 1 ∈ transPair01 := Or.inr rfl
    rcases hZ with rfl | rfl | rfl | rfl | rfl
    · rw [sAlpha_mul_sAlpha] at hZ'; rw [← hZ'] at h1
      exact absurd (PowerSemigroup.mem_singleton_iff.mp h1) (sAlpha_ne_sC 1).symm
    · rw [sAlpha_mul_sC0] at hZ'; rw [← hZ'] at h1
      exact absurd (PowerSemigroup.mem_singleton_iff.mp h1) (sC_ne_of_val (by decide))
    · rw [sAlpha_mul_sC1] at hZ'; rw [← hZ'] at h0
      exact absurd (PowerSemigroup.mem_singleton_iff.mp h0) (sC_ne_of_val (by decide))
    · rw [sAlpha_mul_sC2] at hZ'; rw [← hZ'] at h1
      exact absurd (PowerSemigroup.mem_singleton_iff.mp h1) (sC_ne_of_val (by decide))
    · rfl
  have hYX : (Y : PowerSemigroup transSubsemigroup) ≤ X :=
    fun w hw ↦ (PowerSemigroup.mem_singleton_iff.mp hw) ▸ Or.inl rfl
  have hY_not_loc : Y ∉ lLoc A (fun _ ↦ Set.univ) := by
    intro hY
    let Z₂ : transPowerSubsemigroup :=
      ⟨PowerSemigroup.singleton (transElemConst 2), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    have hEq := (mem_lLoc_total_iff.mp hY).2 Z₂ (Subtype.ext sAlpha_mul_sC2)
    exact sC_ne_of_val (by decide) (PowerSemigroup.singleton_inj.mp (congrArg Subtype.val hEq))
  refine ⟨transPowerSubsemigroup_isHereditary, hNotUnion, Subtype.ext sAlpha_mul_sAlpha,
    hX_loc, hYX, hY_not_loc, fun hher ↦ ?_⟩
  obtain ⟨Y', hY', hY'_eq⟩ := hher ⟨X, hX_loc, rfl⟩ hYX
  exact hY_not_loc ((Subtype.ext hY'_eq : Y' = Y) ▸ hY')

/-- Existential formulation of `example_non_union_closed_localizer` from `PaperLib`. -/
theorem exists_not_isHereditary_lLoc_not_unionClosed :
    ∃ (S : Type) (_ : Semigroup S) (D : Subsemigroup (PowerSemigroup S)) (A : D),
      IsHereditary (D : Set (PowerSemigroup S)) ∧
        A * A = A ∧
        ¬ IsHereditary (Subtype.val '' lLoc A (fun _ ↦ Set.univ)) :=
  PowerSemigroup.exists_not_isHereditary_lLoc_not_unionClosed

/-- The three-element semilattice on `Fin 3` endowed with `(a, b) ↦ min a b`. -/
@[ext]
structure MinFin3 where
  /-- Underlying element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

instance : Semigroup MinFin3 where
  mul a b := ⟨min a.val b.val⟩
  mul_assoc a b c := MinFin3.ext (min_assoc a.val b.val c.val)

/-- The non-monotone gauge `ϑ` on `PowerSemigroup MinFin3` sending `{1}` to `P({1, 2})` and
every other `Y` to `P(Y)`. -/
noncomputable def minFin3Gauge (Y : PowerSemigroup MinFin3) : Set (PowerSemigroup MinFin3) :=
  if Y = PowerSemigroup.singleton ⟨1⟩ then
    {W : PowerSemigroup MinFin3 | (W : Set MinFin3) ⊆ {⟨1⟩, ⟨2⟩}}
  else
    {W : PowerSemigroup MinFin3 | W ≤ Y}

private lemma isHereditary_and_isUnionClosed_subset {S : Type*} (U : Set S) :
    IsHereditary {W : PowerSemigroup S | (W : Set S) ⊆ U} ∧
      IsUnionClosed {W : PowerSemigroup S | (W : Set S) ⊆ U} :=
  ⟨fun _ _ hW hle ↦ Set.Subset.trans hle hW, fun _ _ hW₁ hW₂ ↦ Set.union_subset hW₁ hW₂⟩

/-- Counterexample showing that inclusion-monotonicity of the gauge `ϑ` cannot be omitted in
`prop_localizer_and_inclusion_hereditary`, constructed on `Fin 3` with `(a, b) ↦ min a b` and
`ϑ(Y) = if Y = {1} then P({1, 2}) else P(Y)`.
See also `PowerSemigroup.exists_not_isHereditary_lLoc_nonmonotone`. -/
theorem example_non_monotone_gauge_localizer :
    let A : PowerSemigroup MinFin3 := PowerSemigroup.singleton ⟨1⟩
    let X : PowerSemigroup MinFin3 := ⟨{⟨0⟩, ⟨1⟩}, ⟨⟨0⟩, Or.inl rfl⟩⟩
    (∀ Y : PowerSemigroup MinFin3,
        IsHereditary (minFin3Gauge Y) ∧ IsUnionClosed (minFin3Gauge Y) ∧ Y ∈ minFin3Gauge Y) ∧
      A * A = A ∧
      X ∈ lLoc A minFin3Gauge ∧
      A ≤ X ∧
      A ∉ lLoc A minFin3Gauge ∧
      ¬ IsHereditary (lLoc A minFin3Gauge) ∧
      ¬ (minFin3Gauge A ⊆ minFin3Gauge X) := by
  intro A X
  have hGauge : ∀ Y : PowerSemigroup MinFin3,
      IsHereditary (minFin3Gauge Y) ∧ IsUnionClosed (minFin3Gauge Y) ∧ Y ∈ minFin3Gauge Y := by
    intro Y; by_cases hYA : Y = A
    · have hEq : minFin3Gauge Y =
          {W : PowerSemigroup MinFin3 | (W : Set MinFin3) ⊆ {⟨1⟩, ⟨2⟩}} := by
        simp only [minFin3Gauge, A, hYA, ↓reduceIte]
      rw [hEq]
      refine ⟨(isHereditary_and_isUnionClosed_subset _).1,
        (isHereditary_and_isUnionClosed_subset _).2, fun w hw ↦ ?_⟩
      rw [Set.mem_ofPred_eq, hYA] at hw
      exact (PowerSemigroup.mem_singleton_iff.mp hw) ▸ Or.inl rfl
    · have hEq : minFin3Gauge Y = {W : PowerSemigroup MinFin3 | W ≤ Y} := by
        simp only [minFin3Gauge, A, hYA, ↓reduceIte]
      rw [hEq]
      exact ⟨fun _ _ hW hle ↦ le_trans hle hW,
        fun _ _ hW₁ hW₂ ↦ PowerSemigroup.union_le hW₁ hW₂, Set.mem_ofPred_eq.mpr le_rfl⟩
  have h10 : (⟨1⟩ : MinFin3) * ⟨0⟩ = ⟨0⟩ := rfl
  have h11 : (⟨1⟩ : MinFin3) * ⟨1⟩ = ⟨1⟩ := rfl
  have h12 : (⟨1⟩ : MinFin3) * ⟨2⟩ = ⟨1⟩ := rfl
  have hXA : X ≠ A := fun h ↦ by
    have h0 : (⟨0⟩ : MinFin3) ∈ A := h ▸ Or.inl rfl
    exact absurd (PowerSemigroup.mem_singleton_iff.mp h0) (by decide)
  have hAX : A * X = X := singleton_mul_pair_of_fix h10 h11 X (fun _ ↦ Iff.rfl)
  have hX_loc : X ∈ lLoc A minFin3Gauge := by
    refine Semigroup.mem_lLoc_iff.mpr ⟨(hGauge X).2.2, hAX, fun W hWX hAW ↦ ?_⟩
    simp only [minFin3Gauge, A, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hWX
    refine le_antisymm hWX fun w hw ↦ ?_
    obtain ⟨_, ha, ⟨u⟩, hu, hau⟩ := PowerSemigroup.mem_mul.mp (hAW.symm ▸ hw)
    rw [PowerSemigroup.mem_singleton_iff.mp ha] at hau
    fin_cases u
    · rcases hw with rfl | rfl
      · exact hu
      · exact absurd hau (by decide)
    · rcases hw with rfl | rfl
      · exact absurd hau (by decide)
      · exact hu
    · exfalso; rcases hWX hu with h' | h' <;> cases h'
  have h2_mem : PowerSemigroup.singleton (⟨2⟩ : MinFin3) ∈ minFin3Gauge A := by
    simp only [minFin3Gauge, A, ↓reduceIte, Set.mem_ofPred_eq]
    exact fun w hw ↦ (PowerSemigroup.mem_singleton_iff.mp hw) ▸ Or.inr rfl
  have hA2 : A * PowerSemigroup.singleton (⟨2⟩ : MinFin3) = A := by
    rw [PowerSemigroup.singleton_mul_singleton, h12]
  have hA_not_loc : A ∉ lLoc A minFin3Gauge := fun hA_loc ↦
    absurd ((Semigroup.mem_lLoc_iff.mp hA_loc).2.2 _ h2_mem hA2)
      (fun h ↦ absurd (PowerSemigroup.singleton_inj.mp h) (by decide))
  have hAX_le : A ≤ X := fun w hw ↦ (PowerSemigroup.mem_singleton_iff.mp hw) ▸ Or.inr rfl
  have hNotMono : ¬ (minFin3Gauge A ⊆ minFin3Gauge X) := by
    intro hsub
    have h2X := hsub h2_mem
    simp only [minFin3Gauge, A, hXA, ↓reduceIte, Set.mem_ofPred_eq] at h2X
    rcases h2X (PowerSemigroup.mem_singleton_iff.mpr rfl) with h' | h' <;> cases h'
  exact ⟨hGauge, by rw [PowerSemigroup.singleton_mul_singleton, h11], hX_loc, hAX_le,
    hA_not_loc, fun hher ↦ hA_not_loc (hher hX_loc hAX_le), hNotMono⟩

/-- Existential formulation of `example_non_monotone_gauge_localizer` from `PaperLib`. -/
theorem exists_not_isHereditary_lLoc_nonmonotone :
    ∃ (S : Type) (_ : Semigroup S) (A : PowerSemigroup S)
      (ϑ : PowerSemigroup S → Set (PowerSemigroup S)),
      A * A = A ∧
        (∀ X : PowerSemigroup S,
          IsHereditary (ϑ X) ∧ IsUnionClosed (ϑ X) ∧ X ∈ ϑ X) ∧
        ¬ IsHereditary (lLoc A ϑ) :=
  PowerSemigroup.exists_not_isHereditary_lLoc_nonmonotone

end Section3Examples

section KeyPropertiesAndUniqueness

/-- Right-zero subsemigroup rigidity and principal coset reduction for left localizers. -/
theorem prop_key_property_of_left_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ lLoc A ϑ)
    (hrange : lLoc A ϑ ⊆ Set.range (fun X : D ↦ E * X)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = y) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (E : PowerSemigroup S) * X) =
          Set.range (fun X : D ↦ PowerSemigroup.singleton e * X) :=
  PowerSemigroup.rightZero_of_mem_lLoc hher hunion hrefl hmono hA hEE hE hrange

/-- Left-zero subsemigroup rigidity and principal coset reduction for right localizers. -/
theorem prop_key_property_of_right_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ rLoc A ϑ)
    (hrange : rLoc A ϑ ⊆ Set.range (fun X : D ↦ X * E)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = x) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (X : PowerSemigroup S) * E) =
          Set.range (fun X : D ↦ X * PowerSemigroup.singleton e) :=
  PowerSemigroup.leftZero_of_mem_rLoc hher hunion hrefl hmono hA hEE hE hrange

/-- Right-zero subsemigroup rigidity for total left localizers in hereditary, union-closed
subsemigroups. -/
theorem cor_key_property_of_left_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ lLoc A (fun _ ↦ Set.univ))
    (hrange : lLoc A (fun _ ↦ Set.univ) ⊆ Set.range (fun X : D ↦ E * X)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = y) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (E : PowerSemigroup S) * X) =
          Set.range (fun X : D ↦ PowerSemigroup.singleton e * X) :=
  PowerSemigroup.rightZero_of_mem_lLoc_univ hher hunion hA hEE hE hrange

/-- Left-zero subsemigroup rigidity for total right localizers in hereditary, union-closed
subsemigroups. -/
theorem cor_key_property_of_right_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ rLoc A (fun _ ↦ Set.univ))
    (hrange : rLoc A (fun _ ↦ Set.univ) ⊆ Set.range (fun X : D ↦ X * E)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = x) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (X : PowerSemigroup S) * E) =
          Set.range (fun X : D ↦ X * PowerSemigroup.singleton e) :=
  PowerSemigroup.leftZero_of_mem_rLoc_univ hher hunion hA hEE hE hrange

/-- Singleton idempotent collapse for two-sided power-semigroup localizers. -/
theorem prop_key_property_of_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' ϑ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' ϑ X))
    (hrefl : ∀ X : D, X ∈ ϑ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → ϑ X ⊆ ϑ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Loc A ϑ)
    (hrange : Loc A ϑ ⊆ Set.range fun X : D ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, (E : PowerSemigroup S) = PowerSemigroup.singleton e :=
  PowerSemigroup.exists_idempotent_singleton_of_mem_Loc hher hunion hrefl hmono hA hEE hE hrange

/-- Singleton idempotent collapse for total two-sided localizers in hereditary, union-closed
subsemigroups. -/
theorem cor_key_property_of_localizers {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Loc A (fun _ ↦ Set.univ))
    (hrange : Loc A (fun _ ↦ Set.univ) ⊆ Set.range fun X : D ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, (E : PowerSemigroup S) = PowerSemigroup.singleton e :=
  PowerSemigroup.exists_idempotent_singleton_of_mem_Loc_univ hher hunion hA hEE hE hrange

private def topPowerEquiv (S : Type*) [Mul S] :
    PowerSemigroup S ≃* (⊤ : Subsemigroup (PowerSemigroup S)) where
  toFun X := ⟨X, trivial⟩
  invFun X := X.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma transport_mem_Loc_univ {P₁ P₂ : Type*} [Semigroup P₁] [Semigroup P₂]
    (e : P₁ ≃* P₂) {A E : P₁} (hE : E ∈ Loc A (fun _ ↦ Set.univ)) :
    e E ∈ Loc (e A) (fun _ ↦ Set.univ) := by
  have h1 : e E ∈ e '' Semigroup.Loc A (fun _ ↦ Set.univ) := ⟨E, hE, rfl⟩
  rwa [MulEquiv.image_Loc_univ e A] at h1

private lemma transport_total_Loc_range {P₁ P₂ : Type*} [Semigroup P₁] [Semigroup P₂]
    (e : P₁ ≃* P₂) {A E : P₁}
    (hrange : Loc A (fun _ ↦ Set.univ) ⊆ Set.range fun X : P₁ ↦ E * X * E) :
    Loc (e A) (fun _ ↦ Set.univ) ⊆ Set.range fun Y : P₂ ↦ (e E) * Y * (e E) := by
  intro Z hZ
  have hZ' : e.symm Z ∈ Loc A (fun _ ↦ Set.univ) := by
    have h1 := transport_mem_Loc_univ e.symm hZ
    rwa [e.symm_apply_apply] at h1
  obtain ⟨X, hX⟩ := hrange hZ'
  refine ⟨e X, ?_⟩
  dsimp only at hX ⊢
  rw [← map_mul, ← map_mul, hX, e.apply_symm_apply]

/-- Specialization of `cor_key_property_of_localizers` to the large power semigroup
`PowerSemigroup S`. -/
theorem cor_key_property_of_localizers_powerSemigroup {S : Type*} [Semigroup S]
    {A E : PowerSemigroup S} (hA : A * A = A) (hEE : E * E ≤ E)
    (hE : E ∈ Loc A (fun _ ↦ Set.univ))
    (hrange : Loc A (fun _ ↦ Set.univ) ⊆ Set.range fun X : PowerSemigroup S ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, E = PowerSemigroup.singleton e := by
  let eTop := topPowerEquiv S
  exact cor_key_property_of_localizers (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (by rw [← map_mul, hA]) (by change E * E ≤ E; exact hEE)
    (transport_mem_Loc_univ eTop hE) (transport_total_Loc_range eTop hrange)

/-- Specialization of `cor_key_property_of_localizers` to the finitary power semigroup
`FinPowerSemigroup S`. -/
theorem cor_key_property_of_localizers_finPowerSemigroup {S : Type*} [Semigroup S]
    {A E : FinPowerSemigroup S} (hA : A * A = A) (hEE : E * E ≤ E)
    (hE : E ∈ Loc A (fun _ ↦ Set.univ))
    (hrange : Loc A (fun _ ↦ Set.univ) ⊆ Set.range fun X : FinPowerSemigroup S ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, E = FinPowerSemigroup.singleton e := by
  let eFin := FinPowerSemigroup.mulEquivSubsemigroup (S := S)
  obtain ⟨e, he, hE_eq⟩ := cor_key_property_of_localizers
    finPowerSemigroup_isHereditary finPowerSemigroup_isUnionClosed
    (by rw [← map_mul, hA])
    (by change FinPowerSemigroup.toPowerSemigroup (E * E) ≤
          FinPowerSemigroup.toPowerSemigroup E; exact hEE)
    (transport_mem_Loc_univ eFin hE) (transport_total_Loc_range eFin hrange)
  exact ⟨e, he, FinPowerSemigroup.toPowerSemigroup_injective hE_eq⟩

/-- Specialization of `prop_key_property_of_localizers` to the principal-downset gauge
`ϑ(X) = {Y : D | (Y : PowerSemigroup S) ≤ X}` on any hereditary subsemigroup `D`. -/
theorem cor_key_property_of_localizers_downset {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Loc A (fun X : D ↦ {Y : D | (Y : PowerSemigroup S) ≤ X}))
    (hrange : Loc A (fun X : D ↦ {Y : D | (Y : PowerSemigroup S) ≤ X}) ⊆
      Set.range fun X : D ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, (E : PowerSemigroup S) = PowerSemigroup.singleton e := by
  let ϑ : D → Set D := fun X ↦ {Y : D | (Y : PowerSemigroup S) ≤ X}
  refine prop_key_property_of_localizers (ϑ := ϑ) ?_ ?_
    (fun _ ↦ Set.mem_ofPred_eq.mpr le_rfl)
    (fun _ _ hXY _ hZX ↦ le_trans hZX hXY) hA hEE hE hrange
  · rintro X _ U₂ ⟨Y₁, hY₁, rfl⟩ hU₂
    exact ⟨⟨U₂, hher Y₁.2 hU₂⟩, le_trans hU₂ hY₁, rfl⟩
  · rintro X _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
    have hle : PowerSemigroup.union (Y₁ : PowerSemigroup S) Y₂ ≤ X :=
      PowerSemigroup.union_le hY₁ hY₂
    exact ⟨⟨PowerSemigroup.union Y₁ Y₂, hher X.2 hle⟩, hle, rfl⟩

/-- Uniqueness of a localizing singleton idempotent in a two-sided localizer. -/
theorem lem_uniqueness_of_localizing_idempotent {S : Type*} [Semigroup S]
    {D : Subsemigroup (PowerSemigroup S)} {ϑ : D → Set D}
    {A : D} (hA : A * A = A)
    {u v : S} (hu : u ∈ InverseSemigroup.idempotents S)
    (hv : v ∈ InverseSemigroup.idempotents S)
    (huD : PowerSemigroup.singleton u ∈ D) (hvD : PowerSemigroup.singleton v ∈ D)
    (hu_mem : (⟨PowerSemigroup.singleton u, huD⟩ : D) ∈ Loc A ϑ)
    (hu_range : Loc A ϑ ⊆
      Set.range fun X : D ↦ (⟨PowerSemigroup.singleton u, huD⟩ : D) * X *
        ⟨PowerSemigroup.singleton u, huD⟩)
    (hv_mem : (⟨PowerSemigroup.singleton v, hvD⟩ : D) ∈ Loc A ϑ)
    (hv_range : Loc A ϑ ⊆
      Set.range fun X : D ↦ (⟨PowerSemigroup.singleton v, hvD⟩ : D) * X *
        ⟨PowerSemigroup.singleton v, hvD⟩) :
    u = v :=
  PowerSemigroup.unique_idempotent_singleton_mem_Loc
    hA hu hv huD hvD hu_mem hu_range hv_mem hv_range

end KeyPropertiesAndUniqueness

end Localizers

end Papers.arxiv_2610_29525
