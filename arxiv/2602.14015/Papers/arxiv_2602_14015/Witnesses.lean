module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2602_14015.SyntacticRelations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Separating Witnesses, Example 3, and Counterexample Witnesses

This module constructs concrete monoid–submonoid witnesses used to separate the subcategories of
Section 4 and establish the formalization-note counterexamples in *On the zero-classes of monoid
semi-congruences* (`arXiv:2602.14015`):

- **Monotone endomaps of `Fin 3` fixing `0`**: `(MonFin3Zero, monFin3ZeroClot)` lies in
  `𝒞_{(3,0)} ⊆ 𝒞_{0.5}` yet is not a positive cone (`∉ 𝒟`).
- **Example 3 (`permEndSubmonoid X`)**: for finite `X`, bijections form a normal submonoid
  (`∈ 𝒟`); for nontrivial `X` it fails left homogeneity, and for `Fin 3` it fails both left and
  right homogeneity (`∈ 𝒟 \ (𝒟_r ∪ 𝒟_l)`).
- **Additive witnesses (`Multiplicative ℕ` and `Multiplicative ℤ`)**: `(Multiplicative ℕ, ⊥)`
  lies in `𝒞_{(3,0)} ∩ 𝒟_r ∩ 𝒟_l \ 𝒞₄`; `nonZeroNatSet` refutes the unguarded Proposition 1(5)
  claim; `(Multiplicative ℤ, nonnegIntSubmonoid)` lies in `𝒞_{(4,0)} \ 𝒞₅`.
- **Dyadic affine semidirect product (`ℤ ⋊₂ ℕ`)**: separates `𝒟_{h,r}` from `𝒟_{h,l}` and shows
  that `syntacticPreorderRel M` need not be symmetric even when `M` is a group in `𝒟_r`.

## Main declarations

- `monFin3ZeroSubmonoid`, `monFin3ZeroClot`, `monFin3Zero_clot_not_positiveCone`.
- `permEndSubmonoid`, `isNormalSubmonoid_permEndSubmonoid`,
  `not_isLeftHomogeneous_permEndSubmonoid`, `not_isRightHomogeneous_permEndSubmonoid_fin3`.
- `nonZeroNatSet`, `isMulCompatible_mRel_nonZeroNatSet_not_internal`,
  `not_prop1_item5_monCat_nonZeroNatSet`, `not_isMonoidGroup_multiplicative_nat`,
  `nonnegIntSubmonoid`, `not_isSubmonoidGroup_nonnegIntSubmonoid`.
- `DyadicAffine`, `dyadicBaseSubgroup`, `dyadicBaseSubgroupOp`,
  `dyadicBaseSubgroup_separates_Dh`, `not_rightDivPreorder_dyadic_zeroOne_one`,
  `not_leftDivPreorder_dyadicOp_zeroOne_one`.

## Source correspondence

- `main.tex`, Proposition 1(5) (lines 97–110), Section 4
  strictness claims (lines 290–291, 353–362), Example 3 (lines 368–374), and `𝒟_h`
  (lines 376–379).

## Formalization notes

- **Proposition 1(5)** (`main.tex:97–110`): `nonZeroNatSet` satisfies multiplication
  compatibility of `R_M` without `1 ∈ M`, hence `R_M` is not an internal relation in `Monoid`.
- **Section 4 `𝒟_h`** (`main.tex:376–379`): `DyadicAffine` (`ℤ ⋊₂ ℕ`) with subgroup `ℤ × {0}`
  satisfies `𝒟_r` and `IsSubmonoidGroup` yet fails `𝒟_l` (its opposite lies in `𝒟_l \ 𝒟_r`),
  and its syntactic preorder `syntacticPreorderRel M` is not symmetric.
-/

public section

namespace Papers.arxiv_2602_14015

section MonFin3ZeroWitness

/-- The submonoid of monotone endomorphisms of `Fin 3` fixing `0`. -/
def monFin3ZeroSubmonoid : Submonoid (Function.End (Fin 3)) where
  carrier := {f : Function.End (Fin 3) | f 0 = 0 ∧ Monotone (f : Fin 3 → Fin 3)}
  one_mem' := ⟨rfl, monotone_id⟩
  mul_mem' {f g} hf hg := ⟨by change f (g 0) = 0; rw [hg.1, hf.1], hf.2.comp hg.2⟩

/-- Bundled type of monotone endomorphisms of `Fin 3` fixing `0`. -/
abbrev MonFin3Zero : Type := ↥monFin3ZeroSubmonoid

/-- The idempotent element `(0, 0, 2)` in `MonFin3Zero`. -/
def monFin3ZeroU : MonFin3Zero :=
  ⟨fun i ↦ if i = 2 then 2 else 0, by decide, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma monFin3ZeroU_mul_self : monFin3ZeroU * monFin3ZeroU = monFin3ZeroU := by
  ext1
  refine funext fun i ↦ ?_
  fin_cases i <;> rfl

/-- The two-element submonoid `{1, (0, 0, 2)}` of `MonFin3Zero`. -/
def monFin3ZeroClot : Submonoid MonFin3Zero where
  carrier := {1, monFin3ZeroU}
  one_mem' := Set.mem_insert 1 _
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl
    · simpa only [one_mul] using hb
    · rcases hb with rfl | rfl
      · simp only [mul_one, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
      · rw [monFin3ZeroU_mul_self]
        exact Set.mem_insert_of_mem _ rfl

/-- Membership in `monFin3ZeroClot`. -/
@[simp, grind =]
theorem mem_monFin3ZeroClot_iff {a : MonFin3Zero} :
    a ∈ monFin3ZeroClot ↔ a = 1 ∨ a = monFin3ZeroU := by rfl

/-- `(MonFin3Zero, monFin3ZeroClot)` satisfies condition `(R)` and belongs to `𝒞_{(3,0)} ⊆ 𝒞_{0.5}`,
yet `monFin3ZeroClot` is not a positive cone (`∉ 𝒟`). -/
theorem monFin3Zero_clot_not_positiveCone :
    IsDedekindFiniteMonoid MonFin3Zero ∧
      ConditionR monFin3ZeroClot ∧
      IsClot monFin3ZeroClot ∧
      ¬ IsPositiveCone monFin3ZeroClot := by
  have hunit : ∀ x y : MonFin3Zero, x * y = 1 → x = 1 ∧ y = 1 := by
    intro x y hxy
    have hy_inj : Function.Injective (y.1 : Fin 3 → Fin 3) := fun i j hij ↦ by
      have hi : x.1 (y.1 i) = i := congrFun (congrArg Subtype.val hxy) i
      have hj : x.1 (y.1 j) = j := congrFun (congrArg Subtype.val hxy) j
      rw [← hi, ← hj, hij]
    have hy0 : y.1 0 = 0 := y.2.1
    have hy_mono : Monotone (y.1 : Fin 3 → Fin 3) := y.2.2
    have h01 : y.1 0 < y.1 1 :=
      lt_of_le_of_ne (hy_mono (by decide)) (fun h ↦ absurd (hy_inj h) (by decide))
    have h12 : y.1 1 < y.1 2 :=
      lt_of_le_of_ne (hy_mono (by decide)) (fun h ↦ absurd (hy_inj h) (by decide))
    have hy1 : y.1 1 = 1 := by omega
    have hy2 : y.1 2 = 2 := by omega
    have hy_eq : y = 1 := Subtype.ext (funext fun i ↦ by
      fin_cases i
      · exact hy0
      · exact hy1
      · exact hy2)
    subst hy_eq
    rw [mul_one] at hxy
    exact ⟨hxy, rfl⟩
  have hDdk : IsDedekindFiniteMonoid MonFin3Zero :=
    ⟨fun hxy ↦ by obtain ⟨rfl, rfl⟩ := hunit _ _ hxy; exact one_mul 1⟩
  have hR : ConditionR monFin3ZeroClot := conditionR_iff.mpr fun x y u hu hxy ↦ by
    obtain ⟨rfl, rfl⟩ := hunit x y hxy
    simpa only [one_mul, mul_one] using hu
  have hClot : IsClot monFin3ZeroClot :=
    (isClot_iff_conditionR_of_isMonoidInternalRel
      (IsDedekindFiniteMonoid.isSemiCongruence_mRel monFin3ZeroClot).internal).mpr hR
  have hNotCone : ¬ IsPositiveCone monFin3ZeroClot := by
    intro hCone
    rw [isPositiveCone_iff_zeroClass_syntacticPreorder] at hCone
    have hu : monFin3ZeroU ∈ zeroClass (syntacticPreorderRel (monFin3ZeroClot : Set MonFin3Zero)) :=
      hCone ▸ Set.mem_insert_of_mem _ rfl
    have hpre := (syntacticPreorderRel_iff.mp (mem_zeroClass_iff.mp hu))
    let x : MonFin3Zero := ⟨fun i ↦ if i = 0 then 0 else 2, by decide, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
    let y : MonFin3Zero := ⟨fun i ↦ if i = 2 then 1 else 0, by decide, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
    have hxy_eq : x * y = monFin3ZeroU := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
    have hxy_mem : x * 1 * y ∈ (monFin3ZeroClot : Set MonFin3Zero) := by
      rw [mul_one, hxy_eq]
      exact Set.mem_insert_of_mem _ rfl
    have hbad := hpre x y hxy_mem
    change x * monFin3ZeroU * y ∈ monFin3ZeroClot at hbad
    rw [mem_monFin3ZeroClot_iff] at hbad
    rcases hbad with h1 | h2
    · have hval := congrFun (congrArg Subtype.val h1) 2
      change x.1 (monFin3ZeroU.1 (y.1 2)) = 2 at hval
      revert hval; decide
    · have hval := congrFun (congrArg Subtype.val h2) 2
      change x.1 (monFin3ZeroU.1 (y.1 2)) = 2 at hval
      revert hval; decide
  exact ⟨hDdk, hR, hClot, hNotCone⟩

end MonFin3ZeroWitness

section Example3PermEnd

/-- **Example 3**: The submonoid of all bijections (`Equiv.Perm X`) in `Function.End X`. -/
def permEndSubmonoid (X : Type*) : Submonoid (Function.End X) where
  carrier := {f : Function.End X | Function.Bijective (f : X → X)}
  one_mem' := Function.bijective_id
  mul_mem' hf hg := hf.comp hg

/-- Membership in `permEndSubmonoid X`. -/
@[simp, grind =]
theorem mem_permEndSubmonoid_iff {X : Type*} {f : Function.End X} :
    f ∈ permEndSubmonoid X ↔ Function.Bijective (f : X → X) := by rfl

/-- `permEndSubmonoid X` coincides with the image of `Equiv.Perm X` inside `Function.End X`. -/
theorem mem_permEndSubmonoid_iff_exists_perm {X : Type*} {f : Function.End X} :
    f ∈ permEndSubmonoid X ↔ ∃ σ : Equiv.Perm X, (σ : X → X) = f := by
  rw [mem_permEndSubmonoid_iff]
  constructor
  · intro hf
    exact ⟨Equiv.ofBijective f hf, rfl⟩
  · rintro ⟨σ, hσ⟩
    rw [← hσ]
    exact σ.bijective

/-- **Example 3 (normality)**: For any finite type `X`, `permEndSubmonoid X` is a normal
submonoid of `Function.End X` (hence a positive cone, belonging to `𝒟`). -/
theorem isNormalSubmonoid_permEndSubmonoid (X : Type*) [Finite X] :
    IsNormalSubmonoid (permEndSubmonoid X) := by
  rw [isNormalSubmonoid_iff_zeroClass_syntacticCon]
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (zeroClass_syntacticCon_subset _)
  rw [mem_zeroClass_iff, syntacticCon_apply]
  have hu_bij : Function.Bijective (u : X → X) := hu
  intro f g
  have hcomp : ∀ a b : Function.End X,
      Function.Bijective ((a * b : Function.End X) : X → X) ↔
        Function.Bijective (a : X → X) ∧ Function.Bijective (b : X → X) := fun a b ↦ by
    refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ha.comp hb⟩
    · exact (Finite.surjective_iff_bijective).mp hab.surjective.of_comp
    · exact (Finite.injective_iff_bijective).mp hab.injective.of_comp
  change Function.Bijective ((f * 1 * g : Function.End X) : X → X) ↔
    Function.Bijective ((f * u * g : Function.End X) : X → X)
  rw [mul_one, hcomp, hcomp, hcomp]
  exact ⟨fun ⟨hf, hg⟩ ↦ ⟨⟨hf, hu_bij⟩, hg⟩, fun ⟨⟨hf, _⟩, hg⟩ ↦ ⟨hf, hg⟩⟩

/-- **Example 3 (non-homogeneity)**: For any nontrivial type `X`, `permEndSubmonoid X` is not left
homogeneous (`M * f ⊈ f * M` for any constant map `f`), hence not homogeneous. -/
theorem not_isLeftHomogeneous_permEndSubmonoid (X : Type*) [Nontrivial X] :
    ¬ IsLeftHomogeneous (permEndSubmonoid X) ∧ ¬ IsHomogeneous (permEndSubmonoid X) := by
  classical
  have hNotLeft : ¬ IsLeftHomogeneous (permEndSubmonoid X) := by
    intro hL
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    let f : Function.End X := fun _ ↦ x₀
    let u : Function.End X := ⇑(Equiv.swap x₀ x₁)
    have hu : u ∈ permEndSubmonoid X := (Equiv.swap x₀ x₁).bijective
    obtain ⟨v, _, hv⟩ := (isLeftHomogeneous_iff.mp hL) f u hu
    have hval := congrFun hv x₀
    change (Equiv.swap x₀ x₁) (f x₀) = f (v x₀) at hval
    have hlhs : (Equiv.swap x₀ x₁) (f x₀) = x₁ := Equiv.swap_apply_left x₀ x₁
    have hrhs : f (v x₀) = x₀ := rfl
    rw [hlhs, hrhs] at hval
    exact hne hval.symm
  exact ⟨hNotLeft, fun hH ↦ hNotLeft hH.left⟩

/-- On `Fin 3`, `permEndSubmonoid (Fin 3)` is also not right homogeneous, placing
`(Function.End (Fin 3), permEndSubmonoid (Fin 3))` in `𝒟 \ (𝒟_r ∪ 𝒟_l)`. -/
theorem not_isRightHomogeneous_permEndSubmonoid_fin3 :
    ¬ IsRightHomogeneous (permEndSubmonoid (Fin 3)) := by
  intro hR
  let f : Function.End (Fin 3) := fun i ↦ if i = 2 then 1 else 0
  let u : Function.End (Fin 3) := ⇑(Equiv.swap (0 : Fin 3) 2)
  have hu : u ∈ permEndSubmonoid (Fin 3) := (Equiv.swap (0 : Fin 3) 2).bijective
  obtain ⟨v, hv_mem, hv⟩ := (isRightHomogeneous_iff.mp hR) f u hu
  have hv_inj : Function.Injective (v : Fin 3 → Fin 3) := hv_mem.injective
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h1' : f (u 1) = v (f 1) := h1
  have h2' : f (u 2) = v (f 2) := h2
  have hleft : f (u 1) = f (u 2) := by decide
  have hf_eq : f 1 = f 2 := hv_inj (h1'.symm.trans (hleft.trans h2'))
  revert hf_eq; decide

end Example3PermEnd

section AdditiveAndProp1Witnesses

/-- The subset `{n ≥ 1}` of `Multiplicative ℕ` (which omits `1 = ofAdd 0`). -/
def nonZeroNatSet : Set (Multiplicative ℕ) :=
  {x | 1 ≤ Multiplicative.toAdd x}

/-- **Formalization note 1 (Proposition 1(5))**: `mRel nonZeroNatSet` is
multiplication-compatible on `Multiplicative ℕ`, yet `1 ∉ nonZeroNatSet`, so `mRel nonZeroNatSet`
is NOT an internal relation in `Monoid` (`IsMonoidInternalRel`). -/
theorem isMulCompatible_mRel_nonZeroNatSet_not_internal :
    IsMulCompatible (mRel nonZeroNatSet) ∧ ¬ IsMonoidInternalRel (mRel nonZeroNatSet) := by
  have hm : IsMulCompatible (mRel nonZeroNatSet) := by
    refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ mRel_iff.mpr fun x y hxy ↦ ?_
    have hadd := congrArg Multiplicative.toAdd hxy
    simp only [toAdd_mul, toAdd_one] at hadd
    have ha : a = 1 := Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
    have ha' : a' = 1 := Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
    have hx : x = 1 := Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
    have hy : y = 1 := Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
    subst ha; subst ha'; subst hx; subst hy
    have hb : b ∈ nonZeroNatSet := by
      simpa only [one_mul, mul_one] using
        (mRel_iff.mp hab) 1 1 (by simp only [mul_one])
    have hb' : b' ∈ nonZeroNatSet := by
      simpa only [one_mul, mul_one] using
        (mRel_iff.mp ha'b') 1 1 (by simp only [mul_one])
    simp only [nonZeroNatSet, Set.mem_ofPred_eq, toAdd_mul] at hb hb' ⊢
    omega
  refine ⟨hm, fun hInt ↦ ?_⟩
  have h1 := ((isMonoidInternalRel_mRel_iff nonZeroNatSet).mp hInt).1
  simp only [nonZeroNatSet, Set.mem_ofPred_eq, toAdd_one] at h1
  omega

/-- **Formalization note 1 (Proposition 1(5), categorical refutation)**: `mRel nonZeroNatSet` on
`Multiplicative ℕ` is multiplication-compatible (`IsMulCompatible`), yet is NOT realized as an
internal relation in `MonCat` (`IsRealizedInMonCat`), directly refuting the unguarded equivalence
in Proposition 1(5) (`main.tex:97–110`). -/
theorem not_prop1_item5_monCat_nonZeroNatSet :
    IsMulCompatible (mRel nonZeroNatSet) ∧
      ¬ IsRealizedInMonCat (X := MonCat.of (Multiplicative ℕ)) (mRel nonZeroNatSet) ∧
      ¬ (IsRealizedInMonCat (X := MonCat.of (Multiplicative ℕ)) (mRel nonZeroNatSet) ↔
        ∀ a a' b b' : Multiplicative ℕ,
          (∀ x₂ y₂, x₂ * a * y₂ = 1 → x₂ * b * y₂ ∈ nonZeroNatSet) →
          (∀ x₃ y₃, x₃ * a' * y₃ = 1 → x₃ * b' * y₃ ∈ nonZeroNatSet) →
          (∀ x₁ y₁, x₁ * (a * a') * y₁ = 1 → x₁ * (b * b') * y₁ ∈ nonZeroNatSet)) := by
  obtain ⟨hm, hNotInt⟩ := isMulCompatible_mRel_nonZeroNatSet_not_internal
  have hNotReal :
      ¬ IsRealizedInMonCat (X := MonCat.of (Multiplicative ℕ)) (mRel nonZeroNatSet) :=
    fun hReal ↦
      hNotInt ((isRealizedInMonCat_iff_isMonoidInternalRel (mRel nonZeroNatSet)).mp hReal)
  refine ⟨hm, hNotReal, fun hIff ↦ hNotReal ?_⟩
  exact hIff.mpr ((isMulCompatible_mRel_iff nonZeroNatSet).mp hm)

/-- `(Multiplicative ℕ, ⊥)` is commutative (hence Dedekind finite, homogeneous, and normal),
yet `Multiplicative ℕ` is not a group. -/
theorem not_isMonoidGroup_multiplicative_nat :
    ¬ IsMonoidGroup (Multiplicative ℕ) := by
  intro hG
  obtain ⟨b, hb, _⟩ := (isMonoidGroup_iff _).mp hG (Multiplicative.ofAdd 1)
  have hb' := congrArg Multiplicative.toAdd hb
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hb'
  omega

/-- The submonoid `{n ≥ 0}` of `Multiplicative ℤ`. -/
def nonnegIntSubmonoid : Submonoid (Multiplicative ℤ) where
  carrier := {x | 0 ≤ Multiplicative.toAdd x}
  one_mem' := by simp only [Set.mem_ofPred_eq, toAdd_one, le_refl]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, toAdd_mul] at ha hb ⊢
    exact add_nonneg ha hb

/-- `(Multiplicative ℤ, nonnegIntSubmonoid)` has group ambient monoid and satisfies condition `(R)`,
yet `nonnegIntSubmonoid` is not a group. -/
theorem not_isSubmonoidGroup_nonnegIntSubmonoid :
    ConditionR nonnegIntSubmonoid ∧ ¬ IsSubmonoidGroup nonnegIntSubmonoid := by
  refine ⟨conditionR_iff.mpr fun x y u hu hxy ↦ ?_, fun hG ↦ ?_⟩
  · have hmul : x * u * y = u := by
      calc
        x * u * y = u * (x * y) := by simp only [mul_assoc, mul_comm x u]
        _ = u * 1 := by rw [hxy]
        _ = u := mul_one u
    rw [hmul]
    exact hu
  · obtain ⟨v, hv, hmul, _⟩ := (isSubmonoidGroup_iff.mp hG) (Multiplicative.ofAdd 1) (by
      change 0 ≤ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))
      simp only [toAdd_ofAdd, zero_le_one])
    have hadd := congrArg Multiplicative.toAdd hmul
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hadd
    have hv' : 0 ≤ Multiplicative.toAdd v := hv
    omega

end AdditiveAndProp1Witnesses

section DyadicAffineNotes

/-- The semidirect product `ℤ ⋊₂ ℕ` with multiplication
`(m, k) * (m', k') = (m + 2^k * m', k + k')`. -/
@[ext]
structure DyadicAffine : Type where
  /-- The translation component in `ℤ`. -/
  val : ℤ
  /-- The dyadic scaling exponent in `ℕ`. -/
  pow : ℕ
  deriving DecidableEq

namespace DyadicAffine

instance instOne : One DyadicAffine where
  one := ⟨0, 0⟩

instance instMul : Mul DyadicAffine where
  mul a b := ⟨a.val + (2 : ℤ) ^ a.pow * b.val, a.pow + b.pow⟩

@[simp, grind =]
theorem one_val : (1 : DyadicAffine).val = 0 := rfl

@[simp, grind =]
theorem one_pow : (1 : DyadicAffine).pow = 0 := rfl

@[simp, grind =]
theorem mul_val (a b : DyadicAffine) : (a * b).val = a.val + (2 : ℤ) ^ a.pow * b.val := rfl

@[simp, grind =]
theorem mul_pow (a b : DyadicAffine) : (a * b).pow = a.pow + b.pow := rfl

instance instMonoid : Monoid DyadicAffine where
  mul_assoc a b c := by
    ext <;> simp only [mul_val, mul_pow, pow_add] <;> ring
  one_mul a := by
    ext <;> simp only [mul_val, mul_pow, one_val, one_pow, pow_zero, one_mul, zero_add]
  mul_one a := by
    ext <;> simp only [mul_val, mul_pow, one_val, one_pow, mul_zero, add_zero]

end DyadicAffine

/-- The subgroup `ℤ × {0}` inside `DyadicAffine`. -/
def dyadicBaseSubgroup : Submonoid DyadicAffine where
  carrier := {x : DyadicAffine | x.pow = 0}
  one_mem' := rfl
  mul_mem' {_ _} ha hb := by simp only [Set.mem_ofPred_eq, DyadicAffine.mul_pow] at ha hb ⊢; omega

/-- Membership in `dyadicBaseSubgroup`. -/
@[simp, grind =]
theorem mem_dyadicBaseSubgroup_iff {x : DyadicAffine} : x ∈ dyadicBaseSubgroup ↔ x.pow = 0 := by
  rfl

/-- The opposite subgroup inside `DyadicAffineᵐᵒᵖ`. -/
def dyadicBaseSubgroupOp : Submonoid DyadicAffineᵐᵒᵖ where
  carrier := {x : DyadicAffineᵐᵒᵖ | x.unop ∈ dyadicBaseSubgroup}
  one_mem' := dyadicBaseSubgroup.one_mem
  mul_mem' {_ _} ha hb := dyadicBaseSubgroup.mul_mem hb ha

/-- Membership in `dyadicBaseSubgroupOp`. -/
@[simp, grind =]
theorem mem_dyadicBaseSubgroupOp_iff {x : DyadicAffineᵐᵒᵖ} :
    x ∈ dyadicBaseSubgroupOp ↔ x.unop.pow = 0 := by rfl

/-- **Formalization note 3**: `(DyadicAffine, dyadicBaseSubgroup)` has `M` a group and right
homogeneous (so `rightDivPreorder M` is a congruence and `(A, M) ∈ 𝒟_r`), yet `M` is NOT left
homogeneous (`∉ 𝒟_l`) and `syntacticPreorderRel M` is NOT symmetric. Dually, `(DyadicAffineᵐᵒᵖ,
dyadicBaseSubgroupOp)` has `M` a group and left homogeneous (`∈ 𝒟_l`) yet NOT right homogeneous
(`∉ 𝒟_r`). -/
theorem dyadicBaseSubgroup_separates_Dh :
    (IsSubmonoidGroup dyadicBaseSubgroup ∧
      IsRightHomogeneous dyadicBaseSubgroup ∧
      IsPositiveCone dyadicBaseSubgroup ∧
      ¬ IsLeftHomogeneous dyadicBaseSubgroup ∧
      ¬ Std.Symm (syntacticPreorderRel (dyadicBaseSubgroup : Set DyadicAffine))) ∧
    (IsSubmonoidGroup dyadicBaseSubgroupOp ∧
      IsLeftHomogeneous dyadicBaseSubgroupOp ∧
      IsPositiveCone dyadicBaseSubgroupOp ∧
      ¬ IsRightHomogeneous dyadicBaseSubgroupOp) := by
  have hGrp : IsSubmonoidGroup dyadicBaseSubgroup := isSubmonoidGroup_iff.mpr fun u hu ↦ by
    refine ⟨⟨-u.val, 0⟩, rfl, ?_, ?_⟩ <;>
      · ext
        · simp only [DyadicAffine.mul_val, DyadicAffine.one_val, mem_dyadicBaseSubgroup_iff.mp hu,
            pow_zero, one_mul]
          ring
        · simp only [DyadicAffine.mul_pow, DyadicAffine.one_pow, mem_dyadicBaseSubgroup_iff.mp hu]
  have hRHom : IsRightHomogeneous dyadicBaseSubgroup :=
    isRightHomogeneous_iff.mpr fun a u hu ↦ by
      refine ⟨⟨(2 : ℤ) ^ a.pow * u.val, 0⟩, rfl, ?_⟩
      ext
      · simp only [DyadicAffine.mul_val, pow_zero, one_mul]
        ring
      · simp only [DyadicAffine.mul_pow, mem_dyadicBaseSubgroup_iff.mp hu, add_zero, zero_add]
  have hCone : IsPositiveCone dyadicBaseSubgroup := by
    refine IsPositiveCone.mk (rightDivPreorder (dyadicBaseSubgroup : Set DyadicAffine)) ?_ ?_
    · refine isInternalPreorder_iff.mpr ⟨fun a ↦ rightDivPreorder_iff.mpr
        ⟨1, dyadicBaseSubgroup.one_mem, (one_mul a).symm⟩, ?_, ?_⟩
      · intro a b c hab hbc
        rw [rightDivPreorder_iff] at hab hbc ⊢
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨v, hv, rfl⟩ := hbc
        exact ⟨v * u, dyadicBaseSubgroup.mul_mem hv hu, (mul_assoc _ _ _).symm⟩
      · refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ rightDivPreorder_iff.mpr ?_
        rw [rightDivPreorder_iff] at hab ha'b'
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨u', hu', rfl⟩ := ha'b'
        obtain ⟨v, hv, hv_eq⟩ := (isRightHomogeneous_iff.mp hRHom) a u' hu'
        refine ⟨u * v, dyadicBaseSubgroup.mul_mem hu hv, ?_⟩
        calc
          u * a * (u' * a') = u * (a * u') * a' := by simp only [mul_assoc]
          _ = u * (v * a) * a' := by rw [hv_eq]
          _ = (u * v) * (a * a') := by simp only [mul_assoc]
    · ext x
      simp only [SetLike.mem_coe, mem_zeroClass_iff, rightDivPreorder_iff, mul_one]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
  have hNotL : ¬ IsLeftHomogeneous dyadicBaseSubgroup := fun hL ↦ by
    obtain ⟨v, hv, hEq⟩ := (isLeftHomogeneous_iff.mp hL) ⟨0, 1⟩ ⟨1, 0⟩ rfl
    have hval := congrArg DyadicAffine.val hEq
    simp only [DyadicAffine.mul_val, pow_zero, one_mul, add_zero, pow_one, zero_add] at hval
    omega
  have hNotSym : ¬ Std.Symm (syntacticPreorderRel (dyadicBaseSubgroup : Set DyadicAffine)) := by
    intro hSym
    have hle : syntacticPreorderRel (dyadicBaseSubgroup : Set DyadicAffine) ⟨0, 1⟩ 1 := by
      rw [syntacticPreorderRel_iff]
      intro x y hmem
      have hpow : (x * ⟨0, 1⟩ * y).pow = 0 := mem_dyadicBaseSubgroup_iff.mp hmem
      simp only [DyadicAffine.mul_pow] at hpow
      omega
    have hge := (syntacticPreorderRel_iff.mp (hSym.symm ⟨0, 1⟩ 1 hle)) 1 1 (by
      simpa only [SetLike.mem_coe, one_mul, mul_one] using dyadicBaseSubgroup.one_mem)
    rw [one_mul, mul_one, SetLike.mem_coe, mem_dyadicBaseSubgroup_iff] at hge
    exact Nat.succ_ne_zero 0 hge
  have hGrpOp : IsSubmonoidGroup dyadicBaseSubgroupOp := isSubmonoidGroup_iff.mpr fun u hu ↦ by
    refine ⟨MulOpposite.op ⟨-u.unop.val, 0⟩, rfl, ?_, ?_⟩ <;>
      · apply MulOpposite.unop_injective
        simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one]
        ext
        · simp only [DyadicAffine.mul_val, DyadicAffine.one_val,
            mem_dyadicBaseSubgroupOp_iff.mp hu, pow_zero, one_mul]
          ring
        · simp only [DyadicAffine.mul_pow, DyadicAffine.one_pow,
            mem_dyadicBaseSubgroupOp_iff.mp hu]
  have hLHomOp : IsLeftHomogeneous dyadicBaseSubgroupOp :=
    isLeftHomogeneous_iff.mpr fun a u hu ↦ by
      obtain ⟨v, hv, hv_eq⟩ := (isRightHomogeneous_iff.mp hRHom) a.unop u.unop hu
      refine ⟨MulOpposite.op v, hv, ?_⟩
      apply MulOpposite.unop_injective
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using hv_eq
  have hConeOp : IsPositiveCone dyadicBaseSubgroupOp := by
    refine IsPositiveCone.mk (leftDivPreorder (dyadicBaseSubgroupOp : Set DyadicAffineᵐᵒᵖ)) ?_ ?_
    · refine isInternalPreorder_iff.mpr ⟨fun a ↦ leftDivPreorder_iff.mpr
        ⟨1, dyadicBaseSubgroupOp.one_mem, (mul_one a).symm⟩, ?_, ?_⟩
      · intro a b c hab hbc
        rw [leftDivPreorder_iff] at hab hbc ⊢
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨v, hv, rfl⟩ := hbc
        exact ⟨u * v, dyadicBaseSubgroupOp.mul_mem hu hv, mul_assoc _ _ _⟩
      · refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ leftDivPreorder_iff.mpr ?_
        rw [leftDivPreorder_iff] at hab ha'b'
        obtain ⟨u, hu, rfl⟩ := hab
        obtain ⟨u', hu', rfl⟩ := ha'b'
        obtain ⟨v, hv, hv_eq⟩ := (isLeftHomogeneous_iff.mp hLHomOp) a' u hu
        refine ⟨v * u', dyadicBaseSubgroupOp.mul_mem hv hu', ?_⟩
        calc
          a * u * (a' * u') = a * (u * a') * u' := by simp only [mul_assoc]
          _ = a * (a' * v) * u' := by rw [hv_eq]
          _ = (a * a') * (v * u') := by simp only [mul_assoc]
    · ext x
      simp only [SetLike.mem_coe, mem_zeroClass_iff, leftDivPreorder_iff, one_mul]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
  have hNotROp : ¬ IsRightHomogeneous dyadicBaseSubgroupOp := fun hROp ↦ by
    apply hNotL
    refine isLeftHomogeneous_iff.mpr fun a u hu ↦ ?_
    obtain ⟨v, hv, hv_eq⟩ :=
      (isRightHomogeneous_iff.mp hROp) (MulOpposite.op a) (MulOpposite.op u) hu
    refine ⟨v.unop, hv, ?_⟩
    have h' := congrArg MulOpposite.unop hv_eq
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using h'
  exact ⟨⟨hGrp, hRHom, hCone, hNotL, hNotSym⟩, ⟨hGrpOp, hLHomOp, hConeOp, hNotROp⟩⟩

/-- **Section 4 (`main.tex:360`, right strictness witness)**: on `(DyadicAffine,
dyadicBaseSubgroup)`, `⟨0, 1⟩ ≤_M 1` holds in `syntacticPreorderRel`, whereas `⟨0, 1⟩ ≤_r 1` fails
in `rightDivPreorder`. -/
theorem not_rightDivPreorder_dyadic_zeroOne_one :
    ¬ rightDivPreorder (dyadicBaseSubgroup : Set DyadicAffine) ⟨0, 1⟩ 1 ∧
      syntacticPreorderRel (dyadicBaseSubgroup : Set DyadicAffine) ⟨0, 1⟩ 1 := by
  refine ⟨?_, ?_⟩
  · rw [rightDivPreorder_iff]
    rintro ⟨u, _, hEq⟩
    have hpow := congrArg DyadicAffine.pow hEq
    simp only [DyadicAffine.one_pow, DyadicAffine.mul_pow] at hpow
    omega
  · rw [syntacticPreorderRel_iff]
    intro x y hmem
    have hpow : (x * ⟨0, 1⟩ * y).pow = 0 := mem_dyadicBaseSubgroup_iff.mp hmem
    simp only [DyadicAffine.mul_pow] at hpow
    omega

/-- **Section 4 (`main.tex:360`, left strictness witness)**: on `(DyadicAffineᵐᵒᵖ,
dyadicBaseSubgroupOp)`, `op ⟨0, 1⟩ ≤_M 1` holds in `syntacticPreorderRel`, whereas `op ⟨0, 1⟩ ≤_l 1`
fails in `leftDivPreorder`. -/
theorem not_leftDivPreorder_dyadicOp_zeroOne_one :
    ¬ leftDivPreorder (dyadicBaseSubgroupOp : Set DyadicAffineᵐᵒᵖ)
        (MulOpposite.op ⟨0, 1⟩) 1 ∧
      syntacticPreorderRel (dyadicBaseSubgroupOp : Set DyadicAffineᵐᵒᵖ)
        (MulOpposite.op ⟨0, 1⟩) 1 := by
  refine ⟨?_, ?_⟩
  · rw [leftDivPreorder_iff]
    rintro ⟨u, _, hEq⟩
    have hEq' := congrArg MulOpposite.unop hEq
    simp only [MulOpposite.unop_one, MulOpposite.unop_mul, MulOpposite.unop_op] at hEq'
    have hpow := congrArg DyadicAffine.pow hEq'
    simp only [DyadicAffine.one_pow, DyadicAffine.mul_pow] at hpow
    omega
  · rw [syntacticPreorderRel_iff]
    intro x y hmem
    have hpow : (x * MulOpposite.op (⟨0, 1⟩ : DyadicAffine) * y).unop.pow = 0 :=
      mem_dyadicBaseSubgroupOp_iff.mp hmem
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, DyadicAffine.mul_pow] at hpow
    omega

end DyadicAffineNotes

end Papers.arxiv_2602_14015
