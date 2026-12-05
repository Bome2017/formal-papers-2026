module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2610_02806.CotangentEvaluation
public import Papers.arxiv_2610_02806.Defs
public import Papers.arxiv_2610_02806.SignsAndCounts

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic/Dihedral Subgroups and the Affine Wang--Sun Divisor Reduction

This module formalizes Sections 4 and 5 of Agustín-Aquino's paper on the Wang--Sun sum over
affine derangements: the cyclic translation subgroup `translationSubgroup`, the dihedral subgroup
`dihedralSubgroup` (with an explicit isomorphism `dihedralGroupMulEquiv` to `DihedralGroup n`
for `3 ≤ n`), the subset sums over translations, reflections, the dihedral group, and dihedral
quasipolarities `dihedralQuasipolarities`, the full divisor reduction theorem
`wangSunSum_eq_sum_even_divisors`, the `2`-primary parity observation in the cotangent case, and
the computable rational evaluator `wangSunSumRat`.

## Main declarations

- `translationSubgroup`, `translationFinset`, `reflectionFinset`, `dihedralSubgroup`,
  `dihedralFinset`, `dihedralGroupMulEquiv`, `dihedralQuasipolarities`: subgroup and finset
  descriptions of translations, reflections, dihedral maps, and dihedral quasipolarities in
  `TauCeti.AffineGroup (ZMod n)`, together with translation-closure and primitive-root invariance.
- `wangSunSubsetSum_translationFinset`, `wangSunSubsetSum_reflections`,
  `wangSunSubsetSum_dihedralFinset`, `wangSunSubsetSum_dihedralQuasipolarities`: Section 4
  evaluations of the Wang--Sun subset sums for translations, reflections, the dihedral group, and
  dihedral quasipolarities.
- `wangSunSum_eq_sum_even_divisors`, `wangSunSum_eq_sum_even_divisors_div`: the affine Wang--Sun
  divisor reduction formula over even divisors of `n`.
- `factorization_two_eq_of_not_even_div`, `epsSign_eq_one_of_not_even_div`: `2`-primary valuation
  equality and positivity of `epsSign n σ` when `n / σ` is odd.
- `wangSunSumRat`, `wangSunSum_eq_wangSunSumRat`: computable rational-arithmetic evaluator for
  `wangSunSum n` and exact bridge to `ℂ`.

## Source correspondence

Formalizes Sections 4 and 5 (lines 328--444) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum
over Affine Derangements* (`arXiv:2610.02806`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

/-! ### Cyclic translation, reflection, and dihedral subgroups -/

/-- The cyclic translation subgroup `\mathcal{T}_n = \{e^u.1 : u \in \Z/n\Z\}` inside
`TauCeti.AffineGroup (ZMod n)`. -/
def translationSubgroup (n : ℕ) : Subgroup (TauCeti.AffineGroup (ZMod n)) :=
  TauCeti.affineTranslationSubgroup (ZMod n)

/-- Definitional unfolding of `translationSubgroup`. -/
theorem translationSubgroup_def (n : ℕ) :
    translationSubgroup n = TauCeti.affineTranslationSubgroup (ZMod n) := rfl

/-- An affine map belongs to `translationSubgroup n` iff its linear coordinate is `1`. -/
theorem mem_translationSubgroup_iff {n : ℕ} (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ translationSubgroup n ↔ π.right = 1 := by
  rw [translationSubgroup_def, TauCeti.mem_affineTranslationSubgroup_iff]

/-- The finite set of translations `\mathcal{T}_n` in `TauCeti.AffineGroup (ZMod n)`. -/
def translationFinset (n : ℕ) [NeZero n] : Finset (TauCeti.AffineGroup (ZMod n)) :=
  (Finset.univ : Finset (ZMod n)).map
    ⟨fun u ↦ affineElem u 1, fun _ _ h ↦ (affineElem_inj.mp h).1⟩

/-- Definitional unfolding of `translationFinset`. -/
theorem translationFinset_def (n : ℕ) [NeZero n] :
    translationFinset n =
      (Finset.univ : Finset (ZMod n)).map
        ⟨fun u ↦ affineElem u 1, fun _ _ h ↦ (affineElem_inj.mp h).1⟩ := rfl

/-- Membership in `translationFinset n` coincides with membership in `translationSubgroup n`. -/
theorem mem_translationFinset_iff {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ translationFinset n ↔ π ∈ translationSubgroup n := by
  rw [translationFinset_def, Finset.mem_map, mem_translationSubgroup_iff]
  constructor
  · rintro ⟨u, _, h⟩
    change affineElem u 1 = π at h
    rw [← h, affineElem_right]
  · intro h
    refine ⟨π.left.toAdd, Finset.mem_univ _, ?_⟩
    change affineElem π.left.toAdd 1 = π
    rw [← h, affineGroup_eq_affineElem]

/-- Membership in `translationFinset n` in terms of `π.right = 1`. -/
theorem mem_translationFinset_iff_right {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ translationFinset n ↔ π.right = 1 := by
  rw [mem_translationFinset_iff, mem_translationSubgroup_iff]

/-- Membership in `translationFinset n` as existence of a translation parameter `u : ZMod n`. -/
theorem mem_translationFinset_iff_exists {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ translationFinset n ↔ ∃ u : ZMod n, π = affineElem u 1 := by
  rw [mem_translationFinset_iff_right]
  constructor
  · intro h
    refine ⟨π.left.toAdd, ?_⟩
    rw [← h, affineGroup_eq_affineElem]
  · rintro ⟨u, rfl⟩
    simp

/-- Cardinality of `translationFinset n` is `n`. -/
theorem card_translationFinset (n : ℕ) [NeZero n] : (translationFinset n).card = n := by
  rw [translationFinset_def, Finset.card_map, Finset.card_univ, ZMod.card]

/-- The finite set of reflections `\{e^u.(-1) : u \in \Z/n\Z\}` in
`TauCeti.AffineGroup (ZMod n)`. -/
def reflectionFinset (n : ℕ) [NeZero n] : Finset (TauCeti.AffineGroup (ZMod n)) :=
  (Finset.univ : Finset (ZMod n)).map
    ⟨fun u ↦ affineElem u (-1), fun _ _ h ↦ (affineElem_inj.mp h).1⟩

/-- Definitional unfolding of `reflectionFinset`. -/
theorem reflectionFinset_def (n : ℕ) [NeZero n] :
    reflectionFinset n =
      (Finset.univ : Finset (ZMod n)).map
        ⟨fun u ↦ affineElem u (-1), fun _ _ h ↦ (affineElem_inj.mp h).1⟩ := rfl

/-- Membership in `reflectionFinset n` in terms of `π.right = -1`. -/
theorem mem_reflectionFinset_iff {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ reflectionFinset n ↔ π.right = -1 := by
  rw [reflectionFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨u, _, h⟩
    change affineElem u (-1) = π at h
    rw [← h, affineElem_right]
  · intro h
    refine ⟨π.left.toAdd, Finset.mem_univ _, ?_⟩
    change affineElem π.left.toAdd (-1) = π
    rw [← h, affineGroup_eq_affineElem]

/-- Membership in `reflectionFinset n` as existence of a translation parameter `u : ZMod n`. -/
theorem mem_reflectionFinset_iff_exists {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ reflectionFinset n ↔ ∃ u : ZMod n, π = affineElem u (-1) := by
  rw [mem_reflectionFinset_iff]
  constructor
  · intro h
    refine ⟨π.left.toAdd, ?_⟩
    rw [← h, affineGroup_eq_affineElem]
  · rintro ⟨u, rfl⟩
    simp

/-- Cardinality of `reflectionFinset n` is `n`. -/
theorem card_reflectionFinset (n : ℕ) [NeZero n] : (reflectionFinset n).card = n := by
  rw [reflectionFinset_def, Finset.card_map, Finset.card_univ, ZMod.card]

/-- The dihedral subgroup `\mathcal{D}_n = \{e^u.(\pm 1) : u \in \Z/n\Z\}` inside
`TauCeti.AffineGroup (ZMod n)`. -/
def dihedralSubgroup (n : ℕ) : Subgroup (TauCeti.AffineGroup (ZMod n)) where
  carrier := {π | π.right = 1 ∨ π.right = -1}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [SemidirectProduct.mul_right, ha, hb]
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [← affineGroup_eq_affineElem a, affineElem_inv, affineElem_right]
    rcases ha with ha | ha
    · left; simp [ha]
    · right; simp [ha]

/-- Carrier characterization of `dihedralSubgroup`. -/
theorem dihedralSubgroup_def (n : ℕ) :
    (dihedralSubgroup n : Set (TauCeti.AffineGroup (ZMod n))) =
      {π | π.right = 1 ∨ π.right = -1} := rfl

/-- Membership in `dihedralSubgroup n` in terms of `π.right = 1 ∨ π.right = -1`. -/
theorem mem_dihedralSubgroup_iff {n : ℕ} (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ dihedralSubgroup n ↔ π.right = 1 ∨ π.right = -1 := Iff.rfl

/-- The finite dihedral subset `\mathcal{D}_n` in `TauCeti.AffineGroup (ZMod n)`. -/
def dihedralFinset (n : ℕ) [NeZero n] : Finset (TauCeti.AffineGroup (ZMod n)) :=
  translationFinset n ∪ reflectionFinset n

/-- Definitional unfolding of `dihedralFinset`. -/
theorem dihedralFinset_def (n : ℕ) [NeZero n] :
    dihedralFinset n = translationFinset n ∪ reflectionFinset n := rfl

/-- Membership in `dihedralFinset n` coincides with membership in `dihedralSubgroup n`. -/
theorem mem_dihedralFinset_iff {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ dihedralFinset n ↔ π ∈ dihedralSubgroup n := by
  rw [dihedralFinset_def, Finset.mem_union, mem_translationFinset_iff_right,
    mem_reflectionFinset_iff, mem_dihedralSubgroup_iff]

/-- Membership in `dihedralFinset n` in terms of `π.right = 1 ∨ π.right = -1`. -/
theorem mem_dihedralFinset_iff_right {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ dihedralFinset n ↔ π.right = 1 ∨ π.right = -1 := by
  rw [mem_dihedralFinset_iff, mem_dihedralSubgroup_iff]

/-- Identification of `reflectionFinset n` as the `π.right = -1` filter of `dihedralFinset n`. -/
theorem reflectionFinset_eq_filter_dihedralFinset (n : ℕ) [NeZero n] :
    reflectionFinset n = (dihedralFinset n).filter (fun π ↦ π.right = -1) := by
  ext π
  rw [Finset.mem_filter, mem_dihedralFinset_iff_right, mem_reflectionFinset_iff]
  exact ⟨fun h ↦ ⟨Or.inr h, h⟩, fun h ↦ h.2⟩

private theorem one_ne_neg_one_units_zmod {n : ℕ} (hn : 3 ≤ n) :
    (1 : (ZMod n)ˣ) ≠ -1 := by
  intro h
  have hval : (1 : ZMod n) = -1 := by
    simpa using congrArg Units.val h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have hadd : (1 : ZMod n) + 1 = 0 := by
      nth_rw 1 [hval]
      rw [neg_add_cancel]
    rw [Nat.cast_two, ← one_add_one_eq_two, hadd]
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For `3 ≤ n`, `translationFinset n` and `reflectionFinset n` are disjoint. -/
theorem disjoint_translationFinset_reflectionFinset {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Disjoint (translationFinset n) (reflectionFinset n) := by
  rw [Finset.disjoint_left]
  intro π hT hR
  rw [mem_translationFinset_iff_right] at hT
  rw [mem_reflectionFinset_iff] at hR
  exact one_ne_neg_one_units_zmod hn (hT.symm.trans hR)

/-- For `3 ≤ n`, `dihedralFinset n` has cardinality `2 * n`. -/
theorem card_dihedralFinset (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (dihedralFinset n).card = 2 * n := by
  rw [dihedralFinset_def,
    Finset.card_union_of_disjoint (disjoint_translationFinset_reflectionFinset hn),
    card_translationFinset, card_reflectionFinset, two_mul]

/-- Explicit group isomorphism `DihedralGroup n ≃* dihedralSubgroup n` for `3 ≤ n`,
mapping `r i ↦ affineElem i 1` and `sr j ↦ affineElem (-j) (-1)`. -/
def dihedralGroupMulEquiv (n : ℕ) (hn : 3 ≤ n) :
    DihedralGroup n ≃* dihedralSubgroup n where
  toFun
    | DihedralGroup.r i =>
        ⟨affineElem i 1, (mem_dihedralSubgroup_iff _).mpr (Or.inl rfl)⟩
    | DihedralGroup.sr j =>
        ⟨affineElem (-j) (-1), (mem_dihedralSubgroup_iff _).mpr (Or.inr rfl)⟩
  invFun π :=
    if π.1.right = 1 then DihedralGroup.r π.1.left.toAdd
    else DihedralGroup.sr (-π.1.left.toAdd)
  left_inv g := by
    cases g with
    | r i => simp
    | sr j =>
      have hne : (-1 : (ZMod n)ˣ) ≠ 1 := (one_ne_neg_one_units_zmod hn).symm
      simp [hne]
  right_inv π := by
    rcases π with ⟨π, hπ⟩
    rw [mem_dihedralSubgroup_iff] at hπ
    dsimp only
    split_ifs with h
    · apply Subtype.ext
      dsimp
      rw [← h, affineGroup_eq_affineElem]
    · have hr : π.right = -1 := hπ.resolve_left h
      apply Subtype.ext
      dsimp
      rw [neg_neg, ← hr, affineGroup_eq_affineElem]
  map_mul' g₁ g₂ := by
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        apply Subtype.ext
        simp [DihedralGroup.r_mul_r]
      | sr j =>
        apply Subtype.ext
        simp only [DihedralGroup.r_mul_sr, Subgroup.coe_mul, affineElem_mul, Units.val_one,
          one_mul]
        congr 1
        ring
    | sr i =>
      cases g₂ with
      | r j =>
        apply Subtype.ext
        simp only [DihedralGroup.sr_mul_r, Subgroup.coe_mul, affineElem_mul, Units.val_neg,
          Units.val_one, mul_one]
        congr 1
        ring
      | sr j =>
        apply Subtype.ext
        simp only [DihedralGroup.sr_mul_sr, Subgroup.coe_mul, affineElem_mul, Units.val_neg,
          Units.val_one, neg_mul, one_mul, neg_neg, mul_neg]
        congr 1
        ring

/-- Image of a rotation `DihedralGroup.r i` under `dihedralGroupMulEquiv`. -/
@[simp]
theorem dihedralGroupMulEquiv_r (n : ℕ) (hn : 3 ≤ n) (i : ZMod n) :
    ((dihedralGroupMulEquiv n hn (DihedralGroup.r i) : dihedralSubgroup n) :
        TauCeti.AffineGroup (ZMod n)) =
      affineElem i 1 := rfl

/-- Image of a reflection `DihedralGroup.sr j` under `dihedralGroupMulEquiv`. -/
@[simp]
theorem dihedralGroupMulEquiv_sr (n : ℕ) (hn : 3 ≤ n) (j : ZMod n) :
    ((dihedralGroupMulEquiv n hn (DihedralGroup.sr j) : dihedralSubgroup n) :
        TauCeti.AffineGroup (ZMod n)) =
      affineElem (-j) (-1) := rfl

/-- The finite set `\mathcal{Q}_n^{\mathrm{dih}}` of involutive derangements (quasipolarities)
in the dihedral subgroup `\mathcal{D}_n`. -/
def dihedralQuasipolarities (n : ℕ) [NeZero n] : Finset (TauCeti.AffineGroup (ZMod n)) :=
  (dihedralFinset n).filter (fun π ↦ π ∈ affineDerangements n ∧ π * π = 1)

/-- Definitional unfolding of `dihedralQuasipolarities`. -/
theorem dihedralQuasipolarities_def (n : ℕ) [NeZero n] :
    dihedralQuasipolarities n =
      (dihedralFinset n).filter (fun π ↦ π ∈ affineDerangements n ∧ π * π = 1) := rfl

/-- Membership characterization for `dihedralQuasipolarities n`. -/
theorem mem_dihedralQuasipolarities_iff {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ dihedralQuasipolarities n ↔
      π ∈ dihedralFinset n ∧ π ∈ affineDerangements n ∧ π * π = 1 := by
  rw [dihedralQuasipolarities_def, Finset.mem_filter]

/-! ### Translation closure and primitive-root invariance -/

/-- `translationFinset n` is closed under left-multiplication by translations. -/
theorem inl_mul_mem_translationFinset {n : ℕ} [NeZero n] (w : ZMod n)
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ translationFinset n) :
    SemidirectProduct.inl (Multiplicative.ofAdd w) * π ∈ translationFinset n := by
  rw [mem_translationFinset_iff_right] at hπ ⊢
  rw [inl_ofAdd_eq_affineElem, ← affineGroup_eq_affineElem π, affineElem_mul, affineElem_right,
    one_mul, hπ]

/-- `reflectionFinset n` is closed under left-multiplication by translations. -/
theorem inl_mul_mem_reflectionFinset {n : ℕ} [NeZero n] (w : ZMod n)
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ reflectionFinset n) :
    SemidirectProduct.inl (Multiplicative.ofAdd w) * π ∈ reflectionFinset n := by
  rw [mem_reflectionFinset_iff] at hπ ⊢
  rw [inl_ofAdd_eq_affineElem, ← affineGroup_eq_affineElem π, affineElem_mul, affineElem_right,
    one_mul, hπ]

/-- `dihedralFinset n` is closed under left-multiplication by translations. -/
theorem inl_mul_mem_dihedralFinset {n : ℕ} [NeZero n] (w : ZMod n)
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ dihedralFinset n) :
    SemidirectProduct.inl (Multiplicative.ofAdd w) * π ∈ dihedralFinset n := by
  rw [dihedralFinset_def, Finset.mem_union] at hπ ⊢
  rcases hπ with hT | hR
  · exact Or.inl (inl_mul_mem_translationFinset w hT)
  · exact Or.inr (inl_mul_mem_reflectionFinset w hR)

/-- Primitive-root invariance of `wangSunSubsetSum ζ n (translationFinset n)`. -/
theorem wangSunSubsetSum_translationFinset_primitiveRoot_eq {n : ℕ} [NeZero n] {ζ ζ' : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) :
    wangSunSubsetSum ζ n (translationFinset n) = wangSunSubsetSum ζ' n (translationFinset n) :=
  wangSunSubsetSum_primitiveRoot_eq hζ hζ' (translationFinset n)
    (fun w _ hπ ↦ inl_mul_mem_translationFinset w hπ)

/-- Primitive-root invariance of `wangSunSubsetSum ζ n (reflectionFinset n)`. -/
theorem wangSunSubsetSum_reflectionFinset_primitiveRoot_eq {n : ℕ} [NeZero n] {ζ ζ' : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) :
    wangSunSubsetSum ζ n (reflectionFinset n) = wangSunSubsetSum ζ' n (reflectionFinset n) :=
  wangSunSubsetSum_primitiveRoot_eq hζ hζ' (reflectionFinset n)
    (fun w _ hπ ↦ inl_mul_mem_reflectionFinset w hπ)

/-- Primitive-root invariance of `wangSunSubsetSum ζ n (dihedralFinset n)`. -/
theorem wangSunSubsetSum_dihedralFinset_primitiveRoot_eq {n : ℕ} [NeZero n] {ζ ζ' : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) :
    wangSunSubsetSum ζ n (dihedralFinset n) = wangSunSubsetSum ζ' n (dihedralFinset n) :=
  wangSunSubsetSum_primitiveRoot_eq hζ hζ' (dihedralFinset n)
    (fun w _ hπ ↦ inl_mul_mem_dihedralFinset w hπ)

/-! ### Core translation-fiber summation for fixed linear multiplier -/

private theorem sum_neg_one_pow_range_two_mul (k : ℕ) :
    ∑ r ∈ Finset.range (2 * k), (-1 : ℂ) ^ r = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : (-1 : ℂ) ^ (2 * k) = 1 := (even_two_mul k).neg_one_pow
    have hodd : (-1 : ℂ) ^ (2 * k + 1) = -1 := (odd_two_mul_add_one k).neg_one_pow
    rw [hev, hodd]
    ring

private theorem sum_neg_one_pow_Ico_one {σ : ℕ} (hσ_pos : 0 < σ) (hσ_even : Even σ) :
    ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r = -1 := by
  obtain ⟨k, hk⟩ := hσ_even
  have hσ_eq : σ = 2 * k := by omega
  have h0 : ∑ r ∈ Finset.Ico 0 σ, (-1 : ℂ) ^ r = 0 := by
    rw [Nat.Ico_zero_eq_range, hσ_eq, sum_neg_one_pow_range_two_mul]
  have hinsert : Finset.Ico 0 σ = insert 0 (Finset.Ico 1 σ) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hinsert, Finset.sum_insert (by simp)] at h0
  have h1 : (1 : ℂ) + ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r = 0 := by
    simpa using h0
  calc
    ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r
        = ((1 : ℂ) + ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r) - 1 := by ring
    _ = 0 - 1 := by rw [h1]
    _ = -1 := by ring

/-- Summing `wangSunTerm (exp(2πi/n)) (affineElem u v)` over all derangement translations `u`
for a fixed linear multiplier `v : (ZMod n)ˣ` yields `ε_n(σ) * (n / σ) * J_{n, σ}` where
`σ = sigmaParam n v`. -/
private theorem sum_translation_wangSunTerm (n : ℕ) [NeZero n] (hn : Even n) (v : (ZMod n)ˣ) :
    ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter (fun u ↦ ¬ sigmaParam n v ∣ u.val),
        wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v) =
      (epsSign n (sigmaParam n v) : ℂ) * ((n / sigmaParam n v : ℕ) : ℂ) *
        jBlock n (sigmaParam n v) := by
  let σ : ℕ := sigmaParam n v
  have hσ_pos : 0 < σ := sigmaParam_pos v
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_even : Even σ := even_sigmaParam v hn
  have : NeZero σ := ⟨hσ_ne⟩
  let S : Finset (ZMod n) :=
    (Finset.univ : Finset (ZMod n)).filter (fun u ↦ ¬ σ ∣ u.val)
  let res : ZMod n → ℕ := fun u ↦ ((-(u.val : ℤ)) : ZMod σ).val
  have hmaps : ∀ u ∈ S, res u ∈ Finset.Ico 1 σ := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    by_contra hlt
    have hr0 : res u = 0 := by omega
    have h0 : ((-(u.val : ℤ)) : ZMod σ) = 0 := (ZMod.val_eq_zero _).mp hr0
    have hdvdZ : (σ : ℤ) ∣ -(u.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h0
    have hdvd_nat : σ ∣ u.val := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvdZ)
    exact hu.2 hdvd_nat
  have hfiber : ∀ r ∈ Finset.Ico 1 σ,
      S.filter (fun u ↦ res u = r) =
        (Finset.univ : Finset (ZMod n)).filter (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hur⟩
      have hcast : ((-(u.val : ℤ)) : ZMod σ) = (r : ZMod σ) := by
        rw [← hur]
        exact (ZMod.natCast_zmod_val _).symm
      have hmod : -(u.val : ℤ) ≡ (r : ℤ) [ZMOD σ] := by
        refine (ZMod.intCast_eq_intCast_iff (-(u.val : ℤ)) (r : ℤ) σ).mp ?_
        simpa using hcast
      simpa using hmod.neg
    · intro hmod
      refine ⟨?_, ?_⟩
      · intro hdvd
        have hdvdZ : (σ : ℤ) ∣ (u.val : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
        have hdvd_neg : (σ : ℤ) ∣ -(r : ℤ) := by
          have hadd := dvd_add hdvdZ hmod.dvd
          convert hadd using 1
          ring
        have hdvd_r : σ ∣ r := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd_neg)
        exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2 hdvd_r
      · have hcast : ((-(u.val : ℤ)) : ZMod σ) = (r : ZMod σ) := by
          have h := (ZMod.intCast_eq_intCast_iff (-(u.val : ℤ)) (r : ℤ) σ).mpr (by
            simpa using hmod.neg)
          simpa using h
        dsimp [res]
        rw [hcast, ZMod.val_natCast_of_lt hr.2]
  have hterm : ∀ (r : ℕ) (u : ZMod n),
      u ∈ S.filter (fun u ↦ res u = r) →
        wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v) =
          ((Equiv.Perm.sign
              (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) : ℤ) : ℂ) *
            ((epsSign n σ : ℂ) * (psiBlock n σ r) ^ σ) := by
    intro r u hu
    rw [Finset.mem_filter] at hu
    have huS : ¬ σ ∣ u.val := (Finset.mem_filter.mp hu.1).2
    have hπ : affineElem u v ∈ affineDerangements n :=
      (affineElem_mem_affineDerangements_iff u v).mpr huS
    have hr_mod : (r : ℤ) ≡ -((affineElem u v).left.toAdd.val : ℤ) [ZMOD σ] := by
      have hcast : ((r : ℤ) : ZMod σ) = ((-(u.val : ℤ)) : ZMod σ) := by
        rw [← hu.2]
        dsimp [res]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [affineElem_left_toAdd] using hcast
    have hprod := prod_wangSun_factor_eq_psiBlock_pow hπ (σ := σ) rfl hr_mod
    have hsign :
        ((Equiv.Perm.sign (MulAction.toPerm (affineElem u v) : Equiv.Perm (ZMod n)) : ℤ) : ℂ) =
          ((Equiv.Perm.sign
              (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) : Equiv.Perm (ZMod n)) : ℤ) : ℂ) *
            (epsSign n σ : ℂ) := by
      have h1 := sign_affineElem_int u v
      have h2 := sign_affineElem_mulLeft_eq_epsSign hn v
      have hc := congrArg (Int.cast (R := ℂ)) (h2 ▸ h1)
      simpa using hc
    rw [wangSunTerm_def, hsign, hprod]
    ring
  have hsum_block : ∀ r ∈ Finset.Ico 1 σ,
      (∑ u ∈ S with res u = r,
        wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v)) =
        (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) * ((-1 : ℂ) ^ r * (psiBlock n σ r) ^ σ) := by
    intro r hr
    calc
      (∑ u ∈ S with res u = r,
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v))
          = ∑ u ∈ S.filter (fun u ↦ res u = r),
              ((Equiv.Perm.sign
                  (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) :
                    Equiv.Perm (ZMod n)) : ℤ) : ℂ) *
                ((epsSign n σ : ℂ) * (psiBlock n σ r) ^ σ) := by
            refine Finset.sum_congr rfl fun u hu ↦ hterm r u hu
      _ = (∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
              (fun u ↦ (u.val : ℤ) ≡ -(r : ℤ) [ZMOD σ]),
              ((Equiv.Perm.sign
                  (MulAction.toPerm (affineElem u (1 : (ZMod n)ˣ)) :
                    Equiv.Perm (ZMod n)) : ℤ) : ℂ)) *
            ((epsSign n σ : ℂ) * (psiBlock n σ r) ^ σ) := by
            rw [hfiber r hr, ← Finset.sum_mul]
      _ = (((n / σ : ℕ) : ℂ) * (-1 : ℂ) ^ r) *
            ((epsSign n σ : ℂ) * (psiBlock n σ r) ^ σ) := by
            have hz0 := sum_zmod_translation_sign_modEq hn v (σ := σ) rfl r
            rw [← Int.natCast_ediv n σ] at hz0
            have hz := congrArg (Int.cast (R := ℂ)) hz0
            simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
              Int.cast_neg, Int.cast_one] at hz
            rw [hz]
      _ = (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) *
            ((-1 : ℂ) ^ r * (psiBlock n σ r) ^ σ) := by ring
  calc
    (∑ u ∈ S, wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v))
        = ∑ r ∈ Finset.Ico 1 σ, ∑ u ∈ S with res u = r,
            wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ r ∈ Finset.Ico 1 σ,
          (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) * ((-1 : ℂ) ^ r * (psiBlock n σ r) ^ σ) :=
          Finset.sum_congr rfl hsum_block
    _ = (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) *
          ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r * (psiBlock n σ r) ^ σ := by
          rw [← Finset.mul_sum]
    _ = (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) * jBlock n σ := by
          congr 1
          by_cases hN : Even (n / σ)
          · rw [jBlock_of_even hN]
            have hpsi :
                ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r * (psiBlock n σ r) ^ σ =
                  ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [psiBlock_of_even _ hN, one_pow, mul_one]
            rw [hpsi, sum_neg_one_pow_Ico_one hσ_pos hσ_even]
          · rw [jBlock_of_not_even hN, cotSum_def]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [psiBlock_of_not_even _ hN]
            simp

/-! ### Section 4: Cyclic and dihedral subgroups -/

private theorem epsSign_self_eq_one {n : ℕ} (hn : Even n) : epsSign n n = 1 := by
  rw [epsSign_def]
  obtain ⟨m, hm⟩ := hn.two_dvd
  have hdiv : n / 2 = m := by omega
  have hmul : n * (n / 2 - 1) = 2 * (m * (m - 1)) := by
    rw [hdiv, hm]
    ring
  rw [hmul, Nat.mul_div_right _ zero_lt_two]
  rcases Nat.even_or_odd m with hm_ev | hm_od
  · exact (hm_ev.mul_right (m - 1)).neg_one_pow
  · have hm1 : Even (m - 1) := by
      obtain ⟨t, ht⟩ := hm_od
      exact ⟨t, by omega⟩
    exact (hm1.mul_left m).neg_one_pow

private theorem cotSum_two : cotSum 2 = 0 := by
  rw [cotSum_def]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  have harg : Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  simp

/-- Proposition (Translations): for even `n ≠ 0`,
`S_n(\mathcal{T}_n) = C_n`. -/
theorem wangSunSubsetSum_translationFinset (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n (translationFinset n) =
      cotSum n := by
  rw [wangSunSubsetSum_def]
  have hsum :
      (∑ π ∈ translationFinset n ∩ affineDerangements n,
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) π) =
        ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
            (fun u ↦ ¬ sigmaParam n (1 : (ZMod n)ˣ) ∣ u.val),
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u 1) := by
    refine Finset.sum_nbij' (fun π ↦ π.left.toAdd) (fun u ↦ affineElem u 1) ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_inter, mem_translationFinset_iff_right,
        mem_affineDerangements_iff_not_dvd] at hπ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hπ.1] using hπ.2
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_inter, mem_translationFinset_iff_right, affineElem_mem_affineDerangements_iff]
      exact ⟨rfl, hu.2⟩
    · intro π hπ
      rw [Finset.mem_inter, mem_translationFinset_iff_right] at hπ
      rw [← hπ.1, affineGroup_eq_affineElem]
    · intro u _
      rfl
    · intro π hπ
      rw [Finset.mem_inter, mem_translationFinset_iff_right] at hπ
      conv_lhs => rw [← affineGroup_eq_affineElem π, hπ.1]
  rw [hsum, sum_translation_wangSunTerm n hn 1, sigmaParam_one, epsSign_self_eq_one hn,
    Nat.div_self (NeZero.pos n)]
  rw [jBlock_of_not_even (by rw [Nat.div_self (NeZero.pos n)]; decide)]
  simp

/-- Primitive-root version of the translation subset evaluation: for any primitive `n`-th root
of unity `ζ` with even `n ≠ 0`, `S_n(\mathcal{T}_n) = C_n`. -/
theorem wangSunSubsetSum_translationFinset_of_isPrimitiveRoot (n : ℕ) [NeZero n] (hn : Even n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    wangSunSubsetSum ζ n (translationFinset n) = cotSum n := by
  rw [wangSunSubsetSum_translationFinset_primitiveRoot_eq hζ
      (Complex.isPrimitiveRoot_exp n (NeZero.ne n)),
    wangSunSubsetSum_translationFinset n hn]

/-- Reflective derangement contribution: for even `n ≠ 0`,
`S_n(\mathcal{R}_n) = [4 \mid n] \frac{n}{2}`. -/
theorem wangSunSubsetSum_reflections (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n (reflectionFinset n) =
      if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 := by
  rw [wangSunSubsetSum_def]
  have hsum :
      (∑ π ∈ reflectionFinset n ∩ affineDerangements n,
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) π) =
        ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter
            (fun u ↦ ¬ sigmaParam n (-1 : (ZMod n)ˣ) ∣ u.val),
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u (-1)) := by
    refine Finset.sum_nbij' (fun π ↦ π.left.toAdd) (fun u ↦ affineElem u (-1)) ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_inter, mem_reflectionFinset_iff, mem_affineDerangements_iff_not_dvd] at hπ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hπ.1] using hπ.2
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_inter, mem_reflectionFinset_iff, affineElem_mem_affineDerangements_iff]
      exact ⟨rfl, hu.2⟩
    · intro π hπ
      rw [Finset.mem_inter, mem_reflectionFinset_iff] at hπ
      rw [← hπ.1, affineGroup_eq_affineElem]
    · intro u _
      rfl
    · intro π hπ
      rw [Finset.mem_inter, mem_reflectionFinset_iff] at hπ
      conv_lhs => rw [← affineGroup_eq_affineElem π, hπ.1]
  have hσ2 : sigmaParam n (-1 : (ZMod n)ˣ) = 2 := by
    rw [sigmaParam_neg_one, Nat.gcd_eq_left hn.two_dvd]
  rw [hsum, sum_translation_wangSunTerm n hn (-1), hσ2]
  by_cases h4 : 4 ∣ n
  · have hdiv_even : Even (n / 2) := by
      obtain ⟨k, hk⟩ := h4
      exact ⟨k, by omega⟩
    have hn_ge : 4 ≤ n := Nat.le_of_dvd (NeZero.pos n) h4
    have hdiv_odd : Odd (n / 2 - 1) := by
      obtain ⟨k, hk⟩ := h4
      have hk1 : 1 ≤ k := by omega
      exact ⟨k - 1, by omega⟩
    have heps : epsSign n 2 = -1 := by
      rw [epsSign_def, Nat.mul_div_cancel_left (n / 2 - 1) zero_lt_two,
        hdiv_odd.neg_one_pow]
    rw [heps, jBlock_of_even hdiv_even]
    split_ifs
    push_cast
    ring
  · have hdiv_not_even : ¬ Even (n / 2) := by
      intro hev
      apply h4
      obtain ⟨k, hk⟩ := hev
      obtain ⟨m, hm⟩ := hn.two_dvd
      exact ⟨k, by omega⟩
    rw [jBlock_of_not_even hdiv_not_even, cotSum_two, mul_zero]
    split_ifs
    rfl

/-- Primitive-root version of the reflective derangement evaluation. -/
theorem wangSunSubsetSum_reflections_of_isPrimitiveRoot (n : ℕ) [NeZero n] (hn : Even n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    wangSunSubsetSum ζ n (reflectionFinset n) =
      if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 := by
  rw [wangSunSubsetSum_reflectionFinset_primitiveRoot_eq hζ
      (Complex.isPrimitiveRoot_exp n (NeZero.ne n)),
    wangSunSubsetSum_reflections n hn]

/-- Theorem (Dihedral derangements): for even `n ≥ 4`,
`S_n(\mathcal{D}_n) = C_n + [4 \mid n] \frac{n}{2}`. -/
theorem wangSunSubsetSum_dihedralFinset (n : ℕ) [NeZero n] (hn : Even n) (hn4 : 4 ≤ n) :
    wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n (dihedralFinset n) =
      cotSum n + if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 := by
  have hdisj : Disjoint (translationFinset n ∩ affineDerangements n)
      (reflectionFinset n ∩ affineDerangements n) :=
    (disjoint_translationFinset_reflectionFinset (by omega : 3 ≤ n)).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hunion :
      dihedralFinset n ∩ affineDerangements n =
        (translationFinset n ∩ affineDerangements n) ∪
          (reflectionFinset n ∩ affineDerangements n) := by
    rw [dihedralFinset_def, Finset.union_inter_distrib_right]
  rw [wangSunSubsetSum_def, hunion, Finset.sum_union hdisj, ← wangSunSubsetSum_def,
    ← wangSunSubsetSum_def, wangSunSubsetSum_translationFinset n hn,
    wangSunSubsetSum_reflections n hn]

/-- Primitive-root version of the dihedral derangements theorem: for even `n ≥ 4` and any
primitive `n`-th root of unity `ζ`, `S_n(\mathcal{D}_n) = C_n + [4 \mid n] \frac{n}{2}`. -/
theorem wangSunSubsetSum_dihedralFinset_of_isPrimitiveRoot (n : ℕ) [NeZero n] (hn : Even n)
    (hn4 : 4 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    wangSunSubsetSum ζ n (dihedralFinset n) =
      cotSum n + if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 := by
  rw [wangSunSubsetSum_dihedralFinset_primitiveRoot_eq hζ
      (Complex.isPrimitiveRoot_exp n (NeZero.ne n)),
    wangSunSubsetSum_dihedralFinset n hn hn4]

private theorem wangSunTerm_eq_zero_of_translation_involutive {n : ℕ} [NeZero n] (hn : Even n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {π : TauCeti.AffineGroup (ZMod n)}
    (hπ : π ∈ affineDerangements n) (hright : π.right = 1) (hsq : π * π = 1) :
    wangSunTerm ζ π = 0 := by
  let u : ZMod n := π.left.toAdd
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hnot : ¬ sigmaParam n π.right ∣ u.val := (mem_affineDerangements_iff_not_dvd π).mp hπ
    apply hnot
    rw [hu0, ZMod.val_zero]
    exact dvd_zero _
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu_ne ((ZMod.val_eq_zero _).mp h0)
  have hu_lt : u.val < n := ZMod.val_lt u
  have h2u : u + u = 0 := by
    have hmul : π * π = affineElem (u + u) 1 := by
      conv_lhs => rw [← affineGroup_eq_affineElem π, hright]
      rw [affineElem_mul, Units.val_one, one_mul, mul_one]
    rw [hmul, ← affineElem_one, affineElem_inj] at hsq
    exact hsq.1
  have hdvd : n ∣ 2 * u.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, two_mul, h2u]
  have h2u_eq : 2 * u.val = n := by
    obtain ⟨k, hk⟩ := hdvd
    rcases k with _ | _ | k
    · omega
    · omega
    · have hle : n ≤ n * (k + 1) := Nat.le_mul_of_pos_right n (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hk
      omega
  have hu_val : u.val = n / 2 := by omega
  have hneg_u : -u = u := neg_eq_iff_add_eq_zero.mpr h2u
  have hdiff0 : ((0 : ZMod n) - (π • (0 : ZMod n) : ZMod n)).val = n / 2 := by
    rw [TauCeti.AffineGroup.smul_def, mul_zero, add_zero, zero_sub]
    change (-u).val = n / 2
    rw [hneg_u, hu_val]
  have hhalf_pos : 0 < n / 2 := by omega
  have hhalf_lt : n / 2 < n := by omega
  have hζ_half_sq : (ζ ^ (n / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (n / 2) 2, Nat.two_mul_div_two_of_even hn, hζ.pow_eq_one]
  have hζ_half_ne : ζ ^ (n / 2) ≠ 1 := by
    intro h1
    have hdvd_half : n ∣ n / 2 := (hζ.pow_eq_one_iff_dvd (n / 2)).mp h1
    exact Nat.not_dvd_of_pos_of_lt hhalf_pos hhalf_lt hdvd_half
  have hζ_half_neg : ζ ^ (n / 2) = -1 := by
    rcases sq_eq_one_iff.mp hζ_half_sq with h1 | hneg
    · exact absurd h1 hζ_half_ne
    · exact hneg
  have hprod0 :
      ∏ x : ZMod n,
          (1 + ζ ^ (x - (π • x : ZMod n)).val) / (1 - ζ ^ (x - (π • x : ZMod n)).val) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod n)) ?_
    rw [hdiff0, hζ_half_neg]
    ring
  rw [wangSunTerm_def, hprod0, mul_zero]

/-- Primitive-root version of the dihedral quasipolarities corollary: for even `n ≥ 4` and any
primitive `n`-th root of unity `ζ`,
`S_n(\mathcal{Q}_n^{\mathrm{dih}}) = [4 \mid n] \frac{n}{2}`. -/
theorem wangSunSubsetSum_dihedralQuasipolarities_of_isPrimitiveRoot (n : ℕ) [NeZero n]
    (hn : Even n) (hn4 : 4 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    wangSunSubsetSum ζ n (dihedralQuasipolarities n) =
      if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 := by
  have hQ_sub : dihedralQuasipolarities n ∩ affineDerangements n = dihedralQuasipolarities n := by
    ext π
    rw [Finset.mem_inter, mem_dihedralQuasipolarities_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.1⟩⟩
  rw [wangSunSubsetSum_def, hQ_sub,
    ← Finset.sum_filter_add_sum_filter_not (dihedralQuasipolarities n) (fun π ↦ π.right = 1)]
  have htrans_zero :
      ∑ π ∈ (dihedralQuasipolarities n).filter (fun π ↦ π.right = 1), wangSunTerm ζ π = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    rw [Finset.mem_filter, mem_dihedralQuasipolarities_iff] at hπ
    exact wangSunTerm_eq_zero_of_translation_involutive hn hζ hπ.1.2.1 hπ.2 hπ.1.2.2
  have hrefl_eq :
      (dihedralQuasipolarities n).filter (fun π ↦ ¬ π.right = 1) =
        reflectionFinset n ∩ affineDerangements n := by
    ext π
    rw [Finset.mem_filter, Finset.mem_inter, mem_dihedralQuasipolarities_iff,
      mem_dihedralFinset_iff_right, mem_reflectionFinset_iff]
    constructor
    · rintro ⟨⟨hright, hder, _⟩, hne1⟩
      exact ⟨hright.resolve_left hne1, hder⟩
    · rintro ⟨hright, hder⟩
      refine ⟨⟨Or.inr hright, hder, ?_⟩, ?_⟩
      · rw [← affineGroup_eq_affineElem π, hright, affineElem_mul, Units.val_neg, Units.val_one,
          neg_one_mul, add_neg_cancel, mul_neg_one, neg_neg, affineElem_one]
      · rw [hright]
        exact (one_ne_neg_one_units_zmod (by omega : 3 ≤ n)).symm
  rw [htrans_zero, zero_add, hrefl_eq, ← wangSunSubsetSum_def,
    wangSunSubsetSum_reflections_of_isPrimitiveRoot n hn hζ]

/-- Corollary (Dihedral quasipolarities): for even `n ≥ 4`,
`S_n(\mathcal{Q}_n^{\mathrm{dih}}) = [4 \mid n] \frac{n}{2}`. -/
theorem wangSunSubsetSum_dihedralQuasipolarities (n : ℕ) [NeZero n] (hn : Even n) (hn4 : 4 ≤ n) :
    wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n (dihedralQuasipolarities n) =
      if 4 ∣ n then ((n / 2 : ℕ) : ℂ) else 0 :=
  wangSunSubsetSum_dihedralQuasipolarities_of_isPrimitiveRoot n hn hn4
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n))

/-! ### Section 5: Affine Wang--Sun divisor reduction -/

/-- Theorem (Affine Wang--Sun reduction): for even `n ≠ 0`,
`S_n = \sum_{\sigma \mid n,\, \sigma\ \mathrm{even}} \epsilon_n(\sigma) N_n(\sigma)`
` \frac{n}{\sigma} J_{n,\sigma}`. -/
theorem wangSunSum_eq_sum_even_divisors (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSum n =
      ∑ σ ∈ n.divisors.filter Even,
        (epsSign n σ : ℂ) * (localCount n σ : ℂ) * ((n / σ : ℕ) : ℂ) * jBlock n σ := by
  rw [wangSunSum_eq_sum_affineDerangements]
  have hprod_bij :
      ∑ π ∈ affineDerangements n,
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) π =
        ∑ p ∈ ((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n)ˣ)).filter
            (fun p ↦ ¬ sigmaParam n p.2 ∣ p.1.val),
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem p.1 p.2) := by
    refine Finset.sum_nbij' (fun π ↦ (π.left.toAdd, π.right)) (fun p ↦ affineElem p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [mem_affineDerangements_iff_not_dvd] at hπ
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hπ⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact (affineElem_mem_affineDerangements_iff p.1 p.2).mpr hp.2
    · intro π _
      exact affineGroup_eq_affineElem π
    · intro p _
      rfl
    · intro π _
      dsimp
      rw [affineGroup_eq_affineElem π]
  have hswap :
      (∑ p ∈ ((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n)ˣ)).filter
            (fun p ↦ ¬ sigmaParam n p.2 ∣ p.1.val),
          wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem p.1 p.2)) =
        ∑ v : (ZMod n)ˣ,
          ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter (fun u ↦ ¬ sigmaParam n v ∣ u.val),
            wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_filter]
  have heval_v :
      (∑ v : (ZMod n)ˣ,
          ∑ u ∈ (Finset.univ : Finset (ZMod n)).filter (fun u ↦ ¬ sigmaParam n v ∣ u.val),
            wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) (affineElem u v)) =
        ∑ v : (ZMod n)ˣ,
          (epsSign n (sigmaParam n v) : ℂ) * ((n / sigmaParam n v : ℕ) : ℂ) *
            jBlock n (sigmaParam n v) :=
    Finset.sum_congr rfl fun v _ ↦ sum_translation_wangSunTerm n hn v
  have hmaps : ∀ v ∈ (Finset.univ : Finset (ZMod n)ˣ),
      sigmaParam n v ∈ n.divisors.filter Even := by
    intro v _
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨sigmaParam_dvd n v, NeZero.ne n⟩, even_sigmaParam v hn⟩
  have hfib :
      (∑ v : (ZMod n)ˣ,
          (epsSign n (sigmaParam n v) : ℂ) * ((n / sigmaParam n v : ℕ) : ℂ) *
            jBlock n (sigmaParam n v)) =
        ∑ σ ∈ n.divisors.filter Even,
          (epsSign n σ : ℂ) * (localCount n σ : ℂ) * ((n / σ : ℕ) : ℂ) * jBlock n σ := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps
      (fun σ ↦ (epsSign n σ : ℂ) * ((n / σ : ℕ) : ℂ) * jBlock n σ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← localCount_eq_card σ]
    ring
  rw [hprod_bij, hswap, heval_v, hfib]

/-- Division-form variant of `wangSunSum_eq_sum_even_divisors`, writing `(n : ℂ) / (σ : ℂ)` in
place of `((n / σ : ℕ) : ℂ)`. -/
theorem wangSunSum_eq_sum_even_divisors_div (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSum n =
      ∑ σ ∈ n.divisors.filter Even,
        (epsSign n σ : ℂ) * (localCount n σ : ℂ) * ((n : ℂ) / (σ : ℂ)) * jBlock n σ := by
  rw [wangSunSum_eq_sum_even_divisors n hn]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_mem := (Finset.mem_filter.mp hσ).1
  have hσ_dvd : σ ∣ n := Nat.dvd_of_mem_divisors hσ_mem
  have hσ_ne : (σ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hσ_mem).ne'
  have hdiv : ((n / σ : ℕ) : ℂ) = (n : ℂ) / (σ : ℂ) := by
    rw [eq_div_iff hσ_ne]
    exact_mod_cast Nat.div_mul_cancel hσ_dvd
  rw [hdiv]

/-- Remark (2-primary part): if `n ≠ 0` is even, `σ ∣ n`, and `n / σ` is odd, then `σ` carries
the full `2`-primary valuation of `n` (`σ.factorization 2 = n.factorization 2`) and `σ` is even. -/
theorem factorization_two_eq_of_not_even_div {n σ : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hσ : σ ∣ n) (hodd : ¬ Even (n / σ)) :
    σ.factorization 2 = n.factorization 2 ∧ Even σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ))
  have hq0 : n / σ ≠ 0 := by
    intro hq
    have hmul := Nat.mul_div_cancel' hσ
    rw [hq, mul_zero] at hmul
    exact hn0 hmul.symm
  have hnot2 : ¬ 2 ∣ n / σ := fun h2 ↦ hodd (even_iff_two_dvd.mpr h2)
  have hq_fac : (n / σ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot2
  have hfac_eq : σ.factorization 2 = n.factorization 2 := by
    have hmul_fac : n.factorization 2 = (σ * (n / σ)).factorization 2 := by
      rw [Nat.mul_div_cancel' hσ]
    rw [Nat.factorization_mul hσ0 hq0, Finsupp.add_apply, hq_fac, add_zero] at hmul_fac
    exact hmul_fac.symm
  have hσ_even : Even σ := by
    have hmul : Even (σ * (n / σ)) := by
      rwa [Nat.mul_div_cancel' hσ]
    exact (Nat.even_mul.mp hmul).resolve_right hodd
  exact ⟨hfac_eq, hσ_even⟩

/-- Remark (positivity of multiplication sign in the cotangent case): if `n ≠ 0` is even,
`σ ∣ n`, and `n / σ` is odd, then `epsSign n σ = 1`. -/
theorem epsSign_eq_one_of_not_even_div {n σ : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hσ : σ ∣ n) (hodd : ¬ Even (n / σ)) :
    epsSign n σ = 1 := by
  obtain ⟨hfac, hσ_even⟩ := factorization_two_eq_of_not_even_div hn hn0 hσ hodd
  rw [epsSign_def]
  have heven_exp : Even (σ * (n / 2 - 1) / 2) := by
    rcases Nat.even_or_odd (n / 2) with hm_ev | hm_od
    · have h4n : 4 ∣ n := by
        obtain ⟨k, hk⟩ := hm_ev.two_dvd
        obtain ⟨m, hm⟩ := hn.two_dvd
        exact ⟨k, by omega⟩
      have h2_le_n : 2 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h4n)
      have hσ0 : σ ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hσ))
      have h4σ : 4 ∣ σ := by
        have h22 : 2 ^ 2 ∣ σ :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hσ0).mpr (by omega)
        simpa using h22
      obtain ⟨c, hc⟩ := h4σ
      have hmul : σ * (n / 2 - 1) = 2 * (2 * (c * (n / 2 - 1))) := by
        rw [hc]
        ring
      rw [hmul, Nat.mul_div_right _ zero_lt_two]
      exact even_two_mul _
    · have hm1_ev : Even (n / 2 - 1) := by
        obtain ⟨k, hk⟩ := hm_od
        exact ⟨k, by omega⟩
      obtain ⟨a, ha⟩ := hσ_even.two_dvd
      obtain ⟨b, hb⟩ := hm1_ev.two_dvd
      have hmul : σ * (n / 2 - 1) = 2 * (2 * (a * b)) := by
        rw [ha, hb]
        ring
      rw [hmul, Nat.mul_div_right _ zero_lt_two]
      exact even_two_mul _
  exact heven_exp.neg_one_pow

/-- Simplified divisor formula using `epsSign n σ = 1` in the cotangent case `¬ Even (n / σ)`. -/
theorem wangSunSum_eq_sum_even_divisors_simplified (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSum n =
      ∑ σ ∈ n.divisors.filter Even,
        (localCount n σ : ℂ) * ((n / σ : ℕ) : ℂ) *
          if Even (n / σ) then -(epsSign n σ : ℂ) else cotSum σ := by
  rw [wangSunSum_eq_sum_even_divisors n hn]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_mem := (Finset.mem_filter.mp hσ).1
  have hσ_dvd : σ ∣ n := Nat.dvd_of_mem_divisors hσ_mem
  rw [jBlock_def]
  split_ifs with hN
  · ring
  · rw [epsSign_eq_one_of_not_even_div hn (NeZero.ne n) hσ_dvd hN]
    push_cast
    ring

/-! ### Computable rational evaluator `wangSunSumRat` -/

/-- Computable rational-arithmetic evaluator for the full affine Wang--Sun sum `S_n` when `n`
is even. -/
def wangSunSumRat (n : ℕ) : ℚ :=
  ∑ σ ∈ n.divisors.filter Even,
    (epsSign n σ : ℚ) * (localCount n σ : ℚ) * ((n / σ : ℕ) : ℚ) *
      if Even (n / σ) then -1 else cotSumRat σ

/-- Definitional unfolding of `wangSunSumRat`. -/
theorem wangSunSumRat_def (n : ℕ) :
    wangSunSumRat n =
      ∑ σ ∈ n.divisors.filter Even,
        (epsSign n σ : ℚ) * (localCount n σ : ℚ) * ((n / σ : ℕ) : ℚ) *
          if Even (n / σ) then -1 else cotSumRat σ := rfl

/-- Exact bridge `wangSunSum n = (wangSunSumRat n : ℂ)` for every even `n ≠ 0`. -/
theorem wangSunSum_eq_wangSunSumRat (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSum n = (wangSunSumRat n : ℂ) := by
  rw [wangSunSum_eq_sum_even_divisors n hn, wangSunSumRat_def]
  push_cast
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_even : Even σ := (Finset.mem_filter.mp hσ).2
  rw [jBlock_def]
  split_ifs
  · push_cast
    rfl
  · rw [cotSum_eq_cotSumRat hσ_even]

end Papers.arxiv_2610_02806
