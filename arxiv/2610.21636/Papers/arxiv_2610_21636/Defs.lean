module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee and Abisek Dewan,
   "An Eventown Result for Multisets", arXiv:2610.21636 (v1),
   https://arxiv.org/abs/2610.21636. Original paper copyright (c) 2026 Anirban Banerjee and
   Abisek Dewan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Multiset Eventown Families, Multiplicity Vectors, and Extremal Constructions

Foundational definitions, multiset-to-vector bridges, coordinate slice bounds, and extremal
constructions for the multiset Eventown problem of Banerjee and Dewan (`arXiv:2610.21636v1`).

## Main declarations

- `IsMBounded`, `IsEventownFamily`, `vecToMultiset`, `multisetToVec`, `boundedMultisetEquiv`,
  `card_inter_eq_multisetInterCard`, `card_inter_vecToMultiset`: genuine multiset model and
  intersection-preserving bijection with `{0, …, m}^n`.
- `boundedMultisetVecs`, `multisetInterCard`, `IsMultisetEventown`, `multisetEventownMax`:
  multiplicity-vector Eventown families and $E_m(n)$.
- `evenMults`, `oddMults`, `allowedEven`, `allowedOdd`, `pairFamilyA`, `pairFamilyB`,
  `permuteCoords`, `evenExtremalFamily`, `oddExtremalFamily`,
  `exists_perm_oddExtremalFamily_eq_iff`: parity sets, mod-$2$ minimum identities, coordinate
  permutations, and non-isomorphic extremal constructions.
- `insertCoord`, `removeCoord`, `evenExts`, `oddExts`, `evenBaseTuples`, `oddBaseTuples`,
  `maxEvenExts`, `maxOddExts`, `maxEvenExts_add_maxOddExts_le`,
  `exists_threshold_of_maxEvenExts_add_maxOddExts_eq`: coordinate insertion $\iota_j(s, u)$,
  extension-count bound $a_j + b_j \le q + 1 + \delta$, and sharp threshold separation.

## Source correspondence

- `main.tex`, §1.1 (lines 145–162), §1.2 & §2 (lines 190–197,
  300–317, 340), and Lemma 2.2 (lines 241–293, 466–478).
-/

public section

namespace Papers.arxiv_2610_21636

open scoped Finset

section General

variable {α : Type*} [DecidableEq α]

/-- A multiset `M` is `m`-bounded if every element has multiplicity at most `m`. -/
def IsMBounded (m : ℕ) (M : Multiset α) : Prop := ∀ i : α, M.count i ≤ m
lemma isMBounded_def (m : ℕ) (M : Multiset α) : IsMBounded m M = ∀ i : α, M.count i ≤ m := by rfl
@[simp, grind =] lemma isMBounded_iff {m : ℕ} {M : Multiset α} :
    IsMBounded m M ↔ ∀ i : α, M.count i ≤ m := by rfl

/-- A finite family `ℳ` of multisets is an `m`-bounded Eventown family if every member is
`m`-bounded and every pair of members has even multiset intersection cardinality. -/
def IsEventownFamily (m : ℕ) (ℳ : Finset (Multiset α)) : Prop :=
  (∀ M ∈ ℳ, IsMBounded m M) ∧ ∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, Even (M₁ ∩ M₂).card
lemma isEventownFamily_def (m : ℕ) (ℳ : Finset (Multiset α)) :
    IsEventownFamily m ℳ =
      ((∀ M ∈ ℳ, IsMBounded m M) ∧ ∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, Even (M₁ ∩ M₂).card) := by rfl
@[simp, grind =] lemma isEventownFamily_iff {m : ℕ} {ℳ : Finset (Multiset α)} :
    IsEventownFamily m ℳ ↔
      (∀ M ∈ ℳ, IsMBounded m M) ∧ ∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, Even (M₁ ∩ M₂).card := by rfl

end General

section FinVec
variable {n : ℕ}

/-- Converts a multiplicity vector `x : Fin n → ℕ` to the corresponding multiset on `Fin n`. -/
def vecToMultiset (x : Fin n → ℕ) : Multiset (Fin n) := ∑ i : Fin n, Multiset.replicate (x i) i
lemma vecToMultiset_def (x : Fin n → ℕ) :
    vecToMultiset x = ∑ i : Fin n, Multiset.replicate (x i) i := by rfl

/-- Extracts the multiplicity vector `Fin n → ℕ` of a multiset on `Fin n`. -/
def multisetToVec (M : Multiset (Fin n)) (i : Fin n) : ℕ := M.count i
lemma multisetToVec_def (M : Multiset (Fin n)) : multisetToVec M = fun i ↦ M.count i := by rfl
@[simp, grind =] lemma multisetToVec_apply (M : Multiset (Fin n)) (i : Fin n) :
    multisetToVec M i = M.count i := by rfl

@[simp] lemma count_vecToMultiset (x : Fin n → ℕ) (i : Fin n) :
    (vecToMultiset x).count i = x i := by
  rw [vecToMultiset_def, Multiset.count_sum']; simp [Multiset.count_replicate]
@[simp] lemma multisetToVec_vecToMultiset (x : Fin n → ℕ) :
    multisetToVec (vecToMultiset x) = x := by ext i; simp
@[simp] lemma vecToMultiset_multisetToVec (M : Multiset (Fin n)) :
    vecToMultiset (multisetToVec M) = M := by ext i; simp

lemma vecToMultiset_injective : Function.Injective (vecToMultiset (n := n)) :=
  Function.LeftInverse.injective multisetToVec_vecToMultiset
lemma multisetToVec_injective : Function.Injective (multisetToVec (n := n)) :=
  Function.LeftInverse.injective vecToMultiset_multisetToVec
lemma isMBounded_vecToMultiset_iff {m : ℕ} {x : Fin n → ℕ} :
    IsMBounded m (vecToMultiset x) ↔ ∀ i, x i ≤ m := by simp

/-- Canonical equivalence between `m`-bounded multisets on `Fin n` and `{0, …, m}^n`. -/
def boundedMultisetEquiv (m n : ℕ) :
    {M : Multiset (Fin n) // IsMBounded m M} ≃ {x : Fin n → ℕ // ∀ i, x i ≤ m} where
  toFun M := ⟨multisetToVec M.1, fun i ↦ M.2 i⟩
  invFun x := ⟨vecToMultiset x.1, isMBounded_vecToMultiset_iff.mpr x.2⟩
  left_inv M := Subtype.ext (vecToMultiset_multisetToVec M.1)
  right_inv x := Subtype.ext (multisetToVec_vecToMultiset x.1)
@[simp] lemma boundedMultisetEquiv_apply (m n : ℕ)
    (M : {M : Multiset (Fin n) // IsMBounded m M}) :
    (boundedMultisetEquiv m n M).1 = multisetToVec M.1 := by rfl
@[simp] lemma boundedMultisetEquiv_symm_apply (m n : ℕ)
    (x : {x : Fin n → ℕ // ∀ i, x i ≤ m}) :
    ((boundedMultisetEquiv m n).symm x).1 = vecToMultiset x.1 := by rfl
end FinVec

section BoundedVecs
/-- The ambient finite set `{0, …, m}^n` of all `m`-bounded multiplicity vectors on `Fin n`. -/
def boundedMultisetVecs (m n : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ Finset.Iic m
lemma boundedMultisetVecs_def (m n : ℕ) :
    boundedMultisetVecs m n = Fintype.piFinset fun _ ↦ Finset.Iic m := by rfl
@[simp, grind =] lemma mem_boundedMultisetVecs {m n : ℕ} {x : Fin n → ℕ} :
    x ∈ boundedMultisetVecs m n ↔ ∀ i, x i ≤ m := by simp [boundedMultisetVecs_def]
@[simp] lemma card_boundedMultisetVecs (m n : ℕ) :
    #(boundedMultisetVecs m n) = (m + 1) ^ n := by simp [boundedMultisetVecs_def]
lemma zero_mem_boundedMultisetVecs (m n : ℕ) : (0 : Fin n → ℕ) ∈ boundedMultisetVecs m n := by simp
lemma boundedMultisetVecs_nonempty (m n : ℕ) : (boundedMultisetVecs m n).Nonempty :=
  ⟨0, zero_mem_boundedMultisetVecs m n⟩
end BoundedVecs

section InterCard
variable {n : ℕ}
/-- Multiset intersection cardinality $I(x, y) = \sum_i \min(x_i, y_i)$ on `Fin n → ℕ`. -/
def multisetInterCard (x y : Fin n → ℕ) : ℕ := ∑ i : Fin n, min (x i) (y i)
lemma multisetInterCard_def (x y : Fin n → ℕ) :
    multisetInterCard x y = ∑ i : Fin n, min (x i) (y i) := by rfl
lemma multisetInterCard_comm (x y : Fin n → ℕ) : multisetInterCard x y = multisetInterCard y x := by
  simp only [multisetInterCard_def, min_comm]
lemma multisetInterCard_self (x : Fin n → ℕ) : multisetInterCard x x = ∑ i : Fin n, x i := by
  simp [multisetInterCard_def]
@[simp] lemma multisetInterCard_zero_left (y : Fin n → ℕ) : multisetInterCard 0 y = 0 := by
  simp [multisetInterCard_def]
@[simp] lemma multisetInterCard_zero_right (x : Fin n → ℕ) : multisetInterCard x 0 = 0 := by
  simp [multisetInterCard_def]
end InterCard

lemma card_inter_eq_multisetInterCard {n : ℕ} (M₁ M₂ : Multiset (Fin n)) :
    (M₁ ∩ M₂).card = multisetInterCard (multisetToVec M₁) (multisetToVec M₂) := by
  have hcard : ∀ M : Multiset (Fin n), M.card = ∑ i : Fin n, M.count i := fun M ↦ by
    conv_lhs => rw [← vecToMultiset_multisetToVec M, vecToMultiset_def]
    simp
  rw [hcard, multisetInterCard_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Multiset.count_inter]; rfl
lemma card_inter_vecToMultiset {n : ℕ} (x y : Fin n → ℕ) :
    (vecToMultiset x ∩ vecToMultiset y).card = multisetInterCard x y := by
  simp [card_inter_eq_multisetInterCard]

section Eventown
/-- A finite family `ℱ` of multiplicity vectors is an `m`-bounded multiset Eventown family if every
member is bounded by `m` and every pair of members has even `multisetInterCard`. -/
def IsMultisetEventown (m : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) : Prop :=
  (∀ x ∈ ℱ, ∀ i, x i ≤ m) ∧ ∀ x ∈ ℱ, ∀ y ∈ ℱ, Even (multisetInterCard x y)
/-- Decidability of `IsMultisetEventown`. -/
instance instDecidableIsMultisetEventown (m : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    Decidable (IsMultisetEventown m ℱ) :=
  decidable_of_iff ((∀ x ∈ ℱ, ∀ i, x i ≤ m) ∧ ∀ x ∈ ℱ, ∀ y ∈ ℱ, multisetInterCard x y % 2 = 0)
    (by simp [IsMultisetEventown, Nat.even_iff])
lemma isMultisetEventown_def (m : ℕ) {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    IsMultisetEventown m ℱ =
      ((∀ x ∈ ℱ, ∀ i, x i ≤ m) ∧ ∀ x ∈ ℱ, ∀ y ∈ ℱ, Even (multisetInterCard x y)) := by rfl
@[simp, grind =] lemma isMultisetEventown_iff {m n : ℕ} {ℱ : Finset (Fin n → ℕ)} :
    IsMultisetEventown m ℱ ↔
      (∀ x ∈ ℱ, ∀ i, x i ≤ m) ∧ ∀ x ∈ ℱ, ∀ y ∈ ℱ, Even (multisetInterCard x y) := by rfl
lemma IsMultisetEventown.subset_boundedMultisetVecs {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) : ℱ ⊆ boundedMultisetVecs m n :=
  fun x hx ↦ mem_boundedMultisetVecs.mpr (hℱ.1 x hx)
lemma IsMultisetEventown.mono {m m' n : ℕ} {ℱ 𝒢 : Finset (Fin n → ℕ)}
    (hm : m ≤ m') (hsub : ℱ ⊆ 𝒢) (h𝒢 : IsMultisetEventown m 𝒢) : IsMultisetEventown m' ℱ :=
  ⟨fun x hx i ↦ (h𝒢.1 x (hsub hx) i).trans hm, fun x hx y hy ↦ h𝒢.2 x (hsub hx) y (hsub hy)⟩
lemma isMultisetEventown_empty (m n : ℕ) :
    IsMultisetEventown m (∅ : Finset (Fin n → ℕ)) := by simp
lemma isMultisetEventown_singleton_zero (m n : ℕ) :
    IsMultisetEventown m ({(0 : Fin n → ℕ)} : Finset (Fin n → ℕ)) := by simp
lemma IsMultisetEventown.even_sum {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) {x : Fin n → ℕ} (hx : x ∈ ℱ) : Even (∑ i : Fin n, x i) :=
  multisetInterCard_self x ▸ hℱ.2 x hx x hx
@[simp] lemma card_image_multisetToVec {n : ℕ} (ℳ : Finset (Multiset (Fin n))) :
    #(ℳ.image multisetToVec) = #ℳ :=
  Finset.card_image_of_injective ℳ multisetToVec_injective
@[simp] lemma card_image_vecToMultiset {n : ℕ} (ℱ : Finset (Fin n → ℕ)) :
    #(ℱ.image vecToMultiset) = #ℱ :=
  Finset.card_image_of_injective ℱ vecToMultiset_injective
lemma isMultisetEventown_image_multisetToVec_iff {m n : ℕ}
    {ℳ : Finset (Multiset (Fin n))} :
    IsMultisetEventown m (ℳ.image multisetToVec) ↔ IsEventownFamily m ℳ := by
  simp [card_inter_eq_multisetInterCard]
lemma isEventownFamily_image_vecToMultiset_iff {m n : ℕ}
    {ℱ : Finset (Fin n → ℕ)} :
    IsEventownFamily m (ℱ.image vecToMultiset) ↔ IsMultisetEventown m ℱ := by
  simp [card_inter_eq_multisetInterCard]

/-- The maximum cardinality $E_m(n)$ of an `m`-bounded multiset Eventown family on `Fin n`. -/
def multisetEventownMax (m n : ℕ) : ℕ :=
  ((boundedMultisetVecs m n).powerset.filter (IsMultisetEventown m)).sup Finset.card
lemma multisetEventownMax_def (m n : ℕ) :
    multisetEventownMax m n =
      ((boundedMultisetVecs m n).powerset.filter (IsMultisetEventown m)).sup Finset.card := by rfl
lemma IsMultisetEventown.card_le_multisetEventownMax {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) : #ℱ ≤ multisetEventownMax m n :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hℱ.subset_boundedMultisetVecs, hℱ⟩)
lemma exists_isMultisetEventown_card_eq_multisetEventownMax (m n : ℕ) :
    ∃ ℱ : Finset (Fin n → ℕ), IsMultisetEventown m ℱ ∧ #ℱ = multisetEventownMax m n := by
  have hne : ((boundedMultisetVecs m n).powerset.filter (IsMultisetEventown m)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨ℱ, hℱ, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨ℱ, (Finset.mem_filter.mp hℱ).2, hsup.symm⟩
lemma multisetEventownMax_eq_iff {m n N : ℕ} :
    multisetEventownMax m n = N ↔
      (∀ ℱ : Finset (Fin n → ℕ), IsMultisetEventown m ℱ → #ℱ ≤ N) ∧
      ∃ ℱ : Finset (Fin n → ℕ), IsMultisetEventown m ℱ ∧ #ℱ = N := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨fun _ hℱ ↦ hℱ.card_le_multisetEventownMax,
      exists_isMultisetEventown_card_eq_multisetEventownMax m n⟩
  · rintro ⟨hub, ℱ, hℱ, rfl⟩
    obtain ⟨𝒢, h𝒢, h𝒢eq⟩ := exists_isMultisetEventown_card_eq_multisetEventownMax m n
    exact le_antisymm (h𝒢eq ▸ hub 𝒢 h𝒢) hℱ.card_le_multisetEventownMax
lemma one_le_multisetEventownMax (m n : ℕ) : 1 ≤ multisetEventownMax m n := by
  simpa using (isMultisetEventown_singleton_zero m n).card_le_multisetEventownMax
lemma IsEventownFamily.card_le_multisetEventownMax {m n : ℕ}
    {ℳ : Finset (Multiset (Fin n))} (hℳ : IsEventownFamily m ℳ) :
    #ℳ ≤ multisetEventownMax m n :=
  card_image_multisetToVec ℳ ▸
    (isMultisetEventown_image_multisetToVec_iff.mpr hℳ).card_le_multisetEventownMax
lemma exists_isEventownFamily_card_eq_multisetEventownMax (m n : ℕ) :
    ∃ ℳ : Finset (Multiset (Fin n)),
      IsEventownFamily m ℳ ∧ #ℳ = multisetEventownMax m n := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isMultisetEventown_card_eq_multisetEventownMax m n
  exact ⟨ℱ.image vecToMultiset, isEventownFamily_image_vecToMultiset_iff.mpr hℱ,
    by simp [hcard]⟩
end Eventown

section MultiplicitySets

/-- Even multiplicities $V_e = \{0, 2, \dots, 2q\}$. -/
def evenMults (q : ℕ) : Finset ℕ := (Finset.Iic (2 * q)).filter Even
/-- Odd multiplicities $V_o = \{1, 3, \dots, 2q + 1\}$. -/
def oddMults (q : ℕ) : Finset ℕ := (Finset.Iic (2 * q + 1)).filter Odd
/-- Allowed multiplicity set $Q_e = V_e \cup \{2q + 1\}$. -/
def allowedEven (q : ℕ) : Finset ℕ := insert (2 * q + 1) (evenMults q)
/-- Allowed multiplicity set $Q_o = \{0\} \cup V_o$. -/
def allowedOdd (q : ℕ) : Finset ℕ := insert 0 (oddMults q)

lemma evenMults_def (q : ℕ) : evenMults q = (Finset.Iic (2 * q)).filter Even := by rfl
lemma oddMults_def (q : ℕ) : oddMults q = (Finset.Iic (2 * q + 1)).filter Odd := by rfl
lemma allowedEven_def (q : ℕ) : allowedEven q = insert (2 * q + 1) (evenMults q) := by rfl
lemma allowedOdd_def (q : ℕ) : allowedOdd q = insert 0 (oddMults q) := by rfl

@[simp, grind =] lemma mem_evenMults {q s : ℕ} : s ∈ evenMults q ↔ s ≤ 2 * q ∧ Even s := by
  simp [evenMults_def]
@[simp, grind =] lemma mem_oddMults {q s : ℕ} : s ∈ oddMults q ↔ s ≤ 2 * q + 1 ∧ Odd s := by
  simp [oddMults_def]
@[simp, grind =] lemma mem_allowedEven {q s : ℕ} :
    s ∈ allowedEven q ↔ s = 2 * q + 1 ∨ s ∈ evenMults q := by simp [allowedEven_def]
@[simp, grind =] lemma mem_allowedOdd {q s : ℕ} :
    s ∈ allowedOdd q ↔ s = 0 ∨ s ∈ oddMults q := by simp [allowedOdd_def]

@[simp] lemma card_evenMults (q : ℕ) : #(evenMults q) = q + 1 := by
  have heq : evenMults q = (Finset.Iic q).image (fun k ↦ 2 * k) := by
    ext s; simp only [mem_evenMults, Finset.mem_image, Finset.mem_Iic]
    exact ⟨fun ⟨hle, k, hk⟩ ↦ ⟨k, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, k, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Iic]

@[simp] lemma card_oddMults (q : ℕ) : #(oddMults q) = q + 1 := by
  have heq : oddMults q = (Finset.Iic q).image (fun k ↦ 2 * k + 1) := by
    ext s; simp only [mem_oddMults, Finset.mem_image, Finset.mem_Iic]
    exact ⟨fun ⟨hle, k, hk⟩ ↦ ⟨k, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, k, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Iic]

@[simp] lemma card_allowedEven (q : ℕ) : #(allowedEven q) = q + 2 := by
  rw [allowedEven_def, Finset.card_insert_of_notMem (by simp), card_evenMults]
@[simp] lemma card_allowedOdd (q : ℕ) : #(allowedOdd q) = q + 2 := by
  rw [allowedOdd_def, Finset.card_insert_of_notMem (by simp), card_oddMults]

@[simp] lemma filter_even_allowedEven (q : ℕ) : (allowedEven q).filter Even = evenMults q := by
  ext s; simp only [Finset.mem_filter, mem_allowedEven, mem_evenMults]
  exact ⟨fun ⟨h, he⟩ ↦ h.elim (fun hs ↦ by subst hs; rw [Nat.even_iff] at he; omega) id,
    fun ⟨hle, he⟩ ↦ ⟨Or.inr ⟨hle, he⟩, he⟩⟩
@[simp] lemma filter_odd_allowedEven (q : ℕ) : (allowedEven q).filter Odd = {2 * q + 1} := by
  ext s; simp only [Finset.mem_filter, mem_allowedEven, mem_evenMults, Finset.mem_singleton]
  exact ⟨fun ⟨h, ho⟩ ↦ h.elim id (fun ⟨_, he⟩ ↦ (Nat.not_odd_iff_even.mpr he ho).elim),
    fun hs ↦ ⟨Or.inl hs, hs ▸ ⟨q, rfl⟩⟩⟩
@[simp] lemma filter_odd_allowedOdd (q : ℕ) : (allowedOdd q).filter Odd = oddMults q := by
  ext s; simp only [Finset.mem_filter, mem_allowedOdd, mem_oddMults]
  exact ⟨fun ⟨h, ho⟩ ↦ h.elim (fun hs ↦ by simp [hs] at ho) id,
    fun ⟨hle, ho⟩ ↦ ⟨Or.inr ⟨hle, ho⟩, ho⟩⟩
@[simp] lemma filter_even_allowedOdd (q : ℕ) : (allowedOdd q).filter Even = {0} := by
  ext s; simp only [Finset.mem_filter, mem_allowedOdd, mem_oddMults, Finset.mem_singleton]
  exact ⟨fun ⟨h, he⟩ ↦ h.elim id (fun ⟨_, ho⟩ ↦ (Nat.not_odd_iff_even.mpr he ho).elim),
    fun hs ↦ ⟨Or.inl hs, hs ▸ Even.zero⟩⟩

/-- On `allowedEven q`, `min s t % 2 = (s % 2) * (t % 2)`. -/
lemma min_mod_two_eq_mul_of_mem_allowedEven {q s t : ℕ}
    (hs : s ∈ allowedEven q) (ht : t ∈ allowedEven q) : min s t % 2 = (s % 2) * (t % 2) := by
  rw [mem_allowedEven, mem_evenMults] at hs ht
  have hm : (2 * q + 1) % 2 = 1 := by omega
  rcases hs with rfl | ⟨_, hse⟩ <;> rcases ht with rfl | ⟨_, hte⟩
  · simp [hm]
  · rw [Nat.even_iff] at hte; rw [min_eq_right (by omega), hte, mul_zero]
  · rw [Nat.even_iff] at hse; rw [min_eq_left (by omega), hse, zero_mul]
  · rw [Nat.even_iff] at hse hte
    rcases le_total s t with h | h <;> [rw [min_eq_left h, hse, zero_mul];
      rw [min_eq_right h, hte, mul_zero]]

/-- On `allowedOdd q`, `min s t % 2 = (s % 2) * (t % 2)`. -/
lemma min_mod_two_eq_mul_of_mem_allowedOdd {q s t : ℕ}
    (hs : s ∈ allowedOdd q) (ht : t ∈ allowedOdd q) : min s t % 2 = (s % 2) * (t % 2) := by
  rw [mem_allowedOdd, mem_oddMults] at hs ht
  rcases hs with rfl | ⟨_, hso⟩ <;> rcases ht with rfl | ⟨_, hto⟩ <;> try simp
  rw [Nat.odd_iff] at hso hto
  rcases le_total s t with h | h <;> [rw [min_eq_left h, hso, hto]; rw [min_eq_right h, hso, hto]]

/-- On `allowedEven q`, casting `min s t` to `ZMod 2` equals `(s : ZMod 2) * (t : ZMod 2)`. -/
lemma cast_min_eq_mul_of_mem_allowedEven {q s t : ℕ}
    (hs : s ∈ allowedEven q) (ht : t ∈ allowedEven q) :
    ((min s t : ℕ) : ZMod 2) = (s : ZMod 2) * (t : ZMod 2) := by
  rw [← ZMod.natCast_mod (min s t) 2, min_mod_two_eq_mul_of_mem_allowedEven hs ht,
    Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
/-- On `allowedOdd q`, casting `min s t` to `ZMod 2` equals `(s : ZMod 2) * (t : ZMod 2)`. -/
lemma cast_min_eq_mul_of_mem_allowedOdd {q s t : ℕ}
    (hs : s ∈ allowedOdd q) (ht : t ∈ allowedOdd q) :
    ((min s t : ℕ) : ZMod 2) = (s : ZMod 2) * (t : ZMod 2) := by
  rw [← ZMod.natCast_mod (min s t) 2, min_mod_two_eq_mul_of_mem_allowedOdd hs ht,
    Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]

/-- Two-coordinate pair family $\mathcal{A} = \{(0, 0)\} \cup V_o^2$. -/
def pairFamilyA (q : ℕ) : Finset (ℕ × ℕ) := insert (0, 0) (oddMults q ×ˢ oddMults q)
/-- Two-coordinate pair family $\mathcal{B} = \{(2q + 1, 2q + 1)\} \cup V_e^2$. -/
def pairFamilyB (q : ℕ) : Finset (ℕ × ℕ) :=
  insert (2 * q + 1, 2 * q + 1) (evenMults q ×ˢ evenMults q)
lemma pairFamilyA_def (q : ℕ) : pairFamilyA q = insert (0, 0) (oddMults q ×ˢ oddMults q) := by rfl
lemma pairFamilyB_def (q : ℕ) :
    pairFamilyB q = insert (2 * q + 1, 2 * q + 1) (evenMults q ×ˢ evenMults q) := by rfl
@[simp, grind =] lemma mem_pairFamilyA {q : ℕ} {p : ℕ × ℕ} :
    p ∈ pairFamilyA q ↔ p = (0, 0) ∨ (p.1 ∈ oddMults q ∧ p.2 ∈ oddMults q) := by
  simp [pairFamilyA_def]
@[simp, grind =] lemma mem_pairFamilyB {q : ℕ} {p : ℕ × ℕ} :
    p ∈ pairFamilyB q ↔ p = (2 * q + 1, 2 * q + 1) ∨ (p.1 ∈ evenMults q ∧ p.2 ∈ evenMults q) := by
  simp [pairFamilyB_def]
@[simp] lemma card_pairFamilyA (q : ℕ) : #(pairFamilyA q) = (q + 1) ^ 2 + 1 := by
  rw [pairFamilyA_def, Finset.card_insert_of_notMem (by simp), Finset.card_product,
    card_oddMults, sq]
@[simp] lemma card_pairFamilyB (q : ℕ) : #(pairFamilyB q) = (q + 1) ^ 2 + 1 := by
  rw [pairFamilyB_def, Finset.card_insert_of_notMem (by simp), Finset.card_product,
    card_evenMults, sq]
lemma mem_allowedOdd_of_mem_pairFamilyA {q : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairFamilyA q) :
    p.1 ∈ allowedOdd q ∧ p.2 ∈ allowedOdd q := by
  rcases mem_pairFamilyA.mp hp with rfl | ⟨h₁, h₂⟩ <;> simp [*]
lemma mem_allowedEven_of_mem_pairFamilyB {q : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairFamilyB q) :
    p.1 ∈ allowedEven q ∧ p.2 ∈ allowedEven q := by
  rcases mem_pairFamilyB.mp hp with rfl | ⟨h₁, h₂⟩ <;> simp [*]
lemma even_min_add_min_of_mem_pairFamilyA {q : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : p₁ ∈ pairFamilyA q) (h₂ : p₂ ∈ pairFamilyA q) :
    Even (min p₁.1 p₂.1 + min p₁.2 p₂.2) := by
  have ha₁ := mem_allowedOdd_of_mem_pairFamilyA h₁; have ha₂ := mem_allowedOdd_of_mem_pairFamilyA h₂
  rw [Nat.even_iff, Nat.add_mod, min_mod_two_eq_mul_of_mem_allowedOdd ha₁.1 ha₂.1,
    min_mod_two_eq_mul_of_mem_allowedOdd ha₁.2 ha₂.2]
  rcases mem_pairFamilyA.mp h₁ with rfl | ⟨ho₁₁, ho₁₂⟩; · simp
  rcases mem_pairFamilyA.mp h₂ with rfl | ⟨ho₂₁, ho₂₂⟩; · simp
  rw [Nat.odd_iff.mp (mem_oddMults.mp ho₁₁).2, Nat.odd_iff.mp (mem_oddMults.mp ho₁₂).2,
    Nat.odd_iff.mp (mem_oddMults.mp ho₂₁).2, Nat.odd_iff.mp (mem_oddMults.mp ho₂₂).2]
lemma even_min_add_min_of_mem_pairFamilyB {q : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : p₁ ∈ pairFamilyB q) (h₂ : p₂ ∈ pairFamilyB q) :
    Even (min p₁.1 p₂.1 + min p₁.2 p₂.2) := by
  have hb₁ := mem_allowedEven_of_mem_pairFamilyB h₁
  have hb₂ := mem_allowedEven_of_mem_pairFamilyB h₂
  rw [Nat.even_iff, Nat.add_mod, min_mod_two_eq_mul_of_mem_allowedEven hb₁.1 hb₂.1,
    min_mod_two_eq_mul_of_mem_allowedEven hb₁.2 hb₂.2]
  rcases mem_pairFamilyB.mp h₁ with rfl | ⟨he₁₁, he₁₂⟩
  · rcases mem_pairFamilyB.mp h₂ with rfl | ⟨he₂₁, he₂₂⟩
    · simp [show (2 * q + 1) % 2 = 1 by omega]
    · rw [Nat.even_iff.mp (mem_evenMults.mp he₂₁).2,
        Nat.even_iff.mp (mem_evenMults.mp he₂₂).2]; simp
  · rw [Nat.even_iff.mp (mem_evenMults.mp he₁₁).2,
      Nat.even_iff.mp (mem_evenMults.mp he₁₂).2]; simp
end MultiplicitySets

section PermuteBasic
variable {n : ℕ}
/-- Permutes the coordinates of every multiplicity vector in `ℱ` via `x ↦ x ∘ σ`. -/
def permuteCoords (σ : Equiv.Perm (Fin n)) (ℱ : Finset (Fin n → ℕ)) :
    Finset (Fin n → ℕ) := ℱ.image fun x ↦ x ∘ σ
lemma permuteCoords_def (σ : Equiv.Perm (Fin n)) (ℱ : Finset (Fin n → ℕ)) :
    permuteCoords σ ℱ = ℱ.image fun x ↦ x ∘ σ := by rfl
@[simp, grind =] lemma mem_permuteCoords {σ : Equiv.Perm (Fin n)} {ℱ : Finset (Fin n → ℕ)}
    {y : Fin n → ℕ} : y ∈ permuteCoords σ ℱ ↔ y ∘ σ.symm ∈ ℱ := by
  rw [permuteCoords_def, Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by convert hx; ext i; simp [← h],
    fun hy ↦ ⟨y ∘ σ.symm, hy, by ext i; simp⟩⟩
@[simp] lemma card_permuteCoords (σ : Equiv.Perm (Fin n)) (ℱ : Finset (Fin n → ℕ)) :
    #(permuteCoords σ ℱ) = #ℱ :=
  Finset.card_image_of_injective ℱ fun x y h ↦ funext fun i ↦ by simpa using congr_fun h (σ.symm i)
@[simp] lemma permuteCoords_refl (ℱ : Finset (Fin n → ℕ)) :
    permuteCoords (Equiv.refl (Fin n)) ℱ = ℱ := by ext y; simp
lemma permuteCoords_mul (σ τ : Equiv.Perm (Fin n)) (ℱ : Finset (Fin n → ℕ)) :
    permuteCoords (σ * τ) ℱ = permuteCoords τ (permuteCoords σ ℱ) := by
  ext y; simp only [mem_permuteCoords]; rfl
@[simp] lemma permuteCoords_symm (σ : Equiv.Perm (Fin n)) (ℱ : Finset (Fin n → ℕ)) :
    permuteCoords σ.symm (permuteCoords σ ℱ) = ℱ := by
  ext y; simp only [mem_permuteCoords]
  rw [show (y ∘ (σ.symm.symm : Fin n → Fin n)) ∘ (σ.symm : Fin n → Fin n) = y by ext i; simp]
@[simp] lemma multisetInterCard_comp_perm (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℕ) :
    multisetInterCard (x ∘ σ) (y ∘ σ) = multisetInterCard x y := by
  simpa [multisetInterCard_def] using Equiv.sum_comp σ fun i ↦ min (x i) (y i)
end PermuteBasic

section PermuteAndExtremal
private lemma even_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Even.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma IsMultisetEventown.permuteCoords {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) (σ : Equiv.Perm (Fin n)) :
    IsMultisetEventown m (Papers.arxiv_2610_21636.permuteCoords σ ℱ) := by
  refine ⟨fun x hx i ↦ by simpa using hℱ.1 (x ∘ σ.symm) (mem_permuteCoords.mp hx) (σ i),
    fun x hx y hy ↦ ?_⟩
  convert hℱ.2 (x ∘ σ.symm) (mem_permuteCoords.mp hx) (y ∘ σ.symm) (mem_permuteCoords.mp hy) using 1
  rw [← multisetInterCard_comp_perm σ (x ∘ σ.symm) (y ∘ σ.symm),
    show (x ∘ σ.symm) ∘ σ = x by ext i; simp, show (y ∘ σ.symm) ∘ σ = y by ext i; simp]
lemma isMultisetEventown_permuteCoords_iff {m n : ℕ} (σ : Equiv.Perm (Fin n))
    {ℱ : Finset (Fin n → ℕ)} :
    IsMultisetEventown m (permuteCoords σ ℱ) ↔ IsMultisetEventown m ℱ :=
  ⟨fun h ↦ permuteCoords_symm σ ℱ ▸ h.permuteCoords σ.symm, fun h ↦ h.permuteCoords σ⟩

/-- Extremal Eventown family $V_e^n = \{0, 2, \dots, 2q\}^n$ for even $m = 2q$. -/
def evenExtremalFamily (q n : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ evenMults q
lemma evenExtremalFamily_def (q n : ℕ) :
    evenExtremalFamily q n = Fintype.piFinset fun _ ↦ evenMults q := by rfl
@[simp, grind =] lemma mem_evenExtremalFamily {q n : ℕ} {x : Fin n → ℕ} :
    x ∈ evenExtremalFamily q n ↔ ∀ i, x i ∈ evenMults q := by simp [evenExtremalFamily_def]
@[simp] lemma card_evenExtremalFamily (q n : ℕ) : #(evenExtremalFamily q n) = (q + 1) ^ n := by
  simp [evenExtremalFamily_def]
lemma isMultisetEventown_evenExtremalFamily (q n : ℕ) :
    IsMultisetEventown (2 * q) (evenExtremalFamily q n) := by
  refine ⟨fun x hx i ↦ (mem_evenMults.mp (mem_evenExtremalFamily.mp hx i)).1, fun x hx y hy ↦ ?_⟩
  rw [multisetInterCard_def]; refine even_sum_nat _ fun i _ ↦ ?_
  rcases le_total (x i) (y i) with h | h <;>
    [simpa [min_eq_left h] using (mem_evenMults.mp (mem_evenExtremalFamily.mp hx i)).2;
     simpa [min_eq_right h] using (mem_evenMults.mp (mem_evenExtremalFamily.mp hy i)).2]
lemma le_multisetEventownMax_even (q n : ℕ) : (q + 1) ^ n ≤ multisetEventownMax (2 * q) n :=
  card_evenExtremalFamily q n ▸
    (isMultisetEventown_evenExtremalFamily q n).card_le_multisetEventownMax

/-- Extremal Eventown family $\mathcal{A}^t \times \mathcal{B}^{k - t} \times V_e^{n - 2k}$
($k = \lfloor n / 2 \rfloor$) for odd $m = 2q + 1$. -/
def oddExtremalFamily (q n t : ℕ) : Finset (Fin n → ℕ) :=
  (boundedMultisetVecs (2 * q + 1) n).filter fun x ↦
    (∀ p : Fin (n / 2),
      if p.val < t then (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyA q
      else (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyB q) ∧
    ∀ i : Fin n, 2 * (n / 2) ≤ i.val → x i ∈ evenMults q

lemma oddExtremalFamily_def (q n t : ℕ) :
    oddExtremalFamily q n t =
      (boundedMultisetVecs (2 * q + 1) n).filter fun x ↦
        (∀ p : Fin (n / 2),
          if p.val < t then (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyA q
          else (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyB q) ∧
        ∀ i : Fin n, 2 * (n / 2) ≤ i.val → x i ∈ evenMults q := by rfl

private def OddExtremalPred (q n t : ℕ) (x : Fin n → ℕ) : Prop :=
  (∀ p : Fin (n / 2),
    if p.val < t then (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyA q
    else (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyB q) ∧
  ∀ i : Fin n, 2 * (n / 2) ≤ i.val → x i ∈ evenMults q

private lemma allowed_coord_of_pred (q n t : ℕ) (i : Fin n) :
    (∀ x, OddExtremalPred q n t x → x i ∈ allowedEven q) ∨
      (∀ x, OddExtremalPred q n t x → x i ∈ allowedOdd q) := by
  by_cases hi : i.val < 2 * (n / 2)
  · by_cases hpt : i.val / 2 < t
    · refine Or.inr fun x hx ↦ ?_
      have hp := hx.1 ⟨i.val / 2, by omega⟩; dsimp at hp; simp only [hpt, ↓reduceIte] at hp
      have ha := mem_allowedOdd_of_mem_pairFamilyA hp
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · exact (show i = ⟨2 * (i.val / 2), by omega⟩ from
          Fin.ext (show i.val = 2 * (i.val / 2) by omega)) ▸ ha.1
      · exact (show i = ⟨2 * (i.val / 2) + 1, by omega⟩ from
          Fin.ext (show i.val = 2 * (i.val / 2) + 1 by omega)) ▸ ha.2
    · refine Or.inl fun x hx ↦ ?_
      have hp := hx.1 ⟨i.val / 2, by omega⟩; dsimp at hp; simp only [hpt, ↓reduceIte] at hp
      have hb := mem_allowedEven_of_mem_pairFamilyB hp
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · exact (show i = ⟨2 * (i.val / 2), by omega⟩ from
          Fin.ext (show i.val = 2 * (i.val / 2) by omega)) ▸ hb.1
      · exact (show i = ⟨2 * (i.val / 2) + 1, by omega⟩ from
          Fin.ext (show i.val = 2 * (i.val / 2) + 1 by omega)) ▸ hb.2
  · exact Or.inl fun x hx ↦ mem_allowedEven.mpr (Or.inr (hx.2 i (by omega)))

private lemma le_of_pred {q n t : ℕ} {x : Fin n → ℕ} (hx : OddExtremalPred q n t x) (i : Fin n) :
    x i ≤ 2 * q + 1 := by
  rcases allowed_coord_of_pred q n t i with he | ho
  · rcases mem_allowedEven.mp (he x hx) with h | hm; · omega
    have := (mem_evenMults.mp hm).1; omega
  · rcases mem_allowedOdd.mp (ho x hx) with h | hm; · omega
    exact (mem_oddMults.mp hm).1

@[simp, grind =] lemma mem_oddExtremalFamily {q n t : ℕ} {x : Fin n → ℕ} :
    x ∈ oddExtremalFamily q n t ↔
      (∀ p : Fin (n / 2),
        if p.val < t then (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyA q
        else (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩) ∈ pairFamilyB q) ∧
      ∀ i : Fin n, 2 * (n / 2) ≤ i.val → x i ∈ evenMults q := by
  rw [oddExtremalFamily_def, Finset.mem_filter, mem_boundedMultisetVecs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_pred h, h⟩⟩

private def finPairRemEquiv (n : ℕ) :
    (Fin (n / 2) × Bool) ⊕ Fin (n - 2 * (n / 2)) ≃ Fin n where
  toFun
    | Sum.inl (p, false) => ⟨2 * p.val, by omega⟩
    | Sum.inl (p, true) => ⟨2 * p.val + 1, by omega⟩
    | Sum.inr r => ⟨2 * (n / 2) + r.val, by omega⟩
  invFun i :=
    if h : i.val < 2 * (n / 2) then Sum.inl (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
    else Sum.inr ⟨i.val - 2 * (n / 2), by omega⟩
  left_inv x := by
    rcases x with ⟨⟨p, hp⟩, false | true⟩ | ⟨r, hr⟩
    · dsimp; simp only [show 2 * p < 2 * (n / 2) by omega, ↓reduceDIte]
      congr 1; ext <;> [dsimp; simp]; omega
    · dsimp; simp only [show 2 * p + 1 < 2 * (n / 2) by omega, ↓reduceDIte]
      congr 1; ext <;> [dsimp; simp [show (2 * p + 1) % 2 = 1 by omega]]; omega
    · dsimp; simp only [show ¬2 * (n / 2) + r < 2 * (n / 2) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp; split_ifs with h
    · rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm <;>
        [simp only [hm, zero_ne_one, decide_false]; simp only [hm, decide_true]] <;>
        (ext; dsimp; omega)
    · ext; dsimp; omega

private def finSplitEquiv {k t : ℕ} (ht : t ≤ k) : Fin t ⊕ Fin (k - t) ≃ Fin k where
  toFun | Sum.inl a => ⟨a.val, by omega⟩ | Sum.inr b => ⟨t + b.val, by omega⟩
  invFun p := if h : p.val < t then Sum.inl ⟨p.val, h⟩ else Sum.inr ⟨p.val - t, by omega⟩
  left_inv x := by
    rcases x with ⟨a, ha⟩ | ⟨b, hb⟩
    · dsimp; simp only [ha, ↓reduceDIte]
    · dsimp; simp only [show ¬t + b < t by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by dsimp; split_ifs with h <;> [rfl; (ext; dsimp; omega)]

private def packOddExtremalEquiv (n : ℕ) :
    ((Fin (n - 2 * (n / 2)) → ℕ) × (Fin (n / 2) → ℕ × ℕ)) ≃ (Fin n → ℕ) where
  toFun u i := match (finPairRemEquiv n).symm i with
    | Sum.inl (p, false) => (u.2 p).1
    | Sum.inl (p, true) => (u.2 p).2
    | Sum.inr r => u.1 r
  invFun x := (fun r ↦ x ((finPairRemEquiv n) (Sum.inr r)),
    fun p ↦ (x ((finPairRemEquiv n) (Sum.inl (p, false))),
      x ((finPairRemEquiv n) (Sum.inl (p, true)))))
  left_inv u := by ext <;> simp
  right_inv x := by
    ext i; dsimp; conv_rhs => rw [← (finPairRemEquiv n).apply_symm_apply i]
    rcases (finPairRemEquiv n).symm i with ⟨p, false | true⟩ | r <;> rfl

/-- Exact cardinality of `oddExtremalFamily q n t` for `t ≤ n / 2`. -/
lemma card_oddExtremalFamily {q n t : ℕ} (ht : t ≤ n / 2) :
    #(oddExtremalFamily q n t) = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  let S := (Fintype.piFinset fun _ : Fin (n - 2 * (n / 2)) ↦ evenMults q) ×ˢ
    (Fintype.piFinset fun p : Fin (n / 2) ↦ if p.val < t then pairFamilyA q else pairFamilyB q)
  have hcardS : #S = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
    simp only [S, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_evenMults]
    congr 1; rw [← (finSplitEquiv ht).prod_comp, Fintype.prod_sum_type]
    have hA : ∀ a : Fin t,
        #(if ((finSplitEquiv ht) (Sum.inl a)).val < t then pairFamilyA q else pairFamilyB q) =
          (q + 1) ^ 2 + 1 := fun a ↦ by simp [finSplitEquiv, a.isLt]
    have hB : ∀ b : Fin (n / 2 - t),
        #(if ((finSplitEquiv ht) (Sum.inr b)).val < t then pairFamilyA q else pairFamilyB q) =
          (q + 1) ^ 2 + 1 := fun b ↦ by simp [finSplitEquiv]
    simp only [hA, hB, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le ht]
  rw [← hcardS, ← Finset.card_map (packOddExtremalEquiv n).toEmbedding]
  congr 1; ext x
  simp only [Finset.mem_map_equiv, S, Finset.mem_product, Fintype.mem_piFinset,
    mem_oddExtremalFamily, packOddExtremalEquiv, Equiv.coe_fn_symm_mk]
  refine ⟨fun ⟨hp, hr⟩ ↦ ⟨fun r ↦ hr ⟨2 * (n / 2) + r.val, by omega⟩ (Nat.le_add_right _ _),
    fun p ↦ ?_⟩, fun ⟨hr, hp⟩ ↦ ⟨fun p ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have h := hp p; dsimp [finPairRemEquiv]; split_ifs at h ⊢ <;> exact h
  · have h := hp p; dsimp [finPairRemEquiv] at h; split_ifs at h ⊢ <;> exact h
  · have hr' := hr ⟨i.val - 2 * (n / 2), by omega⟩; dsimp [finPairRemEquiv] at hr'
    exact (show (⟨2 * (n / 2) + (i.val - 2 * (n / 2)), by omega⟩ : Fin n) = i from
      Fin.ext (show 2 * (n / 2) + (i.val - 2 * (n / 2)) = i.val by omega)) ▸ hr'

/-- For `t ≤ n / 2`, `oddExtremalFamily q n t` is a `(2 * q + 1)`-bounded Eventown family. -/
lemma isMultisetEventown_oddExtremalFamily {q n t : ℕ} (ht : t ≤ n / 2) :
    IsMultisetEventown (2 * q + 1) (oddExtremalFamily q n t) := by
  refine ⟨fun x hx ↦ le_of_pred (mem_oddExtremalFamily.mp hx), fun x hx y hy ↦ ?_⟩
  rw [mem_oddExtremalFamily] at hx hy
  rw [multisetInterCard_def, ← (finPairRemEquiv n).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  refine Even.add ?_ ?_
  · rw [← (finSplitEquiv ht).sum_comp, Fintype.sum_sum_type]
    refine Even.add (even_sum_nat _ fun a _ ↦ ?_) (even_sum_nat _ fun b _ ↦ ?_)
    · rw [Fintype.sum_bool, add_comm]
      have hxa := hx.1 ⟨a.val, by omega⟩; have hya := hy.1 ⟨a.val, by omega⟩
      dsimp at hxa hya; simp only [a.isLt, ↓reduceIte] at hxa hya
      exact even_min_add_min_of_mem_pairFamilyA hxa hya
    · rw [Fintype.sum_bool, add_comm]
      have hxb := hx.1 ⟨t + b.val, by omega⟩; have hyb := hy.1 ⟨t + b.val, by omega⟩
      dsimp at hxb hyb; simp only [show ¬t + b.val < t by omega, ↓reduceIte] at hxb hyb
      exact even_min_add_min_of_mem_pairFamilyB hxb hyb
  · refine even_sum_nat _ fun r _ ↦ ?_
    dsimp [finPairRemEquiv]
    have hxr := (mem_evenMults.mp (hx.2 ⟨2 * (n / 2) + r.val, by omega⟩ (Nat.le_add_right _ _))).2
    have hyr := (mem_evenMults.mp (hy.2 ⟨2 * (n / 2) + r.val, by omega⟩ (Nat.le_add_right _ _))).2
    rcases le_total (x ⟨2 * (n / 2) + r.val, by omega⟩) (y ⟨2 * (n / 2) + r.val, by omega⟩)
      with h | h <;> [simpa [min_eq_left h] using hxr; simpa [min_eq_right h] using hyr]

/-- Lower bound on `multisetEventownMax (2 * q + 1) n` from `oddExtremalFamily`. -/
lemma le_multisetEventownMax_odd (q n : ℕ) :
    (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) ≤
      multisetEventownMax (2 * q + 1) n := by
  rw [← card_oddExtremalFamily (Nat.zero_le (n / 2)) (q := q)]
  exact (isMultisetEventown_oddExtremalFamily (Nat.zero_le (n / 2))).card_le_multisetEventownMax

/-- In every coordinate `i`, all members of `oddExtremalFamily q n t` take values in `allowedEven q`
or all take values in `allowedOdd q`. -/
lemma forall_mem_allowedEven_or_allowedOdd_oddExtremalFamily (q n t : ℕ) (i : Fin n) :
    (∀ x ∈ oddExtremalFamily q n t, x i ∈ allowedEven q) ∨
      (∀ x ∈ oddExtremalFamily q n t, x i ∈ allowedOdd q) :=
  (allowed_coord_of_pred q n t i).imp (fun h x hx ↦ h x (mem_oddExtremalFamily.mp hx))
    (fun h x hx ↦ h x (mem_oddExtremalFamily.mp hx))

private lemma card_filter_forall_ne_two_oddExtremalFamily {q n t : ℕ} (hq : 1 ≤ q)
    (ht : t ≤ n / 2) :
    #(Finset.univ.filter fun i : Fin n ↦ ∀ x ∈ oddExtremalFamily q n t, x i ≠ 2) = 2 * t := by
  let emb : Fin (2 * t) → Fin n := fun j ↦ ⟨j.val, by omega⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Fin.ext (show (emb a).val = (emb b).val from congr_arg Fin.val h)
  have heq : (Finset.univ.filter fun i : Fin n ↦ ∀ x ∈ oddExtremalFamily q n t, x i ≠ 2) =
      (Finset.univ : Finset (Fin (2 * t))).image emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_contra hge
      have hnotlt : ¬i.val < 2 * t := fun hlt ↦ hge ⟨⟨i.val, hlt⟩, rfl⟩
      have h2 : 2 ∈ evenMults q := mem_evenMults.mpr ⟨by omega, ⟨1, rfl⟩⟩
      have hmem : (fun j : Fin n ↦ if j.val < 2 * t then 0 else 2) ∈
          oddExtremalFamily q n t := by
        rw [mem_oddExtremalFamily]; refine ⟨fun p ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hpt : p.val < t
          · simp only [hpt, show 2 * p.val < 2 * t by omega,
              show 2 * p.val + 1 < 2 * t by omega, ↓reduceIte]; simp
          · simp only [hpt, show ¬2 * p.val < 2 * t by omega,
              show ¬2 * p.val + 1 < 2 * t by omega, ↓reduceIte]
            exact mem_pairFamilyB.mpr (Or.inr ⟨h2, h2⟩)
        · simp only [show ¬j.val < 2 * t by omega, ↓reduceIte]; exact h2
      exact hne _ hmem (by simp only [hnotlt, ↓reduceIte])
    · rintro ⟨j, rfl⟩ x hx
      have hp := (mem_oddExtremalFamily.mp hx).1 ⟨j.val / 2, by omega⟩
      dsimp [emb] at hp ⊢; simp only [show j.val / 2 < t by omega, ↓reduceIte] at hp
      have ha := mem_allowedOdd_of_mem_pairFamilyA hp
      have hnot2 : 2 ∉ allowedOdd q := by simp
      rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
      · have hj0 : (⟨2 * (j.val / 2), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (show 2 * (j.val / 2) = j.val by omega)
        exact fun h2 ↦ hnot2 (h2 ▸ hj0 ▸ ha.1)
      · have hj1 : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (show 2 * (j.val / 2) + 1 = j.val by omega)
        exact fun h2 ↦ hnot2 (h2 ▸ hj1 ▸ ha.2)
  rw [heq, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ q` ($m = 2q + 1 \ge 3$) and `t₁, t₂ ≤ n / 2`, two odd-$m$ extremal families are
isomorphic under a coordinate permutation if and only if `t₁ = t₂`. -/
theorem exists_perm_oddExtremalFamily_eq_iff {q n t₁ t₂ : ℕ} (hq : 1 ≤ q)
    (ht₁ : t₁ ≤ n / 2) (ht₂ : t₂ ≤ n / 2) :
    (∃ σ : Equiv.Perm (Fin n),
      permuteCoords σ (oddExtremalFamily q n t₁) = oddExtremalFamily q n t₂) ↔ t₁ = t₂ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨Equiv.refl (Fin n), permuteCoords_refl _⟩⟩
  rintro ⟨σ, hσ⟩
  have hcard :
      #(Finset.univ.filter fun i : Fin n ↦ ∀ y ∈ permuteCoords σ (oddExtremalFamily q n t₁),
          y i ≠ 2) =
      #(Finset.univ.filter fun i : Fin n ↦ ∀ x ∈ oddExtremalFamily q n t₁, x i ≠ 2) := by
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun x hx ↦ hi (x ∘ σ) (mem_permuteCoords.mpr (by convert hx; ext k; simp))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact fun y hy ↦ by simpa using hj (y ∘ σ.symm) (mem_permuteCoords.mp hy)
  rw [hσ, card_filter_forall_ne_two_oddExtremalFamily hq ht₂,
    card_filter_forall_ne_two_oddExtremalFamily hq ht₁] at hcard
  omega

end PermuteAndExtremal


section CoordInsertBasic
variable {n : ℕ} {α : Type*}

/-- Inserts `s` at coordinate `j`, shifting coordinates at or above `j` up by one. -/
def insertCoord (j : Fin n) (s : α) (u : Fin (n - 1) → α) (i : Fin n) : α :=
  if hlt : i.val < j.val then u ⟨i.val, by omega⟩
  else if heq : i.val = j.val then s else u ⟨i.val - 1, by omega⟩
/-- Removes coordinate `j` from a tuple `x : Fin n → α`. -/
def removeCoord (j : Fin n) (x : Fin n → α) (k : Fin (n - 1)) : α :=
  if k.val < j.val then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩

lemma insertCoord_def (j : Fin n) (s : α) (u : Fin (n - 1) → α) :
    insertCoord j s u = fun i ↦ if hlt : i.val < j.val then u ⟨i.val, by omega⟩
      else if heq : i.val = j.val then s else u ⟨i.val - 1, by omega⟩ := by rfl
lemma insertCoord_apply (j : Fin n) (s : α) (u : Fin (n - 1) → α) (i : Fin n) :
    insertCoord j s u i = if hlt : i.val < j.val then u ⟨i.val, by omega⟩
      else if heq : i.val = j.val then s else u ⟨i.val - 1, by omega⟩ := by rfl
lemma removeCoord_def (j : Fin n) (x : Fin n → α) :
    removeCoord j x = fun k ↦
      if k.val < j.val then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩ := by rfl
lemma removeCoord_apply (j : Fin n) (x : Fin n → α) (k : Fin (n - 1)) :
    removeCoord j x k =
      if k.val < j.val then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩ := by rfl
@[simp] lemma insertCoord_self (j : Fin n) (s : α) (u : Fin (n - 1) → α) :
    insertCoord j s u j = s := by simp [insertCoord_apply]
lemma insertCoord_of_lt {j i : Fin n} (h : i.val < j.val) (s : α) (u : Fin (n - 1) → α) :
    insertCoord j s u i = u ⟨i.val, by omega⟩ := by simp [insertCoord_apply, h]
lemma insertCoord_of_gt {j i : Fin n} (h : j.val < i.val) (s : α) (u : Fin (n - 1) → α) :
    insertCoord j s u i = u ⟨i.val - 1, by omega⟩ := by
  rw [insertCoord_apply]
  simp only [show ¬i.val < j.val by omega, show i.val ≠ j.val by omega, ↓reduceDIte]
lemma insertCoord_ne {j i : Fin n} (h : i ≠ j) (s : α) (u : Fin (n - 1) → α) :
    insertCoord j s u i =
      if hlt : i.val < j.val then u ⟨i.val, by omega⟩ else u ⟨i.val - 1, by omega⟩ := by
  simp [insertCoord_apply, show i.val ≠ j.val from fun hv ↦ h (Fin.ext hv)]
@[simp] lemma removeCoord_insertCoord (j : Fin n) (s : α) (u : Fin (n - 1) → α) :
    removeCoord j (insertCoord j s u) = u := by
  ext k; rw [removeCoord_apply]; by_cases hk : k.val < j.val
  · simp only [hk, ↓reduceIte, insertCoord_apply, ↓reduceDIte]
  · simp only [hk, ↓reduceIte, insertCoord_apply,
      show ¬k.val + 1 < j.val by omega, show k.val + 1 ≠ j.val by omega, ↓reduceDIte]
    exact congr_arg u (Fin.ext (show k.val + 1 - 1 = k.val by omega))
@[simp] lemma insertCoord_removeCoord (j : Fin n) (x : Fin n → α) :
    insertCoord j (x j) (removeCoord j x) = x := by
  ext i; rw [insertCoord_apply]; by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceDIte, removeCoord_apply, ↓reduceIte]
  · by_cases heq : i.val = j.val
    · simp only [heq, lt_irrefl, ↓reduceDIte]; exact congr_arg x (Fin.ext heq.symm)
    · simp only [hlt, heq, ↓reduceDIte, removeCoord_apply,
        show ¬i.val - 1 < j.val by omega, ↓reduceIte]
      exact congr_arg x (Fin.ext (show i.val - 1 + 1 = i.val by omega))
@[simp] lemma insertCoord_inj {j : Fin n} {s t : α} {u v : Fin (n - 1) → α} :
    insertCoord j s u = insertCoord j t v ↔ s = t ∧ u = v :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h j, by simpa using congr_arg (removeCoord j) h⟩,
   fun ⟨hs, hu⟩ ↦ hs ▸ hu ▸ rfl⟩
end CoordInsertBasic

section CoordInsertExts
private def finInsertEquiv {n : ℕ} (j : Fin n) : Option (Fin (n - 1)) ≃ Fin n where
  toFun | none => j | some k => if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  invFun i := if hlt : i.val < j.val then some ⟨i.val, by omega⟩
    else if heq : i.val = j.val then none else some ⟨i.val - 1, by omega⟩
  left_inv x := by
    rcases x with _ | k; · simp
    dsimp; by_cases hk : k.val < j.val
    · simp only [hk, ↓reduceIte, ↓reduceDIte]
    · simp only [hk, ↓reduceIte, show ¬k.val + 1 < j.val by omega,
        show k.val + 1 ≠ j.val by omega, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (show k.val + 1 - 1 = k.val by omega)
  right_inv i := by
    dsimp; by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    · by_cases heq : i.val = j.val
      · simp only [heq, lt_irrefl, ↓reduceDIte]; exact Fin.ext heq.symm
      · simp only [hlt, heq, ↓reduceDIte, show ¬i.val - 1 < j.val by omega, ↓reduceIte]
        exact Fin.ext (show i.val - 1 + 1 = i.val by omega)

@[simp] lemma multisetInterCard_insertCoord {n : ℕ} (j : Fin n) (s t : ℕ) (u v : Fin (n - 1) → ℕ) :
    multisetInterCard (insertCoord j s u) (insertCoord j t v) =
      min s t + multisetInterCard u v := by
  rw [multisetInterCard_def, ← (finInsertEquiv j).sum_comp, Fintype.sum_option]
  congr 1; · simp [finInsertEquiv]
  rw [multisetInterCard_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [finInsertEquiv]; by_cases hk : k.val < j.val
  · simp only [hk, ↓reduceIte, insertCoord_apply, ↓reduceDIte]
  · simp only [hk, ↓reduceIte, insertCoord_apply, show ¬k.val + 1 < j.val by omega,
      show k.val + 1 ≠ j.val by omega, ↓reduceDIte]
    rw [show (⟨k.val + 1 - 1, by omega⟩ : Fin (n - 1)) = k from
      Fin.ext (show k.val + 1 - 1 = k.val by omega)]

lemma insertCoord_mem_boundedMultisetVecs_iff {m n : ℕ} {j : Fin n} {s : ℕ}
    {u : Fin (n - 1) → ℕ} :
    insertCoord j s u ∈ boundedMultisetVecs m n ↔ s ≤ m ∧ u ∈ boundedMultisetVecs m (n - 1) := by
  simp only [mem_boundedMultisetVecs]
  refine ⟨fun h ↦ ⟨by simpa using h j, fun k ↦ ?_⟩, fun ⟨hs, hu⟩ i ↦ ?_⟩
  · rw [← removeCoord_insertCoord j s u, removeCoord_apply]; split_ifs <;> exact h _
  · rw [insertCoord_apply]; split_ifs <;> [exact hu _; exact hs; exact hu _]

/-- Even extensions $E_j(u) = \{s \le m : \iota_j(s, u) \in \mathcal{F},\ s \text{ even}\}$. -/
def evenExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) (u : Fin (n - 1) → ℕ) :
    Finset ℕ := (Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ Even s
/-- Odd extensions $O_j(u) = \{s \le m : \iota_j(s, u) \in \mathcal{F},\ s \text{ odd}\}$. -/
def oddExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) (u : Fin (n - 1) → ℕ) :
    Finset ℕ := (Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ Odd s
/-- Base tuples $T_e^j$ admitting at least one even extension in coordinate `j`. -/
def evenBaseTuples (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    Finset (Fin (n - 1) → ℕ) :=
  (boundedMultisetVecs m (n - 1)).filter fun u ↦ (evenExts m j ℱ u).Nonempty
/-- Base tuples $T_o^j$ admitting at least one odd extension in coordinate `j`. -/
def oddBaseTuples (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    Finset (Fin (n - 1) → ℕ) :=
  (boundedMultisetVecs m (n - 1)).filter fun u ↦ (oddExts m j ℱ u).Nonempty
/-- Maximum number $a_j = \max_u |E_j(u)|$ of even extensions in coordinate `j`. -/
def maxEvenExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) : ℕ :=
  (boundedMultisetVecs m (n - 1)).sup fun u ↦ #(evenExts m j ℱ u)
/-- Maximum number $b_j = \max_u |O_j(u)|$ of odd extensions in coordinate `j`. -/
def maxOddExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) : ℕ :=
  (boundedMultisetVecs m (n - 1)).sup fun u ↦ #(oddExts m j ℱ u)
lemma evenExts_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) (u : Fin (n - 1) → ℕ) :
    evenExts m j ℱ u = (Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ Even s := by rfl
lemma oddExts_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) (u : Fin (n - 1) → ℕ) :
    oddExts m j ℱ u = (Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ Odd s := by rfl
lemma evenBaseTuples_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    evenBaseTuples m j ℱ =
      (boundedMultisetVecs m (n - 1)).filter fun u ↦ (evenExts m j ℱ u).Nonempty := by rfl
lemma oddBaseTuples_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    oddBaseTuples m j ℱ =
      (boundedMultisetVecs m (n - 1)).filter fun u ↦ (oddExts m j ℱ u).Nonempty := by rfl
lemma maxEvenExts_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    maxEvenExts m j ℱ = (boundedMultisetVecs m (n - 1)).sup fun u ↦ #(evenExts m j ℱ u) := by rfl
lemma maxOddExts_def (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    maxOddExts m j ℱ = (boundedMultisetVecs m (n - 1)).sup fun u ↦ #(oddExts m j ℱ u) := by rfl

section ExtsMem
variable {m n : ℕ} {j : Fin n} {ℱ : Finset (Fin n → ℕ)} {u : Fin (n - 1) → ℕ} {s : ℕ}
@[simp, grind =] lemma mem_evenExts :
    s ∈ evenExts m j ℱ u ↔ s ≤ m ∧ insertCoord j s u ∈ ℱ ∧ Even s := by simp [evenExts_def]
@[simp, grind =] lemma mem_oddExts :
    s ∈ oddExts m j ℱ u ↔ s ≤ m ∧ insertCoord j s u ∈ ℱ ∧ Odd s := by simp [oddExts_def]
@[simp, grind =] lemma mem_evenBaseTuples :
    u ∈ evenBaseTuples m j ℱ ↔ (∀ k, u k ≤ m) ∧ (evenExts m j ℱ u).Nonempty := by
  simp [evenBaseTuples_def]
@[simp, grind =] lemma mem_oddBaseTuples :
    u ∈ oddBaseTuples m j ℱ ↔ (∀ k, u k ≤ m) ∧ (oddExts m j ℱ u).Nonempty := by
  simp [oddBaseTuples_def]
end ExtsMem

lemma card_evenExts_le_maxEvenExts {m n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ))
    {u : Fin (n - 1) → ℕ} (hu : u ∈ boundedMultisetVecs m (n - 1)) :
    #(evenExts m j ℱ u) ≤ maxEvenExts m j ℱ := Finset.le_sup (f := fun v ↦ #(evenExts m j ℱ v)) hu
lemma card_oddExts_le_maxOddExts {m n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ))
    {u : Fin (n - 1) → ℕ} (hu : u ∈ boundedMultisetVecs m (n - 1)) :
    #(oddExts m j ℱ u) ≤ maxOddExts m j ℱ := Finset.le_sup (f := fun v ↦ #(oddExts m j ℱ v)) hu
lemma exists_card_evenExts_eq_maxEvenExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    ∃ u ∈ boundedMultisetVecs m (n - 1), #(evenExts m j ℱ u) = maxEvenExts m j ℱ :=
  let ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup _ (boundedMultisetVecs_nonempty m (n - 1))
    (fun v ↦ #(evenExts m j ℱ v)); ⟨u, hu, heq.symm⟩
lemma exists_card_oddExts_eq_maxOddExts (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    ∃ u ∈ boundedMultisetVecs m (n - 1), #(oddExts m j ℱ u) = maxOddExts m j ℱ :=
  let ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup _ (boundedMultisetVecs_nonempty m (n - 1))
    (fun v ↦ #(oddExts m j ℱ v)); ⟨u, hu, heq.symm⟩

private lemma card_filter_coord_eq_sum {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) (j : Fin n) (P : ℕ → Prop) [DecidablePred P] :
    #(ℱ.filter fun x ↦ P (x j)) =
      ∑ u ∈ (boundedMultisetVecs m (n - 1)).filter
        (fun u ↦ ((Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ P s).Nonempty),
        #((Finset.Iic m).filter fun s ↦ insertCoord j s u ∈ ℱ ∧ P s) := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨removeCoord j x, x j⟩)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter] at hx; have hxb := hℱ.1 x hx.1
    have hmP : x j ∈ (Finset.Iic m).filter fun s ↦ insertCoord j s (removeCoord j x) ∈ ℱ ∧ P s := by
      simp [hxb j, hx.1, hx.2]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_boundedMultisetVecs.mpr fun k ↦ ?_,
      ⟨x j, hmP⟩⟩, hmP⟩
    dsimp; rw [removeCoord_apply]; split_ifs <;> exact hxb _
  · simp only [Sigma.mk.inj_iff] at h
    rw [← insertCoord_removeCoord j x₁, ← insertCoord_removeCoord j x₂, h.1, eq_of_heq h.2]
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Iic] at hp
    exact ⟨insertCoord j p.2 p.1,
      Finset.mem_filter.mpr ⟨hp.2.2.1, by simpa using hp.2.2.2⟩, by simp⟩

section EventownSlice
variable {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
lemma card_eq_sum_evenExts_add_sum_oddExts (hℱ : IsMultisetEventown m ℱ) (j : Fin n) :
    #ℱ = (∑ u ∈ evenBaseTuples m j ℱ, #(evenExts m j ℱ u)) +
      ∑ v ∈ oddBaseTuples m j ℱ, #(oddExts m j ℱ v) := by
  have hu : ℱ = (ℱ.filter fun x ↦ Even (x j)) ∪ (ℱ.filter fun x ↦ Odd (x j)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (Nat.even_or_odd (x j)).elim (fun he ↦ Or.inl ⟨hx, he⟩)
      (fun ho ↦ Or.inr ⟨hx, ho⟩), fun h ↦ h.elim And.left And.left⟩
  have hd : Disjoint (ℱ.filter fun x ↦ Even (x j)) (ℱ.filter fun x ↦ Odd (x j)) :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ Nat.not_odd_iff_even.mpr he ho
  conv_lhs => rw [hu]
  rw [Finset.card_union_of_disjoint hd, card_filter_coord_eq_sum hℱ j Even,
    card_filter_coord_eq_sum hℱ j Odd]; rfl
lemma card_le_maxEvenExts_mul_add_maxOddExts_mul (hℱ : IsMultisetEventown m ℱ) (j : Fin n) :
    #ℱ ≤ maxEvenExts m j ℱ * #(evenBaseTuples m j ℱ) +
      maxOddExts m j ℱ * #(oddBaseTuples m j ℱ) := by
  rw [card_eq_sum_evenExts_add_sum_oddExts hℱ j]
  exact add_le_add
    ((Finset.sum_le_sum fun u hu ↦ card_evenExts_le_maxEvenExts j ℱ
      (mem_boundedMultisetVecs.mpr (mem_evenBaseTuples.mp hu).1)).trans_eq (by simp [mul_comm]))
    ((Finset.sum_le_sum fun v hv ↦ card_oddExts_le_maxOddExts j ℱ
      (mem_boundedMultisetVecs.mpr (mem_oddBaseTuples.mp hv).1)).trans_eq (by simp [mul_comm]))
lemma even_multisetInterCard_of_mem_evenBaseTuples (hℱ : IsMultisetEventown m ℱ) {j : Fin n}
    {u v : Fin (n - 1) → ℕ} (hu : u ∈ evenBaseTuples m j ℱ) (hv : v ∈ evenBaseTuples m j ℱ) :
    Even (multisetInterCard u v) := by
  obtain ⟨s, hs⟩ := (mem_evenBaseTuples.mp hu).2; obtain ⟨t, ht⟩ := (mem_evenBaseTuples.mp hv).2
  rw [mem_evenExts] at hs ht
  refine (multisetInterCard_insertCoord j s t u v ▸ hℱ.2 _ hs.2.1 _ ht.2.1 |> Nat.even_add.mp).mp ?_
  rcases le_total s t with h | h <;>
    [simpa [min_eq_left h] using hs.2.2; simpa [min_eq_right h] using ht.2.2]
lemma isMultisetEventown_evenBaseTuples (hℱ : IsMultisetEventown m ℱ) (j : Fin n) :
    IsMultisetEventown m (evenBaseTuples m j ℱ) :=
  ⟨fun _ hu ↦ (mem_evenBaseTuples.mp hu).1,
   fun _ hu _ hv ↦ even_multisetInterCard_of_mem_evenBaseTuples hℱ hu hv⟩
lemma odd_multisetInterCard_of_mem_oddBaseTuples (hℱ : IsMultisetEventown m ℱ) {j : Fin n}
    {u v : Fin (n - 1) → ℕ} (hu : u ∈ oddBaseTuples m j ℱ) (hv : v ∈ oddBaseTuples m j ℱ) :
    Odd (multisetInterCard u v) := by
  obtain ⟨s, hs⟩ := (mem_oddBaseTuples.mp hu).2; obtain ⟨t, ht⟩ := (mem_oddBaseTuples.mp hv).2
  rw [mem_oddExts] at hs ht
  have hev := multisetInterCard_insertCoord j s t u v ▸ hℱ.2 _ hs.2.1 _ ht.2.1 |> Nat.even_iff.mp
  have hmin : Odd (min s t) := by
    rcases le_total s t with h | h <;>
      [simpa [min_eq_left h] using hs.2.2; simpa [min_eq_right h] using ht.2.2]
  rw [Nat.odd_iff] at hmin ⊢; omega
end EventownSlice

lemma maxEvenExts_le (m : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    maxEvenExts m j ℱ ≤ m / 2 + 1 :=
  Finset.sup_le fun _ _ ↦ (Finset.card_le_card fun _ hs ↦ by
    obtain ⟨_, _, k, _⟩ := mem_evenExts.mp hs
    exact mem_evenMults.mpr ⟨by omega, ⟨k, by omega⟩⟩).trans_eq (card_evenMults (m / 2))
lemma maxOddExts_le_even (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    maxOddExts (2 * q) j ℱ ≤ q := by
  refine Finset.sup_le fun u _ ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq
  · have hemp : oddExts 0 j ℱ u = ∅ := by
      ext s; simp only [mem_oddExts, Finset.notMem_empty, iff_false]; rintro ⟨_, _, k, _⟩; omega
    simp [hemp]
  · exact (Finset.card_le_card (t := oddMults (q - 1)) fun _ hs ↦ by
      obtain ⟨_, _, k, _⟩ := mem_oddExts.mp hs
      exact mem_oddMults.mpr ⟨by omega, ⟨k, by omega⟩⟩).trans (by rw [card_oddMults]; omega)
lemma maxOddExts_le_odd (q : ℕ) {n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ)) :
    maxOddExts (2 * q + 1) j ℱ ≤ q + 1 :=
  Finset.sup_le fun _ _ ↦ (Finset.card_le_card fun _ hs ↦
    mem_oddMults.mpr ⟨(mem_oddExts.mp hs).1, (mem_oddExts.mp hs).2.2⟩).trans_eq (card_oddMults q)

private lemma lt_of_even_inter_mem_exts {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) {j : Fin n} {u v : Fin (n - 1) → ℕ}
    (huv : Even (multisetInterCard u v)) {s t : ℕ}
    (hs : s ∈ evenExts m j ℱ u) (ht : t ∈ oddExts m j ℱ v) : s < t := by
  rw [mem_evenExts] at hs; rw [mem_oddExts] at ht
  have hmin := (multisetInterCard_insertCoord j s t u v ▸ hℱ.2 _ hs.2.1 _ ht.2.1 |>
    Nat.even_add.mp).mpr huv
  by_contra hge; rw [min_eq_right (by omega)] at hmin
  exact Nat.not_odd_iff_even.mpr hmin ht.2.2

private lemma gt_of_not_even_inter_mem_exts {m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown m ℱ) {j : Fin n} {u v : Fin (n - 1) → ℕ}
    (huv : ¬Even (multisetInterCard u v)) {s t : ℕ}
    (hs : s ∈ evenExts m j ℱ u) (ht : t ∈ oddExts m j ℱ v) : t < s := by
  rw [mem_evenExts] at hs; rw [mem_oddExts] at ht
  have hev := multisetInterCard_insertCoord j s t u v ▸ hℱ.2 _ hs.2.1 _ ht.2.1 |> Nat.even_add.mp
  by_contra hge; exact huv (hev.mp (by simpa [min_eq_left (by omega : s ≤ t)] using hs.2.2))

private lemma card_image_div_two_evenExts {m n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ))
    (u : Fin (n - 1) → ℕ) : #((evenExts m j ℱ u).image (· / 2)) = #(evenExts m j ℱ u) :=
  Finset.card_image_of_injOn fun _ hs₁ _ hs₂ _ ↦ by
    obtain ⟨_, _, k₁, _⟩ := mem_evenExts.mp hs₁; obtain ⟨_, _, k₂, _⟩ := mem_evenExts.mp hs₂; omega

private lemma card_image_div_two_oddExts {m n : ℕ} (j : Fin n) (ℱ : Finset (Fin n → ℕ))
    (v : Fin (n - 1) → ℕ) (c : ℕ) :
    #((oddExts m j ℱ v).image (fun t ↦ t / 2 + c)) = #(oddExts m j ℱ v) :=
  Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ (_ : t₁ / 2 + c = t₂ / 2 + c) ↦ by
    obtain ⟨_, _, k₁, _⟩ := mem_oddExts.mp ht₁; obtain ⟨_, _, k₂, _⟩ := mem_oddExts.mp ht₂; omega

private lemma card_evenExts_add_card_oddExts_le_of_not_even {q δ m n : ℕ}
    {ℱ : Finset (Fin n → ℕ)} (hδ : δ = 0 ∨ δ = 1) (hm : m = 2 * q + δ)
    (hℱ : IsMultisetEventown m ℱ) {j : Fin n} {u v : Fin (n - 1) → ℕ}
    (hne : (evenExts m j ℱ u).Nonempty) (huv : ¬Even (multisetInterCard u v)) :
    #(evenExts m j ℱ u) + #(oddExts m j ℱ v) ≤ q + 1 := by
  let A := (evenExts m j ℱ u).image (· / 2); let B := (oddExts m j ℱ v).image (fun t ↦ t / 2 + 0)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, _ : t / 2 + 0 = s / 2⟩ := Finset.mem_image.mp hy
    have := gt_of_not_even_inter_mem_exts hℱ huv hs ht
    obtain ⟨_, _, ks, _⟩ := mem_evenExts.mp hs; obtain ⟨_, _, kt, _⟩ := mem_oddExts.mp ht; omega
  have hsub : A ∪ B ⊆ Finset.Iic q := fun _ hx ↦ Finset.mem_Iic.mpr <| by
    rcases Finset.mem_union.mp hx with hA' | hB'
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨_, _, k, _⟩ := mem_evenExts.mp hs; rcases hδ with rfl | rfl <;> omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB'; obtain ⟨s₀, hs₀⟩ := hne
      have := gt_of_not_even_inter_mem_exts hℱ huv hs₀ ht
      obtain ⟨_, _, k, _⟩ := mem_evenExts.mp hs₀; rcases hδ with rfl | rfl <;> omega
  rw [← card_image_div_two_evenExts j ℱ u, ← card_image_div_two_oddExts j ℱ v 0,
    ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card hsub).trans_eq (Nat.card_Iic q)

/-- For `m = 2q + δ` with `δ ∈ {0, 1}`, any `m`-bounded multiset Eventown family `ℱ` satisfies
`maxEvenExts m j ℱ + maxOddExts m j ℱ ≤ q + 1 + δ` in every coordinate `j`. -/
theorem maxEvenExts_add_maxOddExts_le {q δ m n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hδ : δ = 0 ∨ δ = 1) (hm : m = 2 * q + δ) (hℱ : IsMultisetEventown m ℱ) (j : Fin n) :
    maxEvenExts m j ℱ + maxOddExts m j ℱ ≤ q + 1 + δ := by
  obtain ⟨u, _, hua⟩ := exists_card_evenExts_eq_maxEvenExts m j ℱ
  obtain ⟨v, _, hvb⟩ := exists_card_oddExts_eq_maxOddExts m j ℱ
  rw [← hua, ← hvb]
  by_cases hE : (evenExts m j ℱ u).Nonempty
  · by_cases hO : (oddExts m j ℱ v).Nonempty
    · by_cases huv : Even (multisetInterCard u v)
      · let A := (evenExts m j ℱ u).image (· / 2)
        let B := (oddExts m j ℱ v).image (fun t ↦ t / 2 + 1)
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨t, ht, _ : t / 2 + 1 = s / 2⟩ := Finset.mem_image.mp hy
          have := lt_of_even_inter_mem_exts hℱ huv hs ht
          obtain ⟨_, _, ks, _⟩ := mem_evenExts.mp hs
          obtain ⟨_, _, kt, _⟩ := mem_oddExts.mp ht; omega
        have hsub : A ∪ B ⊆ Finset.Iic (q + δ) := fun _ hx ↦ Finset.mem_Iic.mpr <| by
          rcases Finset.mem_union.mp hx with hA' | hB'
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA'
            have := (mem_evenExts.mp hs).1; rcases hδ with rfl | rfl <;> omega
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB'
            obtain ⟨_, _, kt, _⟩ := mem_oddExts.mp ht; rcases hδ with rfl | rfl <;> omega
        rw [← card_image_div_two_evenExts j ℱ u, ← card_image_div_two_oddExts j ℱ v 1,
          ← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Iic]; omega)
      · exact (card_evenExts_add_card_oddExts_le_of_not_even hδ hm hℱ hE huv).trans (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hO, Finset.card_empty, add_zero, hua]
      have := maxEvenExts_le m j ℱ; rcases hδ with rfl | rfl <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, zero_add, hvb]
    rcases hδ with rfl | rfl <;> subst hm
    · exact (maxOddExts_le_even q j ℱ).trans (by omega)
    · exact (maxOddExts_le_odd q j ℱ).trans (by omega)

lemma maxEvenExts_add_maxOddExts_le_even {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q) ℱ) (j : Fin n) :
    maxEvenExts (2 * q) j ℱ + maxOddExts (2 * q) j ℱ ≤ q + 1 :=
  maxEvenExts_add_maxOddExts_le (Or.inl rfl) rfl hℱ j
lemma maxEvenExts_add_maxOddExts_le_odd {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n) :
    maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ ≤ q + 2 :=
  maxEvenExts_add_maxOddExts_le (Or.inr rfl) rfl hℱ j

/-- Sharp threshold separation when the odd-`m` extension bound holds with equality:
there exists `l ≤ q` separating all even extensions (`≤ 2 * l`) from all odd extensions
(`≥ 2 * l + 1`), with `Even (multisetInterCard u v)` across `T_e^j × T_o^j`. -/
theorem exists_threshold_of_maxEvenExts_add_maxOddExts_eq {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) (j : Fin n)
    (hsum : maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2) :
    1 ≤ maxEvenExts (2 * q + 1) j ℱ ∧
    1 ≤ maxOddExts (2 * q + 1) j ℱ ∧
    ∃ l ≤ q,
      maxEvenExts (2 * q + 1) j ℱ = l + 1 ∧
      maxOddExts (2 * q + 1) j ℱ = q + 1 - l ∧
      (∀ u ∈ evenBaseTuples (2 * q + 1) j ℱ, ∀ s ∈ evenExts (2 * q + 1) j ℱ u, s ≤ 2 * l) ∧
      (∀ v ∈ oddBaseTuples (2 * q + 1) j ℱ, ∀ t ∈ oddExts (2 * q + 1) j ℱ v, 2 * l + 1 ≤ t) ∧
      (∀ u ∈ evenBaseTuples (2 * q + 1) j ℱ, ∀ v ∈ oddBaseTuples (2 * q + 1) j ℱ,
        Even (multisetInterCard u v)) := by
  have ha_le : maxEvenExts (2 * q + 1) j ℱ ≤ q + 1 := by
    have := maxEvenExts_le (2 * q + 1) j ℱ; omega
  have hb_le := maxOddExts_le_odd q j ℱ
  let l := maxEvenExts (2 * q + 1) j ℱ - 1
  have hlq : l ≤ q := by omega
  refine ⟨by omega, by omega, l, hlq, by omega, by omega, ?_⟩
  obtain ⟨u₀, _, hua₀⟩ := exists_card_evenExts_eq_maxEvenExts (2 * q + 1) j ℱ
  obtain ⟨v₀, _, hvb₀⟩ := exists_card_oddExts_eq_maxOddExts (2 * q + 1) j ℱ
  have hE₀ : (evenExts (2 * q + 1) j ℱ u₀).Nonempty := Finset.card_pos.mp (by omega)
  have huv₀ : Even (multisetInterCard u₀ v₀) := by
    by_contra hne
    have := card_evenExts_add_card_oddExts_le_of_not_even (Or.inr rfl) rfl hℱ hE₀ hne; omega
  have hsmax_mem := Finset.max'_mem (evenExts (2 * q + 1) j ℱ u₀) hE₀
  obtain ⟨_, _, l', _⟩ := mem_evenExts.mp hsmax_mem
  have hsubE₀ : evenExts (2 * q + 1) j ℱ u₀ ⊆ evenMults l' := fun s hs ↦
    mem_evenMults.mpr ⟨(Finset.le_max' _ s hs).trans (by omega), (mem_evenExts.mp hs).2.2⟩
  have hcardE₀ : l + 1 ≤ l' + 1 := (show l + 1 = _ by omega).trans_le
    ((Finset.card_le_card hsubE₀).trans_eq (card_evenMults l'))
  let upperOdd := (Finset.Icc l' q).image (fun k ↦ 2 * k + 1)
  have hcardUpper : #upperOdd = q + 1 - l' := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Icc]
  have hsubO₀ : oddExts (2 * q + 1) j ℱ v₀ ⊆ upperOdd := fun t ht ↦ by
    have := lt_of_even_inter_mem_exts hℱ huv₀ hsmax_mem ht
    obtain ⟨_, _, kt, hkt⟩ := mem_oddExts.mp ht
    exact Finset.mem_image.mpr ⟨kt, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hkt.symm⟩
  have hcardO₀ : q + 1 - l ≤ q + 1 - l' := (show q + 1 - l = _ by omega).trans_le
    ((Finset.card_le_card hsubO₀).trans_eq hcardUpper)
  have hll' : l' = l := by omega
  subst hll'
  have heqE₀ := Finset.eq_of_subset_of_card_le hsubE₀ (by rw [card_evenMults]; omega)
  have heqO₀ := Finset.eq_of_subset_of_card_le hsubO₀ (by rw [hcardUpper]; omega)
  have h0_mem : 0 ∈ evenExts (2 * q + 1) j ℱ u₀ := heqE₀ ▸ mem_evenMults.mpr ⟨by omega, Even.zero⟩
  have h2l_mem : 2 * l ∈ evenExts (2 * q + 1) j ℱ u₀ :=
    heqE₀ ▸ mem_evenMults.mpr ⟨le_rfl, ⟨l, by omega⟩⟩
  have h2l1_mem : 2 * l + 1 ∈ oddExts (2 * q + 1) j ℱ v₀ :=
    heqO₀ ▸ Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlq⟩, rfl⟩
  have h2q1_mem : 2 * q + 1 ∈ oddExts (2 * q + 1) j ℱ v₀ :=
    heqO₀ ▸ Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hlq, le_rfl⟩, rfl⟩
  have hE_bound : ∀ u ∈ evenBaseTuples (2 * q + 1) j ℱ,
      ∀ s ∈ evenExts (2 * q + 1) j ℱ u, s ≤ 2 * l := fun u _ s hs ↦ by
    have huv : Even (multisetInterCard u v₀) := by
      by_contra hne; have := gt_of_not_even_inter_mem_exts hℱ hne hs h2q1_mem
      have := (mem_evenExts.mp hs).1; omega
    have := lt_of_even_inter_mem_exts hℱ huv hs h2l1_mem; omega
  have hO_bound : ∀ v ∈ oddBaseTuples (2 * q + 1) j ℱ,
      ∀ t ∈ oddExts (2 * q + 1) j ℱ v, 2 * l + 1 ≤ t := fun v _ t ht ↦ by
    have huv : Even (multisetInterCard u₀ v) := by
      by_contra hne; have := gt_of_not_even_inter_mem_exts hℱ hne h0_mem ht; omega
    have := lt_of_even_inter_mem_exts hℱ huv h2l_mem ht; omega
  refine ⟨hE_bound, hO_bound, fun u hu v hv ↦ ?_⟩
  obtain ⟨s, hs⟩ := (mem_evenBaseTuples.mp hu).2; obtain ⟨t, ht⟩ := (mem_oddBaseTuples.mp hv).2
  have := hE_bound u hu s hs; have := hO_bound v hv t ht
  rw [mem_evenExts] at hs; rw [mem_oddExts] at ht
  have hev := hℱ.2 _ hs.2.1 _ ht.2.1
  rw [multisetInterCard_insertCoord, min_eq_left (by omega), Nat.even_add] at hev
  exact hev.mp hs.2.2

end CoordInsertExts
end Papers.arxiv_2610_21636
