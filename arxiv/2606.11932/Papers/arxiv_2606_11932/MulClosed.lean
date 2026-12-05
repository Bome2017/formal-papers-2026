module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, and Vinayak Joshi,
"On $S$-prime and $S$-primary elements in multiplicative lattices", arXiv:2606.11932 (v1),
https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 Sachin Sarode, Chetan Patil,
and Vinayak Joshi, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_11932/README.md.
-/

public import Papers.arxiv_2606_11932.Defs

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Multiplicatively Closed Subsets, Quotients, Saturation, and Ring-Ideal Definitions

This module extends `Papers.arxiv_2606_11932.Defs` with constructions of multiplicatively
closed subsets (`IsMulClosed`), compact downsets, and ring-ideal spectral/finiteness predicates
from `arXiv:2606.11932v1` (*On $S$-prime and $S$-primary elements in multiplicative lattices* by
Sachin Sarode, Chetan Patil, and Vinayak Joshi), inside `namespace Papers.arxiv_2606_11932`:

1. **Product and `{1}` closures**: `isMulClosed_singleton_one`, `isMulClosed_singleton_one'`,
   `IsMulClosed.prod`, and `IsMulClosed.pi`.
2. **Quotient image sets (`quotientImageSet`)**: membership, disjointness transfer, quotient
   multiplication identity, and multiplicative closure `IsMulClosed.quotientImageSet`.
3. **Saturation (`saturation`)**: definition, inclusion `subset_saturation`, multiplicative closure
   `IsMulClosed.saturation`, and disjointness equivalence `forall_not_le_saturation_iff`.
4. **Compact downsets (`compactIic`)**: `{x | IsCompactElement x ∧ x ≤ a}` corresponding to the
   paper's `((a)]` notation, with union-vs-disjunction and `Set.Iic` equivalence lemmas.
5. **Ring-ideal definitions (`RingIdeal`)**: `RingIdeal.principalSet`,
   `RingIdeal.isMulClosed_principalSet`, `RingIdeal.IsWeaklySPrime`, `RingIdeal.IsSFinite`,
   `RingIdeal.IsSNoetherian`, and `RingIdeal.IsWeaklySPrimary`.

## Main declarations

- `Papers.arxiv_2606_11932.isMulClosed_singleton_one`,
  `Papers.arxiv_2606_11932.isMulClosed_singleton_one'`,
  `Papers.arxiv_2606_11932.IsMulClosed.prod`,
  `Papers.arxiv_2606_11932.IsMulClosed.pi`.
- `Papers.arxiv_2606_11932.quotientImageSet`,
  `Papers.arxiv_2606_11932.mem_quotientImageSet_iff`,
  `Papers.arxiv_2606_11932.mk_sup_mem_quotientImageSet`,
  `Papers.arxiv_2606_11932.forall_not_le_quotientImageSet_iff`,
  `Papers.arxiv_2606_11932.quotient_mk_sup_mul_mk_sup`,
  `Papers.arxiv_2606_11932.IsMulClosed.quotientImageSet`.
- `Papers.arxiv_2606_11932.saturation`, `Papers.arxiv_2606_11932.subset_saturation`,
  `Papers.arxiv_2606_11932.IsMulClosed.saturation`,
  `Papers.arxiv_2606_11932.forall_not_le_saturation_iff`.
- `Papers.arxiv_2606_11932.compactIic`,
  `Papers.arxiv_2606_11932.compactIic_eq_union_iff_or`,
  `Papers.arxiv_2606_11932.compactIic_eq_union_iff_iic`.
- `Papers.arxiv_2606_11932.RingIdeal.principalSet`,
  `Papers.arxiv_2606_11932.RingIdeal.isMulClosed_principalSet`,
  `Papers.arxiv_2606_11932.RingIdeal.IsWeaklySPrime`,
  `Papers.arxiv_2606_11932.RingIdeal.IsSFinite`,
  `Papers.arxiv_2606_11932.RingIdeal.IsSNoetherian`,
  `Papers.arxiv_2606_11932.RingIdeal.IsWeaklySPrimary`.

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`):
- Section 2 (lines 179–199, 261–274): `quotientImageSet`, `IsMulClosed.quotientImageSet`,
  `IsMulClosed.prod`.
- Section 4 (lines 402–404, 444–446, 569–571, 629–635, 718–726): `RingIdeal.IsWeaklySPrime`,
  `RingIdeal.principalSet`, `RingIdeal.IsSFinite`, `RingIdeal.IsSNoetherian`, `saturation`,
  `IsMulClosed.saturation`, `IsMulClosed.pi`.
- Section 5 (lines 734–736, 783–788): `RingIdeal.IsWeaklySPrimary`.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Singleton `{1}`, Binary Product, and Indexed Product Closures -/

section ProductClosures

/-- The singleton `{1}` is multiplicatively closed in any nontrivial integral monoid lattice whose
identity `1` is compact. -/
lemma isMulClosed_singleton_one {L : Type*} [Monoid L] [CompleteLattice L] [IsIntegral L]
    [Nontrivial L] (h1 : IsCompactElement (1 : L)) :
    IsMulClosed ({(1 : L)} : Set L) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Set.mem_singleton _, ?_, ?_⟩
  · rintro s rfl
    exact h1
  · intro hbot
    have htop : (⊤ : L) = ⊥ := one_eq_top (M := L) ▸ (Set.mem_singleton_iff.mp hbot).symm
    exact top_ne_bot htop
  · rintro _ _ rfl rfl
    rw [one_mul]
    exact Set.mem_singleton _

/-- The singleton `{1}` is multiplicatively closed in any nontrivial integral compactly generated
multiplicative lattice (`IsCompactlyGeneratedMul`). -/
lemma isMulClosed_singleton_one' {L : Type*} [Monoid L] [CompleteLattice L] [IsIntegral L]
    [IsCompactlyGeneratedMul L] [Nontrivial L] :
    IsMulClosed ({(1 : L)} : Set L) :=
  isMulClosed_singleton_one (one_eq_top (M := L) ▸ IsCompactlyGeneratedMul.isCompactElement_top)

/-- The Cartesian product `S₁ ×ˢ S₂` of multiplicatively closed subsets is multiplicatively closed
in `L₁ × L₂`. -/
lemma IsMulClosed.prod {L₁ L₂ : Type*} [Monoid L₁] [CompleteLattice L₁] [Monoid L₂]
    [CompleteLattice L₂] {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) :
    IsMulClosed (S₁ ×ˢ S₂) := by
  rw [isMulClosed_iff]
  refine ⟨fun x hx ↦ isCompactElement_prod_iff.mpr
      ⟨hS₁.isCompactElement hx.1, hS₂.isCompactElement hx.2⟩,
    ⟨hS₁.one_mem, hS₂.one_mem⟩, fun hbot ↦ hS₁.bot_not_mem hbot.1, fun a b ha hb ↦
      ⟨hS₁.mul_mem ha.1 hb.1, hS₂.mul_mem ha.2 hb.2⟩⟩

/-- Over a nonempty finite index type `ι`, the box product `Set.univ.pi S` of multiplicatively
closed subsets `S i` is multiplicatively closed in `∀ i, L i`. -/
lemma IsMulClosed.pi {ι : Type*} [Finite ι] [Nonempty ι] {L : ι → Type*}
    [∀ i, Monoid (L i)] [∀ i, CompleteLattice (L i)] {S : ∀ i, Set (L i)}
    (hS : ∀ i, IsMulClosed (S i)) :
    IsMulClosed (Set.univ.pi S) := by
  rw [isMulClosed_iff]
  refine ⟨fun f hf ↦ isCompactElement_pi_iff.mpr fun i ↦
      (hS i).isCompactElement (hf i (Set.mem_univ i)),
    fun i _ ↦ (hS i).one_mem, fun hbot ↦ ?_, fun f g hf hg i _ ↦
      (hS i).mul_mem (hf i (Set.mem_univ i)) (hg i (Set.mem_univ i))⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hS i₀).bot_not_mem (hbot i₀ (Set.mem_univ i₀))

end ProductClosures

/-! ### Quotient Image Sets (`quotientImageSet`) -/

section QuotientImageSet

/-- The image of `S : Set L` inside `Quotient a`, given by `{⟨s ⊔ a, _⟩ | s ∈ S}`. -/
def quotientImageSet {L : Type*} [CompleteLattice L] (a : L) (S : Set L) : Set (Quotient a) :=
  (fun s ↦ ⟨s ⊔ a, le_sup_right⟩) '' S

@[simp, grind =]
lemma mem_quotientImageSet_iff {L : Type*} [CompleteLattice L] {a : L} {S : Set L}
    {x : Quotient a} :
    x ∈ quotientImageSet a S ↔ ∃ s ∈ S, (⟨s ⊔ a, le_sup_right⟩ : Quotient a) = x :=
  Iff.rfl

/-- Unfolding equation for `quotientImageSet`. -/
lemma quotientImageSet_def {L : Type*} [CompleteLattice L] (a : L) (S : Set L) :
    quotientImageSet a S = (fun s ↦ (⟨s ⊔ a, le_sup_right⟩ : Quotient a)) '' S := by
  ext x
  exact mem_quotientImageSet_iff

/-- Membership witness for `⟨s ⊔ a, le_sup_right⟩ ∈ quotientImageSet a S`. -/
lemma mk_sup_mem_quotientImageSet {L : Type*} [CompleteLattice L] {a : L} {S : Set L} {s : L}
    (hs : s ∈ S) :
    (⟨s ⊔ a, le_sup_right⟩ : Quotient a) ∈ quotientImageSet a S :=
  ⟨s, hs, rfl⟩

/-- Disjointness from `quotientImageSet a S` above `a ≤ p` is equivalent to disjointness from `S`
below `p`. -/
lemma forall_not_le_quotientImageSet_iff {L : Type*} [CompleteLattice L] {a p : L} {S : Set L}
    (hap : a ≤ p) :
    (∀ t ∈ quotientImageSet a S, ¬ t ≤ (⟨p, hap⟩ : Quotient a)) ↔ ∀ t ∈ S, ¬ t ≤ p := by
  constructor
  · intro h t ht htp
    exact h ⟨t ⊔ a, le_sup_right⟩ (mk_sup_mem_quotientImageSet ht) (sup_le htp hap)
  · rintro h _ ⟨t, ht, rfl⟩ hle
    exact h t ht (le_sup_left.trans hle)

/-- Multiplication of canonical quotient lifts `⟨x ⊔ a, _⟩ * ⟨y ⊔ a, _⟩ = ⟨x * y ⊔ a, _⟩`. -/
lemma quotient_mk_sup_mul_mk_sup {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] (a x y : L) :
    (⟨x ⊔ a, le_sup_right⟩ : Quotient a) * ⟨y ⊔ a, le_sup_right⟩ =
      ⟨x * y ⊔ a, le_sup_right⟩ := by
  apply Quotient.ext
  rw [Quotient.val_mul]
  change (x ⊔ a) * (y ⊔ a) ⊔ a = x * y ⊔ a
  rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
  refine le_antisymm ?_ (sup_le_sup_right (le_sup_left.trans le_sup_left) a)
  exact sup_le
    (sup_le (sup_le le_sup_left ((mul_le_right x a).trans le_sup_right))
      (sup_le ((mul_le_left a y).trans le_sup_right) ((mul_le_left a a).trans le_sup_right)))
    le_sup_right

/-- If `S` is multiplicatively closed in `L`, `i` is compact, and `∀ t ∈ S, ¬ t ≤ i`, then
`quotientImageSet i S` is multiplicatively closed in `Quotient i`. -/
lemma IsMulClosed.quotientImageSet {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] {S : Set L} (hS : IsMulClosed S) {i : L} (hi : IsCompactElement i)
    (hdisj : ∀ t ∈ S, ¬ t ≤ i) :
    IsMulClosed (quotientImageSet i S) := by
  rw [isMulClosed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (Quotient.isCompactElement_iff hi).mpr ((hS.isCompactElement hs).sup hi)
  · refine ⟨1, hS.one_mem, Quotient.ext ?_⟩
    rw [Quotient.val_one, one_eq_top]
    exact top_sup_eq i
  · rintro ⟨s, hs, hbot⟩
    have hval : s ⊔ i = i := by simpa [Quotient.val_bot] using congrArg Quotient.val hbot
    exact hdisj s hs (le_sup_left.trans_eq hval)
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [quotient_mk_sup_mul_mk_sup]
    exact mk_sup_mem_quotientImageSet (hS.mul_mem ha hb)

end QuotientImageSet

/-! ### Saturation (`saturation`) -/

section Saturation

/-- The *saturation* `S^*` of `S : Set L`, consisting of compact elements `x` admitting a compact
element `y` with `x * y ∈ S`. -/
def saturation {L : Type*} [Mul L] [CompleteLattice L] (S : Set L) : Set L :=
  {x : L | IsCompactElement x ∧ ∃ y : L, IsCompactElement y ∧ x * y ∈ S}

@[simp, grind =]
lemma mem_saturation_iff {L : Type*} [Mul L] [CompleteLattice L] {S : Set L} {x : L} :
    x ∈ saturation S ↔ IsCompactElement x ∧ ∃ y : L, IsCompactElement y ∧ x * y ∈ S := Iff.rfl

/-- Unfolding equation for `saturation`. -/
lemma saturation_def {L : Type*} [Mul L] [CompleteLattice L] (S : Set L) :
    saturation S = {x : L | IsCompactElement x ∧ ∃ y : L, IsCompactElement y ∧ x * y ∈ S} := by
  ext x
  exact mem_saturation_iff

/-- Every multiplicatively closed subset is contained in its saturation. -/
lemma subset_saturation {L : Type*} [Monoid L] [CompleteLattice L] {S : Set L}
    (hS : IsMulClosed S) :
    S ⊆ saturation S :=
  fun x hx ↦ ⟨hS.isCompactElement hx, 1, hS.isCompactElement hS.one_mem, by simpa using hx⟩

/-- In a `V`-lattice where compact elements are closed under binary multiplication, the saturation
of a multiplicatively closed subset is multiplicatively closed. -/
lemma isMulClosed_saturation_of_compact_mul {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsVLattice L] {S : Set L} (hS : IsMulClosed S)
    (hmul : ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b)) :
    IsMulClosed (saturation S) := by
  rw [isMulClosed_iff]
  refine ⟨fun _ hx ↦ hx.1, subset_saturation hS hS.one_mem, ?_, ?_⟩
  · rintro ⟨_, y, _, hyS⟩
    rw [vBot_mul] at hyS
    exact hS.bot_not_mem hyS
  · rintro a b ⟨ha, y₁, hy₁, hay₁⟩ ⟨hb, y₂, hy₂, hby₂⟩
    refine ⟨hmul ha hb, y₁ * y₂, hmul hy₁ hy₂, ?_⟩
    have heq : (a * b) * (y₁ * y₂) = (a * y₁) * (b * y₂) := by
      rw [mul_assoc a b (y₁ * y₂), mul_left_comm b y₁ y₂, ← mul_assoc a y₁ (b * y₂)]
    rw [heq]
    exact hS.mul_mem hay₁ hby₂

/-- In a `V`-lattice that is compactly generated with compact multiplication, the saturation of any
multiplicatively closed subset is multiplicatively closed. -/
lemma IsMulClosed.saturation {L : Type*} [CommMonoid L] [CompleteLattice L] [IsVLattice L]
    [IsCompactlyGeneratedMul L] {S : Set L} (hS : IsMulClosed S) :
    IsMulClosed (saturation S) :=
  isMulClosed_saturation_of_compact_mul hS IsCompactlyGeneratedMul.isCompactElement_mul

/-- Disjointness below `p` from `saturation S` coincides with disjointness below `p` from `S`. -/
lemma forall_not_le_saturation_iff {L : Type*} [CommMonoid L] [CompleteLattice L] [IsVLattice L]
    {S : Set L} (hS : IsMulClosed S) {p : L} :
    (∀ t ∈ saturation S, ¬ t ≤ p) ↔ ∀ t ∈ S, ¬ t ≤ p := by
  refine ⟨fun h t ht ↦ h t (subset_saturation hS ht), fun h t ht htp ↦ ?_⟩
  obtain ⟨_, y, _, hty⟩ := mem_saturation_iff.mp ht
  exact h (t * y) hty ((vMul_le_left t y).trans htp)

end Saturation

/-! ### Compact Downsets (`compactIic`) for Colon Characterizations -/

section CompactIic

/-- The downset of compact elements below `a`, written `((a)]` in the paper. -/
def compactIic {L : Type*} [CompleteLattice L] (a : L) : Set L :=
  {x : L | IsCompactElement x ∧ x ≤ a}

@[simp, grind =]
lemma mem_compactIic_iff {L : Type*} [CompleteLattice L] {a x : L} :
    x ∈ compactIic a ↔ IsCompactElement x ∧ x ≤ a := Iff.rfl

/-- Unfolding equation for `compactIic`. -/
lemma compactIic_def {L : Type*} [CompleteLattice L] (a : L) :
    compactIic a = {x : L | IsCompactElement x ∧ x ≤ a} := by
  ext x
  exact mem_compactIic_iff

/-- In a compactly generated complete lattice, `compactIic a = compactIic b` iff `a = b`. -/
lemma compactIic_eq_iff {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L] {a b : L} :
    compactIic a = compactIic b ↔ a = b := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · rw [le_iff_forall_isCompactElement]
    intro x hx hxa
    have hx' : x ∈ compactIic b := h ▸ ⟨hx, hxa⟩
    exact hx'.2
  · rw [le_iff_forall_isCompactElement]
    intro x hx hxb
    have hx' : x ∈ compactIic a := h.symm ▸ ⟨hx, hxb⟩
    exact hx'.2

/-- In a compactly generated complete lattice, when `b ≤ a` and `c ≤ a`,
`compactIic a = compactIic b ∪ compactIic c` holds iff `compactIic a = compactIic b` or
`compactIic a = compactIic c`. -/
lemma compactIic_eq_union_iff_or {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L]
    {a b c : L} (hb : b ≤ a) (hc : c ≤ a) :
    compactIic a = compactIic b ∪ compactIic c ↔
      compactIic a = compactIic b ∨ compactIic a = compactIic c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have hnab : ¬ a ≤ b := fun hab ↦ hnot.1 (compactIic_eq_iff.mpr (le_antisymm hab hb))
    have hnac : ¬ a ≤ c := fun hac ↦ hnot.2 (compactIic_eq_iff.mpr (le_antisymm hac hc))
    rw [le_iff_forall_isCompactElement] at hnab hnac
    push Not at hnab hnac
    obtain ⟨x, hx, hxa, hxb⟩ := hnab
    obtain ⟨y, hy, hya, hyc⟩ := hnac
    have hsup_mem : x ⊔ y ∈ compactIic a := ⟨hx.sup hy, sup_le hxa hya⟩
    rw [h] at hsup_mem
    rcases hsup_mem with hle_b | hle_c
    · exact hxb (le_sup_left.trans (mem_compactIic_iff.mp hle_b).2)
    · exact hyc (le_sup_right.trans (mem_compactIic_iff.mp hle_c).2)
  · rintro (h | h) <;> rw [compactIic_eq_iff] at h
    · rw [← h]
      exact (Set.union_eq_left.mpr fun _ hx ↦ mem_compactIic_iff.mpr
        ⟨(mem_compactIic_iff.mp hx).1, (mem_compactIic_iff.mp hx).2.trans hc⟩).symm
    · rw [← h]
      exact (Set.union_eq_right.mpr fun _ hx ↦ mem_compactIic_iff.mpr
        ⟨(mem_compactIic_iff.mp hx).1, (mem_compactIic_iff.mp hx).2.trans hb⟩).symm

/-- In a compactly generated complete lattice, when `b ≤ a` and `c ≤ a`,
`compactIic a = compactIic b ∪ compactIic c` holds iff `Set.Iic a = Set.Iic b ∪ Set.Iic c`. -/
lemma compactIic_eq_union_iff_iic {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L]
    {a b c : L} (hb : b ≤ a) (hc : c ≤ a) :
    compactIic a = compactIic b ∪ compactIic c ↔ Set.Iic a = Set.Iic b ∪ Set.Iic c := by
  rw [compactIic_eq_union_iff_or hb hc, compactIic_eq_iff, compactIic_eq_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact (Set.union_eq_left.mpr (Set.Iic_subset_Iic.mpr hc)).symm
    · exact (Set.union_eq_right.mpr (Set.Iic_subset_Iic.mpr hb)).symm
  · have ha : a ∈ Set.Iic b ∪ Set.Iic c := h ▸ Set.mem_Iic.mpr le_rfl
    exact ha.imp (fun hab ↦ le_antisymm hab hb) (fun hac ↦ le_antisymm hac hc)

end CompactIic

/-! ### Principal-Ideal Multiplicative Sets and Ring-Ideal Definitions (`RingIdeal`) -/

namespace RingIdeal

section PrincipalSet

variable {R : Type*} [CommSemiring R]

/-- The subset `S_L = {(s) | s ∈ S}` of `Ideal R` consisting of principal ideals generated by
elements of `S ⊆ R`. -/
def principalSet (S : Set R) : Set (_root_.Ideal R) :=
  {I : _root_.Ideal R | ∃ s ∈ S, I = _root_.Ideal.span {s}}

@[simp, grind =]
lemma mem_principalSet_iff {S : Set R} {I : _root_.Ideal R} :
    I ∈ principalSet S ↔ ∃ s ∈ S, I = _root_.Ideal.span {s} := Iff.rfl

/-- Unfolding equation for `RingIdeal.principalSet`. -/
lemma principalSet_def (S : Set R) :
    principalSet S = {I : _root_.Ideal R | ∃ s ∈ S, I = _root_.Ideal.span {s}} := by
  ext I
  exact mem_principalSet_iff

/-- If `s ∈ S`, then `_root_.Ideal.span {s} ∈ principalSet S`. -/
lemma span_singleton_mem_principalSet {S : Set R} {s : R} (hs : s ∈ S) :
    _root_.Ideal.span {s} ∈ principalSet S :=
  ⟨s, hs, rfl⟩

/-- Disjointness of an ideal `I` from `S ⊆ R` coincides with no element of `principalSet S`
lying below `I` in `_root_.Ideal R`. -/
lemma forall_not_le_principalSet_iff {S : Set R} {I : _root_.Ideal R} :
    (∀ t ∈ principalSet S, ¬ t ≤ I) ↔ Disjoint (I : Set R) S := by
  refine ⟨fun h ↦ Set.disjoint_left.mpr fun s hsI hsS ↦ ?_, fun h t ⟨s, hs, hteq⟩ hle ↦
    Set.disjoint_left.mp h ((_root_.Ideal.span_singleton_le_iff_mem I).mp (hteq ▸ hle)) hs⟩
  exact h (_root_.Ideal.span {s}) (span_singleton_mem_principalSet hsS)
    ((_root_.Ideal.span_singleton_le_iff_mem I).mpr hsI)

/-- If `S : Submonoid R` contains no zero element `(0 : R) ∉ S`, then `principalSet (S : Set R)`
is multiplicatively closed in `_root_.Ideal R`. -/
lemma isMulClosed_principalSet (S : Submonoid R) (hzero : (0 : R) ∉ (S : Set R)) :
    IsMulClosed (principalSet (S : Set R)) := by
  rw [isMulClosed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton s)
  · exact ⟨1, S.one_mem, by simp⟩
  · rintro ⟨s, hs, hbot⟩
    exact hzero ((_root_.Ideal.span_singleton_eq_bot.mp hbot.symm) ▸ hs)
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, S.mul_mem ha hb, _root_.Ideal.span_singleton_mul_span_singleton a b⟩

end PrincipalSet

section RingIdealPredicates

variable {R : Type*} [CommRing R]

/-- An ideal `P` of a commutative ring `R` disjoint from `S` is *weakly `S`-prime* if there exists
`s ∈ S` such that for all `a, b : R`, `a * b ≠ 0` and `a * b ∈ P` imply `s * a ∈ P` or
`s * b ∈ P`. -/
def IsWeaklySPrime (S : Set R) (P : _root_.Ideal R) : Prop :=
  Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ P → s * a ∈ P ∨ s * b ∈ P

@[simp, grind =]
lemma isWeaklySPrime_iff {S : Set R} {P : _root_.Ideal R} :
    IsWeaklySPrime S P ↔
      Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ P →
        s * a ∈ P ∨ s * b ∈ P := Iff.rfl

/-- Unfolding equation for `RingIdeal.IsWeaklySPrime`. -/
lemma isWeaklySPrime_def (S : Set R) (P : _root_.Ideal R) :
    IsWeaklySPrime S P =
      (Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ P →
        s * a ∈ P ∨ s * b ∈ P) :=
  propext isWeaklySPrime_iff

/-- An ideal `I` of a commutative ring `R` is *`S`-finite* if there exist a finitely generated ideal
`J` of `R` and `s ∈ S` such that `_root_.Ideal.span {s} * I ≤ J` and `J ≤ I`. -/
def IsSFinite (S : Set R) (I : _root_.Ideal R) : Prop :=
  ∃ J : _root_.Ideal R, J.FG ∧ ∃ s ∈ S, _root_.Ideal.span {s} * I ≤ J ∧ J ≤ I

@[simp, grind =]
lemma isSFinite_iff {S : Set R} {I : _root_.Ideal R} :
    IsSFinite S I ↔
      ∃ J : _root_.Ideal R, J.FG ∧ ∃ s ∈ S, _root_.Ideal.span {s} * I ≤ J ∧ J ≤ I := Iff.rfl

/-- Unfolding equation for `RingIdeal.IsSFinite`. -/
lemma isSFinite_def (S : Set R) (I : _root_.Ideal R) :
    IsSFinite S I =
      (∃ J : _root_.Ideal R, J.FG ∧ ∃ s ∈ S, _root_.Ideal.span {s} * I ≤ J ∧ J ≤ I) :=
  propext isSFinite_iff

/-- Elementwise characterization of `RingIdeal.IsSFinite`: `sI ⊆ J ⊆ I` for some finitely
generated ideal `J` and `s ∈ S`. -/
lemma isSFinite_iff_forall_mul_mem {S : Set R} {I : _root_.Ideal R} :
    IsSFinite S I ↔
      ∃ J : _root_.Ideal R, J.FG ∧ ∃ s ∈ S, (∀ x ∈ I, s * x ∈ J) ∧ J ≤ I := by
  rw [isSFinite_iff]
  refine exists_congr fun J ↦ and_congr_right' (exists_congr fun s ↦
    and_congr_right' (and_congr_left' ?_))
  exact _root_.Ideal.span_singleton_mul_le_iff

/-- A commutative ring `R` is *`S`-Noetherian* if every ideal of `R` is `S`-finite. -/
def IsSNoetherian (S : Set R) : Prop :=
  ∀ I : _root_.Ideal R, IsSFinite S I

@[simp, grind =]
lemma isSNoetherian_iff {S : Set R} :
    IsSNoetherian S ↔ ∀ I : _root_.Ideal R, IsSFinite S I := Iff.rfl

/-- Unfolding equation for `RingIdeal.IsSNoetherian`. -/
lemma isSNoetherian_def (S : Set R) :
    IsSNoetherian S = (∀ I : _root_.Ideal R, IsSFinite S I) :=
  propext isSNoetherian_iff

/-- An ideal `Q` of a commutative ring `R` disjoint from `S` is *weakly `S`-primary* if there
exists `s ∈ S` such that for all `a, b : R`, `a * b ≠ 0` and `a * b ∈ Q` imply `s * a ∈ Q` or
`s * b ∈ Q.radical`. -/
def IsWeaklySPrimary (S : Set R) (Q : _root_.Ideal R) : Prop :=
  Disjoint (Q : Set R) S ∧
    ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ Q → s * a ∈ Q ∨ s * b ∈ Q.radical

@[simp, grind =]
lemma isWeaklySPrimary_iff {S : Set R} {Q : _root_.Ideal R} :
    IsWeaklySPrimary S Q ↔
      Disjoint (Q : Set R) S ∧
        ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ Q → s * a ∈ Q ∨ s * b ∈ Q.radical := Iff.rfl

/-- Unfolding equation for `RingIdeal.IsWeaklySPrimary`. -/
lemma isWeaklySPrimary_def (S : Set R) (Q : _root_.Ideal R) :
    IsWeaklySPrimary S Q =
      (Disjoint (Q : Set R) S ∧
        ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ Q → s * a ∈ Q ∨ s * b ∈ Q.radical) :=
  propext isWeaklySPrimary_iff

/-- Symmetric characterization of `RingIdeal.IsWeaklySPrimary`. -/
lemma isWeaklySPrimary_iff_symm {S : Set R} {Q : _root_.Ideal R} :
    IsWeaklySPrimary S Q ↔
      Disjoint (Q : Set R) S ∧
        ∃ s ∈ S, ∀ a b : R, a * b ≠ 0 → a * b ∈ Q → s * a ∈ Q.radical ∨ s * b ∈ Q := by
  rw [isWeaklySPrimary_iff]
  refine and_congr_right' (exists_congr fun s ↦ and_congr_right' ?_)
  exact ⟨fun h a b hne hab ↦ (h b a (mul_comm b a ▸ hne) (mul_comm b a ▸ hab)).symm,
    fun h a b hne hab ↦ (h b a (mul_comm b a ▸ hne) (mul_comm b a ▸ hab)).symm⟩

end RingIdealPredicates

end RingIdeal

end Papers.arxiv_2606_11932
