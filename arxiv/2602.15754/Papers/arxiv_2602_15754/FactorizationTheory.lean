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

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2602_15754.MonoidProperties

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.List.GetD

/-!
# Divisibility-Preorder Factorization Theory, Quarks, Irreducibles, and Length Systems

This module formalizes Section 3 of Salvatore Tringali, *Power monoids and their arithmetic: a
survey* (`arXiv:2602.15754`): the two-sided divisibility preorder $\mid_M$, unit-divisors, the set
$M^\sharp$ of non-unit-divisors, divisor-closed submonoids, $\mid_M$-irreducibles, quarks, atoms,
factorizations over the free semigroup $\mathscr{F}^+(M)$, factorization equivalence, minimal
factorizations, length sets, systems of lengths, and the arithmetic factorization classes
(`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, and their atomic counterparts).

## Main declarations

- `Papers.arxiv_2602_15754.TwoSidedDvd`, `Papers.arxiv_2602_15754.TwoSidedAssoc`,
  `Papers.arxiv_2602_15754.ProperTwoSidedDvd`, `Papers.arxiv_2602_15754.IsUnitDivisor`,
  `Papers.arxiv_2602_15754.nonUnitDivisors`,
  `Papers.arxiv_2602_15754.Submonoid.IsDivisorClosed`: the two-sided divisibility preorder and
  divisor-closed submonoids.
- `Papers.arxiv_2602_15754.IsPreorderIrreducible`, `Papers.arxiv_2602_15754.IsQuark`,
  `Papers.arxiv_2602_15754.Irreducible.isQuark`,
  `Papers.arxiv_2602_15754.IsQuark.isPreorderIrreducible`: irreducibles, quarks, atoms, and the
  inclusion $\{\text{atoms}\} \subseteq \{\text{quarks}\} \subseteq \{\text{irreducibles}\}$.
- `Papers.arxiv_2602_15754.factorizations`, `Papers.arxiv_2602_15754.lengthSet`,
  `Papers.arxiv_2602_15754.FactorizationEquiv`, `Papers.arxiv_2602_15754.minimalFactorizations`,
  `Papers.arxiv_2602_15754.minimalLengthSet`, `Papers.arxiv_2602_15754.systemOfLengths`,
  `Papers.arxiv_2602_15754.systemOfMinimalLengths`: factorizations, minimal factorizations, and
  systems of lengths.
- `Papers.arxiv_2602_15754.Submonoid.IsDivisorClosed.systemOfLengths_subset`,
  `Papers.arxiv_2602_15754.Submonoid.IsDivisorClosed.systemOfMinimalLengths_subset`: transport
  of factorizations and systems of [minimal] lengths from divisor-closed submonoids.
- `Papers.arxiv_2602_15754.IsFactorableMonoid`, `Papers.arxiv_2602_15754.IsAtomicMonoid`,
  `Papers.arxiv_2602_15754.IsUFMonoid`, `Papers.arxiv_2602_15754.IsFFMonoid`,
  `Papers.arxiv_2602_15754.IsHFMonoid`, `Papers.arxiv_2602_15754.IsBFMonoid`,
  `Papers.arxiv_2602_15754.IsUmFMonoid`, `Papers.arxiv_2602_15754.IsFmFMonoid`,
  `Papers.arxiv_2602_15754.IsHmFMonoid`, `Papers.arxiv_2602_15754.IsBmFMonoid`:
  factorization classes and their implication hierarchy.

## Source correspondence

- `sec_03.tex` (Section 3):
  - Two-sided divisibility preorder $\mid_M$, $\simeq_M$, proper divisors, unit-divisors,
    $M^\sharp$, divisor-closed submonoids, and `isDedekindFiniteMonoid_iff_nonUnitDivisors_eq`.
  - $\mid_M$-irreducibles (`IsPreorderIrreducible`), quarks (`IsQuark`), Proposition 3.1
    (`prop:atoms-are-quarks`: `Irreducible.isQuark`), and
    `IsAcyclicMonoid.irreducible_of_isPreorderIrreducible`.
  - Factorizations (`factorizations`), lengths (`lengthSet`), factorization equivalence
    (`FactorizationEquiv`), minimal factorizations (`minimalFactorizations`), minimal lengths
    (`minimalLengthSet`), systems of lengths (`systemOfLengths`, `systemOfMinimalLengths`), and
    Proposition 3.2 (`prop:divisor-closed-submons`).
  - Factorization classes (`UF`, `FF`, `HF`, `BF`, `UmF`, `FmF`, `HmF`, `BmF`, and atomic
    variants) and the implication diagram `UF → HF → BF → factorable` and `UF → FF → BF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

/-! ### Two-Sided Divisibility Preorder and Divisor-Closed Submonoids -/

section DivisibilityPreorder

variable (M : Type*) [Monoid M]

/-- The two-sided divisibility preorder $x \mid_M y$ on a monoid $M$, defined by
$y \in MxM$ (i.e. $y = uxv$ for some $u, v \in M$). -/
def TwoSidedDvd (x y : M) : Prop :=
  ∃ u v : M, y = u * x * v

/-- Associatedness $x \simeq_M y$ with respect to the two-sided divisibility preorder:
$x \mid_M y$ and $y \mid_M x$. -/
def TwoSidedAssoc (x y : M) : Prop :=
  TwoSidedDvd M x y ∧ TwoSidedDvd M y x

/-- Proper divisibility in the two-sided divisibility preorder: $x \mid_M y$ and
$y \nmid_M x$. -/
def ProperTwoSidedDvd (x y : M) : Prop :=
  TwoSidedDvd M x y ∧ ¬TwoSidedDvd M y x

/-- An element $x \in M$ is a *unit-divisor* if $x \mid_M 1_M$. -/
def IsUnitDivisor (x : M) : Prop :=
  TwoSidedDvd M x 1

/-- The set $M^\sharp := \{x \in M : x \nmid_M 1_M\}$ of non-unit-divisors of $M$. -/
def nonUnitDivisors : Set M :=
  {x : M | ¬IsUnitDivisor M x}

variable {M}

/-- Unfolding of `TwoSidedDvd`. -/
@[simp, grind =]
lemma twoSidedDvd_iff {x y : M} : TwoSidedDvd M x y ↔ ∃ u v : M, y = u * x * v := Iff.rfl

/-- Unfolding of `TwoSidedAssoc`. -/
@[simp, grind =]
lemma twoSidedAssoc_iff {x y : M} :
    TwoSidedAssoc M x y ↔ TwoSidedDvd M x y ∧ TwoSidedDvd M y x := Iff.rfl

/-- Unfolding of `ProperTwoSidedDvd`. -/
@[simp, grind =]
lemma properTwoSidedDvd_iff {x y : M} :
    ProperTwoSidedDvd M x y ↔ TwoSidedDvd M x y ∧ ¬TwoSidedDvd M y x := Iff.rfl

/-- Unfolding of `IsUnitDivisor`. -/
@[simp, grind =]
lemma isUnitDivisor_iff {x : M} : IsUnitDivisor M x ↔ TwoSidedDvd M x 1 := Iff.rfl

/-- Membership in `nonUnitDivisors M`. -/
@[simp, grind =]
lemma mem_nonUnitDivisors_iff {x : M} : x ∈ nonUnitDivisors M ↔ ¬IsUnitDivisor M x := Iff.rfl

/-- Reflexivity of `TwoSidedDvd`. -/
lemma twoSidedDvd_refl (x : M) : TwoSidedDvd M x x :=
  ⟨1, 1, by simp⟩

/-- Transitivity of `TwoSidedDvd`. -/
lemma TwoSidedDvd.trans {x y z : M} (hxy : TwoSidedDvd M x y) (hyz : TwoSidedDvd M y z) :
    TwoSidedDvd M x z := by
  obtain ⟨u₁, v₁, rfl⟩ := hxy
  obtain ⟨u₂, v₂, rfl⟩ := hyz
  exact ⟨u₂ * u₁, v₁ * v₂, by simp [mul_assoc]⟩

/-- Reflexivity of `TwoSidedAssoc`. -/
lemma twoSidedAssoc_refl (x : M) : TwoSidedAssoc M x x :=
  ⟨twoSidedDvd_refl x, twoSidedDvd_refl x⟩

/-- Symmetry of `TwoSidedAssoc`. -/
lemma TwoSidedAssoc.symm {x y : M} (h : TwoSidedAssoc M x y) : TwoSidedAssoc M y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `TwoSidedAssoc`. -/
lemma TwoSidedAssoc.trans {x y z : M} (hxy : TwoSidedAssoc M x y) (hyz : TwoSidedAssoc M y z) :
    TwoSidedAssoc M x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- Every element divides `x * y` on the left. -/
lemma twoSidedDvd_mul_right (x y : M) : TwoSidedDvd M x (x * y) :=
  ⟨1, y, by simp⟩

/-- Every element divides `x * y` on the right. -/
lemma twoSidedDvd_mul_left (x y : M) : TwoSidedDvd M y (x * y) :=
  ⟨x, 1, by simp⟩

/-- Every unit divides every element of `M` in the two-sided divisibility preorder. -/
lemma twoSidedDvd_of_isUnit {u : M} (hu : IsUnit u) (y : M) : TwoSidedDvd M u y := by
  obtain ⟨u, rfl⟩ := hu
  exact ⟨1, (u⁻¹ : Mˣ) * y, by simp⟩

/-- Every unit is a unit-divisor. -/
lemma isUnitDivisor_of_isUnit {u : M} (hu : IsUnit u) : IsUnitDivisor M u :=
  twoSidedDvd_of_isUnit hu 1

/-- Any divisor of a unit-divisor is a unit-divisor. -/
lemma IsUnitDivisor.of_twoSidedDvd {x y : M} (hx : TwoSidedDvd M x y) (hy : IsUnitDivisor M y) :
    IsUnitDivisor M x :=
  hx.trans hy

/-- A monoid $M$ is Dedekind-finite if and only if
$M^\sharp = \{x \in M \mid \neg \mathrm{IsUnit}(x)\}$, i.e. every unit-divisor is a unit. -/
theorem isDedekindFiniteMonoid_iff_nonUnitDivisors_eq :
    IsDedekindFiniteMonoid M ↔ nonUnitDivisors M = {x : M | ¬IsUnit x} := by
  constructor
  · intro hdf
    ext x
    simp only [mem_nonUnitDivisors_iff, Set.mem_ofPred_eq]
    refine not_iff_not.mpr ⟨?_, isUnitDivisor_of_isUnit⟩
    rintro ⟨u, v, huv⟩
    have huv' : u * (x * v) = 1 := by simpa [mul_assoc] using huv.symm
    have hvu : (x * v) * u = 1 := hdf.mul_eq_one_symm huv'
    have h1 : x * (v * u) = 1 := by simpa [mul_assoc] using hvu
    have h2 : (v * u) * x = 1 := hdf.mul_eq_one_symm h1
    exact ⟨⟨x, v * u, h1, h2⟩, rfl⟩
  · intro heq
    refine ⟨fun {a b} hab ↦ ?_⟩
    have ha_ud : IsUnitDivisor M a := ⟨1, b, by simp [hab]⟩
    have ha_unit : IsUnit a := by
      by_contra hnot
      have hmem : a ∈ nonUnitDivisors M := by simpa [heq] using hnot
      exact hmem ha_ud
    obtain ⟨u, rfl⟩ := ha_unit
    have hb : b = (u⁻¹ : Mˣ) := u.mul_right_inj.mp (hab.trans (Units.mul_inv u).symm)
    rw [hb, Units.inv_mul]

/-- A submonoid $N \le M$ is *divisor-closed* if every two-sided divisor in $M$ of an element
$a \in N$ belongs to $N$. -/
def IsDivisorClosed (N : Submonoid M) : Prop :=
  ∀ a ∈ N, ∀ x : M, TwoSidedDvd M x a → x ∈ N

end DivisibilityPreorder

/-! ### Irreducibles, Quarks, and Atoms -/

section IrreduciblesQuarksAtoms

variable (M : Type*) [Monoid M]

/-- An element $a \in M$ is *$\mid_M$-irreducible* (or simply *irreducible*) if $a \in M^\sharp$
and $a$ admits no factorization $a = bc$ with $b, c \in M^\sharp$ proper divisors of $a$. -/
def IsPreorderIrreducible (a : M) : Prop :=
  a ∈ nonUnitDivisors M ∧
    ∀ b c : M, b ∈ nonUnitDivisors M → c ∈ nonUnitDivisors M →
      ProperTwoSidedDvd M b a → ProperTwoSidedDvd M c a → a ≠ b * c

/-- An element $a \in M$ is a *quark* if $a \in M^\sharp$ and every proper divisor of $a$ is a
unit-divisor (equivalently, any non-unit-divisor dividing $a$ is divided by $a$). -/
def IsQuark (a : M) : Prop :=
  a ∈ nonUnitDivisors M ∧
    ∀ b : M, TwoSidedDvd M b a → b ∈ nonUnitDivisors M → TwoSidedDvd M a b

variable {M}

/-- Unfolding of `IsPreorderIrreducible`. -/
lemma isPreorderIrreducible_iff {a : M} :
    IsPreorderIrreducible M a ↔
      a ∈ nonUnitDivisors M ∧
        ∀ b c : M, b ∈ nonUnitDivisors M → c ∈ nonUnitDivisors M →
          ProperTwoSidedDvd M b a → ProperTwoSidedDvd M c a → a ≠ b * c := Iff.rfl

/-- Unfolding of `IsQuark`. -/
lemma isQuark_iff {a : M} :
    IsQuark M a ↔
      a ∈ nonUnitDivisors M ∧
        ∀ b : M, TwoSidedDvd M b a → b ∈ nonUnitDivisors M → TwoSidedDvd M a b := Iff.rfl

/-- Every quark is $\mid_M$-irreducible. -/
theorem IsQuark.isPreorderIrreducible {a : M} (ha : IsQuark M a) :
    IsPreorderIrreducible M a := by
  refine ⟨ha.1, fun b c hb _ hba _ _ ↦ ?_⟩
  exact hba.2 (ha.2 b hba.1 hb)

/-- Any monoid possessing at least one atom (`Irreducible`) is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_of_irreducible {a : M} (ha : Irreducible a) :
    IsDedekindFiniteMonoid M := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have ha_eq : a = x * (y * a) := by
    calc a = (x * y) * a := by rw [hxy, one_mul]
      _ = x * (y * a) := mul_assoc x y a
  rcases ha.isUnit_or_isUnit ha_eq with hx | hya
  · obtain ⟨u, rfl⟩ := hx
    have hy : y = (u⁻¹ : Mˣ) := u.mul_right_inj.mp (hxy.trans (Units.mul_inv u).symm)
    rw [hy, Units.inv_mul]
  · obtain ⟨w, hw⟩ := hya
    have ha2 : a = (a * y) * (a * (w⁻¹ : Mˣ)) := by
      calc a = a * ((y * a) * (w⁻¹ : Mˣ)) := by rw [← hw, Units.mul_inv, mul_one]
        _ = (a * y) * (a * (w⁻¹ : Mˣ)) := by simp [mul_assoc]
    have hleft : ∃ l : M, l * a = 1 :=
      ⟨(w⁻¹ : Mˣ) * y, by
        calc (w⁻¹ : Mˣ) * y * a = (w⁻¹ : Mˣ) * (y * a) := mul_assoc _ _ _
          _ = (w⁻¹ : Mˣ) * w := by rw [← hw]
          _ = 1 := Units.inv_mul w⟩
    have hright : ∃ r : M, a * r = 1 := by
      rcases ha.isUnit_or_isUnit ha2 with hay | haw
      · obtain ⟨u, hu⟩ := hay
        exact ⟨y * (u⁻¹ : Mˣ), by
          calc a * (y * (u⁻¹ : Mˣ)) = (a * y) * (u⁻¹ : Mˣ) := (mul_assoc _ _ _).symm
            _ = u * (u⁻¹ : Mˣ) := by rw [hu]
            _ = 1 := Units.mul_inv u⟩
      · obtain ⟨u, hu⟩ := haw
        exact ⟨(w⁻¹ : Mˣ) * (u⁻¹ : Mˣ), by
          calc a * ((w⁻¹ : Mˣ) * (u⁻¹ : Mˣ)) = (a * (w⁻¹ : Mˣ)) * (u⁻¹ : Mˣ) :=
                (mul_assoc _ _ _).symm
            _ = u * (u⁻¹ : Mˣ) := by rw [hu]
            _ = 1 := Units.mul_inv u⟩
    obtain ⟨l, hl⟩ := hleft
    obtain ⟨r, hr⟩ := hright
    have hlr : l = r := by
      calc l = l * (a * r) := by rw [hr, mul_one]
        _ = (l * a) * r := (mul_assoc _ _ _).symm
        _ = r := by rw [hl, one_mul]
    exact False.elim (ha.not_isUnit ⟨⟨a, r, hr, hlr ▸ hl⟩, rfl⟩)

/-- **Proposition 3.1 (`prop:atoms-are-quarks`)**: Every atom (`Irreducible`) of a monoid $M$ is a
quark. -/
theorem isQuark_of_irreducible {a : M} (ha : Irreducible a) : IsQuark M a := by
  have hdf : IsDedekindFiniteMonoid M := isDedekindFiniteMonoid_of_irreducible ha
  have ha_sharp : a ∈ nonUnitDivisors M := by
    rw [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp hdf]
    exact ha.not_isUnit
  refine ⟨ha_sharp, fun b hba hb_sharp ↦ ?_⟩
  have hb_not_unit : ¬IsUnit b := by
    rwa [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp hdf] at hb_sharp
  obtain ⟨u, v, huv⟩ := hba
  have h1 : IsUnit u ∨ IsUnit (b * v) := ha.isUnit_or_isUnit (by simpa [mul_assoc] using huv)
  have h2 : IsUnit (u * b) ∨ IsUnit v := ha.isUnit_or_isUnit huv
  have hu : IsUnit u := h1.resolve_right fun hbv ↦
    hb_not_unit (isUnit_of_mul_isUnit_left hbv)
  have hv : IsUnit v := h2.resolve_left fun hub ↦
    hb_not_unit (isUnit_of_mul_isUnit_right hub)
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  refine ⟨(u'⁻¹ : Mˣ), (v'⁻¹ : Mˣ), ?_⟩
  calc b = (u'⁻¹ : Mˣ) * ((u' : M) * b * (v' : M)) * (v'⁻¹ : Mˣ) := by simp [mul_assoc]
    _ = (u'⁻¹ : Mˣ) * a * (v'⁻¹ : Mˣ) := by rw [← huv]

/-- In an acyclic monoid, every $\mid_M$-irreducible element is an atom (`Irreducible`). -/
theorem IsAcyclicMonoid.irreducible_of_isPreorderIrreducible [IsAcyclicMonoid M] {a : M}
    (ha : IsPreorderIrreducible M a) : Irreducible a := by
  have hdf : IsDedekindFiniteMonoid M := inferInstance
  have ha_not_unit : ¬IsUnit a := by
    have hsharp := ha.1
    rwa [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp hdf] at hsharp
  refine ⟨ha_not_unit, fun b c hab ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hb_nu, hc_nu⟩ := hboth
  have hb_sharp : b ∈ nonUnitDivisors M := by
    rwa [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp hdf]
  have hc_sharp : c ∈ nonUnitDivisors M := by
    rwa [isDedekindFiniteMonoid_iff_nonUnitDivisors_eq.mp hdf]
  have hba : ProperTwoSidedDvd M b a := by
    refine ⟨⟨1, c, by simp [hab]⟩, ?_⟩
    rintro ⟨u, v, hbv⟩
    have hcyc : u * b * (c * v) = b := by
      calc u * b * (c * v) = u * (b * c) * v := by simp [mul_assoc]
        _ = u * a * v := by rw [hab]
        _ = b := hbv.symm
    exact IsAcyclicMonoid.mul_mul_ne_self u (c * v) b (Or.inr fun hcv ↦
      hc_nu (isUnit_of_mul_isUnit_left hcv)) hcyc
  have hca : ProperTwoSidedDvd M c a := by
    refine ⟨⟨b, 1, by simp [hab]⟩, ?_⟩
    rintro ⟨u, v, hcv⟩
    have hcyc : (u * b) * c * v = c := by
      calc (u * b) * c * v = u * (b * c) * v := by simp [mul_assoc]
        _ = u * a * v := by rw [hab]
        _ = c := hcv.symm
    exact IsAcyclicMonoid.mul_mul_ne_self (u * b) v c (Or.inl fun hub ↦
      hb_nu (isUnit_of_mul_isUnit_right hub)) hcyc
  exact ha.2 b c hb_sharp hc_sharp hba hca hab

end IrreduciblesQuarksAtoms

/-! ### Factorizations, Minimal Factorizations, and Systems of Lengths -/

section FactorizationsAndLengths

/-- The letters of a word in `FreeSemigroup α` as a non-empty list. -/
def wordLetters {α : Type*} (w : FreeSemigroup α) : List α :=
  w.head :: w.tail

/-- Definitional unfolding of `wordLetters`. -/
lemma wordLetters_def {α : Type*} (w : FreeSemigroup α) :
    wordLetters w = w.head :: w.tail := rfl

/-- The length $k \ge 1$ of a word in `FreeSemigroup α`. -/
def wordLength {α : Type*} (w : FreeSemigroup α) : ℕ :=
  w.tail.length + 1

/-- Definitional unfolding of `wordLength`. -/
lemma wordLength_def {α : Type*} (w : FreeSemigroup α) :
    wordLength w = w.tail.length + 1 := rfl

/-- `@[simp]` unfolding of `wordLength`. -/
@[simp, grind =]
lemma wordLength_eq_length_wordLetters {α : Type*} (w : FreeSemigroup α) :
    wordLength w = (wordLetters w).length := rfl

/-- Every word in `FreeSemigroup α` has positive length. -/
lemma wordLength_pos {α : Type*} (w : FreeSemigroup α) : 0 < wordLength w :=
  Nat.succ_pos _

/-- Evaluating a word in `FreeSemigroup M` inside a semigroup `M`. -/
def wordEval {M : Type*} [Semigroup M] (w : FreeSemigroup M) : M :=
  FreeSemigroup.lift id w

/-- Evaluation of a single-letter word `FreeSemigroup.of a` is `a`. -/
@[simp, grind =]
lemma wordEval_of {M : Type*} [Semigroup M] (a : M) :
    wordEval (FreeSemigroup.of a) = a := rfl

/-- Evaluation of a concatenated word `w₁ * w₂` is `wordEval w₁ * wordEval w₂`. -/
@[simp, grind =]
lemma wordEval_mul {M : Type*} [Semigroup M] (w₁ w₂ : FreeSemigroup M) :
    wordEval (w₁ * w₂) = wordEval w₁ * wordEval w₂ :=
  map_mul (FreeSemigroup.lift id) w₁ w₂

/-- Length of a concatenated word `w₁ * w₂`. -/
@[grind =]
lemma wordLength_mul {α : Type*} (w₁ w₂ : FreeSemigroup α) :
    wordLength (w₁ * w₂) = wordLength w₁ + wordLength w₂ := by
  simp [wordLength]
  omega

/-- Letters of `w₁ * w₂`. -/
@[simp, grind =]
lemma wordLetters_mul {α : Type*} (w₁ w₂ : FreeSemigroup α) :
    wordLetters (w₁ * w₂) = wordLetters w₁ ++ wordLetters w₂ := rfl

/-- Letters of `FreeSemigroup.of a`. -/
@[simp, grind =]
lemma wordLetters_of {α : Type*} (a : α) :
    wordLetters (FreeSemigroup.of a) = [a] := rfl

/-- Construct a word in `FreeSemigroup α` from a non-empty list. -/
def wordOfList {α : Type*} (l : List α) (hl : l ≠ []) : FreeSemigroup α :=
  match l, hl with
  | a :: t, _ => ⟨a, t⟩

/-- `wordLetters` of `wordOfList l hl` is `l`. -/
@[simp, grind =]
lemma wordLetters_wordOfList {α : Type*} (l : List α) (hl : l ≠ []) :
    wordLetters (wordOfList l hl) = l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a t => rfl

/-- `wordOfList` of `wordLetters w` is `w`. -/
@[simp, grind =]
lemma wordOfList_wordLetters {α : Type*} (w : FreeSemigroup α) :
    wordOfList (wordLetters w) (List.cons_ne_nil _ _) = w := rfl

/-- `wordEval` of `wordOfList l hl` equals `l.prod` in a monoid. -/
lemma wordEval_wordOfList {M : Type*} [Monoid M] (l : List M) (hl : l ≠ []) :
    wordEval (wordOfList l hl) = l.prod := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a t =>
    induction t generalizing a with
    | nil =>
      change FreeSemigroup.lift id (FreeSemigroup.of a) = [a].prod
      simp
    | cons b t ih =>
      have hmul : (⟨a, b :: t⟩ : FreeSemigroup M) =
          FreeSemigroup.of a * (⟨b, t⟩ : FreeSemigroup M) := rfl
      rw [wordOfList, hmul, wordEval_mul, wordEval_of]
      have hrec : wordEval (⟨b, t⟩ : FreeSemigroup M) = (b :: t).prod :=
        ih b (List.cons_ne_nil b t)
      simp [hrec]

/-- `wordEval w` equals `(wordLetters w).prod` in a monoid. -/
lemma wordEval_eq_prod_wordLetters {M : Type*} [Monoid M] (w : FreeSemigroup M) :
    wordEval w = (wordLetters w).prod := by
  have h := wordEval_wordOfList (wordLetters w) (List.cons_ne_nil _ _)
  simpa using h

section MonoidFactorizations

variable (M : Type*) [Monoid M]

/-- The set $\mathscr{Z}_M(x)$ of factorizations of $x \in M^\sharp$ into $\mid_M$-irreducible
elements (empty when $x \notin M^\sharp$). -/
def factorizations (x : M) : Set (FreeSemigroup M) :=
  {w : FreeSemigroup M |
    x ∈ nonUnitDivisors M ∧ (∀ a ∈ wordLetters w, IsPreorderIrreducible M a) ∧ wordEval w = x}

/-- The set $\mathscr{Z}_M^{\mathrm{at}}(x)$ of atomic factorizations of $x \in M^\sharp$ into
atoms (`Irreducible`). -/
def atomicFactorizations (x : M) : Set (FreeSemigroup M) :=
  {w : FreeSemigroup M |
    x ∈ nonUnitDivisors M ∧ (∀ a ∈ wordLetters w, Irreducible a) ∧ wordEval w = x}

/-- The set of lengths $\mathsf{L}_M(x) \subseteq \mathbb{N}$ of an element $x \in M$, with
$\mathsf{L}_M(1_M) := \{0\}$ and $\mathsf{L}_M(u) := \emptyset$ for non-identity unit-divisors. -/
noncomputable def lengthSet (x : M) : Set ℕ :=
  by
    classical
    exact if x = 1 then {0} else wordLength '' factorizations M x

/-- Definitional unfolding of `lengthSet`. -/
lemma lengthSet_def (x : M) [Decidable (x = 1)] :
    lengthSet M x = if x = 1 then {0} else wordLength '' factorizations M x := by
  unfold lengthSet
  split_ifs <;> rfl

/-- The set of atomic lengths $\mathsf{L}_M^{\mathrm{at}}(x) \subseteq \mathbb{N}$ of $x \in M$. -/
noncomputable def atomicLengthSet (x : M) : Set ℕ :=
  by
    classical
    exact if x = 1 then {0} else wordLength '' atomicFactorizations M x

/-- Equivalence of two words $w_1, w_2 \in \mathscr{F}^+(M)$ up to permutation and
$\simeq_M$-associatedness of letters. -/
def FactorizationEquiv (w₁ w₂ : FreeSemigroup M) : Prop :=
  ∃ (h : wordLength w₁ = wordLength w₂) (σ : Equiv.Perm (Fin (wordLength w₁))),
    ∀ i : Fin (wordLength w₁),
      TwoSidedAssoc M ((wordLetters w₁)[i.1])
        ((wordLetters w₂)[(σ i).1]'(by
          simp only [wordLength, wordLetters, List.length_cons] at h ⊢; omega))

/-- Strict sub-factorization relation: $w_1$ has strictly smaller length than $w_2$ and injects
into $w_2$ up to $\simeq_M$-associatedness of letters. -/
def StrictSubFactorization (w₁ w₂ : FreeSemigroup M) : Prop :=
  ∃ (hlt : wordLength w₁ < wordLength w₂) (τ : Fin (wordLength w₁) ↪ Fin (wordLength w₂)),
    ∀ i : Fin (wordLength w₁),
      TwoSidedAssoc M ((wordLetters w₁)[i.1]) ((wordLetters w₂)[(τ i).1])

/-- The set $\mathscr{Z}_M^{\mathsf{m}}(x)$ of minimal factorizations of $x \in M^\sharp$. -/
def minimalFactorizations (x : M) : Set (FreeSemigroup M) :=
  {w ∈ factorizations M x | ∀ w' ∈ factorizations M x, ¬StrictSubFactorization M w' w}

/-- The set $\mathscr{Z}_M^{\mathrm{at},\mathsf{m}}(x)$ of minimal atomic factorizations of
$x \in M^\sharp$. -/
def minimalAtomicFactorizations (x : M) : Set (FreeSemigroup M) :=
  {w ∈ atomicFactorizations M x |
    ∀ w' ∈ atomicFactorizations M x, ¬StrictSubFactorization M w' w}

/-- The set of minimal lengths $\mathsf{L}_M^{\mathsf{m}}(x) \subseteq \mathbb{N}$ of $x \in M$. -/
noncomputable def minimalLengthSet (x : M) : Set ℕ :=
  by
    classical
    exact if x = 1 then {0} else wordLength '' minimalFactorizations M x

/-- Definitional unfolding of `minimalLengthSet`. -/
lemma minimalLengthSet_def (x : M) [Decidable (x = 1)] :
    minimalLengthSet M x = if x = 1 then {0} else wordLength '' minimalFactorizations M x := by
  unfold minimalLengthSet
  split_ifs <;> rfl

/-- The set of minimal atomic lengths $\mathsf{L}_M^{\mathrm{at},\mathsf{m}}(x) \subseteq
\mathbb{N}$ of $x \in M$. -/
noncomputable def minimalAtomicLengthSet (x : M) : Set ℕ :=
  by
    classical
    exact if x = 1 then {0} else wordLength '' minimalAtomicFactorizations M x

/-- Definitional unfolding of `minimalAtomicLengthSet`. -/
lemma minimalAtomicLengthSet_def (x : M) [Decidable (x = 1)] :
    minimalAtomicLengthSet M x =
      if x = 1 then {0} else wordLength '' minimalAtomicFactorizations M x := by
  unfold minimalAtomicLengthSet
  split_ifs <;> rfl

/-- The system of lengths $\mathscr{L}(M) := \{\mathsf{L}_M(y) : y \in M\} \setminus
\{\emptyset\}$. -/
def systemOfLengths : Set (Set ℕ) :=
  {L : Set ℕ | ∃ y : M, L = lengthSet M y} \ {∅}

/-- Definitional unfolding of `systemOfLengths`. -/
lemma systemOfLengths_def :
    systemOfLengths M = {L : Set ℕ | ∃ y : M, L = lengthSet M y} \ {∅} := rfl

/-- The system of minimal lengths $\mathscr{L}^{\mathsf{m}}(M) :=
\{\mathsf{L}_M^{\mathsf{m}}(y) : y \in M\} \setminus \{\emptyset\}$. -/
def systemOfMinimalLengths : Set (Set ℕ) :=
  {L : Set ℕ | ∃ y : M, L = minimalLengthSet M y} \ {∅}

variable {M}

/-- Every minimal factorization is a factorization. -/
lemma minimalFactorizations_subset_factorizations (x : M) :
    minimalFactorizations M x ⊆ factorizations M x :=
  fun _ hw ↦ hw.1

/-- Every minimal length is a length. -/
lemma minimalLengthSet_subset_lengthSet (x : M) :
    minimalLengthSet M x ⊆ lengthSet M x := by
  classical
  by_cases hx : x = 1
  · subst hx
    simp [minimalLengthSet, lengthSet]
  · simp only [minimalLengthSet, lengthSet, hx, ↓reduceIte]
    exact Set.image_mono (minimalFactorizations_subset_factorizations x)

/-- Length set of `1 : M` is `{0}`. -/
@[simp, grind =]
lemma lengthSet_one : lengthSet M (1 : M) = {0} := by
  classical
  simp [lengthSet]

/-- Minimal length set of `1 : M` is `{0}`. -/
@[simp, grind =]
lemma minimalLengthSet_one : minimalLengthSet M (1 : M) = {0} := by
  classical
  simp [minimalLengthSet]

/-- An element has a factorization iff it has a minimal factorization (by well-ordering on word
length). -/
theorem factorizations_nonempty_iff_minimalFactorizations_nonempty (x : M) :
    (factorizations M x).Nonempty ↔ (minimalFactorizations M x).Nonempty := by
  refine ⟨fun hne ↦ ?_, fun hne ↦ hne.mono (minimalFactorizations_subset_factorizations x)⟩
  classical
  let P : ℕ → Prop := fun n ↦ ∃ w ∈ factorizations M x, wordLength w = n
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨wordLength w, w, hw, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨w₀, hw₀, hlen₀⟩ := Nat.find_spec hex
  refine ⟨w₀, hw₀, fun w' hw' hsub ↦ ?_⟩
  obtain ⟨hlt, _, _⟩ := hsub
  rw [hlen₀] at hlt
  exact Nat.find_min hex hlt ⟨w', hw', rfl⟩

/-- If `0 ∈ lengthSet M y`, then `y = 1`. -/
lemma eq_one_of_zero_mem_lengthSet {y : M} (h0 : 0 ∈ lengthSet M y) : y = 1 := by
  classical
  by_cases hy : y = 1
  · exact hy
  · simp only [lengthSet, hy, ↓reduceIte, Set.mem_image] at h0
    obtain ⟨w, _, hwlen⟩ := h0
    exact False.elim ((wordLength_pos w).ne' hwlen)

end MonoidFactorizations

end FactorizationsAndLengths

end Papers.arxiv_2602_15754
