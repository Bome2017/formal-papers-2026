module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Preliminaries: Subset-Sum Designs and Character Theory of Finite Abelian Groups

This module formalizes Section 1 and Subsection 2.1 of Liu, Tang, Fan, and Zhou
(`arXiv:2607.24426`), establishing subset-sum counts `N(U, k, x)`, subset-sum block families
`subsetSumBlocks`, general and nontrivial `t`-`(v, k, l)` block designs (bridged to
`Finset.IsTDesign` and `Finset.IsBIBD`), and character theory on finite additive abelian groups `G`
via `CharGroup G := Multiplicative G →* ℂˣ`.

## Main declarations

- `subsetSumCount`, `subsetSumBlocks`, `IsBlockDesign`, `IsNontrivialBlockDesign`: subset-sum
  enumeration, block families, and block design predicates (allowing `l = 0` for general block
  designs and requiring `t < k < v` with `0 < l` for nontrivial designs).
- `isTDesign_iff_isBlockDesign_and_pos`, `isBIBD_iff_isBlockDesign_and_pos`,
  `IsBlockDesign.isBlockDesign_one_of_two`: exact equivalence with `Finset.IsTDesign` and
  `Finset.IsBIBD` when `0 < l`, plus `2`-design to `1`-design reduction covering `l = 0`.
- `CharGroup`, `charVal`, `sum_charVal_group`, `sum_charVal_charGroup`: character group
  `Multiplicative G →* ℂˣ`, complex character evaluation, and row/column orthogonality.
- `charAnnihilator`, `card_mul_card_charAnnihilator`, `sum_charVal_subgroup`: character
  annihilators `H⊥`, index-cardinality identity `|H| * |H⊥| = |G|`, and subgroup orthogonality.
- `fourierTransform`, `fourier_inversion`, `const_iff_fourierTransform_eq_zero`: discrete Fourier
  transform, inversion formula, and constancy criterion.
- `prod_one_sub_charVal_X`, `subsetSumCount_eq_sum_charVal`, `subsetSumCount_univ_eq_sum_charVal`:
  the cyclotomic product identity `∏_{g ∈ G} (1 - χ(g) Z) = (1 - Z^d)^{n/d}` and the character-sum
  formulas for `N(U, k, x)` and `N(G, k, x)`.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`):
  - Section 1 (`N(U, k, x)`, `\mathcal{B}_k^x`, `t`-`(n, k, \lambda)` block design and nontrivial
    design): `subsetSumCount`, `subsetSumBlocks`, `IsBlockDesign`, `IsNontrivialBlockDesign`,
    `isTDesign_iff_isBlockDesign_and_pos`, `isBIBD_iff_isBlockDesign_and_pos`.
  - Equation `\eqref{eq:character-orthogonality}`: `sum_charVal_group`, `sum_charVal_charGroup`.
  - Equation `\eqref{eq:subgroup-orthogonality}`: `charAnnihilator`,
    `card_mul_card_charAnnihilator`, `sum_charVal_subgroup`.
  - Subsection 2.1 (Fourier transform, inversion, constancy): `fourierTransform`,
    `fourier_inversion`, `const_iff_fourierTransform_eq_zero`.
  - Lemma `\label{lem:product-identity}`: `prod_one_sub_charVal_X`.
  - Lemma `\label{lem:subset-sum-fourier}` (Equations `\eqref{eq:subset-sum-character-formula}`,
    `\eqref{eq:group-subset-sum-character-formula}`, `\eqref{eq:subset-product-identity}`):
    `prod_one_add_charVal_X`, `subsetSumCount_eq_sum_charVal`, `subsetSumCount_univ_eq_sum_charVal`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Subset-Sum Counts and Block Designs -/

section SubsetSumsAndDesigns

/-- Number `N(U, k, x)` of `k`-element subsets of `U` whose elements sum to `x`. -/
noncomputable def subsetSumCount {G : Type*} [AddCommMonoid G] (U : Finset G) (k : ℕ) (x : G) :
    ℕ :=
  by classical exact ((U.powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = x)).card

/-- Definitional unfolding of `subsetSumCount` without requiring `[DecidableEq G]`. -/
lemma subsetSumCount_def {G : Type*} [AddCommMonoid G] (U : Finset G) (k : ℕ) (x : G) :
    subsetSumCount U k x =
      (by classical exact ((U.powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = x)).card) := rfl

/-- Explicit formula for `subsetSumCount` using `[DecidableEq G]`. -/
@[simp, grind =]
lemma subsetSumCount_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (U : Finset G) (k : ℕ) (x : G) :
    subsetSumCount U k x = ((U.powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = x)).card := by
  rw [subsetSumCount_def]; congr!

/-- The family `ℬ_k^x` of all `k`-element subsets of a finite additive monoid `G` summing to `x`. -/
noncomputable def subsetSumBlocks (G : Type*) [Fintype G] [AddCommMonoid G] (k : ℕ) (x : G) :
    Finset (Finset G) :=
  by classical exact (Finset.univ.powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = x)

/-- Definitional unfolding of `subsetSumBlocks` without requiring `[DecidableEq G]`. -/
lemma subsetSumBlocks_def (G : Type*) [Fintype G] [AddCommMonoid G] (k : ℕ) (x : G) :
    subsetSumBlocks G k x =
      (by classical exact (Finset.univ.powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = x)) := rfl

/-- Membership characterization for `subsetSumBlocks G k x`. -/
@[simp, grind =]
lemma mem_subsetSumBlocks {G : Type*} [Fintype G] [AddCommMonoid G]
    {k : ℕ} {x : G} {S : Finset G} :
    S ∈ subsetSumBlocks G k x ↔ S.card = k ∧ ∑ g ∈ S, g = x := by
  classical
  rw [subsetSumBlocks_def, Finset.mem_filter, Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

/-- The cardinality of `subsetSumBlocks G k x` equals `subsetSumCount Finset.univ k x`. -/
@[simp]
lemma card_subsetSumBlocks (G : Type*) [Fintype G] [AddCommMonoid G] (k : ℕ) (x : G) :
    (subsetSumBlocks G k x).card = subsetSumCount Finset.univ k x := by
  classical
  rw [subsetSumBlocks_def, subsetSumCount_eq]

/-- A finite family `B : Finset (Finset V)` on a `v`-element type `V` is a `t`-`(v, k, l)` *block
design* (`IsBlockDesign`) if every block `β ∈ B` has size `k` and every `t`-subset `T ⊆ V` is
contained in `l` blocks of `B` (allowing `l = 0`). -/
def IsBlockDesign {V : Type*} [Fintype V] (t v k l : ℕ) (B : Finset (Finset V)) : Prop :=
  Fintype.card V = v ∧ (∀ β ∈ B, β.card = k) ∧
    ∀ T : Finset V, T.card = t → (by classical exact (B.filter (T ⊆ ·)).card) = l

/-- Definitional unfolding of `IsBlockDesign` without requiring `[DecidableEq V]`. -/
lemma isBlockDesign_def {V : Type*} [Fintype V] (t v k l : ℕ) (B : Finset (Finset V)) :
    IsBlockDesign t v k l B ↔
      Fintype.card V = v ∧ (∀ β ∈ B, β.card = k) ∧
        ∀ T : Finset V, T.card = t → (by classical exact (B.filter (T ⊆ ·)).card) = l := Iff.rfl

/-- Explicit characterization of `IsBlockDesign` using `[DecidableEq V]`. -/
@[simp, grind =]
lemma isBlockDesign_iff {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} :
    IsBlockDesign t v k l B ↔
      Fintype.card V = v ∧ (∀ β ∈ B, β.card = k) ∧
        ∀ T : Finset V, T.card = t → (B.filter (T ⊆ ·)).card = l := by
  rw [isBlockDesign_def]; congr!

/-- A `t`-`(v, k, l)` block design is *nontrivial* (`IsNontrivialBlockDesign`) if `t < k`, `k < v`,
and `0 < l`. -/
def IsNontrivialBlockDesign {V : Type*} [Fintype V] (t v k l : ℕ) (B : Finset (Finset V)) :
    Prop :=
  IsBlockDesign t v k l B ∧ t < k ∧ k < v ∧ 0 < l

/-- Definitional unfolding of `IsNontrivialBlockDesign`. -/
lemma isNontrivialBlockDesign_def {V : Type*} [Fintype V] (t v k l : ℕ) (B : Finset (Finset V)) :
    IsNontrivialBlockDesign t v k l B ↔ IsBlockDesign t v k l B ∧ t < k ∧ k < v ∧ 0 < l :=
  Iff.rfl

/-- `Finset.IsTDesign t v k l B` is equivalent to `IsBlockDesign t v k l B ∧ 0 < l`. -/
theorem isTDesign_iff_isBlockDesign_and_pos {V : Type*} [Fintype V]
    {t v k l : ℕ} {B : Finset (Finset V)} :
    B.IsTDesign t v k l ↔ IsBlockDesign t v k l B ∧ 0 < l := by
  classical
  rw [Finset.isTDesign_iff, isBlockDesign_iff]
  exact ⟨fun ⟨hv, hl, hk, hT⟩ ↦ ⟨⟨hv, hk, hT⟩, hl⟩, fun ⟨⟨hv, hk, hT⟩, hl⟩ ↦ ⟨hv, hl, hk, hT⟩⟩

/-- `Finset.IsBIBD v k l B` is equivalent to `IsBlockDesign 2 v k l B ∧ 0 < l`. -/
theorem isBIBD_iff_isBlockDesign_and_pos {V : Type*} [Fintype V]
    {v k l : ℕ} {B : Finset (Finset V)} :
    B.IsBIBD v k l ↔ IsBlockDesign 2 v k l B ∧ 0 < l := by
  rw [Finset.isBIBD_def, isTDesign_iff_isBlockDesign_and_pos]

/-- Every `IsBlockDesign` with `0 < l` is a `Finset.IsTDesign`. -/
lemma IsBlockDesign.isTDesign {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : IsBlockDesign t v k l B) (hl : 0 < l) : B.IsTDesign t v k l :=
  isTDesign_iff_isBlockDesign_and_pos.mpr ⟨hB, hl⟩

/-- Every `IsBlockDesign 2 v k l B` with `0 < l` is a `Finset.IsBIBD`. -/
lemma IsBlockDesign.isBIBD {V : Type*} [Fintype V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : IsBlockDesign 2 v k l B) (hl : 0 < l) : B.IsBIBD v k l :=
  isBIBD_iff_isBlockDesign_and_pos.mpr ⟨hB, hl⟩

/-- Every nontrivial block design is a `Finset.IsTDesign`. -/
lemma IsNontrivialBlockDesign.isTDesign {V : Type*} [Fintype V]
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : IsNontrivialBlockDesign t v k l B) :
    B.IsTDesign t v k l :=
  hB.1.isTDesign hB.2.2.2

/-- Every nontrivial `2`-block design is a `Finset.IsBIBD`. -/
lemma IsNontrivialBlockDesign.isBIBD {V : Type*} [Fintype V]
    {v k l : ℕ} {B : Finset (Finset V)} (hB : IsNontrivialBlockDesign 2 v k l B) :
    B.IsBIBD v k l :=
  hB.1.isBIBD hB.2.2.2

/-- Any `2`-`(v, k, l)` block design with `2 ≤ k ≤ v` (including `l = 0`) is a `1`-`(v, k, r)`
block design with `r * (k - 1) = (v - 1) * l`. -/
theorem IsBlockDesign.isBlockDesign_one_of_two {V : Type*} [Fintype V]
    {v k l : ℕ} {B : Finset (Finset V)} (hB : IsBlockDesign 2 v k l B)
    (hk2 : 2 ≤ k) (hkv : k ≤ v) :
    ∃ r : ℕ, IsBlockDesign 1 v k r B ∧ r * (k - 1) = (v - 1) * l := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hB_empty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro β hβ
      have hcardβ : 2 ≤ β.card := (hB.2.1 β hβ).symm ▸ hk2
      obtain ⟨T, hTβ, hT2⟩ := Finset.exists_subset_card_eq hcardβ
      have hcnt := (isBlockDesign_iff.mp hB).2.2 T hT2
      have hpos : 0 < (B.filter (T ⊆ ·)).card :=
        Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hTβ⟩⟩
      omega
    refine ⟨0, ?_, by simp⟩
    rw [hB_empty, isBlockDesign_iff]
    exact ⟨hB.1, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ by simp⟩
  · have hT : B.IsTDesign 2 v k l := hB.isTDesign hl
    have hr := hT.isTDesign_one (by omega) hk2 hkv
    refine ⟨l * (v - 1).choose 1 / (k - 1).choose 1,
      (isTDesign_iff_isBlockDesign_and_pos.mp hr).1, ?_⟩
    have hmul : (k - 1).choose 1 ∣ l * (v - 1).choose 1 :=
      hT.choose_dvd_mul_choose (s := 1) (by omega) (by omega)
    have hdiv := Nat.div_mul_cancel hmul
    simpa [Nat.choose_one_right, mul_comm] using hdiv

end SubsetSumsAndDesigns

/-! ### 2. Characters, Orthogonality, and Fourier Inversion -/

section Characters

/-- The character group `Ĝ = Hom(G, ℂˣ)` of an additive commutative group `G`. -/
abbrev CharGroup (G : Type*) [AddCommGroup G] := Multiplicative G →* ℂˣ

/-- Complex value `χ(g) ∈ ℂ` of a character `χ : CharGroup G` at `g : G`. -/
def charVal {G : Type*} [AddCommGroup G] (χ : CharGroup G) (g : G) : ℂ :=
  ((χ (Multiplicative.ofAdd g) : ℂˣ) : ℂ)

/-- Definitional unfolding of `charVal`. -/
lemma charVal_def {G : Type*} [AddCommGroup G] (χ : CharGroup G) (g : G) :
    charVal χ g = ((χ (Multiplicative.ofAdd g) : ℂˣ) : ℂ) := rfl

section BasicProps

variable {G : Type*} [AddCommGroup G]

@[simp, grind =]
lemma charVal_zero (χ : CharGroup G) : charVal χ 0 = 1 := by
  simp [charVal_def]

@[simp, grind =]
lemma charVal_add (χ : CharGroup G) (g h : G) :
    charVal χ (g + h) = charVal χ g * charVal χ h := by
  simp [charVal_def, ofAdd_add]

@[simp, grind =]
lemma charVal_neg (χ : CharGroup G) (g : G) :
    charVal χ (-g) = (charVal χ g)⁻¹ := by
  simp [charVal_def, ofAdd_neg]

@[simp, grind =]
lemma charVal_sub (χ : CharGroup G) (g h : G) :
    charVal χ (g - h) = charVal χ g * (charVal χ h)⁻¹ := by
  rw [sub_eq_add_neg, charVal_add, charVal_neg]

@[simp, grind =]
lemma charVal_nsmul (χ : CharGroup G) (n : ℕ) (g : G) :
    charVal χ (n • g) = charVal χ g ^ n := by
  simp [charVal_def, ofAdd_nsmul]

@[simp, grind =]
lemma one_charVal (g : G) : charVal (1 : CharGroup G) g = 1 := by
  simp [charVal_def]

@[simp, grind =]
lemma mul_charVal (χ ψ : CharGroup G) (g : G) :
    charVal (χ * ψ) g = charVal χ g * charVal ψ g := by
  simp [charVal_def]

@[simp, grind =]
lemma inv_charVal (χ : CharGroup G) (g : G) :
    charVal χ⁻¹ g = (charVal χ g)⁻¹ := by
  simp [charVal_def]

@[simp, grind =]
lemma pow_charVal (χ : CharGroup G) (n : ℕ) (g : G) :
    charVal (χ ^ n) g = charVal χ g ^ n := by
  simp [charVal_def]

lemma charVal_ne_zero (χ : CharGroup G) (g : G) : charVal χ g ≠ 0 :=
  Units.ne_zero _

/-- The annihilator `H⊥ = {g ∈ G | ∀ χ ∈ H, χ(g) = 1}` of a subgroup `H ≤ Ĝ`. -/
def charAnnihilator (H : Subgroup (CharGroup G)) : AddSubgroup G where
  carrier := {g : G | ∀ χ ∈ H, charVal χ g = 1}
  zero_mem' χ _ := charVal_zero χ
  add_mem' {a b} ha hb χ hχ := by rw [charVal_add, ha χ hχ, hb χ hχ, mul_one]
  neg_mem' {a} ha χ hχ := by rw [charVal_neg, ha χ hχ, inv_one]

/-- Membership characterization for `charAnnihilator H`. -/
@[simp, grind =]
lemma mem_charAnnihilator_iff {H : Subgroup (CharGroup G)} {g : G} :
    g ∈ charAnnihilator H ↔ ∀ χ ∈ H, charVal χ g = 1 := Iff.rfl

/-- Product expansion `∏_{g ∈ U} (1 + χ(g) Z) = ∑_{S ⊆ U} χ(∑_{g ∈ S} g) Z^{|S|}`. -/
theorem prod_one_add_charVal_X (U : Finset G) (χ : CharGroup G) :
    ∏ g ∈ U, (1 + Polynomial.C (charVal χ g) * Polynomial.X) =
      ∑ S ∈ U.powerset, Polynomial.C (charVal χ (∑ g ∈ S, g)) * Polynomial.X ^ S.card := by
  classical
  have hprod (T : Finset G) : ∏ g ∈ T, charVal χ g = charVal χ (∑ g ∈ T, g) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, charVal_add, ih]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, hprod S]

/-- Subgroup character orthogonality: `∑_{χ ∈ H} χ(g)` is `|H|` if `g ∈ H⊥` and `0` otherwise. -/
theorem sum_charVal_subgroup (H : Subgroup (CharGroup G)) [Fintype H] (g : G) :
    ∑ χ : H, charVal χ.1 g =
      by classical exact if g ∈ charAnnihilator H then (Fintype.card H : ℂ) else 0 := by
  classical
  split_ifs with hg
  · have hconst : ∀ χ : H, charVal χ.1 g = 1 := fun χ ↦ hg χ.1 χ.2
    simp [hconst]
  · rw [mem_charAnnihilator_iff] at hg
    push Not at hg
    obtain ⟨χ₀, hχ₀H, hχ₀ne⟩ := hg
    have hmul : charVal χ₀ g * ∑ χ : H, charVal χ.1 g =
        ∑ χ : H, charVal χ.1 g := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun χ _ ↦ (⟨χ₀ * χ.1, H.mul_mem hχ₀H χ.2⟩ : H))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (mul_left_cancel (Subtype.mk.inj h)))
        (fun χ _ ↦ ⟨⟨χ₀⁻¹ * χ.1, H.mul_mem (H.inv_mem hχ₀H) χ.2⟩,
          Finset.mem_univ _, by ext; simp⟩)
        (fun χ _ ↦ (mul_charVal χ₀ χ.1 g).symm)
    have hsub : (charVal χ₀ g - 1) * ∑ χ : H, charVal χ.1 g = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hχ₀ne)

end BasicProps

section FiniteOnlyProps

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every character value on a finite additive abelian group has complex norm `1`. -/
@[simp]
lemma norm_charVal (χ : CharGroup G) (g : G) : ‖charVal χ g‖ = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hpow : (charVal χ g) ^ Fintype.card G = 1 := by
    rw [← charVal_nsmul, card_nsmul_eq_zero, charVal_zero]
  have hnorm_pow : ‖charVal χ g‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow

/-- Complex conjugation on `charVal χ g` agrees with negation of the group element. -/
@[simp]
lemma star_charVal (χ : CharGroup G) (g : G) :
    starRingEnd ℂ (charVal χ g) = charVal χ (-g) := by
  rw [charVal_neg, Complex.inv_eq_conj (norm_charVal χ g)]

private lemma exponent_multiplicative_ne_zero :
    Monoid.exponent (Multiplicative G) ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hpos : 0 < Fintype.card (Multiplicative G) := Fintype.card_pos
  have hdvd : Monoid.exponent (Multiplicative G) ∣ Fintype.card (Multiplicative G) :=
    Group.exponent_dvd_card
  exact ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) (hn : n ≠ 0) :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n hn⟩
  cyc := by
    have : NeZero n := ⟨hn⟩
    refine isCyclic_of_injective_ringHom
      ((Units.coeHom ℂ).comp (rootsOfUnity n ℂ).subtype)
      (fun a b h ↦ Subtype.ext (Units.ext h))

private lemma hasEnoughRootsOfUnity_complex_exponent :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative G)) :=
  hasEnoughRootsOfUnity_complex _ exponent_multiplicative_ne_zero

private lemma card_range_eq_orderOf (χ : CharGroup G) :
    Nat.card χ.range = orderOf χ := by
  have hfin : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  have hcyc : IsCyclic χ.range :=
    isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp χ.range.subtype)
      (fun a b h ↦ Subtype.ext (Units.ext h))
  obtain ⟨⟨u, hu⟩, hgen⟩ := hcyc.exists_generator
  have hcard : Nat.card χ.range = orderOf u := by
    have htop : Subgroup.zpowers (⟨u, hu⟩ : χ.range) = ⊤ := by ext x; simp [hgen x]
    rw [← Nat.card_zpowers u, ← Nat.card_congr Subgroup.topEquiv.toEquiv, ← htop]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : Subgroup.zpowers (⟨u, hu⟩ : χ.range) ↦
        (⟨x.1.1, by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
          exact ⟨k, by simpa using congrArg Subtype.val hk⟩⟩ : Subgroup.zpowers u))
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun y ↦ ?_⟩)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.2
    exact ⟨⟨⟨u, hu⟩ ^ k, ⟨k, rfl⟩⟩, Subtype.ext (by simpa using hk)⟩
  rw [hcard]
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  constructor
  · intro hn
    refine MonoidHom.ext fun x : Multiplicative G ↦ ?_
    obtain ⟨k, hk⟩ := hgen ⟨χ x, ⟨x, rfl⟩⟩
    have hkx : u ^ k = χ x := congrArg Subtype.val hk
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← hkx, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
  · intro hn
    obtain ⟨x, hx⟩ := hu
    rw [← hx, ← MonoidHom.pow_apply, hn, MonoidHom.one_apply]

end FiniteOnlyProps

section FintypeProps

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The character group `CharGroup G` has the same cardinality as `G`. -/
@[simp]
theorem card_charGroup : Fintype.card (CharGroup G) = Fintype.card G := by
  have := hasEnoughRootsOfUnity_complex_exponent (G := G)
  simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ

/-- Row orthogonality of characters: `∑_{g ∈ G} χ(g)` is `|G|` if `χ = 1` and `0` otherwise. -/
theorem sum_charVal_group [DecidableEq (CharGroup G)] (χ : CharGroup G) :
    ∑ g : G, charVal χ g = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with hχ
  · subst hχ
    simp
  · have hsum : ∑ x : Multiplicative G, ((χ x : ℂˣ) : ℂ) = 0 :=
      sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) fun h ↦
        hχ (MonoidHom.ext fun x ↦ Units.ext (DFunLike.congr_fun h x))
    have hbij : ∑ g : G, charVal χ g = ∑ x : Multiplicative G, ((χ x : ℂˣ) : ℂ) :=
      Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ ↦ rfl
    rw [hbij, hsum]

/-- Column orthogonality of characters: `∑_{χ ∈ Ĝ} χ(g)` is `|G|` if `g = 0` and `0` otherwise. -/
theorem sum_charVal_charGroup [DecidableEq G] (g : G) :
    ∑ χ : CharGroup G, charVal χ g = if g = 0 then (Fintype.card G : ℂ) else 0 := by
  have := hasEnoughRootsOfUnity_complex_exponent (G := G)
  have h := CommGroup.sum_monoidHom_apply_eq_ite (G := Multiplicative G) (M := ℂ)
    (Multiplicative.ofAdd g)
  simp only [charVal_def, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ofAdd_eq_one] at h ⊢
  exact h

/-- Shifted column orthogonality: `∑_{χ ∈ Ĝ} χ(x - y)` is `|G|` if `x = y` and `0` otherwise. -/
theorem sum_charVal_sub_charGroup [DecidableEq G] (x y : G) :
    ∑ χ : CharGroup G, charVal χ (x - y) = if x = y then (Fintype.card G : ℂ) else 0 := by
  rw [sum_charVal_charGroup]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp [hxy, hsub]

/-- Product formula `|H| * |H⊥| = |G|` for any subgroup `H ≤ Ĝ`. -/
theorem card_mul_card_charAnnihilator (H : Subgroup (CharGroup G))
    [Fintype H] [Fintype (charAnnihilator H)] :
    Fintype.card H * Fintype.card (charAnnihilator H) = Fintype.card G := by
  classical
  have := hasEnoughRootsOfUnity_complex_exponent (G := G)
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative G) ℂ
  let K : Subgroup (Multiplicative G) := e.symm (OrderDual.toDual H)
  have heK : e K = OrderDual.toDual H := e.apply_symm_apply _
  have hcardH : Nat.card H = Nat.card (Multiplicative G ⧸ K) := by
    have h1 := CommGroup.card_subgroupOrderIsoSubgroupMonoidHom (G := Multiplicative G) (M := ℂ) K
    rw [heK] at h1
    exact h1
  have hbij : Function.Bijective (fun x : K ↦ (⟨Multiplicative.toAdd x.1, by
      intro χ hχ
      have hx : ∀ φ ∈ H, φ x.1 = 1 :=
        (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff
          (G := Multiplicative G) (M := ℂ) H x.1).mp x.2
      exact Units.val_eq_one.mpr (hx χ hχ)⟩ : charAnnihilator H)) := by
    refine ⟨fun a b h ↦ Subtype.ext (Multiplicative.toAdd.injective (Subtype.mk.inj h)), ?_⟩
    rintro ⟨g, hg⟩
    refine ⟨⟨Multiplicative.ofAdd g, ?_⟩, rfl⟩
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff
      (G := Multiplicative G) (M := ℂ) H (Multiplicative.ofAdd g)]
    exact fun χ hχ ↦ Units.ext (hg χ hχ)
  have hcardK : Nat.card K = Fintype.card (charAnnihilator H) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hbij]
  have hlagrange := Subgroup.card_mul_index K
  rw [Subgroup.index_eq_card, ← hcardH, hcardK, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, mul_comm] at hlagrange
  exact hlagrange

/-- Discrete Fourier transform `f̂(χ) = ∑_{g ∈ G} f(g) χ(g)` of a function `f : G → ℂ`. -/
def fourierTransform (f : G → ℂ) (χ : CharGroup G) : ℂ :=
  ∑ g : G, f g * charVal χ g

/-- Definitional unfolding of `fourierTransform`. -/
lemma fourierTransform_def (f : G → ℂ) (χ : CharGroup G) :
    fourierTransform f χ = ∑ g : G, f g * charVal χ g := rfl

/-- Fourier inversion formula `f(g) = |G|⁻¹ ∑_{χ ∈ Ĝ} f̂(χ) χ(-g)`. -/
theorem fourier_inversion (f : G → ℂ) (g : G) :
    f g = (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G, fourierTransform f χ * charVal χ (-g) := by
  classical
  have hswap : ∑ χ : CharGroup G, fourierTransform f χ * charVal χ (-g) =
      ∑ y : G, f y * ∑ χ : CharGroup G, charVal χ (y - g) := by
    simp_rw [fourierTransform_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [mul_assoc, ← charVal_add, sub_eq_add_neg]
  rw [hswap]
  have hsingle : ∑ y : G, f y * ∑ χ : CharGroup G, charVal χ (y - g) =
      f g * (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro y _ hyg
      rw [sum_charVal_sub_charGroup, ite_eq_right_iff.mpr (fun h ↦ absurd h hyg), mul_zero]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  rw [hsingle, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]

/-- A function `f : G → ℂ` is constant if and only if `f̂(χ) = 0` for all `χ ≠ 1`. -/
theorem const_iff_fourierTransform_eq_zero (f : G → ℂ) :
    (∀ g h : G, f g = f h) ↔ ∀ χ : CharGroup G, χ ≠ 1 → fourierTransform f χ = 0 := by
  classical
  refine ⟨fun hconst χ hχ ↦ ?_, fun hzero g h ↦ ?_⟩
  · rw [fourierTransform_def]
    have hfg : ∀ g : G, f g = f 0 := fun g ↦ hconst g 0
    simp_rw [hfg, ← Finset.mul_sum, sum_charVal_group,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hχ), mul_zero]
  · rw [fourier_inversion f g, fourier_inversion f h]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    by_cases hχ : χ = 1
    · subst hχ; simp
    · simp [hzero χ hχ]

/-! ### 3. Cyclotomic Product Identity and Subset-Sum Character Formulas -/

private lemma prod_nthRoots_one_sub_X (d : ℕ) (hd : 0 < d) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), (1 - Polynomial.C ζ * Polynomial.X) =
      1 - Polynomial.X ^ d := by
  have := hasEnoughRootsOfUnity_complex d hd.ne'
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ d
  have hprod := Polynomial.X_pow_sub_one_eq_prod hd hζ₀
  have hcard : (Polynomial.nthRootsFinset d (1 : ℂ)).card = d := by
    have hdeg := congrArg Polynomial.natDegree hprod
    have h1 : (Polynomial.X ^ d - (1 : Polynomial ℂ)).natDegree = d := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    have h2 : (∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ),
        (Polynomial.X - Polynomial.C ζ)).natDegree =
          (Polynomial.nthRootsFinset d (1 : ℂ)).card := by
      rw [Polynomial.natDegree_prod_of_monic (h := fun ζ _ ↦ Polynomial.monic_X_sub_C ζ)]
      simp
    rw [h1, h2] at hdeg
    exact hdeg.symm
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  by_cases hz : z = 0
  · subst hz
    simp [hd.ne']
  · have hterm : ∀ ζ : ℂ, 1 - ζ * z = z * (z⁻¹ - ζ) := fun ζ ↦ by
      field_simp [hz]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have heval := congrArg (Polynomial.eval z⁻¹) hprod
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    rw [← heval, inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero d hz), mul_one]

/-- Lemma 2.1 (`lem:product-identity`): for `χ ∈ Ĝ` of order `d`,
`∏_{g ∈ G} (1 - χ(g) Z) = (1 - Z^d)^{|G| / d}`. -/
theorem prod_one_sub_charVal_X (χ : CharGroup G) :
    ∏ g : G, (1 - Polynomial.C (charVal χ g) * Polynomial.X) =
      (1 - Polynomial.X ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
  classical
  let f : G → ℂˣ := fun g ↦ χ (Multiplicative.ofAdd g)
  let s : Finset ℂˣ := Finset.univ.image f
  have hfibre : ∀ u ∈ s,
      (Finset.univ.filter (fun g : G ↦ f g = u)).card = Fintype.card G / orderOf χ := by
    intro u hu
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hu
    let x₀ : Multiplicative G := Multiplicative.ofAdd g₀
    have hcard_fibre : (Finset.univ.filter (fun g : G ↦ f g = f g₀)).card = Nat.card χ.ker := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Eq.symm (Finset.card_bij (fun k _ ↦ Multiplicative.toAdd (x₀ * k.1))
        (fun k _ ↦ ?_) (fun a _ b _ h ↦ ?_) (fun g hg ↦ ?_))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, ofAdd_toAdd, map_mul,
          MonoidHom.mem_ker.mp k.2, mul_one, x₀]
      · exact Subtype.ext (mul_left_cancel (Multiplicative.toAdd.injective h))
      · have hg' : f g = f g₀ := (Finset.mem_filter.mp hg).2
        refine ⟨⟨x₀⁻¹ * Multiplicative.ofAdd g, ?_⟩, Finset.mem_univ _, by simp⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        change (f g₀)⁻¹ * f g = 1
        rw [hg', inv_mul_cancel]
    have hlag : Nat.card χ.ker * Nat.card χ.range = Fintype.card G := by
      have h1 := Subgroup.card_mul_index χ.ker
      have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv
      rw [Subgroup.index_eq_card, h2] at h1
      simpa [Nat.card_eq_fintype_card] using h1
    rw [hcard_fibre, ← hlag, card_range_eq_orderOf χ,
      Nat.mul_div_cancel _ (orderOf_pos χ)]
  have hgroup : ∏ g : G, (1 - Polynomial.C (charVal χ g) * Polynomial.X) =
      ∏ u ∈ s,
        (1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X) ^ (Fintype.card G / orderOf χ) := by
    have hpart : ∀ g ∈ (Finset.univ : Finset G), f g ∈ s := fun g _ ↦
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
    rw [← Finset.prod_fiberwise_of_maps_to hpart
      (fun g ↦ 1 - Polynomial.C (charVal χ g) * Polynomial.X)]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hcongr : ∀ g ∈ Finset.univ.filter (fun g : G ↦ f g = u),
        1 - Polynomial.C (charVal χ g) * Polynomial.X =
          1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X := by
      intro g hg
      have hfg : f g = u := (Finset.mem_filter.mp hg).2
      simp only [charVal_def, ← hfg, f]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hfibre u hu]
  have hscard : s.card = orderOf χ := by
    have hfin : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
    let _ : Fintype χ.range := Fintype.ofFinite _
    rw [← card_range_eq_orderOf χ, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun u hu ↦ (⟨u, by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨Multiplicative.ofAdd g, rfl⟩⟩ : χ.range))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨u, x, hx⟩ _ ↦ ⟨u, Finset.mem_image.mpr
        ⟨Multiplicative.toAdd x, Finset.mem_univ _, by simpa [f] using hx⟩, rfl⟩)
  have hrange_eq : s.image (fun u : ℂˣ ↦ (u : ℂ)) =
      Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset (orderOf_pos χ)]
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hu
      simp only [f, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
        MonoidHom.one_apply, Units.val_one]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Units.ext h), hscard]
      have := hasEnoughRootsOfUnity_complex (orderOf χ) (orderOf_pos χ).ne'
      obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (orderOf χ)
      have hprod := Polynomial.X_pow_sub_one_eq_prod (orderOf_pos χ) hζ₀
      have hdeg := congrArg Polynomial.natDegree hprod
      have h1 : (Polynomial.X ^ orderOf χ - (1 : Polynomial ℂ)).natDegree = orderOf χ := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      have h2 : (∏ ζ ∈ Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ),
          (Polynomial.X - Polynomial.C ζ)).natDegree =
            (Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ)).card := by
        rw [Polynomial.natDegree_prod_of_monic (h := fun ζ _ ↦ Polynomial.monic_X_sub_C ζ)]
        simp
      rw [h1, h2] at hdeg
      exact hdeg.symm.le
  have hprod_img : ∏ ζ ∈ Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ),
      (1 - Polynomial.C ζ * Polynomial.X) =
        ∏ u ∈ s, (1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X) := by
    rw [← hrange_eq,
      Finset.prod_image (f := fun z : ℂ ↦ 1 - Polynomial.C z * Polynomial.X)
        (fun _ _ _ _ h ↦ Units.ext h)]
  rw [hgroup, Finset.prod_pow, ← hprod_img, prod_nthRoots_one_sub_X (orderOf χ) (orderOf_pos χ)]

/-- Lemma 2.2, Equation (3) (`lem:subset-sum-fourier`): character-sum formula for `N(U, k, x)`. -/
theorem subsetSumCount_eq_sum_charVal (U : Finset G) (k : ℕ) (x : G) :
    (subsetSumCount U k x : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G,
        charVal χ (-x) * (∏ g ∈ U, (1 + Polynomial.C (charVal χ g) * Polynomial.X)).coeff k := by
  classical
  have hcoeff : ∀ χ : CharGroup G,
      (∏ g ∈ U, (1 + Polynomial.C (charVal χ g) * Polynomial.X)).coeff k =
        ∑ S ∈ U.powersetCard k, charVal χ (∑ g ∈ S, g) := by
    intro χ
    rw [prod_one_add_charVal_X, ← Polynomial.lcoeff_apply, map_sum,
      Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact mul_zero _
  have hrew : ∑ χ : CharGroup G,
      charVal χ (-x) * (∏ g ∈ U, (1 + Polynomial.C (charVal χ g) * Polynomial.X)).coeff k =
        ∑ χ : CharGroup G, ∑ S ∈ U.powersetCard k,
          charVal χ (-x) * charVal χ (∑ g ∈ S, g) := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [hcoeff χ, Finset.mul_sum]
  rw [hrew, Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ S ∈ U.powersetCard k,
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G, charVal χ (-x) * charVal χ (∑ g ∈ S, g) =
        if ∑ g ∈ S, g = x then 1 else 0 := by
    intro S _
    have hmul : ∀ χ : CharGroup G,
        charVal χ (-x) * charVal χ (∑ g ∈ S, g) = charVal χ ((∑ g ∈ S, g) - x) := fun χ ↦ by
      rw [← charVal_add, add_comm, sub_eq_add_neg]
    simp_rw [hmul, sum_charVal_sub_charGroup]
    split_ifs with hsum
    · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    subsetSumCount_eq]

/-- Lemma 2.2, Equation (4) (`lem:subset-sum-fourier`): closed character-sum formula for
`N(G, k, x)`. -/
theorem subsetSumCount_univ_eq_sum_charVal (k : ℕ) (x : G) :
    (subsetSumCount Finset.univ k x : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G,
        charVal χ (-x) *
          ((1 - (-Polynomial.X : Polynomial ℂ) ^ orderOf χ) ^
            (Fintype.card G / orderOf χ)).coeff k := by
  rw [subsetSumCount_eq_sum_charVal]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  congr 1
  have hprod : ∏ g : G, (1 + Polynomial.C (charVal χ g) * Polynomial.X) =
      (1 - (-Polynomial.X : Polynomial ℂ) ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
    have h := congrArg (fun p : Polynomial ℂ ↦ p.comp (-Polynomial.X))
      (prod_one_sub_charVal_X χ)
    simpa [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, sub_eq_add_neg] using h
  rw [hprod]

end FintypeProps

end Characters

end Papers.arxiv_2607_24426
