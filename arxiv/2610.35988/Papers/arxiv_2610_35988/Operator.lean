module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   generalization of pseudocomplementation in semilattices, lattices and posets with 0",
   arXiv:2610.35988, https://arxiv.org/abs/2610.35988. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Pseudocomplemented.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic

/-!
# Generalized Pseudocomplementation Operator on Posets, Semilattices, and Lattices with `0`

This module formalizes Sections 1 and 2 of Ivan Chajda and Helmut Länger, *"A generalization of
pseudocomplementation in semilattices, lattices and posets with 0"* (`arXiv:2610.35988`), under
standard Lean axioms.

Given a poset `(P, ≤, ⊥)` with bottom element `0` (`⊥`), two elements `a, b : P` are orthogonal
(`IsOrthogonal a b`) when `⊥` is the greatest lower bound of `{a, b}` (i.e., `Disjoint a b`).
Even when `a^\perp = {x : P | x ⊥ a}` (`perpElem a`) lacks a greatest element, one defines on any
subset `A ⊆ P` the polar `A^\perp` (`perpSet A`), the maximal-element operator `Max A` (`maxSet A`),
and the generalized pseudocomplementation operator `A^p := Max(A^\perp)` (`pOp A`, with elementwise
restriction `elemPOp a := Max(a^\perp)`). Under the Ascending Chain Condition (`[WellFoundedGT P]`),
`pOp A` is a nonempty antichain satisfying generalized Glivenko–Birkhoff closure, Galois, and
triple-pseudocomplement laws with respect to the dominance quasi-order `≤₁` (`SetLe1`) and mutual
dominance `=₁` (`SetEq1`), together with meet-semilattice and lattice laws for `setInf` and `setSup`
and finite lattice counterexamples demonstrating strictness of the inequalities.

## Main declarations

- `Papers.arxiv_2610_35988.IsOrthogonal`, `Papers.arxiv_2610_35988.perpElem`,
  `Papers.arxiv_2610_35988.IsPseudocomplementOf`,
  `Papers.arxiv_2610_35988.IsPseudocomplementedPoset`,
  `Papers.arxiv_2610_35988.pseudocomplementedLatticeOfIsPseudocomplementedPoset`: element
  orthogonality `a ⊥ b`, annihilator `a^\perp`, elementwise pseudocomplements `b = a^*`,
  pseudocomplemented posets, and equivalence with `ComplPseudocomplementedLattice` on lower-bounded
  lattices.
- `Papers.arxiv_2610_35988.SetOrthogonal`, `Papers.arxiv_2610_35988.perpSet`,
  `Papers.arxiv_2610_35988.galoisConnection_perpSet`, `Papers.arxiv_2610_35988.maxSet`,
  `Papers.arxiv_2610_35988.pOp`, `Papers.arxiv_2610_35988.elemPOp`,
  `Papers.arxiv_2610_35988.SetLe1`, `Papers.arxiv_2610_35988.SetEq1`,
  `Papers.arxiv_2610_35988.setInf`, `Papers.arxiv_2610_35988.setSup`: subset orthogonality,
  polar antitone Galois connection, maximal-element operator, generalized pseudocomplementation on
  subsets and elements, dominance relations `≤₁` and `=₁`, and pointwise subset meets and joins.
- `Papers.arxiv_2610_35988.Fig1Lattice`, `Papers.arxiv_2610_35988.Fig2Lattice`: the 5-element
  non-modular pseudocomplemented pentagon lattice `N₅` and the 6-element topped modular diamond
  lattice witnessing non-existence of `a^*` alongside complete tables for `ᶜ`, `elemPOp`, and
  `pOp ∘ elemPOp`.
- `Papers.arxiv_2610_35988.perpSet_maxSet`,
  `Papers.arxiv_2610_35988.pOp_pOp_eq_maxSet_perpSet_perpSet`,
  `Papers.arxiv_2610_35988.pOp_pOp_pOp_eq_maxSet_perpSet_perpSet_perpSet`,
  `Papers.arxiv_2610_35988.eq_of_isAntichain_of_setEq1`: polar invariance under `maxSet` under
  ACC and equality of mutually `≤₁`-dominating antichains.
- `Papers.arxiv_2610_35988.isAntichain_pOp`, `Papers.arxiv_2610_35988.setOrthogonal_pOp`,
  `Papers.arxiv_2610_35988.setInf_pOp_eq_singleton_bot`, `Papers.arxiv_2610_35988.le1_pOp_pOp`,
  `Papers.arxiv_2610_35988.pOp_pOp_pOp`, `Papers.arxiv_2610_35988.pOp_anti_le1`,
  `Papers.arxiv_2610_35988.pOp_pOp_mono_le1`, `Papers.arxiv_2610_35988.tfae_le1_pOp`,
  `Papers.arxiv_2610_35988.pOp_pOp_eq_self_iff`,
  `Papers.arxiv_2610_35988.pOp_le1_iff_perpSet_le1`,
  `Papers.arxiv_2610_35988.pOp_le1_pOp_iff_perpSet_subset`,
  `Papers.arxiv_2610_35988.pOp_eq_pOp_iff_perpSet_eq`: subset calculus of `pOp`, elementwise
  specialization to `elemPOp`, upper-set property of `{x | elemPOp x = {⊥}}`, and meet/join laws
  `setInf_pOp_setInf_eq1`, `pOp_pOp_setInf_le1`, and `pOp_setSup_le1_setInf_pOp` with strictness
  witnesses on `Fig2Lattice`.

## Source correspondence

Formalizes `Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`,
Sections 1–2, lines 64–314):

- Section 1 definitions and examples (lines 83–171): `IsOrthogonal`, `perpElem`,
  `IsPseudocomplementOf`, `IsPseudocomplementedPoset`,
  `pseudocomplementedLatticeOfIsPseudocomplementedPoset`, `SetOrthogonal`, `perpSet`,
  `galoisConnection_perpSet`, `maxSet`, `pOp`, `elemPOp`,
  `elemPOp_eq_singleton_of_isPseudocomplementOf`, `SetLe1`, `SetEq1`, `Fig1Lattice` (Figure 1 and
  pseudocomplement table), `Fig2Lattice` (Figure 2, non-pseudocomplementability of `a`, and tables
  for `^p` and `^{pp}`).
- `\label{lem1}` (Lemma 2.1, lines 177–194): `perpSet_maxSet`, `pOp_pOp_eq_maxSet_perpSet_perpSet`,
  `pOp_pOp_pOp_eq_maxSet_perpSet_perpSet_perpSet`.
- `\label{lem2}` (Lemma 2.2, lines 198–204): `eq_of_isAntichain_of_setEq1`.
- `\label{prop2}` (Proposition 2.3, lines 217–244) and line 246 sharpness witness:
  `isAntichain_pOp`, `setOrthogonal_pOp`, `glb_pOp_eq_singleton_bot`,
  `setInf_pOp_eq_singleton_bot`, `pOp_empty`, `pOp_singleton_bot`, `elemPOp_bot`, `pOp_pOp_empty`,
  `pOp_pOp_singleton_bot`, `pOp_elemPOp_bot`, `le1_pOp_pOp`, `pOp_pOp_pOp`, `pOp_anti_le1`,
  `pOp_pOp_mono_le1`, `le1_pOp_comm`, `le1_pOp_iff_subset_perpSet`,
  `subset_perpSet_iff_le1_pOp_symm`, `tfae_le1_pOp`, `pOp_pOp_eq_self_iff`,
  `pOp_le1_iff_perpSet_le1`, `pOp_le1_pOp_iff_perpSet_subset`, `pOp_eq_pOp_iff_perpSet_eq`,
  `Fig2Lattice.pOp_elemPOp_d_ne_singleton`.
- `\label{cor1}` (Corollary 2.4, lines 248–258): `isAntichain_elemPOp`,
  `setOrthogonal_singleton_elemPOp`, `setInf_singleton_elemPOp`, `singleton_le1_pOp_elemPOp`,
  `pOp_pOp_elemPOp`, `elemPOp_anti_le1`, `elemPOp_anti_singleton_le1`, `pOp_elemPOp_mono_le1`,
  `pOp_elemPOp_mono_singleton_le1`, `singleton_le1_elemPOp_comm`,
  `singleton_le1_elemPOp_iff_singleton_subset_perpElem`, `singleton_le1_elemPOp_iff_mem_perpElem`,
  `tfae_singleton_le1_elemPOp`, `elemPOp_le1_singleton_iff`, `elemPOp_le1_elemPOp_iff`,
  `elemPOp_eq_elemPOp_iff`.
- Remark 2.5 (lines 260–262): `elemPOp_eq_singleton_bot_iff_perpElem_eq_singleton_bot`,
  `elemPOp_eq_singleton_bot_of_le`, `isUpperSet_elemPOp_eq_singleton_bot`.
- `\label{lem4}` (Lemma 2.6, lines 266–284) and lines 286–290 sharpness witness:
  `setInf_pOp_setInf_eq1`, `setInf_pOp_setInf_eq1'`, `setInf_singleton_elemPOp_inf_eq1`,
  `pOp_pOp_setInf_le1`, `Fig2Lattice.pOp_pOp_setInf_ne`.
- `\label{lem5}` (Lemma 2.7, lines 297–308) and lines 310–313 sharpness witness:
  `pOp_setSup_le1_setInf_pOp`, `Fig2Lattice.pOp_setSup_ne_setInf_pOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35988

open PaperLib (ComplPseudocomplementedLattice)

/-! ### Element Orthogonality, Annihilators, and Pseudocomplements on Posets with `⊥` -/

section Orthogonality

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Two elements `a, b` of a poset `P` with bottom `⊥` are orthogonal (`a ⊥ b`) if the binary meet
of `a` and `b` exists in `P` and equals `⊥`, formalized directly as `IsGLB {a, b} ⊥`. -/
def IsOrthogonal (a b : P) : Prop := IsGLB {a, b} (⊥ : P)

lemma isOrthogonal_def (a b : P) : IsOrthogonal a b = IsGLB {a, b} (⊥ : P) := rfl

/-- Explicit existential greatest-lower-bound formulation of orthogonality: `a` and `b` have a
greatest lower bound `m` in `P` and `m = ⊥`. -/
theorem isOrthogonal_iff_exists_isGLB_eq_bot {a b : P} :
    IsOrthogonal a b ↔ ∃ m : P, IsGLB {a, b} m ∧ m = ⊥ :=
  ⟨fun h ↦ ⟨⊥, h, rfl⟩, by rintro ⟨_, hm, rfl⟩; exact hm⟩

/-- In any poset with `⊥`, `⊥` is the greatest lower bound of `{a, b}` iff `Disjoint a b`. -/
@[simp, grind =]
theorem isOrthogonal_iff_disjoint {a b : P} : IsOrthogonal a b ↔ Disjoint a b := by
  rw [isOrthogonal_def, isGLB_iff_le_iff]
  refine ⟨fun h x hxa hxb ↦ (h x).mpr ?_, fun h x ↦ ⟨fun hx _ _ ↦ hx.trans bot_le, fun hx ↦ ?_⟩⟩
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hxa
    · exact (Set.mem_singleton_iff.mp hy) ▸ hxb
  · exact h (hx (Set.mem_insert a {b})) (hx (Set.mem_insert_of_mem a rfl))

theorem isOrthogonal_comm {a b : P} : IsOrthogonal a b ↔ IsOrthogonal b a := by simp [disjoint_comm]

theorem IsOrthogonal.symm {a b : P} (h : IsOrthogonal a b) : IsOrthogonal b a :=
  isOrthogonal_comm.mp h

theorem isOrthogonal_bot_left (a : P) : IsOrthogonal ⊥ a := by simp

theorem isOrthogonal_bot_right (a : P) : IsOrthogonal a ⊥ := by simp

theorem isOrthogonal_self {a : P} : IsOrthogonal a a ↔ a = ⊥ := by simp

/-- Downward monotonicity of orthogonality in the first argument. -/
theorem IsOrthogonal.mono_left {a b c : P} (h : a ≤ b) (hbc : IsOrthogonal b c) :
    IsOrthogonal a c := by
  rw [isOrthogonal_iff_disjoint] at hbc ⊢
  exact hbc.mono_left h

/-- Downward monotonicity of orthogonality in the second argument. -/
theorem IsOrthogonal.mono_right {a b c : P} (h : b ≤ c) (hac : IsOrthogonal a c) :
    IsOrthogonal a b := by
  rw [isOrthogonal_iff_disjoint] at hac ⊢
  exact hac.mono_right h

/-- The orthogonal annihilator `a^\perp := {x : P | IsOrthogonal x a}` of an element `a : P`. -/
def perpElem (a : P) : Set P := {x : P | IsOrthogonal x a}

lemma perpElem_def (a : P) : perpElem a = {x : P | IsOrthogonal x a} := rfl

@[simp, grind =]
theorem mem_perpElem_iff {a x : P} : x ∈ perpElem a ↔ IsOrthogonal x a := Iff.rfl

theorem mem_perpElem_comm {a b : P} : a ∈ perpElem b ↔ b ∈ perpElem a := by simp [disjoint_comm]

theorem bot_mem_perpElem (a : P) : (⊥ : P) ∈ perpElem a := by simp

theorem perpElem_nonempty (a : P) : (perpElem a).Nonempty := ⟨⊥, bot_mem_perpElem a⟩

/-- The annihilator `(⊥ : P)^\perp` is the entire poset `Set.univ`. -/
theorem perpElem_bot : perpElem (⊥ : P) = Set.univ := by ext; simp

/-- Every element annihilator `a^\perp` is a lower set in `P`. -/
theorem isLowerSet_perpElem (a : P) : IsLowerSet (perpElem a) :=
  fun _ _ hxy hx ↦ hx.mono_left hxy

/-- Antitonicity of element annihilators: `a ≤ b → b^\perp ⊆ a^\perp`. -/
theorem perpElem_anti {a b : P} (h : a ≤ b) : perpElem b ⊆ perpElem a :=
  fun _ hx ↦ hx.mono_right h

/-- An element `b : P` is a pseudocomplement of `a : P` (`b = a^*`) if `b` is the greatest element
of `a^\perp`. -/
def IsPseudocomplementOf (b a : P) : Prop := IsGreatest (perpElem a) b

lemma isPseudocomplementOf_def (b a : P) :
    IsPseudocomplementOf b a = IsGreatest (perpElem a) b := rfl

/-- Universal-property characterization of the pseudocomplement: `b` is a pseudocomplement of `a`
if and only if `IsOrthogonal x a ↔ x ≤ b` for all `x : P`. -/
@[simp, grind =]
theorem isPseudocomplementOf_iff {b a : P} :
    IsPseudocomplementOf b a ↔ ∀ x : P, IsOrthogonal x a ↔ x ≤ b := by
  rw [isPseudocomplementOf_def, IsGreatest, mem_upperBounds]
  refine ⟨fun ⟨hb, hub⟩ x ↦ ⟨fun hx ↦ hub x hx, fun hxb ↦ isLowerSet_perpElem a hxb hb⟩,
    fun h ↦ ⟨(h b).mpr le_rfl, fun x hx ↦ (h x).mp hx⟩⟩

/-- Uniqueness of the pseudocomplement of an element `a : P` when it exists. -/
theorem IsPseudocomplementOf.unique {b₁ b₂ a : P}
    (h₁ : IsPseudocomplementOf b₁ a) (h₂ : IsPseudocomplementOf b₂ a) : b₁ = b₂ :=
  IsGreatest.unique h₁ h₂

end Orthogonality

/-- A poset `(P, ≤, ⊥)` with bottom is pseudocomplemented if every element of `P` admits a
pseudocomplement in `P`. -/
def IsPseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderBot P] : Prop :=
  ∀ a : P, ∃ b : P, IsPseudocomplementOf b a

lemma isPseudocomplementedPoset_def (P : Type*) [PartialOrder P] [OrderBot P] :
    IsPseudocomplementedPoset P = ∀ a : P, ∃ b : P, IsPseudocomplementOf b a := rfl

@[simp, grind =]
theorem isPseudocomplementedPoset_iff (P : Type*) [PartialOrder P] [OrderBot P] :
    IsPseudocomplementedPoset P ↔ ∀ a : P, ∃ b : P, IsPseudocomplementOf b a := Iff.rfl

section OrthogonalitySemilatticeAndLattice

theorem isOrthogonal_iff_inf_eq_bot {S : Type*} [SemilatticeInf S] [OrderBot S] {a b : S} :
    IsOrthogonal a b ↔ a ⊓ b = ⊥ := by
  rw [isOrthogonal_iff_disjoint, disjoint_iff]

theorem mem_perpElem_iff_inf_eq_bot {S : Type*} [SemilatticeInf S] [OrderBot S] {a x : S} :
    x ∈ perpElem a ↔ x ⊓ a = ⊥ := by
  rw [mem_perpElem_iff, isOrthogonal_iff_inf_eq_bot]

/-- In any `ComplPseudocomplementedLattice`, `aᶜ` is the poset-theoretic pseudocomplement of `a`. -/
theorem isPseudocomplementOf_compl {L : Type*} [ComplPseudocomplementedLattice L] (a : L) :
    IsPseudocomplementOf aᶜ a := by
  rw [isPseudocomplementOf_iff]
  intro x
  rw [isOrthogonal_iff_disjoint, disjoint_comm,
    ComplPseudocomplementedLattice.disjoint_iff_le_compl]

/-- Every `ComplPseudocomplementedLattice` is a pseudocomplemented poset. -/
theorem isPseudocomplementedPoset_of_pseudocomplementedLattice
    (L : Type*) [ComplPseudocomplementedLattice L] : IsPseudocomplementedPoset L :=
  fun a ↦ ⟨aᶜ, isPseudocomplementOf_compl a⟩

/-- Any lower-bounded lattice `(L, ⊔, ⊓, ⊥)` that is pseudocomplemented as a poset carries a
canonical `ComplPseudocomplementedLattice` structure. -/
@[instance_reducible]
noncomputable def pseudocomplementedLatticeOfIsPseudocomplementedPoset
    {L : Type*} [Lattice L] [OrderBot L] (h : IsPseudocomplementedPoset L) :
    ComplPseudocomplementedLattice L where
  compl a := (h a).choose
  inf_eq_bot_iff_le_compl x y := by
    have hx := (h x).choose_spec
    rw [isPseudocomplementOf_iff] at hx
    rw [inf_comm, ← isOrthogonal_iff_inf_eq_bot, hx y]

end OrthogonalitySemilatticeAndLattice

/-! ### Subset Orthogonality, Polars, Maximal Elements, `pOp`, `≤₁`, `=₁`, `setInf`, `setSup` -/

section SubsetOperators

section LE

variable {P : Type*} [LE P]

/-- The set `Max A` of all maximal elements of a subset `A ⊆ P` with respect to `≤`. -/
def maxSet (A : Set P) : Set P := {x : P | Maximal (· ∈ A) x}

lemma maxSet_def (A : Set P) : maxSet A = {x : P | Maximal (· ∈ A) x} := rfl

@[simp, grind =]
theorem mem_maxSet_iff {A : Set P} {x : P} : x ∈ maxSet A ↔ Maximal (· ∈ A) x := Iff.rfl

theorem maxSet_subset (A : Set P) : maxSet A ⊆ A := fun _ hx ↦ hx.prop

theorem maxSet_empty : maxSet (∅ : Set P) = ∅ := by ext; simp

theorem maxSet_singleton (a : P) : maxSet ({a} : Set P) = {a} := by ext; simp

/-- Subset dominance relation `A ≤₁ B`: every `x ∈ A` is bounded above by some `y ∈ B`. -/
def SetLe1 (A B : Set P) : Prop := ∀ x ∈ A, ∃ y ∈ B, x ≤ y

lemma setLe1_def (A B : Set P) : SetLe1 A B = ∀ x ∈ A, ∃ y ∈ B, x ≤ y := rfl

@[simp, grind =]
theorem setLe1_iff {A B : Set P} : SetLe1 A B ↔ ∀ x ∈ A, ∃ y ∈ B, x ≤ y := Iff.rfl

/-- Mutual subset dominance `A =₁ B`, holding when both `A ≤₁ B` and `B ≤₁ A`. -/
def SetEq1 (A B : Set P) : Prop := SetLe1 A B ∧ SetLe1 B A

lemma setEq1_def (A B : Set P) : SetEq1 A B = (SetLe1 A B ∧ SetLe1 B A) := rfl

@[simp, grind =]
theorem setEq1_iff {A B : Set P} : SetEq1 A B ↔ SetLe1 A B ∧ SetLe1 B A := Iff.rfl

theorem SetEq1.symm {A B : Set P} (h : SetEq1 A B) : SetEq1 B A := ⟨h.2, h.1⟩

theorem setEq1_comm {A B : Set P} : SetEq1 A B ↔ SetEq1 B A := ⟨SetEq1.symm, SetEq1.symm⟩

theorem empty_setLe1 (B : Set P) : SetLe1 ∅ B := by simp

theorem setLe1_empty_iff {A : Set P} : SetLe1 A ∅ ↔ A = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

theorem singleton_setLe1_iff {a : P} {B : Set P} : SetLe1 {a} B ↔ ∃ y ∈ B, a ≤ y := by simp

theorem setLe1_singleton_iff {A : Set P} {b : P} : SetLe1 A {b} ↔ ∀ x ∈ A, x ≤ b := by simp

theorem singleton_setLe1_singleton_iff {a b : P} : SetLe1 ({a} : Set P) {b} ↔ a ≤ b := by simp

end LE

section Preorder

variable {P : Type*} [Preorder P]

/-- Reflexivity of `SetLe1` on a preordered type. -/
theorem SetLe1.refl (A : Set P) : SetLe1 A A := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `SetLe1` on a preordered type. -/
theorem SetLe1.trans {A B C : Set P} (hAB : SetLe1 A B) (hBC : SetLe1 B C) : SetLe1 A C := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hAB x hx
  obtain ⟨z, hz, hyz⟩ := hBC y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Set inclusion implies `≤₁`-dominance: `A ⊆ B → A ≤₁ B`. -/
theorem setLe1_of_subset {A B : Set P} (h : A ⊆ B) : SetLe1 A B := fun x hx ↦ ⟨x, h hx, le_rfl⟩

/-- Reflexivity of `SetEq1` on a preordered type. -/
theorem SetEq1.refl (A : Set P) : SetEq1 A A := ⟨SetLe1.refl A, SetLe1.refl A⟩

/-- Transitivity of `SetEq1` on a preordered type. -/
theorem SetEq1.trans {A B C : Set P} (hAB : SetEq1 A B) (hBC : SetEq1 B C) : SetEq1 A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In any poset, `Max A` is an antichain with respect to `≤`. -/
theorem isAntichain_maxSet (A : Set P) : IsAntichain (· ≤ ·) (maxSet A) :=
  fun _ hx _ hy hne hle ↦ hne (hx.eq_of_le hy.prop hle)

/-- If `a` is the greatest element of `A`, then `Max A = {a}`. -/
theorem maxSet_eq_singleton_of_isGreatest {A : Set P} {a : P} (h : IsGreatest A a) :
    maxSet A = {a} := by
  ext x; simp [h.maximal_iff]

/-- In a poset with greatest element `⊤`, `Max univ = {⊤}`. -/
theorem maxSet_univ_eq_singleton_top [OrderTop P] : maxSet (Set.univ : Set P) = {⊤} :=
  maxSet_eq_singleton_of_isGreatest isGreatest_univ

theorem singleton_setEq1_singleton_iff {a b : P} : SetEq1 ({a} : Set P) {b} ↔ a = b := by
  rw [setEq1_iff, singleton_setLe1_singleton_iff, singleton_setLe1_singleton_iff, le_antisymm_iff]

end PartialOrder

section PosetWithBot

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Subset orthogonality `A ⊥ B` (also written `A ∧ B = 0` on posets with `0`): every `x ∈ A` and
every `y ∈ B` satisfy `IsOrthogonal x y`. -/
def SetOrthogonal (A B : Set P) : Prop := ∀ x ∈ A, ∀ y ∈ B, IsOrthogonal x y

lemma setOrthogonal_def (A B : Set P) :
    SetOrthogonal A B = ∀ x ∈ A, ∀ y ∈ B, IsOrthogonal x y := rfl

@[simp, grind =]
theorem setOrthogonal_iff {A B : Set P} :
    SetOrthogonal A B ↔ ∀ x ∈ A, ∀ y ∈ B, IsOrthogonal x y := Iff.rfl

theorem setOrthogonal_comm {A B : Set P} : SetOrthogonal A B ↔ SetOrthogonal B A :=
  ⟨fun h y hy x hx ↦ (h x hx y hy).symm, fun h x hx y hy ↦ (h y hy x hx).symm⟩

theorem SetOrthogonal.symm {A B : Set P} (h : SetOrthogonal A B) : SetOrthogonal B A :=
  setOrthogonal_comm.mp h

theorem setOrthogonal_empty_left (B : Set P) : SetOrthogonal ∅ B := by simp

theorem setOrthogonal_empty_right (A : Set P) : SetOrthogonal A ∅ := by simp

/-- Polar `A^\perp := {x : P | ∀ y ∈ A, IsOrthogonal x y}` of a subset `A ⊆ P`. -/
def perpSet (A : Set P) : Set P := {x : P | ∀ y ∈ A, IsOrthogonal x y}

lemma perpSet_def (A : Set P) : perpSet A = {x : P | ∀ y ∈ A, IsOrthogonal x y} := rfl

@[simp, grind =]
theorem mem_perpSet_iff {A : Set P} {x : P} : x ∈ perpSet A ↔ ∀ y ∈ A, IsOrthogonal x y := Iff.rfl

@[simp, grind =]
theorem perpSet_singleton (a : P) : perpSet {a} = perpElem a := by ext; simp

@[simp, grind =]
theorem perpSet_empty : perpSet (∅ : Set P) = Set.univ := by ext; simp

/-- The polar of the entire poset `Set.univ` is `{⊥}`. -/
theorem perpSet_univ : perpSet (Set.univ : Set P) = {⊥} := by
  ext x
  simp only [mem_perpSet_iff, Set.mem_univ, isOrthogonal_iff_disjoint, forall_const,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ disjoint_self.mp (h x), by rintro rfl y; exact disjoint_bot_left⟩

theorem bot_mem_perpSet (A : Set P) : (⊥ : P) ∈ perpSet A := by simp

theorem perpSet_nonempty (A : Set P) : (perpSet A).Nonempty := ⟨⊥, bot_mem_perpSet A⟩

/-- Every polar `A^\perp` is a lower set in `P`. -/
theorem isLowerSet_perpSet (A : Set P) : IsLowerSet (perpSet A) :=
  fun _ _ hxy hx z hz ↦ (hx z hz).mono_left hxy

/-- Antitonicity of the polar operator: `A ⊆ B → B^\perp ⊆ A^\perp`. -/
theorem perpSet_anti {A B : Set P} (h : A ⊆ B) : perpSet B ⊆ perpSet A :=
  fun _ hx y hy ↦ hx y (h hy)

theorem subset_perpSet_iff_setOrthogonal {A B : Set P} : A ⊆ perpSet B ↔ SetOrthogonal A B :=
  Iff.rfl

/-- Symmetric Galois adjunction for subset polars: `A ⊆ B^\perp ↔ B ⊆ A^\perp`. -/
theorem subset_perpSet_iff {A B : Set P} : A ⊆ perpSet B ↔ B ⊆ perpSet A := by
  rw [subset_perpSet_iff_setOrthogonal, setOrthogonal_comm, ← subset_perpSet_iff_setOrthogonal]

/-- The polar pair `(^\perp, ^\perp)` forms an antitone Galois connection on `Set P` (bundled via
`OrderDual`). -/
theorem galoisConnection_perpSet :
    GaloisConnection (OrderDual.toDual ∘ (perpSet : Set P → Set P))
      (perpSet ∘ OrderDual.ofDual) :=
  fun _ _ ↦ subset_perpSet_iff

/-- Closure extensivity of double polars: `A ⊆ A^{\perp\perp}`. -/
theorem subset_perpSet_perpSet (A : Set P) : A ⊆ perpSet (perpSet A) :=
  subset_perpSet_iff.mp Set.Subset.rfl

/-- Triple-polar reduction law `A^{\perp\perp\perp} = A^\perp`. -/
theorem perpSet_perpSet_perpSet (A : Set P) : perpSet (perpSet (perpSet A)) = perpSet A :=
  Set.Subset.antisymm (perpSet_anti (subset_perpSet_perpSet A)) (subset_perpSet_perpSet (perpSet A))

/-- Generalized pseudocomplementation operator `A^p := Max(A^\perp)` on subsets of `P`. -/
def pOp (A : Set P) : Set P := maxSet (perpSet A)

lemma pOp_def (A : Set P) : pOp A = maxSet (perpSet A) := rfl

@[simp, grind =]
theorem mem_pOp_iff {A : Set P} {x : P} : x ∈ pOp A ↔ Maximal (· ∈ perpSet A) x := Iff.rfl

theorem pOp_subset_perpSet (A : Set P) : pOp A ⊆ perpSet A := maxSet_subset (perpSet A)

/-- Elementwise generalized pseudocomplementation operator `a^p := Max(a^\perp) : P → Set P`. -/
def elemPOp (a : P) : Set P := maxSet (perpElem a)

lemma elemPOp_def (a : P) : elemPOp a = maxSet (perpElem a) := rfl

@[simp, grind =]
theorem mem_elemPOp_iff {a x : P} : x ∈ elemPOp a ↔ Maximal (· ∈ perpElem a) x := Iff.rfl

@[simp, grind =]
theorem pOp_singleton (a : P) : pOp {a} = elemPOp a := by
  rw [pOp_def, perpSet_singleton, elemPOp_def]

theorem elemPOp_subset_perpElem (a : P) : elemPOp a ⊆ perpElem a := maxSet_subset (perpElem a)

/-- When `b` is the pseudocomplement `a^*` of `a`, the generalized pseudocomplement `a^p` reduces
to the singleton `{b}`. -/
theorem elemPOp_eq_singleton_of_isPseudocomplementOf {b a : P} (h : IsPseudocomplementOf b a) :
    elemPOp a = {b} :=
  maxSet_eq_singleton_of_isGreatest h

end PosetWithBot

/-- In any `ComplPseudocomplementedLattice`, `elemPOp a = {aᶜ}`. -/
theorem elemPOp_eq_singleton_compl {L : Type*} [ComplPseudocomplementedLattice L] (a : L) :
    elemPOp a = {aᶜ} :=
  elemPOp_eq_singleton_of_isPseudocomplementOf (isPseudocomplementOf_compl a)

section SetInf

variable {S : Type*} [SemilatticeInf S]

/-- Pointwise meet `A ∧ B := {x ⊓ y | x ∈ A, y ∈ B}` of two subsets of a meet-semilattice. -/
def setInf (A B : Set S) : Set S := Set.image2 (· ⊓ ·) A B

lemma setInf_def (A B : Set S) : setInf A B = Set.image2 (· ⊓ ·) A B := rfl

@[simp, grind =]
theorem mem_setInf_iff {A B : Set S} {z : S} :
    z ∈ setInf A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z := Set.mem_image2

@[simp]
theorem setInf_singleton_singleton (a b : S) : setInf ({a} : Set S) {b} = {a ⊓ b} :=
  Set.image2_singleton

theorem setInf_empty_left (B : Set S) : setInf ∅ B = ∅ := Set.image2_empty_left

theorem setInf_empty_right (A : Set S) : setInf A ∅ = ∅ := Set.image2_empty_right

theorem setInf_nonempty {A B : Set S} (hA : A.Nonempty) (hB : B.Nonempty) :
    (setInf A B).Nonempty := hA.image2 hB

/-- Commutativity of pointwise subset meet `setInf`. -/
theorem setInf_comm (A B : Set S) : setInf A B = setInf B A :=
  Set.image2_comm fun _ _ ↦ inf_comm _ _

/-- Associativity of pointwise subset meet `setInf`. -/
theorem setInf_assoc (A B C : Set S) : setInf (setInf A B) C = setInf A (setInf B C) :=
  Set.image2_assoc fun _ _ _ ↦ inf_assoc _ _ _

/-- Left projection bound `A ∧ B ≤₁ A` for pointwise subset meets. -/
theorem setInf_le1_left (A B : Set S) : SetLe1 (setInf A B) A := by
  rintro _ ⟨x, hx, _, _, rfl⟩
  exact ⟨x, hx, inf_le_left⟩

/-- Right projection bound `A ∧ B ≤₁ B` for pointwise subset meets. -/
theorem setInf_le1_right (A B : Set S) : SetLe1 (setInf A B) B := by
  rintro _ ⟨_, _, y, hy, rfl⟩
  exact ⟨y, hy, inf_le_right⟩

/-- Greatest-lower-bound property of `setInf` with respect to `≤₁`: if `C ≤₁ A` and `C ≤₁ B`, then
`C ≤₁ A ∧ B`. -/
theorem le1_setInf {A B C : Set S} (hCA : SetLe1 C A) (hCB : SetLe1 C B) :
    SetLe1 C (setInf A B) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := hCA z hz
  obtain ⟨b, hb, hzb⟩ := hCB z hz
  exact ⟨a ⊓ b, ⟨a, ha, b, hb, rfl⟩, le_inf hza hzb⟩

/-- Compatibility of `SetLe1` with left-multiplication by `A` under `setInf`. -/
theorem SetLe1.setInf_left {B₁ B₂ : Set S} (h : SetLe1 B₁ B₂) (A : Set S) :
    SetLe1 (setInf A B₁) (setInf A B₂) := by
  rintro _ ⟨a, ha, b₁, hb₁, rfl⟩
  obtain ⟨b₂, hb₂, hb⟩ := h b₁ hb₁
  exact ⟨a ⊓ b₂, ⟨a, ha, b₂, hb₂, rfl⟩, inf_le_inf_left a hb⟩

/-- Compatibility of `SetLe1` with right-multiplication by `B` under `setInf`. -/
theorem SetLe1.setInf_right {A₁ A₂ : Set S} (h : SetLe1 A₁ A₂) (B : Set S) :
    SetLe1 (setInf A₁ B) (setInf A₂ B) := by
  rintro _ ⟨a₁, ha₁, b, hb, rfl⟩
  obtain ⟨a₂, ha₂, ha⟩ := h a₁ ha₁
  exact ⟨a₂ ⊓ b, ⟨a₂, ha₂, b, hb, rfl⟩, inf_le_inf_right b ha⟩

theorem setInf_singleton_top [OrderTop S] (x : S) : setInf ({x} : Set S) {⊤} = {x} := by simp

theorem setOrthogonal_iff_setInf_subset_singleton_bot [OrderBot S] {A B : Set S} :
    SetOrthogonal A B ↔ setInf A B ⊆ {⊥} := by
  refine ⟨?_, fun h x hx y hy ↦ ?_⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff, ← isOrthogonal_iff_inf_eq_bot]
    exact h x hx y hy
  · rw [isOrthogonal_iff_inf_eq_bot, ← Set.mem_singleton_iff]
    exact h ⟨x, hx, y, hy, rfl⟩

/-- On nonempty subsets of a meet-semilattice with `⊥`, `SetOrthogonal A B` is equivalent to
`setInf A B = {⊥}`. -/
theorem setOrthogonal_iff_setInf_eq_singleton_bot [OrderBot S] {A B : Set S}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    SetOrthogonal A B ↔ setInf A B = {⊥} := by
  rw [setOrthogonal_iff_setInf_subset_singleton_bot]
  refine ⟨fun h ↦ Set.Subset.antisymm h ?_, fun h ↦ h.le⟩
  obtain ⟨z, hz⟩ := setInf_nonempty hA hB
  rw [Set.singleton_subset_iff]
  rwa [Set.mem_singleton_iff.mp (h hz)] at hz

end SetInf

section SetSup

variable {S : Type*} [SemilatticeSup S]

/-- Pointwise join `A ∨ B := {x ⊔ y | x ∈ A, y ∈ B}` of two subsets of a join-semilattice. -/
def setSup (A B : Set S) : Set S := Set.image2 (· ⊔ ·) A B

lemma setSup_def (A B : Set S) : setSup A B = Set.image2 (· ⊔ ·) A B := rfl

@[simp, grind =]
theorem mem_setSup_iff {A B : Set S} {z : S} :
    z ∈ setSup A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z := Set.mem_image2

@[simp]
theorem setSup_singleton_singleton (a b : S) : setSup ({a} : Set S) {b} = {a ⊔ b} :=
  Set.image2_singleton

theorem setSup_empty_left (B : Set S) : setSup ∅ B = ∅ := Set.image2_empty_left

theorem setSup_empty_right (A : Set S) : setSup A ∅ = ∅ := Set.image2_empty_right

theorem setSup_nonempty {A B : Set S} (hA : A.Nonempty) (hB : B.Nonempty) :
    (setSup A B).Nonempty := hA.image2 hB

/-- Commutativity of pointwise subset join `setSup`. -/
theorem setSup_comm (A B : Set S) : setSup A B = setSup B A :=
  Set.image2_comm fun _ _ ↦ sup_comm _ _

/-- Associativity of pointwise subset join `setSup`. -/
theorem setSup_assoc (A B C : Set S) : setSup (setSup A B) C = setSup A (setSup B C) :=
  Set.image2_assoc fun _ _ _ ↦ sup_assoc _ _ _

/-- Left upper-bound law `A ≤₁ A ∨ B` when `B` is nonempty. -/
theorem le1_setSup_left (A : Set S) {B : Set S} (hB : B.Nonempty) : SetLe1 A (setSup A B) := by
  obtain ⟨b, hb⟩ := hB
  exact fun a ha ↦ ⟨a ⊔ b, ⟨a, ha, b, hb, rfl⟩, le_sup_left⟩

/-- Right upper-bound law `B ≤₁ A ∨ B` when `A` is nonempty. -/
theorem le1_setSup_right {A : Set S} (hA : A.Nonempty) (B : Set S) : SetLe1 B (setSup A B) := by
  obtain ⟨a, ha⟩ := hA
  exact fun b hb ↦ ⟨a ⊔ b, ⟨a, ha, b, hb, rfl⟩, le_sup_right⟩

end SetSup

end SubsetOperators

/-! ### Ascending Chain Condition (`WellFoundedGT`) Foundational Lemmas and Bounded Evaluations -/

section ACCPreorder

variable {P : Type*} [Preorder P] [WellFoundedGT P]

/-- Under the Ascending Chain Condition (`WellFoundedGT P`), every element `x ∈ A` lies below some
maximal element `m ∈ maxSet A`. -/
theorem exists_le_mem_maxSet {A : Set P} {x : P} (hx : x ∈ A) : ∃ m ∈ maxSet A, x ≤ m := by
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ A) x hx
  exact ⟨m, hm, hxm⟩

/-- Under ACC, every nonempty subset `A ⊆ P` has at least one maximal element
(`(maxSet A).Nonempty`). -/
theorem maxSet_nonempty {A : Set P} (hA : A.Nonempty) : (maxSet A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨m, hm, _⟩ := exists_le_mem_maxSet hx
  exact ⟨m, hm⟩

/-- Under ACC, every subset `A ⊆ P` is `≤₁`-dominated by its set of maximal elements `maxSet A`. -/
theorem le1_maxSet (A : Set P) : SetLe1 A (maxSet A) := fun _ hx ↦ exists_le_mem_maxSet hx

end ACCPreorder

section ACCPosetWithBot

variable {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]

/-- In a poset with `⊥` satisfying ACC, `pOp A` is nonempty for every subset `A ⊆ P`. -/
theorem pOp_nonempty (A : Set P) : (pOp A).Nonempty := maxSet_nonempty (perpSet_nonempty A)

/-- In a poset with `⊥` satisfying ACC, `elemPOp a` is nonempty for every element `a : P`. -/
theorem elemPOp_nonempty (a : P) : (elemPOp a).Nonempty := maxSet_nonempty (perpElem_nonempty a)

end ACCPosetWithBot

section BoundedPoset

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- In a bounded poset, `(⊤ : P)^\perp = {⊥}`. -/
theorem perpElem_top : perpElem (⊤ : P) = {⊥} := by ext; simp

/-- In a bounded poset, `(⊥ : P)^p = {⊤}`. -/
theorem elemPOp_bot_eq_singleton_top : elemPOp (⊥ : P) = {⊤} := by
  rw [elemPOp_def, perpElem_bot, maxSet_univ_eq_singleton_top]

/-- In a bounded poset, `(⊤ : P)^p = {⊥}`. -/
theorem elemPOp_top_eq_singleton_bot : elemPOp (⊤ : P) = {⊥} := by
  rw [elemPOp_def, perpElem_top, maxSet_singleton]

/-- In a bounded poset, `a^p = {⊤}` if and only if `a = ⊥`. -/
theorem elemPOp_eq_singleton_top_iff {a : P} : elemPOp a = {⊤} ↔ a = ⊥ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact elemPOp_bot_eq_singleton_top⟩
  have htop : IsOrthogonal (⊤ : P) a := elemPOp_subset_perpElem a (h ▸ Set.mem_singleton ⊤)
  exact isOrthogonal_self.mp (htop.mono_left le_top)

end BoundedPoset

/-! ### Finite Lattice Separation Witnesses (`Fig1Lattice` and `Fig2Lattice`) -/

/-- Five-element non-modular pentagon lattice `N₅` with bottom `zero`, top `one`, left atom-coatom
`b`, and two-element right chain `zero < a < c < one`. -/
inductive Fig1Lattice : Type
  | zero | a | b | c | one
  deriving DecidableEq, Repr

namespace Fig1Lattice

/-- Explicit `Fintype` enumeration of `Fig1Lattice`. -/
instance instFintype : Fintype Fig1Lattice where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig1Lattice` realizing `zero < b < one` and `zero < a < c < one`. -/
def supFun : Fig1Lattice → Fig1Lattice → Fig1Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .a, .a => .a | .a, .c => .c | .c, .a => .c | .c, .c => .c | .b, .b => .b
  | .a, .b => .one | .b, .a => .one | .b, .c => .one | .c, .b => .one

/-- Binary meet operation on `Fig1Lattice` realizing `zero < b < one` and `zero < a < c < one`. -/
def infFun : Fig1Lattice → Fig1Lattice → Fig1Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .a, .a => .a | .a, .c => .a | .c, .a => .a | .c, .c => .c | .b, .b => .b
  | .a, .b => .zero | .b, .a => .zero | .b, .c => .zero | .c, .b => .zero

/-- Lattice structure on `Fig1Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig1Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation `≤` on `Fig1Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1Lattice → Fig1Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig1Lattice`. -/
instance instOrderBot : OrderBot Fig1Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig1Lattice`. -/
instance instOrderTop : OrderTop Fig1Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig1Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig1Lattice := { instOrderBot, instOrderTop with }

/-- Pseudocomplement operation `x^*` on `Fig1Lattice`:
`zero ↦ one`, `a ↦ b`, `b ↦ c`, `c ↦ b`, `one ↦ zero`. -/
def complFun : Fig1Lattice → Fig1Lattice
  | .zero => .one | .a => .b | .b => .c | .c => .b | .one => .zero

/-- `Compl` instance on `Fig1Lattice` induced by `complFun`. -/
instance instCompl : Compl Fig1Lattice := ⟨complFun⟩

lemma compl_def (x : Fig1Lattice) : xᶜ = complFun x := rfl

@[simp, grind =] theorem compl_zero : (Fig1Lattice.zero)ᶜ = .one := rfl
@[simp, grind =] theorem compl_a : (Fig1Lattice.a)ᶜ = .b := rfl
@[simp, grind =] theorem compl_b : (Fig1Lattice.b)ᶜ = .c := rfl
@[simp, grind =] theorem compl_c : (Fig1Lattice.c)ᶜ = .b := rfl
@[simp, grind =] theorem compl_one : (Fig1Lattice.one)ᶜ = .zero := rfl

/-- `Fig1Lattice` is a pseudocomplemented lattice. -/
instance instPseudocomplementedLattice : ComplPseudocomplementedLattice Fig1Lattice where
  inf_eq_bot_iff_le_compl x y := by cases x <;> cases y <;> decide

/-- `Fig1Lattice` is not modular (`a ≤ c`, yet `(a ⊔ b) ⊓ c = c` while `a ⊔ (b ⊓ c) = a`). -/
theorem not_isModularLattice : ¬ IsModularLattice Fig1Lattice := fun h ↦ by
  have hac : Fig1Lattice.a ≤ .c := by decide
  have hmod : (Fig1Lattice.a ⊔ .b) ⊓ .c ≤ .a ⊔ (.b ⊓ .c) :=
    @IsModularLattice.sup_inf_le_assoc_of_le Fig1Lattice _ h .a .b .c hac
  revert hmod; decide

@[simp, grind =]
theorem elemPOp_zero : elemPOp Fig1Lattice.zero = {.one} :=
  elemPOp_eq_singleton_compl Fig1Lattice.zero

@[simp, grind =]
theorem elemPOp_a : elemPOp Fig1Lattice.a = {.b} :=
  elemPOp_eq_singleton_compl Fig1Lattice.a

@[simp, grind =]
theorem elemPOp_b : elemPOp Fig1Lattice.b = {.c} :=
  elemPOp_eq_singleton_compl Fig1Lattice.b

@[simp, grind =]
theorem elemPOp_c : elemPOp Fig1Lattice.c = {.b} :=
  elemPOp_eq_singleton_compl Fig1Lattice.c

@[simp, grind =]
theorem elemPOp_one : elemPOp Fig1Lattice.one = {.zero} :=
  elemPOp_eq_singleton_compl Fig1Lattice.one

end Fig1Lattice

/-- Six-element modular lattice consisting of the diamond `M₃` (`zero < a, b, c < d`) topped with a
greatest element `one > d`. -/
inductive Fig2Lattice : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace Fig2Lattice

/-- Explicit `Fintype` enumeration of `Fig2Lattice` (automatically providing `WellFoundedGT` via
`Finite.to_wellFoundedGT`). -/
instance instFintype : Fintype Fig2Lattice where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig2Lattice` realizing `zero < a, b, c < d < one`. -/
def supFun : Fig2Lattice → Fig2Lattice → Fig2Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .d, _ => .d | _, .d => .d
  | .a, .a => .a | .b, .b => .b | .c, .c => .c
  | .a, .b => .d | .b, .a => .d | .a, .c => .d | .c, .a => .d | .b, .c => .d | .c, .b => .d

/-- Binary meet operation on `Fig2Lattice` realizing `zero < a, b, c < d < one`. -/
def infFun : Fig2Lattice → Fig2Lattice → Fig2Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .d, y => y | x, .d => x
  | .a, .a => .a | .b, .b => .b | .c, .c => .c
  | .a, .b => .zero | .b, .a => .zero | .a, .c => .zero
  | .c, .a => .zero | .b, .c => .zero | .c, .b => .zero

/-- Lattice structure on `Fig2Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig2Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation `≤` on `Fig2Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig2Lattice → Fig2Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig2Lattice`. -/
instance instOrderBot : OrderBot Fig2Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig2Lattice`. -/
instance instOrderTop : OrderTop Fig2Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig2Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig2Lattice := { instOrderBot, instOrderTop with }

/-- Modularity of the topped diamond lattice `Fig2Lattice`. -/
instance instIsModularLattice : IsModularLattice Fig2Lattice where
  sup_inf_le_assoc_of_le {x} y {z} := by cases x <;> cases y <;> cases z <;> decide

/-- In `Fig2Lattice`, the atom `a` has no pseudocomplement (`b` and `c` both annihilate `a`, yet
their join `d` satisfies `d ⊓ a = a ≠ zero`). -/
theorem not_exists_isPseudocomplementOf_a :
    ¬ ∃ z : Fig2Lattice, IsPseudocomplementOf z .a := by
  rintro ⟨z, hz⟩
  rw [isPseudocomplementOf_iff] at hz
  have hb : Fig2Lattice.b ≤ z := (hz .b).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hc : Fig2Lattice.c ≤ z := (hz .c).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hd : Fig2Lattice.d ≤ z := sup_le hb hc
  have hda : Fig2Lattice.d ⊓ .a = ⊥ := isOrthogonal_iff_inf_eq_bot.mp ((hz .d).mpr hd)
  revert hda; decide

/-- `Fig2Lattice` is a modular bounded lattice with ACC that is not pseudocomplemented. -/
theorem not_isPseudocomplementedPoset : ¬ IsPseudocomplementedPoset Fig2Lattice :=
  fun h ↦ not_exists_isPseudocomplementOf_a (h .a)

private lemma elemPOp_eq_pair {u v w : Fig2Lattice}
    (h : ∀ x : Fig2Lattice,
      (x ⊓ u = ⊥ ∧ ∀ y : Fig2Lattice, y ⊓ u = ⊥ → x ≤ y → y ≤ x) ↔ x = v ∨ x = w) :
    elemPOp u = {v, w} := by
  ext x
  simpa only [mem_elemPOp_iff, Maximal, mem_perpElem_iff, isOrthogonal_iff_inf_eq_bot,
    Set.mem_insert_iff, Set.mem_singleton_iff] using h x

private lemma pOp_pair_eq_singleton {u v w : Fig2Lattice}
    (h : ∀ x : Fig2Lattice,
      ((∀ y : Fig2Lattice, (y = u ∨ y = v) → x ⊓ y = ⊥) ∧
        ∀ z : Fig2Lattice, (∀ y : Fig2Lattice, (y = u ∨ y = v) → z ⊓ y = ⊥) → x ≤ z → z ≤ x) ↔
        x = w) :
    pOp {u, v} = {w} := by
  ext x
  simpa only [mem_pOp_iff, Maximal, mem_perpSet_iff, isOrthogonal_iff_inf_eq_bot,
    Set.mem_insert_iff, Set.mem_singleton_iff] using h x

@[simp, grind =] theorem elemPOp_zero : elemPOp Fig2Lattice.zero = {.one} :=
  elemPOp_bot_eq_singleton_top

@[simp, grind =] theorem elemPOp_a : elemPOp Fig2Lattice.a = {.b, .c} :=
  elemPOp_eq_pair fun x ↦ by cases x <;> decide

@[simp, grind =] theorem elemPOp_b : elemPOp Fig2Lattice.b = {.a, .c} :=
  elemPOp_eq_pair fun x ↦ by cases x <;> decide

@[simp, grind =] theorem elemPOp_c : elemPOp Fig2Lattice.c = {.a, .b} :=
  elemPOp_eq_pair fun x ↦ by cases x <;> decide

@[simp, grind =] theorem elemPOp_d : elemPOp Fig2Lattice.d = {.zero} := by
  ext x
  simp only [mem_elemPOp_iff, Maximal, mem_perpElem_iff, isOrthogonal_iff_inf_eq_bot,
    Set.mem_singleton_iff]
  cases x <;> decide

@[simp, grind =] theorem elemPOp_one : elemPOp Fig2Lattice.one = {.zero} :=
  elemPOp_top_eq_singleton_bot

/-- Double generalized pseudocomplementation `0^{pp} = {0}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_zero : pOp (elemPOp Fig2Lattice.zero) = {.zero} := by
  rw [elemPOp_zero, pOp_singleton, elemPOp_one]

/-- Double generalized pseudocomplementation `a^{pp} = {a}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_a : pOp (elemPOp Fig2Lattice.a) = {.a} := by
  rw [elemPOp_a]; exact pOp_pair_eq_singleton fun x ↦ by cases x <;> decide

/-- Double generalized pseudocomplementation `b^{pp} = {b}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_b : pOp (elemPOp Fig2Lattice.b) = {.b} := by
  rw [elemPOp_b]; exact pOp_pair_eq_singleton fun x ↦ by cases x <;> decide

/-- Double generalized pseudocomplementation `c^{pp} = {c}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_c : pOp (elemPOp Fig2Lattice.c) = {.c} := by
  rw [elemPOp_c]; exact pOp_pair_eq_singleton fun x ↦ by cases x <;> decide

/-- Double generalized pseudocomplementation `d^{pp} = {1}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_d : pOp (elemPOp Fig2Lattice.d) = {.one} := by
  rw [elemPOp_d, pOp_singleton, elemPOp_zero]

/-- Double generalized pseudocomplementation `1^{pp} = {1}` in `Fig2Lattice`. -/
theorem pOp_elemPOp_one : pOp (elemPOp Fig2Lattice.one) = {.one} := by
  rw [elemPOp_one, pOp_singleton, elemPOp_zero]

end Fig2Lattice

/-! ### Polar Invariance under `maxSet` and Antichain Equality under `SetEq1` -/

section TechnicalLemmas

section PolarMax

variable {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]

/-- Under ACC, taking maximal elements preserves the polar: `(Max A)^\perp = A^\perp`. -/
theorem perpSet_maxSet (A : Set P) : perpSet (maxSet A) = perpSet A := by
  refine Set.Subset.antisymm (fun a ha b hb ↦ ?_) (perpSet_anti (maxSet_subset A))
  obtain ⟨c, hc, hbc⟩ := exists_le_mem_maxSet hb
  exact (ha c hc).mono_right hbc

/-- Under ACC, double generalized pseudocomplementation equals `Max(A^{\perp\perp})`. -/
theorem pOp_pOp_eq_maxSet_perpSet_perpSet (A : Set P) :
    pOp (pOp A) = maxSet (perpSet (perpSet A)) := by
  rw [pOp_def, pOp_def, perpSet_maxSet]

/-- Under ACC, triple generalized pseudocomplementation equals `Max(A^{\perp\perp\perp})`. -/
theorem pOp_pOp_pOp_eq_maxSet_perpSet_perpSet_perpSet (A : Set P) :
    pOp (pOp (pOp A)) = maxSet (perpSet (perpSet (perpSet A))) := by
  rw [pOp_def (pOp (pOp A)), pOp_pOp_eq_maxSet_perpSet_perpSet, perpSet_maxSet]

end PolarMax

section AntichainEq

private lemma subset_of_isAntichain_of_setEq1 {P : Type*} [PartialOrder P] {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (h : SetEq1 A B) : A ⊆ B := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h.1 a ha
  obtain ⟨c, hc, hbc⟩ := h.2 b hb
  obtain rfl : a = c := hA.eq ha hc (hab.trans hbc)
  obtain rfl : a = b := le_antisymm hab hbc
  exact hb

/-- Two antichains `A, B` of a poset `P` satisfying `SetEq1 A B` (`A =₁ B`) are equal as sets. -/
theorem eq_of_isAntichain_of_setEq1 {P : Type*} [PartialOrder P] {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B) (h : SetEq1 A B) : A = B :=
  Set.Subset.antisymm (subset_of_isAntichain_of_setEq1 hA h)
    (subset_of_isAntichain_of_setEq1 hB h.symm)

end AntichainEq

end TechnicalLemmas

/-! ### Basic Calculus of `pOp` and `elemPOp` on Posets with `⊥` Satisfying ACC -/

section OperatorCalculus

section PosetWithoutACC

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- For every subset `A ⊆ P`, `A^p` is an antichain of `(P, ≤)`. -/
theorem isAntichain_pOp (A : Set P) : IsAntichain (· ≤ ·) (pOp A) :=
  isAntichain_maxSet (perpSet A)

/-- For every subset `A ⊆ P`, `A` and `A^p` are orthogonal (`A ⊥ A^p`). -/
theorem setOrthogonal_pOp (A : Set P) : SetOrthogonal A (pOp A) :=
  fun x hx _ hy ↦ ((pOp_subset_perpSet A hy) x hx).symm

/-- Evaluation `\emptyset^p = Max P`. -/
theorem pOp_empty : pOp (∅ : Set P) = maxSet (Set.univ : Set P) := by
  rw [pOp_def, perpSet_empty]

/-- Evaluation `{⊥}^p = Max P`. -/
theorem pOp_singleton_bot : pOp ({⊥} : Set P) = maxSet (Set.univ : Set P) := by
  rw [pOp_singleton, elemPOp_def, perpElem_bot]

/-- Evaluation `⊥^p = Max P`. -/
theorem elemPOp_bot : elemPOp (⊥ : P) = maxSet (Set.univ : Set P) := by
  rw [elemPOp_def, perpElem_bot]

/-- For every element `a : P`, `a^p` is an antichain of `(P, ≤)`. -/
theorem isAntichain_elemPOp (a : P) : IsAntichain (· ≤ ·) (elemPOp a) :=
  isAntichain_maxSet (perpElem a)

/-- For every element `a : P`, `{a}` and `a^p` are orthogonal (`{a} ⊥ a^p`). -/
theorem setOrthogonal_singleton_elemPOp (a : P) : SetOrthogonal {a} (elemPOp a) := by
  rw [← pOp_singleton]
  exact setOrthogonal_pOp {a}

end PosetWithoutACC

section PosetWithACC

variable {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]

/-- Under ACC, for any nonempty subset `A ⊆ P`, the set of existing pairwise greatest lower bounds
between `A` and `A^p` equals `{⊥}`. -/
theorem glb_pOp_eq_singleton_bot {A : Set P} (hA : A.Nonempty) :
    {m : P | ∃ x ∈ A, ∃ y ∈ pOp A, IsGLB {x, y} m} = {⊥} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro m ⟨x, hx, y, hy, hm⟩
    exact Set.mem_singleton_iff.mpr (hm.unique (setOrthogonal_pOp A x hx y hy))
  · rw [Set.singleton_subset_iff]
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := pOp_nonempty A
    exact ⟨x, hx, y, hy, setOrthogonal_pOp A x hx y hy⟩

/-- Under ACC, `\emptyset^{pp} = {⊥}`. -/
theorem pOp_pOp_empty : pOp (pOp (∅ : Set P)) = {⊥} := by
  rw [pOp_pOp_eq_maxSet_perpSet_perpSet, perpSet_empty, perpSet_univ, maxSet_singleton]

/-- Under ACC, `{⊥}^{pp} = {⊥}`. -/
theorem pOp_pOp_singleton_bot : pOp (pOp ({⊥} : Set P)) = {⊥} := by
  rw [pOp_singleton_bot, ← pOp_empty, pOp_pOp_empty]

/-- Under ACC, `(⊥^p)^p = {⊥}`. -/
theorem pOp_elemPOp_bot : pOp (elemPOp (⊥ : P)) = {⊥} := by
  rw [← pOp_singleton, pOp_pOp_singleton_bot]

/-- Extensivity of double generalized pseudocomplementation under ACC: `A ≤₁ A^{pp}`. -/
theorem le1_pOp_pOp (A : Set P) : SetLe1 A (pOp (pOp A)) := by
  rw [pOp_pOp_eq_maxSet_perpSet_perpSet]
  exact (setLe1_of_subset (subset_perpSet_perpSet A)).trans (le1_maxSet (perpSet (perpSet A)))

/-- Triple generalized pseudocomplementation law under ACC: `A^{ppp} = A^p`. -/
theorem pOp_pOp_pOp (A : Set P) : pOp (pOp (pOp A)) = pOp A := by
  rw [pOp_pOp_pOp_eq_maxSet_perpSet_perpSet_perpSet, perpSet_perpSet_perpSet, ← pOp_def]

/-- Antitonicity of `pOp` with respect to `≤₁`: `A ≤₁ B → B^p ≤₁ A^p`. -/
theorem pOp_anti_le1 {A B : Set P} (h : SetLe1 A B) : SetLe1 (pOp B) (pOp A) := by
  intro a ha
  refine exists_le_mem_maxSet fun b hb ↦ ?_
  obtain ⟨c, hc, hbc⟩ := h b hb
  exact ((pOp_subset_perpSet B ha) c hc).mono_right hbc

/-- Monotonicity of double `pOp` with respect to `≤₁`: `A ≤₁ B → A^{pp} ≤₁ B^{pp}`. -/
theorem pOp_pOp_mono_le1 {A B : Set P} (h : SetLe1 A B) : SetLe1 (pOp (pOp A)) (pOp (pOp B)) :=
  pOp_anti_le1 (pOp_anti_le1 h)

/-- Characterization `A ≤₁ B^p ↔ A ⊆ B^\perp` under ACC. -/
theorem le1_pOp_iff_subset_perpSet {A B : Set P} : SetLe1 A (pOp B) ↔ A ⊆ perpSet B := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ (setLe1_of_subset h).trans (le1_maxSet (perpSet B))⟩
  obtain ⟨b, hb, hab⟩ := h a ha
  exact isLowerSet_perpSet B hab (pOp_subset_perpSet B hb)

/-- Symmetric characterization `B ⊆ A^\perp ↔ B ≤₁ A^p` under ACC. -/
theorem subset_perpSet_iff_le1_pOp_symm {A B : Set P} : B ⊆ perpSet A ↔ SetLe1 B (pOp A) :=
  le1_pOp_iff_subset_perpSet.symm

/-- Crossed polar-dominance equivalence `A ⊆ B^\perp ↔ B ≤₁ A^p` under ACC. -/
theorem subset_perpSet_iff_le1_pOp_comm {A B : Set P} : A ⊆ perpSet B ↔ SetLe1 B (pOp A) := by
  rw [subset_perpSet_iff, le1_pOp_iff_subset_perpSet]

/-- Galois symmetry of `pOp` with respect to `≤₁`: `A ≤₁ B^p ↔ B ≤₁ A^p`. -/
theorem le1_pOp_comm {A B : Set P} : SetLe1 A (pOp B) ↔ SetLe1 B (pOp A) := by
  rw [le1_pOp_iff_subset_perpSet, subset_perpSet_iff, ← le1_pOp_iff_subset_perpSet]

/-- Equivalence of `A ≤₁ B^p`, `B ≤₁ A^p`, and `A ⊆ B^\perp` under ACC. -/
theorem tfae_le1_pOp (A B : Set P) :
    List.TFAE [SetLe1 A (pOp B), SetLe1 B (pOp A), A ⊆ perpSet B] := by
  tfae_have 1 ↔ 2 := le1_pOp_comm
  tfae_have 1 ↔ 3 := le1_pOp_iff_subset_perpSet
  tfae_finish

/-- Fixed-point characterization of double `pOp`: `A^{pp} = A` if and only if `A = B^p` for some
subset `B ⊆ P`. -/
theorem pOp_pOp_eq_self_iff {A : Set P} : pOp (pOp A) = A ↔ ∃ B : Set P, A = pOp B :=
  ⟨fun h ↦ ⟨pOp A, h.symm⟩, by rintro ⟨B, rfl⟩; exact pOp_pOp_pOp B⟩

/-- Left dominance reduction `A^p ≤₁ B ↔ A^\perp ≤₁ B` under ACC. -/
theorem pOp_le1_iff_perpSet_le1 {A B : Set P} : SetLe1 (pOp A) B ↔ SetLe1 (perpSet A) B :=
  ⟨fun h ↦ (le1_maxSet (perpSet A)).trans h,
   fun h ↦ (setLe1_of_subset (pOp_subset_perpSet A)).trans h⟩

/-- Polar inclusion criterion for `≤₁` between `pOp`-images: `A^p ≤₁ B^p ↔ A^\perp ⊆ B^\perp`. -/
theorem pOp_le1_pOp_iff_perpSet_subset {A B : Set P} :
    SetLe1 (pOp A) (pOp B) ↔ perpSet A ⊆ perpSet B := by
  rw [pOp_le1_iff_perpSet_le1, le1_pOp_iff_subset_perpSet]

/-- Kernel characterization of `pOp`: `A^p = B^p ↔ A^\perp = B^\perp`. -/
theorem pOp_eq_pOp_iff_perpSet_eq {A B : Set P} : pOp A = pOp B ↔ perpSet A = perpSet B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [pOp_def, pOp_def, h]⟩
  have h1 : SetLe1 (pOp A) (pOp B) := h ▸ SetLe1.refl (pOp A)
  have h2 : SetLe1 (pOp B) (pOp A) := h.symm ▸ SetLe1.refl (pOp B)
  exact Set.Subset.antisymm (pOp_le1_pOp_iff_perpSet_subset.mp h1)
    (pOp_le1_pOp_iff_perpSet_subset.mp h2)

/-- Elementwise extensivity `{a} ≤₁ (a^p)^p` under ACC. -/
theorem singleton_le1_pOp_elemPOp (a : P) : SetLe1 {a} (pOp (elemPOp a)) := by
  simpa only [pOp_singleton] using le1_pOp_pOp ({a} : Set P)

/-- Elementwise triple-operator reduction `((a^p)^p)^p = a^p` under ACC. -/
theorem pOp_pOp_elemPOp (a : P) : pOp (pOp (elemPOp a)) = elemPOp a := by
  simpa only [pOp_singleton] using pOp_pOp_pOp ({a} : Set P)

/-- Elementwise antitonicity `a ≤ b → b^p ≤₁ a^p` under ACC. -/
theorem elemPOp_anti_le1 {a b : P} (h : a ≤ b) : SetLe1 (elemPOp b) (elemPOp a) := by
  simpa only [pOp_singleton] using pOp_anti_le1 (singleton_setLe1_singleton_iff.mpr h)

/-- Elementwise antitonicity `{a} ≤₁ {b} → b^p ≤₁ a^p` under ACC. -/
theorem elemPOp_anti_singleton_le1 {a b : P} (h : SetLe1 {a} {b}) :
    SetLe1 (elemPOp b) (elemPOp a) :=
  elemPOp_anti_le1 (singleton_setLe1_singleton_iff.mp h)

/-- Elementwise double-operator monotonicity `a ≤ b → (a^p)^p ≤₁ (b^p)^p` under ACC. -/
theorem pOp_elemPOp_mono_le1 {a b : P} (h : a ≤ b) :
    SetLe1 (pOp (elemPOp a)) (pOp (elemPOp b)) :=
  pOp_anti_le1 (elemPOp_anti_le1 h)

/-- Elementwise double-operator monotonicity `{a} ≤₁ {b} → (a^p)^p ≤₁ (b^p)^p` under ACC. -/
theorem pOp_elemPOp_mono_singleton_le1 {a b : P} (h : SetLe1 {a} {b}) :
    SetLe1 (pOp (elemPOp a)) (pOp (elemPOp b)) :=
  pOp_elemPOp_mono_le1 (singleton_setLe1_singleton_iff.mp h)

/-- Elementwise Galois symmetry `{a} ≤₁ b^p ↔ {b} ≤₁ a^p` under ACC. -/
theorem singleton_le1_elemPOp_comm {a b : P} :
    SetLe1 {a} (elemPOp b) ↔ SetLe1 {b} (elemPOp a) := by
  simpa only [pOp_singleton] using (le1_pOp_comm (A := {a}) (B := {b}))

/-- Elementwise polar inclusion criterion `{a} ≤₁ b^p ↔ {a} ⊆ b^\perp` under ACC. -/
theorem singleton_le1_elemPOp_iff_singleton_subset_perpElem {a b : P} :
    SetLe1 {a} (elemPOp b) ↔ ({a} : Set P) ⊆ perpElem b := by
  simpa only [pOp_singleton, perpSet_singleton] using
    (le1_pOp_iff_subset_perpSet (A := {a}) (B := {b}))

/-- Elementwise membership criterion `{a} ≤₁ b^p ↔ a ∈ b^\perp` under ACC. -/
theorem singleton_le1_elemPOp_iff_mem_perpElem {a b : P} :
    SetLe1 {a} (elemPOp b) ↔ a ∈ perpElem b := by
  rw [singleton_le1_elemPOp_iff_singleton_subset_perpElem, Set.singleton_subset_iff]

/-- Elementwise orthogonality criterion `(∃ z ∈ b^p, a ≤ z) ↔ IsOrthogonal a b` under ACC. -/
theorem exists_mem_elemPOp_ge_iff_isOrthogonal {a b : P} :
    (∃ z ∈ elemPOp b, a ≤ z) ↔ IsOrthogonal a b := by
  rw [← singleton_setLe1_iff, singleton_le1_elemPOp_iff_mem_perpElem, mem_perpElem_iff]

/-- Elementwise equivalence of `{a} ≤₁ b^p`, `{b} ≤₁ a^p`, and `{a} ⊆ b^\perp` under ACC. -/
theorem tfae_singleton_le1_elemPOp (a b : P) :
    List.TFAE [SetLe1 {a} (elemPOp b), SetLe1 {b} (elemPOp a), ({a} : Set P) ⊆ perpElem b] := by
  tfae_have 1 ↔ 2 := singleton_le1_elemPOp_comm
  tfae_have 1 ↔ 3 := singleton_le1_elemPOp_iff_singleton_subset_perpElem
  tfae_finish

/-- Elementwise left dominance reduction `a^p ≤₁ {b} ↔ a^\perp ≤₁ {b}` under ACC. -/
theorem elemPOp_le1_singleton_iff {a b : P} :
    SetLe1 (elemPOp a) {b} ↔ SetLe1 (perpElem a) {b} := by
  simpa only [pOp_singleton, perpSet_singleton] using
    (pOp_le1_iff_perpSet_le1 (A := {a}) (B := {b}))

/-- Elementwise polar inclusion criterion `a^p ≤₁ b^p ↔ a^\perp ⊆ b^\perp` under ACC. -/
theorem elemPOp_le1_elemPOp_iff {a b : P} :
    SetLe1 (elemPOp a) (elemPOp b) ↔ perpElem a ⊆ perpElem b := by
  simpa only [pOp_singleton, perpSet_singleton] using
    (pOp_le1_pOp_iff_perpSet_subset (A := {a}) (B := {b}))

/-- Elementwise kernel characterization `a^p = b^p ↔ a^\perp = b^\perp` under ACC. -/
theorem elemPOp_eq_elemPOp_iff {a b : P} : elemPOp a = elemPOp b ↔ perpElem a = perpElem b := by
  simpa only [pOp_singleton, perpSet_singleton] using
    (pOp_eq_pOp_iff_perpSet_eq (A := {a}) (B := {b}))

/-- Under ACC, `a^p = {⊥}` if and only if `a^\perp = {⊥}`. -/
theorem elemPOp_eq_singleton_bot_iff_perpElem_eq_singleton_bot {a : P} :
    elemPOp a = {⊥} ↔ perpElem a = {⊥} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun x hx ↦ ?_) ?_, fun h ↦ by
    rw [elemPOp_def, h, maxSet_singleton]⟩
  · obtain ⟨m, hm, hxm⟩ := exists_le_mem_maxSet hx
    have hmbot : m = ⊥ := Set.mem_singleton_iff.mp (h ▸ hm)
    exact Set.mem_singleton_iff.mpr (le_bot_iff.mp (hxm.trans_eq hmbot))
  · rw [Set.singleton_subset_iff]
    exact bot_mem_perpElem a

/-- Dense-element upward closure under ACC: if `a ≤ b` and `a^p = {⊥}`, then `b^p = {⊥}`. -/
theorem elemPOp_eq_singleton_bot_of_le {a b : P} (hab : a ≤ b) (ha : elemPOp a = {⊥}) :
    elemPOp b = {⊥} := by
  have hle : SetLe1 (elemPOp b) {⊥} := ha ▸ elemPOp_anti_le1 hab
  rw [setLe1_singleton_iff] at hle
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (le_bot_iff.mp (hle x hx))) ?_
  obtain ⟨x, hx⟩ := elemPOp_nonempty b
  rw [Set.singleton_subset_iff]
  rwa [le_bot_iff.mp (hle x hx)] at hx

/-- Under ACC, `{x : P | elemPOp x = {⊥}}` is an upper set (order filter in the poset sense). -/
theorem isUpperSet_elemPOp_eq_singleton_bot : IsUpperSet {x : P | elemPOp x = {⊥}} :=
  fun _ _ hab ha ↦ elemPOp_eq_singleton_bot_of_le hab ha

end PosetWithACC

section SemilatticeInfWithACC

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [WellFoundedGT S]

/-- In a meet-semilattice with `⊥` satisfying ACC, `A ∧ A^p = {⊥}` for every nonempty `A ⊆ S`. -/
theorem setInf_pOp_eq_singleton_bot {A : Set S} (hA : A.Nonempty) :
    setInf A (pOp A) = {⊥} :=
  (setOrthogonal_iff_setInf_eq_singleton_bot hA (pOp_nonempty A)).mp (setOrthogonal_pOp A)

/-- In a meet-semilattice with `⊥` satisfying ACC, `{a} ∧ a^p = {⊥}` for every `a : S`. -/
theorem setInf_singleton_elemPOp (a : S) : setInf {a} (elemPOp a) = {⊥} := by
  rw [← pOp_singleton]
  exact setInf_pOp_eq_singleton_bot (Set.singleton_nonempty a)

end SemilatticeInfWithACC

end OperatorCalculus

namespace Fig2Lattice

/-- Strictness witness for double-`pOp` extensivity: in `Fig2Lattice`, `d^{pp} = {one} ≠ {d}`. -/
theorem pOp_elemPOp_d_ne_singleton : pOp (elemPOp Fig2Lattice.d) ≠ {Fig2Lattice.d} := by
  rw [pOp_elemPOp_d]
  intro h
  have hone : Fig2Lattice.one ∈ ({Fig2Lattice.d} : Set Fig2Lattice) := h ▸ Set.mem_singleton _
  revert hone; decide

end Fig2Lattice

/-! ### Meet-Semilattice and Lattice Properties of `pOp` and Sharpness Witnesses -/

section SemilatticeAndLatticeLaws

section MeetSemilattice

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [WellFoundedGT S]

/-- In a meet-semilattice with `⊥` satisfying ACC, `A ∧ (A ∧ B)^p =₁ A ∧ B^p` for nonempty subsets
`A, B ⊆ S`. -/
theorem setInf_pOp_setInf_eq1 {A B : Set S} (hA : A.Nonempty) (hB : B.Nonempty) :
    SetEq1 (setInf A (pOp (setInf A B))) (setInf A (pOp B)) := by
  refine ⟨?_, (pOp_anti_le1 (setInf_le1_right A B)).setInf_left A⟩
  have hAB : setInf (setInf A B) (pOp (setInf A B)) = {⊥} :=
    setInf_pOp_eq_singleton_bot (setInf_nonempty hA hB)
  have hsub : setInf A (pOp (setInf A B)) ⊆ perpSet B := by
    rintro _ ⟨a, ha, u, hu, rfl⟩ b hb
    rw [isOrthogonal_iff_inf_eq_bot, inf_right_comm, ← Set.mem_singleton_iff, ← hAB]
    exact ⟨a ⊓ b, ⟨a, ha, b, hb, rfl⟩, u, hu, rfl⟩
  have hle : SetLe1 (setInf A (pOp (setInf A B))) (pOp B) :=
    le1_pOp_iff_subset_perpSet.mpr hsub
  rintro _ ⟨a, ha, u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hle (a ⊓ u) ⟨a, ha, u, hu, rfl⟩
  exact ⟨a ⊓ v, ⟨a, ha, v, hv, rfl⟩, le_inf inf_le_left huv⟩

/-- Unconditional form of `setInf_pOp_setInf_eq1` valid for all subsets `A, B ⊆ S` (including empty
subsets). -/
theorem setInf_pOp_setInf_eq1' (A B : Set S) :
    SetEq1 (setInf A (pOp (setInf A B))) (setInf A (pOp B)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [setInf_empty_left]
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [setInf_empty_right]
      exact SetEq1.refl _
    · exact setInf_pOp_setInf_eq1 hA hB

/-- Elementwise Huntington–Birkhoff meet law `{x} ∧ (x ⊓ y)^p =₁ {x} ∧ y^p` in a meet-semilattice
with `⊥` satisfying ACC. -/
theorem setInf_singleton_elemPOp_inf_eq1 (x y : S) :
    SetEq1 (setInf {x} (elemPOp (x ⊓ y))) (setInf {x} (elemPOp y)) := by
  have h := setInf_pOp_setInf_eq1 (Set.singleton_nonempty x) (Set.singleton_nonempty y)
  simpa only [setInf_singleton_singleton, pOp_singleton] using h

/-- In a meet-semilattice with `⊥` satisfying ACC, `(A ∧ B)^{pp} ≤₁ A^{pp} ∧ B^{pp}` for all
subsets `A, B ⊆ S`. -/
theorem pOp_pOp_setInf_le1 (A B : Set S) :
    SetLe1 (pOp (pOp (setInf A B))) (setInf (pOp (pOp A)) (pOp (pOp B))) :=
  le1_setInf (pOp_pOp_mono_le1 (setInf_le1_left A B)) (pOp_pOp_mono_le1 (setInf_le1_right A B))

end MeetSemilattice

section Lattice

variable {L : Type*} [Lattice L] [OrderBot L] [WellFoundedGT L]

/-- In a lattice with `⊥` satisfying ACC, `(A ∨ B)^p ≤₁ A^p ∧ B^p` for all nonempty subsets
`A, B ⊆ L`. -/
theorem pOp_setSup_le1_setInf_pOp {A B : Set L} (hA : A.Nonempty) (hB : B.Nonempty) :
    SetLe1 (pOp (setSup A B)) (setInf (pOp A) (pOp B)) :=
  le1_setInf (pOp_anti_le1 (le1_setSup_left A hB)) (pOp_anti_le1 (le1_setSup_right hA B))

end Lattice

end SemilatticeAndLatticeLaws

namespace Fig2Lattice

/-- Strictness witness showing `(A ∧ B)^{pp} ≤₁ A^{pp} ∧ B^{pp}` cannot be strengthened to set
equality: in `Fig2Lattice`, `({a, b} ∧ {a, c})^{pp} = {a} ≠ {zero, a} = {a, b}^{pp} ∧ {a, c}^{pp}`.
-/
theorem pOp_pOp_setInf_ne :
    pOp (pOp (setInf {Fig2Lattice.a, .b} {Fig2Lattice.a, .c})) ≠
      setInf (pOp (pOp {Fig2Lattice.a, .b})) (pOp (pOp {Fig2Lattice.a, .c})) := by
  have hinf : setInf ({Fig2Lattice.a, .b} : Set Fig2Lattice) {.a, .c} = {.zero, .a} := by
    ext x
    simp only [mem_setInf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide
  have hp1 : pOp ({Fig2Lattice.zero, .a} : Set Fig2Lattice) = {.b, .c} := by
    ext x
    simp only [mem_pOp_iff, Maximal, mem_perpSet_iff, isOrthogonal_iff_inf_eq_bot,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide
  have hpp1 : pOp ({Fig2Lattice.b, .c} : Set Fig2Lattice) = {.a} := by
    rw [← elemPOp_a, pOp_elemPOp_a]
  have hab : pOp (pOp ({Fig2Lattice.a, .b} : Set Fig2Lattice)) = {.a, .b} := by
    rw [← elemPOp_c, pOp_pOp_elemPOp, elemPOp_c]
  have hac : pOp (pOp ({Fig2Lattice.a, .c} : Set Fig2Lattice)) = {.a, .c} := by
    rw [← elemPOp_b, pOp_pOp_elemPOp, elemPOp_b]
  rw [hinf, hp1, hpp1, hab, hac, hinf]
  intro h
  have hzero : Fig2Lattice.zero ∈ ({Fig2Lattice.a} : Set Fig2Lattice) :=
    h.symm ▸ Set.mem_insert Fig2Lattice.zero {Fig2Lattice.a}
  revert hzero; decide

/-- Strictness witness showing `(A ∨ B)^p ≤₁ A^p ∧ B^p` cannot be strengthened to set equality: in
`Fig2Lattice`, `({a} ∨ {b})^p = {zero} ≠ {zero, c} = a^p ∧ b^p`. -/
theorem pOp_setSup_ne_setInf_pOp :
    pOp (setSup {Fig2Lattice.a} {Fig2Lattice.b}) ≠
      setInf (elemPOp Fig2Lattice.a) (elemPOp Fig2Lattice.b) := by
  rw [setSup_singleton_singleton]
  have hab : Fig2Lattice.a ⊔ .b = .d := rfl
  rw [hab, pOp_singleton, elemPOp_d, elemPOp_a, elemPOp_b]
  intro h
  have hc : Fig2Lattice.c ∈ setInf ({Fig2Lattice.b, .c} : Set Fig2Lattice) {.a, .c} :=
    ⟨.c, Or.inr rfl, .c, Or.inr rfl, rfl⟩
  have hcz : Fig2Lattice.c ∈ ({Fig2Lattice.zero} : Set Fig2Lattice) := h ▸ hc
  revert hcz; decide

end Fig2Lattice

end Papers.arxiv_2610_35988
