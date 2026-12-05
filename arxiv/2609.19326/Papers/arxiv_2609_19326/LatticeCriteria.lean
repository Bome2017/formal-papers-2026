module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, "Posets of Hyper $(b,t)$-ary
   Partitions are Distributive Lattices", arXiv:2609.19326, https://arxiv.org/abs/2609.19326.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Order.Grade
public import Mathlib.Order.KrullDimension
import Mathlib.Data.Fintype.Order
import Mathlib.Order.JordanHolder

/-!
# Forbidden Sublattices, Covering-Join Lattice Criteria, and Rank Semimodularity

This module formalizes the general order- and lattice-theoretic criteria established and invoked in
Sections 2 and 3 of Elsa Selin Frankel, *Posets of Hyper $(b,t)$-ary Partitions are Distributive
Lattices* (`arXiv:2609.19326`):

1. **Hasse Covering Relations of $M_3$ and $N_5$, Modular/Distributive Laws, and Grätzer's
   Forbidden-Sublattice Characterizations**:
   - Exact covering (`CovBy`, `⋖`), non-covering, and cardinality identities for `DiamondM3` and
     `PentagonN5` matching the Hasse diagrams of Figure 1, equivalence between the modular identity
     `x ≤ y → x ⊔ (z ⊓ y) = (x ⊔ z) ⊓ y` and `IsModularLattice`, equivalence between the two
     distributive identities `x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)` and
     `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`, the `DistribLattice` upgrade
     `distribLatticeOfIsDistribLattice`, and Grätzer's forbidden-sublattice theorems
     `gratzer_isDistribLattice_iff` and `gratzer_isModularLattice_iff`.
2. **Björner–Edelman–Ziegler Lattice Criterion**:
   - Construction of a `Lattice` structure (`bjornerEdelmanZieglerLattice`) extending the ambient
     `PartialOrder` on any bounded poset with ascending and descending chain conditions
     (`[PartialOrder P] [BoundedOrder P] [WellFoundedLT P] [WellFoundedGT P]`) in which every pair
     of elements covering a common element admits a least upper bound, together with specializations
     to finite bounded posets (`bjornerEdelmanZieglerLatticeOfFinite`) and bounded posets of finite
     Krull dimension (`bjornerEdelmanZieglerLatticeOfKrullDimNeTop`).
3. **Stanley's Semimodularity and Rank-Modularity Characterizations**:
   - Equivalence for finite lattices (`stanley_graded_semimodular_iff`) between existence of an
     `ℕ`-grading satisfying the submodular rank inequality `ρ(x ⊓ y) + ρ(x ⊔ y) ≤ ρ(x) + ρ(y)` and
     the weak upper-semimodular covering property `x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y`,
     the fixed-grading submodular and supermodular inequalities `stanley_semimodular_of_covBy_sup`
     and `stanley_supermodular_of_inf_covBy`, and the finite graded modularity equivalence
     `stanley_modular_iff_grade_add`
     (`IsModularLattice L ↔ ∀ x y, ρ(x) + ρ(y) = ρ(x ⊓ y) + ρ(x ⊔ y)`).

## Main declarations

- `diamondM3InstFintype`, `diamondM3_card`, `diamondM3_bot_covBy_a`, `diamondM3_bot_covBy_b`,
  `diamondM3_bot_covBy_c`, `diamondM3_a_covBy_top`, `diamondM3_b_covBy_top`,
  `diamondM3_c_covBy_top`, `pentagonN5_bot_covBy_a`, `pentagonN5_a_covBy_b`,
  `pentagonN5_b_covBy_top`, `pentagonN5_bot_covBy_c`, `pentagonN5_c_covBy_top`,
  `pentagonN5_not_a_covBy_top`.
- `isModularLattice_iff_modular_eq`, `distrib_sup_inf_iff_inf_sup`,
  `distribLatticeOfIsDistribLattice`, `distribLatticeOfIsDistribLattice_toLattice`,
  `gratzer_isDistribLattice_iff`, `gratzer_isModularLattice_iff`.
- `bjornerEdelmanZieglerLattice`, `bjornerEdelmanZieglerLattice_toPartialOrder`,
  `bjornerEdelmanZieglerLatticeOfFinite`, `bjornerEdelmanZieglerLatticeOfFinite_toPartialOrder`,
  `bjornerEdelmanZieglerLatticeOfKrullDimNeTop`,
  `bjornerEdelmanZieglerLatticeOfKrullDimNeTop_toPartialOrder`.
- `stanley_semimodular_of_covBy_sup`, `stanley_supermodular_of_inf_covBy`,
  `stanley_graded_semimodular_iff`, `stanley_modular_iff_grade_add`.

## Source correspondence

- `main.tex` Section 2:
  - Modular law (`main.tex:178-181`): `isModularLattice_iff_modular_eq`.
  - Equivalence of the two distributive laws (`main.tex:182-187`): `distrib_sup_inf_iff_inf_sup`,
    `distribLatticeOfIsDistribLattice`, `distribLatticeOfIsDistribLattice_toLattice`.
  - Grätzer's distributive forbidden-sublattice theorem (`main.tex:189-191`):
    `gratzer_isDistribLattice_iff`.
  - Figure 1 Hasse diagrams of $M_3$ and $N_5$ (`\label{fig:subim1}`, `main.tex:193-233`):
    `diamondM3InstFintype`, `diamondM3_card`,
    `diamondM3_bot_covBy_a`, `diamondM3_bot_covBy_b`, `diamondM3_bot_covBy_c`,
    `diamondM3_a_covBy_top`, `diamondM3_b_covBy_top`, `diamondM3_c_covBy_top`,
    `pentagonN5_bot_covBy_a`, `pentagonN5_a_covBy_b`, `pentagonN5_b_covBy_top`,
    `pentagonN5_bot_covBy_c`, `pentagonN5_c_covBy_top`, `pentagonN5_not_a_covBy_top`.
  - Grätzer's modular forbidden-sublattice theorem (`main.tex:237-239`):
    `gratzer_isModularLattice_iff`.
- `main.tex` Section 3:
  - Björner–Edelman–Ziegler lattice criterion (`main.tex:315-317`):
    `bjornerEdelmanZieglerLattice`, `bjornerEdelmanZieglerLattice_toPartialOrder`,
    `bjornerEdelmanZieglerLatticeOfFinite`, `bjornerEdelmanZieglerLatticeOfFinite_toPartialOrder`,
    `bjornerEdelmanZieglerLatticeOfKrullDimNeTop`,
    `bjornerEdelmanZieglerLatticeOfKrullDimNeTop_toPartialOrder`.
  - Stanley's upper-semimodular rank equivalence (`main.tex:352-359`):
    `stanley_graded_semimodular_iff`, `stanley_semimodular_of_covBy_sup`,
    `stanley_supermodular_of_inf_covBy`.
  - Stanley's modular rank-additivity equivalence (`main.tex:361-366`):
    `stanley_modular_iff_grade_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19326

open PaperLib (IsDistribLattice DiamondM3)

/-! ### 1. Hasse Covering Relations of $M_3$ and $N_5$ and Grätzer's Characterizations -/

section GratzerForbiddenSublattices

/-- Explicit five-element `Fintype` structure on the diamond lattice `DiamondM3`. -/
instance diamondM3InstFintype : Fintype DiamondM3 where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

/-- The diamond lattice `DiamondM3` has cardinality `5`. -/
@[simp, grind =]
theorem diamondM3_card : Fintype.card DiamondM3 = 5 := rfl

private lemma diamondM3_covBy_of_le_ne {x y : DiamondM3} (hle : x ≤ y) (hne : x ≠ y)
    (h : ∀ z : DiamondM3, x ≤ z → z ≤ y → z = x ∨ z = y) : x ⋖ y :=
  covBy_of_eq_or_eq (lt_of_le_of_ne hle hne) h

/-- In `DiamondM3`, the first atom `.a` covers `.bot`. -/
theorem diamondM3_bot_covBy_a : (DiamondM3.bot : DiamondM3) ⋖ .a :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

/-- In `DiamondM3`, the second atom `.b` covers `.bot`. -/
theorem diamondM3_bot_covBy_b : (DiamondM3.bot : DiamondM3) ⋖ .b :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

/-- In `DiamondM3`, the third atom `.c` covers `.bot`. -/
theorem diamondM3_bot_covBy_c : (DiamondM3.bot : DiamondM3) ⋖ .c :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

/-- In `DiamondM3`, `.top` covers the first atom `.a`. -/
theorem diamondM3_a_covBy_top : (DiamondM3.a : DiamondM3) ⋖ .top :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

/-- In `DiamondM3`, `.top` covers the second atom `.b`. -/
theorem diamondM3_b_covBy_top : (DiamondM3.b : DiamondM3) ⋖ .top :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

/-- In `DiamondM3`, `.top` covers the third atom `.c`. -/
theorem diamondM3_c_covBy_top : (DiamondM3.c : DiamondM3) ⋖ .top :=
  diamondM3_covBy_of_le_ne (by decide) (by decide) (by intro z; cases z <;> decide)

private lemma pentagonN5_covBy_of_lt {x y : PentagonN5} (hlt : x < y)
    (h : ∀ z : PentagonN5, x ≤ z → z ≤ y → z = x ∨ z = y) : x ⋖ y :=
  covBy_of_eq_or_eq hlt h

/-- In `PentagonN5`, the lower chain element `.a` covers `.bot`. -/
theorem pentagonN5_bot_covBy_a : (PentagonN5.bot : PentagonN5) ⋖ .a :=
  pentagonN5_covBy_of_lt (by decide) (by intro z; cases z <;> decide)

/-- In `PentagonN5`, the upper chain element `.b` covers `.a`. -/
theorem pentagonN5_a_covBy_b : (PentagonN5.a : PentagonN5) ⋖ .b :=
  pentagonN5_covBy_of_lt (by decide) (by intro z; cases z <;> decide)

/-- In `PentagonN5`, `.top` covers the upper chain element `.b`. -/
theorem pentagonN5_b_covBy_top : (PentagonN5.b : PentagonN5) ⋖ .top :=
  pentagonN5_covBy_of_lt (by decide) (by intro z; cases z <;> decide)

/-- In `PentagonN5`, the side element `.c` covers `.bot`. -/
theorem pentagonN5_bot_covBy_c : (PentagonN5.bot : PentagonN5) ⋖ .c :=
  pentagonN5_covBy_of_lt (by decide) (by intro z; cases z <;> decide)

/-- In `PentagonN5`, `.top` covers the side element `.c`. -/
theorem pentagonN5_c_covBy_top : (PentagonN5.c : PentagonN5) ⋖ .top :=
  pentagonN5_covBy_of_lt (by decide) (by intro z; cases z <;> decide)

/-- In `PentagonN5`, `.top` does not cover `.a` because `.b` lies strictly between them. -/
theorem pentagonN5_not_a_covBy_top : ¬ ((PentagonN5.a : PentagonN5) ⋖ .top) :=
  not_covBy_of_lt_of_lt PentagonN5.a_lt_b (by decide : (PentagonN5.b : PentagonN5) < .top)

/-- A lattice `L` satisfies `IsModularLattice L` if and only if for all `x, y, z : L`,
`x ≤ y` implies `x ⊔ (z ⊓ y) = (x ⊔ z) ⊓ y`. -/
theorem isModularLattice_iff_modular_eq {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ∀ x y z : L, x ≤ y → x ⊔ (z ⊓ y) = (x ⊔ z) ⊓ y := by
  constructor
  · intro h x y z hxy
    exact (sup_inf_assoc_of_le z hxy).symm
  · intro h
    exact ⟨fun {x} z {y} hxy ↦ (h x y z hxy).ge⟩

/-- In any lattice `L`, join distributes over meet (`∀ x y z, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)`)
if and only if meet distributes over join (`∀ x y z, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`). -/
theorem distrib_sup_inf_iff_inf_sup {L : Type*} [Lattice L] :
    (∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) ↔
      (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) := by
  constructor
  · intro h x y z
    symm
    calc
      (x ⊓ y) ⊔ (x ⊓ z) = ((x ⊓ y) ⊔ x) ⊓ ((x ⊓ y) ⊔ z) := h (x ⊓ y) x z
      _ = x ⊓ ((x ⊓ y) ⊔ z) := by rw [sup_of_le_right inf_le_left]
      _ = x ⊓ (z ⊔ (x ⊓ y)) := by rw [sup_comm]
      _ = x ⊓ ((z ⊔ x) ⊓ (z ⊔ y)) := by rw [h z x y]
      _ = (x ⊓ (z ⊔ x)) ⊓ (z ⊔ y) := by rw [← inf_assoc]
      _ = x ⊓ (z ⊔ y) := by rw [inf_of_le_left (le_sup_right : x ≤ z ⊔ x)]
      _ = x ⊓ (y ⊔ z) := by rw [sup_comm]
  · intro h x y z
    symm
    calc
      (x ⊔ y) ⊓ (x ⊔ z) = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := h (x ⊔ y) x z
      _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_of_le_right le_sup_left]
      _ = x ⊔ (z ⊓ (x ⊔ y)) := by rw [inf_comm]
      _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [h z x y]
      _ = (x ⊔ (z ⊓ x)) ⊔ (z ⊓ y) := by rw [← sup_assoc]
      _ = x ⊔ (z ⊓ y) := by rw [sup_of_le_left (inf_le_right : z ⊓ x ≤ x)]
      _ = x ⊔ (y ⊓ z) := by rw [inf_comm]

/-- Upgrade a `Lattice L` satisfying the `Prop`-valued mixin `IsDistribLattice L` to a bundled
`DistribLattice L` extending the ambient lattice structure. -/
@[instance_reducible]
def distribLatticeOfIsDistribLattice {L : Type*} [Lattice L] (h : IsDistribLattice L) :
    DistribLattice L where
  __ := ‹Lattice L›
  le_sup_inf := by exact h.le_sup_inf

/-- The underlying `Lattice` of `distribLatticeOfIsDistribLattice h` is definitionally the ambient
`Lattice L`. -/
@[simp]
theorem distribLatticeOfIsDistribLattice_toLattice {L : Type*} [Lattice L]
    (h : IsDistribLattice L) :
    (distribLatticeOfIsDistribLattice h).toLattice = ‹Lattice L› := rfl

/-- Grätzer's forbidden-sublattice characterization of distributive lattices: a lattice `L` is
distributive (`IsDistribLattice L`) if and only if no sublattice of `L` is order-isomorphic to
`DiamondM3` or `PentagonN5`. -/
theorem gratzer_isDistribLattice_iff {L : Type*} [Lattice L] :
    IsDistribLattice L ↔
      (∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3)) ∧
        (∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5)) := by
  rw [isDistribLattice_iff_forall_sublattice_pentagonN5_and_modularM, and_comm]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun K ↦
    ⟨fun h ↦ ⟨fun e ↦ h.false (e.trans _root_.DiamondM3.orderIsoModularMFinThree)⟩,
      fun h ↦ ⟨fun e ↦ h.false (e.trans _root_.DiamondM3.orderIsoModularMFinThree.symm)⟩⟩

/-- Grätzer's forbidden-sublattice characterization of modular lattices: a lattice `L` is modular
(`IsModularLattice L`) if and only if no sublattice of `L` is order-isomorphic to `PentagonN5`. -/
theorem gratzer_isModularLattice_iff {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5) :=
  isModularLattice_iff_forall_sublattice_pentagonN5

end GratzerForbiddenSublattices

/-! ### 2. Björner–Edelman–Ziegler Lattice Criterion -/

section BjornerEdelmanZiegler

private lemma exists_covBy_le_of_lt {P : Type*} [PartialOrder P] [WellFoundedLT P]
    {z x : P} (hzx : z < x) : ∃ x₁ : P, z ⋖ x₁ ∧ x₁ ≤ x := by
  have hx : x ∈ Set.Ioc z x := ⟨hzx, le_rfl⟩
  let hne : (Set.Ioc z x).Nonempty := ⟨x, hx⟩
  have hmem := WellFounded.min_mem wellFounded_lt (Set.Ioc z x) hne
  refine ⟨WellFounded.min wellFounded_lt (Set.Ioc z x) hne, ⟨hmem.1, fun w hzw hwx₁ ↦ ?_⟩, hmem.2⟩
  exact WellFounded.not_lt_min wellFounded_lt (Set.Ioc z x) ⟨hzw, hwx₁.le.trans hmem.2⟩ hwx₁

private lemma isLUB_pair_iff {P : Type*} [Preorder P] {a b u : P} :
    IsLUB {a, b} u ↔ a ≤ u ∧ b ≤ u ∧ ∀ w : P, a ≤ w → b ≤ w → u ≤ w := by
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  tauto

private lemma bez_exists_isLUB_of_le {P : Type*} [PartialOrder P] [WellFoundedLT P]
    [WellFoundedGT P] (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) :
    ∀ z x y : P, z ≤ x → z ≤ y → ∃ u : P, IsLUB {x, y} u := by
  intro z
  refine WellFounded.induction (C := fun z ↦ ∀ x y : P, z ≤ x → z ≤ y → ∃ u : P, IsLUB {x, y} u)
    (wellFounded_gt (α := P)) z fun z ih x y hzx hzy ↦ ?_
  rcases eq_or_lt_of_le hzx with rfl | hzx_lt
  · refine ⟨y, isLUB_pair_iff.mpr ⟨hzy, le_rfl, fun _ _ h ↦ h⟩⟩
  rcases eq_or_lt_of_le hzy with rfl | hzy_lt
  · refine ⟨x, isLUB_pair_iff.mpr ⟨le_rfl, hzx, fun _ h _ ↦ h⟩⟩
  obtain ⟨x₁, hzx₁, hx₁x⟩ := exists_covBy_le_of_lt hzx_lt
  obtain ⟨y₁, hzy₁, hy₁y⟩ := exists_covBy_le_of_lt hzy_lt
  by_cases hxy₁ : x₁ = y₁
  · subst hxy₁
    exact ih x₁ hzx₁.lt x y hx₁x hy₁y
  · obtain ⟨s, hs⟩ := hcov hzx₁ hzy₁
    obtain ⟨hx₁s, hy₁s, hs_lub⟩ := isLUB_pair_iff.mp hs
    have hzs : z < s := lt_of_lt_of_le hzx₁.lt hx₁s
    obtain ⟨u₁, hu₁⟩ := ih x₁ hzx₁.lt x s hx₁x hx₁s
    obtain ⟨hu₁_x, hu₁_s, hu₁_lub⟩ := isLUB_pair_iff.mp hu₁
    obtain ⟨u₂, hu₂⟩ := ih y₁ hzy₁.lt y s hy₁y hy₁s
    obtain ⟨hu₂_y, hu₂_s, hu₂_lub⟩ := isLUB_pair_iff.mp hu₂
    obtain ⟨m, hm⟩ := ih s hzs u₁ u₂ hu₁_s hu₂_s
    obtain ⟨hm_u₁, hm_u₂, hm_lub⟩ := isLUB_pair_iff.mp hm
    refine ⟨m, isLUB_pair_iff.mpr ⟨hu₁_x.trans hm_u₁, hu₂_y.trans hm_u₂, fun w hxw hyw ↦ ?_⟩⟩
    have hsw : s ≤ w := hs_lub w (hx₁x.trans hxw) (hy₁y.trans hyw)
    exact hm_lub w (hu₁_lub w hxw hsw) (hu₂_lub w hyw hsw)

private lemma bez_exists_isGLB {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]
    (hjoin : ∀ x y : P, ∃ u : P, IsLUB {x, y} u) (x y : P) :
    ∃ m : P, IsGLB {x, y} m := by
  let S : Set P := {w : P | w ≤ x ∧ w ≤ y}
  have hbot : (⊥ : P) ∈ S := ⟨bot_le, bot_le⟩
  let hne : S.Nonempty := ⟨⊥, hbot⟩
  let m : P := WellFounded.min wellFounded_gt S hne
  have hm_mem : m ∈ S := WellFounded.min_mem wellFounded_gt S hne
  refine ⟨m, ?_⟩
  simp only [IsGLB, IsGreatest, lowerBounds, upperBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  refine ⟨hm_mem, fun w ⟨hwx, hwy⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hjoin m w
  obtain ⟨hmu, hwu, hu_lub⟩ := isLUB_pair_iff.mp hu
  have hu_mem : u ∈ S := ⟨hu_lub x hm_mem.1 hwx, hu_lub y hm_mem.2 hwy⟩
  have hnot_lt : ¬ m < u := WellFounded.not_lt_min wellFounded_gt S hu_mem
  have hum : u = m := by
    rcases eq_or_lt_of_le hmu with rfl | hlt
    · rfl
    · exact absurd hlt hnot_lt
  exact hwu.trans hum.le

private lemma bez_exists_sup_and_inf {P : Type*} [PartialOrder P] [BoundedOrder P]
    [WellFoundedLT P] [WellFoundedGT P]
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) :
    (∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u ∧ ∀ w : P, x ≤ w → y ≤ w → u ≤ w) ∧
      (∀ x y : P, ∃ m : P, m ≤ x ∧ m ≤ y ∧ ∀ w : P, w ≤ x → w ≤ y → w ≤ m) := by
  have hjoin : ∀ x y : P, ∃ u : P, IsLUB {x, y} u :=
    fun x y ↦ bez_exists_isLUB_of_le hcov ⊥ x y bot_le bot_le
  have hmeet : ∀ x y : P, ∃ m : P, IsGLB {x, y} m := bez_exists_isGLB hjoin
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hjoin x y
    exact ⟨u, isLUB_pair_iff.mp hu⟩
  · obtain ⟨m, hm⟩ := hmeet x y
    refine ⟨m, hm.1 (Set.mem_insert x {y}), hm.1 (Set.mem_insert_of_mem x rfl),
      fun w hwx hwy ↦ hm.2 ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact hwx
    · rw [Set.mem_singleton_iff.mp hzy]
      exact hwy

/-- Björner–Edelman–Ziegler lattice criterion: any bounded poset satisfying both ascending and
descending chain conditions (`[WellFoundedLT P]` and `[WellFoundedGT P]`) in which every pair of
elements covering a common element admits a least upper bound is a lattice (extending the ambient
`PartialOrder P`). -/
@[instance_reducible]
noncomputable def bjornerEdelmanZieglerLattice {P : Type*} [PartialOrder P] [BoundedOrder P]
    [WellFoundedLT P] [WellFoundedGT P]
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) : Lattice P :=
  let hex :
      (∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u ∧ ∀ w : P, x ≤ w → y ≤ w → u ≤ w) ∧
        (∀ x y : P, ∃ m : P, m ≤ x ∧ m ≤ y ∧ ∀ w : P, w ≤ x → w ≤ y → w ≤ m) :=
    by exact bez_exists_sup_and_inf hcov
  { ‹PartialOrder P› with
    sup x y := (hex.1 x y).choose
    le_sup_left x y := by exact (hex.1 x y).choose_spec.1
    le_sup_right x y := by exact (hex.1 x y).choose_spec.2.1
    sup_le x y w hxw hyw := by exact (hex.1 x y).choose_spec.2.2 w hxw hyw
    inf x y := (hex.2 x y).choose
    inf_le_left x y := by exact (hex.2 x y).choose_spec.1
    inf_le_right x y := by exact (hex.2 x y).choose_spec.2.1
    le_inf w x y hwx hwy := by exact (hex.2 x y).choose_spec.2.2 w hwx hwy }

/-- The underlying `PartialOrder` of `bjornerEdelmanZieglerLattice hcov` coincides with the ambient
`PartialOrder P`. -/
@[simp]
theorem bjornerEdelmanZieglerLattice_toPartialOrder {P : Type*} [PartialOrder P] [BoundedOrder P]
    [WellFoundedLT P] [WellFoundedGT P]
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) :
    (bjornerEdelmanZieglerLattice hcov).toPartialOrder = ‹PartialOrder P› := rfl

/-- Specialization of the Björner–Edelman–Ziegler lattice criterion to finite bounded posets. -/
@[instance_reducible]
noncomputable def bjornerEdelmanZieglerLatticeOfFinite {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Finite P]
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) : Lattice P :=
  bjornerEdelmanZieglerLattice hcov

/-- The underlying `PartialOrder` of `bjornerEdelmanZieglerLatticeOfFinite hcov` coincides with the
ambient `PartialOrder P`. -/
@[simp]
theorem bjornerEdelmanZieglerLatticeOfFinite_toPartialOrder {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Finite P]
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) :
    (bjornerEdelmanZieglerLatticeOfFinite hcov).toPartialOrder = ‹PartialOrder P› := rfl

private lemma wellFoundedLT_and_GT_of_krullDim_ne_top {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hdim : Order.krullDim P ≠ ⊤) : WellFoundedLT P ∧ WellFoundedGT P := by
  have hne : Nonempty P := ⟨⊥⟩
  have hfd : FiniteDimensionalOrder P :=
    (not_infiniteDimensionalOrder_iff (α := P)).mp (mt Order.krullDim_eq_top_iff.mpr hdim)
  let r : SetRel P P := {(a, b) : P × P | a < b}
  have hr_wf : r.IsWellFounded := SetRel.IsWellFounded.of_finiteDimensional r
  have hrinv_wf : r.inv.IsWellFounded := SetRel.IsWellFounded.inv_of_finiteDimensional r
  exact ⟨⟨hr_wf.apply⟩, ⟨hrinv_wf.apply⟩⟩

/-- Specialization of the Björner–Edelman–Ziegler lattice criterion to bounded posets of finite
Krull dimension (`Order.krullDim P ≠ ⊤`). -/
@[instance_reducible]
noncomputable def bjornerEdelmanZieglerLatticeOfKrullDimNeTop {P : Type*} [PartialOrder P]
    [BoundedOrder P] (hdim : Order.krullDim P ≠ ⊤)
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) : Lattice P :=
  let hwf : WellFoundedLT P ∧ WellFoundedGT P := by
    exact wellFoundedLT_and_GT_of_krullDim_ne_top hdim
  let _ : WellFoundedLT P := hwf.1
  let _ : WellFoundedGT P := hwf.2
  bjornerEdelmanZieglerLattice hcov

/-- The underlying `PartialOrder` of `bjornerEdelmanZieglerLatticeOfKrullDimNeTop hdim hcov`
coincides with the ambient `PartialOrder P`. -/
@[simp]
theorem bjornerEdelmanZieglerLatticeOfKrullDimNeTop_toPartialOrder {P : Type*} [PartialOrder P]
    [BoundedOrder P] (hdim : Order.krullDim P ≠ ⊤)
    (hcov : ∀ {x y z : P}, z ⋖ x → z ⋖ y → ∃ u : P, IsLUB {x, y} u) :
    (bjornerEdelmanZieglerLatticeOfKrullDimNeTop hdim hcov).toPartialOrder =
      ‹PartialOrder P› := rfl

end BjornerEdelmanZiegler

/-! ### 3. Stanley's Semimodularity and Rank-Modularity Characterizations -/

section StanleySemimodularAndModular

private lemma grade_nat_eq_add_one_of_covBy {L : Type*} [Preorder L] [GradeOrder ℕ L] {a b : L}
    (hab : a ⋖ b) : grade ℕ b = grade ℕ a + 1 :=
  (Order.succ_eq_iff_covBy.mpr (hab.grade ℕ)).symm

private lemma isUpperModularLattice_of_finite_weakUpperModular {L : Type*} [Lattice L] [Finite L]
    (hcov : ∀ x y : L, x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y) :
    IsUpperModularLattice L := by
  classical
  cases nonempty_fintype L
  refine ⟨fun {x y} hxy ↦ ?_⟩
  suffices ∀ (n : ℕ) (x y : L), (Set.Icc (x ⊓ y) y).toFinset.card = n → x ⊓ y ⋖ x → y ⋖ x ⊔ y by
    exact this _ x y rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hcard hxy
    rcases eq_or_lt_of_le (inf_le_right : x ⊓ y ≤ y) with heq | hlt
    · have hyx : y ≤ x := inf_eq_right.mp heq
      have hsup : x ⊔ y = x := sup_of_le_left hyx
      rw [hsup, ← heq]
      exact hxy
    · by_cases hcov_y : x ⊓ y ⋖ y
      · exact (hcov x y hxy hcov_y).2
      · obtain ⟨a, hcov_a, hay⟩ := exists_covBy_le_of_lt hlt
        have hay_lt : a < y := lt_of_le_of_ne hay fun h ↦ hcov_y (h ▸ hcov_a)
        have ha_inf : x ⊓ a = x ⊓ y :=
          le_antisymm (le_inf inf_le_left (inf_le_right.trans hay))
            (le_inf inf_le_left hcov_a.le)
        have hcov_x' : x ⊓ a ⋖ x := by rwa [ha_inf]
        have hcov_a' : x ⊓ a ⋖ a := by rwa [ha_inf]
        have ha_b : a ⋖ x ⊔ a := (hcov x a hcov_x' hcov_a').2
        let b : L := x ⊔ a
        have hb_inf_le : b ⊓ y ≤ b := inf_le_left
        have ha_le_binf : a ≤ b ⊓ y := le_inf le_sup_right hay_lt.le
        have hbinf_ne_b : b ⊓ y ≠ b := by
          intro hby
          have hx_le_y : x ≤ y := le_sup_left.trans (inf_eq_left.mp hby)
          exact hxy.ne (inf_of_le_left hx_le_y)
        have hbinf_eq_a : b ⊓ y = a := by
          rcases ha_b.eq_or_eq ha_le_binf hb_inf_le with h1 | h2
          · exact h1
          · exact absurd h2 hbinf_ne_b
        have hcov_by : b ⊓ y ⋖ b := by rwa [hbinf_eq_a]
        have hsub : (Set.Icc (b ⊓ y) y).toFinset ⊂ (Set.Icc (x ⊓ y) y).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x ⊓ y, ?_, ?_⟩
            · simp only [Set.mem_toFinset, Set.mem_Icc]
              exact ⟨le_rfl, inf_le_right⟩
            · simp only [Set.mem_toFinset, Set.mem_Icc, hbinf_eq_a, not_and]
              intro hle _
              exact hcov_a.lt.not_ge hle
          · intro z hz
            simp only [Set.mem_toFinset, Set.mem_Icc] at hz ⊢
            exact ⟨hcov_a.le.trans (hbinf_eq_a.symm.le.trans hz.1), hz.2⟩
        have hcard_lt : (Set.Icc (b ⊓ y) y).toFinset.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        have hy_bsup : y ⋖ b ⊔ y := ih _ hcard_lt b y rfl hcov_by
        have hbsup_eq : b ⊔ y = x ⊔ y := by
          dsimp only [b]
          rw [sup_assoc, sup_of_le_right hay_lt.le]
        rwa [hbsup_eq] at hy_bsup

private lemma grade_submodular_of_isUpperModular {L : Type*} [Lattice L] [GradeOrder ℕ L]
    [IsUpperModularLattice L] (x y : L) :
    grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) ≤ grade ℕ x + grade ℕ y := by
  suffices ∀ (n : ℕ) (x y : L), grade ℕ y - grade ℕ (x ⊓ y) = n →
      grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) ≤ grade ℕ x + grade ℕ y by
    exact this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    rcases eq_or_lt_of_le (inf_le_right : x ⊓ y ≤ y) with heq | hlt
    · have hyx : y ≤ x := inf_eq_right.mp heq
      rw [heq, sup_of_le_left hyx, add_comm]
    · obtain ⟨y₁, hcov_y₁, hy₁_le⟩ := exists_covBy_le_of_lt hlt
      have hx_inf_y₁ : x ⊓ y₁ = x ⊓ y :=
        le_antisymm (le_inf inf_le_left (inf_le_right.trans hy₁_le))
          (le_inf inf_le_left hcov_y₁.le)
      have hcov_y₁' : x ⊓ y₁ ⋖ y₁ := by rwa [hx_inf_y₁]
      have hx_cov_sup : x ⋖ x ⊔ y₁ := covBy_sup_of_inf_covBy_right hcov_y₁'
      have hgrade_sup₁ : grade ℕ (x ⊔ y₁) = grade ℕ x + 1 :=
        grade_nat_eq_add_one_of_covBy hx_cov_sup
      have hy₁_le_inf : y₁ ≤ (x ⊔ y₁) ⊓ y := le_inf le_sup_right hy₁_le
      have hlt_inf : x ⊓ y < (x ⊔ y₁) ⊓ y := lt_of_lt_of_le hcov_y₁.lt hy₁_le_inf
      have hgrade_lt : grade ℕ (x ⊓ y) < grade ℕ ((x ⊔ y₁) ⊓ y) := grade_strictMono hlt_inf
      have hgrade_le_y : grade ℕ ((x ⊔ y₁) ⊓ y) ≤ grade ℕ y := grade_mono inf_le_right
      have hmeas_lt : grade ℕ y - grade ℕ ((x ⊔ y₁) ⊓ y) < n := by
        rw [← hn]; omega
      have hstep := ih _ hmeas_lt (x ⊔ y₁) y rfl
      have hsup_eq : (x ⊔ y₁) ⊔ y = x ⊔ y := by
        rw [sup_assoc, sup_of_le_right hy₁_le]
      rw [hsup_eq, hgrade_sup₁] at hstep
      omega

/-- Fixed-grading direction of Stanley's semimodularity theorem: in any finite `ℕ`-graded lattice
`L`, if covering a meet propagates to being covered by the join
(`∀ x y, x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y`), then `grade ℕ` satisfies the submodular
rank inequality `grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) ≤ grade ℕ x + grade ℕ y`. -/
theorem stanley_semimodular_of_covBy_sup {L : Type*} [Lattice L] [Finite L] [GradeOrder ℕ L]
    (hcov : ∀ x y : L, x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y) (x y : L) :
    grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) ≤ grade ℕ x + grade ℕ y := by
  let _ : IsUpperModularLattice L := isUpperModularLattice_of_finite_weakUpperModular hcov
  exact grade_submodular_of_isUpperModular x y

private lemma isLowerModularLattice_of_finite_weakLowerModular {L : Type*} [Lattice L] [Finite L]
    (hcov : ∀ x y : L, x ⋖ x ⊔ y → y ⋖ x ⊔ y → x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y) :
    IsLowerModularLattice L := by
  have hdual : IsUpperModularLattice Lᵒᵈ :=
    isUpperModularLattice_of_finite_weakUpperModular (L := Lᵒᵈ) fun x y hx hy ↦ by
      have h := hcov (OrderDual.ofDual x) (OrderDual.ofDual y) hx.ofDual hy.ofDual
      exact ⟨h.1.toDual, h.2.toDual⟩
  exact inferInstanceAs (IsLowerModularLattice (OrderDual Lᵒᵈ))

private lemma exists_le_covBy_of_lt {P : Type*} [PartialOrder P] [WellFoundedGT P]
    {x z : P} (hxz : x < z) : ∃ x₁ : P, x ≤ x₁ ∧ x₁ ⋖ z := by
  obtain ⟨y, hzy, hyx⟩ := exists_covBy_le_of_lt (P := Pᵒᵈ)
    (OrderDual.toDual_lt_toDual.mpr hxz)
  exact ⟨OrderDual.ofDual y, hyx, hzy.ofDual⟩

private lemma grade_supermodular_of_isLowerModular {L : Type*} [Lattice L] [GradeOrder ℕ L]
    [WellFoundedGT L] [IsLowerModularLattice L] (x y : L) :
    grade ℕ x + grade ℕ y ≤ grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) := by
  suffices ∀ (n : ℕ) (x y : L), grade ℕ (x ⊔ y) - grade ℕ y = n →
      grade ℕ x + grade ℕ y ≤ grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) by
    exact this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    rcases eq_or_lt_of_le (le_sup_right : y ≤ x ⊔ y) with heq | hlt
    · have hxy : x ≤ y := sup_eq_right.mp heq.symm
      rw [← heq, inf_of_le_left hxy, add_comm]
    · obtain ⟨y₁, hy_le, hcov_y₁⟩ := exists_le_covBy_of_lt hlt
      have hx_sup_y₁ : x ⊔ y₁ = x ⊔ y :=
        le_antisymm (sup_le le_sup_left hcov_y₁.le)
          (sup_le le_sup_left (hy_le.trans le_sup_right))
      have hcov_y₁' : y₁ ⋖ x ⊔ y₁ := by rwa [hx_sup_y₁]
      have hinf_cov_x : x ⊓ y₁ ⋖ x := inf_covBy_of_covBy_sup_right hcov_y₁'
      have hgrade_x : grade ℕ x = grade ℕ (x ⊓ y₁) + 1 :=
        grade_nat_eq_add_one_of_covBy hinf_cov_x
      have hsup_le_y₁ : (x ⊓ y₁) ⊔ y ≤ y₁ := sup_le inf_le_right hy_le
      have hlt_sup : (x ⊓ y₁) ⊔ y < x ⊔ y := lt_of_le_of_lt hsup_le_y₁ hcov_y₁.lt
      have hgrade_lt : grade ℕ ((x ⊓ y₁) ⊔ y) < grade ℕ (x ⊔ y) := grade_strictMono hlt_sup
      have hgrade_le_sup : grade ℕ y ≤ grade ℕ ((x ⊓ y₁) ⊔ y) := grade_mono le_sup_right
      have hmeas_lt : grade ℕ ((x ⊓ y₁) ⊔ y) - grade ℕ y < n := by
        rw [← hn]; omega
      have hstep := ih _ hmeas_lt (x ⊓ y₁) y rfl
      have hinf_eq : (x ⊓ y₁) ⊓ y = x ⊓ y := by
        rw [inf_assoc, inf_of_le_right hy_le]
      rw [hinf_eq] at hstep
      omega

/-- Dual fixed-grading supermodularity theorem: in any finite `ℕ`-graded lattice `L`, if being
covered by a join propagates down to covering the meet
(`∀ x y, x ⋖ x ⊔ y → y ⋖ x ⊔ y → x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y`), then `grade ℕ` satisfies the supermodular
rank inequality `grade ℕ x + grade ℕ y ≤ grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y)`. -/
theorem stanley_supermodular_of_inf_covBy {L : Type*} [Lattice L] [Finite L] [GradeOrder ℕ L]
    (hcov : ∀ x y : L, x ⋖ x ⊔ y → y ⋖ x ⊔ y → x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y) (x y : L) :
    grade ℕ x + grade ℕ y ≤ grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) := by
  let _ : IsLowerModularLattice L := isLowerModularLattice_of_finite_weakLowerModular hcov
  exact grade_supermodular_of_isLowerModular x y

private lemma exists_compositionSeries_of_le {X : Type*} [Lattice X] [Finite X]
    [JordanHolderLattice X] (hmax_iff : ∀ {a b : X}, JordanHolderLattice.IsMaximal a b ↔ a ⋖ b)
    {a b : X} (hab : a ≤ b) :
    ∃ s : CompositionSeries X, s.head = a ∧ s.last = b := by
  classical
  cases nonempty_fintype X
  suffices ∀ (n : ℕ) (a b : X), (Set.Icc a b).toFinset.card = n → a ≤ b →
      ∃ s : CompositionSeries X, s.head = a ∧ s.last = b by
    exact this _ a b rfl hab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hcard hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
    · obtain ⟨c, hle_ac, hcov_cb⟩ := exists_le_covBy_of_lt hlt
      have hsub : (Set.Icc a c).toFinset ⊂ (Set.Icc a b).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨b, ?_, ?_⟩
          · simp only [Set.mem_toFinset, Set.mem_Icc]
            exact ⟨hab, le_rfl⟩
          · simp only [Set.mem_toFinset, Set.mem_Icc, not_and]
            intro _ hbc
            exact hcov_cb.lt.not_ge hbc
        · intro z hz
          simp only [Set.mem_toFinset, Set.mem_Icc] at hz ⊢
          exact ⟨hz.1, hz.2.trans hcov_cb.le⟩
      have hcard_lt : (Set.Icc a c).toFinset.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      obtain ⟨s, hs_head, hs_last⟩ := ih _ hcard_lt a c rfl hle_ac
      have hstep : JordanHolderLattice.IsMaximal s.last b := by
        rw [hs_last, hmax_iff]
        exact hcov_cb
      refine ⟨s.snoc b hstep, ?_, ?_⟩
      · rw [RelSeries.head_snoc, hs_head]
      · exact RelSeries.last_snoc _ _ _

private lemma exists_gradeOrder_of_finite_upperModular {L : Type*} [Lattice L] [Finite L]
    [IsUpperModularLattice L] : Nonempty (GradeOrder ℕ L) := by
  classical
  by_cases hne : Nonempty L
  · cases nonempty_fintype L
    let _ : BoundedOrder L := Fintype.toBoundedOrder L
    let _ : IsWeakLowerModularLattice Lᵒᵈ := inferInstance
    let _ : JordanHolderLattice Lᵒᵈ := inferInstance
    have hmax_iff : ∀ {u v : Lᵒᵈ}, JordanHolderLattice.IsMaximal u v ↔ u ⋖ v := fun {u v} ↦ Iff.rfl
    have hex_series : ∀ x : L,
        ∃ s : CompositionSeries Lᵒᵈ,
          s.head = OrderDual.toDual x ∧ s.last = OrderDual.toDual (⊥ : L) :=
      fun x ↦ exists_compositionSeries_of_le hmax_iff (OrderDual.toDual_le_toDual.mpr bot_le)
    let rk : L → ℕ := fun x ↦ (hex_series x).choose.length
    have hrk_eq : ∀ (x : L) (s : CompositionSeries Lᵒᵈ),
        s.head = OrderDual.toDual x → s.last = OrderDual.toDual (⊥ : L) → s.length = rk x := by
      intro x s hs_head hs_last
      have hspec := (hex_series x).choose_spec
      exact (CompositionSeries.jordan_holder s (hex_series x).choose
        (hs_head.trans hspec.1.symm) (hs_last.trans hspec.2.symm)).length_eq
    have hrk_cov : ∀ {a b : L}, a ⋖ b → rk b = rk a + 1 := by
      intro a b hab
      obtain ⟨sa, hsa_head, hsa_last⟩ := hex_series a
      have hstep : JordanHolderLattice.IsMaximal (OrderDual.toDual b) sa.head := by
        rw [hsa_head, hmax_iff]
        exact hab.toDual
      let sb : CompositionSeries Lᵒᵈ := sa.cons (OrderDual.toDual b) hstep
      have hsb_len := hrk_eq b sb (RelSeries.head_cons _ _ _)
        ((RelSeries.last_cons _ _ _).trans hsa_last)
      have hsa_len := hrk_eq a sa hsa_head hsa_last
      simp only [sb, RelSeries.cons_length] at hsb_len
      omega
    have hrk_lt : ∀ {a b : L}, a < b → rk a < rk b := by
      intro a b hab
      obtain ⟨s, hs_head, hs_last⟩ :=
        exists_compositionSeries_of_le hmax_iff (OrderDual.toDual_le_toDual.mpr hab.le)
      obtain ⟨sa, hsa_head, hsa_last⟩ := hex_series a
      have hconn : s.last = sa.head := hs_last.trans hsa_head.symm
      let sb : CompositionSeries Lᵒᵈ := s.smash sa hconn
      have hsb_len := hrk_eq b sb ((RelSeries.head_smash hconn).trans hs_head)
        ((RelSeries.last_smash hconn).trans hsa_last)
      have hsa_len := hrk_eq a sa hsa_head hsa_last
      have hs_pos : 0 < s.length := by
        by_contra h0
        have hs0 : s.length = 0 := Nat.eq_zero_of_not_pos h0
        have heq := RelSeries.subsingleton_of_length_eq_zero hs0 s.head_mem s.last_mem
        rw [hs_head, hs_last] at heq
        exact hab.ne' (OrderDual.toDual.injective heq)
      simp only [sb, RelSeries.smash_length] at hsb_len
      omega
    exact ⟨{
      grade := rk
      grade_strictMono := fun a b hab ↦ hrk_lt hab
      covBy_grade := fun a b hab ↦ Order.succ_eq_iff_covBy.mp (hrk_cov hab).symm }⟩
  · have _ : IsEmpty L := not_nonempty_iff.mp hne
    exact ⟨{
      grade := isEmptyElim
      grade_strictMono := fun a ↦ isEmptyElim a
      covBy_grade := fun a ↦ isEmptyElim a }⟩

/-- Stanley's upper-semimodularity characterization: a finite lattice `L` admits an `ℕ`-grading
satisfying the submodular rank inequality `ρ(x ⊓ y) + ρ(x ⊔ y) ≤ ρ(x) + ρ(y)` if and only if
whenever two elements `x, y : L` both cover their meet `x ⊓ y`, they are both covered by their join
`x ⊔ y`. -/
theorem stanley_graded_semimodular_iff {L : Type*} [Lattice L] [Finite L] :
    (∃ g : GradeOrder ℕ L, ∀ x y : L,
        @grade ℕ L _ _ g (x ⊓ y) + @grade ℕ L _ _ g (x ⊔ y) ≤
          @grade ℕ L _ _ g x + @grade ℕ L _ _ g y) ↔
      ∀ x y : L, x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y := by
  constructor
  · rintro ⟨g, hsub⟩ x y hcov_x hcov_y
    let _ : GradeOrder ℕ L := g
    by_cases hxy : x = y
    · subst hxy
      rw [inf_idem] at hcov_x
      exact absurd hcov_x covBy_irrefl
    · have hx_lt_sup : x < x ⊔ y :=
        lt_of_le_of_ne le_sup_left fun hsup ↦ by
          have hyx : y ≤ x := le_sup_right.trans hsup.symm.le
          exact hcov_y.ne (inf_of_le_right hyx)
      have hy_lt_sup : y < x ⊔ y :=
        lt_of_le_of_ne le_sup_right fun hsup ↦ by
          have hxy' : x ≤ y := le_sup_left.trans hsup.symm.le
          exact hcov_x.ne (inf_of_le_left hxy')
      have hgx : grade ℕ x = grade ℕ (x ⊓ y) + 1 := grade_nat_eq_add_one_of_covBy hcov_x
      have hgy : grade ℕ y = grade ℕ (x ⊓ y) + 1 := grade_nat_eq_add_one_of_covBy hcov_y
      have hgsup_gt_x : grade ℕ x < grade ℕ (x ⊔ y) := grade_strictMono hx_lt_sup
      have hgsup_gt_y : grade ℕ y < grade ℕ (x ⊔ y) := grade_strictMono hy_lt_sup
      have hle := hsub x y
      have hgsup_eq_x : grade ℕ (x ⊔ y) = grade ℕ x + 1 := by omega
      have hgsup_eq_y : grade ℕ (x ⊔ y) = grade ℕ y + 1 := by omega
      exact ⟨covBy_iff_lt_covBy_grade.mpr ⟨hx_lt_sup, Order.succ_eq_iff_covBy.mp hgsup_eq_x.symm⟩,
        covBy_iff_lt_covBy_grade.mpr ⟨hy_lt_sup, Order.succ_eq_iff_covBy.mp hgsup_eq_y.symm⟩⟩
  · intro hcov
    let _ : IsUpperModularLattice L := isUpperModularLattice_of_finite_weakUpperModular hcov
    obtain ⟨g⟩ := exists_gradeOrder_of_finite_upperModular (L := L)
    exact ⟨g, fun x y ↦ @grade_submodular_of_isUpperModular L _ g _ x y⟩

/-- Stanley's rank-modularity characterization: a finite `ℕ`-graded lattice `L` is modular if and
only if its rank function satisfies `grade ℕ x + grade ℕ y = grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y)`
for all `x, y : L`. -/
theorem stanley_modular_iff_grade_add {L : Type*} [Lattice L] [Finite L] [GradeOrder ℕ L] :
    IsModularLattice L ↔ ∀ x y : L, grade ℕ x + grade ℕ y = grade ℕ (x ⊓ y) + grade ℕ (x ⊔ y) := by
  constructor
  · intro hmod x y
    let _ : IsModularLattice L := hmod
    have hle := stanley_semimodular_of_covBy_sup
      (fun a b ha hb ↦ ⟨covBy_sup_of_inf_covBy_right hb, covBy_sup_of_inf_covBy_left ha⟩) x y
    have hge := stanley_supermodular_of_inf_covBy
      (fun a b ha hb ↦ ⟨inf_covBy_of_covBy_sup_right hb, inf_covBy_of_covBy_sup_left ha⟩) x y
    omega
  · intro hadd
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
    have hsup_eq : (x ⊔ y) ⊔ z = y ⊔ z := by
      rw [sup_right_comm, sup_of_le_right hxz, sup_comm]
    have hinf_eq : x ⊓ (y ⊓ z) = x ⊓ y := by
      rw [← inf_assoc, inf_right_comm, inf_of_le_left hxz]
    have h1 := hadd (x ⊔ y) z
    have h2 := hadd x (y ⊓ z)
    have h3 := hadd x y
    have h4 := hadd y z
    rw [hsup_eq] at h1
    rw [hinf_eq] at h2
    have hgrade_eq : grade ℕ (x ⊔ (y ⊓ z)) = grade ℕ ((x ⊔ y) ⊓ z) := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.ge
    · exact absurd hgrade_eq (grade_strictMono hlt).ne

end StanleySemimodularAndModular

end Papers.arxiv_2609_19326
