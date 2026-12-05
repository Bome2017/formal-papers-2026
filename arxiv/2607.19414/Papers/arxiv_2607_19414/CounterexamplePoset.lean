module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, "Two questions of
   Kowalski-Słomczyńska", arXiv:2607.19414, https://arxiv.org/abs/2607.19414. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Pseudocomplemented.PPMorphism
public import Mathlib.Data.Finset.Card

/-!
# The Eight-Element Counterexample Poset $P$ and Its Dual Algebra $\mathbf{A} = \varepsilon(P)$

Construction of the height-$2$ eight-element poset `GyenisPoset` from Gyenis (`arXiv:2607.19414`,
Section 1) and its dual distributive $p$-algebra `GyenisAlgebra := (UpperSet GyenisPoset)ᵒᵈ`:

1. **Poset Structure (`GyenisPoset`)**:
   Four maximal elements `a`, `b`, `c`, `d` and four minimal elements `t_abc`, `t_abd`, `t_acd`,
   `t_bcd` with the covering relations `t_uvw ≤ u, v, w` and no other nontrivial comparisons.
2. **Maximal Elements and Maximal Majorants**:
   Explicit characterizations of `IsMax`, `IsMin`, `Order.maxFinset`, `Order.maxSet`,
   `Order.maxAboveFinset`, and `Order.maxAbove` on all eight elements, establishing that
   `Order.maxFinset GyenisPoset` has cardinality `4`, every minimal element has `3` maximal
   majorants, every element has `1` or `3` maximal majorants, and no element $x$ satisfies
   `|\mathrm{M}(x)| = 2` (in particular, `\mathrm{M}(x) = \{u, v\}` is impossible for distinct
   `u ≠ v`).
3. **Dual Algebra (`GyenisAlgebra`)**:
   The dual algebra `(UpperSet GyenisPoset)ᵒᵈ`, a finite distributive $p$-algebra modeling
   `FirstOrder.Language.pAlgVariety`.

## Main declarations

- `Papers.«arxiv-2607.19414».GyenisPoset`
- `Papers.«arxiv-2607.19414».GyenisPoset.instPartialOrder`
- `Papers.«arxiv-2607.19414».GyenisPoset.instFintype`
- `Papers.«arxiv-2607.19414».GyenisAlgebra`
- `Papers.«arxiv-2607.19414».GyenisPoset.isMax_iff`
- `Papers.«arxiv-2607.19414».GyenisPoset.isMin_iff`
- `Papers.«arxiv-2607.19414».GyenisPoset.card_maxFinset`
- `Papers.«arxiv-2607.19414».GyenisPoset.card_maxAboveFinset`
- `Papers.«arxiv-2607.19414».GyenisPoset.not_exists_card_maxAboveFinset_eq_two`
- `Papers.«arxiv-2607.19414».GyenisPoset.not_exists_maxAbove_eq_pair`
- `Papers.«arxiv-2607.19414».GyenisPoset.not_exists_maxAbove_eq_ab`
-/

public section

namespace Papers.arxiv_2607_19414

open scoped ComplPseudocomplementedLattice

/-- The eight-element poset $P$ of height $2$ with four maximal elements `a`, `b`, `c`, `d`
and four minimal elements `t_abc`, `t_abd`, `t_acd`, `t_bcd` satisfying `t_uvw ≤ u, v, w`. -/
inductive GyenisPoset : Type
  | a : GyenisPoset
  | b : GyenisPoset
  | c : GyenisPoset
  | d : GyenisPoset
  | t_abc : GyenisPoset
  | t_abd : GyenisPoset
  | t_acd : GyenisPoset
  | t_bcd : GyenisPoset
  deriving DecidableEq

namespace GyenisPoset

/-- Boolean decision procedure for the partial order on `GyenisPoset`. -/
@[expose]
def leBool : GyenisPoset → GyenisPoset → Bool
  | .a, .a | .b, .b | .c, .c | .d, .d => true
  | .t_abc, .t_abc | .t_abc, .a | .t_abc, .b | .t_abc, .c => true
  | .t_abd, .t_abd | .t_abd, .a | .t_abd, .b | .t_abd, .d => true
  | .t_acd, .t_acd | .t_acd, .a | .t_acd, .c | .t_acd, .d => true
  | .t_bcd, .t_bcd | .t_bcd, .b | .t_bcd, .c | .t_bcd, .d => true
  | _, _ => false

/-- Partial order relation `≤` on `GyenisPoset`. -/
@[expose]
def le (x y : GyenisPoset) : Prop :=
  leBool x y = true

instance instLE : LE GyenisPoset where
  le := le

/-- Definitional expansion of `≤` on `GyenisPoset`. -/
theorem le_def (x y : GyenisPoset) : (x ≤ y) = (leBool x y = true) :=
  rfl

instance instDecidableLE : DecidableRel (· ≤ · : GyenisPoset → GyenisPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

instance instPartialOrder : PartialOrder GyenisPoset where
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    rw [le_def] at hxy hyz ⊢
    cases x <;> cases y <;> cases z <;> simp_all [leBool]
  le_antisymm x y hxy hyx := by
    rw [le_def] at hxy hyx
    cases x <;> cases y <;> simp_all [leBool]

instance instDecidableLT : DecidableRel (· < · : GyenisPoset → GyenisPoset → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

instance instInhabited : Inhabited GyenisPoset :=
  ⟨.a⟩

/-- Explicit equivalence `GyenisPoset ≃ Fin 8`. -/
@[expose]
def equivFin8 : GyenisPoset ≃ Fin 8 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
    | .t_abc => 4
    | .t_abd => 5
    | .t_acd => 6
    | .t_bcd => 7
  invFun i :=
    match i with
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .d
    | ⟨4, _⟩ => .t_abc
    | ⟨5, _⟩ => .t_abd
    | ⟨6, _⟩ => .t_acd
    | ⟨7, _⟩ => .t_bcd
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype GyenisPoset :=
  Fintype.ofEquiv (Fin 8) equivFin8.symm

/-- `GyenisPoset` has cardinality `8`. -/
@[simp]
theorem card_gyenisPoset : Fintype.card GyenisPoset = 8 := by
  rw [Fintype.card_congr equivFin8, Fintype.card_fin]

/-! ### Order Relations and Covering Structure -/

@[simp]
theorem a_le_iff {y : GyenisPoset} : GyenisPoset.a ≤ y ↔ y = .a := by
  cases y <;> decide

@[simp]
theorem b_le_iff {y : GyenisPoset} : GyenisPoset.b ≤ y ↔ y = .b := by
  cases y <;> decide

@[simp]
theorem c_le_iff {y : GyenisPoset} : GyenisPoset.c ≤ y ↔ y = .c := by
  cases y <;> decide

@[simp]
theorem d_le_iff {y : GyenisPoset} : GyenisPoset.d ≤ y ↔ y = .d := by
  cases y <;> decide

@[simp]
theorem t_abc_le_iff {y : GyenisPoset} :
    GyenisPoset.t_abc ≤ y ↔ y = .t_abc ∨ y = .a ∨ y = .b ∨ y = .c := by
  cases y <;> decide

@[simp]
theorem t_abd_le_iff {y : GyenisPoset} :
    GyenisPoset.t_abd ≤ y ↔ y = .t_abd ∨ y = .a ∨ y = .b ∨ y = .d := by
  cases y <;> decide

@[simp]
theorem t_acd_le_iff {y : GyenisPoset} :
    GyenisPoset.t_acd ≤ y ↔ y = .t_acd ∨ y = .a ∨ y = .c ∨ y = .d := by
  cases y <;> decide

@[simp]
theorem t_bcd_le_iff {y : GyenisPoset} :
    GyenisPoset.t_bcd ≤ y ↔ y = .t_bcd ∨ y = .b ∨ y = .c ∨ y = .d := by
  cases y <;> decide

/-! ### Maximal and Minimal Elements -/

@[simp]
theorem isMax_a : IsMax GyenisPoset.a := by
  intro y hy
  obtain rfl : y = .a := a_le_iff.mp hy
  exact le_rfl

@[simp]
theorem isMax_b : IsMax GyenisPoset.b := by
  intro y hy
  obtain rfl : y = .b := b_le_iff.mp hy
  exact le_rfl

@[simp]
theorem isMax_c : IsMax GyenisPoset.c := by
  intro y hy
  obtain rfl : y = .c := c_le_iff.mp hy
  exact le_rfl

@[simp]
theorem isMax_d : IsMax GyenisPoset.d := by
  intro y hy
  obtain rfl : y = .d := d_le_iff.mp hy
  exact le_rfl

@[simp]
theorem not_isMax_t_abc : ¬ IsMax GyenisPoset.t_abc :=
  fun h ↦ by have : GyenisPoset.a ≤ .t_abc := h (by decide); revert this; decide

@[simp]
theorem not_isMax_t_abd : ¬ IsMax GyenisPoset.t_abd :=
  fun h ↦ by have : GyenisPoset.a ≤ .t_abd := h (by decide); revert this; decide

@[simp]
theorem not_isMax_t_acd : ¬ IsMax GyenisPoset.t_acd :=
  fun h ↦ by have : GyenisPoset.a ≤ .t_acd := h (by decide); revert this; decide

@[simp]
theorem not_isMax_t_bcd : ¬ IsMax GyenisPoset.t_bcd :=
  fun h ↦ by have : GyenisPoset.b ≤ .t_bcd := h (by decide); revert this; decide

/-- Characterization of maximal elements in `GyenisPoset`: exactly `{a, b, c, d}`. -/
theorem isMax_iff (x : GyenisPoset) :
    IsMax x ↔ x = .a ∨ x = .b ∨ x = .c ∨ x = .d := by
  cases x <;> simp

/-- Characterization of minimal elements in `GyenisPoset`: exactly
`{t_abc, t_abd, t_acd, t_bcd}`. -/
theorem isMin_iff (x : GyenisPoset) :
    IsMin x ↔ x = .t_abc ∨ x = .t_abd ∨ x = .t_acd ∨ x = .t_bcd := by
  cases x
  · simp only [reduceCtorEq, or_self, iff_false]
    intro h
    have hle : GyenisPoset.a ≤ .t_abc := h (by decide)
    revert hle; decide
  · simp only [reduceCtorEq, or_self, iff_false]
    intro h
    have hle : GyenisPoset.b ≤ .t_abc := h (by decide)
    revert hle; decide
  · simp only [reduceCtorEq, or_self, iff_false]
    intro h
    have hle : GyenisPoset.c ≤ .t_abc := h (by decide)
    revert hle; decide
  · simp only [reduceCtorEq, or_self, iff_false]
    intro h
    have hle : GyenisPoset.d ≤ .t_abd := h (by decide)
    revert hle; decide
  · simp only [true_or, iff_true]
    intro y hy
    cases y <;> revert hy <;> decide
  · simp only [true_or, or_true, iff_true]
    intro y hy
    cases y <;> revert hy <;> decide
  · simp only [true_or, or_true, iff_true]
    intro y hy
    cases y <;> revert hy <;> decide
  · simp only [or_true, iff_true]
    intro y hy
    cases y <;> revert hy <;> decide

/-- `GyenisPoset` has height $2$: there is no strict $3$-element chain `x < y < z`. -/
theorem not_exists_chain_three :
    ¬ ∃ x y z : GyenisPoset, x < y ∧ y < z := by
  rintro ⟨x, y, z, hxy, hyz⟩
  have hxy' : x ≤ y ∧ ¬ y ≤ x := lt_iff_le_not_ge.mp hxy
  have hyz' : y ≤ z ∧ ¬ z ≤ y := lt_iff_le_not_ge.mp hyz
  cases x <;> cases y <;> cases z <;> simp_all [le_def, leBool]

/-! ### `Order.maxFinset`, `Order.maxAboveFinset`, and `Order.maxAbove` -/

/-- The finset of maximal elements of `GyenisPoset` is `{a, b, c, d}`. -/
theorem maxFinset_eq : Order.maxFinset GyenisPoset = {.a, .b, .c, .d} := by
  ext x
  rw [Order.mem_maxFinset, isMax_iff]
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- The set of maximal elements of `GyenisPoset` is `{a, b, c, d}`. -/
theorem maxSet_eq : Order.maxSet GyenisPoset = {.a, .b, .c, .d} := by
  rw [← Order.coe_maxFinset, maxFinset_eq]
  simp

/-- `GyenisPoset` has exactly `4` maximal elements. -/
@[simp]
theorem card_maxFinset : (Order.maxFinset GyenisPoset).card = 4 := by
  rw [maxFinset_eq]
  decide

@[simp]
theorem maxAboveFinset_a : Order.maxAboveFinset GyenisPoset.a = {.a} := by
  ext x; rw [Order.mem_maxAboveFinset, a_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_b : Order.maxAboveFinset GyenisPoset.b = {.b} := by
  ext x; rw [Order.mem_maxAboveFinset, b_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_c : Order.maxAboveFinset GyenisPoset.c = {.c} := by
  ext x; rw [Order.mem_maxAboveFinset, c_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_d : Order.maxAboveFinset GyenisPoset.d = {.d} := by
  ext x; rw [Order.mem_maxAboveFinset, d_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_t_abc :
    Order.maxAboveFinset GyenisPoset.t_abc = {.a, .b, .c} := by
  ext x; rw [Order.mem_maxAboveFinset, t_abc_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_t_abd :
    Order.maxAboveFinset GyenisPoset.t_abd = {.a, .b, .d} := by
  ext x; rw [Order.mem_maxAboveFinset, t_abd_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_t_acd :
    Order.maxAboveFinset GyenisPoset.t_acd = {.a, .c, .d} := by
  ext x; rw [Order.mem_maxAboveFinset, t_acd_le_iff]; cases x <;> simp

@[simp]
theorem maxAboveFinset_t_bcd :
    Order.maxAboveFinset GyenisPoset.t_bcd = {.b, .c, .d} := by
  ext x; rw [Order.mem_maxAboveFinset, t_bcd_le_iff]; cases x <;> simp

@[simp]
theorem maxAbove_a : Order.maxAbove GyenisPoset.a = {.a} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_a, Finset.coe_singleton]

@[simp]
theorem maxAbove_b : Order.maxAbove GyenisPoset.b = {.b} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_b, Finset.coe_singleton]

@[simp]
theorem maxAbove_c : Order.maxAbove GyenisPoset.c = {.c} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_c, Finset.coe_singleton]

@[simp]
theorem maxAbove_d : Order.maxAbove GyenisPoset.d = {.d} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_d, Finset.coe_singleton]

@[simp]
theorem maxAbove_t_abc : Order.maxAbove GyenisPoset.t_abc = {.a, .b, .c} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_abc]
  simp

@[simp]
theorem maxAbove_t_abd : Order.maxAbove GyenisPoset.t_abd = {.a, .b, .d} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_abd]
  simp

@[simp]
theorem maxAbove_t_acd : Order.maxAbove GyenisPoset.t_acd = {.a, .c, .d} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_acd]
  simp

@[simp]
theorem maxAbove_t_bcd : Order.maxAbove GyenisPoset.t_bcd = {.b, .c, .d} := by
  rw [← Order.coe_maxAboveFinset, maxAboveFinset_t_bcd]
  simp

/-- Every element `x : GyenisPoset` has either `1` maximal majorant (if maximal) or `3` maximal
majorants (if minimal). -/
theorem card_maxAboveFinset (x : GyenisPoset) :
    (Order.maxAboveFinset x).card = 1 ∨ (Order.maxAboveFinset x).card = 3 := by
  cases x
  · left; rw [maxAboveFinset_a, Finset.card_singleton]
  · left; rw [maxAboveFinset_b, Finset.card_singleton]
  · left; rw [maxAboveFinset_c, Finset.card_singleton]
  · left; rw [maxAboveFinset_d, Finset.card_singleton]
  · right; rw [maxAboveFinset_t_abc]; decide
  · right; rw [maxAboveFinset_t_abd]; decide
  · right; rw [maxAboveFinset_t_acd]; decide
  · right; rw [maxAboveFinset_t_bcd]; decide

/-- No element of `GyenisPoset` has exactly `2` maximal majorants. -/
theorem not_exists_card_maxAboveFinset_eq_two :
    ¬ ∃ x : GyenisPoset, (Order.maxAboveFinset x).card = 2 := by
  rintro ⟨x, hx⟩
  rcases card_maxAboveFinset x with h1 | h3 <;> omega

/-- No element of `GyenisPoset` has `Order.maxAbove x = {u, v}` for distinct `u ≠ v`. -/
theorem not_exists_maxAbove_eq_pair {u v : GyenisPoset} (huv : u ≠ v) :
    ¬ ∃ x : GyenisPoset, Order.maxAbove x = {u, v} := by
  rintro ⟨x, hx⟩
  have hfin : (Order.maxAboveFinset x : Set GyenisPoset) =
      (({u, v} : Finset GyenisPoset) : Set GyenisPoset) := by
    rw [Order.coe_maxAboveFinset, hx, Finset.coe_insert, Finset.coe_singleton]
  have hcard : (Order.maxAboveFinset x).card = 2 := by
    rw [Finset.coe_inj.mp hfin, Finset.card_pair huv]
  exact not_exists_card_maxAboveFinset_eq_two ⟨x, hcard⟩

/-- In particular, no element of `GyenisPoset` has `Order.maxAbove x = {a, b}`. -/
theorem not_exists_maxAbove_eq_ab :
    ¬ ∃ x : GyenisPoset, Order.maxAbove x = {GyenisPoset.a, GyenisPoset.b} :=
  not_exists_maxAbove_eq_pair (by decide : GyenisPoset.a ≠ GyenisPoset.b)

end GyenisPoset

/-- The dual distributive $p$-algebra
$\mathbf{A} = \varepsilon(P) = (\mathrm{Up}(P))^{\mathrm{op}}$ associated to `GyenisPoset`. -/
abbrev GyenisAlgebra : Type := (UpperSet GyenisPoset)ᵒᵈ

/-- `GyenisAlgebra` models the equational variety `FirstOrder.Language.pAlgVariety` of
distributive $p$-algebras. -/
theorem gyenisAlgebra_models_pAlgVariety :
    FirstOrder.Language.pAlgVariety.Models GyenisAlgebra :=
  UpperSet.models_pAlgVariety GyenisPoset

end Papers.arxiv_2607_19414
