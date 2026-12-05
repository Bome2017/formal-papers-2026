module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.EReal.Lattice
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators
public import Papers.arxiv_2601_02229.Order

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minkowski Addition and Extended Real Arithmetic on Cuts

This module formalizes the first half of Section 5 of Andreas H. Hamel, *Extended real number
arithmetics via Dedekind cuts* (`arXiv:2601.02229`):

- **Commutative ordered monoids $(\mathcal{L}, +)$ and $(\mathcal{U}, +)$ (Theorem 5.1 and
  Remark 5.2)**: Minkowski set addition on $\mathcal{L}$ (with zero $N_L$, absorbing element
  $\emptyset = \bot$, and $\bot \leq A$) and on $\mathcal{U}$ (with zero $N_U$, absorbing element
  $\emptyset = \top$, and $B \leq \top$), plus the induced additions on $\mathcal{D}_L$ and
  $\mathcal{D}_U$.
- **Non-existence of additive inverses for non-ordinary cuts (Example 5.3)**: showing that
  $(\emptyset, \mathbb{Q})$ and $(\mathbb{Q}, \emptyset)$ cannot be additive inverses in any
  associative commutative extension of Minkowski addition.
- **Isomorphisms with $(\overline{\mathbb{R}}, \ssum)$ and $(\overline{\mathbb{R}}, \isum)$
  (Remark 5.4)**: explicit order and additive isomorphisms $\mathcal{L} \simeq_o \mathrm{EReal}$,
  $\mathcal{L} \simeq_+ (\mathrm{EReal}, +)$, and $\mathcal{U} \simeq_o \mathrm{EReal}$ carrying
  addition in $\mathcal{U}$ to Hamel's inf-addition $x \isum y = -((-x) + (-y))$.

## Main declarations

- `Papers.arxiv_2601_02229.LowerCut.instAddCommMonoid`,
  `Papers.arxiv_2601_02229.LowerCut.instIsOrderedAddMonoid`
- `Papers.arxiv_2601_02229.UpperCut.instAddCommMonoid`,
  `Papers.arxiv_2601_02229.UpperCut.instIsOrderedAddMonoid`
- `Papers.arxiv_2601_02229.lowerCutPairAdd`, `Papers.arxiv_2601_02229.upperCutPairAdd`
- `Papers.arxiv_2601_02229.no_additive_inverse_for_nonordinary`
- `Papers.arxiv_2601_02229.infAdd`, `Papers.arxiv_2601_02229.lowerCutOrderIsoEReal`,
  `Papers.arxiv_2601_02229.lowerCutAddEquivEReal`,
  `Papers.arxiv_2601_02229.upperCutOrderIsoEReal`,
  `Papers.arxiv_2601_02229.upperCutOrderIsoEReal_add`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- Section 5, opening & `\label{ThmAdditionL}`: `LowerCut.instAddCommMonoid`,
  `LowerCut.instIsOrderedAddMonoid`, `lowerCut_bot_add`, `lowerCut_add_bot`,
  `lowerCut_top_add_of_ne_bot`, `lowerCut_add_top_of_ne_bot`, `lowerCutPairAdd`
- `\label{RemAdditionU}`: `UpperCut.instAddCommMonoid`, `UpperCut.instIsOrderedAddMonoid`,
  `upperCut_top_add`, `upperCut_add_top`, `upperCut_bot_add_of_ne_top`,
  `upperCut_add_bot_of_ne_top`, `upperCutPairAdd`
- `\label{RemMotivateResiduation}`: `no_additive_inverse_for_nonordinary`
- `\label{RemAdditionExtReals}`: `infAdd`, `lowerCutToEReal`, `erealToLowerCut`,
  `lowerCutOrderIsoEReal`, `lowerCutAddEquivEReal`, `upperCutToEReal`,
  `upperCutOrderIsoEReal`, `upperCutOrderIsoEReal_add`

## Formalization Notes

None in this portion of Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

/-! ### Minkowski addition on $\mathcal{L}$, $\mathcal{U}$, $\mathcal{D}_L$, and $\mathcal{D}_U$ -/

section CutAddition

/-- Minkowski addition $A + A'$ on $\mathcal{L}$. -/
def LowerCut.add (A A' : LowerCut) : LowerCut where
  carrier := (A : Set ℚ) + (A' : Set ℚ)
  downward _ x hxq hq := by
    rcases Set.mem_add.1 hq with ⟨a, ha, a', ha', rfl⟩
    refine Set.mem_add.2 ⟨x - a', A.downward ?_ ha, a', ha', sub_add_cancel x a'⟩
    linarith
  no_greatest q hq := by
    rcases Set.mem_add.1 hq with ⟨a, ha, a', ha', rfl⟩
    obtain ⟨b, hb, hab⟩ := A.no_greatest a ha
    exact ⟨b + a', Set.add_mem_add hb ha', add_lt_add_left hab a'⟩

instance : Add LowerCut := ⟨LowerCut.add⟩
instance : Zero LowerCut := ⟨LowerCut.zero⟩

@[simp]
theorem LowerCut.coe_add (A A' : LowerCut) :
    ((A + A' : LowerCut) : Set ℚ) = (A : Set ℚ) + (A' : Set ℚ) :=
  rfl

/-- Theorem `\label{ThmAdditionL}` (algebraic part): $(\mathcal{L}, +)$ is a commutative monoid
with zero element $N_L = \{q \in \mathbb{Q} \mid q < 0\}$. -/
instance LowerCut.instAddCommMonoid : AddCommMonoid LowerCut where
  add_assoc A A' A'' := SetLike.coe_injective (add_assoc (A : Set ℚ) A' A'')
  zero_add A := by
    refine SetLike.ext fun q ↦ ?_
    change q ∈ (LowerCut.zero : Set ℚ) + (A : Set ℚ) ↔ q ∈ A
    simp only [Set.mem_add, SetLike.mem_coe, LowerCut.mem_zero]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨z, hz, a, ha, rfl⟩
      exact A.downward (add_lt_of_neg_left a hz) ha
    · obtain ⟨a', ha', hqa'⟩ := A.no_greatest q hq
      exact ⟨q - a', sub_neg.2 hqa', a', ha', sub_add_cancel q a'⟩
  add_zero A := by
    have hcomm : A + 0 = 0 + A :=
      SetLike.coe_injective (add_comm (A : Set ℚ) LowerCut.zero)
    rw [hcomm]
    refine SetLike.ext fun q ↦ ?_
    change q ∈ (LowerCut.zero : Set ℚ) + (A : Set ℚ) ↔ q ∈ A
    simp only [Set.mem_add, SetLike.mem_coe, LowerCut.mem_zero]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨z, hz, a, ha, rfl⟩
      exact A.downward (add_lt_of_neg_left a hz) ha
    · obtain ⟨a', ha', hqa'⟩ := A.no_greatest q hq
      exact ⟨q - a', sub_neg.2 hqa', a', ha', sub_add_cancel q a'⟩
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm A A' := SetLike.coe_injective (add_comm (A : Set ℚ) A')

@[simp]
theorem LowerCut.zero_eq : (0 : LowerCut) = LowerCut.zero := rfl

/-- Theorem `\label{ThmAdditionL}` (order compatibility): $\leq$ on $\mathcal{L}$ is compatible
with $+$. -/
instance LowerCut.instIsOrderedAddMonoid : IsOrderedAddMonoid LowerCut where
  add_le_add_left A A' h C := by
    rw [LowerCut.le_iff_subset, LowerCut.coe_add, LowerCut.coe_add]
    exact Set.add_subset_add_right ((LowerCut.le_iff_subset A A').1 h)

/-- Theorem `\label{ThmAdditionL}` (absorbing element): $\emptyset = \bot$ is left-absorbing in
$(\mathcal{L}, +)$. -/
theorem lowerCut_bot_add (A : LowerCut) : (⊥ : LowerCut) + A = ⊥ :=
  SetLike.coe_injective Set.empty_add

/-- Theorem `\label{ThmAdditionL}` (absorbing element): $\emptyset = \bot$ is right-absorbing in
$(\mathcal{L}, +)$. -/
theorem lowerCut_add_bot (A : LowerCut) : A + (⊥ : LowerCut) = ⊥ :=
  SetLike.coe_injective Set.add_empty

/-- For any nonempty $A \in \mathcal{L}$ ($A \neq \bot$), $\mathbb{Q} + A = \mathbb{Q}$. -/
theorem lowerCut_top_add_of_ne_bot {A : LowerCut} (hA : A ≠ ⊥) : (⊤ : LowerCut) + A = ⊤ := by
  have hne : (A : Set ℚ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro heq
    exact hA (SetLike.coe_injective heq)
  obtain ⟨a, ha⟩ := hne
  refine SetLike.ext fun q ↦ ?_
  change q ∈ (Set.univ : Set ℚ) + (A : Set ℚ) ↔ q ∈ (Set.univ : Set ℚ)
  simp only [Set.mem_univ, iff_true]
  exact Set.mem_add.2 ⟨q - a, Set.mem_univ _, a, ha, sub_add_cancel q a⟩

/-- For any nonempty $A \in \mathcal{L}$ ($A \neq \bot$), $A + \mathbb{Q} = \mathbb{Q}$. -/
theorem lowerCut_add_top_of_ne_bot {A : LowerCut} (hA : A ≠ ⊥) : A + (⊤ : LowerCut) = ⊤ := by
  rw [add_comm, lowerCut_top_add_of_ne_bot hA]

/-- Minkowski addition $B + B'$ on $\mathcal{U}$. -/
def UpperCut.add (B B' : UpperCut) : UpperCut where
  carrier := (B : Set ℚ) + (B' : Set ℚ)
  upward _ x hqx hq := by
    rcases Set.mem_add.1 hq with ⟨b, hb, b', hb', rfl⟩
    refine Set.mem_add.2 ⟨x - b', B.upward ?_ hb, b', hb', sub_add_cancel x b'⟩
    linarith
  no_least q hq := by
    rcases Set.mem_add.1 hq with ⟨b, hb, b', hb', rfl⟩
    obtain ⟨c, hc, hcb⟩ := B.no_least b hb
    exact ⟨c + b', Set.add_mem_add hc hb', add_lt_add_left hcb b'⟩

instance : Add UpperCut := ⟨UpperCut.add⟩
instance : Zero UpperCut := ⟨UpperCut.zero⟩

@[simp]
theorem UpperCut.coe_add (B B' : UpperCut) :
    ((B + B' : UpperCut) : Set ℚ) = (B : Set ℚ) + (B' : Set ℚ) :=
  rfl

/-- Remark `\label{RemAdditionU}` (algebraic part): $(\mathcal{U}, +)$ is a commutative monoid
with zero element $N_U = \{q \in \mathbb{Q} \mid 0 < q\}$. -/
instance UpperCut.instAddCommMonoid : AddCommMonoid UpperCut where
  add_assoc B B' B'' := SetLike.coe_injective (add_assoc (B : Set ℚ) B' B'')
  zero_add B := by
    refine SetLike.ext fun q ↦ ?_
    change q ∈ (UpperCut.zero : Set ℚ) + (B : Set ℚ) ↔ q ∈ B
    simp only [Set.mem_add, SetLike.mem_coe, UpperCut.mem_zero]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨z, hz, b, hb, rfl⟩
      exact B.upward (lt_add_of_pos_left b hz) hb
    · obtain ⟨b', hb', hb'q⟩ := B.no_least q hq
      exact ⟨q - b', sub_pos.2 hb'q, b', hb', sub_add_cancel q b'⟩
  add_zero B := by
    have hcomm : B + 0 = 0 + B :=
      SetLike.coe_injective (add_comm (B : Set ℚ) UpperCut.zero)
    rw [hcomm]
    refine SetLike.ext fun q ↦ ?_
    change q ∈ (UpperCut.zero : Set ℚ) + (B : Set ℚ) ↔ q ∈ B
    simp only [Set.mem_add, SetLike.mem_coe, UpperCut.mem_zero]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨z, hz, b, hb, rfl⟩
      exact B.upward (lt_add_of_pos_left b hz) hb
    · obtain ⟨b', hb', hb'q⟩ := B.no_least q hq
      exact ⟨q - b', sub_pos.2 hb'q, b', hb', sub_add_cancel q b'⟩
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm B B' := SetLike.coe_injective (add_comm (B : Set ℚ) B')

@[simp]
theorem UpperCut.zero_eq : (0 : UpperCut) = UpperCut.zero := rfl

/-- Remark `\label{RemAdditionU}` (order compatibility): $\leq$ on $\mathcal{U}$ is compatible
with $+$. -/
instance UpperCut.instIsOrderedAddMonoid : IsOrderedAddMonoid UpperCut where
  add_le_add_left B B' h D := by
    rw [UpperCut.le_iff_superset, UpperCut.coe_add, UpperCut.coe_add]
    exact Set.add_subset_add_right ((UpperCut.le_iff_superset B B').1 h)

/-- Remark `\label{RemAdditionU}` (absorbing element): $\emptyset = \top$ is left-absorbing in
$(\mathcal{U}, +)$. -/
theorem upperCut_top_add (B : UpperCut) : (⊤ : UpperCut) + B = ⊤ :=
  SetLike.coe_injective Set.empty_add

/-- Remark `\label{RemAdditionU}` (absorbing element): $\emptyset = \top$ is right-absorbing in
$(\mathcal{U}, +)$. -/
theorem upperCut_add_top (B : UpperCut) : B + (⊤ : UpperCut) = ⊤ :=
  SetLike.coe_injective Set.add_empty

/-- For any nonempty $B \in \mathcal{U}$ ($B \neq \top$), $\mathbb{Q} + B = \mathbb{Q}$. -/
theorem upperCut_bot_add_of_ne_top {B : UpperCut} (hB : B ≠ ⊤) : (⊥ : UpperCut) + B = ⊥ := by
  have hne : (B : Set ℚ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro heq
    exact hB (SetLike.coe_injective heq)
  obtain ⟨b, hb⟩ := hne
  refine SetLike.ext fun q ↦ ?_
  change q ∈ (Set.univ : Set ℚ) + (B : Set ℚ) ↔ q ∈ (Set.univ : Set ℚ)
  simp only [Set.mem_univ, iff_true]
  exact Set.mem_add.2 ⟨q - b, Set.mem_univ _, b, hb, sub_add_cancel q b⟩

/-- For any nonempty $B \in \mathcal{U}$ ($B \neq \top$), $B + \mathbb{Q} = \mathbb{Q}$. -/
theorem upperCut_add_bot_of_ne_top {B : UpperCut} (hB : B ≠ ⊤) : B + (⊥ : UpperCut) = ⊥ := by
  rw [add_comm, upperCut_bot_add_of_ne_top hB]

/-- Addition on $\mathcal{D}_L$ induced by $\mathcal{L}$:
$(A, B) +_L (A', B') = (A + A', \mathbb{Q} \setminus (A + A'))$. -/
def lowerCutPairAdd (c c' : LowerCutPair) : LowerCutPair :=
  lowerCutPairEquivLowerCut.symm (lowerCutPairEquivLowerCut c + lowerCutPairEquivLowerCut c')

/-- Addition on $\mathcal{D}_U$ induced by $\mathcal{U}$:
$(A, B) +_U (A', B') = (\mathbb{Q} \setminus (B + B'), B + B')$. -/
def upperCutPairAdd (c c' : UpperCutPair) : UpperCutPair :=
  upperCutPairEquivUpperCut.symm (upperCutPairEquivUpperCut c + upperCutPairEquivUpperCut c')

/-- In $\mathcal{D}_L$,
$(\emptyset, \mathbb{Q}) +_L (\mathbb{Q}, \emptyset) = (\emptyset, \mathbb{Q})$. -/
theorem lowerCutPairAdd_nonordinary :
    lowerCutPairAdd (lowerCutPairEquivLowerCut.symm ⊥)
      (lowerCutPairEquivLowerCut.symm ⊤) =
      lowerCutPairEquivLowerCut.symm ⊥ := by
  rw [lowerCutPairAdd, Equiv.apply_symm_apply, Equiv.apply_symm_apply, lowerCut_bot_add]

/-- In $\mathcal{D}_U$,
$(\emptyset, \mathbb{Q}) +_U (\mathbb{Q}, \emptyset) = (\mathbb{Q}, \emptyset)$. -/
theorem upperCutPairAdd_nonordinary :
    upperCutPairAdd (upperCutPairEquivUpperCut.symm ⊥)
      (upperCutPairEquivUpperCut.symm ⊤) =
      upperCutPairEquivUpperCut.symm ⊤ := by
  rw [upperCutPairAdd, Equiv.apply_symm_apply, Equiv.apply_symm_apply, upperCut_add_top]

end CutAddition

/-! ### Non-existence of additive inverses for non-ordinary cuts -/

section NoInverse

/-- Example `\label{RemMotivateResiduation}`: no associative, commutative binary operation
$\oplus$ on $\mathcal{L}$ with identity $N_L$ can both satisfy $\bot \oplus N_L = \bot$,
$\top \oplus O_L = \top$, and make $\bot$ and $\top$ additive inverses
($\bot \oplus \top = N_L$). -/
theorem no_additive_inverse_for_nonordinary (oplus : LowerCut → LowerCut → LowerCut)
    (hassoc : ∀ A B C, oplus (oplus A B) C = oplus A (oplus B C))
    (hcomm : ∀ A B, oplus A B = oplus B A)
    (hzero : ∀ A, oplus LowerCut.zero A = A)
    (hbot_zero : oplus ⊥ LowerCut.zero = ⊥)
    (htop_one : oplus ⊤ LowerCut.one = ⊤)
    (hinv : oplus ⊥ ⊤ = LowerCut.zero) : False := by
  have h1 : oplus (oplus ⊥ LowerCut.zero) (oplus ⊤ LowerCut.one) = LowerCut.zero := by
    rw [hbot_zero, htop_one, hinv]
  have h2 : oplus (oplus ⊥ LowerCut.zero) (oplus ⊤ LowerCut.one) = LowerCut.one := by
    calc oplus (oplus ⊥ LowerCut.zero) (oplus ⊤ LowerCut.one)
        = oplus ⊥ (oplus LowerCut.zero (oplus ⊤ LowerCut.one)) := hassoc _ _ _
      _ = oplus ⊥ (oplus (oplus ⊤ LowerCut.one) LowerCut.zero) := by rw [hcomm LowerCut.zero]
      _ = oplus ⊥ (oplus ⊤ (oplus LowerCut.one LowerCut.zero)) := by rw [hassoc]
      _ = oplus (oplus ⊥ ⊤) (oplus LowerCut.zero LowerCut.one) := by
          rw [← hassoc, hcomm LowerCut.one LowerCut.zero]
      _ = oplus LowerCut.zero (oplus LowerCut.zero LowerCut.one) := by rw [hinv]
      _ = LowerCut.one := by rw [hzero, hzero]
  have hne : LowerCut.zero ≠ LowerCut.one := by
    intro heq
    have hmem : (0 : ℚ) ∈ LowerCut.one := by change (0 : ℚ) < 1; norm_num
    rw [← heq] at hmem
    exact lt_irrefl (0 : ℚ) hmem
  exact hne (h1.symm.trans h2)

end NoInverse

/-! ### Isomorphisms with $(\overline{\mathbb{R}}, \ssum)$ and $(\overline{\mathbb{R}}, \isum)$ -/

section ExtendedReals

/-- Hamel's inf-addition $x \isum y = -((-x) + (-y))$ on `EReal`, where $+\infty$ is absorbing
and $-\infty$ is quasi-absorbing (dual to Mathlib's sup-addition `+` where `⊥` is absorbing). -/
def infAdd (x y : EReal) : EReal :=
  -((-x) + (-y))

theorem infAdd_comm (x y : EReal) : infAdd x y = infAdd y x := by
  simp [infAdd, add_comm]

theorem infAdd_assoc (x y z : EReal) : infAdd (infAdd x y) z = infAdd x (infAdd y z) := by
  simp [infAdd, add_assoc]

@[simp]
theorem infAdd_zero (x : EReal) : infAdd x 0 = x := by
  simp [infAdd]

@[simp]
theorem zero_infAdd (x : EReal) : infAdd 0 x = x := by
  simp [infAdd]

@[simp]
theorem infAdd_top (x : EReal) : infAdd x ⊤ = ⊤ := by
  simp [infAdd]

@[simp]
theorem top_infAdd (x : EReal) : infAdd ⊤ x = ⊤ := by
  simp [infAdd]

theorem infAdd_bot_of_ne_top {x : EReal} (hx : x ≠ ⊤) : infAdd x ⊥ = ⊥ := by
  simp only [infAdd, EReal.neg_bot]
  have hnx : -x ≠ ⊥ := fun h ↦ hx (by simpa using congrArg Neg.neg h)
  rw [EReal.add_top_of_ne_bot hnx, EReal.neg_top]

theorem bot_infAdd_of_ne_top {x : EReal} (hx : x ≠ ⊤) : infAdd ⊥ x = ⊥ := by
  rw [infAdd_comm, infAdd_bot_of_ne_top hx]

@[simp, norm_cast]
theorem infAdd_coe_coe (r s : ℝ) : infAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := by
  simp only [infAdd, ← EReal.coe_neg, ← EReal.coe_add]
  norm_cast
  ring

theorem infAdd_le_infAdd {x₁ x₂ y₁ y₂ : EReal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    infAdd x₁ y₁ ≤ infAdd x₂ y₂ := by
  simp only [infAdd]
  exact EReal.neg_le_neg_iff.2 (add_le_add (EReal.neg_le_neg_iff.2 hx) (EReal.neg_le_neg_iff.2 hy))

/-- Canonical map $\mathcal{L} \to \mathrm{EReal}$ sending $A \in \mathcal{L}$ to
$\sup_{q \in A} q \in \overline{\mathbb{R}}$. -/
def lowerCutToEReal (A : LowerCut) : EReal :=
  ⨆ q ∈ (A : Set ℚ), ((q : ℝ) : EReal)

/-- Inverse map $\mathrm{EReal} \to \mathcal{L}$ sending $x \in \overline{\mathbb{R}}$ to
$\{q \in \mathbb{Q} \mid q < x\}$. -/
def erealToLowerCut (x : EReal) : LowerCut where
  carrier := {q : ℚ | ((q : ℝ) : EReal) < x}
  downward _ _ ha'a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact (EReal.coe_lt_coe_iff.2 (Rat.cast_lt.2 ha'a)).trans ha
  no_greatest q hq := by
    simp only [Set.mem_ofPred_eq] at hq ⊢
    induction x using EReal.rec with
    | bot => exact (not_lt_bot hq).elim
    | coe r =>
      obtain ⟨q', ⟨hqq', hq'r⟩⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hq)
      exact ⟨q', EReal.coe_lt_coe_iff.2 hq'r, Rat.cast_lt.1 hqq'⟩
    | top =>
      exact ⟨q + 1, EReal.coe_lt_top _, lt_add_one q⟩

@[simp]
theorem mem_erealToLowerCut (x : EReal) (q : ℚ) :
    q ∈ erealToLowerCut x ↔ ((q : ℝ) : EReal) < x :=
  Iff.rfl

@[simp]
theorem erealToLowerCut_bot : erealToLowerCut ⊥ = ⊥ := by
  refine SetLike.ext fun q ↦ ?_
  rw [mem_erealToLowerCut]
  exact ⟨fun h ↦ (not_lt_bot h).elim, fun h ↦ h.elim⟩

@[simp]
theorem erealToLowerCut_top : erealToLowerCut ⊤ = ⊤ := by
  refine SetLike.ext fun q ↦ ?_
  rw [mem_erealToLowerCut]
  exact ⟨fun _ ↦ Set.mem_univ q, fun _ ↦ EReal.coe_lt_top _⟩

theorem erealToLowerCut_lowerCutToEReal (A : LowerCut) :
    erealToLowerCut (lowerCutToEReal A) = A := by
  refine SetLike.ext fun p ↦ ?_
  rw [mem_erealToLowerCut]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨q, hq⟩ := lt_iSup_iff.1 hp
    obtain ⟨hqA, hpq⟩ := lt_iSup_iff.1 hq
    exact A.downward (Rat.cast_lt.1 (EReal.coe_lt_coe_iff.1 hpq)) hqA
  · obtain ⟨q, hqA, hpq⟩ := A.no_greatest p hp
    exact (EReal.coe_lt_coe_iff.2 (Rat.cast_lt.2 hpq)).trans_le
      (le_iSup_of_le q (le_iSup (fun _ : q ∈ (A : Set ℚ) ↦ ((q : ℝ) : EReal)) hqA))

theorem lowerCutToEReal_erealToLowerCut (x : EReal) :
    lowerCutToEReal (erealToLowerCut x) = x := by
  induction x using EReal.rec with
  | bot =>
    apply le_antisymm _ bot_le
    refine iSup₂_le fun q hq ↦ ?_
    exact (not_lt_bot ((mem_erealToLowerCut ⊥ q).1 hq)).elim
  | coe r =>
    apply le_antisymm
    · exact iSup₂_le fun q hq ↦
        EReal.coe_le_coe_iff.2
          (EReal.coe_lt_coe_iff.1 ((mem_erealToLowerCut (r : EReal) q).1 hq)).le
    · by_contra! hlt
      obtain ⟨q₀, hq₀r⟩ := exists_rat_lt r
      have hne_bot : lowerCutToEReal (erealToLowerCut (r : EReal)) ≠ ⊥ := by
        intro hbot
        have hle : ((q₀ : ℝ) : EReal) ≤ lowerCutToEReal (erealToLowerCut (r : EReal)) :=
          le_iSup_of_le q₀ (le_iSup (fun _ : q₀ ∈ (erealToLowerCut (r : EReal) : Set ℚ) ↦
            ((q₀ : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 hq₀r))
        rw [hbot] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.1 hle)
      have hne_top : lowerCutToEReal (erealToLowerCut (r : EReal)) ≠ ⊤ :=
        (hlt.trans (EReal.coe_lt_top r)).ne
      set s := (lowerCutToEReal (erealToLowerCut (r : EReal))).toReal
      have hs : (s : EReal) = lowerCutToEReal (erealToLowerCut (r : EReal)) :=
        EReal.coe_toReal hne_top hne_bot
      rw [← hs, EReal.coe_lt_coe_iff] at hlt
      obtain ⟨q, ⟨hsq, hqr⟩⟩ := exists_rat_btwn hlt
      have hle : ((q : ℝ) : EReal) ≤ (s : EReal) := by
        rw [hs]
        exact le_iSup_of_le q (le_iSup (fun _ : q ∈ (erealToLowerCut (r : EReal) : Set ℚ) ↦
          ((q : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 hqr))
      exact not_lt_of_ge (EReal.coe_le_coe_iff.1 hle) hsq
  | top =>
    apply le_antisymm le_top
    rw [top_le_iff]
    change lowerCutToEReal (erealToLowerCut ⊤) = ⊤
    rw [eq_top_iff]
    unfold lowerCutToEReal
    rw [le_iSup_iff_forall_lt]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      have h0 : (0 : ℚ) ∈ (erealToLowerCut ⊤ : Set ℚ) := EReal.coe_lt_top ((0 : ℚ) : ℝ)
      exact ⟨0, lt_iSup_iff.2 ⟨h0, EReal.bot_lt_coe ((0 : ℚ) : ℝ)⟩⟩
    | coe r =>
      obtain ⟨q, hrq⟩ := exists_rat_gt r
      have hq : q ∈ (erealToLowerCut ⊤ : Set ℚ) := EReal.coe_lt_top ((q : ℚ) : ℝ)
      exact ⟨q, lt_iSup_iff.2 ⟨hq, EReal.coe_lt_coe_iff.2 hrq⟩⟩
    | top => exact (lt_irrefl (⊤ : EReal) hb).elim

/-- Order isomorphism $\mathcal{L} \simeq_o \mathrm{EReal}$ identifying $\emptyset$ with $-\infty$
and $\mathbb{Q}$ with $+\infty$. -/
def lowerCutOrderIsoEReal : LowerCut ≃o EReal where
  toFun := lowerCutToEReal
  invFun := erealToLowerCut
  left_inv := erealToLowerCut_lowerCutToEReal
  right_inv := lowerCutToEReal_erealToLowerCut
  map_rel_iff' {A A'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ iSup₂_le fun q hqA ↦
      le_iSup_of_le q (le_iSup (fun _ : q ∈ (A' : Set ℚ) ↦ ((q : ℝ) : EReal))
        ((LowerCut.le_iff_subset A A').1 h hqA))⟩
    rw [← erealToLowerCut_lowerCutToEReal A, ← erealToLowerCut_lowerCutToEReal A']
    exact (LowerCut.le_iff_subset _ _).2 fun q hq ↦ (mem_erealToLowerCut _ q).1 hq |>.trans_le h

theorem lowerCutOrderIsoEReal_bot : lowerCutOrderIsoEReal ⊥ = ⊥ := by
  change lowerCutToEReal ⊥ = ⊥
  rw [← erealToLowerCut_bot, lowerCutToEReal_erealToLowerCut]

theorem lowerCutOrderIsoEReal_top : lowerCutOrderIsoEReal ⊤ = ⊤ := by
  change lowerCutToEReal ⊤ = ⊤
  rw [← erealToLowerCut_top, lowerCutToEReal_erealToLowerCut]

@[simp]
theorem lowerCutOrderIsoEReal_ofRat (q : ℚ) :
    lowerCutOrderIsoEReal (LowerCut.ofRat q) = (q : ℝ) := by
  change lowerCutToEReal (LowerCut.ofRat q) = ((q : ℝ) : EReal)
  rw [← lowerCutToEReal_erealToLowerCut ((q : ℝ) : EReal)]
  congr 1
  refine SetLike.ext fun p ↦ ?_
  rw [mem_erealToLowerCut, EReal.coe_lt_coe_iff, Rat.cast_lt]
  exact Iff.rfl

theorem lowerCutOrderIsoEReal_zero : lowerCutOrderIsoEReal 0 = 0 := by
  rw [LowerCut.zero_eq, LowerCut.zero_def, lowerCutOrderIsoEReal_ofRat]
  simp

@[simp]
theorem lowerCutOrderIsoEReal_one : lowerCutOrderIsoEReal LowerCut.one = 1 := by
  rw [LowerCut.one_def, lowerCutOrderIsoEReal_ofRat]
  simp

private theorem erealToLowerCut_coe_ne_bot (r : ℝ) : erealToLowerCut (r : EReal) ≠ ⊥ := by
  obtain ⟨a, har⟩ := exists_rat_lt r
  intro hbot
  have ha : a ∈ erealToLowerCut (r : EReal) := EReal.coe_lt_coe_iff.2 har
  rw [hbot] at ha
  exact ha.elim

theorem erealToLowerCut_add (x y : EReal) :
    erealToLowerCut (x + y) = erealToLowerCut x + erealToLowerCut y := by
  have htop : (⊤ : LowerCut) ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℚ) ∈ (⊤ : LowerCut) := Set.mem_univ 0
    rw [h] at h0
    exact h0.elim
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, erealToLowerCut_bot, lowerCut_bot_add]
  | coe r =>
    induction y using EReal.rec with
    | bot =>
      rw [EReal.add_bot, erealToLowerCut_bot, lowerCut_add_bot]
    | coe s =>
      refine SetLike.ext fun p ↦ ?_
      change ((p : ℝ) : EReal) < (r : EReal) + (s : EReal) ↔
        p ∈ (erealToLowerCut (r : EReal) : Set ℚ) + (erealToLowerCut (s : EReal) : Set ℚ)
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff, Set.mem_add]
      refine ⟨fun hp ↦ ?_, ?_⟩
      · set ε : ℝ := (r + s - (p : ℝ)) / 2
        have hε : 0 < ε := by
          dsimp [ε]
          linarith
        obtain ⟨a, ⟨hra, har⟩⟩ := exists_rat_btwn (sub_lt_self r hε)
        refine ⟨a, EReal.coe_lt_coe_iff.2 har, p - a, EReal.coe_lt_coe_iff.2 ?_,
          add_sub_cancel a p⟩
        push_cast
        dsimp [ε] at hra
        linarith
      · rintro ⟨a, ha, b, hb, rfl⟩
        push_cast
        linarith [EReal.coe_lt_coe_iff.1 ha, EReal.coe_lt_coe_iff.1 hb]
    | top =>
      rw [EReal.coe_add_top, erealToLowerCut_top,
        lowerCut_add_top_of_ne_bot (erealToLowerCut_coe_ne_bot r)]
  | top =>
    induction y using EReal.rec with
    | bot =>
      rw [EReal.add_bot, erealToLowerCut_bot, lowerCut_add_bot]
    | coe s =>
      rw [EReal.top_add_coe, erealToLowerCut_top,
        lowerCut_top_add_of_ne_bot (erealToLowerCut_coe_ne_bot s)]
    | top =>
      rw [EReal.top_add_top, erealToLowerCut_top, lowerCut_top_add_of_ne_bot htop]

/-- Remark `\label{RemAdditionExtReals}` ($\mathcal{L}$-case): additive isomorphism
$(\mathcal{L}, +) \simeq_+ (\mathrm{EReal}, +)$ (sup-addition). -/
def lowerCutAddEquivEReal : LowerCut ≃+ EReal where
  toEquiv := lowerCutOrderIsoEReal.toEquiv
  map_add' A A' := by
    change lowerCutToEReal (A + A') = lowerCutToEReal A + lowerCutToEReal A'
    conv_lhs => rw [← erealToLowerCut_lowerCutToEReal A, ← erealToLowerCut_lowerCutToEReal A',
      ← erealToLowerCut_add]
    exact lowerCutToEReal_erealToLowerCut _

/-- Canonical map $\mathcal{U} \to \mathrm{EReal}$ sending $B \in \mathcal{U}$ to
$\inf_{q \in B} q \in \overline{\mathbb{R}}$, identifying $\mathbb{Q} = \bot$ with $-\infty$ and
$\emptyset = \top$ with $+\infty$. -/
def upperCutToEReal (B : UpperCut) : EReal :=
  ⨅ q ∈ (B : Set ℚ), ((q : ℝ) : EReal)

private theorem exists_rat_btwn_ereal {x y : EReal} (hxy : x < y) :
    ∃ q : ℚ, x < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < y := by
  induction x using EReal.rec with
  | bot =>
    induction y using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hxy).elim
    | coe s =>
      obtain ⟨q, hqs⟩ := exists_rat_lt s
      exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 hqs⟩
    | top => exact ⟨0, EReal.bot_lt_coe ((0 : ℚ) : ℝ), EReal.coe_lt_top ((0 : ℚ) : ℝ)⟩
  | coe r =>
    induction y using EReal.rec with
    | bot => exact (not_lt_bot hxy).elim
    | coe s =>
      obtain ⟨q, ⟨hrq, hqs⟩⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hxy)
      exact ⟨q, EReal.coe_lt_coe_iff.2 hrq, EReal.coe_lt_coe_iff.2 hqs⟩
    | top =>
      obtain ⟨q, hrq⟩ := exists_rat_gt r
      exact ⟨q, EReal.coe_lt_coe_iff.2 hrq, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hxy).elim

private theorem upperCutToEReal_lowerCutOrderIsoUpperCut (A : LowerCut) :
    upperCutToEReal (lowerCutOrderIsoUpperCut A) = lowerCutToEReal A := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn_ereal hlt
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn_ereal hq₁_lt
    have hq₁_not : q₁ ∉ A := by
      intro hq₁A
      have hle : ((q₁ : ℝ) : EReal) ≤ lowerCutToEReal A :=
        le_iSup_of_le q₁ (le_iSup (fun _ : q₁ ∈ (A : Set ℚ) ↦ ((q₁ : ℝ) : EReal)) hq₁A)
      exact not_lt_of_ge hle hq₁_gt
    have hq₂_in : q₂ ∈ (lowerCutOrderIsoUpperCut A : Set ℚ) := by
      change q₂ ∈ upperInterior _
      rw [mem_upperInterior]
      exact ⟨q₁, hq₁_not, Rat.cast_lt.1 (EReal.coe_lt_coe_iff.1 hq₂_gt)⟩
    have hle : upperCutToEReal (lowerCutOrderIsoUpperCut A) ≤ ((q₂ : ℝ) : EReal) :=
      iInf_le_of_le q₂ (iInf_le (fun _ : q₂ ∈ (lowerCutOrderIsoUpperCut A : Set ℚ) ↦
        ((q₂ : ℝ) : EReal)) hq₂_in)
    exact not_lt_of_ge hle hq₂_lt
  · refine iSup₂_le fun a ha ↦ le_iInf₂ fun q hq ↦ ?_
    change q ∈ upperInterior _ at hq
    obtain ⟨b, hb_not, hbq⟩ := (mem_upperInterior _ q).1 hq
    have hab : a < b := by
      by_contra! hba
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exact hb_not ha
      · exact hb_not (A.downward hlt ha)
    exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (hab.le.trans hbq.le))

theorem upperCutToEReal_eq (B : UpperCut) :
    upperCutToEReal B = lowerCutToEReal (lowerCutOrderIsoUpperCut.symm B) := by
  simpa using upperCutToEReal_lowerCutOrderIsoUpperCut (lowerCutOrderIsoUpperCut.symm B)

/-- Order isomorphism $\mathcal{U} \simeq_o \mathrm{EReal}$ identifying $\mathbb{Q} = \bot$ with
$-\infty$ and $\emptyset = \top$ with $+\infty$. -/
def upperCutOrderIsoEReal : UpperCut ≃o EReal :=
  lowerCutOrderIsoUpperCut.symm.trans lowerCutOrderIsoEReal

theorem upperCutOrderIsoEReal_apply (B : UpperCut) :
    upperCutOrderIsoEReal B = upperCutToEReal B :=
  (upperCutToEReal_eq B).symm

theorem upperCutOrderIsoEReal_bot : upperCutOrderIsoEReal ⊥ = ⊥ := by
  have hsymm : lowerCutOrderIsoUpperCut.symm (⊥ : UpperCut) = ⊥ := by
    apply lowerCutOrderIsoUpperCut.injective
    rw [OrderIso.apply_symm_apply]
    refine SetLike.ext fun q ↦ ?_
    change q ∈ UpperCut.univ ↔ q ∈ upperInterior _
    rw [mem_upperInterior]
    exact ⟨fun _ ↦ ⟨q - 1, fun h ↦ h, sub_one_lt q⟩, fun _ ↦ Set.mem_univ q⟩
  change lowerCutOrderIsoEReal (lowerCutOrderIsoUpperCut.symm ⊥) = ⊥
  rw [hsymm, lowerCutOrderIsoEReal_bot]

theorem upperCutOrderIsoEReal_top : upperCutOrderIsoEReal ⊤ = ⊤ := by
  rw [upperCutOrderIsoEReal_apply, upperCutToEReal, UpperCut.top_eq, UpperCut.coe_empty]
  simp

@[simp]
theorem upperCutOrderIsoEReal_ofRat (q : ℚ) :
    upperCutOrderIsoEReal (UpperCut.ofRat q) = (q : ℝ) := by
  have heq : lowerCutOrderIsoUpperCut (LowerCut.ofRat q) = UpperCut.ofRat q := by
    refine SetLike.ext fun p ↦ ?_
    change p ∈ upperInterior _ ↔ q < p
    rw [mem_upperInterior]
    refine ⟨?_, fun hqp ↦ ⟨q, fun hqq ↦ lt_irrefl q hqq, hqp⟩⟩
    rintro ⟨b, hb_not, hbp⟩
    have hqb : q ≤ b := not_lt.1 hb_not
    exact lt_of_le_of_lt hqb hbp
  rw [← heq]
  simp [upperCutOrderIsoEReal]

theorem upperCutOrderIsoEReal_zero : upperCutOrderIsoEReal 0 = 0 := by
  rw [UpperCut.zero_eq, UpperCut.zero_def, upperCutOrderIsoEReal_ofRat]
  simp

@[simp]
theorem upperCutOrderIsoEReal_one : upperCutOrderIsoEReal UpperCut.one = 1 := by
  rw [UpperCut.one_def, upperCutOrderIsoEReal_ofRat]
  simp

private def upperCutNegLower (B : UpperCut) : LowerCut where
  carrier := -(B : Set ℚ)
  downward _ _ ha'a ha := by
    simp only [Set.mem_neg] at ha ⊢
    exact B.upward (neg_lt_neg ha'a) ha
  no_greatest a ha := by
    simp only [Set.mem_neg] at ha
    obtain ⟨b, hb, hba⟩ := B.no_least (-a) ha
    refine ⟨-b, ?_, lt_neg.1 hba⟩
    change -(-b) ∈ (B : Set ℚ)
    rwa [neg_neg]

private theorem lowerCutToEReal_upperCutNegLower (B : UpperCut) :
    lowerCutToEReal (upperCutNegLower B) = -upperCutToEReal B := by
  simp only [lowerCutToEReal, upperCutToEReal, EReal.neg_iInf]
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    change -p ∈ (B : Set ℚ) at hp
    refine le_iSup_of_le (-p) (le_iSup_of_le hp ?_)
    simp [EReal.coe_neg]
  · refine iSup₂_le fun q hq ↦ ?_
    have hnq : -q ∈ (upperCutNegLower B : Set ℚ) := by
      change -(-q) ∈ (B : Set ℚ)
      rwa [neg_neg]
    refine le_iSup_of_le (-q) (le_iSup_of_le hnq ?_)
    simp [EReal.coe_neg]

/-- Remark `\label{RemAdditionExtReals}` ($\mathcal{U}$-case): the order isomorphism
`upperCutOrderIsoEReal : UpperCut ≃o EReal` carries addition in $\mathcal{U}$ to Hamel's
inf-addition $x \isum y = -((-x) + (-y))$ on $\mathrm{EReal}$. -/
theorem upperCutOrderIsoEReal_add (B B' : UpperCut) :
    upperCutOrderIsoEReal (B + B') =
      infAdd (upperCutOrderIsoEReal B) (upperCutOrderIsoEReal B') := by
  simp only [upperCutOrderIsoEReal_apply, infAdd]
  rw [← neg_inj, neg_neg, ← lowerCutToEReal_upperCutNegLower,
    ← lowerCutToEReal_upperCutNegLower, ← lowerCutToEReal_upperCutNegLower]
  have hneg_add : upperCutNegLower (B + B') = upperCutNegLower B + upperCutNegLower B' := by
    refine SetLike.ext fun q ↦ ?_
    change -q ∈ (B : Set ℚ) + (B' : Set ℚ) ↔ q ∈ -(B : Set ℚ) + -(B' : Set ℚ)
    simp only [Set.mem_neg, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hb, b', hb', hsum⟩
      exact ⟨-b, by simpa using hb, -b', by simpa using hb', by linarith⟩
    · rintro ⟨a, ha, a', ha', hsum⟩
      exact ⟨-a, by simpa using ha, -a', by simpa using ha', by linarith⟩
  rw [hneg_add]
  exact lowerCutAddEquivEReal.map_add (upperCutNegLower B) (upperCutNegLower B')

end ExtendedReals

end

end Papers.arxiv_2601_02229
