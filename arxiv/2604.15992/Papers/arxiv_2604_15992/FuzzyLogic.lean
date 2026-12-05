module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo F. Castro, "Solving Fuzzy
   Satisfiability via Mixed-Integer Non-Linear Programming", arXiv:2604.15992,
   https://arxiv.org/abs/2604.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Fuzzy Logics, T-Norms, Formulas, and Clauses (`arXiv:2604.15992`, Section 2)

This module formalizes the fuzzy logic preliminaries of Pablo F. Castro,
*"Solving Fuzzy Satisfiability via Mixed-Integer Non-Linear Programming"*
(`arXiv:2604.15992`, `main.tex:95-158`).

## Main definitions

- `TNorm`: continuous-domain t-norm axioms on `[0, 1]` (`unitInterval`).
- `lukAnd`, `lukOr`, `lukImp`, `lukNot`: Łukasiewicz logic operators (`main.tex:121-130`).
- `prodAnd`, `prodOr`, `prodImp`, `prodNot`: Product logic operators (`main.tex:133-141`).
- `godelAnd`, `godelOr`, `godelImp`, `godelNot`: Gödel logic operators (`main.tex:143-151`).
- `RatUnit`, `FuzzyFormula`, `FuzzyClause`, `Valuation`, `IsSatInf`: Rational Pavelka
  fuzzy formulas over the Algorithm 1 operator basis, clauses `ℓ ≤ φ ≤ u`, and `SAT_∞`
  (`main.tex:152-158`).

## Main results

- `lukTNorm`, `prodTNorm`, `godelTNorm`: Łukasiewicz, Product, and Gödel conjunctions
  are genuine t-norms on `[0, 1]`, with residuation laws for all three implications.
- Expressive interdefinability of Łukasiewicz and Gödel operators from the Algorithm 1
  basis `{⇒_Ł, ∧_Π, ∨_Π, ⇒_Π, ¬_Π}` and `0`, together with discontinuity of `¬_Π` and `⇒_G`.
- `not_isSatInf_footnoteOneClauses`: the pathological Product-logic instance from
  Footnote 1 (`main.tex:95-98`) is unsatisfiable.
-/

public section

namespace Papers.arxiv_2604_15992

open scoped unitInterval

/-! ### T-norms and the three fuzzy logics -/

/-- A t-norm on `[0, 1]` (`unitInterval`): a commutative, associative, monotone binary
operation with identity `1` (`main.tex:110-118`). -/
@[ext]
structure TNorm where
  /-- The underlying binary operation `⊗ : [0, 1] × [0, 1] → [0, 1]`. -/
  op : I → I → I
  /-- Commutativity: `x ⊗ y = y ⊗ x`. -/
  comm : ∀ x y, op x y = op y x
  /-- Associativity: `x ⊗ (y ⊗ z) = (x ⊗ y) ⊗ z`. -/
  assoc : ∀ x y z, op x (op y z) = op (op x y) z
  /-- Monotonicity in the first argument (hence in both by commutativity). -/
  mono_left : ∀ {x y} (z : I), x ≤ y → op x z ≤ op y z
  /-- Left identity: `1 ⊗ x = x`. -/
  one_op : ∀ x, op 1 x = x

/-- Monotonicity of a t-norm in both arguments. -/
theorem TNorm.mono (t : TNorm) {x₁ y₁ x₂ y₂ : I} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    t.op x₁ x₂ ≤ t.op y₁ y₂ := by
  calc
    t.op x₁ x₂ ≤ t.op y₁ x₂ := t.mono_left x₂ h₁
    _ = t.op x₂ y₁ := t.comm y₁ x₂
    _ ≤ t.op y₂ y₁ := t.mono_left y₁ h₂
    _ = t.op y₁ y₂ := t.comm y₂ y₁

/-- Right identity of a t-norm: `x ⊗ 1 = x`. -/
theorem TNorm.op_one (t : TNorm) (x : I) : t.op x 1 = x := by
  rw [t.comm, t.one_op]

/-! #### Łukasiewicz Logic (`main.tex:121-130`) -/

/-- Łukasiewicz conjunction: `x ∧_Ł y = max(0, x + y - 1)`. -/
def lukAnd (x y : I) : I :=
  ⟨max 0 ((x : ℝ) + y - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [x.2.2, y.2.2])⟩

/-- Łukasiewicz disjunction: `x ∨_Ł y = min(1, x + y)`. -/
def lukOr (x y : I) : I :=
  ⟨min 1 ((x : ℝ) + y),
    le_min zero_le_one (by linarith [x.2.1, y.2.1]), min_le_left _ _⟩

/-- Łukasiewicz implication: `x ⇒_Ł y = (x ≤ y) ? 1 : (1 - x) + y`. -/
noncomputable def lukImp (x y : I) : I :=
  if h : x ≤ y then 1
  else ⟨(1 - (x : ℝ)) + y,
    by linarith [x.2.2, y.2.1],
    by
      have hlt : (y : ℝ) < x := not_le.mp h
      linarith⟩

/-- Łukasiewicz negation: `¬_Ł x = 1 - x` (`unitInterval.symm`). -/
def lukNot (x : I) : I := σ x

@[simp]
theorem coe_lukAnd (x y : I) : (lukAnd x y : ℝ) = max 0 ((x : ℝ) + y - 1) := by rfl

@[simp]
theorem coe_lukOr (x y : I) : (lukOr x y : ℝ) = min 1 ((x : ℝ) + y) := by rfl

@[simp]
theorem coe_lukNot (x : I) : (lukNot x : ℝ) = 1 - (x : ℝ) := by
  exact unitInterval.coe_symm_eq x

/-- Real-valued formula for Łukasiewicz implication. -/
theorem coe_lukImp (x y : I) :
    (lukImp x y : ℝ) = if x ≤ y then 1 else (1 - (x : ℝ)) + y := by
  unfold lukImp
  split_ifs <;> rfl

/-- Equivalent `min`-form of Łukasiewicz implication: `x ⇒_Ł y = min(1, 1 - x + y)`. -/
theorem coe_lukImp_eq_min (x y : I) :
    (lukImp x y : ℝ) = min 1 (1 - (x : ℝ) + y) := by
  rw [coe_lukImp]
  split_ifs with h
  · have h' : (x : ℝ) ≤ y := h
    symm
    exact min_eq_left (by linarith)
  · have h' : (y : ℝ) < x := not_le.mp h
    symm
    exact min_eq_right (by linarith)

/-- Łukasiewicz conjunction forms a t-norm on `[0, 1]`. -/
def lukTNorm : TNorm where
  op := lukAnd
  comm x y := by
    ext
    simp [coe_lukAnd, add_comm]
  assoc x y z := by
    ext
    simp only [coe_lukAnd]
    rcases le_total ((y : ℝ) + z - 1) 0 with hyz | hyz <;>
      rcases le_total ((x : ℝ) + y - 1) 0 with hxy | hxy
    · rw [max_eq_left hyz, max_eq_left hxy]
      have hx : (x : ℝ) + 0 - 1 ≤ 0 := by linarith [x.2.2]
      have hz : 0 + (z : ℝ) - 1 ≤ 0 := by linarith [z.2.2]
      rw [max_eq_left hx, max_eq_left hz]
    · rw [max_eq_left hyz, max_eq_right hxy]
      have hx : (x : ℝ) + 0 - 1 ≤ 0 := by linarith [x.2.2]
      have hxyz : ((x : ℝ) + y - 1) + z - 1 ≤ 0 := by linarith [x.2.2]
      rw [max_eq_left hx, max_eq_left hxyz]
    · rw [max_eq_right hyz, max_eq_left hxy]
      have hz : 0 + (z : ℝ) - 1 ≤ 0 := by linarith [z.2.2]
      have hxyz : (x : ℝ) + ((y : ℝ) + z - 1) - 1 ≤ 0 := by linarith [z.2.2]
      rw [max_eq_left hxyz, max_eq_left hz]
    · rw [max_eq_right hyz, max_eq_right hxy]
      congr 1
      ring
  mono_left z hxy := by
    change max 0 ((_ : ℝ) + z - 1) ≤ max 0 ((_ : ℝ) + z - 1)
    have h : (_ : ℝ) ≤ _ := hxy
    exact max_le_max_left 0 (by linarith)
  one_op x := by
    ext
    simp [coe_lukAnd, x.2.1]

/-- Residuation law for Łukasiewicz logic: `(z ∧_Ł x) ≤ y ↔ z ≤ (x ⇒_Ł y)`. -/
theorem lukAnd_le_iff_le_lukImp (x y z : I) :
    lukAnd z x ≤ y ↔ z ≤ lukImp x y := by
  change (lukAnd z x : ℝ) ≤ y ↔ (z : ℝ) ≤ (lukImp x y : ℝ)
  rw [coe_lukAnd, coe_lukImp_eq_min]
  constructor
  · intro h
    refine le_min z.2.2 ?_
    have h2 : (z : ℝ) + x - 1 ≤ y := le_trans (le_max_right _ _) h
    linarith
  · intro h
    refine max_le y.2.1 ?_
    have h2 : (z : ℝ) ≤ 1 - (x : ℝ) + y := le_trans h (min_le_right _ _)
    linarith

/-! #### Product Logic (`main.tex:133-141`) -/

/-- Product conjunction: `x ∧_Π y = x * y`. -/
def prodAnd (x y : I) : I := x * y

/-- Product disjunction: `x ∨_Π y = x + y - x * y`. -/
def prodOr (x y : I) : I :=
  ⟨(x : ℝ) + y - (x : ℝ) * y,
    by nlinarith [x.2.1, y.2.1, x.2.2, y.2.2],
    by nlinarith [x.2.1, y.2.1, x.2.2, y.2.2]⟩

/-- Product implication: `x ⇒_Π y = (x ≤ y) ? 1 : y / x`.
In the else branch `y < x`, so `0 < x` and the division `y / x` is never by zero. -/
noncomputable def prodImp (x y : I) : I :=
  if h : x ≤ y then 1
  else ⟨(y : ℝ) / (x : ℝ),
    unitInterval.div_mem y.2.1 x.2.1 (le_of_lt (not_le.mp h))⟩

/-- Product negation: `¬_Π x = (x = 0) ? 1 : 0`. -/
noncomputable def prodNot (x : I) : I :=
  if x = 0 then 1 else 0

@[simp]
theorem coe_prodAnd (x y : I) : (prodAnd x y : ℝ) = (x : ℝ) * y := by rfl

@[simp]
theorem coe_prodOr (x y : I) : (prodOr x y : ℝ) = (x : ℝ) + y - (x : ℝ) * y := by rfl

/-- Real-valued formula for Product implication. -/
theorem coe_prodImp (x y : I) :
    (prodImp x y : ℝ) = if x ≤ y then 1 else (y : ℝ) / (x : ℝ) := by
  unfold prodImp
  split_ifs <;> rfl

/-- Real-valued formula for Product negation. -/
theorem coe_prodNot (x : I) : (prodNot x : ℝ) = if x = 0 then 1 else 0 := by
  unfold prodNot
  split_ifs <;> rfl

/-- Product conjunction forms a t-norm on `[0, 1]`. -/
def prodTNorm : TNorm where
  op := prodAnd
  comm x y := mul_comm x y
  assoc x y z := (mul_assoc x y z).symm
  mono_left _ hxy := mul_le_mul_of_nonneg_right hxy unitInterval.nonneg'
  one_op x := one_mul x

/-- Residuation law for Product logic: `(z ∧_Π x) ≤ y ↔ z ≤ (x ⇒_Π y)`. -/
theorem prodAnd_le_iff_le_prodImp (x y z : I) :
    prodAnd z x ≤ y ↔ z ≤ prodImp x y := by
  change (z : ℝ) * x ≤ y ↔ (z : ℝ) ≤ (prodImp x y : ℝ)
  rw [coe_prodImp]
  split_ifs with hxy
  · have hxyle : (x : ℝ) ≤ y := hxy
    constructor
    · intro _
      exact z.2.2
    · intro _
      calc
        (z : ℝ) * x ≤ 1 * x := mul_le_mul_of_nonneg_right z.2.2 x.2.1
        _ = x := one_mul _
        _ ≤ y := hxyle
  · have hxpos : (0 : ℝ) < x := lt_of_le_of_lt y.2.1 (not_le.mp hxy)
    exact (le_div_iff₀ hxpos).symm

/-! #### Gödel Logic (`main.tex:143-151`) -/

/-- Gödel conjunction: `x ∧_G y = min(x, y)`. -/
def godelAnd (x y : I) : I := min x y

/-- Gödel disjunction: `x ∨_G y = max(x, y)`. -/
def godelOr (x y : I) : I := max x y

/-- Gödel implication: `x ⇒_G y = (x ≤ y) ? 1 : y`. -/
noncomputable def godelImp (x y : I) : I :=
  if x ≤ y then 1 else y

/-- Gödel negation: `¬_G x = (x = 0) ? 1 : 0`. -/
noncomputable def godelNot (x : I) : I :=
  if x = 0 then 1 else 0

@[simp]
theorem coe_godelAnd (x y : I) : (godelAnd x y : ℝ) = min (x : ℝ) (y : ℝ) := by rfl

@[simp]
theorem coe_godelOr (x y : I) : (godelOr x y : ℝ) = max (x : ℝ) (y : ℝ) := by rfl

/-- Real-valued formula for Gödel implication. -/
theorem coe_godelImp (x y : I) : (godelImp x y : ℝ) = if x ≤ y then 1 else (y : ℝ) := by
  unfold godelImp
  split_ifs <;> rfl

/-- Gödel negation coincides with Product negation. -/
theorem godelNot_eq_prodNot (x : I) : godelNot x = prodNot x := by rfl

/-- Gödel conjunction forms a t-norm on `[0, 1]`. -/
def godelTNorm : TNorm where
  op := godelAnd
  comm x y := min_comm x y
  assoc x y z := (min_assoc x y z).symm
  mono_left z hxy := min_le_min_right z hxy
  one_op _ := min_eq_right unitInterval.le_one'

/-- Residuation law for Gödel logic: `(z ∧_G x) ≤ y ↔ z ≤ (x ⇒_G y)`. -/
theorem godelAnd_le_iff_le_godelImp (x y z : I) :
    godelAnd z x ≤ y ↔ z ≤ godelImp x y := by
  unfold godelAnd godelImp
  split_ifs with hxy
  · constructor
    · intro _
      exact unitInterval.le_one'
    · intro _
      exact le_trans (min_le_right z x) hxy
  · constructor
    · intro h
      rcases le_total z x with hzx | hxz
      · rwa [min_eq_left hzx] at h
      · rw [min_eq_right hxz] at h
        exact absurd h hxy
    · intro hzy
      exact le_trans (min_le_left z x) hzy

/-! ### Expressive interdefinability of operators (`main.tex:154, 226`) -/

/-- `¬_Ł x = x ⇒_Ł 0`. -/
theorem lukNot_eq_lukImp_zero (x : I) : lukNot x = lukImp x 0 := by
  ext
  rw [coe_lukNot, coe_lukImp]
  split_ifs with h
  · have hx0 : (x : ℝ) = 0 := le_antisymm h x.2.1
    linarith
  · simp

/-- `x ∨_Ł y = (¬_Ł x) ⇒_Ł y`. -/
theorem lukOr_eq_lukImp (x y : I) : lukOr x y = lukImp (lukNot x) y := by
  ext
  rw [coe_lukOr, coe_lukImp_eq_min, coe_lukNot]
  ring_nf

/-- `x ∧_Ł y = ¬_Ł ((¬_Ł x) ∨_Ł (¬_Ł y))`. -/
theorem lukAnd_eq_lukNot_lukOr (x y : I) :
    lukAnd x y = lukNot (lukOr (lukNot x) (lukNot y)) := by
  ext
  simp only [coe_lukAnd, coe_lukNot, coe_lukOr]
  rcases le_total (1 : ℝ) ((1 - (x : ℝ)) + (1 - (y : ℝ))) with h | h
  · rw [min_eq_left h]
    symm
    have hle : (x : ℝ) + y - 1 ≤ 0 := by linarith
    rw [max_eq_left hle]
    ring
  · rw [min_eq_right h]
    symm
    have hge : 0 ≤ (x : ℝ) + y - 1 := by linarith
    rw [max_eq_right hge]
    ring

/-- Product disjunction via Product conjunction and Łukasiewicz negation (`main.tex:154`). -/
theorem prodOr_eq_lukNot_prodAnd (x y : I) :
    prodOr x y = lukNot (prodAnd (lukNot x) (lukNot y)) := by
  ext
  simp only [coe_prodOr, coe_lukNot, coe_prodAnd]
  ring

/-- Gödel disjunction via Gödel conjunction and Łukasiewicz negation (`main.tex:154`). -/
theorem godelOr_eq_lukNot_godelAnd (x y : I) :
    godelOr x y = lukNot (godelAnd (lukNot x) (lukNot y)) := by
  ext
  simp only [coe_godelOr, coe_lukNot, coe_godelAnd]
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- Gödel conjunction is definable in Łukasiewicz logic: `min(x, y) = x ∧_Ł (x ⇒_Ł y)`. -/
theorem godelAnd_eq_luk (x y : I) : godelAnd x y = lukAnd x (lukImp x y) := by
  ext
  rw [coe_godelAnd, coe_lukAnd, coe_lukImp]
  split_ifs with h
  · have h' : (x : ℝ) ≤ y := h
    rw [min_eq_left h']
    have heq : (x : ℝ) + 1 - 1 = x := by ring
    rw [heq, max_eq_right x.2.1]
  · have h' : (y : ℝ) < x := not_le.mp h
    rw [min_eq_right (le_of_lt h')]
    have heq : (x : ℝ) + (1 - (x : ℝ) + y) - 1 = y := by ring
    rw [heq, max_eq_right y.2.1]

/-- Gödel disjunction is definable in Łukasiewicz logic: `max(x, y) = (x ⇒_Ł y) ⇒_Ł y`. -/
theorem godelOr_eq_luk (x y : I) : godelOr x y = lukImp (lukImp x y) y := by
  ext
  rw [coe_godelOr, coe_lukImp]
  by_cases hxy : x ≤ y
  · have hxy' : (x : ℝ) ≤ y := hxy
    have himp : (lukImp x y : ℝ) = 1 := by simp [coe_lukImp, hxy]
    rw [max_eq_right hxy', himp]
    split_ifs with h1y
    · have hy1 : (y : ℝ) = 1 := by
        have h' : (lukImp x y : ℝ) ≤ y := h1y
        linarith [y.2.2]
      exact hy1
    · ring
  · have hlt : (y : ℝ) < x := not_le.mp hxy
    have himp : (lukImp x y : ℝ) = 1 - (x : ℝ) + y := by simp [coe_lukImp, hxy]
    rw [max_eq_left (le_of_lt hlt), himp]
    split_ifs with hle
    · have h' : 1 - (x : ℝ) + y ≤ y := by
        have hcoe : (lukImp x y : ℝ) ≤ y := hle
        linarith
      exact le_antisymm x.2.2 (by linarith)
    · ring

/-- Gödel implication is definable from Łukasiewicz implication, Product negation, and `0`:
`x ⇒_G y = max(¬_Π(¬_Ł(x ⇒_Ł y)), y)` (using Baaz's `Δ(z) = ¬_Π(¬_Ł z)`). -/
theorem godelImp_eq_luk_prodNot (x y : I) :
    godelImp x y = godelOr (prodNot (lukNot (lukImp x y))) y := by
  ext
  rw [coe_godelImp, coe_godelOr, coe_prodNot]
  by_cases hxy : x ≤ y
  · have hzero : lukNot (lukImp x y) = 0 := by
      ext
      rw [coe_lukNot, coe_lukImp]
      simp [hxy]
    simp [hxy, hzero, max_eq_left y.2.2]
  · have hne : lukNot (lukImp x y) ≠ 0 := by
      intro hzero
      have h1 : (lukImp x y : ℝ) = 1 := by
        have h' : (lukNot (lukImp x y) : ℝ) = 0 := congrArg Subtype.val hzero
        rw [coe_lukNot] at h'
        linarith
      rw [coe_lukImp] at h1
      simp only [hxy, ↓reduceIte] at h1
      have hlt : (y : ℝ) < x := not_le.mp hxy
      linarith
    simp [hxy, hne, max_eq_right y.2.1]

/-- Product / Gödel negation is discontinuous on `[0, 1]` (hence cannot be expressed solely
by continuous Łukasiewicz operators and constants, clarifying the prose remark at
`main.tex:226`). -/
theorem not_continuous_prodNot : ¬ Continuous prodNot := by
  intro hcont
  have hclosed : IsClosed (prodNot ⁻¹' {(0 : I)}) :=
    isClosed_singleton.preimage hcont
  have hpre : prodNot ⁻¹' {(0 : I)} = {x : I | x ≠ 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, prodNot]
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  rw [hpre] at hclosed
  have hopen : IsOpen ({(0 : I)} : Set I) := by
    have hcompl : ({(0 : I)} : Set I) = ({x : I | x ≠ 0})ᶜ := by
      ext x
      simp
    rw [hcompl]
    exact hclosed.isOpen_compl
  have hclopen : IsClopen ({(0 : I)} : Set I) := ⟨isClosed_singleton, hopen⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.singleton_ne_empty (0 : I) hemp
  · have h1 : (1 : I) ∈ ({(0 : I)} : Set I) := by
      rw [huniv]
      trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-! ### Fuzzy formulas, valuations, clauses, and `SAT_∞` (`main.tex:152-158`) -/

/-- A rational constant in `[0, 1]`, as used in Rational Pavelka fuzzy formulas
(`main.tex:152`). -/
abbrev RatUnit := { q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1 }

/-- Coercion of a rational constant in `[0, 1]` to `unitInterval`. -/
def RatUnit.toUnitInterval (k : RatUnit) : I :=
  ⟨(k.1 : ℝ), Rat.cast_nonneg.mpr k.2.1, by exact_mod_cast k.2.2⟩

@[simp]
theorem RatUnit.coe_toUnitInterval (k : RatUnit) :
    (k.toUnitInterval : ℝ) = (k.1 : ℝ) := by rfl

/-- The rational constant `0 ∈ [0, 1]`. -/
def RatUnit.zero : RatUnit := ⟨0, le_rfl, by norm_num⟩

/-- The rational constant `1 ∈ [0, 1]`. -/
def RatUnit.one : RatUnit := ⟨1, by norm_num, le_rfl⟩

@[simp]
theorem RatUnit.val_zero : (RatUnit.zero.1 : ℝ) = 0 := by
  simp [RatUnit.zero]

@[simp]
theorem RatUnit.toUnitInterval_zero : RatUnit.zero.toUnitInterval = 0 := by
  ext
  simp [RatUnit.zero]

@[simp]
theorem RatUnit.toUnitInterval_one : RatUnit.one.toUnitInterval = 1 := by
  ext
  simp [RatUnit.one]

/-- Fuzzy propositional formulas over fuzzy variables `α` in the operator basis of
Algorithm 1 (`main.tex:152, 167-223`, Appendix `main.tex:408-479`). -/
inductive FuzzyFormula (α : Type*) where
  /-- A fuzzy variable `x ∈ X`. -/
  | var (x : α)
  /-- A rational constant `k ∈ [0, 1]`. -/
  | const (k : RatUnit)
  /-- Łukasiewicz implication `φ ⇒_Ł ψ`. -/
  | lukImp (φ ψ : FuzzyFormula α)
  /-- Product conjunction `φ ∧_Π ψ`. -/
  | prodAnd (φ ψ : FuzzyFormula α)
  /-- Product disjunction `φ ∨_Π ψ`. -/
  | prodOr (φ ψ : FuzzyFormula α)
  /-- Product implication `φ ⇒_Π ψ`. -/
  | prodImp (φ ψ : FuzzyFormula α)
  /-- Product / Gödel negation `¬_Π φ`. -/
  | prodNot (φ : FuzzyFormula α)
  deriving DecidableEq

/-- The finite set `Var(φ)` of fuzzy variables occurring in a formula `φ` (`main.tex:405`). -/
def FuzzyFormula.vars {α : Type*} [DecidableEq α] : FuzzyFormula α → Finset α
  | .var x => {x}
  | .const _ => ∅
  | .lukImp φ ψ => φ.vars ∪ ψ.vars
  | .prodAnd φ ψ => φ.vars ∪ ψ.vars
  | .prodOr φ ψ => φ.vars ∪ ψ.vars
  | .prodImp φ ψ => φ.vars ∪ ψ.vars
  | .prodNot φ => φ.vars

@[simp]
theorem FuzzyFormula.vars_var {α : Type*} [DecidableEq α] (x : α) :
    (FuzzyFormula.var x).vars = {x} := by rfl

@[simp]
theorem FuzzyFormula.vars_const {α : Type*} [DecidableEq α] (k : RatUnit) :
    (FuzzyFormula.const k : FuzzyFormula α).vars = ∅ := by rfl

@[simp]
theorem FuzzyFormula.vars_lukImp {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.lukImp φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem FuzzyFormula.vars_prodAnd {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem FuzzyFormula.vars_prodOr {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem FuzzyFormula.vars_prodImp {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodImp φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem FuzzyFormula.vars_prodNot {α : Type*} [DecidableEq α] (φ : FuzzyFormula α) :
    (FuzzyFormula.prodNot φ).vars = φ.vars := by rfl

/-- The finite set of all subformulas of a fuzzy formula `φ`. -/
def FuzzyFormula.subformulas {α : Type*} [DecidableEq α] :
    FuzzyFormula α → Finset (FuzzyFormula α)
  | .var x => {.var x}
  | .const k => {.const k}
  | .lukImp φ ψ => insert (.lukImp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .prodAnd φ ψ => insert (.prodAnd φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .prodOr φ ψ => insert (.prodOr φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .prodImp φ ψ => insert (.prodImp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .prodNot φ => insert (.prodNot φ) φ.subformulas

@[simp]
theorem FuzzyFormula.subformulas_var {α : Type*} [DecidableEq α] (x : α) :
    (FuzzyFormula.var x).subformulas = {.var x} := by rfl

@[simp]
theorem FuzzyFormula.subformulas_const {α : Type*} [DecidableEq α] (k : RatUnit) :
    (FuzzyFormula.const k : FuzzyFormula α).subformulas = {.const k} := by rfl

@[simp]
theorem FuzzyFormula.subformulas_lukImp {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.lukImp φ ψ).subformulas =
      insert (.lukImp φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

@[simp]
theorem FuzzyFormula.subformulas_prodAnd {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).subformulas =
      insert (.prodAnd φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

@[simp]
theorem FuzzyFormula.subformulas_prodOr {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).subformulas =
      insert (.prodOr φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

@[simp]
theorem FuzzyFormula.subformulas_prodImp {α : Type*} [DecidableEq α] (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodImp φ ψ).subformulas =
      insert (.prodImp φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

@[simp]
theorem FuzzyFormula.subformulas_prodNot {α : Type*} [DecidableEq α] (φ : FuzzyFormula α) :
    (FuzzyFormula.prodNot φ).subformulas = insert (.prodNot φ) φ.subformulas := by rfl

/-- Every formula is a subformula of itself. -/
theorem FuzzyFormula.self_mem_subformulas {α : Type*} [DecidableEq α] (φ : FuzzyFormula α) :
    φ ∈ φ.subformulas := by
  cases φ <;> simp [FuzzyFormula.subformulas]

/-- Subformula membership is transitive: variables of any subformula lie in `Var(ψ)`. -/
theorem FuzzyFormula.vars_subset_of_mem_subformulas {α : Type*} [DecidableEq α]
    {φ ψ : FuzzyFormula α} (h : φ ∈ ψ.subformulas) : φ.vars ⊆ ψ.vars := by
  induction ψ with
  | var x =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | const k =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | lukImp a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans Finset.subset_union_left
    · exact (ihb hb).trans Finset.subset_union_right
  | prodAnd a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans Finset.subset_union_left
    · exact (ihb hb).trans Finset.subset_union_right
  | prodOr a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans Finset.subset_union_left
    · exact (ihb hb).trans Finset.subset_union_right
  | prodImp a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans Finset.subset_union_left
    · exact (ihb hb).trans Finset.subset_union_right
  | prodNot a iha =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact Finset.Subset.rfl
    · exact iha ha

/-- Predicate characterizing formulas in the continuous operator fragment
`{var, const, ⇒_Ł, ∧_Π, ∨_Π}` (excluding the discontinuous operators `⇒_Π` and `¬_Π`). -/
def FuzzyFormula.IsContinuousFragment {α : Type*} : FuzzyFormula α → Prop
  | .var _ => True
  | .const _ => True
  | .lukImp φ ψ => φ.IsContinuousFragment ∧ ψ.IsContinuousFragment
  | .prodAnd φ ψ => φ.IsContinuousFragment ∧ ψ.IsContinuousFragment
  | .prodOr φ ψ => φ.IsContinuousFragment ∧ ψ.IsContinuousFragment
  | .prodImp _ _ => False
  | .prodNot _ => False

/-- Characterization of `IsContinuousFragment` on constructors. -/
theorem FuzzyFormula.isContinuousFragment_var {α : Type*} (x : α) :
    (FuzzyFormula.var x).IsContinuousFragment := by trivial

/-- Constants belong to the continuous fragment. -/
theorem FuzzyFormula.isContinuousFragment_const {α : Type*} (k : RatUnit) :
    (FuzzyFormula.const k : FuzzyFormula α).IsContinuousFragment := by trivial

/-- Characterization of `IsContinuousFragment` on `lukImp`. -/
theorem FuzzyFormula.isContinuousFragment_lukImp {α : Type*} (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.lukImp φ ψ).IsContinuousFragment ↔
      φ.IsContinuousFragment ∧ ψ.IsContinuousFragment := by rfl

/-- Characterization of `IsContinuousFragment` on `prodAnd`. -/
theorem FuzzyFormula.isContinuousFragment_prodAnd {α : Type*} (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).IsContinuousFragment ↔
      φ.IsContinuousFragment ∧ ψ.IsContinuousFragment := by rfl

/-- Characterization of `IsContinuousFragment` on `prodOr`. -/
theorem FuzzyFormula.isContinuousFragment_prodOr {α : Type*} (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).IsContinuousFragment ↔
      φ.IsContinuousFragment ∧ ψ.IsContinuousFragment := by rfl

/-- Product implication does not belong to the continuous fragment. -/
theorem FuzzyFormula.not_isContinuousFragment_prodImp {α : Type*} (φ ψ : FuzzyFormula α) :
    ¬ (FuzzyFormula.prodImp φ ψ).IsContinuousFragment := by intro h; exact h

/-- Product negation does not belong to the continuous fragment. -/
theorem FuzzyFormula.not_isContinuousFragment_prodNot {α : Type*} (φ : FuzzyFormula α) :
    ¬ (FuzzyFormula.prodNot φ).IsContinuousFragment := by intro h; exact h

/-- Predicate characterizing formulas using only `{var, const, ∧_Π, ∨_Π}` (producing no
auxiliary integer variables or minimization objective in Algorithm 1). -/
def FuzzyFormula.IsPureProductPos {α : Type*} : FuzzyFormula α → Prop
  | .var _ => True
  | .const _ => True
  | .lukImp _ _ => False
  | .prodAnd φ ψ => φ.IsPureProductPos ∧ ψ.IsPureProductPos
  | .prodOr φ ψ => φ.IsPureProductPos ∧ ψ.IsPureProductPos
  | .prodImp _ _ => False
  | .prodNot _ => False

/-- Variables belong to the pure positive Product fragment. -/
theorem FuzzyFormula.isPureProductPos_var {α : Type*} (x : α) :
    (FuzzyFormula.var x).IsPureProductPos := by trivial

/-- Constants belong to the pure positive Product fragment. -/
theorem FuzzyFormula.isPureProductPos_const {α : Type*} (k : RatUnit) :
    (FuzzyFormula.const k : FuzzyFormula α).IsPureProductPos := by trivial

/-- Characterization of `IsPureProductPos` on `prodAnd`. -/
theorem FuzzyFormula.isPureProductPos_prodAnd {α : Type*} (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).IsPureProductPos ↔
      φ.IsPureProductPos ∧ ψ.IsPureProductPos := by rfl

/-- Characterization of `IsPureProductPos` on `prodOr`. -/
theorem FuzzyFormula.isPureProductPos_prodOr {α : Type*} (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).IsPureProductPos ↔
      φ.IsPureProductPos ∧ ψ.IsPureProductPos := by rfl

/-- Łukasiewicz implication does not belong to `IsPureProductPos`. -/
theorem FuzzyFormula.not_isPureProductPos_lukImp {α : Type*} (φ ψ : FuzzyFormula α) :
    ¬ (FuzzyFormula.lukImp φ ψ).IsPureProductPos := by intro h; exact h

/-- Product implication does not belong to `IsPureProductPos`. -/
theorem FuzzyFormula.not_isPureProductPos_prodImp {α : Type*} (φ ψ : FuzzyFormula α) :
    ¬ (FuzzyFormula.prodImp φ ψ).IsPureProductPos := by intro h; exact h

/-- Product negation does not belong to `IsPureProductPos`. -/
theorem FuzzyFormula.not_isPureProductPos_prodNot {α : Type*} (φ : FuzzyFormula α) :
    ¬ (FuzzyFormula.prodNot φ).IsPureProductPos := by intro h; exact h

/-- Every `{var, const, ∧_Π, ∨_Π}` formula belongs to the continuous fragment. -/
theorem FuzzyFormula.IsPureProductPos.isContinuousFragment {α : Type*} {φ : FuzzyFormula α}
    (h : φ.IsPureProductPos) : φ.IsContinuousFragment := by
  induction φ with
  | var _ | const _ => trivial
  | lukImp _ _ | prodImp _ _ | prodNot _ => exact False.elim h
  | prodAnd _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prodOr _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- A valuation on a finite vocabulary `X`: an element of `[0, 1]^X` (`main.tex:156-157`). -/
abbrev Valuation {α : Type*} (X : Finset α) := X → I

/-- Recursive evaluation `v(φ) ∈ [0, 1]` of a fuzzy formula under a total valuation
`v : α → [0, 1]` (`main.tex:156`). -/
noncomputable def FuzzyFormula.eval {α : Type*} (v : α → I) : FuzzyFormula α → I
  | .var x => v x
  | .const k => k.toUnitInterval
  | .lukImp φ ψ => arxiv_2604_15992.lukImp (φ.eval v) (ψ.eval v)
  | .prodAnd φ ψ => arxiv_2604_15992.prodAnd (φ.eval v) (ψ.eval v)
  | .prodOr φ ψ => arxiv_2604_15992.prodOr (φ.eval v) (ψ.eval v)
  | .prodImp φ ψ => arxiv_2604_15992.prodImp (φ.eval v) (ψ.eval v)
  | .prodNot φ => arxiv_2604_15992.prodNot (φ.eval v)

@[simp]
theorem FuzzyFormula.eval_var {α : Type*} (v : α → I) (x : α) :
    (FuzzyFormula.var x).eval v = v x := by rfl

@[simp]
theorem FuzzyFormula.eval_const {α : Type*} (v : α → I) (k : RatUnit) :
    (FuzzyFormula.const k).eval v = k.toUnitInterval := by rfl

@[simp]
theorem FuzzyFormula.eval_lukImp {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.lukImp φ ψ).eval v = arxiv_2604_15992.lukImp (φ.eval v) (ψ.eval v) := by
  rfl

@[simp]
theorem FuzzyFormula.eval_prodAnd {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).eval v = arxiv_2604_15992.prodAnd (φ.eval v) (ψ.eval v) := by
  rfl

@[simp]
theorem FuzzyFormula.eval_prodOr {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).eval v = arxiv_2604_15992.prodOr (φ.eval v) (ψ.eval v) := by
  rfl

@[simp]
theorem FuzzyFormula.eval_prodImp {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodImp φ ψ).eval v = arxiv_2604_15992.prodImp (φ.eval v) (ψ.eval v) := by
  rfl

@[simp]
theorem FuzzyFormula.eval_prodNot {α : Type*} (v : α → I) (φ : FuzzyFormula α) :
    (FuzzyFormula.prodNot φ).eval v = arxiv_2604_15992.prodNot (φ.eval v) := by
  rfl

/-- Evaluation of `φ` depends only on the values of `v` on `Var(φ)`. -/
theorem FuzzyFormula.eval_eq_of_eq_on_vars {α : Type*} [DecidableEq α]
    {v₁ v₂ : α → I} (φ : FuzzyFormula α) (h : ∀ x ∈ φ.vars, v₁ x = v₂ x) :
    φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | var x => exact h x (by simp [vars])
  | const k => rfl
  | lukImp a b iha ihb =>
    simp only [eval_lukImp]
    rw [iha (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ihb (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | prodAnd a b iha ihb =>
    simp only [eval_prodAnd]
    rw [iha (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ihb (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | prodOr a b iha ihb =>
    simp only [eval_prodOr]
    rw [iha (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ihb (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | prodImp a b iha ihb =>
    simp only [eval_prodImp]
    rw [iha (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ihb (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | prodNot a iha =>
    simp only [eval_prodNot]
    rw [iha h]

/-- Extend a valuation on a finite vocabulary `X` by `0` outside `X`. -/
def Valuation.extendZero {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (x : α) : I :=
  if h : x ∈ X then v ⟨x, h⟩ else 0

@[simp]
theorem Valuation.extendZero_apply_of_mem {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) {x : α} (hx : x ∈ X) :
    v.extendZero x = v ⟨x, hx⟩ := by
  simp [Valuation.extendZero, hx]

/-- Evaluation of a formula `φ` with `Var(φ) ⊆ X` under a valuation `v ∈ [0, 1]^X`. -/
noncomputable def FuzzyFormula.evalOn {α : Type*} [DecidableEq α] {X : Finset α}
    (φ : FuzzyFormula α) (v : Valuation X) : I :=
  φ.eval v.extendZero

/-- `evalOn` equals `eval` on the zero-extended valuation. -/
theorem FuzzyFormula.evalOn_eq_eval_extendZero {α : Type*} [DecidableEq α] {X : Finset α}
    (φ : FuzzyFormula α) (v : Valuation X) :
    φ.evalOn v = φ.eval v.extendZero := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_var {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) {x : α} (hx : x ∈ X) :
    (FuzzyFormula.var x).evalOn v = v ⟨x, hx⟩ := by
  simp [FuzzyFormula.evalOn, hx]

@[simp]
theorem FuzzyFormula.evalOn_const {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (k : RatUnit) :
    (FuzzyFormula.const k).evalOn v = k.toUnitInterval := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_lukImp {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.lukImp φ ψ).evalOn v =
      arxiv_2604_15992.lukImp (φ.evalOn v) (ψ.evalOn v) := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_prodAnd {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodAnd φ ψ).evalOn v =
      arxiv_2604_15992.prodAnd (φ.evalOn v) (ψ.evalOn v) := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_prodOr {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodOr φ ψ).evalOn v =
      arxiv_2604_15992.prodOr (φ.evalOn v) (ψ.evalOn v) := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_prodImp {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (φ ψ : FuzzyFormula α) :
    (FuzzyFormula.prodImp φ ψ).evalOn v =
      arxiv_2604_15992.prodImp (φ.evalOn v) (ψ.evalOn v) := by
  rfl

@[simp]
theorem FuzzyFormula.evalOn_prodNot {α : Type*} [DecidableEq α] {X : Finset α}
    (v : Valuation X) (φ : FuzzyFormula α) :
    (FuzzyFormula.prodNot φ).evalOn v = arxiv_2604_15992.prodNot (φ.evalOn v) := by
  rfl

/-- `evalOn` agrees with `eval` for any total extension of `v`. -/
theorem FuzzyFormula.evalOn_eq_eval {α : Type*} [DecidableEq α] {X : Finset α}
    {φ : FuzzyFormula α} (hφ : φ.vars ⊆ X) (v : Valuation X) (w : α → I)
    (hw : ∀ x : X, w x.1 = v x) :
    φ.evalOn v = φ.eval w := by
  apply FuzzyFormula.eval_eq_of_eq_on_vars
  intro x hx
  have hxX : x ∈ X := hφ hx
  simp only [Valuation.extendZero, hxX, ↓reduceDIte]
  exact (hw ⟨x, hxX⟩).symm

/-- `1`-SAT for a fuzzy formula: there exists a valuation `v` with `v(φ) = 1` (`main.tex:158`). -/
def FuzzyFormula.IsOneSat {α : Type*} [DecidableEq α] (φ : FuzzyFormula α) : Prop :=
  ∃ v : Valuation φ.vars, φ.evalOn v = 1

/-- `k`-SAT for a fuzzy formula: there exists a valuation `v` with `v(φ) ≥ k` (`main.tex:158`). -/
def FuzzyFormula.IsKSat {α : Type*} [DecidableEq α] (k : I) (φ : FuzzyFormula α) : Prop :=
  ∃ v : Valuation φ.vars, k ≤ φ.evalOn v

/-- A fuzzy clause `ℓ ≤ φ ≤ u` with `ℓ, u ∈ [0, 1]` (`main.tex:158`). -/
@[ext]
structure FuzzyClause (α : Type*) where
  /-- Lower bound `ℓ ∈ [0, 1]`. -/
  lower : I
  /-- The fuzzy formula `φ`. -/
  formula : FuzzyFormula α
  /-- Upper bound `u ∈ [0, 1]`. -/
  upper : I

/-- The finite set `Var(Φ)` of fuzzy variables occurring in a finite set of clauses `Φ`
(`main.tex:158, 275`). -/
def clauseSetVars {α : Type*} [DecidableEq α] (Φ : Finset (FuzzyClause α)) : Finset α :=
  Φ.biUnion fun c ↦ c.formula.vars

@[simp]
theorem clauseSetVars_singleton {α : Type*} [DecidableEq α] (c : FuzzyClause α) :
    clauseSetVars ({c} : Finset (FuzzyClause α)) = c.formula.vars := by
  simp [clauseSetVars]

/-- Membership characterization for `clauseSetVars`. -/
theorem mem_clauseSetVars_iff {α : Type*} [DecidableEq α] {Φ : Finset (FuzzyClause α)} {x : α} :
    x ∈ clauseSetVars Φ ↔ ∃ c ∈ Φ, x ∈ c.formula.vars := by
  simp [clauseSetVars]

/-- Every clause's formula variables are contained in `Var(Φ)`. -/
theorem FuzzyClause.vars_subset_clauseSetVars {α : Type*} [DecidableEq α]
    {Φ : Finset (FuzzyClause α)} {c : FuzzyClause α} (hc : c ∈ Φ) :
    c.formula.vars ⊆ clauseSetVars Φ :=
  Finset.subset_biUnion_of_mem (fun c ↦ c.formula.vars) hc

/-- Satisfaction `v ⊨_∞ (ℓ ≤ φ ≤ u)` of a single clause under a total valuation
(`main.tex:158`). -/
def FuzzyClause.Satisfies {α : Type*} (v : α → I) (c : FuzzyClause α) : Prop :=
  c.lower ≤ c.formula.eval v ∧ c.formula.eval v ≤ c.upper

/-- Semantic characterization of single-clause satisfaction. -/
theorem FuzzyClause.satisfies_iff {α : Type*} (v : α → I) (c : FuzzyClause α) :
    c.Satisfies v ↔ c.lower ≤ c.formula.eval v ∧ c.formula.eval v ≤ c.upper := by rfl

/-- Satisfaction `v ⊨_∞ Φ` of a finite set of clauses under a valuation `v ∈ [0, 1]^X`
(`main.tex:158, 276`). -/
def SatisfiesClausesOn {α : Type*} [DecidableEq α] {X : Finset α}
    (Φ : Finset (FuzzyClause α)) (v : Valuation X) : Prop :=
  ∀ c ∈ Φ, c.lower ≤ c.formula.evalOn v ∧ c.formula.evalOn v ≤ c.upper

/-- Semantic characterization of `SatisfiesClausesOn`. -/
theorem satisfiesClausesOn_iff {α : Type*} [DecidableEq α] {X : Finset α}
    (Φ : Finset (FuzzyClause α)) (v : Valuation X) :
    SatisfiesClausesOn Φ v ↔
      ∀ c ∈ Φ, c.lower ≤ c.formula.evalOn v ∧ c.formula.evalOn v ≤ c.upper := by rfl

/-- The set `{ v ∈ [0, 1]^X | v ⊨_∞ Φ }` of satisfying valuations over `X = Var(Φ)`
(`main.tex:276`). -/
def satisfyingValuations {α : Type*} [DecidableEq α]
    (Φ : Finset (FuzzyClause α)) : Set (Valuation (clauseSetVars Φ)) :=
  { v | SatisfiesClausesOn Φ v }

/-- Membership characterization for `satisfyingValuations`. -/
theorem mem_satisfyingValuations_iff {α : Type*} [DecidableEq α]
    (Φ : Finset (FuzzyClause α)) (v : Valuation (clauseSetVars Φ)) :
    v ∈ satisfyingValuations Φ ↔ SatisfiesClausesOn Φ v := by rfl

/-- A finite set of fuzzy clauses `Φ` is `SAT_∞` iff there exists a valuation in
`[0, 1]^{Var(Φ)}` satisfying all clauses in `Φ` (`main.tex:158`). -/
def IsSatInf {α : Type*} [DecidableEq α] (Φ : Finset (FuzzyClause α)) : Prop :=
  (satisfyingValuations Φ).Nonempty

/-- Semantic characterization of `IsSatInf`. -/
theorem isSatInf_iff {α : Type*} [DecidableEq α] (Φ : Finset (FuzzyClause α)) :
    IsSatInf Φ ↔ (satisfyingValuations Φ).Nonempty := by rfl

/-- `IsSatInf Φ` is equivalent to the existence of a total valuation `v : α → [0, 1]`
satisfying every clause in `Φ`. -/
theorem isSatInf_iff_exists_total {α : Type*} [DecidableEq α] (Φ : Finset (FuzzyClause α)) :
    IsSatInf Φ ↔ ∃ v : α → I, ∀ c ∈ Φ, c.Satisfies v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.extendZero, fun c hc ↦ hv c hc⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun x ↦ w x.1, fun c hc ↦ ?_⟩
    have hsub := FuzzyClause.vars_subset_clauseSetVars hc
    have heq := FuzzyFormula.evalOn_eq_eval hsub (fun x ↦ w x.1) w (fun _ ↦ rfl)
    simpa [FuzzyClause.Satisfies, heq] using hw c hc

/-! ### Footnote 1 pathological example (`main.tex:95-98`) -/

/-- The constant `3/4 ∈ [0, 1]`. -/
noncomputable def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The constant `1/2 ∈ [0, 1]`. -/
noncomputable def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem coe_threeQuarters : (threeQuarters : ℝ) = 3 / 4 := by rfl

@[simp]
theorem coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := by rfl

/-- The pathological Product-logic clause set from Footnote 1 (`main.tex:95-98`):
`{ 0.75 ≤ ¬_Π(x₁ ⇒_Π x₂) ⇒_Π x₃ ≤ 0.75, 0 ≤ x₃ ≤ 0.5 }`. -/
noncomputable def footnoteOneClauses : Finset (FuzzyClause (Fin 3)) :=
  let c₁ : FuzzyClause (Fin 3) :=
    ⟨threeQuarters,
      .prodImp (.prodNot (.prodImp (.var 0) (.var 1))) (.var 2),
      threeQuarters⟩
  let c₂ : FuzzyClause (Fin 3) := ⟨0, .var 2, halfUnit⟩
  by
    classical
    exact {c₁, c₂}

/-- Membership characterization for `footnoteOneClauses`. -/
theorem mem_footnoteOneClauses_iff (c : FuzzyClause (Fin 3)) :
    c ∈ footnoteOneClauses ↔
      c = ⟨threeQuarters,
        .prodImp (.prodNot (.prodImp (.var 0) (.var 1))) (.var 2),
        threeQuarters⟩ ∨
      c = ⟨0, .var 2, halfUnit⟩ := by
  classical
  simp [footnoteOneClauses]

/-- The Footnote 1 clause set (`main.tex:95-98`) is unsatisfiable (`¬ SAT_∞`). -/
theorem not_isSatInf_footnoteOneClauses : ¬ IsSatInf footnoteOneClauses := by
  rw [isSatInf_iff_exists_total]
  rintro ⟨v, hv⟩
  have hc₁ :
      (⟨threeQuarters,
        .prodImp (.prodNot (.prodImp (.var 0) (.var 1))) (.var 2),
        threeQuarters⟩ : FuzzyClause (Fin 3)) ∈ footnoteOneClauses := by
    classical
    simp [footnoteOneClauses]
  have hc₂ : (⟨0, .var 2, halfUnit⟩ : FuzzyClause (Fin 3)) ∈ footnoteOneClauses := by
    classical
    simp [footnoteOneClauses]
  have h1 := hv _ hc₁
  have h2 := hv _ hc₂
  simp only [FuzzyClause.Satisfies, FuzzyFormula.eval_prodImp, FuzzyFormula.eval_prodNot,
    FuzzyFormula.eval_var] at h1 h2
  have hv2_le : (v 2 : ℝ) ≤ 1 / 2 := h2.2
  by_cases h0 : prodImp (v 0) (v 1) = 0
  · have hnot : prodNot (prodImp (v 0) (v 1)) = 1 := by simp [prodNot, h0]
    rw [hnot] at h1
    have hval : (prodImp 1 (v 2) : ℝ) = (v 2 : ℝ) := by
      rw [coe_prodImp]
      split_ifs with hle
      · have hv2_1 : (v 2 : ℝ) = 1 := le_antisymm (v 2).2.2 hle
        linarith
      · simp
    have hge : (3 / 4 : ℝ) ≤ (prodImp 1 (v 2) : ℝ) := h1.1
    rw [hval] at hge
    linarith
  · have hnot : prodNot (prodImp (v 0) (v 1)) = 0 := by simp [prodNot, h0]
    rw [hnot] at h1
    have hval : (prodImp 0 (v 2) : ℝ) = 1 := by
      rw [coe_prodImp]
      simp
    have hle : (prodImp 0 (v 2) : ℝ) ≤ 3 / 4 := h1.2
    rw [hval] at hle
    linarith

end Papers.arxiv_2604_15992
