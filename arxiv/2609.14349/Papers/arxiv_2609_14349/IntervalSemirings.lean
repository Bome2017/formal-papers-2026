module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

import Mathlib.Data.Finset.Powerset

/-!
# Interval Semirings and Linear Word Representations

This module formalizes the infinite and finite interval flat semirings $A_\infty$
(`IntervalSemiringInf`) and $A_m$ (`IntervalSemiringFin m`), their cardinality and exact
nilpotency behavior, their isomorphism with flat semirings of linear words $S(w) \simeq A_{|w|}$,
and their canonical embeddings and projections yielding
$\mathrm{Id}(A_\infty) = \bigcap_{m \ge 1} \mathrm{Id}(A_m)$, under standard Lean axioms.

## Main declarations

- `IntervalSemiringInf`, `IntervalSemiringFin`, `card_intervalSemiringFin`: the infinite and
  finite interval flat semirings with `|A_m| = 1 + (m + 1).choose 2`.
- `IsLinearWord`, `linearWordEquivInterval`, `linearWordEquivInterval_zero`,
  `linearWordEquivInterval_symm_zero`: linear words (`w.toList.Nodup`) and the isomorphism
  `FlatWordSemiring {w} ≃[addIdempSemiring] IntervalSemiringFin w.length`.
- `intervalFinToInfEmbedding`, `intervalFinEmbedding`, `intervalFinProj`,
  `intervalFinProj_surjective`, `exists_intervalFinToInfEmbedding_range_finset`,
  `exists_intervalFinToInfEmbedding_comp_fin`, `finEqTheory_intervalInf_eq_iInter`: embeddings,
  projections, finite-tuple factorization, and equational theory intersection.
- `not_isNilpotent_intervalSemiringInf`, `isNilpotentOf_intervalSemiringFin`,
  `not_isNilpotentOf_intervalSemiringFin_self`, `isNilpotent_intervalSemiringFin`: non-nilpotency
  of $A_\infty$ and exact nilpotency index $m + 1$ of $A_m$ ($m \ge 1$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
- Section 1 & Section 6 (`\label{sec:zero}`, `\label{cor:counterexample}`): `IsLinearWord`,
  `linearWordEquivInterval`, embeddings/projections, `finEqTheory_intervalInf_eq_iInter`, and
  the 11-element noncommutative flat semiring $A_4 \simeq S(abcd)$.
- Section 2.1 (`\label{sec:bases}`, `\label{eq:interval}`): `IntervalSemiringInf`,
  `IntervalSemiringFin`, and `card_intervalSemiringFin`.
- Section 5 (Remark 5.1, `\label{sec:infinite}`) & Section 7:
  `not_isNilpotent_intervalSemiringInf`, `isNilpotentOf_intervalSemiringFin`, and
  `not_isNilpotentOf_intervalSemiringFin_self`.
-/

public section

namespace Papers.arxiv_2609_14349

universe u v

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Infinite Interval Semiring `A_∞` -/

/-- The infinite interval flat semiring `A_∞ = {0} ∪ {[i, j] : i < j in ℕ}`. -/
inductive IntervalSemiringInf : Type
  /-- The absorbing zero element `0`. -/
  | zero : IntervalSemiringInf
  /-- A nonempty interval `[i, j]` with `0 ≤ i < j`. -/
  | interval (i j : ℕ) (hij : i < j) : IntervalSemiringInf
  deriving DecidableEq

namespace IntervalSemiringInf

/-- `Zero` instance on `IntervalSemiringInf`. -/
instance instZero : Zero IntervalSemiringInf := ⟨.zero⟩

/-- `IntervalSemiringInf.zero` coincides with `0`. -/
theorem zero_eq : IntervalSemiringInf.zero = (0 : IntervalSemiringInf) := rfl

/-- No interval constructor equals `0 : IntervalSemiringInf`. -/
@[simp] theorem interval_ne_zero (i j : ℕ) (hij : i < j) : interval i j hij ≠ 0 :=
  fun h ↦ by cases h

/-- `0 : IntervalSemiringInf` is distinct from every interval constructor. -/
@[simp] theorem zero_ne_interval (i j : ℕ) (hij : i < j) :
    (0 : IntervalSemiringInf) ≠ interval i j hij := fun h ↦ by cases h

/-- Injectivity of `IntervalSemiringInf.interval`. -/
theorem interval_inj {i₁ j₁ i₂ j₂ : ℕ} {h₁ : i₁ < j₁} {h₂ : i₂ < j₂} :
    interval i₁ j₁ h₁ = interval i₂ j₂ h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩

/-- `SemigroupWithZero` instance on `IntervalSemiringInf`. -/
instance instSemigroupWithZero : SemigroupWithZero IntervalSemiringInf :=
  let mulOp : IntervalSemiringInf → IntervalSemiringInf → IntervalSemiringInf
    | .interval i j hij, .interval k l hkl =>
        if h : j = k then .interval i l (hij.trans (h ▸ hkl)) else .zero
    | _, _ => .zero
  { zero := .zero, mul := mulOp
    zero_mul := fun a ↦ by cases a <;> rfl
    mul_zero := fun a ↦ by cases a <;> rfl
    mul_assoc := fun a b c ↦ by
      rcases a with _ | ⟨i, j, hij⟩; · rfl
      rcases b with _ | ⟨k, l, hkl⟩; · rfl
      rcases c with _ | ⟨p, q, hpq⟩
      · change mulOp (mulOp (interval i j hij) (interval k l hkl)) .zero =
          mulOp (interval i j hij) (mulOp (interval k l hkl) .zero)
        simp only [mulOp]; split_ifs <;> rfl
      · change mulOp (mulOp (interval i j hij) (interval k l hkl)) (interval p q hpq) =
          mulOp (interval i j hij) (mulOp (interval k l hkl) (interval p q hpq))
        by_cases hjk : j = k <;> by_cases hlp : l = p <;> simp [mulOp, hjk, hlp] }

private lemma mul_interval_ite (i j k l : ℕ) (hij : i < j) (hkl : k < l) :
    interval i j hij * interval k l hkl =
      if h : j = k then interval i l (hij.trans (h ▸ hkl)) else 0 := rfl

/-- Product of two adjacent intervals `[i, j] * [k, l]` (`j = k`) in `IntervalSemiringInf`. -/
@[simp] theorem mul_interval_of_eq {i j k l : ℕ} (hij : i < j) (hkl : k < l) (hjk : j = k) :
    interval i j hij * interval k l hkl = interval i l (hij.trans (hjk ▸ hkl)) := by
  rw [mul_interval_ite]; simp [hjk]

/-- Product of two non-adjacent intervals `[i, j] * [k, l]` (`j ≠ k`) in `IntervalSemiringInf`. -/
@[simp] theorem mul_interval_of_ne {i j k l : ℕ} (hij : i < j) (hkl : k < l) (hjk : j ≠ k) :
    interval i j hij * interval k l hkl = 0 := by
  rw [mul_interval_ite]; simp [hjk]

/-- Product of two matching intervals `[i, j] * [j, l]` in `IntervalSemiringInf`. -/
theorem mul_interval_same (i j l : ℕ) (hij : i < j) (hjl : j < l) :
    interval i j hij * interval j l hjl = interval i l (hij.trans hjl) :=
  mul_interval_of_eq hij hjl rfl

/-- Left `0`-cancellation in `IntervalSemiringInf`. -/
theorem mul_left_cancel_of_ne_zero {a b c : IntervalSemiringInf} (heq : a * b = a * c)
    (hne : a * b ≠ 0) : b = c := by
  rcases a with _ | ⟨i, j, hij⟩; · exact (hne (zero_mul b)).elim
  rcases b with _ | ⟨k, l, hkl⟩; · exact (hne (mul_zero _)).elim
  rcases c with _ | ⟨p, q, hpq⟩; · exact (hne (heq.trans (mul_zero _))).elim
  rw [mul_interval_ite, mul_interval_ite] at heq; rw [mul_interval_ite] at hne
  split_ifs at heq hne with hjk hjp
  · subst hjk hjp; exact interval_inj.mpr ⟨rfl, (interval_inj.mp heq).2⟩
  · exact (hne heq).elim

/-- Right `0`-cancellation in `IntervalSemiringInf`. -/
theorem mul_right_cancel_of_ne_zero {a b c : IntervalSemiringInf} (heq : a * b = c * b)
    (hne : a * b ≠ 0) : a = c := by
  rcases b with _ | ⟨k, l, hkl⟩; · exact (hne (mul_zero a)).elim
  rcases a with _ | ⟨i, j, hij⟩; · exact (hne (zero_mul _)).elim
  rcases c with _ | ⟨p, q, hpq⟩; · exact (hne (heq.trans (zero_mul _))).elim
  rw [mul_interval_ite, mul_interval_ite] at heq; rw [mul_interval_ite] at hne
  split_ifs at heq hne with hjk hqk
  · subst hjk hqk; exact interval_inj.mpr ⟨(interval_inj.mp heq).1, rfl⟩
  · exact (hne heq).elim

/-- Canonical `AddIdempSemiring` instance on `IntervalSemiringInf`. -/
instance instAddIdempSemiring : AddIdempSemiring IntervalSemiringInf :=
  AddIdempSemiring.ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

private lemma add_eq_ite (a b : IntervalSemiringInf) : a + b = if a = b then a else 0 := rfl

/-- In `IntervalSemiringInf`, the sum of distinct elements is `0`. -/
@[simp] theorem add_eq_of_ne {a b : IntervalSemiringInf} (hab : a ≠ b) : a + b = 0 := by
  rw [add_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ (hab h).elim

/-- `0` is right additively absorbing in `IntervalSemiringInf`. -/
@[simp] theorem add_zero (a : IntervalSemiringInf) : a + 0 = 0 := by
  by_cases ha : a = 0
  · subst ha; exact AddIdempSemiring.add_self 0
  · exact add_eq_of_ne ha

/-- `0` is left additively absorbing in `IntervalSemiringInf`. -/
@[simp] theorem zero_add (a : IntervalSemiringInf) : 0 + a = 0 := by rw [add_comm, add_zero]

/-- `IntervalSemiringInf` is nontrivial. -/
instance instNontrivial : Nontrivial IntervalSemiringInf :=
  ⟨⟨interval 0 1 Nat.zero_lt_one, 0, interval_ne_zero 0 1 _⟩⟩

/-- `IntervalSemiringInf` is a flat semiring. -/
instance instIsFlatSemiring : IsFlatSemiring IntervalSemiringInf :=
  AddIdempSemiring.isFlatSemiring_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- `flatZero IntervalSemiringInf` coincides with `0`. -/
@[simp] theorem flatZero_eq :
    @AddIdempSemiring.flatZero IntervalSemiringInf _ instIsFlatSemiring = 0 :=
  AddIdempSemiring.flatZero_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

end IntervalSemiringInf

/-! ### 2. Finite Interval Semirings `A_m` -/

/-- The finite interval flat semiring `A_m = {0} ∪ {[i, j] : 0 ≤ i < j ≤ m}`. -/
inductive IntervalSemiringFin (m : ℕ) : Type
  /-- The absorbing zero element `0`. -/
  | zero : IntervalSemiringFin m
  /-- A nonempty interval `[i, j]` with `0 ≤ i < j ≤ m`. -/
  | interval (i j : ℕ) (hij : i < j) (hjm : j ≤ m) : IntervalSemiringFin m
  deriving DecidableEq

namespace IntervalSemiringFin

/-- `Zero` instance on `IntervalSemiringFin m`. -/
instance instZero (m : ℕ) : Zero (IntervalSemiringFin m) := ⟨.zero⟩

/-- `IntervalSemiringFin.zero` coincides with `0`. -/
theorem zero_eq {m : ℕ} : IntervalSemiringFin.zero = (0 : IntervalSemiringFin m) := rfl

/-- No interval constructor equals `0 : IntervalSemiringFin m`. -/
@[simp] theorem interval_ne_zero {m : ℕ} (i j : ℕ) (hij : i < j) (hjm : j ≤ m) :
    interval i j hij hjm ≠ (0 : IntervalSemiringFin m) := fun h ↦ by cases h

/-- `0 : IntervalSemiringFin m` is distinct from every interval constructor. -/
@[simp] theorem zero_ne_interval {m : ℕ} (i j : ℕ) (hij : i < j) (hjm : j ≤ m) :
    (0 : IntervalSemiringFin m) ≠ interval i j hij hjm := fun h ↦ by cases h

/-- Injectivity of `IntervalSemiringFin.interval`. -/
theorem interval_inj {m i₁ j₁ i₂ j₂ : ℕ} {h₁ : i₁ < j₁} {hm₁ : j₁ ≤ m}
    {h₂ : i₂ < j₂} {hm₂ : j₂ ≤ m} :
    interval i₁ j₁ h₁ hm₁ = interval i₂ j₂ h₂ hm₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩

/-- `SemigroupWithZero` instance on `IntervalSemiringFin m`. -/
instance instSemigroupWithZero (m : ℕ) : SemigroupWithZero (IntervalSemiringFin m) :=
  let mulOp : IntervalSemiringFin m → IntervalSemiringFin m → IntervalSemiringFin m
    | .interval i j hij _, .interval k l hkl hlm =>
        if h : j = k then .interval i l (hij.trans (h ▸ hkl)) hlm else .zero
    | _, _ => .zero
  { zero := .zero
    mul := mulOp
    zero_mul := fun a ↦ by cases a <;> rfl
    mul_zero := fun a ↦ by cases a <;> rfl
    mul_assoc := fun a b c ↦ by
      rcases a with _ | ⟨i, j, hij, hjm⟩; · rfl
      rcases b with _ | ⟨k, l, hkl, hlm⟩; · rfl
      rcases c with _ | ⟨p, q, hpq, hqm⟩
      · change mulOp (mulOp (interval i j hij hjm) (interval k l hkl hlm)) .zero =
          mulOp (interval i j hij hjm) (mulOp (interval k l hkl hlm) .zero)
        simp only [mulOp]; split_ifs <;> rfl
      · change mulOp (mulOp (interval i j hij hjm) (interval k l hkl hlm)) (interval p q hpq hqm) =
          mulOp (interval i j hij hjm) (mulOp (interval k l hkl hlm) (interval p q hpq hqm))
        by_cases hjk : j = k <;> by_cases hlp : l = p <;> simp [mulOp, hjk, hlp] }

private lemma mul_interval_ite {m : ℕ} (i j k l : ℕ) (hij : i < j) (hjm : j ≤ m)
    (hkl : k < l) (hlm : l ≤ m) :
    interval i j hij hjm * interval k l hkl hlm =
      if h : j = k then interval i l (hij.trans (h ▸ hkl)) hlm else 0 := rfl

/-- Product of two adjacent intervals `[i, j] * [k, l]` (`j = k`) in `IntervalSemiringFin m`. -/
@[simp] theorem mul_interval_of_eq {m i j k l : ℕ} (hij : i < j) (hjm : j ≤ m)
    (hkl : k < l) (hlm : l ≤ m) (hjk : j = k) :
    interval i j hij hjm * interval k l hkl hlm =
      interval i l (hij.trans (hjk ▸ hkl)) hlm := by
  rw [mul_interval_ite]; simp [hjk]

/-- Product of two non-adjacent intervals `[i, j] * [k, l]` (`j ≠ k`) in
`IntervalSemiringFin m`. -/
@[simp] theorem mul_interval_of_ne {m i j k l : ℕ} (hij : i < j) (hjm : j ≤ m)
    (hkl : k < l) (hlm : l ≤ m) (hjk : j ≠ k) :
    interval i j hij hjm * interval k l hkl hlm = 0 := by
  rw [mul_interval_ite]; simp [hjk]

/-- Product of two matching intervals `[i, j] * [j, l]` in `IntervalSemiringFin m`. -/
theorem mul_interval_same {m : ℕ} (i j l : ℕ) (hij : i < j) (hjm : j ≤ m)
    (hjl : j < l) (hlm : l ≤ m) :
    interval i j hij hjm * interval j l hjl hlm = interval i l (hij.trans hjl) hlm :=
  mul_interval_of_eq hij hjm hjl hlm rfl

/-- Left `0`-cancellation in `IntervalSemiringFin m`. -/
theorem mul_left_cancel_of_ne_zero {m : ℕ} {a b c : IntervalSemiringFin m}
    (heq : a * b = a * c) (hne : a * b ≠ 0) : b = c := by
  rcases a with _ | ⟨i, j, hij, hjm⟩; · exact (hne (zero_mul b)).elim
  rcases b with _ | ⟨k, l, hkl, hlm⟩; · exact (hne (mul_zero _)).elim
  rcases c with _ | ⟨p, q, hpq, hqm⟩; · exact (hne (heq.trans (mul_zero _))).elim
  rw [mul_interval_ite, mul_interval_ite] at heq
  rw [mul_interval_ite] at hne
  split_ifs at heq hne with hjk hjp
  · subst hjk hjp; exact interval_inj.mpr ⟨rfl, (interval_inj.mp heq).2⟩
  · exact (hne heq).elim

/-- Right `0`-cancellation in `IntervalSemiringFin m`. -/
theorem mul_right_cancel_of_ne_zero {m : ℕ} {a b c : IntervalSemiringFin m}
    (heq : a * b = c * b) (hne : a * b ≠ 0) : a = c := by
  rcases b with _ | ⟨k, l, hkl, hlm⟩; · exact (hne (mul_zero a)).elim
  rcases a with _ | ⟨i, j, hij, hjm⟩; · exact (hne (zero_mul _)).elim
  rcases c with _ | ⟨p, q, hpq, hqm⟩; · exact (hne (heq.trans (zero_mul _))).elim
  rw [mul_interval_ite, mul_interval_ite] at heq
  rw [mul_interval_ite] at hne
  split_ifs at heq hne with hjk hqk
  · subst hjk hqk; exact interval_inj.mpr ⟨(interval_inj.mp heq).1, rfl⟩
  · exact (hne heq).elim

/-- Canonical `AddIdempSemiring` instance on `IntervalSemiringFin m`. -/
instance instAddIdempSemiring (m : ℕ) : AddIdempSemiring (IntervalSemiringFin m) :=
  AddIdempSemiring.ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

private lemma add_eq_ite {m : ℕ} (a b : IntervalSemiringFin m) :
    a + b = if a = b then a else 0 := rfl

/-- In `IntervalSemiringFin m`, the sum of distinct elements is `0`. -/
@[simp] theorem add_eq_of_ne {m : ℕ} {a b : IntervalSemiringFin m} (hab : a ≠ b) : a + b = 0 := by
  rw [add_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ (hab h).elim

/-- `0` is right additively absorbing in `IntervalSemiringFin m`. -/
@[simp] theorem add_zero {m : ℕ} (a : IntervalSemiringFin m) : a + 0 = 0 := by
  by_cases ha : a = 0
  · subst ha; exact AddIdempSemiring.add_self 0
  · exact add_eq_of_ne ha

/-- `0` is left additively absorbing in `IntervalSemiringFin m`. -/
@[simp] theorem zero_add {m : ℕ} (a : IntervalSemiringFin m) : 0 + a = 0 := by
  rw [add_comm, add_zero]

/-- `IntervalSemiringFin m` is nontrivial whenever `1 ≤ m`. -/
theorem nontrivial {m : ℕ} (hm : 1 ≤ m) : Nontrivial (IntervalSemiringFin m) :=
  ⟨⟨interval 0 1 Nat.zero_lt_one hm, 0, interval_ne_zero 0 1 _ _⟩⟩

/-- `Nontrivial` instance on `IntervalSemiringFin m` when `[NeZero m]`. -/
instance instNontrivial {m : ℕ} [NeZero m] : Nontrivial (IntervalSemiringFin m) :=
  nontrivial (Nat.succ_le_of_lt (NeZero.pos m))

/-- `IntervalSemiringFin m` is a flat semiring whenever `1 ≤ m`. -/
theorem isFlatSemiring {m : ℕ} (hm : 1 ≤ m) : IsFlatSemiring (IntervalSemiringFin m) := by
  have _ : Nontrivial (IntervalSemiringFin m) := nontrivial hm
  exact AddIdempSemiring.isFlatSemiring_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- `IsFlatSemiring` instance on `IntervalSemiringFin m` when `[NeZero m]`. -/
instance instIsFlatSemiring {m : ℕ} [NeZero m] : IsFlatSemiring (IntervalSemiringFin m) :=
  isFlatSemiring (Nat.succ_le_of_lt (NeZero.pos m))

/-- `flatZero (IntervalSemiringFin m)` coincides with `0` for `1 ≤ m`. -/
@[simp] theorem flatZero_eq {m : ℕ} (hm : 1 ≤ m) :
    @AddIdempSemiring.flatZero (IntervalSemiringFin m) _ (isFlatSemiring hm) = 0 := by
  have _ : Nontrivial (IntervalSemiringFin m) := nontrivial hm
  exact AddIdempSemiring.flatZero_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

private lemma min'_lt_max'_of_card_two {s : Finset ℕ} (hcard : s.card = 2)
    (hne : s.Nonempty) : s.min' hne < s.max' hne := by
  refine lt_of_le_of_ne (s.min'_le _ (s.max'_mem hne)) fun heq ↦ ?_
  have hsub : s ⊆ {s.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
    (le_antisymm ((s.le_max' x hx).trans heq.symm.le) (s.min'_le x hx))
  have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  omega

/-- Bijection between `IntervalSemiringFin m` and `Option ((Finset.range (m + 1)).powersetCard 2)`
sending `0` to `none` and `[i, j]` to `some {i, j}`. -/
def equivOptionPowersetCard (m : ℕ) :
    IntervalSemiringFin m ≃ Option ((Finset.range (m + 1)).powersetCard 2) where
  toFun
    | .zero => none
    | .interval i j hij hjm =>
        some ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_range.mpr (lt_trans hij (Nat.lt_succ_of_le hjm))
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjm),
          Finset.card_pair hij.ne⟩⟩
  invFun
    | none => .zero
    | some ⟨s, hs⟩ =>
        let hcard := (Finset.mem_powersetCard.mp hs).2
        let hne : s.Nonempty := Finset.card_pos.mp (by omega)
        .interval (s.min' hne) (s.max' hne) (min'_lt_max'_of_card_two hcard hne)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            ((Finset.mem_powersetCard.mp hs).1 (s.max'_mem hne))))
  left_inv := fun
    | .zero => rfl
    | .interval i j hij _ => interval_inj.mpr
        ⟨le_antisymm (Finset.min'_le _ i (Finset.mem_insert_self i {j})) <| by
          rcases Finset.mem_insert.mp (Finset.min'_mem ({i, j} : Finset ℕ) _) with h | h
          · exact h.symm.le
          · rw [Finset.mem_singleton.mp h]; exact hij.le,
         le_antisymm (by
          rcases Finset.mem_insert.mp (Finset.max'_mem ({i, j} : Finset ℕ) _) with h | h
          · rw [h]; exact hij.le
          · exact (Finset.mem_singleton.mp h).le)
          (Finset.le_max' _ j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))⟩
  right_inv := fun
    | none => rfl
    | some ⟨s, hs⟩ => by
        dsimp only; congr 1; apply Subtype.ext; dsimp only
        have hcard := (Finset.mem_powersetCard.mp hs).2
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [Finset.card_pair (min'_lt_max'_of_card_two hcard hne).ne, hcard])
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact s.min'_mem hne
        · rw [Finset.mem_singleton.mp hx]; exact s.max'_mem hne

/-- `equivOptionPowersetCard m` maps `0` to `none`. -/
@[simp] theorem equivOptionPowersetCard_zero (m : ℕ) :
    equivOptionPowersetCard m 0 = none := by rfl

/-- `Fintype` instance on `IntervalSemiringFin m`. -/
instance instFintype (m : ℕ) : Fintype (IntervalSemiringFin m) :=
  Fintype.ofEquiv _ (equivOptionPowersetCard m).symm

end IntervalSemiringFin

/-- Cardinality formula `|A_m| = 1 + (m + 1).choose 2`. -/
theorem card_intervalSemiringFin (m : ℕ) :
    Fintype.card (IntervalSemiringFin m) = 1 + (m + 1).choose 2 := by
  rw [Fintype.card_congr (IntervalSemiringFin.equivOptionPowersetCard m),
    Fintype.card_option, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_range, add_comm]

/-! ### 3. Linear Words and the Isomorphism `S(w) ≃ A_{|w|}` -/

/-- A nonempty word `w : FreeSemigroup α` is *linear* if no letter occurs in it more than once. -/
def IsLinearWord {α : Type*} (w : FreeSemigroup α) : Prop := w.toList.Nodup

/-- Defining equation for `IsLinearWord`. -/
theorem isLinearWord_def {α : Type*} (w : FreeSemigroup α) :
    IsLinearWord w = w.toList.Nodup := by rfl

/-- Characterization of `IsLinearWord w` as `w.toList.Nodup`. -/
@[simp, grind =] theorem isLinearWord_iff {α : Type*} {w : FreeSemigroup α} :
    IsLinearWord w ↔ w.toList.Nodup := by rfl

/-- Contiguous subwords of a linear word are linear. -/
theorem IsLinearWord.isLinearWord_of_isSubword {α : Type*} {u w : FreeSemigroup α}
    (hw : IsLinearWord w) (huw : u.IsSubword w) : IsLinearWord u :=
  isLinearWord_iff.mpr ((isLinearWord_iff.mp hw).sublist
    (FreeSemigroup.isSubword_iff u w |>.mp huw).sublist)

/-- Every element of `wordSubwords W` is linear when every word in `W` is linear. -/
theorem isLinearWord_of_mem_wordSubwords {α : Type*} {W : Set (FreeSemigroup α)}
    (hW : ∀ w ∈ W, IsLinearWord w) {u : FreeSemigroup α} (hu : u ∈ wordSubwords W) :
    IsLinearWord u :=
  let ⟨w, hw, huw⟩ := mem_wordSubwords_iff.mp hu
  (hW w hw).isLinearWord_of_isSubword huw

section LinearWordIso

private def wordSlice {α : Type*} (w : FreeSemigroup α) (i j : ℕ) : List α :=
  (w.toList.take j).drop i

private lemma wordSlice_length {α : Type*} {w : FreeSemigroup α} {i j : ℕ}
    (hjm : j ≤ w.length) : (wordSlice w i j).length = j - i := by
  simp [wordSlice, List.length_drop, List.length_take, hjm]

private lemma wordSlice_ne_nil {α : Type*} {w : FreeSemigroup α} {i j : ℕ}
    (hij : i < j) (hjm : j ≤ w.length) : wordSlice w i j ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, wordSlice_length hjm]; omega

private lemma wordSlice_decomp {α : Type*} {w : FreeSemigroup α} {i j : ℕ} (hij : i < j) :
    w.toList.take i ++ wordSlice w i j ++ w.toList.drop j = w.toList := by
  have hti : (w.toList.take j).take i = w.toList.take i := by
    rw [List.take_take, Nat.min_eq_left hij.le]
  rw [wordSlice, ← hti, List.take_append_drop, List.take_append_drop]

private lemma wordSlice_isSubword {α : Type*} {w : FreeSemigroup α} {i j : ℕ}
    (hij : i < j) (hjm : j ≤ w.length) :
    (FreeSemigroup.ofList (wordSlice w i j) (wordSlice_ne_nil hij hjm)).IsSubword w := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList]
  exact ⟨w.toList.take i, w.toList.drop j, wordSlice_decomp hij⟩

private lemma wordSlice_append_wordSlice {α : Type*} {w : FreeSemigroup α} {i j l : ℕ}
    (hij : i < j) (hjl : j < l) (hlm : l ≤ w.length) :
    wordSlice w i j ++ wordSlice w j l = wordSlice w i l := by
  have h1 : w.toList.take l = w.toList.take j ++ wordSlice w j l := by
    rw [wordSlice, ← (by rw [List.take_take, Nat.min_eq_left hjl.le] :
      (w.toList.take l).take j = w.toList.take j), List.take_append_drop]
  have h2 : i ≤ (w.toList.take j).length := by
    rw [List.length_take, FreeSemigroup.length_toList, Nat.min_eq_left (hjl.le.trans hlm)]
    exact hij.le
  change (w.toList.take j).drop i ++ wordSlice w j l = (w.toList.take l).drop i
  rw [h1, List.drop_append_of_le_length h2]

private lemma getElem_prefix_len {α : Type*} (s xs t l : List α) (a : α)
    (h : s ++ (a :: xs) ++ t = l) (hlt : s.length < l.length) : l[s.length]'hlt = a := by
  subst h; simp [List.append_assoc]

private lemma prefix_length_eq_of_nodup {α : Type*} {w : FreeSemigroup α} (hw : IsLinearWord w)
    {s₁ s₂ x t₁ t₂ : List α} (hx : x ≠ [])
    (h₁ : s₁ ++ x ++ t₁ = w.toList) (h₂ : s₂ ++ x ++ t₂ = w.toList) :
    s₁.length = s₂.length := by
  rcases x with _ | ⟨a, xs⟩; · exact (hx rfl).elim
  have hs₁ : s₁.length < w.toList.length := by
    have hlen := congrArg List.length h₁; simp only [List.length_append, List.length_cons] at hlen
    omega
  have hs₂ : s₂.length < w.toList.length := by
    have hlen := congrArg List.length h₂; simp only [List.length_append, List.length_cons] at hlen
    omega
  exact (List.Nodup.getElem_inj_iff (isLinearWord_iff.mp hw)).mp
    ((getElem_prefix_len s₁ xs t₁ w.toList a h₁ hs₁).trans
      (getElem_prefix_len s₂ xs t₂ w.toList a h₂ hs₂).symm)

private lemma exists_wordSlice_of_isSubword {α : Type*} {w u : FreeSemigroup α}
    (hu : u.IsSubword w) :
    ∃ i j : ℕ, i < j ∧ j ≤ w.length ∧ u.toList = wordSlice w i j := by
  obtain ⟨s, t, hst⟩ := (FreeSemigroup.isSubword_iff u w).mp hu
  have hlen := congrArg List.length hst
  simp only [List.length_append, FreeSemigroup.length_toList] at hlen
  have hupos : 0 < u.length := by
    rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr u.toList_ne_nil
  refine ⟨s.length, s.length + u.length, Nat.lt_add_of_pos_right hupos, by omega, ?_⟩
  have htake : w.toList.take (s.length + u.length) = s ++ u.toList := by
    rw [← hst, List.take_left' (by simp)]
  simp [wordSlice, htake, List.drop_left' rfl]

private lemma wordSlice_eq_inj {α : Type*} {w : FreeSemigroup α} (hw : IsLinearWord w)
    {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (hm₁ : j₁ ≤ w.length)
    (h₂ : i₂ < j₂) (hm₂ : j₂ ≤ w.length)
    (heq : wordSlice w i₁ j₁ = wordSlice w i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : (w.toList.take i₁).length = (w.toList.take i₂).length :=
    prefix_length_eq_of_nodup hw (wordSlice_ne_nil h₁ hm₁)
      (wordSlice_decomp h₁) (heq ▸ wordSlice_decomp h₂)
  simp only [List.length_take, FreeSemigroup.length_toList,
    Nat.min_eq_left (h₁.le.trans hm₁), Nat.min_eq_left (h₂.le.trans hm₂)] at hi
  have hlen := congrArg List.length heq
  rw [wordSlice_length hm₁, wordSlice_length hm₂] at hlen
  exact ⟨hi, by omega⟩

private noncomputable def intervalToLinearWordFun {α : Type u} (w : FreeSemigroup α) :
    IntervalSemiringFin w.length → FlatWordSemiring ({w} : Set (FreeSemigroup α))
  | .zero => 0
  | .interval i j hij hjm =>
      .word (FreeSemigroup.ofList (wordSlice w i j) (wordSlice_ne_nil hij hjm))
        (mem_wordSubwords_iff.mpr ⟨w, Set.mem_singleton w, wordSlice_isSubword hij hjm⟩)

private lemma intervalToLinearWordFun_bijective {α : Type u} {w : FreeSemigroup α}
    (hw : IsLinearWord w) : Function.Bijective (intervalToLinearWordFun w) := by
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · rcases a with _ | ⟨i₁, j₁, h₁, hm₁⟩ <;> rcases b with _ | ⟨i₂, j₂, h₂, hm₂⟩
    · rfl
    · exact absurd hab (FlatWordSemiring.word_ne_zero _ _).symm
    · exact absurd hab (FlatWordSemiring.word_ne_zero _ _)
    · have hlist := congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp hab)
      simp only [FreeSemigroup.toList_ofList] at hlist
      rcases wordSlice_eq_inj hw h₁ hm₁ h₂ hm₂ hlist with ⟨rfl, rfl⟩; rfl
  · rcases y with _ | ⟨u, hu⟩
    · exact ⟨.zero, rfl⟩
    · obtain ⟨w', hw', huw⟩ := mem_wordSubwords_iff.mp hu
      rw [Set.mem_singleton_iff] at hw'; subst w'
      obtain ⟨i, j, hij, hjm, heq⟩ := exists_wordSlice_of_isSubword huw
      exact ⟨.interval i j hij hjm,
        FlatWordSemiring.word_inj.mpr (FreeSemigroup.toList_injective (by simp [heq]))⟩

private lemma intervalToLinearWordFun_mul {α : Type u} {w : FreeSemigroup α}
    (hw : IsLinearWord w) (a b : IntervalSemiringFin w.length) :
    intervalToLinearWordFun w (a * b) =
      intervalToLinearWordFun w a * intervalToLinearWordFun w b := by
  rcases a with _ | ⟨i, j, hij, hjm⟩
  · change intervalToLinearWordFun w (0 * b) = 0 * intervalToLinearWordFun w b
    rw [zero_mul, zero_mul]; rfl
  rcases b with _ | ⟨k, l, hkl, hlm⟩
  · change intervalToLinearWordFun w (IntervalSemiringFin.interval i j hij hjm * 0) = _ * 0
    rw [mul_zero, mul_zero]; rfl
  by_cases hjk : j = k
  · subst hjk; rw [IntervalSemiringFin.mul_interval_of_eq hij hjm hkl hlm rfl]
    have hmul : FreeSemigroup.ofList (wordSlice w i j) (wordSlice_ne_nil hij hjm) *
        FreeSemigroup.ofList (wordSlice w j l) (wordSlice_ne_nil hkl hlm) =
        FreeSemigroup.ofList (wordSlice w i l) (wordSlice_ne_nil (hij.trans hkl) hlm) :=
      FreeSemigroup.toList_injective (by simp [wordSlice_append_wordSlice hij hkl hlm])
    have hmem : FreeSemigroup.ofList (wordSlice w i j) (wordSlice_ne_nil hij hjm) *
        FreeSemigroup.ofList (wordSlice w j l) (wordSlice_ne_nil hkl hlm) ∈
        wordSubwords ({w} : Set (FreeSemigroup α)) := by
      rw [hmul]; exact mem_wordSubwords_iff.mpr ⟨w, Set.mem_singleton w,
        wordSlice_isSubword (hij.trans hkl) hlm⟩
    dsimp only [intervalToLinearWordFun]
    rw [FlatWordSemiring.mul_word_word_of_mem _ _ hmem]
    exact FlatWordSemiring.word_inj.mpr hmul.symm
  · rw [IntervalSemiringFin.mul_interval_of_ne hij hjm hkl hlm hjk]
    have hnot : FreeSemigroup.ofList (wordSlice w i j) (wordSlice_ne_nil hij hjm) *
        FreeSemigroup.ofList (wordSlice w k l) (wordSlice_ne_nil hkl hlm) ∉
        wordSubwords ({w} : Set (FreeSemigroup α)) := by
      intro hmem; obtain ⟨w', hw', huw⟩ := mem_wordSubwords_iff.mp hmem
      rw [Set.mem_singleton_iff] at hw'; subst w'
      obtain ⟨s, t, hst⟩ := (FreeSemigroup.isSubword_iff _ _).mp huw
      simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList] at hst
      have hs_len := prefix_length_eq_of_nodup hw (wordSlice_ne_nil hij hjm)
        (s₁ := s) (by simpa [List.append_assoc] using hst) (wordSlice_decomp hij)
      have hsk_len := prefix_length_eq_of_nodup hw (wordSlice_ne_nil hkl hlm)
        (s₁ := s ++ wordSlice w i j) (by simpa [List.append_assoc] using hst)
        (wordSlice_decomp hkl)
      simp only [List.length_append, wordSlice_length hjm, List.length_take,
        FreeSemigroup.length_toList, Nat.min_eq_left (hij.le.trans hjm),
        Nat.min_eq_left (hkl.le.trans hlm)] at hs_len hsk_len
      omega
    dsimp only [intervalToLinearWordFun]
    rw [FlatWordSemiring.mul_word_word_of_notMem _ _ hnot]

/-- For a linear word `w`, the flat word semiring `S(w)` is `addIdempSemiring`-isomorphic to the
finite interval semiring `A_{|w|}`. -/
noncomputable def linearWordEquivInterval {α : Type u} {w : FreeSemigroup α}
    (hw : IsLinearWord w) :
    FlatWordSemiring ({w} : Set (FreeSemigroup α)) ≃[addIdempSemiring]
      IntervalSemiringFin w.length := by
  let e := Equiv.ofBijective (intervalToLinearWordFun w) (intervalToLinearWordFun_bijective hw)
  have he_add : ∀ a b : IntervalSemiringFin w.length, e (a + b) = e a + e b := by
    intro a b; by_cases hab : a = b
    · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
    · have hne : intervalToLinearWordFun w a ≠ intervalToLinearWordFun w b :=
        fun h ↦ hab ((intervalToLinearWordFun_bijective hw).1 h)
      change intervalToLinearWordFun w (a + b) =
        intervalToLinearWordFun w a + intervalToLinearWordFun w b
      rw [IntervalSemiringFin.add_eq_of_ne hab, FlatWordSemiring.add_eq_of_ne hne]; rfl
  exact (AddIdempSemiring.mkEquiv e he_add (intervalToLinearWordFun_mul hw)).symm

/-- `(linearWordEquivInterval hw).symm` sends `0` to `0`. -/
@[simp] theorem linearWordEquivInterval_symm_zero {α : Type u} {w : FreeSemigroup α}
    (hw : IsLinearWord w) :
    (linearWordEquivInterval hw).symm 0 = 0 := by rfl

/-- `linearWordEquivInterval` sends `0` to `0`. -/
@[simp] theorem linearWordEquivInterval_zero {α : Type u} {w : FreeSemigroup α}
    (hw : IsLinearWord w) :
    linearWordEquivInterval hw 0 = 0 := by
  have h := (linearWordEquivInterval hw).apply_symm_apply 0
  rwa [linearWordEquivInterval_symm_zero] at h

end LinearWordIso

/-! ### 4. Canonical Interval Embeddings, Projections, and `Id(A_∞) = ⋂_{m ≥ 1} Id(A_m)` -/

section IntervalMorphisms

private def intervalFinToInfFun (m : ℕ) : IntervalSemiringFin m → IntervalSemiringInf
  | .zero => 0 | .interval i j hij _ => IntervalSemiringInf.interval i j hij

private lemma intervalFinToInfFun_inj (m : ℕ) : Function.Injective (intervalFinToInfFun m) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private lemma intervalFinToInfFun_mul (m : ℕ) (a b : IntervalSemiringFin m) :
    intervalFinToInfFun m (a * b) = intervalFinToInfFun m a * intervalFinToInfFun m b := by
  rcases a with _ | ⟨i, j, hij, hjm⟩
  · change intervalFinToInfFun m (0 * b) = 0 * intervalFinToInfFun m b; rw [zero_mul, zero_mul]; rfl
  rcases b with _ | ⟨k, l, hkl, hlm⟩
  · change intervalFinToInfFun m (IntervalSemiringFin.interval i j hij hjm * 0) = _ * 0
    rw [mul_zero, mul_zero]; rfl
  by_cases hjk : j = k
  · rw [IntervalSemiringFin.mul_interval_of_eq hij hjm hkl hlm hjk]
    exact (IntervalSemiringInf.mul_interval_of_eq hij hkl hjk).symm
  · rw [IntervalSemiringFin.mul_interval_of_ne hij hjm hkl hlm hjk]
    exact (IntervalSemiringInf.mul_interval_of_ne hij hkl hjk).symm

/-- Canonical `addIdempSemiring`-embedding `A_m ↪ A_∞`. -/
def intervalFinToInfEmbedding (m : ℕ) :
    IntervalSemiringFin m ↪[addIdempSemiring] IntervalSemiringInf where
  toFun := intervalFinToInfFun m
  inj' := intervalFinToInfFun_inj m
  map_fun' {_} f xs :=
    (AddIdempSemiring.mkHom (intervalFinToInfFun m)
      (fun a b ↦ by
        by_cases hab : a = b
        · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
        · rw [IntervalSemiringFin.add_eq_of_ne hab,
            IntervalSemiringInf.add_eq_of_ne (fun h ↦ hab (intervalFinToInfFun_inj m h))]; rfl)
      (intervalFinToInfFun_mul m)).map_fun' f xs
  map_rel' r _ := Empty.elim r

/-- `intervalFinToInfEmbedding m` maps `0` to `0`. -/
@[simp] theorem intervalFinToInfEmbedding_zero (m : ℕ) :
    intervalFinToInfEmbedding m 0 = 0 := by rfl

/-- `intervalFinToInfEmbedding m` maps `interval i j hij hjm` to `interval i j hij`. -/
@[simp] theorem intervalFinToInfEmbedding_interval (m i j : ℕ) (hij : i < j) (hjm : j ≤ m) :
    intervalFinToInfEmbedding m (IntervalSemiringFin.interval i j hij hjm) =
      IntervalSemiringInf.interval i j hij := by rfl

private def intervalFinEmbFun {k m : ℕ} (hkm : k ≤ m) :
    IntervalSemiringFin k → IntervalSemiringFin m
  | .zero => 0 | .interval i j hij hjk => IntervalSemiringFin.interval i j hij (hjk.trans hkm)

private lemma intervalFinEmbFun_inj {k m : ℕ} (hkm : k ≤ m) :
    Function.Injective (intervalFinEmbFun hkm) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private lemma intervalFinEmbFun_mul {k m : ℕ} (hkm : k ≤ m) (a b : IntervalSemiringFin k) :
    intervalFinEmbFun hkm (a * b) = intervalFinEmbFun hkm a * intervalFinEmbFun hkm b := by
  rcases a with _ | ⟨i, j, hij, hjk⟩
  · change intervalFinEmbFun hkm (0 * b) = 0 * intervalFinEmbFun hkm b
    rw [zero_mul, zero_mul]; rfl
  rcases b with _ | ⟨p, q, hpq, hqk⟩
  · change intervalFinEmbFun hkm (IntervalSemiringFin.interval i j hij hjk * 0) = _ * 0
    rw [mul_zero, mul_zero]; rfl
  by_cases hjp : j = p
  · rw [IntervalSemiringFin.mul_interval_of_eq hij hjk hpq hqk hjp]
    exact (IntervalSemiringFin.mul_interval_of_eq hij (hjk.trans hkm) hpq (hqk.trans hkm) hjp).symm
  · rw [IntervalSemiringFin.mul_interval_of_ne hij hjk hpq hqk hjp]
    exact (IntervalSemiringFin.mul_interval_of_ne hij (hjk.trans hkm) hpq (hqk.trans hkm) hjp).symm

/-- Canonical `addIdempSemiring`-embedding `A_k ↪ A_m` for `k ≤ m`. -/
def intervalFinEmbedding {k m : ℕ} (hkm : k ≤ m) :
    IntervalSemiringFin k ↪[addIdempSemiring] IntervalSemiringFin m where
  toFun := intervalFinEmbFun hkm
  inj' := intervalFinEmbFun_inj hkm
  map_fun' {_} f xs :=
    (AddIdempSemiring.mkHom (intervalFinEmbFun hkm)
      (fun a b ↦ by
        by_cases hab : a = b
        · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
        · rw [IntervalSemiringFin.add_eq_of_ne hab,
            IntervalSemiringFin.add_eq_of_ne (fun h ↦ hab (intervalFinEmbFun_inj hkm h))]; rfl)
      (intervalFinEmbFun_mul hkm)).map_fun' f xs
  map_rel' r _ := Empty.elim r

/-- `intervalFinEmbedding hkm` maps `0` to `0`. -/
@[simp] theorem intervalFinEmbedding_zero {k m : ℕ} (hkm : k ≤ m) :
    intervalFinEmbedding hkm 0 = 0 := by rfl

/-- `intervalFinEmbedding hkm` maps `interval i j hij hjk` to
`interval i j hij (hjk.trans hkm)`. -/
@[simp] theorem intervalFinEmbedding_interval {k m : ℕ} (hkm : k ≤ m) (i j : ℕ) (hij : i < j)
    (hjk : j ≤ k) :
    intervalFinEmbedding hkm (IntervalSemiringFin.interval i j hij hjk) =
      IntervalSemiringFin.interval i j hij (hjk.trans hkm) := by rfl

private def intervalFinProjFun (k : ℕ) {m : ℕ} :
    IntervalSemiringFin m → IntervalSemiringFin k
  | .zero => 0
  | .interval i j hij _ => if hjk : j ≤ k then IntervalSemiringFin.interval i j hij hjk else 0

private lemma intervalFinProjFun_add (k : ℕ) {m : ℕ} (a b : IntervalSemiringFin m) :
    intervalFinProjFun k (a + b) = intervalFinProjFun k a + intervalFinProjFun k b := by
  by_cases hab : a = b
  · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
  · rw [IntervalSemiringFin.add_eq_of_ne hab]
    change (0 : IntervalSemiringFin k) = intervalFinProjFun k a + intervalFinProjFun k b
    by_cases hfeq : intervalFinProjFun k a = intervalFinProjFun k b
    · have ha0 : intervalFinProjFun k a = 0 := by
        rcases a with _ | ⟨i, j, hij, hjm⟩; · rfl
        dsimp only [intervalFinProjFun] at hfeq ⊢; split_ifs at hfeq ⊢ with hjk
        · rcases b with _ | ⟨p, q, hpq, hqm⟩
          · exact absurd hfeq (IntervalSemiringFin.interval_ne_zero i j hij hjk)
          · dsimp only [intervalFinProjFun] at hfeq; split_ifs at hfeq with hqk
            rcases IntervalSemiringFin.interval_inj.mp hfeq with ⟨rfl, rfl⟩; exact (hab rfl).elim
        · rfl
      rw [← hfeq, ha0, AddIdempSemiring.add_self]
    · exact (IntervalSemiringFin.add_eq_of_ne hfeq).symm

private lemma intervalFinProjFun_mul (k : ℕ) {m : ℕ} (a b : IntervalSemiringFin m) :
    intervalFinProjFun k (a * b) = intervalFinProjFun k a * intervalFinProjFun k b := by
  rcases a with _ | ⟨i, j, hij, hjm⟩
  · change intervalFinProjFun k (0 * b) = 0 * intervalFinProjFun k b; rw [zero_mul, zero_mul]; rfl
  rcases b with _ | ⟨p, q, hpq, hqm⟩
  · change intervalFinProjFun k (IntervalSemiringFin.interval i j hij hjm * 0) = _ * 0
    rw [mul_zero, mul_zero]; rfl
  by_cases hjp : j = p
  · subst hjp; rw [IntervalSemiringFin.mul_interval_of_eq hij hjm hpq hqm rfl]
    dsimp only [intervalFinProjFun]; by_cases hqk : q ≤ k
    · simp [hpq.le.trans hqk, hqk]
    · simp [hqk]
  · rw [IntervalSemiringFin.mul_interval_of_ne hij hjm hpq hqm hjp]
    dsimp only [intervalFinProjFun]
    by_cases hjk : j ≤ k <;> by_cases hqk : q ≤ k <;> simp [hjk, hqk, hjp]

/-- Canonical `addIdempSemiring`-projection `A_m → A_k` (`k ≤ m`), retaining intervals in
`[0, k]` and sending all other elements to `0`. -/
def intervalFinProj {k m : ℕ} (_hkm : k ≤ m) :
    IntervalSemiringFin m →[addIdempSemiring] IntervalSemiringFin k :=
  AddIdempSemiring.mkHom (intervalFinProjFun k)
    (intervalFinProjFun_add k) (intervalFinProjFun_mul k)

/-- `intervalFinProj hkm` maps `0` to `0`. -/
@[simp] theorem intervalFinProj_zero {k m : ℕ} (hkm : k ≤ m) :
    intervalFinProj hkm 0 = 0 := by rfl

/-- `intervalFinProj hkm` retains `interval i j` when `j ≤ k`. -/
@[simp] theorem intervalFinProj_interval_of_le {k m : ℕ} (hkm : k ≤ m) {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (hjk : j ≤ k) :
    intervalFinProj hkm (IntervalSemiringFin.interval i j hij hjm) =
      IntervalSemiringFin.interval i j hij hjk := by
  change (if h : j ≤ k then IntervalSemiringFin.interval i j hij h else 0) = _; simp [hjk]

/-- `intervalFinProj hkm` sends `interval i j` to `0` when `k < j`. -/
@[simp] theorem intervalFinProj_interval_of_gt {k m : ℕ} (hkm : k ≤ m) {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) (hkj : k < j) :
    intervalFinProj hkm (IntervalSemiringFin.interval i j hij hjm) = 0 := by
  change (if h : j ≤ k then IntervalSemiringFin.interval i j hij h else 0) = 0
  simp [Nat.not_le.mpr hkj]

/-- `intervalFinProj hkm ∘ intervalFinEmbedding hkm = id`. -/
@[simp] theorem intervalFinProj_embedding {k m : ℕ} (hkm : k ≤ m) (x : IntervalSemiringFin k) :
    intervalFinProj hkm (intervalFinEmbedding hkm x) = x := by
  rcases x with _ | ⟨i, j, hij, hjk⟩; · rfl
  simp [hjk]

/-- `intervalFinProj hkm : A_m → A_k` is surjective. -/
theorem intervalFinProj_surjective {k m : ℕ} (hkm : k ≤ m) :
    Function.Surjective (intervalFinProj hkm) :=
  fun y ↦ ⟨intervalFinEmbedding hkm y, intervalFinProj_embedding hkm y⟩

private def infRightBound : IntervalSemiringInf → ℕ | .zero => 0 | .interval _ j _ => j

private lemma mem_range_intervalFinToInf_of_rightBound_le {m : ℕ} {x : IntervalSemiringInf}
    (hx : infRightBound x ≤ m) : x ∈ Set.range (intervalFinToInfEmbedding m) := by
  rcases x with _ | ⟨i, j, hij⟩; · exact ⟨0, intervalFinToInfEmbedding_zero m⟩
  dsimp only [infRightBound] at hx; exact ⟨IntervalSemiringFin.interval i j hij hx, by simp⟩

/-- Every finite subset of `IntervalSemiringInf` is contained in the image of `A_m` for some
`m ≥ 1`. -/
theorem exists_intervalFinToInfEmbedding_range_finset (s : Finset IntervalSemiringInf) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ s, x ∈ Set.range (intervalFinToInfEmbedding m) :=
  ⟨max 1 (s.sup infRightBound), le_max_left _ _, fun _ hx ↦
    mem_range_intervalFinToInf_of_rightBound_le ((Finset.le_sup hx).trans (le_max_right _ _))⟩

/-- Every finite tuple `v : Fin n → IntervalSemiringInf` factors through
`intervalFinToInfEmbedding m` for some `m ≥ 1`. -/
theorem exists_intervalFinToInfEmbedding_comp_fin {n : ℕ} (v : Fin n → IntervalSemiringInf) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (v' : Fin n → IntervalSemiringFin m),
      (intervalFinToInfEmbedding m : IntervalSemiringFin m → IntervalSemiringInf) ∘ v' = v := by
  classical
  obtain ⟨m, hm, hrange⟩ := exists_intervalFinToInfEmbedding_range_finset (Finset.univ.image v)
  choose v' hv' using fun i : Fin n ↦
    hrange (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  exact ⟨m, hm, v', funext hv'⟩

/-- Equational theory of `A_∞` in signature `(+, *)` equals `⋂_{m ≥ 1} Id(A_m)`. -/
theorem finEqTheory_intervalInf_eq_iInter :
    finEqTheory addIdempSemiring IntervalSemiringInf =
      ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), finEqTheory addIdempSemiring (IntervalSemiringFin m) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun m ↦ Set.subset_iInter fun _ ↦
      finEqTheory_subset_of_embedding (intervalFinToInfEmbedding m)) ?_
  intro ⟨n, t₁, t₂⟩ he; rw [mem_finEqTheory_iff, satisfiesEquation_iff]; intro v
  obtain ⟨m, hm, v', rfl⟩ := exists_intervalFinToInfEmbedding_comp_fin v
  have hsat := mem_finEqTheory_iff.mp ((Set.mem_iInter.mp (Set.mem_iInter.mp he m)) hm)
  simp only [HomClass.realize_term]
  exact congrArg (intervalFinToInfEmbedding m) (satisfiesEquation_iff.mp hsat v')

end IntervalMorphisms

/-! ### 5. Nilpotency Properties of `A_∞` and `A_m` -/

section Nilpotency

private lemma listProd_cons {S : Type*} [Mul S] (a : S) (l : List S) (hl : l ≠ []) :
    AddIdempSemiring.listProd (a :: l) (List.cons_ne_nil a l) =
      a * AddIdempSemiring.listProd l hl := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl

private def unitChainInf (start : ℕ) : ℕ → List IntervalSemiringInf
  | 0 => [IntervalSemiringInf.interval start (start + 1) (Nat.lt_succ_self start)]
  | n + 1 => IntervalSemiringInf.interval start (start + 1) (Nat.lt_succ_self start) ::
      unitChainInf (start + 1) n

private lemma unitChainInf_ne_nil (start n : ℕ) : unitChainInf start n ≠ [] := by
  cases n <;> simp [unitChainInf]

private lemma unitChainInf_length (start n : ℕ) : (unitChainInf start n).length = n + 1 := by
  induction n generalizing start with | zero => rfl | succ n ih => simp [unitChainInf, ih]

private lemma listProd_unitChainInf (start n : ℕ) :
    AddIdempSemiring.listProd (unitChainInf start n) (unitChainInf_ne_nil start n) =
      IntervalSemiringInf.interval start (start + n + 1) (by omega) := by
  induction n generalizing start with
  | zero => simp only [unitChainInf, AddIdempSemiring.listProd_singleton]
  | succ n ih =>
    simp only [unitChainInf]; rw [listProd_cons _ _ (unitChainInf_ne_nil (start + 1) n),
      ih (start + 1), IntervalSemiringInf.mul_interval_same]
    exact IntervalSemiringInf.interval_inj.mpr ⟨rfl, by omega⟩

/-- The infinite interval flat semiring `A_∞` is not nilpotent: for every `k ≥ 1`, the `k`-fold
product `[0, 1] * [1, 2] * ⋯ * [k - 1, k]` evaluates to `[0, k] ≠ 0`. -/
theorem not_isNilpotent_intervalSemiringInf :
    ¬ AddIdempSemiring.IsNilpotent IntervalSemiringInf := by
  rw [AddIdempSemiring.isNilpotent_def]; rintro ⟨k, hk⟩
  rw [AddIdempSemiring.isNilpotentOf_def] at hk; rcases hk with ⟨hk1, hprod⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := hprod (unitChainInf 0 n) (unitChainInf_ne_nil 0 n) (unitChainInf_length 0 n)
  rw [listProd_unitChainInf, IntervalSemiringInf.flatZero_eq] at h
  exact IntervalSemiringInf.interval_ne_zero 0 (0 + n + 1) _ h

private def unitChainFin (m : ℕ) :
    ∀ (start n : ℕ), start + n + 1 ≤ m → List (IntervalSemiringFin m)
  | start, 0, _ =>
      [IntervalSemiringFin.interval start (start + 1) (Nat.lt_succ_self start) (by omega)]
  | start, n + 1, _ =>
      IntervalSemiringFin.interval start (start + 1) (Nat.lt_succ_self start) (by omega) ::
        unitChainFin m (start + 1) n (by omega)

private lemma unitChainFin_ne_nil (m start n : ℕ) (h : start + n + 1 ≤ m) :
    unitChainFin m start n h ≠ [] := by cases n <;> simp [unitChainFin]

private lemma unitChainFin_length (m start n : ℕ) (h : start + n + 1 ≤ m) :
    (unitChainFin m start n h).length = n + 1 := by
  induction n generalizing start with | zero => rfl | succ n ih => simp [unitChainFin, ih]

private lemma listProd_unitChainFin (m start n : ℕ) (h : start + n + 1 ≤ m) :
    AddIdempSemiring.listProd (unitChainFin m start n h) (unitChainFin_ne_nil m start n h) =
      IntervalSemiringFin.interval start (start + n + 1) (by omega) h := by
  induction n generalizing start with
  | zero => simp only [unitChainFin, AddIdempSemiring.listProd_singleton]
  | succ n ih =>
    simp only [unitChainFin]
    rw [listProd_cons _ _ (unitChainFin_ne_nil m (start + 1) n (by omega)),
      ih (start + 1) (by omega), IntervalSemiringFin.mul_interval_same]
    exact IntervalSemiringFin.interval_inj.mpr ⟨rfl, by omega⟩

/-- For every `m ≥ 1`, `IntervalSemiringFin m` is not `m`-nilpotent: the `m`-fold product
`[0, 1] * [1, 2] * ⋯ * [m - 1, m]` evaluates to `[0, m] ≠ 0`, so `A_m` has exact nilpotency
index `m + 1`. -/
theorem not_isNilpotentOf_intervalSemiringFin_self {m : ℕ} (hm : 1 ≤ m) :
    ¬ @AddIdempSemiring.IsNilpotentOf (IntervalSemiringFin m) _
      (IntervalSemiringFin.isFlatSemiring hm) m := by
  rw [AddIdempSemiring.isNilpotentOf_def]; rintro ⟨_, hprod⟩
  have hbound : 0 + (m - 1) + 1 ≤ m := by omega
  have hlen : (unitChainFin m 0 (m - 1) hbound).length = m := by rw [unitChainFin_length]; omega
  have h := hprod (unitChainFin m 0 (m - 1) hbound) (unitChainFin_ne_nil m 0 (m - 1) hbound) hlen
  rw [listProd_unitChainFin, IntervalSemiringFin.flatZero_eq hm] at h
  exact IntervalSemiringFin.interval_ne_zero 0 (0 + (m - 1) + 1) _ _ h

private lemma listProd_interval_width_ge {m : ℕ} :
    ∀ (l : List (IntervalSemiringFin m)) (hl : l ≠ []) {i j : ℕ} {hij : i < j} {hjm : j ≤ m},
      AddIdempSemiring.listProd l hl = IntervalSemiringFin.interval i j hij hjm →
        i + l.length ≤ j
  | [], hl, _, _, _, _, _ => (hl rfl).elim
  | [x], _, _, _, _, _, hprod => by
    rw [AddIdempSemiring.listProd_singleton] at hprod; subst hprod; simp; omega
  | a :: b :: t, _, i, j, hij, hjm, hprod => by
    rw [AddIdempSemiring.listProd_cons_cons] at hprod
    rcases a with _ | ⟨i₁, j₁, hij₁, hjm₁⟩
    · rw [IntervalSemiringFin.zero_eq, zero_mul] at hprod
      exact absurd hprod (IntervalSemiringFin.zero_ne_interval i j hij hjm)
    cases hr : AddIdempSemiring.listProd (b :: t) (List.cons_ne_nil b t) with
    | zero =>
      rw [hr, IntervalSemiringFin.zero_eq, mul_zero] at hprod
      exact absurd hprod (IntervalSemiringFin.zero_ne_interval i j hij hjm)
    | interval k₂ l₂ hkl₂ hlm₂ =>
      have ih := listProd_interval_width_ge (b :: t) (List.cons_ne_nil b t) hr; rw [hr] at hprod
      by_cases hjk : j₁ = k₂
      · rw [IntervalSemiringFin.mul_interval_of_eq hij₁ hjm₁ hkl₂ hlm₂ hjk] at hprod
        rcases IntervalSemiringFin.interval_inj.mp hprod with ⟨rfl, rfl⟩
        simp only [List.length_cons] at ih ⊢; omega
      · rw [IntervalSemiringFin.mul_interval_of_ne hij₁ hjm₁ hkl₂ hlm₂ hjk] at hprod
        exact absurd hprod (IntervalSemiringFin.zero_ne_interval i j hij hjm)

/-- For every `m ≥ 1`, `IntervalSemiringFin m` is `(m + 1)`-nilpotent: every product of `m + 1`
elements in `A_m` equals `0`. -/
theorem isNilpotentOf_intervalSemiringFin {m : ℕ} (hm : 1 ≤ m) :
    @AddIdempSemiring.IsNilpotentOf (IntervalSemiringFin m) _
      (IntervalSemiringFin.isFlatSemiring hm) (m + 1) := by
  rw [AddIdempSemiring.isNilpotentOf_def]
  refine ⟨by omega, fun l hl hlen ↦ ?_⟩
  rw [IntervalSemiringFin.flatZero_eq hm]
  cases hp : AddIdempSemiring.listProd l hl with
  | zero => rfl
  | interval i j hij hjm => have := listProd_interval_width_ge l hl hp; omega

/-- For every `m ≥ 1`, `IntervalSemiringFin m` is nilpotent. -/
theorem isNilpotent_intervalSemiringFin {m : ℕ} (hm : 1 ≤ m) :
    @AddIdempSemiring.IsNilpotent (IntervalSemiringFin m) _
      (IntervalSemiringFin.isFlatSemiring hm) := by
  rw [AddIdempSemiring.isNilpotent_def]; exact ⟨m + 1, isNilpotentOf_intervalSemiringFin hm⟩

end Nilpotency

/-! ### 6. Non-Vacuity Witness on `A_4 ≃ S(abcd)` -/

section NonVacuityWitness

private def linearAbcdWord : FreeSemigroup (Fin 4) :=
  FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2 * FreeSemigroup.of 3

private theorem intervalFin4_nonvacuity_witness :
    Fintype.card (IntervalSemiringFin 4) = 11 ∧
    IsFlatSemiring (IntervalSemiringFin 4) ∧ Nontrivial (IntervalSemiringFin 4) ∧
    (∃ a b : IntervalSemiringFin 4, a * b ≠ b * a) ∧
    IsLinearWord linearAbcdWord ∧ linearAbcdWord.length = 4 ∧
    Nonempty (FlatWordSemiring ({linearAbcdWord} : Set (FreeSemigroup (Fin 4))) ≃[addIdempSemiring]
      IntervalSemiringFin 4) ∧
    @AddIdempSemiring.IsNilpotentOf (IntervalSemiringFin 4) _
      (IntervalSemiringFin.isFlatSemiring (by decide)) 5 ∧
    ¬ @AddIdempSemiring.IsNilpotentOf (IntervalSemiringFin 4) _
      (IntervalSemiringFin.isFlatSemiring (by decide)) 4 := by
  have hlin : IsLinearWord linearAbcdWord := by
    rw [isLinearWord_iff]; change [0, 1, 2, 3].Nodup; decide
  have hlen : linearAbcdWord.length = 4 := rfl
  let e01 : IntervalSemiringFin 4 := IntervalSemiringFin.interval 0 1 (by decide) (by decide)
  let e12 : IntervalSemiringFin 4 := IntervalSemiringFin.interval 1 2 (by decide) (by decide)
  have hnc : e01 * e12 ≠ e12 * e01 := by
    rw [IntervalSemiringFin.mul_interval_of_eq (by decide) (by decide) (by decide) (by decide) rfl,
      IntervalSemiringFin.mul_interval_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    exact IntervalSemiringFin.interval_ne_zero 0 2 (by decide) (by decide)
  have hequiv := hlen.rec
    (motive := fun k _ ↦ Nonempty
      (FlatWordSemiring ({linearAbcdWord} : Set (FreeSemigroup (Fin 4))) ≃[addIdempSemiring]
        IntervalSemiringFin k)) ⟨linearWordEquivInterval hlin⟩
  exact ⟨by rw [card_intervalSemiringFin]; decide, IntervalSemiringFin.isFlatSemiring (by decide),
    IntervalSemiringFin.nontrivial (by decide), ⟨e01, e12, hnc⟩, hlin, hlen, hequiv,
    isNilpotentOf_intervalSemiringFin (by decide),
    not_isNilpotentOf_intervalSemiringFin_self (by decide)⟩

end NonVacuityWitness

end Papers.arxiv_2609_14349
