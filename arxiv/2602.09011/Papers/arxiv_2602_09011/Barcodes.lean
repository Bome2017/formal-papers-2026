module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Multiset.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Barcodes, Betti Curves, and Fibers of the Dimension Map

This module formalizes the foundational objects of Section 1.2 of
*Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`):
Betti curves $\mathbf{Betti}(n)$, half-open discrete intervals $[i, j)$ in $[n]$,
barcodes $\mathbf{Barc}(n)$ as multisets of intervals, the Betti curve map
$\varphi : \mathbf{Barc}(n) \to \mathbf{Betti}(n)$, its surjectivity via unit bars,
and the finiteness of each fiber $\mathbf{Barc}(\beta) = \varphi^{-1}(\beta)$.

## Main declarations

* `Papers.arxiv_2602_09011.BettiCurve`: functions `Fin n → ℕ` ($\mathbf{Betti}(n)$).
* `Papers.arxiv_2602_09011.Interval`: ordered pairs `a < b` in `Fin (n + 1)` representing
  discrete intervals $[a, b) \subseteq \mathrm{Fin}\, n$.
* `Papers.arxiv_2602_09011.Barcode`: multisets of intervals (`Multiset (Interval n)`).
* `Papers.arxiv_2602_09011.bettiCurve`: the map $\varphi : \mathbf{Barc}(n) \to \mathbf{Betti}(n)$
  counting bars containing each index.
* `Papers.arxiv_2602_09011.unitBarcode` and `Papers.arxiv_2602_09011.bettiCurve_surjective`:
  explicit right inverse proving $\varphi$ is surjective.
* `Papers.arxiv_2602_09011.BarcFiber`: the fiber $\mathbf{Barc}(\beta) = \varphi^{-1}(\beta)$
  together with `Nonempty` and `Fintype` instances, and `barcFiberEquivIndicatorSum`.

## Source correspondence

`arxiv-version-v1.tex`:
Definition 1.1 (`BettiCurve`), Definition 1.2 (`Interval`, `Barcode`, `bettiCurve`, `BarcFiber`),
surjectivity of $\varphi$, and equivalence with interval-indicator decompositions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09011

open Multiset

/-- A Betti curve of length `n` is a function `Fin n → ℕ`, recording nonnegative integer
dimensions at each index of `[n]`. -/
abbrev BettiCurve (n : ℕ) : Type := Fin n → ℕ

/-- A nonempty discrete half-open interval `[a, b)` inside `Fin n`, represented by an ordered
pair `(a, b)` in `Fin (n + 1) × Fin (n + 1)` with `a < b`. -/
abbrev Interval (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

namespace Interval

/-- Construct an interval `[a, b)` from endpoints `a < b` in `Fin (n + 1)`. -/
@[expose] def mk' {n : ℕ} (a b : Fin (n + 1)) (hab : a < b) : Interval n :=
  ⟨(a, b), hab⟩

/-- The birth endpoint `a` of an interval `[a, b)`. -/
@[expose] def birth {n : ℕ} (I : Interval n) : Fin (n + 1) := I.1.1

/-- The death endpoint `b` of an interval `[a, b)`. -/
@[expose] def death {n : ℕ} (I : Interval n) : Fin (n + 1) := I.1.2

theorem mk'_def {n : ℕ} (a b : Fin (n + 1)) (hab : a < b) :
    mk' a b hab = ⟨(a, b), hab⟩ := rfl

theorem birth_def {n : ℕ} (I : Interval n) : I.birth = I.1.1 := rfl

theorem death_def {n : ℕ} (I : Interval n) : I.death = I.1.2 := rfl

@[simp]
theorem mk'_birth {n : ℕ} (a b : Fin (n + 1)) (hab : a < b) :
    (mk' a b hab).birth = a := rfl

@[simp]
theorem mk'_death {n : ℕ} (a b : Fin (n + 1)) (hab : a < b) :
    (mk' a b hab).death = b := rfl

/-- Strict ordering `I.birth < I.death` of the endpoints of an interval. -/
theorem birth_lt_death {n : ℕ} (I : Interval n) : I.birth < I.death := I.2

@[simp]
theorem mk'_birth_death {n : ℕ} (I : Interval n) :
    mk' I.birth I.death I.birth_lt_death = I := by
  ext <;> rfl

/-- Membership predicate `k ∈ [I.birth, I.death)` for an index `k : Fin n`. -/
@[expose] def contains {n : ℕ} (I : Interval n) (k : Fin n) : Prop :=
  I.birth ≤ k.castSucc ∧ k.castSucc < I.death

theorem contains_def {n : ℕ} (I : Interval n) (k : Fin n) :
    I.contains k ↔ I.birth ≤ k.castSucc ∧ k.castSucc < I.death := Iff.rfl

@[simp]
theorem mk'_contains_iff {n : ℕ} (a b : Fin (n + 1)) (hab : a < b) (k : Fin n) :
    (mk' a b hab).contains k ↔ a ≤ k.castSucc ∧ k.castSucc < b := Iff.rfl

instance instDecidableContains {n : ℕ} (I : Interval n) : DecidablePred I.contains :=
  fun k ↦ inferInstanceAs (Decidable (I.birth ≤ k.castSucc ∧ k.castSucc < I.death))

/-- Every interval `[a, b)` contains its birth index `⟨a, _⟩ : Fin n`. -/
@[expose] def birthFin {n : ℕ} (I : Interval n) : Fin n :=
  ⟨I.birth.val, by
    have h1 : I.birth.val < I.death.val := I.birth_lt_death
    have h2 : I.death.val ≤ n := Nat.lt_succ_iff.mp I.death.isLt
    omega⟩

@[simp]
theorem val_birthFin {n : ℕ} (I : Interval n) : I.birthFin.val = I.birth.val := rfl

@[simp]
theorem castSucc_birthFin {n : ℕ} (I : Interval n) : I.birthFin.castSucc = I.birth := by
  ext
  rfl

theorem contains_birthFin {n : ℕ} (I : Interval n) : I.contains I.birthFin :=
  ⟨le_rfl, I.birth_lt_death⟩

/-- Two intervals in `Interval n` are equal if and only if they contain the same indices. -/
theorem ext_contains {n : ℕ} {I J : Interval n} (h : ∀ k : Fin n, I.contains k ↔ J.contains k) :
    I = J := by
  have hb1 : J.birth ≤ I.birth := by
    simpa [castSucc_birthFin] using ((h I.birthFin).mp I.contains_birthFin).1
  have hb2 : I.birth ≤ J.birth := by
    simpa [castSucc_birthFin] using ((h J.birthFin).mpr J.contains_birthFin).1
  have hd1 : I.death ≤ J.death := by
    let k : Fin n := ⟨I.death.val - 1, by
      have := I.birth_lt_death
      have := I.death.isLt
      omega⟩
    have hkI : I.contains k := by
      simp only [contains_def, Fin.le_def, Fin.lt_def, Fin.val_castSucc, k]
      have := I.birth_lt_death
      omega
    have hkJ := (h k).mp hkI
    simp only [contains_def, Fin.le_def, Fin.lt_def, Fin.val_castSucc, k] at hkJ ⊢
    omega
  have hd2 : J.death ≤ I.death := by
    let k : Fin n := ⟨J.death.val - 1, by
      have := J.birth_lt_death
      have := J.death.isLt
      omega⟩
    have hkJ : J.contains k := by
      simp only [contains_def, Fin.le_def, Fin.lt_def, Fin.val_castSucc, k]
      have := J.birth_lt_death
      omega
    have hkI := (h k).mpr hkJ
    simp only [contains_def, Fin.le_def, Fin.lt_def, Fin.val_castSucc, k] at hkI ⊢
    omega
  exact Subtype.ext (Prod.ext (le_antisymm hb2 hb1) (le_antisymm hd1 hd2))

/-- The unit-length interval `[k, k + 1)` supported at `{k}`. -/
@[expose] def unit {n : ℕ} (k : Fin n) : Interval n :=
  mk' k.castSucc k.succ Fin.castSucc_lt_succ

@[simp]
theorem unit_birth {n : ℕ} (k : Fin n) : (unit k).birth = k.castSucc := rfl

@[simp]
theorem unit_death {n : ℕ} (k : Fin n) : (unit k).death = k.succ := rfl

@[simp]
theorem unit_contains_iff {n : ℕ} (k j : Fin n) : (unit k).contains j ↔ j = k := by
  simp only [unit, mk'_contains_iff, Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    Fin.ext_iff]
  omega

end Interval

/-- A barcode of length `n` is a finite multiset of discrete intervals in `[n]`. -/
abbrev Barcode (n : ℕ) : Type := Multiset (Interval n)

/-- The Betti curve `φ(B)` associated to a barcode `B`, assigning to each `k : Fin n`
the number of bars in `B` (counted with multiplicity) containing `k`. -/
@[expose] def bettiCurve {n : ℕ} (B : Barcode n) : BettiCurve n :=
  fun k ↦ (B.filter (fun I ↦ I.contains k)).card

theorem bettiCurve_def {n : ℕ} (B : Barcode n) :
    bettiCurve B = fun k ↦ (B.filter (fun I ↦ I.contains k)).card := rfl

@[simp]
theorem bettiCurve_apply {n : ℕ} (B : Barcode n) (k : Fin n) :
    bettiCurve B k = (B.filter (fun I ↦ I.contains k)).card := rfl

@[simp]
theorem bettiCurve_zero (n : ℕ) : bettiCurve (0 : Barcode n) = 0 := by
  ext k
  simp

theorem bettiCurve_singleton {n : ℕ} (I : Interval n) (k : Fin n) :
    bettiCurve ({I} : Barcode n) k = if I.contains k then 1 else 0 := by
  by_cases h : I.contains k <;> simp [Multiset.filter_singleton, h]

theorem bettiCurve_cons {n : ℕ} (I : Interval n) (B : Barcode n) (k : Fin n) :
    bettiCurve (I ::ₘ B) k = (if I.contains k then 1 else 0) + bettiCurve B k := by
  by_cases h : I.contains k <;> simp [h, Nat.add_comm]

@[simp]
theorem bettiCurve_add {n : ℕ} (B₁ B₂ : Barcode n) :
    bettiCurve (B₁ + B₂) = bettiCurve B₁ + bettiCurve B₂ := by
  ext k
  simp [Multiset.filter_add]

@[simp]
theorem bettiCurve_nsmul {n : ℕ} (m : ℕ) (B : Barcode n) :
    bettiCurve (m • B) = m • bettiCurve B := by
  ext k
  simp [Multiset.filter_nsmul]

theorem bettiCurve_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Barcode n) :
    bettiCurve (∑ i ∈ s, f i) = ∑ i ∈ s, bettiCurve (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem bettiCurve_sub {n : ℕ} {B₁ B₂ : Barcode n} (h : B₂ ≤ B₁) :
    bettiCurve (B₁ - B₂) = bettiCurve B₁ - bettiCurve B₂ := by
  have hadd : B₁ - B₂ + B₂ = B₁ := tsub_add_cancel_of_le h
  ext k
  have h1 := congrFun (bettiCurve_add (B₁ - B₂) B₂) k
  rw [hadd] at h1
  simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
  omega

/-- Expansion of `bettiCurve B k` as a sum of interval indicator functions weighted by
multiplicities `B.count I`. -/
theorem bettiCurve_eq_sum_count {n : ℕ} (B : Barcode n) (k : Fin n) :
    bettiCurve B k = ∑ I : Interval n, if I.contains k then B.count I else 0 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons J B ih =>
    rw [bettiCurve_cons, ih]
    have h1 : (if J.contains k then 1 else 0) =
        ∑ I : Interval n, if I = J then (if I.contains k then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single J]
      · simp
      · intro I _ hIJ
        simp [hIJ]
      · intro hJ
        exact absurd (Finset.mem_univ J) hJ
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hJI : I = J
    · subst hJI
      by_cases h : I.contains k <;> simp [h, Nat.add_comm]
    · simp [hJI]

/-- Each bar `I` in a barcode `B` has multiplicity bounded by `bettiCurve B I.birthFin`. -/
theorem count_le_bettiCurve_birthFin {n : ℕ} (B : Barcode n) (I : Interval n) :
    B.count I ≤ bettiCurve B I.birthFin := by
  rw [bettiCurve_apply, Multiset.count_eq_card_filter_eq]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun J ↦ ?_)
  by_cases hJI : I = J
  · subst hJI
    simp [I.contains_birthFin]
  · simp [hJI]

/-- The total number of bars in `B` is bounded by the sum of the values of `bettiCurve B`. -/
theorem card_le_sum_bettiCurve {n : ℕ} (B : Barcode n) :
    B.card ≤ ∑ k : Fin n, bettiCurve B k := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons I B ih =>
    simp only [Multiset.card_cons, bettiCurve_cons, Finset.sum_add_distrib]
    have hpos : 1 ≤ ∑ k : Fin n, if I.contains k then 1 else 0 := by
      calc
        1 = if I.contains I.birthFin then 1 else 0 := by simp [I.contains_birthFin]
        _ ≤ ∑ k : Fin n, if I.contains k then 1 else 0 :=
          Finset.single_le_sum (f := fun k : Fin n ↦ if I.contains k then 1 else 0)
            (fun k _ ↦ by split_ifs <;> omega) (Finset.mem_univ I.birthFin)
    omega

/-- The canonical barcode built from a Betti curve `β` by taking `β k` copies of the unit
interval `[k, k + 1)` for each `k : Fin n`. -/
@[expose] def unitBarcode {n : ℕ} (β : BettiCurve n) : Barcode n :=
  ∑ k : Fin n, β k • ({Interval.unit k} : Barcode n)

@[simp]
theorem bettiCurve_unitBarcode {n : ℕ} (β : BettiCurve n) :
    bettiCurve (unitBarcode β) = β := by
  ext j
  rw [unitBarcode, bettiCurve_sum]
  simp [Multiset.filter_singleton, apply_ite Multiset.card]

/-- The Betti curve map `φ : Barcode n → BettiCurve n` is surjective. -/
theorem bettiCurve_surjective (n : ℕ) : Function.Surjective (bettiCurve (n := n)) :=
  fun β ↦ ⟨unitBarcode β, bettiCurve_unitBarcode β⟩

/-- The fiber `Barc(β) = φ⁻¹(β)` of all barcodes with Betti curve `β`. -/
abbrev BarcFiber {n : ℕ} (β : BettiCurve n) : Type :=
  {B : Barcode n // bettiCurve B = β}

instance instNonemptyBarcFiber {n : ℕ} (β : BettiCurve n) : Nonempty (BarcFiber β) :=
  ⟨⟨unitBarcode β, bettiCurve_unitBarcode β⟩⟩

private theorem le_envelope_of_mem_fiber {n : ℕ} {β : BettiCurve n}
    {B : Barcode n} (hB : bettiCurve B = β) :
    B ≤ (∑ k : Fin n, β k) • (Finset.univ : Finset (Interval n)).val := by
  rw [Multiset.le_iff_count]
  intro I
  have h1 : B.count I ≤ β I.birthFin := by
    rw [← hB]
    exact count_le_bettiCurve_birthFin B I
  have h2 : β I.birthFin ≤ ∑ k : Fin n, β k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ I.birthFin)
  simp only [Multiset.count_nsmul, Multiset.count_univ, mul_one]
  omega

instance instFintypeBarcFiber {n : ℕ} (β : BettiCurve n) : Fintype (BarcFiber β) where
  elems := ((Finset.Iic ((∑ k : Fin n, β k) • (Finset.univ : Finset (Interval n)).val)).filter
    (fun B ↦ bettiCurve B = β)).subtype (fun B ↦ bettiCurve B = β)
  complete B := by
    simp only [Finset.mem_subtype, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨le_envelope_of_mem_fiber B.2, B.2⟩

/-- Explicit equivalence between barcodes in `BarcFiber β` and multiplicity functions
`c : Interval n → ℕ` expressing `β` as a nonnegative integer combination of interval indicators. -/
def barcFiberEquivIndicatorSum {n : ℕ} (β : BettiCurve n) :
    BarcFiber β ≃
      {c : Interval n → ℕ //
        ∀ k : Fin n, (∑ I : Interval n, if I.contains k then c I else 0) = β k} where
  toFun B :=
    ⟨fun I ↦ B.1.count I, fun k ↦ by
      rw [← bettiCurve_eq_sum_count B.1 k, B.2]⟩
  invFun c :=
    ⟨∑ I : Interval n, c.1 I • ({I} : Barcode n), by
      ext k
      rw [bettiCurve_sum]
      simp only [Finset.sum_apply, bettiCurve_nsmul, Pi.smul_apply, bettiCurve_singleton,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact c.2 k⟩
  left_inv B := by
    ext I
    simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJI
      simp [Ne.symm hJI]
    · intro hI
      exact absurd (Finset.mem_univ I) hI
  right_inv c := by
    ext I
    simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJI
      simp [Ne.symm hJI]
    · intro hI
      exact absurd (Finset.mem_univ I) hI

end Papers.arxiv_2602_09011
