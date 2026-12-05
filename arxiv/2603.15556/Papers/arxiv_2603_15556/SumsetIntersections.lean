module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Diversity, equity,
   and inclusion for problems in additive number theory", arXiv:2603.15556,
   https://arxiv.org/abs/2603.15556, DOI: https://doi.org/10.1007/s11139-026-01469-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetSizes
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sumset Intersection Limits

Formalization of Section 10 (*Sumset intersection limits*) of Melvyn B. Nathanson,
*Diversity, equity, and inclusion for problems in additive number theory* (`arXiv:2603.15556`,
compiled lines 850–960): strictly and asymptotically strictly decreasing sequences of subsets,
monotonicity of iterated sumsets under countable intersections and the intersection-limit set
`\mathcal{H}(A_q)`, semigroup `h`-tuple sums and the representation function `r_{A, h}(x)`,
Nathanson's finite-representation and nonnegative-integer intersection-limit theorems, and the
Marques–Nathanson integer constructions separating sumset intersection limits across values of `h`.

## Main declarations

* Decreasing sequences: `IsStrictlyDecreasing`, `isStrictlyDecreasing_def`,
  `isStrictlyDecreasing_iff`, `isStrictlyDecreasing_iff_ssubset`,
  `IsAsymptoticallyStrictlyDecreasing`, `isAsymptoticallyStrictlyDecreasing_def`,
  `isAsymptoticallyStrictlyDecreasing_iff`,
  `IsStrictlyDecreasing.isAsymptoticallyStrictlyDecreasing`,
  `not_isAsymptoticallyStrictlyDecreasing_iff_eventually_const`.
* Intersection monotonicity & `\mathcal{H}(A_q)`: `pnatSumset_iInter_subset`,
  `sumsetInterSet`, `sumsetInterSet_def`, `mem_sumsetInterSet_iff`, `one_mem_sumsetInterSet`.
* Semigroup tuple sums & representation counts: `pnatTupleSum`, `coe_pnatTupleSum`,
  `pnatTupleSum_one`, `pnatTupleSum_succ`, `pnatTupleSum_eq_sum`,
  `mem_pnatSumset_iff_exists_pnatTupleSum`, `addRepCount`, `addRepCount_def`,
  `addRepCount_pos_iff_mem_pnatSumset`, `addRepCount_lt_top_iff_finite`,
  `addRepCount_pnat_lt_top`, `addRepCount_nat_lt_top`, `addRepCount_int_eq_top`.
* Finite-representation & nonnegative-integer theorems: `theorem14_pnatSumset_iInter_eq`,
  `theorem14_sumsetInterSet_eq_univ`, `theorem15_nonnegative_nat`, `theorem15_nonnegative_int`.
* Marques–Nathanson integer constructions: `theorem16_part1`, `theorem16_part2`,
  `theorem16_marques_nathanson`.

## Source correspondence

Corresponds to compiled lines 850–960 of `arXiv:2603.15556` (source file
`Diversity,_equity,_and_inclusion_for_problems_in_additive_number_theory.tex`, Section 10):
* Lines 851–858: `IsStrictlyDecreasing`, `isStrictlyDecreasing_iff_ssubset`,
  `IsAsymptoticallyStrictlyDecreasing`,
  `not_isAsymptoticallyStrictlyDecreasing_iff_eventually_const`.
* Lines 859–874, 940–945: `pnatSumset_iInter_subset`, `sumsetInterSet`, `one_mem_sumsetInterSet`.
* Lines 876–883: `pnatTupleSum`, `mem_pnatSumset_iff_exists_pnatTupleSum`, `addRepCount`,
  `addRepCount_pos_iff_mem_pnatSumset`, `addRepCount_pnat_lt_top`, `addRepCount_nat_lt_top`,
  `addRepCount_int_eq_top`.
* Lines 887–902 (Theorem 14):
  `theorem14_pnatSumset_iInter_eq`, `theorem14_sumsetInterSet_eq_univ` (stated for any `Antitone`
  sequence `A`).
* Lines 905–916 (Theorem 15):
  `theorem15_nonnegative_nat`, `theorem15_nonnegative_int` (stated for any `Antitone` sequence of
  nonnegative subsets).
* Lines 926–932 (Theorem 16, Marques–Nathanson): `theorem16_part1`, `theorem16_part2`,
  `theorem16_marques_nathanson`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15556

open scoped BigOperators Pointwise

/-! ### 1. Decreasing sequences of subsets -/

section DecreasingSequences

/-- A decreasing sequence of sets `(A_q)` is strictly decreasing if `A_q ≠ A_{q + 1}` for all
`q : ℕ`. -/
def IsStrictlyDecreasing {X : Type*} (A : ℕ → Set X) : Prop :=
  Antitone A ∧ ∀ q, A q ≠ A (q + 1)

/-- Definitional unfolding of `IsStrictlyDecreasing`. -/
theorem isStrictlyDecreasing_def {X : Type*} (A : ℕ → Set X) :
    IsStrictlyDecreasing A = (Antitone A ∧ ∀ q, A q ≠ A (q + 1)) := rfl

/-- Characterization of `IsStrictlyDecreasing`. -/
@[simp, grind =]
theorem isStrictlyDecreasing_iff {X : Type*} {A : ℕ → Set X} :
    IsStrictlyDecreasing A ↔ Antitone A ∧ ∀ q, A q ≠ A (q + 1) := Iff.rfl

/-- A sequence of sets is strictly decreasing iff `A (q + 1)` is a proper subset of `A q` for
every `q`. -/
theorem isStrictlyDecreasing_iff_ssubset {X : Type*} {A : ℕ → Set X} :
    IsStrictlyDecreasing A ↔ ∀ q, A (q + 1) ⊂ A q :=
  ⟨fun ⟨hA, hne⟩ q ↦ Set.ssubset_iff_subset_ne.mpr ⟨hA (Nat.le_succ q), (hne q).symm⟩,
    fun hss ↦ ⟨antitone_nat_of_succ_le fun q ↦ (hss q).subset, fun q ↦ (hss q).ne.symm⟩⟩

/-- A decreasing sequence of sets `(A_q)` is asymptotically strictly decreasing if
`A_q ≠ A_{q + 1}` for infinitely many `q : ℕ`. -/
def IsAsymptoticallyStrictlyDecreasing {X : Type*} (A : ℕ → Set X) : Prop :=
  Antitone A ∧ Set.Infinite {q : ℕ | A q ≠ A (q + 1)}

/-- Definitional unfolding of `IsAsymptoticallyStrictlyDecreasing`. -/
theorem isAsymptoticallyStrictlyDecreasing_def {X : Type*} (A : ℕ → Set X) :
    IsAsymptoticallyStrictlyDecreasing A =
      (Antitone A ∧ Set.Infinite {q : ℕ | A q ≠ A (q + 1)}) := rfl

/-- Characterization of `IsAsymptoticallyStrictlyDecreasing`. -/
@[simp, grind =]
theorem isAsymptoticallyStrictlyDecreasing_iff {X : Type*} {A : ℕ → Set X} :
    IsAsymptoticallyStrictlyDecreasing A ↔
      Antitone A ∧ Set.Infinite {q : ℕ | A q ≠ A (q + 1)} := Iff.rfl

/-- Every strictly decreasing sequence of sets is asymptotically strictly decreasing. -/
theorem IsStrictlyDecreasing.isAsymptoticallyStrictlyDecreasing {X : Type*} {A : ℕ → Set X}
    (hA : IsStrictlyDecreasing A) : IsAsymptoticallyStrictlyDecreasing A := by
  refine ⟨hA.1, ?_⟩
  rw [show {q : ℕ | A q ≠ A (q + 1)} = Set.univ from Set.eq_univ_iff_forall.mpr hA.2]
  exact Set.infinite_univ

/-- A decreasing sequence fails to be asymptotically strictly decreasing iff it is eventually
constant. -/
theorem not_isAsymptoticallyStrictlyDecreasing_iff_eventually_const {X : Type*} {A : ℕ → Set X}
    (hA : Antitone A) :
    ¬ IsAsymptoticallyStrictlyDecreasing A ↔ ∃ q₀, ∀ q ≥ q₀, A q = A q₀ := by
  rw [isAsymptoticallyStrictlyDecreasing_iff, not_and, Set.not_infinite]
  refine ⟨fun hfin ↦ ?_, fun ⟨q₀, hconst⟩ _ ↦ (Set.finite_Iio q₀).subset fun q hq ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hfin hA).bddAbove
    refine ⟨N + 1, fun q hq ↦ ?_⟩
    induction q, hq using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hnot : k ∉ {q : ℕ | A q ≠ A (q + 1)} := fun hm ↦ by have := hN hm; omega
      simp only [Set.mem_ofPred_eq, not_not] at hnot
      rw [← hnot, ih]
  · simp only [Set.mem_ofPred_eq] at hq
    simp only [Set.mem_Iio]
    by_contra hle; push Not at hle
    exact hq ((hconst q hle).trans (hconst (q + 1) (by omega)).symm)

end DecreasingSequences

/-! ### 2. Intersection monotonicity and the sumset intersection-limit set -/

section IntersectionLimits

private lemma pnatSumset_mono {X : Type*} [AddCommSemigroup X] (h : ℕ+) {S T : Set X}
    (hST : S ⊆ T) : Set.pnatSumset h S ⊆ Set.pnatSumset h T := by
  induction h using PNat.recOn with
  | one => simpa using hST
  | succ k ih => rw [Set.pnatSumset_succ, Set.pnatSumset_succ]; exact Set.add_subset_add ih hST

/-- For any sequence of subsets `(A_q)` of an additive commutative semigroup and any `h : ℕ+`,
the `h`-fold sumset of the intersection is contained in the intersection of the `h`-fold
sumsets. -/
theorem pnatSumset_iInter_subset {X : Type*} [AddCommSemigroup X] (h : ℕ+) (A : ℕ → Set X) :
    Set.pnatSumset h (⋂ q, A q) ⊆ ⋂ q, Set.pnatSumset h (A q) :=
  Set.subset_iInter fun q ↦ pnatSumset_mono h (Set.iInter_subset A q)

/-- The set of positive integers `h` for which the `h`-fold sumset commutes with the countable
intersection of `(A_q)`. -/
def sumsetInterSet {X : Type*} [AddCommSemigroup X] (A : ℕ → Set X) : Set ℕ+ :=
  {h : ℕ+ | Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q)}

/-- Definitional unfolding of `sumsetInterSet`. -/
theorem sumsetInterSet_def {X : Type*} [AddCommSemigroup X] (A : ℕ → Set X) :
    sumsetInterSet A = {h : ℕ+ | Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q)} :=
  rfl

/-- Membership characterization of `sumsetInterSet`. -/
@[simp, grind =]
theorem mem_sumsetInterSet_iff {X : Type*} [AddCommSemigroup X] {A : ℕ → Set X} {h : ℕ+} :
    h ∈ sumsetInterSet A ↔ Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q) :=
  Iff.rfl

/-- `1` always belongs to `sumsetInterSet A`. -/
theorem one_mem_sumsetInterSet {X : Type*} [AddCommSemigroup X] (A : ℕ → Set X) :
    (1 : ℕ+) ∈ sumsetInterSet A := by simp

end IntersectionLimits

/-! ### 3. Semigroup `h`-tuple sums and the representation function -/

section RepresentationFunction

private lemma sum_fin_pnat_one {M : Type*} [AddCommMonoid M] (g : Fin (1 : ℕ+) → M) :
    ∑ i : Fin (1 : ℕ+), g i = g 0 := by
  let e : Fin 1 ≃ Fin (1 : ℕ+) := finCongr PNat.one_coe.symm
  rw [← Equiv.sum_comp e g, Fin.sum_univ_one]; rfl

private lemma sum_fin_pnat_succ {M : Type*} [AddCommMonoid M] (k : ℕ+)
    (g : Fin (k + 1 : ℕ+) → M) :
    ∑ i : Fin (k + 1 : ℕ+), g i =
      (∑ i : Fin k, g ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩) + g ⟨(k : ℕ), by simp⟩ := by
  let e : Fin ((k : ℕ) + 1) ≃ Fin (k + 1 : ℕ+) := finCongr (PNat.add_coe k 1).symm
  rw [← Equiv.sum_comp e g, Fin.sum_univ_castSucc]; rfl

/-- The sum of a nonempty `h`-tuple (`h : ℕ+`) in an additive commutative semigroup `X`,
computed by adjoining an additive identity via `WithZero X`. -/
def pnatTupleSum {X : Type*} [AddCommSemigroup X] (h : ℕ+) (f : Fin h → X) : X :=
  WithZero.unzero (x := ∑ i : Fin h, (f i : WithZero X)) <| by
    have hne : (Finset.univ : Finset (Fin h)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h.pos)
    generalize (Finset.univ : Finset (Fin h)) = s at hne ⊢
    induction hne using Finset.Nonempty.cons_induction with
    | singleton i => simp
    | cons i t _ _ ih =>
      rw [Finset.sum_cons]
      obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.mp ih
      rw [← hy, ← WithZero.coe_add]; exact WithZero.coe_ne_zero

/-- Coercion of `pnatTupleSum h f` to `WithZero X` equals the `Finset.sum` in `WithZero X`. -/
@[simp, grind =]
theorem coe_pnatTupleSum {X : Type*} [AddCommSemigroup X] (h : ℕ+) (f : Fin h → X) :
    WithZero.coe (pnatTupleSum h f) = ∑ i : Fin h, (f i : WithZero X) :=
  WithZero.coe_unzero _

/-- The `1`-tuple semigroup sum evaluates to the single entry `f 0`. -/
@[simp, grind =]
theorem pnatTupleSum_one {X : Type*} [AddCommSemigroup X] (f : Fin (1 : ℕ+) → X) :
    pnatTupleSum 1 f = f 0 := by
  apply WithZero.coe_injective
  rw [coe_pnatTupleSum, sum_fin_pnat_one]

/-- Splitting the last entry off a semigroup `(h + 1)`-tuple sum. -/
theorem pnatTupleSum_succ {X : Type*} [AddCommSemigroup X] (h : ℕ+)
    (f : Fin (h + 1 : ℕ+) → X) :
    pnatTupleSum (h + 1) f =
      pnatTupleSum h (fun i : Fin h ↦ f ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩) +
        f ⟨(h : ℕ), by simp⟩ := by
  apply WithZero.coe_injective
  rw [WithZero.coe_add, coe_pnatTupleSum, coe_pnatTupleSum]
  exact sum_fin_pnat_succ h (fun i ↦ (f i : WithZero X))

/-- In an additive commutative monoid, `pnatTupleSum h f` coincides with `∑ i, f i`. -/
theorem pnatTupleSum_eq_sum {X : Type*} [AddCommMonoid X] (h : ℕ+) (f : Fin h → X) :
    pnatTupleSum h f = ∑ i : Fin h, f i := by
  induction h using PNat.recOn with
  | one => rw [pnatTupleSum_one, sum_fin_pnat_one]
  | succ k ih => rw [pnatTupleSum_succ, ih, sum_fin_pnat_succ]

/-- An element belongs to the `h`-fold iterated sumset of `A` in an additive commutative
semigroup iff it is the semigroup sum of an `h`-tuple of elements of `A`. -/
theorem mem_pnatSumset_iff_exists_pnatTupleSum {X : Type*} [AddCommSemigroup X] {h : ℕ+}
    {A : Set X} {x : X} :
    x ∈ Set.pnatSumset h A ↔ ∃ f : Fin h → X, (∀ i, f i ∈ A) ∧ pnatTupleSum h f = x := by
  induction h using PNat.recOn generalizing x with
  | one =>
    rw [Set.pnatSumset_one]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, pnatTupleSum_one _⟩,
      fun ⟨f, hf, hfx⟩ ↦ by rw [← hfx, pnatTupleSum_one]; exact hf 0⟩
  | succ k ih =>
    rw [Set.pnatSumset_succ, Set.mem_add]
    constructor
    · rintro ⟨y, hy, b, hb, hxy⟩
      obtain ⟨f, hf, rfl⟩ := ih.mp hy
      refine ⟨fun i : Fin (k + 1 : ℕ+) ↦ if hi : i.1 < (k : ℕ) then f ⟨i.1, hi⟩ else b,
        fun i ↦ by dsimp only; split_ifs with hi; exacts [hf ⟨i.1, hi⟩, hb], ?_⟩
      rw [pnatTupleSum_succ]
      have h1 : (fun i : Fin k ↦ if hi : i.1 < (k : ℕ) then f ⟨i.1, hi⟩ else b) = f :=
        funext fun i ↦ by simp [i.2]
      have h2 : (if hi : (k : ℕ) < (k : ℕ) then f ⟨(k : ℕ), hi⟩ else b) = b := by simp
      rw [h1, h2, hxy]
    · rintro ⟨f, hf, hfx⟩
      refine ⟨pnatTupleSum k (fun i : Fin k ↦ f ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩),
        ih.mpr ⟨fun i ↦ f ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩, fun i ↦ hf _, rfl⟩,
        f ⟨(k : ℕ), by simp⟩, hf _, by rw [← pnatTupleSum_succ, hfx]⟩

/-- The additive representation count `r_{A, h}(x) ∈ ℕ∞`: the cardinality of `h`-tuples in `A`
whose semigroup sum equals `x`. -/
noncomputable def addRepCount {X : Type*} [AddCommSemigroup X] (A : Set X) (h : ℕ+) (x : X) :
    ℕ∞ :=
  {f : Fin h → X | (∀ i, f i ∈ A) ∧ pnatTupleSum h f = x}.encard

/-- Definitional unfolding of `addRepCount`. -/
theorem addRepCount_def {X : Type*} [AddCommSemigroup X] (A : Set X) (h : ℕ+) (x : X) :
    addRepCount A h x = {f : Fin h → X | (∀ i, f i ∈ A) ∧ pnatTupleSum h f = x}.encard := rfl

/-- Positivity of `addRepCount A h x` characterizes membership in the `h`-fold sumset of `A`. -/
theorem addRepCount_pos_iff_mem_pnatSumset {X : Type*} [AddCommSemigroup X] {A : Set X} {h : ℕ+}
    {x : X} : 0 < addRepCount A h x ↔ x ∈ Set.pnatSumset h A := by
  rw [addRepCount_def, Set.encard_pos, mem_pnatSumset_iff_exists_pnatTupleSum]; rfl

/-- Finiteness of `addRepCount A h x` in `ℕ∞` is equivalent to finiteness of the set of
representing `h`-tuples. -/
theorem addRepCount_lt_top_iff_finite {X : Type*} [AddCommSemigroup X] {A : Set X} {h : ℕ+}
    {x : X} :
    addRepCount A h x < ⊤ ↔ {f : Fin h → X | (∀ i, f i ∈ A) ∧ pnatTupleSum h f = x}.Finite := by
  rw [addRepCount_def, Set.encard_lt_top_iff]

/-- Every natural number has finitely many `h`-tuple representations in `ℕ`. -/
theorem addRepCount_nat_lt_top (h : ℕ+) (x : ℕ) : addRepCount (Set.univ : Set ℕ) h x < ⊤ := by
  rw [addRepCount_lt_top_iff_finite]
  refine (Set.Finite.pi fun _ : Fin h ↦ Set.finite_Iic x).subset fun f hf i _ ↦ ?_
  rw [Set.mem_Iic, ← hf.2, pnatTupleSum_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma pnatTupleSum_pnat_val (h : ℕ+) (f : Fin h → ℕ+) :
    ((pnatTupleSum h f : ℕ+) : ℕ) = ∑ i : Fin h, (f i : ℕ) := by
  induction h using PNat.recOn with
  | one => rw [pnatTupleSum_one, sum_fin_pnat_one]
  | succ k ih => rw [pnatTupleSum_succ, PNat.add_coe, ih, sum_fin_pnat_succ]

/-- Every positive integer has finitely many `h`-tuple representations in `ℕ+`. -/
theorem addRepCount_pnat_lt_top (h : ℕ+) (x : ℕ+) : addRepCount (Set.univ : Set ℕ+) h x < ⊤ := by
  rw [addRepCount_lt_top_iff_finite]
  have hfin := addRepCount_lt_top_iff_finite.mp (addRepCount_nat_lt_top h (x : ℕ))
  let φ : (Fin h → ℕ+) → (Fin h → ℕ) := fun f i ↦ (f i : ℕ)
  have hinj : Function.Injective φ := fun _ _ hEq ↦ funext fun i ↦ PNat.eq (congrFun hEq i)
  refine (hfin.preimage hinj.injOn).subset fun f hf ↦ ⟨fun _ ↦ Set.mem_univ _, ?_⟩
  rw [pnatTupleSum_eq_sum]
  simpa [φ, pnatTupleSum_pnat_val] using congrArg (fun n : ℕ+ ↦ (n : ℕ)) hf.2

private lemma sum_two_entries {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (a b : ℤ) :
    (∑ i : Fin h, if i.1 = 0 then a else if i.1 = 1 then b else 0) = a + b := by
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun hEq ↦ by have := congrArg Fin.val hEq; simp [i₀, i₁] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
      (if x.1 = 0 then a else if x.1 = 1 then b else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have h1 : x.1 ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h1)
      have h0 : x.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h0)
      simp [h0, h1]
  rw [hrest, add_zero]; simp [i₀, i₁]

/-- For every `h ≥ 2` and `x : ℤ`, `x` has infinitely many `h`-tuple representations in `ℤ`. -/
theorem addRepCount_int_eq_top {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (x : ℤ) :
    addRepCount (Set.univ : Set ℤ) h x = ⊤ := by
  rw [addRepCount_def, Set.encard_eq_top_iff]
  let g : ℤ → (Fin h → ℤ) := fun t i ↦ if i.1 = 0 then t else if i.1 = 1 then x - t else 0
  have hinj : Function.Injective g := fun _ _ hEq ↦ by
    simpa [g] using congrFun hEq ⟨0, by omega⟩
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨fun _ ↦ Set.mem_univ _, ?_⟩
  rw [pnatTupleSum_eq_sum, sum_two_entries hh]; ring

end RepresentationFunction

/-! ### 4. Finite-representation and nonnegative-integer intersection-limit theorems -/

section FiniteRepsAndNonnegative

/-- If an additive commutative semigroup `X` has finitely many `h`-tuple representations of every
element, then the `h`-fold sumset commutes with countable intersections of antitone sequences of
subsets of `X`. -/
theorem theorem14_pnatSumset_iInter_eq {X : Type*} [AddCommSemigroup X] {h : ℕ+} {A : ℕ → Set X}
    (hfin : ∀ x : X, addRepCount Set.univ h x < ⊤) (hA : Antitone A) :
    Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q) ∧ h ∈ sumsetInterSet A := by
  have heq : Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q) := by
    refine Set.Subset.antisymm (pnatSumset_iInter_subset h A) fun x hx ↦ ?_
    classical
    by_contra hxnot
    have hRfin : {f : Fin h → X | pnatTupleSum h f = x}.Finite := by
      simpa [addRepCount_lt_top_iff_finite] using hfin x
    let S : Finset (Fin h → X) := hRfin.toFinset
    let qOf : (Fin h → X) → ℕ := fun f ↦ if hf : ∃ q, ¬ ∀ i, f i ∈ A q then hf.choose else 0
    let Q : ℕ := S.sup qOf
    obtain ⟨f, hfAQ, hfx⟩ := mem_pnatSumset_iff_exists_pnatTupleSum.mp (Set.mem_iInter.mp hx Q)
    have hex : ∃ q, ¬ ∀ i, f i ∈ A q := by
      have hnotAll : ¬ ∀ i, f i ∈ ⋂ q, A q := fun hall ↦
        hxnot (mem_pnatSumset_iff_exists_pnatTupleSum.mpr ⟨f, hall, hfx⟩)
      push Not at hnotAll
      obtain ⟨i, hi⟩ := hnotAll
      rw [Set.mem_iInter] at hi; push Not at hi
      obtain ⟨q, hq⟩ := hi
      exact ⟨q, fun hall ↦ hq (hall i)⟩
    have hbad : ¬ ∀ i, f i ∈ A (qOf f) := by
      dsimp only [qOf]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
    exact hbad fun i ↦ hA (Finset.le_sup (f := qOf) (hRfin.mem_toFinset.mpr hfx)) (hfAQ i)
  exact ⟨heq, mem_sumsetInterSet_iff.mpr heq⟩

/-- If an additive commutative semigroup `X` has finitely many `h`-tuple representations of every
element for all `h ≥ 2`, then every `h`-fold sumset commutes with countable intersections of
antitone sequences of subsets of `X`, so `sumsetInterSet A = Set.univ`. -/
theorem theorem14_sumsetInterSet_eq_univ {X : Type*} [AddCommSemigroup X] {A : ℕ → Set X}
    (hfin : ∀ h : ℕ+, 2 ≤ (h : ℕ) → ∀ x : X, addRepCount Set.univ h x < ⊤) (hA : Antitone A) :
    (∀ h : ℕ+, Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q)) ∧
      sumsetInterSet A = Set.univ := by
  have hall : ∀ h : ℕ+, Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q) := fun h ↦ by
    rcases eq_or_ne h 1 with rfl | hh
    · simp
    · have hh2 : 2 ≤ (h : ℕ) := by
        have := h.pos; have : (h : ℕ) ≠ 1 := fun h1 ↦ hh (PNat.eq h1); omega
      exact (theorem14_pnatSumset_iInter_eq (hfin h hh2) hA).1
  exact ⟨hall, Set.eq_univ_iff_forall.mpr fun h ↦ mem_sumsetInterSet_iff.mpr (hall h)⟩

/-- For any antitone sequence of subsets of `ℕ`, every `h`-fold sumset commutes with the
countable intersection, and `sumsetInterSet A = Set.univ`. -/
theorem theorem15_nonnegative_nat {A : ℕ → Set ℕ} (hA : Antitone A) :
    (∀ h : ℕ+, Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q)) ∧
      sumsetInterSet A = Set.univ :=
  theorem14_sumsetInterSet_eq_univ (fun h _ x ↦ addRepCount_nat_lt_top h x) hA

private lemma pnatSumset_image_natCast (h : ℕ+) (S : Set ℕ) :
    Set.pnatSumset h ((Nat.cast : ℕ → ℤ) '' S) = (Nat.cast : ℕ → ℤ) '' Set.pnatSumset h S := by
  induction h using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [Set.pnatSumset_succ, Set.pnatSumset_succ, ih]; ext z
    simp only [Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, by push_cast; rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, (b : ℤ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩

/-- For any antitone sequence of subsets of nonnegative integers in `ℤ`, every `h`-fold sumset
commutes with the countable intersection, and `sumsetInterSet A = Set.univ`. -/
theorem theorem15_nonnegative_int {A : ℕ → Set ℤ} (hnonneg : ∀ q, ∀ x ∈ A q, 0 ≤ x)
    (hA : Antitone A) :
    (∀ h : ℕ+, Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q)) ∧
      sumsetInterSet A = Set.univ := by
  let B : ℕ → Set ℕ := fun q ↦ (Nat.cast : ℕ → ℤ) ⁻¹' A q
  have hB : Antitone B := fun _ _ hle ↦ Set.preimage_mono (hA hle)
  have himg : ∀ q, (Nat.cast : ℕ → ℤ) '' B q = A q := fun q ↦ by
    ext x; simp only [Set.mem_image, Set.mem_preimage, B]
    exact ⟨fun ⟨_, hn, hnx⟩ ↦ hnx ▸ hn, fun hx ↦
      ⟨x.toNat, by simpa [Int.toNat_of_nonneg (hnonneg q x hx)] using hx,
        Int.toNat_of_nonneg (hnonneg q x hx)⟩⟩
  have himg_iInter : ∀ F : ℕ → Set ℕ,
      (Nat.cast : ℕ → ℤ) '' (⋂ q, F q) = ⋂ q, (Nat.cast : ℕ → ℤ) '' F q := fun F ↦ by
    ext x; simp only [Set.mem_image, Set.mem_iInter]
    refine ⟨fun ⟨n, hn, hnx⟩ q ↦ ⟨n, hn q, hnx⟩, fun hx ↦ ?_⟩
    obtain ⟨n, _, rfl⟩ := hx 0
    exact ⟨n, fun q ↦ by obtain ⟨m, hm, hmn⟩ := hx q; rwa [← Nat.cast_injective hmn], rfl⟩
  have hall : ∀ h : ℕ+, Set.pnatSumset h (⋂ q, A q) = ⋂ q, Set.pnatSumset h (A q) := fun h ↦ by
    calc Set.pnatSumset h (⋂ q, A q)
        = Set.pnatSumset h (⋂ q, (Nat.cast : ℕ → ℤ) '' B q) := by congr 1; ext x; simp [himg]
      _ = Set.pnatSumset h ((Nat.cast : ℕ → ℤ) '' (⋂ q, B q)) := by rw [← himg_iInter B]
      _ = (Nat.cast : ℕ → ℤ) '' Set.pnatSumset h (⋂ q, B q) := pnatSumset_image_natCast h _
      _ = (Nat.cast : ℕ → ℤ) '' (⋂ q, Set.pnatSumset h (B q)) := by
          rw [(theorem15_nonnegative_nat hB).1 h]
      _ = ⋂ q, (Nat.cast : ℕ → ℤ) '' Set.pnatSumset h (B q) := himg_iInter _
      _ = ⋂ q, Set.pnatSumset h (A q) := by ext x; simp [← pnatSumset_image_natCast, himg]
  exact ⟨hall, Set.eq_univ_iff_forall.mpr fun h ↦ mem_sumsetInterSet_iff.mpr (hall h)⟩

end FiniteRepsAndNonnegative

/-! ### 5. Marques–Nathanson integer constructions -/

section MarquesNathanson

private def part1Base (h₀ : ℕ+) : ℤ := 2 * (h₀ : ℤ) ^ 2 + 2

private def part1Neg (h₀ : ℕ+) (m : ℕ) : ℤ := -(((h₀ : ℤ) - 1) * part1Base h₀ ^ m) + 1

private def part1Seq (h₀ : ℕ+) (q : ℕ) : Set ℤ :=
  {0} ∪ {x : ℤ | ∃ m ≥ q + 1, x = part1Base h₀ ^ m} ∪
    {x : ℤ | ∃ m ≥ q + 1, x = part1Neg h₀ m}

private lemma part1Base_ge_ten {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) : 10 ≤ part1Base h₀ := by
  have : (2 : ℤ) ≤ (h₀ : ℤ) := by exact_mod_cast hh₀
  dsimp [part1Base]; nlinarith

private lemma part1Base_pow_pos {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) (m : ℕ) :
    0 < part1Base h₀ ^ m := pow_pos (by have := part1Base_ge_ten hh₀; omega) m

private lemma part1Neg_neg {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) {m : ℕ} (hm : 1 ≤ m) :
    part1Neg h₀ m < 0 := by
  have hB := part1Base_ge_ten hh₀
  have hpow : 10 ≤ part1Base h₀ ^ m :=
    hB.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by omega) hm))
  have : (1 : ℤ) ≤ (h₀ : ℤ) - 1 := by omega
  dsimp [part1Neg]; nlinarith

private lemma part1Seq_strictlyDecreasing {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) :
    IsStrictlyDecreasing (part1Seq h₀) := by
  have hB := part1Base_ge_ten hh₀
  refine ⟨fun q₁ q₂ hq x hx ↦ ?_, fun q hEq ↦ ?_⟩
  · rcases hx with (hx | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨m, by omega, rfl⟩)
    · exact Or.inr ⟨m, by omega, rfl⟩
  · have hmem : part1Base h₀ ^ (q + 1) ∈ part1Seq h₀ (q + 1) :=
      hEq ▸ Or.inl (Or.inr ⟨q + 1, le_rfl, rfl⟩)
    have hpos := part1Base_pow_pos hh₀ (q + 1)
    rcases hmem with (h0 | ⟨m, hm, hpow⟩) | ⟨m, hm, hneg⟩
    · simp at h0; omega
    · have : part1Base h₀ ^ (q + 1) < part1Base h₀ ^ m := pow_lt_pow_right₀ (by omega) (by omega)
      omega
    · have := part1Neg_neg hh₀ (m := m) (by omega); omega

private lemma part1Seq_iInter {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) : (⋂ q, part1Seq h₀ q) = {0} := by
  have hB := part1Base_ge_ten hh₀
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun _ _ hx ↦ Or.inl (Or.inl hx))
  rw [Set.mem_singleton_iff]
  rcases Set.mem_iInter.mp hx 0 with (h0 | ⟨m₀, hm₀, rfl⟩) | ⟨m₀, hm₀, rfl⟩
  · exact h0
  · exfalso
    have hpos := part1Base_pow_pos hh₀ m₀
    rcases Set.mem_iInter.mp hx m₀ with (h0 | ⟨m, hm, hpow⟩) | ⟨m, hm, hneg⟩
    · simp at h0; omega
    · have : part1Base h₀ ^ m₀ < part1Base h₀ ^ m := pow_lt_pow_right₀ (by omega) (by omega)
      omega
    · have := part1Neg_neg hh₀ (m := m) (by omega); omega
  · exfalso
    have hneg₀ := part1Neg_neg hh₀ hm₀
    rcases Set.mem_iInter.mp hx m₀ with (h0 | ⟨m, hm, hpow⟩) | ⟨m, hm, hneg⟩
    · simp at h0; omega
    · have := part1Base_pow_pos hh₀ m; omega
    · have hlt : part1Base h₀ ^ m₀ < part1Base h₀ ^ m := pow_lt_pow_right₀ (by omega) (by omega)
      have : (1 : ℤ) ≤ (h₀ : ℤ) - 1 := by omega
      dsimp [part1Neg] at hneg; nlinarith

private lemma pnatSumset_singleton_zero (h : ℕ+) : Set.pnatSumset h ({0} : Set ℤ) = {0} := by
  rw [Set.pnatSumset_eq_sumsetNsmul]; ext x
  rw [Set.mem_sumsetNsmul_iff_exists_fin_sum, Set.mem_singleton_iff]
  exact ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ Finset.sum_eq_zero fun i _ ↦ hf i,
    fun hx ↦ ⟨fun _ ↦ 0, fun _ ↦ rfl, by simp [hx]⟩⟩

private lemma part1Seq_not_mem_sumsetInterSet {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) :
    h₀ ∉ sumsetInterSet (part1Seq h₀) := by
  rw [mem_sumsetInterSet_iff, part1Seq_iInter hh₀, pnatSumset_singleton_zero]
  intro hEq
  have h1 : (1 : ℤ) ∈ ⋂ q, Set.pnatSumset h₀ (part1Seq h₀ q) := Set.mem_iInter.mpr fun q ↦ by
    rw [Set.pnatSumset_eq_sumsetNsmul, Set.mem_sumsetNsmul_iff_exists_fin_sum]
    let i₀ : Fin h₀ := ⟨0, h₀.pos⟩
    refine ⟨fun i ↦ if i = i₀ then part1Neg h₀ (q + 1) else part1Base h₀ ^ (q + 1),
      fun i ↦ ?_, ?_⟩
    · dsimp only; split_ifs
      · exact Or.inr ⟨q + 1, le_rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨q + 1, le_rfl, rfl⟩)
    · dsimp only; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then part1Neg h₀ (q + 1) else part1Base h₀ ^ (q + 1)) =
          ((h₀ : ℤ) - 1) * part1Base h₀ ^ (q + 1) := by
        calc ∑ i ∈ Finset.univ.erase i₀,
              (if i = i₀ then part1Neg h₀ (q + 1) else part1Base h₀ ^ (q + 1))
            = ∑ _i ∈ Finset.univ.erase i₀, part1Base h₀ ^ (q + 1) :=
              Finset.sum_congr rfl fun _ hi ↦ by simp [(Finset.mem_erase.mp hi).1]
          _ = ((Finset.univ.erase i₀).card : ℤ) * part1Base h₀ ^ (q + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((h₀ : ℤ) - 1) * part1Base h₀ ^ (q + 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
              have := h₀.pos; push_cast [show 1 ≤ (h₀ : ℕ) by omega]; rfl
      rw [hrest]
      simp only [↓reduceIte, part1Neg]; ring
  rw [← hEq] at h1; norm_num at h1

private lemma part1_coeff_ne_zero {h₀ : ℕ+} {p r : ℕ} (hpos : 1 ≤ p + r) (hlt : p + r < (h₀ : ℕ)) :
    (p : ℤ) - (r : ℤ) * ((h₀ : ℤ) - 1) ≠ 0 := fun hc0 ↦ by
  have hEq : (p : ℤ) = (r : ℤ) * ((h₀ : ℤ) - 1) := sub_eq_zero.mp hc0
  have hltz : (p : ℤ) + (r : ℤ) < (h₀ : ℤ) := by exact_mod_cast hlt
  by_cases hr0 : r = 0
  · rw [hr0] at hEq; simp only [Nat.cast_zero, zero_mul, Nat.cast_eq_zero] at hEq; omega
  · have : (1 : ℤ) ≤ (r : ℤ) := by omega
    have : (h₀ : ℤ) - 1 ≤ (p : ℤ) := by nlinarith
    omega

private lemma part1_abs_sum_ge_base_pow {h₀ h : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) (hh : h < h₀) {q : ℕ}
    {f : Fin h → ℤ} (hf : ∀ i, f i ∈ part1Seq h₀ q) (hsum : ∑ i, f i ≠ 0) :
    part1Base h₀ ^ q ≤ |∑ i, f i| := by
  classical
  let S : Finset (Fin h) := Finset.univ.filter fun i ↦ f i ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hsum (Finset.sum_eq_zero fun i _ ↦ by
      by_contra hne
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  have hSspec : ∀ i ∈ S, ∃ m ≥ q + 1, f i = part1Base h₀ ^ m ∨ f i = part1Neg h₀ m := fun i hi ↦ by
    rcases hf i with (h0 | ⟨m, hm, hEq⟩) | ⟨m, hm, hEq⟩
    · exact ((Finset.mem_filter.mp hi).2 h0).elim
    · exact ⟨m, hm, Or.inl hEq⟩
    · exact ⟨m, hm, Or.inr hEq⟩
  let exp : Fin h → ℕ := fun i ↦
    if hi : ∃ m ≥ q + 1, f i = part1Base h₀ ^ m ∨ f i = part1Neg h₀ m then hi.choose else 0
  set M : ℕ := S.sup' hSne exp with hM_def
  obtain ⟨iM, hiMS, hiM⟩ := Finset.exists_mem_eq_sup' hSne exp
  have hexM := hSspec iM hiMS
  have hMq : q + 1 ≤ M := by
    rw [hM_def, hiM]; dsimp only [exp]; simp only [hexM, ↓reduceDIte]; exact hexM.choose_spec.1
  let B : ℤ := part1Base h₀
  have hB10 : 10 ≤ B := part1Base_ge_ten hh₀
  have hBM_pos : 0 < B ^ M := part1Base_pow_pos hh₀ M
  have hBM1_pos : 0 < B ^ (M - 1) := part1Base_pow_pos hh₀ (M - 1)
  have hBM_eq : B ^ M = B * B ^ (M - 1) := by rw [← pow_succ', show M - 1 + 1 = M by omega]
  let P : Finset (Fin h) := Finset.univ.filter fun i ↦ f i = B ^ M
  let N : Finset (Fin h) := Finset.univ.filter fun i ↦ f i = part1Neg h₀ M
  let T : Finset (Fin h) := Finset.univ \ (P ∪ N)
  have hdisjPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ hP hN ↦ by
    have := part1Neg_neg hh₀ (m := M) (by omega); rw [hP] at hN; omega
  have hPN_ne : (P ∪ N).Nonempty := by
    have hspec : f iM = B ^ (exp iM) ∨ f iM = part1Neg h₀ (exp iM) := by
      dsimp only [exp, B]; simp only [hexM, ↓reduceDIte]; exact hexM.choose_spec.2
    rw [← hiM, ← hM_def] at hspec
    rcases hspec with hP | hN
    · exact ⟨iM, Finset.mem_union_left N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)⟩
    · exact ⟨iM, Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)⟩
  have hPN_pos : 1 ≤ P.card + N.card := by
    rw [← Finset.card_union_of_disjoint hdisjPN]; exact Finset.card_pos.mpr hPN_ne
  have hhh₀ : (h : ℕ) < (h₀ : ℕ) := hh
  have hPN_lt : P.card + N.card < (h₀ : ℕ) := by
    have hle := Finset.card_le_card (Finset.subset_univ (P ∪ N))
    rw [Finset.card_union_of_disjoint hdisjPN, Finset.card_univ, Fintype.card_fin] at hle
    exact lt_of_le_of_lt hle hhh₀
  have hT_le : T.card ≤ (h₀ : ℕ) - 1 := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  let c : ℤ := (P.card : ℤ) - (N.card : ℤ) * ((h₀ : ℤ) - 1)
  have hcBM : B ^ M ≤ |c * B ^ M| := by
    rw [abs_mul, abs_of_pos hBM_pos]
    have := Int.one_le_abs (part1_coeff_ne_zero hPN_pos hPN_lt); nlinarith
  have hT_bound : ∀ i ∈ T, |f i| ≤ (h₀ : ℤ) * B ^ (M - 1) := fun i hiT ↦ by
    by_cases hfi0 : f i = 0
    · rw [hfi0, abs_zero]; positivity
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi0⟩
      have hex := hSspec i hiS
      have hspec : f i = B ^ (exp i) ∨ f i = part1Neg h₀ (exp i) := by
        dsimp only [exp, B]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2
      have hge1 : 1 ≤ exp i := by
        have : q + 1 ≤ exp i := by
          dsimp only [exp]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1
        omega
      have hleM : exp i ≤ M := Finset.le_sup' exp hiS
      have hneM : exp i ≠ M := fun hEq ↦ (Finset.mem_sdiff.mp hiT).2 <| by
        rw [hEq] at hspec; rcases hspec with hP | hN
        · exact Finset.mem_union_left N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
        · exact Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
      have hpow_le : B ^ (exp i) ≤ B ^ (M - 1) := pow_le_pow_right₀ (by omega) (by omega)
      rcases hspec with hpos | hneg
      · rw [hpos, abs_of_pos (part1Base_pow_pos hh₀ _)]
        have : (1 : ℤ) ≤ (h₀ : ℤ) := by omega
        nlinarith
      · rw [hneg, abs_of_neg (part1Neg_neg hh₀ hge1)]
        change -(-(((h₀ : ℤ) - 1) * B ^ (exp i)) + 1) ≤ (h₀ : ℤ) * B ^ (M - 1)
        have : (1 : ℤ) ≤ (h₀ : ℤ) - 1 := by omega
        nlinarith
  have hsum_split : ∑ i, f i = c * B ^ M + ((N.card : ℤ) + ∑ i ∈ T, f i) := by
    have hPsum : ∑ i ∈ P, f i = (P.card : ℤ) * B ^ M := by
      calc ∑ i ∈ P, f i = ∑ _i ∈ P, B ^ M :=
            Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2
        _ = (P.card : ℤ) * B ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hNsum : ∑ i ∈ N, f i = (N.card : ℤ) * part1Neg h₀ M := by
      calc ∑ i ∈ N, f i = ∑ _i ∈ N, part1Neg h₀ M :=
            Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2
        _ = (N.card : ℤ) * part1Neg h₀ M := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_sdiff (Finset.subset_univ (P ∪ N)), Finset.sum_union hdisjPN, hPsum, hNsum]
    change ∑ i ∈ T, f i + ((P.card : ℤ) * B ^ M +
        (N.card : ℤ) * (-(((h₀ : ℤ) - 1) * B ^ M) + 1)) =
      ((P.card : ℤ) - (N.card : ℤ) * ((h₀ : ℤ) - 1)) * B ^ M + ((N.card : ℤ) + ∑ i ∈ T, f i)
    ring
  have herr : |(N.card : ℤ) + ∑ i ∈ T, f i| ≤ (h₀ : ℤ) ^ 2 * B ^ (M - 1) := by
    have h1 : |∑ i ∈ T, f i| ≤ (T.card : ℤ) * ((h₀ : ℤ) * B ^ (M - 1)) := by
      calc |∑ i ∈ T, f i| ≤ ∑ i ∈ T, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ T, ((h₀ : ℤ) * B ^ (M - 1)) := Finset.sum_le_sum hT_bound
        _ = (T.card : ℤ) * ((h₀ : ℤ) * B ^ (M - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : |(N.card : ℤ) + ∑ i ∈ T, f i| ≤ (N.card : ℤ) + |∑ i ∈ T, f i| :=
      (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (Int.natCast_nonneg _)])
    have hN_le : (N.card : ℤ) ≤ (h₀ : ℤ) * B ^ (M - 1) := by
      have : (N.card : ℤ) ≤ (h₀ : ℤ) := by omega
      have : (1 : ℤ) ≤ B ^ (M - 1) := by omega
      nlinarith
    have hT_mul : (T.card : ℤ) * ((h₀ : ℤ) * B ^ (M - 1)) ≤
        ((h₀ : ℤ) - 1) * ((h₀ : ℤ) * B ^ (M - 1)) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith [show ((h₀ : ℤ) - 1) * ((h₀ : ℤ) * B ^ (M - 1)) + (h₀ : ℤ) * B ^ (M - 1) =
      (h₀ : ℤ) ^ 2 * B ^ (M - 1) by ring]
  have htri : |c * B ^ M| - |(N.card : ℤ) + ∑ i ∈ T, f i| ≤ |∑ i, f i| := by
    rw [hsum_split]
    have := abs_add_le (c * B ^ M + ((N.card : ℤ) + ∑ i ∈ T, f i))
      (-((N.card : ℤ) + ∑ i ∈ T, f i))
    simp only [add_neg_cancel_right, abs_neg] at this; linarith
  have hBpow : B ^ q ≤ B ^ (M - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hB_ge : (h₀ : ℤ) ^ 2 + 1 ≤ B := by dsimp [B, part1Base]; nlinarith
  have hBM_sub : B ^ (M - 1) ≤ B ^ M - (h₀ : ℤ) ^ 2 * B ^ (M - 1) := by
    rw [hBM_eq]; nlinarith [hBM1_pos]
  linarith

private lemma part1Seq_mem_sumsetInterSet {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) {h : ℕ+}
    (hh : h < h₀) : h ∈ sumsetInterSet (part1Seq h₀) := by
  rw [mem_sumsetInterSet_iff]
  refine Set.Subset.antisymm (pnatSumset_iInter_subset h _) ?_
  rw [part1Seq_iInter hh₀, pnatSumset_singleton_zero]; intro x hx; rw [Set.mem_singleton_iff]
  by_contra hx0
  have hxq := Set.mem_iInter.mp hx x.natAbs
  rw [Set.pnatSumset_eq_sumsetNsmul, Set.mem_sumsetNsmul_iff_exists_fin_sum] at hxq
  obtain ⟨f, hf, hfx⟩ := hxq
  have hx_ge : part1Base h₀ ^ x.natAbs ≤ |x| := by
    simpa [hfx] using part1_abs_sum_ge_base_pow hh₀ hh hf (hfx ▸ hx0)
  have hB10 := part1Base_ge_ten hh₀
  have h2z : (x.natAbs : ℤ) < (2 : ℤ) ^ x.natAbs := by
    exact_mod_cast Nat.lt_two_pow_self (n := x.natAbs)
  have h2B : (2 : ℤ) ^ x.natAbs ≤ part1Base h₀ ^ x.natAbs :=
    pow_le_pow_left₀ (by omega) (by omega) x.natAbs
  have hxabs : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
  omega

/-- For every `h₀ ≥ 2`, there exists a strictly decreasing sequence `(A_q)` of nonempty subsets of
`ℤ` with intersection `{0}` such that `h ∈ sumsetInterSet A` for all `h < h₀`, while
`h₀ ∉ sumsetInterSet A`. -/
theorem theorem16_part1 (h₀ : ℕ+) (hh₀ : 2 ≤ (h₀ : ℕ)) :
    ∃ A : ℕ → Set ℤ, IsStrictlyDecreasing A ∧ (∀ q, (A q).Nonempty) ∧
      (⋂ q, A q) = {0} ∧ (∀ h : ℕ+, h < h₀ → h ∈ sumsetInterSet A) ∧
      h₀ ∉ sumsetInterSet A :=
  ⟨part1Seq h₀, part1Seq_strictlyDecreasing hh₀, fun _ ↦ ⟨0, Or.inl (Or.inl rfl)⟩,
    part1Seq_iInter hh₀, fun _ hh ↦ part1Seq_mem_sumsetInterSet hh₀ hh,
    part1Seq_not_mem_sumsetInterSet hh₀⟩

private def part2Lim (h₀ : ℕ+) : Set ℤ :=
  {x : ℤ | x % ((h₀ : ℤ) + 1) = 0 ∨ x % ((h₀ : ℤ) + 1) = 1}

private def part2Seq (h₀ : ℕ+) (q : ℕ) : Set ℤ :=
  part2Lim h₀ ∪ {x : ℤ | (q : ℤ) * ((h₀ : ℤ) + 1) ≤ x ∧ x % ((h₀ : ℤ) + 1) = (h₀ : ℤ)}

private lemma part2Seq_strictlyDecreasing {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) :
    IsStrictlyDecreasing (part2Seq h₀) := by
  set m : ℤ := (h₀ : ℤ) + 1 with hm_def
  have hm : 3 ≤ m := by omega
  refine ⟨fun q₁ q₂ hq x hx ↦ ?_, fun q hEq ↦ ?_⟩
  · rcases hx with hlim | ⟨hle, hmod⟩
    · exact Or.inl hlim
    · have : (q₁ : ℤ) ≤ (q₂ : ℤ) := by exact_mod_cast hq
      exact Or.inr ⟨le_trans (by nlinarith) hle, hmod⟩
  · let x : ℤ := (q : ℤ) * m + (h₀ : ℤ)
    have hxmod : x % m = (h₀ : ℤ) := by
      dsimp only [x]; rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hmem : x ∈ part2Seq h₀ (q + 1) :=
      hEq ▸ Or.inr ⟨by change (q : ℤ) * m ≤ x; dsimp only [x]; omega, hxmod⟩
    rcases hmem with (h0 | h1) | ⟨hle, _⟩
    · change x % m = 0 at h0; omega
    · change x % m = 1 at h1; omega
    · change ((q + 1 : ℕ) : ℤ) * m ≤ x at hle
      have : ((q + 1 : ℕ) : ℤ) * m = (q : ℤ) * m + m := by push_cast; ring
      dsimp only [x] at hle; omega

private lemma part2Seq_iInter {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) :
    (⋂ q, part2Seq h₀ q) = part2Lim h₀ := by
  set m : ℤ := (h₀ : ℤ) + 1 with hm_def
  have hm : 3 ≤ m := by omega
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun _ _ h ↦ Or.inl h)
  by_contra hnot
  rcases Set.mem_iInter.mp hx (x.natAbs + 1) with hlim | ⟨hle, _⟩
  · exact hnot hlim
  · change ((x.natAbs + 1 : ℕ) : ℤ) * m ≤ x at hle
    push_cast at hle
    have hxa : x ≤ |x| := le_abs_self x
    have habs : 0 ≤ |x| := abs_nonneg x
    nlinarith

private lemma part2Lim_pnatSumset_eq_univ {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) :
    Set.pnatSumset h₀ (part2Lim h₀) = Set.univ := by
  set m : ℤ := (h₀ : ℤ) + 1 with hm_def
  have hm : 3 ≤ m := by omega
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  rw [Set.pnatSumset_eq_sumsetNsmul, Set.mem_sumsetNsmul_iff_exists_fin_sum]
  let t : ℤ := m * (z / m)
  let r : ℕ := (z % m).toNat
  have hr_eq : (r : ℤ) = z % m := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
  have hr_le : r ≤ (h₀ : ℕ) := by
    have := Int.emod_lt_of_pos z (by omega : 0 < m); omega
  let i₀ : Fin h₀ := ⟨0, h₀.pos⟩
  refine ⟨fun i ↦ (if i = i₀ then t else 0) + (if i.1 < r then 1 else 0), fun i ↦ ?_, ?_⟩
  · change ((if i = i₀ then t else 0) + (if i.1 < r then 1 else 0)) % m = 0 ∨
        ((if i = i₀ then t else 0) + (if i.1 < r then 1 else 0)) % m = 1
    have ht : (if i = i₀ then t else 0) % m = 0 := by
      split_ifs; exacts [Int.mul_emod_right m (z / m), Int.zero_emod m]
    rw [Int.add_emod, ht, zero_add, Int.emod_emod]
    split_ifs
    · exact Or.inr (Int.emod_eq_of_lt (by omega) (by omega))
    · exact Or.inl (Int.zero_emod m)
  · dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin h₀ ↦ i.1 < r).card = r := by
      trans (Finset.range r).card
      · refine Finset.card_bij (fun (i : Fin h₀) _ ↦ i.1)
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
        have hjr := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjr hr_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩, rfl⟩
      · exact Finset.card_range r
    rw [hcard, hr_eq]; exact Int.mul_ediv_add_emod z m

private lemma finset_sum_emod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (m : ℤ) :
    (∑ i ∈ s, f i) % m = (∑ i ∈ s, f i % m) % m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, ih]
    symm; rw [Int.add_emod, Int.emod_emod]

private lemma part2Seq_not_mem_sumsetInterSet {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) {h : ℕ+}
    (hh2 : 2 ≤ (h : ℕ)) (hh : h < h₀) : h ∉ sumsetInterSet (part2Seq h₀) := by
  set m : ℤ := (h₀ : ℤ) + 1 with hm_def
  have hm : 3 ≤ m := by omega
  rw [mem_sumsetInterSet_iff, part2Seq_iInter hh₀]; intro hEq
  have hmem : (h₀ : ℤ) ∈ ⋂ q, Set.pnatSumset h (part2Seq h₀ q) := Set.mem_iInter.mpr fun q ↦ by
    rw [Set.pnatSumset_eq_sumsetNsmul, Set.mem_sumsetNsmul_iff_exists_fin_sum]
    refine ⟨fun i ↦ if i.1 = 0 then (q : ℤ) * m + (h₀ : ℤ)
        else if i.1 = 1 then -((q : ℤ) * m) else 0, fun i ↦ ?_, ?_⟩
    · dsimp only; split_ifs
      · refine Or.inr ⟨by change (q : ℤ) * m ≤ (q : ℤ) * m + (h₀ : ℤ); omega, ?_⟩
        change ((q : ℤ) * m + (h₀ : ℤ)) % m = (h₀ : ℤ)
        rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · left; left; change (-((q : ℤ) * m)) % m = 0
        rw [show -((q : ℤ) * m) = (-(q : ℤ)) * m by ring]; exact Int.mul_emod_left (-(q : ℤ)) m
      · left; left; exact Int.zero_emod m
    · dsimp only; rw [sum_two_entries hh2]; ring
  rw [← hEq, Set.pnatSumset_eq_sumsetNsmul, Set.mem_sumsetNsmul_iff_exists_fin_sum] at hmem
  obtain ⟨f, hf, hfx⟩ := hmem
  have h0 : 0 ≤ ∑ i : Fin h, f i % m :=
    Finset.sum_nonneg fun i _ ↦ Int.emod_nonneg (f i) (by omega)
  have hle : ∑ i : Fin h, f i % m ≤ (h : ℤ) := by
    calc ∑ i : Fin h, f i % m ≤ ∑ _i : Fin h, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
          rcases hf i with h0 | h1
          · change f i % m = 0 at h0; omega
          · change f i % m = 1 at h1; omega
      _ = (h : ℤ) := by simp
  have hhlt : (h : ℤ) < (h₀ : ℤ) := by exact_mod_cast show (h : ℕ) < (h₀ : ℕ) from hh
  have hmod : (h₀ : ℤ) = ∑ i : Fin h, f i % m := by
    calc (h₀ : ℤ) = (h₀ : ℤ) % m := (Int.emod_eq_of_lt (by omega) (by omega)).symm
      _ = (∑ i : Fin h, f i) % m := by rw [hfx]
      _ = (∑ i : Fin h, f i % m) % m := finset_sum_emod Finset.univ f m
      _ = ∑ i : Fin h, f i % m := Int.emod_eq_of_lt h0 (by omega)
  omega

/-- For every `h₀ ≥ 2`, there exists a strictly decreasing sequence `(A_q)` of nonempty subsets of
`ℤ` with intersection `{x : ℤ | x % (h₀ + 1) = 0 ∨ x % (h₀ + 1) = 1}` such that
`1, h₀ ∈ sumsetInterSet A`, while `h ∉ sumsetInterSet A` for all `2 ≤ h < h₀`. -/
theorem theorem16_part2 (h₀ : ℕ+) (hh₀ : 2 ≤ (h₀ : ℕ)) :
    ∃ A : ℕ → Set ℤ, IsStrictlyDecreasing A ∧ (∀ q, (A q).Nonempty) ∧
      (⋂ q, A q) = {x : ℤ | x % ((h₀ : ℤ) + 1) = 0 ∨ x % ((h₀ : ℤ) + 1) = 1} ∧
      (1 : ℕ+) ∈ sumsetInterSet A ∧ h₀ ∈ sumsetInterSet A ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → h < h₀ → h ∉ sumsetInterSet A := by
  refine ⟨part2Seq h₀, part2Seq_strictlyDecreasing hh₀,
    fun _ ↦ ⟨0, Or.inl (Or.inl (Int.zero_emod _))⟩, part2Seq_iInter hh₀,
    one_mem_sumsetInterSet _, ?_, fun _ hh2 hh ↦ part2Seq_not_mem_sumsetInterSet hh₀ hh2 hh⟩
  rw [mem_sumsetInterSet_iff]
  refine Set.Subset.antisymm (pnatSumset_iInter_subset h₀ _) ?_
  rw [part2Seq_iInter hh₀, part2Lim_pnatSumset_eq_univ hh₀]; exact Set.subset_univ _

/-- For every `h₀ ≥ 2`, there exist strictly decreasing sequences of nonempty subsets of `ℤ`
whose sumset intersection-limit set contains `{1, ..., h₀ - 1}` while excluding `h₀`, and also
strictly decreasing sequences whose sumset intersection-limit set contains `{1, h₀}` while
excluding `{2, ..., h₀ - 1}`. -/
theorem theorem16_marques_nathanson (h₀ : ℕ+) (hh₀ : 2 ≤ (h₀ : ℕ)) :
    (∃ A : ℕ → Set ℤ, IsStrictlyDecreasing A ∧ (∀ q, (A q).Nonempty) ∧
      (⋂ q, A q) = {0} ∧ (∀ h : ℕ+, h < h₀ → h ∈ sumsetInterSet A) ∧
      h₀ ∉ sumsetInterSet A) ∧
    (∃ A : ℕ → Set ℤ, IsStrictlyDecreasing A ∧ (∀ q, (A q).Nonempty) ∧
      (1 : ℕ+) ∈ sumsetInterSet A ∧ h₀ ∈ sumsetInterSet A ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → h < h₀ → h ∉ sumsetInterSet A) := by
  refine ⟨theorem16_part1 h₀ hh₀, ?_⟩
  obtain ⟨A, hdec, hne, _, h1, hh₀_mem, hnot⟩ := theorem16_part2 h₀ hh₀
  exact ⟨A, hdec, hne, h1, hh₀_mem, hnot⟩

end MarquesNathanson

end Papers.arxiv_2603_15556
