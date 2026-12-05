module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rethna Pulikkoonattu, "The Apple Pear
   Basket Problem: A Combinatorial Exploration", arXiv:2604.18619 (v1),
   https://arxiv.org/abs/2604.18619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Minimum-Sum Lemma, and Constraint Equivalences

This module establishes the foundational definitions and elementary lemmas for the Apple–Pear
Basket Problem (`arXiv:2604.18619v1`, Sections 1–4 and 7): distributing `N` apples and `N` pears
among `n` baskets so that every basket receives the same number `k` of apples (`n * k = N`) and a
pairwise distinct non-negative number of pears summing to `N`.

## Main declarations

- `Papers.arxiv_2604_18619.ValidBasketAllocation`: explicit allocation of `N` apples and `N`
  pears across `n` baskets (`k` apples per basket and an injective pear count function
  `Fin n → ℕ` summing to `N`)
- `Papers.arxiv_2604_18619.IsValidBasketCount`: existence of a valid allocation of `N` apples and
  `N` pears into `n ≥ 1` baskets
- `Papers.arxiv_2604_18619.pearBound`: the real upper bound `(1 + √(1 + 8N)) / 2`
- `Papers.arxiv_2604_18619.nMax`: the maximum valid basket count `n_max(N)`
- `Papers.arxiv_2604_18619.basketEfficiency`: efficiency ratio `n_max(N) / pearBound N`
- `Papers.arxiv_2604_18619.surplus`, `Papers.arxiv_2604_18619.canonicalPears`,
  `Papers.arxiv_2604_18619.canonicalPearSet`, `Papers.arxiv_2604_18619.canonicalPearList`:
  the surplus `S = N - n(n - 1)/2` and the canonical surplus-concentrated pear distribution
  `{0, 1, ..., n - 2, n - 1 + S}`
- `Papers.arxiv_2604_18619.IsPerfectBasketNumber` and
  `Papers.arxiv_2604_18619.IsNearPerfectBasketNumber`: classification predicates for perfect
  (`Eff(N) = 1`) and near-perfect (`Eff(N) > 9 / 10`) integers
- `Papers.arxiv_2604_18619.sum_ge_triangular_of_card` and
  `Papers.arxiv_2604_18619.sum_eq_triangular_iff_eq_range`: Minimum-Sum Lemma (`lem:minsum`)
- `Papers.arxiv_2604_18619.triangular_le_iff_le_pearBound` and
  `Papers.arxiv_2604_18619.isValidBasketCount_iff_dvd_and_le_pearBound`: equivalence between
  valid basket counts, divisibility `n ∣ N`, triangular inequality `n(n - 1)/2 ≤ N`, and
  `n ≤ (1 + √(1 + 8N)) / 2`

## Source correspondence

- `basket_problem_nature.tex`, Section 2:
  Minimum-Sum Lemma and quadratic pear bound `(1 + √(1 + 8N)) / 2`
- `basket_problem_nature.tex`, Section 3 (Remark) and Section 7: canonical surplus-concentrated
  pear distribution
- `basket_problem_nature.tex`, Section 4 (`\label{sec:perfect}`,
  Definition 3) and Section 8: definitions of perfect values, efficiency, and near-perfect values

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_18619

open Finset

/-! ### Core Definitions -/

/-- A valid allocation of `N` apples and `N` pears into `n` baskets: every basket contains the same
number `applesPerBasket` of apples (`n * applesPerBasket = N`), and the pear counts `pears i` across
baskets `i : Fin n` are pairwise distinct non-negative integers summing to `N`. -/
@[ext]
structure ValidBasketAllocation (N n : ℕ) where
  /-- Number of apples placed in each of the `n` baskets. -/
  applesPerBasket : ℕ
  /-- Number of pears placed in basket `i`. -/
  pears : Fin n → ℕ
  /-- Equal-apple constraint: `n * applesPerBasket = N`. -/
  apples_total : n * applesPerBasket = N
  /-- Distinct-pear constraint: no two baskets receive the same number of pears. -/
  pears_injective : Function.Injective pears
  /-- Total-pear constraint: the pears across all `n` baskets sum to `N`. -/
  pears_total : ∑ i, pears i = N

/-- Predicate asserting that `N` apples and `N` pears can be validly distributed among `n ≥ 1`
baskets. -/
def IsValidBasketCount (N n : ℕ) : Prop :=
  1 ≤ n ∧ Nonempty (ValidBasketAllocation N n)

/-- Unfolding lemma for `IsValidBasketCount`. -/
theorem isValidBasketCount_def (N n : ℕ) :
    IsValidBasketCount N n ↔
      1 ≤ n ∧ ∃ (k : ℕ) (pears : Fin n → ℕ),
        n * k = N ∧ Function.Injective pears ∧ ∑ i, pears i = N := by
  refine ⟨fun ⟨hn, ⟨a⟩⟩ ↦ ⟨hn, a.applesPerBasket, a.pears, a.apples_total,
    a.pears_injective, a.pears_total⟩, ?_⟩
  rintro ⟨hn, k, pears, hk, hinj, hsum⟩
  exact ⟨hn, ⟨k, pears, hk, hinj, hsum⟩⟩

/-- The real-valued pear bound `(1 + √(1 + 8N)) / 2` arising from solving `n(n - 1) / 2 ≤ N`. -/
noncomputable def pearBound (N : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * (N : ℝ))) / 2

/-- Unfolding lemma for `pearBound`. -/
theorem pearBound_def (N : ℕ) :
    pearBound N = (1 + Real.sqrt (1 + 8 * (N : ℝ))) / 2 :=
  rfl

/-- The maximum number of baskets `n_max(N)`, defined as the largest divisor `d` of `N` satisfying
`d(d - 1) / 2 ≤ N` (equivalently `d ≤ pearBound N`). Returns `0` for `N = 0`. -/
def nMax (N : ℕ) : ℕ :=
  ((Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N).sup id

/-- Unfolding lemma for `nMax`. -/
theorem nMax_def (N : ℕ) :
    nMax N = ((Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N).sup id :=
  rfl

/-- The basket-packing efficiency `n_max(N) / pearBound N` of `N`. -/
noncomputable def basketEfficiency (N : ℕ) : ℝ :=
  (nMax N : ℝ) / pearBound N

/-- Unfolding lemma for `basketEfficiency`. -/
theorem basketEfficiency_def (N : ℕ) :
    basketEfficiency N = (nMax N : ℝ) / pearBound N :=
  rfl

/-- The pear surplus `S = N - n(n - 1) / 2` remaining after placing `0, 1, ..., n - 1` pears in
`n` baskets. -/
def surplus (N n : ℕ) : ℕ :=
  N - n * (n - 1) / 2

/-- Unfolding lemma for `surplus`. -/
theorem surplus_def (N n : ℕ) :
    surplus N n = N - n * (n - 1) / 2 :=
  rfl

/-- The canonical surplus-concentrated pear assignment `p_i = i` for `i < n - 1` and
`p_{n-1} = (n - 1) + surplus N n = N - n(n - 1)/2 + (n - 1)`. -/
def canonicalPears (N n : ℕ) (i : Fin n) : ℕ :=
  if i.1 + 1 < n then i.1 else surplus N n + i.1

/-- The canonical surplus-concentrated pear set `{0, 1, ..., n - 2, n - 1 + S}` as a `Finset ℕ`. -/
def canonicalPearSet (N n : ℕ) : Finset ℕ :=
  Finset.univ.image (canonicalPears N n)

/-- The canonical surplus-concentrated pear list `[0, 1, ..., n - 2, n - 1 + S]` of length `n`. -/
def canonicalPearList (N n : ℕ) : List ℕ :=
  (List.finRange n).map (canonicalPears N n)

/-- Definition 3 (`sec:perfect`): `N ≥ 1` is *perfect* for the Apple–Pear Basket Problem if the pear
constraint is tight (`N = n(n - 1) / 2`) and `n ∣ N` for some `n ≥ 1`. -/
def IsPerfectBasketNumber (N : ℕ) : Prop :=
  1 ≤ N ∧ ∃ n ≥ 1, N = n * (n - 1) / 2 ∧ n ∣ N

/-- A positive integer `N` is *near-perfect* if its basket-packing efficiency strictly exceeds
`0.9 = 9 / 10`. -/
def IsNearPerfectBasketNumber (N : ℕ) : Prop :=
  1 ≤ N ∧ (9 : ℝ) / 10 < basketEfficiency N

/-! ### Minimum-Sum Lemma (`lem:minsum`) -/

/-- Triangular identity `2 * ∑ i ∈ Finset.range n, i = n * (n - 1)`. -/
theorem two_mul_sum_range (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact closed form `∑ i ∈ Finset.range n, i = n * (n - 1) / 2`. -/
@[simp]
theorem sum_range_eq_triangular (n : ℕ) :
    ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := by
  have h := two_mul_sum_range n
  omega

/-- A strictly monotone function `f : Fin n → ℕ` satisfies `i ≤ f i` for every `i : Fin n`. -/
theorem strictMono_fin_ge {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (i : Fin n) :
    i.1 ≤ f i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt hk
    have hlt : f ⟨m, hm⟩ < f ⟨m + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hih : m ≤ f ⟨m, hm⟩ := ih hm
    dsimp only
    omega

/-- Minimum-Sum Lemma (`lem:minsum`) for strictly monotone tuples: the sum of `n` strictly
increasing non-negative integers is at least `n(n - 1) / 2`. -/
theorem sum_ge_triangular_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    n * (n - 1) / 2 ≤ ∑ i, f i := by
  have hle : ∑ i : Fin n, i.1 ≤ ∑ i : Fin n, f i :=
    Finset.sum_le_sum fun i _ ↦ strictMono_fin_ge hf i
  have hrange : ∑ i : Fin n, i.1 = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, sum_range_eq_triangular]
  omega

/-- Equality characterization in the Minimum-Sum Lemma (`lem:minsum`) for strictly monotone
tuples: equality holds if and only if `f i = i` for all `i : Fin n`. -/
theorem sum_eq_triangular_iff_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∑ i, f i = n * (n - 1) / 2 ↔ ∀ i : Fin n, f i = i.1 := by
  constructor
  · intro hsum
    have hrange : ∑ i : Fin n, i.1 = ∑ i : Fin n, f i := by
      rw [hsum, Fin.sum_univ_eq_sum_range (fun i ↦ i) n, sum_range_eq_triangular]
    have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun i : Fin n ↦ i.1) (g := f) (fun i _ ↦ strictMono_fin_ge hf i)
    intro i
    exact (hiff.mp hrange i (Finset.mem_univ i)).symm
  · intro hforall
    simp_rw [hforall]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, sum_range_eq_triangular]

/-- Minimum-Sum Lemma (`lem:minsum`) for injective tuples: the sum of `n` distinct non-negative
integers is at least `n(n - 1) / 2`. -/
theorem sum_ge_triangular_of_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    n * (n - 1) / 2 ≤ ∑ i, f i := by
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hinj : Function.Injective (f ∘ σ) := hf.comp (Equiv.injective σ)
  have hsmono : StrictMono (f ∘ σ) := hmono.strictMono_of_injective hinj
  have hsum : ∑ i, (f ∘ σ) i = ∑ i, f i := Equiv.sum_comp σ f
  rw [← hsum]
  exact sum_ge_triangular_of_strictMono hsmono

/-- Minimum-Sum Lemma (`lem:minsum`) for finite sets: any `n`-element subset `S` of `ℕ` has sum at
least `n(n - 1) / 2`. -/
theorem sum_ge_triangular_of_card {n : ℕ} {S : Finset ℕ} (hcard : S.card = n) :
    n * (n - 1) / 2 ≤ ∑ x ∈ S, x := by
  let e : Fin n ≃ S := (S.equivFinOfCardEq hcard).symm
  let f : Fin n → ℕ := fun i ↦ (e i).1
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hsum : ∑ i, f i = ∑ x ∈ S, x := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e (fun x : S ↦ (x : ℕ))
  rw [← hsum]
  exact sum_ge_triangular_of_injective hinj

/-- Uniqueness in the Minimum-Sum Lemma (`lem:minsum`) for finite sets: an `n`-element subset `S`
of `ℕ` has sum equal to `n(n - 1) / 2` if and only if `S = Finset.range n`. -/
theorem sum_eq_triangular_iff_eq_range {n : ℕ} {S : Finset ℕ} (hcard : S.card = n) :
    ∑ x ∈ S, x = n * (n - 1) / 2 ↔ S = Finset.range n := by
  constructor
  · intro hsum
    let e : Fin n ≃ S := (S.equivFinOfCardEq hcard).symm
    let f : Fin n → ℕ := fun i ↦ (e i).1
    have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
    let σ := Tuple.sort f
    have hsmono : StrictMono (f ∘ σ) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hinj.comp (Equiv.injective σ))
    have hfsum : ∑ i, (f ∘ σ) i = n * (n - 1) / 2 := by
      change ∑ i, f (σ i) = n * (n - 1) / 2
      rw [Equiv.sum_comp σ f]
      dsimp [f]
      rw [Equiv.sum_comp e (fun x : S ↦ (x : ℕ)), Finset.sum_coe_sort S (fun x ↦ x), hsum]
    have hforall := (sum_eq_triangular_iff_of_strictMono hsmono).mp hfsum
    have hsub : Finset.range n ⊆ S := by
      intro k hk
      rw [Finset.mem_range] at hk
      have heq : f (σ ⟨k, hk⟩) = k := hforall ⟨k, hk⟩
      rw [← heq]
      exact (e (σ ⟨k, hk⟩)).2
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm
  · rintro rfl
    exact sum_range_eq_triangular n

/-! ### Quadratic Equivalence Between Triangular Bound and `pearBound` -/

/-- Exact equivalence between the integer triangular inequality `n(n - 1) / 2 ≤ N` and the real
upper bound `(n : ℝ) ≤ (1 + √(1 + 8N)) / 2`. -/
theorem triangular_le_iff_le_pearBound (n N : ℕ) :
    n * (n - 1) / 2 ≤ N ↔ (n : ℝ) ≤ pearBound N := by
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 ≤ N ↔ n * (n - 1) ≤ 2 * N := by
    obtain ⟨m, hm⟩ := heven
    omega
  rw [hdiv, pearBound_def]
  have hdisc_nonneg : (0 : ℝ) ≤ 1 + 8 * (N : ℝ) := by positivity
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (1 + 8 * (N : ℝ)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 8 * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
  constructor
  · intro hnat
    have hreal : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * (N : ℝ) := by
      cases n with
      | zero => simp
      | succ k =>
        have hcast : ((k + 1) * k : ℕ) ≤ 2 * N := by simpa using hnat
        have hcastR : (((k + 1) * k : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr hcast
        push_cast at hcastR ⊢
        linarith
    have hsq : (2 * (n : ℝ) - 1) ^ 2 ≤ 1 + 8 * (N : ℝ) := by linarith
    have hlin : 2 * (n : ℝ) - 1 ≤ Real.sqrt (1 + 8 * (N : ℝ)) := by
      calc 2 * (n : ℝ) - 1 ≤ |2 * (n : ℝ) - 1| := le_abs_self _
        _ = Real.sqrt ((2 * (n : ℝ) - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (1 + 8 * (N : ℝ)) := Real.sqrt_le_sqrt hsq
    linarith
  · intro hbound
    have hlin : 2 * (n : ℝ) - 1 ≤ Real.sqrt (1 + 8 * (N : ℝ)) := by linarith
    have hnn : 0 ≤ 2 * (n : ℝ) - 1 ∨ 2 * (n : ℝ) - 1 < 0 := le_or_gt 0 _
    rcases hnn with hpos | hneg
    · have hsq : (2 * (n : ℝ) - 1) ^ 2 ≤ 1 + 8 * (N : ℝ) := by
        calc (2 * (n : ℝ) - 1) ^ 2 ≤ (Real.sqrt (1 + 8 * (N : ℝ))) ^ 2 :=
              pow_le_pow_left₀ hpos hlin 2
          _ = 1 + 8 * (N : ℝ) := Real.sq_sqrt hdisc_nonneg
      have hreal : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * (N : ℝ) := by linarith
      cases n with
      | zero => simp
      | succ k =>
        have hcastR : (((k + 1) * k : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
          push_cast at hreal ⊢
          linarith
        simpa using Nat.cast_le.mp hcastR
    · cases n with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast at hneg
        linarith

/-- Exact equality equivalence `n(n - 1) / 2 = N ↔ (n : ℝ) = pearBound N` for `1 ≤ n`. -/
theorem triangular_eq_iff_eq_pearBound {n N : ℕ} (hn : 1 ≤ n) :
    n * (n - 1) / 2 = N ↔ (n : ℝ) = pearBound N := by
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = N ↔ n * (n - 1) = 2 * N := by
    obtain ⟨m, hm⟩ := heven
    omega
  rw [hdiv, pearBound_def]
  have hdisc_nonneg : (0 : ℝ) ≤ 1 + 8 * (N : ℝ) := by positivity
  have hn_pos : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  constructor
  · intro hnat
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hcastR : (((k + 1) * k : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel] at hnat
      exact congrArg Nat.cast hnat
    push_cast at hcastR ⊢
    have hsq : 1 + 8 * (N : ℝ) = (2 * ((k : ℝ) + 1) - 1) ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (by linarith)]
    ring
  · intro heq
    have hlin : 2 * (n : ℝ) - 1 = Real.sqrt (1 + 8 * (N : ℝ)) := by linarith
    have hsq : (2 * (n : ℝ) - 1) ^ 2 = 1 + 8 * (N : ℝ) := by
      rw [hlin, Real.sq_sqrt hdisc_nonneg]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hcastR : (((k + 1) * k : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
      push_cast at hsq ⊢
      linarith
    simpa using Nat.cast_injective hcastR

/-! ### Canonical Surplus-Concentrated Distribution and Valid Basket Counts -/

/-- The canonical pear assignment `canonicalPears N n` is strictly monotone on `Fin n`
(hence injective) for all `N, n : ℕ`. -/
theorem canonicalPears_strictMono (N n : ℕ) :
    StrictMono (canonicalPears N n) := by
  intro i j hij
  simp only [canonicalPears, surplus]
  split_ifs with hi hj hj
  · exact hij
  · omega
  · omega
  · omega

/-- The canonical pear assignment `canonicalPears N n` is injective for all `N, n : ℕ`. -/
theorem canonicalPears_injective (N n : ℕ) :
    Function.Injective (canonicalPears N n) :=
  (canonicalPears_strictMono N n).injective

/-- When `1 ≤ n` and `n(n - 1) / 2 ≤ N`, the canonical pear counts sum to `N`. -/
theorem sum_canonicalPears {N n : ℕ} (hn : 1 ≤ n) (h : n * (n - 1) / 2 ≤ N) :
    ∑ i : Fin n, canonicalPears N n i = N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hinit : ∑ i : Fin m, canonicalPears N (m + 1) i.castSucc = m * (m - 1) / 2 := by
    have heq : ∀ i : Fin m, canonicalPears N (m + 1) i.castSucc = i.1 := by
      intro i
      simp [canonicalPears, i.2]
    simp_rw [heq, Fin.sum_univ_eq_sum_range (fun i ↦ i) m, sum_range_eq_triangular]
  have hlast : canonicalPears N (m + 1) (Fin.last m) = N - (m + 1) * m / 2 + m := by
    simp [canonicalPears, surplus]
  have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    have hev1 : Even ((m + 1) * m) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1)
    have hev2 : Even (m * (m - 1)) := Nat.even_mul_pred_self m
    obtain ⟨a, ha⟩ := hev1
    obtain ⟨b, hb⟩ := hev2
    cases m with
    | zero => simp at ha hb; omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ha hb ⊢
      have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      omega
  have hle' : (m + 1) * m / 2 ≤ N := by simpa only [Nat.add_sub_cancel] using h
  rw [hinit, hlast]
  omega

/-- The canonical pear set `canonicalPearSet N n` has cardinality `n` for all `N, n : ℕ`. -/
theorem canonicalPearSet_card (N n : ℕ) :
    (canonicalPearSet N n).card = n := by
  rw [canonicalPearSet, Finset.card_image_of_injective _ (canonicalPears_injective N n),
    Finset.card_univ, Fintype.card_fin]

/-- The canonical pear set `canonicalPearSet N n` sums to `N` whenever `1 ≤ n` and
`n(n - 1) / 2 ≤ N`. -/
theorem sum_canonicalPearSet {N n : ℕ} (hn : 1 ≤ n) (h : n * (n - 1) / 2 ≤ N) :
    ∑ x ∈ canonicalPearSet N n, x = N := by
  rw [canonicalPearSet, Finset.sum_image (fun _ _ _ _ hxy ↦ canonicalPears_injective N n hxy)]
  exact sum_canonicalPears hn h

/-- Characterization of valid basket counts in terms of divisibility and the triangular bound:
`IsValidBasketCount N n ↔ 1 ≤ n ∧ n ∣ N ∧ n(n - 1) / 2 ≤ N`. -/
theorem isValidBasketCount_iff_dvd_and_triangular (N n : ℕ) :
    IsValidBasketCount N n ↔ 1 ≤ n ∧ n ∣ N ∧ n * (n - 1) / 2 ≤ N := by
  rw [isValidBasketCount_def]
  constructor
  · rintro ⟨hn, k, pears, hk, hinj, hsum⟩
    refine ⟨hn, ⟨k, hk.symm⟩, ?_⟩
    rw [← hsum]
    exact sum_ge_triangular_of_injective hinj
  · rintro ⟨hn, ⟨k, hk⟩, htri⟩
    exact ⟨hn, k, canonicalPears N n, hk.symm, canonicalPears_injective N n,
      sum_canonicalPears hn htri⟩

/-- Characterization of valid basket counts in terms of divisibility and the real pear bound:
`IsValidBasketCount N n ↔ 1 ≤ n ∧ n ∣ N ∧ (n : ℝ) ≤ (1 + √(1 + 8N)) / 2`. -/
theorem isValidBasketCount_iff_dvd_and_le_pearBound (N n : ℕ) :
    IsValidBasketCount N n ↔ 1 ≤ n ∧ n ∣ N ∧ (n : ℝ) ≤ pearBound N := by
  rw [isValidBasketCount_iff_dvd_and_triangular, triangular_le_iff_le_pearBound]

end Papers.arxiv_2604_18619
