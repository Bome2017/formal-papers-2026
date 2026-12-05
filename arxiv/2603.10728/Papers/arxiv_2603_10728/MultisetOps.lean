module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.Defs

/-!
# Integer Multiset Combinatorics and Step-2 Intervals

Formalization of the integer multiset operations and step-2 arithmetic-progression intervals from
Section 3 (through Lemma 4) of Mario DeFranco, *On the leading and penultimate leading coefficients
for NRS(2) applied to a cubic polynomial* (`arXiv:2603.10728`), inside `Papers.«arxiv-2603.10728»`.

In the paper's notation, finite multisets of integers (`Multiset ℤ`) are equipped with Minkowski
addition `M₁ + M₂` (`Papers.«arxiv-2603.10728».minkowskiAdd`), shift operators `S_i(M) = M + {i}`
(`Papers.«arxiv-2603.10728».multisetShift`), additive multiset union `M₁ ∪ M₂` (which corresponds
directly to `Multiset` addition `+` in Lean), and step-2 arithmetic intervals `[a, b]`
(`Papers.«arxiv-2603.10728».stepTwoInterval`). The non-negative integer multisets `MultiSets⁺` are
formalized as `Papers.«arxiv-2603.10728».IsNonnegMultiset`.

## Main declarations

* `Papers.«arxiv-2603.10728».isNonnegMultiset_zero`,
  `Papers.«arxiv-2603.10728».IsNonnegMultiset.add`,
  `Papers.«arxiv-2603.10728».isNonnegMultiset_add_iff`,
  `Papers.«arxiv-2603.10728».isNonnegMultiset_singleton`,
  `Papers.«arxiv-2603.10728».isNonnegMultiset_sum_iff`,
  `Papers.«arxiv-2603.10728».exists_map_natCast_of_isNonnegMultiset`: closure and `ℕ`-lift API for
  `Papers.«arxiv-2603.10728».IsNonnegMultiset`.
* `Papers.«arxiv-2603.10728».zero_minkowskiAdd`, `Papers.«arxiv-2603.10728».minkowskiAdd_zero`,
  `Papers.«arxiv-2603.10728».singleton_minkowskiAdd`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_singleton`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_add_left`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_add_right`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_sum_left`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_sum_right`,
  `Papers.«arxiv-2603.10728».minkowskiAdd_comm`, `Papers.«arxiv-2603.10728».minkowskiAdd_assoc`,
  `Papers.«arxiv-2603.10728».mem_minkowskiAdd`, `Papers.«arxiv-2603.10728».count_minkowskiAdd`:
  algebraic laws and convolution multiplicity formula for
  `Papers.«arxiv-2603.10728».minkowskiAdd`.
* `Papers.«arxiv-2603.10728».multisetShift_eq_map`,
  `Papers.«arxiv-2603.10728».multisetShift_zero_arg`,
  `Papers.«arxiv-2603.10728».multisetShift_zero`,
  `Papers.«arxiv-2603.10728».multisetShift_add`,
  `Papers.«arxiv-2603.10728».count_multisetShift`,
  `Papers.«arxiv-2603.10728».multisetShift_minkowskiAdd_left`,
  `Papers.«arxiv-2603.10728».multisetShift_minkowskiAdd_right`,
  `Papers.«arxiv-2603.10728».multisetShift_multisetShift`: map, count, and composition API for
  `Papers.«arxiv-2603.10728».multisetShift`.
* `Papers.«arxiv-2603.10728».stepTwoInterval_self`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_of_lt`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_of_not_even`,
  `Papers.«arxiv-2603.10728».mem_stepTwoInterval`,
  `Papers.«arxiv-2603.10728».nodup_stepTwoInterval`,
  `Papers.«arxiv-2603.10728».count_stepTwoInterval`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_neg_self`,
  `Papers.«arxiv-2603.10728».map_add_stepTwoInterval`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_minkowskiAdd_stepTwoInterval`: membership, nodup,
  count, symmetry, translation, and Minkowski-addition decomposition for
  `Papers.«arxiv-2603.10728».stepTwoInterval`.

## Source correspondence

* `NRS_2_d3_pen.tex`, Section 3 (`\label{s ms}`, lines 183–296):
  * Definition (lines 184–209): `Papers.«arxiv-2603.10728».IsNonnegMultiset`,
    `Papers.«arxiv-2603.10728».minkowskiAdd`, `Papers.«arxiv-2603.10728».count_minkowskiAdd`,
    `Papers.«arxiv-2603.10728».multisetShift`, `Papers.«arxiv-2603.10728».stepTwoInterval`.
  * Lemma 4 (`\label{l mn}`, `\eqref{add intervals}`):
    `Papers.«arxiv-2603.10728».stepTwoInterval_minkowskiAdd_stepTwoInterval` (making explicit the
    standing parity assumptions `Even (b₁ - a₁)` and `Even (b₂ - a₂)` from the definition of
    `[a, b]`).
-/

namespace Papers.arxiv_2603_10728

open Multiset

public section

section IsNonnegMultiset

/-- The empty multiset consists of nonnegative integers. -/
@[simp, grind .]
theorem isNonnegMultiset_zero : IsNonnegMultiset 0 := by
  simp [isNonnegMultiset_def]

/-- Nonnegativity of elements is preserved under multiset addition. -/
theorem IsNonnegMultiset.add {M₁ M₂ : Multiset ℤ}
    (h₁ : IsNonnegMultiset M₁) (h₂ : IsNonnegMultiset M₂) :
    IsNonnegMultiset (M₁ + M₂) := by
  rw [isNonnegMultiset_def] at h₁ h₂ ⊢
  intro i hi
  rcases mem_add.mp hi with hi₁ | hi₂
  · exact h₁ i hi₁
  · exact h₂ i hi₂

/-- A multiset sum `M₁ + M₂` consists of nonnegative integers iff both summands do. -/
theorem isNonnegMultiset_add_iff {M₁ M₂ : Multiset ℤ} :
    IsNonnegMultiset (M₁ + M₂) ↔ IsNonnegMultiset M₁ ∧ IsNonnegMultiset M₂ := by
  simp [isNonnegMultiset_def, or_imp, forall_and]

/-- A singleton integer multiset `{i}` is nonnegative iff `0 ≤ i`. -/
theorem isNonnegMultiset_singleton {i : ℤ} :
    IsNonnegMultiset ({i} : Multiset ℤ) ↔ 0 ≤ i := by
  simp [isNonnegMultiset_def]

/-- A multiset sum of integer multisets is nonnegative iff every summand is nonnegative. -/
theorem isNonnegMultiset_sum_iff {S : Multiset (Multiset ℤ)} :
    IsNonnegMultiset S.sum ↔ ∀ M ∈ S, IsNonnegMultiset M := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons M S ih => simp [isNonnegMultiset_add_iff, ih]

/-- Every nonnegative integer multiset lifts along `Nat.cast` to a multiset of natural numbers. -/
theorem exists_map_natCast_of_isNonnegMultiset {M : Multiset ℤ} (hM : IsNonnegMultiset M) :
    ∃ N : Multiset ℕ, N.map Nat.cast = M := by
  rw [isNonnegMultiset_def] at hM
  lift M to Multiset ℕ using hM
  exact ⟨M, rfl⟩

end IsNonnegMultiset

section MinkowskiAdd

/-- Minkowski addition with the empty multiset on the left yields `0`. -/
@[simp, grind =]
theorem zero_minkowskiAdd (M : Multiset ℤ) : minkowskiAdd 0 M = 0 := by
  simp [minkowskiAdd_def]

/-- Minkowski addition with the empty multiset on the right yields `0`. -/
@[simp, grind =]
theorem minkowskiAdd_zero (M : Multiset ℤ) : minkowskiAdd M 0 = 0 := by
  simp [minkowskiAdd_def]

/-- Minkowski addition with a singleton on the left translates every element by `a`. -/
@[simp, grind =]
theorem singleton_minkowskiAdd (a : ℤ) (M : Multiset ℤ) :
    minkowskiAdd {a} M = M.map fun b ↦ a + b := by
  simp [minkowskiAdd_def]

/-- Minkowski addition with a singleton on the right translates every element by `b`. -/
@[simp, grind =]
theorem minkowskiAdd_singleton (M : Multiset ℤ) (b : ℤ) :
    minkowskiAdd M {b} = M.map fun a ↦ a + b := by
  simp [minkowskiAdd_def]

/-- Left distributivity of `minkowskiAdd` over multiset addition `+`. -/
theorem minkowskiAdd_add_left (M₁ M₂ M₃ : Multiset ℤ) :
    minkowskiAdd (M₁ + M₂) M₃ = minkowskiAdd M₁ M₃ + minkowskiAdd M₂ M₃ := by
  simp [minkowskiAdd_def, add_bind]

/-- Right distributivity of `minkowskiAdd` over multiset addition `+`. -/
theorem minkowskiAdd_add_right (M₁ M₂ M₃ : Multiset ℤ) :
    minkowskiAdd M₁ (M₂ + M₃) = minkowskiAdd M₁ M₂ + minkowskiAdd M₁ M₃ := by
  simp [minkowskiAdd_def, bind_add]

/-- Distributivity of `minkowskiAdd` over a multiset sum on the left. -/
theorem minkowskiAdd_sum_left (S : Multiset (Multiset ℤ)) (M : Multiset ℤ) :
    minkowskiAdd S.sum M = (S.map fun N ↦ minkowskiAdd N M).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons N S ih => simp [minkowskiAdd_add_left, ih]

/-- Distributivity of `minkowskiAdd` over a multiset sum on the right. -/
theorem minkowskiAdd_sum_right (M : Multiset ℤ) (S : Multiset (Multiset ℤ)) :
    minkowskiAdd M S.sum = (S.map fun N ↦ minkowskiAdd M N).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons N S ih => simp [minkowskiAdd_add_right, ih]

/-- Commutativity of Minkowski addition on integer multisets. -/
theorem minkowskiAdd_comm (M₁ M₂ : Multiset ℤ) :
    minkowskiAdd M₁ M₂ = minkowskiAdd M₂ M₁ := by
  simp only [minkowskiAdd_def]
  rw [bind_map_comm]
  refine bind_congr fun b _ ↦ map_congr rfl fun a _ ↦ ?_
  exact add_comm a b

/-- Associativity of Minkowski addition on integer multisets. -/
theorem minkowskiAdd_assoc (M₁ M₂ M₃ : Multiset ℤ) :
    minkowskiAdd (minkowskiAdd M₁ M₂) M₃ = minkowskiAdd M₁ (minkowskiAdd M₂ M₃) := by
  simp only [minkowskiAdd_def, bind_assoc, bind_map, map_bind, map_map, Function.comp_def,
    add_assoc]

/-- Membership characterization for `minkowskiAdd`. -/
theorem mem_minkowskiAdd {M₁ M₂ : Multiset ℤ} {i : ℤ} :
    i ∈ minkowskiAdd M₁ M₂ ↔ ∃ a ∈ M₁, ∃ b ∈ M₂, a + b = i := by
  simp [minkowskiAdd_def]

/-- Convolution formula for multiplicities in `minkowskiAdd M₁ M₂`. -/
theorem count_minkowskiAdd (M₁ M₂ : Multiset ℤ) (i : ℤ) :
    (minkowskiAdd M₁ M₂).count i =
      ∑ k ∈ M₂.toFinset, M₁.count (i - k) * M₂.count k := by
  rw [minkowskiAdd_comm, minkowskiAdd_def, count_bind]
  have hmap :
      (M₂.map fun k ↦ (M₁.map fun a ↦ k + a).count i) =
        M₂.map fun k ↦ M₁.count (i - k) := by
    refine map_congr rfl fun k _ ↦ ?_
    have hinj : Function.Injective (fun a : ℤ ↦ k + a) := add_right_injective k
    have hi : i = k + (i - k) := by omega
    conv_lhs => rw [hi]
    exact count_map_eq_count' (fun a : ℤ ↦ k + a) M₁ hinj (i - k)
  rw [hmap, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.nsmul_eq_mul, mul_comm]

end MinkowskiAdd

section MultisetShift

/-- Shifting a multiset by `i` is mapping `(· + i)`. -/
@[grind =]
theorem multisetShift_eq_map (i : ℤ) (M : Multiset ℤ) :
    multisetShift i M = M.map fun a ↦ a + i := by
  simp [multisetShift_def]

/-- Shifting by `0` is the identity on integer multisets. -/
theorem multisetShift_zero_arg (M : Multiset ℤ) :
    multisetShift 0 M = M := by
  simp [multisetShift_eq_map]

/-- Shifting the empty multiset yields the empty multiset. -/
@[simp, grind =]
theorem multisetShift_zero (i : ℤ) : multisetShift i 0 = 0 := by
  simp [multisetShift_def]

/-- `multisetShift i` distributes over multiset addition `+`. -/
theorem multisetShift_add (i : ℤ) (M₁ M₂ : Multiset ℤ) :
    multisetShift i (M₁ + M₂) = multisetShift i M₁ + multisetShift i M₂ := by
  simp [multisetShift_def]

/-- Multiplicity of `k` in `multisetShift i M`. -/
@[simp, grind =]
theorem count_multisetShift (i : ℤ) (M : Multiset ℤ) (k : ℤ) :
    (multisetShift i M).count k = M.count (k - i) := by
  rw [multisetShift_eq_map]
  have hinj : Function.Injective (fun a : ℤ ↦ a + i) := add_left_injective i
  have hk : k = (k - i) + i := by omega
  conv_lhs => rw [hk]
  exact count_map_eq_count' (fun a : ℤ ↦ a + i) M hinj (k - i)

/-- Shifting a Minkowski sum is equivalent to shifting the left summand. -/
theorem multisetShift_minkowskiAdd_left (i : ℤ) (M₁ M₂ : Multiset ℤ) :
    multisetShift i (minkowskiAdd M₁ M₂) = minkowskiAdd (multisetShift i M₁) M₂ := by
  simp only [multisetShift_def, minkowskiAdd_assoc]
  rw [minkowskiAdd_comm M₂ {i}]

/-- Shifting a Minkowski sum is equivalent to shifting the right summand. -/
theorem multisetShift_minkowskiAdd_right (i : ℤ) (M₁ M₂ : Multiset ℤ) :
    multisetShift i (minkowskiAdd M₁ M₂) = minkowskiAdd M₁ (multisetShift i M₂) := by
  simp only [multisetShift_def, minkowskiAdd_assoc]

/-- Composition of two shift operators adds the shift parameters. -/
theorem multisetShift_multisetShift (i j : ℤ) (M : Multiset ℤ) :
    multisetShift i (multisetShift j M) = multisetShift (i + j) M := by
  simp only [multisetShift_eq_map, map_map, Function.comp_def, add_assoc, add_comm j i]

end MultisetShift

section StepTwoInterval

/-- A degenerate step-2 interval `[a, a]` equals the singleton `{a}`. -/
@[simp, grind =]
theorem stepTwoInterval_self (a : ℤ) : stepTwoInterval a a = {a} := by
  simp [stepTwoInterval_def]

/-- When `b < a`, `stepTwoInterval a b` is empty. -/
theorem stepTwoInterval_of_lt {a b : ℤ} (h : b < a) : stepTwoInterval a b = 0 := by
  simp [stepTwoInterval_def, h.not_ge]

/-- When `b - a` is not even, `stepTwoInterval a b` is empty. -/
theorem stepTwoInterval_of_not_even {a b : ℤ} (h : ¬ Even (b - a)) : stepTwoInterval a b = 0 := by
  simp [stepTwoInterval_def, h]

/-- Membership characterization for `stepTwoInterval a b`. -/
theorem mem_stepTwoInterval {a b x : ℤ} :
    x ∈ stepTwoInterval a b ↔ a ≤ x ∧ x ≤ b ∧ Even (x - a) ∧ Even (b - a) := by
  rw [stepTwoInterval_def]
  split_ifs with h
  · rcases h with ⟨hab, he⟩
    have he' : Even (b - a) := he
    rw [Int.even_iff] at he
    simp only [mem_map, mem_range, Int.even_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨by omega, ?_, by omega, he⟩
      have hdiv : ((b - a).toNat / 2 : ℤ) * 2 ≤ b - a := by omega
      omega
    · rintro ⟨hax, hxb, hex, _⟩
      refine ⟨(x - a).toNat / 2, ?_, ?_⟩ <;> omega
  · constructor
    · simp
    · rintro ⟨hax, hxb, _, he⟩
      exact (h ⟨le_trans hax hxb, he⟩).elim

/-- Every `stepTwoInterval a b` is duplicate-free. -/
theorem nodup_stepTwoInterval (a b : ℤ) : (stepTwoInterval a b).Nodup := by
  rw [stepTwoInterval_def]
  split_ifs
  · refine (nodup_range _).map ?_
    intro j₁ j₂ hj
    dsimp only at hj
    omega
  · exact nodup_zero

/-- Multiplicity of `x` in `stepTwoInterval a b`. -/
theorem count_stepTwoInterval (a b x : ℤ) :
    (stepTwoInterval a b).count x =
      if a ≤ x ∧ x ≤ b ∧ Even (x - a) ∧ Even (b - a) then 1 else 0 := by
  classical
  simp only [count_eq_of_nodup (nodup_stepTwoInterval a b), mem_stepTwoInterval]

/-- Negating the elements of `[a, b]` yields `[-b, -a]`. -/
theorem stepTwoInterval_neg_self (a b : ℤ) :
    (stepTwoInterval a b).map (fun x ↦ -x) = stepTwoInterval (-b) (-a) := by
  have hnodup : ((stepTwoInterval a b).map fun x ↦ -x).Nodup :=
    (nodup_stepTwoInterval a b).map neg_injective
  ext x
  rw [count_eq_of_nodup hnodup, count_eq_of_nodup (nodup_stepTwoInterval (-b) (-a))]
  have hiff :
      x ∈ (stepTwoInterval a b).map (fun x ↦ -x) ↔ x ∈ stepTwoInterval (-b) (-a) := by
    simp only [mem_map, mem_stepTwoInterval, Int.even_iff]
    constructor
    · rintro ⟨y, ⟨hay, hyb, he1, he2⟩, rfl⟩
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> omega
    · rintro ⟨hbx, hxa, he1, he2⟩
      refine ⟨-x, ⟨by omega, by omega, ?_, ?_⟩, neg_neg x⟩ <;> omega
  by_cases hx : x ∈ stepTwoInterval (-b) (-a)
  · simp [hx, hiff.mpr hx]
  · simp [hx, mt hiff.mp hx]

/-- Translating every element of `[a, b]` by `m` yields `[m + a, m + b]`. -/
theorem map_add_stepTwoInterval (m a b : ℤ) :
    (stepTwoInterval a b).map (fun x ↦ m + x) = stepTwoInterval (m + a) (m + b) := by
  have hnodup : ((stepTwoInterval a b).map fun x ↦ m + x).Nodup :=
    (nodup_stepTwoInterval a b).map (add_right_injective m)
  ext x
  rw [count_eq_of_nodup hnodup, count_eq_of_nodup (nodup_stepTwoInterval (m + a) (m + b))]
  have hiff :
      x ∈ (stepTwoInterval a b).map (fun x ↦ m + x) ↔ x ∈ stepTwoInterval (m + a) (m + b) := by
    simp only [mem_map, mem_stepTwoInterval, Int.even_iff]
    constructor
    · rintro ⟨y, ⟨hay, hyb, he1, he2⟩, rfl⟩
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> omega
    · rintro ⟨hax, hxb, he1, he2⟩
      refine ⟨x - m, ⟨by omega, by omega, ?_, ?_⟩, by omega⟩ <;> omega
  by_cases hx : x ∈ stepTwoInterval (m + a) (m + b)
  · simp [hx, hiff.mpr hx]
  · simp [hx, mt hiff.mp hx]

private theorem sum_map_range_ite_mem_ico (N A B : ℕ) :
    ((Multiset.range N).map fun i ↦ if A ≤ i ∧ i < B then 1 else 0).sum = min N B - A := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range_succ, map_cons, sum_cons, ih]
    split_ifs <;> omega

private theorem count_stepTwoInterval_add_right_map (a₁ a₂ b₂ x : ℤ) (k : ℕ)
    (p : ℕ) (hx : x = a₁ + a₂ + 2 * (k : ℤ)) :
    ((Multiset.range ((b₂ - a₂).toNat / 2 + 1)).map
      fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))).count x =
      if p ≤ k ∧ k ≤ p + (b₂ - a₂).toNat / 2 then 1 else 0 := by
  set n := (b₂ - a₂).toNat / 2
  have hinj : Function.Injective (fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))) := by
    intro q₁ q₂ hq
    dsimp only at hq
    omega
  have hnodup :
      ((Multiset.range (n + 1)).map
        fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))).Nodup :=
    (nodup_range _).map hinj
  rw [count_eq_of_nodup hnodup]
  have hmem :
      (x ∈ (Multiset.range (n + 1)).map
        fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))) ↔
        p ≤ k ∧ k ≤ p + n := by
    simp only [mem_map, mem_range]
    constructor
    · rintro ⟨q, hq, hqx⟩
      omega
    · rintro ⟨hpk, hkn⟩
      refine ⟨k - p, by omega, by omega⟩
  simp only [hmem]

/-- Minkowski sum decomposition for two step-2 integer intervals `[a₁, b₁]` and `[a₂, b₂]`:
`[a₁, b₁] + [a₂, b₂] = ⋃_{j = 0}^{\min(b₁ - a₁, b₂ - a₂) / 2} [a₁ + a₂ + 2j, b₁ + b₂ - 2j]`. -/
theorem stepTwoInterval_minkowskiAdd_stepTwoInterval {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ≤ b₁) (he₁ : Even (b₁ - a₁)) (h₂ : a₂ ≤ b₂) (he₂ : Even (b₂ - a₂)) :
    minkowskiAdd (stepTwoInterval a₁ b₁) (stepTwoInterval a₂ b₂) =
      ((Multiset.range (min (b₁ - a₁).toNat (b₂ - a₂).toNat / 2 + 1)).map
        fun j : ℕ ↦
          stepTwoInterval (a₁ + a₂ + 2 * (j : ℤ)) (b₁ + b₂ - 2 * (j : ℤ))).sum := by
  set m := (b₁ - a₁).toNat / 2
  set n := (b₂ - a₂).toNat / 2
  have he₁' : b₁ - a₁ = 2 * (m : ℤ) := by
    rw [Int.even_iff] at he₁
    omega
  have he₂' : b₂ - a₂ = 2 * (n : ℤ) := by
    rw [Int.even_iff] at he₂
    omega
  have hmin : min (b₁ - a₁).toNat (b₂ - a₂).toNat / 2 = min m n := by omega
  rw [hmin]
  ext x
  have hlhs_form : stepTwoInterval a₁ b₁ =
      (Multiset.range (m + 1)).map fun p : ℕ ↦ a₁ + 2 * (p : ℤ) := by
    simp [stepTwoInterval_def, h₁, he₁, m]
  have hrhs_form : stepTwoInterval a₂ b₂ =
      (Multiset.range (n + 1)).map fun q : ℕ ↦ a₂ + 2 * (q : ℤ) := by
    simp [stepTwoInterval_def, h₂, he₂, n]
  rw [hlhs_form, hrhs_form, minkowskiAdd_def, bind_map, count_bind, count_sum]
  simp only [map_map, Function.comp_def]
  by_cases hx : a₁ + a₂ ≤ x ∧ Even (x - (a₁ + a₂))
  · rcases hx with ⟨hax, hex⟩
    rw [Int.even_iff] at hex
    set k := (x - (a₁ + a₂)).toNat / 2
    have hkx : x = a₁ + a₂ + 2 * (k : ℤ) := by omega
    have hlhs_map :
        ((Multiset.range (m + 1)).map fun p : ℕ ↦
          ((Multiset.range (n + 1)).map
            fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))).count x) =
          (Multiset.range (m + 1)).map
            fun p : ℕ ↦ if p ≤ k ∧ k ≤ p + n then 1 else 0 := by
      refine map_congr rfl fun p _ ↦ ?_
      exact count_stepTwoInterval_add_right_map a₁ a₂ b₂ x k p hkx
    have hrhs_map :
        ((Multiset.range (min m n + 1)).map fun j : ℕ ↦
          (stepTwoInterval (a₁ + a₂ + 2 * (j : ℤ)) (b₁ + b₂ - 2 * (j : ℤ))).count x) =
          (Multiset.range (min m n + 1)).map
            fun j : ℕ ↦ if j ≤ k ∧ k + j ≤ m + n then 1 else 0 := by
      refine map_congr rfl fun j _ ↦ ?_
      rw [count_stepTwoInterval]
      have hcond :
          (a₁ + a₂ + 2 * (j : ℤ) ≤ x ∧ x ≤ b₁ + b₂ - 2 * (j : ℤ) ∧
              Even (x - (a₁ + a₂ + 2 * (j : ℤ))) ∧
              Even (b₁ + b₂ - 2 * (j : ℤ) - (a₁ + a₂ + 2 * (j : ℤ)))) ↔
            j ≤ k ∧ k + j ≤ m + n := by
        simp only [Int.even_iff]
        omega
      simp only [hcond]
    rw [hlhs_map, hrhs_map]
    by_cases hk : k ≤ m + n
    · have hlhs_ico :
          ((Multiset.range (m + 1)).map
            fun p : ℕ ↦ if p ≤ k ∧ k ≤ p + n then 1 else 0) =
            (Multiset.range (m + 1)).map
              fun p : ℕ ↦ if k - n ≤ p ∧ p < k + 1 then 1 else 0 := by
        refine map_congr rfl fun p _ ↦ ?_
        have hp : (p ≤ k ∧ k ≤ p + n) ↔ (k - n ≤ p ∧ p < k + 1) := by omega
        simp only [hp]
      have hrhs_ico :
          ((Multiset.range (min m n + 1)).map
            fun j : ℕ ↦ if j ≤ k ∧ k + j ≤ m + n then 1 else 0) =
            (Multiset.range (min m n + 1)).map
              fun j : ℕ ↦ if 0 ≤ j ∧ j < min k (m + n - k) + 1 then 1 else 0 := by
        refine map_congr rfl fun j _ ↦ ?_
        have hj : (j ≤ k ∧ k + j ≤ m + n) ↔ (0 ≤ j ∧ j < min k (m + n - k) + 1) := by omega
        simp only [hj]
      rw [hlhs_ico, hrhs_ico, sum_map_range_ite_mem_ico, sum_map_range_ite_mem_ico]
      omega
    · have hlhs_zero :
          ((Multiset.range (m + 1)).map
            fun p : ℕ ↦ if p ≤ k ∧ k ≤ p + n then 1 else 0) =
            (Multiset.range (m + 1)).map fun _ ↦ 0 := by
        refine map_congr rfl fun p hp ↦ ?_
        rw [mem_range] at hp
        have : ¬ (p ≤ k ∧ k ≤ p + n) := by omega
        simp only [this, ↓reduceIte]
      have hrhs_zero :
          ((Multiset.range (min m n + 1)).map
            fun j : ℕ ↦ if j ≤ k ∧ k + j ≤ m + n then 1 else 0) =
            (Multiset.range (min m n + 1)).map fun _ ↦ 0 := by
        refine map_congr rfl fun j _ ↦ ?_
        have : ¬ (j ≤ k ∧ k + j ≤ m + n) := by omega
        simp only [this, ↓reduceIte]
      rw [hlhs_zero, hrhs_zero]
      simp
  · have hlhs_zero :
        ((Multiset.range (m + 1)).map fun p : ℕ ↦
          ((Multiset.range (n + 1)).map
            fun q : ℕ ↦ a₁ + 2 * (p : ℤ) + (a₂ + 2 * (q : ℤ))).count x) =
          (Multiset.range (m + 1)).map fun _ ↦ 0 := by
      refine map_congr rfl fun p _ ↦ ?_
      rw [count_eq_zero, mem_map]
      rintro ⟨q, _, hqx⟩
      apply hx
      refine ⟨by omega, ?_⟩
      rw [Int.even_iff]
      omega
    have hrhs_zero :
        ((Multiset.range (min m n + 1)).map fun j : ℕ ↦
          (stepTwoInterval (a₁ + a₂ + 2 * (j : ℤ)) (b₁ + b₂ - 2 * (j : ℤ))).count x) =
          (Multiset.range (min m n + 1)).map fun _ ↦ 0 := by
      refine map_congr rfl fun j _ ↦ ?_
      rw [count_eq_zero, mem_stepTwoInterval]
      rintro ⟨hax, _, hej, _⟩
      apply hx
      refine ⟨by omega, ?_⟩
      rw [Int.even_iff] at hej ⊢
      omega
    rw [hlhs_zero, hrhs_zero]
    simp

end StepTwoInterval

end

end Papers.arxiv_2603_10728
