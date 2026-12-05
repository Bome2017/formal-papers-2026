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
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.Combinatorics.Additive.NathansonSarkozy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Range of Sumset Sizes and Missing Sumset Sizes

Formalization of Sections 5 and 6 of Melvyn B. Nathanson, *Diversity, equity, and inclusion for
problems in additive number theory* (`arXiv:2603.15556`, compiled lines 437–589): iterated and
restricted sumsets, general commutative-semigroup ranges, the elementary integer cardinality
enclosure with arithmetic-progression and $B_h$-set endpoint realizations, three-fold sumset
ranges, Nathanson's first missing sumset size, Schinina's missing interval, and Rajagopal's
asymptotic range theorem together with the `ℓ = 1` vs `ℓ = 0` statement discrepancy in the source.

## Main declarations

* Semigroup & tuple API: `set_pnatSumset_finite`, `mem_pnatSumset_iff_exists_tuple`,
  `mem_restrictedSumset_iff_exists_injective`, `pnatSumset_image_addHom`,
  `mem_sumsetSizeSet_iff_nsmul`, `card_pnatSumset_le_choose`, `sumsetSizeSet_subset_Iic_choose`,
  `sumsetSizeSet_mono_of_injective`, `sumsetSizeSet_congr_addEquiv`.
* Elementary estimate & endpoints: `eq1_elementary_estimate`, `card_pnatSumset_arithProg_int`,
  `lower_bound_mem_sumsetSizeSet`, `card_pnatSumset_geomProg_nat`, `upper_bound_mem_sumsetSizeSet`,
  `sumsetSizeSet_int_finite`.
* Missing sumset sizes: `sumsetSizeSet_three_three_subset`,
  `eight_not_mem_sumsetSizeSet_three_three`, `theorem4_sumsetSizeSet_three_three`,
  `theorem5_missing_3k_sub_one`, `theorem5_subset`, `theorem5_rajagopal_three`,
  `theorem6_nathanson_missing_first`, `theorem6_not_interval`, `theorem7_schinina_missing_interval`,
  `theorem7_schinina_missing_interval_nonempty`.
* Asymptotic blocks & repair: `printedDelta`, `printedDelta_subset_rajagopalMissingSet`,
  `printedDelta_three`, `rajagopalMissingSet_three`,
  `rajagopalMissingSet_eq_schinina_union_printedDelta`, `theorem8_part1_printed`,
  `theorem8_part2_printed_witness_not_mem`, `theorem8_part2_printed_ne`,
  `theorem8_part2_printed_counterexample`, `theorem8_part2_printed_counterexample_three_three`,
  `theorem8_repaired`.

## Source correspondence

Corresponds to compiled lines 437–589 of `arXiv:2603.15556` (source file
`Diversity,_equity,_and_inclusion_for_problems_in_additive_number_theory.tex`):
* Section 5 (lines 437–481): `hA`, `\widehat{hA}`, finiteness, Equation (1)
  (`\label{DEI:elementaryEstimate}`, lines 468–470) with AP and $B_h$-set endpoint realizations
  (lines 471–472), and the general commutative semigroup/group range `\mcr_X(h,k)` (lines 476–480).
* Section 6 (lines 484–589): Theorem 4 [Nathanson 2025a] (lines 502–506), Theorem 5 [Rajagopal
  2025] (lines 510–515, unconditional partial results plus full equality conditional on
  `Finset.RajagopalThreeFoldRange`), Theorem 6 [Nathanson 2025a] (lines 528–540, generalizing
  `k ≥ 3` to all `k : ℕ+`, plus `theorem6_not_interval` requiring both `3 ≤ h` and `3 ≤ k`),
  Theorem 7 [Schinina 2025] (lines 552–561, generalizing `h ≥ 3` to all `h : ℕ+`, plus
  `theorem7_schinina_missing_interval_nonempty` for `3 ≤ h, k`), and Theorem 8 [Rajagopal 2025]
  (lines 566–583, including the `ℓ = 1` counterexample and `ℓ = 0` repair conditional on
  `Finset.RajagopalAsymptoticRange`).

## Formalization Notes

In `arXiv:2603.15556` (Section 6, Theorem 8, line 573), the union defining `\Delta_{h,k}` starts
at `\ell = 1` rather than `\ell = 0`, omitting the `\ell = 0` Schinina block `[hk - h + 2, hk - 1]`.
Part 1 still holds since `printedDelta h k ⊆ Finset.rajagopalMissingSet h k`
(`theorem8_part1_printed`), whereas Part 2 fails unconditionally for every `h ≥ 3` and every
`k ≥ 3`, witnessed by `hk - h + 2` (`theorem8_part2_printed_witness_not_mem`,
`theorem8_part2_printed_counterexample`) and concretely by `t = 8` at `h = k = 3`
(`theorem8_part2_printed_counterexample_three_three`). Starting the union at `\ell = 0` via
`Finset.rajagopalMissingSet` restores the intended statement (`theorem8_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2603_15556

open scoped BigOperators Pointwise

/-! ### 1. Iterated and restricted sumsets and general semigroup ranges -/

section SemigroupRanges

/-- Any `h`-fold iterated sumset of a finite subset of an additive commutative semigroup is
finite. -/
theorem set_pnatSumset_finite {X : Type*} [AddCommSemigroup X] (h : ℕ+) {S : Set X}
    (hS : S.Finite) : (Set.pnatSumset h S).Finite := by
  induction h using PNat.recOn with
  | one => simpa using hS
  | succ n ih => rw [Set.pnatSumset_succ]; exact ih.add hS

private lemma mem_nsmul_iff_exists_tuple {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (n : ℕ) (A : Finset X) (x : X) :
    x ∈ n • A ↔ ∃ a : Fin n → X, (∀ i, a i ∈ A) ∧ ∑ i, a i = x := by
  induction n generalizing x with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hx.symm⟩, fun ⟨_, _, hx⟩ ↦ hx.symm⟩
  | succ m ih =>
    rw [succ_nsmul, Finset.mem_add]
    refine ⟨fun ⟨y, hy, b, hb, hxy⟩ ↦ ?_, fun ⟨a, ha, hax⟩ ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (ih y).mp hy
      exact ⟨Fin.snoc a b, fun i ↦ Fin.lastCases (by simpa using hb)
        (fun j ↦ by simpa using ha j) i, by simp [Fin.sum_univ_castSucc, hxy]⟩
    · exact ⟨∑ i : Fin m, a i.castSucc, (ih _).mpr ⟨fun i ↦ a i.castSucc, fun i ↦ ha _, rfl⟩,
        a (Fin.last m), ha _, by rw [← Fin.sum_univ_castSucc a, hax]⟩

/-- An element belongs to the `h`-fold iterated sumset of `A` in an additive commutative monoid
if and only if it is the sum of an `h`-tuple of elements of `A`. -/
theorem mem_pnatSumset_iff_exists_tuple {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) (A : Finset X) (x : X) :
    x ∈ Finset.pnatSumset h A ↔ ∃ a : Fin h → X, (∀ i, a i ∈ A) ∧ ∑ i, a i = x := by
  rw [Finset.pnatSumset_eq_nsmul, mem_nsmul_iff_exists_tuple]

/-- An element belongs to the `h`-fold restricted sumset of `A` in an additive commutative monoid
if and only if it is the sum of `h` pairwise distinct elements of `A`. -/
theorem mem_restrictedSumset_iff_exists_injective {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) (A : Finset X) (x : X) :
    x ∈ Finset.restrictedSumset h A ↔
      ∃ a : Fin h → X, (∀ i, a i ∈ A) ∧ Function.Injective a ∧ ∑ i, a i = x := by
  rw [Finset.restrictedSumset_eq_image_sum, Finset.mem_image]
  refine ⟨fun ⟨S, hS, hSx⟩ ↦ ?_, fun ⟨a, ha, hinj, hax⟩ ↦ ?_⟩
  · obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.mp hS
    let e : Fin h ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨fun i ↦ (e i : X), fun i ↦ hSA (e i).2, Subtype.val_injective.comp e.injective, ?_⟩
    rw [Fintype.sum_equiv e _ (fun s : S ↦ (s : X)) (fun _ ↦ rfl),
      Finset.sum_coe_sort S (fun s ↦ s), hSx]
  · refine ⟨Finset.univ.image a, Finset.mem_powersetCard.mpr ⟨fun y hy ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ha i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij), hax]

/-- Iterated finite semigroup sumsets commute with images under additive semigroup homomorphisms. -/
theorem pnatSumset_image_addHom {X Y : Type*} [AddCommSemigroup X] [DecidableEq X]
    [AddCommSemigroup Y] [DecidableEq Y] (f : X →ₙ+ Y) (h : ℕ+) (A : Finset X) :
    (Finset.pnatSumset h A).image f = Finset.pnatSumset h (A.image f) := by
  induction h using PNat.recOn with
  | one => simp
  | succ n ih =>
    rw [Finset.pnatSumset_succ, Finset.pnatSumset_succ, ← ih]; ext y
    simp only [Finset.mem_image, Finset.mem_add]
    exact ⟨fun ⟨_, ⟨u, hu, v, hv, rfl⟩, hy⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩,
        by rw [← map_add f u v, hy]⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨u + v, ⟨u, hu, v, hv, rfl⟩,
        by rw [map_add f u v, hy]⟩⟩

/-- In an additive commutative monoid, membership in `Finset.sumsetSizeSet X h k` is expressed
directly via iterated pointwise scalar multiplication `(h : ℕ) • A`. -/
theorem mem_sumsetSizeSet_iff_nsmul {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {h : ℕ+} {k t : ℕ} :
    t ∈ Finset.sumsetSizeSet X h k ↔ ∃ A : Finset X, A.card = k ∧ ((h : ℕ) • A).card = t := by
  rw [Finset.mem_sumsetSizeSet_iff]
  exact exists_congr fun A ↦ and_congr_right fun _ ↦ by rw [Finset.pnatSumset_eq_nsmul]

/-- In any additive commutative semigroup, the `h`-fold sumset of a finite set `A` has cardinality
at most `Nat.choose (A.card + h - 1) h`. -/
theorem card_pnatSumset_le_choose {X : Type*} [AddCommSemigroup X] [DecidableEq X]
    (h : ℕ+) (A : Finset X) :
    (Finset.pnatSumset h A).card ≤ Nat.choose (A.card + (h : ℕ) - 1) h := by
  let emb : X →ₙ+ WithZero X := ⟨WithZero.coe, fun _ _ ↦ rfl⟩
  have hinj : Function.Injective emb := WithZero.coe_injective
  have h1 : (Finset.pnatSumset h A).card = (Finset.pnatSumset h (A.image emb)).card := by
    rw [← pnatSumset_image_addHom emb h A, Finset.card_image_of_injective _ hinj]
  rw [h1, Finset.pnatSumset_eq_nsmul]
  simpa [Finset.card_image_of_injective _ hinj] using
    Finset.card_nsmul_le_choose (A.image emb) (h : ℕ)

/-- Every `h`-fold sumset size of a `k`-element subset of an additive commutative semigroup is at
most `Nat.choose (h + k - 1) h`. -/
theorem sumsetSizeSet_subset_Iic_choose (X : Type*) [AddCommSemigroup X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) :
    Finset.sumsetSizeSet X h k ⊆ Set.Iic (Nat.choose ((h : ℕ) + k - 1) h) := fun _ ht ↦ by
  obtain ⟨A, hcard, rfl⟩ := Finset.mem_sumsetSizeSet_iff.mp ht
  simpa [hcard, add_comm] using card_pnatSumset_le_choose h A

/-- An injective additive semigroup homomorphism induces an inclusion of sumset-size sets. -/
theorem sumsetSizeSet_mono_of_injective {X Y : Type*} [AddCommSemigroup X] [DecidableEq X]
    [AddCommSemigroup Y] [DecidableEq Y] {f : X →ₙ+ Y} (hf : Function.Injective f)
    (h : ℕ+) (k : ℕ) :
    Finset.sumsetSizeSet X h k ⊆ Finset.sumsetSizeSet Y h k := fun _ ht ↦ by
  obtain ⟨A, hcard, rfl⟩ := Finset.mem_sumsetSizeSet_iff.mp ht
  exact Finset.mem_sumsetSizeSet_iff.mpr ⟨A.image f,
    by rw [Finset.card_image_of_injective _ hf, hcard],
    by rw [← pnatSumset_image_addHom f h A, Finset.card_image_of_injective _ hf]⟩

/-- Isomorphic additive commutative semigroups have identical sumset-size sets. -/
theorem sumsetSizeSet_congr_addEquiv {X Y : Type*} [AddCommSemigroup X] [DecidableEq X]
    [AddCommSemigroup Y] [DecidableEq Y] (e : X ≃+ Y) (h : ℕ+) (k : ℕ) :
    Finset.sumsetSizeSet X h k = Finset.sumsetSizeSet Y h k :=
  Set.Subset.antisymm
    (sumsetSizeSet_mono_of_injective (f := e.toAddHom) e.injective h k)
    (sumsetSizeSet_mono_of_injective (f := e.symm.toAddHom) e.symm.injective h k)

end SemigroupRanges

/-! ### 2. Elementary integer estimate and endpoint realizations -/

section ElementaryEstimate

/-- Elementary lower and upper cardinality bounds for `h`-fold sumsets of `k`-element integer
sets. -/
theorem eq1_elementary_estimate (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    Finset.sumsetSizeSet ℤ h k ⊆
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) :=
  Finset.sumsetSizeSet_int_subset_Icc h hk

private lemma nsmul_image_arithProg (a d : ℤ) (k n : ℕ) :
    n • ((Finset.range k).image fun i : ℕ ↦ a + (i : ℤ) * d) =
      (n • Finset.range k).image fun i : ℕ ↦ (n : ℤ) * a + (i : ℤ) * d := by
  induction n with
  | zero => ext x; simp [Finset.mem_zero]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [Finset.mem_add, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩ ↦
        ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [← hEq]; push_cast; ring⟩,
      fun ⟨_, ⟨u, hu, v, hv, rfl⟩, hEq⟩ ↦
        ⟨(m : ℤ) * a + (u : ℤ) * d, ⟨u, hu, rfl⟩, a + (v : ℤ) * d, ⟨v, hv, rfl⟩,
          by rw [← hEq]; push_cast; ring⟩⟩

/-- Every `k`-term integer arithmetic progression (`k ≥ 1`, `d ≠ 0`) has `h`-fold sumset of exact
cardinality `h * (k - 1) + 1`. -/
theorem card_pnatSumset_arithProg_int {a d : ℤ} (hd : d ≠ 0) {k : ℕ} (hk : 1 ≤ k) (h : ℕ+) :
    (Finset.pnatSumset h ((Finset.range k).image fun i : ℕ ↦ a + (i : ℤ) * d)).card =
      (h : ℕ) * (k - 1) + 1 := by
  rw [Finset.pnatSumset_eq_nsmul, nsmul_image_arithProg, Finset.card_image_of_injective]
  · rw [show Finset.range k = Finset.Icc 0 (k - 1) by
        ext n; simp only [Finset.mem_range, Finset.mem_Icc]; omega,
      Finset.nsmul_Icc_nat (Nat.zero_le _), mul_zero, Nat.card_Icc, Nat.sub_zero]
  · intro i j hij
    rcases mul_eq_zero.mp (by linarith : ((i : ℤ) - (j : ℤ)) * d = 0) with _ | hd0
    · omega
    · exact (hd hd0).elim

/-- The elementary lower bound `h * (k - 1) + 1` belongs to `Finset.sumsetSizeSet ℤ h k` for all
`h : ℕ+` and `k ≥ 1`, witnessed by a `k`-term arithmetic progression. -/
theorem lower_bound_mem_sumsetSizeSet (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    (h : ℕ) * (k - 1) + 1 ∈ Finset.sumsetSizeSet ℤ h k :=
  Finset.mem_sumsetSizeSet_iff.mpr
    ⟨(Finset.range k).image (fun i : ℕ ↦ (0 : ℤ) + (i : ℤ) * 1),
      by rw [Finset.card_image_of_injective _ (fun i j hij ↦ by omega), Finset.card_range],
      card_pnatSumset_arithProg_int one_ne_zero hk h⟩

private lemma multiset_map_sum_eq_sum_count {k : ℕ} (s : Multiset (Fin k)) (f : Fin k → ℕ) :
    (s.map f).sum = ∑ i : Fin k, s.count i * f i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit : ∑ i : Fin k, (a ::ₘ t).count i * f i =
        ∑ i : Fin k, (t.count i * f i + if i = a then f i else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Multiset.count_cons]; split_ifs with hia <;> [subst hia; skip] <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a f]; simp [add_comm]

private lemma sum_mul_pow_injective {b : ℕ} (hb : 2 ≤ b) :
    ∀ {k : ℕ} {c₁ c₂ : Fin k → ℕ},
      (∀ i, c₁ i < b) → (∀ i, c₂ i < b) →
      (∑ i : Fin k, c₁ i * b ^ (i : ℕ)) = ∑ i : Fin k, c₂ i * b ^ (i : ℕ) → c₁ = c₂ := by
  intro k; induction k with
  | zero => intro _ _ _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro c₁ c₂ h₁ h₂ hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hfac : ∀ c : Fin (n + 1) → ℕ,
        ∑ i : Fin n, c i.succ * b ^ (i.succ : ℕ) = b * ∑ i : Fin n, c i.succ * b ^ (i : ℕ) :=
      fun c ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.val_succ, pow_succ]
        ring
    simp only [Fin.val_zero, pow_zero, mul_one, hfac] at hsum
    have h0 : c₁ 0 = c₂ 0 := by
      have hmod := congrArg (· % b) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hmod
    have htail := ih (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ)
      (Nat.mul_left_cancel (by omega : 0 < b) (Nat.add_left_cancel (h0 ▸ hsum)))
    exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- The base-`(h + 1)` geometric set `{1, h + 1, ..., (h + 1)^(k - 1)}` in `ℕ` is a `B_h`-set of
cardinality `k`, whose `h`-fold sumset attains the maximum cardinality `Nat.choose (h + k - 1) h`.
-/
theorem card_pnatSumset_geomProg_nat (h : ℕ+) (k : ℕ) :
    ((Finset.range k).image fun i : ℕ ↦ ((h : ℕ) + 1) ^ i).card = k ∧
      (Finset.pnatSumset h ((Finset.range k).image fun i : ℕ ↦ ((h : ℕ) + 1) ^ i)).card =
        Nat.choose ((h : ℕ) + k - 1) h := by
  set b : ℕ := (h : ℕ) + 1
  have hb : 2 ≤ b := by have := h.pos; omega
  set A : Finset ℕ := (Finset.range k).image fun i : ℕ ↦ b ^ i
  have hpow_inj : Function.Injective fun i : ℕ ↦ b ^ i :=
    StrictMono.injective fun _ _ hij ↦ Nat.pow_lt_pow_right (by omega : 1 < b) hij
  have hcardA : A.card = k := by rw [Finset.card_image_of_injective _ hpow_inj, Finset.card_range]
  refine ⟨hcardA, ?_⟩
  rw [Finset.pnatSumset_eq_nsmul]
  let g : Sym (Fin k) (h : ℕ) → ℕ := fun m ↦ (m.1.map fun i : Fin k ↦ b ^ (i : ℕ)).sum
  have hmem : ∀ (n : ℕ) (m : Sym (Fin k) n),
      (m.1.map fun i : Fin k ↦ b ^ (i : ℕ)).sum ∈ n • A := by
    intro n; induction n with
    | zero =>
      intro m; have hm : m.1 = 0 := Multiset.card_eq_zero.mp m.2
      rw [hm]; simp [Finset.mem_zero]
    | succ r ih =>
      intro m; obtain ⟨i, m', rfl⟩ := Sym.exists_eq_cons_of_succ m
      rw [succ_nsmul, Finset.mem_add]
      exact ⟨(m'.1.map fun j : Fin k ↦ b ^ (j : ℕ)).sum, ih m', b ^ (i : ℕ),
        Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩,
        by simp [Sym.coe_cons, add_comm]⟩
  have hginj : Function.Injective g := fun m₁ m₂ heq ↦ by
    have hcount : ∀ m : Sym (Fin k) (h : ℕ), ∀ i : Fin k, m.1.count i < b := fun m i ↦ by
      have hle := Multiset.count_le_card i m.1; rw [m.2] at hle; omega
    have hsum : (∑ i : Fin k, m₁.1.count i * b ^ (i : ℕ)) =
        ∑ i : Fin k, m₂.1.count i * b ^ (i : ℕ) := by
      rw [← multiset_map_sum_eq_sum_count, ← multiset_map_sum_eq_sum_count]; exact heq
    exact Subtype.ext (Multiset.ext.mpr fun i ↦
      congrFun (sum_mul_pow_injective hb (hcount m₁) (hcount m₂) hsum) i)
  have hge : Nat.choose ((h : ℕ) + k - 1) h ≤ ((h : ℕ) • A).card := by
    calc Nat.choose ((h : ℕ) + k - 1) h
        = Nat.choose (k + (h : ℕ) - 1) h := by rw [add_comm]
      _ = (Finset.univ : Finset (Sym (Fin k) (h : ℕ))).card := by
          rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ ((h : ℕ) • A).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem (h : ℕ) m
  exact le_antisymm
    (by simpa [hcardA, add_comm] using Finset.card_nsmul_le_choose A (h : ℕ)) hge

/-- The elementary upper bound `Nat.choose (h + k - 1) h` belongs to `Finset.sumsetSizeSet ℤ h k`
for all `h : ℕ+` and `k : ℕ`, witnessed by the base-`(h + 1)` `B_h`-set. -/
theorem upper_bound_mem_sumsetSizeSet (h : ℕ+) (k : ℕ) :
    Nat.choose ((h : ℕ) + k - 1) h ∈ Finset.sumsetSizeSet ℤ h k := by
  have hnat : Nat.choose ((h : ℕ) + k - 1) h ∈ Finset.sumsetSizeSet ℕ h k :=
    Finset.mem_sumsetSizeSet_iff.mpr
      ⟨(Finset.range k).image fun i : ℕ ↦ ((h : ℕ) + 1) ^ i, card_pnatSumset_geomProg_nat h k⟩
  let castHom : ℕ →ₙ+ ℤ := ⟨Nat.cast, fun m n ↦ Nat.cast_add m n⟩
  exact sumsetSizeSet_mono_of_injective (f := castHom) Nat.cast_injective h k hnat

/-- For every `h : ℕ+` and `k : ℕ`, `Finset.sumsetSizeSet ℤ h k` is finite. -/
theorem sumsetSizeSet_int_finite (h : ℕ+) (k : ℕ) :
    (Finset.sumsetSizeSet ℤ h k).Finite :=
  (Set.finite_Icc 0 (Nat.choose ((h : ℕ) + k - 1) h)).subset fun t ht ↦
    ⟨Nat.zero_le t, sumsetSizeSet_subset_Iic_choose ℤ h k ht⟩

end ElementaryEstimate

/-! ### 3. Three-fold sumsets and missing sumset sizes -/

section ThreeFoldSumsets

/-- The elementary enclosure gives `Finset.sumsetSizeSet ℤ 3 3 ⊆ {7, 8, 9, 10}`. -/
theorem sumsetSizeSet_three_three_subset :
    Finset.sumsetSizeSet ℤ 3 3 ⊆ {7, 8, 9, 10} := fun _ ht ↦ by
  have hsub := eq1_elementary_estimate 3 (k := 3) (by omega) ht
  simp only [Set.mem_Icc, PNat.val_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff] at hsub ⊢
  rw [show Nat.choose (3 + 3 - 1) 3 = 10 by decide] at hsub; omega

/-- No `3`-element integer set has `3`-fold sumset of cardinality `8`. -/
theorem eight_not_mem_sumsetSizeSet_three_three : 8 ∉ Finset.sumsetSizeSet ℤ 3 3 :=
  fun h8 ↦ Set.disjoint_left.mp (Finset.disjoint_Icc_sumsetSizeSet_int 3 3) (by simp) h8

/-- Exact range of `3`-fold sumset sizes of `3`-element subsets of `ℤ`. -/
theorem theorem4_sumsetSizeSet_three_three : Finset.sumsetSizeSet ℤ 3 3 = {7, 9, 10} := by
  rw [Finset.three_sumsetSizeSet_int_three]; ext t
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_insert_iff]; omega

/-- For every `k ≥ 3`, the integer `3 * k - 1` is missing from `Finset.sumsetSizeSet ℤ 3 k`. -/
theorem theorem5_missing_3k_sub_one (k : ℕ) (hk : 3 ≤ k) :
    3 * k - 1 ∉ Finset.sumsetSizeSet ℤ 3 k := fun hmem ↦
  Set.disjoint_left.mp (Finset.disjoint_Icc_sumsetSizeSet_int 3 k)
    ⟨by simp only [PNat.val_ofNat]; omega, le_rfl⟩ hmem

/-- Unconditional upper enclosure for `Finset.sumsetSizeSet ℤ 3 k` (`k ≥ 3`), excluding
`3 * k - 1`. -/
theorem theorem5_subset (k : ℕ) (hk : 3 ≤ k) :
    Finset.sumsetSizeSet ℤ 3 k ⊆ {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3) := by
  intro t ht
  have hsub := eq1_elementary_estimate 3 (k := k) (by omega) ht
  have hne : t ≠ 3 * k - 1 := fun h ↦ theorem5_missing_3k_sub_one k hk (h ▸ ht)
  simp only [Set.mem_Icc, PNat.val_ofNat, Set.mem_union, Set.mem_singleton_iff] at hsub ⊢
  rw [show 3 + k - 1 = k + 2 by omega] at hsub; omega

/-- Exact range of `3`-fold sumset sizes of `k`-element integer sets (`k ≥ 3`), conditional on
`Finset.RajagopalThreeFoldRange`. -/
theorem theorem5_rajagopal_three (hR : Finset.RajagopalThreeFoldRange) {k : ℕ} (hk : 3 ≤ k) :
    Finset.sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3) :=
  (Finset.rajagopalThreeFoldRange_iff.mp hR) k hk

end ThreeFoldSumsets

/-! ### 4. General missing sumset sizes -/

section GeneralMissingSizes

/-- For all `h, k : ℕ+` with `3 ≤ h`, the minimum of `Finset.sumsetSizeSet ℤ h k` is
`h * k - h + 1`, while `h * k - h + 2` is not attained. -/
theorem theorem6_nathanson_missing_first (h k : ℕ+) (hh : 3 ≤ (h : ℕ)) :
    IsLeast (Finset.sumsetSizeSet ℤ h k) ((h : ℕ) * k - h + 1) ∧
      (h : ℕ) * k - h + 2 ∉ Finset.sumsetSizeSet ℤ h k := by
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hmul : (h : ℕ) * ((k : ℕ) - 1) + 1 = (h : ℕ) * k - h + 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  refine ⟨⟨hmul ▸ lower_bound_mem_sumsetSizeSet h hk1, fun t ht ↦ ?_⟩, fun hmem ↦ ?_⟩
  · have hlo := (eq1_elementary_estimate h hk1 ht).1; omega
  · have hhk : (h : ℕ) ≤ (h : ℕ) * k := Nat.le_mul_of_pos_right (h : ℕ) hk1
    exact Set.disjoint_left.mp (Finset.disjoint_Icc_sumsetSizeSet_int h k)
      ⟨le_rfl, by omega⟩ hmem

/-- For all `h, k : ℕ+` with `3 ≤ h` and `3 ≤ k`, `Finset.sumsetSizeSet ℤ h k` is never an
interval of consecutive integers. -/
theorem theorem6_not_interval (h k : ℕ+) (hh : 3 ≤ (h : ℕ)) (hk : 3 ≤ (k : ℕ)) :
    ¬ ∃ a b : ℕ, Finset.sumsetSizeSet ℤ h k = Set.Icc a b := by
  rintro ⟨a, b, hEq⟩
  have ⟨hleast, hmiss⟩ := theorem6_nathanson_missing_first h k hh
  have h1l : a ≤ (h : ℕ) * k - h + 1 := (Set.mem_Icc.mp (hEq ▸ hleast.1)).1
  have h2r : (h : ℕ) * k ≤ b := (Set.mem_Icc.mp (hEq ▸ Finset.mul_mem_sumsetSizeSet_int h hk)).2
  have hhk : (h : ℕ) ≤ (h : ℕ) * k := Nat.le_mul_of_pos_right (h : ℕ) k.pos
  exact hmiss (hEq.symm ▸ Set.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- For all `h, k : ℕ+` with `3 ≤ k`, both `h * k - h + 1` and `h * k` belong to
`Finset.sumsetSizeSet ℤ h k`, whereas the intermediate interval `[h * k - h + 2, h * k - 1]` is
disjoint from `Finset.sumsetSizeSet ℤ h k`. -/
theorem theorem7_schinina_missing_interval (h k : ℕ+) (hk : 3 ≤ (k : ℕ)) :
    (h : ℕ) * k - h + 1 ∈ Finset.sumsetSizeSet ℤ h k ∧
      (h : ℕ) * k ∈ Finset.sumsetSizeSet ℤ h k ∧
      Disjoint (Set.Icc ((h : ℕ) * k - h + 2) ((h : ℕ) * k - 1)) (Finset.sumsetSizeSet ℤ h k) := by
  have hmul : (h : ℕ) * ((k : ℕ) - 1) + 1 = (h : ℕ) * k - h + 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  exact ⟨hmul ▸ lower_bound_mem_sumsetSizeSet h k.pos,
    Finset.mul_mem_sumsetSizeSet_int h hk, Finset.disjoint_Icc_sumsetSizeSet_int h k⟩

/-- Strengthening with nonemptiness of the missing interval when `3 ≤ h` and `3 ≤ k`. -/
theorem theorem7_schinina_missing_interval_nonempty (h k : ℕ+) (hh : 3 ≤ (h : ℕ))
    (hk : 3 ≤ (k : ℕ)) :
    (h : ℕ) * k - h + 1 ∈ Finset.sumsetSizeSet ℤ h k ∧
      (h : ℕ) * k ∈ Finset.sumsetSizeSet ℤ h k ∧
      (Set.Icc ((h : ℕ) * k - h + 2) ((h : ℕ) * k - 1)).Nonempty ∧
      Disjoint (Set.Icc ((h : ℕ) * k - h + 2) ((h : ℕ) * k - 1)) (Finset.sumsetSizeSet ℤ h k) := by
  obtain ⟨h1, h2, h3⟩ := theorem7_schinina_missing_interval h k hk
  have hhk : (h : ℕ) ≤ (h : ℕ) * k := Nat.le_mul_of_pos_right (h : ℕ) k.pos
  exact ⟨h1, h2, ⟨(h : ℕ) * k - h + 2, le_rfl, by omega⟩, h3⟩

end GeneralMissingSizes

/-! ### 5. Asymptotic missing-size blocks, `ℓ = 1` counterexample, and repair -/

section AsymptoticRange

/-- Union of missing-size blocks starting at `ℓ = 1`:
`⋃_{ℓ = 1}^{min(h, k) - 3} [h(k - 1) + 1 + ℓ h + 1, h(k - 1) + 1 + ℓ h + (h - 2 - ℓ)]`. -/
def printedDelta (h k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (min h k - 3)).biUnion fun ℓ ↦
    Finset.Icc (h * (k - 1) + 1 + ℓ * h + 1) (h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ))

theorem printedDelta_def (h k : ℕ) :
    printedDelta h k = (Finset.Icc 1 (min h k - 3)).biUnion fun ℓ ↦
      Finset.Icc (h * (k - 1) + 1 + ℓ * h + 1) (h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ)) := rfl

@[simp, grind =]
theorem mem_printedDelta_iff {h k t : ℕ} :
    t ∈ printedDelta h k ↔
      ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ min h k - 3 ∧
        h * (k - 1) + 1 + ℓ * h + 1 ≤ t ∧ t ≤ h * (k - 1) + 1 + ℓ * h + (h - 2 - ℓ) := by
  simp only [printedDelta, Finset.mem_biUnion, Finset.mem_Icc, and_assoc]

/-- The `ℓ ≥ 1` missing-size union is contained in `Finset.rajagopalMissingSet h k`. -/
theorem printedDelta_subset_rajagopalMissingSet (h k : ℕ) :
    printedDelta h k ⊆ Finset.rajagopalMissingSet h k := fun _ ht ↦ by
  obtain ⟨ℓ, _, _, hlo, hhi⟩ := mem_printedDelta_iff.mp ht
  exact Finset.mem_rajagopalMissingSet_iff.mpr ⟨ℓ, by omega, hlo, hhi⟩

/-- At `h = 3`, the `ℓ ≥ 1` missing-size union is empty for every `k : ℕ`. -/
theorem printedDelta_three (k : ℕ) : printedDelta 3 k = ∅ := by
  ext t; simp only [mem_printedDelta_iff, Finset.notMem_empty, iff_false, not_exists]
  intro ℓ ⟨_, _, _, _⟩; omega

/-- At `h = 3` and `k ≥ 3`, `Finset.rajagopalMissingSet 3 k` is the singleton `{3 * k - 1}`. -/
theorem rajagopalMissingSet_three {k : ℕ} (hk : 3 ≤ k) :
    Finset.rajagopalMissingSet 3 k = {3 * k - 1} := by
  ext t; rw [Finset.mem_rajagopalMissingSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨ℓ, hℓ, hlo, hhi⟩
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0; omega
  · rintro rfl; exact ⟨0, by omega, by omega, by omega⟩

/-- For all `h ≥ 3` and `k ≥ 3`, `Finset.rajagopalMissingSet h k` decomposes into the `ℓ = 0`
interval `[h * k - h + 2, h * k - 1]` together with `printedDelta h k`. -/
theorem rajagopalMissingSet_eq_schinina_union_printedDelta {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k) :
    Finset.rajagopalMissingSet h k = Finset.Icc (h * k - h + 2) (h * k - 1) ∪ printedDelta h k := by
  have hmul : h * (k - 1) = h * k - h := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hhk : h ≤ h * k := Nat.le_mul_of_pos_right h (by omega)
  ext t; rw [Finset.mem_rajagopalMissingSet_iff, Finset.mem_union, Finset.mem_Icc,
    mem_printedDelta_iff]
  refine ⟨fun ⟨ℓ, hℓ, hlo, hhi⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · left; simp only [zero_mul, add_zero, Nat.sub_zero] at hlo hhi; omega
    · exact Or.inr ⟨ℓ, hpos, by omega, hlo, hhi⟩
  · rcases hmem with ⟨hlo, hhi⟩ | ⟨ℓ, _, hℓu, hlo, hhi⟩
    · exact ⟨0, by omega, by simp only [zero_mul, add_zero]; omega,
        by simp only [zero_mul, add_zero, Nat.sub_zero]; omega⟩
    · exact ⟨ℓ, by omega, hlo, hhi⟩

/-- Conditional on `Finset.RajagopalAsymptoticRange`, the `ℓ ≥ 1` union `printedDelta h k` is
disjoint from `Finset.sumsetSizeSet ℤ h k` for all `h : ℕ+` and `k : ℕ`. -/
theorem theorem8_part1_printed (hR : Finset.RajagopalAsymptoticRange) (h : ℕ+) (k : ℕ) :
    Disjoint (Finset.sumsetSizeSet ℤ h k) (printedDelta h k : Set ℕ) :=
  ((Finset.rajagopalAsymptoticRange_iff.mp hR).1 h k).symm.mono_right
    (Finset.coe_subset.mpr (printedDelta_subset_rajagopalMissingSet h k))

/-- Unconditional witness showing that for every `h, k : ℕ+` with `3 ≤ h` and `3 ≤ k`, the integer
`h * k - h + 2` lies in `[h * (k - 1) + 1, choose (h + k - 1) h] \ printedDelta h k` yet does not
belong to `Finset.sumsetSizeSet ℤ h k`. -/
theorem theorem8_part2_printed_witness_not_mem (h k : ℕ+) (hh : 3 ≤ (h : ℕ)) (hk : 3 ≤ (k : ℕ)) :
    (h : ℕ) * k - h + 2 ∈
        Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (printedDelta h k : Set ℕ) ∧
      (h : ℕ) * k - h + 2 ∉ Finset.sumsetSizeSet ℤ h k := by
  have hmul : (h : ℕ) * ((k : ℕ) - 1) = (h : ℕ) * k - h := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hhk : (h : ℕ) ≤ (h : ℕ) * k := Nat.le_mul_of_pos_right (h : ℕ) k.pos
  have hchoose : (h : ℕ) * k ≤ Nat.choose ((h : ℕ) + k - 1) h :=
    (eq1_elementary_estimate h k.pos (Finset.mul_mem_sumsetSizeSet_int h hk)).2
  refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, (theorem6_nathanson_missing_first h k hh).2⟩
  rw [Finset.mem_coe, mem_printedDelta_iff]; rintro ⟨ℓ, hℓ1, _, hlo, _⟩
  have hℓh : (h : ℕ) ≤ ℓ * (h : ℕ) := Nat.le_mul_of_pos_left (h : ℕ) hℓ1
  omega

/-- Unconditional disproof of the `ℓ = 1` equality at every individual pair `(h, k)` with `3 ≤ h`
and `3 ≤ k`. -/
theorem theorem8_part2_printed_ne (h k : ℕ+) (hh : 3 ≤ (h : ℕ)) (hk : 3 ≤ (k : ℕ)) :
    Finset.sumsetSizeSet ℤ h k ≠
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (printedDelta h k : Set ℕ) := fun hEq ↦ by
  obtain ⟨hw_in, hw_out⟩ := theorem8_part2_printed_witness_not_mem h k hh hk
  exact hw_out (hEq ▸ hw_in)

/-- Unconditional disproof of the asymptotic `ℓ = 1` equality for every `h : ℕ+` with `3 ≤ h`:
there is no threshold `k_h` beyond which `Finset.sumsetSizeSet ℤ h k` equals
`Set.Icc (h * (k - 1) + 1) (choose (h + k - 1) h) \ printedDelta h k`. -/
theorem theorem8_part2_printed_counterexample (h : ℕ+) (hh : 3 ≤ (h : ℕ)) :
    ¬ ∃ k_h : ℕ, ∀ k > k_h, Finset.sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (printedDelta h k : Set ℕ) := by
  rintro ⟨k_h, hk_h⟩
  let k : ℕ+ := ⟨max (k_h + 1) 3, by omega⟩
  exact theorem8_part2_printed_ne h k hh (by dsimp [k]; omega) (hk_h k (by dsimp [k]; omega))

/-- Concrete unconditional `h = 3, k = 3` witness `t = 8` separating `Finset.sumsetSizeSet ℤ 3 3`
from `Set.Icc 7 10 \ printedDelta 3 3`. -/
theorem theorem8_part2_printed_counterexample_three_three :
    8 ∈ Set.Icc ((3 : ℕ) * (3 - 1) + 1) (Nat.choose (3 + 3 - 1) 3) \ (printedDelta 3 3 : Set ℕ) ∧
      8 ∉ Finset.sumsetSizeSet ℤ 3 3 :=
  ⟨⟨⟨by omega, by rw [show Nat.choose (3 + 3 - 1) 3 = 10 by decide]; omega⟩,
      by rw [printedDelta_three, Finset.coe_empty]; exact Set.notMem_empty 8⟩,
    eight_not_mem_sumsetSizeSet_three_three⟩

/-- Repaired asymptotic sumset-size range using the `ℓ = 0` missing-size union
`Finset.rajagopalMissingSet`, conditional on `Finset.RajagopalAsymptoticRange`. -/
theorem theorem8_repaired (hR : Finset.RajagopalAsymptoticRange) :
    (∀ (h : ℕ+) (k : ℕ),
        Disjoint (Finset.sumsetSizeSet ℤ h k) (Finset.rajagopalMissingSet h k : Set ℕ)) ∧
      (∀ h : ℕ+, ∃ k_h : ℕ, ∀ k > k_h, Finset.sumsetSizeSet ℤ h k =
        Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (Finset.rajagopalMissingSet h k : Set ℕ)) := by
  obtain ⟨hdisj, heq⟩ := Finset.rajagopalAsymptoticRange_iff.mp hR
  exact ⟨fun h k ↦ (hdisj h k).symm, heq⟩

end AsymptoticRange

end Papers.arxiv_2603_15556
