module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, Melvyn B. Nathanson,
   "Arithmetical structure of sumset intersections", arXiv:2603.14510,
   https://arxiv.org/abs/2603.14510. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14510.Defs

import Mathlib.Tactic.Ring

/-!
# Finite Representations and Bounded-Below Sumset Intersections

Section 1 main theorems of Diego Marques and Melvyn B. Nathanson,
*Arithmetical structure of sumset intersections* (`arXiv:2603.14510`):

1. **Finite-representation theorem (`theorem_finiteReps`, `theorem_finiteReps_all`)**: if
   `r_{X,h}(x) < ∞` for all `x ∈ X`, then `hA = ⋂ q, hA_q` (so `h ∈ sumsetInterSet A_q`) for
   any asymptotically strictly decreasing sequence `(A_q)` with intersection `A`. If this holds for
   all `h ≥ 2`, then `sumsetInterSet A_q = Set.univ`.
2. **Nonnegative-integers theorem (`theorem_nonnegative`)**: for any strictly decreasing sequence
   `(A_q)` of subsets of `ℕ`, `sumsetInterSet A_q = Set.univ` (along with the `ℤ`-embedded
   variant `theorem_nonnegative_int`).
3. **Uniformly bounded-below integers theorem (`theorem_boundedBelow`)**: for any strictly
   decreasing sequence `(A_q)` of subsets of `ℤ` that is uniformly bounded below,
   `sumsetInterSet A_q = Set.univ`.

## Main declarations

* `Papers.arxiv_2603_14510.theorem_finiteReps`
* `Papers.arxiv_2603_14510.theorem_finiteReps_all`
* `Papers.arxiv_2603_14510.theorem_nonnegative`
* `Papers.arxiv_2603_14510.theorem_nonnegative_int`
* `Papers.arxiv_2603_14510.theorem_boundedBelow`
* `Papers.arxiv_2603_14510.theorem_finiteReps_all_witness`
* `Papers.arxiv_2603_14510.theorem_boundedBelow_witness`

## Source correspondence

* Theorem 1: `theorem_finiteReps`, `theorem_finiteReps_all`
* Theorem 2: `theorem_nonnegative`,
  `theorem_nonnegative_int`
* Theorem 3: `theorem_boundedBelow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14510

section FiniteReps

/-- Single-order finite-representation criterion: if `X` is an additive commutative semigroup with
`Set.iterAddRepCount Set.univ h x < ⊤` for all `x : X`, and `A_q : ℕ+ → Set X` is an
asymptotically strictly decreasing sequence with intersection `A = ⋂ q, A_q q`, then
`Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)` and `h ∈ sumsetInterSet A_q`. -/
theorem theorem_finiteReps {X : Type*} [AddCommSemigroup X] (h : ℕ+)
    (hfin : ∀ x : X, Set.iterAddRepCount (Set.univ : Set X) h x < ⊤)
    {A : Set X} {A_q : ℕ+ → Set X}
    (hanti : Filter.IsAsympStrictAnti A_q) (hA : A = ⋂ q, A_q q) :
    Set.iterAdd h A = (⋂ q, Set.iterAdd h (A_q q)) ∧ h ∈ sumsetInterSet A_q := by
  have heq : Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q) :=
    Set.iterAdd_iInter_eq_of_repCount_lt_top hfin hanti.1
  refine ⟨hA ▸ heq, ?_⟩
  rw [mem_sumsetInterSet_iff]
  exact heq

/-- All-orders finite-representation criterion: if `X` is an additive commutative semigroup with
`Set.iterAddRepCount Set.univ h x < ⊤` for all `h ≥ 2` and `x : X`, and `A_q : ℕ+ → Set X` is
an asymptotically strictly decreasing sequence with `A = ⋂ q, A_q q`, then
`Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)` for all `h : ℕ+` and
`sumsetInterSet A_q = Set.univ`. -/
theorem theorem_finiteReps_all {X : Type*} [AddCommSemigroup X]
    (hfin : ∀ h : ℕ+, 2 ≤ h → ∀ x : X, Set.iterAddRepCount (Set.univ : Set X) h x < ⊤)
    {A : Set X} {A_q : ℕ+ → Set X}
    (hanti : Filter.IsAsympStrictAnti A_q) (hA : A = ⋂ q, A_q q) :
    (∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)) ∧
      sumsetInterSet A_q = Set.univ := by
  have hall : ∀ h : ℕ+, h ∈ sumsetInterSet A_q := by
    intro h
    by_cases h1 : h = 1
    · subst h1
      exact one_mem_sumsetInterSet A_q
    · have hh2 : 2 ≤ h := by
        change (2 : ℕ) ≤ (h : ℕ)
        have hpos : 1 ≤ (h : ℕ) := h.pos
        have hne : (h : ℕ) ≠ 1 := fun heq ↦ h1 (PNat.eq heq)
        omega
      exact (theorem_finiteReps h (hfin h hh2) hanti hA).2
  refine ⟨fun h ↦ ?_, Set.eq_univ_iff_forall.mpr hall⟩
  rw [hA]
  exact (mem_sumsetInterSet_iff.mp (hall h))

/-- Nonnegative-integer sumset intersection theorem: if `(A_q)` is a strictly decreasing sequence
of sets of nonnegative integers (`ℕ`) with `A = ⋂ q, A_q q`, then
`sumsetInterSet A_q = Set.univ`. -/
theorem theorem_nonnegative {A : Set ℕ} {A_q : ℕ+ → Set ℕ}
    (hstrict : StrictAnti A_q) (hA : A = ⋂ q, A_q q) :
    sumsetInterSet A_q = Set.univ := by
  have hrep : ∀ h : ℕ+, 2 ≤ h → ∀ x : ℕ, Set.iterAddRepCount (Set.univ : Set ℕ) h x < ⊤ :=
    fun h _ x ↦ Set.iterAddRepCount_lt_top_iff.mpr (Set.finite_iterAddRepSet_univ_nat h x)
  exact (theorem_finiteReps_all hrep hstrict.isAsympStrictAnti hA).2

private lemma mem_iterAdd_shift_iff {m₀ : ℤ} {S : Set ℤ} (hm₀ : ∀ x ∈ S, m₀ ≤ x)
    (h : ℕ+) (x : ℤ) :
    x ∈ Set.iterAdd h S ↔
      (h : ℤ) * m₀ ≤ x ∧
        (x - (h : ℤ) * m₀).toNat ∈ Set.iterAdd h {n : ℕ | m₀ + (n : ℤ) ∈ S} := by
  let T : Set ℕ := {n : ℕ | m₀ + (n : ℤ) ∈ S}
  rw [Set.mem_iterAdd_iff_exists_fin_sum, Set.mem_iterAdd_iff_exists_fin_sum]
  constructor
  · rintro ⟨f, hfS, rfl⟩
    have hge : ∀ i : Fin h, m₀ ≤ f i := fun i ↦ hm₀ (f i) (hfS i)
    have hsum_ge : (h : ℤ) * m₀ ≤ ∑ i : Fin h, f i := by
      calc (h : ℤ) * m₀ = ∑ _i : Fin h, m₀ := by simp
        _ ≤ ∑ i : Fin h, f i := Finset.sum_le_sum fun i _ ↦ hge i
    refine ⟨hsum_ge, fun i ↦ (f i - m₀).toNat, fun i ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      have hi : m₀ + ((f i - m₀).toNat : ℤ) = f i := by
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hge i))]
        ring
      rw [hi]
      exact hfS i
    · have hsum_cast : ((∑ i : Fin h, (f i - m₀).toNat : ℕ) : ℤ) =
          ∑ i : Fin h, (f i - m₀) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Int.toNat_of_nonneg (sub_nonneg.mpr (hge i))
      have hsub_eq : (∑ i : Fin h, f i) - (h : ℤ) * m₀ = ∑ i : Fin h, (f i - m₀) := by
        simp [Finset.sum_sub_distrib]
      rw [hsub_eq, ← hsum_cast, Int.toNat_natCast]
  · rintro ⟨hxge, g, hgT, hgs⟩
    refine ⟨fun i ↦ m₀ + (g i : ℤ), fun i ↦ hgT i, ?_⟩
    have hsum : (∑ i : Fin h, (m₀ + (g i : ℤ))) =
        (h : ℤ) * m₀ + ((∑ i : Fin h, g i : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum, hgs, Int.toNat_of_nonneg (sub_nonneg.mpr hxge)]
    ring

/-- Uniformly bounded-below sumset intersection theorem: if `(A_q)` is a strictly decreasing
sequence of sets of integers that are uniformly bounded below, then
`sumsetInterSet A_q = Set.univ`. -/
theorem theorem_boundedBelow {A_q : ℕ+ → Set ℤ}
    (hstrict : StrictAnti A_q) (hbdd : IsUniformlyBoundedBelow A_q) :
    sumsetInterSet A_q = Set.univ := by
  obtain ⟨m₀, hm₀⟩ := hbdd
  let B_q : ℕ+ → Set ℕ := fun q ↦ {n : ℕ | m₀ + (n : ℤ) ∈ A_q q}
  have hB_anti : Antitone B_q := fun p q hpq n hn ↦ hstrict.antitone hpq hn
  have hA_inter_le : ∀ x ∈ ⋂ q, A_q q, m₀ ≤ x := fun x hx ↦
    hm₀ 1 x (Set.mem_iInter.mp hx 1)
  have hB_inter : (⋂ q, B_q q) = {n : ℕ | m₀ + (n : ℤ) ∈ ⋂ q, A_q q} := by
    ext n
    simp [B_q]
  ext h
  simp only [mem_sumsetInterSet_iff, Set.mem_univ, iff_true]
  refine Set.Subset.antisymm (Set.iterAdd_iInter_subset A_q h) fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  have hx1 := (mem_iterAdd_shift_iff (hm₀ 1) h x).mp (hx 1)
  have hn_inter : (x - (h : ℤ) * m₀).toNat ∈ ⋂ q, Set.iterAdd h (B_q q) := by
    rw [Set.mem_iInter]
    intro q
    exact ((mem_iterAdd_shift_iff (hm₀ q) h x).mp (hx q)).2
  rw [← Set.iterAdd_iInter_eq_nat h hB_anti, hB_inter] at hn_inter
  exact (mem_iterAdd_shift_iff hA_inter_le h x).mpr ⟨hx1.1, hn_inter⟩

/-- Integer-ambient variant of `theorem_nonnegative`: if `(A_q)` is a strictly decreasing
sequence of sets of nonnegative integers in `ℤ`, then `sumsetInterSet A_q = Set.univ`. -/
theorem theorem_nonnegative_int {A_q : ℕ+ → Set ℤ} (hstrict : StrictAnti A_q)
    (hnonneg : ∀ q : ℕ+, ∀ x ∈ A_q q, (0 : ℤ) ≤ x) :
    sumsetInterSet A_q = Set.univ :=
  theorem_boundedBelow hstrict ⟨0, hnonneg⟩

/-- Unconditional joint-hypothesis witness for `theorem_finiteReps_all`: the strictly decreasing
sequence `A_q q = {0} ∪ {n : ℕ | (q : ℕ) ≤ n}` in `ℕ` is asymptotically strictly decreasing with
nonempty intersection `{0}`, satisfies the all-orders finite-representation hypothesis, and yields
`sumsetInterSet A_q = Set.univ`. -/
theorem theorem_finiteReps_all_witness :
    ∃ (A : Set ℕ) (A_q : ℕ+ → Set ℕ),
      Filter.IsAsympStrictAnti A_q ∧
        A = ⋂ q, A_q q ∧
        A.Nonempty ∧
        (∀ h : ℕ+, 2 ≤ h → ∀ x : ℕ, Set.iterAddRepCount (Set.univ : Set ℕ) h x < ⊤) ∧
        sumsetInterSet A_q = Set.univ := by
  let A_q : ℕ+ → Set ℕ := fun q ↦ {0} ∪ {n : ℕ | (q : ℕ) ≤ n}
  have hstrict : StrictAnti A_q := by
    intro p q hpq
    have hpq_nat : (p : ℕ) < (q : ℕ) := hpq
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
      rcases hx with rfl | hqx
      · exact Or.inl rfl
      · exact Or.inr (le_trans (le_of_lt hpq_nat) hqx)
    · intro hsub
      have hp_mem : (p : ℕ) ∈ A_q p := by
        simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact Or.inr le_rfl
      have hp_q := hsub hp_mem
      simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hp_q
      rcases hp_q with hp0 | hqp
      · exact p.pos.ne' hp0
      · exact not_le_of_gt hpq_nat hqp
  have hA : ({0} : Set ℕ) = ⋂ q, A_q q := by
    ext n
    simp only [Set.mem_singleton_iff, Set.mem_iInter, A_q, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro rfl q
      exact Or.inl rfl
    · intro hn
      rcases hn ⟨n + 1, Nat.succ_pos n⟩ with rfl | hge
      · rfl
      · simp only [PNat.mk_coe] at hge
        omega
  have hrep : ∀ h : ℕ+, 2 ≤ h → ∀ x : ℕ, Set.iterAddRepCount (Set.univ : Set ℕ) h x < ⊤ :=
    fun h _ x ↦ Set.iterAddRepCount_lt_top_iff.mpr (Set.finite_iterAddRepSet_univ_nat h x)
  exact ⟨{0}, A_q, hstrict.isAsympStrictAnti, hA, Set.singleton_nonempty 0, hrep,
    (theorem_finiteReps_all hrep hstrict.isAsympStrictAnti hA).2⟩

/-- Unconditional joint-hypothesis witness for `theorem_boundedBelow`: the strictly decreasing
sequence `A_q q = {-3} ∪ {n : ℤ | (q : ℤ) ≤ n}` in `ℤ` is uniformly bounded below by `-3`, has
nonempty intersection containing the negative integer `-3`, and satisfies
`sumsetInterSet A_q = Set.univ`. -/
theorem theorem_boundedBelow_witness :
    ∃ A_q : ℕ+ → Set ℤ,
      StrictAnti A_q ∧
        IsUniformlyBoundedBelow A_q ∧
        (⋂ q, A_q q).Nonempty ∧
        (∃ x ∈ ⋂ q, A_q q, x < 0) ∧
        sumsetInterSet A_q = Set.univ := by
  let A_q : ℕ+ → Set ℤ := fun q ↦ {-3} ∪ {n : ℤ | (q : ℤ) ≤ n}
  have hstrict : StrictAnti A_q := by
    intro p q hpq
    have hpq_int : (p : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr hpq
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
      rcases hx with rfl | hqx
      · exact Or.inl rfl
      · exact Or.inr ((le_of_lt hpq_int).trans hqx)
    · intro hsub
      have hp_mem : (p : ℤ) ∈ A_q p := by
        simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact Or.inr le_rfl
      have hp_q := hsub hp_mem
      simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hp_q
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr p.pos
      rcases hp_q with hp3 | hqp <;> omega
  have hbdd : IsUniformlyBoundedBelow A_q := by
    refine ⟨-3, fun q x hx ↦ ?_⟩
    simp only [A_q, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx
    have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr q.pos
    rcases hx with rfl | hqx <;> omega
  have hneg3 : (-3 : ℤ) ∈ ⋂ q, A_q q :=
    Set.mem_iInter.mpr fun _ ↦ Or.inl rfl
  exact ⟨A_q, hstrict, hbdd, ⟨-3, hneg3⟩, ⟨-3, hneg3, by omega⟩,
    theorem_boundedBelow hstrict hbdd⟩

end FiniteReps

end Papers.arxiv_2603_14510
