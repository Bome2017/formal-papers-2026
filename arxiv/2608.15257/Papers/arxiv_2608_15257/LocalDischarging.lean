module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.IncidentThreads
public import Papers.arxiv_2608_15257.QuotaTheorem

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2608_15257.PairCover

/-!
# Deficient Lists, Quota Thread-Gluing, Global Discharging, and Kneser Odd Girth

This module formalizes the deficient-list and quota-constraint-graph algebra, the local
thread-gluing extension back onto the original graph via the constant-weight quota theorem, the
global discharging average-degree bound, Denley's odd-girth formula for `KG(2k + 1, k)`, the
nonexistence of homomorphisms `KG(5, 2) → KG(9, 4)`, and the greedy `k = 1` coloring case from
Qi Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`). All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Deficient lists, final charge & constraint graph**: `vertexFinalCharge`,
  `vertexFinalCharge_def`, `IsDeficientThreadList`, `isDeficientThreadList_def`,
  `isDeficientThreadList_iff`, `isDeficientThreadList_iff_sub_le`,
  `vertexFinalCharge_lt_iff_isDeficientThreadList`, `isDeficientThreadList_iff_totalQuota`,
  `card_le_sum_quota_and_le_two_mul`, `not_isDeficientThreadList_of_two_mul_add_one_le`,
  `two_add_inv_le_vertexFinalCharge_of_two_mul_add_one_le`, `quotaConstraintGraph`,
  `quotaConstraintGraph_def`, `quotaConstraintGraph_adj`,
  `quotaConstraintGraph_empty_or_star_or_triangle`,
  `two_mul_add_two_le_add_three_of_isDeficientThreadList`.
- **Quota thread-gluing**: `incidentEnd_notMem_removedVerts`,
  `nonempty_hom_kneserGraph_of_deficient_oldVerts_coloring`.
- **Global discharging average-degree bound**:
  `sum_degrees_eq_discharging_sum`,
  `two_add_inv_le_averageDegree_of_no_deficient`,
  `two_add_inv_le_maxAverageDegree_of_no_deficient`.
- **Kneser odd girth & `k = 1` greedy coloring**:
  `eoddGirth_kneserGraph_two_mul_add_one`, `not_isBipartite_kneserGraph_two_mul_add_one`,
  `oddGirth_kneserGraph_two_mul_add_one`, `eoddGirth_kneserGraph_five_two`,
  `oddGirth_kneserGraph_five_two`, `eoddGirth_kneserGraph_nine_four`,
  `oddGirth_kneserGraph_nine_four`, `isEmpty_hom_kneserGraph_five_two_nine_four`,
  `colorable_three_of_maxAverageDegree_lt_three`,
  `nonempty_hom_kneserGraph_three_one_of_maxAverageDegree_lt_three`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 1 (lines 110--126, 151--158): Denley's odd-girth formula
  (`eoddGirth_kneserGraph_two_mul_add_one`, `oddGirth_kneserGraph_two_mul_add_one`),
  impossibility of `KG(5, 2) → KG(9, 4)` (`isEmpty_hom_kneserGraph_five_two_nine_four`), and the
  greedy `k = 1` case (`colorable_three_of_maxAverageDegree_lt_three`,
  `nonempty_hom_kneserGraph_three_one_of_maxAverageDegree_lt_three`).
- Section 3 (, `\eqref{eq:charge}`, `\eqref{eq:deficient}`,
  `\eqref{eq:totalquota}`, lines 396--424): `vertexFinalCharge`, `IsDeficientThreadList`,
  `vertexFinalCharge_lt_iff_isDeficientThreadList`, `isDeficientThreadList_iff_totalQuota`,
  `card_le_sum_quota_and_le_two_mul`, `quotaConstraintGraph`, and
  `quotaConstraintGraph_empty_or_star_or_triangle`.
- Section 4 ( proof steps, lines 723--750): triangle thread-length lower bound
  `two_mul_add_two_le_add_three_of_isDeficientThreadList` and quota thread-gluing
  `nonempty_hom_kneserGraph_of_deficient_oldVerts_coloring`.
- Section 5 (, lines 754--780): high-degree charge bound
  `two_add_inv_le_vertexFinalCharge_of_two_mul_add_one_le`, charge conservation
  `sum_degrees_eq_discharging_sum`, and average-degree / maximum-average-degree bounds
  `two_add_inv_le_averageDegree_of_no_deficient` and
  `two_add_inv_le_maxAverageDegree_of_no_deficient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Deficient Thread Lists, Final Charge, and the Quota Constraint Graph -/

section DeficientListsAndConstraintGraph

/-- The final discharging charge `d - (1 / (2k)) * ∑ i, (t i - 1)` retained by a vertex of degree
`d = Fintype.card ι` after sending `1 / (2k)` to each of the `t i - 1` internal vertices along its
incident maximal threads. -/
noncomputable def vertexFinalCharge {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℕ) : ℝ :=
  (Fintype.card ι : ℝ) - (1 / (2 * (k : ℝ))) * ∑ i : ι, ((t i : ℝ) - 1)

/-- Definitional expansion of `vertexFinalCharge`. -/
theorem vertexFinalCharge_def {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℕ) :
    vertexFinalCharge k t =
      (Fintype.card ι : ℝ) - (1 / (2 * (k : ℝ))) * ∑ i : ι, ((t i : ℝ) - 1) := by
  rfl

/-- A list of thread lengths `t : ι → ℕ` is **deficient** at parameter `k` if
`(2k + 1) * |ι| ≤ (∑ i, t i) + 4k + 1` (the subtraction-free form of
`∑ i, t i ≥ (2k + 1) * |ι| - 4k - 1`). -/
def IsDeficientThreadList {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℕ) : Prop :=
  (2 * k + 1) * Fintype.card ι ≤ (∑ i : ι, t i) + 4 * k + 1

/-- Definitional expansion of `IsDeficientThreadList`. -/
theorem isDeficientThreadList_def {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℕ) :
    IsDeficientThreadList k t =
      ((2 * k + 1) * Fintype.card ι ≤ (∑ i : ι, t i) + 4 * k + 1) := by
  rfl

@[simp, grind =]
theorem isDeficientThreadList_iff {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → ℕ} :
    IsDeficientThreadList k t ↔ (2 * k + 1) * Fintype.card ι ≤ (∑ i : ι, t i) + 4 * k + 1 := by
  rfl

/-- Guarded natural-subtraction form of `IsDeficientThreadList`: when `2 ≤ Fintype.card ι`,
`(2k + 1) * |ι| - 4k - 1` does not underflow in `ℕ`, and deficiency is equivalent to
`(2k + 1) * |ι| - 4k - 1 ≤ ∑ i, t i`. -/
theorem isDeficientThreadList_iff_sub_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hd : 2 ≤ Fintype.card ι) {t : ι → ℕ} :
    IsDeficientThreadList k t ↔ (2 * k + 1) * Fintype.card ι - 4 * k - 1 ≤ ∑ i : ι, t i := by
  have hge : 4 * k + 2 ≤ (2 * k + 1) * Fintype.card ι := by
    calc
      4 * k + 2 = (2 * k + 1) * 2 := by ring
      _ ≤ (2 * k + 1) * Fintype.card ι := Nat.mul_le_mul_left (2 * k + 1) hd
  rw [isDeficientThreadList_iff]
  omega

/-- For `1 ≤ k` and positive thread lengths `1 ≤ t i`, the final charge `vertexFinalCharge k t` is
strictly below `2 + 1 / k` if and only if `t` is deficient (`IsDeficientThreadList k t`). -/
theorem vertexFinalCharge_lt_iff_isDeficientThreadList {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) {t : ι → ℕ} (ht : ∀ i, 1 ≤ t i) :
    vertexFinalCharge k t < 2 + 1 / (k : ℝ) ↔ IsDeficientThreadList k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_sub :
      (∑ i : ι, ((t i : ℝ) - 1)) = ((∑ i : ι, (t i - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (ht i), Nat.cast_one]
  have hsum_nat : (∑ i : ι, (t i - 1)) + Fintype.card ι = ∑ i : ι, t i := by
    have hcard : Fintype.card ι = ∑ _i : ι, 1 := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := ht i
    omega
  rw [vertexFinalCharge_def, hsum_sub, isDeficientThreadList_iff]
  set S' : ℕ := ∑ i : ι, (t i - 1)
  set d : ℕ := Fintype.card ι
  have lhs_mul :
      2 * (k : ℝ) * ((d : ℝ) - (1 / (2 * (k : ℝ))) * (S' : ℝ)) =
        2 * (k : ℝ) * (d : ℝ) - (S' : ℝ) := by
    field_simp [hk_ne]
  have rhs_mul : 2 * (k : ℝ) * (2 + 1 / (k : ℝ)) = 4 * (k : ℝ) + 2 := by
    field_simp [hk_ne]
    ring
  have hreal_iff :
      (d : ℝ) - (1 / (2 * (k : ℝ))) * (S' : ℝ) < 2 + 1 / (k : ℝ) ↔
        2 * (k : ℝ) * (d : ℝ) < (S' : ℝ) + 4 * (k : ℝ) + 2 := by
    constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_left hlt h2k_pos
      rw [lhs_mul, rhs_mul] at hm
      linarith
    · intro hlt
      have hm :
          2 * (k : ℝ) * ((d : ℝ) - (1 / (2 * (k : ℝ))) * (S' : ℝ)) <
            2 * (k : ℝ) * (2 + 1 / (k : ℝ)) := by
        rw [lhs_mul, rhs_mul]
        linarith
      exact lt_of_mul_lt_mul_left hm h2k_pos.le
  rw [hreal_iff]
  have hcast_iff :
      2 * (k : ℝ) * (d : ℝ) < (S' : ℝ) + 4 * (k : ℝ) + 2 ↔ 2 * k * d < S' + 4 * k + 2 := by
    exact_mod_cast Iff.rfl
  have hlin : (2 * k + 1) * d = 2 * k * d + d := by ring
  rw [hcast_iff, hlin, ← hsum_nat]
  omega

/-- Pointwise identity `t + 2 * (k - t / 2) + [t % 2 = 0] = 2 * k + 1` for `t ≤ 2 * k`. -/
private lemma add_two_mul_quota_add_even_eq {k t : ℕ} (ht : t ≤ 2 * k) :
    t + (2 * (k - t / 2) + if t % 2 = 0 then 1 else 0) = 2 * k + 1 := by
  by_cases hpar : t % 2 = 0 <;> simp [hpar] <;> omega

/-- Summing `t i` and `2 * q i + [p i = 0]` across `i : ι` yields `(2 * k + 1) * Fintype.card ι`
whenever `t i ≤ 2 * k` for all `i`. -/
private lemma sum_thread_add_totalQuota_eq {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → ℕ}
    (ht : ∀ i, t i ≤ 2 * k) :
    (∑ i : ι, t i) +
        (2 * (∑ i : ι, (k - t i / 2)) + (Finset.univ.filter fun i : ι ↦ t i % 2 = 0).card) =
      (2 * k + 1) * Fintype.card ι := by
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    (∑ i : ι, (t i + (2 * (k - t i / 2) + if t i % 2 = 0 then 1 else 0))) =
        ∑ _i : ι, (2 * k + 1) :=
      Finset.sum_congr rfl fun i _ ↦ add_two_mul_quota_add_even_eq (ht i)
    _ = (2 * k + 1) * Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Quota-sum reformulation of `IsDeficientThreadList`: when every thread length satisfies
`1 ≤ t i ≤ 2 * k - 1`, `t` is deficient if and only if
`2 * ∑ i, (k - t i / 2) + |{i | t i % 2 = 0}| ≤ 4 * k + 1`. -/
theorem isDeficientThreadList_iff_totalQuota {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → ℕ}
    (ht : ∀ i, 1 ≤ t i ∧ t i ≤ 2 * k - 1) :
    IsDeficientThreadList k t ↔
      2 * (∑ i : ι, (k - t i / 2)) + (Finset.univ.filter fun i : ι ↦ t i % 2 = 0).card ≤
        4 * k + 1 := by
  have hident := sum_thread_add_totalQuota_eq (t := t) (k := k) fun i ↦ by
    have hi := (ht i).2; omega
  rw [isDeficientThreadList_iff]
  omega

/-- Every deficient list `t` with `1 ≤ t i ≤ 2 * k - 1` satisfies
`Fintype.card ι ≤ ∑ i, (k - t i / 2)` and `∑ i, (k - t i / 2) ≤ 2 * k` (hence
`Fintype.card ι ≤ 2 * k`). -/
theorem card_le_sum_quota_and_le_two_mul {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → ℕ}
    (ht : ∀ i, 1 ≤ t i ∧ t i ≤ 2 * k - 1) (hdef : IsDeficientThreadList k t) :
    Fintype.card ι ≤ ∑ i : ι, (k - t i / 2) ∧ (∑ i : ι, (k - t i / 2)) ≤ 2 * k := by
  have htot := (isDeficientThreadList_iff_totalQuota ht).mp hdef
  refine ⟨?_, by omega⟩
  calc
    Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i : ι, (k - t i / 2) := Finset.sum_le_sum fun i _ ↦ by
      have hi := ht i; omega

/-- No list of `2 * k + 1` or more thread lengths bounded by `1 ≤ t i ≤ 2 * k - 1` can be
deficient. -/
theorem not_isDeficientThreadList_of_two_mul_add_one_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hd : 2 * k + 1 ≤ Fintype.card ι) {t : ι → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ 2 * k - 1) :
    ¬ IsDeficientThreadList k t := by
  intro hdef
  have hbounds := card_le_sum_quota_and_le_two_mul ht hdef
  omega

/-- High-degree charge bound: if `1 ≤ k`, `2 * k + 1 ≤ Fintype.card ι`, and every thread length
satisfies `1 ≤ t i ≤ 2 * k - 1`, then `vertexFinalCharge k t ≥ |ι| / k ≥ 2 + 1 / k`. -/
theorem two_add_inv_le_vertexFinalCharge_of_two_mul_add_one_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ Fintype.card ι) {t : ι → ℕ}
    (ht : ∀ i, 1 ≤ t i ∧ t i ≤ 2 * k - 1) :
    2 + 1 / (k : ℝ) ≤ vertexFinalCharge k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_nonneg : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_le :
      (∑ i : ι, ((t i : ℝ) - 1)) ≤ (Fintype.card ι : ℝ) * (2 * (k : ℝ) - 2) := by
    calc
      (∑ i : ι, ((t i : ℝ) - 1)) ≤ ∑ _i : ι, (2 * (k : ℝ) - 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : (t i : ℝ) ≤ 2 * (k : ℝ) - 1 := by
          have hti : t i + 1 ≤ 2 * k := by have := ht i; omega
          have hcast : ((t i + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr hti
          push_cast at hcast
          linarith
        linarith
      _ = (Fintype.card ι : ℝ) * (2 * (k : ℝ) - 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd_cast : 2 * (k : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hd
  calc
    2 + 1 / (k : ℝ) = (2 * (k : ℝ) + 1) / (k : ℝ) := by field_simp [hk_ne]
    _ ≤ (Fintype.card ι : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right hd_cast hk_pos.le
    _ = (Fintype.card ι : ℝ) -
        (1 / (2 * (k : ℝ))) * ((Fintype.card ι : ℝ) * (2 * (k : ℝ) - 2)) := by
      field_simp [hk_ne]
      ring
    _ ≤ (Fintype.card ι : ℝ) - (1 / (2 * (k : ℝ))) * ∑ i : ι, ((t i : ℝ) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le h2k_nonneg
      linarith
    _ = vertexFinalCharge k t := (vertexFinalCharge_def k t).symm

/-- The **quota constraint graph** `J` on `ι`, in which distinct indices `i ≠ j` are adjacent
if and only if `k < q i + q j`. -/
def quotaConstraintGraph {ι : Type*} (k : ℕ) (q : ι → ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ k < q i + q j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `quotaConstraintGraph` over a decidable index type. -/
instance instDecidableRelQuotaConstraintGraphAdj {ι : Type*} [DecidableEq ι] (k : ℕ)
    (q : ι → ℕ) : DecidableRel (quotaConstraintGraph k q).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ k < q i + q j))

/-- Definitional expansion of adjacency in `quotaConstraintGraph`. -/
theorem quotaConstraintGraph_def {ι : Type*} (k : ℕ) (q : ι → ℕ) :
    (quotaConstraintGraph k q).Adj = fun i j ↦ i ≠ j ∧ k < q i + q j := by
  rfl

@[simp, grind =]
theorem quotaConstraintGraph_adj {ι : Type*} {k : ℕ} {q : ι → ℕ} {i j : ι} :
    (quotaConstraintGraph k q).Adj i j ↔ i ≠ j ∧ k < q i + q j := by
  rfl

/-- Whenever `∑ i, q i ≤ 2 * k`, the quota constraint graph `quotaConstraintGraph k q` contains no
two vertex-disjoint edges, and therefore is edgeless, has all edges incident to a star center, or
consists of the three edges of a triangle. -/
theorem quotaConstraintGraph_empty_or_star_or_triangle {ι : Type*} [Fintype ι] {k : ℕ}
    {q : ι → ℕ} (hsum : ∑ i : ι, q i ≤ 2 * k) :
    (∀ u v, ¬ (quotaConstraintGraph k q).Adj u v) ∨
      (∃ c : ι, ∀ u v, (quotaConstraintGraph k q).Adj u v → u = c ∨ v = c) ∨
      (∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ u v, (quotaConstraintGraph k q).Adj u v ↔
          s(u, v) = s(a, b) ∨ s(u, v) = s(a, c) ∨ s(u, v) = s(b, c)) := by
  classical
  refine empty_or_star_or_triangle_of_no_disjoint_edges (quotaConstraintGraph k q) ?_
  intro a b c d hab hcd
  rw [quotaConstraintGraph_adj] at hab hcd
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hac, had, hbc, hbd⟩
  have ha_not : a ∉ ({b, c, d} : Finset ι) := by simp [hab.1, hac, had]
  have hb_not : b ∉ ({c, d} : Finset ι) := by simp [hbc, hbd]
  have hc_not : c ∉ ({d} : Finset ι) := by simp [hcd.1]
  have hfour :
      q a + (q b + (q c + q d)) = ∑ i ∈ ({a, b, c, d} : Finset ι), q i := by
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton]
  have hle_univ : ∑ i ∈ ({a, b, c, d} : Finset ι), q i ≤ ∑ i : ι, q i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

/-- Triangle thread-length lower bound: for any deficient list `t : ι → ℕ` with
`1 ≤ t i ≤ 2 * k - 1`, any three pairwise distinct indices `a, b, c : ι` satisfy
`2 * k + 2 ≤ t a + t b + t c`. -/
theorem two_mul_add_two_le_add_three_of_isDeficientThreadList {ι : Type*} [Fintype ι] {k : ℕ}
    {t : ι → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ 2 * k - 1) (hdef : IsDeficientThreadList k t)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * k + 2 ≤ t a + t b + t c := by
  classical
  let T : Finset ι := {a, b, c}
  have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  have hb_not : b ∉ ({c} : Finset ι) := by simp [hbc]
  have hT_card : T.card = 3 := by
    change ({a, b, c} : Finset ι).card = 3
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_singleton]
  have hT_sum_t : ∑ i ∈ T, t i = t a + t b + t c := by
    change ∑ i ∈ ({a, b, c} : Finset ι), t i = t a + t b + t c
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
    omega
  have hd_ge : 3 ≤ Fintype.card ι := by
    rw [← hT_card]
    exact Finset.card_le_univ T
  rcases eq_or_lt_of_le hd_ge with hd_eq | hd_gt
  · have hT_univ : T = Finset.univ := Finset.eq_univ_of_card T (hT_card.trans hd_eq)
    have hsum_all : (∑ i : ι, t i) = t a + t b + t c := by
      rw [← hT_univ, hT_sum_t]
    have hdef' := isDeficientThreadList_iff.mp hdef
    rw [← hd_eq, hsum_all] at hdef'
    omega
  · let q : ι → ℕ := fun i ↦ k - t i / 2
    have hq_sum_le : (∑ i : ι, q i) ≤ 2 * k := (card_le_sum_quota_and_le_two_mul ht hdef).2
    have hT_sum_q : ∑ i ∈ T, q i = q a + q b + q c := by
      change ∑ i ∈ ({a, b, c} : Finset ι), q i = q a + q b + q c
      rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
      omega
    have hsplit : (∑ i ∈ T, q i) + (∑ i ∈ Finset.univ \ T, q i) = ∑ i : ι, q i :=
      Finset.sum_add_sum_compl T q
    have hcompl_card : (Finset.univ \ T).card = Fintype.card ι - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT_card]
    have hcompl_le : Fintype.card ι - 3 ≤ ∑ i ∈ Finset.univ \ T, q i := by
      rw [← hcompl_card]
      calc
        (Finset.univ \ T).card = ∑ _i ∈ Finset.univ \ T, 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ \ T, q i := Finset.sum_le_sum fun i _ ↦ by
          dsimp [q]; have hi := ht i; omega
    have hq_tri : (q a + q b + q c) + (Fintype.card ι - 3) ≤ 2 * k := by
      rw [hT_sum_q] at hsplit
      omega
    have hta := ht a
    have htb := ht b
    have htc := ht c
    dsimp [q] at hq_tri
    omega

end DeficientListsAndConstraintGraph

/-! ### 2. Thread-Gluing Back onto `G` via the Constant-Weight Quota Theorem -/

section ThreadGluing

/-- Every far endpoint `incidentEnd ... u` lies outside `removedVerts ...`. -/
theorem incidentEnd_notMem_removedVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    incidentEnd hconn hmin hthree hnocyc hv u ∉ removedVerts hconn hmin hthree hnocyc hv := by
  rw [removedVerts_def]
  exact incidentEnd_notMem_deletedSubVerts hconn hmin hthree hnocyc hv Finset.univ u

/-- Local thread-gluing lemma: if a `3⁺`-vertex `v` has a deficient list of incident maximal
thread lengths bounded by `2 * k - 1`, and the induced subgraph on `V \ removedVerts` admits a
`(2k + 1 : k)`-coloring `c_old` whose far-end colors are `(t u₁ + t u₂)`-compatible across every
edge `u₁ u₂` of the quota constraint graph, then `G` itself admits a `(2k + 1 : k)`-coloring. -/
theorem nonempty_hom_kneserGraph_of_deficient_oldVerts_coloring {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {k : ℕ} (hk : 1 ≤ k)
    (hlen : ∀ u : G.neighborFinset v, incidentLen hconn hmin hthree hnocyc hv u ≤ 2 * k - 1)
    (hdef : IsDeficientThreadList k (incidentLen hconn hmin hthree hnocyc hv))
    (c_old : G.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} →g
      kneserGraph (Fin (2 * k + 1)) k)
    (hcompat : ∀ u₁ u₂ : G.neighborFinset v,
      (quotaConstraintGraph k
        (fun u ↦ k - incidentLen hconn hmin hthree hnocyc hv u / 2)).Adj u₁ u₂ →
      IsThreadCompatible k
        (incidentLen hconn hmin hthree hnocyc hv u₁ +
          incidentLen hconn hmin hthree hnocyc hv u₂)
        (c_old ⟨incidentEnd hconn hmin hthree hnocyc hv u₁,
          incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₁⟩)
        (c_old ⟨incidentEnd hconn hmin hthree hnocyc hv u₂,
          incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u₂⟩)) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  let ι := G.neighborFinset v
  let t : ι → ℕ := incidentLen hconn hmin hthree hnocyc hv
  let p : ι → ℕ := fun u ↦ t u % 2
  let q : ι → ℕ := fun u ↦ k - t u / 2
  let X : ι → {s : Finset (Fin (2 * k + 1)) // s.card = k} := fun u ↦
    c_old ⟨incidentEnd hconn hmin hthree hnocyc hv u,
      incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u⟩
  let A : ι → Finset (Fin (2 * k + 1)) := fun u ↦ threadTarget (t u) (X u)
  have ht_bounds : ∀ u : ι, 1 ≤ t u ∧ t u ≤ 2 * k - 1 := fun u ↦
    ⟨one_le_incidentLen hconn hmin hthree hnocyc hv u, hlen u⟩
  have hp_le : ∀ u : ι, p u ≤ 1 := fun u ↦ by dsimp [p]; omega
  have hA_card : ∀ u : ι, (A u).card = k + p u := fun u ↦ card_threadTarget (X u)
  have hq_bounds : ∀ u : ι, 1 ≤ q u ∧ q u ≤ k := fun u ↦ by
    dsimp [q]; have hu := ht_bounds u; omega
  have hpair : ∀ u₁ u₂ : ι, u₁ ≠ u₂ → q u₁ + q u₂ ≤ (A u₁ ∩ A u₂).card + k := by
    intro u₁ u₂ hne
    by_cases hgt : k < q u₁ + q u₂
    · have hadjJ : (quotaConstraintGraph k q).Adj u₁ u₂ :=
        quotaConstraintGraph_adj.mpr ⟨hne, hgt⟩
      have hc := hcompat u₁ u₂ hadjJ
      have hu₁ : t u₁ ≤ 2 * k := by have := (ht_bounds u₁).2; omega
      have hu₂ : t u₂ ≤ 2 * k := by have := (ht_bounds u₂).2; omega
      exact (isThreadCompatible_add_iff_quota_pairOverlap hu₁ hu₂ (X u₁) (X u₂)).mp hc
    · omega
  have htot : 2 * (∑ u : ι, q u) + (Finset.univ.filter fun u : ι ↦ p u = 0).card ≤ 4 * k + 1 :=
    (isDeficientThreadList_iff_totalQuota ht_bounds).mp hdef
  obtain ⟨S₀, hS₀_card, hS₀_inter⟩ :=
    exists_subset_card_eq_le_card_inter hk (Fintype.card_fin (2 * k + 1))
      hp_le hA_card hq_bounds hpair htot
  let S : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨S₀, hS₀_card⟩
  let walkOf : (u : ι) → G.Walk v (incidentEnd hconn hmin hthree hnocyc hv u) :=
    incidentWalk hconn hmin hthree hnocyc hv
  have hex_col : ∀ u : ι,
      ∃ col : (walkOf u).toSubgraph.coe →g kneserGraph (Fin (2 * k + 1)) k,
        col ⟨v, (walkOf u).mem_verts_toSubgraph.mpr (walkOf u).start_mem_support⟩ = S ∧
          col ⟨incidentEnd hconn hmin hthree hnocyc hv u,
            (walkOf u).mem_verts_toSubgraph.mpr (walkOf u).end_mem_support⟩ = X u := by
    intro u
    have hpath : (walkOf u).IsPath :=
      (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isPath
    rw [walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible hpath hk]
    have hcompat_u : IsThreadCompatible k (t u) S (X u) :=
      (isThreadCompatible_iff_le_card_inter_threadTarget S (X u)).mpr (hS₀_inter u)
    simpa [walkOf, t, incidentLen_def] using hcompat_u
  let colOf : (u : ι) → (walkOf u).toSubgraph.coe →g kneserGraph (Fin (2 * k + 1)) k :=
    fun u ↦ (hex_col u).choose
  have hcol_start : ∀ u : ι,
      colOf u ⟨v, (walkOf u).mem_verts_toSubgraph.mpr (walkOf u).start_mem_support⟩ = S :=
    fun u ↦ (hex_col u).choose_spec.1
  have hcol_end : ∀ u : ι,
      colOf u ⟨incidentEnd hconn hmin hthree hnocyc hv u,
        (walkOf u).mem_verts_toSubgraph.mpr (walkOf u).end_mem_support⟩ = X u :=
    fun u ↦ (hex_col u).choose_spec.2
  have hint_ex : ∀ {w : V},
      w ∈ removedVerts hconn hmin hthree hnocyc hv → w ≠ v →
        ∃ u : ι, w ∈ walkInternalVerts (walkOf u) := by
    intro w hw hwv
    rw [removedVerts_def, mem_deletedSubVerts] at hw
    rcases hw with rfl | ⟨u, _, hwu⟩
    · exact False.elim (hwv rfl)
    · exact ⟨u, hwu⟩
  have hint_mem_sub : ∀ {u : ι} {w : V},
      w ∈ walkInternalVerts (walkOf u) → w ∈ (walkOf u).toSubgraph.verts := by
    intro u w hwu
    have hpath := (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isPath
    exact (walkOf u).mem_verts_toSubgraph.mpr ((mem_walkInternalVerts_iff_of_isPath hpath).mp hwu).1
  let cFun : V → {s : Finset (Fin (2 * k + 1)) // s.card = k} := fun w ↦
    if hw : w ∈ removedVerts hconn hmin hthree hnocyc hv then
      if hwv : w = v then S
      else
        let u := (hint_ex hw hwv).choose
        colOf u ⟨w, hint_mem_sub (hint_ex hw hwv).choose_spec⟩
    else
      c_old ⟨w, hw⟩
  have hcFun_agree : ∀ (u : ι) (w : V) (hw_sub : w ∈ (walkOf u).toSubgraph.verts),
      cFun w = colOf u ⟨w, hw_sub⟩ := by
    intro u w hw_sub
    have hw_supp : w ∈ (walkOf u).support := (walkOf u).mem_verts_toSubgraph.mp hw_sub
    by_cases hwv : w = v
    · subst hwv
      have hv_rem : w ∈ removedVerts hconn hmin hthree hnocyc hv := by
        rw [removedVerts_def, mem_deletedSubVerts]
        exact Or.inl rfl
      simp only [cFun, hv_rem, ↓reduceDIte]
      rw [← hcol_start u]
    · by_cases hwe : w = incidentEnd hconn hmin hthree hnocyc hv u
      · subst hwe
        have hnot_rem := incidentEnd_notMem_removedVerts hconn hmin hthree hnocyc hv u
        simp only [cFun, hnot_rem, ↓reduceDIte]
        exact (hcol_end u).symm
      · have hpath := (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isPath
        have hwu_int : w ∈ walkInternalVerts (walkOf u) :=
          (mem_walkInternalVerts_iff_of_isPath hpath).mpr ⟨hw_supp, hwv, hwe⟩
        have hw_rem : w ∈ removedVerts hconn hmin hthree hnocyc hv := by
          rw [removedVerts_def, mem_deletedSubVerts]
          exact Or.inr ⟨u, Finset.mem_univ u, hwu_int⟩
        simp only [cFun, hw_rem, hwv, ↓reduceDIte]
        set u' := (hint_ex hw_rem hwv).choose
        have hwu'_int : w ∈ walkInternalVerts (walkOf u') := (hint_ex hw_rem hwv).choose_spec
        have hu_eq : u' = u := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (disjoint_walkInternalVerts_incidentWalk hconn hmin hthree hnocyc hv hne)
            hwu'_int hwu_int
        subst hu_eq
        rfl
  refine ⟨{ toFun := cFun
            map_rel' := fun {x y} hxy ↦ ?_ }⟩
  by_cases hhit :
      x ∈ removedVerts hconn hmin hthree hnocyc hv ∨
        y ∈ removedVerts hconn hmin hthree hnocyc hv
  · obtain ⟨u, he⟩ := (adj_hits_removedVerts_iff hconn hmin hthree hnocyc hv hxy).mp hhit
    have hadj_sub : (walkOf u).toSubgraph.Adj x y :=
      (walkOf u).toSubgraph.mem_edgeSet.mp ((walkOf u).mem_edges_toSubgraph.mpr he)
    have hx_sub : x ∈ (walkOf u).toSubgraph.verts := hadj_sub.fst_mem
    have hy_sub : y ∈ (walkOf u).toSubgraph.verts := hadj_sub.snd_mem
    rw [hcFun_agree u x hx_sub, hcFun_agree u y hy_sub]
    exact (colOf u).map_rel hadj_sub
  · push Not at hhit
    rcases hhit with ⟨hx_not, hy_not⟩
    simp only [cFun, hx_not, hy_not, ↓reduceDIte]
    exact c_old.map_rel hxy

end ThreadGluing

/-! ### 3. Global Discharging and the Average-Degree Lower Bound -/

section GlobalDischarging

/-- Charge-conservation identity: in a finite connected simple graph `G` with minimum degree at
least `2`, at least one `3⁺`-vertex, no pendent cycle, and `1 ≤ k`, the total degree sum equals
`(2 + 1 / k) * |{w | deg(w) = 2}|` plus the sum of `vertexFinalCharge k` across all
`3⁺`-vertices. -/
theorem sum_degrees_eq_discharging_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) {k : ℕ} (hk : 1 ≤ k) :
    (∑ w : V, (G.degree w : ℝ)) =
      (2 + 1 / (k : ℝ)) * ((Finset.univ.filter fun w : V ↦ G.degree w = 2).card : ℝ) +
        ∑ v : {w : V // 3 ≤ G.degree w},
          vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2) := by
  classical
  let D₂ : Finset V := Finset.univ.filter fun w : V ↦ G.degree w = 2
  let D₃ : Finset V := Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdisj : Disjoint D₂ D₃ := by
    refine Finset.disjoint_left.mpr fun w hw₂ hw₃ ↦ ?_
    have h2 := (Finset.mem_filter.mp hw₂).2
    have h3 := (Finset.mem_filter.mp hw₃).2
    omega
  have hunion : D₂ ∪ D₃ = Finset.univ := by
    ext w
    change w ∈ (Finset.univ.filter fun w : V ↦ G.degree w = 2) ∪
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w) ↔ w ∈ Finset.univ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hw := hmin w
    omega
  have hdeg_split :
      (∑ w : V, (G.degree w : ℝ)) =
        2 * (D₂.card : ℝ) + ∑ v : {w : V // 3 ≤ G.degree w}, (G.degree v.1 : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hsum₂ : (∑ w ∈ D₂, (G.degree w : ℝ)) = 2 * (D₂.card : ℝ) := by
      calc
        (∑ w ∈ D₂, (G.degree w : ℝ)) = ∑ _w ∈ D₂, (2 : ℝ) :=
          Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]; norm_num
        _ = 2 * (D₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum₃ :
        (∑ w ∈ D₃, (G.degree w : ℝ)) = ∑ v : {w : V // 3 ≤ G.degree w}, (G.degree v.1 : ℝ) := by
      refine Finset.sum_subtype D₃ (fun w ↦ ?_) fun w ↦ (G.degree w : ℝ)
      simp [D₃]
    rw [hsum₂, hsum₃]
  have hcharge_sum :
      (∑ v : {w : V // 3 ≤ G.degree w},
          vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2)) =
        (∑ v : {w : V // 3 ≤ G.degree w}, (G.degree v.1 : ℝ)) -
          (1 / (k : ℝ)) * (D₂.card : ℝ) := by
    have hcongr :
        (∑ v : {w : V // 3 ≤ G.degree w},
            vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2)) =
          ∑ v : {w : V // 3 ≤ G.degree w},
            ((G.degree v.1 : ℝ) -
              (1 / (2 * (k : ℝ))) *
                ((∑ u : G.neighborFinset v.1,
                  (incidentLen hconn hmin hthree hnocyc v.2 u - 1) : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [vertexFinalCharge_def]
      have hcard_nb : Fintype.card (G.neighborFinset v.1) = G.degree v.1 := by
        rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]
      have hsub_sum :
          (∑ u : G.neighborFinset v.1,
              ((incidentLen hconn hmin hthree hnocyc v.2 u : ℝ) - 1)) =
            ((∑ u : G.neighborFinset v.1,
              (incidentLen hconn hmin hthree hnocyc v.2 u - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Nat.cast_sub (one_le_incidentLen hconn hmin hthree hnocyc v.2 u), Nat.cast_one]
      rw [hcard_nb, hsub_sum]
    have hinc_sum :
        (∑ v : {w : V // 3 ≤ G.degree w},
            ((∑ u : G.neighborFinset v.1,
              (incidentLen hconn hmin hthree hnocyc v.2 u - 1) : ℕ) : ℝ)) =
          2 * (D₂.card : ℝ) := by
      rw [← Nat.cast_sum,
        sum_threePlus_incidentLen_sub_one_eq_two_mul_card_degree_eq_two hconn hmin hthree hnocyc]
      push_cast
      rfl
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, hinc_sum]
    field_simp [hk_ne]
  rw [hdeg_split, hcharge_sum]
  ring

/-- Global discharging average-degree bound: if `G` is a finite connected simple graph with minimum
degree at least `2`, at least one `3⁺`-vertex, and no pendent cycle, `1 ≤ k`, and no `3⁺`-vertex of
`G` has a deficient list of incident thread lengths, then `2 + 1 / k ≤ G.averageDegree`. -/
theorem two_add_inv_le_averageDegree_of_no_deficient {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) {k : ℕ} (hk : 1 ≤ k)
    (hno_def : ∀ (v : V) (hv : 3 ≤ G.degree v),
      ¬ IsDeficientThreadList k (incidentLen hconn hmin hthree hnocyc hv)) :
    2 + 1 / (k : ℝ) ≤ G.averageDegree := by
  classical
  have : Nonempty V := let ⟨w₀, _⟩ := hthree; ⟨w₀⟩
  let D₂ : Finset V := Finset.univ.filter fun w : V ↦ G.degree w = 2
  let D₃ : Finset V := Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w
  have hdisj : Disjoint D₂ D₃ := by
    refine Finset.disjoint_left.mpr fun w hw₂ hw₃ ↦ ?_
    have h2 := (Finset.mem_filter.mp hw₂).2
    have h3 := (Finset.mem_filter.mp hw₃).2
    omega
  have hunion : D₂ ∪ D₃ = Finset.univ := by
    ext w
    change w ∈ (Finset.univ.filter fun w : V ↦ G.degree w = 2) ∪
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w) ↔ w ∈ Finset.univ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hw := hmin w
    omega
  have hcard_part : Fintype.card V = D₂.card + Fintype.card {w : V // 3 ≤ G.degree w} := by
    have hcard_u : Fintype.card V = (D₂ ∪ D₃).card := by rw [hunion, Finset.card_univ]
    rw [hcard_u, Finset.card_union_of_disjoint hdisj, Fintype.card_subtype]
  have hcharge_ge : ∀ v : {w : V // 3 ≤ G.degree w},
      2 + 1 / (k : ℝ) ≤ vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2) := by
    intro v
    by_contra hlt
    push Not at hlt
    have hdef := (vertexFinalCharge_lt_iff_isDeficientThreadList hk
      (one_le_incidentLen hconn hmin hthree hnocyc v.2)).mp hlt
    exact hno_def v.1 v.2 hdef
  have hsum₃_ge :
      (2 + 1 / (k : ℝ)) * (Fintype.card {w : V // 3 ≤ G.degree w} : ℝ) ≤
        ∑ v : {w : V // 3 ≤ G.degree w},
          vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2) := by
    calc
      (2 + 1 / (k : ℝ)) * (Fintype.card {w : V // 3 ≤ G.degree w} : ℝ) =
          ∑ _v : {w : V // 3 ≤ G.degree w}, (2 + 1 / (k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v : {w : V // 3 ≤ G.degree w},
          vertexFinalCharge k (incidentLen hconn hmin hthree hnocyc v.2) :=
        Finset.sum_le_sum fun v _ ↦ hcharge_ge v
  have hdeg_ge :
      (2 + 1 / (k : ℝ)) * (Fintype.card V : ℝ) ≤ ∑ w : V, (G.degree w : ℝ) := by
    rw [sum_degrees_eq_discharging_sum hconn hmin hthree hnocyc hk, hcard_part]
    push_cast
    linarith
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul :
      (2 + 1 / (k : ℝ)) * (Fintype.card V : ℝ) ≤ G.averageDegree * (Fintype.card V : ℝ) := by
    rwa [averageDegree_mul_card_eq_sum_degrees]
  exact le_of_mul_le_mul_right hmul hV_pos

/-- Global discharging maximum-average-degree bound: under the same structural assumptions as
`two_add_inv_le_averageDegree_of_no_deficient`, `2 + 1 / k ≤ G.maxAverageDegree`. -/
theorem two_add_inv_le_maxAverageDegree_of_no_deficient {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) {k : ℕ} (hk : 1 ≤ k)
    (hno_def : ∀ (v : V) (hv : 3 ≤ G.degree v),
      ¬ IsDeficientThreadList k (incidentLen hconn hmin hthree hnocyc hv)) :
    2 + 1 / (k : ℝ) ≤ G.maxAverageDegree := by
  have : Nonempty V := let ⟨w₀, _⟩ := hthree; ⟨w₀⟩
  exact (two_add_inv_le_averageDegree_of_no_deficient hconn hmin hthree hnocyc hk hno_def).trans
    (averageDegree_le_maxAverageDegree G)

end GlobalDischarging

/-! ### 4. Denley's Odd-Girth Formula for `KG(2k + 1, k)`, `KG(5, 2) ↛ KG(9, 4)`, and `k = 1` -/

section KneserOddGirthAndGreedyCase

/-- Denley's odd-girth formula (extended odd-girth form): for `1 ≤ k`, the Kneser graph
`kneserGraph (Fin (2 * k + 1)) k` has extended odd girth `2 * k + 1`. -/
theorem eoddGirth_kneserGraph_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin (2 * k + 1)) k).eoddGirth = 2 * k + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f⟩ := nonempty_hom_kneserGraph_cycleGraph hk (Or.inr le_rfl)
    have hm : 2 * k + 1 = (2 * k - 2) + 3 := by omega
    have hc : (cycleGraph.cycle (2 * k - 2)).IsCycle := cycleGraph.isCycle_cycle
    have hlen : (cycleGraph.cycle (2 * k - 2)).length = (2 * k - 2) + 3 :=
      cycleGraph.length_cycle
    have hodd : Odd (cycleGraph.cycle (2 * k - 2)).length := by
      rw [hlen, ← hm]
      exact ⟨k, rfl⟩
    have hcyc_le : (cycleGraph (2 * k + 1)).eoddGirth ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
      rw [hm]
      simpa [hlen] using hc.eoddGirth_le_length hodd
    have hhom_le :
        (kneserGraph (Fin (2 * k + 1)) k).eoddGirth ≤ (cycleGraph (2 * k + 1)).eoddGirth :=
      hom_eoddGirth_le f
    exact hhom_le.trans (by simpa [Nat.cast_add, Nat.cast_mul] using hcyc_le)
  · rw [le_eoddGirth]
    intro S w _ hodd
    have hcompat : IsThreadCompatible k w.length S S :=
      walk_isThreadCompatible_of_hom_kneserGraph w hk SimpleGraph.Hom.id
    have hinter : (S.1 ∩ S.1).card ≤ (w.length - 1) / 2 :=
      (isThreadCompatible_iff_of_odd hodd).mp hcompat
    rw [Finset.inter_self, S.2] at hinter
    obtain ⟨m, hm⟩ := hodd
    have hlen_ge : 2 * k + 1 ≤ w.length := by omega
    exact_mod_cast hlen_ge

/-- For `1 ≤ k`, the Kneser graph `kneserGraph (Fin (2 * k + 1)) k` is not bipartite. -/
theorem not_isBipartite_kneserGraph_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ (kneserGraph (Fin (2 * k + 1)) k).IsBipartite := by
  rw [← eoddGirth_ne_top, eoddGirth_kneserGraph_two_mul_add_one hk]
  have hcast : (2 * (k : ℕ∞) + 1) = ((2 * k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast]
  exact ENat.natCast_ne_top (2 * k + 1)

/-- Denley's odd-girth formula (`ℕ`-valued form): for `1 ≤ k`, the Kneser graph
`kneserGraph (Fin (2 * k + 1)) k` has odd girth `2 * k + 1`. -/
theorem oddGirth_kneserGraph_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin (2 * k + 1)) k).oddGirth = 2 * k + 1 := by
  rw [oddGirth_def, eoddGirth_kneserGraph_two_mul_add_one hk]
  have hcast : (2 * (k : ℕ∞) + 1) = ((2 * k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast, ENat.toNat_natCast]

/-- The Petersen graph `KG(5, 2)` has extended odd girth `5`. -/
theorem eoddGirth_kneserGraph_five_two : (kneserGraph (Fin 5) 2).eoddGirth = 5 := by
  have h := eoddGirth_kneserGraph_two_mul_add_one (k := 2) (by omega)
  norm_num at h ⊢
  exact h

/-- The Petersen graph `KG(5, 2)` has odd girth `5`. -/
theorem oddGirth_kneserGraph_five_two : (kneserGraph (Fin 5) 2).oddGirth = 5 := by
  simpa using oddGirth_kneserGraph_two_mul_add_one (k := 2) (by omega)

/-- The Kneser graph `KG(9, 4)` has extended odd girth `9`. -/
theorem eoddGirth_kneserGraph_nine_four : (kneserGraph (Fin 9) 4).eoddGirth = 9 := by
  have h := eoddGirth_kneserGraph_two_mul_add_one (k := 4) (by omega)
  norm_num at h ⊢
  exact h

/-- The Kneser graph `KG(9, 4)` has odd girth `9`. -/
theorem oddGirth_kneserGraph_nine_four : (kneserGraph (Fin 9) 4).oddGirth = 9 := by
  simpa using oddGirth_kneserGraph_two_mul_add_one (k := 4) (by omega)

/-- There is no graph homomorphism from `KG(5, 2)` to `KG(9, 4)`, because `KG(5, 2)` has odd girth
`5` whereas `KG(9, 4)` has odd girth `9`. -/
theorem isEmpty_hom_kneserGraph_five_two_nine_four :
    IsEmpty (kneserGraph (Fin 5) 2 →g kneserGraph (Fin 9) 4) := by
  refine ⟨fun f ↦ ?_⟩
  have hle := hom_eoddGirth_le f
  rw [eoddGirth_kneserGraph_five_two, eoddGirth_kneserGraph_nine_four] at hle
  norm_num at hle

/-- Greedy `k = 1` coloring bound: every finite simple graph with `maxAverageDegree < 3` is
`2`-degenerate (every nonempty subgraph has a vertex of degree at most `2`) and hence
`3`-colorable. -/
theorem colorable_three_of_maxAverageDegree_lt_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmad : G.maxAverageDegree < 3) : G.Colorable 3 := by
  have hdeg : G.IsSubgraphDegenerate 2 :=
    isSubgraphDegenerate_of_maxAverageDegree_lt (d := 2) (by norm_num; linarith)
  exact hdeg.colorable_of_finite

/-- Kneser `(3 : 1)`-coloring form of the greedy `k = 1` case: every finite simple graph with
`maxAverageDegree < 3` admits a homomorphism to `kneserGraph (Fin 3) 1`. -/
theorem nonempty_hom_kneserGraph_three_one_of_maxAverageDegree_lt_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree < 3) :
    Nonempty (G →g kneserGraph (Fin 3) 1) := by
  obtain ⟨col⟩ := colorable_three_of_maxAverageDegree_lt_three hmad
  exact ⟨(kneserGraphOneIsoTop (Fin 3)).symm.toHom.comp col⟩

end KneserOddGirthAndGreedyCase

end Papers.arxiv_2608_15257
