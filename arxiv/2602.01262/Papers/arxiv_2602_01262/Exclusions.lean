module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01262.Decomposition

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Structural Degree Exclusions in the Extremal Penalty Range

This module formalizes Section 3 of Milan Bašić, *Trees with maximum
$\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`), proving the
degree-$5$, degree-$4$, and degree-$3$ exclusion lemmas (Lemmas 3.1–3.5) for trees
$T \in \mathcal{T}_n^{(6)}$ (`IsMaxDegSixTree T`) with penalty $P(T) \le 40$, and characterizing
the exceptional pattern `(E1)` (`IsExceptionalPatternE1`) at $P(T) = 40$, $n \equiv 3 \pmod 6$.

## Main declarations

* `edgeDegreeCount_eq_zero_of_degreeCount_eq_zero`, `mul_edgeDegreeCount_le_penalty`,
  `edgeDegreeCount_eq_zero_of_penalty_lt`, `IsMaxDegSixTree.six_mul_degreeCount_six_sub_card`:
  multiplicity vanishing, single-pair penalty bounds, and the universal congruence identity.
* `IsMaxDegSixTree.degreeCount_five_eq_zero_of_penalty_le_thirty`,
  `IsMaxDegSixTree.degreeCount_five_eq_zero_or_forty_exception`,
  `IsMaxDegSixTree.degreeCount_five_eq_zero_of_penalty_lt_forty`,
  `IsMaxDegSixTree.degreeCount_five_eq_zero_of_penalty_le_forty`,
  `lemma_3_1_item2_counterexample`: Lemma 3.1, its sharp boundary classification, and a $35$-vertex
  realization.
* `IsMaxDegSixTree.degreeCount_four_eq_zero_of_penalty_lt_thirty`,
  `IsMaxDegSixTree.degreeCount_four_eq_zero_of_penalty_le_thirty`,
  `IsMaxDegSixTree.degreeCount_four_eq_zero_of_penalty_eq_thirty`,
  `IsMaxDegSixTree.degreeCount_four_eq_zero_of_penalty_le_forty`: Lemma 3.2 excluding degree $4$.
* `IsMaxDegSixTree.degreeCount_three_eq_zero_of_penalty_le_ten`,
  `IsMaxDegSixTree.degreeCount_three_eq_zero_of_penalty_le_twentyTwo`,
  `IsMaxDegSixTree.degreeCount_three_eq_zero_of_penalty_le_thirty`, `IsExceptionalPatternE1`,
  `IsMaxDegSixTree.degreeCount_three_eq_zero_or_exceptionalPatternE1`: Lemmas 3.3–3.5 and `(E1)`.

## Source correspondence

* Lemma 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4, and Lemma 3.5.

## Formalization Notes

In Lemma 3.1 (`\label{lem:no5-threshold}`, Case 1: $n_5 = 1$, line 488 of `arXiv:2602.01262v1`),
inferring $P(T) = 38$ from $P(T) \le 40$ overlooks replacing one $(2, 5)$-edge ($F(2, 5) = 38/5$)
with one $(5, 6)$-edge ($F(5, 6) = 48/5$), giving $P(T) = 40$ and $n \equiv 5 \pmod 6$. This is
realized on $35$ vertices by `lemma_3_1_item2_counterexample` and classified sharply in
`IsMaxDegSixTree.degreeCount_five_eq_zero_or_forty_exception`.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Reusable Penalty, Multiplicity, and Congruence Helpers -/

section Helpers

variable {V W : Type*}

/-- If `G` has no vertices of degree `i`, then `m_{i,j}(G) = 0`. -/
theorem edgeDegreeCount_eq_zero_of_degreeCount_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {i : ℕ} (hi : G.degreeCount i = 0) (j : ℕ) :
    G.edgeDegreeCount i j = 0 := by
  have h := edgeDegreeCount_le_mul_degreeCount (G := G) i j
  rw [hi, mul_zero, Nat.le_zero] at h; exact h

/-- Symmetric form of `edgeDegreeCount_eq_zero_of_degreeCount_eq_zero` in the second argument. -/
theorem edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (i : ℕ) {j : ℕ} (hj : G.degreeCount j = 0) :
    G.edgeDegreeCount i j = 0 := by
  rw [G.edgeDegreeCount_comm, edgeDegreeCount_eq_zero_of_degreeCount_eq_zero hj]

/-- If `G` has at most two vertices of degree `i`, then `m_{i,i}(G) ≤ 1`. -/
theorem edgeDegreeCount_self_le_one_of_degreeCount_le_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {i : ℕ} (h : G.degreeCount i ≤ 2) : G.edgeDegreeCount i i ≤ 1 := by
  classical
  rw [SimpleGraph.degreeCount_def] at h; by_contra! hgt
  rw [SimpleGraph.edgeDegreeCount_def, Finset.one_lt_card_iff] at hgt
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := hgt
  obtain ⟨he₁_adj, he₁_deg⟩ := Finset.mem_filter.mp he₁
  obtain ⟨he₂_adj, he₂_deg⟩ := Finset.mem_filter.mp he₂
  rw [mem_edgeFinset] at he₁_adj he₂_adj
  induction e₁ using Sym2.ind with | _ u₁ v₁ => induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    change s(G.degree u₁, G.degree v₁) = s(i, i) at he₁_deg
    change s(G.degree u₂, G.degree v₂) = s(i, i) at he₂_deg
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, or_self]
      at he₁_deg he₂_deg
    let A := Finset.univ.filter fun x : V ↦ G.degree x = i
    have hsub : ({u₁, v₁} : Finset V) ⊆ A := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_deg.1⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_deg.2⟩
    have hA_eq : ({u₁, v₁} : Finset V) = A := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (G.ne_of_adj he₁_adj)]; exact h)
    have hu₂ : u₂ ∈ ({u₁, v₁} : Finset V) :=
      hA_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂_deg.1⟩
    have hv₂ : v₂ ∈ ({u₁, v₁} : Finset V) :=
      hA_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂_deg.2⟩
    have hne₂ : u₂ ≠ v₂ := G.ne_of_adj he₂_adj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂ hv₂
    rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    · exact hne₂ rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact hne₂ rfl

/-- Single-term lower bound $F(i, j)\,m_{i,j}(G) \le P(G)$ for any $(i, j) \in S$. -/
theorem mul_edgeDegreeCount_le_penalty {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ × ℕ} (hp : p ∈ penaltyPairs) :
    penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ) ≤ penalty G := by
  simpa using sum_subset_le_penalty (G := G) (A := {p}) (Finset.singleton_subset_iff.mpr hp)

/-- If $P(G) < F(i, j)$ for $(i, j) \in S$, then $m_{i,j}(G) = 0$. -/
theorem edgeDegreeCount_eq_zero_of_penalty_lt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ × ℕ} (hp : p ∈ penaltyPairs) (hlt : penalty G < penaltyCoeff p.1 p.2) :
    G.edgeDegreeCount p.1 p.2 = 0 := by
  by_contra hne
  have hge : 1 ≤ (G.edgeDegreeCount p.1 p.2 : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hpos := (penaltyCoeff_pos_of_mem_penaltyPairs hp).le
  have hmul : penaltyCoeff p.1 p.2 ≤ penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ) := by
    nlinarith
  linarith [mul_edgeDegreeCount_le_penalty (G := G) hp]

private lemma zero_of_forall_penaltyPairs {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {a b : ℕ × ℕ} (h : ∀ p ∈ penaltyPairs, p ≠ a → p ≠ b → G.edgeDegreeCount p.1 p.2 = 0)
    (i j : ℕ) (hp : (i, j) ∈ penaltyPairs := by simp)
    (ha : (i, j) ≠ a := by simp) (hb : (i, j) ≠ b := by simp) :
    G.edgeDegreeCount i j = 0 := h (i, j) hp ha hb

/-- Exceptional edge-multiplicity pattern `(E1)` of Lemma 3.5. -/
def IsExceptionalPatternE1 (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  penalty T = 40 ∧ T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧
    T.edgeDegreeCount 1 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧
    ∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0

theorem isExceptionalPatternE1_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsExceptionalPatternE1 T =
      (penalty T = 40 ∧ T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧
        T.edgeDegreeCount 1 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧
        ∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0) := by rfl

@[simp]
theorem isExceptionalPatternE1_iff {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    IsExceptionalPatternE1 T ↔
      penalty T = 40 ∧ T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧
        T.edgeDegreeCount 1 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧
        ∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0 := by rfl

/-- Graph isomorphisms preserve `IsExceptionalPatternE1`. -/
theorem Iso.isExceptionalPatternE1_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsExceptionalPatternE1 G ↔ IsExceptionalPatternE1 H := by
  simp only [Papers.arxiv_2602_01262.isExceptionalPatternE1_iff, Iso.penalty_eq e,
    e.edgeDegreeCount_eq]

namespace IsMaxDegSixTree

variable {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]

/-- Universal congruence identity:
$m_{3,6} + m_{4,6} + m_{5,6} + 2m_{6,6} - \sum_{p \in S} m_p = 6n_6 - (n - 1)$. -/
theorem six_mul_degreeCount_six_sub_card (hT : IsMaxDegSixTree T) :
    (T.edgeDegreeCount 3 6 : ℤ) + T.edgeDegreeCount 4 6 + T.edgeDegreeCount 5 6 +
      2 * T.edgeDegreeCount 6 6 - ∑ p ∈ penaltyPairs, (T.edgeDegreeCount p.1 p.2 : ℤ) =
      6 * (T.degreeCount 6 : ℤ) - ((Fintype.card V : ℤ) - 1) := by
  have h7 := hT.seven_le_card
  have h6 : (T.edgeDegreeCount 1 6 : ℤ) + T.edgeDegreeCount 2 6 + T.edgeDegreeCount 3 6 +
      T.edgeDegreeCount 4 6 + T.edgeDegreeCount 5 6 + 2 * T.edgeDegreeCount 6 6 =
      6 * T.degreeCount 6 := by exact_mod_cast hT.handshake_deg_six
  have hedge : (T.edgeDegreeCount 1 6 : ℤ) + T.edgeDegreeCount 2 6 +
      ∑ p ∈ penaltyPairs, (T.edgeDegreeCount p.1 p.2 : ℤ) = (Fintype.card V : ℤ) - 1 := by
    have h := hT.sum_edgeDegreeCount_penaltyPairs
    have hz : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by omega
    rw [← hz]; exact_mod_cast h
  omega

private lemma sum_penaltyPairs_eq (hT : IsMaxDegSixTree T) :
    ∑ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 =
      T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 1 4 +
      T.edgeDegreeCount 1 5 + T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 +
      T.edgeDegreeCount 2 4 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 3 3 +
      T.edgeDegreeCount 3 4 + T.edgeDegreeCount 3 5 + T.edgeDegreeCount 3 6 +
      T.edgeDegreeCount 4 4 + T.edgeDegreeCount 4 5 + T.edgeDegreeCount 4 6 +
      T.edgeDegreeCount 5 5 + T.edgeDegreeCount 5 6 + T.edgeDegreeCount 6 6 := by
  have h11 := hT.edgeDegreeCount_one_one; rw [penaltyPairs_eq_insert]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff,
    and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, h11, zero_add]
  omega

private lemma edgeDegreeCount_six_six_add_card_eq (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 6 6 + Fintype.card V =
      6 * T.degreeCount 6 + 1 +
        (T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 1 4 +
          T.edgeDegreeCount 1 5 + T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 +
          T.edgeDegreeCount 2 4 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 3 3 +
          T.edgeDegreeCount 3 4 + T.edgeDegreeCount 3 5 + T.edgeDegreeCount 4 4 +
          T.edgeDegreeCount 4 5 + T.edgeDegreeCount 5 5) := by
  have h7 := hT.seven_le_card; have h6 := hT.handshake_deg_six
  have hedge := hT.sum_edgeDegreeCount_penaltyPairs; rw [hT.sum_penaltyPairs_eq] at hedge; omega

private abbrev tenPenaltyNat : ℕ :=
  300 * T.edgeDegreeCount 1 2 + 240 * T.edgeDegreeCount 1 3 + 175 * T.edgeDegreeCount 1 4 +
    96 * T.edgeDegreeCount 1 5 + 220 * T.edgeDegreeCount 2 2 + 180 * T.edgeDegreeCount 2 3 +
    135 * T.edgeDegreeCount 2 4 + 76 * T.edgeDegreeCount 2 5 + 160 * T.edgeDegreeCount 3 3 +
    135 * T.edgeDegreeCount 3 4 + 96 * T.edgeDegreeCount 3 5 + 40 * T.edgeDegreeCount 3 6 +
    130 * T.edgeDegreeCount 4 4 + 111 * T.edgeDegreeCount 4 5 + 75 * T.edgeDegreeCount 4 6 +
    112 * T.edgeDegreeCount 5 5 + 96 * T.edgeDegreeCount 5 6 + 100 * T.edgeDegreeCount 6 6

private abbrev reducedPenaltyNat : ℕ :=
  30 * T.edgeDegreeCount 1 2 + 24 * T.edgeDegreeCount 1 3 + 22 * T.edgeDegreeCount 2 2 +
    18 * T.edgeDegreeCount 2 3 + 16 * T.edgeDegreeCount 3 3 + 4 * T.edgeDegreeCount 3 6 +
    10 * T.edgeDegreeCount 6 6

private lemma ten_mul_penalty_eq_cast (hT : IsMaxDegSixTree T) :
    10 * penalty T = (tenPenaltyNat (T := T) : ℚ) := by
  have h11 : (T.edgeDegreeCount 1 1 : ℚ) = 0 := by exact_mod_cast hT.edgeDegreeCount_one_one
  rw [penalty_def, penaltyPairs_eq_insert]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff,
    and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, penaltyCoeff_1_1, penaltyCoeff_1_2, penaltyCoeff_1_3, penaltyCoeff_1_4,
    penaltyCoeff_1_5, penaltyCoeff_2_2, penaltyCoeff_2_3, penaltyCoeff_2_4, penaltyCoeff_2_5,
    penaltyCoeff_3_3, penaltyCoeff_3_4, penaltyCoeff_3_5, penaltyCoeff_3_6, penaltyCoeff_4_4,
    penaltyCoeff_4_5, penaltyCoeff_4_6, penaltyCoeff_5_5, penaltyCoeff_5_6, penaltyCoeff_6_6,
    h11, tenPenaltyNat]
  push_cast; ring

private lemma tenPenaltyNat_le (hT : IsMaxDegSixTree T) {c : ℕ} (h : penalty T ≤ c) :
    tenPenaltyNat (T := T) ≤ 10 * c := by
  have hq : (tenPenaltyNat (T := T) : ℚ) ≤ (10 * c : ℕ) := by
    rw [← hT.ten_mul_penalty_eq_cast]; push_cast; linarith
  exact_mod_cast hq

private lemma tenPenaltyNat_lt (hT : IsMaxDegSixTree T) {c : ℕ} (h : penalty T < c) :
    tenPenaltyNat (T := T) < 10 * c := by
  have hq : (tenPenaltyNat (T := T) : ℚ) < (10 * c : ℕ) := by
    rw [← hT.ten_mul_penalty_eq_cast]; push_cast; linarith
  exact_mod_cast hq

/-- When $n_4(T) = n_5(T) = 0$, $P(T)$ reduces to an integer combination of $7$ multiplicities. -/
theorem penalty_eq_of_degreeCount_four_five_eq_zero (hT : IsMaxDegSixTree T)
    (h4 : T.degreeCount 4 = 0) (h5 : T.degreeCount 5 = 0) :
    penalty T =
      ((30 * T.edgeDegreeCount 1 2 + 24 * T.edgeDegreeCount 1 3 + 22 * T.edgeDegreeCount 2 2 +
        18 * T.edgeDegreeCount 2 3 + 16 * T.edgeDegreeCount 3 3 + 4 * T.edgeDegreeCount 3 6 +
        10 * T.edgeDegreeCount 6 6 : ℕ) : ℚ) := by
  have h := hT.ten_mul_penalty_eq_cast
  simp only [tenPenaltyNat, edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h5,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, mul_zero, add_zero] at h
  push_cast at h ⊢; linarith

private lemma reducedPenaltyNat_le (hT : IsMaxDegSixTree T) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) {c : ℕ} (h : penalty T ≤ c) : reducedPenaltyNat (T := T) ≤ c := by
  rw [hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5] at h; exact_mod_cast h

private lemma reducedPenaltyNat_gt (hT : IsMaxDegSixTree T) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) {c : ℕ} (h : (c : ℚ) < penalty T) :
    c < reducedPenaltyNat (T := T) := by
  rw [hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5] at h; exact_mod_cast h

private lemma edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero
    (hT : IsMaxDegSixTree T) (h4 : T.degreeCount 4 = 0) (h5 : T.degreeCount 5 = 0) :
    T.edgeDegreeCount 6 6 + Fintype.card V =
      6 * T.degreeCount 6 + 1 + T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 3 +
        T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 + T.edgeDegreeCount 3 3 := by
  have h := hT.edgeDegreeCount_six_six_add_card_eq
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h5,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h
  omega

/-- Reduced congruence identity when $n_4(T) = n_5(T) = 0$. -/
theorem six_mul_degreeCount_six_sub_card_of_degreeCount_four_five_eq_zero (hT : IsMaxDegSixTree T)
    (h4 : T.degreeCount 4 = 0) (h5 : T.degreeCount 5 = 0) :
    (T.edgeDegreeCount 6 6 : ℤ) -
      ((T.edgeDegreeCount 1 2 : ℤ) + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 2 2 +
        T.edgeDegreeCount 2 3 + T.edgeDegreeCount 3 3) =
      6 * (T.degreeCount 6 : ℤ) - ((Fintype.card V : ℤ) - 1) := by
  have h := hT.edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero h4 h5; omega

/-- When $n_3(T) = n_4(T) = n_5(T) = 0$, $P(T) = 30\,m_{1,2} + 22\,m_{2,2} + 10\,m_{6,6}$. -/
theorem penalty_eq_of_degreeCount_three_four_five_eq_zero (hT : IsMaxDegSixTree T)
    (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0) (h5 : T.degreeCount 5 = 0) :
    penalty T =
      ((30 * T.edgeDegreeCount 1 2 + 22 * T.edgeDegreeCount 2 2 +
        10 * T.edgeDegreeCount 6 6 : ℕ) : ℚ) := by
  rw [hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5]
  simp [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h3,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h3]

/-- When $n_3(T) = n_4(T) = n_5(T) = 0$, $m_{6,6} - m_{1,2} - m_{2,2} = 6n_6 - (n - 1)$. -/
theorem six_mul_degreeCount_six_sub_card_of_degreeCount_three_four_five_eq_zero
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) :
    (T.edgeDegreeCount 6 6 : ℤ) - T.edgeDegreeCount 1 2 - T.edgeDegreeCount 2 2 =
      6 * (T.degreeCount 6 : ℤ) - ((Fintype.card V : ℤ) - 1) := by
  have h := hT.edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero h4 h5
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h3,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h3, add_zero] at h
  omega

/-! ### 2. Lemmas 3.1–3.5: Degree-$5$, Degree-$4$, and Degree-$3$ Exclusions -/

/-- Lemma 3.1, Item 1: if $P(T) \le 30$, then $n_5(T) = 0$. -/
theorem degreeCount_five_eq_zero_of_penalty_le_thirty (hT : IsMaxDegSixTree T)
    (hP : penalty T ≤ 30) : T.degreeCount 5 = 0 := by
  by_contra hn5
  have h5_hs := hT.handshake_deg_five
  have h10P := hT.tenPenaltyNat_le (c := 30) (by norm_num [hP])
  dsimp only [tenPenaltyNat] at h10P
  by_cases hle1 : T.degreeCount 5 ≤ 1
  · have hm55 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle1; omega
  · omega

/-- Sharp form of Lemma 3.1, Item 2: if $n \not\equiv 0 \pmod 6$ and
$P(T) \le 40$, either $n_5(T) = 0$, or $n \equiv 5 \pmod 6$, $P(T) = 40$, $n_5(T) = 1$,
$m_{2,5}(T) = 4$, $m_{5,6}(T) = 1$, and all other multiplicities in $S$ vanish. -/
theorem degreeCount_five_eq_zero_or_forty_exception (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hP : penalty T ≤ 40) :
    T.degreeCount 5 = 0 ∨
      (Fintype.card V % 6 = 5 ∧ penalty T = 40 ∧ T.degreeCount 5 = 1 ∧
        T.edgeDegreeCount 2 5 = 4 ∧ T.edgeDegreeCount 5 6 = 1 ∧
        ∀ p ∈ penaltyPairs, p ≠ (2, 5) → p ≠ (5, 6) → T.edgeDegreeCount p.1 p.2 = 0) := by
  by_cases hn5 : T.degreeCount 5 = 0
  · exact Or.inl hn5
  · right
    have h5_hs := hT.handshake_deg_five; have h3_hs := hT.handshake_deg_three
    have h10P := hT.tenPenaltyNat_le (c := 40) (by norm_num [hP])
    dsimp only [tenPenaltyNat] at h10P
    have hn5_eq1 : T.degreeCount 5 = 1 := by omega
    have hm55 : T.edgeDegreeCount 5 5 = 0 :=
      edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 5) (by omega)
    have hrest : T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 1 3 = 0 ∧
        T.edgeDegreeCount 1 4 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧ T.edgeDegreeCount 2 3 = 0 ∧
        T.edgeDegreeCount 2 4 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧ T.edgeDegreeCount 3 4 = 0 ∧
        T.edgeDegreeCount 3 6 = 0 ∧ T.edgeDegreeCount 4 4 = 0 ∧ T.edgeDegreeCount 4 5 = 0 ∧
        T.edgeDegreeCount 4 6 = 0 ∧ T.edgeDegreeCount 6 6 = 0 := by omega
    rcases hrest with ⟨h12, h13, h14, h22, h23, h24, h33, h34, h36, h44, h45, h46, h66⟩
    have hm35 : T.edgeDegreeCount 3 5 = 0 := by omega
    have hcong := hT.edgeDegreeCount_six_six_add_card_eq
    have hm15_25_56 : T.edgeDegreeCount 1 5 = 0 ∧ T.edgeDegreeCount 2 5 = 4 ∧
        T.edgeDegreeCount 5 6 = 1 ∧ Fintype.card V % 6 = 5 := by omega
    rcases hm15_25_56 with ⟨h15, h25, h56, hmod5⟩
    have hP_eq : penalty T = 40 := by
      have h10 := hT.ten_mul_penalty_eq_cast
      simp only [tenPenaltyNat, h12, h13, h14, h15, h22, h23, h24, h25, h33, h34, hm35, h36,
        h44, h45, h46, hm55, h56, h66] at h10
      norm_num at h10; linarith
    refine ⟨hmod5, hP_eq, hn5_eq1, h25, h56, ?_⟩
    rintro ⟨i, j⟩ hp hne25 hne56; rw [mem_penaltyPairs] at hp
    obtain ⟨hi1, hij, hj6, h16, h26⟩ := hp
    have h11 := hT.edgeDegreeCount_one_one; have hi6 : i ≤ 6 := le_trans hij hj6
    interval_cases i <;> interval_cases j <;> simp_all

/-- Lemma 3.1, Item 2 for strict inequality: $n \not\equiv 0 \pmod 6$ and $P(T) < 40 \implies
n_5(T) = 0$. -/
theorem degreeCount_five_eq_zero_of_penalty_lt_forty (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hP : penalty T < 40) : T.degreeCount 5 = 0 := by
  rcases hT.degreeCount_five_eq_zero_or_forty_exception hn0 hP.le with h | ⟨_, h40, _⟩
  · exact h
  · linarith

/-- Lemma 3.1, Item 2 away from $n \equiv 5 \pmod 6$: $n \not\equiv 0, 5 \pmod 6$ and
$P(T) \le 40 \implies n_5(T) = 0$. -/
theorem degreeCount_five_eq_zero_of_penalty_le_forty (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hn5 : Fintype.card V % 6 ≠ 5) (hP : penalty T ≤ 40) :
    T.degreeCount 5 = 0 := by
  rcases hT.degreeCount_five_eq_zero_or_forty_exception hn0 hP with h | ⟨hm5, _⟩
  · exact h
  · exact (hn5 hm5).elim

/-- Lemma 3.2, Item 1: if $P(T) < 30$, then $n_4(T) = 0$. -/
theorem degreeCount_four_eq_zero_of_penalty_lt_thirty (hT : IsMaxDegSixTree T)
    (hP : penalty T < 30) : T.degreeCount 4 = 0 := by
  by_contra hn4
  have h4_hs := hT.handshake_deg_four
  have h10P := hT.tenPenaltyNat_lt (c := 30) (by norm_num [hP])
  dsimp only [tenPenaltyNat] at h10P
  by_cases hle1 : T.degreeCount 4 ≤ 1
  · have hm44 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle1; omega
  · omega

/-- Lemma 3.2, Items 1–2: $n \not\equiv 1 \pmod 6$ and
$P(T) \le 30 \implies n_4(T) = 0$. -/
theorem degreeCount_four_eq_zero_of_penalty_le_thirty (hT : IsMaxDegSixTree T)
    (hn1 : Fintype.card V % 6 ≠ 1) (hP : penalty T ≤ 30) : T.degreeCount 4 = 0 := by
  by_contra hn4
  have h4_hs := hT.handshake_deg_four
  have h10P := hT.tenPenaltyNat_le (c := 30) (by norm_num [hP])
  dsimp only [tenPenaltyNat] at h10P
  have hn4_eq1 : T.degreeCount 4 = 1 := by omega
  have hm44 : T.edgeDegreeCount 4 4 = 0 :=
    edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 4) (by omega)
  have hrest : T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 1 3 = 0 ∧
      T.edgeDegreeCount 1 4 = 0 ∧ T.edgeDegreeCount 1 5 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
      T.edgeDegreeCount 2 3 = 0 ∧ T.edgeDegreeCount 2 4 = 0 ∧ T.edgeDegreeCount 2 5 = 0 ∧
      T.edgeDegreeCount 3 3 = 0 ∧ T.edgeDegreeCount 3 4 = 0 ∧ T.edgeDegreeCount 3 5 = 0 ∧
      T.edgeDegreeCount 4 5 = 0 ∧ T.edgeDegreeCount 5 5 = 0 ∧ T.edgeDegreeCount 6 6 = 0 := by omega
  have hcong := hT.edgeDegreeCount_six_six_add_card_eq
  omega

/-- Lemma 3.2, Item 2: $n \not\equiv 1 \pmod 6$ and $P(T) = 30
\implies n_4(T) = 0$. -/
theorem degreeCount_four_eq_zero_of_penalty_eq_thirty (hT : IsMaxDegSixTree T)
    (hn1 : Fintype.card V % 6 ≠ 1) (hP : penalty T = 30) : T.degreeCount 4 = 0 :=
  hT.degreeCount_four_eq_zero_of_penalty_le_thirty hn1 hP.le

/-- Lemma 3.2, Item 3: $n \not\equiv 0, 1, 2 \pmod 6$ and
$P(T) \le 40 \implies n_4(T) = 0$. -/
theorem degreeCount_four_eq_zero_of_penalty_le_forty (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hn1 : Fintype.card V % 6 ≠ 1)
    (hn2 : Fintype.card V % 6 ≠ 2) (hP : penalty T ≤ 40) : T.degreeCount 4 = 0 := by
  rcases hT.degreeCount_five_eq_zero_or_forty_exception hn0 hP with h5 | ⟨_, _, _, _, _, hzero⟩
  · by_contra hn4
    have h4_hs := hT.handshake_deg_four; have h3_hs := hT.handshake_deg_three
    have h10P := hT.tenPenaltyNat_le (c := 40) (by norm_num [hP])
    dsimp only [tenPenaltyNat] at h10P
    have hcong := hT.edgeDegreeCount_six_six_add_card_eq
    simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h5,
      edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, mul_zero, add_zero]
      at h10P h4_hs h3_hs hcong
    have hn4_eq1 : T.degreeCount 4 = 1 := by omega
    have hm44 : T.edgeDegreeCount 4 4 = 0 :=
      edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 4) (by omega)
    have hzeros : T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 1 3 = 0 ∧
        T.edgeDegreeCount 2 2 = 0 ∧ T.edgeDegreeCount 2 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧
        T.edgeDegreeCount 3 4 = 0 := by omega
    have hcases : (T.edgeDegreeCount 1 4 = 0 ∧ T.edgeDegreeCount 2 4 = 0 ∧
          T.edgeDegreeCount 6 6 ≤ 1) ∨
        (T.edgeDegreeCount 1 4 + T.edgeDegreeCount 2 4 = 1 ∧
          T.edgeDegreeCount 6 6 = 0) := by omega
    omega
  · have h4_hs := hT.handshake_deg_four
    simp only [zero_of_forall_penaltyPairs hzero 1 4, zero_of_forall_penaltyPairs hzero 2 4,
      zero_of_forall_penaltyPairs hzero 3 4, zero_of_forall_penaltyPairs hzero 4 4,
      zero_of_forall_penaltyPairs hzero 4 5, zero_of_forall_penaltyPairs hzero 4 6] at h4_hs
    omega

/-- Lemma 3.3, Item 1: if $P(T) \le 10$, then $n_3(T) = 0$. -/
theorem degreeCount_three_eq_zero_of_penalty_le_ten (hT : IsMaxDegSixTree T)
    (hP : penalty T ≤ 10) : T.degreeCount 3 = 0 := by
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith)
  have hpen := hT.reducedPenaltyNat_le h4 h5 (c := 10) (by norm_num [hP])
  dsimp only [reducedPenaltyNat] at hpen
  have h3_hs := hT.handshake_deg_three
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h3_hs
  omega

/-- Lemma 3.3, Items 1–2: $n \not\equiv 0, 1 \pmod 6$ and
$P(T) \le 22 \implies n_3(T) = 0$. -/
theorem degreeCount_three_eq_zero_of_penalty_le_twentyTwo (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hn1 : Fintype.card V % 6 ≠ 1) (hP : penalty T ≤ 22) :
    T.degreeCount 3 = 0 := by
  by_contra hn3
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith)
  have hpen := hT.reducedPenaltyNat_le h4 h5 (c := 22) (by norm_num [hP])
  dsimp only [reducedPenaltyNat] at hpen
  have h3_hs := hT.handshake_deg_three
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h3_hs
  have hm33 : T.edgeDegreeCount 3 3 = 0 := by
    by_cases hle1 : T.degreeCount 3 ≤ 1
    · exact edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle1
    · omega
  have hzeros : T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 1 3 = 0 ∧
      T.edgeDegreeCount 2 2 = 0 ∧ T.edgeDegreeCount 2 3 = 0 ∧
      T.edgeDegreeCount 6 6 ≤ 1 := by omega
  have hcong := hT.edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero h4 h5
  omega

/-- Lemma 3.4 (`\label{lem:no3-22-30}`, strengthened to all $P(T) \le 30$):
$n \not\equiv 0, 1, 2 \pmod 6$ and $P(T) \le 30 \implies n_3(T) = 0$. -/
theorem degreeCount_three_eq_zero_of_penalty_le_thirty (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hn1 : Fintype.card V % 6 ≠ 1)
    (hn2 : Fintype.card V % 6 ≠ 2) (hP : penalty T ≤ 30) : T.degreeCount 3 = 0 := by
  by_contra hn3
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty hP
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_thirty hn1 hP
  have hpen := hT.reducedPenaltyNat_le h4 h5 (c := 30) (by norm_num [hP])
  dsimp only [reducedPenaltyNat] at hpen
  have h3_hs := hT.handshake_deg_three
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h3_hs
  have hm33 : T.edgeDegreeCount 3 3 = 0 := by
    by_cases hle1 : T.degreeCount 3 ≤ 1
    · exact edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle1
    · omega
  have hm13 : T.edgeDegreeCount 1 3 = 0 := by omega
  have hcases : (T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
        T.edgeDegreeCount 2 3 = 1 ∧ T.edgeDegreeCount 6 6 = 0) ∨
      (T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
        T.edgeDegreeCount 2 3 = 0 ∧ T.edgeDegreeCount 6 6 ≤ 1) := by omega
  have hcong := hT.edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero h4 h5
  omega

/-- Literal statement of Lemma 3.4 for $22 < P(T) \le 30$. -/
theorem degreeCount_three_eq_zero_of_twentyTwo_lt_penalty_le_thirty (hT : IsMaxDegSixTree T)
    (hn0 : Fintype.card V % 6 ≠ 0) (hn1 : Fintype.card V % 6 ≠ 1)
    (hn2 : Fintype.card V % 6 ≠ 2) (hP : 22 < penalty T ∧ penalty T ≤ 30) :
    T.degreeCount 3 = 0 :=
  hT.degreeCount_three_eq_zero_of_penalty_le_thirty hn0 hn1 hn2 hP.2

/-- Lemma 3.5: for $T \in \mathcal{T}_n^{(6)}$ with
$30 < P(T) \le 40$ and $n \equiv 3 \text{ or } 4 \pmod 6$, either $n_3(T) = 0$, or
$n \equiv 3 \pmod 6$ and `IsExceptionalPatternE1 T`. -/
theorem degreeCount_three_eq_zero_or_exceptionalPatternE1_of_thirty_lt (hT : IsMaxDegSixTree T)
    (h30 : 30 < penalty T) (h40 : penalty T ≤ 40)
    (hn : Fintype.card V % 6 = 3 ∨ Fintype.card V % 6 = 4) :
    T.degreeCount 3 = 0 ∨ (Fintype.card V % 6 = 3 ∧ IsExceptionalPatternE1 T) := by
  by_cases hn3 : T.degreeCount 3 = 0
  · exact Or.inl hn3
  · right
    have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_forty (by omega) (by omega) h40
    have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty (by omega) (by omega) (by omega) h40
    have hpen_gt := hT.reducedPenaltyNat_gt h4 h5 (c := 30) (by norm_num [h30])
    have hpen_le := hT.reducedPenaltyNat_le h4 h5 (c := 40) (by norm_num [h40])
    dsimp only [reducedPenaltyNat] at hpen_gt hpen_le
    have h3_hs := hT.handshake_deg_three
    simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
      edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h3_hs
    have hcong := hT.edgeDegreeCount_six_six_add_card_eq_of_four_five_eq_zero h4 h5
    have hm33_le1 : T.edgeDegreeCount 3 3 ≤ 1 := by
      by_cases hle2 : T.degreeCount 3 ≤ 2
      · exact edgeDegreeCount_self_le_one_of_degreeCount_le_two hle2
      · omega
    have hm33_bound : T.edgeDegreeCount 3 3 = 0 ∨
        (T.edgeDegreeCount 3 3 = 1 ∧ 2 ≤ T.degreeCount 3) := by
      by_cases hm33_0 : T.edgeDegreeCount 3 3 = 0
      · exact Or.inl hm33_0
      · refine Or.inr ⟨by omega, ?_⟩; by_contra! hlt2
        exact hm33_0 (edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 3)
          (by omega))
    have hm13 : T.edgeDegreeCount 1 3 = 0 := by
      by_contra hm13_ne
      have : T.edgeDegreeCount 1 3 = 1 ∧ T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
        T.edgeDegreeCount 2 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧ T.edgeDegreeCount 6 6 = 0 := by
        omega
      omega
    have hm33 : T.edgeDegreeCount 3 3 = 0 := by
      by_contra hm33_ne
      have : T.edgeDegreeCount 3 3 = 1 ∧ T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
        T.edgeDegreeCount 2 3 = 0 ∧ T.edgeDegreeCount 6 6 = 0 := by omega
      omega
    have hm23_ne1 : T.edgeDegreeCount 2 3 ≠ 1 := by
      intro hm23_1
      have : T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
        T.edgeDegreeCount 6 6 ≤ 1 := by omega
      omega
    have hm23_ne0 : T.edgeDegreeCount 2 3 ≠ 0 := by
      intro hm23_0
      have : T.edgeDegreeCount 1 2 = 0 ∧
        ((T.edgeDegreeCount 2 2 = 0 ∧ T.edgeDegreeCount 6 6 ≤ 2) ∨
          (T.edgeDegreeCount 2 2 = 1 ∧ T.edgeDegreeCount 6 6 = 0)) := by omega
      omega
    have hm_vals : T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧
        T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧ T.edgeDegreeCount 6 6 = 0 ∧
        Fintype.card V % 6 = 3 := by omega
    rcases hm_vals with ⟨h23, h36, h12, h22, h66, hmod3⟩
    have hP_eq : penalty T = 40 := by
      rw [hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5]
      simp [h12, hm13, h22, h23, hm33, h36, h66]
    refine ⟨hmod3, hP_eq, h23, h36, hm13, hm33, ?_⟩
    rintro ⟨i, j⟩ hp hne23 hne36; rw [mem_penaltyPairs] at hp
    obtain ⟨hi1, hij, hj6, h16, h26⟩ := hp
    have h11 := hT.edgeDegreeCount_one_one; have hi6 : i ≤ 6 := le_trans hij hj6
    interval_cases i <;> interval_cases j <;>
      simp_all [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h4,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h5,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5]

/-- Combined form of Lemmas 3.4 and 3.5 for all $P(T) \le 40$ when $n \equiv 3 \text{ or } 4
\pmod 6$. -/
theorem degreeCount_three_eq_zero_or_exceptionalPatternE1 (hT : IsMaxDegSixTree T)
    (h40 : penalty T ≤ 40) (hn : Fintype.card V % 6 = 3 ∨ Fintype.card V % 6 = 4) :
    T.degreeCount 3 = 0 ∨ (Fintype.card V % 6 = 3 ∧ IsExceptionalPatternE1 T) := by
  rcases le_or_gt (penalty T) 30 with hle | hgt
  · exact Or.inl (hT.degreeCount_three_eq_zero_of_penalty_le_thirty (by omega) (by omega)
      (by omega) hle)
  · exact hT.degreeCount_three_eq_zero_or_exceptionalPatternE1_of_thirty_lt hgt h40 hn

end IsMaxDegSixTree

/-! ### 3. Parameter Consequences of `IsExceptionalPatternE1` and the $35$-Vertex Counterexample -/

namespace IsExceptionalPatternE1

variable {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]

private lemma params_aux (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 3 = 1 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 ∧
      6 * T.degreeCount 6 + 3 = Fintype.card V ∧
      3 * T.edgeDegreeCount 1 6 = 2 * Fintype.card V + 3 ∧
      3 * T.edgeDegreeCount 2 6 + 15 = Fintype.card V ∧
      T.degreeCount 1 = T.edgeDegreeCount 1 6 ∧
      2 * T.degreeCount 2 = 2 + T.edgeDegreeCount 2 6 := by
  have h7 := hT.seven_le_card
  have hs_ni := hT.sum_degreeCount_eq; have hs_deg := hT.sum_mul_degreeCount_eq
  have h1 := hT.handshake_deg_one; have h2 := hT.handshake_deg_two
  have h3 := hT.handshake_deg_three; have h4 := hT.handshake_deg_four
  have h5 := hT.handshake_deg_five; have h6 := hT.handshake_deg_six
  obtain ⟨_, h23, h36, h13, h33, hzero⟩ := hE
  simp only [zero_of_forall_penaltyPairs hzero 1 2, zero_of_forall_penaltyPairs hzero 1 4,
    zero_of_forall_penaltyPairs hzero 1 5, zero_of_forall_penaltyPairs hzero 2 2,
    zero_of_forall_penaltyPairs hzero 2 4, zero_of_forall_penaltyPairs hzero 2 5,
    zero_of_forall_penaltyPairs hzero 3 4, zero_of_forall_penaltyPairs hzero 3 5,
    zero_of_forall_penaltyPairs hzero 4 4, zero_of_forall_penaltyPairs hzero 4 5,
    zero_of_forall_penaltyPairs hzero 4 6, zero_of_forall_penaltyPairs hzero 5 5,
    zero_of_forall_penaltyPairs hzero 5 6, zero_of_forall_penaltyPairs hzero 6 6,
    h13, h23, h33, h36] at h1 h2 h3 h4 h5 h6
  omega

/-- Under `IsExceptionalPatternE1`, $n_3(T) = 1$. -/
theorem degreeCount_three_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 3 = 1 := (params_aux hE hT).1

/-- Under `IsExceptionalPatternE1`, $n_4(T) = 0$. -/
theorem degreeCount_four_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 4 = 0 := (params_aux hE hT).2.1

/-- Under `IsExceptionalPatternE1`, $n_5(T) = 0$. -/
theorem degreeCount_five_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 5 = 0 := (params_aux hE hT).2.2.1

/-- Under `IsExceptionalPatternE1`, $n \equiv 3 \pmod 6$. -/
theorem card_mod_six_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    Fintype.card V % 6 = 3 := by have h := (params_aux hE hT).2.2.2.1; omega

/-- Under `IsExceptionalPatternE1`, $m_{1,6}(T) = (2n + 3) / 3$. -/
theorem edgeDegreeCount_one_six_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 3) / 3 := by
  have h := (params_aux hE hT).2.2.2.2.1; omega

/-- Under `IsExceptionalPatternE1`, $m_{2,6}(T) = (n - 15) / 3$. -/
theorem edgeDegreeCount_two_six_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 2 6 = (Fintype.card V - 15) / 3 := by
  have h := (params_aux hE hT).2.2.2.2.2.1; omega

/-- Every tree realizing `IsExceptionalPatternE1` has at least $21$ vertices. -/
theorem twentyOne_le_card (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    21 ≤ Fintype.card V := by
  classical
  have hp := params_aux hE hT
  have h3_card : #(Finset.univ.filter fun y : V ↦ T.degree y = 3) = 1 := by
    rw [← SimpleGraph.degreeCount_def]; exact hp.1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h3_card
  let A : Finset V := Finset.univ.filter fun x : V ↦ T.degree x = 2
  have hsub :
      (T.edgeFinset.filter fun e ↦
          Sym2.lift ⟨fun x y ↦ s(T.degree x, T.degree y), fun _ _ ↦ Sym2.eq_swap⟩ e =
            s(2, 3)) ⊆
        A.image fun x ↦ s(x, w) := by
    intro e he
    obtain ⟨he_edge, he_deg⟩ := Finset.mem_filter.mp he
    rw [mem_edgeFinset] at he_edge
    induction e using Sym2.ind with | _ u v =>
      change s(T.degree u, T.degree v) = s(2, 3) at he_deg
      rw [Sym2.eq_iff] at he_deg
      rcases he_deg with ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
      · have hvw : v = w := Finset.mem_singleton.mp
          (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩,
          by subst hvw; rfl⟩
      · have huw : u = w := Finset.mem_singleton.mp
          (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩)
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, ?_⟩
        subst huw; exact Sym2.eq_swap
  have hm23_le : T.edgeDegreeCount 2 3 ≤ T.degreeCount 2 := by
    rw [SimpleGraph.edgeDegreeCount_def, SimpleGraph.degreeCount_def]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hE.2.1] at hm23_le; omega

/-- Under `IsExceptionalPatternE1`, $n_1 = (2n + 3) / 3$, $n_2 = (n - 9) / 6$, and
$n_6 = (n - 3) / 6$. -/
theorem degreeCount_one_two_six_eq (hE : IsExceptionalPatternE1 T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 1 = (2 * Fintype.card V + 3) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 9) / 6 ∧
      T.degreeCount 6 = (Fintype.card V - 3) / 6 := by
  have hp := params_aux hE hT; omega

end IsExceptionalPatternE1

end Helpers

private def parent35 (x : ℕ) : ℕ :=
  if x ≤ 5 then 0 else if x ≤ 9 then x - 5 else 5 + (x - 10) / 5

private def deg35 (k : ℕ) : ℕ :=
  if 5 ≤ k ∧ k ≤ 9 then 6 else if k = 0 then 5 else if 1 ≤ k ∧ k ≤ 4 then 2 else 1

private def edge35 (k : Fin 34) : Sym2 (Fin 35) :=
  s(⟨k.1 + 1, by omega⟩, ⟨parent35 (k.1 + 1), by unfold parent35; split_ifs <;> omega⟩)

private def counterexample35Graph : SimpleGraph (Fin 35) where
  Adj u v := (1 ≤ v.1 ∧ u.1 = parent35 v.1) ∨ (1 ≤ u.1 ∧ v.1 = parent35 u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    have hv := v.2; unfold parent35 at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> split_ifs at h <;> omega⟩

private instance instDecidableRelCounterexample35Graph :
    DecidableRel counterexample35Graph.Adj := fun u v ↦ by
  unfold counterexample35Graph parent35; dsimp only; infer_instance

/-- Explicit $35$-vertex counterexample to the unamended statement of Lemma 3.1, Item 2:
there exists a tree $T \in \mathcal{T}_{35}^{(6)}$ with $35 \not\equiv 0 \pmod 6$, $P(T) = 40$, and
$n_5(T) = 1$. -/
theorem lemma_3_1_item2_counterexample :
    ∃ (T : SimpleGraph (Fin 35)) (_ : DecidableRel T.Adj),
      Fintype.card (Fin 35) % 6 ≠ 0 ∧ IsMaxDegSixTree T ∧
        penalty T = 40 ∧ T.degreeCount 5 = 1 := by
  let G := counterexample35Graph
  have hconn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ k (hk : k < 35), G.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ from
      (h0 u.1 u.2).symm.trans (h0 v.1 v.2)
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; by_cases hk0 : k = 0
      · subst hk0; exact Reachable.refl _
      · have hlt : parent35 k < k := by unfold parent35; split_ifs <;> omega
        exact (ih (parent35 k) hlt (by omega)).trans
          (Adj.reachable (Or.inl ⟨by dsimp only; omega, rfl⟩))
  have hacyc : G.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin 35 ↦ x.1) ?_
    intro v u w huv hvw huv_le hvw_le
    have hp : ∀ y : Fin 35, G.Adj v y → y.1 ≤ v.1 → y.1 = parent35 v.1 := by
      intro y hvy hyv; have hv_lt := v.2; have hy_lt := y.2
      change (1 ≤ y.1 ∧ v.1 = parent35 y.1) ∨ (1 ≤ v.1 ∧ y.1 = parent35 v.1) at hvy
      unfold parent35 at hvy ⊢; rcases hvy with ⟨_, h⟩ | ⟨_, h⟩ <;> split_ifs at h ⊢ <;> omega
    exact Fin.ext ((hp u huv huv_le).trans (hp w hvw hvw_le).symm)
  have hdeg : ∀ v : Fin 35, G.degree v = deg35 v.1 := by decide
  have hmax : G.maxDegree = 6 := by decide
  have hT : IsMaxDegSixTree G := isMaxDegSixTree_iff.mpr ⟨⟨hconn, hacyc⟩, hmax⟩
  have hsig : G.sigmaIrregularity = ((726 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_eq_natCast]
    refine congrArg Nat.cast ?_
    have hsum : ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℤ) - (G.degree v : ℤ)).natAbs ^ 2,
          fun u v ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e =
        ∑ k : Fin 34,
          ((deg35 (k.1 + 1) : ℤ) - (deg35 (parent35 (k.1 + 1)) : ℤ)).natAbs ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ ↦ edge35 k)
        (fun k _ ↦ by rw [mem_edgeFinset]; exact Or.inr ⟨by dsimp only; omega, rfl⟩)
        (fun k₁ _ k₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun k _ ↦ ?_)
      · simp only [edge35, Sym2.eq_iff, Fin.ext_iff] at h
        have h1 : parent35 (k₁.1 + 1) < k₁.1 + 1 := by unfold parent35; split_ifs <;> omega
        have h2 : parent35 (k₂.1 + 1) < k₂.1 + 1 := by unfold parent35; split_ifs <;> omega
        rcases h with ⟨hc, _⟩ | ⟨h12, h21⟩ <;> [exact Fin.ext (by omega); omega]
      · rw [mem_edgeFinset] at he
        induction e using Sym2.ind with | _ u v =>
          change G.Adj u v at he
          have hu_lt := u.2; have hv_lt := v.2
          rcases he with ⟨hv1, huv⟩ | ⟨hu1, hvu⟩
          · refine ⟨⟨v.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [edge35, Sym2.eq_iff, Fin.ext_iff]
            right; exact ⟨by omega, by rw [Nat.sub_add_cancel hv1, huv]⟩
          · refine ⟨⟨u.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp only [edge35, Sym2.eq_iff, Fin.ext_iff]
            left; exact ⟨by omega, by rw [Nat.sub_add_cancel hu1, hvu]⟩
      · dsimp only [edge35]; rw [Sym2.lift_mk]; dsimp only; rw [hdeg, hdeg]
    rw [hsum]; exact (by decide)
  have hn5 : G.degreeCount 5 = 1 := by rw [SimpleGraph.degreeCount_def]; decide
  have hpen : penalty G = 40 := by
    have hdec := hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty
    rw [hsig, Fintype.card_fin, baseConst_apply] at hdec
    have hq : ((726 : ℕ) : ℚ) = 22 * (35 : ℚ) - 4 - penalty G := by exact_mod_cast hdec
    norm_num at hq; linarith
  exact ⟨G, inferInstance, by decide, hT, hpen, hn5⟩

end Papers.arxiv_2602_01262
