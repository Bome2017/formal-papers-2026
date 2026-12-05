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

public import Papers.arxiv_2602_01262.CoreTrees
public import Papers.arxiv_2602_01262.Exclusions

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter Descriptions of Extremal Trees (`thm:delta6-P0` through `thm:delta6-P40`)

Subsection 4.1 of Milan Bašić, *Trees with maximum $\sigma$-irregularity
under a prescribed maximum degree 6* (`arXiv:2602.01262`): parameter characterizations for all six
residue classes modulo $6$ (Theorems 4.1–4.6) and the counterexample to unamended Theorem 4.2
(`thm:delta6-P10` line 1517 at $n = 12$).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Private Penalty, Handshake, and Witness Helpers -/

section Helpers
variable {V : Type*}

private lemma zero_ne_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {a : ℕ × ℕ}
    (h : ∀ p ∈ penaltyPairs, p ≠ a → G.edgeDegreeCount p.1 p.2 = 0) (i j : ℕ)
    (hp : (i, j) ∈ penaltyPairs := by simp) (ha : (i, j) ≠ a := by simp) :
    G.edgeDegreeCount i j = 0 := h (i, j) hp ha

private lemma zero_ne_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {a b : ℕ × ℕ}
    (h : ∀ p ∈ penaltyPairs, p ≠ a → p ≠ b → G.edgeDegreeCount p.1 p.2 = 0) (i j : ℕ)
    (hp : (i, j) ∈ penaltyPairs := by simp) (ha : (i, j) ≠ a := by simp)
    (hb : (i, j) ≠ b := by simp) : G.edgeDegreeCount i j = 0 := h (i, j) hp ha hb

private lemma penalty_eq_of_zero_except {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {a b : ℕ × ℕ} (ha : a ∈ penaltyPairs) (hb : b ∈ penaltyPairs) (hab : a ≠ b)
    (h : ∀ p ∈ penaltyPairs, p ≠ a → p ≠ b → G.edgeDegreeCount p.1 p.2 = 0) :
    penalty G = penaltyCoeff a.1 a.2 * (G.edgeDegreeCount a.1 a.2 : ℚ) +
      penaltyCoeff b.1 b.2 * (G.edgeDegreeCount b.1 b.2 : ℚ) := by
  have hsub : ({a, b} : Finset (ℕ × ℕ)) ⊆ penaltyPairs :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  rw [penalty_eq_sum_add_sdiff G hsub, Finset.sum_pair hab]
  have hz : ∑ p ∈ penaltyPairs \ {a, b},
      penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [h p hp.1 hp.2.1 hp.2.2, Nat.cast_zero, mul_zero]
  linarith

private abbrev tenPenaltyNat (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : ℕ :=
  300 * T.edgeDegreeCount 1 2 + 240 * T.edgeDegreeCount 1 3 + 175 * T.edgeDegreeCount 1 4 +
  96 * T.edgeDegreeCount 1 5 + 220 * T.edgeDegreeCount 2 2 + 180 * T.edgeDegreeCount 2 3 +
  135 * T.edgeDegreeCount 2 4 + 76 * T.edgeDegreeCount 2 5 + 160 * T.edgeDegreeCount 3 3 +
  135 * T.edgeDegreeCount 3 4 + 96 * T.edgeDegreeCount 3 5 + 40 * T.edgeDegreeCount 3 6 +
  130 * T.edgeDegreeCount 4 4 + 111 * T.edgeDegreeCount 4 5 + 75 * T.edgeDegreeCount 4 6 +
  112 * T.edgeDegreeCount 5 5 + 96 * T.edgeDegreeCount 5 6 + 100 * T.edgeDegreeCount 6 6

private lemma le_penalty_of_tenNat {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) {c : ℕ} (h : 10 * c ≤ tenPenaltyNat T) : (c : ℚ) ≤ penalty T := by
  have h11 : (T.edgeDegreeCount 1 1 : ℚ) = 0 := by exact_mod_cast hT.edgeDegreeCount_one_one
  have h10 : 10 * penalty T = (tenPenaltyNat T : ℚ) := by
    rw [penalty_def, penaltyPairs_eq_insert]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff,
      and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, penaltyCoeff_1_1, penaltyCoeff_1_2, penaltyCoeff_1_3,
      penaltyCoeff_1_4, penaltyCoeff_1_5, penaltyCoeff_2_2, penaltyCoeff_2_3, penaltyCoeff_2_4,
      penaltyCoeff_2_5, penaltyCoeff_3_3, penaltyCoeff_3_4, penaltyCoeff_3_5, penaltyCoeff_3_6,
      penaltyCoeff_4_4, penaltyCoeff_4_5, penaltyCoeff_4_6, penaltyCoeff_5_5, penaltyCoeff_5_6,
      penaltyCoeff_6_6, h11, tenPenaltyNat]; push_cast; ring
  linarith [show (10 * c : ℚ) ≤ 10 * penalty T by rw [h10]; exact_mod_cast h]

private lemma sum_penaltyPairs_eq_all {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) : ∑ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 =
      T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 1 4 +
      T.edgeDegreeCount 1 5 + T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 +
      T.edgeDegreeCount 2 4 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 3 3 +
      T.edgeDegreeCount 3 4 + T.edgeDegreeCount 3 5 + T.edgeDegreeCount 3 6 +
      T.edgeDegreeCount 4 4 + T.edgeDegreeCount 4 5 + T.edgeDegreeCount 4 6 +
      T.edgeDegreeCount 5 5 + T.edgeDegreeCount 5 6 + T.edgeDegreeCount 6 6 := by
  have h11 := hT.edgeDegreeCount_one_one; rw [penaltyPairs_eq_insert]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff, and_self,
    and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    h11, zero_add]; omega

private lemma degreeCount_six_pos {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) : 1 ≤ T.degreeCount 6 := by
  by_contra! h0; have hz : T.degreeCount 6 = 0 := by omega
  rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  have := hT.isTree.connected.nonempty; obtain ⟨u, hu⟩ := T.exists_maximal_degree_vertex
  exact hz (Finset.mem_univ u) (hu ▸ hT.maxDegree_eq)

private lemma reduced_nat_eq {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) {c : ℕ} (hP : penalty T = (c : ℚ)) :
    30 * T.edgeDegreeCount 1 2 + 22 * T.edgeDegreeCount 2 2 + 10 * T.edgeDegreeCount 6 6 = c := by
  rw [hT.penalty_eq_of_degreeCount_three_four_five_eq_zero h3 h4 h5] at hP; exact_mod_cast hP

private lemma zero_except_of_deg345 {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) {a : ℕ × ℕ} (h12 : (1, 2) ≠ a → T.edgeDegreeCount 1 2 = 0)
    (h22 : (2, 2) ≠ a → T.edgeDegreeCount 2 2 = 0)
    (h66 : (6, 6) ≠ a → T.edgeDegreeCount 6 6 = 0) :
    ∀ p ∈ penaltyPairs, p ≠ a → T.edgeDegreeCount p.1 p.2 = 0 := by
  rintro ⟨i, j⟩ hp hne; rw [mem_penaltyPairs] at hp; rcases hp with ⟨hi1, hij, hj6, h16, h26⟩
  have h126 : ¬((i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 6)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact h16 rfl; exact h26 rfl]
  rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ (i = 1 ∧ j = 1) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 6 ∧ j = 6) by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h3 _ |
      exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h4 _ |
      exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero h5 _ |
      exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h3 |
      exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4 |
      exact edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5 |
      exact hT.edgeDegreeCount_one_one | exact h12 hne | exact h22 hne | exact h66 hne

private lemma deg345_zero_system {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) :
    7 ≤ Fintype.card V ∧ T.degreeCount 1 + T.degreeCount 2 + T.degreeCount 6 = Fintype.card V ∧
      T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 6 = T.degreeCount 1 ∧
      T.edgeDegreeCount 1 2 + 2 * T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 6 =
        2 * T.degreeCount 2 ∧
      T.edgeDegreeCount 1 6 + T.edgeDegreeCount 2 6 + 2 * T.edgeDegreeCount 6 6 =
        6 * T.degreeCount 6 ∧ T.edgeDegreeCount 1 6 + T.edgeDegreeCount 2 6 +
        T.edgeDegreeCount 1 2 + T.edgeDegreeCount 2 2 + T.edgeDegreeCount 6 6 =
        Fintype.card V - 1 := by
  have h7 := hT.seven_le_card; have hs := hT.sum_degreeCount_eq
  have h1 := hT.handshake_deg_one; have h2 := hT.handshake_deg_two
  have h6 := hT.handshake_deg_six; have hedge := hT.sum_edgeDegreeCount_penaltyPairs
  rw [sum_penaltyPairs_eq_all hT] at hedge
  have f0 := fun {i} (hi : T.degreeCount i = 0) j ↦
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero hi j
  have g0 := fun i {j} (hj : T.degreeCount j = 0) ↦
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right (G := T) i hj
  rw [g0 1 h3, g0 1 h4, g0 1 h5] at h1; rw [g0 2 h3, g0 2 h4, g0 2 h5] at h2
  rw [f0 h3 6, f0 h4 6, f0 h5 6] at h6
  rw [g0 1 h3, g0 1 h4, g0 1 h5, g0 2 h3, g0 2 h4, g0 2 h5, f0 h3 3, f0 h3 4, f0 h3 5,
    f0 h3 6, f0 h4 4, f0 h4 5, f0 h4 6, f0 h5 5, f0 h5 6] at hedge; omega

private lemma params_of_only_six_six {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) (hm12 : T.edgeDegreeCount 1 2 = 0)
    (hm22 : T.edgeDegreeCount 2 2 = 0) {k : ℕ} (hm66 : T.edgeDegreeCount 6 6 = k) :
    (Fintype.card V + k) % 6 = 1 ∧ 7 + 5 * k ≤ Fintype.card V ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 4 + 2 * k) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - (7 + 5 * k)) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 4 + 2 * k) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - (7 + 5 * k)) / 6 ∧
      T.degreeCount 6 = (Fintype.card V - 1 + k) / 6 := by
  obtain ⟨_, _, h1, h2, h6, hedge⟩ := deg345_zero_system hT h3 h4 h5
  rw [hm12] at h1; rw [hm12, hm22] at h2 hedge; rw [hm66] at h6 hedge
  exact ⟨by omega, by omega, by omega, by omega,
    zero_except_of_deg345 hT h3 h4 h5 (fun _ ↦ hm12) (fun _ ↦ hm22) (fun h ↦ (h rfl).elim),
    by omega, by omega, by omega⟩

private lemma penalty_twenty_or_twentyTwo_core {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) {c : ℕ} (hc : c < 24) (hP : penalty T = c) :
    T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 ∧ T.edgeDegreeCount 1 2 = 0 ∧
      T.edgeDegreeCount 1 3 = 0 ∧ T.edgeDegreeCount 3 3 = 0 ∧
      22 * T.edgeDegreeCount 2 2 + 18 * T.edgeDegreeCount 2 3 + 4 * T.edgeDegreeCount 3 6 +
        10 * T.edgeDegreeCount 6 6 = c ∧
      T.edgeDegreeCount 2 3 + T.edgeDegreeCount 3 6 = 3 * T.degreeCount 3 := by
  have hlt : (c : ℚ) < 24 := by exact_mod_cast hc
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith)
  have hnat : 30 * T.edgeDegreeCount 1 2 + 24 * T.edgeDegreeCount 1 3 +
      22 * T.edgeDegreeCount 2 2 + 18 * T.edgeDegreeCount 2 3 + 16 * T.edgeDegreeCount 3 3 +
      4 * T.edgeDegreeCount 3 6 + 10 * T.edgeDegreeCount 6 6 = c := by
    rw [hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5] at hP; exact_mod_cast hP
  have h3_hs := hT.handshake_deg_three
  simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h4,
    edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ h5, add_zero] at h3_hs
  have hm12 : T.edgeDegreeCount 1 2 = 0 := by omega
  have hm13 : T.edgeDegreeCount 1 3 = 0 := by omega
  have hm33 : T.edgeDegreeCount 3 3 = 0 := by
    by_cases hle1 : T.degreeCount 3 ≤ 1
    · exact edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle1
    · omega
  rw [hm12, hm13, hm33] at hnat; rw [hm13, hm33] at h3_hs
  exact ⟨h4, h5, hm12, hm13, hm33, by omega, by omega⟩

private lemma deg345_zero_lt_forty_mod {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) (hlt : penalty T < 40) :
    Fintype.card V % 6 = 1 ∨ (10 ≤ penalty T ∧ Fintype.card V % 6 = 0) ∨
      (20 ≤ penalty T ∧ Fintype.card V % 6 = 5) ∨ (22 ≤ penalty T ∧ Fintype.card V % 6 = 2) ∨
      (30 ≤ penalty T ∧ Fintype.card V % 6 = 4) := by
  have hpen := hT.penalty_eq_of_degreeCount_three_four_five_eq_zero h3 h4 h5
  have hnat : 30 * T.edgeDegreeCount 1 2 + 22 * T.edgeDegreeCount 2 2 +
      10 * T.edgeDegreeCount 6 6 < 40 := by rw [hpen] at hlt; exact_mod_cast hlt
  have hm12 : T.edgeDegreeCount 1 2 ≤ 1 := by omega
  have hm22 : T.edgeDegreeCount 2 2 ≤ 1 := by omega
  have hm66 : T.edgeDegreeCount 6 6 ≤ 3 := by omega
  have hcong :=
    hT.six_mul_degreeCount_six_sub_card_of_degreeCount_three_four_five_eq_zero h3 h4 h5
  clear hlt; interval_cases h12 : T.edgeDegreeCount 1 2 <;>
    interval_cases h22 : T.edgeDegreeCount 2 2 <;> interval_cases h66 : T.edgeDegreeCount 6 6 <;>
    first | omega | exact Or.inr (Or.inl ⟨by rw [hpen]; norm_num, by omega⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨by rw [hpen]; norm_num, by omega⟩)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hpen]; norm_num, by omega⟩))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hpen]; norm_num, by omega⟩)))

private lemma thirty_forty_only_six_six {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (h3 : T.degreeCount 3 = 0) (h4 : T.degreeCount 4 = 0)
    (h5 : T.degreeCount 5 = 0) (hn1 : Fintype.card V % 6 ≠ 1) (hn2 : Fintype.card V % 6 ≠ 2)
    {k : ℕ} (hk : k = 3 ∨ k = 4) (hP : penalty T = (10 * k : ℕ)) :
    T.edgeDegreeCount 1 2 = 0 ∧ T.edgeDegreeCount 2 2 = 0 ∧
      T.edgeDegreeCount 6 6 = k ∧ (Fintype.card V + k) % 6 = 1 := by
  have hnat := reduced_nat_eq hT h3 h4 h5 (c := 10 * k) (by push_cast at hP ⊢; exact hP)
  have hm22 : T.edgeDegreeCount 2 2 = 0 := by rcases hk with rfl | rfl <;> omega
  have hm12_le : T.edgeDegreeCount 1 2 ≤ 1 := by rcases hk with rfl | rfl <;> omega
  have hcong :=
    hT.six_mul_degreeCount_six_sub_card_of_degreeCount_three_four_five_eq_zero h3 h4 h5
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm12_le with hm12 | hm12
  · have hm66 : T.edgeDegreeCount 6 6 = k := by rcases hk with rfl | rfl <;> omega
    clear hnat; rw [hm12, hm22, hm66] at hcong; exact ⟨hm12, hm22, hm66, by omega⟩
  · have hm66 : T.edgeDegreeCount 6 6 + 3 = k := by rcases hk with rfl | rfl <;> omega
    clear hnat; rw [hm12, hm22] at hcong; exfalso; rcases hk with rfl | rfl <;> omega

private lemma minPenalty_eq_of_exists_and_lower.{w} {n : ℕ} (hn : 7 ≤ n) {c : ℚ}
    (hex : ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = c)
    (hlow : ∀ (W : Type w) [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W = n → IsMaxDegSixTree T → c ≤ penalty T) : minPenalty n = c := by
  obtain ⟨T, iT, hT, hP⟩ := hex
  exact (minPenalty_eq_iff.{0, w} hn).mpr ⟨⟨Fin n, _, T, iT, Fintype.card_fin n, hT, hP⟩, hlow⟩

private lemma minPenalty_eq_of_mod_lt40 {n r c : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = r)
    (hrc : (r = 0 ∧ c = 10) ∨ (r = 5 ∧ c = 20) ∨ (r = 2 ∧ c = 22) ∨ (r = 4 ∧ c = 30))
    (hex : ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = c) : minPenalty n = c := by
  refine minPenalty_eq_of_exists_and_lower.{0} hn hex fun W _ T _ hcard hT ↦ ?_
  by_contra! hlt
  rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (norm_num at hlt
     have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
     have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith))
  · have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_ten (by linarith)
    rcases deg345_zero_lt_forty_mod hT h3 h4 h5 (by linarith) with
      h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | omega | linarith
  · have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_twentyTwo
      (by omega) (by omega) (by linarith)
    rcases deg345_zero_lt_forty_mod hT h3 h4 h5 (by linarith) with
      h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | omega | linarith
  · have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_twentyTwo
      (by omega) (by omega) (by linarith)
    rcases deg345_zero_lt_forty_mod hT h3 h4 h5 (by linarith) with
      h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | omega | linarith
  · have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_thirty
      (by omega) (by omega) (by omega) (by linarith)
    rcases deg345_zero_lt_forty_mod hT h3 h4 h5 (by linarith) with
      h1 | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | omega | linarith

end Helpers

/-! ### 2. Theorems 4.1–4.5 (`thm:delta6-P0` through `thm:delta6-P30`) -/

section Theorems1to5
variable {V : Type*} [Fintype V]

/-- Theorem 4.1, parameter extraction for $P(T) = 0$. -/
theorem IsMaxDegSixTree.penalty_eq_zero_params {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hP : penalty T = 0) :
    Fintype.card V % 6 = 1 ∧ 7 ≤ Fintype.card V ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 4) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 7) / 3 ∧
      (∀ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 4) / 3 ∧ T.degreeCount 2 = (Fintype.card V - 7) / 6 ∧
      T.degreeCount 6 = (Fintype.card V - 1) / 6 ∧ T.degreeCount 3 = 0 ∧
      T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 := by
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith)
  have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_ten (by linarith)
  have hz := penalty_eq_zero_iff.mp hP
  have hp := params_of_only_six_six hT h3 h4 h5 (hz (1, 2) (by simp)) (hz (2, 2) (by simp))
    (hz (6, 6) (by simp)); simp only [Nat.add_zero, Nat.mul_zero] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hz, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2, h3, h4, h5⟩

/-- Converse check for Theorem 4.1: vanishing penalty counts imply $P(T)=0$ and $n\equiv 1$. -/
theorem IsMaxDegSixTree.penalty_eq_zero_of_params {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hzero : ∀ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 = 0) :
    penalty T = 0 ∧ Fintype.card V % 6 = 1 :=
  ⟨penalty_eq_zero_iff.mpr hzero, (hT.penalty_eq_zero_params (penalty_eq_zero_iff.mpr hzero)).1⟩

/-- Theorem 4.1: for $n \ge 7$, $P_{\min}(n) = 0 \iff n \equiv 1
\pmod 6$. -/
theorem minPenalty_eq_zero_iff {n : ℕ} (hn : 7 ≤ n) : minPenalty n = 0 ↔ n % 6 = 1 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦ minPenalty_eq_of_exists_and_lower.{0} hn
      (exists_tree_penalty_zero hn hmod) fun _ _ T _ _ _ ↦ penalty_nonneg T⟩
  obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) hn
  have hm := (hT.penalty_eq_zero_params (hP.trans hmin)).1; rwa [Fintype.card_fin] at hm

/-- Theorem 4.2, parameter extraction for $P(T) = 10$. -/
theorem IsMaxDegSixTree.penalty_eq_ten_params {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hP : penalty T = 10) :
    12 ≤ Fintype.card V ∧ Fintype.card V % 6 = 0 ∧ T.edgeDegreeCount 6 6 = 1 ∧
      T.edgeDegreeCount 1 6 = 2 * Fintype.card V / 3 + 2 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 12) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = 2 * Fintype.card V / 3 + 2 ∧ T.degreeCount 2 = (Fintype.card V - 12) / 6 ∧
      T.degreeCount 6 = Fintype.card V / 6 ∧ T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧
      T.degreeCount 5 = 0 := by
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty (by linarith)
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_lt_thirty (by linarith)
  have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_ten (by linarith)
  have hnat := reduced_nat_eq hT h3 h4 h5 (c := 10) (by norm_num [hP])
  have hm66 : T.edgeDegreeCount 6 6 = 1 := by omega
  have hp := params_of_only_six_six hT h3 h4 h5 (by omega) (by omega) hm66
  refine ⟨by omega, by omega, hm66, by omega, by omega, hp.2.2.2.2.1, by omega, by omega,
    by omega, h3, h4, h5⟩

/-- Theorem 4.2: for $n \ge 12$, $P_{\min}(n) = 10 \iff n \equiv 0
\pmod 6$. -/
theorem minPenalty_eq_ten_iff {n : ℕ} (hn : 12 ≤ n) : minPenalty n = 10 ↔ n % 6 = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦
      minPenalty_eq_of_mod_lt40 (by omega) hmod (by simp) (exists_tree_penalty_ten hn hmod)⟩
  obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) (by omega)
  have hm := (hT.penalty_eq_ten_params (hP.trans hmin)).2.1; rwa [Fintype.card_fin] at hm

/-- Counterexample to the literal statement in Theorem 4.2:
$m_{6,6}(T) = 1 \ne 0$ at $n = 12$. -/
theorem exists_tree_penalty_ten_edgeDegreeCount_six_six_ne_zero :
    ∃ (T : SimpleGraph (Fin 12)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 10 ∧ T.edgeDegreeCount 6 6 = 1 ∧
        (6, 6) ∈ penaltyPairs ∧ ¬ (∀ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 = 0) := by
  obtain ⟨T, iT, hT, hP⟩ := exists_tree_penalty_ten (n := 12) (le_refl 12) (by decide)
  exact ⟨T, iT, hT, hP, (hT.penalty_eq_ten_params hP).2.2.1, by simp, fun hall ↦ by
    have h0 := hall (6, 6) (by simp); dsimp only at h0
    have hm := (hT.penalty_eq_ten_params hP).2.2.1; omega⟩

/-- Theorem 4.3, parameter extraction for $P(T) = 20$. -/
theorem IsMaxDegSixTree.penalty_eq_twenty_params {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hP : penalty T = 20) :
    17 ≤ Fintype.card V ∧ Fintype.card V % 6 = 5 ∧ T.edgeDegreeCount 6 6 = 2 ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 8) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 17) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 8) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 17) / 6 ∧ T.degreeCount 6 = (Fintype.card V + 1) / 6 ∧
      T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 := by
  obtain ⟨h4, h5, hm12, _, _, hnat, h3_hs⟩ :=
    penalty_twenty_or_twentyTwo_core hT (c := 20) (by omega) (by norm_num [hP])
  have hm22 : T.edgeDegreeCount 2 2 = 0 := by omega
  have hm23 : T.edgeDegreeCount 2 3 = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show T.edgeDegreeCount 2 3 ≤ 1 by omega) with
      h0 | h1 <;> [exact h0; (exfalso; omega)]
  rw [hm22, hm23] at hnat; rw [hm23] at h3_hs; have h3 : T.degreeCount 3 = 0 := by omega
  have hm66 : T.edgeDegreeCount 6 6 = 2 := by omega
  have hp := params_of_only_six_six hT h3 h4 h5 hm12 hm22 hm66
  refine ⟨by omega, by omega, hm66, by omega, by omega, hp.2.2.2.2.1, by omega, by omega,
    by omega, h3, h4, h5⟩

/-- Theorem 4.3: for $n \ge 17$, $P_{\min}(n) = 20 \iff n \equiv 5
\pmod 6$. -/
theorem minPenalty_eq_twenty_iff {n : ℕ} (hn : 17 ≤ n) : minPenalty n = 20 ↔ n % 6 = 5 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦
      minPenalty_eq_of_mod_lt40 (by omega) hmod (by simp) (exists_tree_penalty_twenty hn hmod)⟩
  obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) (by omega)
  have hm := (hT.penalty_eq_twenty_params (hP.trans hmin)).2.1; rwa [Fintype.card_fin] at hm

/-- Theorem 4.4, parameter extraction away from $n \equiv 0 \pmod 6$.
-/
theorem IsMaxDegSixTree.penalty_eq_twentyTwo_params_of_mod_ne_zero {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hn0 : Fintype.card V % 6 ≠ 0)
    (hP : penalty T = 22) :
    14 ≤ Fintype.card V ∧ Fintype.card V % 6 = 2 ∧ T.edgeDegreeCount 2 2 = 1 ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 2) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 8) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (2, 2) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 2) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 2) / 6 ∧ T.degreeCount 6 = (Fintype.card V - 2) / 6 ∧
      T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 := by
  obtain ⟨h4, h5, hm12, hm13, hm33, hnat, h3_hs⟩ :=
    penalty_twenty_or_twentyTwo_core hT (c := 22) (by omega) (by norm_num [hP])
  have hm22 : T.edgeDegreeCount 2 2 = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show T.edgeDegreeCount 2 2 ≤ 1 by omega) with
      h22_0 | h22_1
    · rw [h22_0] at hnat
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show T.edgeDegreeCount 2 3 ≤ 1 by omega) with
        h23_0 | h23_1
      · rw [h23_0] at hnat h3_hs
        have hcong := hT.six_mul_degreeCount_six_sub_card_of_degreeCount_four_five_eq_zero h4 h5
        rw [hm12, hm13, h22_0, h23_0, hm33, show T.edgeDegreeCount 6 6 = 1 by omega] at hcong
        omega
      · rw [h23_1] at hnat h3_hs; exfalso; omega
    · exact h22_1
  rw [hm22] at hnat; have hm66 : T.edgeDegreeCount 6 6 = 0 := by omega
  have h3 : T.degreeCount 3 = 0 := by omega
  obtain ⟨_, _, h1, h2, h6, hedge⟩ := deg345_zero_system hT h3 h4 h5
  rw [hm12] at h1; rw [hm12, hm22] at h2; rw [hm66] at h6; rw [hm12, hm22, hm66] at hedge
  have hz := zero_except_of_deg345 hT h3 h4 h5 (a := (2, 2)) (fun _ ↦ hm12) (by simp)
    (fun _ ↦ hm66)
  have : ¬ (T.degreeCount 2 ≤ 1) := fun hle ↦ by
    have := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hle; omega
  refine ⟨by omega, by omega, hm22, by omega, by omega, hz, by omega, by omega, by omega,
    h3, h4, h5⟩

/-- Theorem 4.4, parameter extraction for $n \equiv 2 \pmod 6$. -/
theorem IsMaxDegSixTree.penalty_eq_twentyTwo_params {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hmod : Fintype.card V % 6 = 2) (hP : penalty T = 22) :
    14 ≤ Fintype.card V ∧ Fintype.card V % 6 = 2 ∧ T.edgeDegreeCount 2 2 = 1 ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 2) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 8) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (2, 2) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 2) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 2) / 6 ∧ T.degreeCount 6 = (Fintype.card V - 2) / 6 ∧
      T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 :=
  hT.penalty_eq_twentyTwo_params_of_mod_ne_zero (by omega) hP

/-- Theorem 4.4: for $n \ge 14$, $P_{\min}(n) = 22 \iff n \equiv 2
\pmod 6$. -/
theorem minPenalty_eq_twentyTwo_iff {n : ℕ} (hn : 14 ≤ n) : minPenalty n = 22 ↔ n % 6 = 2 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦ minPenalty_eq_of_mod_lt40 (by omega) hmod (by simp)
      (exists_tree_penalty_twentyTwo hn hmod)⟩
  obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) (by omega)
  have hn0 : n % 6 ≠ 0 := fun h0 ↦ by have := (minPenalty_eq_ten_iff (by omega)).mpr h0; linarith
  have hm := (hT.penalty_eq_twentyTwo_params_of_mod_ne_zero
    (by rwa [Fintype.card_fin]) (hP.trans hmin)).2.1; rwa [Fintype.card_fin] at hm

private lemma minPenalty_mod_not_in_0125 {n : ℕ} {c : ℚ} (hn : 21 ≤ n)
    (hmin : minPenalty n = c) (hc : 22 < c) :
    n % 6 ≠ 0 ∧ n % 6 ≠ 1 ∧ n % 6 ≠ 2 ∧ n % 6 ≠ 5 :=
  ⟨fun h ↦ by have := (minPenalty_eq_ten_iff (by omega)).mpr h; linarith,
   fun h ↦ by have := (minPenalty_eq_zero_iff (by omega)).mpr h; linarith,
   fun h ↦ by have := (minPenalty_eq_twentyTwo_iff (by omega)).mpr h; linarith,
   fun h ↦ by have := (minPenalty_eq_twenty_iff (by omega)).mpr h; linarith⟩

/-- Theorem 4.5, parameter extraction for $n \equiv 4 \pmod 6$. -/
theorem IsMaxDegSixTree.penalty_eq_thirty_params_of_mod_four {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hmod : Fintype.card V % 6 = 4)
    (hP : penalty T = 30) :
    22 ≤ Fintype.card V ∧ T.edgeDegreeCount 6 6 = 3 ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 10) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 22) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 10) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 22) / 6 ∧ T.degreeCount 6 = (Fintype.card V + 2) / 6 ∧
      T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 := by
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty hP.le
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_eq_thirty (by omega) hP
  have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_thirty (by omega) (by omega)
    (by omega) hP.le
  obtain ⟨hm12, hm22, hm66, _⟩ :=
    thirty_forty_only_six_six hT h3 h4 h5 (by omega) (by omega) (Or.inl rfl) (by norm_num [hP])
  have hp := params_of_only_six_six hT h3 h4 h5 hm12 hm22 hm66
  refine ⟨by omega, hm66, by omega, by omega, hp.2.2.2.2.1, by omega, by omega, by omega,
    h3, h4, h5⟩

/-- Theorem 4.5: for $n \ge 22$, $P_{\min}(n) = 30 \iff n \equiv 4
\pmod 6$. -/
theorem minPenalty_eq_thirty_iff {n : ℕ} (hn : 22 ≤ n) : minPenalty n = 30 ↔ n % 6 = 4 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦
      minPenalty_eq_of_mod_lt40 (by omega) hmod (by simp) (exists_tree_penalty_thirty hn hmod)⟩
  obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) (by omega)
  obtain ⟨hn0, hn1, hn2, _⟩ := minPenalty_mod_not_in_0125 (by omega) hmin (by norm_num)
  have hP30 : penalty T = 30 := hP.trans hmin
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_thirty hP30.le
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_eq_thirty
    (by rw [Fintype.card_fin]; exact hn1) hP30
  have h3 := hT.degreeCount_three_eq_zero_of_penalty_le_thirty
    (by rw [Fintype.card_fin]; exact hn0) (by rw [Fintype.card_fin]; exact hn1)
    (by rw [Fintype.card_fin]; exact hn2) hP30.le
  have hm := (thirty_forty_only_six_six hT h3 h4 h5 (by rw [Fintype.card_fin]; exact hn1)
    (by rw [Fintype.card_fin]; exact hn2) (Or.inl rfl) (by norm_num [hP30])).2.2.2
  rw [Fintype.card_fin] at hm; omega

end Theorems1to5

/-! ### 3. Theorem 4.6 (`thm:delta6-P40`): Families (i) and (ii), Sharpness, and Existence -/

section Theorem46
variable {V W : Type*}

/-- Family `(i)` of Theorem 4.6: trees $T \in \mathcal{T}_n^{(6)}$
with $n \equiv 3 \pmod 6$, $P(T) = 40$, and $n_3(T) = 0$. -/
def IsFamily40i (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  Fintype.card V % 6 = 3 ∧ penalty T = 40 ∧ T.degreeCount 3 = 0

theorem isFamily40i_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsFamily40i T = (Fintype.card V % 6 = 3 ∧ penalty T = 40 ∧ T.degreeCount 3 = 0) := by rfl

@[simp] theorem isFamily40i_iff {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    IsFamily40i T ↔ Fintype.card V % 6 = 3 ∧ penalty T = 40 ∧ T.degreeCount 3 = 0 := by rfl

/-- Graph isomorphisms preserve `IsFamily40i`. -/
theorem Iso.isFamily40i_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : IsFamily40i G ↔ IsFamily40i H := by
  simp only [Papers.arxiv_2602_01262.isFamily40i_iff, Fintype.card_congr e.toEquiv,
    Iso.penalty_eq e, e.degreeCount_eq]

/-- Family `(ii)` of Theorem 4.6: trees $T \in \mathcal{T}_n^{(6)}$
with $n \equiv 3 \pmod 6$ realizing the exceptional pattern `(E1)`. -/
def IsFamily40ii (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  Fintype.card V % 6 = 3 ∧ IsExceptionalPatternE1 T

theorem isFamily40ii_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsFamily40ii T = (Fintype.card V % 6 = 3 ∧ IsExceptionalPatternE1 T) := by rfl

@[simp] theorem isFamily40ii_iff {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    IsFamily40ii T ↔ Fintype.card V % 6 = 3 ∧ IsExceptionalPatternE1 T := by rfl

/-- Graph isomorphisms preserve `IsFamily40ii`. -/
theorem Iso.isFamily40ii_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : IsFamily40ii G ↔ IsFamily40ii H := by
  simp only [Papers.arxiv_2602_01262.isFamily40ii_iff, Fintype.card_congr e.toEquiv,
    Iso.isExceptionalPatternE1_iff e]

/-- Parameter extraction for Theorem 4.6(i) (`IsFamily40i`), including $n \ge 27$. -/
theorem IsFamily40i.params [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hF : IsFamily40i T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 ∧ 27 ≤ Fintype.card V ∧
      T.edgeDegreeCount 6 6 = 4 ∧ T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 12) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 27) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 12) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 27) / 6 ∧ T.degreeCount 6 = (Fintype.card V + 3) / 6 := by
  obtain ⟨hmod, hP, h3⟩ := isFamily40i_iff.mp hF
  have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_forty (by omega) (by omega) hP.le
  have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty (by omega) (by omega)
    (by omega) hP.le
  obtain ⟨hm12, hm22, hm66, _⟩ :=
    thirty_forty_only_six_six hT h3 h4 h5 (by omega) (by omega) (Or.inr rfl) (by norm_num [hP])
  have hp := params_of_only_six_six hT h3 h4 h5 hm12 hm22 hm66
  refine ⟨h3, h4, h5, by omega, hm66, by omega, by omega, hp.2.2.2.2.1, by omega, by omega,
    by omega⟩

/-- Converse characterization for Theorem 4.6(i). -/
theorem IsMaxDegSixTree.isFamily40i_of_params [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hmod : Fintype.card V % 6 = 3) (hm66 : T.edgeDegreeCount 6 6 = 4)
    (hzero : ∀ p ∈ penaltyPairs, p ≠ (6, 6) → T.edgeDegreeCount p.1 p.2 = 0) : IsFamily40i T := by
  have hP : penalty T = 40 := by
    have hpe := penalty_eq_of_zero_except (G := T) (a := (6, 6)) (b := (1, 2))
      (by simp) (by simp) (by simp) (fun p hp h1 _ ↦ hzero p hp h1)
    rw [hm66, zero_ne_one hzero 1 2] at hpe; norm_num at hpe; exact hpe
  have h3_hs := hT.handshake_deg_three
  have h13 := zero_ne_one hzero 1 3; have h23 := zero_ne_one hzero 2 3
  have h33 := zero_ne_one hzero 3 3; have h34 := zero_ne_one hzero 3 4
  have h35 := zero_ne_one hzero 3 5; have h36 := zero_ne_one hzero 3 6
  exact isFamily40i_iff.mpr ⟨hmod, hP, by omega⟩

/-- Parameter extraction for Theorem 4.6(ii) (`IsFamily40ii`), including $n \ge 21$. -/
theorem IsFamily40ii.params [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hF : IsFamily40ii T) (hT : IsMaxDegSixTree T) :
    T.degreeCount 3 = 1 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 ∧ 21 ≤ Fintype.card V ∧
      T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧
      T.edgeDegreeCount 1 6 = (2 * Fintype.card V + 3) / 3 ∧
      T.edgeDegreeCount 2 6 = (Fintype.card V - 15) / 3 ∧
      (∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0) ∧
      T.degreeCount 1 = (2 * Fintype.card V + 3) / 3 ∧
      T.degreeCount 2 = (Fintype.card V - 9) / 6 ∧ T.degreeCount 6 = (Fintype.card V - 3) / 6 := by
  have hE := (isFamily40ii_iff.mp hF).2
  have hEc := isExceptionalPatternE1_iff.mp hE; have h126 := hE.degreeCount_one_two_six_eq hT
  exact ⟨hE.degreeCount_three_eq hT, hE.degreeCount_four_eq hT, hE.degreeCount_five_eq hT,
    hE.twentyOne_le_card hT, hEc.2.1, hEc.2.2.1, hE.edgeDegreeCount_one_six_eq hT,
    hE.edgeDegreeCount_two_six_eq hT, hEc.2.2.2.2.2, h126.1, h126.2.1, h126.2.2⟩

/-- Converse characterization for Theorem 4.6(ii). -/
theorem IsMaxDegSixTree.isFamily40ii_of_params [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hm23 : T.edgeDegreeCount 2 3 = 2)
    (hm36 : T.edgeDegreeCount 3 6 = 1)
    (hzero : ∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0) :
    IsFamily40ii T := by
  have hP : penalty T = 40 := by
    have hpe := penalty_eq_of_zero_except (G := T) (a := (2, 3)) (b := (3, 6))
      (by simp) (by simp) (by simp) hzero
    rw [hm23, hm36] at hpe; norm_num at hpe; exact hpe
  have hE : IsExceptionalPatternE1 T := isExceptionalPatternE1_iff.mpr
    ⟨hP, hm23, hm36, zero_ne_two hzero 1 3, zero_ne_two hzero 3 3, hzero⟩
  exact isFamily40ii_iff.mpr ⟨hE.card_mod_six_eq hT, hE⟩

/-- Lower bound for Theorem 4.6: every tree $T \in \mathcal{T}_n^{(6)}$ with $n \equiv 3 \pmod 6$
satisfies $P(T) \ge 40$. -/
theorem IsMaxDegSixTree.forty_le_penalty_of_mod_three [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hmod : Fintype.card V % 6 = 3) :
    40 ≤ penalty T := by
  by_contra! hlt
  rcases hT.degreeCount_three_eq_zero_or_exceptionalPatternE1 hlt.le (Or.inl hmod) with
      h3 | ⟨_, hE⟩
  · have h5 := hT.degreeCount_five_eq_zero_of_penalty_lt_forty (by omega) hlt
    have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty (by omega) (by omega)
      (by omega) hlt.le
    rcases deg345_zero_lt_forty_mod hT h3 h4 h5 hlt with
      h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · have h40 := (isExceptionalPatternE1_iff.mp hE).1; linarith

/-- Structural classification in Theorem 4.6: for $T \in \mathcal{T}_n^{(6)}$ with
$n \equiv 3 \pmod 6$, $P(T) = 40 \iff \text{IsFamily40i } T \lor \text{IsFamily40ii } T$. -/
theorem IsMaxDegSixTree.penalty_eq_forty_of_mod_three_iff [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hmod : Fintype.card V % 6 = 3) :
    penalty T = 40 ↔ IsFamily40i T ∨ IsFamily40ii T := by
  refine ⟨fun h40 ↦ ?_, fun h ↦ ?_⟩
  · rcases hT.degreeCount_three_eq_zero_or_exceptionalPatternE1 h40.le (Or.inl hmod) with
      h3 | ⟨_, hE⟩
    · exact Or.inl (isFamily40i_iff.mpr ⟨hmod, h40, h3⟩)
    · exact Or.inr (isFamily40ii_iff.mpr ⟨hmod, hE⟩)
  · rcases h with h1 | h2
    · exact (isFamily40i_iff.mp h1).2.1
    · exact (isExceptionalPatternE1_iff.mp (isFamily40ii_iff.mp h2).2).1

/-- Sharp existence threshold for Theorem 4.6(i): nonempty on `Fin n` iff
$n \equiv 3 \pmod 6$ and $n \ge 27$. -/
theorem exists_family40i_iff {n : ℕ} :
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ IsFamily40i T) ↔
      n % 6 = 3 ∧ 27 ≤ n := by
  refine ⟨fun ⟨T, _, hT, hF⟩ ↦ ?_, fun ⟨hmod, hn⟩ ↦ ?_⟩
  · have h27 := (hF.params hT).2.2.2.1; have hm := (isFamily40i_iff.mp hF).1
    rw [Fintype.card_fin] at h27 hm; exact ⟨hm, h27⟩
  · obtain ⟨T, iT, hT, h40, h3⟩ := exists_tree_penalty_forty_family_i hn hmod
    exact ⟨T, iT, hT, isFamily40i_iff.mpr ⟨by rw [Fintype.card_fin]; exact hmod, h40, h3⟩⟩

/-- Sharp existence threshold for Theorem 4.6(ii): nonempty on `Fin n` iff
$n \equiv 3 \pmod 6$ and $n \ge 21$. -/
theorem exists_family40ii_iff {n : ℕ} :
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ IsFamily40ii T) ↔
      n % 6 = 3 ∧ 21 ≤ n := by
  refine ⟨fun ⟨T, _, hT, hF⟩ ↦ ?_, fun ⟨hmod, hn⟩ ↦ ?_⟩
  · have h21 := (hF.params hT).2.2.2.1; have hm := (isFamily40ii_iff.mp hF).1
    rw [Fintype.card_fin] at h21 hm; exact ⟨hm, h21⟩
  · obtain ⟨T, iT, hT, h40, hn3, _, _⟩ := exists_tree_penalty_forty_family_ii hn hmod
    rcases hT.degreeCount_three_eq_zero_or_exceptionalPatternE1 h40.le
        (Or.inl (by rw [Fintype.card_fin]; exact hmod)) with h0 | ⟨hm, hE⟩
    · omega
    · exact ⟨T, iT, hT, isFamily40ii_iff.mpr ⟨hm, hE⟩⟩

/-- Theorem 4.6: for $n \ge 21$, $P_{\min}(n) = 40 \iff n \equiv 3
\pmod 6$. -/
theorem minPenalty_eq_forty_iff {n : ℕ} (hn : 21 ≤ n) : minPenalty n = 40 ↔ n % 6 = 3 := by
  refine ⟨fun hmin ↦ ?_, fun hmod ↦ ?_⟩
  · obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) (by omega)
    obtain ⟨hn0, hn1, hn2, hn5⟩ := minPenalty_mod_not_in_0125 hn hmin (by norm_num)
    have hP40 : penalty T = 40 := hP.trans hmin
    have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_forty
      (by rw [Fintype.card_fin]; exact hn0) (by rw [Fintype.card_fin]; exact hn5) hP40.le
    have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty
      (by rw [Fintype.card_fin]; exact hn0) (by rw [Fintype.card_fin]; exact hn1)
      (by rw [Fintype.card_fin]; exact hn2) hP40.le
    by_cases hne3 : n % 6 = 3
    · exact hne3
    · have h3 : T.degreeCount 3 = 0 := by
        rcases hT.degreeCount_three_eq_zero_or_exceptionalPatternE1 hP40.le
            (Or.inr (by rw [Fintype.card_fin]; omega)) with h0 | ⟨hm3, _⟩
        · exact h0
        · rw [Fintype.card_fin] at hm3; exact (hne3 hm3).elim
      have hmod := (thirty_forty_only_six_six hT h3 h4 h5 (by rw [Fintype.card_fin]; exact hn1)
        (by rw [Fintype.card_fin]; exact hn2) (Or.inr rfl) (by norm_num [hP40])).2.2.2
      rw [Fintype.card_fin] at hmod; omega
  · obtain ⟨T, iT, hT, hF⟩ := exists_family40ii_iff.mpr ⟨hmod, hn⟩
    refine minPenalty_eq_of_exists_and_lower.{0} (by omega)
      ⟨T, iT, hT, (isExceptionalPatternE1_iff.mp (isFamily40ii_iff.mp hF).2).1⟩
      fun W _ T' _ hcard hT' ↦ hT'.forty_le_penalty_of_mod_three (by rw [hcard]; exact hmod)

end Theorem46

end Papers.arxiv_2602_01262
