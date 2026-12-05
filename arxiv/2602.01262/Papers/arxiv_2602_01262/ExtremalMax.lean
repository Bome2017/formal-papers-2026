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

public import Papers.arxiv_2602_01262.ExtremalParams

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Counterexamples to Unamended Theorem 4.6 and Maximum $\sigma$-Irregularity

Counterexamples to unamended Theorem 4.6 at $n = 3, 9, 15, 21$
(`not_exists_isMaxDegSixTree_fin_three`, `minPenalty_nine_eq_fiftyTwo`,
`minPenalty_fifteen_eq_fortyFour`, `not_exists_family40i_fin_twentyOne`,
`minPenalty_eq_forty_iff_of_seven_le`), together with the exact maximum $\sigma$-irregularity over
$\mathcal{T}_n^{(6)}$ across all six residue classes modulo $6$ for $n \ge 22$
(`max_sigmaIrregularity_of_twentyTwo_le`) in Milan Bašić, *Trees with maximum
$\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Counterexamples to Unamended Theorem 4.6 (`n = 3, 9, 15, 21`) -/

section Counterexamples46
variable {V : Type*}

private lemma zero_ne_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {a b : ℕ × ℕ}
    (h : ∀ p ∈ penaltyPairs, p ≠ a → p ≠ b → G.edgeDegreeCount p.1 p.2 = 0) (i j : ℕ)
    (hp : (i, j) ∈ penaltyPairs := by simp) (ha : (i, j) ≠ a := by simp)
    (hb : (i, j) ≠ b := by simp) : G.edgeDegreeCount i j = 0 := h (i, j) hp ha hb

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

private lemma edgeDegreeCount_le_degreeCount_mul {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (i j : ℕ) :
    G.edgeDegreeCount i j ≤ G.degreeCount i * G.degreeCount j := by
  classical
  let A := Finset.univ.filter fun v : V ↦ G.degree v = i
  let B := Finset.univ.filter fun v : V ↦ G.degree v = j
  rw [SimpleGraph.edgeDegreeCount_def, SimpleGraph.degreeCount_def, SimpleGraph.degreeCount_def]
  have hsub : (G.edgeFinset.filter fun e ↦ e.map (fun v ↦ G.degree v) = s(i, j)) ⊆
      (A ×ˢ B).image fun p : V × V ↦ s(p.1, p.2) := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with | _ u v =>
      have hm : s(G.degree u, G.degree v) = s(i, j) := he.2
      simp only [Sym2.eq_iff] at hm
      rcases hm with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product A B))

private def parentGraph (n : ℕ) (parent : ℕ → ℕ)
    (hlt : ∀ k, 1 ≤ k → k < n → parent k < k) : SimpleGraph (Fin n) where
  Adj u v := (1 ≤ v.1 ∧ u.1 = parent v.1) ∨ (1 ≤ u.1 ∧ v.1 = parent u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> have := hlt v.1 hv1 v.2 <;> omega⟩

private instance instDecidableRelParentGraph {n : ℕ} (p : ℕ → ℕ)
    (hlt : ∀ k, 1 ≤ k → k < n → p k < k) : DecidableRel (parentGraph n p hlt).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((1 ≤ v.1 ∧ u.1 = p v.1) ∨ (1 ≤ u.1 ∧ v.1 = p u.1)))

private lemma isTree_parentGraph {n : ℕ} (hn : 0 < n) {parent : ℕ → ℕ}
    (hlt : ∀ k, 1 ≤ k → k < n → parent k < k) : (parentGraph n parent hlt).IsTree := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Connected.mk fun u v ↦ ?_, SimpleGraph.isAcyclic_of_forall_adj_le_eq (·.1) ?_⟩
  · suffices h0 : ∀ k (hk : k < n), (parentGraph n parent hlt).Reachable ⟨0, hn⟩ ⟨k, hk⟩ from
      (h0 u.1 u.2).symm.trans (h0 v.1 v.2)
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; by_cases hk0 : k = 0
      · subst hk0; exact Reachable.refl _
      · have hpk := hlt k (by omega) hk
        exact (ih (parent k) hpk (by omega)).trans (Adj.reachable (Or.inl ⟨by dsimp; omega, rfl⟩))
  · intro v u w huv hvw huv_le hvw_le
    have hp : ∀ y : Fin n, (parentGraph n parent hlt).Adj v y → y.1 ≤ v.1 →
        y.1 = parent v.1 := fun y hvy hyv ↦ by
      rcases hvy with ⟨hy1, h⟩ | ⟨_, h⟩ <;> [have := hlt y.1 hy1 y.2; exact h]; omega
    exact Fin.ext ((hp u huv huv_le).trans (hp w hvw hvw_le).symm)

private def parentEdge (n : ℕ) (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ k → k < n → p k < k)
    (k : Fin (n - 1)) : Sym2 (Fin n) :=
  s(⟨k.1 + 1, by omega⟩, ⟨p (k.1 + 1), by have := hp (k.1 + 1) (by omega) (by omega); omega⟩)

private lemma parentEdge_mem_edgeFinset {n : ℕ} {p : ℕ → ℕ}
    {hp : ∀ k, 1 ≤ k → k < n → p k < k} (k : Fin (n - 1)) :
    parentEdge n p hp k ∈ (parentGraph n p hp).edgeFinset := by
  rw [mem_edgeFinset]; exact Or.inr ⟨by dsimp only; omega, rfl⟩

private lemma parentEdge_inj {n : ℕ} {p : ℕ → ℕ} {hp : ∀ k, 1 ≤ k → k < n → p k < k} :
    Function.Injective (parentEdge n p hp) := by
  intro k₁ k₂ h
  simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
    Fin.ext_iff] at h
  have h1 := hp (k₁.1 + 1) (by omega) (by omega)
  have h2 := hp (k₂.1 + 1) (by omega) (by omega)
  rcases h with ⟨hc, _⟩ | ⟨h12, h21⟩ <;> [exact Fin.ext (by omega); omega]

private lemma exists_parentEdge_of_mem_edgeFinset {n : ℕ} {p : ℕ → ℕ}
    {hp : ∀ k, 1 ≤ k → k < n → p k < k} {e : Sym2 (Fin n)}
    (he : e ∈ (parentGraph n p hp).edgeFinset) :
    ∃ k : Fin (n - 1), parentEdge n p hp k = e := by
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with | _ u v =>
    have hu_lt := u.2; have hv_lt := v.2
    rcases he with ⟨hv1, huv⟩ | ⟨hu1, hvu⟩
    · have hp_lt := hp v.1 hv1 hv_lt; refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
      simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Fin.ext_iff]
      right; exact ⟨by omega, by rw [Nat.sub_add_cancel hv1, huv]⟩
    · have hp_lt := hp u.1 hu1 hu_lt; refine ⟨⟨u.1 - 1, by omega⟩, ?_⟩
      simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Fin.ext_iff]
      left; exact ⟨by omega, by rw [Nat.sub_add_cancel hu1, hvu]⟩

private theorem sigmaIrregularity_parentGraph {n : ℕ} {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1) :
    (parentGraph n p hp).sigmaIrregularity =
      ((∑ k : Fin (n - 1), ((d (k.1 + 1) : ℤ) - (d (p (k.1 + 1)) : ℤ)).natAbs ^ 2 : ℕ) :
        ℝ) := by
  rw [sigmaIrregularity_eq_natCast]; congr 1; symm
  refine Finset.sum_bij (fun k _ ↦ parentEdge n p hp k)
    (fun k _ ↦ parentEdge_mem_edgeFinset k) (fun k₁ _ k₂ _ h ↦ parentEdge_inj h)
    (fun e he ↦ let ⟨k, hk⟩ := exists_parentEdge_of_mem_edgeFinset he; ⟨k, Finset.mem_univ k, hk⟩)
    (fun k _ ↦ ?_)
  dsimp only [parentEdge]; rw [Sym2.lift_mk]; dsimp only; rw [hd, hd]

private lemma penalty_of_sigma {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMaxDegSixTree G) {s : ℕ} (hs : G.sigmaIrregularity = (s : ℝ)) :
    penalty G = 22 * (n : ℚ) - 4 - (s : ℚ) := by
  have hdec := hG.cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [hs, Fintype.card_fin, baseConst_apply] at hdec
  have hq : (s : ℚ) = 22 * (n : ℚ) - 4 - penalty G := by exact_mod_cast hdec
  linarith

/-- Counterexample 1 to unamended Theorem 4.6:
$\mathcal{T}_3^{(6)}$ is empty. -/
theorem not_exists_isMaxDegSixTree_fin_three :
    ¬ ∃ (T : SimpleGraph (Fin 3)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T := by
  rintro ⟨T, _, hT⟩; have h7 := hT.seven_le_card; rw [Fintype.card_fin] at h7; omega

/-- Counterexample 2 to unamended Theorem 4.6: $P_{\min}(9) = 52$. -/
theorem minPenalty_nine_eq_fiftyTwo : minPenalty 9 = 52 := by
  let g9 := parentGraph 9 (fun x ↦ if x ≤ 6 then 0 else 1) (fun k hk1 _ ↦ by split_ifs <;> omega)
  have hg9 : IsMaxDegSixTree g9 :=
    isMaxDegSixTree_iff.mpr ⟨isTree_parentGraph (by omega) _, by decide⟩
  let d9 : ℕ → ℕ := fun x ↦ if x = 0 then 6 else if x = 1 then 3 else 1
  have hd9 : ∀ v : Fin 9, g9.degree v = d9 v.1 := by decide
  have hp9 : penalty g9 = 52 := by
    have hsig : g9.sigmaIrregularity = ((142 : ℕ) : ℝ) := by
      rw [sigmaIrregularity_parentGraph _ d9 hd9]
      exact congrArg Nat.cast (by decide)
    have h := penalty_of_sigma hg9 hsig
    norm_num at h; exact h
  refine minPenalty_eq_of_exists_and_lower.{0} (by omega) ⟨g9, inferInstance, hg9, hp9⟩
    fun W _ T _ hcard hT ↦ ?_
  have hhs1 := hT.sum_degreeCount_eq; have hhs2 := hT.sum_mul_degreeCount_eq
  rw [hcard] at hhs1 hhs2; have hn6_pos := degreeCount_six_pos hT
  have hn6 : T.degreeCount 6 = 1 := by omega
  have hn5 : T.degreeCount 5 = 0 := by omega
  have hn4 : T.degreeCount 4 = 0 := by omega
  by_cases hn3 : T.degreeCount 3 = 1
  · have hn2 : T.degreeCount 2 = 0 := by omega
    have hm33 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 3) (by omega)
    have hm36_le := edgeDegreeCount_le_degreeCount_mul (G := T) 3 6; rw [hn3, hn6] at hm36_le
    have h3_hs := hT.handshake_deg_three
    simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ hn4,
      edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ hn5,
      edgeDegreeCount_eq_zero_of_degreeCount_eq_zero hn2, hm33, mul_zero, add_zero] at h3_hs
    exact le_penalty_of_tenNat hT (c := 52) (by dsimp only [tenPenaltyNat]; omega)
  · have hn3_0 : T.degreeCount 3 = 0 := by omega
    have hn2 : T.degreeCount 2 = 2 := by omega
    have hm22_le := edgeDegreeCount_self_le_one_of_degreeCount_le_two (G := T) (i := 2) (by omega)
    have hm66 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 6) (by omega)
    have hsys := deg345_zero_system hT hn3_0 hn4 hn5
    exact le_penalty_of_tenNat hT (c := 52) (by dsimp only [tenPenaltyNat]; omega)

/-- Corollary at $n = 9$: $P_{\min}(9) \ne 40$. -/
theorem minPenalty_nine_ne_forty : minPenalty 9 ≠ 40 := by
  rw [minPenalty_nine_eq_fiftyTwo]; norm_num

/-- Counterexample 3a to unamended Theorem 4.6: no tree in
$\mathcal{T}_{15}^{(6)}$ belongs to `IsFamily40ii`. -/
theorem not_exists_family40ii_fin_fifteen :
    ¬ ∃ (T : SimpleGraph (Fin 15)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ IsFamily40ii T := by
  rw [exists_family40ii_iff]; omega

/-- Literal realizability refutation at $n = 15$ for Theorem 4.6(ii) counts. -/
theorem not_exists_isMaxDegSixTree_fin_fifteen_literal_family40ii :
    ¬ ∃ (T : SimpleGraph (Fin 15)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 ∧ T.edgeDegreeCount 1 6 = 11 ∧
      T.edgeDegreeCount 2 6 = 0 ∧
      (∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) → T.edgeDegreeCount p.1 p.2 = 0) := by
  rintro ⟨T, _, hT, hm23, hm36, _, hm26, hzero⟩
  have h2 := hT.handshake_deg_two; have h3 := hT.handshake_deg_three
  simp only [zero_ne_two hzero 1 2, zero_ne_two hzero 2 2, zero_ne_two hzero 2 4,
    zero_ne_two hzero 2 5, zero_ne_two hzero 1 3, zero_ne_two hzero 3 3, zero_ne_two hzero 3 4,
    zero_ne_two hzero 3 5, hm23, hm36, hm26, zero_add, add_zero, mul_zero] at h2 h3
  have hn2 : T.degreeCount 2 = 1 := by omega
  have hn3 : T.degreeCount 3 = 1 := by omega
  have hle := edgeDegreeCount_le_degreeCount_mul (G := T) 2 3; rw [hn2, hn3, hm23] at hle; omega

/-- Counterexample 3b to unamended Theorem 4.6: $P_{\min}(15) = 44$. -/
theorem minPenalty_fifteen_eq_fortyFour : minPenalty 15 = 44 := by
  let g15 := parentGraph 15 (fun x ↦ if x ≤ 4 then x - 1 else if x ≤ 9 then 0 else 4)
    (fun k hk1 _ ↦ by split_ifs <;> omega)
  have hg15 : IsMaxDegSixTree g15 :=
    isMaxDegSixTree_iff.mpr ⟨isTree_parentGraph (by omega) _, by decide⟩
  let d15 : ℕ → ℕ := fun x ↦ if x = 0 ∨ x = 4 then 6 else if 1 ≤ x ∧ x ≤ 3 then 2 else 1
  have hd15 : ∀ v : Fin 15, g15.degree v = d15 v.1 := by decide
  have hp15 : penalty g15 = 44 := by
    have hsig : g15.sigmaIrregularity = ((282 : ℕ) : ℝ) := by
      rw [sigmaIrregularity_parentGraph _ d15 hd15]
      exact congrArg Nat.cast (by decide)
    have h := penalty_of_sigma hg15 hsig
    norm_num at h; exact h
  refine minPenalty_eq_of_exists_and_lower.{0} (by omega) ⟨g15, inferInstance, hg15, hp15⟩
    fun W _ T _ hcard hT ↦ ?_
  have hhs1 := hT.sum_degreeCount_eq; have hhs2 := hT.sum_mul_degreeCount_eq
  rw [hcard] at hhs1 hhs2; have hn6_pos := degreeCount_six_pos hT
  rcases (show T.degreeCount 6 = 1 ∨ T.degreeCount 6 = 2 by omega) with hn6 | hn6
  · have hm66 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 6) (by omega)
    have hedge := hT.sum_edgeDegreeCount_penaltyPairs; have h6 := hT.handshake_deg_six
    rw [sum_penaltyPairs_eq_all hT, hcard] at hedge; rw [hn6, hm66] at h6
    exact le_penalty_of_tenNat hT (c := 44) (by dsimp only [tenPenaltyNat]; omega)
  · have hn5 : T.degreeCount 5 = 0 := by omega
    by_cases hn4 : T.degreeCount 4 = 1
    · have hm44 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 4) (by omega)
      have hm46_le := edgeDegreeCount_le_degreeCount_mul (G := T) 4 6; rw [hn4, hn6] at hm46_le
      have h4_hs := hT.handshake_deg_four
      have hn2 : T.degreeCount 2 = 0 := by omega
      have hn3 : T.degreeCount 3 = 0 := by omega
      simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ hn5,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero hn2,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero hn3, hm44, mul_zero, add_zero] at h4_hs
      exact le_penalty_of_tenNat hT (c := 44) (by dsimp only [tenPenaltyNat]; omega)
    · have hn4_0 : T.degreeCount 4 = 0 := by omega
      have hred := hT.penalty_eq_of_degreeCount_four_five_eq_zero hn4_0 hn5
      have hcong := hT.six_mul_degreeCount_six_sub_card_of_degreeCount_four_five_eq_zero hn4_0 hn5
      rw [hcard, hn6] at hcong; have hn3_le : T.degreeCount 3 ≤ 1 := by omega
      have hm33 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one hn3_le
      have hm23_le : T.edgeDegreeCount 2 3 ≤ T.degreeCount 3 := by
        have h := edgeDegreeCount_le_degreeCount_mul (G := T) 2 3
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn3_le with h0 | h1
        · rw [h0] at h ⊢; omega
        · have hn2 : T.degreeCount 2 = 1 := by omega
          rw [h1, hn2] at h; rw [h1]; exact h
      have h3_hs := hT.handshake_deg_three
      simp only [edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ hn4_0,
        edgeDegreeCount_eq_zero_of_degreeCount_eq_zero_right _ hn5, hm33, mul_zero, add_zero]
        at h3_hs
      rw [hred]; exact_mod_cast (show 44 ≤ 30 * T.edgeDegreeCount 1 2 +
        24 * T.edgeDegreeCount 1 3 + 22 * T.edgeDegreeCount 2 2 + 18 * T.edgeDegreeCount 2 3 +
        16 * T.edgeDegreeCount 3 3 + 4 * T.edgeDegreeCount 3 6 + 10 * T.edgeDegreeCount 6 6 by
        omega)

/-- Corollary at $n = 15$: $P_{\min}(15) \ne 40$. -/
theorem minPenalty_fifteen_ne_forty : minPenalty 15 ≠ 40 := by
  rw [minPenalty_fifteen_eq_fortyFour]; norm_num

/-- Counterexample 4 to unamended Theorem 4.6: no tree in
$\mathcal{T}_{21}^{(6)}$ belongs to `IsFamily40i`. -/
theorem not_exists_family40i_fin_twentyOne :
    ¬ ∃ (T : SimpleGraph (Fin 21)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ IsFamily40i T := by
  rw [exists_family40i_iff]; omega

/-- Sharp characterization of $P_{\min}(n) = 40$ for all $n \ge 7$:
$P_{\min}(n) = 40 \iff n \equiv 3 \pmod 6 \land n \ge 21$. -/
theorem minPenalty_eq_forty_iff_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    minPenalty n = 40 ↔ n % 6 = 3 ∧ 21 ≤ n := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hmod, hn21⟩ ↦ (minPenalty_eq_forty_iff hn21).mpr hmod⟩
  by_cases hn21 : 21 ≤ n
  · exact ⟨(minPenalty_eq_forty_iff hn21).mp hmin, hn21⟩
  · exfalso; obtain ⟨T, _, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) hn
    have hP40 : penalty T = 40 := hP.trans hmin
    have hlt6 : n % 6 < 6 := Nat.mod_lt n (by omega)
    interval_cases hm : n % 6
    · have := (minPenalty_eq_ten_iff (by omega)).mpr hm; linarith
    · have := (minPenalty_eq_zero_iff hn).mpr hm; linarith
    · by_cases h14 : 14 ≤ n
      · have := (minPenalty_eq_twentyTwo_iff h14).mpr hm; linarith
      · have hn8 : n = 8 := by omega
        subst hn8; have hhs1 := hT.sum_degreeCount_eq; have hhs2 := hT.sum_mul_degreeCount_eq
        rw [Fintype.card_fin] at hhs1 hhs2; have hn6 := degreeCount_six_pos hT
        have h3 : T.degreeCount 3 = 0 := by omega
        have h4 : T.degreeCount 4 = 0 := by omega
        have h5 : T.degreeCount 5 = 0 := by omega
        have hm22 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 2) (by omega)
        have hm66 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 6) (by omega)
        have hnat := reduced_nat_eq hT h3 h4 h5 (c := 40) (by norm_num [hP40]); omega
    · rcases (show n = 9 ∨ n = 15 by omega) with rfl | rfl <;>
        [exact minPenalty_nine_ne_forty hmin; exact minPenalty_fifteen_ne_forty hmin]
    · have h5 := hT.degreeCount_five_eq_zero_of_penalty_le_forty
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) hP40.le
      have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) hP40.le
      rcases hT.degreeCount_three_eq_zero_or_exceptionalPatternE1 hP40.le
          (Or.inr (by rw [Fintype.card_fin]; exact hm)) with h3 | ⟨hm3, _⟩
      · have hmod := (thirty_forty_only_six_six hT h3 h4 h5 (by rw [Fintype.card_fin]; omega)
          (by rw [Fintype.card_fin]; omega) (Or.inr rfl) (by norm_num [hP40])).2.2.2
        rw [Fintype.card_fin] at hmod; omega
      · rw [Fintype.card_fin] at hm3; omega
    · by_cases h17 : 17 ≤ n
      · have := (minPenalty_eq_twenty_iff h17).mpr hm; linarith
      · have hn11 : n = 11 := by omega
        subst hn11; have hhs1 := hT.sum_degreeCount_eq; have hhs2 := hT.sum_mul_degreeCount_eq
        rw [Fintype.card_fin] at hhs1 hhs2; have hn6_pos := degreeCount_six_pos hT
        have hn6 : T.degreeCount 6 = 1 := by omega
        rcases hT.degreeCount_five_eq_zero_or_forty_exception
            (by rw [Fintype.card_fin]; omega) hP40.le with h5 | ⟨_, _, hn5, hm25, _, _⟩
        · have h4 := hT.degreeCount_four_eq_zero_of_penalty_le_forty
            (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
            (by rw [Fintype.card_fin]; omega) hP40.le
          have hm66 :=
            edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := T) (i := 6) (by omega)
          have hcong := hT.six_mul_degreeCount_six_sub_card_of_degreeCount_four_five_eq_zero h4 h5
          rw [Fintype.card_fin, hn6, hm66] at hcong
          have hred := hT.penalty_eq_of_degreeCount_four_five_eq_zero h4 h5
          rw [hP40, hm66] at hred
          have hnat : 30 * T.edgeDegreeCount 1 2 + 24 * T.edgeDegreeCount 1 3 +
              22 * T.edgeDegreeCount 2 2 + 18 * T.edgeDegreeCount 2 3 +
              16 * T.edgeDegreeCount 3 3 + 4 * T.edgeDegreeCount 3 6 = 40 := by
            exact_mod_cast hred.symm
          omega
        · have h2 := hT.handshake_deg_two; omega

end Counterexamples46

/-! ### 2. Exact Maximum $\sigma$-Irregularity Over $\mathcal{T}_n^{(6)}$ -/

section SigmaMaximization

private lemma max_sigma_of_minPenalty.{w} {n c : ℕ} {m : ℝ} (hn : 7 ≤ n)
    (hmin : minPenalty n = (c : ℚ)) (hm : m = 22 * (n : ℝ) - 4 - (c : ℝ)) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ m) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ T.sigmaIrregularity = m) := by
  subst hm; refine ⟨fun V _ T _ hcard hT ↦ ?_, ?_⟩
  · have hle : minPenalty n ≤ penalty T := by rw [← hcard]; exact hT.minPenalty_le
    have hdec := hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty
    rw [hcard, baseConst_apply] at hdec
    push_cast at hdec
    have hq : (c : ℝ) ≤ (penalty T : ℝ) := by exact_mod_cast hmin ▸ hle
    linarith
  · obtain ⟨T, iT, hT, hP⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty (n := n) hn
    have hdec := hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty
    rw [Fintype.card_fin, baseConst_apply, hP, hmin] at hdec
    push_cast at hdec
    exact ⟨T, iT, hT, hdec⟩

/-- Maximum $\sigma$-irregularity for $n \ge 7$, $n \equiv 1 \pmod 6$: $22n - 4$. -/
theorem max_sigmaIrregularity_mod_one.{w} {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 1) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 4) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 4) := max_sigma_of_minPenalty.{w} (c := 0) hn
    (by exact_mod_cast (minPenalty_eq_zero_iff hn).mpr hmod) (by norm_num)

/-- Maximum $\sigma$-irregularity for $n \ge 12$, $n \equiv 0 \pmod 6$: $22n - 14$. -/
theorem max_sigmaIrregularity_mod_zero.{w} {n : ℕ} (hn : 12 ≤ n) (hmod : n % 6 = 0) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 14) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 14) := max_sigma_of_minPenalty.{w} (c := 10) (by omega)
    (by exact_mod_cast (minPenalty_eq_ten_iff hn).mpr hmod) (by norm_num; ring)

/-- Maximum $\sigma$-irregularity for $n \ge 17$, $n \equiv 5 \pmod 6$: $22n - 24$. -/
theorem max_sigmaIrregularity_mod_five.{w} {n : ℕ} (hn : 17 ≤ n) (hmod : n % 6 = 5) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 24) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 24) := max_sigma_of_minPenalty.{w} (c := 20) (by omega)
    (by exact_mod_cast (minPenalty_eq_twenty_iff hn).mpr hmod) (by norm_num; ring)

/-- Maximum $\sigma$-irregularity for $n \ge 14$, $n \equiv 2 \pmod 6$: $22n - 26$. -/
theorem max_sigmaIrregularity_mod_two.{w} {n : ℕ} (hn : 14 ≤ n) (hmod : n % 6 = 2) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 26) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 26) := max_sigma_of_minPenalty.{w} (c := 22) (by omega)
    (by exact_mod_cast (minPenalty_eq_twentyTwo_iff hn).mpr hmod) (by norm_num; ring)

/-- Maximum $\sigma$-irregularity for $n \ge 22$, $n \equiv 4 \pmod 6$: $22n - 34$. -/
theorem max_sigmaIrregularity_mod_four.{w} {n : ℕ} (hn : 22 ≤ n) (hmod : n % 6 = 4) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 34) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 34) := max_sigma_of_minPenalty.{w} (c := 30) (by omega)
    (by exact_mod_cast (minPenalty_eq_thirty_iff hn).mpr hmod) (by norm_num; ring)

/-- Maximum $\sigma$-irregularity for $n \ge 21$, $n \equiv 3 \pmod 6$: $22n - 44$. -/
theorem max_sigmaIrregularity_mod_three.{w} {n : ℕ} (hn : 21 ≤ n) (hmod : n % 6 = 3) :
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ 22 * (n : ℝ) - 44) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧
      T.sigmaIrregularity = 22 * (n : ℝ) - 44) := max_sigma_of_minPenalty.{w} (c := 40) (by omega)
    (by exact_mod_cast (minPenalty_eq_forty_iff hn).mpr hmod) (by norm_num; ring)

/-- Complete solution to the $\sigma$-irregularity maximization problem over $\mathcal{T}_n^{(6)}$
for all $n \ge 22$ across all six residue classes modulo $6$. -/
theorem max_sigmaIrregularity_of_twentyTwo_le.{w} {n : ℕ} (hn : 22 ≤ n) :
    let m : ℝ := if n % 6 = 1 then 22 * (n : ℝ) - 4 else if n % 6 = 0 then 22 * (n : ℝ) - 14
      else if n % 6 = 5 then 22 * (n : ℝ) - 24 else if n % 6 = 2 then 22 * (n : ℝ) - 26
      else if n % 6 = 4 then 22 * (n : ℝ) - 34 else 22 * (n : ℝ) - 44
    (∀ (V : Type w) [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → IsMaxDegSixTree T → T.sigmaIrregularity ≤ m) ∧
    (∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ T.sigmaIrregularity = m) := by
  have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases hmod : n % 6
  · simpa [hmod] using max_sigmaIrregularity_mod_zero.{w} (by omega) hmod
  · simpa [hmod] using max_sigmaIrregularity_mod_one.{w} (by omega) hmod
  · simpa [hmod] using max_sigmaIrregularity_mod_two.{w} (by omega) hmod
  · simpa [hmod] using max_sigmaIrregularity_mod_three.{w} (by omega) hmod
  · simpa [hmod] using max_sigmaIrregularity_mod_four.{w} hn hmod
  · simpa [hmod] using max_sigmaIrregularity_mod_five.{w} (by omega) hmod

end SigmaMaximization

end Papers.arxiv_2602_01262
