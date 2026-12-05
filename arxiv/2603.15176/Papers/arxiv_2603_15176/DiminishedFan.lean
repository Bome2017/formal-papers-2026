module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15176.BasicBounds
public import Papers.arxiv_2603_15176.Hypercube
public import Papers.arxiv_2603_15176.PoSRefutation

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diminished Fan Construction, Refutations, and Theorem `theorem:shortest`

This module formalizes:
1. The fan graph `fanGraph m` (`F_m`) and diminished fan graph `diminishedFanGraph n` (`dF_{n-1}`)
   (`main.tex:374-376`), the paper's explicit strategy profile `paperDiminishedFanProfile n hn`
   (`main.tex:668-678`), and the exact cost formulas of `Lemma lemma:diminishedfan_shortest`
   (`main.tex:661-662`).
2. **Refutations of `Lemma lemma:diminishedfan_shortest` (`main.tex:664`)**:
   - `not_isOutNash_paperDiminishedFan`: for every `n ≥ 4` and `α > 2`, `paperDiminishedFanProfile`
     is NOT an out-Nash equilibrium (`v_1` deviates to `{(v_0, 0)}`).
   - `not_isInNash_paperDiminishedFan`: for every `n ≥ 5` and `α > 1`, `paperDiminishedFanProfile`
     is NOT an in-Nash equilibrium (`v_3` deviates to `{(v_0, 2 n)}`).
   - `not_isOutNash_of_paperDiminishedFanTemporal`: for every `n ≥ 7` and `α > n (n - 1) / 2`,
     NO edge ownership realizing the same temporal graph is an out-Nash equilibrium.
   - `diminishedFan_cost_ratio_lt_three`: for every `n ≥ 4` and `α ≥ n^2 / 4`, ANY simple labelling
     of `dF_{n-1}` has `graphCost α G / optSocialCost α (Fin n) < 3` (obstructing `n / 13` for
     `n ≥ 39`).
3. **Theorem `theorem:shortest` (`main.tex:357-365`)**:
   - `theorem_shortest_lt_one` (`0 < α < 1`),
   - `theorem_shortest_one_le_lt_two` (`1 ≤ α < 2`, including asymptotic `4 / 3` at `α = 1`),
   - `theorem_shortest_poA_ge_div_thirteen` (`α ≥ 2 → ∃ n ≥ 4, n / 13 ≤ PoA⁺(α, n)`, proved
     unconditionally via `allZeroCompleteProfile`),
   - `theorem_shortest_poA_ge_quarter` (`n ≥ 4, α ≥ n ^ 2 → n / 4 ≤ PoA⁺(α, n)`).
4. Public joint non-vacuity witnesses for all headline theorems and refutations.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph Filter Topology
open scoped BigOperators ENNReal

/-! ### Fan Graph `F_m`, Diminished Fan `dF_{n-1}`, and the Paper's Explicit Profile -/

section DiminishedFanConstruction

/-- The `m`-fan graph `F_m` on `Fin (m + 1)`: universal vertex `0` joined to a path
`1 - 2 - … - m` (`main.tex:374`). -/
def fanGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (u.1 = 0 ∧ 1 ≤ v.1) ∨ (v.1 = 0 ∧ 1 ≤ u.1) ∨
    (1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (1 ≤ v.1 ∧ v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The diminished `(n-1)`-fan graph `dF_{n-1}` on `Fin n`: obtained from `F_{n-1}` by removing
the chord `s(0, 2)` (`main.tex:375, 669-671`). -/
def diminishedFanGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ (v.1 = 1 ∨ 3 ≤ v.1)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ 3 ≤ u.1)) ∨
    (1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (1 ≤ v.1 ∧ v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization of `diminishedFanGraph`. -/
lemma diminishedFanGraph_adj {n : ℕ} {u v : Fin n} :
    (diminishedFanGraph n).Adj u v ↔
      (u.1 = 0 ∧ (v.1 = 1 ∨ 3 ≤ v.1)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ 3 ≤ u.1)) ∨
      (1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (1 ≤ v.1 ∧ v.1 + 1 = u.1) :=
  Iff.rfl

/-- Decidable adjacency for `diminishedFanGraph`. -/
instance instDecidableRelDiminishedFanGraph (n : ℕ) :
    DecidableRel (diminishedFanGraph n).Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.1 = 0 ∧ (v.1 = 1 ∨ 3 ≤ v.1)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ 3 ≤ u.1)) ∨
    (1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨ (1 ≤ v.1 ∧ v.1 + 1 = u.1)))

/-- `diminishedFanGraph n` has `2 * n - 4` edges for `n ≥ 4`. -/
lemma card_edgeFinset_diminishedFanGraph {n : ℕ} (hn : 4 ≤ n) :
    (diminishedFanGraph n).edgeFinset.card = 2 * n - 4 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (diminishedFanGraph n)
  have hdeg : ∀ v : Fin n, (diminishedFanGraph n).degree v =
      if v.1 = 0 then n - 2
      else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 2
      else 3 := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    by_cases h0 : v.1 = 0
    · simp only [h0, ↓reduceIte]
      have hset : Set.toFinset ((diminishedFanGraph n).neighborSet v) =
          Finset.univ \ ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := by
        ext w
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, diminishedFanGraph_adj,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hset]
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)))
      rw [Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_univ, Fintype.card_fin] at h1
      omega
    · by_cases h1 : v.1 = 1
      · simp only [h0, ↓reduceIte]
        simp only [h1, true_or, ↓reduceIte]
        have hset : Set.toFinset ((diminishedFanGraph n).neighborSet v) =
            ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := by
          ext w
          simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, diminishedFanGraph_adj,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]
      · by_cases h2' : v.1 = 2
        · simp only [h0, ↓reduceIte]
          simp only [h2', true_or, or_true, ↓reduceIte]
          have hset : Set.toFinset ((diminishedFanGraph n).neighborSet v) =
              ({⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := by
            ext w
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, diminishedFanGraph_adj,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]
        · by_cases hlast : v.1 = n - 1
          · simp only [h0, ↓reduceIte]
            simp only [hlast, or_true, ↓reduceIte]
            have hset : Set.toFinset ((diminishedFanGraph n).neighborSet v) =
                ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin n)) := by
              ext w
              simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, diminishedFanGraph_adj,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              omega
            rw [hset, Finset.card_pair (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          · simp only [h0, h1, h2', hlast, or_self, ↓reduceIte]
            have hset : Set.toFinset ((diminishedFanGraph n).neighborSet v) =
                ({⟨0, by omega⟩, ⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} : Finset (Fin n)) := by
              ext w
              simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, diminishedFanGraph_adj,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              omega
            rw [hset,
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
              Finset.card_pair (by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
  have hsum : ∑ v : Fin n, (diminishedFanGraph n).degree v = 4 * n - 8 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v]
    let S4 : Finset (Fin n) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩}
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ S4) (f := fun v : Fin n ↦
      if v.1 = 0 then n - 2
      else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 2 else 3)).symm
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    have hrest_card : (Finset.univ \ S4).card = n - 4 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S4)
      rw [hS4_card, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hsum_S4 : ∑ v ∈ S4, (if v.1 = 0 then n - 2
        else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 2 else 3) = n + 4 := by
      simp only [S4]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_pair (by simp [Fin.ext_iff]; omega)]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show n - 1 ≠ 0 by omega, true_or, or_true]
      omega
    have hsum_rest : ∑ v ∈ Finset.univ \ S4, (if v.1 = 0 then n - 2
        else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 2 else 3) = 3 * (n - 4) := by
      have h3 : ∀ v ∈ Finset.univ \ S4, (if v.1 = 0 then n - 2
          else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 2 else 3) = 3 := by
        intro v hv
        simp only [S4, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or, Fin.ext_iff] at hv
        simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ↓reduceIte, or_self]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, hrest_card, smul_eq_mul]
      omega
    rw [hsplit, hsum_S4, hsum_rest]
    omega
  omega

/-- The paper's explicit strategy profile on `dF_{n-1}` (`main.tex:672-678`) for `n ≥ 4`:
- `0` buys `∅`,
- `1` buys `{(0, 2 n - 4), (2, n - 2)}`,
- `2` buys `{(3, n - 1)}`,
- `i` (`3 ≤ i < n - 1`) buys `{(0, n - i), (i + 1, n - 3 + i)}`,
- `n - 1` buys `{(0, 1)}`. -/
def paperDiminishedFanProfile (n : ℕ) (hn : 4 ≤ n) : Profile (Fin n) := fun v ↦
  if v.1 = 0 then ∅
  else if v.1 = 1 then {(⟨0, by omega⟩, 2 * n - 4), (⟨2, by omega⟩, n - 2)}
  else if v.1 = 2 then {(⟨3, by omega⟩, n - 1)}
  else if h : v.1 < n - 1 then {(⟨0, by omega⟩, n - v.1), (⟨v.1 + 1, by omega⟩, n - 3 + v.1)}
  else {(⟨0, by omega⟩, 1)}

/-- The paper's communication temporal graph on `dF_{n-1}`. -/
def paperDiminishedFanTemporal (n : ℕ) (hn : 4 ≤ n) : TemporalGraph (Fin n) :=
  commTemporalGraph (paperDiminishedFanProfile n hn)

/-- Exact strategy cardinality in `paperDiminishedFanProfile n hn`. -/
lemma card_paperDiminishedFanProfile {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (paperDiminishedFanProfile n hn v).card =
      if v.1 = 0 then 0 else if v.1 = 2 ∨ v.1 = n - 1 then 1 else 2 := by
  unfold paperDiminishedFanProfile
  by_cases h0 : v.1 = 0
  · simp only [h0, ↓reduceIte]; exact Finset.card_empty
  · simp only [h0, ↓reduceIte]
    by_cases h1 : v.1 = 1
    · simp only [h1, ↓reduceIte]
      simp only [show ¬ (1 = 2 ∨ 1 = n - 1) by omega, ↓reduceIte]
      have hne : ((⟨0, by omega⟩ : Fin n), 2 * n - 4) ≠ (⟨2, by omega⟩, n - 2) := by
        intro h; have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; simp at this
      exact Finset.card_pair hne
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v.1 = 2
      · simp only [h2, true_or, ↓reduceIte]; exact Finset.card_singleton _
      · simp only [h2, false_or, ↓reduceIte]
        by_cases hlt : v.1 < n - 1
        · simp only [hlt, show v.1 ≠ n - 1 by omega, ↓reduceDIte, ↓reduceIte]
          have hne : ((⟨0, by omega⟩ : Fin n), n - v.1) ≠
              (⟨v.1 + 1, by omega⟩, n - 3 + v.1) := by
            intro h; have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
          exact Finset.card_pair hne
        · simp only [hlt, ↓reduceDIte]
          simp only [show v.1 = n - 1 by omega, ↓reduceIte]
          exact Finset.card_singleton _

/-- Exact time-label membership in `paperDiminishedFanTemporal n hn`. -/
lemma mem_labels_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) {u v : Fin n} {t : ℕ} :
    t ∈ (paperDiminishedFanTemporal n hn).labels s(u, v) ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ t = 2 * n - 4) ∨
      (v.1 = 0 ∧ u.1 = 1 ∧ t = 2 * n - 4) ∨
      (u.1 = 0 ∧ 3 ≤ v.1 ∧ t = n - v.1) ∨
      (v.1 = 0 ∧ 3 ≤ u.1 ∧ t = n - u.1) ∨
      (1 ≤ u.1 ∧ u.1 + 1 = v.1 ∧ t = n - 3 + u.1) ∨
      (1 ≤ v.1 ∧ v.1 + 1 = u.1 ∧ t = n - 3 + v.1) := by
  unfold paperDiminishedFanTemporal
  rw [mem_commTemporalGraph_labels]
  unfold paperDiminishedFanProfile
  constructor
  · rintro ⟨hne, hmem | hmem⟩
    · split_ifs at hmem with h0 h1 h2 hlt
      · exact absurd hmem (Finset.notMem_empty _)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, h1, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only; omega,
          by omega⟩))))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only; omega, by omega⟩))))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
    · split_ifs at hmem with h0 h1 h2 hlt
      · exact absurd hmem (Finset.notMem_empty _)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, h1, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp only; omega,
          by omega⟩))))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp only; omega, by omega⟩))))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  · rintro (⟨hu0, hv1, rfl⟩ | ⟨hv0, hu1, rfl⟩ | ⟨hu0, hv3, rfl⟩ | ⟨hv0, hu3, rfl⟩ |
      ⟨hu1, huv, rfl⟩ | ⟨hv1, hvu, rfl⟩)
    · refine ⟨by intro h; subst h; omega, Or.inr ?_⟩
      split_ifs <;> try omega
      rw [Finset.mem_insert]; exact Or.inl (Prod.ext (Fin.ext hu0) rfl)
    · refine ⟨by intro h; subst h; omega, Or.inl ?_⟩
      split_ifs <;> try omega
      rw [Finset.mem_insert]; exact Or.inl (Prod.ext (Fin.ext hv0) rfl)
    · refine ⟨by intro h; subst h; omega, Or.inr ?_⟩
      split_ifs <;> try omega
      · rw [Finset.mem_insert]; exact Or.inl (Prod.ext (Fin.ext hu0) rfl)
      · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hu0) (by omega)
    · refine ⟨by intro h; subst h; omega, Or.inl ?_⟩
      split_ifs <;> try omega
      · rw [Finset.mem_insert]; exact Or.inl (Prod.ext (Fin.ext hv0) rfl)
      · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hv0) (by omega)
    · refine ⟨by intro h; subst h; omega, Or.inl ?_⟩
      split_ifs <;> try omega
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (by omega))
      · rw [Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
    · refine ⟨by intro h; subst h; omega, Or.inr ?_⟩
      split_ifs <;> try omega
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (by omega))
      · rw [Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)

/-- The underlying graph of `paperDiminishedFanTemporal n hn` is `diminishedFanGraph n`. -/
lemma graph_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) :
    (paperDiminishedFanTemporal n hn).graph = diminishedFanGraph n := by
  ext u v
  rw [(paperDiminishedFanTemporal n hn).adj_iff_labels_nonempty, diminishedFanGraph_adj]
  constructor
  · rintro ⟨_, t, ht⟩
    rw [mem_labels_paperDiminishedFan hn] at ht
    omega
  · intro h
    refine ⟨by intro heq; subst heq; omega, ?_⟩
    rcases h with ⟨hu0, hv1 | hv3⟩ | ⟨hv0, hu1 | hu3⟩ | ⟨hu1, huv⟩ | ⟨hv1, hvu⟩
    · exact ⟨2 * n - 4, (mem_labels_paperDiminishedFan hn).mpr (Or.inl ⟨hu0, hv1, rfl⟩)⟩
    · exact ⟨n - v.1, (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inl ⟨hu0, hv3,
      rfl⟩)))⟩
    · exact ⟨2 * n - 4, (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inl ⟨hv0, hu1, rfl⟩))⟩
    · exact ⟨n - u.1, (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv0, hu3, rfl⟩))))⟩
    · exact ⟨n - 3 + u.1, (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, huv, rfl⟩)))))⟩
    · exact ⟨n - 3 + v.1, (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv1, hvu, rfl⟩)))))⟩

/-- `paperDiminishedFanProfile n hn` has no self-loops. -/
lemma noSelfLoops_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) :
    (paperDiminishedFanProfile n hn).NoSelfLoops := by
  intro v t ht
  unfold paperDiminishedFanProfile at ht
  split_ifs at ht with h0 h1 h2 hlt
  · exact Finset.notMem_empty _ ht
  · rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h
    · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
    · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
  · rw [Finset.mem_singleton] at ht
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; dsimp only at this; omega
  · rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h
    · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
    · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
  · rw [Finset.mem_singleton] at ht
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; dsimp only at this; omega

/-- `paperDiminishedFanProfile n hn` has no double-bought edge-time labels. -/
lemma noDoubleBought_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) :
    (paperDiminishedFanProfile n hn).NoDoubleBought := by
  intro u v t huv hvu
  unfold paperDiminishedFanProfile at huv hvu
  split_ifs at huv with h0 h1 h2 hlt
  · exact Finset.notMem_empty _ huv
  · rw [Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at hvu; exact Finset.notMem_empty _ hvu
    · dsimp only at hvu
      split_ifs at hvu <;> try omega
      rw [Finset.mem_singleton] at hvu
      have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; dsimp only at this; omega
  · rw [Finset.mem_singleton] at huv
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    dsimp only at hvu
    split_ifs at hvu <;> try omega
    · rw [Finset.mem_insert, Finset.mem_singleton] at hvu
      rcases hvu with h | h
      · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
      · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
    · rw [Finset.mem_singleton] at hvu
      have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; dsimp only at this; omega
  · rw [Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at hvu; exact Finset.notMem_empty _ hvu
    · dsimp only at hvu
      split_ifs at hvu <;> try omega
      · rw [Finset.mem_insert, Finset.mem_singleton] at hvu
        rcases hvu with h | h
        · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
        · have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; dsimp only at this; omega
      · rw [Finset.mem_singleton] at hvu
        have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; dsimp only at this; omega
  · rw [Finset.mem_singleton] at huv
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    simp only [↓reduceIte] at hvu; exact Finset.notMem_empty _ hvu

/-- `paperDiminishedFanTemporal n hn` has a simple labelling. -/
lemma isSimpleLabelling_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) :
    (paperDiminishedFanTemporal n hn).IsSimpleLabelling := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (diminishedFanGraph n).Adj u v := by rwa [← graph_paperDiminishedFan hn]
    rw [diminishedFanGraph_adj] at hadj
    rcases hadj with ⟨hu0, hv1 | hv3⟩ | ⟨hv0, hu1 | hu3⟩ | ⟨hu1, huv⟩ | ⟨hv1, hvu⟩
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {2 * n - 4} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {n - v.1} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {2 * n - 4} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {n - u.1} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {n - 3 + u.1} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]
    · have hs : (paperDiminishedFanTemporal n hn).labels s(u, v) = {n - 3 + v.1} := by
        ext t; simp only [mem_labels_paperDiminishedFan hn, Finset.mem_singleton]; omega
      rw [hs, Finset.card_singleton]

/-- Helper: ascending path along `v_i → v_{i+1} → … → v_j` in `paperDiminishedFanTemporal n hn`
for `1 ≤ i ≤ j < n`, with all timestamps `≥ n - 3 + i` (and strictly increasing). -/
private lemma exists_ascending_path_fan {n : ℕ} (hn : 4 ≤ n) :
    ∀ (d : ℕ) (i j : Fin n), 1 ≤ i.1 → j.1 = i.1 + d →
      ∃ p : TemporalPath (paperDiminishedFanTemporal n hn) i j,
        p.length = d ∧ (∀ t ∈ walkTimes p.steps, n - 3 + i.1 ≤ t) ∧
        (∀ w ∈ walkVertices i p.steps, i.1 ≤ w.1)
  | 0, i, j, _, hij => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    exact ⟨⟨⟨[], rfl, trivial, List.Pairwise.nil⟩, List.nodup_singleton i⟩, rfl,
      by simp, by simp⟩
  | d + 1, i, j, hi1, hij => by
    let i' : Fin n := ⟨i.1 + 1, by omega⟩
    obtain ⟨q, hqlen, hqtimes, hqverts⟩ :=
      exists_ascending_path_fan hn d i' j (by dsimp [i']; omega) (by dsimp [i']; omega)
    have h1 : n - 3 + i.1 ∈ (paperDiminishedFanTemporal n hn).labels s(i, i') :=
      (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi1, rfl, rfl⟩)))))
    have hlt : ∀ t ∈ walkTimes q.steps, n - 3 + i.1 < t := fun t ht ↦ by
      have := hqtimes t ht; dsimp [i'] at this; omega
    have hnot : i ∉ walkVertices i' q.steps := fun hmem ↦ by
      have := hqverts i hmem; dsimp [i'] at this; omega
    let p : TemporalPath (paperDiminishedFanTemporal n hn) i j :=
      ⟨⟨(i', n - 3 + i.1) :: q.steps, q.end_eq, ⟨h1, q.valid⟩,
        List.pairwise_cons.mpr ⟨hlt, q.strict_times⟩⟩,
        List.nodup_cons.mpr ⟨hnot, q.nodup_verts⟩⟩
    refine ⟨p, ?_, ?_, ?_⟩
    · change q.steps.length + 1 = d + 1; change q.steps.length = d at hqlen; omega
    · intro t ht
      change t ∈ (n - 3 + i.1) :: walkTimes q.steps at ht
      rw [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact le_rfl
      · exact (hlt t ht).le
    · intro w hw
      change w ∈ i :: walkVertices i' q.steps at hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact le_rfl
      · have := hqverts w hw; dsimp [i'] at this; omega

/-- `paperDiminishedFanTemporal n hn` is temporally connected for every `n ≥ 4`. -/
lemma temporallyConnected_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) :
    (paperDiminishedFanTemporal n hn).TemporallyConnected := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact ⟨TemporalPath.nil _ u⟩
  by_cases hadj : (paperDiminishedFanTemporal n hn).graph.Adj u v
  · obtain ⟨_, t, ht⟩ := (paperDiminishedFanTemporal n hn).adj_iff_labels_nonempty.mp hadj
    exact ⟨TemporalPath.single ht⟩
  rw [graph_paperDiminishedFan hn, diminishedFanGraph_adj] at hadj
  by_cases hu0 : u.1 = 0
  · -- Only non-neighbor of `0` is `v = 2`: `0 --(n-3)--> 3 --(n-1)--> 2`.
    have hv2 : v.1 = 2 := by
      have : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      omega
    have h03 : n - 3 ∈ (paperDiminishedFanTemporal n hn).labels s(u, ⟨3, by omega⟩) :=
      (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inl ⟨hu0, by dsimp only; omega, rfl⟩)))
    have h32 : n - 1 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨3, by omega⟩, v) :=
      (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp only; omega, by omega⟩)))))
    obtain ⟨p, _⟩ := exists_temporalPath_length_two huv h03 h32 (by omega)
    exact ⟨p⟩
  by_cases hv0 : v.1 = 0
  · -- Only non-neighbor of `0` is `u = 2`: `2 --(n-2)--> 1 --(2n-4)--> 0`.
    have hu2 : u.1 = 2 := by
      have : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      omega
    have h21 : n - 2 ∈ (paperDiminishedFanTemporal n hn).labels s(u, ⟨1, by omega⟩) :=
      (mem_labels_paperDiminishedFan hn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩)))))
    have h10 : 2 * n - 4 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨1, by omega⟩, v) :=
      (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inl ⟨hv0, rfl, rfl⟩))
    obtain ⟨p, _⟩ := exists_temporalPath_length_two huv h21 h10 (by omega)
    exact ⟨p⟩
  -- Now `1 ≤ u.1` and `1 ≤ v.1` and `u ≠ v`.
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
  · obtain ⟨p, _, _, _⟩ :=
      exists_ascending_path_fan hn (v.1 - u.1) u v (by omega) (by omega)
    exact ⟨p⟩
  · -- `1 ≤ v.1 < u.1` and `¬ Adj u v`, so `3 ≤ u.1` (if `u.1 = 2`, then `v.1 = 1` is adjacent!).
    have hu3 : 3 ≤ u.1 := by omega
    by_cases hv1 : v.1 = 1
    · -- `u --(n-u)--> 0 --(2n-4)--> 1`.
      have hu0' : n - u.1 ∈ (paperDiminishedFanTemporal n hn).labels s(u, ⟨0, by omega⟩) :=
        (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu3, rfl⟩))))
      have h01 : 2 * n - 4 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨0, by omega⟩, v) :=
        (mem_labels_paperDiminishedFan hn).mpr (Or.inl ⟨rfl, hv1, rfl⟩)
      obtain ⟨p, _⟩ := exists_temporalPath_length_two huv hu0' h01 (by omega)
      exact ⟨p⟩
    by_cases hv2 : v.1 = 2
    · -- `4 ≤ u.1`: `u --(n-u)--> 0 --(n-3)--> 3 --(n-1)--> 2`.
      have hu4 : 4 ≤ u.1 := by omega
      have h1 : n - u.1 ∈ (paperDiminishedFanTemporal n hn).labels s(u, ⟨0, by omega⟩) :=
        (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu3, rfl⟩))))
      have h2 : n - 3 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨0, by omega⟩, ⟨3, by omega⟩) :=
        (mem_labels_paperDiminishedFan hn).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, rfl⟩)))
      have h3 : n - 1 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨3, by omega⟩, v) :=
        (mem_labels_paperDiminishedFan hn).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp only; omega, by omega⟩)))))
      exact ⟨⟨⟨[(⟨0, by omega⟩, n - u.1), (⟨3, by omega⟩, n - 3), (v, n - 1)], rfl,
        ⟨h1, h2, h3, trivial⟩, by simp; omega⟩,
        by simp [Fin.ext_iff]; omega⟩⟩
    · -- `3 ≤ v.1 < u.1`: `u --(n-u)--> 0 --(n-v)--> v`.
      have hu0' : n - u.1 ∈ (paperDiminishedFanTemporal n hn).labels s(u, ⟨0, by omega⟩) :=
        (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu3, rfl⟩))))
      have h0v : n - v.1 ∈ (paperDiminishedFanTemporal n hn).labels s(⟨0, by omega⟩, v) :=
        (mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)))
      obtain ⟨p, _⟩ := exists_temporalPath_length_two huv hu0' h0v (by omega)
      exact ⟨p⟩

/-- Key index-increment invariant for `paperDiminishedFanTemporal n hn`: every valid strictly
increasing step sequence between nonzero vertices increases the vertex index by at most its
length! -/
private lemma endVertex_val_le_add_length_fan {n : ℕ} (hn : 4 ≤ n) :
    ∀ (k : ℕ) (u : Fin n) (steps : List (Fin n × ℕ)),
      steps.length ≤ k → 1 ≤ u.1 → 1 ≤ (endVertex u steps).1 →
      ValidSteps (paperDiminishedFanTemporal n hn) u steps →
      (walkTimes steps).Pairwise (· < ·) →
      (endVertex u steps).1 ≤ u.1 + steps.length
  | _, u, [], _, _, _, _, _ => by simp
  | k + 1, u, (w, t) :: rest, hlen, hu1, hend1, ⟨h1, hrest⟩, hst => by
    by_cases hw0 : w.1 = 0
    · -- Detour through hub `0`: must exit `0` to some `w₂ ≠ 0` at `t₂ > t`, forcing `w₂.1 < u.1`!
      cases rest with
      | nil =>
        simp only [endVertex_cons, endVertex_nil] at hend1
        omega
      | cons hd2 rest2 =>
        rcases hd2 with ⟨w₂, t₂⟩
        have hlt12 : t < t₂ := by
          simp only [walkTimes_cons, List.pairwise_cons] at hst
          exact hst.1 t₂ List.mem_cons_self
        have hlabel1 := (mem_labels_paperDiminishedFan hn).mp h1
        have hlabel2 := (mem_labels_paperDiminishedFan hn).mp hrest.1
        have hw2_lt : w₂.1 < u.1 := by omega
        have hw2_ge1 : 1 ≤ w₂.1 := by omega
        have hst2 : (walkTimes rest2).Pairwise (· < ·) := by
          simp only [walkTimes_cons, List.pairwise_cons] at hst
          exact hst.2.2
        have hih := endVertex_val_le_add_length_fan hn k w₂ rest2
          (by simp at hlen; omega) hw2_ge1 hend1 hrest.2 hst2
        change (endVertex w₂ rest2).1 ≤ u.1 + (rest2.length + 2)
        omega
    · -- Non-hub step `u → w`: `|u.1 - w.1| = 1`, so `w.1 ≤ u.1 + 1`.
      have hlabel1 := (mem_labels_paperDiminishedFan hn).mp h1
      have hw_le : w.1 ≤ u.1 + 1 := by omega
      have hst' : (walkTimes rest).Pairwise (· < ·) := by
        simp only [walkTimes_cons, List.pairwise_cons] at hst
        exact hst.2
      have hih := endVertex_val_le_add_length_fan hn k w rest
        (by simp at hlen; omega) (by omega) hend1 hrest hst'
      change (endVertex w rest).1 ≤ u.1 + (rest.length + 1)
      omega

/-- Exact lower bound on upward temporal distances along the fan path: for `1 ≤ i < j < n`,
`j - i ≤ temporalDist (paperDiminishedFanTemporal n hn) i j` (`main.tex:692`). -/
lemma sub_le_temporalDist_paperDiminishedFan {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (hu : 1 ≤ u.1) (hv : 1 ≤ v.1) :
    v.1 - u.1 ≤ temporalDist (paperDiminishedFanTemporal n hn) u v := by
  obtain ⟨p, hp⟩ :=
    exists_temporalPath_length_eq_temporalDist (temporallyConnected_paperDiminishedFan hn u v)
  have hbound := endVertex_val_le_add_length_fan hn p.steps.length u p.steps le_rfl hu
    (by rw [p.end_eq]; exact hv) p.valid p.strict_times
  rw [p.end_eq] at hbound
  change p.steps.length = temporalDist (paperDiminishedFanTemporal n hn) u v at hp
  omega

/-- **Lemma `lemma:diminishedfan_shortest`, item 1 (`main.tex:661`)**: exact social optimum for
`α ≥ 2` and `n ≥ 4`. -/
theorem diminishedFan_optSocialCost {α : ℝ} (hα : 2 ≤ α) {n : ℕ} (hn : 4 ≤ n) :
    optSocialCost α (Fin n) = 2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4) :=
  optSocialCost_of_two_le hα hn

/-- Helper sum identity: `6 * ∑_{i=0}^{m-1} ∑_{j=0}^{m-1} (j - i) = m * (m - 1) * (m + 1)`. -/
private lemma six_mul_sum_sub_fin (m : ℕ) :
    6 * ∑ i : Fin m, ∑ j : Fin m, (j.1 - i.1) = (m - 1) * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hinner : ∀ i : Fin k, ∑ j : Fin (k + 1), (j.1 - i.1) =
        (∑ j : Fin k, (j.1 - i.1)) + (k - i.1) := fun i ↦ by
      rw [Fin.sum_univ_castSucc]; simp
    have hlast : ∑ j : Fin (k + 1), (j.1 - (Fin.last k).1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp only [Fin.val_last]; omega
    rw [hlast, add_zero]
    simp only [Fin.val_castSucc]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_add_distrib, mul_add, ih]
    have htri : 2 * ∑ i : Fin k, (k - i.1) = k * (k + 1) := by
      clear ih hinner hlast
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_castSucc]
        have hstep : ∀ i : Fin r, (r + 1 - (Fin.castSucc i).1) = (r - i.1) + 1 := fun i ↦ by
          simp only [Fin.val_castSucc]; omega
        rw [Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        simp only [Fin.val_last, Nat.add_sub_cancel_left]
        nlinarith
    have h6 : 6 * ∑ i : Fin k, (k - i.1) = 3 * (k * (k + 1)) := by omega
    rw [h6]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Lemma `lemma:diminishedfan_shortest`, item 2 (`main.tex:662`)**: for every `α : ℝ` and
`n ≥ 4`, the social cost of `paperDiminishedFanProfile n hn` is at least
`α (2 n - 4) + (n - 2)^3 / 6`. -/
theorem diminishedFan_socialCost_ge (α : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    α * (2 * (n : ℝ) - 4) + ((n : ℝ) - 2) ^ 3 / 6 ≤
      socialCost α (paperDiminishedFanProfile n hn) := by
  classical
  rw [socialCost_eq_graphCost (noSelfLoops_paperDiminishedFan hn)
      (noDoubleBought_paperDiminishedFan hn), graphCost_eq]
  change α * ((paperDiminishedFanTemporal n hn).totalLabels : ℝ) +
    ∑ u : Fin n, ∑ v : Fin n, (temporalDist (paperDiminishedFanTemporal n hn) u v : ℝ) ≥ _
  have htot : (paperDiminishedFanTemporal n hn).totalLabels = 2 * n - 4 := by
    rw [(paperDiminishedFanTemporal n hn).totalLabels_eq_card_edgeFinset_of_simple
      (isSimpleLabelling_paperDiminishedFan hn)]
    have hc : (paperDiminishedFanTemporal n hn).graph.edgeFinset.card =
        (diminishedFanGraph n).edgeFinset.card := by
      congr 1; ext e; simp [graph_paperDiminishedFan hn]
    rw [hc, card_edgeFinset_diminishedFanGraph hn]
  have htotR : ((paperDiminishedFanTemporal n hn).totalLabels : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [htot, Nat.cast_sub (by omega : 4 ≤ 2 * n)]; push_cast; rfl
  -- Lower bound the distance sum by restricting to `u, v ≥ 1` (`Fin (n - 1)` shifted by `+1`).
  have hdist_nat : (n - 2) * (n - 1) * n ≤
      6 * ∑ u : Fin n, ∑ v : Fin n, temporalDist (paperDiminishedFanTemporal n hn) u v := by
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hsum_ge : ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), (j.1 - i.1) ≤
        ∑ u : Fin n, ∑ v : Fin n, temporalDist (paperDiminishedFanTemporal n hn) u v := by
      calc ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), (j.1 - i.1)
          ≤ ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
              temporalDist (paperDiminishedFanTemporal n hn) (emb i) (emb j) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hemb : ∀ x : Fin (n - 1), (emb x).1 = x.1 + 1 := fun _ ↦ rfl
            have hsub := sub_le_temporalDist_paperDiminishedFan hn
              (u := emb i) (v := emb j) (by rw [hemb]; omega) (by rw [hemb]; omega)
            rw [hemb, hemb] at hsub
            omega
        _ ≤ ∑ i : Fin (n - 1), ∑ v : Fin n,
              temporalDist (paperDiminishedFanTemporal n hn) (emb i) v := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← Finset.sum_map _ emb]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ ∑ u : Fin n, ∑ v : Fin n,
              temporalDist (paperDiminishedFanTemporal n hn) u v := by
            rw [← Finset.sum_map
              (f := fun u ↦ ∑ v : Fin n, temporalDist (paperDiminishedFanTemporal n hn) u v)
              Finset.univ emb]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h6 := six_mul_sum_sub_fin (n - 1)
    have heq : (n - 1 - 1) * (n - 1) * (n - 1 + 1) = (n - 2) * (n - 1) * n := by
      have : n - 1 - 1 = n - 2 := by omega
      have : n - 1 + 1 = n := by omega
      simp_all
    omega
  have hdistR : ((n : ℝ) - 2) ^ 3 / 6 ≤
      ∑ u : Fin n, ∑ v : Fin n, (temporalDist (paperDiminishedFanTemporal n hn) u v : ℝ) := by
    have hcast : (((n - 2) * (n - 1) * n : ℕ) : ℝ) ≤
        6 * ∑ u : Fin n, ∑ v : Fin n, (temporalDist (paperDiminishedFanTemporal n hn) u v : ℝ) := by
      exact_mod_cast hdist_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    push_cast at hcast
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcube : ((n : ℝ) - 2) ^ 3 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ) := by nlinarith
    linarith
  rw [htotR]
  linarith

end DiminishedFanConstruction

/-! ### Refutations of Diminished Fan Nash Equilibrium (`main.tex:664`) -/

section DiminishedFanRefutation

/-- **Refutation (`main.tex:664`, out-reachability `c⁺`)**: for EVERY `n ≥ 4` and `α > 2`,
the paper's explicit diminished fan profile `paperDiminishedFanProfile n hn` is NOT an out-Nash
equilibrium (`v_1` profitably deviates from `{(v_0, 2n-4), (v_2, n-2)}` to `{(v_0, 0)}`, saving
`α > 2` while increasing total distance by at most `2`). -/
theorem not_isOutNash_paperDiminishedFan {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsOutNash α (paperDiminishedFanProfile n hn) := by
  intro hne
  let s := paperDiminishedFanProfile n hn
  let v1 : Fin n := ⟨1, by omega⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let a' : Strategy (Fin n) := {(v0, 0)}
  let s' := Function.update s v1 a'
  have hv1_card : (s v1).card = 2 := by
    have hc := card_paperDiminishedFanProfile hn v1
    have h0 : v1.1 ≠ 0 := by dsimp [v1]; omega
    have h2 : ¬ (v1.1 = 2 ∨ v1.1 = n - 1) := by dsimp [v1]; omega
    simp only [h0, h2, ↓reduceIte] at hc
    exact hc
  have ha_card : (s' v1).card = 1 := by simp [s', a']
  have hlab_other : ∀ {x y : Fin n} {t : ℕ}, x ≠ v1 → y ≠ v1 →
      t ∈ (paperDiminishedFanTemporal n hn).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t hx hy ht
    unfold paperDiminishedFanTemporal at ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    exact ⟨ht.1, by simpa [s', Function.update_of_ne hx, Function.update_of_ne hy] using ht.2⟩
  have hlab_10 : 0 ∈ (commTemporalGraph s').labels s(v1, v0) := by
    rw [mem_commTemporalGraph_labels]
    exact ⟨by intro h; have := congrArg Fin.val h; simp [v1, v0] at this, Or.inl (by simp [s', a'])⟩
  have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') v1 w,
      p.length ≤ if w.1 = 1 then 0 else if w.1 = 0 then 1 else if w.1 = 2 then 3 else 2 := by
    intro w
    by_cases hw1 : w.1 = 1
    · have hw_eq : w = v1 := Fin.ext hw1
      obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') v1
      exact ⟨hw_eq ▸ p, by simp only [hw1, ↓reduceIte]; cases hw_eq; exact le_of_eq hp⟩
    by_cases hw0 : w.1 = 0
    · have hw_eq : w = v0 := Fin.ext hw0
      obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hw_eq ▸ hlab_10)
      exact ⟨p, by simp [hp, hw0]⟩
    by_cases hw2 : w.1 = 2
    · -- 3-hop path: `v1 --0--> v0 --(n-3)--> v3 --(n-1)--> v2`.
      have h03 : n - 3 ∈ (commTemporalGraph s').labels s(v0, ⟨3, by omega⟩) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
          (by intro h; have := congrArg Fin.val h; simp [v1] at this)
          ((mem_labels_paperDiminishedFan hn).mpr
            (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega, rfl⟩))))
      have h3w : n - 1 ∈ (commTemporalGraph s').labels s(⟨3, by omega⟩, w) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v1] at this)
          (by intro h; have := congrArg Fin.val h; simp [v1] at this; omega)
          ((mem_labels_paperDiminishedFan hn).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp only; omega, by omega⟩))))))
      let p : TemporalPath (commTemporalGraph s') v1 w :=
        ⟨⟨[(v0, 0), (⟨3, by omega⟩, n - 3), (w, n - 1)], rfl, ⟨hlab_10, h03, h3w, trivial⟩,
          by simp; omega⟩,
          by simp [v1, v0, Fin.ext_iff]; omega⟩
      exact ⟨p, by simp only [hw2, ↓reduceIte]; exact le_rfl⟩
    · -- `3 ≤ w.1`: 2-hop path `v1 --0--> v0 --(n - w.1)--> w`.
      have h0w : n - w.1 ∈ (commTemporalGraph s').labels s(v0, w) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this)
          (by intro h; have := congrArg Fin.val h; simp [v1] at this; omega)
          ((mem_labels_paperDiminishedFan hn).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩))))
      obtain ⟨p, hp⟩ := exists_temporalPath_length_two
        (by intro h; have := congrArg Fin.val h; simp [v1] at this; omega) hlab_10 h0w (by omega)
      exact ⟨p, by simp [hp, hw1, hw0, hw2]⟩
  have hle := hne v1 a'
  have hconn_s := temporallyConnected_paperDiminishedFan hn
  rw [outPlayerECost_eq_ofReal (by linarith) (hconn_s v1),
    outPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg (by linarith) _ _),
    outPlayerCost_eq, outPlayerCost_eq, hv1_card, ha_card] at hle
  have hsum_diff : ∑ w : Fin n, (temporalDist (commTemporalGraph s') v1 w : ℝ) ≤
      ∑ w : Fin n, (temporalDist (commTemporalGraph s) v1 w : ℝ) + 2 := by
    have hpt : ∀ w : Fin n, (temporalDist (commTemporalGraph s') v1 w : ℝ) ≤
        (temporalDist (commTemporalGraph s) v1 w : ℝ) +
          if w = ⟨2, by omega⟩ then 2 else 0 := fun w ↦ by
      obtain ⟨p, hp⟩ := hreach' w
      have hdw' := (temporalDist_le_length p).trans hp
      by_cases hw1 : w.1 = 1
      · have hw_eq : w = v1 := Fin.ext hw1
        subst hw_eq
        have hne2 : v1 ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [v1] at this
        simp [hne2]
      · by_cases hw0 : w.1 = 0
        · have hne2 : w ≠ ⟨2, by omega⟩ := by intro h; rw [h] at hw0; simp at hw0
          have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) v1 w : ℝ) := by
            exact_mod_cast one_le_temporalDist_of_ne (hconn_s v1 w)
              (by intro h; have := congrArg Fin.val h; simp [v1] at this; omega)
          simp only [hw0, ↓reduceIte] at hdw'
          simp only [hne2, ↓reduceIte, add_zero]
          have : (temporalDist (commTemporalGraph s') v1 w : ℝ) ≤ 1 := by exact_mod_cast hdw'
          linarith
        · by_cases hw2 : w.1 = 2
          · have hweq : w = ⟨2, by omega⟩ := Fin.ext hw2
            have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) v1 w : ℝ) := by
              exact_mod_cast one_le_temporalDist_of_ne (hconn_s v1 w)
                (by intro h; have := congrArg Fin.val h; simp [v1] at this; omega)
            simp only [hw2, ↓reduceIte] at hdw'
            rw [hweq]; simp only [↓reduceIte]
            have : (temporalDist (commTemporalGraph s') v1 w : ℝ) ≤ 3 := by exact_mod_cast hdw'
            rw [← hweq]; linarith
          · have hne2 : w ≠ ⟨2, by omega⟩ := by intro h; rw [h] at hw2; simp at hw2
            have h2s : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) v1 w : ℝ) := by
              have hsub := sub_le_temporalDist_paperDiminishedFan hn
                (u := v1) (v := w) (by simp [v1]) (by omega)
              have h2nat : 2 ≤ temporalDist (paperDiminishedFanTemporal n hn) v1 w := by
                have hv1_val : v1.1 = 1 := rfl
                omega
              exact_mod_cast h2nat
            simp only [hw1, hw0, hw2, ↓reduceIte] at hdw'
            simp only [hne2, ↓reduceIte, add_zero]
            have : (temporalDist (commTemporalGraph s') v1 w : ℝ) ≤ 2 := by exact_mod_cast hdw'
            linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa using hsum
  push_cast at hle
  linarith

/-- **Refutation (`main.tex:664`, in-reachability `c⁻`)**: for EVERY `n ≥ 5` and `α > 1`
(in particular for all `α ≥ 2`), `paperDiminishedFanProfile n hn` is NOT an in-Nash equilibrium
(`v_3` deviates from `{(v_0, n-3), (v_4, n)}` to `{(v_0, 2 n)}`, saving `α > 1` while increasing
total incoming distance by at most `1`). -/
theorem not_isInNash_paperDiminishedFan {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsInNash α (paperDiminishedFanProfile n (by omega)) := by
  intro hne
  let s := paperDiminishedFanProfile n (by omega)
  let v3 : Fin n := ⟨3, by omega⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let a' : Strategy (Fin n) := {(v0, 2 * n)}
  let s' := Function.update s v3 a'
  have hv3_card : (s v3).card = 2 := by
    have hc := card_paperDiminishedFanProfile (by omega : 4 ≤ n) v3
    have h0 : v3.1 ≠ 0 := by dsimp [v3]; omega
    have h2 : ¬ (v3.1 = 2 ∨ v3.1 = n - 1) := by dsimp [v3]; omega
    simp only [h0, h2, ↓reduceIte] at hc
    exact hc
  have ha_card : (s' v3).card = 1 := by simp [s', a']
  have hlab_other : ∀ {x y : Fin n} {t : ℕ}, x ≠ v3 → y ≠ v3 →
      t ∈ (paperDiminishedFanTemporal n (by omega)).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t hx hy ht
    unfold paperDiminishedFanTemporal at ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    exact ⟨ht.1, by simpa [s', Function.update_of_ne hx, Function.update_of_ne hy] using ht.2⟩
  have hlab_03 : 2 * n ∈ (commTemporalGraph s').labels s(v0, v3) := by
    rw [mem_commTemporalGraph_labels]
    exact ⟨by intro h; have := congrArg Fin.val h; simp [v0, v3] at this, Or.inr (by simp [s', a'])⟩
  -- Edge `(v2, v3)` at time `n - 1` is owned by `v2`, so it survives in `s'`!
  have hlab_23 : n - 1 ∈ (commTemporalGraph s').labels s(⟨2, by omega⟩, v3) := by
    rw [mem_commTemporalGraph_labels]
    have h23 : (⟨2, by omega⟩ : Fin n) ≠ v3 := by
      intro h; have := congrArg Fin.val h; simp [v3] at this
    refine ⟨h23, Or.inl ?_⟩
    simp only [s', Function.update_of_ne h23]
    unfold s paperDiminishedFanProfile
    dsimp only
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    exact Finset.mem_singleton_self _
  have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') w v3,
      p.length ≤ if w.1 = 3 then 0 else if w.1 = 0 ∨ w.1 = 2 then 1 else 2 := by
    intro w
    by_cases hw3 : w.1 = 3
    · have hw_eq : w = v3 := Fin.ext hw3
      obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') v3
      exact ⟨hw_eq ▸ p, by simp only [hw3, ↓reduceIte]; cases hw_eq; exact le_of_eq hp⟩
    by_cases hw0 : w.1 = 0
    · have hw_eq : w = v0 := Fin.ext hw0
      obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hw_eq ▸ hlab_03)
      exact ⟨p, by simp [hp, hw0]⟩
    by_cases hw2 : w.1 = 2
    · have hw_eq : w = ⟨2, by omega⟩ := Fin.ext hw2
      obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hw_eq ▸ hlab_23)
      exact ⟨p, by simp [hp, hw2]⟩
    by_cases hw1 : w.1 = 1
    · -- 2-hop path `v1 --(n-2)--> v2 --(n-1)--> v3`.
      have h12 : n - 2 ∈ (commTemporalGraph s').labels s(w, ⟨2, by omega⟩) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp [v3] at this)
          ((mem_labels_paperDiminishedFan (by omega)).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only; omega, by omega⟩))))))
      obtain ⟨p, hp⟩ := exists_temporalPath_length_two
        (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega) h12 hlab_23 (by omega)
      exact ⟨p, by simp [hp, hw3, hw0, hw2]⟩
    · -- `4 ≤ w.1`: 2-hop path `w --(n - w.1)--> v0 --(2 n)--> v3`.
      have hw0_lab : n - w.1 ∈ (commTemporalGraph s').labels s(w, v0) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp [v0, v3] at this)
          ((mem_labels_paperDiminishedFan (by omega)).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)))))
      obtain ⟨p, hp⟩ := exists_temporalPath_length_two
        (by intro h; have :=
          congrArg Fin.val h; simp [v3] at this; omega) hw0_lab hlab_03 (by omega)
      exact ⟨p, by simp [hp, hw3, hw0, hw2]⟩
  have hle := hne v3 a'
  have hconn_s := temporallyConnected_paperDiminishedFan (by omega : 4 ≤ n)
  rw [inPlayerECost_eq_ofReal (by linarith) (fun w ↦ hconn_s w v3),
    inPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg (by linarith) _ _),
    inPlayerCost_eq, inPlayerCost_eq, hv3_card, ha_card] at hle
  have hsum_diff : ∑ w : Fin n, (temporalDist (commTemporalGraph s') w v3 : ℝ) ≤
      ∑ w : Fin n, (temporalDist (commTemporalGraph s) w v3 : ℝ) + 1 := by
    have hpt : ∀ w : Fin n, (temporalDist (commTemporalGraph s') w v3 : ℝ) ≤
        (temporalDist (commTemporalGraph s) w v3 : ℝ) +
          if w = ⟨4, by omega⟩ then 1 else 0 := fun w ↦ by
      obtain ⟨p, hp⟩ := hreach' w
      have hdw' := (temporalDist_le_length p).trans hp
      by_cases hw3 : w.1 = 3
      · have hw_eq : w = v3 := Fin.ext hw3
        subst hw_eq
        have hne4 : v3 ≠ ⟨4, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [v3] at this
        simp [hne4]
      · by_cases hw02 : w.1 = 0 ∨ w.1 = 2
        · have hne4 : w ≠ ⟨4, by omega⟩ := by intro h; rw [h] at hw02; simp at hw02
          have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) w v3 : ℝ) := by
            exact_mod_cast one_le_temporalDist_of_ne (hconn_s w v3)
              (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega)
          simp only [hw3, hw02, ↓reduceIte] at hdw'
          simp only [hne4, ↓reduceIte, add_zero]
          have : (temporalDist (commTemporalGraph s') w v3 : ℝ) ≤ 1 := by exact_mod_cast hdw'
          linarith
        · by_cases hw4 : w.1 = 4
          · have hweq : w = ⟨4, by omega⟩ := Fin.ext hw4
            have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) w v3 : ℝ) := by
              exact_mod_cast one_le_temporalDist_of_ne (hconn_s w v3)
                (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega)
            simp only [hw3, hw02, ↓reduceIte] at hdw'
            rw [hweq]; simp only [↓reduceIte]
            have : (temporalDist (commTemporalGraph s') w v3 : ℝ) ≤ 2 := by exact_mod_cast hdw'
            rw [← hweq]; linarith
          · have hne4 : w ≠ ⟨4, by omega⟩ := by intro h; rw [h] at hw4; simp at hw4
            have hnadj : ¬ (paperDiminishedFanTemporal n (by omega)).graph.Adj w v3 := by
              rw [graph_paperDiminishedFan (by omega), diminishedFanGraph_adj]
              dsimp [v3]; omega
            have h2s : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) w v3 : ℝ) := by
              exact_mod_cast two_le_temporalDist_of_not_adj (hconn_s w v3)
                (by intro h; have := congrArg Fin.val h; simp [v3] at this; omega) hnadj
            simp only [hw3, hw02, ↓reduceIte] at hdw'
            simp only [hne4, ↓reduceIte, add_zero]
            have : (temporalDist (commTemporalGraph s') w v3 : ℝ) ≤ 2 := by exact_mod_cast hdw'
            linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa using hsum
  push_cast at hle
  linarith

/-- **Universal-ownership Refutation on `paperDiminishedFanTemporal n hn` (`main.tex:664`)**:
for EVERY `n ≥ 7`, EVERY `α > n * (n - 1) / 2`, and ANY profile `s` (under ANY edge ownership!)
with `commTemporalGraph s = paperDiminishedFanTemporal n hn`, `s` is NOT an out-Nash
equilibrium. -/
theorem not_isOutNash_of_paperDiminishedFanTemporal {α : ℝ} {n : ℕ} (hn : 7 ≤ n)
    (hα : (n : ℝ) * ((n : ℝ) - 1) / 2 < α)
    {s : Profile (Fin n)} (hs : commTemporalGraph s = paperDiminishedFanTemporal n (by omega)) :
    ¬ IsOutNash α s := by
  intro hne
  have hα_pos : 0 < α := by
    have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hconn := hne.temporallyConnected
  have hloop := hne.noSelfLoops hα_pos
  have hdbl := hne.noDoubleBought hα_pos
  -- Pigeonhole: `∑ v, (s v).card = 2 n - 4`, while `(s v_3).card ≤ deg(v_3) = 3`, so some
  -- `u ≠ v_3` owns `≥ 2` edges (since `2 n - 7 > n - 1` for `n ≥ 7`)!
  have htot : ∑ v : Fin n, (s v).card = 2 * n - 4 := by
    classical
    have hn4 : 4 ≤ n := by omega
    rw [sum_card_eq_totalLabels_commTemporalGraph hloop hdbl, hs,
      (paperDiminishedFanTemporal n hn4).totalLabels_eq_card_edgeFinset_of_simple
        (isSimpleLabelling_paperDiminishedFan hn4)]
    have hc : (paperDiminishedFanTemporal n hn4).graph.edgeFinset.card =
        (diminishedFanGraph n).edgeFinset.card := by
      congr 1; ext e; simp [graph_paperDiminishedFan hn4]
    rw [hc, card_edgeFinset_diminishedFanGraph hn4]
  let v3 : Fin n := ⟨3, by omega⟩
  have hv3_le : (s v3).card ≤ 3 := by
    classical
    have hn4 : 4 ≤ n := by omega
    have hsub : (s v3).image Prod.fst ⊆ (diminishedFanGraph n).neighborFinset v3 := by
      intro w hw
      obtain ⟨⟨w', t⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
      have hne_w : v3 ≠ w' := fun h ↦ hloop v3 t (h ▸ hmem)
      have hadj : (commTemporalGraph s).graph.Adj v3 w' :=
        (commTemporalGraph_adj s).mpr ⟨hne_w, t, Or.inl hmem⟩
      rw [hs, graph_paperDiminishedFan hn4] at hadj
      exact ((diminishedFanGraph n).mem_neighborFinset v3 w').mpr hadj
    have hinj : ((s v3).image Prod.fst).card = (s v3).card := by
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have hp₁' : p₁ ∈ s v3 := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ s v3 := Finset.mem_coe.mp hp₂
      have hne_p : v3 ≠ p₁.1 := fun h ↦ hloop v3 p₁.2 (h ▸ hp₁')
      have hl1 : p₁.2 ∈ (commTemporalGraph s).labels s(v3, p₁.1) :=
        (mem_commTemporalGraph_labels s).mpr ⟨hne_p, Or.inl hp₁'⟩
      have hl2 : p₂.2 ∈ (commTemporalGraph s).labels s(v3, p₁.1) :=
        (mem_commTemporalGraph_labels s).mpr ⟨hne_p, Or.inl (heq ▸ hp₂')⟩
      have hsimp := hne.isSimpleLabelling hα_pos s(v3, p₁.1)
        ((commTemporalGraph s).adj_of_mem_labels hl1)
      exact Prod.ext heq (Finset.card_le_one.mp hsimp.le p₁.2 hl1 p₂.2 hl2)
    have hdeg3 : ((diminishedFanGraph n).neighborFinset v3).card = 3 := by
      have hset : (diminishedFanGraph n).neighborFinset v3 =
          ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, diminishedFanGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, v3]
        omega
      rw [hset, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp [Fin.ext_iff])]
    have := Finset.card_le_card hsub
    omega
  have hex_u : ∃ u : Fin n, u ≠ v3 ∧ 2 ≤ (s u).card := by
    by_contra hno
    push Not at hno
    have hsum_er : ∑ v ∈ Finset.univ.erase v3, (s v).card ≤ n - 1 := by
      calc ∑ v ∈ Finset.univ.erase v3, (s v).card
          ≤ ∑ _v ∈ Finset.univ.erase v3, 1 := Finset.sum_le_sum fun v hv ↦ by
            have := hno v (Finset.ne_of_mem_erase hv); omega
        _ = n - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v3),
              Finset.card_univ, Fintype.card_fin]; simp
    have hadd := Finset.add_sum_erase Finset.univ (fun v : Fin n ↦ (s v).card) (Finset.mem_univ v3)
    omega
  rcases hex_u with ⟨u, hu3, hu2⟩
  by_cases hu0 : u.1 = 0
  · -- `u = v_0` deviates to `{(v_1, 0)}`, reaching `v_k` in `k ≤ n - 1` steps via the path!
    let v1 : Fin n := ⟨1, by omega⟩
    let a' : Strategy (Fin n) := {(v1, 0)}
    let s' := Function.update s u a'
    have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
    have hlab_u1 : 0 ∈ (commTemporalGraph s').labels s(u, v1) := by
      rw [mem_commTemporalGraph_labels]
      exact ⟨by intro h; have :=
        congrArg Fin.val h; simp [v1] at this; omega, Or.inl (by simp [s', a'])⟩
    have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') u w,
        p.length ≤ w.1 := fun w ↦ by
      by_cases hw0 : w.1 = 0
      · have hweq : w = u := Fin.ext (by omega)
        obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') u
        exact ⟨hweq ▸ p, by cases hweq; rw [hp]; exact Nat.zero_le _⟩
      · obtain ⟨q, hqlen, hqtimes, hqverts⟩ :=
          exists_ascending_path_fan (by omega : 4 ≤ n) (w.1 - 1) v1 w (by simp [v1])
            (by dsimp [v1]; omega)
        have havoid : u ∉ walkVertices v1 q.steps := fun hmem ↦ by
          have := hqverts u hmem; dsimp [v1] at this; omega
        have hval : ∀ x steps, ValidSteps (paperDiminishedFanTemporal n (by omega)) x steps →
            u ∉ walkVertices x steps → ValidSteps (commTemporalGraph s') x steps := by
          intro x steps; induction steps generalizing x with
          | nil => intro _ _; trivial
          | cons hd tl ih =>
            intro ⟨h1, h2⟩ hnot
            rw [walkVertices_cons] at hnot
            simp only [List.mem_cons, not_or] at hnot
            have hnot2 := hnot.2
            rw [walkVertices_eq_cons_map] at hnot2
            simp only [List.mem_cons, not_or] at hnot2
            rw [← hs, mem_commTemporalGraph_labels] at h1
            have h1' : hd.2 ∈ (commTemporalGraph s').labels s(x, hd.1) := by
              rw [mem_commTemporalGraph_labels]
              exact ⟨h1.1, by simpa [s', Function.update_of_ne (Ne.symm hnot.1),
                Function.update_of_ne (Ne.symm hnot2.1)] using h1.2⟩
            exact ⟨h1', ih hd.1 h2 hnot.2⟩
        have hlt_q : ∀ t ∈ walkTimes q.steps, 0 < t := fun t ht ↦ by
          have := hqtimes t ht; dsimp [v1] at this; omega
        let p : TemporalPath (commTemporalGraph s') u w :=
          ⟨⟨(v1, 0) :: q.steps, q.end_eq, ⟨hlab_u1, hval v1 q.steps q.valid havoid⟩,
            List.pairwise_cons.mpr ⟨hlt_q, q.strict_times⟩⟩,
            List.nodup_cons.mpr ⟨havoid, q.nodup_verts⟩⟩
        have hplen : p.length = w.1 := by
          change q.steps.length + 1 = w.1; change q.steps.length = w.1 - 1 at hqlen; omega
        exact ⟨p, le_of_eq hplen⟩
    have hle := hne u a'
    rw [outPlayerECost_eq_ofReal hα_pos.le (hconn u),
      outPlayerECost_eq_ofReal hα_pos.le (fun w ↦ ⟨(hreach' w).choose⟩),
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα_pos.le _ _),
      outPlayerCost_eq, outPlayerCost_eq] at hle
    have hsum_new : ∑ w : Fin n, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ w : Fin n, w.1 = n * (n - 1) := by
        have h1 := Finset.sum_range_id_mul_two n
        rw [← Fin.sum_univ_eq_sum_range] at h1
        linarith
      have h1 : ∑ w : Fin n, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
          ∑ w : Fin n, (w.1 : ℝ) :=
        Finset.sum_le_sum fun w _ ↦ by
          obtain ⟨p, hp⟩ := hreach' w
          exact_mod_cast (temporalDist_le_length p).trans hp
      have h2R : 2 * ∑ w : Fin n, (w.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hc : ((2 * ∑ w : Fin n, w.1 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hc
        push_cast at hc; linarith
      linarith
    have hsum_old : (0 : ℝ) ≤ ∑ w : Fin n, (temporalDist (commTemporalGraph s) u w : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hu2R : (2 : ℝ) ≤ ((s u).card : ℝ) := by exact_mod_cast hu2
    have ha1 : (s' u).card = 1 := by simp [s', a']
    rw [ha1] at hle
    push_cast at hle
    nlinarith
  · -- `u ≠ v_0` and `u ≠ v_3`: `u` deviates to `{(v_0, 0)}`, reaching every `w` in `≤ 3` steps!
    let v0 : Fin n := ⟨0, by omega⟩
    let a' : Strategy (Fin n) := {(v0, 0)}
    let s' := Function.update s u a'
    have hu_ne0 : u ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v0] at this; omega
    have hlab_other : ∀ {x y : Fin n} {t : ℕ}, x ≠ u → y ≠ u →
        t ∈ (paperDiminishedFanTemporal n (by omega)).labels s(x, y) →
        t ∈ (commTemporalGraph s').labels s(x, y) := by
      intro x y t hx hy ht
      rw [← hs, mem_commTemporalGraph_labels] at ht
      rw [mem_commTemporalGraph_labels]
      exact ⟨ht.1, by simpa [s', Function.update_of_ne hx, Function.update_of_ne hy] using ht.2⟩
    have hlab_u0 : 0 ∈ (commTemporalGraph s').labels s(u, v0) := by
      rw [mem_commTemporalGraph_labels]
      exact ⟨hu_ne0, Or.inl (by simp [s', a'])⟩
    have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') u w, p.length ≤ 3 := by
      intro w
      by_cases hwu : w = u
      · subst w
        obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') u
        exact ⟨p, by omega⟩
      by_cases hw0 : w.1 = 0
      · have hweq : w = v0 := Fin.ext hw0
        obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hweq ▸ hlab_u0)
        exact ⟨p, by omega⟩
      by_cases hw1 : w.1 = 1
      · have h0w : 2 * n - 4 ∈ (commTemporalGraph s').labels s(v0, w) :=
          hlab_other hu_ne0.symm hwu
            ((mem_labels_paperDiminishedFan (by omega)).mpr (Or.inl ⟨rfl, hw1, rfl⟩))
        obtain ⟨p, hp⟩ := exists_temporalPath_length_two (Ne.symm hwu) hlab_u0 h0w (by omega)
        exact ⟨p, by omega⟩
      by_cases hw2 : w.1 = 2
      · have h03 : n - 3 ∈ (commTemporalGraph s').labels s(v0, v3) :=
          hlab_other hu_ne0.symm hu3.symm
            ((mem_labels_paperDiminishedFan (by omega)).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [v3]; omega, rfl⟩))))
        have h3w : n - 1 ∈ (commTemporalGraph s').labels s(v3, w) :=
          hlab_other hu3.symm hwu
            ((mem_labels_paperDiminishedFan (by omega)).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp [v3]; omega,
                by omega⟩))))))
        let p : TemporalPath (commTemporalGraph s') u w :=
          ⟨⟨[(v0, 0), (v3, n - 3), (w, n - 1)], rfl, ⟨hlab_u0, h03, h3w, trivial⟩,
            by simp; omega⟩,
            by simp [hu_ne0, hu3, Ne.symm hwu, v0, v3, Fin.ext_iff]; omega⟩
        exact ⟨p, le_rfl⟩
      · have h0w : n - w.1 ∈ (commTemporalGraph s').labels s(v0, w) :=
          hlab_other hu_ne0.symm hwu
            ((mem_labels_paperDiminishedFan (by omega)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega,
              rfl⟩))))
        obtain ⟨p, hp⟩ := exists_temporalPath_length_two (Ne.symm hwu) hlab_u0 h0w (by omega)
        exact ⟨p, by omega⟩
    have hle := hne u a'
    rw [outPlayerECost_eq_ofReal hα_pos.le (hconn u),
      outPlayerECost_eq_ofReal hα_pos.le (fun w ↦ ⟨(hreach' w).choose⟩),
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα_pos.le _ _),
      outPlayerCost_eq, outPlayerCost_eq] at hle
    have hsum_new : ∑ w : Fin n, (temporalDist (commTemporalGraph s') u w : ℝ) ≤ 3 * (n : ℝ) := by
      calc ∑ w : Fin n, (temporalDist (commTemporalGraph s') u w : ℝ)
          ≤ ∑ _w : Fin n, (3 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            obtain ⟨p, hp⟩ := hreach' w
            exact_mod_cast (temporalDist_le_length p).trans hp
        _ = 3 * (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
    have hsum_old : (0 : ℝ) ≤ ∑ w : Fin n, (temporalDist (commTemporalGraph s) u w : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hu2R : (2 : ℝ) ≤ ((s u).card : ℝ) := by exact_mod_cast hu2
    have ha1 : (s' u).card = 1 := by simp [s', a']
    have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [ha1] at hle
    push_cast at hle
    nlinarith

/-- **Quantitative Ratio Obstruction for `Lemma lemma:diminishedfan_shortest`**
(`main.tex:664, 369`): for EVERY `n ≥ 4`, EVERY `α ≥ n^2 / 4`, and ANY simple-labelled temporally
`G` on `dF_{n-1}`, `graphCost α G / optSocialCost α (Fin n) < 3` (so `dF_{n-1}` at `α ≥ n^2 / 4`
can never yield the `n / 13` lower bound of `Theorem theorem:shortest` for any `n ≥ 39`). -/
theorem diminishedFan_cost_ratio_lt_three {n : ℕ} (hn : 4 ≤ n) {α : ℝ}
    (hα : (n : ℝ) ^ 2 / 4 ≤ α) {G : TemporalGraph (Fin n)}
    (hgraph : G.graph = diminishedFanGraph n) (hsimp : G.IsSimpleLabelling)
    (hconn : G.TemporallyConnected) :
    graphCost α G / optSocialCost α (Fin n) < 3 := by
  classical
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα2 : 2 ≤ α := by nlinarith
  have hopt := optSocialCost_of_two_le hα2 hn
  have hopt_pos : 0 < optSocialCost α (Fin n) := by rw [hopt]; nlinarith
  rw [div_lt_iff₀ hopt_pos, graphCost_eq]
  have htot : G.totalLabels = 2 * n - 4 := by
    rw [G.totalLabels_eq_card_edgeFinset_of_simple hsimp]
    have hc : G.graph.edgeFinset.card = (diminishedFanGraph n).edgeFinset.card := by
      congr 1; ext e; simp [hgraph]
    rw [hc, card_edgeFinset_diminishedFanGraph hn]
  have htotR : (G.totalLabels : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [htot, Nat.cast_sub (by omega : 4 ≤ 2 * n)]; push_cast; rfl
  -- Every pairwise distance is at most `n - 1` (simple path length `< n`), and `d(u, u) = 0`.
  have hdist_le : ∑ u : Fin n, ∑ v : Fin n, (temporalDist G u v : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
    have hrow : ∀ u : Fin n, ∑ v : Fin n, (temporalDist G u v : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by
      intro u
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (temporalDist G u v : ℝ)) (Finset.mem_univ u),
        temporalDist_self, Nat.cast_zero, zero_add]
      calc ∑ v ∈ Finset.univ.erase u, (temporalDist G u v : ℝ)
          ≤ ∑ _v ∈ Finset.univ.erase u, ((n : ℝ) - 1) := Finset.sum_le_sum fun v _ ↦ by
            obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn u v)
            have hlt := p.length_lt_card
            rw [Fintype.card_fin] at hlt
            have hle : temporalDist G u v ≤ n - 1 := by omega
            have hcast : (temporalDist G u v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
            rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
            simpa using hcast
        _ = ((n : ℝ) - 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
            push_cast; ring
    calc ∑ u : Fin n, ∑ v : Fin n, (temporalDist G u v : ℝ)
        ≤ ∑ _u : Fin n, ((n : ℝ) - 1) ^ 2 := Finset.sum_le_sum fun u _ ↦ hrow u
      _ = (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htotR, hopt]
  have hgap : 0 < 6 * (n : ℝ) ^ 2 - 25 * (n : ℝ) + 24 := by nlinarith
  nlinarith

end DiminishedFanRefutation

/-! ### Theorem `theorem:shortest` (`main.tex:357-365`) -/

section TheoremShortest

/-- **Theorem `theorem:shortest`, bullet 1 (`main.tex:361`)**: for `0 < α < 1` and `n ≥ 2`,
`1 = PoS(α, n) = PoA(α, n)` under both out-reachability (`c⁺`) and in-reachability (`c⁻`). -/
theorem theorem_shortest_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) :
    (1 = priceOfStabilityOut α (Fin n) ∧ priceOfStabilityOut α (Fin n) =
      priceOfAnarchyOut α (Fin n)) ∧
    (1 = priceOfStabilityIn α (Fin n) ∧ priceOfStabilityIn α (Fin n) =
      priceOfAnarchyIn α (Fin n)) := by
  have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := poS_eq_one_and_poA_eq_one_of_lt_one hα hα1 hn
  exact ⟨⟨h1.symm, h1.trans h2.symm⟩, ⟨h3.symm, h3.trans h4.symm⟩⟩

/-- **Theorem `theorem:shortest`, bullet 2 (`main.tex:362`)**: for `1 ≤ α < 2` and `n ≥ 4`,
`1 ≤ PoS(α, n) ≤ PoA(α, n) < 4 / 3` (strict inequality, never attained at finite `n`), and
`PoA(1, n) → 4 / 3` as `n → ∞`, under both `c⁺` and `c⁻`. -/
theorem theorem_shortest_one_le_lt_two {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) {n : ℕ} (hn : 4 ≤ n) :
    (1 ≤ priceOfStabilityOut α (Fin n) ∧
      priceOfStabilityOut α (Fin n) ≤ priceOfAnarchyOut α (Fin n) ∧
      priceOfAnarchyOut α (Fin n) < 4 / 3) ∧
    (1 ≤ priceOfStabilityIn α (Fin n) ∧
      priceOfStabilityIn α (Fin n) ≤ priceOfAnarchyIn α (Fin n) ∧
      priceOfAnarchyIn α (Fin n) < 4 / 3) ∧
    (Tendsto (fun m : ℕ ↦ priceOfAnarchyOut 1 (Fin m)) atTop (𝓝 (4 / 3 : ℝ)) ∧
      Tendsto (fun m : ℕ ↦ priceOfAnarchyIn 1 (Fin m)) atTop (𝓝 (4 / 3 : ℝ))) := by
  have hout := one_le_poS_le_poA_out_fin (by linarith) (by omega : 2 ≤ n)
  have hin := one_le_poS_le_poA_in (by linarith) (by simpa using (by omega : 2 ≤ n))
    ⟨paperK2mProfile n hn, isInNash_paperK2m_of_one_le_le_two hα1 hα2.le hn⟩
  have hlt := poA_lt_four_thirds_of_one_le_lt_two hα1 hα2 hn
  exact ⟨⟨hout.1, hout.2, hlt.1⟩, ⟨hin.1, hin.2, hlt.2⟩, tendsto_poA_one_four_thirds⟩

/-- **Theorem `theorem:shortest`, bullet 3b (`main.tex:363`, out-reachability `c⁺`)**:
for EVERY `α ≥ 2`, there exists `n ≥ 4` such that `PoA⁺(α, n) ≥ n / 13` (proved unconditionally
under standard Lean axioms via `allZeroCompleteProfile (max 4 ⌈α⌉)`). -/
theorem theorem_shortest_poA_ge_div_thirteen {α : ℝ} (hα : 2 ≤ α) :
    ∃ n : ℕ, 4 ≤ n ∧ (n : ℝ) / 13 ≤ priceOfAnarchyOut α (Fin n) := by
  let n : ℕ := max 4 (Nat.ceil α)
  have hn4 : 4 ≤ n := le_max_left 4 _
  refine ⟨n, hn4, ?_⟩
  have hne := isOutNash_allZeroComplete (by linarith : 0 ≤ α) n
  have hopt := optSocialCost_of_two_le hα hn4
  have hopt_pos : 0 < optSocialCost α (Fin n) :=
    optSocialCost_pos (by linarith) (by simpa using (by omega : 2 ≤ n))
  have hsc := socialCost_allZeroComplete α n
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsc
  have hle_worst : ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) ≤
      worstOutNashECost α (Fin n) := by
    rw [← hsc, ← socialECost_eq_ofReal (by linarith) (temporallyConnected_allZeroComplete n)]
    exact le_worstOutNashECost hne
  have hworst_fin := worstOutNashECost_ne_top (α := α) (V := Fin n) (by linarith)
  have hreal := ENNReal.toReal_mono hworst_fin hle_worst
  have hnonneg : 0 ≤ (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) := by
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [ENNReal.toReal_ofReal hnonneg] at hreal
  rw [priceOfAnarchyOut_eq, div_le_div_iff₀ (by norm_num) hopt_pos]
  have hstep : (n : ℝ) * optSocialCost α (Fin n) ≤
      13 * ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) := by
    rw [hopt]
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    by_cases hα4 : α ≤ 4
    · have hn_eq : n = 4 := max_eq_left (Nat.ceil_le.mpr hα4)
      have hn4R : (n : ℝ) = 4 := by exact_mod_cast hn_eq
      rw [hn4R]
      linarith
    · have hgt4 : 4 < α := not_le.mp hα4
      have hceil_ge : 4 ≤ Nat.ceil α := by
        have h4 : (4 : ℝ) ≤ (Nat.ceil α : ℝ) := le_trans (le_of_lt hgt4) (Nat.le_ceil α)
        exact_mod_cast h4
      have hn_eq : n = Nat.ceil α := max_eq_right hceil_ge
      have hα_le_n : α ≤ (n : ℝ) := by rw [hn_eq]; exact Nat.le_ceil α
      have hn_lt_α1 : (n : ℝ) < α + 1 := by
        rw [hn_eq]; exact Nat.ceil_lt_add_one (by linarith)
      nlinarith
  linarith

/-- Linear `PoA⁺` lower bound in the large-`α` regime: for every `n ≥ 4` and `α ≥ n^2`,
`n / 4 ≤ PoA⁺(α, n)` (witnessed by `allZeroCompleteProfile n`). -/
theorem theorem_shortest_poA_ge_quarter {n : ℕ} (hn : 4 ≤ n) {α : ℝ} (hα : (n : ℝ) ^ 2 ≤ α) :
    (n : ℝ) / 4 ≤ priceOfAnarchyOut α (Fin n) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα2 : 2 ≤ α := by nlinarith
  have hne := isOutNash_allZeroComplete (by linarith : 0 ≤ α) n
  have hopt := optSocialCost_of_two_le hα2 hn
  have hopt_pos : 0 < optSocialCost α (Fin n) :=
    optSocialCost_pos (by linarith) (by simpa using (by omega : 2 ≤ n))
  have hsc := socialCost_allZeroComplete α n
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsc
  have hle_worst : ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) ≤
      worstOutNashECost α (Fin n) := by
    rw [← hsc, ← socialECost_eq_ofReal (by linarith) (temporallyConnected_allZeroComplete n)]
    exact le_worstOutNashECost hne
  have hworst_fin := worstOutNashECost_ne_top (α := α) (V := Fin n) (by linarith)
  have hreal := ENNReal.toReal_mono hworst_fin hle_worst
  have hnonneg : 0 ≤ (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [ENNReal.toReal_ofReal hnonneg] at hreal
  rw [priceOfAnarchyOut_eq, div_le_div_iff₀ (by norm_num) hopt_pos, hopt]
  have hdiff : 4 * ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) -
      (n : ℝ) * (2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4)) =
      (n : ℝ) * (2 * (α - (n : ℝ) ^ 2) + 10 * (n : ℝ) - 12) := by ring
  have hdiff_nonneg : 0 ≤ (n : ℝ) * (2 * (α - (n : ℝ) ^ 2) + 10 * (n : ℝ) - 12) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

end TheoremShortest

/-! ### Public Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete strategy profile realizing `hypercubeTemporal d`: each vertex `u` buys the edge to
`Function.update u i true` at time `i.1 + 1` whenever `u i = false`. -/
def hypercubeProfile (d : ℕ) : Profile (Fin d → Bool) := fun u ↦
  (Finset.univ.filter (fun i : Fin d ↦ u i = false)).image
    (fun i ↦ (Function.update u i true, i.1 + 1))

/-- `commTemporalGraph (hypercubeProfile d) = hypercubeTemporal d` for every `d : ℕ`. -/
theorem commTemporalGraph_hypercubeProfile (d : ℕ) :
    commTemporalGraph (hypercubeProfile d) = hypercubeTemporal d := by
  have hlab : ∀ (x y : Fin d → Bool) (t : ℕ),
      t ∈ (commTemporalGraph (hypercubeProfile d)).labels s(x, y) ↔
        t ∈ (hypercubeTemporal d).labels s(x, y) := fun x y t ↦ by
    rw [mem_commTemporalGraph_labels, mem_labels_hypercubeTemporal]
    constructor
    · rintro ⟨_, hmem | hmem⟩
      · simp only [hypercubeProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with ⟨i, hxi, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨i, by simp [hxi], rfl⟩
      · simp only [hypercubeProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with ⟨i, hyi, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨i, ?_, rfl⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [hyi]
        · simp [hji]
    · rintro ⟨i, rfl, rfl⟩
      have hne : x ≠ Function.update x i (!x i) := by
        intro h; have := congrFun h i; simp at this
      refine ⟨hne, ?_⟩
      cases hxi : x i
      · left
        simp only [hypercubeProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hxi, by simp⟩
      · right
        simp only [hypercubeProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, by simp, Prod.ext ?_ rfl⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji]
  apply TemporalGraph.ext
  · ext x y
    rw [(commTemporalGraph (hypercubeProfile d)).adj_iff_labels_nonempty,
      (hypercubeTemporal d).adj_iff_labels_nonempty]
    simp only [Finset.Nonempty, hlab]
  · funext e
    induction e using Sym2.ind with
    | _ x y => ext t; exact hlab x y t

/-- Joint non-vacuity witness for `paperK2mProfile 5`: simultaneously temporally connected,
socially optimal, out-Nash, and in-Nash at `α = 2`. -/
theorem witness_k2m_nash_at_two :
    let s := paperK2mProfile 5 (by decide)
    (commTemporalGraph s).TemporallyConnected ∧
    IsOutNash 2 s ∧ IsInNash 2 s ∧ IsSocialOptimum 2 s := by
  refine ⟨temporallyConnected_paperK2m (by decide),
    isOutNash_paperK2m_of_one_le_le_two (by norm_num) le_rfl (by decide),
    isInNash_paperK2m_of_one_le_le_two (by norm_num) le_rfl (by decide), ?_⟩
  intro s'
  have hopt := optSocialCost_of_two_le (α := 2) le_rfl (n := 5) (by decide)
  have hcost := socialCost_paperK2m 2 (n := 5) (by decide)
  have hle := optSocialECost_le 2 s'
  have heq : socialECost 2 (paperK2mProfile 5 (by decide)) = optSocialECost 2 (Fin 5) := by
    apply le_antisymm
    · rw [socialECost_eq_ofReal (by norm_num) (temporallyConnected_paperK2m (by decide)), hcost]
      rw [← hopt, optSocialCost_eq_toReal,
        ENNReal.ofReal_toReal (optSocialECost_ne_top (V := Fin 5) 2)]
    · exact optSocialECost_le 2 _
  exact heq.le.trans hle

/-- Joint non-vacuity witness for `hypercubeTemporal 3` (`Q_3`, matching `main.tex:703`:
communication cost `96`, construction cost `12 * 3 = 36`, total social cost `132`) and for the
hypercube refutation hypotheses on `Q_5`. -/
theorem witness_hypercube_three_and_five :
    graphCost 3 (hypercubeTemporal 3) = 132 ∧
    commTemporalGraph (hypercubeProfile 5) = hypercubeTemporal 5 ∧
    ¬ IsOutNash 5 (hypercubeProfile 5) ∧
    ¬ IsInNash 5 (hypercubeProfile 5) := by
  refine ⟨by rw [hypercube_graphCost]; norm_num, commTemporalGraph_hypercubeProfile 5, ?_, ?_⟩
  · exact not_isOutNash_hypercube_at_dim (d := 5) (by decide) (commTemporalGraph_hypercubeProfile 5)
  · exact not_isInNash_hypercube_at_dim (d := 5) (by decide) (commTemporalGraph_hypercubeProfile 5)

/-- Joint non-vacuity witness for the `K_{2, n-2}` and diminished-fan refutations:
all hypotheses of `not_isOutNash_of_k2m_diam_le_two`, `not_isInNash_of_k2m_diam_le_two`,
`not_isOutNash_of_socialOptimum_seven`, `not_isInNash_of_socialOptimum_five`, and
`not_isOutNash_of_paperDiminishedFanTemporal` are jointly satisfiable on concrete non-degenerate
profiles. -/
theorem witness_case2_refutations :
    (IsK2mGraph (commTemporalGraph (paperK2mProfile 7 (by decide))).graph 0 1 ∧
      (∀ u v, temporalDist (commTemporalGraph (paperK2mProfile 7 (by decide))) u v ≤ 2) ∧
      IsSocialOptimum 5 (paperK2mProfile 7 (by decide)) ∧
      ¬ IsOutNash 5 (paperK2mProfile 7 (by decide))) ∧
    (IsK2mGraph (commTemporalGraph (paperK2mProfile 5 (by decide))).graph 0 1 ∧
      (∀ u v, temporalDist (commTemporalGraph (paperK2mProfile 5 (by decide))) u v ≤ 2) ∧
      IsSocialOptimum 3 (paperK2mProfile 5 (by decide)) ∧
      ¬ IsInNash 3 (paperK2mProfile 5 (by decide))) ∧
    (commTemporalGraph (paperDiminishedFanProfile 7 (by decide)) =
      paperDiminishedFanTemporal 7 (by decide) ∧
      ¬ IsOutNash 22 (paperDiminishedFanProfile 7 (by decide))) := by
  have hk2m : ∀ {n : ℕ} (hn : 4 ≤ n),
      IsK2mGraph (commTemporalGraph (paperK2mProfile n hn)).graph
        ⟨0, by omega⟩ ⟨1, by omega⟩ := fun hn ↦ by
    refine ⟨by simp [Fin.ext_iff], fun u v ↦ ?_⟩
    rw [commGraph_paperK2m hn, completeBipartiteK2m_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hopt_k2m : ∀ {α : ℝ} (hα : 2 ≤ α) {n : ℕ} (hn : 4 ≤ n),
      IsSocialOptimum α (paperK2mProfile n hn) := fun {α} hα {n} hn s' ↦ by
    have heq : socialECost α (paperK2mProfile n hn) = optSocialECost α (Fin n) := by
      apply le_antisymm
      · rw [socialECost_eq_ofReal (by linarith) (temporallyConnected_paperK2m hn),
          socialCost_paperK2m α hn, ← optSocialCost_of_two_le hα hn, optSocialCost_eq_toReal,
          ENNReal.ofReal_toReal (optSocialECost_ne_top (V := Fin n) α)]
      · exact optSocialECost_le α _
    exact heq.le.trans (optSocialECost_le α s')
  refine ⟨⟨hk2m (by decide), temporalDist_le_two_paperK2m (by decide),
      hopt_k2m (by norm_num) (by decide),
      not_isOutNash_paperK2m_of_two_lt (by norm_num) (by decide)⟩,
    ⟨hk2m (by decide), temporalDist_le_two_paperK2m (by decide),
      hopt_k2m (by norm_num) (by decide),
      not_isInNash_paperK2m_of_two_lt (by norm_num) (by decide)⟩,
    ⟨rfl, not_isOutNash_paperDiminishedFan (by norm_num) (by decide)⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_15176
