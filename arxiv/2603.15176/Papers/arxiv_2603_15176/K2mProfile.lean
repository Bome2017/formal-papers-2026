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

public import Papers.arxiv_2603_15176.Equilibria
public import Papers.arxiv_2603_15176.GossipBound

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Bipartite `K_{2, n-2}` Profile and Exact Social Optima (`Lemma lemma:basic`, items 1–2)

This module constructs `completeBipartiteK2m n` (`K_{2, n-2}`) and the paper's explicit strategy
profile `paperK2mProfile n hn` (`main.tex:564-567, 585-591`), and proves the exact social-optimum
formulas of `Lemma lemma:basic` (`main.tex:381-382`) together with the `n = 3` boundary case.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Complete Bipartite Graph `K_{2, n-2}` and the Paper's Explicit Profile -/

section K2mConstruction

/-- `temporalDist G u v ≤ p.length` for any temporal path `p`. -/
lemma temporalDist_le_length {V : Type*} {G : TemporalGraph V} {u v : V}
    (p : TemporalPath G u v) : temporalDist G u v ≤ p.length := by
  have h := temporalEDist_le_length p
  rw [← coe_temporalDist_of_nonempty ⟨p⟩] at h
  exact Nat.cast_le.mp h

/-- If a temporal path exists from `u` to `v`, there is one achieving `temporalDist G u v`. -/
lemma exists_temporalPath_length_eq_temporalDist {V : Type*} {G : TemporalGraph V} {u v : V}
    (h : Nonempty (TemporalPath G u v)) :
    ∃ p : TemporalPath G u v, p.length = temporalDist G u v := by
  obtain ⟨p, hp⟩ := exists_temporalPath_length_eq h
  rw [← coe_temporalDist_of_nonempty h] at hp
  exact ⟨p, Nat.cast_injective hp⟩

/-- Every vertex has a temporal path of length `0` to itself. -/
lemma exists_temporalPath_length_zero {V : Type*} (G : TemporalGraph V) (u : V) :
    ∃ p : TemporalPath G u u, p.length = 0 :=
  ⟨⟨⟨[], rfl, trivial, List.Pairwise.nil⟩, List.nodup_singleton u⟩, rfl⟩

/-- Any edge-time label yields a temporal path of length `1`. -/
lemma exists_temporalPath_length_one {V : Type*} {G : TemporalGraph V} {u v : V} {t : ℕ}
    (ht : t ∈ G.labels s(u, v)) :
    ∃ p : TemporalPath G u v, p.length = 1 :=
  ⟨⟨⟨[(v, t)], rfl, ⟨ht, trivial⟩, List.pairwise_singleton _ _⟩,
    by simp [G.ne_of_mem_labels ht]⟩, rfl⟩

/-- Two strictly increasing consecutive edge-time labels between distinct endpoints yield a
temporal path of length `2`. -/
lemma exists_temporalPath_length_two {V : Type*} {G : TemporalGraph V} {u w v : V} {t₁ t₂ : ℕ}
    (huv : u ≠ v) (h1 : t₁ ∈ G.labels s(u, w)) (h2 : t₂ ∈ G.labels s(w, v)) (hlt : t₁ < t₂) :
    ∃ p : TemporalPath G u v, p.length = 2 :=
  ⟨⟨⟨[(w, t₁), (v, t₂)], rfl, ⟨h1, h2, trivial⟩, by simp [hlt]⟩,
    by simp [huv, G.ne_of_mem_labels h1, G.ne_of_mem_labels h2]⟩, rfl⟩

/-- The complete bipartite graph `K_{2, n-2}` on `Fin n` with degree-`(n-2)` hubs `0, 1` and
side vertices `2, …, n-1` (`main.tex:373`). -/
def completeBipartiteK2m (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization of `completeBipartiteK2m`. -/
lemma completeBipartiteK2m_adj {n : ℕ} {u v : Fin n} :
    (completeBipartiteK2m n).Adj u v ↔ (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2) :=
  Iff.rfl

/-- Decidable adjacency for `completeBipartiteK2m`. -/
instance instDecidableRelCompleteBipartiteK2m (n : ℕ) :
    DecidableRel (completeBipartiteK2m n).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2)))

/-- `completeBipartiteK2m n` has `2 * n - 4` edges for `n ≥ 2`. -/
lemma card_edgeFinset_completeBipartiteK2m {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteK2m n).edgeFinset.card = 2 * n - 4 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (completeBipartiteK2m n)
  have hdeg : ∀ v : Fin n, (completeBipartiteK2m n).degree v =
      if v.1 < 2 then n - 2 else 2 := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    by_cases hv : v.1 < 2
    · simp only [hv, ↓reduceIte]
      have hset : (Set.toFinset ((completeBipartiteK2m n).neighborSet v)) =
          Finset.univ.filter (fun w : Fin n ↦ 2 ≤ w.1) := by
        ext w
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, completeBipartiteK2m_adj,
          Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hset]
      have hcomp : Finset.univ.filter (fun w : Fin n ↦ 2 ≤ w.1) =
          Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hcomp]
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)))
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at h1
      omega
    · simp only [hv, ↓reduceIte]
      have hset : (Set.toFinset ((completeBipartiteK2m n).neighborSet v)) =
          ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        ext w
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, completeBipartiteK2m_adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact Finset.card_pair hne
  have hsum : ∑ v : Fin n, (completeBipartiteK2m n).degree v = 4 * n - 8 := by
    rw [Finset.sum_congr rfl (fun v _ ↦ hdeg v)]
    have hsplit := Finset.sum_ite (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n ↦ v.1 < 2) (f := fun _ ↦ n - 2) (g := fun _ ↦ 2)
    rw [hsplit]
    have hlt2 : (Finset.univ.filter (fun v : Fin n ↦ v.1 < 2)) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    have hge2 : (Finset.univ.filter (fun v : Fin n ↦ ¬ v.1 < 2)).card = n - 2 := by
      have hcomp : Finset.univ.filter (fun v : Fin n ↦ ¬ v.1 < 2) =
          Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hcomp]
      have htot := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)))
      rw [Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [Finset.sum_const, Finset.sum_const, hlt2, Finset.card_pair (by simp [Fin.ext_iff]), hge2]
    simp only [smul_eq_mul]
    omega
  omega

/-- The paper's explicit strategy profile on `K_{2, n-2}` (`main.tex:564-567, 585-591`) for `n ≥ 4`:
- `0` (`a`) buys `(n - 1, n - 2)` (`ac` at time `n - 2`),
- `1` (`b`) buys `(2, n - 2)` (`bd` at time `n - 2`),
- `2` (`d`) buys `(0, 1)` (`ad` at time `1`),
- `n - 1` (`c`) buys `(1, 1)` (`bc` at time `1`),
- each `i` with `2 < i < n - 1` buys `{(0, i - 1), (1, n - i)}`. -/
def paperK2mProfile (n : ℕ) (hn : 4 ≤ n) : Profile (Fin n) := fun v ↦
  if v.1 = 0 then {(⟨n - 1, by omega⟩, n - 2)}
  else if v.1 = 1 then {(⟨2, by omega⟩, n - 2)}
  else if v.1 = 2 then {(⟨0, by omega⟩, 1)}
  else if v.1 = n - 1 then {(⟨1, by omega⟩, 1)}
  else {(⟨0, by omega⟩, v.1 - 1), (⟨1, by omega⟩, n - v.1)}

/-- Exact strategy cardinality in `paperK2mProfile n hn`. -/
lemma card_paperK2mProfile {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (paperK2mProfile n hn v).card =
      if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1 then 1 else 2 := by
  unfold paperK2mProfile
  split_ifs with h0 h1 h2 hlast
  · exact Finset.card_singleton _
  · omega
  · exact Finset.card_singleton _
  · omega
  · exact Finset.card_singleton _
  · omega
  · exact Finset.card_singleton _
  · omega
  · omega
  · have hne : ((⟨0, by omega⟩ : Fin n), v.1 - 1) ≠ (⟨1, by omega⟩, n - v.1) := by
      intro h; have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; simp at this
    exact Finset.card_pair hne

/-- Exact time-label membership for `commTemporalGraph (paperK2mProfile n hn)`. -/
lemma mem_labels_paperK2m {n : ℕ} (hn : 4 ≤ n) {u v : Fin n} {t : ℕ} :
    t ∈ (commTemporalGraph (paperK2mProfile n hn)).labels s(u, v) ↔
      (u.1 = 0 ∧ 2 ≤ v.1 ∧ t = v.1 - 1) ∨
      (v.1 = 0 ∧ 2 ≤ u.1 ∧ t = u.1 - 1) ∨
      (u.1 = 1 ∧ 2 ≤ v.1 ∧ t = n - v.1) ∨
      (v.1 = 1 ∧ 2 ≤ u.1 ∧ t = n - u.1) := by
  rw [mem_commTemporalGraph_labels]
  unfold paperK2mProfile
  constructor
  · rintro ⟨hne, hmem | hmem⟩
    · split_ifs at hmem with h0 h1 h2 hlast
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inl ⟨h0, by dsimp only; omega, by dsimp only; omega⟩
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨h1, le_rfl, rfl⟩))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, rfl⟩))
    · split_ifs at hmem with h0 h1 h2 hlast
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨h0, by dsimp only; omega, by dsimp only; omega⟩)
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨h1, le_rfl, rfl⟩))
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, by omega, by omega⟩
      · rw [Finset.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, by omega, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩))
  · rintro (⟨hu0, hv2, rfl⟩ | ⟨hv0, hu2, rfl⟩ | ⟨hu1, hv2, rfl⟩ | ⟨hv1, hu2, rfl⟩)
    · refine ⟨by intro h; subst h; omega, ?_⟩
      by_cases hvl : v.1 = n - 1
      · left; simp only [hu0, ↓reduceIte, Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · right; split_ifs <;> try omega
        · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hu0) (by omega)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Prod.ext (Fin.ext hu0) rfl)
    · refine ⟨by intro h; subst h; omega, ?_⟩
      by_cases hul : u.1 = n - 1
      · right; simp only [hv0, ↓reduceIte, Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · left; split_ifs <;> try omega
        · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hv0) (by omega)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Prod.ext (Fin.ext hv0) rfl)
    · refine ⟨by intro h; subst h; omega, ?_⟩
      by_cases hv2' : v.1 = 2
      · left; split_ifs <;> try omega
        rw [Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · right; split_ifs <;> try omega
        · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hu1) (by omega)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Prod.ext (Fin.ext hu1) rfl)
    · refine ⟨by intro h; subst h; omega, ?_⟩
      by_cases hu2' : u.1 = 2
      · right; split_ifs <;> try omega
        rw [Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (by omega)
      · left; split_ifs <;> try omega
        · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext hv1) (by omega)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Prod.ext (Fin.ext hv1) rfl)

/-- The underlying graph of `paperK2mProfile n hn` is `completeBipartiteK2m n`. -/
lemma commGraph_paperK2m {n : ℕ} (hn : 4 ≤ n) :
    (commTemporalGraph (paperK2mProfile n hn)).graph = completeBipartiteK2m n := by
  ext u v
  rw [(commTemporalGraph _).adj_iff_labels_nonempty, completeBipartiteK2m_adj]
  constructor
  · rintro ⟨_, t, ht⟩
    rw [mem_labels_paperK2m hn] at ht
    omega
  · intro h
    refine ⟨by intro heq; subst heq; omega, ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · by_cases hu0 : u.1 = 0
      · exact ⟨v.1 - 1, (mem_labels_paperK2m hn).mpr (Or.inl ⟨hu0, hv, rfl⟩)⟩
      · exact ⟨n - v.1, (mem_labels_paperK2m hn).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, hv, rfl⟩)))⟩
    · by_cases hv0 : v.1 = 0
      · exact ⟨u.1 - 1, (mem_labels_paperK2m hn).mpr (Or.inr (Or.inl ⟨hv0, hu, rfl⟩))⟩
      · exact ⟨n - u.1, (mem_labels_paperK2m hn).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, hu, rfl⟩)))⟩

/-- `paperK2mProfile n hn` has no self-loops. -/
lemma noSelfLoops_paperK2m {n : ℕ} (hn : 4 ≤ n) : (paperK2mProfile n hn).NoSelfLoops := by
  intro v t ht
  unfold paperK2mProfile at ht
  split_ifs at ht with h0 h1 h2 hlast
  · rw [Finset.mem_singleton] at ht; have :=
    congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; simp at this; omega
  · rw [Finset.mem_singleton] at ht; have :=
    congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; simp at this; omega
  · rw [Finset.mem_singleton] at ht; have :=
    congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; simp at this; omega
  · rw [Finset.mem_singleton] at ht; have :=
    congrArg (fun p : Fin n × ℕ ↦ p.1.1) ht; simp at this; omega
  · rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h <;> (have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) h; simp at this; omega)

/-- `paperK2mProfile n hn` has no double-bought edge-time labels. -/
lemma noDoubleBought_paperK2m {n : ℕ} (hn : 4 ≤ n) : (paperK2mProfile n hn).NoDoubleBought := by
  intro u v t huv hvu
  unfold paperK2mProfile at huv hvu
  split_ifs at huv with h0 h1 h2 hlast
  · rw [Finset.mem_singleton] at huv; rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega,
      ↓reduceIte, Finset.mem_singleton] at hvu
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega
  · rw [Finset.mem_singleton] at huv; rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
      Finset.mem_singleton] at hvu
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega
  · rw [Finset.mem_singleton] at huv; rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    simp only [↓reduceIte, Finset.mem_singleton] at hvu
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega
  · rw [Finset.mem_singleton] at huv; rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Finset.mem_singleton] at hvu
    have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega
  · rw [Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · simp only [↓reduceIte, Finset.mem_singleton] at hvu
      have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Finset.mem_singleton] at hvu
      have := congrArg (fun p : Fin n × ℕ ↦ p.1.1) hvu; simp at this; omega

/-- `paperK2mProfile n hn` has simple labelling (`|λ(e)| = 1`). -/
lemma isSimpleLabelling_paperK2m {n : ℕ} (hn : 4 ≤ n) :
    (commTemporalGraph (paperK2mProfile n hn)).IsSimpleLabelling := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (completeBipartiteK2m n).Adj u v := by
      rwa [← commGraph_paperK2m hn]
    rw [completeBipartiteK2m_adj] at hadj
    rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · by_cases hu0 : u.1 = 0
      · have hset : (commTemporalGraph (paperK2mProfile n hn)).labels s(u, v) = {v.1 - 1} := by
          ext t; simp only [mem_labels_paperK2m hn, Finset.mem_singleton]; omega
        rw [hset, Finset.card_singleton]
      · have hset : (commTemporalGraph (paperK2mProfile n hn)).labels s(u, v) = {n - v.1} := by
          ext t; simp only [mem_labels_paperK2m hn, Finset.mem_singleton]; omega
        rw [hset, Finset.card_singleton]
    · by_cases hv0 : v.1 = 0
      · have hset : (commTemporalGraph (paperK2mProfile n hn)).labels s(u, v) = {u.1 - 1} := by
          ext t; simp only [mem_labels_paperK2m hn, Finset.mem_singleton]; omega
        rw [hset, Finset.card_singleton]
      · have hset : (commTemporalGraph (paperK2mProfile n hn)).labels s(u, v) = {n - u.1} := by
          ext t; simp only [mem_labels_paperK2m hn, Finset.mem_singleton]; omega
        rw [hset, Finset.card_singleton]

/-- Every pair of vertices in `paperK2mProfile n hn` is connected by a temporal path of length
`≤ 2` (`main.tex:564-567`). -/
lemma exists_temporalPath_le_two_paperK2m {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    ∃ p : TemporalPath (commTemporalGraph (paperK2mProfile n hn)) u v, p.length ≤ 2 := by
  let G := commTemporalGraph (paperK2mProfile n hn)
  have h2hop : ∀ {w : Fin n} {t₁ t₂ : ℕ}, u ≠ v → u ≠ w → w ≠ v →
      t₁ ∈ G.labels s(u, w) → t₂ ∈ G.labels s(w, v) → t₁ < t₂ →
      ∃ p : TemporalPath G u v, p.length ≤ 2 := by
    intro w t₁ t₂ huv huw hwv h1 h2 hlt
    refine ⟨⟨⟨[(w, t₁), (v, t₂)], rfl, ⟨h1, h2, trivial⟩, ?_⟩, ?_⟩, le_rfl⟩
    · simp [hlt]
    · simp [huv, huw, hwv]
  by_cases huv : u = v
  · subst huv
    obtain ⟨p, hp⟩ := exists_temporalPath_length_zero G u
    exact ⟨p, by omega⟩
  by_cases hadj : G.graph.Adj u v
  · obtain ⟨t, ht⟩ := (G.adj_iff_labels_nonempty.mp hadj).2
    obtain ⟨p, hp⟩ := exists_temporalPath_length_one ht
    exact ⟨p, by omega⟩
  rw [commGraph_paperK2m hn, completeBipartiteK2m_adj] at hadj
  have hcase : (u.1 < 2 ∧ v.1 < 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1) := by omega
  rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · by_cases hu0 : u.1 = 0
    · have hv1 : v.1 = 1 := by
        have : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
        omega
      refine h2hop (w := ⟨2, by omega⟩) (t₁ := 1) (t₂ := n - 2) huv
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        ((mem_labels_paperK2m hn).mpr (Or.inl ⟨hu0, le_rfl, rfl⟩))
        ((mem_labels_paperK2m hn).mpr (Or.inr (Or.inr (Or.inr ⟨hv1, le_rfl, rfl⟩))))
        (by omega)
    · have hu1 : u.1 = 1 := by omega
      have hv0 : v.1 = 0 := by
        have : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
        omega
      refine h2hop (w := ⟨n - 1, by omega⟩) (t₁ := 1) (t₂ := n - 2) huv
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        ((mem_labels_paperK2m hn).mpr
          (Or.inr (Or.inr (Or.inl ⟨hu1, by dsimp only; omega, by dsimp only; omega⟩))))
        ((mem_labels_paperK2m hn).mpr
          (Or.inr (Or.inl ⟨hv0, by dsimp only; omega, by dsimp only; omega⟩)))
        (by omega)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · refine h2hop (w := ⟨0, by omega⟩) huv
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        ((mem_labels_paperK2m hn).mpr (Or.inr (Or.inl ⟨rfl, hu, rfl⟩)))
        ((mem_labels_paperK2m hn).mpr (Or.inl ⟨rfl, hv, rfl⟩))
        (by omega)
    · refine h2hop (w := ⟨1, by omega⟩) huv
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        ((mem_labels_paperK2m hn).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hu, rfl⟩))))
        ((mem_labels_paperK2m hn).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hv, rfl⟩))))
        (by omega)

/-- `paperK2mProfile n hn` is temporally connected. -/
lemma temporallyConnected_paperK2m {n : ℕ} (hn : 4 ≤ n) :
    (commTemporalGraph (paperK2mProfile n hn)).TemporallyConnected := fun u v ↦
  let ⟨p, _⟩ := exists_temporalPath_le_two_paperK2m hn u v
  ⟨p⟩

/-- Every pair of vertices in `paperK2mProfile n hn` has temporal distance at most `2`. -/
lemma temporalDist_le_two_paperK2m {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    temporalDist (commTemporalGraph (paperK2mProfile n hn)) u v ≤ 2 := by
  obtain ⟨p, hp⟩ := exists_temporalPath_le_two_paperK2m hn u v
  exact (temporalDist_le_length p).trans hp

/-- Exact social cost of `paperK2mProfile n hn`:
`2 n (n - 1) + (α - 2)(2 n - 4)` (`main.tex:555-567`). -/
theorem socialCost_paperK2m (α : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    socialCost α (paperK2mProfile n hn) =
      2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4) := by
  classical
  rw [socialCost_eq_graphCost (noSelfLoops_paperK2m hn) (noDoubleBought_paperK2m hn),
    graphCost_eq]
  have htot : (commTemporalGraph (paperK2mProfile n hn)).totalLabels = 2 * n - 4 := by
    rw [TemporalGraph.totalLabels_eq_card_edgeFinset_of_simple (isSimpleLabelling_paperK2m hn)]
    have hcard : (commTemporalGraph (paperK2mProfile n hn)).graph.edgeFinset.card =
        (completeBipartiteK2m n).edgeFinset.card := by
      congr 1; ext e; simp [commGraph_paperK2m hn]
    rw [hcard, card_edgeFinset_completeBipartiteK2m (by omega)]
  have hsum : ∑ u : Fin n, ∑ v : Fin n,
      (temporalDist (commTemporalGraph (paperK2mProfile n hn)) u v : ℝ) =
      2 * (n : ℝ) * ((n : ℝ) - 1) - 2 * (2 * (n : ℝ) - 4) := by
    have hsumR := (sum_temporalDist_eq_iff_diam_le_two (temporallyConnected_paperK2m hn)).mpr
      (temporalDist_le_two_paperK2m hn)
    rw [Fintype.card_fin, ← (commTemporalGraph (paperK2mProfile n hn)).graph.coe_edgeFinset,
      Set.ncard_coe_finset] at hsumR
    have hcard : (commTemporalGraph (paperK2mProfile n hn)).graph.edgeFinset.card = 2 * n - 4 := by
      have hc : (commTemporalGraph (paperK2mProfile n hn)).graph.edgeFinset.card =
          (completeBipartiteK2m n).edgeFinset.card := by
        congr 1; ext e; simp [commGraph_paperK2m hn]
      rw [hc, card_edgeFinset_completeBipartiteK2m (by omega)]
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 4 ≤ 2 * n)] at hsumR
    push_cast at hsumR ⊢
    linarith
  rw [htot, hsum, Nat.cast_sub (by omega : 4 ≤ 2 * n)]
  push_cast
  ring

end K2mConstruction

/-! ### Exact Social Optima (`Lemma lemma:basic`, items 1–2) -/

section SocialOptima

/-- **Lemma `lemma:basic`, item 1 (`main.tex:381`)**: for `0 < α ≤ 2` and `1 ≤ n`, the optimal
social cost is `(α / 2 + 1) n (n - 1)`, attained by `K_n` with any simple labelling (in particular
`allZeroCompleteProfile n`). -/
theorem optSocialCost_of_le_two {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    optSocialCost α (Fin n) = (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) := by
  have hub : optSocialECost α (Fin n) ≤
      ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) := by
    refine (optSocialECost_le α (allZeroCompleteProfile n)).trans ?_
    rw [socialECost_eq_ofReal hα.le (temporallyConnected_allZeroComplete n),
      socialCost_allZeroComplete α n, Nat.cast_sub hn]
    push_cast
    exact le_rfl
  have hlb : ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) ≤
      optSocialECost α (Fin n) := by
    refine le_optSocialECost fun s ↦ ?_
    by_cases hconn : (commTemporalGraph s).TemporallyConnected
    · rw [socialECost_eq_ofReal hα.le hconn]
      refine ENNReal.ofReal_le_ofReal ?_
      classical
      have h1 := graphCost_le_socialCost hα.le s
      have h2 := graphCost_ge_two_mul_add hα.le hconn
      rw [Fintype.card_fin, ← (commTemporalGraph s).graph.coe_edgeFinset,
        Set.ncard_coe_finset, Nat.cast_sub hn] at h2
      push_cast at h2
      have hedge : (commTemporalGraph s).graph.edgeFinset.card ≤ n.choose 2 := by
        have := Finset.card_le_card (SimpleGraph.edgeFinset_mono (le_top :
          (commTemporalGraph s).graph ≤ ⊤))
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at this
        exact this
      have hedgeR : ((commTemporalGraph s).graph.edgeFinset.card : ℝ) ≤
          (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have h2c_nat : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have h2c : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2c_nat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at this
          push_cast at this
          linarith
        have hle_c : ((commTemporalGraph s).graph.edgeFinset.card : ℝ) ≤ (n.choose 2 : ℝ) := by
          exact_mod_cast hedge
        linarith
      nlinarith
    · rw [socialECost_eq_top_of_not_temporallyConnected α hconn]
      exact le_top
  have heq := le_antisymm hub hlb
  rw [optSocialCost_eq_toReal, heq, ENNReal.toReal_ofReal]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have : 0 ≤ α / 2 + 1 := by linarith
  positivity

/-- **Lemma `lemma:basic`, item 2 (`main.tex:382`)**: for `α ≥ 2` and `n ≥ 4`, the optimal social
cost is `2 n (n - 1) + (α - 2)(2 n - 4)`, attained by `paperK2mProfile n hn` (`K_{2, n-2}`). -/
theorem optSocialCost_of_two_le {α : ℝ} (hα : 2 ≤ α) {n : ℕ} (hn : 4 ≤ n) :
    optSocialCost α (Fin n) = 2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4) := by
  have hub : optSocialECost α (Fin n) ≤
      ENNReal.ofReal (2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4)) := by
    refine (optSocialECost_le α (paperK2mProfile n hn)).trans ?_
    rw [socialECost_eq_ofReal (by linarith) (temporallyConnected_paperK2m hn),
      socialCost_paperK2m α hn]
  have hlb : ENNReal.ofReal (2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4)) ≤
      optSocialECost α (Fin n) := by
    refine le_optSocialECost fun s ↦ ?_
    by_cases hconn : (commTemporalGraph s).TemporallyConnected
    · rw [socialECost_eq_ofReal (by linarith) hconn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := graphCost_le_socialCost (by linarith) s
      have h2 := graphCost_ge_two_mul_add_totalLabels α hconn
      rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n)] at h2
      push_cast at h2
      have h3 := two_mul_card_sub_four_le_totalLabels (by simpa using hn) hconn
      rw [Fintype.card_fin] at h3
      have h3R : 2 * (n : ℝ) - 4 ≤ ((commTemporalGraph s).totalLabels : ℝ) := by
        have hcast : ((2 * n - 4 : ℕ) : ℝ) ≤ ((commTemporalGraph s).totalLabels : ℝ) := by
          exact_mod_cast h3
        rw [Nat.cast_sub (by omega : 4 ≤ 2 * n)] at hcast
        simpa using hcast
      nlinarith
    · rw [socialECost_eq_top_of_not_temporallyConnected α hconn]
      exact le_top
  have heq := le_antisymm hub hlb
  rw [optSocialCost_eq_toReal, heq, ENNReal.toReal_ofReal]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Boundary note for `n = 3`: no simple labelling of `K_{2, 1}` is temporally connected. -/
theorem not_temporallyConnected_k21_simple (G : TemporalGraph (Fin 3))
    (hgraph : G.graph = completeBipartiteK2m 3) (hsimp : G.IsSimpleLabelling) :
    ¬ G.TemporallyConnected := by
  intro hconn
  have hadj02 : G.graph.Adj 0 2 := by rw [hgraph, completeBipartiteK2m_adj]; decide
  have hadj12 : G.graph.Adj 1 2 := by rw [hgraph, completeBipartiteK2m_adj]; decide
  obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp (hsimp s(0, 2) hadj02)
  obtain ⟨t1, ht1⟩ := Finset.card_eq_one.mp (hsimp s(1, 2) hadj12)
  have hno01 : ¬ G.graph.Adj 0 1 := by rw [hgraph, completeBipartiteK2m_adj]; decide
  -- Every temporal path `0 ↝ 1` must be `0 → 2 → 1` (forcing `t0 < t1`), and `1 ↝ 0` must be
  -- `1 → 2 → 0` (forcing `t1 < t0`), contradiction!
  have hdir : ∀ (a b : Fin 3) (ta tb : ℕ),
      a ≠ b → a ≠ 2 → b ≠ 2 → ¬ G.graph.Adj a b →
      G.labels s(a, 2) = {ta} → G.labels s(b, 2) = {tb} →
      Nonempty (TemporalPath G a b) → ta < tb := by
    intro a b ta tb hab ha2 hb2 hnab hla hlb ⟨p⟩
    cases hsteps : p.steps with
    | nil =>
      have := p.end_eq; rw [hsteps] at this; exact absurd this hab
    | cons hd tl =>
      rcases hd with ⟨w, t₁⟩
      have hv := p.valid; rw [hsteps] at hv
      have hadjw : G.graph.Adj a w := G.adj_of_mem_labels hv.1
      have hw2 : w = 2 := by
        rw [hgraph, completeBipartiteK2m_adj] at hadjw
        fin_cases a <;> fin_cases b <;> fin_cases w <;> simp_all
      subst hw2
      have ht1_eq : t₁ = ta := by
        have hm := hv.1; rw [hla, Finset.mem_singleton] at hm; exact hm
      cases tl with
      | nil =>
        have := p.end_eq; rw [hsteps] at this; exact absurd this.symm hb2
      | cons hd2 tl2 =>
        rcases hd2 with ⟨w2, t₂⟩
        have hnd := p.nodup_verts
        rw [hsteps, walkVertices_cons, walkVertices_cons, walkVertices_eq_cons_map] at hnd
        have hw2_ne_a : w2 ≠ a := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          exact Ne.symm hnd.1.2.1
        have hw2_ne_2 : w2 ≠ 2 := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          exact Ne.symm hnd.2.1.1
        have hw2_eq_b : w2 = b := by
          fin_cases a <;> fin_cases b <;> fin_cases w2 <;> simp_all
        subst hw2_eq_b
        have ht2_eq : t₂ = tb := by
          have hm := hv.2.1
          rw [Sym2.eq_swap, hlb, Finset.mem_singleton] at hm; exact hm
        have hst := p.strict_times
        rw [hsteps, walkTimes_cons, walkTimes_cons, List.pairwise_cons] at hst
        have hlt := hst.1 t₂ List.mem_cons_self
        omega
  have h1 := hdir 0 1 t0 t1 (by decide) (by decide) (by decide) hno01 ht0 ht1 (hconn 0 1)
  have h2 := hdir 1 0 t1 t0 (by decide) (by decide) (by decide)
    (fun h ↦ hno01 h.symm) ht1 ht0 (hconn 1 0)
  omega

/-- Boundary note for `n = 3`: for EVERY `α > 0`, `optSocialCost α (Fin 3) = 3 * α + 6`
(realized by `K_3`, not `K_{2, 1}`). -/
theorem optSocialCost_three {α : ℝ} (hα : 0 < α) :
    optSocialCost α (Fin 3) = 3 * α + 6 := by
  have hub : optSocialECost α (Fin 3) ≤ ENNReal.ofReal (3 * α + 6) := by
    refine (optSocialECost_le α (allZeroCompleteProfile 3)).trans ?_
    rw [socialECost_eq_ofReal hα.le (temporallyConnected_allZeroComplete 3),
      socialCost_allZeroComplete α 3]
    exact le_of_eq (congrArg ENNReal.ofReal (by norm_num; ring))
  have hlb : ENNReal.ofReal (3 * α + 6) ≤ optSocialECost α (Fin 3) := by
    refine le_optSocialECost fun s ↦ ?_
    by_cases hconn : (commTemporalGraph s).TemporallyConnected
    · rw [socialECost_eq_ofReal hα.le hconn]
      refine ENNReal.ofReal_le_ofReal ?_
      classical
      have h1 := graphCost_le_socialCost hα.le s
      -- Show `(commTemporalGraph s).totalLabels ≥ 3`: any temporally connected 3-vertex graph has
      -- at least 3 edge-time labels!
      have htot3 : 3 ≤ (commTemporalGraph s).totalLabels := by
        by_contra hlt
        have hle2 : (commTemporalGraph s).totalLabels ≤ 2 := by omega
        have he_le : (commTemporalGraph s).graph.edgeFinset.card ≤ 2 :=
          (commTemporalGraph s).card_edgeFinset_le_totalLabels.trans hle2
        -- Every vertex in a temporally connected graph on 3 vertices has degree ≥ 1, so |E| ≥ 2.
        have hdeg1 : ∀ v : Fin 3, 1 ≤ (commTemporalGraph s).graph.degree v := by
          intro v
          obtain ⟨u, huv⟩ : ∃ u : Fin 3, u ≠ v := by
            fin_cases v
            · exact ⟨1, by decide⟩
            · exact ⟨0, by decide⟩
            · exact ⟨0, by decide⟩
          obtain ⟨p⟩ := hconn v u
          cases hsteps : p.steps with
          | nil =>
            have hend := p.end_eq; rw [hsteps] at hend; exact absurd hend huv.symm
          | cons hd tl =>
            have hv := p.valid; rw [hsteps] at hv
            have hadj := (commTemporalGraph s).adj_of_mem_labels hv.1
            rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
            exact Finset.card_pos.mpr ⟨hd.1, Set.mem_toFinset.mpr hadj⟩
        have h2e := SimpleGraph.sum_degrees_eq_twice_card_edges (commTemporalGraph s).graph
        have hsum_deg : 3 ≤ ∑ v : Fin 3, (commTemporalGraph s).graph.degree v := by
          calc 3 = ∑ _v : Fin 3, 1 := by decide
            _ ≤ ∑ v : Fin 3, (commTemporalGraph s).graph.degree v :=
                Finset.sum_le_sum fun v _ ↦ hdeg1 v
        have he_eq2 : (commTemporalGraph s).graph.edgeFinset.card = 2 := by omega
        have htot_eq2 : (commTemporalGraph s).totalLabels = 2 := by
          have := (commTemporalGraph s).card_edgeFinset_le_totalLabels; omega
        have hsimp : (commTemporalGraph s).IsSimpleLabelling :=
          ((commTemporalGraph s).isSimpleLabelling_iff_totalLabels_eq).mpr (by omega)
        -- Exactly 1 missing edge `s(a, b)` out of the 3 pairs of `Fin 3`, so `G.graph ≅ K_{2, 1}`!
        have hmiss : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            ¬ (commTemporalGraph s).graph.Adj a b ∧
            (commTemporalGraph s).graph.Adj a c ∧
            (commTemporalGraph s).graph.Adj b c := by
          have hnot_top : ∃ a b : Fin 3, a ≠ b ∧ ¬ (commTemporalGraph s).graph.Adj a b := by
            by_contra hall
            push Not at hall
            have htop : (commTemporalGraph s).graph = ⊤ := by
              ext x y; simp only [SimpleGraph.top_adj]; exact ⟨fun h ↦ h.ne, hall x y⟩
            have hc : (commTemporalGraph s).graph.edgeFinset.card = 3 := by
              have : (commTemporalGraph s).graph.edgeFinset =
                (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
                ext e; simp [htop]
              rw [this, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
            omega
          rcases hnot_top with ⟨a, b, hab, hnab⟩
          obtain ⟨c, hac, hbc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
            let c : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
            refine ⟨c, ?_, ?_⟩ <;> (fin_cases a <;> fin_cases b <;> simp_all [c])
          have hall3 : ∀ z : Fin 3, z = a ∨ z = b ∨ z = c := by
            have hset : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
              refine Finset.eq_univ_of_card _ ?_
              rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
              decide
            intro z
            have hz : z ∈ ({a, b, c} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ z
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          have hsub : (commTemporalGraph s).graph.edgeFinset ⊆ {s(a, c), s(b, c)} := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : x ≠ y := (commTemporalGraph s).graph.ne_of_adj he
              rw [Finset.mem_insert, Finset.mem_singleton]
              rcases hall3 x with rfl | rfl | rfl <;> rcases hall3 y with rfl | rfl | rfl
              · exact absurd rfl hxy
              · exact absurd he hnab
              · exact Or.inl rfl
              · exact absurd he.symm hnab
              · exact absurd rfl hxy
              · exact Or.inr rfl
              · exact Or.inl Sym2.eq_swap
              · exact Or.inr Sym2.eq_swap
              · exact absurd rfl hxy
          have heq_set : (commTemporalGraph s).graph.edgeFinset = {s(a, c), s(b, c)} := by
            refine Finset.eq_of_subset_of_card_le hsub ?_
            have hne_e : s(a, c) ≠ s(b, c) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab h1
              · exact hac h1
            rw [Finset.card_pair hne_e, he_eq2]
          have hadj_ac : (commTemporalGraph s).graph.Adj a c := by
            have : s(a, c) ∈ (commTemporalGraph s).graph.edgeFinset := by rw [heq_set]; simp
            exact SimpleGraph.mem_edgeFinset.mp this
          have hadj_bc : (commTemporalGraph s).graph.Adj b c := by
            have : s(b, c) ∈ (commTemporalGraph s).graph.edgeFinset := by rw [heq_set]; simp
            exact SimpleGraph.mem_edgeFinset.mp this
          exact ⟨a, b, c, hab, hac, hbc, hnab, hadj_ac, hadj_bc⟩
        rcases hmiss with ⟨a, b, c, hab, hac, hbc, hnab, hadj_ac, hadj_bc⟩
        obtain ⟨ta, hta⟩ := Finset.card_eq_one.mp (hsimp s(a, c) hadj_ac)
        obtain ⟨tb, htb⟩ := Finset.card_eq_one.mp (hsimp s(b, c) hadj_bc)
        have hstep : ∀ (x y : Fin 3) (tx ty : ℕ), x ≠ y → x ≠ c → y ≠ c →
            ¬ (commTemporalGraph s).graph.Adj x y →
            (commTemporalGraph s).labels s(x, c) = {tx} →
            (commTemporalGraph s).labels s(y, c) = {ty} →
            Nonempty (TemporalPath (commTemporalGraph s) x y) → tx < ty := by
          intro x y tx ty hxy hxc hyc hnxy hlx hly ⟨p⟩
          have hall_xyc : ∀ z : Fin 3, z = x ∨ z = y ∨ z = c := by
            have hset : ({x, y, c} : Finset (Fin 3)) = Finset.univ := by
              refine Finset.eq_univ_of_card _ ?_
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxc]),
                Finset.card_insert_of_notMem (by simp [hyc]), Finset.card_singleton]
              decide
            intro z
            have hz : z ∈ ({x, y, c} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ z
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          cases hsteps : p.steps with
          | nil =>
            have hend := p.end_eq; rw [hsteps] at hend; exact absurd hend hxy
          | cons hd tl =>
            rcases hd with ⟨w, t₁⟩
            have hv := p.valid; rw [hsteps] at hv
            have hadjw := (commTemporalGraph s).adj_of_mem_labels hv.1
            have hw : w = c := by
              have hne_xw := (commTemporalGraph s).graph.ne_of_adj hadjw
              rcases hall_xyc w with rfl | rfl | rfl
              · exact absurd rfl hne_xw
              · exact absurd hadjw hnxy
              · rfl
            rcases hw.symm with rfl
            have ht1 : t₁ = tx := by
              have hm := hv.1; rw [hlx, Finset.mem_singleton] at hm; exact hm
            cases tl with
            | nil =>
              have hend := p.end_eq; rw [hsteps] at hend; exact absurd hend.symm hyc
            | cons hd2 tl2 =>
              rcases hd2 with ⟨w2, t₂⟩
              have hnd := p.nodup_verts
              rw [hsteps, walkVertices_cons, walkVertices_cons, walkVertices_eq_cons_map] at hnd
              simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
              have hw2 : w2 = y := by
                have hne1 : w2 ≠ x := Ne.symm hnd.1.2.1
                have hne2 : w2 ≠ c := Ne.symm hnd.2.1.1
                rcases hall_xyc w2 with rfl | rfl | rfl
                · exact absurd rfl hne1
                · rfl
                · exact absurd rfl hne2
              subst hw2
              have ht2 : t₂ = ty := by
                have hm := hv.2.1; rw [Sym2.eq_swap, hly, Finset.mem_singleton] at hm; exact hm
              have hst := p.strict_times
              rw [hsteps, walkTimes_cons, walkTimes_cons, List.pairwise_cons] at hst
              have := hst.1 t₂ List.mem_cons_self; omega
        have hlt1 := hstep a b ta tb hab hac hbc hnab hta htb (hconn a b)
        have hlt2 := hstep b a tb ta hab.symm hbc hac (fun h ↦ hnab h.symm) htb hta (hconn b a)
        omega
      -- And sum of distances on 3 vertices is ≥ 6 (each of the 6 ordered distinct pairs has dist ≥
      -- 1).
      have hdist6 : (6 : ℝ) ≤ ∑ u : Fin 3, ∑ v : Fin 3,
          (temporalDist (commTemporalGraph s) u v : ℝ) := by
        have hlb_pair : ∀ u : Fin 3, (2 : ℝ) ≤ ∑ v : Fin 3,
            (temporalDist (commTemporalGraph s) u v : ℝ) := by
          intro u
          have h1 : ∑ v : Fin 3, (temporalDist (commTemporalGraph s) u v : ℝ) =
              ∑ v ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s) u v : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), temporalDist_self]; simp
          rw [h1]
          calc (2 : ℝ) = ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                  Finset.card_univ, Fintype.card_fin]; norm_num
            _ ≤ ∑ v ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s) u v : ℝ) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                exact_mod_cast one_le_temporalDist_of_ne (hconn u v)
                  (Finset.ne_of_mem_erase hv).symm
        calc (6 : ℝ) = ∑ _u : Fin 3, (2 : ℝ) := by norm_num
          _ ≤ ∑ u : Fin 3, ∑ v : Fin 3, (temporalDist (commTemporalGraph s) u v : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ hlb_pair u
      rw [graphCost_eq] at h1
      have htot3R : (3 : ℝ) ≤ ((commTemporalGraph s).totalLabels : ℝ) := by exact_mod_cast htot3
      nlinarith
    · rw [socialECost_eq_top_of_not_temporallyConnected α hconn]
      exact le_top
  rw [optSocialCost_eq_toReal, le_antisymm hub hlb, ENNReal.toReal_ofReal (by linarith)]

end SocialOptima


end Papers.arxiv_2603_15176
