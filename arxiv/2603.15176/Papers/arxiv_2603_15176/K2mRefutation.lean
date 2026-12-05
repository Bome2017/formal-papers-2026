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

public import Papers.arxiv_2603_15176.K2mProfile

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of `K_{2, n-2}` Nash Equilibrium and `PoS(α, n) = 1` for `α > 2`

This module formalizes unconditional disproofs under standard Lean axioms of the claim in
`Lemma lemma:basic` (`main.tex:389`, proof `main.tex:584-593`) and `Theorem theorem:shortest`
(`main.tex:363`) that `K_{2, n-2}` remains a Nash equilibrium for `α ≥ 2` and `PoS(α, n) = 1`:

1. **Direct refutation of the paper's explicit profile**: `paperK2mProfile n hn` is neither an
   out-Nash equilibrium (`not_isOutNash_paperK2m_of_two_lt`) nor an in-Nash equilibrium
   (`not_isInNash_paperK2m_of_two_lt`) for ANY `n ≥ 5` and `α > 2` (middle vertex `3` replaces its
   `2` edges with `{(0, 0)}` under `c⁺` or `{(0, n)}` under `c⁻`, increasing total distance by at
   most `2` while saving `α > 2`).
2. **Universal refutation over ALL simple labellings and ALL ownerships of `K_{2, n-2}`**:
   - No diameter-`≤ 2` profile on `K_{2, n-2}` is an in-Nash equilibrium for `n ≥ 5, α > 2`
     (`not_isInNash_of_k2m_diam_le_two`).
   - No diameter-`≤ 2` profile on `K_{2, n-2}` is an out-Nash equilibrium for `n ≥ 7, α > 4`
     (`not_isOutNash_of_k2m_diam_le_two`).

See `PoSRefutation.lean` for structural uniqueness (`4 ≤ n ≤ 7`) and the resulting strict
`PoS > 1` refutations (`one_lt_priceOfStabilityOut_seven`, `priceOfStabilityIn_five_ne_one`).
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Direct Refutation of the Paper's Explicit `K_{2, n-2}` Profile (`α > 2`, `n ≥ 5`) -/

section DirectPaperK2mRefutation

/-- **Refutation (`main.tex:389, 584-593`, out-reachability `c⁺`)**: for EVERY `n ≥ 5` and
`α > 2`, the paper's explicit `K_{2, n-2}` strategy profile `paperK2mProfile n` is NOT an out-Nash
equilibrium (middle vertex `3` profitably deviates to `{(0, 0)}`). -/
theorem not_isOutNash_paperK2m_of_two_lt {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsOutNash α (paperK2mProfile n (by omega)) := by
  intro hne
  let s := paperK2mProfile n (by omega)
  let v : Fin n := ⟨3, by omega⟩
  let a : Strategy (Fin n) := {(⟨0, by omega⟩, 0)}
  let s' := Function.update s v a
  have hv_card : (s v).card = 2 := by
    have hc := card_paperK2mProfile (by omega : 4 ≤ n) v
    have hnot : ¬ (v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1) := by dsimp [v]; omega
    simp only [hnot, ↓reduceIte] at hc
    exact hc
  have ha_card : (s' v).card = 1 := by simp [s', a]
  -- Preserve labels of `s` on edges not incident to `v`.
  have hlab_other : ∀ {x y : Fin n} {t : ℕ}, x ≠ v → y ≠ v →
      t ∈ (commTemporalGraph s).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t hx hy ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    exact ⟨ht.1, by simpa [s', Function.update_of_ne hx, Function.update_of_ne hy] using ht.2⟩
  have hlab_v0 : 0 ∈ (commTemporalGraph s').labels s(v, ⟨0, by omega⟩) := by
    rw [mem_commTemporalGraph_labels]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [v] at this, Or.inl ?_⟩
    simp [s', a]
  -- Reachability and distance upper bounds from `v = 3` in `s'`.
  have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') v w,
      p.length ≤ if w = v then 0 else if w.1 = 0 then 1 else if w.1 = 1 then 3 else 2 := by
    intro w
    by_cases hwv : w = v
    · subst w
      obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') v
      exact ⟨p, by omega⟩
    by_cases hw0 : w.1 = 0
    · have hw_eq : w = ⟨0, by omega⟩ := Fin.ext hw0
      obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hw_eq ▸ hlab_v0)
      exact ⟨p, by simp [hp, hwv, hw0]⟩
    by_cases hw1 : w.1 = 1
    · -- 3-hop path: `3 --0--> 0 --1--> 2 --(n-2)--> 1`!
      have h02 : 1 ∈ (commTemporalGraph s').labels s(⟨0, by omega⟩, ⟨2, by omega⟩) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v] at this)
          (by intro h; have := congrArg Fin.val h; simp [v] at this)
          ((mem_labels_paperK2m (by omega)).mpr (Or.inl ⟨rfl, by simp, by simp⟩))
      have h2w : n - 2 ∈ (commTemporalGraph s').labels s(⟨2, by omega⟩, w) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v] at this) hwv
          ((mem_labels_paperK2m (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨hw1, by simp, rfl⟩))))
      let p : TemporalPath (commTemporalGraph s') v w :=
        ⟨⟨[(⟨0, by omega⟩, 0), (⟨2, by omega⟩, 1), (w, n - 2)], rfl,
          ⟨hlab_v0, h02, h2w, trivial⟩,
          by simp; omega⟩,
          by simp [v, Fin.ext_iff, hw1]⟩
      exact ⟨p, by simp only [hwv, hw1, ↓reduceIte]; exact le_rfl⟩
    · -- `2 ≤ w.1` and `w ≠ v`: 2-hop path `3 --0--> 0 --(w - 1)--> w`!
      have hw2 : 2 ≤ w.1 := by omega
      have h0w : w.1 - 1 ∈ (commTemporalGraph s').labels s(⟨0, by omega⟩, w) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [v] at this) hwv
          ((mem_labels_paperK2m (by omega)).mpr (Or.inl ⟨rfl, hw2, rfl⟩))
      obtain ⟨p, hp⟩ := exists_temporalPath_length_two (Ne.symm hwv) hlab_v0 h0w (by omega)
      exact ⟨p, by simp [hp, hwv, hw0, hw1]⟩
  have hle := hne v a
  have hconn_s := temporallyConnected_paperK2m (by omega : 4 ≤ n)
  rw [outPlayerECost_eq_ofReal (by linarith) (hconn_s v),
    outPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg (by linarith) _ _),
    outPlayerCost_eq, outPlayerCost_eq, hv_card, ha_card] at hle
  -- Compute exact distance difference: `dist_s' w ≤ dist_s w` except at `w = 1` (`≤ 3` vs `1`).
  have hsum_diff : ∑ w : Fin n, (temporalDist (commTemporalGraph s') v w : ℝ) ≤
      ∑ w : Fin n, (temporalDist (commTemporalGraph s) v w : ℝ) + 2 := by
    have hpt : ∀ w : Fin n, (temporalDist (commTemporalGraph s') v w : ℝ) ≤
        (temporalDist (commTemporalGraph s) v w : ℝ) +
          if w = ⟨1, by omega⟩ then 2 else 0 := by
      intro w
      obtain ⟨p, hp⟩ := hreach' w
      have hdw' : temporalDist (commTemporalGraph s') v w ≤
          if w = v then 0 else if w.1 = 0 then 1 else if w.1 = 1 then 3 else 2 :=
        (temporalDist_le_length p).trans hp
      by_cases hwv : w = v
      · subst hwv
        have h1 : v ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [v] at this
        simp [h1]
      · by_cases hw0 : w.1 = 0
        · have h1 : w ≠ ⟨1, by omega⟩ := by intro h; rw [h] at hw0; simp at hw0
          have hadj : (commTemporalGraph s).graph.Adj v w := by
            rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
          rw [temporalDist_eq_one_of_adj hadj]
          simp only [hwv, hw0, ↓reduceIte, h1, add_zero] at hdw' ⊢
          exact_mod_cast hdw'
        · by_cases hw1 : w.1 = 1
          · have hweq : w = ⟨1, by omega⟩ := Fin.ext hw1
            have hadj : (commTemporalGraph s).graph.Adj v w := by
              rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
            rw [temporalDist_eq_one_of_adj hadj]
            simp only [hwv, hw1, ↓reduceIte] at hdw'
            rw [hweq]
            simp only [↓reduceIte]
            have : (temporalDist (commTemporalGraph s') v w : ℝ) ≤ 3 := by
              exact_mod_cast hdw'
            rw [← hweq]
            push_cast
            linarith
          · have h1 : w ≠ ⟨1, by omega⟩ := by intro h; rw [h] at hw1; simp at hw1
            have hnadj : ¬ (commTemporalGraph s).graph.Adj v w := by
              rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
            have h2s : 2 ≤ temporalDist (commTemporalGraph s) v w :=
              two_le_temporalDist_of_not_adj (hconn_s v w) (Ne.symm hwv) hnadj
            simp only [hwv, hw0, hw1, h1, ↓reduceIte, add_zero] at hdw' ⊢
            exact_mod_cast hdw'.trans h2s
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa using hsum
  push_cast at hle
  linarith

/-- **Refutation (`main.tex:389, 584-593`, in-reachability `c⁻`)**: for EVERY `n ≥ 5` and
`α > 2`, the paper's explicit `K_{2, n-2}` strategy profile `paperK2mProfile n` is NOT an in-Nash
equilibrium (middle vertex `3` profitably deviates to `{(0, n)}`). -/
theorem not_isInNash_paperK2m_of_two_lt {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsInNash α (paperK2mProfile n (by omega)) := by
  intro hne
  let s := paperK2mProfile n (by omega)
  let v : Fin n := ⟨3, by omega⟩
  let a : Strategy (Fin n) := {(⟨0, by omega⟩, n)}
  let s' := Function.update s v a
  have hv_card : (s v).card = 2 := by
    have hc := card_paperK2mProfile (by omega : 4 ≤ n) v
    have hnot : ¬ (v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1) := by dsimp [v]; omega
    simp only [hnot, ↓reduceIte] at hc
    exact hc
  have ha_card : (s' v).card = 1 := by simp [s', a]
  have hlab_other : ∀ {x y : Fin n} {t : ℕ}, x ≠ v → y ≠ v →
      t ∈ (commTemporalGraph s).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t hx hy ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    exact ⟨ht.1, by simpa [s', Function.update_of_ne hx, Function.update_of_ne hy] using ht.2⟩
  have hlab_0v : n ∈ (commTemporalGraph s').labels s(⟨0, by omega⟩, v) := by
    rw [mem_commTemporalGraph_labels]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [v] at this, Or.inr ?_⟩
    simp [s', a]
  have hreach' : ∀ w : Fin n, ∃ p : TemporalPath (commTemporalGraph s') w v,
      p.length ≤ if w = v then 0 else if w.1 = 0 then 1 else if w.1 = 1 then 3 else 2 := by
    intro w
    by_cases hwv : w = v
    · subst w
      obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') v
      exact ⟨p, by omega⟩
    by_cases hw0 : w.1 = 0
    · have hw_eq : w = ⟨0, by omega⟩ := Fin.ext hw0
      obtain ⟨p, hp⟩ := exists_temporalPath_length_one (hw_eq ▸ hlab_0v)
      exact ⟨p, by simp [hp, hwv, hw0]⟩
    by_cases hw1 : w.1 = 1
    · -- 3-hop path: `1 --1--> (n-1) --(n-2)--> 0 --n--> 3`!
      let c : Fin n := ⟨n - 1, by omega⟩
      have hwc : 1 ∈ (commTemporalGraph s').labels s(w, c) :=
        hlab_other hwv
          (by intro h; have := congrArg Fin.val h; simp [c, v] at this; omega)
          ((mem_labels_paperK2m (by omega)).mpr (Or.inr (Or.inr (Or.inl ⟨hw1, by simp [c]; omega,
            by simp [c]; omega⟩))))
      have hc0 : n - 2 ∈ (commTemporalGraph s').labels s(c, ⟨0, by omega⟩) :=
        hlab_other (by intro h; have := congrArg Fin.val h; simp [c, v] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp [v] at this)
          ((mem_labels_paperK2m (by omega)).mpr (Or.inr (Or.inl ⟨rfl, by simp [c]; omega,
            by simp [c]; omega⟩)))
      let p : TemporalPath (commTemporalGraph s') w v :=
        ⟨⟨[(c, 1), (⟨0, by omega⟩, n - 2), (v, n)], rfl, ⟨hwc, hc0, hlab_0v, trivial⟩,
          by simp; omega⟩,
          by simp [c, v, Fin.ext_iff, hw1]; omega⟩
      exact ⟨p, by simp only [hwv, hw1, ↓reduceIte]; exact le_rfl⟩
    · -- `2 ≤ w.1` and `w ≠ v`: 2-hop path `w --(w - 1)--> 0 --n--> 3`!
      have hw2 : 2 ≤ w.1 := by omega
      have hw0_lab : w.1 - 1 ∈ (commTemporalGraph s').labels s(w, ⟨0, by omega⟩) :=
        hlab_other hwv (by intro h; have := congrArg Fin.val h; simp [v] at this)
          ((mem_labels_paperK2m (by omega)).mpr (Or.inr (Or.inl ⟨rfl, hw2, rfl⟩)))
      obtain ⟨p, hp⟩ := exists_temporalPath_length_two hwv hw0_lab hlab_0v (by omega)
      exact ⟨p, by simp [hp, hwv, hw0, hw1]⟩
  have hle := hne v a
  have hconn_s := temporallyConnected_paperK2m (by omega : 4 ≤ n)
  rw [inPlayerECost_eq_ofReal (by linarith) (fun w ↦ hconn_s w v),
    inPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg (by linarith) _ _),
    inPlayerCost_eq, inPlayerCost_eq, hv_card, ha_card] at hle
  have hsum_diff : ∑ w : Fin n, (temporalDist (commTemporalGraph s') w v : ℝ) ≤
      ∑ w : Fin n, (temporalDist (commTemporalGraph s) w v : ℝ) + 2 := by
    have hpt : ∀ w : Fin n, (temporalDist (commTemporalGraph s') w v : ℝ) ≤
        (temporalDist (commTemporalGraph s) w v : ℝ) +
          if w = ⟨1, by omega⟩ then 2 else 0 := by
      intro w
      obtain ⟨p, hp⟩ := hreach' w
      have hdw' : temporalDist (commTemporalGraph s') w v ≤
          if w = v then 0 else if w.1 = 0 then 1 else if w.1 = 1 then 3 else 2 :=
        (temporalDist_le_length p).trans hp
      by_cases hwv : w = v
      · subst hwv
        have h1 : v ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [v] at this
        simp [h1]
      · by_cases hw0 : w.1 = 0
        · have h1 : w ≠ ⟨1, by omega⟩ := by intro h; rw [h] at hw0; simp at hw0
          have hadj : (commTemporalGraph s).graph.Adj w v := by
            rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
          rw [temporalDist_eq_one_of_adj hadj]
          simp only [hwv, hw0, ↓reduceIte, h1, add_zero] at hdw' ⊢
          exact_mod_cast hdw'
        · by_cases hw1 : w.1 = 1
          · have hweq : w = ⟨1, by omega⟩ := Fin.ext hw1
            have hadj : (commTemporalGraph s).graph.Adj w v := by
              rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
            rw [temporalDist_eq_one_of_adj hadj]
            simp only [hwv, hw1, ↓reduceIte] at hdw'
            rw [hweq]
            simp only [↓reduceIte]
            have : (temporalDist (commTemporalGraph s') w v : ℝ) ≤ 3 := by
              exact_mod_cast hdw'
            rw [← hweq]
            push_cast
            linarith
          · have h1 : w ≠ ⟨1, by omega⟩ := by intro h; rw [h] at hw1; simp at hw1
            have hnadj : ¬ (commTemporalGraph s).graph.Adj w v := by
              rw [commGraph_paperK2m (by omega), completeBipartiteK2m_adj]; dsimp [v]; omega
            have h2s : 2 ≤ temporalDist (commTemporalGraph s) w v :=
              two_le_temporalDist_of_not_adj (hconn_s w v) hwv hnadj
            simp only [hwv, hw0, hw1, h1, ↓reduceIte, add_zero] at hdw' ⊢
            exact_mod_cast hdw'.trans h2s
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa using hsum
  push_cast at hle
  linarith

end DirectPaperK2mRefutation

/-! ### Universal Refutation Over ALL Simple Labellings and ALL Ownerships of `K_{2, n-2}` -/

section UniversalK2mRefutation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `G` is a complete bipartite graph `K_{2, |V|-2}` with hubs `a ≠ b`. -/
@[expose] def IsK2mGraph (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ∀ u v : V,
    G.Adj u v ↔
      (u ∈ ({a, b} : Finset V) ∧ v ∉ ({a, b} : Finset V)) ∨
      (v ∈ ({a, b} : Finset V) ∧ u ∉ ({a, b} : Finset V))

omit [Fintype V] [DecidableEq V] in
/-- Helper: extract the unique time label on an edge of a simple-labelled temporal graph. -/
private lemma exists_unique_label_of_simple {G : TemporalGraph V}
    (hsimp : G.IsSimpleLabelling) {u v : V} (hadj : G.graph.Adj u v) :
    ∃ t : ℕ, G.labels s(u, v) = {t} :=
  Finset.card_eq_one.mp (hsimp s(u, v) hadj)

omit [Fintype V] in
/-- Helper: in a diameter-`≤ 2` simple-labelled `K_{2, m}` with hubs `a, b` and labels
`x c = λ(a, c)`, `y c = λ(b, c)`:
- `x` and `y` are injective on the side `S = univ \ {a, b}`,
- `x u < x v ↔ y v < y u` for all `u, v ∈ S`,
- there exist `d_ab, d_ba ∈ S` with `x d_ab < y d_ab` and `y d_ba < x d_ba`. -/
private lemma k2m_diam_le_two_labels {G : TemporalGraph V} {a b : V}
    (hk2m : IsK2mGraph G.graph a b) (hconn : G.TemporallyConnected)
    (hsimp : G.IsSimpleLabelling) (hdiam : ∀ u v : V, temporalDist G u v ≤ 2) :
    ∃ (x y : V → ℕ),
      (∀ c : V, c ≠ a → c ≠ b → G.labels s(a, c) = {x c} ∧ G.labels s(b, c) = {y c}) ∧
      (∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
        (x u < x v ∧ y v < y u) ∨ (x v < x u ∧ y u < y v)) ∧
      (∃ d : V, d ≠ a ∧ d ≠ b ∧ x d < y d) ∧
      (∃ d : V, d ≠ a ∧ d ≠ b ∧ y d < x d) := by
  classical
  have hab : a ≠ b := hk2m.1
  have hadj_a : ∀ c : V, c ≠ a → c ≠ b → G.graph.Adj a c := fun c hca hcb ↦
    (hk2m.2 a c).mpr (Or.inl ⟨by simp, by simp [hca, hcb]⟩)
  have hadj_b : ∀ c : V, c ≠ a → c ≠ b → G.graph.Adj b c := fun c hca hcb ↦
    (hk2m.2 b c).mpr (Or.inl ⟨by simp, by simp [hca, hcb]⟩)
  let x : V → ℕ := fun c ↦
    if h : c ≠ a ∧ c ≠ b then
      Classical.choose (exists_unique_label_of_simple hsimp (hadj_a c h.1 h.2))
    else 0
  let y : V → ℕ := fun c ↦
    if h : c ≠ a ∧ c ≠ b then
      Classical.choose (exists_unique_label_of_simple hsimp (hadj_b c h.1 h.2))
    else 0
  have hlab : ∀ c : V, c ≠ a → c ≠ b → G.labels s(a, c) = {x c} ∧ G.labels s(b, c) = {y c} := by
    intro c hca hcb
    have hc : c ≠ a ∧ c ≠ b := ⟨hca, hcb⟩
    constructor
    · dsimp only [x]; split_ifs
      exact Classical.choose_spec (exists_unique_label_of_simple hsimp (hadj_a c hca hcb))
    · dsimp only [y]; split_ifs
      exact Classical.choose_spec (exists_unique_label_of_simple hsimp (hadj_b c hca hcb))
  -- Every pair of non-adjacent vertices `u ≠ v` has a 2-hop temporal path `u → z → v`.
  have h2hop : ∀ {u v : V}, u ≠ v → ¬ G.graph.Adj u v →
      ∃ z : V, ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₁ ∈ G.labels s(u, z) ∧ t₂ ∈ G.labels s(z, v) := by
    intro u v huv hnadj
    obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn u v)
    have hlen2 : p.length = 2 := by
      have hge := two_le_temporalDist_of_not_adj (hconn u v) huv hnadj
      have hle := hdiam u v
      omega
    cases hsteps : p.steps with
    | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
    | cons hd1 tl1 =>
      rcases hd1 with ⟨z, t₁⟩
      cases tl1 with
      | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
      | cons hd2 tl2 =>
        rcases hd2 with ⟨w, t₂⟩
        cases tl2 with
        | nil =>
          have hend : w = v := by have h := p.end_eq; rw [hsteps] at h; exact h
          subst hend
          have hv := p.valid; rw [hsteps] at hv
          have hst := p.strict_times
          rw [hsteps, walkTimes_cons, walkTimes_cons, List.pairwise_cons] at hst
          exact ⟨z, t₁, t₂, hst.1 t₂ List.mem_cons_self, hv.1, hv.2.1⟩
        | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
  have hdir_side : ∀ {u v : V}, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
      x u < x v ∨ y u < y v := by
    intro u v hua hub hva hvb huv
    have hnadj : ¬ G.graph.Adj u v := by rw [hk2m.2]; simp [hua, hub, hva, hvb]
    obtain ⟨z, t₁, t₂, hlt, h1, h2⟩ := h2hop huv hnadj
    have hadj_uz := G.adj_of_mem_labels h1
    rw [hk2m.2] at hadj_uz
    have hz : z = a ∨ z = b := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hua, hub, or_self, false_and,
        false_or] at hadj_uz
      exact hadj_uz.1
    rcases hz with rfl | rfl
    · left
      rw [Sym2.eq_swap, (hlab u hua hub).1, Finset.mem_singleton] at h1
      rw [(hlab v hva hvb).1, Finset.mem_singleton] at h2
      omega
    · right
      rw [Sym2.eq_swap, (hlab u hua hub).2, Finset.mem_singleton] at h1
      rw [(hlab v hva hvb).2, Finset.mem_singleton] at h2
      omega
  have hord : ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
      (x u < x v ∧ y v < y u) ∨ (x v < x u ∧ y u < y v) := by
    intro u v hua hub hva hvb huv
    have h1 := hdir_side hua hub hva hvb huv
    have h2 := hdir_side hva hvb hua hub huv.symm
    omega
  have h_ab : ∃ d : V, d ≠ a ∧ d ≠ b ∧ x d < y d := by
    have hnadj : ¬ G.graph.Adj a b := by rw [hk2m.2]; simp
    obtain ⟨d, t₁, t₂, hlt, h1, h2⟩ := h2hop hab hnadj
    have hadj_ad := G.adj_of_mem_labels h1
    rw [hk2m.2] at hadj_ad
    have hd : d ≠ a ∧ d ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_and, not_or] at hadj_ad
      rcases hadj_ad with ⟨hda, hdb⟩ | ⟨_, hnot⟩
      · exact ⟨hda, hdb⟩
      · exact absurd trivial hnot
    rw [(hlab d hd.1 hd.2).1, Finset.mem_singleton] at h1
    rw [Sym2.eq_swap, (hlab d hd.1 hd.2).2, Finset.mem_singleton] at h2
    exact ⟨d, hd.1, hd.2, by omega⟩
  have h_ba : ∃ d : V, d ≠ a ∧ d ≠ b ∧ y d < x d := by
    have hnadj : ¬ G.graph.Adj b a := by rw [hk2m.2]; simp
    obtain ⟨d, t₁, t₂, hlt, h1, h2⟩ := h2hop hab.symm hnadj
    have hadj_bd := G.adj_of_mem_labels h1
    rw [hk2m.2] at hadj_bd
    have hd : d ≠ a ∧ d ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_and, not_or] at hadj_bd
      rcases hadj_bd with ⟨hda, hdb⟩ | ⟨_, hnot⟩
      · exact ⟨hda, hdb⟩
      · exact absurd trivial hnot
    rw [(hlab d hd.1 hd.2).2, Finset.mem_singleton] at h1
    rw [Sym2.eq_swap, (hlab d hd.1 hd.2).1, Finset.mem_singleton] at h2
    exact ⟨d, hd.1, hd.2, by omega⟩
  exact ⟨x, y, hlab, hord, h_ab, h_ba⟩

/-- **Universal Refutation under in-reachability `c⁻` (`main.tex:389, 363`)**: for EVERY
`n ≥ 5`, `α > 2`, and ANY profile `s` whose communication graph is `K_{2, n-2}` with diameter `≤ 2`
(under ANY simple labelling and ANY edge ownership), `s` is NOT an in-Nash equilibrium! -/
theorem not_isInNash_of_k2m_diam_le_two {α : ℝ} (hα : 2 < α) (hn : 5 ≤ Fintype.card V)
    {s : Profile V} {a b : V} (hk2m : IsK2mGraph (commTemporalGraph s).graph a b)
    (hdiam : ∀ u v : V, temporalDist (commTemporalGraph s) u v ≤ 2) :
    ¬ IsInNash α s := by
  intro hne
  have hconn := hne.temporallyConnected
  have hloop := hne.noSelfLoops (by linarith)
  have hdbl := hne.noDoubleBought (by linarith)
  have hsimp := hne.isSimpleLabelling (by linarith)
  have hab : a ≠ b := hk2m.1
  obtain ⟨x, y, hlab, _, ⟨d_ab, hdab_a, hdab_b, hlt_ab⟩, ⟨d_ba, hdba_a, hdba_b, hlt_ba⟩⟩ :=
    k2m_diam_le_two_labels hk2m hconn hsimp hdiam
  let S : Finset V := Finset.univ \ {a, b}
  have hS_card : S.card = Fintype.card V - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset V))
    rw [Finset.card_pair hab, Finset.card_univ] at h1
    change S.card + 2 = Fintype.card V at h1
    omega
  -- Choose a strict upper bound `M` larger than all edge timestamps `x c, y c`.
  let M : ℕ := 1 + ∑ c ∈ S, (x c + y c)
  have hx_lt_M : ∀ c ∈ S, x c < M := fun c hc ↦ by
    have hle := Finset.single_le_sum (f := fun u ↦ x u + y u) (fun _ _ ↦ Nat.zero_le _) hc
    omega
  have hy_lt_M : ∀ c ∈ S, y c < M := fun c hc ↦ by
    have hle := Finset.single_le_sum (f := fun u ↦ x u + y u) (fun _ _ ↦ Nat.zero_le _) hc
    omega
  -- Case A: Some side vertex `c ∈ S` owns `≥ 2` edges (`|s c| = 2`).
  by_cases hside2 : ∃ c ∈ S, 2 ≤ (s c).card
  · rcases hside2 with ⟨c, hcS, hc_card⟩
    have hca : c ≠ a := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcS
      exact hcS.2.1
    have hcb : c ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcS
      exact hcS.2.2
    -- Helper: if hub `h₁` has a `2`-hop path `h₂ --t₁--> d --t₂--> h₁` avoiding `c`, then `c`
    -- profitably deviates to `{(h₁, M)}`!
    have hdev_side : ∀ (h₁ h₂ d : V) (l₁ l₂ : V → ℕ),
        h₁ ≠ h₂ → c ≠ h₁ → c ≠ h₂ → d ≠ h₁ → d ≠ h₂ → d ≠ c →
        (∀ u ∈ S, (commTemporalGraph s).labels s(h₁, u) = {l₁ u} ∧
          (commTemporalGraph s).labels s(h₂, u) = {l₂ u}) →
        (∀ u ∈ S, l₁ u < M ∧ l₂ u < M) →
        l₂ d < l₁ d →
        (∀ u : V, u = h₁ ∨ u = h₂ ∨ u ∈ S) →
        False := by
      intro h₁ h₂ d l₁ l₂ hh hch1 hch2 hdh1 hdh2 hdc hlab' hltM hlt_d hpart
      let a' : Strategy V := {(h₁, M)}
      let s' := Function.update s c a'
      have hlab_other : ∀ {u w : V} {t : ℕ}, u ≠ c → w ≠ c →
          t ∈ (commTemporalGraph s).labels s(u, w) →
          t ∈ (commTemporalGraph s').labels s(u, w) := by
        intro u w t hu hw ht
        rw [mem_commTemporalGraph_labels] at ht ⊢
        exact ⟨ht.1, by simpa [s', Function.update_of_ne hu, Function.update_of_ne hw] using ht.2⟩
      have hlab_h1c : M ∈ (commTemporalGraph s').labels s(h₁, c) := by
        rw [mem_commTemporalGraph_labels]
        exact ⟨hch1.symm, Or.inr (by simp [s', a'])⟩
      have hdS : d ∈ S := by
        rcases hpart d with rfl | rfl | hdS
        · exact absurd rfl hdh1
        · exact absurd rfl hdh2
        · exact hdS
      have hreach' : ∀ w : V, ∃ p : TemporalPath (commTemporalGraph s') w c,
          p.length ≤ if w = c then 0 else if w = h₁ then 1 else if w = h₂ then 3 else 2 := by
        intro w
        by_cases hwc : w = c
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') c
          exact ⟨p, by omega⟩
        by_cases hwh1 : w = h₁
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_h1c
          exact ⟨p, by simp [hp, hwc]⟩
        by_cases hwh2 : w = h₂
        · subst w
          have h1 : l₂ d ∈ (commTemporalGraph s').labels s(h₂, d) :=
            hlab_other hch2.symm hdc (by rw [(hlab' d hdS).2]; simp)
          have h2 : l₁ d ∈ (commTemporalGraph s').labels s(d, h₁) :=
            hlab_other hdc hch1.symm (by rw [Sym2.eq_swap, (hlab' d hdS).1]; simp)
          have hlt2 := (hltM d hdS).1
          let p : TemporalPath (commTemporalGraph s') h₂ c :=
            ⟨⟨[(d, l₂ d), (h₁, l₁ d), (c, M)], rfl, ⟨h1, h2, hlab_h1c, trivial⟩,
              by simp; omega⟩,
              by simp [hdh2.symm, hh.symm, hch2.symm, hdh1, hdc, hch1.symm]⟩
          exact ⟨p, by simp only [hwc, hwh1, ↓reduceIte]; exact le_rfl⟩
        · have hwS : w ∈ S := by
            rcases hpart w with rfl | rfl | hwS
            · exact absurd rfl hwh1
            · exact absurd rfl hwh2
            · exact hwS
          have h1 : l₁ w ∈ (commTemporalGraph s').labels s(w, h₁) :=
            hlab_other hwc hch1.symm (by rw [Sym2.eq_swap, (hlab' w hwS).1]; simp)
          obtain ⟨p, hp⟩ := exists_temporalPath_length_two hwc h1 hlab_h1c (hltM w hwS).1
          exact ⟨p, by simp [hp, hwc, hwh1, hwh2]⟩
      have hle := hne c a'
      rw [inPlayerECost_eq_ofReal (by linarith) (fun w ↦ hconn w c),
        inPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
        ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg (by linarith) _ _),
        inPlayerCost_eq, inPlayerCost_eq] at hle
      have hcard_a' : (s' c).card = 1 := by simp [s', a']
      have hsum_diff : ∑ w : V, (temporalDist (commTemporalGraph s') w c : ℝ) ≤
          ∑ w : V, (temporalDist (commTemporalGraph s) w c : ℝ) + 2 := by
        have hpt : ∀ w : V, (temporalDist (commTemporalGraph s') w c : ℝ) ≤
            (temporalDist (commTemporalGraph s) w c : ℝ) + if w = h₂ then 2 else 0 := by
          intro w
          obtain ⟨p, hp⟩ := hreach' w
          have hdw' := (temporalDist_le_length p).trans hp
          by_cases hwc : w = c
          · subst w; simp [hch2]
          · by_cases hwh1 : w = h₁
            · subst w
              have h1 : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) h₁ c : ℝ) := by
                exact_mod_cast one_le_temporalDist_of_ne (hconn h₁ c) hch1.symm
              simp only [hwc, hh, ↓reduceIte, add_zero] at hdw' ⊢
              have : (temporalDist (commTemporalGraph s') h₁ c : ℝ) ≤ 1 := by exact_mod_cast hdw'
              linarith
            · by_cases hwh2 : w = h₂
              · subst w
                have h1 : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) h₂ c : ℝ) := by
                  exact_mod_cast one_le_temporalDist_of_ne (hconn h₂ c) hch2.symm
                simp only [hwc, hwh1, ↓reduceIte] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') h₂ c : ℝ) ≤ 3 := by exact_mod_cast hdw'
                linarith
              · have hwS : w ∈ S := by
                  rcases hpart w with rfl | rfl | hwS
                  · exact absurd rfl hwh1
                  · exact absurd rfl hwh2
                  · exact hwS
                have hnadj : ¬ (commTemporalGraph s).graph.Adj w c := by
                  rw [hk2m.2]
                  simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at hwS hcS
                  simp [hwS, hcS]
                have h2s : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) w c : ℝ) := by
                  exact_mod_cast two_le_temporalDist_of_not_adj (hconn w c) hwc hnadj
                simp only [hwc, hwh1, hwh2, ↓reduceIte, add_zero] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') w c : ℝ) ≤ 2 := by exact_mod_cast hdw'
                linarith
        have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
        simpa using hsum
      have hcR : (2 : ℝ) ≤ ((s c).card : ℝ) := by exact_mod_cast hc_card
      rw [hcard_a'] at hle
      push_cast at hle
      nlinarith
    have hpart_ab : ∀ u : V, u = a ∨ u = b ∨ u ∈ S := fun u ↦ by
      by_cases hua : u = a
      · exact Or.inl hua
      · by_cases hub : u = b
        · exact Or.inr (Or.inl hub)
        · exact Or.inr (Or.inr (by simp [S, hua, hub]))
    by_cases hc_dba : c = d_ba
    · -- Then `c ≠ d_ab` (since `y d_ba < x d_ba` vs `x d_ab < y d_ab`)!
      have hne_dab : d_ab ≠ c := by intro h; rw [h, hc_dba] at hlt_ab; omega
      exact hdev_side b a d_ab y x hab.symm hcb hca hdab_b hdab_a hne_dab
        (fun u hu ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          exact ⟨(hlab u hu.2.1 hu.2.2).2, (hlab u hu.2.1 hu.2.2).1⟩)
        (fun u hu ↦ ⟨hy_lt_M u hu, hx_lt_M u hu⟩) hlt_ab
        (fun u ↦ by
          rcases hpart_ab u with rfl | rfl | hu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hu))
    · exact hdev_side a b d_ba x y hab hca hcb hdba_a hdba_b (Ne.symm hc_dba)
        (fun u hu ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          exact hlab u hu.2.1 hu.2.2)
        (fun u hu ↦ ⟨hx_lt_M u hu, hy_lt_M u hu⟩) hlt_ba hpart_ab
  · -- Case B: Every `c ∈ S` has `(s c).card ≤ 1`, so some hub `h₁ ∈ {a, b}` owns `k ≥ 2` edges!
    push Not at hside2
    have htot : (commTemporalGraph s).totalLabels = 2 * Fintype.card V - 4 := by
      classical
      rw [(commTemporalGraph s).totalLabels_eq_card_edgeFinset_of_simple hsimp]
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (commTemporalGraph s).graph
      have hdeg : ∀ v : V, (commTemporalGraph s).graph.degree v =
          if v ∈ ({a, b} : Finset V) then Fintype.card V - 2 else 2 := by
        intro v
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        by_cases hv : v ∈ ({a, b} : Finset V)
        · simp only [hv, ↓reduceIte]
          have hset : Set.toFinset ((commTemporalGraph s).graph.neighborSet v) = S := by
            ext w
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, hk2m.2, S, Finset.mem_sdiff,
              Finset.mem_univ, true_and, hv, not_true_eq_false, and_false, or_false]
          rw [hset, hS_card]
        · simp only [hv, ↓reduceIte]
          have hset : Set.toFinset ((commTemporalGraph s).graph.neighborSet v) = {a, b} := by
            ext w
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, hk2m.2, hv, false_and,
              false_or, not_false_eq_true, and_true]
          rw [hset, Finset.card_pair hab]
      have hsum : ∑ v : V, (commTemporalGraph s).graph.degree v = 4 * Fintype.card V - 8 := by
        rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_ite]
        have hf1 : Finset.univ.filter (fun v : V ↦ v ∈ ({a, b} : Finset V)) = {a, b} := by
          ext v; simp
        have hf2 : Finset.univ.filter (fun v : V ↦ v ∉ ({a, b} : Finset V)) = S := by
          ext v; simp [S]
        rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Finset.card_pair hab, hS_card]
        simp only [smul_eq_mul]
        omega
      omega
    have hsum_cards : ∑ v : V, (s v).card = 2 * Fintype.card V - 4 := by
      rw [sum_card_eq_totalLabels_commTemporalGraph hloop hdbl, htot]
    have hsum_split : (s a).card + (s b).card + ∑ c ∈ S, (s c).card = 2 * Fintype.card V - 4 := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset V)) (f := fun v ↦ (s v).card)
      rw [Finset.sum_pair hab] at h1
      change ∑ c ∈ S, (s c).card + ((s a).card + (s b).card) = ∑ v : V, (s v).card at h1
      omega
    have hS_sum_le : ∑ c ∈ S, (s c).card ≤ Fintype.card V - 2 := by
      calc ∑ c ∈ S, (s c).card ≤ ∑ _c ∈ S, 1 := Finset.sum_le_sum fun c hc ↦ by
            have := hside2 c hc; omega
        _ = Fintype.card V - 2 := by simp [hS_card]
    have hhub_ge : 2 ≤ (s a).card ∨ 2 ≤ (s b).card := by omega
    -- Helper: any hub `h₁` owning `≥ 2` edges profitably deviates to `{(h₂, M)}`!
    have hdev_hub : ∀ (h₁ h₂ : V) (l₂ : V → ℕ), h₁ ≠ h₂ → 2 ≤ (s h₁).card →
        (∀ c ∈ S, (commTemporalGraph s).labels s(h₂, c) = {l₂ c}) →
        (∀ c ∈ S, l₂ c < M) →
        (∀ u : V, u = h₁ ∨ u = h₂ ∨ u ∈ S) →
        False := by
      intro h₁ h₂ l₂ hh hk hlab2 hltM hpart
      let a' : Strategy V := {(h₂, M)}
      let s' := Function.update s h₁ a'
      have hlab_other : ∀ {u w : V} {t : ℕ}, u ≠ h₁ → w ≠ h₁ →
          t ∈ (commTemporalGraph s).labels s(u, w) →
          t ∈ (commTemporalGraph s').labels s(u, w) := by
        intro u w t hu hw ht
        rw [mem_commTemporalGraph_labels] at ht ⊢
        exact ⟨ht.1, by simpa [s', Function.update_of_ne hu, Function.update_of_ne hw] using ht.2⟩
      have hlab_h2h1 : M ∈ (commTemporalGraph s').labels s(h₂, h₁) := by
        rw [mem_commTemporalGraph_labels]
        exact ⟨hh.symm, Or.inr (by simp [s', a'])⟩
      -- Every `c ∈ S` whose edge `(c, h₁)` was owned by `c` STILL has `dist_s'(c, h₁) = 1`;
      -- every other `c ∈ S` (at most `|s h₁|` of them!) has 2-hop path `c --l₂ c--> h₂ --M--> h₁`;
      -- and `h₂ → h₁` drops from `2` to `1`!
      let ownedByH1 : Finset V := (s h₁).image Prod.fst
      have howned_card : ownedByH1.card ≤ (s h₁).card := Finset.card_image_le
      have hreach' : ∀ w : V, ∃ p : TemporalPath (commTemporalGraph s') w h₁,
          p.length ≤ if w = h₁ then 0 else if w = h₂ then 1
            else if w ∈ ownedByH1 then 2 else 1 := by
        intro w
        by_cases hwh1 : w = h₁
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') h₁
          exact ⟨p, by omega⟩
        by_cases hwh2 : w = h₂
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_h2h1
          exact ⟨p, by simp [hp, hwh1]⟩
        have hwS : w ∈ S := by
          rcases hpart w with rfl | rfl | hwS
          · exact absurd rfl hwh1
          · exact absurd rfl hwh2
          · exact hwS
        by_cases hown : w ∈ ownedByH1
        · -- 2-hop path `w --l₂ w--> h₂ --M--> h₁`!
          have h1 : l₂ w ∈ (commTemporalGraph s').labels s(w, h₂) :=
            hlab_other hwh1 hh.symm (by rw [Sym2.eq_swap, hlab2 w hwS]; simp)
          obtain ⟨p, hp⟩ := exists_temporalPath_length_two hwh1 h1 hlab_h2h1 (hltM w hwS)
          exact ⟨p, by simp [hp, hwh1, hwh2, hown]⟩
        · -- `w` is adjacent to `h₁` in `s`, and `h₁` did NOT buy `w`, so `w` bought `(h₁, t)`!
          have hadj_wh1 : (commTemporalGraph s).graph.Adj w h₁ := by
            rw [hk2m.2]
            have h1in : h₁ ∈ ({a, b} : Finset V) := by
              by_contra hnot
              have hsub2 : ({a, b} : Finset V) ⊆ {h₂} := fun z hz ↦ by
                rcases hpart z with rfl | rfl | hzS
                · exact absurd hz hnot
                · exact Finset.mem_singleton_self _
                · exact absurd hz (Finset.mem_sdiff.mp hzS).2
              have hcard_le : ({a, b} : Finset V).card ≤ 1 := by
                simpa using Finset.card_le_card hsub2
              rw [Finset.card_pair hab] at hcard_le; omega
            have hwnot : w ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hwS).2
            exact Or.inr ⟨h1in, hwnot⟩
          obtain ⟨_, t, hmem_w | hmem_h1⟩ := (commTemporalGraph_adj s).mp hadj_wh1
          · have ht' : t ∈ (commTemporalGraph s').labels s(w, h₁) := by
              rw [mem_commTemporalGraph_labels]
              exact ⟨hwh1, Or.inl (by simp [s', hwh1, hmem_w])⟩
            obtain ⟨p, hp⟩ := exists_temporalPath_length_one ht'
            exact ⟨p, by simp [hp, hwh1, hwh2, hown]⟩
          · exact absurd (Finset.mem_image.mpr ⟨(w, t), hmem_h1, rfl⟩) hown
      have hle := hne h₁ a'
      rw [inPlayerECost_eq_ofReal (by linarith) (fun w ↦ hconn w h₁),
        inPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
        ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg (by linarith) _ _),
        inPlayerCost_eq, inPlayerCost_eq] at hle
      have hcard_a' : (s' h₁).card = 1 := by simp [s', a']
      have hsum_diff : ∑ w : V, (temporalDist (commTemporalGraph s') w h₁ : ℝ) ≤
          ∑ w : V, (temporalDist (commTemporalGraph s) w h₁ : ℝ) + ((s h₁).card : ℝ) := by
        have hpt : ∀ w : V, (temporalDist (commTemporalGraph s') w h₁ : ℝ) ≤
            (temporalDist (commTemporalGraph s) w h₁ : ℝ) +
              if w ∈ ownedByH1 then 1 else 0 := by
          intro w
          obtain ⟨p, hp⟩ := hreach' w
          have hdw' := (temporalDist_le_length p).trans hp
          by_cases hwh1 : w = h₁
          · subst w
            have : (0 : ℝ) ≤ if h₁ ∈ ownedByH1 then 1 else 0 := by split_ifs <;> norm_num
            simp [this]
          · have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) w h₁ : ℝ) := by
              exact_mod_cast one_le_temporalDist_of_ne (hconn w h₁) hwh1
            by_cases hwh2 : w = h₂
            · subst w
              simp only [hwh1, ↓reduceIte] at hdw'
              have : (temporalDist (commTemporalGraph s') h₂ h₁ : ℝ) ≤ 1 := by exact_mod_cast hdw'
              have : (0 : ℝ) ≤ if h₂ ∈ ownedByH1 then 1 else 0 := by split_ifs <;> norm_num
              linarith
            · by_cases hown : w ∈ ownedByH1
              · simp only [hwh1, hwh2, hown, ↓reduceIte] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') w h₁ : ℝ) ≤ 2 := by exact_mod_cast hdw'
                linarith
              · simp only [hwh1, hwh2, hown, ↓reduceIte, add_zero] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') w h₁ : ℝ) ≤ 1 := by exact_mod_cast hdw'
                linarith
        have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
        rw [Finset.sum_add_distrib] at hsum
        have hcard_sum : (∑ w : V, if w ∈ ownedByH1 then (1 : ℝ) else 0) =
            (ownedByH1.card : ℝ) := by
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hownR : (ownedByH1.card : ℝ) ≤ ((s h₁).card : ℝ) := by exact_mod_cast howned_card
        linarith
      have hkR : (2 : ℝ) ≤ ((s h₁).card : ℝ) := by exact_mod_cast hk
      rw [hcard_a'] at hle
      push_cast at hle
      nlinarith
    have hpart_ab : ∀ u : V, u = a ∨ u = b ∨ u ∈ S := fun u ↦ by
      by_cases hua : u = a
      · exact Or.inl hua
      · by_cases hub : u = b
        · exact Or.inr (Or.inl hub)
        · exact Or.inr (Or.inr (by simp [S, hua, hub]))
    rcases hhub_ge with ha2 | hb2
    · exact hdev_hub a b y hab ha2
        (fun c hc ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact (hlab c hc.2.1 hc.2.2).2) hy_lt_M hpart_ab
    · exact hdev_hub b a x hab.symm hb2
        (fun c hc ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact (hlab c hc.2.1 hc.2.2).1) hx_lt_M
        (fun u ↦ by
          rcases hpart_ab u with rfl | rfl | hu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hu))

/-- **Universal Refutation under out-reachability `c⁺` (`main.tex:389, 363`)**: for EVERY
`n ≥ 7`, `α > 4`, and ANY profile `s` whose communication graph is `K_{2, n-2}` with diameter `≤ 2`
(under ANY simple labelling and ANY edge ownership), `s` is NOT an out-Nash equilibrium! -/
theorem not_isOutNash_of_k2m_diam_le_two {α : ℝ} (hα : 4 < α) (hn : 7 ≤ Fintype.card V)
    {s : Profile V} {a b : V} (hk2m : IsK2mGraph (commTemporalGraph s).graph a b)
    (hdiam : ∀ u v : V, temporalDist (commTemporalGraph s) u v ≤ 2) :
    ¬ IsOutNash α s := by
  intro hne
  have hconn := hne.temporallyConnected
  have hloop := hne.noSelfLoops (by linarith)
  have hdbl := hne.noDoubleBought (by linarith)
  have hsimp := hne.isSimpleLabelling (by linarith)
  have hab : a ≠ b := hk2m.1
  obtain ⟨x, y, hlab, hord, _, _⟩ := k2m_diam_le_two_labels hk2m hconn hsimp hdiam
  let S : Finset V := Finset.univ \ {a, b}
  have hS_card : S.card = Fintype.card V - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset V))
    rw [Finset.card_pair hab, Finset.card_univ] at h1
    change S.card + 2 = Fintype.card V at h1
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- Minimum `x`-vertex `cMin` and minimum `y`-vertex `cMax` on `S`.
  obtain ⟨cMin, hcMin_S, hcMin_le⟩ := Finset.exists_min_image S x hS_ne
  obtain ⟨cMax, hcMax_S, hcMax_le⟩ := Finset.exists_min_image S y hS_ne
  have hx_pos : ∀ c ∈ S, c ≠ cMin → 0 < x c := fun c hc hne_min ↦ by
    have hc_ne : c ≠ a ∧ c ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hc; exact hc.2
    have hm_ne : cMin ≠ a ∧ cMin ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcMin_S
      exact hcMin_S.2
    have hle := hcMin_le c hc
    have hlt := hord cMin c hm_ne.1 hm_ne.2 hc_ne.1 hc_ne.2 hne_min.symm
    omega
  have hy_pos : ∀ c ∈ S, c ≠ cMax → 0 < y c := fun c hc hne_max ↦ by
    have hc_ne : c ≠ a ∧ c ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hc; exact hc.2
    have hm_ne : cMax ≠ a ∧ cMax ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcMax_S
      exact hcMax_S.2
    have hle := hcMax_le c hc
    have hlt := hord cMax c hm_ne.1 hm_ne.2 hc_ne.1 hc_ne.2 hne_max.symm
    omega
  have hpart_ab : ∀ u : V, u = a ∨ u = b ∨ u ∈ S := fun u ↦ by
    by_cases hua : u = a
    · exact Or.inl hua
    · by_cases hub : u = b
      · exact Or.inr (Or.inl hub)
      · exact Or.inr (Or.inr (by simp [S, hua, hub]))
  -- Case A: Some side vertex `c ∈ S` owns `≥ 2` edges (`|s c| ≥ 2`).
  by_cases hside2 : ∃ c ∈ S, 2 ≤ (s c).card
  · rcases hside2 with ⟨c, hcS, hc_card⟩
    have hca : c ≠ a := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcS
      exact hcS.2.1
    have hcb : c ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcS
      exact hcS.2.2
    -- Helper: if there is a bridge `j ∈ S \ {c, cMin'}` with `0 < l₁ j < l₂ j < l₂ cMin'`, then
    -- `c` playing `{(h₁, 0)}` increases distance by `≤ 4 < α`!
    have hdev_side : ∀ (h₁ h₂ cZero j : V) (l₁ l₂ : V → ℕ),
        h₁ ≠ h₂ → c ≠ h₁ → c ≠ h₂ → cZero ∈ S → j ∈ S → j ≠ c → j ≠ cZero →
        (∀ u ∈ S, (commTemporalGraph s).labels s(h₁, u) = {l₁ u} ∧
          (commTemporalGraph s).labels s(h₂, u) = {l₂ u}) →
        (∀ u ∈ S, u ≠ cZero → 0 < l₁ u) →
        0 < l₁ j → l₁ j < l₂ j → l₂ j < l₂ cZero →
        (∀ u : V, u = h₁ ∨ u = h₂ ∨ u ∈ S) →
        False := by
      intro h₁ h₂ cZero j l₁ l₂ hh hch1 hch2 hcZ hjS hjc hjZ hlab' hl1_pos hj_pos hj_lt hj_ltZ hpart
      let a' : Strategy V := {(h₁, 0)}
      let s' := Function.update s c a'
      have hlab_other : ∀ {u w : V} {t : ℕ}, u ≠ c → w ≠ c →
          t ∈ (commTemporalGraph s).labels s(u, w) →
          t ∈ (commTemporalGraph s').labels s(u, w) := by
        intro u w t hu hw ht
        rw [mem_commTemporalGraph_labels] at ht ⊢
        exact ⟨ht.1, by simpa [s', Function.update_of_ne hu, Function.update_of_ne hw] using ht.2⟩
      have hlab_ch1 : 0 ∈ (commTemporalGraph s').labels s(c, h₁) := by
        rw [mem_commTemporalGraph_labels]
        exact ⟨hch1, Or.inl (by simp [s', a'])⟩
      have hj_h1 : j ≠ h₁ := fun h ↦ by
        have hnot := (Finset.mem_sdiff.mp hjS).2
        have h1in : h₁ ∈ ({a, b} : Finset V) := by
          by_contra h1n
          have hsub : ({a, b} : Finset V) ⊆ {h₂} := fun z hz ↦ by
            rcases hpart z with rfl | rfl | hzS
            · exact absurd hz h1n
            · exact Finset.mem_singleton_self _
            · exact absurd hz (Finset.mem_sdiff.mp hzS).2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; simp at this
        exact hnot (h ▸ h1in)
      have hj_h2 : j ≠ h₂ := fun h ↦ by
        have hnot := (Finset.mem_sdiff.mp hjS).2
        have h2in : h₂ ∈ ({a, b} : Finset V) := by
          by_contra h2n
          have hsub : ({a, b} : Finset V) ⊆ {h₁} := fun z hz ↦ by
            rcases hpart z with rfl | rfl | hzS
            · exact Finset.mem_singleton_self _
            · exact absurd hz h2n
            · exact absurd hz (Finset.mem_sdiff.mp hzS).2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; simp at this
        exact hnot (h ▸ h2in)
      have hcZ_h1 : cZero ≠ h₁ := fun h ↦ by
        have hnot := (Finset.mem_sdiff.mp hcZ).2
        have h1in : h₁ ∈ ({a, b} : Finset V) := by
          by_contra h1n
          have hsub : ({a, b} : Finset V) ⊆ {h₂} := fun z hz ↦ by
            rcases hpart z with rfl | rfl | hzS
            · exact absurd hz h1n
            · exact Finset.mem_singleton_self _
            · exact absurd hz (Finset.mem_sdiff.mp hzS).2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; simp at this
        exact hnot (h ▸ h1in)
      have hcZ_h2 : cZero ≠ h₂ := fun h ↦ by
        have hnot := (Finset.mem_sdiff.mp hcZ).2
        have h2in : h₂ ∈ ({a, b} : Finset V) := by
          by_contra h2n
          have hsub : ({a, b} : Finset V) ⊆ {h₁} := fun z hz ↦ by
            rcases hpart z with rfl | rfl | hzS
            · exact Finset.mem_singleton_self _
            · exact absurd hz h2n
            · exact absurd hz (Finset.mem_sdiff.mp hzS).2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; simp at this
        exact hnot (h ▸ h2in)
      have hreach' : ∀ w : V, ∃ p : TemporalPath (commTemporalGraph s') c w,
          p.length ≤ if w = c then 0 else if w = h₁ then 1 else if w = h₂ then 3
            else if w = cZero then 4 else 2 := by
        intro w
        by_cases hwc : w = c
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') c
          exact ⟨p, by omega⟩
        by_cases hwh1 : w = h₁
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_ch1
          exact ⟨p, by simp [hp, hwc]⟩
        by_cases hwh2 : w = h₂
        · subst w
          have h1 : l₁ j ∈ (commTemporalGraph s').labels s(h₁, j) :=
            hlab_other hch1.symm hjc (by rw [(hlab' j hjS).1]; simp)
          have h2 : l₂ j ∈ (commTemporalGraph s').labels s(j, h₂) :=
            hlab_other hjc hch2.symm (by rw [Sym2.eq_swap, (hlab' j hjS).2]; simp)
          let p : TemporalPath (commTemporalGraph s') c h₂ :=
            ⟨⟨[(h₁, 0), (j, l₁ j), (h₂, l₂ j)], rfl, ⟨hlab_ch1, h1, h2, trivial⟩,
              by simp; omega⟩,
              by simp [hch1, hjc.symm, hch2, hj_h1.symm, hh, hj_h2]⟩
          exact ⟨p, by simp only [hwc, hwh1, ↓reduceIte]; exact le_rfl⟩
        by_cases hwZ : w = cZero
        · subst w
          have h1 : l₁ j ∈ (commTemporalGraph s').labels s(h₁, j) :=
            hlab_other hch1.symm hjc (by rw [(hlab' j hjS).1]; simp)
          have h2 : l₂ j ∈ (commTemporalGraph s').labels s(j, h₂) :=
            hlab_other hjc hch2.symm (by rw [Sym2.eq_swap, (hlab' j hjS).2]; simp)
          have h3 : l₂ cZero ∈ (commTemporalGraph s').labels s(h₂, cZero) :=
            hlab_other hch2.symm hwc (by rw [(hlab' cZero hcZ).2]; simp)
          let p : TemporalPath (commTemporalGraph s') c cZero :=
            ⟨⟨[(h₁, 0), (j, l₁ j), (h₂, l₂ j), (cZero, l₂ cZero)], rfl,
              ⟨hlab_ch1, h1, h2, h3, trivial⟩,
              by simp; omega⟩,
              by simp [hch1, hjc.symm, hch2, Ne.symm hwc, hj_h1.symm, hh, hcZ_h1.symm,
                hj_h2, hjZ, hcZ_h2.symm]⟩
          exact ⟨p, by simp only [hwc, hwh1, hwh2, ↓reduceIte]; exact le_rfl⟩
        · have hwS : w ∈ S := by
            rcases hpart w with rfl | rfl | hwS
            · exact absurd rfl hwh1
            · exact absurd rfl hwh2
            · exact hwS
          have h1 : l₁ w ∈ (commTemporalGraph s').labels s(h₁, w) :=
            hlab_other hch1.symm hwc (by rw [(hlab' w hwS).1]; simp)
          obtain ⟨p, hp⟩ :=
            exists_temporalPath_length_two (Ne.symm hwc) hlab_ch1 h1 (hl1_pos w hwS hwZ)
          exact ⟨p, by simp [hp, hwc, hwh1, hwh2, hwZ]⟩
      have hle := hne c a'
      rw [outPlayerECost_eq_ofReal (by linarith) (hconn c),
        outPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
        ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg (by linarith) _ _),
        outPlayerCost_eq, outPlayerCost_eq] at hle
      have hcard_a' : (s' c).card = 1 := by simp [s', a']
      have hsum_diff : ∑ w : V, (temporalDist (commTemporalGraph s') c w : ℝ) ≤
          ∑ w : V, (temporalDist (commTemporalGraph s) c w : ℝ) + 4 := by
        have hpt : ∀ w : V, (temporalDist (commTemporalGraph s') c w : ℝ) ≤
            (temporalDist (commTemporalGraph s) c w : ℝ) +
              (if w = h₂ then 2 else 0) + (if w = cZero then 2 else 0) := by
          intro w
          obtain ⟨p, hp⟩ := hreach' w
          have hdw' := (temporalDist_le_length p).trans hp
          by_cases hwc : w = c
          · subst w
            have : (0 : ℝ) ≤ (if c = h₂ then 2 else 0) + (if c = cZero then 2 else 0) := by
              split_ifs <;> norm_num
            simp; linarith
          · by_cases hwh1 : w = h₁
            · subst w
              have h1 : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) c h₁ : ℝ) := by
                exact_mod_cast one_le_temporalDist_of_ne (hconn c h₁) hch1
              simp only [hwc, ↓reduceIte] at hdw'
              have : (temporalDist (commTemporalGraph s') c h₁ : ℝ) ≤ 1 := by exact_mod_cast hdw'
              have : (0 : ℝ) ≤ (if h₁ = h₂ then 2 else 0) + (if h₁ = cZero then 2 else 0) := by
                split_ifs <;> norm_num
              linarith
            · by_cases hwh2 : w = h₂
              · subst w
                have h1 : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) c h₂ : ℝ) := by
                  exact_mod_cast one_le_temporalDist_of_ne (hconn c h₂) hch2
                simp only [hwc, hwh1, ↓reduceIte] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') c h₂ : ℝ) ≤ 3 := by exact_mod_cast hdw'
                have : (0 : ℝ) ≤ if h₂ = cZero then 2 else 0 := by split_ifs <;> norm_num
                linarith
              · have hwS : w ∈ S := by
                  rcases hpart w with rfl | rfl | hwS
                  · exact absurd rfl hwh1
                  · exact absurd rfl hwh2
                  · exact hwS
                have hnadj : ¬ (commTemporalGraph s).graph.Adj c w := by
                  rw [hk2m.2]
                  simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at hwS hcS
                  simp [hwS, hcS]
                have h2s : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) c w : ℝ) := by
                  exact_mod_cast two_le_temporalDist_of_not_adj (hconn c w) (Ne.symm hwc) hnadj
                by_cases hwZ : w = cZero
                · subst w
                  simp only [hwc, hwh1, hwh2, ↓reduceIte] at hdw' ⊢
                  have : (temporalDist (commTemporalGraph s') c cZero : ℝ) ≤ 4 := by
                    exact_mod_cast hdw'
                  linarith
                · simp only [hwc, hwh1, hwh2, hwZ, ↓reduceIte, add_zero] at hdw' ⊢
                  have : (temporalDist (commTemporalGraph s') c w : ℝ) ≤ 2 := by exact_mod_cast hdw'
                  linarith
        have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq'] at hsum
        simp only [Finset.mem_univ, ↓reduceIte] at hsum
        linarith
      have hcR : (2 : ℝ) ≤ ((s c).card : ℝ) := by exact_mod_cast hc_card
      rw [hcard_a'] at hle
      push_cast at hle
      nlinarith
    -- Pick an interior vertex `j ∈ S \ {c, cMin, cMax}` with `x j ≠ y j`!
    -- Since `|S| = n - 2 ≥ 5`, `|S \ {c, cMin, cMax}| ≥ 5 - 3 = 2`, and at most `1` vertex in `S`
    -- can satisfy `x u = y u` (because `x` increases while `y` decreases)!
    let T : Finset V := S \ {c, cMin, cMax}
    have hT_ge2 : 2 ≤ T.card := by
      have h3 : ({c, cMin, cMax} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hsub := Finset.card_sdiff_add_card_inter S ({c, cMin, cMax} : Finset V)
      have hinter : (S ∩ {c, cMin, cMax}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans h3
      change T.card + (S ∩ {c, cMin, cMax}).card = S.card at hsub
      omega
    obtain ⟨j₁, hj₁T, j₂, hj₂T, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hneq_xy : x j₁ ≠ y j₁ ∨ x j₂ ≠ y j₂ := by
      by_contra hboth
      push Not at hboth
      have hj1S : j₁ ∈ S := (Finset.mem_sdiff.mp hj₁T).1
      have hj2S : j₂ ∈ S := (Finset.mem_sdiff.mp hj₂T).1
      have h1_ne : j₁ ≠ a ∧ j₁ ≠ b := by
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj1S
        exact hj1S.2
      have h2_ne : j₂ ≠ a ∧ j₂ ≠ b := by
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj2S
        exact hj2S.2
      have ho := hord j₁ j₂ h1_ne.1 h1_ne.2 h2_ne.1 h2_ne.2 hj12
      omega
    obtain ⟨j, hjT, hj_ne_xy⟩ : ∃ j ∈ T, x j ≠ y j := by
      rcases hneq_xy with h1 | h2
      · exact ⟨j₁, hj₁T, h1⟩
      · exact ⟨j₂, hj₂T, h2⟩
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hjT).1
    have hj_not : j ≠ c ∧ j ≠ cMin ∧ j ≠ cMax := by
      have hm := (Finset.mem_sdiff.mp hjT).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2⟩
    have hj_ab : j ≠ a ∧ j ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hjS; exact hjS.2
    have hmin_ab : cMin ≠ a ∧ cMin ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcMin_S
      exact hcMin_S.2
    have hmax_ab : cMax ≠ a ∧ cMax ≠ b := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcMax_S
      exact hcMax_S.2
    rcases lt_or_gt_of_ne hj_ne_xy with hlt | hgt
    · -- `x j < y j`, and `j ≠ cMin` implies `x cMin < x j`, hence `y j < y cMin`!
      have hy_lt : y j < y cMin := by
        have hle := hcMin_le j hjS
        have ho := hord cMin j hmin_ab.1 hmin_ab.2 hj_ab.1 hj_ab.2 hj_not.2.1.symm
        omega
      exact hdev_side a b cMin j x y hab hca hcb hcMin_S hjS hj_not.1 hj_not.2.1
        (fun u hu ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          exact hlab u hu.2.1 hu.2.2)
        hx_pos (hx_pos j hjS hj_not.2.1) hlt hy_lt hpart_ab
    · -- `y j < x j`, and `j ≠ cMax` implies `y cMax < y j`, hence `x j < x cMax`!
      have hx_lt : x j < x cMax := by
        have hle := hcMax_le j hjS
        have ho := hord cMax j hmax_ab.1 hmax_ab.2 hj_ab.1 hj_ab.2 hj_not.2.2.symm
        omega
      exact hdev_side b a cMax j y x hab.symm hcb hca hcMax_S hjS hj_not.1 hj_not.2.2
        (fun u hu ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          exact ⟨(hlab u hu.2.1 hu.2.2).2, (hlab u hu.2.1 hu.2.2).1⟩)
        hy_pos (hy_pos j hjS hj_not.2.2) hgt hx_lt
        (fun u ↦ by
          rcases hpart_ab u with rfl | rfl | hu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hu))
  · -- Case B: Every `c ∈ S` has `(s c).card ≤ 1`, so some hub `h₁ ∈ {a, b}` owns `k ≥ 3` edges!
    push Not at hside2
    have htot : (commTemporalGraph s).totalLabels = 2 * Fintype.card V - 4 := by
      classical
      rw [(commTemporalGraph s).totalLabels_eq_card_edgeFinset_of_simple hsimp]
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (commTemporalGraph s).graph
      have hdeg : ∀ v : V, (commTemporalGraph s).graph.degree v =
          if v ∈ ({a, b} : Finset V) then Fintype.card V - 2 else 2 := by
        intro v
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        by_cases hv : v ∈ ({a, b} : Finset V)
        · simp only [hv, ↓reduceIte]
          have hset : Set.toFinset ((commTemporalGraph s).graph.neighborSet v) = S := by
            ext w
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, hk2m.2, S, Finset.mem_sdiff,
              Finset.mem_univ, true_and, hv, not_true_eq_false, and_false, or_false]
          rw [hset, hS_card]
        · simp only [hv, ↓reduceIte]
          have hset : Set.toFinset ((commTemporalGraph s).graph.neighborSet v) = {a, b} := by
            ext w
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, hk2m.2, hv, false_and,
              false_or, not_false_eq_true, and_true]
          rw [hset, Finset.card_pair hab]
      have hsum : ∑ v : V, (commTemporalGraph s).graph.degree v = 4 * Fintype.card V - 8 := by
        rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_ite]
        have hf1 : Finset.univ.filter (fun v : V ↦ v ∈ ({a, b} : Finset V)) = {a, b} := by
          ext v; simp
        have hf2 : Finset.univ.filter (fun v : V ↦ v ∉ ({a, b} : Finset V)) = S := by
          ext v; simp [S]
        rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Finset.card_pair hab, hS_card]
        simp only [smul_eq_mul]; omega
      omega
    have hsum_cards : ∑ v : V, (s v).card = 2 * Fintype.card V - 4 := by
      rw [sum_card_eq_totalLabels_commTemporalGraph hloop hdbl, htot]
    have hsum_split : (s a).card + (s b).card + ∑ c ∈ S, (s c).card = 2 * Fintype.card V - 4 := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset V)) (f := fun v ↦ (s v).card)
      rw [Finset.sum_pair hab] at h1
      change ∑ c ∈ S, (s c).card + ((s a).card + (s b).card) = ∑ v : V, (s v).card at h1
      omega
    have hS_sum_le : ∑ c ∈ S, (s c).card ≤ Fintype.card V - 2 := by
      calc ∑ c ∈ S, (s c).card ≤ ∑ _c ∈ S, 1 := Finset.sum_le_sum fun c hc ↦ by
            have := hside2 c hc; omega
        _ = Fintype.card V - 2 := by simp [hS_card]
    have hhub_ge3 : 3 ≤ (s a).card ∨ 3 ≤ (s b).card := by omega
    -- Helper: any hub `h₁` owning `k ≥ 3` edges deviates to `{(h₂, 0), (cZero, 0)}` (saving
    -- `(k - 2) * α > 2 * (k - 2) ≥ k - 1`, while increasing distance by at most `k - 1`)!
    have hdev_hub : ∀ (h₁ h₂ cZero : V) (l₂ : V → ℕ), h₁ ≠ h₂ → cZero ∈ S → 3 ≤ (s h₁).card →
        (∀ c ∈ S, (commTemporalGraph s).labels s(h₂, c) = {l₂ c}) →
        (∀ c ∈ S, c ≠ cZero → 0 < l₂ c) →
        (∀ u : V, u = h₁ ∨ u = h₂ ∨ u ∈ S) →
        False := by
      intro h₁ h₂ cZero l₂ hh hcZ hk hlab2 hl2_pos hpart
      let a' : Strategy V := {(h₂, 0), (cZero, 0)}
      let s' := Function.update s h₁ a'
      have hlab_other : ∀ {u w : V} {t : ℕ}, u ≠ h₁ → w ≠ h₁ →
          t ∈ (commTemporalGraph s).labels s(u, w) →
          t ∈ (commTemporalGraph s').labels s(u, w) := by
        intro u w t hu hw ht
        rw [mem_commTemporalGraph_labels] at ht ⊢
        exact ⟨ht.1, by simpa [s', Function.update_of_ne hu, Function.update_of_ne hw] using ht.2⟩
      have h1in : h₁ ∈ ({a, b} : Finset V) := by
        by_contra h1n
        have hsub : ({a, b} : Finset V) ⊆ {h₂} := fun z hz ↦ by
          rcases hpart z with rfl | rfl | hzS
          · exact absurd hz h1n
          · exact Finset.mem_singleton_self _
          · exact absurd hz (Finset.mem_sdiff.mp hzS).2
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; simp at this
      have hcZ_h1 : cZero ≠ h₁ := fun h ↦ (Finset.mem_sdiff.mp hcZ).2 (h ▸ h1in)
      have hlab_h1h2 : 0 ∈ (commTemporalGraph s').labels s(h₁, h₂) := by
        rw [mem_commTemporalGraph_labels]; exact ⟨hh, Or.inl (by simp [s', a'])⟩
      have hlab_h1Z : 0 ∈ (commTemporalGraph s').labels s(h₁, cZero) := by
        rw [mem_commTemporalGraph_labels]; exact ⟨hcZ_h1.symm, Or.inl (by simp [s', a'])⟩
      let ownedByH1 : Finset V := (s h₁).image Prod.fst
      have howned_card : ownedByH1.card ≤ (s h₁).card := Finset.card_image_le
      have hreach' : ∀ w : V, ∃ p : TemporalPath (commTemporalGraph s') h₁ w,
          p.length ≤ if w = h₁ then 0 else if w = h₂ ∨ w = cZero then 1
            else if w ∈ ownedByH1 then 2 else 1 := by
        intro w
        by_cases hwh1 : w = h₁
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') h₁
          exact ⟨p, by omega⟩
        by_cases hwh2 : w = h₂
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_h1h2
          exact ⟨p, by simp [hp, hwh1]⟩
        by_cases hwZ : w = cZero
        · subst w
          obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_h1Z
          exact ⟨p, by simp [hp, hwh1]⟩
        have hwS : w ∈ S := by
          rcases hpart w with rfl | rfl | hwS
          · exact absurd rfl hwh1
          · exact absurd rfl hwh2
          · exact hwS
        by_cases hown : w ∈ ownedByH1
        · have h1 : l₂ w ∈ (commTemporalGraph s').labels s(h₂, w) :=
            hlab_other hh.symm hwh1 (by rw [hlab2 w hwS]; simp)
          obtain ⟨p, hp⟩ :=
            exists_temporalPath_length_two (Ne.symm hwh1) hlab_h1h2 h1 (hl2_pos w hwS hwZ)
          exact ⟨p, by simp [hp, hwh1, hwh2, hwZ, hown]⟩
        · have hadj_h1w : (commTemporalGraph s).graph.Adj h₁ w := by
            rw [hk2m.2]
            exact Or.inl ⟨h1in, (Finset.mem_sdiff.mp hwS).2⟩
          obtain ⟨_, t, hmem_h1 | hmem_w⟩ := (commTemporalGraph_adj s).mp hadj_h1w
          · exact absurd (Finset.mem_image.mpr ⟨(w, t), hmem_h1, rfl⟩) hown
          · have ht' : t ∈ (commTemporalGraph s').labels s(h₁, w) := by
              rw [mem_commTemporalGraph_labels]
              exact ⟨Ne.symm hwh1, Or.inr (by simp [s', hwh1, hmem_w])⟩
            obtain ⟨p, hp⟩ := exists_temporalPath_length_one ht'
            exact ⟨p, by simp [hp, hwh1, hwh2, hwZ, hown]⟩
      have hle := hne h₁ a'
      rw [outPlayerECost_eq_ofReal (by linarith) (hconn h₁),
        outPlayerECost_eq_ofReal (by linarith) (fun w ↦ ⟨(hreach' w).choose⟩),
        ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg (by linarith) _ _),
        outPlayerCost_eq, outPlayerCost_eq] at hle
      have hcard_a' : (s' h₁).card ≤ 2 := by
        simp only [s', Function.update_self, a']
        exact Finset.card_le_two
      have hsum_diff : ∑ w : V, (temporalDist (commTemporalGraph s') h₁ w : ℝ) ≤
          ∑ w : V, (temporalDist (commTemporalGraph s) h₁ w : ℝ) + ((s h₁).card : ℝ) := by
        have hpt : ∀ w : V, (temporalDist (commTemporalGraph s') h₁ w : ℝ) ≤
            (temporalDist (commTemporalGraph s) h₁ w : ℝ) +
              if w ∈ ownedByH1 then 1 else 0 := by
          intro w
          obtain ⟨p, hp⟩ := hreach' w
          have hdw' := (temporalDist_le_length p).trans hp
          by_cases hwh1 : w = h₁
          · subst w
            have : (0 : ℝ) ≤ if h₁ ∈ ownedByH1 then 1 else 0 := by split_ifs <;> norm_num
            simp [this]
          · have h1s : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) h₁ w : ℝ) := by
              exact_mod_cast one_le_temporalDist_of_ne (hconn h₁ w) (Ne.symm hwh1)
            by_cases h1 : w = h₂ ∨ w = cZero
            · simp only [hwh1, h1, ↓reduceIte] at hdw'
              have : (temporalDist (commTemporalGraph s') h₁ w : ℝ) ≤ 1 := by exact_mod_cast hdw'
              have : (0 : ℝ) ≤ if w ∈ ownedByH1 then 1 else 0 := by split_ifs <;> norm_num
              linarith
            · by_cases hown : w ∈ ownedByH1
              · simp only [hwh1, h1, hown, ↓reduceIte] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') h₁ w : ℝ) ≤ 2 := by exact_mod_cast hdw'
                linarith
              · simp only [hwh1, h1, hown, ↓reduceIte, add_zero] at hdw' ⊢
                have : (temporalDist (commTemporalGraph s') h₁ w : ℝ) ≤ 1 := by exact_mod_cast hdw'
                linarith
        have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
        rw [Finset.sum_add_distrib] at hsum
        have hcard_sum : (∑ w : V, if w ∈ ownedByH1 then (1 : ℝ) else 0) =
            (ownedByH1.card : ℝ) := by
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hownR : (ownedByH1.card : ℝ) ≤ ((s h₁).card : ℝ) := by exact_mod_cast howned_card
        linarith
      have hkR : (3 : ℝ) ≤ ((s h₁).card : ℝ) := by exact_mod_cast hk
      have haR : ((s' h₁).card : ℝ) ≤ 2 := by exact_mod_cast hcard_a'
      nlinarith
    rcases hhub_ge3 with ha3 | hb3
    · exact hdev_hub a b cMax y hab hcMax_S ha3
        (fun c hc ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact (hlab c hc.2.1 hc.2.2).2) hy_pos hpart_ab
    · exact hdev_hub b a cMin x hab.symm hcMin_S hb3
        (fun c hc ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact (hlab c hc.2.1 hc.2.2).1) hx_pos
        (fun u ↦ by
          rcases hpart_ab u with rfl | rfl | hu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hu))

end UniversalK2mRefutation

end Papers.arxiv_2603_15176
