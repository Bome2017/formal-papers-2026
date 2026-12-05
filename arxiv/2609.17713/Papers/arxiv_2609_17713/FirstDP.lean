module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.WithBot
public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profit-Indexed Dynamic Program for the Colored Knapsack Problem

This module formalizes Section 4 of Ciccarelli and Furini (`arXiv:2609.17713v1`), developing the
item-by-item profit-indexed dynamic program ($\mathrm{DP}_1^p$) and proving its exactness and
optimal solution recovery under standard Lean axioms.

## Main declarations

- `ColoredKnapsack.firstDPSigma`, `ColoredKnapsack.currentColorCount`,
  `ColoredKnapsack.resetColorCount`: dominant-color increment $\sigma(a', d)$ and current-color
  item counter $k_{\kappa_i}(S)$.
- `ColoredKnapsack.firstDPStates`, `ColoredKnapsack.firstDPExact`, `ColoredKnapsack.firstDPTable`,
  `ColoredKnapsack.firstDPFeasibleProfits`, `ColoredKnapsack.firstDPOpt`,
  `ColoredKnapsack.firstDPSolution`: exact minimum-weight recurrence $g(i, t, d, a, z)$, dynamic
  programming table, optimal objective value, and optimal solution
  recovery (Algorithm 4.1 `\label{alg:firstDP-fptas}`).
- `ColoredKnapsack.firstDPTable_eq_firstDPExact`, `ColoredKnapsack.firstDP_opt_eq`,
  `ColoredKnapsack.firstDP_isOptimal`: correctness of $\mathrm{DP}_1^p$ when items are ordered
  by nondecreasing color index (Proposition 4.1 `\label{prop:dpcorrect}`).

## Source correspondence

- `\label{sec:profitdp}`, `\label{alg:firstDP-fptas}` (`manuscript.tex`,
  lines 654–705): `ColoredKnapsack.firstDPExact`, `ColoredKnapsack.firstDPTable`,
  `ColoredKnapsack.firstDPOpt`, `ColoredKnapsack.firstDPSolution`.
- `\label{prop:dpcorrect}` (`manuscript.tex`, lines 707–716):
  `ColoredKnapsack.firstDPTable_eq_firstDPExact`, `ColoredKnapsack.firstDP_opt_eq`, and
  `ColoredKnapsack.firstDP_isOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Dominant-color increment $\sigma(a', d) = 1$ if $a' = d$ and $0$ otherwise. -/
def firstDPSigma (a' d : ℕ) : ℕ :=
  if a' = d then 1 else 0

@[simp]
theorem firstDPSigma_self (d : ℕ) : firstDPSigma d d = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem firstDPSigma_of_ne {a' d : ℕ} (h : a' ≠ d) : firstDPSigma a' d = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Number of items of color $\kappa_i$ in $S$ after processing the first $i$ items
($0$ when $i = 0$ or $i > n$). -/
def currentColorCount (i : ℕ) (S : Finset (Fin n)) : ℕ :=
  if h : 0 < i ∧ i ≤ n then I.colorCount S (I.color ⟨i - 1, by omega⟩) else 0

@[simp]
theorem currentColorCount_zero (S : Finset (Fin n)) : I.currentColorCount 0 S = 0 := by
  simp [currentColorCount]

@[simp]
theorem currentColorCount_empty (i : ℕ) : I.currentColorCount i ∅ = 0 := by
  simp [currentColorCount]

theorem currentColorCount_succ {i : ℕ} (hi : i < n) (S : Finset (Fin n)) :
    I.currentColorCount (i + 1) S = I.colorCount S (I.color ⟨i, hi⟩) := by
  have h : 0 < i + 1 ∧ i + 1 ≤ n := ⟨by omega, by omega⟩
  simp [currentColorCount, h]

theorem currentColorCount_le_card (i : ℕ) (S : Finset (Fin n)) :
    I.currentColorCount i S ≤ S.card := by
  unfold currentColorCount
  split_ifs
  · exact I.colorCount_le_card S _
  · exact Nat.zero_le _

/-- Current-color counter reset rule at stage $i + 1$ ($0 \le i < n$): preserves $a$ if $i > 0$ and
$\kappa_i = \kappa_{i-1}$, and resets to $0$ otherwise. -/
def resetColorCount (i : ℕ) (hi : i < n) (a : ℕ) : ℕ :=
  if h0 : 0 < i then
    if I.color ⟨i, hi⟩ = I.color ⟨i - 1, by omega⟩ then a else 0
  else 0

theorem resetColorCount_zero (hi : 0 < n) (a : ℕ) : I.resetColorCount 0 hi a = 0 := by
  simp [resetColorCount]

/-- When items are ordered by nondecreasing color index, moving from stage $i$ to stage $i + 1$
updates $k_{\kappa_i}(S)$ on any prefix subset $S \subseteq \{0, \dots, i - 1\}$ via
`resetColorCount`. -/
theorem currentColorCount_succ_of_monotone (hmono : Monotone I.color) {i : ℕ} (hi : i < n)
    {S : Finset (Fin n)} (hS : ∀ j ∈ S, j.val < i) :
    I.currentColorCount (i + 1) S = I.resetColorCount i hi (I.currentColorCount i S) := by
  rw [I.currentColorCount_succ hi]
  by_cases h0 : i = 0
  · subst h0
    have hS_empty : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      have := hS j hj
      omega
    subst hS_empty
    simp [resetColorCount]
  · have hpos : 0 < i := Nat.pos_of_ne_zero h0
    have hprev : 0 < i ∧ i ≤ n := ⟨hpos, by omega⟩
    have hcur_prev : I.currentColorCount i S = I.colorCount S (I.color ⟨i - 1, by omega⟩) := by
      simp [currentColorCount, hprev]
    simp only [resetColorCount, hpos, ↓reduceDIte, hcur_prev]
    split_ifs with hcol
    · rw [hcol]
    · rw [colorCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hjeq
      have hj_lt : j.val < i := hS j hj
      have hj_le : j ≤ (⟨i - 1, by omega⟩ : Fin n) :=
        Fin.le_def.mpr (by dsimp; omega)
      have hprev_le : (⟨i - 1, by omega⟩ : Fin n) ≤ ⟨i, hi⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      have h1 : I.color j ≤ I.color ⟨i - 1, by omega⟩ := hmono hj_le
      have h2 : I.color ⟨i - 1, by omega⟩ ≤ I.color ⟨i, hi⟩ := hmono hprev_le
      have h3 : I.color ⟨i - 1, by omega⟩ = I.color ⟨i, hi⟩ :=
        le_antisymm h2 (hjeq ▸ h1)
      exact hcol h3.symm

/-- Subsets $S \subseteq \{0, \dots, i - 1\}$ realizing DP state $(i, t, d, a, z)$:
$|S| = t$, $d(S) = d$, $k_{\kappa_i}(S) = a$, and $p(S) = z$. -/
def firstDPStates (i t d a : ℕ) (z : ℤ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun S ↦
    (∀ j ∈ S, j.val < i) ∧ S.card = t ∧ I.maxColorCount S = d ∧
      I.currentColorCount i S = a ∧ I.totalProfit S = z

theorem mem_firstDPStates_iff {i t d a : ℕ} {z : ℤ} {S : Finset (Fin n)} :
    S ∈ I.firstDPStates i t d a z ↔
      (∀ j ∈ S, j.val < i) ∧ S.card = t ∧ I.maxColorCount S = d ∧
        I.currentColorCount i S = a ∧ I.totalProfit S = z := by
  simp [firstDPStates]

/-- Any subset of $\{0, \dots, i - 1\}$ has cardinality at most $i$. -/
theorem card_le_of_forall_lt {i : ℕ} {S : Finset (Fin n)} (hS : ∀ j ∈ S, j.val < i) :
    S.card ≤ i := by
  have hinj : Set.InjOn (fun j : Fin n ↦ j.val) (S : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  have hsub : S.image (fun j : Fin n ↦ j.val) ⊆ Finset.range i := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hS j hj)
  calc
    S.card = (S.image (fun j : Fin n ↦ j.val)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range i).card := Finset.card_le_card hsub
    _ = i := Finset.card_range i

theorem mem_firstDPStates_bounds {i t d a : ℕ} {z : ℤ} {S : Finset (Fin n)}
    (hS : S ∈ I.firstDPStates i t d a z) :
    t ≤ i ∧ d ≤ i ∧ a ≤ i := by
  rw [mem_firstDPStates_iff] at hS
  obtain ⟨hpref, hcard, hmax, hcur, _⟩ := hS
  have hSi : S.card ≤ i := card_le_of_forall_lt hpref
  have hd_le : I.maxColorCount S ≤ S.card := by
    rw [maxColorCount_le_iff]
    intro c
    exact I.colorCount_le_card S c
  have ha_le : I.currentColorCount i S ≤ S.card := I.currentColorCount_le_card i S
  omega

/-- Exact minimum weight $g(i, t, d, a, z) \in \mathrm{WithTop}\ \mathbb{Z}$:
minimum weight $w(S)$ among subsets $S \subseteq \{0, \dots, i - 1\}$ with $|S| = t$,
$d(S) = d$, $k_{\kappa_i}(S) = a$, and $p(S) = z$, or $\top$ ($+\infty$) if none exists. -/
def firstDPExact (i t d a : ℕ) (z : ℤ) : WithTop ℤ :=
  (I.firstDPStates i t d a z).inf fun S ↦ (I.totalWeight S : WithTop ℤ)

theorem firstDPExact_def (i t d a : ℕ) (z : ℤ) :
    I.firstDPExact i t d a z =
      (I.firstDPStates i t d a z).inf fun S ↦ (I.totalWeight S : WithTop ℤ) := rfl

theorem firstDPExact_le_of_mem {i t d a : ℕ} {z : ℤ} {S : Finset (Fin n)}
    (hS : S ∈ I.firstDPStates i t d a z) :
    I.firstDPExact i t d a z ≤ (I.totalWeight S : WithTop ℤ) :=
  Finset.inf_le hS

theorem le_firstDPExact_iff {i t d a : ℕ} {z : ℤ} {w : WithTop ℤ} :
    w ≤ I.firstDPExact i t d a z ↔
      ∀ S ∈ I.firstDPStates i t d a z, w ≤ (I.totalWeight S : WithTop ℤ) :=
  Finset.le_inf_iff

theorem exists_mem_firstDPStates_of_firstDPExact_le {i t d a : ℕ} {z : ℤ} {B : ℤ}
    (hle : I.firstDPExact i t d a z ≤ (B : WithTop ℤ)) :
    ∃ S ∈ I.firstDPStates i t d a z, I.totalWeight S ≤ B := by
  have hne : (I.firstDPStates i t d a z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have htop : I.firstDPExact i t d a z = ⊤ := by
      simp [firstDPExact, hemp]
    rw [htop] at hle
    simp at hle
  obtain ⟨S, hS_mem, hS_min⟩ :=
    Finset.exists_min_image (I.firstDPStates i t d a z) I.totalWeight hne
  have heq : I.firstDPExact i t d a z = (I.totalWeight S : WithTop ℤ) := by
    apply le_antisymm
    · exact I.firstDPExact_le_of_mem hS_mem
    · rw [le_firstDPExact_iff]
      intro S' hS'
      exact WithTop.coe_le_coe.mpr (hS_min S' hS')
  rw [heq, WithTop.coe_le_coe] at hle
  exact ⟨S, hS_mem, hle⟩

/-- Inserting a fresh item `idx` updates `maxColorCount` via `firstDPSigma`. -/
theorem maxColorCount_insert_eq {S : Finset (Fin n)} {idx : Fin n} (hidx : idx ∉ S) :
    I.maxColorCount (insert idx S) =
      I.maxColorCount S +
        firstDPSigma (I.colorCount S (I.color idx)) (I.maxColorCount S) := by
  let a0 := I.colorCount S (I.color idx)
  let d0 := I.maxColorCount S
  have ha0_le : a0 ≤ d0 := I.colorCount_le_maxColorCount S (I.color idx)
  have hmax_eq : I.maxColorCount (insert idx S) = max d0 (a0 + 1) := by
    apply le_antisymm
    · rw [maxColorCount_le_iff]
      intro c
      by_cases hc : I.color idx = c
      · subst hc
        rw [I.colorCount_insert_of_eq hidx]
        exact le_max_right d0 (a0 + 1)
      · rw [I.colorCount_insert_of_ne hc]
        exact le_trans (I.colorCount_le_maxColorCount S c) (le_max_left d0 (a0 + 1))
    · apply max_le
      · rw [maxColorCount_le_iff]
        intro c
        by_cases hc : I.color idx = c
        · subst hc
          have h1 := I.colorCount_le_maxColorCount (insert idx S) (I.color idx)
          rw [I.colorCount_insert_of_eq hidx] at h1
          omega
        · rw [← I.colorCount_insert_of_ne hc]
          exact I.colorCount_le_maxColorCount (insert idx S) c
      · have h1 := I.colorCount_le_maxColorCount (insert idx S) (I.color idx)
        rw [I.colorCount_insert_of_eq hidx] at h1
        exact h1
  rw [hmax_eq]
  unfold firstDPSigma
  split_ifs with heq
  · dsimp only [a0, d0]
    rw [heq]
    omega
  · omega

theorem firstDPExact_succ_le_noPack (hmono : Monotone I.color) {i t' d' a' a : ℕ} (hi : i < n)
    (z' : ℤ) (ha_eq : I.resetColorCount i hi a = a') :
    I.firstDPExact (i + 1) t' d' a' z' ≤ I.firstDPExact i t' d' a z' := by
  cases hval : I.firstDPExact i t' d' a z' with
  | top => exact le_top
  | coe B =>
    obtain ⟨S, hS_mem, hS_le⟩ := I.exists_mem_firstDPStates_of_firstDPExact_le (le_of_eq hval)
    rw [mem_firstDPStates_iff] at hS_mem
    obtain ⟨hpref, hcard, hmax, hcur, hprof⟩ := hS_mem
    have hS_next : S ∈ I.firstDPStates (i + 1) t' d' a' z' := by
      rw [mem_firstDPStates_iff]
      refine ⟨fun j hj ↦ Nat.lt_succ_of_lt (hpref j hj), hcard, hmax, ?_, hprof⟩
      rw [I.currentColorCount_succ_of_monotone hmono hi hpref, hcur, ha_eq]
    exact le_trans (I.firstDPExact_le_of_mem hS_next) (WithTop.coe_le_coe.mpr hS_le)

theorem firstDPExact_succ_le_pack (hmono : Monotone I.color) {i t' d' a' d a : ℕ} (hi : i < n)
    (z' : ℤ) (ht' : 1 ≤ t')
    (ha0_eq : I.resetColorCount i hi a + 1 = a')
    (hd0_eq : d + firstDPSigma (I.resetColorCount i hi a) d = d') :
    I.firstDPExact (i + 1) t' d' a' z' ≤
      I.firstDPExact i (t' - 1) d a (z' - I.profit ⟨i, hi⟩) +
        (I.weight ⟨i, hi⟩ : WithTop ℤ) := by
  let idx : Fin n := ⟨i, hi⟩
  cases hval : I.firstDPExact i (t' - 1) d a (z' - I.profit idx) with
  | top => simp
  | coe B =>
    obtain ⟨S, hS_mem, hS_le⟩ := I.exists_mem_firstDPStates_of_firstDPExact_le (le_of_eq hval)
    rw [mem_firstDPStates_iff] at hS_mem
    obtain ⟨hpref, hcard, hmax, hcur, hprof⟩ := hS_mem
    have hidx_not_S : idx ∉ S := by
      intro hmem
      have := hpref idx hmem
      dsimp only [idx] at this
      omega
    let S' := insert idx S
    have ha_cur : I.resetColorCount i hi a = I.colorCount S (I.color idx) := by
      rw [← hcur, ← I.currentColorCount_succ_of_monotone hmono hi hpref,
        I.currentColorCount_succ hi]
    have hS'_next : S' ∈ I.firstDPStates (i + 1) t' d' a' z' := by
      rw [mem_firstDPStates_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt (hpref j hjS)
      · rw [Finset.card_insert_of_notMem hidx_not_S, hcard]
        omega
      · rw [I.maxColorCount_insert_eq hidx_not_S, hmax, ← ha_cur]
        exact hd0_eq
      · rw [I.currentColorCount_succ hi, I.colorCount_insert_of_eq hidx_not_S, ← ha_cur]
        exact ha0_eq
      · rw [I.totalProfit_insert hidx_not_S, hprof]
        ring
    have hwt : I.totalWeight S' ≤ B + I.weight idx := by
      rw [I.totalWeight_insert hidx_not_S]
      linarith
    rw [← WithTop.coe_add]
    exact le_trans (I.firstDPExact_le_of_mem hS'_next) (WithTop.coe_le_coe.mpr hwt)

/-- Recursive profit-indexed dynamic programming table (Algorithm 4.1 `\label{alg:firstDP-fptas}`):
at stage $0$, $g(0, 0, 0, 0, 0) = 0$ and $\top$ elsewhere; at stage $i + 1$ ($i < n$), takes the
minimum over the "do not pack item $i$" and "pack item $i$" transitions. -/
def firstDPTable (I : ColoredKnapsack n m) (i t d a : ℕ) (z : ℤ) : WithTop ℤ :=
  match i with
  | 0 => if t = 0 ∧ d = 0 ∧ a = 0 ∧ z = 0 then (0 : WithTop ℤ) else ⊤
  | i + 1 =>
    if hi : i < n then
      let idx : Fin n := ⟨i, hi⟩
      let noPack : WithTop ℤ :=
        (Finset.range (i + 1)).inf fun a0 ↦
          if I.resetColorCount i hi a0 = a then I.firstDPTable i t d a0 z else ⊤
      let pack : WithTop ℤ :=
        if 1 ≤ t ∧ 1 ≤ a then
          ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).inf fun p ↦
            let a0 := I.resetColorCount i hi p.2
            if a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d then
              I.firstDPTable i (t - 1) p.1 p.2 (z - I.profit idx) + (I.weight idx : WithTop ℤ)
            else ⊤
        else ⊤
      min noPack pack
    else ⊤

/-- Stage-$0$ evaluation of `firstDPTable`. -/
theorem firstDPTable_zero (t d a : ℕ) (z : ℤ) :
    I.firstDPTable 0 t d a z =
      if t = 0 ∧ d = 0 ∧ a = 0 ∧ z = 0 then (0 : WithTop ℤ) else ⊤ := rfl

/-- Stage-$0$ agreement between `firstDPTable` and `firstDPExact`. -/
theorem firstDPTable_zero_eq_exact (t d a : ℕ) (z : ℤ) :
    I.firstDPTable 0 t d a z = I.firstDPExact 0 t d a z := by
  simp only [firstDPTable, firstDPExact]
  by_cases h0 : t = 0 ∧ d = 0 ∧ a = 0 ∧ z = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    have hstates : I.firstDPStates 0 0 0 0 0 = {∅} := by
      ext S
      rw [mem_firstDPStates_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hpref, _, _, _, _⟩
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have := hpref j hj
        omega
      · rintro rfl
        simp
    simp [hstates]
  · have hstates : I.firstDPStates 0 t d a z = ∅ := by
      ext S
      rw [mem_firstDPStates_iff]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hpref hcard hmax hcur hprof
      have hS_empty : S = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have := hpref j hj
        omega
      subst hS_empty
      simp at hcard hmax hcur hprof
      exact h0 ⟨hcard.symm, hmax.symm, hcur.symm, hprof.symm⟩
    simp [h0, hstates]

/-- **Proposition 4.1 — table exactness**: when items are indexed by
nondecreasing color index, `firstDPTable` computes `firstDPExact` at every stage $i \le n$. -/
theorem firstDPTable_eq_firstDPExact (I : ColoredKnapsack n m) (hmono : Monotone I.color) :
    ∀ {i : ℕ}, i ≤ n → ∀ (t d a : ℕ) (z : ℤ),
      I.firstDPTable i t d a z = I.firstDPExact i t d a z
  | 0, _, t, d, a, z => I.firstDPTable_zero_eq_exact t d a z
  | i + 1, hi_le, t', d', a', z' => by
    have hi : i < n := Nat.lt_of_succ_le hi_le
    have ih := I.firstDPTable_eq_firstDPExact hmono (Nat.le_of_succ_le hi_le)
    let idx : Fin n := ⟨i, hi⟩
    apply le_antisymm
    · rw [le_firstDPExact_iff]
      intro S' hS'
      rw [mem_firstDPStates_iff] at hS'
      obtain ⟨hpref', hcard', hmax', hcur', hprof'⟩ := hS'
      simp only [firstDPTable, hi, ↓reduceDIte]
      by_cases hidx : idx ∈ S'
      · apply min_le_of_right_le
        let S := S'.erase idx
        have hS_ins : insert idx S = S' := Finset.insert_erase hidx
        have hidx_not_S : idx ∉ S := Finset.notMem_erase idx S'
        have hpref : ∀ j ∈ S, j.val < i := by
          intro j hj
          have hjS' : j ∈ S' := Finset.mem_of_mem_erase hj
          have hjne : j ≠ idx := (Finset.mem_erase.mp hj).1
          have hjlt : j.val < i + 1 := hpref' j hjS'
          have hjval_ne : j.val ≠ i := fun h ↦ hjne (Fin.ext h)
          omega
        let d := I.maxColorCount S
        let a := I.currentColorCount i S
        let a0 := I.resetColorCount i hi a
        have ha0_eq : a0 = I.colorCount S (I.color idx) := by
          have h1 := I.currentColorCount_succ_of_monotone hmono hi hpref
          rw [I.currentColorCount_succ hi] at h1
          exact h1.symm
        have hcard_S : S.card = t' - 1 := by
          have hc : S.card + 1 = S'.card := Finset.card_erase_add_one hidx
          omega
        have ht'_pos : 1 ≤ t' := by
          have hc : S.card + 1 = S'.card := Finset.card_erase_add_one hidx
          omega
        have hcur_eq : a0 + 1 = a' := by
          rw [← hcur', I.currentColorCount_succ hi, ← hS_ins,
            I.colorCount_insert_of_eq hidx_not_S, ha0_eq]
        have ha'_pos : 1 ≤ a' := by omega
        have hd'_eq : d + firstDPSigma a0 d = d' := by
          rw [← hmax', ← hS_ins, I.maxColorCount_insert_eq hidx_not_S, ha0_eq]
        have hprof_S : I.totalProfit S = z' - I.profit idx := by
          rw [I.totalProfit_erase hidx, hprof']
        have hS_mem : S ∈ I.firstDPStates i (t' - 1) d a (z' - I.profit idx) := by
          rw [mem_firstDPStates_iff]
          exact ⟨hpref, hcard_S, rfl, rfl, hprof_S⟩
        obtain ⟨_, hd_le, ha_le⟩ := I.mem_firstDPStates_bounds hS_mem
        have hpair_mem : (d, a) ∈ Finset.range (i + 1) ×ˢ Finset.range (i + 1) :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩
        have hcond : 1 ≤ t' ∧ 1 ≤ a' := ⟨ht'_pos, ha'_pos⟩
        simp only [hcond, and_self, ↓reduceIte]
        apply Finset.inf_le_of_le hpair_mem
        have hinner : a0 + 1 = a' ∧ d + firstDPSigma a0 d = d' := ⟨hcur_eq, hd'_eq⟩
        simp only [a0, hinner, and_self, ↓reduceIte]
        rw [ih, ← hS_ins, I.totalWeight_insert hidx_not_S, add_comm, WithTop.coe_add]
        exact add_le_add_right (I.firstDPExact_le_of_mem hS_mem) _
      · apply min_le_of_left_le
        have hpref : ∀ j ∈ S', j.val < i := by
          intro j hj
          have hjlt : j.val < i + 1 := hpref' j hj
          have hjne : j ≠ idx := fun h ↦ hidx (h ▸ hj)
          have hjval_ne : j.val ≠ i := fun h ↦ hjne (Fin.ext h)
          omega
        let a := I.currentColorCount i S'
        have ha_eq : I.resetColorCount i hi a = a' := by
          rw [← I.currentColorCount_succ_of_monotone hmono hi hpref, hcur']
        have hS'_mem : S' ∈ I.firstDPStates i t' d' a z' := by
          rw [mem_firstDPStates_iff]
          exact ⟨hpref, hcard', hmax', rfl, hprof'⟩
        obtain ⟨_, _, ha_le⟩ := I.mem_firstDPStates_bounds hS'_mem
        apply Finset.inf_le_of_le (Finset.mem_range.mpr (by omega : a < i + 1))
        simp only [ha_eq, ↓reduceIte]
        rw [ih]
        exact I.firstDPExact_le_of_mem hS'_mem
    · simp only [firstDPTable, hi, ↓reduceDIte]
      apply le_min
      · apply Finset.le_inf
        intro a _
        split_ifs with ha_eq
        · rw [ih]
          exact I.firstDPExact_succ_le_noPack hmono hi z' ha_eq
        · exact le_top
      · split_ifs with hcond
        · apply Finset.le_inf
          intro p _
          split_ifs with hinner
          · rw [ih]
            exact I.firstDPExact_succ_le_pack hmono hi z' hcond.1 hinner.1 hinner.2
          · exact le_top
        · exact le_top

/-- Sum of absolute item profits $p_{\mathrm{abs}} = \sum_{i \in \mathcal{I}} |p_i|$
(Algorithm 4.1, line 1). -/
def profitAbsSum : ℤ :=
  ∑ i : Fin n, |I.profit i|

theorem abs_totalProfit_le_profitAbsSum (S : Finset (Fin n)) :
    |I.totalProfit S| ≤ I.profitAbsSum := by
  calc
    |I.totalProfit S| ≤ ∑ i ∈ S, |I.profit i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |I.profit i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _

/-- Feasible profit levels discovered at stage $n$ of `firstDPTable` within
$[-p_{\mathrm{abs}}, p_{\mathrm{abs}}]$. -/
def firstDPFeasibleProfits : Finset ℤ :=
  (Finset.Icc (-I.profitAbsSum) I.profitAbsSum).filter fun z ↦
    ∃ t ≤ n, ∃ d ≤ n, ∃ a ≤ n, 2 * d ≤ t + 1 ∧
      I.firstDPTable n t d a z ≤ (I.capacity : WithTop ℤ)

theorem zero_mem_firstDPFeasibleProfits (hmono : Monotone I.color) :
    (0 : ℤ) ∈ I.firstDPFeasibleProfits := by
  rw [firstDPFeasibleProfits, Finset.mem_filter, Finset.mem_Icc]
  have hnonneg : 0 ≤ I.profitAbsSum :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨⟨by linarith, hnonneg⟩, 0, Nat.zero_le n, 0, Nat.zero_le n, 0, Nat.zero_le n,
    by omega, ?_⟩
  rw [I.firstDPTable_eq_firstDPExact hmono (le_refl n)]
  have hempty : (∅ : Finset (Fin n)) ∈ I.firstDPStates n 0 0 0 0 := by
    rw [mem_firstDPStates_iff]
    simp
  have hle := I.firstDPExact_le_of_mem hempty
  simp only [totalWeight_empty] at hle
  exact le_trans hle (WithTop.coe_le_coe.mpr (le_of_lt I.capacity_pos))

/-- Optimal objective value recovered from `firstDPTable` at stage $n$ (Algorithm 4.1). -/
def firstDPOpt : ℤ :=
  if h : I.firstDPFeasibleProfits.Nonempty then I.firstDPFeasibleProfits.max' h else 0

/-- **Proposition 4.1 — objective value**: when items are ordered by
nondecreasing color index, `firstDPOpt` equals the optimal $\mathrm{ColKP}$ value $\mathrm{OPT}$. -/
theorem firstDP_opt_eq (hmono : Monotone I.color) : I.firstDPOpt = I.opt := by
  have hne : I.firstDPFeasibleProfits.Nonempty := ⟨0, I.zero_mem_firstDPFeasibleProfits hmono⟩
  simp only [firstDPOpt, hne, ↓reduceDIte]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro z hz
    rw [firstDPFeasibleProfits, Finset.mem_filter] at hz
    obtain ⟨_, t, _, d, _, a, _, hcf, hwt⟩ := hz
    rw [I.firstDPTable_eq_firstDPExact hmono (le_refl n)] at hwt
    obtain ⟨S, hS_mem, hS_wt⟩ := I.exists_mem_firstDPStates_of_firstDPExact_le hwt
    rw [mem_firstDPStates_iff] at hS_mem
    obtain ⟨_, hcard, hmax, _, hprof⟩ := hS_mem
    rw [← hprof]
    apply I.totalProfit_le_opt
    refine ⟨hS_wt, ?_⟩
    rw [isColorFeasible_iff, hmax, hcard]
    exact hcf
  · obtain ⟨S, hS_feas, hS_opt⟩ := I.exists_isOptimal
    rw [← hS_opt]
    apply Finset.le_max'
    rw [firstDPFeasibleProfits, Finset.mem_filter, Finset.mem_Icc]
    have habs := I.abs_totalProfit_le_profitAbsSum S
    rw [abs_le] at habs
    refine ⟨habs, S.card, ?_, I.maxColorCount S, ?_, I.currentColorCount n S, ?_,
      hS_feas.2, ?_⟩
    · simpa using Finset.card_le_univ S
    · rw [maxColorCount_le_iff]
      intro c
      exact le_trans (I.colorCount_le_card S c) (by simpa using Finset.card_le_univ S)
    · exact le_trans (I.currentColorCount_le_card n S) (by simpa using Finset.card_le_univ S)
    · rw [I.firstDPTable_eq_firstDPExact hmono (le_refl n)]
      have hS_mem : S ∈ I.firstDPStates n S.card (I.maxColorCount S)
          (I.currentColorCount n S) (I.totalProfit S) := by
        rw [mem_firstDPStates_iff]
        exact ⟨fun j _ ↦ j.isLt, rfl, rfl, rfl, rfl⟩
      exact le_trans (I.firstDPExact_le_of_mem hS_mem) (WithTop.coe_le_coe.mpr hS_feas.1)

/-- Optimal subset $S^\star \subseteq \mathcal{I}$ recovered from the terminal states of
Algorithm 4.1. -/
noncomputable def firstDPSolution : Finset (Fin n) :=
  let cands := I.feasibleSubsets.filter fun S ↦ I.totalProfit S = I.firstDPOpt
  if h : cands.Nonempty then h.choose else ∅

/-- **Proposition 4.1 — optimal solution**: when items are ordered by
nondecreasing color index, `firstDPSolution` is an optimal $\mathrm{ColKP}$ solution. -/
theorem firstDP_isOptimal (hmono : Monotone I.color) :
    I.IsOptimal I.firstDPSolution := by
  let cands := I.feasibleSubsets.filter fun S ↦ I.totalProfit S = I.firstDPOpt
  have hcands : cands.Nonempty := by
    obtain ⟨S, hfeas, hopt⟩ := I.exists_isOptimal
    refine ⟨S, Finset.mem_filter.mpr ⟨I.mem_feasibleSubsets_iff.mpr hfeas, ?_⟩⟩
    rw [hopt, I.firstDP_opt_eq hmono]
  have hsol : I.firstDPSolution = hcands.choose := by
    simp [firstDPSolution, cands, hcands]
  rw [hsol]
  have hmem : hcands.choose ∈
      I.feasibleSubsets.filter fun S ↦ I.totalProfit S = I.firstDPOpt :=
    hcands.choose_spec
  simp only [Finset.mem_filter, mem_feasibleSubsets_iff, I.firstDP_opt_eq hmono] at hmem
  exact ⟨hmem.1, hmem.2⟩

end ColoredKnapsack

end Papers.arxiv_2609_17713
