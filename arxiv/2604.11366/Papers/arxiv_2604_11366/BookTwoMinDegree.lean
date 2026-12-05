/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin
   Győri, Casey Tompkins, Yichen Wang, "The Turán number of the Cartesian product of a star and an
   edge", arXiv:2604.11366v1, https://arxiv.org/abs/2604.11366. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2604_11366.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_11366.BookUpperBounds
import Papers.arxiv_2604_11366.SpecialFourCycles

/-!
# Asymptotic Upper Bounds and Greedy Minimum-Degree Reduction (`arXiv:2604.11366v1`, §3)

This module formalizes the asymptotic upper bounds of Section 3 of
*The Turán number of the Cartesian product of a star and an edge* (`arXiv:2604.11366v1`):

1. **Theorem 1.1 upper bound (`upper bound of Bt`)**:
   - `eventually_extremalNumber_bookCycleGraph_le`: for all $t \ge 1$ and $\varepsilon > 0$,
     $\mathrm{ex}(n, B_t) \le \frac{\sqrt{t}}{2} (1 + \varepsilon) n^{3/2}$ for all sufficiently
     large $n$.
2. **Lemma 3.1 (`lem: with large min degree`)**:
   - `eventually_card_edgeFinset_le_of_minDegree_ge`: for $c \ge 0$ and $\varepsilon > 0$, every
     sufficiently large $n$-vertex $B_2$-free graph with $\delta(G) \ge c \sqrt{n}$ satisfies
     $e(G) \le \frac{-c + \sqrt{c^2 + 32}}{8} (1 + \varepsilon) n^{3/2}$.
3. **Theorem 1.2 (`thm: upper and lower bound of B2`)**:
   - `eventually_extremalNumber_bookCycleGraph_two_le`: choosing $c = 3 / \sqrt{11}$ and
     iteratively deleting vertices of degree $< c \sqrt{j}$ yields
     $\mathrm{ex}(n, B_2) \le \frac{2}{\sqrt{11}} (1 + \varepsilon) n^{3/2}$.

## Source correspondence

* `upper bound of Bt` (`main.tex:368–382`, `1283–1292`):
  `eventually_extremalNumber_bookCycleGraph_le`
* `lem: with large min degree` (`main.tex:1297–1302`, `1495–1500`):
  `eventually_card_edgeFinset_le_of_minDegree_ge`
* `thm: upper and lower bound of B2` (`main.tex:390–395`, `1502–1530`):
  `eventually_extremalNumber_bookCycleGraph_two_le`
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

section SectionThreeAsymptotics

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [Real.sqrt_eq_rpow,
      show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h2 : ∀ x ∈ s, 2 * f x * ∑ j ∈ s, f j = f x * (2 * ∑ j ∈ s, f j) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
      ring
    rw [hmid]
    ring
  linarith

private lemma two_mul_choose_two_real (t : ℕ) :
    2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
  cases t with
  | zero => simp
  | succ k =>
    have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      have hdvd : 2 ∣ (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [Nat.choose_two_right (k + 1), Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hcast ⊢
    linarith

private lemma le_add_mul_rpow_of_quad_le {n : ℕ} (hn_pos : 0 < (n : ℝ))
    {e c A η C : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hA : 0 < A) (hη : 0 < η)
    (hquad : e ^ 2 ≤ A * (n : ℝ) ^ 3 + ((-c) * (n : ℝ) * Real.sqrt (n : ℝ) +
        η * (n : ℝ) * Real.sqrt (n : ℝ)) * e + C * (n : ℝ) ^ 3)
    (hC_le : C ≤ (2 * ((-c + Real.sqrt (c ^ 2 + 4 * A)) / 2) + c) * η / 2) :
    e ≤ ((-c + Real.sqrt (c ^ 2 + 4 * A)) / 2 + η) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let L : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * A)) / 2
  have hdisc_pos : 0 < c ^ 2 + 4 * A := by positivity
  have hsqrt_gt : c < Real.sqrt (c ^ 2 + 4 * A) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith : c ^ 2 < c ^ 2 + 4 * A)
    rwa [Real.sqrt_sq hc] at h1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_eq : L ^ 2 + c * L = A := by
    dsimp [L]
    have hsq : Real.sqrt (c ^ 2 + 4 * A) ^ 2 = c ^ 2 + 4 * A := Real.sq_sqrt hdisc_pos.le
    calc ((-c + Real.sqrt (c ^ 2 + 4 * A)) / 2) ^ 2 +
          c * ((-c + Real.sqrt (c ^ 2 + 4 * A)) / 2)
        = (Real.sqrt (c ^ 2 + 4 * A) ^ 2 - c ^ 2) / 4 := by ring
      _ = ((c ^ 2 + 4 * A) - c ^ 2) / 4 := by rw [hsq]
      _ = A := by ring
  rw [rpow_three_halves_eq hn_pos.le]
  let S : ℝ := (n : ℝ) * Real.sqrt (n : ℝ)
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hS_sq : S ^ 2 = (n : ℝ) ^ 3 := by
    dsimp [S]
    calc ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
      _ = (n : ℝ) ^ 3 := by ring
  change e ≤ (L + η) * S
  by_contra hgt
  push Not at hgt
  have hpoly_diff : (e ^ 2 + (c * S - η * S) * e) -
      (((L + η) * S) ^ 2 + (c * S - η * S) * ((L + η) * S)) =
      (e - (L + η) * S) * (e + L * S + c * S) := by ring
  have hfac1 : 0 < e - (L + η) * S := by linarith
  have hfac2 : 0 < e + L * S + c * S := by
    have hLS : 0 < L * S := by positivity
    have hcS : 0 ≤ c * S := by positivity
    linarith
  have hstrict : (((L + η) * S) ^ 2 + (c * S - η * S) * ((L + η) * S)) <
      e ^ 2 + (c * S - η * S) * e := by
    have hprod := mul_pos hfac1 hfac2
    linarith
  have hlhs_simp : ((L + η) * S) ^ 2 + (c * S - η * S) * ((L + η) * S) =
      (A + L * η + c * η) * (n : ℝ) ^ 3 := by
    rw [← hS_sq]
    calc ((L + η) * S) ^ 2 + (c * S - η * S) * ((L + η) * S)
        = (L ^ 2 + c * L + L * η + c * η) * S ^ 2 := by ring
      _ = (A + L * η + c * η) * S ^ 2 := by rw [hL_eq]
  have hC_bound : C * (n : ℝ) ^ 3 ≤ (L * η + c * η / 2) * (n : ℝ) ^ 3 := by
    have h1 : C ≤ L * η + c * η / 2 := by dsimp [L] at hC_le ⊢; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h_top : e ^ 2 + (c * S - η * S) * e ≤ (A + L * η + c * η / 2) * (n : ℝ) ^ 3 := by
    dsimp [S] at hquad ⊢
    linarith
  have hcη : 0 ≤ c * η / 2 * (n : ℝ) ^ 3 := by positivity
  linarith

/-- **Theorem 1.1 upper bound (`upper bound of Bt`)**: for every $t \ge 1$ and $\varepsilon > 0$,
$\mathrm{ex}(n, B_t) \le \frac{\sqrt{t}}{2} (1 + \varepsilon) n^{3/2}$ for all sufficiently
large $n$. -/
theorem eventually_extremalNumber_bookCycleGraph_le {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / 2) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · obtain ⟨B, hB⟩ := exists_nat_ge ((1 / ε) ^ 2)
    rw [Filter.eventually_atTop]
    refine ⟨max B 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have heq_ex : SimpleGraph.extremalNumber n (bookCycleGraph 1) =
        SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) := by
      apply le_antisymm
      · conv_lhs => rw [← Fintype.card_fin n]
        rw [SimpleGraph.extremalNumber_le_iff]
        intro G _ hfree
        rw [free_bookCycleGraph_one_iff] at hfree
        exact ((SimpleGraph.extremalNumber_le_iff (V := Fin n)
          (SimpleGraph.cycleGraph 4) _).mp (by rw [Fintype.card_fin])) hfree
      · conv_lhs => rw [← Fintype.card_fin n]
        rw [SimpleGraph.extremalNumber_le_iff]
        intro G _ hfree
        rw [← free_bookCycleGraph_one_iff] at hfree
        exact ((SimpleGraph.extremalNumber_le_iff (V := Fin n)
          (bookCycleGraph 1) _).mp (by rw [Fintype.card_fin])) hfree
    have hreim := SimpleGraph.extremalNumber_cycleGraph_four_le_half_rpow_add n
    have hsqrt_ge : 1 / ε ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)]
      exact Real.sqrt_le_sqrt (hB.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
    have h1_le : (1 : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
      have := (div_le_iff₀ hε).mp hsqrt_ge
      linarith
    have hn_le : (n : ℝ) / 2 ≤ (1 / 2 : ℝ) * ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq hn_pos.le]
      nlinarith
    rw [heq_ex, Nat.cast_one, Real.sqrt_one]
    linarith
  let L : ℝ := Real.sqrt (t : ℝ) / 2
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    linarith
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_eq : L = (-0 + Real.sqrt (0 ^ 2 + 4 * ((t : ℝ) / 4))) / 2 := by
    dsimp [L]
    rw [sq, zero_mul, zero_add, show 4 * ((t : ℝ) / 4) = (t : ℝ) by ring, neg_zero, zero_add]
  let η : ℝ := L * ε
  have hη : 0 < η := by positivity
  let ε' : ℝ := ((t : ℝ) - 1) ^ 2 * L * η
  have hε' : 0 < ε' := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (eventually_goodFourCycleCount_add_mul_sq_ge ht hε')
  obtain ⟨B₁, hB₁⟩ :=
    exists_nat_ge (((t : ℝ) * (4 * (t : ℝ) - 1) / (((t : ℝ) - 1) * η)) ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ (B₁ + 1), fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hn)
    exact_mod_cast this
  let R : ℝ := L * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hR_nonneg : 0 ≤ R := by positivity
  suffices hnat : SimpleGraph.extremalNumber n (bookCycleGraph t) ≤ ⌊R⌋₊ by
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hR_nonneg)
  rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  classical
  refine Nat.le_floor ?_
  have hup_real : 4 * (goodFourCycleCount G t : ℝ) ≤
      ((t : ℝ) - 1) * ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by
    have hcast : ((4 * goodFourCycleCount G t : ℕ) : ℝ) ≤
        (((t - 1) * ∑ u : Fin n, G.degree u ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (four_mul_goodFourCycleCount_le hfree)
    push_cast at hcast
    rwa [Nat.cast_sub ht, Nat.cast_one] at hcast
  have hlow := hN₀ n (le_trans (le_max_left _ _) hn) G (Fintype.card_fin n) hfree
  have hchoose := two_mul_choose_two_real t
  have hcs : 4 * (#G.edgeFinset : ℝ) ^ 2 ≤ (n : ℝ) * ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by
    have hdeg_sum : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin n)) (fun u ↦ (G.degree u : ℝ))
    rw [Finset.card_univ, Fintype.card_fin, hdeg_sum] at hsq
    linarith
  have hmain_deg : ((t : ℝ) - 1) ^ 2 * ∑ u : Fin n, (G.degree u : ℝ) ^ 2 ≤
      2 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) +
        (t : ℝ) * ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 + 4 * ε' * (n : ℝ) ^ 2 := by
    have h1 : 2 * (t.choose 2 : ℝ) *
        ((∑ u : Fin n, (G.degree u : ℝ) ^ 2) -
          2 * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
          ((t : ℝ) - 1) * (n : ℝ) ^ 2) ≤
        4 * (goodFourCycleCount G t : ℝ) + 4 * ε' * (n : ℝ) ^ 2 := by linarith
    have h2 : 2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by linarith
    rw [h2] at h1
    have h3 : (t : ℝ) * ((t : ℝ) - 1) * (∑ u : Fin n, (G.degree u : ℝ) ^ 2) -
        2 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
        (t : ℝ) * ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 ≤
        ((t : ℝ) - 1) * (∑ u : Fin n, (G.degree u : ℝ) ^ 2) + 4 * ε' * (n : ℝ) ^ 2 := by
      linarith
    linarith
  have hquad_raw : 4 * ((t : ℝ) - 1) ^ 2 * (#G.edgeFinset : ℝ) ^ 2 ≤
      2 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 1) * (n : ℝ) * (#G.edgeFinset : ℝ) +
        ((t : ℝ) * ((t : ℝ) - 1) ^ 2 + 4 * ε') * (n : ℝ) ^ 3 := by
    have hcs_mul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((t : ℝ) - 1))
    have hmain_mul := mul_le_mul_of_nonneg_left hmain_deg hn_pos.le
    linarith
  have hdenom : 0 < 4 * ((t : ℝ) - 1) ^ 2 := by positivity
  have hquad_std : (#G.edgeFinset : ℝ) ^ 2 ≤
      ((t : ℝ) / 4) * (n : ℝ) ^ 3 +
        ((t : ℝ) * (4 * (t : ℝ) - 1) / (2 * ((t : ℝ) - 1)) * (n : ℝ)) * (#G.edgeFinset : ℝ) +
        (ε' / ((t : ℝ) - 1) ^ 2) * (n : ℝ) ^ 3 := by
    refine le_of_mul_le_mul_left ?_ hdenom
    have heq : 4 * ((t : ℝ) - 1) ^ 2 * (((t : ℝ) / 4) * (n : ℝ) ^ 3 +
          ((t : ℝ) * (4 * (t : ℝ) - 1) / (2 * ((t : ℝ) - 1)) * (n : ℝ)) * (#G.edgeFinset : ℝ) +
          (ε' / ((t : ℝ) - 1) ^ 2) * (n : ℝ) ^ 3) =
        2 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 1) * (n : ℝ) * (#G.edgeFinset : ℝ) +
          ((t : ℝ) * ((t : ℝ) - 1) ^ 2 + 4 * ε') * (n : ℝ) ^ 3 := by
      field_simp [ht1_pos.ne']
      ring
    linarith
  have h4t1_pos : (0 : ℝ) < 4 * (t : ℝ) - 1 := by linarith
  have hn_B₁ : ((t : ℝ) * (4 * (t : ℝ) - 1) / (((t : ℝ) - 1) * η)) ^ 2 ≤ (n : ℝ) :=
    hB₁.trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)))
  have hB_le : (t : ℝ) * (4 * (t : ℝ) - 1) / (2 * ((t : ℝ) - 1)) * (n : ℝ) ≤
      (-0) * (n : ℝ) * Real.sqrt (n : ℝ) + η * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (t : ℝ) * (4 * (t : ℝ) - 1) / (((t : ℝ) - 1) * η) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (t : ℝ) * (4 * (t : ℝ) - 1) / (((t : ℝ) - 1) * η))]
      exact Real.sqrt_le_sqrt hn_B₁
    have h2 : (t : ℝ) * (4 * (t : ℝ) - 1) / (2 * ((t : ℝ) - 1)) ≤ η * Real.sqrt (n : ℝ) := by
      have hm := (div_le_iff₀ (by positivity : 0 < ((t : ℝ) - 1) * η)).mp h1
      rw [div_le_iff₀ (by positivity : 0 < 2 * ((t : ℝ) - 1))]
      have hpos_rhs : 0 ≤ η * Real.sqrt (n : ℝ) * ((t : ℝ) - 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2 hn_pos.le
    linarith
  have hquad_final : (#G.edgeFinset : ℝ) ^ 2 ≤
      ((t : ℝ) / 4) * (n : ℝ) ^ 3 +
        ((-0) * (n : ℝ) * Real.sqrt (n : ℝ) + η * (n : ℝ) * Real.sqrt (n : ℝ)) *
          (#G.edgeFinset : ℝ) +
        (ε' / ((t : ℝ) - 1) ^ 2) * (n : ℝ) ^ 3 := by
    have he_nonneg : 0 ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
    have hBm := mul_le_mul_of_nonneg_right hB_le he_nonneg
    nlinarith
  have hC_le : ε' / ((t : ℝ) - 1) ^ 2 ≤
      (2 * ((-0 + Real.sqrt (0 ^ 2 + 4 * ((t : ℝ) / 4))) / 2) + 0) * η / 2 := by
    rw [← hL_eq]
    have hC_eq : ε' / ((t : ℝ) - 1) ^ 2 = (2 * L + 0) * η / 2 := by
      dsimp [ε']
      field_simp [ht1_pos.ne']
      ring
    rw [hC_eq]
  have hres := le_add_mul_rpow_of_quad_le hn_pos (Nat.cast_nonneg _) le_rfl
    (by positivity : 0 < (t : ℝ) / 4) hη hquad_final hC_le
  rw [← hL_eq] at hres
  have hR_eq : (L + η) * (n : ℝ) ^ ((3 : ℝ) / 2) = R := by
    dsimp [R, η]
    ring
  rwa [hR_eq] at hres

/-- **Lemma 3.1 (`lem: with large min degree`)**: for any $c \ge 0$ and $\varepsilon > 0$, every
sufficiently large $n$-vertex $B_2$-free graph $G$ with $\delta(G) \ge c \sqrt{n}$ satisfies
$e(G) \le \frac{-c + \sqrt{c^2 + 32}}{8} (1 + \varepsilon) n^{3/2}$. -/
theorem eventually_card_edgeFinset_le_of_minDegree_ge {c : ℝ} (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → (bookCycleGraph 2).Free G →
          (∀ u : V, c * Real.sqrt (n : ℝ) ≤ (G.degree u : ℝ)) →
          (#G.edgeFinset : ℝ) ≤
            ((-c + Real.sqrt (c ^ 2 + 32)) / 8) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let L : ℝ := (-c + Real.sqrt (c ^ 2 + 32)) / 8
  have hdisc32 : 0 < c ^ 2 + 32 := by positivity
  have hc_lt : c < Real.sqrt (c ^ 2 + 32) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith : c ^ 2 < c ^ 2 + 32)
    rwa [Real.sqrt_sq hc] at h1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hc4_div : c / 4 ≥ 0 := by positivity
  have hL_eq : L = (-(c / 4) + Real.sqrt ((c / 4) ^ 2 + 4 * (1 / 2 : ℝ))) / 2 := by
    have hsqrt_eq : Real.sqrt (c ^ 2 + 32) = 4 * Real.sqrt ((c / 4) ^ 2 + 4 * (1 / 2 : ℝ)) := by
      have hid : c ^ 2 + 32 = 4 ^ 2 * ((c / 4) ^ 2 + 4 * (1 / 2 : ℝ)) := by ring
      rw [hid, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp [L]
    rw [hsqrt_eq]
    ring
  let η : ℝ := L * ε
  have hη : 0 < η := by positivity
  let ε' : ℝ := (2 * L + c / 4) * η / 2
  have hε' : 0 < ε' := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (eventually_goodFourCycleCount_add_mul_sq_ge (by decide : 1 ≤ 2) hε')
  obtain ⟨B₁, hB₁⟩ := exists_nat_ge ((28 / η) ^ 2)
  have hlog_o : ∀ᶠ n : ℕ in Filter.atTop,
      (c / 4) * Real.log (n : ℝ) ≤ (η / 4) * Real.sqrt (n : ℝ) := by
    by_cases hc0 : c = 0
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      simp only [hc0, zero_div, zero_mul]
      positivity
    · obtain ⟨B, hB⟩ := exists_nat_ge ((4 * c / η) ^ 4)
      rw [Filter.eventually_atTop]
      refine ⟨max B 1, fun n hn ↦ ?_⟩
      have hn_pos : 0 < (n : ℝ) := by
        have : 1 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast this
      have hn_B : ((4 * c / η) ^ 2) ^ 2 ≤ (n : ℝ) := by
        have h1 : (4 * c / η) ^ 4 ≤ (n : ℝ) :=
          hB.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
        linarith [show ((4 * c / η) ^ 2) ^ 2 = (4 * c / η) ^ 4 by ring]
      let t : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have hlog_t := Real.log_le_sub_one_of_pos ht_pos
      have hlog_n : Real.log (n : ℝ) = 4 * Real.log t := by
        dsimp [t]
        conv_lhs =>
          rw [← Real.sq_sqrt hn_pos.le, Real.log_pow,
            ← Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ)), Real.log_pow]
        push_cast; ring
      have ht_ge : 4 * c / η ≤ t := by
        have h1 : (4 * c / η) ^ 2 ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 * c / η) ^ 2)]
          exact Real.sqrt_le_sqrt hn_B
        dsimp [t]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * c / η)]
        exact Real.sqrt_le_sqrt h1
      have h_mul_t : c * t ≤ (η / 4) * Real.sqrt (n : ℝ) := by
        have h1 : c ≤ (η / 4) * t := by
          have := (div_le_iff₀ hη).mp ht_ge
          linarith
        have hsq_t : t * t = Real.sqrt (n : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
        calc c * t ≤ ((η / 4) * t) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
          _ = (η / 4) * (t * t) := by ring
          _ = (η / 4) * Real.sqrt (n : ℝ) := by rw [hsq_t]
      have hlog_le : Real.log (n : ℝ) ≤ 4 * t := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le hc4_div
      linarith
  have hsqrt_log : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ 2 * η * Real.sqrt (n : ℝ) := by
    rw [Filter.eventually_atTop]
    obtain ⟨B₂, hB₂⟩ := exists_nat_ge (Real.exp (1 / (2 * η)))
    refine ⟨max B₂ 2, fun n hn ↦ ?_⟩
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have h_exp : Real.exp (1 / (2 * η)) ≤ (n : ℝ) :=
      hB₂.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hlog_ge : 1 / (2 * η) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (1 / (2 * η))]
      exact Real.log_le_log (Real.exp_pos _) h_exp
    have hinv : 1 ≤ 2 * η * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * η)
      have hcancel : 2 * η * (1 / (2 * η)) = 1 := by field_simp [hη.ne']
      linarith
    rw [div_le_iff₀ hlog_pos]
    calc Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 1 := by ring
      _ ≤ Real.sqrt (n : ℝ) * (2 * η * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
      _ = 2 * η * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  filter_upwards [Filter.eventually_ge_atTop (max N₀ (max B₁ 256)), hlog_o, hsqrt_log]
    with n hn hn_log hn_s V _ G _ hcard hfree hdeg
  have hn_pos : 0 < (n : ℝ) := by
    have : 256 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    exact_mod_cast (by omega : 0 < n)
  have h256 : 256 ≤ Fintype.card V := by
    rw [hcard]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have h8_inst := eight_mul_goodFourCycleCount_le hfree h256
    (by positivity : 0 ≤ c * Real.sqrt (n : ℝ))
    (fun u ↦ by simpa [hcard] using hdeg u)
  rw [hcard] at h8_inst
  have hlow := hN₀ n (le_trans (le_max_left _ _) hn) G hcard hfree
  rw [show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num] at hlow
  have hcs : 4 * (#G.edgeFinset : ℝ) ^ 2 ≤ (n : ℝ) * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    have hdeg_sum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset V) (fun u ↦ (G.degree u : ℝ))
    rw [Finset.card_univ, hcard, hdeg_sum] at hsq
    linarith
  have hsum_deg_le : ∑ u : V, (G.degree u : ℝ) ^ 2 ≤
      28 * (#G.edgeFinset : ℝ) + 2 * (n : ℝ) ^ 2 + 4 * ε' * (n : ℝ) ^ 2 -
        c * Real.sqrt (n : ℝ) * (#G.edgeFinset : ℝ) +
        c * Real.log (n : ℝ) * (#G.edgeFinset : ℝ) +
        (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) * (#G.edgeFinset : ℝ) := by
    have h4low : 2 * ∑ u : V, (G.degree u : ℝ) ^ 2 - 28 * (#G.edgeFinset : ℝ) -
        2 * (n : ℝ) ^ 2 ≤ 4 * (goodFourCycleCount G 2 : ℝ) + 4 * ε' * (n : ℝ) ^ 2 := by
      linarith
    have h4up : 4 * (goodFourCycleCount G 2 : ℝ) ≤ ∑ u : V, (G.degree u : ℝ) ^ 2 -
        (#G.edgeFinset : ℝ) *
          (1 - Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (c * Real.sqrt (n : ℝ)) +
        (#G.edgeFinset : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by
      linarith
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hcancel : (#G.edgeFinset : ℝ) * (1 - Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
        (c * Real.sqrt (n : ℝ)) =
        c * Real.sqrt (n : ℝ) * (#G.edgeFinset : ℝ) -
          c * Real.log (n : ℝ) * (#G.edgeFinset : ℝ) := by
      field_simp [hsqrt_ne]
    rw [hcancel] at h4up
    linarith
  have hquad_raw : (#G.edgeFinset : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ 3 +
        (-(c / 4) * (n : ℝ) * Real.sqrt (n : ℝ) +
          (7 * (n : ℝ) + (c / 4) * (n : ℝ) * Real.log (n : ℝ) +
            (n : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / 4)) * (#G.edgeFinset : ℝ) +
        ε' * (n : ℝ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_deg_le hn_pos.le
    linarith
  have hB1_le : 7 * (n : ℝ) ≤ (η / 4) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hn_B₁ : (28 / η) ^ 2 ≤ (n : ℝ) :=
      hB₁.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
    have h1 : 28 / η ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 28 / η)]
      exact Real.sqrt_le_sqrt hn_B₁
    have h2 : 28 ≤ η * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hη] at h1
      linarith
    nlinarith
  have hB2_le : (c / 4) * (n : ℝ) * Real.log (n : ℝ) ≤ (η / 4) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_log hn_pos.le
    linarith
  have hB3_le : (n : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / 4 ≤
      (η / 2) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_s hn_pos.le
    linarith
  have hquad_final : (#G.edgeFinset : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ 3 +
        (-(c / 4) * (n : ℝ) * Real.sqrt (n : ℝ) + η * (n : ℝ) * Real.sqrt (n : ℝ)) *
          (#G.edgeFinset : ℝ) +
        ε' * (n : ℝ) ^ 3 := by
    have hB_tot : 7 * (n : ℝ) + (c / 4) * (n : ℝ) * Real.log (n : ℝ) +
        (n : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / 4 ≤ η * (n : ℝ) * Real.sqrt (n : ℝ) := by
      linarith
    have hBm := mul_le_mul_of_nonneg_right hB_tot (Nat.cast_nonneg #G.edgeFinset)
    linarith
  have hC_le : ε' ≤ (2 * ((-(c / 4) + Real.sqrt ((c / 4) ^ 2 + 4 * (1 / 2 : ℝ))) / 2) + c / 4) *
      η / 2 := by
    rw [← hL_eq]
  have hres := le_add_mul_rpow_of_quad_le hn_pos (Nat.cast_nonneg _) hc4_div
    (by norm_num : (0 : ℝ) < 1 / 2) hη hquad_final hC_le
  rw [← hL_eq] at hres
  have hR_eq : (L + η) * (n : ℝ) ^ ((3 : ℝ) / 2) = L * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp [η]
    ring
  rwa [hR_eq] at hres

private lemma degree_induce_eq_card_filter {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (x : ↑(S : Set V)) :
    (G.induce (S : Set V)).degree x = #(S.filter (G.Adj x.1 ·)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : ↑(S : Set V)) _ ↦ y.1)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp y.2, ((G.induce (S : Set V)).mem_neighborFinset x y).mp hy⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1⟩,
      ((G.induce (S : Set V)).mem_neighborFinset x _).mpr (Finset.mem_filter.mp hb).2, rfl⟩)

private lemma two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset = ∑ a ∈ S, #(S.filter (G.Adj a ·)) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  refine Finset.sum_bij (fun (x : ↑(S : Set V)) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_coe.mp x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, Finset.mem_coe.mpr ha⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ degree_induce_eq_card_filter G x)

private lemma card_edgeFinset_induce_eq_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (v : ↑(S : Set V)) :
    #(G.induce (S : Set V)).edgeFinset =
      #(G.induce ((S.erase v.1 : Finset V) : Set V)).edgeFinset +
        (G.induce (S : Set V)).degree v := by
  have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
  have h1 := two_mul_card_edgeFinset_induce G S
  have h2 := two_mul_card_edgeFinset_induce G (S.erase v.1)
  have hdeg := degree_induce_eq_card_filter G v
  have hins : S = insert v.1 (S.erase v.1) := (Finset.insert_erase hvS).symm
  have hnot : v.1 ∉ S.erase v.1 := Finset.notMem_erase v.1 S
  have hsum_split : ∑ a ∈ S, #(S.filter (G.Adj a ·)) =
      ∑ a ∈ S.erase v.1, #((S.erase v.1).filter (G.Adj a ·)) + 2 * #(S.filter (G.Adj v.1 ·)) := by
    conv_lhs => rw [hins, Finset.sum_insert hnot, ← hins]
    have hinner : ∀ a ∈ S.erase v.1,
        #(S.filter (G.Adj a ·)) =
          (if G.Adj a v.1 then 1 else 0) + #((S.erase v.1).filter (G.Adj a ·)) := fun a _ ↦ by
      conv_lhs => rw [hins, Finset.filter_insert]
      split_ifs with hav
      · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_filter.mp hm).1)]
        omega
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.card_filter]
    have hfilt_eq : {a ∈ S.erase v.1 | G.Adj a v.1} = S.filter (G.Adj v.1 ·) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, G.adj_comm a v.1]
      exact ⟨fun ⟨⟨_, haS⟩, hva⟩ ↦ ⟨haS, hva⟩,
        fun ⟨haS, hva⟩ ↦ ⟨⟨hva.ne.symm, haS⟩, hva⟩⟩
    rw [hfilt_eq]
    ring
  omega

private lemma sqrt_nat_le_two_thirds_diff (j : ℕ) :
    Real.sqrt (j : ℝ) ≤
      (2 / 3 : ℝ) * (((j + 1 : ℝ) ^ ((3 : ℝ) / 2)) - (j : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  rw [rpow_three_halves_eq hj0, rpow_three_halves_eq hj1]
  have h_diff_nonneg : 0 ≤ 2 * (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) -
      (j : ℝ) * Real.sqrt (j : ℝ)) - 3 * Real.sqrt (j : ℝ) := by
    have h_eq : 2 * (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) - (j : ℝ) * Real.sqrt (j : ℝ)) -
        3 * Real.sqrt (j : ℝ) =
        2 * ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) - (2 * (j : ℝ) + 3) * Real.sqrt (j : ℝ) := by
      ring
    rw [h_eq, sub_nonneg]
    have hsq_le : ((2 * (j : ℝ) + 3) * Real.sqrt (j : ℝ)) ^ 2 ≤
        (2 * ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ^ 2 := by
      have hsj : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hj0
      have hsj1 : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt hj1
      calc ((2 * (j : ℝ) + 3) * Real.sqrt (j : ℝ)) ^ 2
          = (2 * (j : ℝ) + 3) ^ 2 * Real.sqrt (j : ℝ) ^ 2 := by ring
        _ = (2 * (j : ℝ) + 3) ^ 2 * (j : ℝ) := by rw [hsj]
        _ = 4 * ((j : ℝ) + 1) ^ 3 - (3 * (j : ℝ) + 4) := by ring
        _ ≤ 4 * ((j : ℝ) + 1) ^ 3 := by linarith
        _ = (2 * ((j : ℝ) + 1)) ^ 2 * ((j : ℝ) + 1) := by ring
        _ = (2 * ((j : ℝ) + 1)) ^ 2 * Real.sqrt ((j : ℝ) + 1) ^ 2 := by rw [hsj1]
        _ = (2 * ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  linarith

private lemma sqrt_succ_nat_le (j : ℕ) :
    Real.sqrt ((j : ℝ) + 1) ≤
      (2 / 3 : ℝ) * (((j + 1 : ℝ) ^ ((3 : ℝ) / 2)) - (j : ℝ) ^ ((3 : ℝ) / 2)) + 1 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt (j : ℝ) + 1 := by
    have hsq : (Real.sqrt ((j : ℝ) + 1)) ^ 2 ≤ (Real.sqrt (j : ℝ) + 1) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have hsj : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hj0
      have hspos : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  exact h1.trans (by linarith [sqrt_nat_le_two_thirds_diff j])

private lemma exists_induce_minDegree_ge_sqrt_step {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c) :
    ∃ S : Finset (Fin n),
      (#G.edgeFinset : ℝ) ≤
        (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) +
          (2 / 3 : ℝ) * c * ((n : ℝ) ^ ((3 : ℝ) / 2) - (#S : ℝ) ^ ((3 : ℝ) / 2)) +
          c * ((n - #S : ℕ) : ℝ) ∧
      ∀ v : ↑(S : Set (Fin n)), c * Real.sqrt (#S : ℝ) ≤
        ((G.induce (S : Set (Fin n))).degree v : ℝ) := by
  have step : ∀ k : ℕ, ∀ S : Finset (Fin n), #S = k →
      ∃ T : Finset (Fin n), T ⊆ S ∧
        (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
          (#(G.induce (T : Set (Fin n))).edgeFinset : ℝ) +
            (2 / 3 : ℝ) * c * ((#S : ℝ) ^ ((3 : ℝ) / 2) - (#T : ℝ) ^ ((3 : ℝ) / 2)) +
            c * ((#S - #T : ℕ) : ℝ) ∧
        ∀ v : ↑(T : Set (Fin n)), c * Real.sqrt (#T : ℝ) ≤
          ((G.induce (T : Set (Fin n))).degree v : ℝ) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro S hSk
      by_cases hall : ∀ v : ↑(S : Set (Fin n)),
          c * Real.sqrt (#S : ℝ) ≤ ((G.induce (S : Set (Fin n))).degree v : ℝ)
      · refine ⟨S, subset_rfl, ?_, hall⟩
        simp
      · push Not at hall
        obtain ⟨v, hv_lt⟩ := hall
        have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
        have her_card : #(S.erase v.1) < k := by
          rw [Finset.card_erase_of_mem hvS, hSk]
          have : 1 ≤ #S := Finset.card_pos.mpr ⟨v.1, hvS⟩
          omega
        obtain ⟨T, hTS', hT_edge, hT_deg⟩ := ih #(S.erase v.1) her_card (S.erase v.1) rfl
        have hTS : T ⊆ S := hTS'.trans (Finset.erase_subset _ _)
        have hdel := card_edgeFinset_induce_eq_erase_add_degree G v
        have hcard_er : #(S.erase v.1) + 1 = #S := by
          rw [Finset.card_erase_of_mem hvS]
          have : 1 ≤ #S := Finset.card_pos.mpr ⟨v.1, hvS⟩
          omega
        have hdel_real : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
            (#(G.induce ((S.erase v.1 : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) +
              c * Real.sqrt (#S : ℝ) := by
          have hcast : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) =
              (#(G.induce ((S.erase v.1 : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) +
                ((G.induce (S : Set (Fin n))).degree v : ℝ) := by exact_mod_cast hdel
          linarith
        have hsqrt_step : c * Real.sqrt (#S : ℝ) ≤
            (2 / 3 : ℝ) * c * ((#S : ℝ) ^ ((3 : ℝ) / 2) - (#(S.erase v.1) : ℝ) ^ ((3 : ℝ) / 2)) +
              c := by
          have h1 := sqrt_succ_nat_le #(S.erase v.1)
          have h2 : (#(S.erase v.1) : ℝ) + 1 = (#S : ℝ) := by exact_mod_cast hcard_er
          rw [h2] at h1
          have hm := mul_le_mul_of_nonneg_left h1 hc
          linarith
        have hcard_T_le : #T ≤ #(S.erase v.1) := Finset.card_le_card hTS'
        have hdiff_eq : ((#S - #T : ℕ) : ℝ) = ((#(S.erase v.1) - #T : ℕ) : ℝ) + 1 := by
          have : #S - #T = (#(S.erase v.1) - #T) + 1 := by omega
          exact_mod_cast this
        refine ⟨T, hTS, ?_, hT_deg⟩
        rw [hdiff_eq]
        linarith
  obtain ⟨S, _, hS_edge, hS_deg⟩ := step #(Finset.univ : Finset (Fin n)) Finset.univ rfl
  have e_univ : #G.edgeFinset =
      #(G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
    have h2G := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have h2U := two_mul_card_edgeFinset_induce G Finset.univ
    have hsum_deg : ∑ v : Fin n, G.degree v =
        ∑ a ∈ (Finset.univ : Finset (Fin n)), #(Finset.univ.filter (G.Adj a ·)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
    omega
  refine ⟨S, ?_, hS_deg⟩
  rw [Nat.cast_inj.mpr e_univ]
  simpa [Finset.card_univ] using hS_edge

/-- **Theorem 1.2 (`thm: upper and lower bound of B2`)**: for every $\varepsilon > 0$ and all
sufficiently large $n$,
$\mathrm{ex}(n, B_2) \le \frac{2}{\sqrt{11}} (1 + \varepsilon) n^{3/2}$. -/
theorem eventually_extremalNumber_bookCycleGraph_two_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.extremalNumber n (bookCycleGraph 2) : ℝ) ≤
        (2 / Real.sqrt 11) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let c : ℝ := 3 / Real.sqrt 11
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have h11_pos : (0 : ℝ) < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hcoeff_eq : (-c + Real.sqrt (c ^ 2 + 32)) / 8 = 2 / 3 * c := by
    have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have hrad : c ^ 2 + 32 = (19 / Real.sqrt 11) ^ 2 := by
      dsimp [c]
      field_simp [h11_pos.ne']
      rw [hsq11]
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    dsimp [c]
    ring
  have h23c_eq : 2 / 3 * c = 2 / Real.sqrt 11 := by
    dsimp [c]
    ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_card_edgeFinset_le_of_minDegree_ge hc_pos.le (half_pos hε))
  obtain ⟨B_n, hB_n⟩ := exists_nat_ge ((((N₀ : ℝ) ^ 2 + c) / (2 / Real.sqrt 11 * (ε / 2))) ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨max B_n 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  let R : ℝ := (2 / Real.sqrt 11) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hR_nonneg : 0 ≤ R := by positivity
  suffices hnat : SimpleGraph.extremalNumber n (bookCycleGraph 2) ≤ ⌊R⌋₊ by
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hR_nonneg)
  rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  classical
  refine Nat.le_floor ?_
  obtain ⟨S, hdel, hS_deg⟩ := exists_induce_minDegree_ge_sqrt_step G hc_pos.le
  have hn'_le_n : #S ≤ n := by
    calc #S ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hn'_nonneg : 0 ≤ (#S : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hsub_le_n : ((n - #S : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #S
  have hn_B : (((N₀ : ℝ) ^ 2 + c) / (2 / Real.sqrt 11 * (ε / 2))) ^ 2 ≤ (n : ℝ) :=
    hB_n.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
  have hsqrt_ge : ((N₀ : ℝ) ^ 2 + c) / (2 / Real.sqrt 11 * (ε / 2)) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ((N₀ : ℝ) ^ 2 + c) / (2 / Real.sqrt 11 * (ε / 2)))]
    exact Real.sqrt_le_sqrt hn_B
  have hN0_bound : (N₀ : ℝ) ^ 2 + c ≤ (2 / Real.sqrt 11 * (ε / 2)) * Real.sqrt (n : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 / Real.sqrt 11 * (ε / 2))).mp hsqrt_ge
    linarith
  have hcn_le : c * ((n - #S : ℕ) : ℝ) ≤
      (2 / Real.sqrt 11) * (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq hn_pos.le]
    have hc_le : c ≤ (2 / Real.sqrt 11 * (ε / 2)) * Real.sqrt (n : ℝ) := by
      have hsq_nonneg : 0 ≤ (N₀ : ℝ) ^ 2 := sq_nonneg _
      linarith
    have h1 : c * ((n - #S : ℕ) : ℝ) ≤ c * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsub_le_n hc_pos.le
    have h2 := mul_le_mul_of_nonneg_right hc_le hn_pos.le
    linarith
  by_cases hn'_lt : #S < N₀
  · have hS_edges_nat : #(G.induce (S : Set (Fin n))).edgeFinset ≤ N₀ ^ 2 := by
      have h2 := two_mul_card_edgeFinset_induce G S
      have hsum_le : ∑ a ∈ S, #(S.filter (G.Adj a ·)) ≤ #S * #S := by
        calc ∑ a ∈ S, #(S.filter (G.Adj a ·))
            ≤ ∑ _a ∈ S, #S := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
          _ = #S * #S := by rw [Finset.sum_const, smul_eq_mul]
      have hsq : #S * #S ≤ N₀ ^ 2 := by rw [← sq]; exact Nat.pow_le_pow_left hn'_lt.le 2
      omega
    have hS_edges : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
      exact_mod_cast hS_edges_nat
    have hS_plus : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) + c * ((n - #S : ℕ) : ℝ) ≤
        (2 / Real.sqrt 11) * ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq hn_pos.le]
      have h1 : (N₀ : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 * (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
        nlinarith [sq_nonneg (N₀ : ℝ)]
      have h2 : c * ((n - #S : ℕ) : ℝ) ≤ c * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsub_le_n hc_pos.le
      have h3 : (N₀ : ℝ) ^ 2 * (n : ℝ) + c * (n : ℝ) ≤
          (2 / Real.sqrt 11) * (ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hN0_bound hn_pos.le]
      have heps_nonneg : 0 ≤ (2 / Real.sqrt 11) * (ε / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        positivity
      linarith [hS_edges]
    have hdel_le : (2 / 3 : ℝ) * c * ((n : ℝ) ^ ((3 : ℝ) / 2) - (#S : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (2 / Real.sqrt 11) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← h23c_eq]
      have h23c_nonneg : 0 ≤ 2 / 3 * c := by positivity
      have hsub : (n : ℝ) ^ ((3 : ℝ) / 2) - (#S : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
        linarith
      have hm := mul_le_mul_of_nonneg_left hsub h23c_nonneg
      linarith
    have hR_eq : (2 / Real.sqrt 11) * (n : ℝ) ^ ((3 : ℝ) / 2) +
        (2 / Real.sqrt 11) * ε * (n : ℝ) ^ ((3 : ℝ) / 2) = R := by
      dsimp [R]; ring
    linarith
  · push Not at hn'_lt
    let H := G.induce (S : Set (Fin n))
    have hcardH : Fintype.card ↑(S : Set (Fin n)) = #S := Fintype.card_coe S
    have hfreeH : (bookCycleGraph 2).Free H := by
      rintro ⟨f⟩
      exact hfree ⟨(SimpleGraph.Copy.induce G (S : Set (Fin n))).comp f⟩
    have hlem := hN₀ #S hn'_lt H hcardH hfreeH (fun u ↦ by simpa [c, hcardH] using hS_deg u)
    rw [hcoeff_eq, h23c_eq] at hlem
    have hrpow_le : (#S : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq (Nat.cast_nonneg #S), rpow_three_halves_eq hn_pos.le]
      have hsn : (#S : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn'_le_n
      exact mul_le_mul hsn (Real.sqrt_le_sqrt hsn) (Real.sqrt_nonneg _) hn_pos.le
    have h1 : (2 / Real.sqrt 11) * (1 + ε / 2) * (#S : ℝ) ^ ((3 : ℝ) / 2) +
        (2 / 3 : ℝ) * c * ((n : ℝ) ^ ((3 : ℝ) / 2) - (#S : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (2 / Real.sqrt 11) * (1 + ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_left hrpow_le
        (by positivity : 0 ≤ (2 / Real.sqrt 11) * (ε / 2))
      rw [← h23c_eq] at hm ⊢
      linarith
    have hR_eq : (2 / Real.sqrt 11) * (1 + ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) +
        (2 / Real.sqrt 11) * (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) = R := by
      dsimp [R]; ring
    linarith

end SectionThreeAsymptotics

end Papers.arxiv_2604_11366
