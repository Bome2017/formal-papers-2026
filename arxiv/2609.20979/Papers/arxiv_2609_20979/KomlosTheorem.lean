module

/- Source paper attribution (adapted work):
   Title: "An elementary proof of the Komlós conjecture"
   Authors: Sankeerth Rao Karingula, Shachar Lovett
   Source: arXiv:2609.20979v2 (https://arxiv.org/abs/2609.20979v2)
   Copyright (c) 2026 Sankeerth Rao Karingula, Shachar Lovett. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: Section 5 of CC BY 4.0 (provided without warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
   this adapted work does not imply endorsement by the original authors. -/

public import Papers.arxiv_2609_20979.Balancing
public import Papers.arxiv_2609_20979.CubeRounding

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational

/-!
# An Elementary Proof of the Komlós Conjecture

This module completes the elementary proof of the Komlós conjecture with universal constant $C = 36$
by combining the combinatorial vector-balancing lemma (`Papers.«arxiv-2609.20979».Balancing`) and
the near-invariant rational cube distribution (`Papers.«arxiv-2609.20979».CubeRounding`), then
extending from rational vectors to arbitrary real vectors by coordinatewise truncation toward zero
and the pigeonhole principle over the finite set of sign vectors $\{-1, 1\}^n$. Everything is
proved under standard Lean axioms. All declarations reside in `namespace Papers.«arxiv-2609.20979»`.

## Main declarations

- `komlos_rat`, `komlos_rat_coord`: the rational Komlós theorem with bound $36$ in the $\ell_\infty$
  norm and coordinatewise form.
- `komlos_euclidean`, `komlos_euclidean_coord`: the full Komlós theorem for arbitrary real vectors
  $v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$, yielding signs
  $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ with
  $\|\sum_{i=1}^n \varepsilon_i v_i\|_\infty \le 36$.
- `komlos_seq_hasDiscrepancyAtMost`: canonical `Discrepancy` bridge showing every
  `Discrepancy.IsKomlosSeq` satisfies `Discrepancy.HasDiscrepancyAtMost v 36`.
- `komlos_conjecture_proved`, `komlos_conjecture_seq`: resolution of the Komlós conjecture in both
  `EuclideanSpace ℝ (Fin d)` form and canonical `Discrepancy` form.
- `exists_komlos_irrational_fin2`,
  `exists_isKomlosSeq_not_isBeckFialaSeq_hasDiscrepancyAtMost_36`,
  `exists_not_komlos_bound_without_norm_le_one`: non-vacuity and sharpness witnesses on irrational
  Euclidean unit vectors, non-Beck--Fiala Komlós sequences, and vectors violating $\|v_i\|_2 \le 1$.

## Source correspondence

Source file: `komlos.tex` (Section 1, "Introduction"):

- Conjecture (Komlós conjecture, `komlos.tex:71-79`):
  `komlos_conjecture_proved`, `komlos_conjecture_seq`.
- Theorem `\label{thm:komlos}` (`komlos.tex:120-127`, proof at `komlos.tex:206-220`):
  `komlos_rat`, `komlos_rat_coord`, `komlos_euclidean`, `komlos_euclidean_coord`,
  `komlos_seq_hasDiscrepancyAtMost`.
-/

public section

namespace Papers.arxiv_2609_20979

open Finsupp
open Discrepancy

/-! ### Part 1: Rational Komlós Theorem -/

/-- For rational vectors $v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$, there exist
signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ such that
$\|\sum_{i=1}^n \varepsilon_i v_i\|_\infty \le 36$. -/
theorem komlos_rat {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv_rat : ∀ (i : Fin n) (k : Fin d), ∃ q : ℚ, v i k = q)
    (hv_norm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖WithLp.ofLp (∑ i : Fin n, ε i • v i)‖ ≤ 36 := by
  obtain ⟨P, hP_prob, hP_supp, hP_mean, hP_shift⟩ :=
    exists_cube_probMeasure v hv_rat hv_norm
  let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (1 / 6 : ℝ) • v i
  have hw_shift : ∀ i : Fin n, shiftDist P ((6 : ℝ) • w i) ≤ 1 / 3 := by
    intro i
    have h6 : (6 : ℝ) • w i = v i := by
      simp [w, smul_smul]
    rw [h6]
    exact hP_shift i
  obtain ⟨ε, hε, hmem⟩ :=
    exists_signVector_mean_add_mem_convexHull_support_euclidean w hP_prob hw_shift
  rw [hP_mean, zero_add] at hmem
  have hsum : ∑ i : Fin n, ε i • w i = (1 / 6 : ℝ) • ∑ i : Fin n, ε i • v i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact smul_comm (ε i) (1 / 6 : ℝ) (v i)
  rw [hsum] at hmem
  have hcube : (1 / 6 : ℝ) • ∑ i : Fin n, ε i • v i ∈ cubeSet d :=
    convexHull_min hP_supp (convex_cubeSet d) hmem
  rw [mem_cubeSet_iff_norm_ofLp_le_six] at hcube
  have hnorm :
      ‖WithLp.ofLp ((1 / 6 : ℝ) • ∑ i : Fin n, ε i • v i)‖ =
        (1 / 6 : ℝ) * ‖WithLp.ofLp (∑ i : Fin n, ε i • v i)‖ := by
    rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  rw [hnorm] at hcube
  exact ⟨ε, hε, by linarith⟩

/-- Coordinatewise form of the rational Komlós theorem: for rational vectors
$v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$, there exist signs
$\varepsilon \in \{-1, 1\}^n$ such that $|(\sum_{i=1}^n \varepsilon_i v_i)_k| \le 36$ for every
coordinate $k$. -/
theorem komlos_rat_coord {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv_rat : ∀ (i : Fin n) (k : Fin d), ∃ q : ℚ, v i k = q)
    (hv_norm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : Fin d, |(∑ i : Fin n, ε i • v i) k| ≤ 36 := by
  obtain ⟨ε, hε, hbd⟩ := komlos_rat v hv_rat hv_norm
  refine ⟨ε, hε, fun k ↦ ?_⟩
  have hk := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)).mp hbd k
  simpa [Real.norm_eq_abs] using hk

/-! ### Part 2: Coordinatewise Rational Truncation and Real-Vector Komlós Theorem -/

/-- Truncate a real number $x$ toward zero to a rational multiple of $1 / (m + 1)$. -/
private noncomputable def truncTowardZero (m : ℕ) (x : ℝ) : ℚ :=
  if 0 ≤ x then
    (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℚ) / ((m + 1 : ℕ) : ℚ)
  else
    -((⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℚ) / ((m + 1 : ℕ) : ℚ))

private lemma truncTowardZero_cast_of_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (truncTowardZero m x : ℝ) =
      (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  unfold truncTowardZero
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

private lemma truncTowardZero_cast_of_neg (m : ℕ) {x : ℝ} (hx : x < 0) :
    (truncTowardZero m x : ℝ) =
      -((⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  unfold truncTowardZero
  rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hx h).elim)]
  rw [Rat.cast_neg, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

private lemma abs_truncTowardZero_le (m : ℕ) (x : ℝ) :
    |(truncTowardZero m x : ℝ)| ≤ |x| := by
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [truncTowardZero_cast_of_nonneg m hx]
    have h0 : (0 : ℝ) ≤ (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hN.le hx)
    have hle : (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * x := Int.floor_le _
    rw [abs_of_nonneg (div_nonneg h0 hN.le), abs_of_nonneg hx, div_le_iff₀ hN]
    linarith
  · rw [truncTowardZero_cast_of_neg m hx]
    have hx' : 0 ≤ -x := by linarith
    have h0 : (0 : ℝ) ≤ (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hN.le hx')
    have hle : (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (-x) := Int.floor_le _
    rw [abs_neg, abs_of_nonneg (div_nonneg h0 hN.le), abs_of_neg hx, div_le_iff₀ hN]
    linarith

private lemma abs_truncTowardZero_sub_le (m : ℕ) (x : ℝ) :
    |(truncTowardZero m x : ℝ) - x| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [truncTowardZero_cast_of_nonneg m hx, abs_le]
    have hle : (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * x := Int.floor_le _
    have hlt : ((m + 1 : ℕ) : ℝ) * x - 1 < (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have h1 : x - 1 / ((m + 1 : ℕ) : ℝ) ≤
        (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hN]
      have hmul : (x - 1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * x - 1 := by
        field_simp [hN.ne']
      linarith
    have h2 : (⌊((m + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ x := by
      rw [div_le_iff₀ hN]
      linarith
    constructor <;> linarith
  · rw [truncTowardZero_cast_of_neg m hx, abs_le]
    have hle : (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (-x) := Int.floor_le _
    have hlt : ((m + 1 : ℕ) : ℝ) * (-x) - 1 < (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have h1 : (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ -x := by
      rw [div_le_iff₀ hN]
      linarith
    have h2 : -x - 1 / ((m + 1 : ℕ) : ℝ) ≤
        (⌊((m + 1 : ℕ) : ℝ) * (-x)⌋ : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hN]
      have hmul : (-x - 1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (-x) - 1 := by
        field_simp [hN.ne']
      linarith
    constructor <;> linarith

private noncomputable def truncVec {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ratToEuclidean (fun k ↦ truncTowardZero m (u k))

private lemma truncVec_apply {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    truncVec m u k = (truncTowardZero m (u k) : ℝ) :=
  ratToEuclidean_apply _ k

private lemma norm_truncVec_le {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖truncVec m u‖ ≤ ‖u‖ := by
  have hsq : ‖truncVec m u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [truncVec_apply]
    exact sq_le_sq.mpr (abs_truncTowardZero_le m (u k))
  nlinarith [norm_nonneg (truncVec m u), norm_nonneg u]

/-- Coordinatewise form of the Komlós theorem: for arbitrary real vectors
$v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$, there exist signs
$\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ such that
$|(\sum_{i=1}^n \varepsilon_i v_i)_k| \le 36$ for every coordinate $k$. -/
theorem komlos_euclidean_coord {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : Fin d, |(∑ i : Fin n, ε i • v i) k| ≤ 36 := by
  let w : ℕ → Fin n → EuclideanSpace ℝ (Fin d) := fun m i ↦ truncVec m (v i)
  have hrat : ∀ m : ℕ, ∃ b : Fin n → Bool,
      ∀ k : Fin d, |(∑ i : Fin n, signVecOfBool b i • w m i) k| ≤ 36 := by
    intro m
    have hw_rat : ∀ (i : Fin n) (k : Fin d), ∃ q : ℚ, w m i k = q :=
      fun i k ↦ ⟨truncTowardZero m (v i k), truncVec_apply m (v i) k⟩
    have hw_norm : ∀ i : Fin n, ‖w m i‖ ≤ 1 :=
      fun i ↦ (norm_truncVec_le m (v i)).trans (hv i)
    obtain ⟨ε, hε, hbd⟩ := komlos_rat_coord (w m) hw_rat hw_norm
    obtain ⟨b, rfl⟩ := exists_bool_eq_signVecOfBool hε
    exact ⟨b, hbd⟩
  choose bSeq hbSeq using hrat
  obtain ⟨b, hinf⟩ := Finite.exists_infinite_fiber bSeq
  refine ⟨signVecOfBool b, isSignVector_signVecOfBool b, fun k ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set S : ℝ := |(∑ i : Fin n, signVecOfBool b i • v i) k|
  set δ : ℝ := S - 36
  have hδ : 0 < δ := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) / δ)
  obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt M
  have hbm : bSeq m = b := hm_mem
  have hm_bd : |(∑ i : Fin n, signVecOfBool b i • w m i) k| ≤ 36 := by
    simpa [hbm] using hbSeq m k
  have hdiff :
      (∑ i : Fin n, signVecOfBool b i • v i) k -
        (∑ i : Fin n, signVecOfBool b i • w m i) k =
      ∑ i : Fin n, signVecOfBool b i * (v i k - w m i k) := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiff_abs :
      |(∑ i : Fin n, signVecOfBool b i • v i) k -
        (∑ i : Fin n, signVecOfBool b i • w m i) k| ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [hdiff]
    calc
      |∑ i : Fin n, signVecOfBool b i * (v i k - w m i k)|
          ≤ ∑ i : Fin n, |signVecOfBool b i * (v i k - w m i k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |w m i k - v i k| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(isSignVector_signVecOfBool b).abs_mul, abs_sub_comm]
      _ ≤ ∑ _i : Fin n, (1 / ((m + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [w, truncVec_apply] using abs_truncTowardZero_sub_le m (v i k)
      _ = (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        simp [div_eq_mul_inv]
  have hS_le : S ≤ 36 + (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have htri :
        S ≤ |(∑ i : Fin n, signVecOfBool b i • w m i) k| +
          |(∑ i : Fin n, signVecOfBool b i • v i) k -
            (∑ i : Fin n, signVecOfBool b i • w m i) k| := by
      have hsub := abs_add_le
        ((∑ i : Fin n, signVecOfBool b i • w m i) k)
        ((∑ i : Fin n, signVecOfBool b i • v i) k -
          (∑ i : Fin n, signVecOfBool b i • w m i) k)
      simpa [S] using hsub
    linarith
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hM_lt_m : (M : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_of_lt hm_gt
  have hn_lt : (n : ℝ) / ((m + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : (n : ℝ) < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    nlinarith
  linarith

/-- The Komlós theorem on `EuclideanSpace ℝ (Fin d)`: for any $v_1, \dots, v_n \in \mathbb{R}^d$
with $\|v_i\|_2 \le 1$, there exist signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ such
that $\|\sum_{i=1}^n \varepsilon_i v_i\|_\infty \le 36$. -/
theorem komlos_euclidean {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖WithLp.ofLp (∑ i : Fin n, ε i • v i)‖ ≤ 36 := by
  obtain ⟨ε, hε, hbd⟩ := komlos_euclidean_coord v hv
  refine ⟨ε, hε, (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)).mpr fun k ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hbd k

/-! ### Part 3: Canonical `Discrepancy` Bridges and Resolution of the Komlós Conjecture -/

/-- Canonical `Discrepancy` bridge: every Komlós sequence $v : \mathrm{Fin}\,n \to \mathrm{Fin}\,d
\to \mathbb{R}$ has classical discrepancy at most $36$. -/
theorem komlos_seq_hasDiscrepancyAtMost {n d : ℕ} {v : Fin n → Fin d → ℝ}
    (hv : Discrepancy.IsKomlosSeq v) :
    Discrepancy.HasDiscrepancyAtMost v 36 := by
  have hv' : ∀ i : Fin n, ‖WithLp.toLp 2 (v i)‖ ≤ 1 :=
    isKomlosSeq_iff_norm_toLp_le_one.mp hv
  obtain ⟨ε, hε, hbd⟩ := komlos_euclidean_coord (fun i ↦ WithLp.toLp 2 (v i)) hv'
  refine hasDiscrepancyAtMost_iff.mpr ⟨ε, hε, fun k ↦ ?_⟩
  have hsum : (∑ i : Fin n, ε i • WithLp.toLp 2 (v i)) k = ∑ i : Fin n, ε i * v i k := by
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
  simpa [hsum] using hbd k

/-- Resolution of the Komlós conjecture on `EuclideanSpace ℝ (Fin d)`: there exists a universal
constant $C > 0$ (witnessed by $C = 36$) such that for all positive integers $n, d$ and all
$v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$, there exist signs
$\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ with
$\|\sum_{i=1}^n \varepsilon_i v_i\|_\infty \le C$. -/
theorem komlos_conjecture_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ), 0 < n → 0 < d →
      ∀ v : Fin n → EuclideanSpace ℝ (Fin d), (∀ i : Fin n, ‖v i‖ ≤ 1) →
        ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
          ‖WithLp.ofLp (∑ i : Fin n, ε i • v i)‖ ≤ C :=
  ⟨36, by norm_num, fun _ _ _ _ v hv ↦ komlos_euclidean v hv⟩

/-- Resolution of the Komlós conjecture in canonical `Discrepancy` form: there exists a universal
constant $C > 0$ (witnessed by $C = 36$) such that for all positive integers $n, d$, every Komlós
sequence $v : \mathrm{Fin}\,n \to \mathrm{Fin}\,d \to \mathbb{R}$ satisfies
`Discrepancy.HasDiscrepancyAtMost v C`. -/
theorem komlos_conjecture_seq :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ), 0 < n → 0 < d →
      ∀ v : Fin n → Fin d → ℝ, Discrepancy.IsKomlosSeq v →
        Discrepancy.HasDiscrepancyAtMost v C :=
  ⟨36, by norm_num, fun _ _ _ _ _ hv ↦ komlos_seq_hasDiscrepancyAtMost hv⟩

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

private lemma not_exists_rat_eq_inv_sqrt_two : ¬ ∃ q : ℚ, (1 / Real.sqrt 2 : ℝ) = q := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hq
    linarith
  have hsqrt : (q⁻¹ : ℚ) = Real.sqrt 2 := by
    rw [Rat.cast_inv, ← hq, one_div, inv_inv]
  exact irrational_sqrt_two ⟨q⁻¹, hsqrt⟩

private lemma not_exists_rat_eq_neg_inv_sqrt_two : ¬ ∃ q : ℚ, -(1 / Real.sqrt 2 : ℝ) = q := by
  rintro ⟨q, hq⟩
  refine not_exists_rat_eq_inv_sqrt_two ⟨-q, ?_⟩
  rw [Rat.cast_neg, ← hq, neg_neg]

/-- Non-vacuity witness on irrational Euclidean unit vectors in $\mathbb{R}^2$: the orthogonal
unit vectors $(1/\sqrt{2}, 1/\sqrt{2})$ and $(1/\sqrt{2}, -1/\sqrt{2})$ have no rational
coordinates, satisfy $\|v_i\|_2 = 1$, and admit signs $\varepsilon \in \{-1, 1\}^2$ with
$\|\sum_{i=1}^2 \varepsilon_i v_i\|_\infty \le 36$. -/
theorem exists_komlos_irrational_fin2 :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ (i : Fin 2) (k : Fin 2), ¬ ∃ q : ℚ, v i k = q) ∧
      (∀ i : Fin 2, ‖v i‖ = 1) ∧
      ∃ ε : Fin 2 → ℝ, Discrepancy.IsSignVector ε ∧
        ‖WithLp.ofLp (∑ i : Fin 2, ε i • v i)‖ ≤ 36 := by
  let a : ℝ := 1 / Real.sqrt 2
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![a, a], WithLp.toLp 2 ![a, -a]]
  have hv_irr : ∀ (i : Fin 2) (k : Fin 2), ¬ ∃ q : ℚ, v i k = q := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact not_exists_rat_eq_inv_sqrt_two
    · exact not_exists_rat_eq_inv_sqrt_two
    · exact not_exists_rat_eq_inv_sqrt_two
    · exact not_exists_rat_eq_neg_inv_sqrt_two
  have hv_norm : ∀ i : Fin 2, ‖v i‖ = 1 := by
    intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;>
        simp [v, a, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
        norm_num
    nlinarith [norm_nonneg (v i)]
  exact ⟨v, hv_irr, hv_norm, komlos_euclidean v (fun i ↦ (hv_norm i).le)⟩

/-- Non-vacuity witness for `komlos_seq_hasDiscrepancyAtMost`: there exists a Komlós sequence in
$\mathbb{R}^2$ that is not a Beck--Fiala sequence and satisfies
`Discrepancy.HasDiscrepancyAtMost v 36`. -/
theorem exists_isKomlosSeq_not_isBeckFialaSeq_hasDiscrepancyAtMost_36 :
    ∃ v : Fin 2 → Fin 2 → ℝ,
      Discrepancy.IsKomlosSeq v ∧ ¬ Discrepancy.IsBeckFialaSeq v ∧
      Discrepancy.HasDiscrepancyAtMost v 36 := by
  obtain ⟨v, hvK, hvBF⟩ := exists_isKomlosSeq_not_isBeckFialaSeq (n := 2) (ι := Fin 2)
  exact ⟨v, hvK, hvBF, komlos_seq_hasDiscrepancyAtMost hvK⟩

/-- Sharpness witness showing the norm hypothesis $\|v_i\|_2 \le 1$ cannot be omitted: a single
vector of norm $37$ in $\mathbb{R}^1$ admits no sign vector achieving $\ell_\infty$ discrepancy
at most $36$. -/
theorem exists_not_komlos_bound_without_norm_le_one :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 1),
      1 < ‖v 0‖ ∧
      ∀ ε : Fin 1 → ℝ, Discrepancy.IsSignVector ε →
        36 < ‖WithLp.ofLp (∑ i : Fin 1, ε i • v i)‖ := by
  let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![37]
  have hv_norm : ‖v 0‖ = 37 := by
    have hsq : ‖v 0‖ ^ 2 = 37 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [v]
    nlinarith [norm_nonneg (v 0)]
  refine ⟨v, by linarith, fun ε hε ↦ ?_⟩
  have hsum : ‖WithLp.ofLp (∑ i : Fin 1, ε i • v i)‖ = 37 := by
    rw [Fin.sum_univ_one, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, hε.abs_eq_one 0,
      one_mul]
    have h0 : ‖WithLp.ofLp (v 0)‖ = 37 := by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 37)).mpr fun k ↦ ?_
        fin_cases k
        simp [v]
      · have hk := norm_le_pi_norm (WithLp.ofLp (v 0)) (0 : Fin 1)
        simpa [v] using hk
    exact h0
  linarith

end Papers.arxiv_2609_20979
