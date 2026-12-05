module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_36790.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spectral Exit-Time Tail Bound for Killed Simple Symmetric Random Walk

This module formalizes Lemma 3.4 (`\label{lem-3.4}`, `\eqref{lem-3.4-a}`, `\eqref{3.2}`, and
`\eqref{lem-3.4-b}`) of `arXiv:2610.36790v1` unconditionally under standard Lean axioms.

We define the killed transition matrix `killedSSRWMatrix i` on `Fin (i - 1)` (representing
interior states `{1, ..., i - 1}` via `x ↦ x + 1`), establish the orthonormal Dirichlet
eigenbasis `dirichletMode i r`, prove the spectral power expansion for
`(killedSSRWMatrix i ^ n) x y`, derive the even-time spectral lower bound via `Real.sum_sin` and
`Real.sum_cos`, and bridge matrix powers to the exit time of any fair `±1` random walk `ξ` on
any probability space `(Ω, P)`.

## Main declarations

* `Papers.arxiv_2610_36790.killedSSRWMatrix`: killed transition kernel on `Fin (i - 1)`.
* `Papers.arxiv_2610_36790.dirichletMode`: normalized Dirichlet eigenfunctions on `Fin (i - 1)`.
* `Papers.arxiv_2610_36790.sum_dirichletMode_mul`: orthonormality of the Dirichlet modes.
* `Papers.arxiv_2610_36790.killedSSRWMatrix_mulVec_dirichletMode`: eigenvalue equation.
* `Papers.arxiv_2610_36790.killedSSRWMatrix_pow_apply`: spectral expansion of matrix powers.
* `Papers.arxiv_2610_36790.sum_killedSSRWMatrix_pow_two_mul_ge`: even-time exit-time lower
  bound `\eqref{lem-3.4-a}` at the transition-matrix level.
* `Papers.arxiv_2610_36790.ssrw_stay_prob_eq_killedSSRWMatrix_pow`: identification of stay
  probabilities of any fair `±1` walk with `(killedSSRWMatrix i ^ n) ⟨0, _⟩ y`.
* `Papers.arxiv_2610_36790.ssrw_ae_exit`: almost-sure exit from `{0, ..., i - 2}`.
* `Papers.arxiv_2610_36790.ssrw_exitTime_tail_ge`: Lemma 3.4 (`\eqref{lem-3.4-a}`).

## Source correspondence

* Section 3.3, Lemma 3.4, Equations `\eqref{lem-3.4-a}`,
  `\eqref{3.2}`, and `\eqref{lem-3.4-b}` of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36790

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

/-! ### 1. Killed transition kernel and Dirichlet modes -/

section Definitions

/-- Transition matrix of simple symmetric random walk on `{1, ..., i - 1}` killed upon hitting
`{0, i}`, indexed by `Fin (i - 1)` (`x` corresponds to state `x.1 + 1`). -/
noncomputable def killedSSRWMatrix (i : ℕ) : Matrix (Fin (i - 1)) (Fin (i - 1)) ℝ :=
  Matrix.of fun x y ↦ if |(x.1 : ℤ) - (y.1 : ℤ)| = 1 then (1 / 2 : ℝ) else 0

theorem killedSSRWMatrix_def (i : ℕ) :
    killedSSRWMatrix i =
      Matrix.of fun x y ↦ if |(x.1 : ℤ) - (y.1 : ℤ)| = 1 then (1 / 2 : ℝ) else 0 := by rfl

@[simp]
theorem killedSSRWMatrix_apply (i : ℕ) (x y : Fin (i - 1)) :
    killedSSRWMatrix i x y = if |(x.1 : ℤ) - (y.1 : ℤ)| = 1 then (1 / 2 : ℝ) else 0 := by rfl

theorem killedSSRWMatrix_symm (i : ℕ) (x y : Fin (i - 1)) :
    killedSSRWMatrix i x y = killedSSRWMatrix i y x := by
  simp only [killedSSRWMatrix_apply, abs_sub_comm]

/-- Normalized Dirichlet eigenfunction `ϕ_r(x) = √(2 / i) * sin ((r + 1) * π * (x + 1) / i)` on
`Fin (i - 1)`. -/
noncomputable def dirichletMode (i : ℕ) (r x : Fin (i - 1)) : ℝ :=
  Real.sqrt (2 / i) * Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x.1 + 1 : ℕ) : ℝ) / i)

theorem dirichletMode_def (i : ℕ) (r x : Fin (i - 1)) :
    dirichletMode i r x =
      Real.sqrt (2 / i) *
        Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x.1 + 1 : ℕ) : ℝ) / i) := by rfl

theorem dirichletMode_symm (i : ℕ) (r x : Fin (i - 1)) :
    dirichletMode i r x = dirichletMode i x r := by
  simp only [dirichletMode]; congr 2; ring

end Definitions

/-! ### 2. Trigonometric sums and spectral expansion -/

section Spectral

private lemma int_mul_pi_div_two_mul_ne {i : ℕ} (hi : 2 ≤ i) {k : ℤ}
    (hk0 : k ≠ 0) (hk : |k| < 2 * (i : ℤ)) (m : ℤ) :
    (k : ℝ) * Real.pi / (2 * (i : ℝ)) ≠ (m : ℝ) * Real.pi := by
  intro heq
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk_real : (k : ℝ) = ((m * (2 * (i : ℤ)) : ℤ) : ℝ) := by
    push_cast
    calc (k : ℝ) = ((k : ℝ) * Real.pi / (2 * (i : ℝ))) * (2 * (i : ℝ)) / Real.pi := by
          field_simp [hi0, hpi]
      _ = ((m : ℝ) * Real.pi) * (2 * (i : ℝ)) / Real.pi := by rw [heq]
      _ = (m : ℝ) * (2 * (i : ℝ)) := by field_simp [hpi]
  have hk_int : k = m * (2 * (i : ℤ)) := Int.cast_injective hk_real
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [zero_mul] at hk_int; exact hk0 hk_int
  · have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    have habs : |k| = |m| * (2 * (i : ℤ)) := by
      rw [hk_int, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (i : ℤ))]
    nlinarith

private lemma int_mul_pi_div_ne_two_pi_mul {i : ℕ} (hi : 2 ≤ i) {k : ℤ}
    (hk0 : k ≠ 0) (hk : |k| < 2 * (i : ℤ)) (m : ℤ) :
    (k : ℝ) * Real.pi / (i : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := by
  intro heq
  apply int_mul_pi_div_two_mul_ne hi hk0 hk m
  calc (k : ℝ) * Real.pi / (2 * (i : ℝ)) = ((k : ℝ) * Real.pi / (i : ℝ)) / 2 := by ring
    _ = ((m : ℝ) * (2 * Real.pi)) / 2 := by rw [heq]
    _ = (m : ℝ) * Real.pi := by ring

private lemma sin_int_mul_pi_div_two_mul_ne_zero {i : ℕ} (hi : 2 ≤ i) {k : ℤ}
    (hk0 : k ≠ 0) (hk : |k| < 2 * (i : ℤ)) :
    Real.sin ((k : ℝ) * Real.pi / (2 * (i : ℝ))) ≠ 0 := by
  intro hz
  rcases Real.sin_eq_zero_iff.mp hz with ⟨m, hm⟩
  exact int_mul_pi_div_two_mul_ne hi hk0 hk m hm.symm

private lemma sum_cos_range_eq {i : ℕ} (hi : 2 ≤ i) {k : ℤ}
    (hk0 : k ≠ 0) (hk : |k| < 2 * (i : ℤ)) :
    ∑ x ∈ Finset.range (i - 1),
      Real.cos ((k : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) =
      if Even k then -1 else 0 := by
  let a : ℝ := (k : ℝ) * Real.pi / (i : ℝ)
  have hsum_full := Real.sum_cos i (int_mul_pi_div_ne_two_pi_mul hi hk0 hk) 0
  have hsplit :
      ∑ x ∈ Finset.range i, Real.cos (a * (x : ℝ) + 0) =
        1 + ∑ x ∈ Finset.range (i - 1),
          Real.cos ((k : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) := by
    have hrg : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', add_comm]
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.cos_zero]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [a]; ring_nf
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin (a / 2) ≠ 0 := by
    rw [show a / 2 = (k : ℝ) * Real.pi / (2 * (i : ℝ)) by simp only [a]; ring]
    exact sin_int_mul_pi_div_two_mul_ne_zero hi hk0 hk
  rw [hsplit, show (i : ℝ) * a / 2 = (k : ℝ) * Real.pi / 2 by simp only [a]; field_simp [hi0],
    show ((i : ℝ) - 1) * a / 2 + 0 = (k : ℝ) * Real.pi / 2 - a / 2 by
      simp only [a]; field_simp [hi0]; ring] at hsum_full
  by_cases heven : Even k
  · simp only [heven, ↓reduceIte]
    rcases heven with ⟨m, rfl⟩
    have hsin0 : Real.sin (((m + m : ℤ) : ℝ) * Real.pi / 2) = 0 := by
      rw [show ((m + m : ℤ) : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    rw [hsin0, zero_mul, zero_div] at hsum_full; linarith
  · simp only [heven, ↓reduceIte]
    rcases Int.not_even_iff_odd.mp heven with ⟨m, rfl⟩
    have hprod := Real.two_mul_sin_mul_cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2)
      (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 - a / 2)
    have hsin_shift :
        Real.sin (((2 * m + 1 : ℤ) : ℝ) * Real.pi - a / 2) = Real.sin (a / 2) := by
      rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi - a / 2 =
            (Real.pi - a / 2) + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    have hnum :
        Real.sin (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2) *
            Real.cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 - a / 2) = Real.sin (a / 2) := by
      rw [show (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 -
            (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 - a / 2)) = a / 2 by ring,
        show (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 +
            (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 - a / 2)) =
            ((2 * m + 1 : ℤ) : ℝ) * Real.pi - a / 2 by ring, hsin_shift] at hprod
      linarith
    rw [hnum, div_self hsin_ne] at hsum_full; linarith

/-- Orthonormality of the Dirichlet modes `dirichletMode i` on `Fin (i - 1)`. -/
theorem sum_dirichletMode_mul {i : ℕ} (r s : Fin (i - 1)) :
    ∑ x : Fin (i - 1), dirichletMode i r x * dirichletMode i s x =
      if r = s then 1 else 0 := by
  have hr := r.isLt; have hs := s.isLt
  have hi : 2 ≤ i := by omega
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hi0 : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
  let d : ℤ := (r.1 : ℤ) - (s.1 : ℤ)
  let p : ℤ := (r.1 : ℤ) + (s.1 : ℤ) + 2
  have hsq : Real.sqrt (2 / (i : ℝ)) * Real.sqrt (2 / (i : ℝ)) = 2 / (i : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  let term (k : ℕ) : ℝ :=
    (Real.sqrt (2 / (i : ℝ)) *
      Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ) / i)) *
    (Real.sqrt (2 / (i : ℝ)) *
      Real.sin (((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ) / i))
  have hfun : (∑ x : Fin (i - 1), dirichletMode i r x * dirichletMode i s x) =
      ∑ x ∈ Finset.range (i - 1), term x := by
    simpa [dirichletMode, term] using Fin.sum_univ_eq_sum_range term (i - 1)
  have hrewrite :
      ∑ x : Fin (i - 1), dirichletMode i r x * dirichletMode i s x =
        (1 / (i : ℝ)) * ∑ x ∈ Finset.range (i - 1),
          (Real.cos ((d : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) -
            Real.cos ((p : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)) := by
    rw [hfun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [term]
    have h2 := Real.two_mul_sin_mul_sin
      (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)
      (((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)
    rw [show (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i -
          ((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) =
          (d : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i by simp only [d]; push_cast; ring,
      show (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i +
          ((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) =
          (p : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i by simp only [p]; push_cast; ring] at h2
    calc (Real.sqrt (2 / (i : ℝ)) *
          Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)) *
          (Real.sqrt (2 / (i : ℝ)) *
            Real.sin (((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i))
        = (Real.sqrt (2 / (i : ℝ)) * Real.sqrt (2 / (i : ℝ))) / 2 *
            (2 * Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) *
              Real.sin (((s.1 + 1 : ℕ) : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)) := by ring
      _ = (1 / (i : ℝ)) * (Real.cos ((d : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) -
            Real.cos ((p : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i)) := by
          rw [hsq, h2]; field_simp [hi0]
  rw [hrewrite, Finset.sum_sub_distrib]
  have hp_ne : p ≠ 0 := by simp only [p]; omega
  have hp_bd : |p| < 2 * (i : ℤ) := abs_lt.mpr ⟨by simp only [p]; omega, by simp only [p]; omega⟩
  have hsum2 := sum_cos_range_eq hi hp_ne hp_bd
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    have hd0 : d = 0 := by simp only [d]; omega
    have hsum1 : ∑ x ∈ Finset.range (i - 1),
        Real.cos ((d : ℝ) * Real.pi * ((x + 1 : ℕ) : ℝ) / i) = (i : ℝ) - 1 := by
      simp [hd0, Nat.cast_sub (by omega : 1 ≤ i)]
    have heven2 : Even p := ⟨(r.1 : ℤ) + 1, by simp only [p]; ring⟩
    simp only [heven2, ↓reduceIte] at hsum2
    rw [hsum1, hsum2]; field_simp [hi0]; ring
  · simp only [hrs, ↓reduceIte]
    have hd_ne : d ≠ 0 := fun h ↦ hrs (Fin.ext (by simp only [d] at h; omega))
    have hd_bd : |d| < 2 * (i : ℤ) :=
      abs_lt.mpr ⟨by simp only [d]; omega, by simp only [d]; omega⟩
    have hsum1 := sum_cos_range_eq hi hd_ne hd_bd
    have hpar : Even d ↔ Even p := by
      constructor <;> rintro ⟨m, hm⟩
      · exact ⟨m + (s.1 : ℤ) + 1, by simp only [p, d] at hm ⊢; omega⟩
      · exact ⟨m - (s.1 : ℤ) - 1, by simp only [p, d] at hm ⊢; omega⟩
    rw [hsum1, hsum2]
    by_cases hev : Even d
    · simp only [hev, hpar.mp hev, ↓reduceIte]; ring
    · have hev2 : ¬ Even p := fun h ↦ hev (hpar.mpr h)
      simp only [hev, hev2, ↓reduceIte]; ring

private lemma abs_sub_eq_one_iff (a b : ℕ) :
    |(a : ℤ) - (b : ℤ)| = 1 ↔ b + 1 = a ∨ a + 1 = b := by
  constructor
  · intro h; rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1 <;> omega
  · rintro (rfl | rfl)
    · rw [show ((b + 1 : ℕ) : ℤ) - (b : ℤ) = 1 by push_cast; ring]; norm_num
    · rw [show (a : ℤ) - ((a + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; norm_num

private lemma sum_killedSSRWMatrix_mul_eq {i : ℕ} (x : Fin (i - 1)) (f : Fin (i - 1) → ℝ) :
    ∑ y : Fin (i - 1), killedSSRWMatrix i x y * f y =
      (1 / 2 : ℝ) *
        ((if h1 : 0 < x.1 then f ⟨x.1 - 1, by omega⟩ else 0) +
          (if h2 : x.1 + 1 < i - 1 then f ⟨x.1 + 1, h2⟩ else 0)) := by
  have hx := x.isLt
  have hterm : ∀ y : Fin (i - 1),
      killedSSRWMatrix i x y * f y =
        (if y.1 + 1 = x.1 then (1 / 2 : ℝ) * f y else 0) +
          (if y.1 = x.1 + 1 then (1 / 2 : ℝ) * f y else 0) := by
    intro y
    simp only [killedSSRWMatrix_apply, abs_sub_eq_one_iff]
    split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 :
      ∑ y : Fin (i - 1), (if y.1 + 1 = x.1 then (1 / 2 : ℝ) * f y else 0) =
        if h1 : 0 < x.1 then (1 / 2 : ℝ) * f ⟨x.1 - 1, by omega⟩ else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single_of_mem ⟨x.1 - 1, by omega⟩ (Finset.mem_univ _)]
      · simp [Nat.sub_add_cancel h1]
      · intro y _ hy; simp only [ite_eq_right_iff]
        intro hy1; exact absurd (Fin.ext (by dsimp only; omega)) hy
    · exact Finset.sum_eq_zero fun y _ ↦ by simp [show y.1 + 1 ≠ x.1 by omega]
  have hs2 :
      ∑ y : Fin (i - 1), (if y.1 = x.1 + 1 then (1 / 2 : ℝ) * f y else 0) =
        if h2 : x.1 + 1 < i - 1 then (1 / 2 : ℝ) * f ⟨x.1 + 1, h2⟩ else 0 := by
    split_ifs with h2
    · rw [Finset.sum_eq_single_of_mem ⟨x.1 + 1, h2⟩ (Finset.mem_univ _)]
      · simp
      · intro y _ hy; simp only [ite_eq_right_iff]
        intro hy1; exact absurd (Fin.ext hy1) hy
    · exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show y.1 ≠ x.1 + 1 from fun hy1 ↦ h2 (hy1 ▸ y.isLt)]
  rw [hs1, hs2]; split_ifs <;> ring

/-- Each `dirichletMode i r` is an eigenvector of `killedSSRWMatrix i` with eigenvalue
`Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)`. -/
theorem killedSSRWMatrix_mulVec_dirichletMode {i : ℕ} (x r : Fin (i - 1)) :
    ∑ y : Fin (i - 1), killedSSRWMatrix i x y * dirichletMode i r y =
      Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) * dirichletMode i r x := by
  have hx := x.isLt; have hi : 2 ≤ i := by omega
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (i : ℝ)
  rw [sum_killedSSRWMatrix_mul_eq]
  have hleft :
      (if h1 : 0 < x.1 then dirichletMode i r ⟨x.1 - 1, by omega⟩ else 0) =
        Real.sqrt (2 / (i : ℝ)) * Real.sin (θ * (x.1 : ℝ)) := by
    split_ifs with h1
    · simp only [dirichletMode, θ]; congr 2; rw [Nat.sub_add_cancel h1]; ring
    · simp [show x.1 = 0 by omega]
  have hright :
      (if h2 : x.1 + 1 < i - 1 then dirichletMode i r ⟨x.1 + 1, h2⟩ else 0) =
        Real.sqrt (2 / (i : ℝ)) * Real.sin (θ * ((x.1 : ℝ) + 2)) := by
    split_ifs with h2
    · simp only [dirichletMode, θ]; congr 2; push_cast; ring
    · have hx2 : (x.1 : ℝ) + 2 = (i : ℝ) := by exact_mod_cast (by omega : x.1 + 2 = i)
      rw [hx2, show θ * (i : ℝ) = ((r.1 + 1 : ℕ) : ℝ) * Real.pi by
            simp only [θ]; field_simp [hi0],
        Real.sin_nat_mul_pi, mul_zero]
  rw [hleft, hright]
  have hsum_sin :
      Real.sin (θ * (x.1 : ℝ)) + Real.sin (θ * ((x.1 : ℝ) + 2)) =
        2 * Real.sin (θ * ((x.1 : ℝ) + 1)) * Real.cos θ := by
    have h := Real.two_mul_sin_mul_cos (θ * ((x.1 : ℝ) + 1)) θ
    convert h.symm using 2 <;> ring
  have hdir : dirichletMode i r x = Real.sqrt (2 / (i : ℝ)) * Real.sin (θ * ((x.1 : ℝ) + 1)) := by
    simp only [dirichletMode, θ]; congr 2; push_cast; ring
  rw [← mul_add, hsum_sin, hdir]
  change (1 / 2 : ℝ) *
      (Real.sqrt (2 / (i : ℝ)) * (2 * Real.sin (θ * ((x.1 : ℝ) + 1)) * Real.cos θ)) =
    Real.cos θ * (Real.sqrt (2 / (i : ℝ)) * Real.sin (θ * ((x.1 : ℝ) + 1)))
  ring

/-- Spectral expansion for powers of `killedSSRWMatrix i`. -/
theorem killedSSRWMatrix_pow_apply {i : ℕ} (n : ℕ) (x y : Fin (i - 1)) :
    (killedSSRWMatrix i ^ n) x y =
      ∑ r : Fin (i - 1),
        (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ n *
          dirichletMode i r x * dirichletMode i r y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hsym :
        ∑ r : Fin (i - 1),
          (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ 0 *
            dirichletMode i r x * dirichletMode i r y =
          ∑ r : Fin (i - 1), dirichletMode i x r * dirichletMode i y r :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [pow_zero, one_mul, dirichletMode_symm i r x, dirichletMode_symm i r y]
    rw [hsym, sum_dirichletMode_mul]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep :
        ∑ z : Fin (i - 1), (killedSSRWMatrix i ^ n) x z * killedSSRWMatrix i z y =
          ∑ z : Fin (i - 1),
            (∑ r : Fin (i - 1),
              (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ n *
                dirichletMode i r x * dirichletMode i r z) *
              killedSSRWMatrix i y z :=
      Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, killedSSRWMatrix_symm i z y]
    rw [hstep]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul :
        ∑ z : Fin (i - 1),
          (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ n *
            dirichletMode i r x * dirichletMode i r z * killedSSRWMatrix i y z =
          (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ n * dirichletMode i r x *
            ∑ z : Fin (i - 1), killedSSRWMatrix i y z * dirichletMode i r z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hmul, killedSSRWMatrix_mulVec_dirichletMode y r, pow_succ]; ring

end Spectral

/-! ### 3. Even-time spectral lower bound -/

section SpectralBound

/-- Closed form of the interior sine sum `∑_{y=1}^{i-1} sin (r * π * y / i)`
using `Real.sum_sin`. -/
theorem sum_sin_dirichlet_eq {i : ℕ} (hi : 2 ≤ i) (r : Fin (i - 1)) :
    ∑ y : Fin (i - 1),
      Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) =
      if Even (r.1 + 1) then 0
      else Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * i)) /
        Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * i)) := by
  have hr := r.isLt
  let θ : ℝ := (((r.1 + 1 : ℕ) : ℤ) : ℝ) * Real.pi / (i : ℝ)
  have hk0 : ((r.1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hkbd : |((r.1 + 1 : ℕ) : ℤ)| < 2 * (i : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hsum_full := Real.sum_sin i (int_mul_pi_div_ne_two_pi_mul hi hk0 hkbd) 0
  let term (y : ℕ) : ℝ :=
    Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y + 1 : ℕ) : ℝ) / i)
  have hsplit :
      ∑ y ∈ Finset.range i, Real.sin (θ * (y : ℝ) + 0) =
        ∑ y : Fin (i - 1),
          Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
    have hrg : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.sin_zero]
    have hfun : (∑ y : Fin (i - 1),
        Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i)) =
        ∑ y ∈ Finset.range (i - 1), term y := by
      simpa [term] using Fin.sum_univ_eq_sum_range term (i - 1)
    rw [hfun]; refine Finset.sum_congr rfl fun y _ ↦ ?_; simp only [term, θ]; push_cast; ring_nf
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg1 : (i : ℝ) * θ / 2 = ((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 := by
    simp only [θ]; push_cast; field_simp [hi0]
  have harg2 : ((i : ℝ) - 1) * θ / 2 + 0 = ((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 - θ / 2 := by
    simp only [θ]; push_cast; field_simp [hi0]; ring
  have hhalf : θ / 2 = ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (i : ℝ)) := by
    simp only [θ]; push_cast; ring
  dsimp only [θ] at hsplit harg1 harg2
  rw [hsplit] at hsum_full
  rw [hsum_full, harg1, harg2]
  by_cases hev : Even (r.1 + 1)
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨m, hm⟩
    have hsin0 : Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2) = 0 := by
      rw [show ((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi by
            rw [hm]; push_cast; ring,
        Real.sin_nat_mul_pi]
    rw [hsin0, zero_mul, zero_div]
  · simp only [hev, ↓reduceIte]
    rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
    have hprod := Real.two_mul_sin_mul_sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2)
      (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 - θ / 2)
    have hcos_shift :
        Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi - θ / 2) = -Real.cos (θ / 2) := by
      rw [show ((r.1 + 1 : ℕ) : ℝ) * Real.pi - θ / 2 =
            (Real.pi - θ / 2) + (m : ℝ) * (2 * Real.pi) by rw [hm]; push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    have hnum :
        Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2) *
            Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 - θ / 2) = Real.cos (θ / 2) := by
      rw [show (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 -
            (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 - θ / 2)) = θ / 2 by ring,
        show (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 +
            (((r.1 + 1 : ℕ) : ℝ) * Real.pi / 2 - θ / 2)) =
            ((r.1 + 1 : ℕ) : ℝ) * Real.pi - θ / 2 by ring, hcos_shift] at hprod
      linarith
    rw [hnum, hhalf]

private lemma sum_sin_dirichlet_nonneg {i : ℕ} (hi : 2 ≤ i) (r : Fin (i - 1)) :
    0 ≤ ∑ y : Fin (i - 1),
      Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
  have hr := r.isLt
  rw [sum_sin_dirichlet_eq hi r]
  split_ifs
  · exact le_rfl
  · have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (i : ℝ)) := by positivity
    have hlt : ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (i : ℝ)) < Real.pi / 2 := by
      have hr_lt : ((r.1 + 1 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : r.1 + 1 < i)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    exact div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).le
      (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le

/-- Sharp even-time spectral lower bound at the killed transition-matrix level:
`(4 / i) * cos^2 (π / (2i)) * cos^(2m) (π / i) ≤ ∑ y, (K^(2m)) (0, y)`. -/
theorem sum_killedSSRWMatrix_pow_two_mul_ge_four {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    (4 : ℝ) / i * (Real.cos (Real.pi / (2 * i))) ^ 2 *
        (Real.cos (Real.pi / i)) ^ (2 * m) ≤
      ∑ y : Fin (i - 1), (killedSSRWMatrix i ^ (2 * m)) ⟨0, by omega⟩ y := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (2 / (i : ℝ)) * Real.sqrt (2 / (i : ℝ)) = 2 / (i : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hspec :
      ∑ y : Fin (i - 1), (killedSSRWMatrix i ^ (2 * m)) ⟨0, by omega⟩ y =
        ∑ r : Fin (i - 1),
          (2 : ℝ) / i * (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) *
            Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) *
            ∑ y : Fin (i - 1),
              Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
    simp_rw [killedSSRWMatrix_pow_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc ∑ y : Fin (i - 1),
          (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) *
            dirichletMode i r ⟨0, by omega⟩ * dirichletMode i r y
        = (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) *
            (Real.sqrt (2 / (i : ℝ)) * Real.sqrt (2 / (i : ℝ))) *
            Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) *
            ∑ y : Fin (i - 1),
              Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [dirichletMode, zero_add, Nat.cast_one, mul_one]; ring
      _ = (2 : ℝ) / i * (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) *
            Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) *
            ∑ y : Fin (i - 1),
              Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
          rw [hsq]; ring
  rw [hspec]
  have hnonneg : ∀ r : Fin (i - 1), r ∈ Finset.univ →
      0 ≤ (2 : ℝ) / i * (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) *
        Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) *
        ∑ y : Fin (i - 1),
          Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi * ((y.1 + 1 : ℕ) : ℝ) / i) := by
    intro r _; have hr := r.isLt
    have hpow : 0 ≤ (Real.cos (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i)) ^ (2 * m) := by
      rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
    have hsin_pos : 0 < Real.sin (((r.1 + 1 : ℕ) : ℝ) * Real.pi / i) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hr_lt : ((r.1 + 1 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : r.1 + 1 < i)
      rw [div_lt_iff₀ hi_pos]; nlinarith [Real.pi_pos]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hpow) hsin_pos.le)
      (sum_sin_dirichlet_nonneg hi r)
  have hterm0 := Finset.single_le_sum hnonneg (Finset.mem_univ (⟨0, by omega⟩ : Fin (i - 1)))
  have hsum0 := sum_sin_dirichlet_eq hi ⟨0, by omega⟩
  have hnot_even : ¬ Even (0 + 1 : ℕ) := by decide
  simp only [hnot_even, ↓reduceIte, zero_add, Nat.cast_one, one_mul] at hsum0 hterm0
  rw [hsum0] at hterm0
  have hsin_ne : Real.sin (Real.pi / (2 * (i : ℝ))) ≠ 0 := by
    have hpos : 0 < Real.pi / (2 * (i : ℝ)) := by positivity
    have hlt : Real.pi / (2 * (i : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hi_ge : (2 : ℝ) ≤ i := by exact_mod_cast hi
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hid :
      (2 : ℝ) / i * (Real.cos (Real.pi / i)) ^ (2 * m) * Real.sin (Real.pi / i) *
          (Real.cos (Real.pi / (2 * i)) / Real.sin (Real.pi / (2 * i))) =
        (4 : ℝ) / i * (Real.cos (Real.pi / (2 * i))) ^ 2 *
          (Real.cos (Real.pi / i)) ^ (2 * m) := by
    rw [show Real.pi / (i : ℝ) = 2 * (Real.pi / (2 * (i : ℝ))) by ring, Real.sin_two_mul]
    field_simp [hsin_ne]; ring
  linarith [hterm0, hid]

/-- Even-time spectral lower bound at the killed transition-matrix level:
`(2 / i) * cos^(2m) (π / i) ≤ ∑ y, (K^(2m)) (0, y)`. -/
theorem sum_killedSSRWMatrix_pow_two_mul_ge {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    (2 : ℝ) / i * (Real.cos (Real.pi / i)) ^ (2 * m) ≤
      ∑ y : Fin (i - 1), (killedSSRWMatrix i ^ (2 * m)) ⟨0, by omega⟩ y := by
  have hfour := sum_killedSSRWMatrix_pow_two_mul_ge_four hi m
  have hi_ge : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < i := by linarith
  have hle : Real.pi / (2 * (i : ℝ)) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (2 * (i : ℝ))) :=
    Real.antitoneOn_cos ⟨by positivity, hle.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
  have hcos_sq : (1 / 2 : ℝ) ≤ (Real.cos (Real.pi / (2 * (i : ℝ)))) ^ 2 := by
    have h0 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hsq := sq_le_sq' (by linarith) hcos
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hpow : 0 ≤ (Real.cos (Real.pi / (i : ℝ))) ^ (2 * m) := by
    rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
  have hbase : (2 : ℝ) / i ≤ (4 : ℝ) / i * (Real.cos (Real.pi / (2 * i))) ^ 2 := by
    calc (2 : ℝ) / i = (4 : ℝ) / i * (1 / 2) := by ring
      _ ≤ (4 : ℝ) / i * (Real.cos (Real.pi / (2 * i))) ^ 2 := by gcongr
  exact (mul_le_mul_of_nonneg_right hbase hpow).trans hfour

end SpectralBound

/-! ### 4. Bridge to any fair `±1` random walk -/

section WalkBridge

/-- Partial sum `Z t ω = ∑_{s < t} (±1)` of a `Bool`-valued coin-flip sequence `ξ`. -/
def genSSRWWalk {Ω : Type*} (ξ : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : ℤ :=
  ∑ s ∈ Finset.range t, if ξ s ω then (1 : ℤ) else -1

theorem genSSRWWalk_def {Ω : Type*} (ξ : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    genSSRWWalk ξ t ω = ∑ s ∈ Finset.range t, if ξ s ω then (1 : ℤ) else -1 := by rfl

@[simp]
theorem genSSRWWalk_zero {Ω : Type*} (ξ : ℕ → Ω → Bool) (ω : Ω) : genSSRWWalk ξ 0 ω = 0 := by
  simp [genSSRWWalk]

theorem genSSRWWalk_succ {Ω : Type*} (ξ : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    genSSRWWalk ξ (t + 1) ω = genSSRWWalk ξ t ω + if ξ t ω then (1 : ℤ) else -1 := by
  simp [genSSRWWalk, Finset.sum_range_succ]

theorem isNearestNeighborPath_genSSRWWalk {Ω : Type*} (ξ : ℕ → Ω → Bool) (ω : Ω) :
    IsNearestNeighborPath (fun t ↦ genSSRWWalk ξ t ω) := by
  rw [isNearestNeighborPath_iff]
  refine ⟨genSSRWWalk_zero ξ ω, fun t ↦ ?_⟩
  rw [genSSRWWalk_succ]
  cases ξ t ω <;> simp [sub_eq_add_neg]

private lemma interior_bounds_of_ne_exit {x : ℕ → ℤ} (hx : IsNearestNeighborPath x)
    {i n : ℕ} (hi : 2 ≤ i) (hne : ∀ t ≤ n, x t ≠ -1 ∧ x t ≠ (i : ℤ) - 1) :
    ∀ t ≤ n, 0 ≤ x t ∧ x t ≤ (i : ℤ) - 2 := by
  intro t ht
  induction t with
  | zero => rw [hx.zero]; omega
  | succ t ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    have hcur := hne (t + 1) ht
    rcases hx.step t with hup | hdn <;> omega

private lemma stay_event_eq_preimage {Ω : Type*} (ξ : ℕ → Ω → Bool)
    {i : ℕ} (n : ℕ) (y : Fin (i - 1)) :
    ∃ S : Set (Finset.range n → Bool),
      {ω | (∀ t ≤ n, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
          genSSRWWalk ξ n ω = (y.1 : ℤ)} =
        (fun ω (s : Finset.range n) ↦ ξ s.1 ω) ⁻¹' S := by
  let evalWalk (u : Finset.range n → Bool) (t : ℕ) : ℤ :=
    ∑ s ∈ Finset.range t,
      if h : s < n then (if u ⟨s, Finset.mem_range.mpr h⟩ then (1 : ℤ) else -1) else 0
  refine ⟨{u | (∀ t ≤ n, evalWalk u t ≠ -1 ∧ evalWalk u t ≠ (i : ℤ) - 1) ∧
      evalWalk u n = (y.1 : ℤ)}, ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have heq : ∀ t ≤ n, genSSRWWalk ξ t ω = evalWalk (fun s : Finset.range n ↦ ξ s.1 ω) t := by
    intro t ht; simp only [genSSRWWalk, evalWalk]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s < n := (Finset.mem_range.mp hs).trans_le ht
    simp only [hs', ↓reduceDIte]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨fun t ht ↦ heq t ht ▸ h1 t ht, heq n le_rfl ▸ h2⟩
  · exact ⟨fun t ht ↦ (heq t ht).symm ▸ h1 t ht, (heq n le_rfl).symm ▸ h2⟩

private lemma measurable_stay_event {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → Bool}
    (hmeas : ∀ k : ℕ, Measurable (ξ k)) {i : ℕ} (n : ℕ) (y : Fin (i - 1)) :
    MeasurableSet {ω | (∀ t ≤ n, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
      genSSRWWalk ξ n ω = (y.1 : ℤ)} := by
  rcases stay_event_eq_preimage ξ n y with ⟨S, hS⟩
  rw [hS]
  exact MeasurableSet.of_discrete.preimage (measurable_pi_iff.mpr fun s ↦ hmeas s.1)

/-- Stay-in-interior probabilities of any fair `±1` random walk equal entries of
`killedSSRWMatrix i ^ n`. -/
theorem ssrw_stay_prob_eq_killedSSRWMatrix_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Bool}
    (hmeas : ∀ k : ℕ, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hp : ∀ k : ℕ, P.real {ω | ξ k ω = true} = 1 / 2)
    (hq : ∀ k : ℕ, P.real {ω | ξ k ω = false} = 1 / 2)
    {i : ℕ} (hi : 2 ≤ i) (n : ℕ) (y : Fin (i - 1)) :
    let Z : ℕ → Ω → ℤ := fun t ω ↦ ∑ s ∈ Finset.range t, if ξ s ω then (1 : ℤ) else -1
    P.real {ω | (∀ t ≤ n, Z t ω ≠ -1 ∧ Z t ω ≠ (i : ℤ) - 1) ∧ Z n ω = (y.1 : ℤ)} =
      (killedSSRWMatrix i ^ n) ⟨0, by omega⟩ y := by
  dsimp only
  change P.real {ω | (∀ t ≤ n, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
      genSSRWWalk ξ n ω = (y.1 : ℤ)} =
    (killedSSRWMatrix i ^ n) ⟨0, by omega⟩ y
  have hprob : IsProbabilityMeasure P := hind.iIndep.isProbabilityMeasure
  induction n generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hy : (⟨0, by omega⟩ : Fin (i - 1)) = y
    · simp only [hy, ↓reduceIte]
      have hy0 : y.1 = 0 := by rw [← hy]
      have huniv :
          {ω | (∀ t ≤ 0, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
              genSSRWWalk ξ 0 ω = (y.1 : ℤ)} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨fun t ht ↦ ?_, by rw [genSSRWWalk_zero, hy0, Nat.cast_zero]⟩
        rw [Nat.eq_zero_of_le_zero ht, genSSRWWalk_zero]; omega
      rw [huniv]; simp [Measure.real]
    · simp only [hy, ↓reduceIte]
      have hy0 : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h.symm)
      have hempty :
          {ω | (∀ t ≤ 0, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
              genSSRWWalk ξ 0 ω = (y.1 : ℤ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          genSSRWWalk_zero]
        intro _; omega
      rw [hempty, measureReal_empty]
  | succ n ih =>
    let E (k : ℕ) (z : Fin (i - 1)) : Set Ω :=
      {ω | (∀ t ≤ k, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
          genSSRWWalk ξ k ω = (z.1 : ℤ)}
    let B (x : Fin (i - 1)) : Set Ω :=
      {ω | (y.1 : ℤ) = (x.1 : ℤ) + if ξ n ω then (1 : ℤ) else -1}
    have hunion : E (n + 1) y = ⋃ x ∈ (Finset.univ : Finset (Fin (i - 1))), E n x ∩ B x := by
      ext ω; simp only [E, B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
        true_and, Set.mem_inter_iff]
      constructor
      · rintro ⟨hne, hlast⟩
        have hbd := interior_bounds_of_ne_exit (isNearestNeighborPath_genSSRWWalk ξ ω) hi
          (fun t ht ↦ hne t (ht.trans (Nat.le_succ n))) n le_rfl
        have hxn_lt : (genSSRWWalk ξ n ω).toNat < i - 1 := by omega
        refine ⟨⟨(genSSRWWalk ξ n ω).toNat, hxn_lt⟩,
          ⟨fun t ht ↦ hne t (ht.trans (Nat.le_succ n)), (Int.toNat_of_nonneg hbd.1).symm ▸ rfl⟩,
          ?_⟩
        have hcast : ((⟨(genSSRWWalk ξ n ω).toNat, hxn_lt⟩ : Fin (i - 1)).1 : ℤ) =
            genSSRWWalk ξ n ω := Int.toNat_of_nonneg hbd.1
        rw [hcast, ← genSSRWWalk_succ, hlast]
      · rintro ⟨x, ⟨hne_n, hxn⟩, hstep⟩
        have hlast : genSSRWWalk ξ (n + 1) ω = (y.1 : ℤ) := by rw [genSSRWWalk_succ, hxn, hstep]
        refine ⟨fun t ht ↦ ?_, hlast⟩
        rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact hne_n t (Nat.lt_succ_iff.mp hlt)
        · have hy_lt := y.isLt; rw [hlast]; omega
    have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin (i - 1))))
        (fun x ↦ E n x ∩ B x) := by
      intro x₁ _ x₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      apply hne; ext
      have h1' : genSSRWWalk ξ n ω = (x₁.1 : ℤ) := h1.1.2
      have h2' : genSSRWWalk ξ n ω = (x₂.1 : ℤ) := h2.1.2
      omega
    have hind_n : IndepFun (fun ω (s : Finset.range n) ↦ ξ s.1 ω) (ξ n) P := by
      have hdisj_idx : Disjoint (Finset.range n) ({n} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      exact (hind.indepFun_finset (Finset.range n) {n} hdisj_idx hmeas).comp
        measurable_id (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
    change P.real (E (n + 1) y) = (killedSSRWMatrix i ^ (n + 1)) ⟨0, by omega⟩ y
    rw [hunion, measureReal_biUnion_finset (μ := P) hdisj
      (fun x _ ↦ (measurable_stay_event hmeas n x).inter
        ((hmeas n) (MeasurableSet.of_discrete :
          MeasurableSet {b : Bool | (y.1 : ℤ) = (x.1 : ℤ) + if b then 1 else -1})))
      (fun _ _ ↦ measure_ne_top P _)]
    have hterm : ∀ x : Fin (i - 1),
        P.real (E n x ∩ B x) =
          (killedSSRWMatrix i ^ n) ⟨0, by omega⟩ x * killedSSRWMatrix i x y := by
      intro x
      rcases stay_event_eq_preimage ξ n x with ⟨S, hS⟩
      have hms1 : MeasurableSet[MeasurableSpace.comap
          (fun ω (s : Finset.range n) ↦ ξ s.1 ω) inferInstance] (E n x) := by
        dsimp only [E]; rw [hS]; exact ⟨S, MeasurableSet.of_discrete, rfl⟩
      have hms2 : MeasurableSet[MeasurableSpace.comap (ξ n) inferInstance] (B x) :=
        ⟨{b | (y.1 : ℤ) = (x.1 : ℤ) + if b then 1 else -1}, MeasurableSet.of_discrete, rfl⟩
      rw [show P.real (E n x ∩ B x) = P.real (E n x) * P.real (B x) by
        simp only [Measure.real, hind_n.meas_inter hms1 hms2, ENNReal.toReal_mul], ih x]
      congr 1
      simp only [killedSSRWMatrix_apply, B]
      by_cases hup : (y.1 : ℤ) = (x.1 : ℤ) + 1
      · have habs : |(x.1 : ℤ) - (y.1 : ℤ)| = 1 := by rw [hup]; norm_num
        have hB_eq :
            {ω | (y.1 : ℤ) = (x.1 : ℤ) + if ξ n ω then (1 : ℤ) else -1} =
              {ω | ξ n ω = true} := by ext ω; cases hξ : ξ n ω <;> simp [hξ, hup]
        simp only [habs, ↓reduceIte, hB_eq, hp n]
      · by_cases hdn : (y.1 : ℤ) = (x.1 : ℤ) - 1
        · have habs : |(x.1 : ℤ) - (y.1 : ℤ)| = 1 := by rw [hdn]; norm_num
          have hB_eq :
              {ω | (y.1 : ℤ) = (x.1 : ℤ) + if ξ n ω then (1 : ℤ) else -1} =
                {ω | ξ n ω = false} := by ext ω; cases hξ : ξ n ω <;> simp [hξ, hdn] <;> omega
          simp only [habs, ↓reduceIte, hB_eq, hq n]
        · have habs : |(x.1 : ℤ) - (y.1 : ℤ)| ≠ 1 := by
            intro h; rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1 <;> omega
          have hB_empty :
              {ω | (y.1 : ℤ) = (x.1 : ℤ) + if ξ n ω then (1 : ℤ) else -1} = ∅ := by
            ext ω; cases hξ : ξ n ω <;> simp [hξ] <;> omega
          simp only [habs, ↓reduceIte, hB_empty, measureReal_empty]
    simp_rw [hterm]
    rw [pow_succ, Matrix.mul_apply]

private lemma block_all_true_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Bool} (hind : iIndepFun ξ P)
    (hp : ∀ k : ℕ, P.real {ω | ξ k ω = true} = 1 / 2) (i m : ℕ) :
    P (⋂ k ∈ Finset.Ico (m * i) ((m + 1) * i), {ω | ξ k ω = true}) =
      (1 / 2 : ℝ≥0∞) ^ i := by
  have hprob : IsProbabilityMeasure P := hind.iIndep.isProbabilityMeasure
  rw [hind.meas_biInter (s := fun k ↦ {ω | ξ k ω = true})
    (fun k _ ↦ ⟨{true}, MeasurableSet.of_discrete, rfl⟩)]
  have hcard : (Finset.Ico (m * i) ((m + 1) * i)).card = i := by
    rw [Nat.card_Ico]; ring_nf; omega
  have hval : ∀ k : ℕ, P {ω | ξ k ω = true} = (1 / 2 : ℝ≥0∞) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    change ENNReal.ofReal (P.real {ω | ξ k ω = true}) = (1 / 2 : ℝ≥0∞)
    rw [hp k, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  simp_rw [hval, Finset.prod_const, hcard]

private lemma block_not_all_true_inter_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Bool} (hmeas : ∀ k : ℕ, Measurable (ξ k))
    (hind : iIndepFun ξ P) (hp : ∀ k : ℕ, P.real {ω | ξ k ω = true} = 1 / 2) (i M : ℕ) :
    P (⋂ m ∈ Finset.range M,
        (⋂ k ∈ Finset.Ico (m * i) ((m + 1) * i), {ω | ξ k ω = true})ᶜ) =
      (1 - (1 / 2 : ℝ≥0∞) ^ i) ^ M := by
  have hprob : IsProbabilityMeasure P := hind.iIndep.isProbabilityMeasure
  let A (m : ℕ) : Set Ω := (⋂ k ∈ Finset.Ico (m * i) ((m + 1) * i), {ω | ξ k ω = true})ᶜ
  change P (⋂ m ∈ Finset.range M, A m) = (1 - (1 / 2 : ℝ≥0∞) ^ i) ^ M
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : (⋂ m ∈ Finset.range (M + 1), A m) = (⋂ m ∈ Finset.range M, A m) ∩ A M := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h M (Nat.lt_succ_self M)⟩,
        fun ⟨h1, h2⟩ m hm ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (h1 m) (fun h ↦ h ▸ h2)⟩
    let S : Finset ℕ := Finset.range (M * i)
    let T : Finset ℕ := Finset.Ico (M * i) ((M + 1) * i)
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun k hkS hkT ↦ by
      rw [Finset.mem_range] at hkS; rw [Finset.mem_Ico] at hkT; omega
    let US : Set (S → Bool) := {u | ∀ m : ℕ, ∀ hm : m < M,
      ∃ k : ℕ, ∃ hk : k ∈ Finset.Ico (m * i) ((m + 1) * i),
        u ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2
          (Nat.mul_le_mul_right i hm))⟩ ≠ true}
    let UT : Set (T → Bool) := {v | ∃ k : ℕ, ∃ h : k ∈ T, v ⟨k, h⟩ ≠ true}
    have hmsS : MeasurableSet[MeasurableSpace.comap
        (fun ω (j : S) ↦ ξ j.1 ω) inferInstance] (⋂ m ∈ Finset.range M, A m) := by
      refine ⟨US, MeasurableSet.of_discrete, ?_⟩
      ext ω; simp only [A, US, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, not_forall,
        Set.mem_preimage, Set.mem_ofPred_eq, exists_prop]
    have hmsT : MeasurableSet[MeasurableSpace.comap
        (fun ω (j : T) ↦ ξ j.1 ω) inferInstance] (A M) := by
      refine ⟨UT, MeasurableSet.of_discrete, ?_⟩
      ext ω; simp only [A, UT, Set.mem_compl_iff, Set.mem_iInter, not_forall, Set.mem_preimage,
        Set.mem_ofPred_eq, exists_prop]; rfl
    rw [hsplit, (hind.indepFun_finset S T hdisj hmeas).meas_inter hmsS hmsT, ih, pow_succ]
    congr 1
    have hmeas_inner : MeasurableSet
        (⋂ k ∈ Finset.Ico (M * i) ((M + 1) * i), {ω | ξ k ω = true}) :=
      Finset.measurableSet_biInter _ fun k _ ↦ (hmeas k) (measurableSet_singleton true)
    change P ((⋂ k ∈ Finset.Ico (M * i) ((M + 1) * i), {ω | ξ k ω = true})ᶜ) =
      1 - (1 / 2 : ℝ≥0∞) ^ i
    rw [measure_compl hmeas_inner (measure_ne_top P _), measure_univ,
      block_all_true_prob hind hp i M]

/-- Almost every trajectory of a fair `±1` random walk exits `{0, ..., i - 2}` in finite time. -/
theorem ssrw_ae_exit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Bool} (hmeas : ∀ k : ℕ, Measurable (ξ k))
    (hind : iIndepFun ξ P) (hp : ∀ k : ℕ, P.real {ω | ξ k ω = true} = 1 / 2)
    {i : ℕ} (hi : 2 ≤ i) :
    let Z : ℕ → Ω → ℤ := fun t ω ↦ ∑ s ∈ Finset.range t, if ξ s ω then (1 : ℤ) else -1
    ∀ᵐ ω ∂P, ∃ t : ℕ, Z t ω = -1 ∨ Z t ω = (i : ℤ) - 1 := by
  dsimp only
  change ∀ᵐ ω ∂P, ∃ t : ℕ, genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1
  rw [ae_iff]
  let N : Set Ω := {ω | ∀ t : ℕ, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1}
  have hN_eq : {ω | ¬ ∃ t : ℕ, genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1} = N := by
    ext ω; simp [N, not_or]
  rw [hN_eq]
  have hsub : ∀ M : ℕ,
      N ⊆ ⋂ m ∈ Finset.range M,
        (⋂ k ∈ Finset.Ico (m * i) ((m + 1) * i), {ω | ξ k ω = true})ᶜ := by
    intro M ω hω
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    intro m _ hall
    have hbd1 := interior_bounds_of_ne_exit (isNearestNeighborPath_genSSRWWalk ξ ω) hi
      (fun t _ ↦ hω t) (m * i) le_rfl
    have hbd2 := interior_bounds_of_ne_exit (isNearestNeighborPath_genSSRWWalk ξ ω) hi
      (fun t _ ↦ hω t) ((m + 1) * i) le_rfl
    have hdiff : genSSRWWalk ξ ((m + 1) * i) ω - genSSRWWalk ξ (m * i) ω = (i : ℤ) := by
      have hle : m * i ≤ (m + 1) * i := by nlinarith
      simp only [genSSRWWalk]; rw [← Finset.sum_Ico_eq_sub _ hle]
      have h1 : ∀ k ∈ Finset.Ico (m * i) ((m + 1) * i),
          (if ξ k ω then (1 : ℤ) else -1) = 1 := fun k hk ↦ by
        have hkt : ξ k ω = true := hall k hk
        rw [hkt]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico]
      have hcard : (m + 1) * i - m * i = i := by ring_nf; omega
      rw [hcard, nsmul_eq_mul, mul_one]
    omega
  have hr_lt : (1 - (1 / 2 : ℝ≥0∞) ^ i) < 1 :=
    ENNReal.sub_lt_self (by norm_num) (by norm_num) (ENNReal.pow_pos (by norm_num) i).ne'
  have htend := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt
  have hle_all : ∀ M : ℕ, P N ≤ (1 - (1 / 2 : ℝ≥0∞) ^ i) ^ M := fun M ↦
    (measure_mono (hsub M)).trans (block_not_all_true_inter_prob hmeas hind hp i M).le
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_all) bot_le

/-- Even-time exit-time tail lower bound for any fair `±1` random walk on `(Ω, P)`: for `2 ≤ i`
and `m : ℕ`, `(2 / i) * cos^(2m) (π / i) ≤ P(τ_i > 2m)` where
`τ_i = inf {t ≥ 0 : Z_t ∈ {-1, i - 1}}`. -/
theorem ssrw_exitTime_tail_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Bool} (hmeas : ∀ k : ℕ, Measurable (ξ k))
    (hind : iIndepFun ξ P) (hp : ∀ k : ℕ, P.real {ω | ξ k ω = true} = 1 / 2)
    (hq : ∀ k : ℕ, P.real {ω | ξ k ω = false} = 1 / 2) {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    let Z : ℕ → Ω → ℤ := fun t ω ↦ ∑ s ∈ Finset.range t, if ξ s ω then (1 : ℤ) else -1
    (2 : ℝ) / i * (Real.cos (Real.pi / i)) ^ (2 * m) ≤
      P.real {ω | 2 * m < sInf {t : ℕ | Z t ω = -1 ∨ Z t ω = (i : ℤ) - 1}} := by
  dsimp only
  change (2 : ℝ) / i * (Real.cos (Real.pi / i)) ^ (2 * m) ≤
    P.real {ω | 2 * m < sInf {t : ℕ | genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1}}
  have hprob : IsProbabilityMeasure P := hind.iIndep.isProbabilityMeasure
  let A : Set Ω := {ω | ∀ t ≤ 2 * m, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1}
  let B : Set Ω :=
    {ω | 2 * m < sInf {t : ℕ | genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1}}
  let E (y : Fin (i - 1)) : Set Ω :=
    {ω | (∀ t ≤ 2 * m, genSSRWWalk ξ t ω ≠ -1 ∧ genSSRWWalk ξ t ω ≠ (i : ℤ) - 1) ∧
        genSSRWWalk ξ (2 * m) ω = (y.1 : ℤ)}
  have hA_eq : A = ⋃ y ∈ (Finset.univ : Finset (Fin (i - 1))), E y := by
    ext ω; simp only [A, E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and]
    constructor
    · intro hne
      have hbd := interior_bounds_of_ne_exit (isNearestNeighborPath_genSSRWWalk ξ ω) hi
        hne (2 * m) le_rfl
      have hlt : (genSSRWWalk ξ (2 * m) ω).toNat < i - 1 := by omega
      exact ⟨⟨(genSSRWWalk ξ (2 * m) ω).toNat, hlt⟩, hne, (Int.toNat_of_nonneg hbd.1).symm⟩
    · rintro ⟨y, hne, _⟩; exact hne
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin (i - 1)))) E := by
    intro y₁ _ y₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    apply hne; ext
    have h1' : genSSRWWalk ξ (2 * m) ω = (y₁.1 : ℤ) := h1.2
    have h2' : genSSRWWalk ξ (2 * m) ω = (y₂.1 : ℤ) := h2.2
    omega
  have hPA : P.real A = ∑ y : Fin (i - 1), P.real (E y) := by
    rw [hA_eq, measureReal_biUnion_finset (μ := P) hdisj
      (fun y _ ↦ measurable_stay_event hmeas (2 * m) y) (fun _ _ ↦ measure_ne_top P _)]
  have hsum_eq :
      ∑ y : Fin (i - 1), P.real (E y) =
        ∑ y : Fin (i - 1), (killedSSRWMatrix i ^ (2 * m)) ⟨0, by omega⟩ y :=
    Finset.sum_congr rfl fun y _ ↦
      ssrw_stay_prob_eq_killedSSRWMatrix_pow hmeas hind hp hq hi (2 * m) y
  have hB_ae : A ≤ᵐ[P] B := by
    filter_upwards [ssrw_ae_exit hmeas hind hp hi] with ω ⟨t₀, ht₀⟩ hωA
    change 2 * m < sInf {t : ℕ | genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1}
    let S : Set ℕ := {t : ℕ | genSSRWWalk ξ t ω = -1 ∨ genSSRWWalk ξ t ω = (i : ℤ) - 1}
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨t₀, ht₀⟩
    by_contra hle; push Not at hle
    rcases hmem with h1 | h2
    · exact (hωA (sInf S) hle).1 h1
    · exact (hωA (sInf S) hle).2 h2
  have hPA_le_PB : P.real A ≤ P.real B := by
    change (P A).toReal ≤ (P B).toReal
    exact ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae hB_ae)
  calc (2 : ℝ) / i * (Real.cos (Real.pi / i)) ^ (2 * m)
      ≤ ∑ y : Fin (i - 1), (killedSSRWMatrix i ^ (2 * m)) ⟨0, by omega⟩ y :=
        sum_killedSSRWMatrix_pow_two_mul_ge hi m
    _ = P.real A := by rw [hPA, hsum_eq]
    _ ≤ P.real B := hPA_le_PB

end WalkBridge

end Papers.arxiv_2610_36790
