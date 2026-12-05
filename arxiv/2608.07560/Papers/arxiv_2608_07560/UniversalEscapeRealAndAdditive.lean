module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Brian Shen, "The Exponent Set: A
   Third Natural Extension of the Mandelbrot-Julia Framework", arXiv:2608.07560,
   https://arxiv.org/abs/2608.07560. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07560.UniversalEscape

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Failure of Universal Escape Radii on the Negative Real Axis and for an Additive Example

This module completes Section 3.1 of the paper by proving that no finite universal escape radius
exists for $E(z_0, 0)$ when $z_0 < 0$ ($z_0 \ne -1$), deducing the full real-axis corollary for
$z_0 \in \mathbb{R} \setminus \{0, 1\}$, and proving via an alternating two-region trapping argument
that $E(z_0, c)$ admits no finite universal escape radius for the additive diagonal pair
$z_0 = c = (1 + i) / 10$ with nonzero real and imaginary parts.

## Main declarations

- `Papers.arxiv_2608_07560.exists_excursion_mem_exponentSet_neg_real`,
  `Papers.arxiv_2608_07560.not_exists_isUniversalEscapeRadius_neg_real`: absence of a finite
  universal escape radius for $E(z_0, 0)$ whenever $z_0 \in \mathbb{R}$, $z_0 < 0$, and
  $z_0 \ne -1$.
- `Papers.arxiv_2608_07560.exists_excursion_mem_exponentSet_real_axis`,
  `Papers.arxiv_2608_07560.not_exists_isUniversalEscapeRadius_real_axis`: full real-axis
  corollary proving that $E(z_0, 0)$ admits no finite universal escape radius for any
  $z_0 \in \mathbb{R} \setminus \{0, 1\}$.
- `Papers.arxiv_2608_07560.exists_excursion_mem_exponentSet_diagonal_tenth`,
  `Papers.arxiv_2608_07560.not_exists_isUniversalEscapeRadius_diagonal_tenth`,
  `Papers.arxiv_2608_07560.exists_nonzero_components_no_universal_escape_radius`: alternating
  trapping proof that $z_0 = c = (1 + i) / 10$ has nonzero real and imaginary parts and admits no
  finite universal escape radius.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 3.3 (`\label{thm:no-universal-radius-negative-real}`, Absence of a Universal Escape
  Radius for Negative Real Initial Values): `exists_excursion_mem_exponentSet_neg_real`,
  `not_exists_isUniversalEscapeRadius_neg_real`, `boundedExcursionInvariant_neg_real`.
- Corollary 3.4 (`\label{cor:no-universal-radius-real-axis}`, Absence of a Universal Escape
  Radius on the Real Axis): `exists_excursion_mem_exponentSet_real_axis`,
  `not_exists_isUniversalEscapeRadius_real_axis`, `boundedExcursionInvariant_real_axis`.
- Theorem 3.5 (`\label{thm:no-universal-radius-nonzero-components}`, An Additive Example with
  Nonzero Real and Imaginary Parts): `exists_excursion_mem_exponentSet_diagonal_tenth`,
  `not_exists_isUniversalEscapeRadius_diagonal_tenth`,
  `exists_nonzero_components_no_universal_escape_radius`,
  `boundedExcursionInvariant_diagonal_tenth`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2608_07560

/-! ### Theorem 3.3: Negative Real Initial Values -/

section NegativeReal

private noncomputable def negRealB (A : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  2 * Real.pi * (u + Real.pi * (N : ℝ)) / A

private noncomputable def negRealC (N : ℕ) (u : ℝ) : ℝ :=
  u * (u + 2 * Real.pi * (N : ℝ))

private noncomputable def negRealM (A : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (negRealB A N u + Real.sqrt (negRealB A N u ^ 2 + 4 * negRealC N u)) / 2

private noncomputable def negRealG (A : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  negRealM A N u * (u + Real.pi * (N : ℝ)) / (Real.pi * A)

private lemma continuousOn_negRealG (A : ℝ) (N : ℕ) :
    ContinuousOn (negRealG A N) (Set.Icc (Real.pi / 2) (3 * Real.pi / 4)) := by
  unfold negRealG negRealM negRealB negRealC
  fun_prop

private lemma negRealB_pos {A : ℝ} (hA : 0 < A) (N : ℕ) {u : ℝ} (hu : Real.pi / 2 ≤ u) :
    0 < negRealB A N u := by
  unfold negRealB
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  positivity

private lemma negRealC_pos (N : ℕ) {u : ℝ} (hu : Real.pi / 2 ≤ u) :
    0 < negRealC N u := by
  unfold negRealC
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  positivity

private lemma negRealB_lt_negRealM {A : ℝ} (hA : 0 < A) (N : ℕ) {u : ℝ} (hu : Real.pi / 2 ≤ u) :
    negRealB A N u < negRealM A N u := by
  unfold negRealM
  have hB : 0 < negRealB A N u := negRealB_pos hA N hu
  have hC : 0 < negRealC N u := negRealC_pos N hu
  have hsq : negRealB A N u < Real.sqrt (negRealB A N u ^ 2 + 4 * negRealC N u) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

private lemma negRealM_sq_sub_C {A : ℝ} (hA : 0 < A) (N : ℕ) {u : ℝ} (hu : Real.pi / 2 ≤ u) :
    negRealM A N u ^ 2 - negRealC N u = negRealB A N u * negRealM A N u := by
  unfold negRealM
  have hB : 0 < negRealB A N u := negRealB_pos hA N hu
  have hC : 0 < negRealC N u := negRealC_pos N hu
  have hnonneg : 0 ≤ negRealB A N u ^ 2 + 4 * negRealC N u := by positivity
  have hsq : Real.sqrt (negRealB A N u ^ 2 + 4 * negRealC N u) ^ 2 =
      negRealB A N u ^ 2 + 4 * negRealC N u := Real.sq_sqrt hnonneg
  linear_combination hsq / 4

private lemma negRealM_half_pi_le {A : ℝ} (hA : 0 < A) (N : ℕ) {u : ℝ} (hu : Real.pi / 2 ≤ u) :
    negRealM A N (Real.pi / 2) ≤ negRealM A N u := by
  unfold negRealM
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hB0 : 0 ≤ negRealB A N (Real.pi / 2) := (negRealB_pos hA N le_rfl).le
  have hB_le : negRealB A N (Real.pi / 2) ≤ negRealB A N u := by
    unfold negRealB
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hA.le
  have hC_le : negRealC N (Real.pi / 2) ≤ negRealC N u := by
    unfold negRealC
    have h2 : Real.pi / 2 + 2 * Real.pi * (N : ℝ) ≤ u + 2 * Real.pi * (N : ℝ) := by linarith
    exact mul_le_mul hu h2 (by positivity) hu0.le
  have hsq_le : negRealB A N (Real.pi / 2) ^ 2 ≤ negRealB A N u ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hB0, abs_of_nonneg (hB0.trans hB_le)]; exact hB_le)
  have hrad : Real.sqrt (negRealB A N (Real.pi / 2) ^ 2 + 4 * negRealC N (Real.pi / 2)) ≤
      Real.sqrt (negRealB A N u ^ 2 + 4 * negRealC N u) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma exists_nat_negRealG_properties {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧
      1 < negRealG A N (3 * Real.pi / 4) - negRealG A N (Real.pi / 2) ∧
      B < negRealB A N (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * A ^ 2 / Real.pi ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (A * max B 0 / (2 * Real.pi ^ 2))
  let N : ℕ := max (max N₁ N₂) 1
  have hN_ge1 : 1 ≤ N := le_max_right _ _
  have hN1_le : (N₁ : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((le_max_left N₁ N₂).trans (le_max_left _ 1))
  have hN2_le : (N₂ : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1))
  refine ⟨N, hN_ge1, ?_, ?_⟩
  · have hM_le : negRealM A N (Real.pi / 2) ≤ negRealM A N (3 * Real.pi / 4) :=
      negRealM_half_pi_le hA N (by linarith)
    have hS_pos : 0 < 3 * Real.pi / 4 + Real.pi * (N : ℝ) := by positivity
    have hM_pos : 0 < negRealM A N (Real.pi / 2) :=
      (negRealB_pos hA N le_rfl).trans (negRealB_lt_negRealM hA N le_rfl)
    have hdiff_ge : negRealM A N (Real.pi / 2) / (4 * A) ≤
        negRealG A N (3 * Real.pi / 4) - negRealG A N (Real.pi / 2) := by
      unfold negRealG
      have h1 : negRealM A N (Real.pi / 2) * (3 * Real.pi / 4 + Real.pi * (N : ℝ)) ≤
          negRealM A N (3 * Real.pi / 4) * (3 * Real.pi / 4 + Real.pi * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hM_le hS_pos.le
      have hden : 0 < Real.pi * A := mul_pos hpi hA
      rw [← sub_div, le_div_iff₀ hden]
      have hrew : negRealM A N (Real.pi / 2) / (4 * A) * (Real.pi * A) =
          negRealM A N (Real.pi / 2) * (Real.pi / 4) := by
        field_simp [hA.ne']
      rw [hrew]
      linarith
    have hB_gt : 4 * A < negRealB A N (Real.pi / 2) := by
      unfold negRealB
      rw [lt_div_iff₀ hA]
      have h1 : 2 * A ^ 2 < (N : ℝ) * Real.pi ^ 2 := by
        have hlt : 2 * A ^ 2 / Real.pi ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₁ hN1_le
        exact (div_lt_iff₀ (sq_pos_of_pos hpi)).mp hlt
      nlinarith
    have hM_gt : 1 < negRealM A N (Real.pi / 2) / (4 * A) := by
      rw [one_lt_div (by positivity : 0 < 4 * A)]
      linarith [negRealB_lt_negRealM hA N le_rfl]
    linarith
  · unfold negRealB
    rw [lt_div_iff₀ hA]
    have h1 : A * max B 0 < (N : ℝ) * (2 * Real.pi ^ 2) := by
      have hlt : A * max B 0 / (2 * Real.pi ^ 2) < (N : ℝ) := lt_of_lt_of_le hN₂ hN2_le
      exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi ^ 2)).mp hlt
    nlinarith [le_max_left B 0]

private lemma exp_int_mul_two_pi_I (m : ℤ) :
    Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩

private lemma arg_neg_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.arg (-(r : ℂ)) = Real.pi :=
  Complex.arg_eq_pi_iff.mpr ⟨by simp [hr], by simp⟩

private lemma log_ofReal_mul_exp_ofReal_I {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.log ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.log R : ℂ) + (θ : ℂ) * Complex.I := by
  have hnorm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
    rw [Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [Complex.log, hnorm, harg]

/-- **Theorem 3.3 (quantitative excursion)**: for $c = 0$ and real $z_0 < 0$ with $z_0 \ne -1$,
every $r > 0$ admits an exponent $x \in E(z_0, 0)$ whose first iterate exceeds $r$. -/
theorem exists_excursion_mem_exponentSet_neg_real {z₀ : ℝ} (hz₀ : z₀ < 0) (hne : z₀ ≠ -1)
    {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ exponentSet (z₀ : ℂ) 0, ∃ n : ℕ, r < ‖orbitSeq (z₀ : ℂ) 0 x n‖ := by
  have hz₀C : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀.ne
  let ρ : ℝ := -z₀
  have hρ : 0 < ρ := neg_pos.mpr hz₀
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ hne (by dsimp [ρ] at h1; linarith)
  set a : ℝ := Real.log ρ
  have ha : a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hρ hρ_ne
  set A : ℝ := |a|
  have hA : 0 < A := abs_pos.mpr ha
  let σ : ℝ := -a / A
  have hσA : σ * A = -a := div_mul_cancel₀ _ hA.ne'
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp [σ]
    rw [div_pow, neg_sq, sq_abs, div_self (sq_pos_iff.mpr ha).ne']
  have hlog_z₀ : Complex.log (z₀ : ℂ) = (a : ℂ) + (Real.pi : ℂ) * Complex.I := by
    have hz₀_eq : (z₀ : ℂ) = -((ρ : ℝ) : ℂ) := by
      dsimp [ρ]
      push_cast
      ring
    rw [hz₀_eq, Complex.log, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      arg_neg_ofReal_pos hρ]
  obtain ⟨N, _, hgap, hB_low⟩ :=
    exists_nat_negRealG_properties hA (max 0 (Real.log r))
  have hG_half_pos : 0 < negRealG A N (Real.pi / 2) := by
    unfold negRealG
    have hM_pos : 0 < negRealM A N (Real.pi / 2) :=
      (negRealB_pos hA N le_rfl).trans (negRealB_lt_negRealM hA N le_rfl)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  let m : ℕ := Nat.ceil (negRealG A N (Real.pi / 2))
  have hm_ge : negRealG A N (Real.pi / 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ negRealG A N (3 * Real.pi / 4) := by
    have hlt : (m : ℝ) < negRealG A N (Real.pi / 2) + 1 :=
      Nat.ceil_lt_add_one hG_half_pos.le
    linarith
  have hivt := intermediate_value_Icc
    (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 4)
    (continuousOn_negRealG A N)
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt ⟨hm_ge, hm_le⟩
  let M : ℝ := negRealM A N u
  let S : ℝ := u + Real.pi * (N : ℝ)
  have hM_gt_B : negRealB A N u < M := negRealB_lt_negRealM hA N hu_mem.1
  have hM_gt : max 0 (Real.log r) < M := by
    have hB_mono : negRealB A N (Real.pi / 2) ≤ negRealB A N u := by
      unfold negRealB
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hu_mem.1]) (by positivity)) hA.le
    exact (hB_low.trans_le hB_mono).trans hM_gt_B
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_left 0 (Real.log r)) hM_gt
  let θ : ℝ := σ * u
  let p : ℤ := if a < 0 then (N : ℤ) else -(N : ℤ)
  have hp_cast : (p : ℝ) = σ * (N : ℝ) := by
    dsimp [p, σ, A]
    split_ifs with ha_neg
    · rw [abs_of_neg ha_neg, div_self (neg_ne_zero.mpr ha)]
      push_cast
      ring
    · push Not at ha_neg
      have ha_pos : 0 < a := lt_of_le_of_ne ha_neg ha.symm
      rw [abs_of_pos ha_pos]
      have : -a / a = -1 := by field_simp [ha]
      rw [this]
      push_cast
      ring
  let T : ℝ := θ + 2 * Real.pi * (p : ℝ)
  have hT_eq : T = σ * (u + 2 * Real.pi * (N : ℝ)) := by
    dsimp [T, θ]
    rw [hp_cast]
    ring
  let denom : ℂ := (a : ℂ) + (Real.pi : ℂ) * Complex.I
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [denom] at him
  let x : ℂ := ((M : ℂ) + (T : ℂ) * Complex.I) / denom
  have hx_log0 : x * Complex.log (z₀ : ℂ) = (M : ℂ) + (T : ℂ) * Complex.I := by
    rw [hlog_z₀]
    dsimp [x, denom]
    exact div_mul_cancel₀ _ hdenom_ne
  have hz₁_eq : (z₀ : ℂ) ^ x = (Real.exp M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz₀C, mul_comm, hx_log0, Complex.exp_add,
      ← Complex.ofReal_exp]
    congr 1
    have hT_split : (T : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [T]
      push_cast
      ring
    rw [hT_split, Complex.exp_add, exp_int_mul_two_pi_I, mul_one]
  have hz₁_ne : (z₀ : ℂ) ^ x ≠ 0 := by
    rw [hz₁_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos M).ne')
      (Complex.exp_ne_zero _)
  have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hu1 : Real.pi / 2 ≤ u := hu_mem.1
    have hu2 : u ≤ 3 * Real.pi / 4 := hu_mem.2
    have hσ_cases : σ = 1 ∨ σ = -1 := sq_eq_one_iff.mp hσ_sq
    rcases hσ_cases with hσ1 | hσm1
    · dsimp [θ]
      rw [hσ1, one_mul]
      exact ⟨by linarith, by linarith⟩
    · dsimp [θ]
      rw [hσm1]
      exact ⟨by linarith, by linarith⟩
  have hlog_z₁ : Complex.log ((z₀ : ℂ) ^ x) = (M : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hz₁_eq, log_ofReal_mul_exp_ofReal_I (Real.exp_pos M) hθ_Ioc, Real.log_exp]
  have hMS : M * S = Real.pi * A * (m : ℝ) := by
    have hG : negRealG A N u = (m : ℝ) := hu_eq
    unfold negRealG at hG
    have hden : Real.pi * A ≠ 0 := (mul_pos Real.pi_pos hA).ne'
    linarith [(div_eq_iff hden).mp hG]
  have hTθ : T * θ = negRealC N u := by
    rw [hT_eq]
    dsimp [θ, negRealC]
    calc (σ * (u + 2 * Real.pi * (N : ℝ))) * (σ * u)
        = σ ^ 2 * (u * (u + 2 * Real.pi * (N : ℝ))) := by ring
      _ = u * (u + 2 * Real.pi * (N : ℝ)) := by rw [hσ_sq, one_mul]
  have hM_sub : M ^ 2 - T * θ = 2 * Real.pi ^ 2 * (m : ℝ) := by
    rw [hTθ, negRealM_sq_sub_C hA N hu_mem.1]
    unfold negRealB
    have hS_def : u + Real.pi * (N : ℝ) = S := rfl
    rw [hS_def]
    calc 2 * Real.pi * S / A * M = 2 * Real.pi * (M * S) / A := by ring
      _ = 2 * Real.pi * (Real.pi * A * (m : ℝ)) / A := by rw [hMS]
      _ = 2 * Real.pi ^ 2 * (m : ℝ) := by field_simp [hA.ne']
  have hM_add : M * (T + θ) = -2 * Real.pi * a * (m : ℝ) := by
    have hsum : T + θ = 2 * σ * S := by
      rw [hT_eq]
      dsimp [θ, S]
      ring
    rw [hsum]
    calc M * (2 * σ * S) = 2 * (σ * A) * (Real.pi * (m : ℝ)) := by
          linear_combination 2 * σ * hMS
      _ = 2 * (-a) * (Real.pi * (m : ℝ)) := by rw [hσA]
      _ = -2 * Real.pi * a * (m : ℝ) := by ring
  have hx_log1 : x * Complex.log ((z₀ : ℂ) ^ x) =
      ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hlog_z₁]
    dsimp [x]
    rw [div_mul_eq_mul_div, div_eq_iff hdenom_ne]
    have hprod : ((M : ℂ) + (T : ℂ) * Complex.I) * ((M : ℂ) + (θ : ℂ) * Complex.I) =
        ((M ^ 2 - T * θ : ℝ) : ℂ) + ((M * (T + θ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (T : ℂ) * (θ : ℂ) * Complex.I_sq
    rw [hprod, hM_sub, hM_add]
    dsimp [denom]
    push_cast
    linear_combination 2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * Complex.I_sq
  have hz₂_eq : ((z₀ : ℂ) ^ x) ^ x = 1 := by
    rw [Complex.cpow_def_of_ne_zero hz₁_ne, mul_comm, hx_log1, exp_int_mul_two_pi_I]
  obtain ⟨hx_mem, horb1, _⟩ := purePower_collapse_mem_exponentSet hz₀C hz₁_ne hz₂_eq
  refine ⟨x, hx_mem, 1, ?_⟩
  rw [horb1, hz₁_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos M), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Real.log_lt_iff_lt_exp hr).mp ((le_max_right 0 (Real.log r)).trans_lt hM_gt)

/-- **Theorem 3.3**: for $c = 0$ and real $z_0 < 0$ with $z_0 \ne -1$, the Exponent Set
$E(z_0, 0)$ admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_neg_real {z₀ : ℝ} (hz₀ : z₀ < 0) (hne : z₀ ≠ -1) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius (z₀ : ℂ) 0 r :=
  not_exists_isUniversalEscapeRadius_of_forall_excursion fun _ hr ↦
    exists_excursion_mem_exponentSet_neg_real hz₀ hne hr

/-- On the negative real axis ($z_0 < 0, z_0 \ne -1$), $A(z_0, 0) = +\infty$. -/
theorem boundedExcursionInvariant_neg_real {z₀ : ℝ} (hz₀ : z₀ < 0) (hne : z₀ ≠ -1) :
    boundedExcursionInvariant (z₀ : ℂ) 0 = ⊤ :=
  boundedExcursionInvariant_eq_top_of_not_exists_radius
    (not_exists_isUniversalEscapeRadius_neg_real hz₀ hne)

end NegativeReal

/-! ### Corollary 3.4: Full Real Axis -/

section RealAxis

/-- **Corollary 3.4 (quantitative excursion)**: for $c = 0$ and every real $z_0 \ne 0, 1$,
every $r > 0$ admits an exponent $x \in E(z_0, 0)$ whose first iterate exceeds $r$. -/
theorem exists_excursion_mem_exponentSet_real_axis {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (hne : z₀ ≠ 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ exponentSet (z₀ : ℂ) 0, ∃ n : ℕ, r < ‖orbitSeq (z₀ : ℂ) 0 x n‖ := by
  rcases lt_or_gt_of_ne hz₀ with hz₀_neg | hz₀_pos
  · by_cases hm1 : z₀ = -1
    · subst hm1
      refine exists_excursion_mem_exponentSet_unit_circle ?_ ?_ r
      · simp
      · norm_num
    · exact exists_excursion_mem_exponentSet_neg_real hz₀_neg hm1 hr
  · exact exists_excursion_mem_exponentSet_pos_real hz₀_pos hne hr

/-- **Corollary 3.4**: for $c = 0$ and every real $z_0 \ne 0, 1$, the Exponent Set $E(z_0, 0)$
admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_real_axis {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (hne : z₀ ≠ 1) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius (z₀ : ℂ) 0 r :=
  not_exists_isUniversalEscapeRadius_of_forall_excursion fun _ hr ↦
    exists_excursion_mem_exponentSet_real_axis hz₀ hne hr

/-- On the punctured real axis ($z_0 \in \mathbb{R} \setminus \{0, 1\}$), $A(z_0, 0) = +\infty$. -/
theorem boundedExcursionInvariant_real_axis {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (hne : z₀ ≠ 1) :
    boundedExcursionInvariant (z₀ : ℂ) 0 = ⊤ :=
  boundedExcursionInvariant_eq_top_of_not_exists_radius
    (not_exists_isUniversalEscapeRadius_real_axis hz₀ hne)

end RealAxis

/-! ### Theorem 3.5: Additive Example with Nonzero Real and Imaginary Parts -/

section AdditiveExample

private noncomputable def diagTenth : ℂ :=
  (1 + Complex.I) / 10

private lemma diagTenth_re : diagTenth.re = 1 / 10 := by
  simp [diagTenth]

private lemma diagTenth_im : diagTenth.im = 1 / 10 := by
  simp [diagTenth]

private lemma norm_diagTenth_sq : ‖diagTenth‖ ^ 2 = 1 / 50 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, diagTenth_re, diagTenth_im]
  norm_num

private lemma norm_diagTenth_pos : 0 < ‖diagTenth‖ := by
  rw [norm_pos_iff]
  intro h0
  have hsq := norm_diagTenth_sq
  rw [h0, norm_zero] at hsq
  norm_num at hsq

private lemma norm_diagTenth_lt_half : ‖diagTenth‖ < 1 / 2 := by
  nlinarith [norm_diagTenth_sq, norm_nonneg diagTenth]

private lemma cpow_neg_natCast_eq_inv_pow (z : ℂ) (N : ℕ) :
    z ^ ((-N : ℤ) : ℂ) = (z ^ N)⁻¹ := by
  rw [Int.cast_neg, Int.cast_natCast, Complex.cpow_neg, Complex.cpow_natCast, inv_eq_one_div]

private lemma exists_trapping_exponent_diagTenth (r : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧
      let ρ : ℝ := ‖diagTenth‖
      let η : ℝ := ρ / 2
      let RN : ℝ := (ρ + η) ^ (-N : ℤ) - ρ
      max r 1 < RN ∧ RN ^ (-N : ℤ) ≤ η := by
  let ρ : ℝ := ‖diagTenth‖
  let η : ℝ := ρ / 2
  have hρ : 0 < ρ := norm_diagTenth_pos
  have hη : 0 < η := half_pos hρ
  have hsum_pos : 0 < ρ + η := by linarith
  have hsum_lt1 : ρ + η < 1 := by
    dsimp [η, ρ]
    linarith [norm_diagTenth_lt_half]
  have hinv_gt1 : 1 < (ρ + η)⁻¹ := one_lt_inv₀ hsum_pos |>.mpr hsum_lt1
  have htend_RN : Tendsto (fun N : ℕ ↦ (ρ + η) ^ (-N : ℤ) - ρ) atTop atTop := by
    have hpow : Tendsto (fun N : ℕ ↦ ((ρ + η)⁻¹) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hinv_gt1
    have heq : (fun N : ℕ ↦ (ρ + η) ^ (-N : ℤ) - ρ) =
        fun N : ℕ ↦ ((ρ + η)⁻¹) ^ N - ρ := by
      ext N
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [heq]
    exact Filter.tendsto_atTop_add_const_right atTop (-ρ) hpow
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp htend_RN) (max (max r 1) 2 + 1))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (η⁻¹ + 1))
  let N : ℕ := max (max N₁ N₂) 1
  have hN_ge1 : 1 ≤ N := le_max_right _ _
  have hRN_big : max (max r 1) 2 + 1 ≤ (ρ + η) ^ (-N : ℤ) - ρ :=
    hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ 1))
  let RN : ℝ := (ρ + η) ^ (-N : ℤ) - ρ
  have hRN_gt2 : 2 ≤ RN := by
    dsimp [RN]
    linarith [le_max_right (max r 1) 2]
  have h2_le : η⁻¹ ≤ (2 : ℝ) ^ N := by
    have h := hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ 1))
    linarith
  have hRN_pow : RN ^ (-N : ℤ) ≤ η := by
    rw [zpow_neg, zpow_natCast]
    have hpow2 : (2 : ℝ) ^ N ≤ RN ^ N := pow_le_pow_left₀ (by norm_num) hRN_gt2 N
    have hpos2 : 0 < (2 : ℝ) ^ N := by positivity
    calc (RN ^ N)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ := inv_anti₀ hpos2 hpow2
      _ ≤ (η⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hη) h2_le
      _ = η := inv_inv η
  refine ⟨N, hN_ge1, ?_, hRN_pow⟩
  linarith [le_max_left (max r 1) 2]

/-- **Theorem 3.5 (quantitative excursion)**: for $z_0 = c = (1 + i) / 10$, every $r > 0$
admits an exponent $x \in E(z_0, c)$ whose first iterate exceeds $r$. -/
theorem exists_excursion_mem_exponentSet_diagonal_tenth {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ exponentSet ((1 + Complex.I) / 10) ((1 + Complex.I) / 10),
      ∃ n : ℕ, r < ‖orbitSeq ((1 + Complex.I) / 10) ((1 + Complex.I) / 10) x n‖ := by
  let s : ℂ := diagTenth
  let ρ : ℝ := ‖s‖
  let η : ℝ := ρ / 2
  have hρ : 0 < ρ := norm_diagTenth_pos
  have hη : 0 < η := half_pos hρ
  obtain ⟨N, _, hRN_gt, hRN_pow⟩ := exists_trapping_exponent_diagTenth r
  let RN : ℝ := (ρ + η) ^ (-N : ℤ) - ρ
  let UN : ℝ := (ρ - η) ^ (-N : ℤ) + ρ
  let x : ℂ := ((-N : ℤ) : ℂ)
  have hRN_r : r < RN := lt_of_le_of_lt (le_max_left r 1) hRN_gt
  have hRN_pos : 0 < RN := hr.trans hRN_r
  let A : Set ℂ := Metric.closedBall s η
  have hA_bounds : ∀ z ∈ A, ρ - η ≤ ‖z‖ ∧ ‖z‖ ≤ ρ + η := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le s z
      rw [norm_sub_rev] at htri
      dsimp [ρ]
      linarith
    · have htri := norm_add_le s (z - s)
      rw [add_sub_cancel] at htri
      dsimp [ρ]
      linarith
  have hA_ne : ∀ z ∈ A, z ≠ 0 := by
    intro z hz h0
    have hlow := (hA_bounds z hz).1
    rw [h0, norm_zero] at hlow
    dsimp [η] at hlow
    linarith
  have hstep1 : ∀ z ∈ A, RN ≤ ‖z ^ x + s‖ ∧ ‖z ^ x + s‖ ≤ UN := by
    intro z hz
    obtain ⟨hlow, hhigh⟩ := hA_bounds z hz
    have hzn_norm : ‖z ^ x‖ = ‖z‖ ^ (-N : ℤ) := by
      dsimp [x]
      rw [cpow_neg_natCast_eq_inv_pow z N, norm_inv, norm_pow, zpow_neg, zpow_natCast]
    have hzn_low : (ρ + η) ^ (-N : ℤ) ≤ ‖z ^ x‖ := by
      rw [hzn_norm, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos (by dsimp [η] at hlow; linarith) N)
        (pow_le_pow_left₀ (norm_nonneg z) hhigh N)
    have hzn_high : ‖z ^ x‖ ≤ (ρ - η) ^ (-N : ℤ) := by
      rw [hzn_norm, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos (by dsimp [η]; linarith) N)
        (pow_le_pow_left₀ (by dsimp [η]; linarith) hlow N)
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le (z ^ x) (-s)
      rw [sub_neg_eq_add, norm_neg] at htri
      dsimp [RN, ρ]
      linarith
    · have htri := norm_add_le (z ^ x) s
      dsimp [UN, ρ]
      linarith
  have hstep2 : ∀ z : ℂ, RN ≤ ‖z‖ → z ^ x + s ∈ A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    dsimp [x]
    rw [cpow_neg_natCast_eq_inv_pow z N, norm_inv, norm_pow]
    have hpow : RN ^ N ≤ ‖z‖ ^ N := pow_le_pow_left₀ hRN_pos.le hz N
    have hinv : (‖z‖ ^ N)⁻¹ ≤ (RN ^ N)⁻¹ := inv_anti₀ (pow_pos hRN_pos N) hpow
    have hRN_eq : (RN ^ N)⁻¹ = RN ^ (-N : ℤ) := by rw [zpow_neg, zpow_natCast]
    exact hinv.trans (hRN_eq ▸ hRN_pow)
  let orb : ℕ → ℂ := Nat.rec s (fun _ w ↦ w ^ x + s)
  have htrap : ∀ j : ℕ, orb (2 * j) ∈ A ∧ RN ≤ ‖orb (2 * j + 1)‖ ∧ ‖orb (2 * j + 1)‖ ≤ UN := by
    intro j
    induction j with
    | zero =>
      have h0 : orb 0 ∈ A := Metric.mem_closedBall_self hη.le
      exact ⟨h0, hstep1 (orb 0) h0⟩
    | succ j ih =>
      have heven : orb (2 * (j + 1)) ∈ A := by
        have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
        rw [hidx]
        exact hstep2 (orb (2 * j + 1)) ih.2.1
      have hodd := hstep1 (orb (2 * (j + 1))) heven
      exact ⟨heven, hodd⟩
  have hne : ∀ n : ℕ, orb n ≠ 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j = 2 * j := by ring
      rw [h2j]
      exact hA_ne _ (htrap j).1
    · intro h0
      have hlow : RN ≤ ‖orb (2 * j + 1)‖ := (htrap j).2.1
      simp only [h0, norm_zero] at hlow
      linarith
  obtain ⟨hdef, horb⟩ := isAllTimeDefined_of_forall_ne_zero (z₀ := s) (c := s) (x := x)
    orb rfl (fun _ ↦ by simp [orb]) hne
  have hbdd : IsBoundedOrbit s s x := by
    rw [isBoundedOrbit_iff_exists_le]
    refine ⟨max (ρ + η) UN, fun n ↦ ?_⟩
    rw [horb n]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j = 2 * j := by ring
      rw [h2j]
      exact ((hA_bounds _ (htrap j).1).2).trans (le_max_left _ _)
    · exact ((htrap j).2.2).trans (le_max_right _ _)
  refine ⟨x, mem_exponentSet_iff.mpr ⟨hdef, hbdd⟩, 1, ?_⟩
  change r < ‖orbitSeq s s x 1‖
  rw [horb 1]
  exact hRN_r.trans_le (htrap 0).2.1

/-- **Theorem 3.5 (diagonal instance)**: for $z_0 = c = (1 + i) / 10$, the Exponent Set
$E(z_0, c)$ admits no finite universal escape radius. -/
theorem not_exists_isUniversalEscapeRadius_diagonal_tenth :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius ((1 + Complex.I) / 10) ((1 + Complex.I) / 10) r :=
  not_exists_isUniversalEscapeRadius_of_forall_excursion fun _ hr ↦
    exists_excursion_mem_exponentSet_diagonal_tenth hr

/-- For $z_0 = c = (1 + i) / 10$, $A(z_0, c) = +\infty$. -/
theorem boundedExcursionInvariant_diagonal_tenth :
    boundedExcursionInvariant ((1 + Complex.I) / 10) ((1 + Complex.I) / 10) = ⊤ :=
  boundedExcursionInvariant_eq_top_of_not_exists_radius
    not_exists_isUniversalEscapeRadius_diagonal_tenth

/-- **Theorem 3.5**: there exist parameters $z_0, c \in \mathbb{C}$ with nonzero real and
imaginary parts ($\mathrm{Re}(z_0) \ne 0$, $\mathrm{Im}(z_0) \ne 0$, $\mathrm{Re}(c) \ne 0$,
$\mathrm{Im}(c) \ne 0$) for which $E(z_0, c)$ admits no finite universal escape radius. -/
theorem exists_nonzero_components_no_universal_escape_radius :
    ∃ z₀ c : ℂ, z₀.re ≠ 0 ∧ z₀.im ≠ 0 ∧ c.re ≠ 0 ∧ c.im ≠ 0 ∧
      ¬ ∃ r : ℝ, IsUniversalEscapeRadius z₀ c r :=
  ⟨diagTenth, diagTenth,
    by rw [diagTenth_re]; norm_num,
    by rw [diagTenth_im]; norm_num,
    by rw [diagTenth_re]; norm_num,
    by rw [diagTenth_im]; norm_num,
    not_exists_isUniversalEscapeRadius_diagonal_tenth⟩

end AdditiveExample

end Papers.arxiv_2608_07560
