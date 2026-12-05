module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.Mollifier
public import Papers.arxiv_2610_16295.Normalization
public import Papers.arxiv_2610_16295.QueryProg
public import Papers.arxiv_2610_16295.RandomizedDerivativeLower

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized Full-Information Query Lower Bound

This module formalizes the logarithmic query complexity lower bound for randomized algorithms with
full $p$-th order jet access $\mathcal{O}_f^{0:p}(x) = (f(x), f'(x), \ldots, f^{(p)}(x))$ under
standard Lean axioms, following Section 6 and Appendix E of Huanjian Zhou and Taiji Suzuki,
*On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One
Dimension* (`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- `fullHardK`: derivative-oscillation and higher-derivative scaling constant `K ≥ 2` built from
  `smoothStepPhi`.
- `fullHardM`: number of hidden candidate intervals `m = ⌊(2 * fullHardK p * ε)⁻¹⌋`.
- `fullHardFun`: smooth periodic sawtooth-step hard family constructed from `smoothStepPhi`.
- `contDiff_fullHardFun` and `iteratedDeriv_fullHardFun`: global $C^\infty$ regularity and exact
  derivative formulas of all orders $r \ge 1$ via local finite-sum representation.
- `fullHardFamily_properties`: regularity, initial gap $\le K^{-1} \le 1$, simultaneous Hölder
  seminorm bounds $\le 1$, at-most-ternary full-jet indistinguishability, and disjoint
  $\varepsilon$-stationary localization on `randHardHidden m j`.
- `execAux_image_card_le_three_pow`: $3^N$ output-leaf bound for adaptive query trees under
  at-most-ternary oracle branching.
- `randomized_full_jet_lower_bound_general`, `randomized_full_jet_lower_bound_ofReal`, and
  `randomized_full_jet_lower_bound`: logarithmic randomized query complexity lower bounds for
  `oracle0ToP p` (as well as `oracle01`, `oracle0`, and `detQueryComplexity`).

## Source correspondence

- `arxiv.tex`:
  - Section 6.1 Hard Family (`subsec:randomized-full-jet-hard-family`, lines 1531–1569).
  - Lemma `lmm:randomized-hard-family` (lines 1575–1602) and Appendix E.1
    (`app:randomized-hard-family-properties`, lines 2517–2611).
  - Theorem `thm:randomized-full-jet-lower-bound` (lines 1500–1521, sketch lines 1610–1633) and
    Appendix E.2 (`app:randomized-full-jet-lower-bound`, lines 2612–2699).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2610_16295

/-! ### Part 1: Smooth Periodic Full-Information Hard Family -/

section HardFamily

/-- Uniform derivative scaling constant `K ≥ 2` for `smoothStepPhi` at order `p`, satisfying
`2 * |iteratedDeriv r smoothStepPhi t| ≤ fullHardK p` and
`|iteratedDeriv (r + 1) smoothStepPhi t| ≤ fullHardK p` for all `1 ≤ r ≤ p`. -/
def fullHardK (p : ℕ) : ℝ :=
  2 * (exists_smoothStepPhi_deriv_bound p).choose

/-- Definitional unfolding of `fullHardK`. -/
theorem fullHardK_def (p : ℕ) :
    fullHardK p = 2 * (exists_smoothStepPhi_deriv_bound p).choose := by
  unfold fullHardK; rfl

/-- The scaling constant `fullHardK p` is at least `2`. -/
theorem two_le_fullHardK (p : ℕ) : 2 ≤ fullHardK p := by
  rw [fullHardK_def]
  have h1 : 1 ≤ (exists_smoothStepPhi_deriv_bound p).choose :=
    (exists_smoothStepPhi_deriv_bound p).choose_spec.1
  linarith

/-- The scaling constant `fullHardK p` is at least `1`. -/
theorem one_le_fullHardK (p : ℕ) : 1 ≤ fullHardK p :=
  le_trans (by norm_num) (two_le_fullHardK p)

/-- Strict positivity of `fullHardK p`. -/
theorem fullHardK_pos (p : ℕ) : 0 < fullHardK p :=
  lt_of_lt_of_le (by norm_num) (two_le_fullHardK p)

/-- Twice the `r`-th derivative of `smoothStepPhi` is bounded by `fullHardK p` for `1 ≤ r ≤ p`. -/
theorem two_mul_abs_iteratedDeriv_smoothStepPhi_le {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (t : ℝ) :
    2 * |iteratedDeriv r smoothStepPhi t| ≤ fullHardK p := by
  rw [fullHardK_def]
  have h := (exists_smoothStepPhi_deriv_bound p).choose_spec.2 r hr1 (by omega) t
  linarith

/-- The `(r + 1)`-th derivative of `smoothStepPhi` is bounded by `fullHardK p` for `r ≤ p`. -/
theorem abs_iteratedDeriv_succ_smoothStepPhi_le {p r : ℕ} (hrp : r ≤ p) (t : ℝ) :
    |iteratedDeriv (r + 1) smoothStepPhi t| ≤ fullHardK p := by
  rw [fullHardK_def]
  have h1 : 1 ≤ (exists_smoothStepPhi_deriv_bound p).choose :=
    (exists_smoothStepPhi_deriv_bound p).choose_spec.1
  have h := (exists_smoothStepPhi_deriv_bound p).choose_spec.2 (r + 1) (by omega) (by omega) t
  linarith

/-- Number of hidden candidate intervals `m = ⌊(2 * fullHardK p * ε)⁻¹⌋`. -/
def fullHardM (p : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((2 * fullHardK p * ε)⁻¹)

/-- Definitional unfolding of `fullHardM`. -/
theorem fullHardM_def (p : ℕ) (ε : ℝ) :
    fullHardM p ε = Nat.floor ((2 * fullHardK p * ε)⁻¹) := by
  unfold fullHardM; rfl

/-- Size and reciprocal bounds for `m = fullHardM p ε` when `0 < ε ≤ (4 * fullHardK p)⁻¹`. -/
theorem fullHardM_bounds {p : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (4 * fullHardK p)⁻¹) :
    2 ≤ fullHardM p ε ∧
      (4 * fullHardK p * ε)⁻¹ ≤ (fullHardM p ε : ℝ) ∧
      2 * fullHardK p * ε ≤ (fullHardM p ε : ℝ)⁻¹ := by
  rw [fullHardM_def]
  have hK : 0 < fullHardK p := fullHardK_pos p
  have hpos : 0 < 2 * fullHardK p * ε := by positivity
  have h2 : 2 ≤ (2 * fullHardK p * ε)⁻¹ := by
    have h1 : 2 * fullHardK p * ε ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * fullHardK p)
      rwa [mul_inv_rev, ← mul_assoc,
        show (2 * fullHardK p) * (fullHardK p)⁻¹ = 2 by field_simp [hK.ne'],
        show (2 : ℝ) * 4⁻¹ = 1 / 2 by norm_num] at this
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  have hm2 : 2 ≤ Nat.floor ((2 * fullHardK p * ε)⁻¹) := Nat.le_floor (by exact_mod_cast h2)
  have hm2_real : (2 : ℝ) ≤ (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ) := by exact_mod_cast hm2
  have hfl : (2 * fullHardK p * ε)⁻¹ - 1 < (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hm_ge_half : (2 * fullHardK p * ε)⁻¹ / 2 ≤ (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ) := by
    linarith
  have h4K : (4 * fullHardK p * ε)⁻¹ = (2 * fullHardK p * ε)⁻¹ / 2 := by
    field_simp [hK.ne', hε0.ne']
    ring
  have hm_le : (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ) ≤ (2 * fullHardK p * ε)⁻¹ :=
    Nat.floor_le (inv_nonneg.mpr hpos.le)
  have hm_pos : (0 : ℝ) < (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ) := by linarith
  have hdelta_lo : 2 * fullHardK p * ε ≤ (Nat.floor ((2 * fullHardK p * ε)⁻¹) : ℝ)⁻¹ :=
    (le_inv_comm₀ hpos hm_pos).mpr hm_le
  exact ⟨hm2, h4K ▸ hm_ge_half, hdelta_lo⟩

/-- Smooth periodic sawtooth-step function: `(1 - x / m) / fullHardK p` for `x < 0` and
`(1 - (x - ⌊x / m⌋ * m) / m + smoothStepPhi (x - ⌊x / m⌋ * m - (j - 1))) / fullHardK p` for
`0 ≤ x`. -/
def fullHardFun (p m j : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then
    (1 - x / (m : ℝ)) / fullHardK p
  else
    let k : ℤ := Int.floor (x / (m : ℝ))
    let t : ℝ := x - (k : ℝ) * (m : ℝ)
    (1 - t / (m : ℝ) + smoothStepPhi (t - ((j : ℝ) - 1))) / fullHardK p

/-- Definitional unfolding of `fullHardFun`. -/
theorem fullHardFun_def (p m j : ℕ) (x : ℝ) :
    fullHardFun p m j x =
      if x < 0 then
        (1 - x / (m : ℝ)) / fullHardK p
      else
        let k : ℤ := Int.floor (x / (m : ℝ))
        let t : ℝ := x - (k : ℝ) * (m : ℝ)
        (1 - t / (m : ℝ) + smoothStepPhi (t - ((j : ℝ) - 1))) / fullHardK p := by
  unfold fullHardFun; rfl

/-- Evaluation of `fullHardFun p m j` on `(-∞, 0)`. -/
@[simp, grind =]
theorem fullHardFun_of_neg {p m j : ℕ} {x : ℝ} (hx : x < 0) :
    fullHardFun p m j x = (1 - x / (m : ℝ)) / fullHardK p := by
  simp [fullHardFun_def, hx]

/-- Evaluation of `fullHardFun p m j` on `[0, ∞)`. -/
theorem fullHardFun_of_nonneg {p m j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    fullHardFun p m j x =
      (1 - (x - (Int.floor (x / (m : ℝ)) : ℝ) * (m : ℝ)) / (m : ℝ) +
        smoothStepPhi (x - (Int.floor (x / (m : ℝ)) : ℝ) * (m : ℝ) - ((j : ℝ) - 1))) /
        fullHardK p := by
  simp [fullHardFun_def, hx.not_gt]

/-- Periodicity of `fullHardFun p m j` with period `m` on `[0, ∞)`. -/
theorem fullHardFun_add_period {p m j : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    fullHardFun p m j (x + m) = fullHardFun p m j x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm : 0 ≤ x + m := by linarith
  have hdiv : (x + m) / (m : ℝ) = x / (m : ℝ) + 1 := by field_simp [hm'.ne']
  have hfl : Int.floor ((x + m) / (m : ℝ)) = Int.floor (x / (m : ℝ)) + 1 := by
    rw [hdiv, Int.floor_add_one]
  rw [fullHardFun_of_nonneg hxm, fullHardFun_of_nonneg hx, hfl, Int.cast_add, Int.cast_one]
  have hsub : x + (m : ℝ) - ((Int.floor (x / (m : ℝ)) : ℝ) + 1) * (m : ℝ) =
      x - (Int.floor (x / (m : ℝ)) : ℝ) * (m : ℝ) := by
    ring
  rw [hsub]

/-- Formula for `fullHardFun p m j` on the base period `[0, m]`. -/
theorem fullHardFun_of_mem_Icc {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    fullHardFun p m j x = (1 - x / m + smoothStepPhi (x - ((j : ℝ) - 1))) / fullHardK p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hxm with rfl | hxlt
  · have hper := fullHardFun_add_period hm (p := p) (j := j) (x := 0) le_rfl
    rw [zero_add] at hper
    rw [hper, fullHardFun_of_nonneg le_rfl]
    have hj0 : (0 : ℝ) - ((j : ℝ) - 1) ≤ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have hjm' : 1 ≤ (m : ℝ) - ((j : ℝ) - 1) := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      linarith
    simp only [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero,
      smoothStepPhi_of_nonpos hj0, smoothStepPhi_of_one_le hjm', div_self hm'.ne']
    ring
  · rw [fullHardFun_of_nonneg hx0]
    have hfl : Int.floor (x / (m : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hx0 hm'.le, by simpa using (div_lt_one hm').mpr hxlt⟩
    simp [hfl]

/-- Evaluation of `fullHardFun p m j` at `0` for `0 < m` and `1 ≤ j ≤ m`. -/
@[simp, grind =]
theorem fullHardFun_zero {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    fullHardFun p m j 0 = (fullHardK p)⁻¹ := by
  rw [fullHardFun_of_mem_Icc hm hj1 hjm le_rfl (by positivity)]
  have hj0 : (0 : ℝ) - ((j : ℝ) - 1) ≤ 0 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  rw [zero_div, sub_zero, smoothStepPhi_of_nonpos hj0, add_zero, one_div]

/-- Nonnegativity of `fullHardFun p m j` on all of `ℝ` when `0 < m`. -/
theorem fullHardFun_nonneg {p m j : ℕ} (hm : 0 < m) (x : ℝ) :
    0 ≤ fullHardFun p m j x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : 0 < fullHardK p := fullHardK_pos p
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [fullHardFun_of_neg hx0]
    refine div_nonneg ?_ hK.le
    have : x / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0.le hm'.le
    linarith
  · rw [fullHardFun_of_nonneg hx0]
    set k : ℤ := Int.floor (x / (m : ℝ))
    set t : ℝ := x - (k : ℝ) * (m : ℝ)
    have ht_lt : t < (m : ℝ) := by
      have h1 : x / (m : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : x < ((k : ℝ) + 1) * m := (div_lt_iff₀ hm').mp h1
      dsimp only [t]
      linarith
    have h1tm : 0 ≤ 1 - t / (m : ℝ) := by
      have : t / (m : ℝ) ≤ 1 := (div_le_one hm').mpr ht_lt.le
      linarith
    exact div_nonneg (add_nonneg h1tm (smoothStepPhi_nonneg _)) hK.le

/-- Finite-sum smooth approximation of `fullHardFun p m j` valid on `(-∞, N * m)`. -/
private def fullFiniteSum (p m j N : ℕ) (x : ℝ) : ℝ :=
  (1 - x / (m : ℝ) +
    ∑ k ∈ Finset.range N, smoothStepPhi (x - ((k : ℝ) * (m : ℝ) + ((j : ℝ) - 1)))) /
    fullHardK p

private lemma contDiff_fullFiniteSum (p m j N : ℕ) :
    ContDiff ℝ ∞ (fullFiniteSum p m j N) := by
  unfold fullFiniteSum
  refine ContDiff.div_const (ContDiff.add ?_ ?_) _
  · exact contDiff_const.sub (contDiff_id.div_const _)
  · exact ContDiff.sum fun k _ ↦ contDiff_smoothStepPhi.comp (contDiff_id.sub contDiff_const)

/-- Exact agreement `fullHardFun p m j x = fullFiniteSum p m j N x` for all `x < N * m` when
`0 < m` and `1 ≤ j ≤ m`. -/
private lemma fullHardFun_eq_fullFiniteSum_of_lt {p m j N : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) {x : ℝ} (hx : x < (N : ℝ) * (m : ℝ)) :
    fullHardFun p m j x = fullFiniteSum p m j N x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [fullHardFun_of_neg hx0, fullFiniteSum]
    have hsum0 : ∑ k ∈ Finset.range N,
        smoothStepPhi (x - ((k : ℝ) * (m : ℝ) + ((j : ℝ) - 1))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ smoothStepPhi_of_nonpos ?_
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by positivity
      linarith
    rw [hsum0, add_zero]
  · rw [fullHardFun_of_nonneg hx0, fullFiniteSum]
    let k₀ : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
    have hk₀_nonneg : 0 ≤ Int.floor (x / (m : ℝ)) :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hm'.le)
    have hk₀_eq : (k₀ : ℤ) = Int.floor (x / (m : ℝ)) := Int.toNat_of_nonneg hk₀_nonneg
    have hk₀_real : (k₀ : ℝ) = (Int.floor (x / (m : ℝ)) : ℝ) := by
      rw [← hk₀_eq, Int.cast_natCast]
    have hk₀_lo : (k₀ : ℝ) * m ≤ x := by
      have h1 : (k₀ : ℝ) ≤ x / (m : ℝ) := by
        rw [hk₀_real]
        exact Int.floor_le _
      exact (le_div_iff₀ hm').mp h1
    have hk₀_hi : x < ((k₀ : ℝ) + 1) * m := by
      have h1 : x / (m : ℝ) < (k₀ : ℝ) + 1 := by
        rw [hk₀_real]
        exact Int.lt_floor_add_one _
      exact (div_lt_iff₀ hm').mp h1
    have hk₀_lt_N : k₀ < N := by
      have hlt_real : (k₀ : ℝ) < (N : ℝ) := by
        have hmul : (k₀ : ℝ) * m < (N : ℝ) * m := lt_of_le_of_lt hk₀_lo hx
        exact lt_of_mul_lt_mul_right hmul hm'.le
      exact_mod_cast hlt_real
    let t : ℝ := x - (k₀ : ℝ) * m
    have hterm : ∀ k ∈ Finset.range N,
        smoothStepPhi (x - ((k : ℝ) * (m : ℝ) + ((j : ℝ) - 1))) =
          (if k < k₀ then (1 : ℝ) else 0) +
            (if k = k₀ then smoothStepPhi (t - ((j : ℝ) - 1)) else 0) := by
      intro k _
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · have hne : k ≠ k₀ := hlt.ne
        simp only [hlt, hne, ↓reduceIte, add_zero]
        refine smoothStepPhi_of_one_le ?_
        have hkle : ((k : ℝ) + 1) ≤ k₀ := by exact_mod_cast hlt
        have hkm : ((k : ℝ) + 1) * m ≤ (k₀ : ℝ) * m :=
          mul_le_mul_of_nonneg_right hkle hm'.le
        linarith
      · simp only [lt_irrefl, ↓reduceIte, zero_add]
        dsimp [t]
        congr 1
        ring
      · have hnotlt : ¬ k < k₀ := hgt.not_gt
        have hne : k ≠ k₀ := hgt.ne'
        simp only [hnotlt, hne, ↓reduceIte, add_zero]
        refine smoothStepPhi_of_nonpos ?_
        have hkge : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
        have hkm : ((k₀ : ℝ) + 1) * m ≤ (k : ℝ) * m :=
          mul_le_mul_of_nonneg_right hkge hm'.le
        linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range N, (if k < k₀ then (1 : ℝ) else 0) = (k₀ : ℝ) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (· < k₀) = Finset.range k₀ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
      simp
    have hsum2 : ∑ k ∈ Finset.range N,
        (if k = k₀ then smoothStepPhi (t - ((j : ℝ) - 1)) else 0) =
        smoothStepPhi (t - ((j : ℝ) - 1)) := by
      simp [Finset.mem_range.mpr hk₀_lt_N]
    rw [hsum1, hsum2, ← hk₀_real]
    dsimp only [t]
    congr 1
    field_simp [hm'.ne']
    ring

/-- Global $C^\infty$ smoothness of `fullHardFun p m j` for `0 < m` and `1 ≤ j ≤ m`. -/
theorem contDiff_fullHardFun {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ContDiff ℝ ∞ (fullHardFun p m j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨N, hN⟩ := exists_nat_gt (x₀ / (m : ℝ))
  have hx₀_lt : x₀ < (N : ℝ) * (m : ℝ) := (div_lt_iff₀ hm').mp hN
  have hev : fullHardFun p m j =ᶠ[𝓝 x₀] fullFiniteSum p m j N := by
    filter_upwards [Iio_mem_nhds hx₀_lt] with x hx
    exact fullHardFun_eq_fullFiniteSum_of_lt hm hj1 hjm hx
  exact ((contDiff_fullFiniteSum p m j N).contDiffAt).congr_of_eventuallyEq hev

/-- Exact derivative formula of every order `r ≥ 1` for `fullHardFun p m j` on all of `ℝ`. -/
theorem iteratedDeriv_fullHardFun {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hr1 : 1 ≤ r) (x : ℝ) :
    iteratedDeriv r (fullHardFun p m j) x =
      (if r = 1 then -((m : ℝ)⁻¹ / fullHardK p) else 0) +
        if 0 ≤ x then
          let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
          iteratedDeriv r smoothStepPhi (x - (k : ℝ) * m - ((j : ℝ) - 1)) / fullHardK p
        else 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  obtain ⟨N, hN⟩ := exists_nat_gt (x / (m : ℝ))
  have hx_lt : x < (N : ℝ) * (m : ℝ) := (div_lt_iff₀ hm').mp hN
  have hev : fullHardFun p m j =ᶠ[𝓝 x] fullFiniteSum p m j N := by
    filter_upwards [Iio_mem_nhds hx_lt] with u hu
    exact fullHardFun_eq_fullFiniteSum_of_lt hm hj1 hjm hu
  rw [hev.iteratedDeriv_eq r]
  let c : ℕ → ℝ := fun k ↦ (k : ℝ) * (m : ℝ) + ((j : ℝ) - 1)
  have hlin_cd : ContDiff ℝ r (fun u : ℝ ↦ 1 - u / (m : ℝ)) :=
    contDiff_const.sub (contDiff_id.div_const _)
  have hstep_cd : ∀ k : ℕ, ContDiff ℝ r (fun u : ℝ ↦ smoothStepPhi (u - c k)) := fun k ↦
    (contDiff_smoothStepPhi.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.sub contDiff_const)
  have hsum_cd : ContDiff ℝ r (∑ k ∈ Finset.range N, fun u : ℝ ↦ smoothStepPhi (u - c k)) := by
    have heq : (∑ k ∈ Finset.range N, fun u : ℝ ↦ smoothStepPhi (u - c k)) =
        fun u ↦ ∑ k ∈ Finset.range N, smoothStepPhi (u - c k) := by
      ext u; simp
    rw [heq]
    exact ContDiff.sum fun k _ ↦ hstep_cd k
  have hfun : fullFiniteSum p m j N =
      fun u ↦ (fullHardK p)⁻¹ * ((1 - u / (m : ℝ)) +
        (∑ k ∈ Finset.range N, fun w : ℝ ↦ smoothStepPhi (w - c k)) u) := by
    ext u
    simp only [fullFiniteSum, Finset.sum_apply, c]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  change (fullHardK p)⁻¹ *
      iteratedDeriv r ((fun u ↦ 1 - u / (m : ℝ)) +
        (∑ k ∈ Finset.range N, fun w : ℝ ↦ smoothStepPhi (w - c k))) x = _
  rw [iteratedDeriv_add hlin_cd.contDiffAt hsum_cd.contDiffAt]
  rw [iteratedDeriv_sum (fun k _ ↦ (hstep_cd k).contDiffAt)]
  have hstep_id : ∀ k : ℕ,
      iteratedDeriv r (fun w : ℝ ↦ smoothStepPhi (w - c k)) x =
        iteratedDeriv r smoothStepPhi (x - c k) := fun k ↦
    congrFun (iteratedDeriv_comp_sub_const r smoothStepPhi (c k)) x
  have hlin_id : iteratedDeriv r (fun u : ℝ ↦ 1 - u / (m : ℝ)) x =
      if r = 1 then -(m : ℝ)⁻¹ else 0 := by
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [iteratedDeriv_one, ↓reduceIte]
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - u / (m : ℝ)) (-(m : ℝ)⁻¹) x := by
        simpa [one_div] using ((hasDerivAt_id x).div_const (m : ℝ)).const_sub 1
      exact hd.deriv
    · have hrne : r ≠ 1 := hr2.ne'
      simp only [hrne, ↓reduceIte]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [iteratedDeriv_succ']
      have hderiv1 : deriv (fun u : ℝ ↦ 1 - u / (m : ℝ)) = fun _ ↦ -(m : ℝ)⁻¹ := by
        ext u
        simp [one_div]
      rw [hderiv1, iteratedDeriv_const]
      simp
  rw [hlin_id]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hxnon : ¬ 0 ≤ x := hx0.not_ge
    simp only [hxnon, ↓reduceIte, add_zero]
    have hsum0 : ∑ k ∈ Finset.range N,
        iteratedDeriv r (fun w : ℝ ↦ smoothStepPhi (w - c k)) x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hstep_id k]
      refine iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hr1 ?_
      simp only [mem_Ioo, not_and_or, not_lt]
      left
      dsimp [c]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by positivity
      linarith
    rw [hsum0, add_zero]
    split_ifs <;> ring
  · simp only [hx0, ↓reduceIte]
    let k₀ : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
    have hk₀_nonneg : 0 ≤ Int.floor (x / (m : ℝ)) :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hm'.le)
    have hk₀_eq : (k₀ : ℤ) = Int.floor (x / (m : ℝ)) := Int.toNat_of_nonneg hk₀_nonneg
    have hk₀_real : (k₀ : ℝ) = (Int.floor (x / (m : ℝ)) : ℝ) := by
      rw [← hk₀_eq, Int.cast_natCast]
    have hk₀_lo : (k₀ : ℝ) * m ≤ x := by
      have h1 : (k₀ : ℝ) ≤ x / (m : ℝ) := by rw [hk₀_real]; exact Int.floor_le _
      exact (le_div_iff₀ hm').mp h1
    have hk₀_hi : x < ((k₀ : ℝ) + 1) * m := by
      have h1 : x / (m : ℝ) < (k₀ : ℝ) + 1 := by rw [hk₀_real]; exact Int.lt_floor_add_one _
      exact (div_lt_iff₀ hm').mp h1
    have hk₀_lt_N : k₀ < N := by
      have hmul : (k₀ : ℝ) * m < (N : ℝ) * m := lt_of_le_of_lt hk₀_lo hx_lt
      exact_mod_cast lt_of_mul_lt_mul_right hmul hm'.le
    have hsum_single : ∑ k ∈ Finset.range N,
        iteratedDeriv r (fun w : ℝ ↦ smoothStepPhi (w - c k)) x =
        iteratedDeriv r smoothStepPhi (x - (k₀ : ℝ) * m - ((j : ℝ) - 1)) := by
      rw [Finset.sum_eq_single k₀]
      · rw [hstep_id k₀]
        dsimp [c]
        congr 1
        ring
      · intro k _ hne
        rw [hstep_id k]
        refine iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hr1 ?_
        simp only [mem_Ioo, not_and_or, not_lt]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right
          have hkle : ((k : ℝ) + 1) ≤ k₀ := by exact_mod_cast hlt
          have hkm : ((k : ℝ) + 1) * m ≤ (k₀ : ℝ) * m :=
            mul_le_mul_of_nonneg_right hkle hm'.le
          dsimp [c]
          linarith
        · left
          have hkge : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          have hkm : ((k₀ : ℝ) + 1) * m ≤ (k : ℝ) * m :=
            mul_le_mul_of_nonneg_right hkge hm'.le
          dsimp [c]
          linarith
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk₀_lt_N) hnot
    rw [hsum_single]
    dsimp only [k₀]
    split_ifs <;> ring

/-- Outside `randHardHidden m j`, `iteratedDeriv r (fullHardFun p m j) x` equals
`-(m⁻¹ / fullHardK p)` for `r = 1` and `0` for `r ≥ 2`. -/
theorem iteratedDeriv_fullHardFun_of_not_mem_hidden {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hr1 : 1 ≤ r) {x : ℝ} (hx : x ∉ randHardHidden m j) :
    iteratedDeriv r (fullHardFun p m j) x =
      if r = 1 then -((m : ℝ)⁻¹ / fullHardK p) else 0 := by
  rw [iteratedDeriv_fullHardFun hm hj1 hjm hr1 x]
  have hzero : (if 0 ≤ x then
      let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
      iteratedDeriv r smoothStepPhi (x - (k : ℝ) * m - ((j : ℝ) - 1)) / fullHardK p
    else 0) = 0 := by
    split_ifs
    · set k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
      have hnot : x - (k : ℝ) * m - ((j : ℝ) - 1) ∉ Ioo (0 : ℝ) 1 := by
        intro hmem
        apply hx
        rw [mem_randHardHidden_iff]
        exact ⟨k, by linarith [hmem.1], by linarith [hmem.2]⟩
      change iteratedDeriv r smoothStepPhi (x - (k : ℝ) * m - ((j : ℝ) - 1)) / fullHardK p = 0
      rw [iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hr1 hnot, zero_div]
    · rfl
  rw [hzero, add_zero]

private lemma abs_iteratedDeriv_fullHardFun_sub_shift_le {p m j r : ℕ} (hm : 0 < m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x : ℝ) :
    |iteratedDeriv r (fullHardFun p m j) x -
        (if r = 1 then -((m : ℝ)⁻¹ / fullHardK p) else 0)| ≤ 1 / 2 := by
  rw [iteratedDeriv_fullHardFun hm hj1 hjm hr1 x, add_sub_cancel_left]
  split_ifs
  · have hK : 0 < fullHardK p := fullHardK_pos p
    rw [abs_div, abs_of_pos hK]
    have h2 := two_mul_abs_iteratedDeriv_smoothStepPhi_le hr1 hrp
      (x - (Int.toNat (Int.floor (x / (m : ℝ))) : ℝ) * m - ((j : ℝ) - 1))
    rw [div_le_iff₀ hK]
    linarith
  · simp

private lemma abs_iteratedDeriv_succ_fullHardFun_le_one {p m j r : ℕ} (hm : 0 < m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x : ℝ) :
    |iteratedDeriv (r + 1) (fullHardFun p m j) x| ≤ 1 := by
  rw [iteratedDeriv_fullHardFun hm hj1 hjm (by omega) x]
  have hne : r + 1 ≠ 1 := by omega
  simp only [hne, ↓reduceIte, zero_add]
  split_ifs
  · have hK : 0 < fullHardK p := fullHardK_pos p
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact abs_iteratedDeriv_succ_smoothStepPhi_le hrp _
  · simp

private lemma abs_iteratedDeriv_fullHardFun_sub_le {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x y : ℝ) :
    |iteratedDeriv r (fullHardFun p m j) x - iteratedDeriv r (fullHardFun p m j) y| ≤ |x - y| := by
  have hcd : ContDiff ℝ (r + 1 : ℕ) (fullHardFun p m j) :=
    (contDiff_fullHardFun hm hj1 hjm).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff : Differentiable ℝ (iteratedDeriv r (fullHardFun p m j)) :=
    hcd.differentiable_iteratedDeriv r (by norm_cast; omega)
  have hlip : LipschitzWith 1 (iteratedDeriv r (fullHardFun p m j)) := by
    apply lipschitzWith_of_nnNorm_deriv_le hdiff
    intro t
    rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact abs_iteratedDeriv_succ_fullHardFun_le_one hm hj1 hjm hr1 hrp t
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

/-- At-most-ternary full-jet indistinguishability: for every `x : ℝ`, as `j` varies over
`Finset.Icc 1 m`, the full jet `oracle0ToP p (fullHardFun p m j) x` takes at most `3` distinct
values. -/
theorem oracle0ToP_fullHardFun_image_card_le_three [DecidableEq ℝ] {p m : ℕ} (hm : 0 < m)
    (x : ℝ) :
    ((Finset.Icc 1 m).image (fun j ↦ oracle0ToP p (fullHardFun p m j) x)).card ≤ 3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases lt_or_ge x 0 with hx0 | hx0
  · let v₀ : Fin (p + 1) → ℝ := fun i ↦
      if i.1 = 0 then (1 - x / (m : ℝ)) / fullHardK p
      else if i.1 = 1 then -((m : ℝ)⁻¹ / fullHardK p)
      else 0
    have hsub : (Finset.Icc 1 m).image (fun j ↦ oracle0ToP p (fullHardFun p m j) x) ⊆ {v₀} := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      rw [Finset.mem_singleton]
      ext i
      simp only [oracle0ToP_apply, v₀]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · simp [hi0, fullHardFun_of_neg hx0]
      · have hnot : x ∉ randHardHidden m j := by
          rw [mem_randHardHidden_iff]
          rintro ⟨k, hk1, _⟩
          have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          have hk0 : (0 : ℝ) ≤ (k : ℝ) * m := by positivity
          linarith
        simp only [hipos.ne', ↓reduceIte,
          iteratedDeriv_fullHardFun_of_not_mem_hidden hm hj1 hjm hipos hnot]
    exact (Finset.card_le_card hsub).trans (by simp)
  · let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
    have hk_nonneg : 0 ≤ Int.floor (x / (m : ℝ)) :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hm'.le)
    have hk_eq : (k : ℤ) = Int.floor (x / (m : ℝ)) := Int.toNat_of_nonneg hk_nonneg
    have hk_real : (k : ℝ) = (Int.floor (x / (m : ℝ)) : ℝ) := by
      rw [← hk_eq, Int.cast_natCast]
    let t : ℝ := x - (k : ℝ) * m
    have ht0 : 0 ≤ t := by
      have h1 : (k : ℝ) ≤ x / (m : ℝ) := by rw [hk_real]; exact Int.floor_le _
      have h2 : (k : ℝ) * m ≤ x := (le_div_iff₀ hm').mp h1
      dsimp [t]; linarith
    have ht_lt : t < m := by
      have h1 : x / (m : ℝ) < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one _
      have h2 : x < ((k : ℝ) + 1) * m := (div_lt_iff₀ hm').mp h1
      dsimp [t]; linarith
    let ℓ : ℕ := Nat.floor t + 1
    let vLt : Fin (p + 1) → ℝ := fun i ↦
      if i.1 = 0 then (2 - t / (m : ℝ)) / fullHardK p
      else if i.1 = 1 then -((m : ℝ)⁻¹ / fullHardK p)
      else 0
    let vEq : Fin (p + 1) → ℝ := oracle0ToP p (fullHardFun p m ℓ) x
    let vGt : Fin (p + 1) → ℝ := fun i ↦
      if i.1 = 0 then (1 - t / (m : ℝ)) / fullHardK p
      else if i.1 = 1 then -((m : ℝ)⁻¹ / fullHardK p)
      else 0
    have hsub : (Finset.Icc 1 m).image (fun j ↦ oracle0ToP p (fullHardFun p m j) x) ⊆
        {vLt, vEq, vGt} := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases lt_trichotomy j ℓ with hlt | rfl | hgt
      · left
        have hj_le_fl : j ≤ Nat.floor t := by omega
        have hj_le_t : (j : ℝ) ≤ t :=
          (by exact_mod_cast hj_le_fl : (j : ℝ) ≤ (Nat.floor t : ℝ)).trans (Nat.floor_le ht0)
        have harg_ge : 1 ≤ t - ((j : ℝ) - 1) := by linarith
        ext i
        simp only [oracle0ToP_apply, vLt]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · simp only [hi0, ↓reduceIte, iteratedDeriv_zero, fullHardFun_of_nonneg hx0, ← hk_real]
          change (1 - t / (m : ℝ) + smoothStepPhi (t - ((j : ℝ) - 1))) / fullHardK p = _
          rw [smoothStepPhi_of_one_le harg_ge]
          ring
        · simp only [hipos.ne', ↓reduceIte]
          rw [iteratedDeriv_fullHardFun hm hj1 hjm hipos x]
          simp only [hx0, ↓reduceIte]
          have hnot : t - ((j : ℝ) - 1) ∉ Ioo (0 : ℝ) 1 := by
            simp only [mem_Ioo, not_and_or, not_lt]; right; exact harg_ge
          change _ + iteratedDeriv i.1 smoothStepPhi (t - ((j : ℝ) - 1)) / fullHardK p = _
          rw [iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hipos hnot, zero_div, add_zero]
      · right; left; rfl
      · right; right
        have hfl_lt : Nat.floor t + 1 < j := hgt
        have hfl_le : (Nat.floor t : ℝ) + 1 ≤ (j : ℝ) - 1 := by
          have : Nat.floor t + 2 ≤ j := by omega
          have hcast : (Nat.floor t : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        have ht_lt_succ : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
        have harg_le : t - ((j : ℝ) - 1) ≤ 0 := by linarith
        ext i
        simp only [oracle0ToP_apply, vGt]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · simp only [hi0, ↓reduceIte, iteratedDeriv_zero, fullHardFun_of_nonneg hx0, ← hk_real]
          change (1 - t / (m : ℝ) + smoothStepPhi (t - ((j : ℝ) - 1))) / fullHardK p = _
          rw [smoothStepPhi_of_nonpos harg_le, add_zero]
        · simp only [hipos.ne', ↓reduceIte]
          rw [iteratedDeriv_fullHardFun hm hj1 hjm hipos x]
          simp only [hx0, ↓reduceIte]
          have hnot : t - ((j : ℝ) - 1) ∉ Ioo (0 : ℝ) 1 := by
            simp only [mem_Ioo, not_and_or, not_lt]; left; exact harg_le
          change _ + iteratedDeriv i.1 smoothStepPhi (t - ((j : ℝ) - 1)) / fullHardK p = _
          rw [iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hipos hnot, zero_div, add_zero]
    have hcard3 : ({vLt, vEq, vGt} : Finset (Fin (p + 1) → ℝ)).card ≤ 3 := by
      calc ({vLt, vEq, vGt} : Finset (Fin (p + 1) → ℝ)).card
          ≤ ({vEq, vGt} : Finset (Fin (p + 1) → ℝ)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({vGt} : Finset (Fin (p + 1) → ℝ)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact (Finset.card_le_card hsub).trans hcard3

/-- Structural properties of the smooth periodic full-information hard family
`{fullHardFun p m j}_{1 ≤ j ≤ m}` for `p : ℕ`, `ℐ ⊆ {1, ..., p}`, `β r ∈ (0, 1]` on `ℐ`,
`0 < ε ≤ (4 * fullHardK p)⁻¹`, and `m = fullHardM p ε`:
1. Size bounds `2 ≤ m`, `(4 * K * ε)⁻¹ ≤ m`, and `2 * K * ε ≤ m⁻¹`.
2. Regularity and initial gap: `ContDiff ℝ ∞ (fullHardFun p m j)`, membership in
   `MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1`, initial gap `≤ K⁻¹`, and initial slope
   `deriv (fullHardFun p m j) 0 = -(m⁻¹ / K) ≤ -2 * ε`.
3. Indistinguishability: for every query `x : ℝ`, `oracle0ToP p (fullHardFun p m j) x` takes at
   most `3` distinct values across `j ∈ Finset.Icc 1 m`.
4. Localization and disjointness: `randHardHidden m i` are pairwise disjoint for `1 ≤ i ≠ j ≤ m`,
   every `ε`-stationary point of `fullHardFun p m j` lies in `randHardHidden m j`, and no point is
   simultaneously `ε`-stationary for two distinct indices in `Finset.Icc 1 m`. -/
theorem fullHardFamily_properties [DecidableEq ℝ] {p : ℕ} {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (4 * fullHardK p)⁻¹) :
    let m := fullHardM p ε
    let K := fullHardK p
    2 ≤ m ∧ (4 * K * ε)⁻¹ ≤ (m : ℝ) ∧ 2 * K * ε ≤ (m : ℝ)⁻¹ ∧
      (∀ j, 1 ≤ j → j ≤ m →
        ContDiff ℝ ∞ (fullHardFun p m j) ∧
        MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1 (fullHardFun p m j) ∧
        fullHardFun p m j 0 - sInf (Set.range (fullHardFun p m j)) ≤ K⁻¹ ∧
        deriv (fullHardFun p m j) 0 = -((m : ℝ)⁻¹ / K) ∧
        deriv (fullHardFun p m j) 0 ≤ -2 * ε) ∧
      (∀ x : ℝ,
        ((Finset.Icc 1 m).image (fun j ↦ oracle0ToP p (fullHardFun p m j) x)).card ≤ 3) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j →
        Disjoint (randHardHidden m i) (randHardHidden m j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, IsEpsStationary ε (fullHardFun p m j) x →
        x ∈ randHardHidden m j) ∧
      (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, ∀ x : ℝ,
        IsEpsStationary ε (fullHardFun p m i) x →
        IsEpsStationary ε (fullHardFun p m j) x → i = j) := by
  intro m K
  obtain ⟨hm2, hm_low, hdelta_lo⟩ := fullHardM_bounds hε0 hε
  have hm0 : 0 < m := lt_of_lt_of_le (by omega) hm2
  have hK : 0 < K := fullHardK_pos p
  have hK1 : 1 ≤ K := one_le_fullHardK p
  have hderiv_lb : 2 * ε ≤ (m : ℝ)⁻¹ / K := by
    calc 2 * ε = (2 * K * ε) / K := by field_simp [hK.ne']
      _ ≤ (m : ℝ)⁻¹ / K := div_le_div_of_nonneg_right hdelta_lo hK.le
  have hloc : ∀ j, 1 ≤ j → j ≤ m → ∀ x, IsEpsStationary ε (fullHardFun p m j) x →
      x ∈ randHardHidden m j := by
    intro j hj1 hjm x hstat
    by_contra hnot
    have hval := iteratedDeriv_fullHardFun_of_not_mem_hidden (p := p) hm0 hj1 hjm
      (r := 1) le_rfl hnot
    simp only [iteratedDeriv_one, ↓reduceIte] at hval
    rw [isEpsStationary_iff, hval, abs_neg,
      abs_of_pos (div_pos (inv_pos.mpr (Nat.cast_pos.mpr hm0)) hK)] at hstat
    linarith
  refine ⟨hm2, hm_low, hdelta_lo, ?_, ?_, ?_, hloc, ?_⟩
  · intro j hj1 hjm
    have hcd_inf : ContDiff ℝ ∞ (fullHardFun p m j) := contDiff_fullHardFun hm0 hj1 hjm
    have hbdd : BddBelow (Set.range (fullHardFun p m j)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact fullHardFun_nonneg hm0 x⟩
    have hsInf_nonneg : 0 ≤ sInf (Set.range (fullHardFun p m j)) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact fullHardFun_nonneg hm0 x)
    have hgap_K : fullHardFun p m j 0 - sInf (Set.range (fullHardFun p m j)) ≤ K⁻¹ := by
      rw [fullHardFun_zero hm0 hj1 hjm]
      linarith
    have hgap_1 : fullHardFun p m j 0 - sInf (Set.range (fullHardFun p m j)) ≤ 1 :=
      hgap_K.trans (inv_le_one_of_one_le₀ hK1)
    have hmem : MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1 (fullHardFun p m j) := by
      refine ⟨hcd_inf.of_le (WithTop.coe_le_coe.mpr le_top), ?_, hbdd, hgap_1⟩
      intro r hr x y
      obtain ⟨hr1, hrp⟩ := hℐ r hr
      obtain ⟨hβ0, hβ1⟩ := hβ r hr
      have hosc : |iteratedDeriv r (fullHardFun p m j) x -
          iteratedDeriv r (fullHardFun p m j) y| ≤ 1 := by
        let s : ℝ := if r = 1 then -((m : ℝ)⁻¹ / K) else 0
        have hx := abs_iteratedDeriv_fullHardFun_sub_shift_le hm0 hj1 hjm hr1 hrp x
        have hy := abs_iteratedDeriv_fullHardFun_sub_shift_le hm0 hj1 hjm hr1 hrp y
        have htri : |iteratedDeriv r (fullHardFun p m j) x -
            iteratedDeriv r (fullHardFun p m j) y| ≤
            |iteratedDeriv r (fullHardFun p m j) x - s| +
              |iteratedDeriv r (fullHardFun p m j) y - s| := by
          calc |iteratedDeriv r (fullHardFun p m j) x - iteratedDeriv r (fullHardFun p m j) y|
              ≤ |iteratedDeriv r (fullHardFun p m j) x - s| +
                  |s - iteratedDeriv r (fullHardFun p m j) y| := abs_sub_le _ _ _
            _ = |iteratedDeriv r (fullHardFun p m j) x - s| +
                  |iteratedDeriv r (fullHardFun p m j) y - s| := by rw [abs_sub_comm s]
        dsimp only [s] at htri
        linarith
      have hlip : |iteratedDeriv r (fullHardFun p m j) x -
          iteratedDeriv r (fullHardFun p m j) y| ≤ |x - y| :=
        abs_iteratedDeriv_fullHardFun_sub_le hm0 hj1 hjm hr1 hrp x y
      rw [one_mul]
      by_cases hxy : |x - y| ≤ 1
      · have hrpow : |x - y| ≤ |x - y| ^ β r := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hβ0.le hβ1
        exact hlip.trans hrpow
      · have hge : 1 ≤ |x - y| := le_of_not_ge hxy
        exact hosc.trans (Real.one_le_rpow hge hβ0.le)
    have h0_not : (0 : ℝ) ∉ randHardHidden m j := by
      rw [mem_randHardHidden_iff]
      rintro ⟨k, hk1, _⟩
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * m := by positivity
      linarith
    have hd0 : deriv (fullHardFun p m j) 0 = -((m : ℝ)⁻¹ / K) := by
      have := iteratedDeriv_fullHardFun_of_not_mem_hidden (p := p) hm0 hj1 hjm le_rfl h0_not
      simpa only [iteratedDeriv_one, ↓reduceIte] using this
    refine ⟨hcd_inf, hmem, hgap_K, hd0, by linarith⟩
  · exact oracle0ToP_fullHardFun_image_card_le_three hm0
  · intro i j hi1 him hj1 hjm hij
    exact randHardHidden_disjoint hi1 him hj1 hjm hij
  · intro i hi j hj x hsi hsj
    by_contra hij
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact (Set.disjoint_left.mp (randHardHidden_disjoint hi1 him hj1 hjm hij))
      (hloc i hi1 him x hsi) (hloc j hj1 hjm x hsj)

end HardFamily

/-! ### Part 2: Ternary Decision-Tree Leaf Bound and Logarithmic Complexity Lower Bound -/

section LowerBound

/-- Ternary decision-tree output-leaf bound: if every query `q : ℝ` produces at most `3` distinct
responses across `{o j | j ∈ J}`, then a deterministic query algorithm `B` running with budget
`N` from history `hist` produces at most `3 ^ N` distinct halting outputs across `j ∈ J`. -/
theorem execAux_image_card_le_three_pow {Y : Type*} [DecidableEq Y] [DecidableEq ℝ]
    (B : QueryAlgorithm Y) (o : ℕ → ℝ → Y) :
    ∀ (N : ℕ) (hist : List Y) (J : Finset ℕ),
      (∀ q : ℝ, (J.image (fun j ↦ o j q)).card ≤ 3) →
      ((J.filter fun j ↦ (execAux B (o j) N hist).isSome).image
        (fun j ↦ execAux B (o j) N hist)).card ≤ 3 ^ N
  | 0, hist, J, _ => by
    cases hstep : B.step hist with
    | inl q => simp [hstep]
    | inr x =>
      have hsub : ((J.filter fun j ↦ (execAux B (o j) 0 hist).isSome).image
          (fun j ↦ execAux B (o j) 0 hist)) ⊆ {some x} := by
        intro z hz
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        simp [hstep]
      exact (Finset.card_le_card hsub).trans (by simp)
  | N + 1, hist, J, hbranch => by
    cases hstep : B.step hist with
    | inr x =>
      have hsub : ((J.filter fun j ↦ (execAux B (o j) (N + 1) hist).isSome).image
          (fun j ↦ execAux B (o j) (N + 1) hist)) ⊆ {some x} := by
        intro z hz
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        simp [hstep]
      exact (Finset.card_le_card hsub).trans (Nat.one_le_pow (N + 1) 3 (by omega))
    | inl q =>
      let R : Finset Y := J.image (fun j ↦ o j q)
      let child : Y → Finset (Option ℝ) := fun y ↦
        (((J.filter fun j ↦ o j q = y).filter
          fun j ↦ (execAux B (o j) N (hist ++ [y])).isSome).image
            (fun j ↦ execAux B (o j) N (hist ++ [y])))
      have hsub : ((J.filter fun j ↦ (execAux B (o j) (N + 1) hist).isSome).image
          (fun j ↦ execAux B (o j) (N + 1) hist)) ⊆ R.biUnion child := by
        intro z hz
        obtain ⟨j, hjf, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hjJ, hjsome⟩ := Finset.mem_filter.mp hjf
        rw [execAux_succ_of_step_inl B (o j) N hstep] at hjsome ⊢
        refine Finset.mem_biUnion.mpr ⟨o j q, Finset.mem_image_of_mem _ hjJ, ?_⟩
        refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjJ, rfl⟩, hjsome⟩
      have hchild_le : ∀ y ∈ R, (child y).card ≤ 3 ^ N := by
        intro y _
        refine execAux_image_card_le_three_pow B o N (hist ++ [y])
          (J.filter fun j ↦ o j q = y) fun q' ↦ ?_
        exact (Finset.card_le_card
          (Finset.image_subset_image (Finset.filter_subset _ J))).trans (hbranch q')
      calc ((J.filter fun j ↦ (execAux B (o j) (N + 1) hist).isSome).image
              (fun j ↦ execAux B (o j) (N + 1) hist)).card
          ≤ (R.biUnion child).card := Finset.card_le_card hsub
        _ ≤ R.card * 3 ^ N := Finset.card_biUnion_le_card_mul R child (3 ^ N) hchild_le
        _ ≤ 3 * 3 ^ N := Nat.mul_le_mul_right (3 ^ N) (hbranch q)
        _ = 3 ^ (N + 1) := by ring

/-- Explicit universal constant `c_p = min ((64 * fullHardK p ^ 2)⁻¹) ((2 * Real.log 3)⁻¹) ∈ (0, 1)`
for the full-information randomized query lower bound. -/
def fullLowerConst (p : ℕ) : ℝ :=
  min ((64 * fullHardK p ^ 2)⁻¹) ((2 * Real.log 3)⁻¹)

/-- Definitional unfolding of `fullLowerConst`. -/
theorem fullLowerConst_def (p : ℕ) :
    fullLowerConst p = min ((64 * fullHardK p ^ 2)⁻¹) ((2 * Real.log 3)⁻¹) := by
  unfold fullLowerConst; rfl

/-- The constant `fullLowerConst p` lies strictly inside `(0, 1)`. -/
theorem fullLowerConst_mem_Ioo (p : ℕ) : 0 < fullLowerConst p ∧ fullLowerConst p < 1 := by
  rw [fullLowerConst_def]
  have hK2 : 2 ≤ fullHardK p := two_le_fullHardK p
  have hKpos : 0 < fullHardK p := fullHardK_pos p
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨lt_min (by positivity) (by positivity), ?_⟩
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  refine inv_lt_one_of_one_lt₀ ?_
  nlinarith

private lemma randQueryComplexity_mono_L {Y : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L₁ L₂ : ℕ → ℝ} {Δ ε : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)} (hL : ∀ r ∈ ℐ, L₁ r ≤ L₂ r) :
    randQueryComplexity p ℐ β L₁ Δ ε 𝒪 ≤ randQueryComplexity p ℐ β L₂ Δ ε 𝒪 := by
  rw [randQueryComplexity_def, randQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact sInf_le ⟨N, A, rfl,
    fun f hf u ↦ hA.1 f (hf.mono_L hL) u,
    fun f hf ↦ hA.2 f (hf.mono_L hL)⟩

private lemma full_jet_unit_lower_bound {p : ℕ} {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ fullLowerConst p) :
    ENNReal.ofReal (fullLowerConst p * Real.log (ε⁻¹)) ≤
      (randQueryComplexity p ℐ β (fun _ ↦ 1) 1 ε (oracle0ToP p) : ENNReal) := by
  classical
  let K : ℝ := fullHardK p
  have hK2 : 2 ≤ K := two_le_fullHardK p
  have hKpos : 0 < K := fullHardK_pos p
  have hc_le1 : fullLowerConst p ≤ (64 * K ^ 2)⁻¹ := by
    rw [fullLowerConst_def]; exact min_le_left _ _
  have hc_le2 : fullLowerConst p ≤ (2 * Real.log 3)⁻¹ := by
    rw [fullLowerConst_def]; exact min_le_right _ _
  have hε_64 : ε ≤ (64 * K ^ 2)⁻¹ := hε.trans hc_le1
  have hε_4K : ε ≤ (4 * K)⁻¹ := by
    refine hε_64.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr ?_)
    nlinarith
  obtain ⟨hm2, hm_low, _, hreg, hindist, _, _, huniq⟩ :=
    fullHardFamily_properties hℐ hβ hε0 hε_4K
  let m : ℕ := fullHardM p ε
  have hmem : ∀ j ∈ Finset.Icc 1 m,
      MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1 (fullHardFun p m j) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact (hreg j hj1 hjm).2.1
  refine ofReal_le_randQueryComplexity_of_forall fun N A hA ↦ ?_
  let o : ℕ → ℝ → (Fin (p + 1) → ℝ) := fun j ↦ oracle0ToP p (fullHardFun p m j)
  have hseed : ∀ u : A.Seed,
      ({j ∈ Finset.Icc 1 m | ∃ x,
        execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x}.card : ℝ) ≤ (3 : ℝ) ^ N := by
    intro u
    let Su : Finset ℕ := {j ∈ Finset.Icc 1 m | ∃ x,
      execAux (A.run u) (o j) N [] = some x ∧ IsEpsStationary ε (fullHardFun p m j) x}
    let Lu : Finset (Option ℝ) :=
      ((Finset.Icc 1 m).filter fun j ↦ (execAux (A.run u) (o j) N []).isSome).image
        (fun j ↦ execAux (A.run u) (o j) N [])
    have hcard_le : Su.card ≤ Lu.card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ execAux (A.run u) (o j) N []) ?_ ?_
      · intro j hj
        have hjS : j ∈ Su := Finset.mem_coe.mp hj
        obtain ⟨hjIcc, x, hx, _⟩ := Finset.mem_filter.mp hjS
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨hjIcc, by rw [hx]; rfl⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁S : j₁ ∈ Su := Finset.mem_coe.mp hj₁
        have hj₂S : j₂ ∈ Su := Finset.mem_coe.mp hj₂
        obtain ⟨hj₁Icc, x₁, hx₁, hst₁⟩ := Finset.mem_filter.mp hj₁S
        obtain ⟨hj₂Icc, x₂, hx₂, hst₂⟩ := Finset.mem_filter.mp hj₂S
        dsimp only at heq
        rw [hx₁, hx₂, Option.some.injEq] at heq
        subst heq
        exact huniq j₁ hj₁Icc j₂ hj₂Icc x₁ hst₁ hst₂
    have hleaf : Lu.card ≤ 3 ^ N :=
      execAux_image_card_le_three_pow (A.run u) o N [] (Finset.Icc 1 m)
        (fun q ↦ by convert hindist q)
    exact_mod_cast hcard_le.trans hleaf
  have hprob_j : ∀ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ≤
      A.prob.real {u : A.Seed | ∃ x,
        execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x} :=
    fun j hj ↦ (hA.2 (fullHardFun p m j) (hmem j hj)).2
  have hmeas_j : ∀ j ∈ Finset.Icc 1 m, MeasurableSet
      {u : A.Seed | ∃ x,
        execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x} :=
    fun j hj ↦ (hA.2 (fullHardFun p m j) (hmem j hj)).1
  let ind : ℕ → A.Seed → ℝ := fun j u ↦
    ({u : A.Seed | ∃ x,
      execAux (A.run u) (o j) N [] = some x ∧
        IsEpsStationary ε (fullHardFun p m j) x}).indicator (fun _ ↦ (1 : ℝ)) u
  have hind_int : ∀ j ∈ Finset.Icc 1 m, Integrable (ind j) A.prob := fun j hj ↦
    (integrable_const (1 : ℝ)).indicator (hmeas_j j hj)
  have hsum_int_eq :
      ∑ j ∈ Finset.Icc 1 m, A.prob.real {u : A.Seed | ∃ x,
        execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x} =
      ∫ u, (∑ j ∈ Finset.Icc 1 m, ind j u) ∂A.prob := by
    rw [integral_finsetSum _ hind_int]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_indicator (hmeas_j j hj), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  have hpt_le : ∀ u, (∑ j ∈ Finset.Icc 1 m, ind j u) ≤ (3 : ℝ) ^ N := fun u ↦ by
    have heq_sum : ∑ j ∈ Finset.Icc 1 m, ind j u =
        ({j ∈ Finset.Icc 1 m | ∃ x,
          execAux (A.run u) (o j) N [] = some x ∧
            IsEpsStationary ε (fullHardFun p m j) x}.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ind]
      rw [Set.indicator_apply]
      by_cases h1 : ∃ x, execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x
      · simp only [Set.mem_ofPred_eq, h1, ↓reduceIte, Nat.cast_one]
      · simp only [Set.mem_ofPred_eq, h1, ↓reduceIte, Nat.cast_zero]
    rw [heq_sum]
    exact hseed u
  have hint_le : ∫ u, (∑ j ∈ Finset.Icc 1 m, ind j u) ∂A.prob ≤ (3 : ℝ) ^ N := by
    calc ∫ u, (∑ j ∈ Finset.Icc 1 m, ind j u) ∂A.prob
        ≤ ∫ _ : A.Seed, (3 : ℝ) ^ N ∂A.prob :=
          integral_mono (integrable_finsetSum _ hind_int) (integrable_const _) hpt_le
      _ = (3 : ℝ) ^ N := by simp
  have hsum_lo : (m : ℝ) / 2 ≤
      ∑ j ∈ Finset.Icc 1 m, A.prob.real {u : A.Seed | ∃ x,
        execAux (A.run u) (o j) N [] = some x ∧
          IsEpsStationary ε (fullHardFun p m j) x} := by
    calc (m : ℝ) / 2 = ∑ _j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum hprob_j
  have hm2_le_pow : (m : ℝ) / 2 ≤ (3 : ℝ) ^ N := by linarith
  have h8K_le_pow : ε⁻¹ / (8 * K) ≤ (3 : ℝ) ^ N := by
    have h1 : ε⁻¹ / (8 * K) = (4 * K * ε)⁻¹ / 2 := by
      field_simp [hKpos.ne', hε0.ne']; ring
    rw [h1]
    exact (div_le_div_of_nonneg_right hm_low (by norm_num)).trans hm2_le_pow
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_step1 : Real.log (ε⁻¹) - Real.log (8 * K) ≤ (N : ℝ) * Real.log 3 := by
    have hpos_lhs : 0 < ε⁻¹ / (8 * K) := by positivity
    have hlog := Real.log_le_log hpos_lhs h8K_le_pow
    rwa [Real.log_div (inv_ne_zero hε0.ne') (by positivity), Real.log_pow] at hlog
  have h8K_sq_le : (8 * K) ^ 2 ≤ ε⁻¹ := by
    have hsq : (8 * K) ^ 2 = 64 * K ^ 2 := by ring
    rw [hsq]
    exact (le_inv_comm₀ (by positivity) hε0).mpr hε_64
  have h2log_le : 2 * Real.log (8 * K) ≤ Real.log (ε⁻¹) := by
    have hlog := Real.log_le_log (by positivity) h8K_sq_le
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hhalf_log_le : Real.log (ε⁻¹) / 2 ≤ (N : ℝ) * Real.log 3 := by linarith
  have hdiv_log3 : (2 * Real.log 3)⁻¹ * Real.log (ε⁻¹) ≤ (N : ℝ) := by
    rw [show (2 * Real.log 3)⁻¹ * Real.log (ε⁻¹) = (Real.log (ε⁻¹) / 2) / Real.log 3 by
      field_simp [hlog3_pos.ne']]
    exact (div_le_iff₀ hlog3_pos).mpr hhalf_log_le
  have h1_le_inv : 1 ≤ ε⁻¹ := by
    have hgt1 : 1 ≤ (8 * K) ^ 2 := by nlinarith
    exact hgt1.trans h8K_sq_le
  have hlog_nonneg : 0 ≤ Real.log (ε⁻¹) := Real.log_nonneg h1_le_inv
  exact (mul_le_mul_of_nonneg_right hc_le2 hlog_nonneg).trans hdiv_log3

private lemma toReal_or_eq_top_of_ofReal_le_full {b : ℝ} {k : ℕ∞}
    (h : ENNReal.ofReal b ≤ (k : ENNReal)) :
    b ≤ (k : ENNReal).toReal ∨ k = ⊤ := by
  cases k with
  | top => exact Or.inr rfl
  | coe n =>
    left
    rw [ofReal_le_coe_enat_iff] at h
    have hn : b ≤ (n : ℝ) := h n rfl
    have hcast : (((n : ℕ∞) : ENNReal)).toReal = (n : ℝ) := by simp
    rwa [hcast]

/-- General logarithmic randomized full-information query complexity lower bound: for `1 ≤ p`,
there exists a constant `c ∈ (0, 1)` depending only on `p` (and hence only on `p` and `β`) such
that for every nonempty `ℐ ⊆ {1, ..., p}`, exponents `β r ∈ (0, 1]` and positive constants
`L r > 0` on `ℐ`, `Δ > 0`, and `0 < ε ≤ c * min_{r ∈ ℐ} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}`, the
randomized query complexities under `oracle0ToP p`, `oracle01`, and `oracle0`, as well as the
deterministic query complexity under `oracle0ToP p`, are all at least
`ENNReal.ofReal (c * Real.log ((min_{r ∈ ℐ} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}) * ε⁻¹))`. -/
theorem randomized_full_jet_lower_bound_general (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, (0 < c ∧ c < 1) ∧
      ∀ {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty), (∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) →
      ∀ {β L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) → (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * ℐ.inf' hℐne
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      let B := ENNReal.ofReal (c * Real.log
        (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹))
      B ≤ (randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) ∧
      B ≤ (randQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal) ∧
      B ≤ (randQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ∧
      B ≤ (detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) := by
  refine ⟨fullLowerConst p, fullLowerConst_mem_Ioo p, ?_⟩
  intro ℐ hℐne hℐ β L hβ hL Δ ε hΔ hε0 hε_ub
  dsimp only
  let g : ℕ → ℝ := fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)
  let S : ℝ := ℐ.inf' hℐne g
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hℐne g
  have hSpos : 0 < S := by
    rw [show S = g r₀ from hr₀_eq]
    exact mul_pos (Real.rpow_pos_of_pos (hL r₀ hr₀_mem) _) (Real.rpow_pos_of_pos hΔ _)
  let s : ℝ := normScale β L Δ r₀
  have hs_pos : 0 < s := normScale_pos hΔ (hL r₀ hr₀_mem)
  have hν_pos : ∀ r ∈ ℐ, 0 < nu β r := fun r hr ↦ by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hℐ r hr).1
    have hβr := (hβ r hr).1
    rw [nu_def]; linarith
  have hs_eps : s * ε / Δ = ε / S := by
    dsimp only [s]
    rw [normScale_mul_div_eq hΔ (hL r₀ hr₀_mem) (hν_pos r₀ hr₀_mem).ne']
    change ε / g r₀ = ε / S
    rw [← hr₀_eq]
  have hL_ge_one : ∀ r ∈ ℐ, 1 ≤ rescaleLipschitz s Δ β L r := fun r hr ↦ by
    dsimp only [s]
    rw [rescaleLipschitz_normScale_eq hΔ (hL r₀ hr₀_mem) (hL r hr).le
      (hν_pos r₀ hr₀_mem).ne' (hν_pos r hr).ne']
    change 1 ≤ (g r / g r₀) ^ nu β r
    rw [← hr₀_eq]
    have hSle : S ≤ g r := Finset.inf'_le g hr
    exact Real.one_le_rpow ((one_le_div hSpos).mpr hSle) (hν_pos r hr).le
  have hepsHat_pos : 0 < ε / S := div_pos hε0 hSpos
  have hepsHat_ub : ε / S ≤ fullLowerConst p := (div_le_iff₀ hSpos).mpr hε_ub
  have hunit := full_jet_unit_lower_bound hℐ hβ hepsHat_pos hepsHat_ub
  have hinv_eq : (ε / S)⁻¹ = S * ε⁻¹ := by
    field_simp [hε0.ne', hSpos.ne']
  rw [hinv_eq] at hunit
  have hresc := randQueryComplexity_rescale_oracle0ToP (β := β) (L := L) (ε := ε)
    hp (fun r hr ↦ (hℐ r hr).2) hs_pos hΔ
  rw [hs_eps] at hresc
  have hmono : randQueryComplexity p ℐ β (fun _ ↦ 1) 1 (ε / S) (oracle0ToP p) ≤
      randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) := by
    rw [hresc]
    exact randQueryComplexity_mono_L hL_ge_one
  have h0ToP : ENNReal.ofReal (fullLowerConst p * Real.log (S * ε⁻¹)) ≤
      (randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) :=
    hunit.trans (by exact_mod_cast hmono)
  have hle_01 : randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) ≤
      randQueryComplexity p ℐ β L Δ ε oracle01 :=
    randQueryComplexity_le_of_factor
      (fun v : Fin (p + 1) → ℝ ↦ (v 0, v ⟨1, Nat.lt_succ_of_le hp⟩))
      (fun f _ ↦ oracle01_eq_comp_oracle0ToP hp f)
  have hle_0 : randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) ≤
      randQueryComplexity p ℐ β L Δ ε oracle0 :=
    randQueryComplexity_le_of_factor
      (fun v : Fin (p + 1) → ℝ ↦ v 0)
      (fun f _ ↦ oracle0_eq_comp_oracle0ToP p f)
  have hle_det : randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) ≤
      detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) :=
    randQueryComplexity_le_detQueryComplexity p ℐ β L Δ ε (oracle0ToP p)
  exact ⟨h0ToP,
    h0ToP.trans (by exact_mod_cast hle_01),
    h0ToP.trans (by exact_mod_cast hle_0),
    h0ToP.trans (by exact_mod_cast hle_det)⟩

/-- Extended-real (`ℝ≥0∞`) logarithmic randomized full-information query complexity lower bound on
the full index set `ℐ = Finset.Icc 1 p`. -/
theorem randomized_full_jet_lower_bound_ofReal (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, (0 < c ∧ c < 1) ∧
      ∀ {β L : ℕ → ℝ},
      (∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1) →
      (∀ r ∈ Finset.Icc 1 p, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      ENNReal.ofReal (c * Real.log
        ((Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹)) ≤
        (randQueryComplexity p (Finset.Icc 1 p) β L Δ ε (oracle0ToP p) : ENNReal) := by
  obtain ⟨c, hc, hgen⟩ := randomized_full_jet_lower_bound_general p hp
  refine ⟨c, hc, ?_⟩
  intro β L hβ hL Δ ε hΔ hε0 hε_ub
  exact (hgen (Finset.nonempty_Icc.mpr hp) (fun _ hr ↦ Finset.mem_Icc.mp hr)
    hβ hL hΔ hε0 hε_ub).1

/-- Logarithmic randomized query complexity lower bound under full $p$-th order jet access on
`ℐ = Finset.Icc 1 p`: for `1 ≤ p`, there exists `c ∈ (0, 1)` such that whenever `β r ∈ (0, 1]`
and `L r > 0` for `1 ≤ r ≤ p`, `Δ > 0`, and
`0 < ε ≤ c * min_{1 ≤ r ≤ p} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}`, the randomized query complexity
`randQueryComplexity p (Finset.Icc 1 p) β L Δ ε (oracle0ToP p)` is either infinite or has real
value at least `c * Real.log ((min_{1 ≤ r ≤ p} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}) * ε⁻¹)`. -/
theorem randomized_full_jet_lower_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, (0 < c ∧ c < 1) ∧
      ∀ {β L : ℕ → ℝ},
      (∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1) →
      (∀ r ∈ Finset.Icc 1 p, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      c * Real.log
        ((Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) ≤
        (randQueryComplexity p (Finset.Icc 1 p) β L Δ ε (oracle0ToP p) : ENNReal).toReal ∨
      randQueryComplexity p (Finset.Icc 1 p) β L Δ ε (oracle0ToP p) = ⊤ := by
  obtain ⟨c, hc, hbound⟩ := randomized_full_jet_lower_bound_ofReal p hp
  refine ⟨c, hc, ?_⟩
  intro β L hβ hL Δ ε hΔ hε0 hε_ub
  exact toReal_or_eq_top_of_ofReal_le_full (hbound hβ hL hΔ hε0 hε_ub)

end LowerBound

end Papers.arxiv_2610_16295
