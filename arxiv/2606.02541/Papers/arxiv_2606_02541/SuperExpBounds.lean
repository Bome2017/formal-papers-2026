module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_02541.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.CyclicDense
import Papers.arxiv_2606_02541.LocalLemma
import Papers.arxiv_2606_02541.ShiftedProduct

/-!
# Super-Exponential Lower Bounds on Three-Color van der Waerden Numbers

This module formalizes Section 5.1 (and the super-exponential growth corollary in Section 1) of
Jacob Fox and Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially*
(`arXiv:2606.02541`), all proved under standard Lean axioms:

1. **Parameter sequences and tower estimates**: `firstKeyEps`, `firstKeyDelta`, with
   `(firstKeyDelta ε j)⁻¹ ≤ tower (3 * j - 1) (ε⁻¹)`, `firstKeyEps ε j ≤ ε / 2 ^ j`, and
   `firstKeyDelta ε j ≤ firstKeyDelta ε (j - 1) / 3`.
2. **Inductive three-coloring construction**: `firstKey_threeColoring`,
   combining `exists_prime_cyclic_dense_hittingSet`, `abelianGroup_lll_twoColor`, and
   `shiftedProduct_discrepancy_coloring_filter` along `ZMod.chineseRemainder` to produce a
   3-coloring of `ZMod (∏_{i < j} q_i)` with a dense color class (`≥ 1 - ε`) and every color
   having density at most `1 - δ_j` on every `k`-AP.
3. **Super-exponential lower bound and growth rate (§1 L232)**:
   `exists_isKAPFreeColoring_three_superexp`, `vanDerWaerden_three_gt_superexp` proving
   `2 ^ (k * logStar k / 4) < w(k; 3)` for all sufficiently large `k`, and
   `tendsto_vanDerWaerden_rpow_inv_atTop` proving `lim_{k → ∞} w(k; r)^{1/k} = ∞` for `r ≥ 3`.

## Main declarations

- `Papers.arxiv_2606_02541.firstKeyEps`, `Papers.arxiv_2606_02541.firstKeyDelta`: density
  and discrepancy sequences `ε_j`, `δ_j`.
- `Papers.arxiv_2606_02541.firstKey_threeColoring`: iterative 3-coloring with dense top color
  and `k`-AP discrepancy.
- `Papers.arxiv_2606_02541.exists_isKAPFreeColoring_three_superexp`: explicit `k`-AP-free
  3-coloring of `ZMod N` with `2 ^ (k * logStar k / 4) ≤ N`.
- `Papers.arxiv_2606_02541.vanDerWaerden_three_gt_superexp`: `2 ^ (k * logStar k / 4) < w(k; 3)`
  for all large `k`.
- `Papers.arxiv_2606_02541.tendsto_vanDerWaerden_rpow_inv_atTop`:
  `w(k; r) ^ (1 / k) → ∞` as `k → ∞` for every `r ≥ 3`.

## Source correspondence

- `main_5_.tex` (Section 1, L232–236; Section 5.1, L554–594):
  - `\label{firstkey}`: `Papers.arxiv_2606_02541.firstKey_threeColoring`.
  - `\label{super-exponential}`: `Papers.arxiv_2606_02541.vanDerWaerden_three_gt_superexp`.
  - Section 1 growth claim `lim_{k → ∞} w(k; r)^{1/k} = ∞` for `r ≥ 3` (L232):
    `Papers.arxiv_2606_02541.tendsto_vanDerWaerden_rpow_inv_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset Filter
open scoped Nat

/-! ### 1. Parameter sequences `ε_j`, `δ_j` and tower estimates -/

section Parameters

/-- Coupled auxiliary recursion producing `(ε_j, δ_j)` for the inductive three-coloring proof. -/
noncomputable def firstKeyParams (ε : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε / 2, (2 : ℝ) ^ (-1600 / ε))
  | 1 => (ε / 2, (2 : ℝ) ^ (-1600 / ε))
  | j + 2 =>
    let prevDelta := (firstKeyParams ε (j + 1)).2
    let epsJ := (2 : ℝ) ^ (-10 * ((j + 2 : ℕ) : ℝ) / prevDelta)
    (epsJ, (2 : ℝ) ^ (-800 / epsJ))

/-- Discrepancy parameter `δ_j` in `firstKey_threeColoring`: `δ_1 = 2 ^ (-1600 / ε)` and
`δ_j = 2 ^ (-800 / ε_j)` for `j ≥ 2`. -/
noncomputable def firstKeyDelta (ε : ℝ) (j : ℕ) : ℝ := (firstKeyParams ε j).2

/-- Density loss parameter `ε_j` in `firstKey_threeColoring`: `ε_1 = ε / 2` and
`ε_j = 2 ^ (-10 * j / δ_{j-1})` for `j ≥ 2`. -/
noncomputable def firstKeyEps (ε : ℝ) (j : ℕ) : ℝ := (firstKeyParams ε j).1

/-- Definitional formula for `firstKeyDelta`. -/
theorem firstKeyDelta_def (ε : ℝ) (j : ℕ) : firstKeyDelta ε j = (firstKeyParams ε j).2 := rfl

/-- Definitional formula for `firstKeyEps`. -/
theorem firstKeyEps_def (ε : ℝ) (j : ℕ) : firstKeyEps ε j = (firstKeyParams ε j).1 := rfl

/-- Base value `firstKeyDelta ε 1 = 2 ^ (-1600 / ε)`. -/
@[simp, grind =] theorem firstKeyDelta_one (ε : ℝ) :
    firstKeyDelta ε 1 = (2 : ℝ) ^ (-1600 / ε) := rfl

/-- Base value `firstKeyEps ε 1 = ε / 2`. -/
@[simp, grind =] theorem firstKeyEps_one (ε : ℝ) : firstKeyEps ε 1 = ε / 2 := rfl

/-- Recursive formula for `firstKeyEps ε j` when `2 ≤ j`. -/
theorem firstKeyEps_of_two_le {ε : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    firstKeyEps ε j = (2 : ℝ) ^ (-10 * (j : ℝ) / firstKeyDelta ε (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2 + m - 1 = m + 1 by omega, show 2 + m = m + 2 by ring]
  rfl

/-- Recursive formula for `firstKeyDelta ε j` when `2 ≤ j`. -/
theorem firstKeyDelta_eq_of_two_le {ε : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    firstKeyDelta ε j = (2 : ℝ) ^ (-800 / firstKeyEps ε j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [firstKeyDelta, firstKeyEps]
  rw [show 2 + m = m + 2 by ring]
  rfl

/-- Positivity of `firstKeyEps ε j` whenever `0 < ε`. -/
theorem firstKeyEps_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < firstKeyEps ε j := by
  rcases j with _ | _ | j
  · simp [firstKeyEps, firstKeyParams, hε]
  · simp [firstKeyEps, firstKeyParams, hε]
  · rw [firstKeyEps_of_two_le (by omega)]; exact Real.rpow_pos_of_pos zero_lt_two _

/-- Positivity of `firstKeyDelta ε j`. -/
theorem firstKeyDelta_pos (ε : ℝ) (j : ℕ) : 0 < firstKeyDelta ε j := by
  rcases j with _ | _ | j
  · simp only [firstKeyDelta, firstKeyParams]; exact Real.rpow_pos_of_pos zero_lt_two _
  · rw [firstKeyDelta_one]; exact Real.rpow_pos_of_pos zero_lt_two _
  · rw [firstKeyDelta_eq_of_two_le (by omega)]; exact Real.rpow_pos_of_pos zero_lt_two _

private lemma two_pow_ge_1600_mul {n : ℕ} (hn : 15 ≤ n) : 1600 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

private lemma two_pow_ge_ten_add_ten_sq {n : ℕ} (hn : 16 ≤ n) :
    10 + 10 * (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 10 + 10 * (m + 2) ^ 2 ≤ 2 * (10 + 10 * (m + 1) ^ 2) := by nlinarith
    calc 10 + 10 * (m + 2) ^ 2 ≤ 2 * (10 + 10 * (m + 1) ^ 2) := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma two_pow_ge_mul_three {n : ℕ} (hn : 4 ≤ n) : 3 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

private lemma rpow_two_ge_three_mul {y : ℝ} (hy : 4 ≤ y) : 3 * y ≤ (2 : ℝ) ^ y := by
  let n : ℕ := ⌊y⌋₊
  have hn : 4 ≤ n := Nat.le_floor hy
  have h1 : (3 * (n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_pow_ge_mul_three hn
  have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le (by linarith))
  have hlt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  push_cast at h1; linarith

private lemma firstKeyDelta_inv_ge_and_le_tower {ε : ℝ} (hε : 0 < ε) (hε100 : ε ≤ 1 / 100) :
    ∀ j : ℕ, 1 ≤ j →
      (2 : ℝ) ^ (1600 / ε) ≤ (firstKeyDelta ε j)⁻¹ ∧
      (j : ℝ) + 1 ≤ (firstKeyDelta ε j)⁻¹ ∧
      (firstKeyDelta ε j)⁻¹ ≤ tower (3 * j - 1) (ε⁻¹) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have hinv_eq : (firstKeyDelta ε 1)⁻¹ = (2 : ℝ) ^ (1600 / ε) := by
      rw [firstKeyDelta_one, ← Real.rpow_neg zero_lt_two.le, neg_div, neg_neg]
    have h1600_ge : (160000 : ℝ) ≤ 1600 / ε := by
      rw [le_div_iff₀ hε]; linarith
    have hpow_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (1600 / ε) := by
      have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16_eq]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have ht_ge100 : 100 ≤ ε⁻¹ := (one_div ε).symm ▸ (le_div_iff₀ hε).mpr (by linarith)
    have h1600_le_exp : 1600 / ε ≤ (2 : ℝ) ^ (ε⁻¹) := by
      let n : ℕ := ⌊ε⁻¹⌋₊
      have hn15 : 15 ≤ n := le_trans (by norm_num) (Nat.le_floor ht_ge100)
      have h1 : (1600 * (n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_pow_ge_1600_mul hn15
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (ε⁻¹) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le (inv_nonneg.mpr hε.le))
      have hlt : ε⁻¹ < (n : ℝ) + 1 := Nat.lt_floor_add_one (ε⁻¹)
      have hdiv : 1600 / ε = 1600 * ε⁻¹ := by rw [div_eq_mul_inv]
      push_cast at h1; linarith
    refine ⟨le_of_eq hinv_eq.symm, by rw [hinv_eq]; norm_num; linarith, ?_⟩
    rw [hinv_eq, show 3 * 1 - 1 = 2 by norm_num, tower_succ, tower_succ, tower_zero]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two h1600_le_exp
  | @succ j' hj' ih =>
    rcases ih with ⟨ih_base, ih_j, ih_tower⟩
    have hj_ge2 : 2 ≤ j' + 1 := by omega
    set y : ℝ := (firstKeyDelta ε j')⁻¹
    have hy_pos : 0 < y := inv_pos.mpr (firstKeyDelta_pos ε j')
    have h1600_ge : (160000 : ℝ) ≤ 1600 / ε := by rw [le_div_iff₀ hε]; linarith
    have hy_ge_pow : (2 : ℝ) ^ (160000 : ℝ) ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two h1600_ge).trans ih_base
    have hy_ge_16 : (16 : ℝ) ≤ y := by
      have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16_eq]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans hy_ge_pow
    have hinv_eps : (firstKeyEps ε (j' + 1))⁻¹ = (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) := by
      rw [firstKeyEps_of_two_le hj_ge2, Nat.add_sub_cancel, ← Real.rpow_neg zero_lt_two.le]
      congr 1; dsimp [y]; rw [div_eq_mul_inv]; ring
    have hinv_delta : (firstKeyDelta ε (j' + 1))⁻¹ =
        (2 : ℝ) ^ (800 * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y)) := by
      rw [firstKeyDelta_eq_of_two_le hj_ge2, ← Real.rpow_neg zero_lt_two.le, neg_div, neg_neg,
        div_eq_mul_inv, hinv_eps]
    have hj1_le_y : ((j' + 1 : ℕ) : ℝ) ≤ y := by push_cast; exact ih_j
    have h_quad : 10 * ((j' + 1 : ℕ) : ℝ) * y ≤ 10 * y ^ 2 := by nlinarith
    have h800_le : (800 : ℝ) * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) ≤
        (2 : ℝ) ^ (10 + 10 * y ^ 2) := by
      calc (800 : ℝ) * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y)
          ≤ (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (10 * y ^ 2) := by
            refine mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two h_quad)
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (10 + 10 * y ^ 2) := (Real.rpow_add zero_lt_two _ _).symm
    have h10_sq_le_pow : 10 + 10 * y ^ 2 ≤ (2 : ℝ) ^ y := by
      let n : ℕ := ⌊y⌋₊
      have hn16 : 16 ≤ n := Nat.le_floor hy_ge_16
      have h1 : (10 + 10 * (n + 1 : ℕ) ^ 2 : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast two_pow_ge_ten_add_ten_sq hn16
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ y := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy_pos.le)
      have hlt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
      have hlt' : y ≤ (n : ℝ) + 1 := by simpa [n] using hlt.le
      have hsq : y ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hy_pos.le hlt' 2
      push_cast at h1; linarith
    have hexp_le_two_pow :
        800 * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ y) :=
      h800_le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two h10_sq_le_pow)
    have hstep_le : (firstKeyDelta ε (j' + 1))⁻¹ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ y)) := by
      rw [hinv_delta]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le_two_pow
    have hbase_up : 2 * y ≤ (firstKeyDelta ε (j' + 1))⁻¹ := by
      have hy_ge4 : 4 ≤ y := (by norm_num : (4 : ℝ) ≤ 16).trans hy_ge_16
      have h1 : 2 * y ≤ (2 : ℝ) ^ y :=
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hy_pos.le).trans
          (rpow_two_ge_three_mul hy_ge4)
      have h2 : (2 : ℝ) ^ y ≤ (2 : ℝ) ^ (800 * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h2pow : y ≤ (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) := by
          refine (le_tower 1 y).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have hj_ge1 : (1 : ℝ) ≤ (j' + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ j' + 1)
          have h10j : (1 : ℝ) ≤ 10 * ((j' + 1 : ℕ) : ℝ) := by linarith
          calc y = 1 * y := (one_mul y).symm
            _ ≤ (10 * ((j' + 1 : ℕ) : ℝ)) * y := mul_le_mul_of_nonneg_right h10j hy_pos.le
        calc y ≤ (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) := h2pow
          _ ≤ 800 * (2 : ℝ) ^ (10 * ((j' + 1 : ℕ) : ℝ) * y) :=
              le_mul_of_one_le_left (by positivity) (by norm_num)
      rw [hinv_delta]; exact h1.trans h2
    have hsucc_j : ((j' + 1 : ℕ) : ℝ) + 1 ≤ (firstKeyDelta ε (j' + 1))⁻¹ := calc
      ((j' + 1 : ℕ) : ℝ) + 1 ≤ y + y :=
        add_le_add hj1_le_y ((by norm_num : (1 : ℝ) ≤ 16).trans hy_ge_16)
      _ = 2 * y := by ring
      _ ≤ (firstKeyDelta ε (j' + 1))⁻¹ := hbase_up
    have hy_le_next : y ≤ (firstKeyDelta ε (j' + 1))⁻¹ :=
      (le_mul_of_one_le_left hy_pos.le (by norm_num : (1 : ℝ) ≤ 2)).trans hbase_up
    refine ⟨ih_base.trans hy_le_next, hsucc_j, ?_⟩
    have htower_eq : tower (3 * (j' + 1) - 1) (ε⁻¹) =
        tower 3 (tower (3 * j' - 1) (ε⁻¹)) := by
      rw [tower_add, show 3 + (3 * j' - 1) = 3 * (j' + 1) - 1 by omega]
    rw [htower_eq, tower_succ, tower_succ, tower_succ, tower_zero]
    exact hstep_le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow_of_exponent_le one_le_two ih_tower)))

private lemma firstKeyEps_le_div_two_pow {ε : ℝ} (hε : 0 < ε) (hε100 : ε ≤ 1 / 100)
    {j : ℕ} (hj : 2 ≤ j) : firstKeyEps ε j ≤ ε / (2 : ℝ) ^ j := by
  have hy_ge := (firstKeyDelta_inv_ge_and_le_tower hε hε100 (j - 1) (by omega)).1
  have hy_pos : 0 < (firstKeyDelta ε (j - 1))⁻¹ := inv_pos.mpr (firstKeyDelta_pos ε _)
  have h1600_ge : (160000 : ℝ) ≤ 1600 / ε := by rw [le_div_iff₀ hε]; linarith
  have hy_ge4 : 4 ≤ (firstKeyDelta ε (j - 1))⁻¹ := by
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (160000 : ℝ) := by
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4_eq]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact h4_le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two h1600_ge).trans hy_ge)
  have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1600_r_le_y : 1600 / ε ≤ (firstKeyDelta ε (j - 1))⁻¹ :=
    (le_tower 1 (1600 / ε)).trans hy_ge
  have hexp_ge : (j : ℝ) + 1600 / ε ≤ 10 * (j : ℝ) / firstKeyDelta ε (j - 1) := by
    rw [div_eq_mul_inv _ (firstKeyDelta ε (j - 1))]
    have hj_mul : (j : ℝ) ≤ (j : ℝ) * (firstKeyDelta ε (j - 1))⁻¹ := by nlinarith
    have h1600_mul : 1600 / ε ≤ (j : ℝ) * (firstKeyDelta ε (j - 1))⁻¹ := by nlinarith
    linarith
  have hpow_le : firstKeyEps ε j ≤ (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(1600 / ε)) := by
    rw [firstKeyEps_of_two_le hj, ← Real.rpow_add zero_lt_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [show (-10 * (j : ℝ) / firstKeyDelta ε (j - 1)) =
      -(10 * (j : ℝ) / firstKeyDelta ε (j - 1)) by ring]
    linarith
  have h2_1600 : (2 : ℝ) ^ (-(1600 / ε)) ≤ ε := by
    have hge_3 : 3 * (1600 / ε) ≤ (2 : ℝ) ^ (1600 / ε) := rpow_two_ge_three_mul (by linarith)
    have hinv_le : ((2 : ℝ) ^ (1600 / ε))⁻¹ ≤ ε := by
      have hεinv1 : ε⁻¹ ≤ 3 * (1600 / ε) := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hε]
      have hεinv2 : ε⁻¹ ≤ (2 : ℝ) ^ (1600 / ε) := hεinv1.trans hge_3
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by
        calc 1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
          _ ≤ ε * (2 : ℝ) ^ (1600 / ε) := mul_le_mul_of_nonneg_left hεinv2 hε.le)
    rwa [← Real.rpow_neg zero_lt_two.le] at hinv_le
  calc firstKeyEps ε j ≤ (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(1600 / ε)) := hpow_le
    _ ≤ (2 : ℝ) ^ (-(j : ℝ)) * ε := mul_le_mul_of_nonneg_left h2_1600 (by positivity)
    _ = ε / (2 : ℝ) ^ j := by
        rw [Real.rpow_neg zero_lt_two.le, Real.rpow_natCast, div_eq_mul_inv, mul_comm]

private lemma firstKeyDelta_le_prev_div_three {ε : ℝ} (hε : 0 < ε) (hε100 : ε ≤ 1 / 100)
    {j : ℕ} (hj : 2 ≤ j) : firstKeyDelta ε j ≤ firstKeyDelta ε (j - 1) / 3 := by
  set y : ℝ := (firstKeyDelta ε (j - 1))⁻¹
  have hy_ge_base := (firstKeyDelta_inv_ge_and_le_tower hε hε100 (j - 1) (by omega)).1
  have hy_pos : 0 < y := inv_pos.mpr (firstKeyDelta_pos ε _)
  have h1600_ge : (160000 : ℝ) ≤ 1600 / ε := by rw [le_div_iff₀ hε]; linarith
  have hy_ge4 : 4 ≤ y := by
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (160000 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact h4_le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two h1600_ge).trans hy_ge_base)
  have h3y_le : 3 * y ≤ (firstKeyDelta ε j)⁻¹ := by
    refine (rpow_two_ge_three_mul hy_ge4).trans ?_
    rw [firstKeyDelta_eq_of_two_le hj, ← Real.rpow_neg zero_lt_two.le,
      show -(-800 / firstKeyEps ε j) = 800 * (firstKeyEps ε j)⁻¹ by ring,
      firstKeyEps_of_two_le hj, ← Real.rpow_neg zero_lt_two.le,
      show -(-10 * (j : ℝ) / firstKeyDelta ε (j - 1)) = 10 * (j : ℝ) * y by
        dsimp [y]; rw [div_eq_mul_inv]; ring]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h20 : y ≤ (2 : ℝ) ^ (10 * (j : ℝ) * y) := by
      refine (le_tower 1 y).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      rw [tower_zero]; nlinarith
    have h20_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * (j : ℝ) * y) := by positivity
    linarith
  have hinv_le : (firstKeyDelta ε (j - 1) / 3)⁻¹ ≤ (firstKeyDelta ε j)⁻¹ := by
    rw [show (firstKeyDelta ε (j - 1) / 3)⁻¹ = 3 * y by dsimp [y]; rw [inv_div]; ring]
    exact h3y_le
  exact (inv_le_inv₀ (div_pos (firstKeyDelta_pos ε (j - 1)) (by norm_num))
    (firstKeyDelta_pos ε j)).mp hinv_le

end Parameters

/-! ### 2. Analytic LLL threshold and prime-step building block -/

section PrimeStep

private lemma lll_base_ge_two_pow_099 {δ : ℝ} (hδ0 : 0 < δ) (hδ_ub : δ ≤ (2 : ℝ) ^ (-1000 : ℝ)) :
    (2 : ℝ) ^ (0.99 : ℝ) ≤ (δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ) := by
  have ht_pos : 0 < Real.exp 1 / δ := div_pos (Real.exp_pos 1) hδ0
  have hlog_t_nn : 0 ≤ Real.log (Real.exp 1 / δ) := by
    refine Real.log_nonneg ((one_le_div hδ0).mpr ?_)
    have hδ1 : δ ≤ 1 := hδ_ub.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
    linarith [Real.exp_one_gt_d9]
  have hlog_t_le : Real.log (Real.exp 1 / δ) ≤ 4 * (Real.exp 1 / δ) ^ (1 / 4 : ℝ) := by
    have hlog4 : Real.log (Real.exp 1 / δ) = 4 * Real.log ((Real.exp 1 / δ) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow ht_pos]; ring
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (1 / 4 : ℝ))
    linarith
  have hu_le : δ * Real.log (Real.exp 1 / δ) ≤ 0.001 := by
    have h_eq : 4 * δ * (Real.exp 1 / δ) ^ (1 / 4 : ℝ) =
        4 * (Real.exp 1) ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow (Real.exp_pos 1).le hδ0.le]
      have hsplit : δ = δ ^ (3 / 4 : ℝ) * δ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hδ0]; norm_num
      have hd_ne : δ ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ0 _).ne'
      calc 4 * δ * ((Real.exp 1) ^ (1 / 4 : ℝ) / δ ^ (1 / 4 : ℝ))
          = 4 * (δ ^ (3 / 4 : ℝ) * δ ^ (1 / 4 : ℝ)) *
              ((Real.exp 1) ^ (1 / 4 : ℝ) / δ ^ (1 / 4 : ℝ)) := by nth_rw 1 [hsplit]
        _ = 4 * (Real.exp 1) ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) := by field_simp
    have he4_lt : (Real.exp 1) ^ (1 / 4 : ℝ) < 2 := by
      have h16 : (Real.exp 1) ^ (1 / 4 : ℝ) < (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by norm_num)
      have h16_eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul zero_lt_two.le]; norm_num
      linarith
    have hδ34_le : δ ^ (3 / 4 : ℝ) ≤ 1 / 10000 := by
      have h1 : δ ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ (-1000 : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hδ0.le hδ_ub (by norm_num)
      rw [← Real.rpow_mul zero_lt_two.le] at h1
      have h2 : (2 : ℝ) ^ ((-1000 : ℝ) * (3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-14 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have h3 : (2 : ℝ) ^ (-14 : ℝ) ≤ 1 / 10000 := by norm_num [Real.rpow_neg]
      exact h1.trans (h2.trans h3)
    have hmul : 4 * (Real.exp 1) ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) ≤ 8 * (1 / 10000) := by
      nlinarith [Real.rpow_nonneg hδ0.le (3 / 4 : ℝ)]
    have hstep := mul_le_mul_of_nonneg_left hlog_t_le hδ0.le
    rw [← mul_assoc] at hstep
    linarith [h_eq, hmul]
  have hu_nn : 0 ≤ δ * Real.log (Real.exp 1 / δ) := mul_nonneg hδ0.le hlog_t_nn
  have hexp_le : (Real.exp 1 / δ) ^ δ ≤ (2 : ℝ) ^ (0.002 : ℝ) := by
    rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    have hu_log2 : δ * Real.log (Real.exp 1 / δ) ≤ 0.002 * Real.log 2 := by
      have := Real.log_two_gt_d9
      nlinarith
    calc Real.exp (δ * Real.log (Real.exp 1 / δ))
        ≤ Real.exp (0.002 * Real.log 2) := Real.exp_le_exp.mpr hu_log2
      _ = (2 : ℝ) ^ (0.002 : ℝ) := by rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
  have hinv_ge : (2 : ℝ) ^ (-0.002 : ℝ) ≤ (δ / Real.exp 1) ^ δ := by
    have heq : (δ / Real.exp 1) ^ δ = ((Real.exp 1 / δ) ^ δ)⁻¹ := by
      rw [← Real.inv_rpow ht_pos.le, inv_div]
    rw [heq, Real.rpow_neg zero_lt_two.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) hexp_le
  have hδ_small : δ ≤ 0.001 := by
    have h10 : (2 : ℝ) ^ (-1000 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact hδ_ub.trans (h10.trans (by norm_num [Real.rpow_neg]))
  have h2_1_sub : (2 : ℝ) ^ (0.999 : ℝ) ≤ (2 : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc (2 : ℝ) ^ (0.99 : ℝ) ≤ (2 : ℝ) ^ (0.997 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    _ = (2 : ℝ) ^ (-0.002 : ℝ) * (2 : ℝ) ^ (0.999 : ℝ) := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
    _ ≤ (δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ) :=
        mul_le_mul hinv_ge h2_1_sub (by positivity) (by positivity)

private lemma twelve_mul_sq_le_two_pow {n : ℕ} (hn : 20 ≤ n) :
    12 * (12 * (n + 1)) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 12 * (12 * (m + 2)) ^ 2 ≤ 2 * (12 * (12 * (m + 1)) ^ 2) := by nlinarith
    calc 12 * (12 * (m + 2)) ^ 2 ≤ 2 * (12 * (12 * (m + 1)) ^ 2) := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma prime_lll_bound {k q : ℕ} [NeZero q] (hk : 240 ≤ k)
    (hq_ub : (q : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_ub : δ ≤ (2 : ℝ) ^ (-1000 : ℝ)) :
    (Fintype.card (ZMod q) : ℝ) ≤
      1 / (2 * Real.exp 1 * (k : ℝ) ^ 2) * ((δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hbase := lll_base_ge_two_pow_099 hδ0 hδ_ub
  have hpow_k : (2 : ℝ) ^ ((0.99 : ℝ) * k) ≤ ((δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ)) ^ k := by
    rw [Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hbase k
  have h4e_le : 4 * Real.exp 1 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((0.09 : ℝ) * k) := by
    let n : ℕ := k / 12
    have hn20 : 20 ≤ n := by omega
    have hk_le_n : (k : ℝ) ≤ 12 * ((n : ℝ) + 1) := by
      have hdiv := Nat.div_add_mod k 12
      have hmod := Nat.mod_lt k (by norm_num : 0 < 12)
      exact_mod_cast (by omega : k ≤ 12 * (n + 1))
    have h12_pow : (12 * (12 * (n + 1 : ℕ)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast twelve_mul_sq_le_two_pow hn20
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((0.09 : ℝ) * k) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h12n : 12 * (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show 12 * n ≤ k from by rw [mul_comm]; exact Nat.div_mul_le_self k 12)
      have hk_nn : (0 : ℝ) ≤ k := hk_pos.le
      linarith
    have h4e12 : 4 * Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
    have hk2_le : (k : ℝ) ^ 2 ≤ (12 * ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_le_n 2
    push_cast at h12_pow
    calc 4 * Real.exp 1 * (k : ℝ) ^ 2
        ≤ 12 * (12 * ((n : ℝ) + 1)) ^ 2 :=
          mul_le_mul h4e12 hk2_le (sq_nonneg _) (by norm_num)
      _ ≤ (2 : ℝ) ^ n := h12_pow
      _ ≤ (2 : ℝ) ^ ((0.09 : ℝ) * k) := h2n_le
  have hq_le_pref : (q : ℝ) ≤ 1 / (2 * Real.exp 1 * (k : ℝ) ^ 2) * (2 : ℝ) ^ ((0.99 : ℝ) * k) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (q : ℝ) * (2 * Real.exp 1 * (k : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1) * (2 * Real.exp 1 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hq_ub (by positivity)
      _ = (2 : ℝ) ^ ((0.9 : ℝ) * k) * (4 * Real.exp 1 * (k : ℝ) ^ 2) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k) * (2 : ℝ) ^ ((0.09 : ℝ) * k) :=
          mul_le_mul_of_nonneg_left h4e_le (by positivity)
      _ = (2 : ℝ) ^ ((0.99 : ℝ) * k) := by rw [← Real.rpow_add zero_lt_two]; ring_nf
  simpa [ZMod.card] using hq_le_pref.trans (mul_le_mul_of_nonneg_left hpow_k (by positivity))

private lemma exists_prime_threeColoring_step
    {ε₀_cyc : ℝ} (h_cyc : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀_cyc →
      ∀ (k N : ℕ), N.Prime → k ≤ N → (N : ℝ) ≤ (2.5 : ℝ) ^ k → Real.exp (72 / ε) ≤ (k : ℝ) →
        ∃ S : Finset (ZMod N), (S.card : ℝ) ≤ ε * N ∧
          ∀ a d : ZMod N, d ≠ 0 →
            (2 : ℝ) ^ (-800 / ε) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S).card : ℝ))
    {k q : ℕ} [NeZero q] (hq : q.Prime) (hk240 : 240 ≤ k)
    (hq_lo : (2 : ℝ) ^ ((0.9 : ℝ) * k) ≤ (q : ℝ)) (hq_ub : (q : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1))
    {εj : ℝ} (hεj0 : 0 < εj) (hεj_cyc : εj ≤ ε₀_cyc) (hk_exp : Real.exp (72 / εj) ≤ (k : ℝ))
    (hδ_ub : (2 : ℝ) ^ (-800 / εj) ≤ (2 : ℝ) ^ (-1000 : ℝ)) :
    ∃ c : ZMod q → Fin 3,
      1 - εj ≤ ((Finset.univ.filter fun x ↦ c x = 2).card : ℝ) / (q : ℝ) ∧
      ∀ (i : Fin 3) (a d : ZMod q), d ≠ 0 →
        ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = i).card : ℝ) ≤
          (1 - (2 : ℝ) ^ (-800 / εj)) * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkq : k ≤ q := by
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k) := by
      let n : ℕ := k / 2
      have hn4 : 4 ≤ n := by omega
      have hk_r : (k : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * n + 1)
      have hn_exp : 3 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_pow_ge_mul_three hn4
      have h2n_le : 2 * (n : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * n ≤ k)
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith
    exact_mod_cast hk_le_pow.trans hq_lo
  have hq_25 : (q : ℝ) ≤ (2.5 : ℝ) ^ k := by
    have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast (by omega : 10 ≤ k)
    have h2k : (2 : ℝ) ^ ((0.9 : ℝ) * k + 1) ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h25 : (2 : ℝ) ^ (k : ℝ) ≤ (2.5 : ℝ) ^ k := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) (by norm_num) k
    exact hq_ub.trans (h2k.trans h25)
  obtain ⟨S, hS_card, hS_hit⟩ := h_cyc εj hεj0 hεj_cyc k q hq hkq hq_25 hk_exp
  set δ : ℝ := (2 : ℝ) ^ (-800 / εj)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos zero_lt_two _
  have hδ1 : δ < 1 / 2 := by
    have hlt1 : (2 : ℝ) ^ (-1000 : ℝ) < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    exact lt_of_le_of_lt hδ_ub (hlt1.trans_eq (by norm_num [Real.rpow_neg]))
  have hfac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod q) → k ≤ p := fun p hp hpd ↦ by
    rw [ZMod.card] at hpd
    rw [(Nat.dvd_prime hq).mp hpd |>.resolve_left hp.ne_one]
    exact hkq
  obtain ⟨c_lll, hc_lll⟩ := abelianGroup_lll_twoColor (ZMod q) hδ0 hδ1 hfac
    (prime_lll_bound hk240 hq_ub hδ0 hδ_ub)
  let c : ZMod q → Fin 3 := fun x ↦ if x ∈ S then (c_lll x).castSucc else 2
  refine ⟨c, ?_, fun i a d hd ↦ ?_⟩
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    have hsub : (Finset.univ \ S).card ≤ (Finset.univ.filter fun x ↦ c x = 2).card := by
      refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [c, (Finset.mem_sdiff.mp hx).2]
    have hdiff : (Finset.univ \ S).card = q - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
    have hle_q : S.card ≤ q := by simpa [ZMod.card] using Finset.card_le_univ S
    have hcard_r : (1 - εj) * (q : ℝ) ≤ ((Finset.univ.filter fun x ↦ c x = 2).card : ℝ) := by
      have h1 : (q : ℝ) - (S.card : ℝ) ≤ ((Finset.univ.filter fun x ↦ c x = 2).card : ℝ) := by
        have hcast : ((Finset.univ \ S).card : ℝ) = (q : ℝ) - (S.card : ℝ) := by
          rw [hdiff, Nat.cast_sub hle_q]
        rw [← hcast]; exact_mod_cast hsub
      nlinarith
    exact (le_div_iff₀ hq_pos).mpr hcard_r
  · fin_cases i
    · have hsub : (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 0).card ≤
          (Finset.univ.filter fun u : Fin k ↦ c_lll (a + u.1 • d) = 0).card := by
        refine Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem : c (a + u.1 • d) = 0 := (Finset.mem_filter.mp hu).2
        dsimp only [c] at hmem
        split_ifs at hmem
        · exact Fin.ext (by simpa using congrArg Fin.val hmem)
        · exact absurd hmem (by decide)
      exact (by exact_mod_cast hsub :
        ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 0).card : ℝ) ≤ _).trans
          (hc_lll a d hd 0)
    · have hsub : (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 1).card ≤
          (Finset.univ.filter fun u : Fin k ↦ c_lll (a + u.1 • d) = 1).card := by
        refine Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem : c (a + u.1 • d) = 1 := (Finset.mem_filter.mp hu).2
        dsimp only [c] at hmem
        split_ifs at hmem
        · exact Fin.ext (by simpa using congrArg Fin.val hmem)
        · exact absurd hmem (by decide)
      exact (by exact_mod_cast hsub :
        ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 1).card : ℝ) ≤ _).trans
          (hc_lll a d hd 1)
    · have hdisj : Disjoint (Finset.univ.filter fun u : Fin k ↦ a + u.1 • d ∈ S)
          (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 2) := by
        rw [Finset.disjoint_filter]; intro u _ huS huc
        dsimp only [c] at huc
        split_ifs at huc
        have hval : (c_lll (a + u.1 • d)).1 = 2 := by
          simpa [Fin.val_castSucc] using congrArg Fin.val huc
        have hlt := (c_lll (a + u.1 • d)).isLt
        omega
      have hsum_le : (Finset.univ.filter fun u : Fin k ↦ a + u.1 • d ∈ S).card +
          (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 2).card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        simpa using Finset.card_le_univ
          ((Finset.univ.filter fun u : Fin k ↦ a + u.1 • d ∈ S) ∪
            (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 2))
      have hhit' : δ * (k : ℝ) ≤
          ((Finset.univ.filter fun u : Fin k ↦ a + u.1 • d ∈ S).card : ℝ) := hS_hit a d hd
      have hsum_r : ((Finset.univ.filter fun u : Fin k ↦ a + u.1 • d ∈ S).card : ℝ) +
          ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 2).card : ℝ) ≤ k := by
        exact_mod_cast hsum_le
      have hcard2 : ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = 2).card : ℝ) ≤
          (1 - δ) * (k : ℝ) := by
        have hlin : (1 - δ) * (k : ℝ) = (k : ℝ) - δ * (k : ℝ) := by ring
        linarith
      exact hcard2

end PrimeStep

/-! ### 3. Main inductive three-coloring theorem -/

section FirstKey

private lemma exists_coloring_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) {k : ℕ} {α β : ℝ}
    (cH : H → Fin 3)
    (h_dense : α ≤ ((Finset.univ.filter fun y : H ↦ cH y = 2).card : ℝ) / (Fintype.card H : ℝ))
    (h_ap : ∀ (i : Fin 3) (a d : H), d ≠ 0 →
      ((Finset.univ.filter fun u : Fin k ↦ cH (a + u.1 • d) = i).card : ℝ) ≤ β) :
    ∃ cG : G → Fin 3,
      α ≤ ((Finset.univ.filter fun x : G ↦ cG x = 2).card : ℝ) / (Fintype.card G : ℝ) ∧
      ∀ (i : Fin 3) (a d : G), d ≠ 0 →
        ((Finset.univ.filter fun u : Fin k ↦ cG (a + u.1 • d) = i).card : ℝ) ≤ β := by
  classical
  refine ⟨cH ∘ e, ?_, fun i a d hd ↦ ?_⟩
  · have hcard : (Finset.univ.filter fun x : G ↦ (cH ∘ e) x = 2).card =
        (Finset.univ.filter fun y : H ↦ cH y = 2).card :=
      Finset.card_bij (fun x _ ↦ e x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
    rwa [hcard, Fintype.card_congr e.toEquiv]
  · have hed : e d ≠ 0 := fun h0 ↦ hd (e.injective (by simpa using h0))
    have hap := h_ap i (e a) (e d) hed
    refine le_trans (le_of_eq (congrArg Nat.cast (congrArg Finset.card
      (Finset.filter_congr fun u _ ↦ ?_)))) hap
    simp [map_add, map_nsmul]

private lemma ap_image_filter_card_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (c : G → Fin 3) {a d : G} (hinj : Function.Injective fun u : Fin k ↦ a + u.1 • d)
    (j : Fin 3) :
    ((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · = j)).card =
      (Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = j).card := by
  classical
  refine Finset.card_bij
    (fun x hx ↦ (Finset.mem_image.mp (Finset.mem_filter.mp hx).1).choose)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hx).1).choose_spec.2
      rw [hspec]; exact (Finset.mem_filter.mp hx).2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1).choose_spec.2
      have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1).choose_spec.2
      rw [← h1, ← h2, heq])
    (fun u hu ↦ ⟨a + u.1 • d, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hu).2⟩,
      hinj ((Finset.mem_image.mp
        (Finset.mem_image_of_mem (fun u : Fin k ↦ a + u.1 • d)
          (Finset.mem_univ u))).choose_spec.2)⟩)

private lemma ap_image_filter_ne_ge_of_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (c : G → Fin 3) {a d : G}
    (hinj : Function.Injective fun u : Fin k ↦ a + u.1 • d) (j : Fin 3) {δ : ℝ}
    (h_le : ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = j).card : ℝ) ≤
      (1 - δ) * (k : ℝ)) :
    δ * (k : ℝ) ≤
      (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j)).card : ℝ) := by
  have himg_card : (Finset.univ.image fun u : Fin k ↦ a + u.1 • d).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (p := (c · = j))
    (s := Finset.univ.image fun u : Fin k ↦ a + u.1 • d)
  rw [ap_image_filter_card_eq c hinj j, himg_card] at hsplit
  have hcast : ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = j).card : ℝ) +
      (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j)).card : ℝ) = k := by
    exact_mod_cast hsplit
  linarith

private lemma ap_filter_eq_le_of_image_ne_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (c : G → Fin 3) {a d : G}
    (hinj : Function.Injective fun u : Fin k ↦ a + u.1 • d) (j : Fin 3) {δ : ℝ}
    (h_ge : δ * (k : ℝ) ≤
      (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j)).card : ℝ)) :
    ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = j).card : ℝ) ≤
      (1 - δ) * (k : ℝ) := by
  have himg_card : (Finset.univ.image fun u : Fin k ↦ a + u.1 • d).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (p := (c · = j))
    (s := Finset.univ.image fun u : Fin k ↦ a + u.1 • d)
  rw [ap_image_filter_card_eq c hinj j, himg_card] at hsplit
  have hcast : ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = j).card : ℝ) +
      (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j)).card : ℝ) = k := by
    exact_mod_cast hsplit
  linarith

private lemma finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a ha_mem).trans (hfg a ha_mem))

private lemma nat_prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

private lemma card_fin_cast_zmod_filter_eq {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (col : Fin 3) :
    (Finset.univ.filter fun x : Fin n ↦ c (x : ZMod n) = col).card =
      (Finset.univ.filter fun x : ZMod n ↦ c x = col).card := by
  refine Finset.card_bij (fun x _ ↦ (x : ZMod n))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun x₁ _ x₂ _ h ↦ Fin.ext (by
      have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x₁.isLt, ZMod.val_natCast_of_lt x₂.isLt] at hval))
    (fun y hy ↦ ⟨⟨y.val, ZMod.val_lt y⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩,
      by simp⟩)

/-- **Inductive three-coloring with dense color class and `k`-AP discrepancy**:
for all sufficiently small `ε > 0`, any `b ≥ 1`, any `k ≥ tower (3 * b) (ε⁻¹)`, and any `b`
distinct primes `q_1, ..., q_b ∈ [2 ^ (0.9 * k), 2 ^ (0.9 * k + 1)]`, every partial product
`n_j = ∏_{i < j} q_i` (`1 ≤ j ≤ b`) admits a 3-coloring of `ZMod n_j` in which one color class has
density at least `1 - ε` and every color class has density at most `1 - δ_j` in every `k`-AP. -/
theorem firstKey_threeColoring :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (b : ℕ), 1 ≤ b → ∀ (k : ℕ) (q : Fin b → ℕ),
        tower (3 * b) (ε⁻¹) ≤ (k : ℝ) → Function.Injective q →
        (∀ i, (q i).Prime ∧ (2 : ℝ) ^ ((0.9 : ℝ) * k) ≤ (q i : ℝ) ∧
          (q i : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1)) →
        ∀ j : ℕ, 1 ≤ j → j ≤ b →
          let n_j : ℕ := ∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < j), q i
          ∃ c : ZMod n_j → Fin 3,
            (∃ col : Fin 3,
              1 - ε ≤ ((Finset.univ.filter fun x : Fin n_j ↦ c (x : ZMod n_j) = col).card : ℝ) /
                (n_j : ℝ)) ∧
            ∀ (i : Fin 3) (a d : ZMod n_j), d ≠ 0 →
              ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = i).card : ℝ) ≤
                (1 - firstKeyDelta ε j) * (k : ℝ) := by
  obtain ⟨ε₀_cyc, hε₀_cyc_pos, h_cyc⟩ := exists_prime_cyclic_dense_hittingSet
  refine ⟨min (2 * ε₀_cyc) (1 / 100), lt_min (by positivity) (by norm_num),
    fun ε hε hε₀ b hb k q hk_tower hq_inj hq_prop ↦ ?_⟩
  have hε_100 : ε ≤ 1 / 100 := hε₀.trans (min_le_right _ _)
  have hε_cyc : ε / 2 ≤ ε₀_cyc := by
    have := hε₀.trans (min_le_left _ _); linarith
  have hk_ge_T : tower (3 * b) (100 : ℝ) ≤ (k : ℝ) := by
    have h100 : (100 : ℝ) ≤ ε⁻¹ := (one_div ε).symm ▸ (le_div_iff₀ hε).mpr (by linarith)
    exact (tower_mono_right (3 * b) h100).trans hk_tower
  have hk240 : 240 ≤ k := by
    have h3_100 : (240 : ℝ) ≤ tower 3 100 := by
      have h1_100 : (240 : ℝ) ≤ tower 1 100 := by
        rw [tower_succ, tower_zero]
        have h240 : (240 : ℕ) ≤ 2 ^ 100 :=
          le_trans (by norm_num : 240 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
        exact_mod_cast h240
      exact h1_100.trans (tower_mono_left (by omega : 1 ≤ 3) 100)
    exact_mod_cast (h3_100.trans ((tower_mono_left (by omega : 3 ≤ 3 * b) 100).trans hk_ge_T))
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkq_all : ∀ i : Fin b, k ≤ q i := fun i ↦ by
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k) := by
      let n : ℕ := k / 2
      have hn4 : 4 ≤ n := by omega
      have hk_r : (k : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * n + 1)
      have hn_exp : 3 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_pow_ge_mul_three hn4
      have h2n_le : 2 * (n : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * n ≤ k)
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith
    exact_mod_cast hk_le_pow.trans (hq_prop i).2.1
  have hprod_prime_ge : ∀ (S : Finset (Fin b)),
      ∀ p : ℕ, p.Prime → p ∣ ∏ i ∈ S, q i → k ≤ p := fun S p hp hpd ↦ by
    obtain ⟨i, _, hpi⟩ := nat_prime_dvd_finset_prod hp hpd
    rw [(Nat.dvd_prime (hq_prop i).1).mp hpi |>.resolve_left hp.ne_one]
    exact hkq_all i
  have hstrong : ∀ j : ℕ, 1 ≤ j → j ≤ b →
      let n_j : ℕ := ∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < j), q i
      ∃ c : ZMod n_j → Fin 3,
        1 - (1 - (2 : ℝ) ^ (-(j : ℤ))) * ε ≤
          ((Finset.univ.filter fun x : Fin n_j ↦ c (x : ZMod n_j) = 2).card : ℝ) / (n_j : ℝ) ∧
        ∀ (i : Fin 3) (a d : ZMod n_j), d ≠ 0 →
          ((Finset.univ.filter fun u : Fin k ↦ c (a + u.1 • d) = i).card : ℝ) ≤
            (1 - firstKeyDelta ε j) * (k : ℝ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have hfilt : (Finset.univ.filter fun i : Fin b ↦ i.1 < 1) = {⟨0, hb⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hn1_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < 1), q i) = q ⟨0, hb⟩ := by
        rw [hfilt, Finset.prod_singleton]
      have hn1_nz : NeZero (∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < 1), q i) :=
        ⟨(Finset.prod_pos fun i _ ↦ (hq_prop i).1.pos).ne'⟩
      have hq0_nz : NeZero (q ⟨0, hb⟩) := ⟨(hq_prop ⟨0, hb⟩).1.ne_zero⟩
      have hexp1 : Real.exp (72 / (ε / 2)) ≤ (k : ℝ) := by
        have he4 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
          linarith [Real.exp_one_lt_d9, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        have he_pow : Real.exp (72 / (ε / 2)) = (Real.exp 1) ^ (144 / ε) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]; congr 1; ring
        have h72 : Real.exp (72 / (ε / 2)) ≤ (2 : ℝ) ^ (1600 / ε) := by
          calc Real.exp (72 / (ε / 2)) = (Real.exp 1) ^ (144 / ε) := he_pow
            _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ (144 / ε) :=
                Real.rpow_le_rpow (Real.exp_pos 1).le he4 (by positivity)
            _ = (2 : ℝ) ^ (288 / ε) := by rw [← Real.rpow_mul zero_lt_two.le]; ring_nf
            _ ≤ (2 : ℝ) ^ (1600 / ε) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by
                  rw [div_le_div_iff_of_pos_right hε]; norm_num)
        have htower_le : (firstKeyDelta ε 1)⁻¹ ≤ tower (3 * b - 1) (ε⁻¹) :=
          (firstKeyDelta_inv_ge_and_le_tower hε hε_100 1 le_rfl).2.2.trans
            (tower_mono_left (by omega : 3 * 1 - 1 ≤ 3 * b - 1) (ε⁻¹))
        have ht_le_k : tower (3 * b - 1) (ε⁻¹) ≤ (k : ℝ) :=
          (tower_mono_left (by omega : 3 * b - 1 ≤ 3 * b) (ε⁻¹)).trans hk_tower
        rw [firstKeyDelta_one, ← Real.rpow_neg zero_lt_two.le, neg_div, neg_neg] at htower_le
        exact h72.trans (htower_le.trans ht_le_k)
      have hδ1_ub : (2 : ℝ) ^ (-800 / (ε / 2)) ≤ (2 : ℝ) ^ (-1000 : ℝ) := by
        rw [show -800 / (ε / 2) = -(1600 / ε) by ring]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1000_le : (1000 : ℝ) ≤ 1600 / ε := by rw [le_div_iff₀ hε]; linarith
        linarith
      obtain ⟨c₀, hc₀_dense, hc₀_ap⟩ := exists_prime_threeColoring_step h_cyc
        (hq_prop ⟨0, hb⟩).1 hk240 (hq_prop ⟨0, hb⟩).2.1 (hq_prop ⟨0, hb⟩).2.2
        (by positivity) hε_cyc hexp1 hδ1_ub
      have heq_dense : 1 - (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) * ε = 1 - ε / 2 := by
        norm_num [zpow_neg_one]; ring
      have hdelta_eq : (2 : ℝ) ^ (-800 / (ε / 2)) = firstKeyDelta ε 1 := by
        rw [firstKeyDelta_one]; congr 1; ring
      rw [heq_dense]
      rw [hdelta_eq] at hc₀_ap
      have hc₀_dense' : 1 - ε / 2 ≤
          ((Finset.univ.filter fun y : ZMod (q ⟨0, hb⟩) ↦ c₀ y = 2).card : ℝ) /
            (Fintype.card (ZMod (q ⟨0, hb⟩)) : ℝ) := by
        rwa [ZMod.card]
      obtain ⟨c₁, hc₁_dense, hc₁_ap⟩ := exists_coloring_of_addEquiv
        (ZMod.ringEquivCongr hn1_eq).toAddEquiv c₀ hc₀_dense' hc₀_ap
      refine ⟨c₁, ?_, hc₁_ap⟩
      rw [card_fin_cast_zmod_filter_eq c₁ 2]
      simpa [ZMod.card] using hc₁_dense
    | @succ m hm ih =>
      intro hmb
      have hm_le_b : m ≤ b := by omega
      let S_prev : Finset (Fin b) := Finset.univ.filter fun i : Fin b ↦ i.1 < m
      let S_cur : Finset (Fin b) := Finset.univ.filter fun i : Fin b ↦ i.1 < m + 1
      let n_prev : ℕ := ∏ i ∈ S_prev, q i
      let n_cur : ℕ := ∏ i ∈ S_cur, q i
      let q_m : ℕ := q ⟨m, hmb⟩
      obtain ⟨c_prev, hc_prev_dense, hc_prev_ap⟩ := ih hm_le_b
      change 1 - (1 - (2 : ℝ) ^ (-(m : ℤ))) * ε ≤
          ((Finset.univ.filter fun x : Fin n_prev ↦ c_prev (x : ZMod n_prev) = 2).card : ℝ) /
            (n_prev : ℝ) at hc_prev_dense
      change ∀ (i : Fin 3) (a d : ZMod n_prev), d ≠ 0 →
          ((Finset.univ.filter fun u : Fin k ↦ c_prev (a + u.1 • d) = i).card : ℝ) ≤
            (1 - firstKeyDelta ε m) * (k : ℝ) at hc_prev_ap
      have hS_split : S_cur = insert ⟨m, hmb⟩ S_prev := by
        ext i; simp only [S_cur, S_prev, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]; omega
      have hnot_mem : ⟨m, hmb⟩ ∉ S_prev := by simp [S_prev]
      have hn_split : n_cur = n_prev * q_m := by
        dsimp only [n_cur, n_prev, q_m]; rw [hS_split, Finset.prod_insert hnot_mem, mul_comm]
      have hcop : n_prev.Coprime q_m := by
        refine Nat.Coprime.symm ((hq_prop ⟨m, hmb⟩).1.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
        obtain ⟨i, hiS, hqi⟩ := nat_prime_dvd_finset_prod (hq_prop ⟨m, hmb⟩).1 hdvd
        have hieq := (Nat.dvd_prime (hq_prop i).1).mp hqi |>.resolve_left
          (hq_prop ⟨m, hmb⟩).1.ne_one
        have hidx := congrArg Fin.val (hq_inj hieq.symm)
        simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
        dsimp at hidx
        omega
      have hn_prev_pos : 0 < n_prev := Finset.prod_pos fun i _ ↦ (hq_prop i).1.pos
      have : NeZero n_prev := ⟨hn_prev_pos.ne'⟩
      have : NeZero q_m := ⟨(hq_prop ⟨m, hmb⟩).1.ne_zero⟩
      have : NeZero n_cur := ⟨(Finset.prod_pos fun i _ ↦ (hq_prop i).1.pos).ne'⟩
      have hm1_ge2 : 2 ≤ m + 1 := by omega
      set ε_cur : ℝ := firstKeyEps ε (m + 1)
      set δ_cur : ℝ := firstKeyDelta ε (m + 1)
      set δ_prev : ℝ := firstKeyDelta ε m
      have hε_cur_pos : 0 < ε_cur := firstKeyEps_pos hε (m + 1)
      have hε_cur_le_pow : ε_cur ≤ ε / (2 : ℝ) ^ (m + 1) :=
        firstKeyEps_le_div_two_pow hε hε_100 hm1_ge2
      have hε_cur_cyc : ε_cur ≤ ε₀_cyc := by
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ m + 1) :
            2 ^ 1 ≤ 2 ^ (m + 1))
        have : ε / (2 : ℝ) ^ (m + 1) ≤ ε / 2 :=
          div_le_div_of_nonneg_left hε.le (by positivity) h2pow
        exact hε_cur_le_pow.trans (this.trans hε_cyc)
      have hδ_cur_eq : δ_cur = (2 : ℝ) ^ (-800 / ε_cur) := firstKeyDelta_eq_of_two_le hm1_ge2
      have hexp_cur : Real.exp (72 / ε_cur) ≤ (k : ℝ) := by
        have he4 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
          linarith [Real.exp_one_lt_d9, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        have he_pow : Real.exp (72 / ε_cur) = (Real.exp 1) ^ (72 / ε_cur) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        have h72 : Real.exp (72 / ε_cur) ≤ (δ_cur)⁻¹ := by
          calc Real.exp (72 / ε_cur) = (Real.exp 1) ^ (72 / ε_cur) := he_pow
            _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ (72 / ε_cur) :=
                Real.rpow_le_rpow (Real.exp_pos 1).le he4 (by positivity)
            _ = (2 : ℝ) ^ (144 / ε_cur) := by rw [← Real.rpow_mul zero_lt_two.le]; ring_nf
            _ ≤ (2 : ℝ) ^ (800 / ε_cur) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by
                  rw [div_le_div_iff_of_pos_right hε_cur_pos]; norm_num)
            _ = δ_cur⁻¹ := by
                rw [hδ_cur_eq, ← Real.rpow_neg zero_lt_two.le, neg_div, neg_neg]
        have htower_le : δ_cur⁻¹ ≤ tower (3 * b - 1) (ε⁻¹) :=
          (firstKeyDelta_inv_ge_and_le_tower hε hε_100 (m + 1) (by omega)).2.2.trans
            (tower_mono_left (by omega : 3 * (m + 1) - 1 ≤ 3 * b - 1) (ε⁻¹))
        have ht_le_k : tower (3 * b - 1) (ε⁻¹) ≤ (k : ℝ) :=
          (tower_mono_left (by omega : 3 * b - 1 ≤ 3 * b) (ε⁻¹)).trans hk_tower
        exact h72.trans (htower_le.trans ht_le_k)
      have hδ_cur_ub : (2 : ℝ) ^ (-800 / ε_cur) ≤ (2 : ℝ) ^ (-1000 : ℝ) := by
        have hbase := (firstKeyDelta_inv_ge_and_le_tower hε hε_100 (m + 1) (by omega)).1
        have h1600_ge : (160000 : ℝ) ≤ 1600 / ε := by rw [le_div_iff₀ hε]; linarith
        have h1000 : (2 : ℝ) ^ (1000 : ℝ) ≤ δ_cur⁻¹ :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hbase
        calc (2 : ℝ) ^ (-800 / ε_cur) = δ_cur := hδ_cur_eq.symm
          _ = (δ_cur⁻¹)⁻¹ := (inv_inv δ_cur).symm
          _ ≤ ((2 : ℝ) ^ (1000 : ℝ))⁻¹ := inv_anti₀ (by positivity) h1000
          _ = (2 : ℝ) ^ (-1000 : ℝ) := (Real.rpow_neg zero_lt_two.le 1000).symm
      obtain ⟨c_step, hc_step_dense, hc_step_ap⟩ := exists_prime_threeColoring_step h_cyc
        (hq_prop ⟨m, hmb⟩).1 hk240 (hq_prop ⟨m, hmb⟩).2.1 (hq_prop ⟨m, hmb⟩).2.2
        hε_cur_pos hε_cur_cyc hexp_cur hδ_cur_ub
      rw [← hδ_cur_eq] at hc_step_ap
      have hc1_ap_img : ∀ (a d : ZMod n_prev) (j : Fin 3), d ≠ 0 →
          δ_prev * (k : ℝ) ≤
            (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter
              (c_prev · ≠ j)).card : ℝ) := fun a d j hd ↦
        ap_image_filter_ne_ge_of_le c_prev (ap_injective_of_no_small_prime_factor
          (fun p hp hpd ↦ hprod_prime_ge S_prev p hp (by simpa [ZMod.card] using hpd)) a hd)
          j (hc_prev_ap j a d hd)
      have hc2_ap_img : ∀ (a d : ZMod q_m) (j : Fin 3), d ≠ 0 →
          δ_cur * (k : ℝ) ≤
            (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter
              (c_step · ≠ j)).card : ℝ) := fun a d j hd ↦
        ap_image_filter_ne_ge_of_le c_step (ap_injective_of_no_small_prime_factor
          (fun p hp hpd ↦ by
            rw [ZMod.card] at hpd
            rw [(Nat.dvd_prime (hq_prop ⟨m, hmb⟩).1).mp hpd |>.resolve_left hp.ne_one]
            exact hkq_all ⟨m, hmb⟩) a hd) j (hc_step_ap j a d hd)
      have hcard_prod_le : (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ≤
          (2 : ℝ) ^ (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ)) := by
        have hS_cur_card : S_cur.card = m + 1 := by
          let f : Fin (m + 1) → Fin b := fun r ↦ ⟨r.1, by omega⟩
          have hf : Function.Injective f := fun x y h ↦ by
            have hv : (f x).1 = (f y).1 := congrArg Fin.val h
            exact Fin.ext hv
          have hbij : S_cur = Finset.univ.image f := by
            ext i; simp only [S_cur, f, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]
            exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
          rw [hbij, Finset.card_image_of_injective Finset.univ hf, Finset.card_fin]
        have hle_prod : (n_cur : ℝ) ≤ (2 : ℝ) ^ (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ)) := by
          calc (n_cur : ℝ) = ∏ i ∈ S_cur, (q i : ℝ) := by dsimp only [n_cur]; push_cast; rfl
            _ ≤ ∏ _i ∈ S_cur, (2 : ℝ) ^ ((0.9 : ℝ) * k + 1) :=
                finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun i _ ↦ (hq_prop i).2.2
            _ = ((2 : ℝ) ^ ((0.9 : ℝ) * k + 1)) ^ S_cur.card := Finset.prod_const _
            _ = (2 : ℝ) ^ (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ)) := by
                rw [hS_cur_card, ← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le]
        simpa [Fintype.card_prod, ZMod.card, hn_split] using hle_prod
      have hbound : (3 : ℝ) * (2 : ℝ) ^ k * (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ^ 2 <
          ε_cur ^ (-(2 * δ_prev * (k : ℝ) / 3)) := by
        have h3_le : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
        have h2k_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        have hsq_le : (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ^ 2 ≤
            (2 : ℝ) ^ (2 * (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ))) := by
          calc (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ^ 2
              ≤ ((2 : ℝ) ^ (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ))) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hcard_prod_le 2
            _ = (2 : ℝ) ^ (2 * (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le]; ring_nf
        have hlhs_le : (3 : ℝ) * (2 : ℝ) ^ k * (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ^ 2 ≤
            (2 : ℝ) ^ (2 + (k : ℝ) + 2 * (((0.9 : ℝ) * k + 1) * ((m + 1 : ℕ) : ℝ))) := by
          calc (3 : ℝ) * (2 : ℝ) ^ k * (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) ^ 2
              ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (k : ℝ) *
                  (2 : ℝ) ^ (2 * (((0.9 : ℝ) * k + 1) * (m + 1 : ℕ))) := by
                rw [h2k_eq]
                exact mul_le_mul (mul_le_mul h3_le le_rfl (by positivity) (by positivity))
                  hsq_le (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 + (k : ℝ) + 2 * (((0.9 : ℝ) * k + 1) * ((m + 1 : ℕ) : ℝ))) := by
                rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, mul_assoc]
        have hrhs_eq : ε_cur ^ (-(2 * δ_prev * (k : ℝ) / 3)) =
            (2 : ℝ) ^ (20 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) / 3) := by
          rw [show ε_cur = (2 : ℝ) ^ (-10 * ((m + 1 : ℕ) : ℝ) / δ_prev) from
              by simpa [Nat.add_sub_cancel] using firstKeyEps_of_two_le hm1_ge2,
            ← Real.rpow_mul zero_lt_two.le]
          have hδ_ne : δ_prev ≠ 0 := (firstKeyDelta_pos ε m).ne'
          congr 1; field_simp; ring
        have hexp_lt : 2 + (k : ℝ) + 2 * (((0.9 : ℝ) * k + 1) * ((m + 1 : ℕ) : ℝ)) <
            20 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) / 3 := by
          have hm1_r : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1_ge2
          have hk_r : (240 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk240
          nlinarith
        rw [hrhs_eq]
        exact hlhs_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt)
      set ρ_prev : ℝ := (1 - (2 : ℝ) ^ (-(m : ℤ))) * ε
      have hρ_le1 : ρ_prev ≤ 1 := by
        have h1 : 1 - (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
          have hzp : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos zero_lt_two _
          linarith
        nlinarith
      have hε_cur_le1 : ε_cur ≤ 1 := by
        have h1_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.one_le_pow (m + 1) 2 (by norm_num)
        exact hε_cur_le_pow.trans (div_le_one_of_le₀ (by linarith) (by positivity))
      have hδ_prev_0 : 0 < δ_prev := firstKeyDelta_pos ε m
      have hδ_prev_1 : δ_prev ≤ 1 := by
        have hbase_m := (firstKeyDelta_inv_ge_and_le_tower hε hε_100 m (by omega)).1
        have hge1 : (1 : ℝ) ≤ δ_prev⁻¹ :=
          (Real.one_le_rpow one_le_two (by positivity)).trans hbase_m
        have hle := inv_le_one_of_one_le₀ hge1
        rwa [inv_inv] at hle
      have hδ_cur_0 : 0 < δ_cur := firstKeyDelta_pos ε (m + 1)
      have hc_prev_dense' : 1 - ρ_prev ≤
          ((Finset.univ.filter fun x : ZMod n_prev ↦ c_prev x = 2).card : ℝ) /
            (Fintype.card (ZMod n_prev) : ℝ) := by
        rw [← card_fin_cast_zmod_filter_eq c_prev 2, ZMod.card]
        exact hc_prev_dense
      obtain ⟨c_prod, hc_prod_dense, hc_prod_ap⟩ :=
        shiftedProduct_discrepancy_coloring_filter (by decide : 1 ≤ 3) hk1 hρ_le1 hε_cur_pos
          hε_cur_le1 hδ_prev_0 hδ_prev_1 hδ_cur_0 c_prev c_step hc1_ap_img hc2_ap_img
          hc_prev_dense' (by simpa using hc_step_dense) hbound
      have hdense_step : 1 - (1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * ε ≤
          ((Finset.univ.filter fun z : ZMod n_prev × ZMod q_m ↦ c_prod z = 2).card : ℝ) /
            (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) := by
        have hpow_m : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
            (2 : ℝ) ^ (-(m : ℤ)) - 1 / (2 : ℝ) ^ (m + 1) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ, ← one_div, ← one_div]
          ring
        have hρ_nn : 0 ≤ ρ_prev := by
          have hzp : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
          exact mul_nonneg (by linarith) hε.le
        have hcombine : ρ_prev + ε_cur - ρ_prev * ε_cur ≤
            (1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * ε := by
          have heq : (1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * ε =
              ρ_prev + ε / (2 : ℝ) ^ (m + 1) := by
            rw [hpow_m]; dsimp only [ρ_prev]; ring
          rw [heq]; nlinarith [mul_nonneg hρ_nn hε_cur_pos.le]
        have h_prod_ge : 1 - (ρ_prev + ε_cur - ρ_prev * ε_cur) ≤
            ((Finset.univ.filter fun z : ZMod n_prev × ZMod q_m ↦ c_prod z = 2).card : ℝ) /
              (Fintype.card (ZMod n_prev × ZMod q_m) : ℝ) := hc_prod_dense
        linarith
      have hap_step : ∀ (i : Fin 3) (a d : ZMod n_prev × ZMod q_m), d ≠ 0 →
          ((Finset.univ.filter fun u : Fin k ↦ c_prod (a + u.1 • d) = i).card : ℝ) ≤
            (1 - δ_cur) * (k : ℝ) := fun i a d hd ↦ by
        have hmin_eq : min (δ_prev / 3) δ_cur = δ_cur := min_eq_right
          (by simpa [Nat.add_sub_cancel] using firstKeyDelta_le_prev_div_three hε hε_100 hm1_ge2)
        have hap_ge := hc_prod_ap a d i hd
        rw [hmin_eq] at hap_ge
        exact ap_filter_eq_le_of_image_ne_ge c_prod
          (ap_injective_of_no_small_prime_factor (fun p hp hpd ↦ by
            rw [Fintype.card_prod, ZMod.card, ZMod.card, ← hn_split] at hpd
            exact hprod_prime_ge S_cur p hp hpd) a hd) i hap_ge
      let e_cur : ZMod n_cur ≃+ ZMod n_prev × ZMod q_m :=
        ((ZMod.ringEquivCongr hn_split).trans (ZMod.chineseRemainder hcop)).toAddEquiv
      obtain ⟨c_cur, hc_cur_dense, hc_cur_ap⟩ :=
        exists_coloring_of_addEquiv e_cur c_prod hdense_step hap_step
      refine ⟨c_cur, ?_, hc_cur_ap⟩
      rw [card_fin_cast_zmod_filter_eq c_cur 2]
      rw [ZMod.card] at hc_cur_dense
      exact hc_cur_dense
  intro j hj1 hjb
  obtain ⟨c, hdense, hap⟩ := hstrong j hj1 hjb
  have h1_le : 1 - ε ≤ 1 - (1 - (2 : ℝ) ^ (-(j : ℤ))) * ε := by
    have hzp : 0 < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos zero_lt_two _
    nlinarith [hε.le, hzp]
  exact ⟨c, ⟨2, h1_le.trans hdense⟩, hap⟩

end FirstKey

/-! ### 4. Super-exponential bound for 3 colors and `r ≥ 3` growth -/

section SuperExp

private lemma six_mul_succ_le_tower {m : ℕ} (hm : 1 ≤ m) :
    6 * ((m : ℝ) + 1) ≤ tower m 100 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [tower_succ, tower_zero]
    exact_mod_cast (show 6 * (1 + 1) ≤ 2 ^ 100 from by norm_num)
  | succ m hm ih =>
    have h4 : 4 ≤ tower m 100 :=
      (by norm_num : (4 : ℝ) ≤ 100).trans (le_tower m 100)
    have h3 : 3 * tower m 100 ≤ (2 : ℝ) ^ (tower m 100) := rpow_two_ge_three_mul h4
    rw [tower_succ]; push_cast at ih ⊢; linarith

/-- **Super-exponential `k`-AP-free 3-coloring (cyclic group form)**: for all
sufficiently large `k`, there exists `N ≥ 2 ^ (k * logStar k / 4)` and a `k`-AP-free 3-coloring
of `ZMod N`. -/
theorem exists_isKAPFreeColoring_three_superexp :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ N : ℕ, (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) ≤ (N : ℝ) ∧
        ∃ c : ZMod N → Fin 3, IsKAPFreeColoring k c := by
  obtain ⟨ε₀, hε₀, hfirst⟩ := firstKey_threeColoring
  let ε : ℝ := min ε₀ (1 / 100)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε100 : ε ≤ 1 / 100 := min_le_right _ _
  obtain ⟨K₁, hK₁⟩ := exists_logStar_bound_for_superexp ε
  obtain ⟨K₂, hK₂⟩ := exists_primes_in_dyadic_two_pow
  refine ⟨max (max K₁ K₂) 2, le_max_right _ _, fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_ge2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hb1, htower, h09⟩ := hK₁ k hk1
  set b : ℕ := ⌊(logStar k : ℝ) / 3.5⌋₊
  have hb_le_logk : (b : ℝ) ≤ Real.log (k : ℝ) := by
    have h100_inv : (100 : ℝ) ≤ ε⁻¹ := (one_div ε).symm ▸ (le_div_iff₀ hε).mpr (by linarith)
    have ht_100 : tower (3 * b) 100 ≤ (k : ℝ) :=
      (tower_mono_right (3 * b) h100_inv).trans htower
    have h3b_1 : 1 ≤ 3 * b - 1 := by omega
    have h6_le : 6 * (((3 * b - 1 : ℕ) : ℝ) + 1) ≤ tower (3 * b - 1) 100 :=
      six_mul_succ_le_tower h3b_1
    have hlog_pow : tower (3 * b - 1) 100 * Real.log 2 ≤ Real.log (k : ℝ) := by
      rw [← Real.log_rpow zero_lt_two, ← tower_succ, show 3 * b - 1 + 1 = 3 * b by omega]
      exact Real.log_le_log (tower_pos_of_pos (by norm_num)) ht_100
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3b_cast : ((3 * b - 1 : ℕ) : ℝ) + 1 = 3 * (b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * b)]; push_cast; ring
    rw [h3b_cast] at h6_le
    nlinarith
  obtain ⟨S, hScard, hSprop⟩ := hK₂ k hk2 b hb_le_logk
  let e : Fin b ≃ S := (Fin.castOrderIso hScard.symm).toEquiv.trans S.equivFin.symm
  let q : Fin b → ℕ := fun i ↦ (e i).1
  have hq_inj : Function.Injective q := Subtype.val_injective.comp e.injective
  have hq_prop : ∀ i, (q i).Prime ∧ (2 : ℝ) ^ ((0.9 : ℝ) * k) ≤ (q i : ℝ) ∧
      (q i : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1) := fun i ↦ hSprop (q i) (e i).2
  have hfilt_univ : (Finset.univ.filter fun i : Fin b ↦ i.1 < b) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ i.isLt
  let N : ℕ := ∏ i : Fin b, q i
  obtain ⟨c, _, hc_ap⟩ := hfirst ε hε (min_le_left _ _)
    b hb1 k q htower hq_inj hq_prop b hb1 le_rfl
  have hN_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < b), q i) = N := by
    rw [hfilt_univ]
  let eN : ZMod N ≃+ ZMod (∏ i ∈ Finset.univ.filter (fun i : Fin b ↦ i.1 < b), q i) :=
    (ZMod.ringEquivCongr hN_eq.symm).toAddEquiv
  refine ⟨N, ?_, c ∘ eN, fun i a d hd ↦ ?_⟩
  · have hN_ge : ((2 : ℝ) ^ ((0.9 : ℝ) * k)) ^ b ≤ (N : ℝ) := calc
      ((2 : ℝ) ^ ((0.9 : ℝ) * k)) ^ b = ∏ _i : Fin b, (2 : ℝ) ^ ((0.9 : ℝ) * k) := by
            rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i : Fin b, (q i : ℝ) := finset_prod_le_prod_nonneg
            (fun _ _ ↦ by positivity) fun i _ ↦ (hq_prop i).2.1
      _ = (N : ℝ) := by dsimp only [N]; push_cast; rfl
    have hexp_le : (k : ℝ) * (logStar k : ℝ) / 4 ≤ (0.9 : ℝ) * k * b := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (k : ℝ) * (logStar k : ℝ) / 4 = (k : ℝ) * ((logStar k : ℝ) / 4) := by ring
        _ ≤ (k : ℝ) * (0.9 * (b : ℝ)) := mul_le_mul_of_nonneg_left h09 hk_nn
        _ = (0.9 : ℝ) * k * b := by ring
    calc (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4)
        ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k * b) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = ((2 : ℝ) ^ ((0.9 : ℝ) * k)) ^ b := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le]
      _ ≤ (N : ℝ) := hN_ge
  · by_contra hmono; push Not at hmono
    have hed : eN d ≠ 0 := fun h0 ↦ hd (eN.injective (by simpa using h0))
    have hmono' : ∀ u : Fin k, c (eN a + u.1 • eN d) = i := fun u ↦ by
      have h_eq : eN (a + u.1 • d) = eN a + u.1 • eN d := by rw [map_add, map_nsmul]
      rw [← h_eq]
      exact hmono u
    have hcard_k : (Finset.univ.filter fun u : Fin k ↦ c (eN a + u.1 • eN d) = i).card = k := by
      rw [Finset.filter_eq_self.mpr fun u _ ↦ hmono' u, Finset.card_univ, Fintype.card_fin]
    have hle := hc_ap i (eN a) (eN d) hed
    rw [hcard_k] at hle
    have hδ_pos := firstKeyDelta_pos ε b
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith

/-- **Super-exponential lower bound on `w(k; 3)`**: for all sufficiently
large `k`, `2 ^ (k * logStar k / 4) < w(k; 3)`. -/
theorem vanDerWaerden_three_gt_superexp :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) < (Nat.vanDerWaerden 3 k : ℝ) := by
  obtain ⟨k₀, hk₀, hcol⟩ := exists_isKAPFreeColoring_three_superexp
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨N, hN_lb, c, hc⟩ := hcol k hk
  exact lt_of_le_of_lt hN_lb
    (by exact_mod_cast lt_vanDerWaerden_of_isKAPFreeColoring_zmod (by omega : 2 ≤ k) hc)

/-- **Super-exponential growth of `w(k; r)` for `r ≥ 3` colors**: for every `r ≥ 3`,
`w(k; r) ^ (1 / k) → ∞` as `k → ∞`. -/
theorem tendsto_vanDerWaerden_rpow_inv_atTop :
    ∀ r : ℕ, 3 ≤ r →
      Tendsto (fun k : ℕ ↦ (Nat.vanDerWaerden r k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  intro r hr
  obtain ⟨k₀, _, hsuper⟩ := vanDerWaerden_three_gt_superexp
  have hlogStar_tend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((logStar k : ℝ) / 4)) atTop atTop := by
    have heq : (fun k : ℕ ↦ (2 : ℝ) ^ ((logStar k : ℝ) / 4)) =
        fun k : ℕ ↦ Real.exp (Real.log 2 * ((logStar k : ℝ) / 4)) := by
      ext k; rw [Real.rpow_def_of_pos zero_lt_two]
    rw [heq]
    refine Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (Real.log_pos one_lt_two) ?_)
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := forall_exists_lt_logStar (4 * ⌈max B 0⌉₊)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : (4 * ⌈max B 0⌉₊ : ℝ) < (logStar k : ℝ) := by exact_mod_cast hK k hk
    have h2 : B ≤ (⌈max B 0⌉₊ : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    linarith
  refine tendsto_atTop_mono' atTop ?_ hlogStar_tend
  filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hvdw_le : (Nat.vanDerWaerden 3 k : ℝ) ≤ (Nat.vanDerWaerden r k : ℝ) := by
    exact_mod_cast Nat.vanDerWaerden_mono_left (by omega : 1 ≤ 3) hr k
  have hlt : (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) ≤ (Nat.vanDerWaerden r k : ℝ) :=
    (hsuper k hk0).le.trans hvdw_le
  have hrpow := Real.rpow_le_rpow (by positivity) hlt (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  calc (2 : ℝ) ^ ((logStar k : ℝ) / 4)
      = ((2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4)) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_mul zero_lt_two.le]; congr 1; field_simp
    _ ≤ (Nat.vanDerWaerden r k : ℝ) ^ (1 / (k : ℝ)) := hrpow

end SuperExp

end Papers.arxiv_2606_02541
