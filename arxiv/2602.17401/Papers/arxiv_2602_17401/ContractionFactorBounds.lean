module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_17401.ContractionFactor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform Numerical Bound `F(c) < 2.88` for `c ≥ 17`

This module formalizes the proof of Corollary `\ref{cor:288}` in Mohamed Omar's note
(`arXiv:2602.17401v2`, `main__8_.tex`, lines 80–82 and 176–198), showing that `F(c) < 2.88` for
all real `c ≥ 17`. All results are proved unconditionally under standard Lean axioms.

The proof splits at `c = 18`:

* On `[17, 18]`, evaluating the infimum at `t = 48` yields the upper bound
  `H(c) = (48!)^{1/48} 15^{c/48} / c`, whose logarithmic derivative `\log(15)/48 - 1/c` changes
  sign at `48 / \log 15 \in (17, 18)`, reducing the bound to the endpoint evaluations
  `H(17) = 2.876558...` and `H(18) = 2.874428...`.
* On `[18, ∞)`, choosing `t = \lfloor 3 c \rfloor ≥ 54` and applying Robbins' Stirling upper bound
  separates the estimate into the main factor `q(u) = (u / e) 15^{1/u}` (increasing for
  `u > \log 15`) evaluated at `x = t / c \in [53/18, 3]` and the remainder factor
  `R(u) = (2 \pi u)^{1/(2u)} \exp(1/(12 u^2))` (decreasing for `u ≥ 1`) evaluated at `t ≥ 54`,
  giving `F(c) ≤ q(3) R(54) = 2.872769... < 2.88`.

## Main declarations

* `Papers.arxiv_2602_17401.fortyEightBlockBound`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_def`,
  `Papers.arxiv_2602_17401.contractionFactor_le_fortyEightBlockBound`: the `t = 48` bound `H(c)`.
* `Papers.arxiv_2602_17401.hasDerivAt_log_fortyEightBlockBound`,
  `Papers.arxiv_2602_17401.deriv_log_fortyEightBlockBound`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_antitoneOn`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_monotoneOn`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_le_max_endpoints`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_seventeen_bounds`,
  `Papers.arxiv_2602_17401.fortyEightBlockBound_eighteen_bounds`,
  `Papers.arxiv_2602_17401.contractionFactor_lt_two_point_eight_eight_of_le_eighteen`:
  unimodality of `H(c)` on `[17, 18]`, endpoint estimates, and `F(c) < 2.88` on `[17, 18]`.
* `Papers.arxiv_2602_17401.stirlingMainFactor`,
  `Papers.arxiv_2602_17401.stirlingMainFactor_def`,
  `Papers.arxiv_2602_17401.stirlingRemFactor`,
  `Papers.arxiv_2602_17401.stirlingRemFactor_def`,
  `Papers.arxiv_2602_17401.contractionFactor_le_stirlingMainFactor_mul_stirlingRemFactor`:
  factorized Stirling upper bound `F(c) ≤ q(t / c) R(t)`.
* `Papers.arxiv_2602_17401.hasDerivAt_log_stirlingMainFactor`,
  `Papers.arxiv_2602_17401.deriv_log_stirlingMainFactor`,
  `Papers.arxiv_2602_17401.stirlingMainFactor_monotoneOn`,
  `Papers.arxiv_2602_17401.hasDerivAt_log_stirlingRemFactor`,
  `Papers.arxiv_2602_17401.deriv_log_stirlingRemFactor`,
  `Papers.arxiv_2602_17401.deriv_log_stirlingRemFactor_neg`,
  `Papers.arxiv_2602_17401.stirlingRemFactor_antitoneOn`,
  `Papers.arxiv_2602_17401.stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds`,
  `Papers.arxiv_2602_17401.contractionFactor_lt_two_point_eight_eight_of_eighteen_le`:
  monotonicity of `q` and `R`, evaluation of `q(3) R(54)`, and `F(c) < 2.88` for `c ≥ 18`.
* `Papers.arxiv_2602_17401.contractionFactor_lt_two_point_eight_eight`,
  `Papers.arxiv_2602_17401.contractionFactor_seventeen_lt`: uniform bound `F(c) < 2.88` for
  all real `c ≥ 17` and at `c = 17`.

## Source correspondence

* Statement of Corollary `\ref{cor:288}` (`main__8_.tex`, lines 80–82):
  `contractionFactor_lt_two_point_eight_eight`, `contractionFactor_seventeen_lt`.
* Interval `17 ≤ c ≤ 18` via `H(c)` at `t = 48` (`main__8_.tex`, line 177):
  `fortyEightBlockBound`, `contractionFactor_le_fortyEightBlockBound`,
  `hasDerivAt_log_fortyEightBlockBound`, `deriv_log_fortyEightBlockBound`,
  `fortyEightBlockBound_antitoneOn`, `fortyEightBlockBound_monotoneOn`,
  `fortyEightBlockBound_le_max_endpoints`, `fortyEightBlockBound_seventeen_bounds`,
  `fortyEightBlockBound_eighteen_bounds`,
  `contractionFactor_lt_two_point_eight_eight_of_le_eighteen`.
* Interval `18 ≤ c` via `t = \lfloor 3 c \rfloor`, `q(u)`, and `R(u)` (`main__8_.tex`,
  lines 179–197): `stirlingMainFactor`, `stirlingRemFactor`,
  `contractionFactor_le_stirlingMainFactor_mul_stirlingRemFactor`,
  `hasDerivAt_log_stirlingMainFactor`, `deriv_log_stirlingMainFactor`,
  `stirlingMainFactor_monotoneOn`, `hasDerivAt_log_stirlingRemFactor`,
  `deriv_log_stirlingRemFactor`, `deriv_log_stirlingRemFactor_neg`,
  `stirlingRemFactor_antitoneOn`,
  `stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds`,
  `contractionFactor_lt_two_point_eight_eight_of_eighteen_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

open scoped Topology

/-! ### Auxiliary logarithm bounds -/

private theorem log_fifteen_eq : Real.log 15 = Real.log 3 + Real.log 5 := by
  have h15 : (15 : ℝ) = 3 * 5 := by norm_num
  rw [h15, Real.log_mul (by norm_num) (by norm_num)]

private theorem log_fifteen_gt : (2.70805 : ℝ) < Real.log 15 := by
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  rw [log_fifteen_eq]
  linarith

private theorem log_fifteen_lt : Real.log 15 < (2.70806 : ℝ) := by
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [log_fifteen_eq]
  linarith

private theorem seventeen_lt_fortyEight_div_log_fifteen : (17 : ℝ) < 48 / Real.log 15 := by
  have hpos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hpos]
  have hlt := log_fifteen_lt
  linarith

private theorem fortyEight_div_log_fifteen_lt_eighteen : 48 / Real.log 15 < (18 : ℝ) := by
  have hpos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hpos]
  have hgt := log_fifteen_gt
  linarith

/-! ### Interval `17 ≤ c ≤ 18` via the `t = 48` bound `H(c)` -/

/-- The `t = 48` block-contraction upper bound `H(c) = (48!)^{1/48} 15^{c/48} / c`. -/
noncomputable def fortyEightBlockBound (c : ℝ) : ℝ :=
  (((48 : ℕ).factorial : ℝ) ^ (1 / (48 : ℝ)) * (15 : ℝ) ^ (c / (48 : ℝ))) / c

/-- Explicit formula for `fortyEightBlockBound`. -/
theorem fortyEightBlockBound_def (c : ℝ) :
    fortyEightBlockBound c =
      (((48 : ℕ).factorial : ℝ) ^ (1 / (48 : ℝ)) * (15 : ℝ) ^ (c / (48 : ℝ))) / c := by
  rfl

private theorem fortyEightBlockBound_pos {c : ℝ} (hc : 0 < c) : 0 < fortyEightBlockBound c := by
  rw [fortyEightBlockBound_def]
  positivity

private theorem log_fortyEightBlockBound {c : ℝ} (hc : 0 < c) :
    Real.log (fortyEightBlockBound c) =
      Real.log ((48 : ℕ).factorial : ℝ) / 48 + Real.log 15 / 48 * c - Real.log c := by
  rw [fortyEightBlockBound_def, Real.log_div (by positivity) hc.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by norm_num)]
  ring

/-- Evaluating the infimum defining `F(c)` at `t = 48` gives `F(c) ≤ H(c)` for all `c > 0`. -/
theorem contractionFactor_le_fortyEightBlockBound {c : ℝ} (hc : 0 < c) :
    contractionFactor c ≤ fortyEightBlockBound c := by
  rw [fortyEightBlockBound_def]
  simpa only [Nat.cast_ofNat] using contractionFactor_le_of_one_le hc (t := 48) (by norm_num)

/-- Exact derivative of `\log H(c)` for `c > 0`: `(\log H(c))' = \log(15) / 48 - 1 / c`. -/
theorem hasDerivAt_log_fortyEightBlockBound {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ Real.log (fortyEightBlockBound x)) (Real.log 15 / 48 - 1 / c) c := by
  let g : ℝ → ℝ := fun x ↦
    Real.log ((48 : ℕ).factorial : ℝ) / 48 + Real.log 15 / 48 * x - Real.log x
  have heq : (fun x : ℝ ↦ Real.log (fortyEightBlockBound x)) =ᶠ[𝓝 c] g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hc) fun x hx ↦ log_fortyEightBlockBound hx
  have hconst : HasDerivAt (fun _ : ℝ ↦ Real.log ((48 : ℕ).factorial : ℝ) / 48) 0 c :=
    hasDerivAt_const c _
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log 15 / 48 * x) (Real.log 15 / 48) c := by
    have h := (hasDerivAt_id' c).const_mul (Real.log 15 / 48)
    rwa [mul_one] at h
  have hlog : HasDerivAt Real.log c⁻¹ c := Real.hasDerivAt_log hc.ne'
  have hg : HasDerivAt g (0 + Real.log 15 / 48 - c⁻¹) c := (hconst.add hlin).sub hlog
  have hderiv : 0 + Real.log 15 / 48 - c⁻¹ = Real.log 15 / 48 - 1 / c := by
    rw [zero_add, one_div]
  rw [hderiv] at hg
  exact hg.congr_of_eventuallyEq heq

/-- Formula for `deriv (fun x ↦ Real.log (fortyEightBlockBound x)) c` when `c > 0`. -/
theorem deriv_log_fortyEightBlockBound {c : ℝ} (hc : 0 < c) :
    deriv (fun x : ℝ ↦ Real.log (fortyEightBlockBound x)) c = Real.log 15 / 48 - 1 / c :=
  (hasDerivAt_log_fortyEightBlockBound hc).deriv

/-- The `t = 48` upper bound `H(c)` is antitone on `[17, 48 / \log 15]`. -/
theorem fortyEightBlockBound_antitoneOn :
    AntitoneOn fortyEightBlockBound (Set.Icc 17 (48 / Real.log 15)) := by
  have hlog_anti :
      AntitoneOn (fun x : ℝ ↦ Real.log (fortyEightBlockBound x))
        (Set.Icc 17 (48 / Real.log 15)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_log_fortyEightBlockBound
        (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (17 : ℝ) (48 / Real.log 15) := interior_subset hx
      exact (hasDerivAt_log_fortyEightBlockBound
        (by linarith [hx'.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (17 : ℝ) (48 / Real.log 15) := interior_subset hx
      have hx_pos : 0 < x := by linarith [hx'.1]
      have hlog15_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
      rw [deriv_log_fortyEightBlockBound hx_pos, sub_nonpos, div_le_div_iff₀ (by norm_num) hx_pos]
      have hmul : x * Real.log 15 ≤ 48 := (le_div_iff₀ hlog15_pos).mp hx'.2
      linarith
  intro x hx y hy hxy
  have hx_pos : 0 < x := by linarith [hx.1]
  have hy_pos : 0 < y := by linarith [hy.1]
  exact (Real.log_le_log_iff (fortyEightBlockBound_pos hy_pos)
    (fortyEightBlockBound_pos hx_pos)).mp (hlog_anti hx hy hxy)

/-- The `t = 48` upper bound `H(c)` is monotone on `[48 / \log 15, 18]`. -/
theorem fortyEightBlockBound_monotoneOn :
    MonotoneOn fortyEightBlockBound (Set.Icc (48 / Real.log 15) 18) := by
  have hcrit_pos : (0 : ℝ) < 48 / Real.log 15 :=
    (by norm_num : (0 : ℝ) < 17).trans seventeen_lt_fortyEight_div_log_fifteen
  have hlog_mono :
      MonotoneOn (fun x : ℝ ↦ Real.log (fortyEightBlockBound x))
        (Set.Icc (48 / Real.log 15) 18) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_log_fortyEightBlockBound
        (hcrit_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (48 / Real.log 15) 18 := interior_subset hx
      exact (hasDerivAt_log_fortyEightBlockBound
        (hcrit_pos.trans_le hx'.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (48 / Real.log 15) 18 := interior_subset hx
      have hx_pos : 0 < x := hcrit_pos.trans_le hx'.1
      have hlog15_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
      rw [deriv_log_fortyEightBlockBound hx_pos, sub_nonneg, div_le_div_iff₀ hx_pos (by norm_num)]
      have hmul : 48 ≤ x * Real.log 15 := (div_le_iff₀ hlog15_pos).mp hx'.1
      linarith
  intro x hx y hy hxy
  have hx_pos : 0 < x := hcrit_pos.trans_le hx.1
  have hy_pos : 0 < y := hcrit_pos.trans_le hy.1
  exact (Real.log_le_log_iff (fortyEightBlockBound_pos hx_pos)
    (fortyEightBlockBound_pos hy_pos)).mp (hlog_mono hx hy hxy)

/-- On `[17, 18]`, the maximum of `H(c)` is attained at one of the endpoints `17` or `18`. -/
theorem fortyEightBlockBound_le_max_endpoints {c : ℝ} (hc1 : 17 ≤ c) (hc2 : c ≤ 18) :
    fortyEightBlockBound c ≤ max (fortyEightBlockBound 17) (fortyEightBlockBound 18) := by
  have h17 : (17 : ℝ) < 48 / Real.log 15 := seventeen_lt_fortyEight_div_log_fifteen
  have h18 : 48 / Real.log 15 < (18 : ℝ) := fortyEight_div_log_fifteen_lt_eighteen
  rcases le_total c (48 / Real.log 15) with hle | hge
  · exact (fortyEightBlockBound_antitoneOn ⟨le_rfl, h17.le⟩ ⟨hc1, hle⟩ hc1).trans (le_max_left _ _)
  · exact (fortyEightBlockBound_monotoneOn ⟨hge, hc2⟩ ⟨h18.le, le_rfl⟩ hc2).trans
      (le_max_right _ _)

private theorem fortyEightBlockBound_nat_pow_fortyEight (n : ℕ) :
    fortyEightBlockBound (n : ℝ) ^ (48 : ℕ) =
      ((48 : ℕ).factorial : ℝ) * (15 : ℝ) ^ n / (n : ℝ) ^ (48 : ℕ) := by
  rw [fortyEightBlockBound_def, div_pow, mul_pow]
  have hfac :
      (((48 : ℕ).factorial : ℝ) ^ (1 / (48 : ℝ))) ^ (48 : ℕ) = ((48 : ℕ).factorial : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h15 : ((15 : ℝ) ^ ((n : ℝ) / (48 : ℝ))) ^ (48 : ℕ) = (15 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (n : ℝ) / (48 : ℝ) * (48 : ℕ) = (n : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hfac, h15]

private theorem factorial_fortyEight_eq :
    (48 : ℕ).factorial =
      12413915592536072670862289047373375038521486354677760000000000 := by
  decide

private theorem nat_div_million_lt_fortyEightBlockBound {n a : ℕ} (hn : 0 < n)
    (hnat : a ^ 48 * n ^ 48 < (48 : ℕ).factorial * 15 ^ n * 1000000 ^ 48) :
    (a : ℝ) / 1000000 < fortyEightBlockBound (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpos : 0 < fortyEightBlockBound (n : ℝ) := fortyEightBlockBound_pos hn_pos
  rw [← pow_lt_pow_iff_left₀ (by positivity) hpos.le (by norm_num : 48 ≠ 0),
    fortyEightBlockBound_nat_pow_fortyEight n, lt_div_iff₀ (by positivity), div_pow,
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact_mod_cast hnat

private theorem fortyEightBlockBound_lt_nat_div_million {n a : ℕ} (hn : 0 < n)
    (hnat : (48 : ℕ).factorial * 15 ^ n * 1000000 ^ 48 < a ^ 48 * n ^ 48) :
    fortyEightBlockBound (n : ℝ) < (a : ℝ) / 1000000 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpos : 0 < fortyEightBlockBound (n : ℝ) := fortyEightBlockBound_pos hn_pos
  rw [← pow_lt_pow_iff_left₀ hpos.le (by positivity) (by norm_num : 48 ≠ 0),
    fortyEightBlockBound_nat_pow_fortyEight n, div_lt_iff₀ (by positivity), div_pow,
    div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  exact_mod_cast hnat

/-- Six-decimal enclosure of the left endpoint evaluation: `2.876558 < H(17) < 2.876559`. -/
theorem fortyEightBlockBound_seventeen_bounds :
    2.876558 < fortyEightBlockBound 17 ∧ fortyEightBlockBound 17 < 2.876559 := by
  constructor
  · have hnat :
        2876558 ^ 48 * 17 ^ 48 < (48 : ℕ).factorial * 15 ^ 17 * 1000000 ^ 48 := by
      rw [factorial_fortyEight_eq]
      decide
    have h := nat_div_million_lt_fortyEightBlockBound (n := 17) (a := 2876558) (by norm_num) hnat
    norm_num at h ⊢
    exact h
  · have hnat :
        (48 : ℕ).factorial * 15 ^ 17 * 1000000 ^ 48 < 2876559 ^ 48 * 17 ^ 48 := by
      rw [factorial_fortyEight_eq]
      decide
    have h := fortyEightBlockBound_lt_nat_div_million (n := 17) (a := 2876559) (by norm_num) hnat
    norm_num at h ⊢
    exact h

/-- Six-decimal enclosure of the right endpoint evaluation: `2.874428 < H(18) < 2.874429`. -/
theorem fortyEightBlockBound_eighteen_bounds :
    2.874428 < fortyEightBlockBound 18 ∧ fortyEightBlockBound 18 < 2.874429 := by
  constructor
  · have hnat :
        2874428 ^ 48 * 18 ^ 48 < (48 : ℕ).factorial * 15 ^ 18 * 1000000 ^ 48 := by
      rw [factorial_fortyEight_eq]
      decide
    have h := nat_div_million_lt_fortyEightBlockBound (n := 18) (a := 2874428) (by norm_num) hnat
    norm_num at h ⊢
    exact h
  · have hnat :
        (48 : ℕ).factorial * 15 ^ 18 * 1000000 ^ 48 < 2874429 ^ 48 * 18 ^ 48 := by
      rw [factorial_fortyEight_eq]
      decide
    have h := fortyEightBlockBound_lt_nat_div_million (n := 18) (a := 2874429) (by norm_num) hnat
    norm_num at h ⊢
    exact h

/-- Uniform bound `F(c) < 2.88` throughout the interval `17 ≤ c ≤ 18`. -/
theorem contractionFactor_lt_two_point_eight_eight_of_le_eighteen {c : ℝ}
    (hc1 : 17 ≤ c) (hc2 : c ≤ 18) : contractionFactor c < 2.88 := by
  have hc_pos : 0 < c := by linarith
  have h17 : fortyEightBlockBound 17 < 2.88 := by
    linarith [fortyEightBlockBound_seventeen_bounds.2]
  have h18 : fortyEightBlockBound 18 < 2.88 := by
    linarith [fortyEightBlockBound_eighteen_bounds.2]
  calc
    contractionFactor c ≤ fortyEightBlockBound c := contractionFactor_le_fortyEightBlockBound hc_pos
    _ ≤ max (fortyEightBlockBound 17) (fortyEightBlockBound 18) :=
      fortyEightBlockBound_le_max_endpoints hc1 hc2
    _ < 2.88 := max_lt h17 h18

/-! ### Interval `18 ≤ c` via `q(u)` and `R(u)` -/

/-- The leading Stirling factor `q(u) = (u / e) 15^{1/u}`. -/
noncomputable def stirlingMainFactor (u : ℝ) : ℝ :=
  (u / Real.exp 1) * ((15 : ℝ) ^ (1 / u))

/-- Explicit formula for `stirlingMainFactor`. -/
theorem stirlingMainFactor_def (u : ℝ) :
    stirlingMainFactor u = (u / Real.exp 1) * ((15 : ℝ) ^ (1 / u)) := by
  rfl

/-- The Stirling remainder factor `R(u) = (2 \pi u)^{1 / (2 u)} \exp(1 / (12 u^2))`. -/
noncomputable def stirlingRemFactor (u : ℝ) : ℝ :=
  ((2 * Real.pi * u) ^ (1 / (2 * u))) * Real.exp (1 / (12 * u ^ 2))

/-- Explicit formula for `stirlingRemFactor`. -/
theorem stirlingRemFactor_def (u : ℝ) :
    stirlingRemFactor u = ((2 * Real.pi * u) ^ (1 / (2 * u))) * Real.exp (1 / (12 * u ^ 2)) := by
  rfl

private theorem stirlingMainFactor_pos {u : ℝ} (hu : 0 < u) : 0 < stirlingMainFactor u := by
  rw [stirlingMainFactor_def]
  positivity

private theorem stirlingRemFactor_pos {u : ℝ} (hu : 0 < u) : 0 < stirlingRemFactor u := by
  rw [stirlingRemFactor_def]
  positivity

private theorem log_stirlingMainFactor {u : ℝ} (hu : 0 < u) :
    Real.log (stirlingMainFactor u) = Real.log u - 1 + Real.log 15 / u := by
  rw [stirlingMainFactor_def, Real.log_mul (by positivity) (by positivity),
    Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow (by norm_num)]
  ring

private theorem log_stirlingRemFactor {u : ℝ} (hu : 0 < u) :
    Real.log (stirlingRemFactor u) =
      Real.log (2 * Real.pi * u) / (2 * u) + 1 / (12 * u ^ 2) := by
  rw [stirlingRemFactor_def, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_exp]
  ring

/-- Factorized Robbins' Stirling upper bound `F(c) ≤ q(t / c) R(t)` for every `c > 0` and
every integer `t ≥ 1`. -/
theorem contractionFactor_le_stirlingMainFactor_mul_stirlingRemFactor {c : ℝ} (hc : 0 < c)
    {t : ℕ} (ht : 1 ≤ t) :
    contractionFactor c ≤ stirlingMainFactor ((t : ℝ) / c) * stirlingRemFactor (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  calc
    contractionFactor c ≤
        (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c :=
      contractionFactor_le_of_one_le hc ht
    _ ≤ ((((t : ℝ) / Real.exp 1) *
            ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
            Real.exp (1 / (12 * (t : ℝ) ^ 2))) *
          ((15 : ℝ) ^ (c / (t : ℝ)))) / c := by
      gcongr
      exact factorial_rpow_inv_le ht
    _ = stirlingMainFactor ((t : ℝ) / c) * stirlingRemFactor (t : ℝ) := by
      rw [stirlingMainFactor_def, stirlingRemFactor_def]
      have hdiv : 1 / ((t : ℝ) / c) = c / (t : ℝ) := by
        field_simp [hc.ne', ht_pos.ne']
      rw [hdiv]
      ring

/-- Exact derivative of `\log q(u)` for `u > 0`: `(\log q(u))' = (u - \log 15) / u^2`. -/
theorem hasDerivAt_log_stirlingMainFactor {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ Real.log (stirlingMainFactor x)) ((u - Real.log 15) / u ^ 2) u := by
  let g : ℝ → ℝ := fun x ↦ Real.log x - 1 + Real.log 15 / x
  have heq : (fun x : ℝ ↦ Real.log (stirlingMainFactor x)) =ᶠ[𝓝 u] g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x hx ↦ log_stirlingMainFactor hx
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x - 1) u⁻¹ u := by
    have h := (Real.hasDerivAt_log hu.ne').sub (hasDerivAt_const u (1 : ℝ))
    rwa [sub_zero] at h
  have hinv : HasDerivAt (fun x : ℝ ↦ Real.log 15 / x) (-(Real.log 15) / u ^ 2) u := by
    have h := (hasDerivAt_const u (Real.log 15)).div (hasDerivAt_id' u) hu.ne'
    rwa [zero_mul, mul_one, zero_sub] at h
  have hg : HasDerivAt g (u⁻¹ + -(Real.log 15) / u ^ 2) u := hlog.add hinv
  have hderiv : u⁻¹ + -(Real.log 15) / u ^ 2 = (u - Real.log 15) / u ^ 2 := by
    field_simp [hu.ne']
    ring
  rw [hderiv] at hg
  exact hg.congr_of_eventuallyEq heq

/-- Formula for `deriv (fun x ↦ Real.log (stirlingMainFactor x)) u` when `u > 0`. -/
theorem deriv_log_stirlingMainFactor {u : ℝ} (hu : 0 < u) :
    deriv (fun x : ℝ ↦ Real.log (stirlingMainFactor x)) u = (u - Real.log 15) / u ^ 2 :=
  (hasDerivAt_log_stirlingMainFactor hu).deriv

/-- The main Stirling factor `q(u)` is monotone on `(\log 15, ∞)`. -/
theorem stirlingMainFactor_monotoneOn :
    MonotoneOn stirlingMainFactor (Set.Ioi (Real.log 15)) := by
  have hlog15_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hlog_mono :
      MonotoneOn (fun x : ℝ ↦ Real.log (stirlingMainFactor x)) (Set.Ioi (Real.log 15)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_log_stirlingMainFactor
        (hlog15_pos.trans hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : Real.log 15 < x := interior_subset hx
      exact (hasDerivAt_log_stirlingMainFactor
        (hlog15_pos.trans hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : Real.log 15 < x := interior_subset hx
      have hx_pos : 0 < x := hlog15_pos.trans hx'
      rw [deriv_log_stirlingMainFactor hx_pos]
      exact div_nonneg (sub_nonneg.mpr hx'.le) (sq_nonneg x)
  intro x hx y hy hxy
  have hx_pos : 0 < x := hlog15_pos.trans hx
  have hy_pos : 0 < y := hlog15_pos.trans hy
  exact (Real.log_le_log_iff (stirlingMainFactor_pos hx_pos)
    (stirlingMainFactor_pos hy_pos)).mp (hlog_mono hx hy hxy)

/-- Exact derivative of `\log R(u)` for `u > 0`:
`(\log R(u))' = (1 - \log(2 \pi u)) / (2 u^2) - 1 / (6 u^3)`. -/
theorem hasDerivAt_log_stirlingRemFactor {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ Real.log (stirlingRemFactor x))
      ((1 - Real.log (2 * Real.pi * u)) / (2 * u ^ 2) - 1 / (6 * u ^ 3)) u := by
  let g : ℝ → ℝ := fun x ↦ Real.log (2 * Real.pi * x) / (2 * x) + 1 / (12 * x ^ 2)
  have heq : (fun x : ℝ ↦ Real.log (stirlingRemFactor x)) =ᶠ[𝓝 u] g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x hx ↦ log_stirlingRemFactor hx
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
    have h := (hasDerivAt_id' u).const_mul (2 * Real.pi)
    rwa [mul_one] at h
  have hlog :
      HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.pi * x))
        ((2 * Real.pi) / (2 * Real.pi * u)) u :=
    hlin.log (by positivity)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    have h := (hasDerivAt_id' u).const_mul (2 : ℝ)
    rwa [mul_one] at h
  have hdiv :
      HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.pi * x) / (2 * x))
        (((2 * Real.pi) / (2 * Real.pi * u) * (2 * u) - Real.log (2 * Real.pi * u) * 2) /
          (2 * u) ^ 2) u :=
    hlog.div hden (by positivity)
  have hsq : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 2) (12 * ((2 : ℝ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul 12
  have hinv :
      HasDerivAt (fun x : ℝ ↦ 1 / (12 * x ^ 2))
        ((0 * (12 * u ^ 2) - 1 * (12 * ((2 : ℝ) * u ^ (2 - 1)))) / (12 * u ^ 2) ^ 2) u :=
    (hasDerivAt_const u (1 : ℝ)).div hsq (by positivity)
  have hg := hdiv.add hinv
  have hderiv :
      ((2 * Real.pi) / (2 * Real.pi * u) * (2 * u) - Real.log (2 * Real.pi * u) * 2) /
          (2 * u) ^ 2 +
        (0 * (12 * u ^ 2) - 1 * (12 * ((2 : ℝ) * u ^ (2 - 1)))) / (12 * u ^ 2) ^ 2 =
      (1 - Real.log (2 * Real.pi * u)) / (2 * u ^ 2) - 1 / (6 * u ^ 3) := by
    have h2 : (2 - 1 : ℕ) = 1 := rfl
    rw [h2, pow_one]
    field_simp [hu.ne', Real.pi_pos.ne']
    ring
  rw [hderiv] at hg
  exact hg.congr_of_eventuallyEq heq

/-- Formula for `deriv (fun x ↦ Real.log (stirlingRemFactor x)) u` when `u > 0`. -/
theorem deriv_log_stirlingRemFactor {u : ℝ} (hu : 0 < u) :
    deriv (fun x : ℝ ↦ Real.log (stirlingRemFactor x)) u =
      (1 - Real.log (2 * Real.pi * u)) / (2 * u ^ 2) - 1 / (6 * u ^ 3) :=
  (hasDerivAt_log_stirlingRemFactor hu).deriv

/-- Strict negativity of the logarithmic derivative `(\log R(u))' < 0` for all `u ≥ 1`. -/
theorem deriv_log_stirlingRemFactor_neg {u : ℝ} (hu : 1 ≤ u) :
    deriv (fun x : ℝ ↦ Real.log (stirlingRemFactor x)) u < 0 := by
  have hu_pos : 0 < u := by linarith
  have hlog : 1 < Real.log (2 * Real.pi * u) := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos 1)
    calc
      Real.exp 1 < 3 := Real.exp_one_lt_three
      _ < 2 * 3 * 1 := by norm_num
      _ ≤ 2 * Real.pi * u := by gcongr; exact Real.pi_gt_three.le
  rw [deriv_log_stirlingRemFactor hu_pos]
  have h1 : (1 - Real.log (2 * Real.pi * u)) / (2 * u ^ 2) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hlog) (by positivity)
  have h2 : (0 : ℝ) < 1 / (6 * u ^ 3) := by positivity
  linarith

/-- The Stirling remainder factor `R(u)` is antitone on `[1, ∞)`. -/
theorem stirlingRemFactor_antitoneOn : AntitoneOn stirlingRemFactor (Set.Ici 1) := by
  have hlog_anti :
      AntitoneOn (fun x : ℝ ↦ Real.log (stirlingRemFactor x)) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_log_stirlingRemFactor
        (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      exact (hasDerivAt_log_stirlingRemFactor
        (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      exact (deriv_log_stirlingRemFactor_neg hx').le
  intro x hx y hy hxy
  have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
  have hy_pos : 0 < y := by linarith [Set.mem_Ici.mp hy]
  exact (Real.log_le_log_iff (stirlingRemFactor_pos hy_pos)
    (stirlingRemFactor_pos hx_pos)).mp (hlog_anti hx hy hxy)

/-! ### High-precision numerical enclosure of `q(3) R(54)` -/

private theorem log_two_bounds :
    (0.69314718045 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.69314718067 : ℝ) := by
  have h := abs_le.mp Real.log_two_near_10
  constructor <;> linarith

private theorem log_three_bounds :
    (1.09861228856 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.09861228878 : ℝ) := by
  have h := abs_le.mp Real.log_three_near_10
  constructor <;> linarith

private theorem log_five_bounds :
    (1.60943791232 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.60943791254 : ℝ) := by
  have h := abs_le.mp Real.log_five_near_10
  constructor <;> linarith

private theorem log_oneHundredEight_pi_bounds :
    (5.8268607 : ℝ) < Real.log (108 * Real.pi) ∧ Real.log (108 * Real.pi) < (5.8268616 : ℝ) := by
  let r : ℝ := (5 : ℝ) ^ 8 / ((2 : ℝ) ^ 7 * (3 : ℝ) ^ 2)
  have hr_pos : 0 < r := by positivity
  have hlogr : Real.log r = 8 * Real.log 5 - 7 * Real.log 2 - 2 * Real.log 3 := by
    dsimp only [r]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hsplit : Real.log (108 * Real.pi) = Real.log r + Real.log (108 * Real.pi / r) := by
    rw [← Real.log_mul hr_pos.ne' (by positivity)]
    congr 1
    field_simp [hr_pos.ne']
  have hratio_pos : 0 < 108 * Real.pi / r := by positivity
  have hratio_upper : Real.log (108 * Real.pi / r) ≤ 108 * Real.pi / r - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hratio_lower : 1 - r / (108 * Real.pi) ≤ Real.log (108 * Real.pi / r) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hratio_pos)
    rw [Real.log_inv, inv_div] at hinv
    linarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hr_val : r = 390625 / 1152 := by
    dsimp only [r]
    norm_num
  have h1 : 108 * Real.pi / r < 108 * 3.141593 / (390625 / 1152) := by
    rw [hr_val]
    gcongr
  have h2 : r / (108 * Real.pi) < (390625 / 1152) / (108 * 3.141592) := by
    rw [hr_val]
    gcongr
  have hlog2 := log_two_bounds
  have hlog3 := log_three_bounds
  have hlog5 := log_five_bounds
  rw [hsplit, hlogr]
  constructor <;> linarith

private theorem log_stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds :
    (1.05527668 : ℝ) < Real.log (stirlingMainFactor 3 * stirlingRemFactor 54) ∧
      Real.log (stirlingMainFactor 3 * stirlingRemFactor 54) < (1.05527669 : ℝ) := by
  have hlog_eq :
      Real.log (stirlingMainFactor 3 * stirlingRemFactor 54) =
        4 / 3 * Real.log 3 + 1 / 3 * Real.log 5 - 1 +
          Real.log (108 * Real.pi) / 108 + 1 / 34992 := by
    rw [Real.log_mul (stirlingMainFactor_pos (by norm_num)).ne'
        (stirlingRemFactor_pos (by norm_num)).ne',
      log_stirlingMainFactor (by norm_num), log_stirlingRemFactor (by norm_num),
      log_fifteen_eq]
    have h108 : 2 * Real.pi * (54 : ℝ) = 108 * Real.pi := by ring
    rw [h108]
    ring
  have hlog3 := log_three_bounds
  have hlog5 := log_five_bounds
  have hlogpi := log_oneHundredEight_pi_bounds
  rw [hlog_eq]
  constructor <;> linarith

/-- Six-decimal enclosure of the `c ≥ 18` threshold value:
`2.872769 < q(3) R(54) < 2.872770`. -/
theorem stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds :
    2.872769 < stirlingMainFactor 3 * stirlingRemFactor 54 ∧
      stirlingMainFactor 3 * stirlingRemFactor 54 < 2.872770 := by
  have hpos : 0 < stirlingMainFactor 3 * stirlingRemFactor 54 :=
    mul_pos (stirlingMainFactor_pos (by norm_num)) (stirlingRemFactor_pos (by norm_num))
  have hlog := log_stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · have hsum :
        (∑ m ∈ Finset.range 5, (0.05527668 : ℝ) ^ m / (m.factorial : ℝ)) ≤
          Real.exp 0.05527668 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 5
    have hsum_val :
        (1.05683295 : ℝ) <
          ∑ m ∈ Finset.range 5, (0.05527668 : ℝ) ^ m / (m.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hexp_lo : (2.872769 : ℝ) < Real.exp 1.05527668 := by
      have hsplit : Real.exp (1.05527668 : ℝ) = Real.exp 1 * Real.exp 0.05527668 := by
        rw [← Real.exp_add]
        norm_num
      rw [hsplit]
      nlinarith
    calc
      (2.872769 : ℝ) < Real.exp 1.05527668 := hexp_lo
      _ < Real.exp (Real.log (stirlingMainFactor 3 * stirlingRemFactor 54)) :=
        Real.exp_lt_exp.mpr hlog.1
      _ = stirlingMainFactor 3 * stirlingRemFactor 54 := Real.exp_log hpos
  · have hub := Real.exp_bound' (x := (0.05527669 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have hub_val :
        (∑ m ∈ Finset.range 5, (0.05527669 : ℝ) ^ m / (m.factorial : ℝ)) +
            (0.05527669 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) <
          (1.056833 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hexp_hi : Real.exp 1.05527669 < (2.872770 : ℝ) := by
      have hsplit : Real.exp (1.05527669 : ℝ) = Real.exp 1 * Real.exp 0.05527669 := by
        rw [← Real.exp_add]
        norm_num
      rw [hsplit]
      nlinarith
    calc
      stirlingMainFactor 3 * stirlingRemFactor 54 =
          Real.exp (Real.log (stirlingMainFactor 3 * stirlingRemFactor 54)) :=
        (Real.exp_log hpos).symm
      _ < Real.exp 1.05527669 := Real.exp_lt_exp.mpr hlog.2
      _ < 2.872770 := hexp_hi

/-- Uniform bound `F(c) < 2.88` for all real `c ≥ 18`, taking `t = \lfloor 3 c \rfloor`. -/
theorem contractionFactor_lt_two_point_eight_eight_of_eighteen_le {c : ℝ} (hc : 18 ≤ c) :
    contractionFactor c < 2.88 := by
  have hc_pos : 0 < c := by linarith
  let t : ℕ := Nat.floor (3 * c)
  have ht_ge_54 : 54 ≤ t := Nat.le_floor (by push_cast; linarith)
  have ht_ge_one : 1 ≤ t := by omega
  have ht_ge_54_real : (54 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_54
  have ht_le : (t : ℝ) ≤ 3 * c := Nat.floor_le (by positivity)
  have ht_gt : 3 * c - 1 < (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one (3 * c)
    linarith
  let x : ℝ := (t : ℝ) / c
  have hx_le : x ≤ 3 := by
    dsimp only [x]
    rw [div_le_iff₀ hc_pos]
    linarith
  have hx_ge : (53 / 18 : ℝ) ≤ x := by
    have h1 : 3 - 1 / c ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ hc_pos]
      have hmul : (3 - 1 / c) * c = 3 * c - 1 := by
        field_simp [hc_pos.ne']
      linarith
    have h2 : 1 / c ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hc
    linarith
  have hlog15_lt_x : Real.log 15 < x := by
    have hlt := log_fifteen_lt
    linarith
  have hlog15_lt_three : Real.log 15 < (3 : ℝ) := by
    have hlt := log_fifteen_lt
    linarith
  have hq : stirlingMainFactor x ≤ stirlingMainFactor 3 :=
    stirlingMainFactor_monotoneOn hlog15_lt_x hlog15_lt_three hx_le
  have hR : stirlingRemFactor (t : ℝ) ≤ stirlingRemFactor 54 :=
    stirlingRemFactor_antitoneOn (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith))
      ht_ge_54_real
  calc
    contractionFactor c ≤ stirlingMainFactor x * stirlingRemFactor (t : ℝ) :=
      contractionFactor_le_stirlingMainFactor_mul_stirlingRemFactor hc_pos ht_ge_one
    _ ≤ stirlingMainFactor 3 * stirlingRemFactor 54 :=
      mul_le_mul hq hR (stirlingRemFactor_pos (by linarith)).le
        (stirlingMainFactor_pos (by norm_num)).le
    _ < 2.88 := by linarith [stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds.2]

/-! ### Uniform bound `F(c) < 2.88` for all real `c ≥ 17` -/

/-- Uniform numerical improvement over Cibulka's constant: `F(c) < 2.88` for all real `c ≥ 17`. -/
theorem contractionFactor_lt_two_point_eight_eight {c : ℝ} (hc : 17 ≤ c) :
    contractionFactor c < 2.88 := by
  rcases le_total c 18 with hle | hge
  · exact contractionFactor_lt_two_point_eight_eight_of_le_eighteen hc hle
  · exact contractionFactor_lt_two_point_eight_eight_of_eighteen_le hge

/-- Specialization at the threshold `c = 17`: `F(17) < 2.88`. -/
theorem contractionFactor_seventeen_lt : contractionFactor 17 < 2.88 :=
  contractionFactor_lt_two_point_eight_eight le_rfl

end Papers.arxiv_2602_17401
